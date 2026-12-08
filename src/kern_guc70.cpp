//  XeGuC: GuC 70 + SLPC + GuC RC6 + power gating on AppleIntelTGLGraphics 16.0.0.
//  Copyright (c) 2026 Rodrigo Lacerda Rangel Santos. MIT License (see LICENSE).
//
//  Moved as is from the author's WhateverXe fork (it was developed there, in kern_xe.cpp): ADS 70 (with engine register
//  save/restore lists and capture lists), CT buffers and H2G/G2H, context registration and submission, completion and
//  interrupts, workarounds, engine reset/recovery through Apple's own channel path, sleep/wake, SLPC frequency control,
//  GuC RC6 and render power gating. Interfaces follow the Linux i915/xe GuC ABI (MIT). Inline comments are development
//  notes in Portuguese. The old boot-arg names of the fork (-wex-g15-*) still work; most are diagnostic switches.
#include <Headers/kern_api.hpp>
#include <Headers/kern_patcher.hpp>
#include <Headers/kern_util.hpp>
#include <IOKit/IOService.h>
#include <IOKit/IOLib.h>
#include <IOKit/IOBufferMemoryDescriptor.h>
#include <IOKit/pci/IOPCIDevice.h>
#include <sys/sysctl.h>
#include <mach/clock.h>
#include <kern/thread_call.h>
#include "kern_guc70.hpp"
#include "kern_v8h_fast.hpp"
#include "kern_e7_recovery_policy.hpp"

#define kextIntelTGL xegucTgl
// Defaults (no boot-args needed). These old fork names are treated as set; each has an off switch:
//   -wex-g15-sched4, -wex-g15-guc70, -wex-g15-guc70-extfw     always (turn everything off: -xegucoff)
//   -wex-g15-guc70-slpc      -xeguc-noslpc      frequency by the GuC (SLPC)
//   -wex-g15-guc70-gucrc     -xeguc-nogucrc     RC6 by the GuC
//   -wex-g15-pg              -xeguc-nopg        render power gating (0xA210 = 0x7FFFE)
//   -wex-g15-guc70-nofinwait -xeguc-finwait     no wait (up to 500 us) for the previous RCS context to close
//   -wex-g15-noccs           -xeguc-ccs         CCS off (EnableMultiContext); CCS + RCS together hang on Gen12
static bool xgArg(const char *name) {
	static const struct {const char *arg, *off;} def[] {
		{"-wex-g15-sched4", nullptr}, {"-wex-g15-guc70", nullptr}, {"-wex-g15-guc70-extfw", nullptr},
		{"-wex-g15-guc70-slpc", "-xeguc-noslpc"}, {"-wex-g15-guc70-gucrc", "-xeguc-nogucrc"}, {"-wex-g15-pg", "-xeguc-nopg"},
		{"-wex-g15-guc70-nofinwait", "-xeguc-finwait"}, {"-wex-g15-noccs", "-xeguc-ccs"}};
	for (auto &d : def)
		if (!strcmp(name, d.arg)) return !d.off || !checkKernelArgument(d.off) || checkKernelArgument(name);
	return checkKernelArgument(name);
}
// Calls with the default names above use xgArg() directly, so it is clear they are on by default.
#define checkKernelArgument xgArg
// Estado do lote de contexto do WEX (so aparece nos relatorios daqui; o WEX tem o seu).
static bool g15Guc70On {};
static bool g15NoCtxBB {}, g15CtxBBVazio {}, g15Cs2580 {};
static uint32_t g15V8h30[2] {}, g15E6[12] {}, tglCPSCounts[17] {};
// Governador pela atividade (copia do WEX, b00t0x/WhateverXe#176); -wex-g15-gtgov-off desliga.
static int g15GtGov=1;
static uint32_t g15GovBusyFlag, g15GovRc6, g15GovCur, g15GovPct;
static uint64_t g15GovNs, g15GovWin, g15GovMax, g15GovUp, g15GovDown, g15GovReset;
static uint32_t g15GovPick(volatile uint8_t *base,uint32_t caps) {
 const uint32_t lo=(caps>>16)&255,rp1=(caps>>8)&255,hi=caps&255;
 if(!lo || lo>hi || hi>85)return 0;
 if(__atomic_exchange_n(&g15GovBusyFlag,1U,__ATOMIC_ACQUIRE)) {   // outra thread decidindo: usa a frequencia atual
  const uint32_t cur=__atomic_load_n(&g15GovCur,__ATOMIC_RELAXED);
  return (cur>=lo && cur<=hi) ? cur : hi;
 }
 uint64_t t,ns;clock_get_uptime(&t);absolutetime_to_nanoseconds(t,&ns);
 const uint32_t rc6=*reinterpret_cast<volatile uint32_t *>(base+0x138108);
 uint32_t cur=g15GovCur;
 const uint64_t el=ns-g15GovNs;
 if(cur<lo || cur>hi || el>60000000000ULL) {          // 1a chamada, caps mudaram, ou pausa > 60 s (contador pode ter dado a volta)
  if(!cur || cur<lo || cur>hi)cur=(rp1>=lo && rp1<=hi) ? rp1 : lo;
  else cur=lo;
  g15GovNs=ns;g15GovRc6=rc6;g15GovReset++;
 } else if(el>=16000000ULL) {
  const uint64_t idle=uint64_t(rc6-g15GovRc6)*1280ULL;
  const uint32_t busy=idle>=el ? 0 : uint32_t((el-idle)*100/el);
  const uint32_t step=(hi-lo+3)/4 ? (hi-lo+3)/4 : 1;
  if(busy>=85) {if(cur!=hi){cur=hi;g15GovMax++;}}
  else if(busy>=60) {if(cur<hi){cur=cur+step>hi ? hi : cur+step;g15GovUp++;}}
  else if(busy<30) {if(cur>lo){cur=cur<lo+step ? lo : cur-step;g15GovDown++;}}
  g15GovNs=ns;g15GovRc6=rc6;g15GovPct=busy;g15GovWin++;
 }
 __atomic_store_n(&g15GovCur,cur,__ATOMIC_RELAXED);
 __atomic_store_n(&g15GovBusyFlag,0U,__ATOMIC_RELEASE);
 return cur;
}

// G15 (29/11, etapa 0 do GuC 70): em reboot quente depois de um boot com GuC o sistema travava em pontos aleatorios
// (ate num printf do NVAccel); em boot frio passava. Suspeito: GuC (e a DMA dele no log/dados privados/ADS) vivo desde
// o boot anterior. Logo no processKernel (antes do FB/acelerador e dos outros drivers da GPU): le GUC_STATUS, WOPCM e
// o estado da GT; se o GuC estiver vivo, reseta o dominio do GuC (GDRST 0x941C bit 3, como o i915 intel_reset_guc).
// Registro G15GucBoot = {estado (1 lido, 2 resetado, 3 sem MMIO, 4 sem forcewake), c000 antes, c340, c050, 0x190010,
// RCS head, BCS head, gdrst depois, c000 depois, ack fw}. -wex-g15-gucsan-off so le. Roda em qualquer modo.
static uint32_t g15GucBootRec[10] {};
static void g15GucBootSanitize(IOPCIDevice *pci) {
 uint32_t rec[10] {};
 IOMemoryMap *map=nullptr;
 if(!pci || !(pci->configRead16(4)&2))rec[0]=3;
 else map=pci->mapDeviceMemoryWithRegister(0x10,kIOMapInhibitCache);
 auto m=map && map->getLength()>=0x1000000 ? reinterpret_cast<volatile uint8_t *>(map->getVirtualAddress()) : nullptr;
 if(!m && !rec[0])rec[0]=3;
 if(m) {
  auto r=[&](uint32_t a){return *reinterpret_cast<volatile uint32_t *>(m+a);};
  auto w=[&](uint32_t a,uint32_t v){*reinterpret_cast<volatile uint32_t *>(m+a)=v;(void)*reinterpret_cast<volatile uint32_t *>(m+a);};
  w(0xA188,0x00010001);                                   // FORCEWAKE_GT
  bool ack=false; for(unsigned i=0;i<500 && !ack;++i){ack=r(0x130044)&1;if(!ack)IODelay(100);}
  rec[9]=ack;
  rec[1]=r(0xC000);rec[2]=r(0xC340);rec[3]=r(0xC050);rec[4]=r(0x190010);rec[5]=r(0x2034);rec[6]=r(0x22034);
  const bool alive=rec[1]!=~0U && (((rec[1]>>8)&0xFF) || (rec[1]&0xFE));
  rec[0]=ack?1:4;
  if(alive && !checkKernelArgument("-wex-g15-gucsan-off")) {
   w(0x941C,1U<<3);                                       // GEN6_GDRST: GEN11_GRDOM_GUC
   for(unsigned i=0;i<5000 && (r(0x941C)&(1U<<3));++i)IODelay(100);
   rec[7]=r(0x941C);rec[8]=r(0xC000);rec[0]=2;
  }
  w(0xA188,0x00010000);
  map->release();
 }
 IORegistryEntry::getRegistryRoot()->setProperty("G15GucBoot",rec,sizeof(rec));
 SYSLOG("igfx","G15 GuC no boot: estado %u c000=%08x (ukernel %02x) c340=%08x c050=%08x irq=%08x rcs=%x bcs=%x | gdrst=%08x c000 depois=%08x fw=%u",
  rec[0],rec[1],(rec[1]>>8)&0xFF,rec[2],rec[3],rec[4],rec[5],rec[6],rec[7],rec[8],rec[9]);
 memcpy(g15GucBootRec,rec,sizeof(rec));
 if(checkKernelArgument("-wex-g15-sched4-bootpanic"))
  panic("G15 GuC no boot: estado %u c000=%08x (ukernel %02x) c340=%08x c050=%08x irq=%08x rcs=%x bcs=%x | gdrst=%08x c000 depois=%08x fw=%u",
   rec[0],rec[1],(rec[1]>>8)&0xFF,rec[2],rec[3],rec[4],rec[5],rec[6],rec[7],rec[8],rec[9]);
 if(xgArg("-wex-g15-sched4") && !checkKernelArgument("-disablegfxfirmware"))IOSleep(4000); // tempo da foto
}

// G15 (28/11, docs/GUC-APPLE.md): diagnostico do escalonador 4. O IGHardwareGuC::loadGuCBinary panica sozinho
// ("GUC Binary Load Failure", call _panic em 0x203e0) sem dizer o GUC_STATUS. v2: os 16 bytes de 0x203d5..0x203e4
// (mov eax,[rax]; lea rdi,msg; xor eax,eax; call _panic) viram  mov rdi,rax; movabs rax,g15GuCFailPanic; call rax; nop.
// Nesse ponto rax = MMIO+0xC000 (GUC_STATUS) nos dois caminhos que levam ao panic. A funcao le os registradores e
// panica com eles; nao ha retorno nem queda para o host (a v1 dependia de uma rota da funcao e travou sem panic).
// G15 GuC 70 (etapa 1, docs/GUC70-PLANO.md): estado da troca/ADS 70, preenchido por g15Guc70Swap e g15Ads70Build.
// g15Guc70On: definido no topo (etapa 6, batch de contexto)
static uint32_t g15Guc70Ver {}, g15Guc70Dma {}, g15Guc70Priv {};
// Etapa 9B.3 (fatia 1): -wex-g15-guc70-extfw = o firmware 70 vem do kext XeGuC (lido do XeGuCFirmware.kext), que o copia
// sobre o blob 33 da Apple (+0xE0400) e troca os 3 tamanhos na entrada de IGHardwareGuC::withOptions. O WEX nao copia
// nem embute nada: le o cabecalho CSS do blob ja trocado no ADS (g15Guc70ExtLoad). g15Guc70Fw/Len = origem da copia
// propria da etapa 7 (embutido ou o blob da Apple trocado).
static const uint8_t *g15Guc70Fw {}; static uint32_t g15Guc70FwLen {};
static bool g15Guc70Ext {}; static const uint8_t *g15Guc70AppleBlob {};
static uint32_t g15Guc70Rec[16] {};   // G15GucAds70: ads ggtt, tamanho, log ggtt, priv off, devid, fusivel, vd, ve, dbs, estado, prm[0..5]
static volatile uint32_t *g15Guc70LogVa {};   // 1a pagina do log do GuC (estados dos buffers)
static volatile uint32_t *g15Guc70CtbVa {};   // etapa 2: blob do CTB 70 (descritores H2G/G2H, H2G 4K, G2H 16K)
static uint32_t g15Guc70CtbG {};               // endereco GGTT do blob
static volatile uint8_t *g15HangMmio;
__attribute__((noreturn,noinline)) static void g15GuCFailPanic(volatile uint8_t *status) {
 static const uint32_t regs[] {0xC000,0xC050,0xC340,0xC314,0xC064,0xC180,0xC184,0xC300,0xC304,0xC188,0xC18C,0xC190,0xC194,0xC198};
 uint32_t v[arrsize(regs)] {};
 auto mmio=status ? status-0xC000 : nullptr;
 if(mmio)for(size_t i=0;i<arrsize(regs);++i)v[i]=*reinterpret_cast<volatile uint32_t *>(mmio+regs[i]);
 panic("G15 sched4: GuC %s nao subiu. c000=%08x (bootrom %02x ukernel %02x; RSA falhou = bootrom a0, pronto = ukernel f0) "
  "c050=%08x c340=%08x c314=%08x c064=%08x c180=%08x c300=%08x c304=%08x prm %08x %08x %08x %08x %08x %08x | ads70 %08x sz %x log %08x devid %08x",
  g15Guc70On?"70":"33/35",v[0],v[0]&0xFE,(v[0]>>8)&0xFF,
  v[1],v[2],v[3],v[4],v[5],v[7],v[8],v[6],v[9],v[10],v[11],v[12],v[13],g15Guc70Rec[0],g15Guc70Rec[1],g15Guc70Rec[2],g15Guc70Rec[4]);
}
// Etapa 2 do GuC 70 (docs/GUC70-PLANO.md): CTB da interface 70 (i915 intel_guc_ct.c), logo depois do READY, antes da
// Apple registrar o CTB antigo. Blob no buffer do ADS (g15Ads70Build): descritor H2G +0, descritor G2H +0x800, H2G +0x1000
// (4K), G2H +0x2000 (16K). Registro por SELF_CFG (MMIO HXG em GEN11_SOFT_SCRATCH 0x190240..0x19024C, aviso em
// GEN11_GUC_HOST_INTERRUPT 0x1901F0), G2H antes do H2G como o i915, depois CONTROL_CTB enable; H2G de teste
// UPDATE_SCHEDULING_POLICIES_KLV (RENDER_COMPUTE_YIELD 100 ms / 50 %, o mesmo do i915) como REQUEST com fence; a resposta
// e lida do G2H por polling (o tratador da interrupcao GuC->host fica para quando a Apple deixar de falar 33).
// Resultado em texto (vai no panic) e no registro G15Guc70Ctb.
static inline void g15Clf(volatile void *p){__asm__ volatile("clflush (%0)"::"r"(p):"memory");}
static void g15Guc70CtbTest(char *out,size_t n) {
 auto m=g15HangMmio; auto c=g15Guc70CtbVa;
 if(!m || !c){snprintf(out,n,"ctb: sem mmio/blob");return;}
 auto r=[&](uint32_t a){return *reinterpret_cast<volatile uint32_t *>(m+a);};
 auto w=[&](uint32_t a,uint32_t v){*reinterpret_cast<volatile uint32_t *>(m+a)=v;};
 auto fl=[&](uint32_t dwOff,uint32_t dws){for(uint32_t i=0;i<dws;i+=16)g15Clf(c+dwOff+i);__asm__ volatile("mfence":::"memory");};
 // forcewake GT (SOFT_SCRATCH e o aviso estao no dominio GT)
 w(0xA188,0x00010001); uint32_t fw=0; for(int i=0;i<1000 && !((fw=r(0x130044))&1);++i)IODelay(10);
 const uint32_t dw1a=r(0x19001C),sgE=r(0x190038),sgM=r(0x1900E8);
 // envio MMIO (intel_guc_send_mmio): devolve o cabecalho da resposta; us = espera
 auto mmio=[&](const uint32_t *q,uint32_t len,uint32_t &us)->uint32_t {
  uint32_t h=0; us=0;
  for(int tries=0;tries<4;++tries) {
   for(uint32_t i=0;i<len;++i)w(0x190240+4*i,q[i]);
   (void)r(0x190240+4*(len-1)); w(0x1901F0,1);
   for(;us<200000;us+=5){h=r(0x190240);if((h>>31) && ((h>>28)&7)!=3)break;IODelay(5);}
   if(!(h>>31) || ((h>>28)&7)!=5)return h;   // 5 = NO_RESPONSE_RETRY: reenvia
  }
  return h;
 };
 const uint32_t g=g15Guc70CtbG, dH=g, dG=g+0x800, bH=g+0x1000, bG=g+0x2000;
 struct {uint16_t key,len;uint32_t v;} cfg[] {{0x0906,2,dG},{0x0905,2,bG},{0x0907,1,0x4000},{0x0903,2,dH},{0x0902,2,bH},{0x0904,1,0x1000}};
 uint32_t rs[7] {}, us[7] {};
 bool ok=true;
 for(int i=0;i<6;++i) {
  const uint32_t q[4] {0x0508,(static_cast<uint32_t>(cfg[i].key)<<16)|cfg[i].len,cfg[i].v,0};
  rs[i]=mmio(q,4,us[i]);
  if(rs[i]!=0xF0000001U){ok=false;break;}   // RESPONSE_SUCCESS, data0 = 1 KLV aceito
 }
 if(ok){const uint32_t q[2] {0x4509,1};rs[6]=mmio(q,2,us[6]);ok=rs[6]==0xF0000000U;}
 // H2G de teste: CT header (fence 0x1234, HXG, 4 dw) + REQUEST 0x509 + KLV 0x1001 len 2 {100, 50}
 uint32_t hd[3] {},gd[3] {},gm[8] {},t2=0,h2=0,dw1b=0;
 if(ok) {
  volatile uint32_t *cmdH=c+0x1000/4;
  const uint32_t msg[5] {(0x1234U<<16)|4,0x00000509,(0x1001U<<16)|2,100,50};
  for(int i=0;i<5;++i)cmdH[i]=msg[i];
  fl(0x1000/4,5); c[1]=5; fl(0,1);   // desc H2G tail = 5
  w(0x1901F0,1);
  volatile uint32_t *dG2=c+0x800/4, *cmdG=c+0x2000/4;
  for(t2=0;t2<1000000;t2+=10){fl(0x800/4,1);if(dG2[1])break;IODelay(10);}
  fl(0x2000/4,16);
  for(int i=0;i<8;++i)gm[i]=cmdG[i];
  h2=dG2[1]; dG2[0]=h2; fl(0x800/4,1);   // consome (head = tail)
  dw1b=r(0x19001C);
 }
 fl(0,1); fl(0x800/4,1);
 for(int i=0;i<3;++i){hd[i]=c[i];gd[i]=c[0x800/4+i];}
 // sucesso = cabecalho CT com o nosso fence e HXG da GuC com RESPONSE_SUCCESS (data0 = KLVs aplicados)
 const bool good=ok && (gm[0]>>16)==0x1234 && (gm[1]>>28)==0xF;
 uint32_t rec[24] {good,fw,rs[0],rs[1],rs[2],rs[3],rs[4],rs[5],rs[6],hd[0],hd[1],hd[2],gd[0],gd[1],gd[2],gm[0],gm[1],gm[2],gm[3],t2,dw1a,dw1b,sgE,sgM};
 IORegistryEntry::getRegistryRoot()->setProperty("G15Guc70Ctb",rec,sizeof(rec));
 snprintf(out,n,"ctb %s blob %08x fwack %x | selfcfg %08x %08x %08x %08x %08x %08x ctl %08x (us %u %u %u %u %u %u %u) | "
  "descH h %x t %x st %x descG h %x t %x st %x | g2h %08x %08x %08x %08x %08x %08x %08x %08x (us %u) | dw1 %08x->%08x sgE %08x sgM %08x",
  good?"OK":"FALHOU",g,fw,rs[0],rs[1],rs[2],rs[3],rs[4],rs[5],rs[6],us[0],us[1],us[2],us[3],us[4],us[5],us[6],
  hd[0],hd[1],hd[2],gd[0],gd[1],gd[2],gm[0],gm[1],gm[2],gm[3],gm[4],gm[5],gm[6],gm[7],t2,dw1a,dw1b,sgE,sgM);
}
// Etapa 3 do GuC 70 (docs/GUC70-PLANO.md): CTB 70 permanente + registro de contexto. O boot segue depois do READY com o
// caminho 33 da Apple neutralizado por patch no lugar (entrada da funcao -> movabs rax,fn; jmp rax; sem trampolim):
// registerCommandTransportBuffers sobe o NOSSO CTB 70; hostToGuCAction/mmioHostToGuCAction viram stubs (so anotam a
// acao 33 e devolvem sucesso; nada da Apple chega ao GuC 70); submitWorkItem (1o envio de um LRC real) registra o LRC
// no GuC 70 (REGISTER_CONTEXT + UPDATE_CONTEXT_POLICIES), desregistra (DEREGISTER_CONTEXT + G2H DEREGISTER_CONTEXT_DONE)
// e panica com tudo. Na Apple o Attach/DetachContextDescToGucContext e codigo morto: o LRC vai em cada work item, entao
// no GuC 70 o registro e preguicoso no 1o envio (como o i915). -wex-g15-guc70-e2 volta ao panic da etapa 2.
static bool g15Guc70E3 {};
static uint32_t g15Ct70Tail {}, g15Ct70Head {}, g15Ct70Fence {0x100};
static uint32_t g15Ct70Up_[10] {};             // ok, fwack, selfcfg x6, ctl, us total
static uint32_t g15Ct70Sem {};                 // GEN12_GUC_SEM_INTR_ENABLES lido de volta (etapa 5 v3)
static uint32_t g15Ct70Ev[8][3] {}, g15Ct70EvN {};   // eventos G2H vistos (hxg0, dw1, dw2)
static uint32_t g15E3Act[12][2] {}, g15E3ActN {};      // acoes 33 da Apple engolidas pelo stub
static uint32_t g15E3Seen[4] {};                       // regctb, acoes, submits, -
// Etapa 4: eventos G2H tratados no leitor. g15Ct70Want = {acao, id, visto}: a espera de MODE_DONE/DEREGISTER_DONE.
// Etapa 5: Want[3] = dw2 esperado (estado do MODE_DONE: 1 ligado, 0 desligado; ~0 = qualquer).
static volatile uint32_t g15Ct70Want[4] {0,0,0,~0U};
// 0 total, 1 MODE_DONE, 2 DEREGISTER_DONE, 3 CONTEXT_RESET 0x1008, 4 ENGINE_FAILURE 0x1009, 5 outros, 6 ultimo outro hxg0,
// 7 dw1 | etapa 5: 8 flush do log 0x8003, 9 captura/crash/excecao 0x8002/0x8004/0x8005, 10 ultimo reset id, 11 ultima falha
// de motor classe, 12 instancia, 13 MODE_DONE ligado, 14 MODE_DONE desligado, 15 ultimo hxg0 de 9
static uint32_t g15E4Ev[16] {};
static int32_t g15E5PendOn {};   // MODE_SET enable (FAST) sem MODE_DONE ainda
// Etapa 6 v3: politica por contexto ajustavel (Geekbench 29/11: compute parado com quantum de 1 ms, suspeita de livelock
// de preempcao). wexg15gucq=<us> (quantum, padrao 1000 do i915), wexg15gucpt=<us> (timeout de preempcao, padrao 640000).
// Valores em uso em G15Guc70E6[...]: nao ha campo livre, vao no registro G15Guc70Pol.
static uint32_t g15E6Pol(int i) {
 static uint32_t v[2] {0,0}; static bool lido=false;
 if(!lido) {
  uint32_t q=1000,pt=640000;
  PE_parse_boot_argn("wexg15gucq",&q,sizeof(q)); PE_parse_boot_argn("wexg15gucpt",&pt,sizeof(pt));
  v[0]=q; v[1]=pt; lido=true;
  IORegistryEntry::getRegistryRoot()->setProperty("G15Guc70Pol",v,sizeof(v));
 }
 return v[i];
}
__attribute__((noreturn,noinline)) static void g15E4Panic(const char *what,uint32_t v0,uint32_t v1,uint32_t v2);
// Etapa 7 do GuC 70 (docs/GUC70-PLANO.md): reset e recuperacao. Os G2H so anotam e agendam g15E7Fire (thread_call, fora do
// workloop e das travas da Apple), que roda sob o g15E4Lock:
//  - CONTEXT_RESET 0x1008 (o GuC resetou o motor e o contexto): reparo leve do contexto culpado (imagem limpa como o
//    guc_reset_state do i915 + MI_BATCH_BUFFER_START/MI_SEMAPHORE_WAIT pendentes trocados por MI_NOOP, como o
//    __i915_request_skip; os stamps do anel continuam e a Apple ve os pedidos concluidos) e reenvio;
//  - ENGINE_FAILURE 0x1009 (o reset do motor falhou; o GuC fica em laco morto): reset dos motores + GuC pelo host
//    (GDRST, com o desvio do CAT error do gen8_engine_reset_prepare), recarga do GuC 70, CTB e re-registro dos contextos;
//  - NOTIFY_MEMORY_CAT_ERROR 0x6000 (nome do xe: xe_guc_exec_queue_memory_cat_error_handler; payload = id GuC do
//    contexto): marca o culpado e registra a falha de pagina (0xCEC4, 0xCEB8/0xCEBC); se o GuC nao resetar em 1 s, a
//    recuperacao completa roda mesmo assim.
// -wex-g15-guc70-hangpanic volta aos panics de diagnostico da etapa 6 (G2H de reset/falha, timeout de stamp, vigia).
// G15Guc70E7 = g15E7: 0 CAT errors, 1 ultimo id CAT, 2 0xCEC4, 3 0xCEB8, 4 0xCEBC, 5 CONTEXT_RESET, 6 ultimo id reset,
// 7 ENGINE_FAILURE, 8 ultimo classe<<8|inst, 9 motivo, 10 recuperacoes completas, 11 us da ultima, 12 c000 depois da
// recarga, 13 contextos re-registrados, 14 reenviados, 15 culpados limpos, 16 BB_START anulados, 17 semaforos anulados,
// 18 falhas de leitura do anel, 19 timeouts de stamp, 20 bytes do golden RCS, 21 mascara dos golden (bit = classe GuC),
// 22 RESET_CTL do RCS antes, 23 us do GDRST, 24 ultimo gatilho (1 falha, 2 CAT, 3 timeout, 4 vigia, 5 GuC sem resposta, 7 GuC sem READY no despertar), 25 envios adiados
// com o GuC parado, 26 reparos leves, 27 0xC340, 28 0xC050, 29 MODE_IDLE que nao veio (mascara), 30 crash/excecao do GuC,
// 31 GDRST que nao limpou | v3: 32 chutes pedidos, 33 contextos desligados/religados no chute, 34 semaforos pulados no
// chute, 35 chutados fora de semaforo, 36 stamps orfaos concluidos, 37 tipo do ultimo timeout (IGHwCsType), 38 contextos
// morrendo (sem anel/LRC/tarefa) pulados, 39 v6: contextos desregistrados na entrada do free (antes de soltar o anel)
// 7b: 40 canais devolvidos ao IOAccel, 41 deles em parada de fila (em+0x94 = 4), 42 resetGraphicsEngine (nosso), 43
// contextos reparados nele, 44 stamps orfaos sem dono, 45 recuperacoes completas por restart repetido, 46 ultimo idx, 47 v2:
// stamps forcados (restart que nao terminou ou 2o restart do idx)
static uint32_t g15E7[48] {};
static uint32_t g15E7GoldDone {};   // e8 v4: classes com golden copiado no ADS atual (ADS novo = 0)
static volatile uint32_t g15E7KickCls {};
static const uint8_t *g15E7Lut {}, *g15E7LutSci {};
static mach_vm_address_t g15E7SigStamp {}, g15E7GetStamps {};
static volatile uint32_t g15E7Dead {}, g15E7Busy {}, g15E7Want {};   // GuC parado; recuperacao em curso; motores pedidos
static uint32_t g15E7RstQ[16] {}; static volatile uint32_t g15E7RstN {};
static uint32_t g15E7Cat[4] {}; static volatile uint32_t g15E7CatN {};
static void g15E7Kick(uint32_t ms,uint32_t trig);
static void g15E7Golden();
static thread_call_t g15E7Call {};
static void g15E7Fire(thread_call_param_t,thread_call_param_t);
static bool g15E7ResetEngine(void *,void *);
static void (*g15E7BeginReset)(void *) {}, (*g15E7EndReset)(void *) {};
static volatile uint32_t g15E7Trig {};
static bool g15E7HangPanic() {static int v=-1;if(v<0)v=checkKernelArgument("-wex-g15-guc70-hangpanic")?1:0;return v;}
// Etapa 8 (docs/GUC70-PLANO.md, "Etapa 8 — correcao dos hangs de 29-30/11"), modelo do TDR do Windows / ban do i915:
//  - contexto que sai (free/PreFree) com trabalho pendente: os stamps dele nunca chegariam (processo morto) e quem espera
//    por eles num MI_SEMAPHORE_WAIT trava o motor (hang 1, 29/11 23:08) -> slot = enviado + signalStampUpdate (pelo
//    workloop do acelerador, fora das travas);
//  - recuperacao completa: os MI_SEMAPHORE_WAIT dos outros contextos que esperam o MESMO endereco que os culpados sao
//    anulados junto;
//  - tarefa (IGAccelTask, hc+0x58, uma por processo) culpada em 3 recuperacoes completas em 60 s, ou a mais culpada
//    quando o freio de 10/60 s dispara, fica banida por 2 min: trabalho pendente descartado, stamps concluidos, envios
//    novos descartados (hang 2, 30/11: 196 CAT errors do contexto 0x34f com a tela apagada ate o freio). WindowServer
//    nunca e banido. O panic so fica para o 3o resgate do freio em 5 min. -wex-g15-guc70-noban volta a etapa 7.
// G15Guc70E8 = g15E8: 0 banimentos, 1 pid do ultimo banido, 2 contextos dele, 3 envios descartados (banidos), 4 stamps
// concluidos no desregistro, 5 desregistros com trabalho pendente, 6 resgates do freio, 7 banimentos recusados
// (WindowServer), 8 ENGINE_FAILURE classe, 9 IPEHR, 10 RESET_CTL, 11 RING_CTL (bit 10 = semaforo), 12 ACTHD, 13 MI_MODE,
// 14 0xCEC4, 15 MI_ARB_OFF vistos nos aneis anulados, 16 maior contagem de culpa, 17 systemDidWake, 18 c000 no
// despertar, 19 H2G head no despertar, 20 H2G tail no despertar, 21 stamps sinalizados, 22 culpa do ultimo banido,
// 23 v2: conclusoes limitadas pelo stamp pendente de outro contexto do indice, 24 enderecos de semaforo coletados,
// 25 semaforos de outros anulados, 26 v2: pendentes sem escrita de stamp no anel, 27 v2: ultimo avanco do slot
// v3: 28 descartes por rajada de CAT/CONTEXT_RESET do mesmo contexto, 29 id GuC dele, 30 pid dele, 31 culpas pelo
// caminho de canal, 32 conclusoes limitadas no restart forcado, 33 restarts forcados sem stamp achado (nao concluidos),
// 34 semaforos de outros anulados no caminho de canal, 35 banimentos pelo caminho de canal
// v4: 36 recargas do GuC vistas (registerCommandTransportBuffers depois do boot), 37 contextos re-registrados nelas,
// 38 c000 no despertar sem READY (recuperacao completa pedida), 39 golden refeitos (ADS novo)
// v5: 40 systemWillSleep, 41 c000 ao dormir, 42 registerCommandTransportBuffers ate agora, 43 ganchos de repouso do modo 70
// 8b: 44 desregistros pendentes sem conclusao (-wex-g15-guc70-nodropstamp), 45 CAT resolvidos no registro, 46 CAT com a VA
// no batch pendente ou no BBADDR, 47 CAT em PDE/PDP/PML4 (tipo != 0: tabela inteira solta)
static uint32_t g15E8[48] {};
// 8b v8 (02/12, docs/GUC70-PLANO.md "8b v7b"): o escalonador 4 da Apple serializa os envios por indice de stamp
// (serializeSubmission: MI_SEMAPHORE_WAIT no slot do proprio indice, compartilhado entre contextos). Descartar o anel
// (head = tail) apagava as escritas de stamp do contexto e o proximo da fila no indice esperava para sempre. v8 = o
// __i915_request_skip: o trabalho do culpado/banido vira NOP mas os stamps (PIPE_CONTROL, MI_FLUSH_DW, MI_STORE_DATA_IMM,
// MI_STORE_REGISTER_MEM), MI_USER_INTERRUPT e a espera de serializacao ficam, e o contexto roda ate o fim, na ordem.
// A espera de serializacao so e anulada se ninguem vivo vai escrever o valor (orfa). -wex-g15-guc70-noskip = como a v7.
// v8b (02/12 11:37, v8 travou em 15 s: WindowServer no RCS esperando no indice 0 um valor de um qlmanage morto; a regra
// "um vivo escreve >= valor" mantinha a espera, mas esse vivo estava na fila atras do WindowServer): a espera de
// serializacao e REBAIXADA para o maior valor que um contexto vivo pendente ainda escreve abaixo dela (ou o slot atual),
// em todo contexto pendente do indice, sempre que trabalho some (contexto solto/descartado, recuperacao, resync).
// G15Guc70V8: 0 pulos, 1 dwords anulados, 2 esperas de serializacao vistas, 3 rebaixadas, 4 envios banidos
// pulados, 5 Force pulados, 6 descartes pulados, 7 banidos pulados na recuperacao/resync
static uint32_t g15SiCnt[16] {};    // 0-3 grupos do RCS, 8+cs outros motores
static uint32_t g15SiStat[12] {};   // 0-3 RCS por grupo, 4 outros motores, 5 original (SCI/cs fora), 6 rebind, 7 rebind -1, 8 so RCS
static uint32_t g15V8C[10] {};   // v8c: 8 chutes (contexto no GuC com espera rebaixada), 9 chutes sem MODE_DONE
static bool g15V8() {static int v=-1;if(v<0)v=checkKernelArgument("-wex-g15-guc70-noskip")?0:1;return v;}
struct G15E4Ctx;
static bool g15V8Ser(const struct G15E4Ctx *e,volatile uint32_t *ring,uint32_t p,uint32_t sz);
static void g15V8RebaseAll(bool kick=false);
// 8b v8d (02/12): registro dos stamps (G15Guc70StampLog, ao vivo): cada envio (valores escritos e esperas de serializacao
// no trecho novo do anel), buracos (valor pulado no indice), perdas (contexto solto/LRCA trocada com trabalho pendente),
// conclusao pela CPU, rebaixamento, chute, recuperacao, envio parado (GuC morto) e chegadas (slot que andou).
static void g15SLAdd(uint32_t kind,uint32_t idx,uint32_t cls,uint32_t val,uint32_t id,uint32_t pid,uint32_t aux);
static void g15SLSubmit(struct G15E4Ctx *e,uint32_t from,uint32_t to,uint32_t cls);
static void g15SLDrop(struct G15E4Ctx *e,bool stamp);
static void g15SLSample();
static void g15SLEmDump();   // v8h6
static bool g15SLOn();
static void g15V8NoSerial();
static void g15V8Skip(struct G15E4Ctx *e,uint32_t h,uint32_t t);
// 8b v8h: fila no host (declaracoes; corpo depois do g15V8Skip)
static uint32_t g15V8HSt[8] {};   // 0 retidos, 1 trechos apensados, 2 soltos pela bomba, 3 soltar-todos, 4 esperas rebaixadas, 5 retidos agora, 6 max, 7 tabela cheia
// 0 self-bypass try, 1 self-coalesce pump, 2 irq wakes, 3 timer wakes, 4 ownSent recorded, 5 reserved, 6 parse-fail clears, 7 fastOn
static uint32_t g15V8hFastSt[8] {};
// 0 enabled, 1 HEAD==TAIL matched, 2 stamps completed on hard-discard, 3 banned-guilty hard-discarded
static uint32_t g15E7HtFixSt[4] {};
static bool g15E7HtFixOn() {static int v=-1;if(v<0){v=checkKernelArgument("-xeguc-no-e7htfix")?0:1;g15E7HtFixSt[0]=static_cast<uint32_t>(v);}return v!=0;}
static bool g15V8hOn();
static bool g15V8hHeld(const struct G15E4Ctx *e);
static uint32_t g15V8hEnd(const struct G15E4Ctx *e);
static bool g15V8hTry(struct G15E4Ctx *e,uint32_t from,uint32_t tail);
static void g15V8hPump();
static void g15V8hReleaseAll();
static void g15V8hDropOne(struct G15E4Ctx *e,bool lrcOk);
static bool g15V8hSerNow;
static void g15E4Run(struct G15E4Ctx *e,uint32_t tail);
static thread_call_t g15V8hCall {};
static void g15V8hFire(thread_call_param_t,thread_call_param_t);
// 8b v7 (02/12, panic de laco 10:48 sem CAT: BCS e RCS em MI_SEMAPHORE_WAIT, um esperando o sinal do outro). Na
// recuperacao completa, antes do reset, por motor (RCS, BCS): IPEHR, ACTHD, RING_CTL, MI_MODE, o contexto no motor
// (RING_START = +0x1024 da imagem), o MI_SEMAPHORE_WAIT no head do anel dele (dados, endereco, operacao) e quem escreve
// esse endereco no trabalho PENDENTE de outro contexto (MI_STORE_DATA_IMM 0x20, MI_FLUSH_DW 0x26, PIPE_CONTROL com
// escrita pos-sync). sig = id | classe << 16 | st << 20 | tipo << 24 (1 SDI, 2 FLUSH_DW, 3 PIPE_CONTROL) | no motor
// << 28 (bit 0 RCS, 1 BCS); 0xFFFFFFFF = ninguem pendente escreve la; hdr 0 = sem MI_SEMAPHORE_WAIT perto do head.
// IORegistry G15Guc70SemW (8 ultimos) e o par RCS/BCS da ultima recuperacao no panic. Chave: -wex-g15-guc70-nosemw.
// v7b: widx = indice de stamp esperado ((adr - base dos stamps do anel, rb+0x28) >> 6; 0xFF = fora), own = indice do
// proprio canal (ch+0x20), slot = valor atual do slot esperado ((em+0x28)[widx]), env = enviado nesse indice
// (em+0xFC+widx*24). widx == own = espera do serializeSubmission do escalonador 4 (o anel espera o trabalho anterior do
// mesmo indice, que e compartilhado entre contextos); widx != own = espera entre motores (waitForSemaphore).
struct G15SemW {uint32_t seq,eng,ipehr,acthd,ctl,mode,head,ctx,pid,hdr,data,alo,ahi,sig,sigpid,sigval,widx,own,slot,env;};
static G15SemW g15SemW[8] {}; static uint32_t g15SemWN {};
static G15SemW g15SemWLast[2] {};
static volatile uint32_t g15E8WakeCheck {};
static uint32_t g15E8Cls[4] {};   // envios por classe GuC (render, video, videoenhance, copia): G15Guc70Cls
static uintptr_t g15E4SelfPid {};
static void *g15E8WsTask {};
static volatile uint64_t g15E8DoneMask {};
struct G15E8Task {void *task; uint32_t pid, n; uint64_t t;};
static G15E8Task g15E8Ban[8] {}, g15E8Strike[16] {};
static uint32_t g15E8BanN {};
static char g15E8BanName[32] {};
static bool g15E8Off() {static int v=-1;if(v<0)v=checkKernelArgument("-wex-g15-guc70-noban")?1:0;return v;}
// Etapa 8b (02/12): so a conclusao de stamps no desregistro (g15E8DropStamp) desligada, o resto da etapa 8 fica
static bool g15E8NoDrop() {static int v=-1;if(v<0)v=checkKernelArgument("-wex-g15-guc70-nodropstamp")?1:0;return v;}
static uint64_t g15E8Now() {uint64_t n=0;absolutetime_to_nanoseconds(mach_absolute_time(),&n);return n;}
// G15 GuC 70 v8h38 (03/12): traco passo a passo do RCS (e do GuC). Cada evento: 0 tempo (us, 32 bits), 1 tipo<<24|id,
// 2 a1, 3 a2, 4 EXECLIST_LO, 5 EXECLIST_HI, 6 RING_HEAD, 7 RING_TAIL|(CSB_PTR&0xFF)<<24, lidos no instante do evento.
// Tipos: 1 envio da Apple (a1 from, a2 tail), 2 retido (a1 from, a2 tail), 3 solto (a1 tail), 4 H2G (a1 acao, a2 dado),
// 5 G2H (a1 acao, a2 dado), 6 espera do fechamento (a1 us). Congela na 1a recuperacao (G15Guc70Trace, + indice).
// -wex-g15-guc70-notrace desliga.
static constexpr uint32_t g15TrN=4096;
static uint32_t g15Tr[g15TrN][8] {}, g15TrF[g15TrN][8] {}; static volatile uint32_t g15TrI {}; static uint32_t g15TrFI {}, g15TrFrozen {};
static void g15Trace(uint32_t ty,uint32_t id,uint32_t a1,uint32_t a2) {
 static int on=-1; if(on<0)on=checkKernelArgument("-wex-g15-guc70-notrace")?0:1;
 if(!on)return;
 const uint32_t k=__atomic_fetch_add(&g15TrI,1,__ATOMIC_RELAXED)%g15TrN; uint32_t *t=g15Tr[k];
 t[0]=static_cast<uint32_t>(g15E8Now()/1000ULL); t[1]=(ty<<24)|(id&0xFFFFFF); t[2]=a1; t[3]=a2;
 if(auto m=g15HangMmio) {
  auto r=[&](uint32_t o){return *reinterpret_cast<volatile uint32_t *>(m+o);};
  t[4]=r(0x2234); t[5]=r(0x2238); t[6]=r(0x2034); t[7]=(r(0x2030)&0xFFFFFF)|((r(0x23A0)&0xFF)<<24);
 } else t[4]=t[5]=t[6]=t[7]=0;
}
static void g15TraceFreeze() {
 if(g15TrFrozen)return; g15TrFrozen=1;
 g15TrFI=g15TrI; memcpy(g15TrF,g15Tr,sizeof(g15Tr));
}
// G15 GuC 70 SLPC (04/12, docs/GUC70-SLPC.md): -wex-g15-guc70-slpc entrega a frequencia da GT ao SLPC do GuC, como o
// driver Intel do Windows (FEATURE 0x0100003E, bit 2 = GUC_CTL_ENABLE_SLPC). So frequencia: o RC6 fica com o host (sem
// SETUP_PC_GUCRC 0x3004). Seguindo o i915 (intel_guc_slpc_enable) e o Xe (xe_guc_pc_start), ABI guc_actions_slpc_abi.h:
// pagina slpc_shared_data (8 KB) no fim do buffer do ADS (GGTT); cabecalho size = 8192; override params a partir do byte
// 192 (bits[8], values[256]): GTPERF ligado, BALANCER e DCC desligados (Gen12.0 < 12.70); H2G 0x3003 com
// SLPC_EVENT(id,argc) = id<<8 | argc: RESET(0) {ggtt, 0}, espera global_state = RUNNING (3); PARAMETER_SET(6): max unslice
// (7) = RP0, ignore efficient freq (28) = 1, min unslice (6) = RPn (caps 0x145998, 50 MHz); QUERY_TASK_STATE(5) uma vez.
// GEN6_PMINTRMSK 0xA168: limpa ARAT_EXPIRED_INTRMSK (bit 9), como intel_guc_pm_intrmsk_enable (-wex-g15-guc70-slpc-noarat
// nao mexe); a cada 1 s, se o bit voltar, limpa de novo e conta. Nada periodico por H2G (MeowXE3 0107). Refeito em toda
// subida do CTB (boot, recarga da Apple, recuperacao da etapa 7). O governador nao grava 0xA008 e o pmNotify nao e trocado.
// debug.g15g70slpc_info / registro G15Guc70Slpc = g15SlpcSt: 0 resets, 1 estado, 2 us ate RUNNING, 3 resp RESET,
// 4 resp max, 5 resp ignore_eff, 6 resp min, 7 erros, 8 RP0 MHz, 9 RPn MHz, 10 task status, 11 task freq (8 bits: max
// unslice, min unslice, max slice, min slice, x 50/3 MHz), 12 PMINTRMSK antes, 13 PMINTRMSK ultimo, 14 rearmes, 15 size lido.
static int g15SlpcOn=-1;
static bool g15Slpc() {if(g15SlpcOn<0)g15SlpcOn=xgArg("-wex-g15-guc70-slpc")?1:0;return g15SlpcOn;}
static volatile uint32_t *g15SlpcVa {}; static uint32_t g15SlpcG {};
static uint32_t g15SlpcSt[16] {};
// GuCRC (04/12, docs/GUC70-SLPC.md "Passo seguinte"): -wex-g15-guc70-gucrc (so junto com -wex-g15-guc70-slpc) passa a
// entrada no RC6 ao firmware, como o Windows (RC_CONTROL 0x00040000) e o i915 (intel_guc_rc_is_wanted = Gen12 + SLPC;
// gen11_rc6_enable sem HW_ENABLE b31 nem EI_MODE b27 com GuCRC). Depois do SLPC: RC_CONTROL 0xA090 &= ~(b31|b27) e
// H2G SETUP_PC_GUCRC 0x3004 {GUCRC_FIRMWARE_CONTROL = 1} (intel_guc_rc.c). O host (Apple, initPMRegisters etc.) pode
// regravar o 0xA090: a cada 1 s, com forcewake, se b31 ou b27 voltar, limpa de novo e conta (escritor ainda nao achado).
// PG_ENABLE 0xA210 nao muda. g15GucRcSt: 0 subidas, 1 resp 0x3004, 2 A090 antes, 3 A090 depois, 4 regravacoes vistas,
// 5 ultimo valor regravado, 6 conferencias, 7 A090 na ultima conferencia.
static int g15GucRcOn=-1;
static bool g15GucRc() {if(g15GucRcOn<0)g15GucRcOn=g15Slpc() && xgArg("-wex-g15-guc70-gucrc")?1:0;return g15GucRcOn;}
static uint32_t g15GucRcSt[8] {};
// Teto de 1200 MHz (04/12): PG_ENABLE 0xA210 = 0 no macOS (render, media e VDBOX sempre ligados) e 0x0007FFFF no
// Windows (com PG_HYST de media 0xA0C4 = 0x19). Suspeita: o pcode conta as unidades ligadas na estimativa de IccMax da
// GT e limita por OTHER (bit 8 do GT_PERF_LIMIT_REASONS). Teste: sudo sysctl -w debug.g15pg=0x7FFFF (o vigia de 1 s grava
// com forcewake e regrava se alguem mudar); -1 = para de mexer (fica o valor atual); -wex-g15-pg liga no boot.
// debug.g15pg_info: alvo, A210 e A0C4 vistos, gravacoes, regravacoes.
// 04/12 B3/B4: com 0x7FFFF (render tambem) 1 ENGINE_FAILURE no RCS em 30 min (recuperado); com 0x7FFFE (render sempre
// ligado) 0 em 30 min e a GT a 1450 do mesmo jeito (o teto vinha do PG de media/VDBOX). -wex-g15-pg grava 0x7FFFE.
static int g15PgWant=-2; static uint32_t g15PgSt[5] {};
static int g15PgGet() {if(g15PgWant==-2)g15PgWant=xgArg("-wex-g15-pg")?0x7FFFE:-1;return g15PgWant;}
static int g15PgSysctl SYSCTL_HANDLER_ARGS {
 (void)arg1;(void)arg2; int v=g15PgGet(); const int e=sysctl_handle_int(oidp,&v,0,req);
 if(e || !req->newptr)return e;
 if(v<-1 || v>0x7FFFF)return EINVAL;
 g15PgWant=v; return 0;
}
SYSCTL_PROC(_debug,OID_AUTO,g15pg,CTLTYPE_INT|CTLFLAG_RW|CTLFLAG_LOCKED,nullptr,0,g15PgSysctl,"I","");
static int g15PgInfoSysctl SYSCTL_HANDLER_ARGS {
 (void)arg1;(void)arg2; char t[200];
 snprintf(t,sizeof(t),"alvo %d | A210 %08x A0C4 %08x | gravacoes %u regravacoes %u voltas %u",g15PgGet(),g15PgSt[0],g15PgSt[1],g15PgSt[2],g15PgSt[3],g15PgSt[4]);
 return sysctl_handle_string(oidp,t,0,req);
}
SYSCTL_PROC(_debug,OID_AUTO,g15pg_info,CTLTYPE_STRING|CTLFLAG_RD|CTLFLAG_LOCKED,nullptr,0,g15PgInfoSysctl,"A","");
static uint32_t g15Ct70Send(const uint32_t *a,uint32_t n,uint32_t *resp,uint32_t &us);
static void g15SlpcFlush() {
 for(uint32_t o=0;o<0x2000/4;o+=16)g15Clf(g15SlpcVa+o);
 __asm__ volatile("mfence":::"memory");
}
static uint32_t g15SlpcEvent(uint32_t ev,uint32_t d1,uint32_t d2) {
 const uint32_t a[4] {0x3003,(ev<<8)|2,d1,d2}; uint32_t resp[4] {},us=0;
 g15Trace(4,a[1],0x3003,d1);
 const uint32_t r=g15Ct70Send(a,4,resp,us);
 if((r>>28)!=0xF)++g15SlpcSt[7];
 return r;
}
static void g15SlpcStart(volatile uint8_t *m) {
 auto p=g15SlpcVa; auto &s=g15SlpcSt;
 if(!p || !g15SlpcG || !m){++s[7];return;}
 auto r=[&](uint32_t o){return *reinterpret_cast<volatile uint32_t *>(m+o);};
 ++s[0];
 for(uint32_t i=0;i<0x2000/4;++i)p[i]=0;
 p[0]=0x2000;                                                         // header.size = sizeof(slpc_shared_data)
 auto set=[&](uint32_t id,uint32_t v){p[48+(id>>5)]|=1U<<(id&31);p[56+id]=v;};
 set(0,1); set(1,0);                                                  // TASK_ENABLE_GTPERF
 set(3,1); set(2,0);                                                  // TASK_DISABLE_BALANCER
 set(5,1); set(4,0);                                                  // TASK_DISABLE_DCC
 g15SlpcFlush();
 s[3]=g15SlpcEvent(0,g15SlpcG,0);                                     // SLPC_EVENT_RESET
 if((s[3]>>28)!=0xF)return;
 uint32_t us=0;
 for(;us<100000;us+=20){g15Clf(p);__asm__ volatile("mfence":::"memory");if(p[1]==3)break;IODelay(20);}
 s[1]=p[1]; s[2]=us; s[15]=p[0];
 if(p[1]!=3){++s[7];return;}
 const uint32_t caps=r(0x145998), lo=(caps>>16)&255, hi=caps&255;
 if(lo && lo<=hi && hi<=85) {
  s[8]=hi*50; s[9]=lo*50;
  s[4]=g15SlpcEvent(6,7,s[8]);                                        // GLOBAL_MAX_GT_UNSLICE_FREQ_MHZ = RP0
  s[5]=g15SlpcEvent(6,28,1);                                          // IGNORE_EFFICIENT_FREQUENCY
  s[6]=g15SlpcEvent(6,6,s[9]);                                        // GLOBAL_MIN_GT_UNSLICE_FREQ_MHZ = RPn
 } else ++s[7];
 if((g15SlpcEvent(5,g15SlpcG,0)>>28)==0xF) {                          // QUERY_TASK_STATE (uma vez)
  g15SlpcFlush(); s[10]=p[32]; s[11]=p[33];
 }
 if(!checkKernelArgument("-wex-g15-guc70-slpc-noarat")) {
  *reinterpret_cast<volatile uint32_t *>(m+0xA188)=0x00200020;
  for(int i=0;i<500 && !(r(0x130044)&0x20);++i)IODelay(10);
  const uint32_t v=r(0xA168); s[12]=v;
  *reinterpret_cast<volatile uint32_t *>(m+0xA168)=v&~0x200U; s[13]=r(0xA168);
  *reinterpret_cast<volatile uint32_t *>(m+0xA188)=0x00200000;
 }
 if(g15GucRc()) {   // GuCRC: RC6 pelo firmware
  auto &g=g15GucRcSt; ++g[0];
  *reinterpret_cast<volatile uint32_t *>(m+0xA188)=0x00200020;
  for(int i=0;i<500 && !(r(0x130044)&0x20);++i)IODelay(10);
  const uint32_t v=r(0xA090); g[2]=v;
  *reinterpret_cast<volatile uint32_t *>(m+0xA090)=v&~0x88000000U; g[3]=r(0xA090);
  *reinterpret_cast<volatile uint32_t *>(m+0xA188)=0x00200000;
  const uint32_t a[2] {0x3004,1}; uint32_t resp[4] {},us=0;
  g15Trace(4,1,0x3004,1);
  g[1]=g15Ct70Send(a,2,resp,us);
  if((g[1]>>28)!=0xF)++s[7];
 }
}
static int g15SlpcSysctl SYSCTL_HANDLER_ARGS {
 (void)arg1;(void)arg2;
 auto &s=g15SlpcSt; uint32_t st=s[1], tf=s[11];
 if(g15SlpcVa){g15Clf(g15SlpcVa);__asm__ volatile("mfence":::"memory");st=g15SlpcVa[1];}
 static const char *nm[6] {"NOT_RUNNING","INITIALIZING","RESETTING","RUNNING","SHUTTING_DOWN","ERROR"};
 char t[640];
 snprintf(t,sizeof(t),"on %d | resets %u | estado %u %s | us %u | size %u | resp reset %08x max %08x ieff %08x min %08x | "
  "erros %u | rp0 %u rpn %u | task %08x freq max %u min %u MHz | pmintrmsk %08x -> %08x rearmes %u | "
  "gucrc %d subidas %u resp %08x a090 %08x -> %08x regravado %u (ult %08x) conf %u agora %08x",
  g15Slpc()?1:0,s[0],st,st<6?nm[st]:"?",s[2],s[15],s[3],s[4],s[5],s[6],s[7],s[8],s[9],s[10],(tf&0xFF)*50/3,((tf>>8)&0xFF)*50/3,
  s[12],s[13],s[14],g15GucRc()?1:0,g15GucRcSt[0],g15GucRcSt[1],g15GucRcSt[2],g15GucRcSt[3],g15GucRcSt[4],g15GucRcSt[5],
  g15GucRcSt[6],g15GucRcSt[7]);
 return sysctl_handle_string(oidp,t,0,req);
}
SYSCTL_PROC(_debug,OID_AUTO,g15g70slpc_info,CTLTYPE_STRING|CTLFLAG_RD|CTLFLAG_LOCKED,nullptr,0,g15SlpcSysctl,"A","");
// Etapa 8b: registro por CAT error (G15Guc70Cat = 8 entradas de 20 dw, a mais nova em k%8; dw 0 do bloco extra = total).
// No G2H (so MMIO): 0 id GuC, 1 RING_FAULT 0xCEC4 (b0 valido, b2:1 tipo 0 PTE/1 PDE/2 PDP/3 PML4, b10:3 fonte, b14:12
// classe), 2 FAULT_TLB_DATA0 0xCEB8 (VA>>12), 3 DATA1 0xCEBC (b3:0 VA 47:44, b4 GGTT), 4 ACTHD, 5 ACTHD_UDW, 6 BBADDR,
// 7 BBADDR_UDW, 8 IPEHR, 9 INSTDONE, 10 ms desde o boot; o valido do 0xCEC4 e limpo (cada CAT com o endereco dele; i915
// gen8_clear_error_registers). Na recuperacao (sob g15E4Lock): 11 pid, 12 RING_START da imagem, 13 1o MI_BATCH_BUFFER_START
// pendente (baixo), 14 alto | n de BB_START << 16, 15 onde cai a VA: 1 no batch pendente (+1 MB), 2 no BBADDR do motor
// (+1 MB), 3 no anel (GGTT), 0 nenhum, 0xFF contexto sumido; 16/17 PDP0 (PML4) da imagem (baixo, alto), 18 RING_START
// do motor no G2H (contexto que estava no motor), 19 reservado.
static uint32_t g15E8CatLog[8*20+4] {};
static volatile uint32_t g15E8CatN {}, g15E8CatDone {};
// 8b captura (02/12): estado do motor salvo pelo PROPRIO GuC antes do reset (i915 intel_guc_capture). As listas de
// registradores ficam no ADS (capture_global/class/instance, g15Ads70Build); a saida vai para a secao de captura do log
// do GuC (log: pagina de estados | debug 64K | crash 8K | captura 1M; estado da captura = 3o guc_log_buffer_state, 9 u32)
// e o GuC avisa com o G2H 0x8002 (STATE_CAPTURE_NOTIFICATION). Aqui: copia o que foi escrito (read_ptr..write_ptr, ate
// 16 KB, o mais recente) e avanca o read_ptr. G15Guc70Capture = [avisos, bytes, status, read, write, size, 2 livres] +
// dados crus (decodificar com tools/macos-guc70-captura.py). -wex-g15-guc70-nocapture deixa as listas nulas.
static uint32_t g15CapHdr[8] {}; static uint8_t g15CapBuf[16384]; static uint32_t g15CapLen {};
static void g15CapGrab(uint32_t status) {
 auto lg=g15Guc70LogVa; if(!lg)return;
 auto st=lg+18;   // 3o estado (captura)
 for(int i=0;i<9;i+=16)g15Clf(st+i); g15Clf(st); g15Clf(st+8); __asm__ volatile("mfence":::"memory");
 const uint32_t rd=st[2], wr=st[3], sz=st[4]?st[4]:0x100000;
 g15CapHdr[2]=status; g15CapHdr[3]=rd; g15CapHdr[4]=wr; g15CapHdr[5]=sz;
 if(rd==wr || rd>=sz || wr>sz)return;
 auto sec=reinterpret_cast<volatile uint8_t *>(lg)+0x1000+0x10000+0x2000;
 const uint32_t n=(wr+sz-rd)%sz; const uint32_t take=n<sizeof(g15CapBuf)?n:static_cast<uint32_t>(sizeof(g15CapBuf));
 const uint32_t from=(wr+sz-take)%sz;
 for(uint32_t i=0;i<take;i+=64)g15Clf(sec+((from+i)%sz));
 __asm__ volatile("mfence":::"memory");
 for(uint32_t i=0;i<take;++i)g15CapBuf[i]=sec[(from+i)%sz];
 g15CapLen=take; ++g15CapHdr[0]; g15CapHdr[1]=take;
 st[2]=wr; g15Clf(st); __asm__ volatile("mfence":::"memory");
}
static void g15Ct70OnEvent(const uint32_t *msg) {
 const uint32_t a=msg[0]&0xFFFF; auto &e=g15E4Ev; ++e[0];
 g15Trace(5,msg[1],a,msg[2]);   // v8h38
 if(g15SLOn() && (a==0x1002 || a==0x4600 || a==0x1008 || a==0x1009))   // v8e: resposta do GuC no mapa
  g15SLAdd(a==0x1002?15:a==0x4600?16:a==0x1008?17:18,0xFF,a==0x1009?msg[1]:0,0,a==0x1009?msg[2]:msg[1],0,a==0x1002?msg[2]:a==0x1009?msg[3]:0);
 if(a==0x1002){++e[1];if(msg[2]==1){++e[13];__atomic_sub_fetch(&g15E5PendOn,1,__ATOMIC_RELAXED);}else ++e[14];}
 else if(a==0x4600)++e[2];
 else if(a==0x8002)g15CapGrab(msg[1]);   // captura do GuC (status: 0 ok, 1 sem espaco)
 else if(a==0x1008) {
  ++e[3];e[10]=msg[1]; ++g15E7[5]; g15E7[6]=msg[1];
  if(!g15E7HangPanic()){const uint32_t k=__atomic_fetch_add(&g15E7RstN,1,__ATOMIC_RELAXED);if(k<16)g15E7RstQ[k]=msg[1];g15E7Kick(0,0);}
 }
 else if(a==0x1009) {
  ++e[4];e[11]=msg[1];e[12]=msg[2];g15E6[11]=msg[3]; ++g15E7[7]; g15E7[8]=(msg[1]<<8)|(msg[2]&0xFF); g15E7[9]=msg[3];
  // Etapa 6 v2: o reset do motor falhou no GuC (payload: classe, instancia, motivo; i915 intel_guc_engine_failure_process_msg).
  // Etapa 7: o GuC fica em laco morto depois disso (comentario do i915 no reset_fail_worker_func): nenhum H2G ate a recarga.
  if(g15E7HangPanic())g15E4Panic("ENGINE_FAILURE do GuC (classe, instancia, motivo)",msg[1],msg[2],msg[3]);
  // etapa 8: estado do motor que o GuC nao conseguiu resetar (RESET_CTL sem READY_TO_RESET? semaforo? CAT?)
  if(auto m=g15HangMmio) {
   static const uint32_t eb[4] {0x2000,0x1C0000,0x1C8000,0x22000};   // classe GuC -> base do motor
   const uint32_t b=eb[msg[1]&3]; auto r=[&](uint32_t o){return *reinterpret_cast<volatile uint32_t *>(m+o);};
   g15E8[8]=msg[1]; g15E8[9]=r(b+0x68); g15E8[10]=r(b+0xD0); g15E8[11]=r(b+0x3C); g15E8[12]=r(b+0x74); g15E8[13]=r(b+0x9C);
   g15E8[14]=r(0xCEC4);
  }
  static const uint8_t bit[4] {0,2,3,1};   // classe GuC (render, video, videoenhance, copia) -> motor (RCS, BCS, VCS, VECS)
  g15E7Dead=1; __atomic_or_fetch(&g15E7Want,1U<<(msg[1]<4?bit[msg[1]]:0),__ATOMIC_RELAXED); g15E7Kick(0,1);
 }
 else if(a==0x6000) {
  ++g15E7[0]; g15E7[1]=msg[1];
  if(auto m=g15HangMmio){auto r=[&](uint32_t o){return *reinterpret_cast<volatile uint32_t *>(m+o);};g15E7[2]=r(0xCEC4);g15E7[3]=r(0xCEB8);g15E7[4]=r(0xCEBC);
   // etapa 8b: registro do CAT (ver g15E8CatLog)
   const uint32_t ck=__atomic_fetch_add(&g15E8CatN,1,__ATOMIC_RELAXED); uint32_t *c=&g15E8CatLog[(ck%8)*20];
   static const uint32_t cb[4] {0x2000,0x1C0000,0x1C8000,0x22000};   // classe da falha -> base do motor
   const uint32_t f=g15E7[2], b=cb[(f>>12)&3];
   c[0]=msg[1]; c[1]=f; c[2]=g15E7[3]; c[3]=g15E7[4]; c[4]=r(b+0x74); c[5]=r(b+0x5C); c[6]=r(b+0x140); c[7]=r(b+0x168);
   c[8]=r(b+0x68); c[9]=r(b+0x6C); c[10]=static_cast<uint32_t>(g15E8Now()/1000000ULL); c[11]=c[12]=c[13]=c[14]=0; c[15]=0xFE;
   c[16]=c[17]=c[19]=0; c[18]=r(b+0x38);
   g15E8CatLog[8*20]=ck+1;
   if(f&1)*reinterpret_cast<volatile uint32_t *>(m+0xCEC4)=f&~1U;
  }
  const uint32_t k=__atomic_fetch_add(&g15E7CatN,1,__ATOMIC_RELAXED); g15E7Cat[k%4]=msg[1];
  if(!g15E7HangPanic())g15E7Kick(1000,2);
 }
 else if(a==0x8003)++e[8];                                      // log do GuC pela metade: sem copia (nao ha leitor)
 else if(a==0x8002 || a==0x8004 || a==0x8005){++e[9];e[15]=msg[0];if(a!=0x8002)++g15E7[30];}
 else {++e[5];e[6]=msg[0];e[7]=msg[1];}
 if(a==g15Ct70Want[0] && msg[1]==g15Ct70Want[1] && (g15Ct70Want[3]==~0U || msg[2]==g15Ct70Want[3]))g15Ct70Want[2]=1;
}
static uint32_t g15GucMmioSend(const uint32_t *q,uint32_t len,uint32_t &us) {
 auto m=g15HangMmio; uint32_t h=0; us=0;
 auto r=[&](uint32_t a){return *reinterpret_cast<volatile uint32_t *>(m+a);};
 auto w=[&](uint32_t a,uint32_t v){*reinterpret_cast<volatile uint32_t *>(m+a)=v;};
 for(int tries=0;tries<4;++tries) {
  for(uint32_t i=0;i<len;++i)w(0x190240+4*i,q[i]);
  (void)r(0x190240+4*(len-1)); w(0x1901F0,1);
  for(;us<200000;us+=5){h=r(0x190240);if((h>>31) && ((h>>28)&7)!=3)break;IODelay(5);}
  if(!(h>>31) || ((h>>28)&7)!=5)return h;   // 5 = NO_RESPONSE_RETRY: reenvia
 }
 return h;
}
static uint32_t g15Ct70Send(const uint32_t *a,uint32_t n,uint32_t *resp,uint32_t &us);
// Sobe o CTB 70 (mesma sequencia da etapa 2): SELF_CFG G2H/H2G por MMIO e CONTROL_CTB enable. Zera os descritores.
static bool g15Ct70Up() {
 auto m=g15HangMmio; auto c=g15Guc70CtbVa; auto &u=g15Ct70Up_;
 if(!m || !c)return false;
 auto r=[&](uint32_t a){return *reinterpret_cast<volatile uint32_t *>(m+a);};
 // Etapa 5: forcewake GT so em volta do envio MMIO (SOFT_SCRATCH), num bit proprio (5) para nao mexer no da Apple;
 // o CTB e a campainha 0x1901F0 nao precisam (como o xe). -wex-g15-guc70-fwpreso volta ao bit 0 preso da etapa 4.
 const bool fwKeep=checkKernelArgument("-wex-g15-guc70-fwpreso");
 const uint32_t fwBit=fwKeep?1U:0x20U;
 *reinterpret_cast<volatile uint32_t *>(m+0xA188)=(fwBit<<16)|fwBit;
 uint32_t fw=0; for(int i=0;i<1000 && !((fw=r(0x130044))&fwBit);++i)IODelay(10);
 u[1]=fw;
 for(int i=0;i<0x6000/4;++i)c[i]=0;
 for(int i=0;i<0x6000/4;i+=16)g15Clf(c+i);
 __asm__ volatile("mfence":::"memory");
 g15Ct70Tail=g15Ct70Head=0;
 const uint32_t g=g15Guc70CtbG, dH=g, dG=g+0x800, bH=g+0x1000, bG=g+0x2000;
 struct {uint16_t key,len;uint32_t v;} cfg[] {{0x0906,2,dG},{0x0905,2,bG},{0x0907,1,0x4000},{0x0903,2,dH},{0x0902,2,bH},{0x0904,1,0x1000}};
 bool ok=true; uint32_t tot=0,us=0;
 for(int i=0;i<6 && ok;++i) {
  const uint32_t q[4] {0x0508,(static_cast<uint32_t>(cfg[i].key)<<16)|cfg[i].len,cfg[i].v,0};
  u[2+i]=g15GucMmioSend(q,4,us); tot+=us; ok=u[2+i]==0xF0000001U;
 }
 if(ok){const uint32_t q[2] {0x4509,1};u[8]=g15GucMmioSend(q,2,us);tot+=us;ok=u[8]==0xF0000000U;}
 u[9]=tot; u[0]=ok;
 // Etapa 5 v3 (29/11, panic 12:27: RCS parado em MI_SEMAPHORE_WAIT, IPEHR 0e009002, sob carga): como o
 // guc_route_semaphores do i915 (intel_guc_submission_enable, Gen12+), as interrupcoes de espera em semaforo vao ao GuC
 // (GEN12_GUC_SEM_INTR_ENABLES 0xC71C = ROUTE_TO_GUC | ENABLE_ALL), que tira do motor o contexto bloqueado e agenda os
 // outros. Sem isso o contexto que espera segura o motor. -wex-g15-guc70-nosem desliga.
 if(ok && !checkKernelArgument("-wex-g15-guc70-nosem")) {
  *reinterpret_cast<volatile uint32_t *>(m+0xC71C)=0x800000FFU;
  g15Ct70Sem=r(0xC71C);
 }
 IORegistryEntry::getRegistryRoot()->setProperty("G15Guc70Sem",g15Ct70Sem,32);
 if(!fwKeep)*reinterpret_cast<volatile uint32_t *>(m+0xA188)=fwBit<<16;   // solta o forcewake
 IORegistryEntry::getRegistryRoot()->setProperty("G15Ct70Up",u,sizeof(g15Ct70Up_));
 // Etapa 6: politica global de agendamento como o i915 (guc_init_global_schedule_policy, submissao 1.1+):
 // UPDATE_SCHEDULING_POLICIES_KLV com RENDER_COMPUTE_YIELD {100 ms, 50 %}. Resposta esperada: sucesso com data0 = 1 KLV
 // (0xF0000001); so registra. -wex-g15-guc70-nopolicy nao manda.
 if(ok && !checkKernelArgument("-wex-g15-guc70-nopolicy")) {
  const uint32_t a[4] {0x0509,(0x1001U<<16)|2,100,50}; uint32_t resp[4] {},us2=0;
  g15E6[8]=g15Ct70Send(a,4,resp,us2); g15E6[9]=us2;
  IORegistryEntry::getRegistryRoot()->setProperty("G15Guc70E6",g15E6,sizeof(g15E6));
 }
 if(ok && g15Slpc()) {   // SLPC (04/12): RESET + limites a cada subida do CTB, antes do 1o REGISTER
  g15SlpcStart(m);
  IORegistryEntry::getRegistryRoot()->setProperty("G15Guc70Slpc",g15SlpcSt,sizeof(g15SlpcSt));
 }
 return ok;
}
// Etapa 5: flush so das linhas do anel usadas (antes: o buffer inteiro a cada volta da espera = 320 clflush/10 us).
static void g15ClfRing(volatile uint32_t *b,uint32_t from,uint32_t n,uint32_t SZ) {
 const uint32_t lines=((from&15U)+n+15U)/16U;
 for(uint32_t j=0;j<lines && j<=SZ/16;++j)g15Clf(b+(((from&~15U)+16U*j)%SZ));
 __asm__ volatile("mfence":::"memory");
}
__attribute__((noreturn,noinline)) static void g15E4Panic(const char *what,uint32_t v0,uint32_t v1,uint32_t v2);
// Etapa 5: o leitor roda tambem na interrupcao (handleSoftwareGuCToHostInterrupt), entao a resposta de um REQUEST vai para
// um slot global (fence pendente) em vez de so para quem chamou. FAST_REQUEST: o GuC so responde em erro
// (RESPONSE_FAILURE com o fence) -> panic de diagnostico com a acao registrada no envio.
static IOLock *g15Ct70RxLock {};
static volatile uint32_t g15Ct70PendFence {0x10000}, g15Ct70RespFence {0x10000};
static uint32_t g15Ct70RespDw[4] {}, g15Ct70RespN {};
static uint32_t g15Ct70FastLog[32][3] {}, g15Ct70FastN {};   // fence, hxg0, dw1 dos ultimos FAST_REQUEST
static uint32_t g15Ct70Rx[6] {};   // leituras com mensagem, mensagens, respostas sem dono, status G2H, maior lote, -
// Le o G2H (descritor +0x800: head, tail, status; buffer +0x2000, 4096 dw). Mensagem = cabecalho CT (fence 31:16,
// num_dwords 7:0) + HXG. Eventos (tipo 1) vao para g15Ct70Ev/OnEvent; resposta ao REQUEST pendente vai para o slot.
// Devolve true se o slot tem a resposta do fence pedido (copiada para resp).
static bool g15Ct70Recv(uint32_t fence,uint32_t *resp,uint32_t &rn) {
 auto c=g15Guc70CtbVa; volatile uint32_t *d=c+0x800/4, *b=c+0x2000/4; constexpr uint32_t SZ=0x4000/4;
 if(g15Ct70RxLock)IOLockLock(g15Ct70RxLock);
 g15Clf(d); __asm__ volatile("mfence":::"memory");
 const uint32_t t=d[1];
 if(d[2])g15Ct70Rx[3]=d[2];
 if(t!=g15Ct70Head && t<SZ) {
  uint32_t h=g15Ct70Head, nm=0;
  g15ClfRing(b,h,(t+SZ-h)%SZ,SZ);
  while(h!=t) {
   const uint32_t hdr=b[h], n=hdr&0xFF, f=hdr>>16; uint32_t msg[8] {};
   for(uint32_t i=0;i<n && i<8;++i)msg[i]=b[(h+1+i)%SZ];
   const uint32_t ty=(msg[0]>>28)&7; ++nm;
   if(ty==1){const uint32_t k=g15Ct70EvN++;if(k<8){g15Ct70Ev[k][0]=msg[0];g15Ct70Ev[k][1]=msg[1];g15Ct70Ev[k][2]=msg[2];}g15Ct70OnEvent(msg);}
   else if(f==g15Ct70PendFence){g15Ct70RespN=n;for(uint32_t i=0;i<4;++i)g15Ct70RespDw[i]=msg[i];g15Ct70PendFence=0x10000;
    __asm__ volatile("":::"memory"); g15Ct70RespFence=f;}
   else if(ty==6) {   // RESPONSE_FAILURE de um FAST_REQUEST
    uint32_t act=0,id=0; for(uint32_t k=0;k<32;++k)if(g15Ct70FastLog[k][0]==f){act=g15Ct70FastLog[k][1];id=g15Ct70FastLog[k][2];}
    g15E4Panic("FAST_REQUEST falhou (fence|acao, id, resposta)",(f<<16)|(act&0xFFFF),id,msg[0]);
   }
   else ++g15Ct70Rx[2];
   h=(h+1+n)%SZ;
  }
  g15Ct70Head=h; g15Clf(d); __asm__ volatile("mfence":::"memory"); d[0]=h; g15Clf(d); __asm__ volatile("mfence":::"memory");
  ++g15Ct70Rx[0]; g15Ct70Rx[1]+=nm; if(nm>g15Ct70Rx[4])g15Ct70Rx[4]=nm;
 }
 bool got=false;
 if(fence<0x10000 && g15Ct70RespFence==fence) {
  rn=g15Ct70RespN; if(resp)for(uint32_t i=0;i<4;++i)resp[i]=g15Ct70RespDw[i];
  g15Ct70RespFence=0x10000; got=true;
 }
 if(g15Ct70RxLock)IOLockUnlock(g15Ct70RxLock);
 return got;
}
// Poe uma mensagem HXG (tipo 0 REQUEST ou 2 FAST_REQUEST) no H2G (descritor +0: head do GuC, tail nosso, status; buffer
// +0x1000, 1024 dw) com creditos (espaco = head - tail - 1) e toca a campainha. waitUs = quanto esperar por espaco
// (lendo o G2H enquanto isso). Devolve o fence ou 0x10001 sem espaco.
static uint32_t g15Ct70Put(const uint32_t *a,uint32_t n,uint32_t type,uint32_t waitUs) {
 auto c=g15Guc70CtbVa; volatile uint32_t *d=c, *b=c+0x1000/4; constexpr uint32_t SZ=0x1000/4;
 const uint32_t t0=g15Ct70Tail;
 for(uint32_t us=0;;us+=10) {
  g15Clf(d); __asm__ volatile("mfence":::"memory");
  if(((d[0]+SZ-t0-1)%SZ)>=n+1)break;
  if(us>=waitUs)return 0x10001;
  if(g15E7Dead)return 0x10002;   // etapa 7: GuC parado, o H2G nao anda ate a recarga
  uint32_t dummy[4],rn=0; g15Ct70Recv(0x10000,dummy,rn); IODelay(10);
 }
 const uint32_t fence=(++g15Ct70Fence)&0xFFFF;
 if(!type){g15Ct70RespFence=0x10000;g15Ct70PendFence=fence;}
 b[t0]=(fence<<16)|n;
 for(uint32_t i=0;i<n;++i)b[(t0+1+i)%SZ]=i?a[i]:((a[0]&0x0FFFFFFFU)|(type<<28));   // origem host (bit 31 = 0)
 g15ClfRing(b,t0,n+1,SZ);
 g15Ct70Tail=(t0+1+n)%SZ; d[1]=g15Ct70Tail; g15Clf(d); __asm__ volatile("mfence":::"memory");
 *reinterpret_cast<volatile uint32_t *>(g15HangMmio+0x1901F0)=1;
 return fence;
}
// Envia um REQUEST e espera a resposta com o mesmo fence. a[0] = acao|data0<<16, a[1..] = payload.
// Devolve o dw0 HXG da resposta (0xF... = sucesso, 0xE... = falha) ou 1 sem espaco, 2 timeout.
static uint32_t g15Ct70Send(const uint32_t *a,uint32_t n,uint32_t *resp,uint32_t &us) {
 const uint32_t fence=g15Ct70Put(a,n,0,0);
 us=0;
 if(fence>=0x10000)return 1;
 uint32_t rn=0;
 for(;us<1000000;us+=10){if(g15Ct70Recv(fence,resp,rn))return resp[0];IODelay(10);}
 return 2;
}
static bool g15E8ReloadBegin(uint32_t k);
static void g15E8ReloadEnd(bool again);
static uint64_t g15E3RegCtb(void *) {
 const uint32_t k=__atomic_add_fetch(&g15E3Seen[0],1,__ATOMIC_RELAXED);
 // Etapa 8 v4 (01/12 18:29: depois do repouso pela tampa com o YouTube tocando, hangs em sequencia (ctx 6 do WindowServer
 // em semaforo, depois 31, 105, 107) e o WindowServer morto 2x pelo watchdog): a Apple recarrega o GuC no despertar
 // (loadGuCBinary + este registerCommandTransportBuffers), o GuC volta sem nenhum contexto registrado e a nossa tabela os
 // dava como registrados/ligados (so SCHED_CONTEXT para ids que o GuC nao conhece). Da 2a chamada em diante: fences e
 // MODE_SET pendentes zerados antes do CTB novo e, depois, todos os contextos re-registrados (g15E8Resync).
 const bool again=g15E8ReloadBegin(k);
 if(!g15Ct70Up()) {
  auto &u=g15Ct70Up_;
  panic("G15 GuC70 etapa3: CTB 70 nao subiu (fwack %x selfcfg %08x %08x %08x %08x %08x %08x ctl %08x) c000=%08x",
   u[1],u[2],u[3],u[4],u[5],u[6],u[7],u[8],g15HangMmio?*reinterpret_cast<volatile uint32_t *>(g15HangMmio+0xC000):0);
 }
 g15E8ReloadEnd(again);
 return 1;   // a Apple guarda o objeto CTB dela, mas todo envio passa pelo stub abaixo
}
static uint64_t g15E3Action(void *,const uint32_t *a,uint32_t n,int,uint32_t *resp) {
 __atomic_add_fetch(&g15E3Seen[1],1,__ATOMIC_RELAXED);
 const uint32_t k=__atomic_fetch_add(&g15E3ActN,1,__ATOMIC_RELAXED);
 if(k<12 && a){g15E3Act[k][0]=a[0];g15E3Act[k][1]=n>1?a[1]:0;}
 if(resp)*resp=0;
 return 1;
}
// G15 GuC 70 v8h24 (03/12): hwlrca com CTX_DESC_FORCE_RESTORE (bit 2), como o i915 (lrc_update_regs devolve
// lrc_descriptor | CTX_DESC_FORCE_RESTORE e guc_lrc_desc_v70 usa ce->lrc.lrca). Sem lite restore: o vol14 do TGL tem trava do CS
// na transicao ativo->ocioso com lite restore pendente + preempcao para outro contexto. -wex-g15-guc70-nofr tira.
static int g15ForceRestore=-1; static uint32_t g15FrN=0;
static inline uint32_t g15HwLrca(uint32_t d0) {
 if(g15ForceRestore<0)g15ForceRestore=checkKernelArgument("-wex-g15-guc70-nofr")?0:1;
 if(!g15ForceRestore)return d0;
 __atomic_add_fetch(&g15FrN,1,__ATOMIC_RELAXED); return d0|4U;
}
// 1o submitWorkItem(this, ukId, SGfxContextDescriptor&, IGHwCsType, r8, r9, tail): descritor dw0 = LRCA GGTT | flags
// (o hwlrca do i915 tambem e o dw baixo do descritor), dw1 bits 31:29 = classe do HW. Classe GuC pela tabela da Apple
// (getUkEngineClassForHwCsType: RCS 0, CCS 4, BCS 3, VCS 1, ?, VECS 2). Mascara logica 1 (instancia 0 de cada classe).
__attribute__((noreturn,noinline)) static void g15E3Submit(void *,uint32_t uk,const uint32_t *desc,uint32_t cs,uint32_t r8,uint32_t r9,uint32_t tail) {
 __atomic_add_fetch(&g15E3Seen[2],1,__ATOMIC_RELAXED);
 static const uint32_t cls[6] {0,4,3,1,5,2};
 const uint32_t d0=desc[0], d1=desc[1], gc=(cs&0xFF)<6?cls[cs&0xFF]:5, id=0x10;
 auto m=g15HangMmio; auto c=g15Guc70CtbVa;
 auto r=[&](uint32_t a){return m?*reinterpret_cast<volatile uint32_t *>(m+a):0xDEADBEEFU;};
 const uint32_t s0=r(0xC000);
 uint32_t rr[4] {}, rp[4] {}, rd[4] {}, sr=0, sp=0, sd=0, ur=0, up=0, ud=0, ue=0, evAt=0;
 const uint32_t reg[12] {0x4502,1,id,gc,1,0,0,0,0,0,g15HwLrca(d0),0};   // REGISTER_CONTEXT: flags KMD, idx, classe, mascara, wq 0, hwlrca
 sr=g15Ct70Send(reg,12,rr,ur);
 // politicas do i915 (guc_context_policy_init_v70): prioridade KMD_NORMAL 2, quantum 1 ms, preempcao 640 ms, slpc 0
 uint32_t pol[10] {0x100B,id,(0x2003U<<16)|1,2,(0x2001U<<16)|1,g15E6Pol(0),(0x2002U<<16)|1,g15E6Pol(1),(0x2005U<<16)|1,0};
 if((sr>>28)==0xF)sp=g15Ct70Send(pol,10,rp,up);
 const uint32_t der[2] {0x4503,id};
 if((sr>>28)==0xF) {
  sd=g15Ct70Send(der,2,rd,ud);
  // G2H DEREGISTER_CONTEXT_DONE (evento 0x4600, dw1 = id)
  for(ue=0;ue<1000000;ue+=10) {
   for(uint32_t k=0;k<g15Ct70EvN && k<8;++k)if((g15Ct70Ev[k][0]&0xFFFF)==0x4600 && g15Ct70Ev[k][1]==id){evAt=k+1;break;}
   if(evAt)break;
   uint32_t dummy[4],rn=0; g15Ct70Recv(0x10000,dummy,rn); IODelay(10);
  }
 }
 g15Clf(c); g15Clf(c+0x800/4); __asm__ volatile("mfence":::"memory");
 const uint32_t hH=c[0],hT=c[1],hS=c[2],gH=c[0x200],gT=c[0x201],gS=c[0x202];
 const bool good=(sr>>28)==0xF && (sd>>28)==0xF && evAt;
 uint32_t rec[24] {good,d0,d1,cs,gc,uk,tail,sr,sp,sd,evAt,ur,up,ud,ue,hH,hT,hS,gH,gT,gS,g15E3ActN,s0,r(0xC000)};
 IORegistryEntry::getRegistryRoot()->setProperty("G15Guc70Ctx",rec,sizeof(rec));
 static char msg[1400];
 auto &a=g15E3Act; auto &e=g15Ct70Ev; auto &u=g15Ct70Up_;
 snprintf(msg,sizeof(msg),"G15 GuC70 etapa3: ctx %s | lrc desc %08x:%08x cs %u classe %u uk %u tail %x r8 %x r9 %x | "
  "reg %08x %08x (us %u) pol %08x %08x (us %u) dereg %08x (us %u) done %s ev#%u (us %u) | ev %08x %08x, %08x %08x, %08x %08x n %u | "
  "descH h %x t %x st %x descG h %x t %x st %x | ctbup %x (us %u) | apple33 n %u: %x:%x %x:%x %x:%x %x:%x %x:%x %x:%x | "
  "vistos regctb %u acoes %u submit %u | c000 %08x -> %08x",
  good?"OK":"FALHOU",d0,d1,cs,gc,uk,tail,r8,r9,rr[0],rr[1],ur,rp[0],rp[1],up,sd,ud,evAt?"sim":"NAO",evAt,ue,
  e[0][0],e[0][1],e[1][0],e[1][1],e[2][0],e[2][1],g15Ct70EvN,hH,hT,hS,gH,gT,gS,u[0],u[9],g15E3ActN,
  a[0][0],a[0][1],a[1][0],a[1][1],a[2][0],a[2][1],a[3][0],a[3][1],a[4][0],a[4][1],a[5][0],a[5][1],
  g15E3Seen[0],g15E3Seen[1],g15E3Seen[2],s0,r(0xC000));
 panic("%s",msg);
}
// Etapa 4 do GuC 70: envio definitivo. submitWorkItem(this, uk, SGfxContextDescriptor&, csType, r8, r9, tail) vem so do
// IGScheduler4::push com desc = hc+0x89 (hc = IGHardwareContext). tail em bytes (o addItem da Apple poe tail<<15 = qwords
// <<18 no WQ 33). Por hc: id GuC proprio (tabela por hc, ids 1..4095 num bitmap), REGISTER_CONTEXT + politicas no 1o
// envio, tail na imagem da LRC (+0x101C = CTX_RING_TAIL, como o guc_set_lrc_tail do i915; CPU da LRC = *(hc+0x98)+0x38,
// como a captura do modo host) e SCHED_CONTEXT 0x1000; na 1a vez SCHED_CONTEXT_MODE_SET 0x1001 enable e espera o G2H
// MODE_DONE 0x1002 (__guc_add_request). Liberacao: IGScheduler4::cleanupSharedPrivateData(hc) (chamado pelo
// IGHardwareContext::free antes de soltar a LRC) -> invalidateTLB da Apple (MMIO 0xCEE8) + MODE_SET disable/MODE_DONE +
// DEREGISTER_CONTEXT/DONE (guc_lrc_desc_unpin exige o contexto desligado). LRCA mudou no mesmo hc -> idem antes do novo
// registro. Tudo sob um IOLock (o submitWorkItem original ja bloqueia com thread_block). Qualquer falha panica com o estado.
struct G15E4Ctx {uint64_t hc; uint32_t lrc; uint16_t id; uint8_t cls, st; volatile uint32_t *cpu; uint32_t d0, sh, pid, ts; int16_t ownIdx; uint32_t ownSent;};   // v8h5: ts = segundo do ultimo envio   // etapa 8: pid do ultimo envio (proc_selfpid)
   // etapa 7 v2: sh = head da imagem na ultima recuperacao (1 = nenhum)   // etapa 7: d0 = dw0 do descritor (re-registro); st 5 = a registrar   // st: 0 vazio, 1 registrado, 3 ligado; cpu = LRC
static constexpr uint32_t g15E4TabN=8192, g15E4IdN=4096;
static G15E4Ctx g15E4Tab[g15E4TabN] {};
static uint64_t g15E4Ids[g15E4IdN/64] {};
static IOLock *g15E4Lock {};
static bool g15Guc70E4 {}, g15E5Req {};
static void (*g15E4InvTlb)(void *) {};
// 0 submits, 1 registros, 2 ligados, 3 sched, 4 frees, 5 desregistros, 6 lrca trocada, 7 ativos, 8 max ativos,
// 9 ultimo dw0, 10 ultimo tail, 11 ultimo cs, 12 ultimo id, 13 us max envio, 14 free sem registro, 15 pid WindowServer,
// 16 ticks da vigia, 17 submits na ultima vigia, 18 vigias paradas seguidas, 19 classes vistas (bits), 20 ultimo uk
// etapa 5: 21 interrupcoes G2H, 22 FAST_REQUEST, 23 enables FAST pendentes (agora), 24 isGuCIdle, 25 isGuCIdle = ocupado,
// 26 isContextIdle, 27 GUC_SG_INTR_ENABLE, 28 GUC_SG_INTR_MASK, 29 FORCEWAKE_ACK_GT, 30 FORCEWAKE_GT, 31 G2H lido pela vigia
static uint32_t g15E4St[32] {};
static volatile uint32_t *g15E4LastLrc {};
static uint64_t g15E4LastHc {};
static uint32_t g15E4Home(uint64_t hc) {return static_cast<uint32_t>(((hc>>4)*0x9E3779B97F4A7C15ULL)>>51)&(g15E4TabN-1);}
static G15E4Ctx *g15E4Find(uint64_t hc) {
 for(uint32_t i=g15E4Home(hc),n=0;n<g15E4TabN;++n,i=(i+1)&(g15E4TabN-1)) {
  if(!g15E4Tab[i].st)return nullptr;
  if(g15E4Tab[i].hc==hc)return &g15E4Tab[i];
 }
 return nullptr;
}
// v8h5: free que a sondagem nao achou -> varredura linear. Achar aqui = tabela corrompida (entrada fora da cadeia); conta e
// solta mesmo assim. Prova se os contextos acumulados sao vazamento nosso (G15Guc70Tab[9]).
static uint32_t g15E4ScanHit {};
static G15E4Ctx *g15E4FindAny(uint64_t hc) {
 if(auto e=g15E4Find(hc))return e;
 for(uint32_t i=0;i<g15E4TabN;++i)if(g15E4Tab[i].st && g15E4Tab[i].hc==hc){++g15E4ScanHit;return &g15E4Tab[i];}
 return nullptr;
}
static G15E4Ctx *g15E4Insert(uint64_t hc) {
 for(uint32_t i=g15E4Home(hc),n=0;n<g15E4TabN;++n,i=(i+1)&(g15E4TabN-1))
  if(!g15E4Tab[i].st){g15E4Tab[i]=G15E4Ctx{hc,0,0,0,0,nullptr,0,1,0,0,-1,0};return &g15E4Tab[i];}
 return nullptr;
}
static void g15E4Erase(G15E4Ctx *e) {   // sondagem linear sem lapide (desloca para tras)
 uint32_t i=static_cast<uint32_t>(e-g15E4Tab), j=i;
 for(;;) {
  j=(j+1)&(g15E4TabN-1);
  if(!g15E4Tab[j].st)break;
  const uint32_t k=g15E4Home(g15E4Tab[j].hc);
  if((j>i && (k<=i || k>j)) || (j<i && (k<=i && k>j))){g15E4Tab[i]=g15E4Tab[j];i=j;}
 }
 g15E4Tab[i]=G15E4Ctx{};
}
static uint16_t g15E4IdAlloc() {
 static uint32_t hint=1;
 for(uint32_t n=0;n<g15E4IdN;++n) {
  const uint32_t id=(hint+n)%g15E4IdN; if(!id)continue;
  if(!(g15E4Ids[id/64]&(1ULL<<(id%64)))){g15E4Ids[id/64]|=1ULL<<(id%64);hint=id+1;return static_cast<uint16_t>(id);}
 }
 return 0;
}
static void g15E4IdFree(uint16_t id) {g15E4Ids[id/64]&=~(1ULL<<(id%64));}
static int g15E4State(char *out,size_t n) {
 auto m=g15HangMmio; auto c=g15Guc70CtbVa;
 auto r=[&](uint32_t a){return m?*reinterpret_cast<volatile uint32_t *>(m+a):0xDEADBEEFU;};
 uint32_t hH=0,hT=0,hS=0,gH=0,gT=0,gS=0;
 if(c){g15Clf(c);g15Clf(c+0x800/4);__asm__ volatile("mfence":::"memory");hH=c[0];hT=c[1];hS=c[2];gH=c[0x200];gT=c[0x201];gS=c[0x202];}
 uint32_t l[4] {};
 if(auto p=g15E4LastLrc){g15Clf(p+0x1000/4);__asm__ volatile("mfence":::"memory");l[0]=p[0x1014/4];l[1]=p[0x101C/4];l[2]=p[0x1024/4];l[3]=p[0x102C/4];}
 auto &s=g15E4St; auto &e=g15E4Ev; auto &a=g15E3Act;
 return snprintf(out,n,"sub %u reg %u on %u sched %u free %u dereg %u troca %u ativos %u (max %u) semreg %u | ult d0 %08x tail %x cs %u id %u uk %u "
  "cls %x | lrc h %x t %x st %x ctl %x | ev %u mdone %u ddone %u reset %u engfail %u outros %u (%08x %08x) | usmax %u | "
  "rcs h %x t %x st %x ctl %x els %08x %08x | bcs h %x t %x vcs h %x t %x vecs h %x t %x | descH h %x t %x st %x descG h %x t %x st %x | "
  "apple33 n %u ult %x:%x | ws %u vig %u | c000 %08x | e5 irq %u fast %u pend %d idle %u/%u ctx %u sg %08x/%08x "
  "rx %u/%u semdono %u st %x lote %u | log %u crash %u (%08x) mdone on %u off %u reset id %x engfail %x:%x | "
  "sem %08x/%08x ccid rcs %08x bcs %08x | ipehr rcs %08x bcs %08x | fw %08x",
  s[0],s[1],s[2],s[3],s[4],s[5],s[6],s[7],s[8],s[14],s[9],s[10],s[11],s[12],s[20],s[19],l[0],l[1],l[2],l[3],
  e[0],e[1],e[2],e[3],e[4],e[5],e[6],e[7],s[13],
  r(0x2034),r(0x2030),r(0x2038),r(0x203C),r(0x2234),r(0x2238),r(0x22034),r(0x22030),r(0x1C0034),r(0x1C0030),r(0x1C8034),r(0x1C8030),
  hH,hT,hS,gH,gT,gS,g15E3ActN,g15E3ActN?a[(g15E3ActN-1)%12][0]:0,g15E3ActN?a[(g15E3ActN-1)%12][1]:0,s[15],s[16],r(0xC000),
  s[21],s[22],static_cast<int>(g15E5PendOn),s[24],s[25],s[26],r(0x190038),r(0x1900E8),
  g15Ct70Rx[0],g15Ct70Rx[1],g15Ct70Rx[2],g15Ct70Rx[3],g15Ct70Rx[4],e[8],e[9],e[15],e[13],e[14],e[10],e[11],e[12],
  g15Ct70Sem,r(0xC71C),r(0x2180),r(0x22180),r(0x2068),r(0x22068),r(0x130044));
}
__attribute__((noreturn,noinline)) static void g15E4Panic(const char *what,uint32_t v0,uint32_t v1,uint32_t v2) {
 static char msg[3400];
 int k=snprintf(msg,sizeof(msg),"G15 GuC70 etapa5: %s (%08x %08x %08x) | ",what,v0,v1,v2);
 if(k>0 && static_cast<size_t>(k)<sizeof(msg))g15E4State(msg+k,sizeof(msg)-k);
 // Etapa 6 v2: reset (GDRST, RESET_CTL dos motores), VCS e o ultimo FAST_REQUEST (acao, id)
 if(auto m=g15HangMmio) {
  auto r=[&](uint32_t a){return *reinterpret_cast<volatile uint32_t *>(m+a);};
  const size_t L=strnlen(msg,sizeof(msg)); const uint32_t fi=(g15Ct70FastN+31)%32;
  if(L+200<sizeof(msg))snprintf(msg+L,sizeof(msg)-L," | e6 gdrst %08x rstctl rcs %08x bcs %08x vcs %08x | vcs ipehr %08x ctl %08x | "
   "ultfast %08x %08x | efmotivo %08x",r(0x941C),r(0x20D0),r(0x220D0),r(0x1C00D0),r(0x1C0068),r(0x1C003C),
   g15Ct70FastLog[fi][1],g15Ct70FastLog[fi][2],g15E6[11]);
  const size_t L2=strnlen(msg,sizeof(msg));
  if(L2+200<sizeof(msg))snprintf(msg+L2,sizeof(msg)-L2," | e7 cat %u (id %x flt %08x %08x:%08x) rst %u ef %u rec %u c000 %08x reg %u env %u limpos %u bb %u sem %u parse %u to %u adiados %u leves %u gold %x",
   g15E7[0],g15E7[1],g15E7[2],g15E7[3],g15E7[4],g15E7[5],g15E7[7],g15E7[10],g15E7[12],g15E7[13],g15E7[14],g15E7[15],
   g15E7[16],g15E7[17],g15E7[18],g15E7[19],g15E7[25],g15E7[26],g15E7[21]);
  const size_t L3=strnlen(msg,sizeof(msg));
  if(L3+200<sizeof(msg))snprintf(msg+L3,sizeof(msg)-L3," | e7b canal %u parada %u rge %u rgectx %u orfaos %u/%u recrest %u idx %u forca %u chutes %u | cat ids %x %x %x %x",
   g15E7[40],g15E7[41],g15E7[42],g15E7[43],g15E7[44],g15E7[36],g15E7[45],g15E7[46],g15E7[47],g15E7[32],g15E7Cat[0],g15E7Cat[1],g15E7Cat[2],g15E7Cat[3]);
  const size_t L4=strnlen(msg,sizeof(msg));
  if(L4+260<sizeof(msg))snprintf(msg+L4,sizeof(msg)-L4," | e8 ban %u pid %u (%s) ctx %u culpa %u desc %u dropst %u/%u outro %u resgate %u ws %u sinal %u semadr %u semoutros %u arboff %u | "
   "ef cls %x ipehr %08x rstctl %08x ctl %08x acthd %08x mode %08x flt %08x | wake %u c000 %08x h2g %x/%x",
   g15E8[0],g15E8[1],g15E8BanName,g15E8[2],g15E8[22],g15E8[3],g15E8[4],g15E8[5],g15E8[23],g15E8[6],g15E8[7],g15E8[21],g15E8[24],g15E8[25],g15E8[15],
   g15E8[8],g15E8[9],g15E8[10],g15E8[11],g15E8[12],g15E8[13],g15E8[14],g15E8[17],g15E8[18],g15E8[19],g15E8[20]);
  const size_t L5=strnlen(msg,sizeof(msg));
  if(L5+140<sizeof(msg))snprintf(msg+L5,sizeof(msg)-L5," | v3 rajada %u ctx %x pid %u canal culpa %u sem %u ban %u forcado %u/%u ult %x",
   g15E8[28],g15E8[29],g15E8[30],g15E8[31],g15E8[34],g15E8[35],g15E8[32],g15E8[33],g15E8[27]);
  const size_t L6=strnlen(msg,sizeof(msg));
  if(L6+80<sizeof(msg))snprintf(msg+L6,sizeof(msg)-L6," | v4 recargas %u rereg %u wakesemready %u gold %x",g15E8[36],g15E8[37],g15E8[38],g15E7GoldDone);
  const size_t L7=strnlen(msg,sizeof(msg));
  if(L7+80<sizeof(msg))snprintf(msg+L7,sizeof(msg)-L7," | v5 dormir %u c000 %08x regctb %u gancho %x",g15E8[40],g15E8[41],g15E8[42],g15E8[43]);
  for(int i=0;i<2;++i) {   // 8b v7: semaforo preso no RCS e no BCS na ultima recuperacao
   const auto &q=g15SemWLast[i]; const size_t L8=strnlen(msg,sizeof(msg));
   if(L8+230<sizeof(msg))snprintf(msg+L8,sizeof(msg)-L8," | semw%u %s n %u ipehr %08x acthd %08x ctl %08x mode %08x h %x ctx %x pid %u sw %08x d %08x a %04x%08x idx %x own %x slot %08x env %08x sig %08x pid %u v %08x",
    i,i?"bcs":"rcs",q.seq,q.ipehr,q.acthd,q.ctl,q.mode,q.head,q.ctx,q.pid,q.hdr,q.data,q.ahi,q.alo,q.widx,q.own,q.slot,q.env,q.sig,q.sigpid,q.sigval);
  }
 }
 panic("%s",msg);
}
static uint32_t g15E4Send(const uint32_t *a,uint32_t n) {
 if(g15E7Dead)return 0xF0000000U;   // etapa 7: GuC parado; o estado e refeito na recarga
 g15Trace(4,n>1?a[1]:0,a[0]&0xFFFF,n>2?a[2]:0);   // v8h38
 uint32_t rs[4] {}, us=0;
 const uint32_t r=g15Ct70Send(a,n,rs,us);
 if(us>g15E4St[13])g15E4St[13]=us;
 // etapa 7 v2: sem resposta em 1 s ou H2G cheio = GuC parado (R1 15:52: RCS com CAT error, o GuC preso no reset do
 // motor sem mandar ENGINE_FAILURE) -> recuperacao completa em vez de panic. RESPONSE_FAILURE continua panic.
 if((r==1 || r==2) && !g15E7HangPanic()){g15E7Dead=1;__atomic_or_fetch(&g15E7Want,0x10U,__ATOMIC_RELAXED);g15E7Kick(0,5);return 0xF0000000U;}
 if((r>>28)!=0xF)g15E4Panic("H2G falhou",a[0],n>1?a[1]:0,r);
 return r;
}
// Etapa 5: FAST_REQUEST (como o intel_guc_send_nb): sem esperar resposta; o GuC so responde em erro (panic no leitor).
static void g15E4Fast(const uint32_t *a,uint32_t n) {
 if(g15E7Dead)return;
 g15Trace(4,n>1?a[1]:0,a[0]&0xFFFF,n>2?a[2]:0);   // v8h38
 const uint32_t f=g15Ct70Put(a,n,2,1000000);
 if(f==0x10002)return;
 if(f>=0x10000 && !g15E7HangPanic()){g15E7Dead=1;__atomic_or_fetch(&g15E7Want,0x10U,__ATOMIC_RELAXED);g15E7Kick(0,5);return;}
 if(f>=0x10000)g15E4Panic("H2G cheio 1s (FAST)",a[0],n>1?a[1]:0,f);
 const uint32_t k=(g15Ct70FastN++)%32; g15Ct70FastLog[k][0]=f; g15Ct70FastLog[k][1]=a[0]; g15Ct70FastLog[k][2]=n>1?a[1]:0;
 ++g15E4St[22];
}
// Espera o evento G2H {acao, id} (g15Ct70Want armado ANTES do envio do pedido).
// v8h13 (02/12): qual pedido ficou sem resposta no gatilho 5 e se era o desligamento do contexto que esta no motor (na
// trava o EXECLIST_STATUS do RCS = Pending Load + Preempt to Idle Pending + Two Pending Loads; o preempt-to-idle vem do
// MODE_SET 0 do g15E4Drop). G15Guc70HangWait = 2 x 16 u32 (1a e ultima): 0 numero, 1 ms, 2 acao, 3 id, 4 id do contexto
// em g15E4Drop (0xFFFF = nenhum), 5 classe dele, 6 RING_START dele (imagem), 7 head e 8 tail da imagem, 9 RCS RING_START,
// 10 RCS EXECLIST_STATUS lo, 11 hi, 12 RCS HEAD, 13 RCS TAIL, 14 BCS RING_START, 15 BCS EXECLIST_STATUS lo.
static const struct G15E4Ctx *g15E4DropCur {};
static uint32_t g15HrW[2][16] {}; static uint32_t g15HrWN {};
static void g15HrWait(uint32_t action,uint32_t id) {
 uint32_t *w=g15HrW[g15HrWN?1:0]; bzero(w,16*4); ++g15HrWN;
 w[0]=g15HrWN; w[1]=static_cast<uint32_t>(g15E8Now()/1000000ULL); w[2]=action; w[3]=id; w[4]=0xFFFF;
 if(auto e=g15E4DropCur) {
  w[4]=e->id; w[5]=e->cls;
  if(auto c=e->cpu){g15Clf(c+0x1000/4); __asm__ volatile("mfence":::"memory"); w[6]=c[0x1024/4]; w[7]=c[0x1014/4]; w[8]=c[0x101C/4];}
 }
 if(auto m=g15HangMmio) {
  auto r=[&](uint32_t o){return *reinterpret_cast<volatile uint32_t *>(m+o);};
  w[9]=r(0x2038); w[10]=r(0x2234); w[11]=r(0x2238); w[12]=r(0x2034); w[13]=r(0x2030); w[14]=r(0x22038); w[15]=r(0x22234);
 }
}
static void g15E4Wait(uint32_t action,uint32_t id) {
 for(uint32_t us=0;us<1000000;us+=10) {
  if(g15Ct70Want[2])return;
  uint32_t dummy[4],rn=0; g15Ct70Recv(0x10000,dummy,rn);
  if(g15Ct70Want[2] || g15E7Dead)return;
  IODelay(10);
 }
 g15HrWait(action,id);   // v8h13
 if(!g15E7HangPanic()){g15E7Dead=1;__atomic_or_fetch(&g15E7Want,0x10U,__ATOMIC_RELAXED);g15E7Kick(0,5);return;}
 g15E4Panic("G2H nao veio",action,id,0);
}
static void g15E4Want(uint32_t action,uint32_t id,uint32_t dw2=~0U) {g15Ct70Want[0]=action;g15Ct70Want[1]=id;g15Ct70Want[3]=dw2;g15Ct70Want[2]=0;}
static void g15E8DropStamp(G15E4Ctx *e);
static bool g15E8IsBanned(const G15E4Ctx *e);
static void g15E8BanSubmit(G15E4Ctx *e,uint32_t tail);
// v8h15 (02/12): a v8h14 so protegia o coletor (isContextIdle); a soltura no fim do processo (g15E7PreFree, free da Apple)
// e o g15E4Free chamavam o desligamento (MODE_SET 0) com o contexto ainda carregado no motor -> preempt-to-idle junto com a
// carga do proximo -> RCS parado (EXECLIST 0x4000309e). Aqui, para todos os caminhos: com o contexto carregado (RING_START
// do motor = o da imagem e EXECLIST bit 3), espera ate 50 ms o motor trocar (como a barreira do motor do i915); se nao
// trocar, segue e conta. debug.g15g70resid_info = checados/residentes/sairam/forcados/espera max us/ultimo id forcado.
// -wex-g15-guc70-noresid desliga (junto com o da v8h14).
static int g15GcResid=-1;
static uint32_t g15DropRs[6] {};
static void g15DropResid(const G15E4Ctx *e) {
 if(g15GcResid<0)g15GcResid=checkKernelArgument("-wex-g15-guc70-noresid")?0:1;
 if(!g15GcResid || !g15HangMmio || !e->cpu)return;
 static const uint32_t eb[4] {0x2000,0x1C0000,0x1C8000,0x22000};
 auto r=[&](uint32_t o){return *reinterpret_cast<volatile uint32_t *>(g15HangMmio+o);};
 const uint32_t b=eb[e->cls&3];
 g15Clf(e->cpu+0x1000/4); __asm__ volatile("mfence":::"memory");
 const uint32_t rs=e->cpu[0x1024/4]&~0xFFFU;
 ++g15DropRs[0];
 auto res=[&]{return rs && (r(b+0x38)&~0xFFFU)==rs && (r(b+0x234)&8);};
 if(!res())return;
 ++g15DropRs[1];
 uint32_t us=0;
 while(us<50000 && res()){IODelay(100);us+=100;}
 if(us>g15DropRs[4])g15DropRs[4]=us;
 if(res()){++g15DropRs[3];g15DropRs[5]=e->id;} else ++g15DropRs[2];
}
static int g15DropRsSysctl SYSCTL_HANDLER_ARGS {
 (void)arg1;(void)arg2;
 char t[128];
 snprintf(t,sizeof(t),"on %d | checados %u | residentes %u | sairam %u | forcados %u | max %u us | ultimo %u",g15GcResid,
  g15DropRs[0],g15DropRs[1],g15DropRs[2],g15DropRs[3],g15DropRs[4],g15DropRs[5]);
 return sysctl_handle_string(oidp,t,0,req);
}
SYSCTL_PROC(_debug,OID_AUTO,g15g70resid_info,CTLTYPE_STRING|CTLFLAG_RD|CTLFLAG_LOCKED,nullptr,0,g15DropRsSysctl,"A","");
static void g15InhDrop(uint64_t key);   // v8h34
static void g15E4Drop(G15E4Ctx *e,bool stamp=true) {
 if(e){g15InhDrop(e->hc);XEGUCV8HFast::clearOwnSent(e->ownIdx,e->ownSent);}   // v8h34 + fastv8h
 g15V8hDropOne(e,stamp);   // v8h: so o retido DESTE contexto volta a LRC (sem ligar); os outros seguem retidos
 const uint32_t id=e->id; g15E4DropCur=e;   // v8h13
 if(e->st!=5 && !g15E7Dead) {   // etapa 7: st 5 = nao registrado no GuC atual (depois da recarga)
  if(e->st==3)g15DropResid(e);   // v8h15
  if(e->st==3){g15E4Want(0x1002,id,0);const uint32_t q[3] {0x1001,id,0};g15E4Send(q,3);g15E4Wait(0x1002,id);}
  g15E4Want(0x4600,id); const uint32_t q[2] {0x4503,id}; g15E4Send(q,2); g15E4Wait(0x4600,id);
  g15E4Want(0,0);
 }
 g15E4DropCur=nullptr;   // v8h13
 if(g15SLOn())g15SLDrop(e,stamp);   // v8d: valores pendentes que se perdem
 if(stamp)g15E8DropStamp(e);   // etapa 8 (nao na troca de LRCA: a LRC velha pode estar solta): com o contexto fora do GuC (imagem salva), trabalho pendente = stamps concluidos
 if(e->hc==g15E4LastHc){g15E4LastHc=0;g15E4LastLrc=nullptr;}
 g15E4IdFree(e->id); g15E4Erase(e); --g15E4St[7]; ++g15E4St[5];
 if(stamp)g15V8RebaseAll(true);   // v8b (v8c: com chute): os stamps dele nao vem mais; quem esperava por eles e rebaixado
 if(stamp && g15V8HSt[5]){g15V8hSerNow=true; g15V8hPump();}   // v8h: e os retidos tambem
}
// v8h11 (02/12): troca sincrona de contexto. A Apple (feita para o GuC 33) desliga o INHIBIT_SYN_CTX_SWITCH (bit 3 do
// CONTEXT_CONTROL 0x2244) no 1o envio de cada contexto novo (LRI 0x2244 = 0x00080000), antes de um MI_SEMAPHORE_WAIT; com
// isso o motor pode tirar sozinho um contexto parado numa espera sem sucesso ("Element (Synchronous context) switch on
// un-successful wait", PRM TGL vol. 8). O i915/GuC 70 mantem o bit sempre ligado (lrc.c init_common_regs). As 3 travas
// fotografadas (v8h9/v8h10) foram nessa troca, logo depois desse 1o envio. Aqui, no trecho novo do anel (antes de ir ao
// GuC): LRI que desliga o bit 3 do 0x2244 vira o mesmo LRI mantendo o bit (valor | 8). debug.g15g70synsw = 1 (padrao)
// ajusta, 0 deixa como a Apple; -wex-g15-guc70-synsw-off comeca em 0. debug.g15g70synsw_info = vistos/ajustados/ultimo.
static volatile uint32_t *g15E7Ring(const G15E4Ctx *e,uint32_t &sz);
static void g15E7Flush(volatile void *p,uint32_t n);
static int g15SynSwOn=-1; static uint32_t g15SynSwN[4] {};   // 0 LRI 0x2244 vistos, 1 ajustados, 2 ultimo valor, 3 trechos lidos
static void g15SynSwFix(const G15E4Ctx *e,uint32_t from,uint32_t to) {
 if(g15SynSwOn<0)g15SynSwOn=checkKernelArgument("-wex-g15-guc70-synsw-off")?0:1;
 if(!g15SynSwOn || e->cls!=0)return;   // so o RCS (classe GuC 0) recebe esse LRI
 uint32_t sz=0; auto rg=g15E7Ring(e,sz); if(!rg || sz<0x1000 || (sz&(sz-1)))return;
 uint32_t pp=from&(sz-1); const uint32_t end=to&(sz-1); uint32_t rem=(end+sz-pp)&(sz-1);
 if(!rem)return; ++g15SynSwN[3];
 auto at=[&](uint32_t j)->volatile uint32_t &{return rg[((pp+4*j)&(sz-1))/4];};
 while(rem) {
  const uint32_t d=at(0), ty=d>>29; uint32_t len=0, op=0xFF;
  if(ty==0){op=(d>>23)&0x3F; len=op<0x10?1:(d&0xFF)+2;}
  else if(ty==2 || ty==3)len=(d&0xFF)+2;
  else break;
  if(len*4>rem)break;
  if(ty==0 && op==0x22 && len>=3) {
   for(uint32_t k=1;k+1<len;k+=2) {
    if((at(k)&0x7FFFFC)!=0x2244)continue;
    ++g15SynSwN[0]; volatile uint32_t &v=at(k+1); const uint32_t val=v; g15SynSwN[2]=val;
    if((val&0x80000) && !(val&8)){v=val|8; g15Clf(&v); __asm__ volatile("mfence":::"memory"); ++g15SynSwN[1];}
   }
  }
  pp=(pp+4*len)&(sz-1); rem-=4*len;
 }
}
// G15 GuC 70 v8h26 (03/12): o 1o envio de processo novo que trava e um compute pelo pipeline de MIDIA: o batch faz
// PIPELINE_SELECT 0x69041301 (media, Media Sampler DOP Clock Gate DESLIGADO) e nao volta; depois o anel da Apple (doador ICL,
// gen11) manda PIPE_CONTROL com bits 3D. PRM TGL vol14: "RCS is not waking up fixed function clock when specific 3d related
// bits are programmed in pipecontrol in compute mode" e p46 (contexto sai com o Media Sampler DOP CG desligado). Correcao:
// logo depois do BB_START do envio, o 1o SRM (timestamp alto, 0x12400002) vira PIPELINE_SELECT 3D com o DOP CG ligado
// (0x69041310: mascaras 1:0 e 4; selecao 0 = 3D; bit 4 = 1) + 3 MI_NOOP. O fim do batch do UMD ja faz o PIPE_CONTROL com
// flush+stall e o de invalidacao que o PRM pede antes do PIPELINE_SELECT. Custo: o 1o timestamp alto do fim fica velho.
// -wex-g15-guc70-nopsel desliga. g15PselN = segmentos, trocados, sem SRM depois do BB_START.
static int g15PselOn=-1; static uint32_t g15PselN[3] {};
static void g15PselFix(const G15E4Ctx *e,uint32_t from,uint32_t to) {
 if(g15PselOn<0)g15PselOn=checkKernelArgument("-wex-g15-guc70-nopsel")?0:1;
 if(!g15PselOn || e->cls!=0)return;
 uint32_t sz=0; auto rg=g15E7Ring(e,sz); if(!rg || sz<0x1000 || (sz&(sz-1)))return;
 uint32_t pp=from&(sz-1); const uint32_t end=to&(sz-1); uint32_t rem=(end+sz-pp)&(sz-1);
 if(!rem)return; ++g15PselN[0];
 auto at=[&](uint32_t j)->volatile uint32_t &{return rg[((pp+4*j)&(sz-1))/4];};
 bool afterBb=false;
 while(rem) {
  const uint32_t d=at(0), ty=d>>29; uint32_t len=0, op=0xFF;
  if(ty==0){op=(d>>23)&0x3F; len=op<0x10?1:(d&0xFF)+2;}
  else if(ty==2 || ty==3)len=(d&0xFF)+2;
  else break;
  if(len*4>rem)break;
  if(ty==0 && op==0x31 && (d&0x100) && !(d&(1U<<22)))afterBb=true;   // BB_START PPGTT de 1o nivel (o batch do app)
  else if(afterBb && d==0){}   // MI_NOOP de alinhamento entre o BB_START e o SRM (anel: BB_START em 0x84, SRM em 0x94)
  else if(afterBb) {
   if(ty==0 && op==0x24 && len==4) {
    at(0)=0x69041310U; at(1)=0; at(2)=0; at(3)=0;
    for(uint32_t k=0;k<4;++k)g15Clf(&at(k));
    __asm__ volatile("mfence":::"memory"); ++g15PselN[1];
   } else ++g15PselN[2];
   afterBb=false;
  }
  pp=(pp+4*len)&(sz-1); rem-=4*len;
 }
}
// G15 GuC 70 v8h31 (03/12): arbitragem no anel. Na trava o EXECLIST_STATUS fica com Arbitration Enable = 0 e o
// preempt-to-idle pendente, mesmo com o MI_ARB_ON_OFF|ENABLE no batch por contexto (v8h30). O i915 fecha cada pedido
// com MI_ARB_ON_OFF|ENABLE (+ MI_ARB_CHECK, gen8_emit_wa_tail) e o xe abre todo anel novo com ARB enable; o anel da
// Apple termina em MI_REPORT_HEAD e nao tem nenhum. Aqui, no trecho novo do anel (todas as classes): o 1o MI_NOOP do
// trecho e o MI_NOOP de alinhamento logo depois do BB_START do app viram MI_ARB_ON_OFF|ENABLE (1 dw, mesmo tamanho).
// O MI_REPORT_HEAD fica (a Apple pode ler o head que ele grava). -wex-g15-guc70-noarbring desliga.
// g15ArbN: 0 trechos, 1 NOOP do inicio trocados, 2 NOOP depois do batch trocados, 3 trechos sem NOOP aproveitavel.
static int g15ArbOn=-1; static uint32_t g15ArbN[4] {};
static void g15ArbFix(const G15E4Ctx *e,uint32_t from,uint32_t to) {
 if(g15ArbOn<0)g15ArbOn=checkKernelArgument("-wex-g15-guc70-noarbring")?0:1;
 if(!g15ArbOn)return;
 uint32_t sz=0; auto rg=g15E7Ring(e,sz); if(!rg || sz<0x1000 || (sz&(sz-1)))return;
 uint32_t pp=from&(sz-1); const uint32_t end=to&(sz-1); uint32_t rem=(end+sz-pp)&(sz-1);
 if(!rem)return; ++g15ArbN[0];
 auto at=[&](uint32_t j)->volatile uint32_t &{return rg[((pp+4*j)&(sz-1))/4];};
 bool afterBb=false, first=true, any=false;
 while(rem) {
  const uint32_t d=at(0), ty=d>>29; uint32_t len=0, op=0xFF;
  if(ty==0){op=(d>>23)&0x3F; len=op<0x10?1:(d&0xFF)+2;}
  else if(ty==2 || ty==3)len=(d&0xFF)+2;
  else break;
  if(len*4>rem)break;
  if(d==0 && (first || afterBb)) {
   at(0)=0x04000001U; g15Clf(&at(0)); __asm__ volatile("mfence":::"memory");
   ++g15ArbN[first?1:2]; any=true; afterBb=false;
  } else if(ty==0 && op==0x31 && (d&0x100) && !(d&(1U<<22)))afterBb=true;
  else afterBb=false;
  first=false;
  pp=(pp+4*len)&(sz-1); rem-=4*len;
 }
 if(!any)++g15ArbN[3];
}
// G15 GuC 70 v8h35 (03/12): Wa_1607854226 (TGL/RKL/ADL/RPL; Mesa anv genX_cmd_buffer.c: STATE_BASE_ADDRESS so no pipeline
// 3D). Todo batch que trava e o de midia do VADriver (funcao 0x2c84a): [LRI 3 dw ou 3 NOOP][PIPE_CONTROL 7a000004 (6)]
// [PIPELINE_SELECT midia 69041301][SBA 6101000e (16)][MEDIA_VFE_STATE ...]: SBA emitido com o pipeline em MIDIA. Aqui, no
// envio do RCS: segue o BB_START PPGTT de 1o nivel do trecho novo do anel, caminha a PPGTT (PML4 = 0x2270/0x2274 da imagem)
// e reescreve para [..][PIPE_CONTROL][PIPELINE_SELECT 3D 69041310][SBA][PIPELINE_SELECT midia 69041301][..].
//   3 NOOP no inicio: cabe no lugar (PC, PS3D, SBA, PSm, 2 NOOP). LRI no inicio (aplicar-l3): +1 dw, o resto do batch ate o
//   BB_END anda 4 bytes (so se os 2 dw depois do BB_END forem 0 e couber na pagina).
// -wex-g15-guc70-nosbawa desliga. g15SbaN: 0 batches vistos, 1 reescritos no lugar, 2 reescritos com deslocamento,
// 3 ja reescritos, 4 outro padrao, 5 PPGTT sem mapa, 6 deslocamento recusado, 7 sem PML4.
static bool g15SbaRd64(uint64_t pa,uint64_t &v) {   // leitura fisica de 8 bytes (so leitura)
 if(!pa || (pa&7) || pa>=(1ULL<<46))return false;
 auto md=IOMemoryDescriptor::withPhysicalAddress(static_cast<IOPhysicalAddress>(pa&~0xFFFULL),4096,kIODirectionIn);
 if(!md)return false;
 auto m=md->createMappingInTask(kernel_task,0,kIOMapAnywhere|kIOMapReadOnly|kIOMapDefaultCache); md->release();
 if(!m)return false;
 v=*reinterpret_cast<volatile uint64_t *>(m->getVirtualAddress()+(pa&0xFFF)); m->release(); return true;
}
static bool g15SbaWalk(uint64_t pml4,uint64_t va,uint64_t &pa) {   // como o g15PpgttWalk (1G, 2M, PT de 64K)
 const uint64_t M=0x0000FFFFFFFFF000ULL; uint64_t e;
 if(!g15SbaRd64((pml4&M)+((va>>39)&511)*8,e) || !(e&1))return false;
 if(!g15SbaRd64((e&M)+((va>>30)&511)*8,e) || !(e&1))return false;
 if(e&0x80){pa=(e&0x0000FFFFC0000000ULL)+(va&0x3FFFFFFFULL);return true;}
 if(!g15SbaRd64((e&M)+((va>>21)&511)*8,e) || !(e&1))return false;
 if(e&0x80){pa=(e&0x0000FFFFFFE00000ULL)+(va&0x1FFFFFULL);return true;}
 const bool ips=(e&0x800)!=0; uint32_t idx=(va>>12)&511; if(ips)idx&=~15U;
 if(!g15SbaRd64((e&M)+idx*8,e) || !(e&1))return false;
 pa=ips?(e&0x0000FFFFFFFF0000ULL)+(va&0xFFFFULL):(e&M)+(va&0xFFFULL); return true;
}
static int g15SbaOn=-1; static uint32_t g15SbaN[8] {}; static uint32_t g15SbaS[2] {}, g15SbaD[4][35] {};
static void g15SbaBatch(uint64_t pml4,uint64_t va) {
 ++g15SbaN[0];
 if((va&3) || (va&0xFFF)+27*4>4096){++g15SbaN[6];return;}   // v8h35c: so precisa dos 26 dw do comeco na pagina
 uint64_t pa=0; if(!g15SbaWalk(pml4,va&~0xFFFULL,pa)){++g15SbaN[5];return;}
 auto md=IOMemoryDescriptor::withPhysicalAddress(static_cast<IOPhysicalAddress>(pa&~0xFFFULL),4096,kIODirectionInOut);
 if(!md){++g15SbaN[5];return;}
 auto mp=md->createMappingInTask(kernel_task,0,kIOMapAnywhere|kIOMapDefaultCache);
 if(!mp){md->release();++g15SbaN[5];return;}
 auto pg=reinterpret_cast<volatile uint32_t *>(mp->getVirtualAddress());
 const uint32_t bo=static_cast<uint32_t>(va&0xFFF)/4, room=1024-bo; volatile uint32_t *b=pg+bo;
 const uint32_t nv=room<64?room:64;
 for(uint32_t i=0;i<nv;i+=16)g15Clf(b+i);
 __asm__ volatile("mfence":::"memory");
 {   // v8h35c: amostra dos batches com PIPELINE_SELECT de midia ou SBA nos 1os dw (antes de mexer)
  bool hit=false; for(uint32_t i=0;i<nv && !hit;++i)if(b[i]==0x69041301U || b[i]==0x6101000eU)hit=true;
  if(hit) {
   ++g15SbaS[0]; const uint32_t k=g15SbaS[1]<4?g15SbaS[1]++:3;
   auto &o=g15SbaD[k]; o[0]=static_cast<uint32_t>(va); o[1]=static_cast<uint32_t>(va>>32); o[2]=nv;
   for(uint32_t i=0;i<32;++i)o[3+i]=i<nv?b[i]:0xDEADDEADU;
  }
 }
 const bool noop=b[0]==0 && b[1]==0 && b[2]==0, lri=b[0]==0x11000001U;
 if(b[0]==0x7a000004U && b[6]==0x69041310U)++g15SbaN[3];
 else if(lri && b[3]==0x7a000004U && b[9]==0x69041310U)++g15SbaN[3];
 else if((!noop && !lri) || b[3]!=0x7a000004U || b[9]!=0x69041301U || b[10]!=0x6101000eU)++g15SbaN[4];
 else if(noop) {
  uint32_t pc[6],sba[16]; for(int i=0;i<6;++i)pc[i]=b[3+i]; for(int i=0;i<16;++i)sba[i]=b[10+i];
  for(int i=0;i<6;++i)b[i]=pc[i];
  b[6]=0x69041310U; for(int i=0;i<16;++i)b[7+i]=sba[i]; b[23]=0x69041301U; b[24]=0; b[25]=0;
  for(uint32_t i=0;i<26;i+=8)g15Clf(b+i); g15Clf(b+25);
  __asm__ volatile("mfence":::"memory"); ++g15SbaN[1];
 } else {
  uint32_t k=26, end=0;   // o resto (MEDIA_VFE_STATE em diante) ate o BB_END
  while(k<room && k<200) {
   const uint32_t d=b[k], ty=d>>29; uint32_t len;
   if(d==0x05000000U){end=k;break;}
   if(ty==0){const uint32_t op=(d>>23)&0x3F; len=op<0x10?1:(d&0xFF)+2;}
   else if(ty==3)len=(d&0xFF)+2; else break;
   k+=len;
  }
  if(!end || end+3>=room || b[end+1] || b[end+2])++g15SbaN[6];
  else {
   for(uint32_t i=end+1;i>26;--i)b[i]=b[i-1];
   b[9]=0x69041310U; b[26]=0x69041301U;   // PSm saiu de 9 (vira PS3D); SBA fica em 10..25; o resto anda 1 dw
   for(uint32_t i=0;i<=end+1;i+=8)g15Clf(b+i); g15Clf(b+end+1);
   __asm__ volatile("mfence":::"memory"); ++g15SbaN[2];
  }
 }
 mp->release(); md->release();
}
static void g15SbaFix(const G15E4Ctx *e,uint32_t from,uint32_t to) {
 if(g15SbaOn<0)g15SbaOn=checkKernelArgument("-wex-g15-guc70-nosbawa")?0:1;
 if(!g15SbaOn || e->cls!=0 || !e->cpu)return;
 uint32_t sz=0; auto rg=g15E7Ring(e,sz); if(!rg || sz<0x1000 || (sz&(sz-1)))return;
 uint32_t pp=from&(sz-1); const uint32_t end=to&(sz-1); uint32_t rem=(end+sz-pp)&(sz-1);
 if(!rem)return;
 auto at=[&](uint32_t j)->volatile uint32_t &{return rg[((pp+4*j)&(sz-1))/4];};
 uint64_t pml4=0;
 while(rem) {
  const uint32_t d=at(0), ty=d>>29; uint32_t len=0, op=0xFF;
  if(ty==0){op=(d>>23)&0x3F; len=op<0x10?1:(d&0xFF)+2;}
  else if(ty==2 || ty==3)len=(d&0xFF)+2;
  else break;
  if(len*4>rem)break;
  if(ty==0 && op==0x31 && (d&0x100) && !(d&(1U<<22)) && len==3) {
   if(!pml4) {
    uint32_t ql=0,qh=0; auto im=e->cpu+0x1000/4;
    for(int j=1;j+1<0x80;++j){if(im[j]==0x2270U)ql=im[j+1]; else if(im[j]==0x2274U)qh=im[j+1];}
    pml4=(static_cast<uint64_t>(qh)<<32)|ql;
    if(!(pml4&~0xFFFULL)){++g15SbaN[7];return;}
   }
   g15SbaBatch(pml4,(static_cast<uint64_t>(at(2)&0xFFFF)<<32)|(at(1)&~3U));
  }
  pp=(pp+4*len)&(sz-1); rem-=4*len;
 }
}
// G15 GuC 70 v8h37 (03/12): corrida no fim do contexto. Na trava o RCS esta com o contexto ativo, anel vazio (HEAD = TAIL),
// imagem ja salva e EXECLIST_STATUS = Pending Load + Preempt to Idle Pending + Two Pending Loads (PRM TGL vol. 2c): o Load
// do proximo contexto chegou na janela em que o HW fecha o anterior (save feito, "Active to Idle" ainda nao escrito no CSB).
// Quantum de 100 ms nao mudou nada (863 s). Aqui, antes de o tail de um envio do RCS ir ao GuC: se o motor tem um OUTRO
// contexto ativo com o anel vazio (fechando), espera ate 500 us ele sair. -wex-g15-guc70-nofinwait desliga.
// v8h37e: o teste com ate 0x40 bytes (24 742 envios na janela) NAO travou; agora so com HEAD = TAIL e ativo (save).
// v8h37d: -wex-g15-guc70-finforce (TESTE) faz o contrario: espera ate 2 ms o motor entrar na janela e envia nela
// (esperaram = envios na janela, estouraram = sem janela em 2 ms). Prova da causa: deve travar bem mais rapido.
// v8h37c: "fechando" = ate 0x40 bytes restantes no anel (a senha ja escrita, trava da v8h37b), espera ate 1 ms, e
// tambem na soltura dos retidos (g15V8hGo).
// v8h37b: vale tambem para o PROPRIO contexto (2o envio na janela = lite restore com o FORCE_RESTORE; CSB "55 -> 55
// preempted" na trava da v8h37). g15FinN[5] = esperas em que o ativo era o proprio.
// g15FinN: 0 envios checados, 1 esperaram, 2 estouraram 500 us, 3 maior espera (us), 4 soma (us).
static int g15FinOn=-1; static uint32_t g15FinN[6] {};
static void g15FinWait(const G15E4Ctx *e) {
 if(g15FinOn<0)g15FinOn=xgArg("-wex-g15-guc70-nofinwait")?0:1;
 if(!g15FinOn || e->cls!=0)return;
 auto m=g15HangMmio; if(!m)return;
 auto r=[&](uint32_t o){return *reinterpret_cast<volatile uint32_t *>(m+o);};
 static int force=-1; if(force<0)force=checkKernelArgument("-wex-g15-guc70-finforce")?1:0;
 if(force) {   // v8h37d (TESTE): provoca a corrida -- espera o motor ENTRAR na janela de fechamento e so entao envia
  ++g15FinN[0];
  for(uint32_t u=0;u<2000;u+=1) {
   const uint32_t st=r(0x2234);
   if(st&0x80) {
    const uint32_t sz=(((r(0x203C)>>12)&0x1FF)+1)<<12, h=r(0x2034)&0x1FFFFC, t=r(0x2030)&0x1FFFF8;
    if(((t+sz-h)%sz)==0){++g15FinN[1]; if(((r(0x2238)>>5)&0xFFFF)==e->id)++g15FinN[5]; return;}   // v8h37e: so HEAD = TAIL
   }
   IODelay(1);
  }
  ++g15FinN[2]; return;
 }
 ++g15FinN[0]; uint32_t us=0; bool mesmo=false;
 for(;us<1000;us+=5) {
  const uint32_t st=r(0x2234), hi=r(0x2238);
  if(!(st&0x80))break;                                          // nenhum contexto ativo (ou RC6: le 0)
  if(((hi>>5)&0xFFFF)==e->id)mesmo=true;                        // v8h37b: o proprio fechando = lite restore na janela
  {   // v8h37e: o teste com ate 0x40 bytes (24 742 envios na janela) NAO travou; agora so com HEAD = TAIL e ativo (save).
// v8h37d: -wex-g15-guc70-finforce (TESTE) faz o contrario: espera ate 2 ms o motor entrar na janela e envia nela
// (esperaram = envios na janela, estouraram = sem janela em 2 ms). Prova da causa: deve travar bem mais rapido.
// v8h37c: "fechando" = faltam ate 0x40 bytes no anel (PIPE_CONTROL da senha com stall + MI_REPORT_HEAD), nao so HEAD = TAIL
   const uint32_t sz=(((r(0x203C)>>12)&0x1FF)+1)<<12, h=r(0x2034)&0x1FFFFC, t=r(0x2030)&0x1FFFF8;
   if(((t+sz-h)%sz)>0x40)break;                                 // ativo com trabalho de verdade: preempcao normal
  }
  IODelay(5);
 }
 if(us)g15Trace(6,e->id|(static_cast<uint32_t>(e->cls)<<20),us,mesmo?1:0);   // v8h38
 if(us){++g15FinN[1]; if(us>=1000)++g15FinN[2]; if(us>g15FinN[3])g15FinN[3]=us; g15FinN[4]+=us; if(mesmo)++g15FinN[5];}
}
static int g15FinInfoSysctl SYSCTL_HANDLER_ARGS {
 (void)arg1;(void)arg2;
 char t[128];
 snprintf(t,sizeof(t),"on %d | checados %u | esperaram %u | estouraram %u | max_us %u | soma_us %u | mesmo_ctx %u",g15FinOn,
  g15FinN[0],g15FinN[1],g15FinN[2],g15FinN[3],g15FinN[4],g15FinN[5]);
 return sysctl_handle_string(oidp,t,0,req);
}
SYSCTL_PROC(_debug,OID_AUTO,g15g70fin_info,CTLTYPE_STRING|CTLFLAG_RD|CTLFLAG_LOCKED,nullptr,0,g15FinInfoSysctl,"A","");
static int g15SbaInfoSysctl SYSCTL_HANDLER_ARGS {   // v8h35
 (void)arg1;(void)arg2;
 char t[160];
 snprintf(t,sizeof(t),"on %d | batches %u | no_lugar %u | deslocados %u | ja %u | outro %u | sem_mapa %u | recusados %u | sem_pml4 %u",
  g15SbaOn,g15SbaN[0],g15SbaN[1],g15SbaN[2],g15SbaN[3],g15SbaN[4],g15SbaN[5],g15SbaN[6],g15SbaN[7]);
 return sysctl_handle_string(oidp,t,0,req);
}
static int g15SbaDumpSysctl SYSCTL_HANDLER_ARGS {   // v8h35c: 4 amostras (va, dw na pagina, 32 dw)
 (void)arg1;(void)arg2;
 static char t[1600]; size_t u=0;
 u+=snprintf(t+u,sizeof(t)-u,"com_ps_ou_sba %u\n",g15SbaS[0]);
 for(uint32_t k=0;k<g15SbaS[1] && k<4;++k) {
  auto &o=g15SbaD[k]; u+=snprintf(t+u,sizeof(t)-u,"va %x%08x n %u:",o[1],o[0],o[2]);
  for(int i=0;i<32 && u<sizeof(t)-12;++i)u+=snprintf(t+u,sizeof(t)-u," %08x",o[3+i]);
  if(u<sizeof(t)-2)u+=snprintf(t+u,sizeof(t)-u,"\n");
 }
 return sysctl_handle_string(oidp,t,0,req);
}
SYSCTL_PROC(_debug,OID_AUTO,g15g70sba_dump,CTLTYPE_STRING|CTLFLAG_RD|CTLFLAG_LOCKED,nullptr,0,g15SbaDumpSysctl,"A","");
SYSCTL_PROC(_debug,OID_AUTO,g15g70sba_info,CTLTYPE_STRING|CTLFLAG_RD|CTLFLAG_LOCKED,nullptr,0,g15SbaInfoSysctl,"A","");
// G15 GuC 70 v8h27 (03/12): coerencia CPU->GPU. A Apple (doador ICL) escreve a imagem do contexto novo e o anel pela CPU;
// o i915 faz flush explicito da imagem depois de prepara-la (lrc_init_state/__i915_gem_object_flush_map) e o anel e WC.
// Aqui: no 1o envio de cada contexto, clflush da imagem inteira (LRC) e do anel inteiro; em todo envio, clflush do trecho
// novo do anel (from..to) antes de o tail ir ao GuC. -wex-g15-guc70-noclf desliga. g15ClfN = imagens, aneis, trechos, bytes/1K.
static int g15ClfOn=-1; static uint32_t g15ClfN[4] {};
static void g15ClfCtx(const G15E4Ctx *e,volatile uint32_t *lrc,uint64_t lsz,bool novo,uint32_t from,uint32_t to) {
 if(g15ClfOn<0)g15ClfOn=checkKernelArgument("-wex-g15-guc70-noclf")?0:1;
 if(!g15ClfOn)return;
 uint32_t sz=0; auto rg=g15E7Ring(e,sz);
 if(novo) {
  if(lrc && lsz){const uint32_t n=static_cast<uint32_t>(lsz>0x80000?0x80000:lsz); g15E7Flush(lrc,n); ++g15ClfN[0]; g15ClfN[3]+=n>>10;}
  if(rg && sz && !(sz&(sz-1))){g15E7Flush(rg,sz); ++g15ClfN[1]; g15ClfN[3]+=sz>>10;}
 }
 if(rg && sz>=0x1000 && !(sz&(sz-1))) {
  const uint32_t a=from&(sz-1), b=to&(sz-1); const uint32_t n=(b+sz-a)&(sz-1);
  if(n){
   auto base=reinterpret_cast<volatile uint8_t *>(rg);
   if(a+n<=sz)g15E7Flush(base+a,n); else {g15E7Flush(base+a,sz-a); g15E7Flush(base,n-(sz-a));}
   ++g15ClfN[2];
  }
 }
}
static int g15SynSwSysctl SYSCTL_HANDLER_ARGS {
 (void)arg1;(void)arg2;
 if(g15SynSwOn<0)g15SynSwOn=checkKernelArgument("-wex-g15-guc70-synsw-off")?0:1;
 int v=g15SynSwOn; const int e=sysctl_handle_int(oidp,&v,0,req);
 if(!e && req->newptr)g15SynSwOn=v?1:0;
 return e;
}
static int g15SynSwInfoSysctl SYSCTL_HANDLER_ARGS {
 (void)arg1;(void)arg2;
 char t[128];
 snprintf(t,sizeof(t),"on %d | lri0x2244 %u | ajustados %u | ultimo %08x | trechos %u",g15SynSwOn,g15SynSwN[0],g15SynSwN[1],
  g15SynSwN[2],g15SynSwN[3]);
 return sysctl_handle_string(oidp,t,0,req);
}
SYSCTL_PROC(_debug,OID_AUTO,g15g70synsw,CTLTYPE_INT|CTLFLAG_RW|CTLFLAG_LOCKED,nullptr,0,g15SynSwSysctl,"I","");
SYSCTL_PROC(_debug,OID_AUTO,g15g70synsw_info,CTLTYPE_STRING|CTLFLAG_RD|CTLFLAG_LOCKED,nullptr,0,g15SynSwInfoSysctl,"A","");
static int g15ArbInfoSysctl SYSCTL_HANDLER_ARGS {   // v8h31
 (void)arg1;(void)arg2;
 char t[128];
 snprintf(t,sizeof(t),"on %d | trechos %u | inicio %u | depois_bb %u | sem_noop %u",g15ArbOn,g15ArbN[0],g15ArbN[1],g15ArbN[2],g15ArbN[3]);
 return sysctl_handle_string(oidp,t,0,req);
}
SYSCTL_PROC(_debug,OID_AUTO,g15g70arb_info,CTLTYPE_STRING|CTLFLAG_RD|CTLFLAG_LOCKED,nullptr,0,g15ArbInfoSysctl,"A","");
// v8h17 (03/12): Wa_1607030317/Wa_1607186500/Wa_1607297627 (PRM TGL vol. 14: "When Semaphore/Wait for event does not get
// satisfied, power management logic in CS might decide to Initiate Idle clock gating flows" -> CS trava). O i915 aplica em
// TGL/RKL/DG1/ADL-S/ADL-P como permanente (rcs_engine_wa_init): RING_PSMI_CTL do RCS (0x2050) com
// GEN12_WAIT_FOR_EVENT_POWER_DOWN_DISABLE (bit 7) e GEN8_RC_SEMA_IDLE_MSG_DISABLE (bit 12), registrador mascarado. A Apple
// deixa 0x10. Aplicado com forcewake de render proprio (bit 6) no 1o envio depois de cada carga do GuC e conferido a cada
// 4096 envios (perdas contadas); tambem vai no regset do ADS (o GuC devolve depois de reset de motor).
// -wex-g15-guc70-nopsmi desliga. debug.g15g70psmi_info = on/aplicado/conferido/perdido/ultimo valor lido.
static int g15PsmiOn=-1; static bool g15PsmiOk {}; static uint32_t g15PsmiN[5] {};
static uint32_t g15Mocs[112] {}; static uint32_t g15MocsN {}; static bool g15MocsPub {};   // v8h18
static int g15EngOn=-1; static uint32_t g15EngRb[9] {};   // v8h19: 0-3 RING_MODE lido, 4-7 HWSTAM lido (RCS BCS VCS VECS), 8 aplicacoes
static int g15GsyOn=-1; static uint32_t g15GsyG[3] {};   // v8h22
static void g15PsmiApply(bool check) {
 if(g15PsmiOn<0)g15PsmiOn=checkKernelArgument("-wex-g15-guc70-nopsmi")?0:1;
 auto m=g15HangMmio; if(!g15PsmiOn || !m)return;
 auto r=[&](uint32_t a){return *reinterpret_cast<volatile uint32_t *>(m+a);};
 auto w=[&](uint32_t a,uint32_t v){*reinterpret_cast<volatile uint32_t *>(m+a)=v;};
 static const uint32_t fwr[4] {0xA188,0xA278,0xA540,0xA560}, fwa[4] {0x130044,0xD84,0xD50,0xD70};
 for(auto f:fwr)w(f,0x00400040);
 for(int k=0;k<4;++k)for(int i=0;i<500 && !(r(fwa[k])&0x40);++i)IODelay(10);
 if(!check) {   // v8h19: como o i915/Xe com GuC (start_engine / intel_engine_set_hwsp_writemask) em cada carga do GuC
  if(g15EngOn<0){g15EngOn=(checkKernelArgument("-wex-g15-guc70-noringmode")?0:1)|(checkKernelArgument("-wex-g15-guc70-nohwstam")?0:2);}
  static const uint32_t eb[4] {0x2000,0x22000,0x1C0000,0x1C8000};
  for(int i=0;i<4;++i) {
   if(g15EngOn&1)w(eb[i]+0x29C,0x00080008U);   // RING_MODE: GEN11_GFX_DISABLE_LEGACY_MODE (mascarado)
   if(g15EngOn&2)w(eb[i]+0x98,0xFFFFFFFFU);    // HWSTAM: nenhuma escrita de interrupcao na pagina de status
   g15EngRb[i]=r(eb[i]+0x29C); g15EngRb[4+i]=r(eb[i]+0x98);
  }
  ++g15EngRb[8]; g15MocsN=0; g15MocsPub=false;   // refaz a foto com os valores novos
 }
 // v8h22 (03/12): PRM TGL vol14 "Multicontext preemption tests hang with sampler, sc & hdc not done": Disable GSYNC
 // (0xB0A0 bit 2, kern_tgl_gsync.hpp). O -wex-g15-gsync so agia no envio do modo host; aqui vale no GuC 70 (cada carga do GuC,
 // depois do GDRST e conferido a cada 4096 envios). -wex-g15-guc70-nogsync tira. g15GsyG = aplicado, perdido, ultimo valor.
 if(g15GsyOn<0)g15GsyOn=checkKernelArgument("-wex-g15-guc70-nogsync")?0:1;
 if(g15GsyOn) {
  uint32_t g=r(0xB0A0);
  if(!(g&4)) {
   if(check)++g15GsyG[1];
   if(!(g&0xFF800001U)){w(0xB0A0,g|4);g=r(0xB0A0);++g15GsyG[0];}
  }
  g15GsyG[2]=g;
 }
 uint32_t v=r(0x2050);
 if(check){++g15PsmiN[1]; if((v&0x1080)!=0x1080)++g15PsmiN[2];}
 if((v&0x1080)!=0x1080){w(0x2050,0x10801080U); v=r(0x2050); ++g15PsmiN[0];}
 g15PsmiN[3]=v; g15PsmiN[4]=r(0xD84);
 if(!g15MocsN){   // v8h18: tabela de MOCS da Apple e o que o CS usa nos proprios acessos (diagnostico, so leitura)
  for(int i=0;i<64;++i)g15Mocs[i]=r(0x4000+4*i);          // GEN12_GLOBAL_MOCS 0..63
  for(int i=0;i<32;++i)g15Mocs[64+i]=r(0xB020+4*i);       // LNCFCMOCS 0..31 (2 entradas L3 por registrador)
  static const uint32_t eb[4] {0x2000,0x22000,0x1C0000,0x1C8000};
  for(int i=0;i<4;++i){g15Mocs[96+i]=r(eb[i]+0xC4);g15Mocs[100+i]=r(eb[i]+0x98);g15Mocs[104+i]=r(eb[i]+0x29C);}  // CMD_CCTL, HWSTAM, RING_MODE
  g15Mocs[108]=r(0x4030); g15Mocs[109]=r(0xD84); g15Mocs[110]=r(0x2050); g15Mocs[111]=r(0x9800);
  g15MocsN=1;
 }
 for(auto f:fwr)w(f,0x00400000);
 g15PsmiOk=(v&0x1080)==0x1080 && (!g15GsyOn || (g15GsyG[2]&4));
}
// Imagem do contexto: o PRM TGL vol. 8 lista RC_PSMI_CONTROL (0x50) no estado salvo do CS; se a imagem da Apple tiver o par
// LRI 0x2050, o motor restaura o valor dela a cada troca e a escrita MMIO se perde. Procura nos 1o 256 dw do estado de
// registradores e liga os bits (valor mascarado). g15PsmiI = 0 imagens vistas, 1 com 0x2050, 2 corrigidas, 3 ultimo valor.
static uint32_t g15PsmiI[4] {};
static void g15PsmiImg(volatile uint32_t *lrc) {
 if(g15PsmiOn<0)g15PsmiOn=checkKernelArgument("-wex-g15-guc70-nopsmi")?0:1;
 if(!g15PsmiOn || !lrc)return;
 ++g15PsmiI[0];
 volatile uint32_t *rs=lrc+0x1000/4;
 g15E7Flush(rs,256*4);
 for(uint32_t i=0;i<256;) {
  const uint32_t h=rs[i];
  if((h>>23)==0x22 && !(h>>29)) {
   const uint32_t n=((h&0xFF)+1)/2;
   for(uint32_t k=0;k<n && i+2+2*k<256;++k) {
    if((rs[i+1+2*k]&0x7FFFFC)!=0x2050)continue;
    ++g15PsmiI[1]; volatile uint32_t &v=rs[i+2+2*k]; const uint32_t o=v; g15PsmiI[3]=o;
    if((o&0x1080)!=0x1080){v=o|0x10801080U; g15Clf(&v); __asm__ volatile("mfence":::"memory"); ++g15PsmiI[2];}
   }
   i+=1+2*n;
  } else ++i;
 }
}
static int g15PsmiSysctl SYSCTL_HANDLER_ARGS {
 (void)arg1;(void)arg2;
 if(g15MocsN && !g15MocsPub){g15MocsPub=true;IORegistryEntry::getRegistryRoot()->setProperty("G15Guc70Mocs",g15Mocs,sizeof(g15Mocs));}   // v8h18
 char t[512];
 snprintf(t,sizeof(t),"on %d | aplicado %u | conferido %u | perdido %u | 0x2050 %08x | ack %08x | img %u/%u/%u ult %08x"
  " | eng %d x%u mode %x/%x/%x/%x hwstam %x/%x/%x/%x | semctxbb %d vazio %d ptr %08x | 2580 %d | gsync %d x%u/%u %08x | fr %d n %u | psel %d %u/%u/%u | clf %d %u/%u/%u %uK",
  g15PsmiOn,g15PsmiN[0],g15PsmiN[1],g15PsmiN[2],g15PsmiN[3],g15PsmiN[4],g15PsmiI[0],g15PsmiI[1],g15PsmiI[2],g15PsmiI[3],
  g15EngOn,g15EngRb[8],g15EngRb[0],g15EngRb[1],g15EngRb[2],g15EngRb[3],g15EngRb[4],g15EngRb[5],g15EngRb[6],g15EngRb[7],
  (int)g15NoCtxBB,(int)g15CtxBBVazio,__atomic_load_n(&tglCPSCounts[3],__ATOMIC_RELAXED),(int)g15Cs2580,g15GsyOn,g15GsyG[0],g15GsyG[1],g15GsyG[2],g15ForceRestore,g15FrN,g15PselOn,g15PselN[0],g15PselN[1],g15PselN[2],g15ClfOn,g15ClfN[0],g15ClfN[1],g15ClfN[2],g15ClfN[3]);
 return sysctl_handle_string(oidp,t,0,req);
}
SYSCTL_PROC(_debug,OID_AUTO,g15g70psmi_info,CTLTYPE_STRING|CTLFLAG_RD|CTLFLAG_LOCKED,nullptr,0,g15PsmiSysctl,"A","");
// G15 GuC 70 v8h32 (03/12): captura da imagem do contexto novo (suspeita do usuario: a Apple monta a LRC do RCS por
// software, com cara de ICL; o i915 usa a imagem salva pelo proprio HW). So leitura. No 1o envio de cada contexto novo
// do RCS: copia g15LcW dw do estado (LRC+0x1000) ANTES de qualquer ajuste nosso (PSMI, tail). Nos envios seguintes,
// quando o head salvo (+0x1014) muda (o HW salvou o contexto ao menos uma vez), compara com a imagem na memoria, par a
// par das LRI da Apple: G15LrcDiff = estatisticas + tabela por registrador. Junto, o histograma dos argumentos r8/r9 do
// submitWorkItem (ignorados pelo envio 70) e dos bits baixos do descritor. Na trava, a copia do contexto travado (nunca
// salvo) vai para G15LrcHang. -wex-g15-guc70-nolrccap desliga.
static constexpr uint32_t g15LcN=8, g15LcW=3072, g15LcR=512, g15LcMax=400;
struct G15LcSlot {uint64_t key; uint32_t head0, id, used; uint32_t a[g15LcW];};
static G15LcSlot g15LcS[g15LcN] {};
struct G15LcReg {uint32_t reg, idx, seen, chg, a0, aLast, bLast, flags;};   // flags: b0 valor da Apple varia, b1 offset mudou
static G15LcReg g15LcT[g15LcR] {};
// st: 0 copias, 1 comparados, 2 slot roubado (cheio), 3 dw diferentes fora dos valores de LRI (ultimo), 4 dw de LRI (pares)
// na ultima, 5 tabela cheia, 6 checagens sem save, 7 entradas da tabela, 8 ligado, 9 fim do parse (dw), 10 copias da trava,
// 11 id da trava, 12 argumentos distintos, 13 argumentos fora da tabela
static uint32_t g15LcSt[16] {};
struct G15LcArg {uint32_t r8, r9, dlo, d1, n;};
static G15LcArg g15LcArgs[32] {};
static uint32_t g15LcHang[1024] {};
// v8h33: imagens completas (Apple e HW) da 1a e da 10a comparacao: G15LrcFull = 4 x g15LcW dw (A1 B1 A2 B2)
static uint32_t g15LcFull[4][g15LcW] {}; static uint32_t g15LcFullN {};
// v8h33: vigia do EIR do RCS (0x20B0) a cada envio do RCS: 1a vez nao nulo -> instante, id, pid, d0, tail, EIR, ESR
// (G15LrcEir = 0 vezes nao nulo, 1 ms, 2 id, 3 pid, 4 d0, 5 tail, 6 EIR, 7 ESR, 8 envios ate entao, 9 ultimo EIR visto,
// 10 ms do ultimo, 11 id do ultimo). -wex-g15-guc70-noeir desliga.
static uint32_t g15LcEir[12] {}; static int g15LcEirOn=-1;
static int g15LcOn=-1, g15LcUse {};
static bool g15LcEnabled() {
 if(g15LcOn<0){g15LcOn=checkKernelArgument("-wex-g15-guc70-nolrccap")?0:1; g15LcSt[8]=static_cast<uint32_t>(g15LcOn);}
 return g15LcOn && g15LcSt[1]<g15LcMax;
}
static void g15LcArg(uint32_t r8,uint32_t r9,uint32_t d0,uint32_t d1) {
 if(g15LcOn==0)return;
 const uint32_t dlo=d0&0xFFF, dh=d1&0xE0000000U;
 for(uint32_t i=0;i<32;++i) {
  auto &a=g15LcArgs[i];
  if(a.n && a.r8==r8 && a.r9==r9 && a.dlo==dlo && a.d1==dh){++a.n;return;}
  if(!a.n){a.r8=r8;a.r9=r9;a.dlo=dlo;a.d1=dh;a.n=1;++g15LcSt[12];return;}
 }
 ++g15LcSt[13];
}
template<class F> static uint32_t g15LcParse(const uint32_t *a,F f) {   // percorre as LRI da imagem: f(reg, idx do valor)
 uint32_t i=0, pares=0;
 while(i<g15LcW) {
  const uint32_t h=a[i];
  if(h==0x05000000U)break;   // MI_BATCH_BUFFER_END
  if((h>>29)==0 && ((h>>23)&0x3F)==0x22) {
   const uint32_t len=(h&0xFF)+2;
   for(uint32_t j=i+1;j+1<i+len && j+1<g15LcW;j+=2){f(a[j],j+1);++pares;}
   i+=len;
  } else ++i;
 }
 g15LcSt[9]=i; return pares;
}
static void g15LcNew(uint64_t key,volatile uint32_t *lrc,uint32_t id) {
 if(!g15LcEnabled())return;
 G15LcSlot *sl=nullptr;
 for(auto &x:g15LcS)if(x.key==key){sl=&x;break;}
 if(!sl)for(auto &x:g15LcS)if(!x.key){sl=&x;break;}
 if(!sl){sl=&g15LcS[0];for(auto &x:g15LcS)if(x.used<sl->used)sl=&x;++g15LcSt[2];}
 g15E7Flush(lrc+0x1000/4,g15LcW*4); __asm__ volatile("mfence":::"memory");
 for(uint32_t i=0;i<g15LcW;++i)sl->a[i]=lrc[0x1000/4+i];
 sl->key=key; sl->head0=lrc[0x1014/4]; sl->id=id; sl->used=++g15LcUse; ++g15LcSt[0];
}
// v8h33: o HW do Gen12 salva GFX_AUX_TABLE_BASE (0x4200/0x4204) nos dw 0xC6..0xC9 do estado (onde a Apple poe LRI para o
// registrador 0x0) e tem NOPs nos dw 0x4B..0x4F (onde a Apple poe LRI(2) 0x4204/0x4200). Aqui a imagem nova fica com o
// layout do HW: o par vai para 0xC6..0xC9 e 0x4B..0x4F viram MI_NOOP. So se o padrao da Apple bater exatamente.
// -wex-g15-guc70-noauxfix desliga. g15LcSt[14] = corrigidas, [15] = padrao diferente (nao mexe).
static int g15AuxOn=-1;
static void g15AuxFix(volatile uint32_t *lrc) {
 if(g15AuxOn<0)g15AuxOn=checkKernelArgument("-wex-g15-guc70-noauxfix")?0:1;
 if(!g15AuxOn)return;
 volatile uint32_t *x=lrc+0x1000/4;
 g15E7Flush(x,0x400); __asm__ volatile("mfence":::"memory");
 const uint32_t h=x[0x4B];
 if((h>>29)!=0 || ((h>>23)&0x3F)!=0x22 || (h&0xFF)!=3 || x[0x4C]!=0x4204 || x[0x4E]!=0x4200 ||
    x[0xC6]!=0 || x[0xC7]!=0 || x[0xC8]!=0 || x[0xC9]!=0){++g15LcSt[15];return;}
 const uint32_t lo=x[0x4F], hi=x[0x4D];
 x[0xC6]=0x4200; x[0xC7]=lo; x[0xC8]=0x4204; x[0xC9]=hi;
 for(uint32_t i=0x4B;i<=0x4F;++i)x[i]=0;
 __asm__ volatile("mfence":::"memory"); g15E7Flush(x,0x400); __asm__ volatile("mfence":::"memory");
 ++g15LcSt[14];
}
// G15 GuC 70 v8h34 (03/12): a parte de render do modelo de contexto da Apple nao e a do Gen12 (v8h33: SO_BUFFER no lugar
// do SO_DECL_LIST, ~25 comandos 3D zerados, PIPELINE_SELECT diferente). O i915, quando nao tem imagem salva pelo HW,
// carrega o contexto com CTX_CTRL_ENGINE_CTX_RESTORE_INHIBIT (CTX_CONTROL bit 0): o HW nao restaura o contexto do motor
// (so o do anel: anel, PDPs, BB por contexto). Aqui: no 1o envio de cada contexto novo do RCS, liga o bit na imagem; nos
// envios seguintes, assim que o head salvo muda (o HW salvou a imagem dele), desliga o bit (0x00010000). Se o bit voltar
// ligado num contexto ja liberado, desliga de novo e conta. -wex-g15-guc70-noinhibit desliga.
// g15InhSt: 0 ligados, 1 liberados (bit desligado depois do save), 2 religados achados (bit voltou), 3 tabela cheia,
// 4 CTX_CONTROL fora do lugar (nao mexe), 5 pendentes agora, 6 envios checados de contextos liberados
static constexpr uint32_t g15InhN=128;
struct G15InhE {uint64_t key; uint32_t head0;};
static G15InhE g15InhP[g15InhN] {};
static uint32_t g15InhSt[8] {};
static int g15InhOn=-1;
static bool g15InhCtl(volatile uint32_t *lrc) {   // CTX_CONTROL no dw 3 do estado (LRI do i915/gen12: dw 2 = 0x2244)
 volatile uint32_t *x=lrc+0x1000/4;
 return x[2]==0x2244;
}
static void g15InhNew(uint64_t key,volatile uint32_t *lrc) {
 if(g15InhOn<0)g15InhOn=checkKernelArgument("-wex-g15-guc70-inhibit")?1:0;   // v8h34b: desligado por padrao (v8h34 = gpuRestart a cada 20-30 s)
 if(!g15InhOn)return;
 volatile uint32_t *x=lrc+0x1000/4;
 g15E7Flush(x,0x40); __asm__ volatile("mfence":::"memory");
 if(!g15InhCtl(lrc)){++g15InhSt[4];return;}
 G15InhE *p=nullptr;
 for(auto &q:g15InhP)if(q.key==key){p=&q;break;}
 if(!p)for(auto &q:g15InhP)if(!q.key){p=&q;break;}
 if(!p){++g15InhSt[3];return;}
 x[3]=x[3]|0x00010001U;
 __asm__ volatile("mfence":::"memory"); g15E7Flush(x,0x40); __asm__ volatile("mfence":::"memory");
 p->key=key; p->head0=lrc[0x1014/4]; ++g15InhSt[0]; ++g15InhSt[5];
}
static void g15InhSeen(uint64_t key,volatile uint32_t *lrc) {
 if(g15InhOn<=0)return;
 volatile uint32_t *x=lrc+0x1000/4;
 g15E7Flush(x,0x40); __asm__ volatile("mfence":::"memory");
 if(!g15InhCtl(lrc))return;
 for(auto &q:g15InhP)if(q.key==key) {
  if(lrc[0x1014/4]==q.head0)return;   // o HW ainda nao salvou: o bit fica
  x[3]=(x[3]&~1U)|0x00010000U;
  __asm__ volatile("mfence":::"memory"); g15E7Flush(x,0x40); __asm__ volatile("mfence":::"memory");
  q.key=0; ++g15InhSt[1]; if(g15InhSt[5])--g15InhSt[5];
  return;
 }
 ++g15InhSt[6];
 if(x[3]&1U){x[3]=(x[3]&~1U)|0x00010000U; __asm__ volatile("mfence":::"memory"); g15E7Flush(x,0x40); ++g15InhSt[2];}
}
static void g15InhDrop(uint64_t key) {for(auto &q:g15InhP)if(q.key==key){q.key=0;if(g15InhSt[5])--g15InhSt[5];}}
static int g15InhInfoSysctl SYSCTL_HANDLER_ARGS {
 (void)arg1;(void)arg2;
 char t[160];
 snprintf(t,sizeof(t),"on %d | ligados %u | liberados %u | religados %u | cheia %u | fora %u | pendentes %u | checados %u",
  g15InhOn,g15InhSt[0],g15InhSt[1],g15InhSt[2],g15InhSt[3],g15InhSt[4],g15InhSt[5],g15InhSt[6]);
 return sysctl_handle_string(oidp,t,0,req);
}
SYSCTL_PROC(_debug,OID_AUTO,g15g70inh_info,CTLTYPE_STRING|CTLFLAG_RD|CTLFLAG_LOCKED,nullptr,0,g15InhInfoSysctl,"A","");
static void g15EirCheck(uint32_t id,uint32_t pid,uint32_t d0,uint32_t tail) {
 if(g15LcEirOn<0)g15LcEirOn=checkKernelArgument("-wex-g15-guc70-noeir")?0:1;
 if(!g15LcEirOn || !g15HangMmio)return;
 const uint32_t v=*reinterpret_cast<volatile uint32_t *>(g15HangMmio+0x20B0);
 if(!v || v==0xFFFFFFFFU)return;
 uint64_t now=0; absolutetime_to_nanoseconds(mach_absolute_time(),&now);
 const uint32_t ms=static_cast<uint32_t>(now/1000000ULL);
 if(!g15LcEir[0]){g15LcEir[1]=ms;g15LcEir[2]=id;g15LcEir[3]=pid;g15LcEir[4]=d0;g15LcEir[5]=tail;g15LcEir[6]=v;
  g15LcEir[7]=*reinterpret_cast<volatile uint32_t *>(g15HangMmio+0x20B8);g15LcEir[8]=g15E4St[0];}
 ++g15LcEir[0]; g15LcEir[9]=v; g15LcEir[10]=ms; g15LcEir[11]=id;
}
static void g15LcCheck(uint64_t key,volatile uint32_t *lrc) {
 if(g15LcOn<=0)return;
 G15LcSlot *sl=nullptr;
 for(auto &x:g15LcS)if(x.key==key){sl=&x;break;}
 if(!sl)return;
 g15E7Flush(lrc+0x1000/4,0x40); __asm__ volatile("mfence":::"memory");
 if(lrc[0x1014/4]==sl->head0){++g15LcSt[6];return;}
 g15E7Flush(lrc+0x1000/4,g15LcW*4); __asm__ volatile("mfence":::"memory");
 const volatile uint32_t *b=lrc+0x1000/4;
 static bool val[g15LcW]; bzero(val,sizeof(val));
 const uint32_t pares=g15LcParse(sl->a,[&](uint32_t reg,uint32_t idx) {
  val[idx]=true;
  const uint32_t av=sl->a[idx], bv=b[idx];
  G15LcReg *t=nullptr;
  for(uint32_t k=0;k<g15LcSt[7];++k)if(g15LcT[k].reg==reg && g15LcT[k].idx==idx){t=&g15LcT[k];break;}
  if(!t) {
   if(g15LcSt[7]>=g15LcR){++g15LcSt[5];return;}
   t=&g15LcT[g15LcSt[7]++]; t->reg=reg; t->idx=idx; t->a0=av;
  }
  ++t->seen; if(av!=bv)++t->chg;
  if(av!=t->a0)t->flags|=1;
  if(b[idx-1]!=reg)t->flags|=2;
  t->aLast=av; t->bLast=bv;
 });
 uint32_t outros=0;
 for(uint32_t i=0;i<g15LcSt[9] && i<g15LcW;++i)if(!val[i] && sl->a[i]!=b[i])++outros;
 g15LcSt[3]=outros; g15LcSt[4]=pares; ++g15LcSt[1];
 if(g15LcSt[1]==1 || g15LcSt[1]==10) {   // v8h33
  const uint32_t k=g15LcSt[1]==1?0:2;
  for(uint32_t i=0;i<g15LcW;++i){g15LcFull[k][i]=sl->a[i];g15LcFull[k+1][i]=b[i];}
  ++g15LcFullN;
 }
 sl->key=0;
}
static void g15LcHangSnap(uint32_t id) {
 if(g15LcOn<=0 || !id)return;
 for(auto &x:g15LcS)if(x.key && x.id==id){for(uint32_t i=0;i<1024;++i)g15LcHang[i]=x.a[i];++g15LcSt[10];g15LcSt[11]=id;return;}
}
static void g15LcPublish() {
 if(g15LcOn<=0)return;
 static uint32_t buf[16+32*5+g15LcR*8];
 bzero(buf,sizeof(buf));
 memcpy(buf,g15LcSt,sizeof(g15LcSt)); memcpy(buf+16,g15LcArgs,sizeof(g15LcArgs));
 const uint32_t n=g15LcSt[7]<g15LcR?g15LcSt[7]:g15LcR;
 memcpy(buf+16+32*5,g15LcT,n*sizeof(G15LcReg));
 IORegistryEntry::getRegistryRoot()->setProperty("G15LrcDiff",buf,static_cast<unsigned>((16+32*5+n*8)*4));
 static uint32_t fullPub {};
 if(g15LcFullN!=fullPub){fullPub=g15LcFullN;
  IORegistryEntry::getRegistryRoot()->setProperty("G15LrcFull",g15LcFull,static_cast<unsigned>(sizeof(g15LcFull)));}
 IORegistryEntry::getRegistryRoot()->setProperty("G15LrcEir",g15LcEir,sizeof(g15LcEir));
}
static uint64_t g15E4Submit(void *,uint32_t uk,const uint32_t *desc,uint32_t cs,uint32_t r8,uint32_t r9,uint32_t tail) {
 static const uint32_t cls[6] {0,4,3,1,5,2};
 const uint32_t d0=desc[0], gc=(cs&0xFF)<6?cls[cs&0xFF]:5;
 const auto hc=reinterpret_cast<const uint8_t *>(desc)-0x89;
 if(gc>3)g15E4Panic("classe invalida",cs,d0,0);
 auto buf=*reinterpret_cast<uint8_t *const *>(hc+0x98);
 auto lrc=buf?*reinterpret_cast<volatile uint32_t *const *>(buf+0x38):nullptr;
 const uint64_t lsz=buf?*reinterpret_cast<const uint64_t *>(buf+0x20):0;
 if(!lrc || (reinterpret_cast<uint64_t>(lrc)>>47)!=0x1FFFF || lsz<0x2000 || (reinterpret_cast<uint64_t>(lrc)&0xFFF))
  g15E4Panic("LRC sem endereco CPU",d0,static_cast<uint32_t>(reinterpret_cast<uint64_t>(buf)),static_cast<uint32_t>(lsz));
 IOLockLock(g15E4Lock);
 auto &s=g15E4St; ++s[0]; ++g15E3Seen[2];
 if(!g15PsmiOk || !(s[0]&0xFFF))g15PsmiApply(g15PsmiOk);   // v8h17
 s[9]=d0; s[10]=tail; s[11]=cs; s[19]|=1U<<gc; s[20]=uk; ++g15E8Cls[gc&3];
 g15LcArg(r8,r9,d0,desc[1]);   // v8h32
 const uint64_t key=reinterpret_cast<uint64_t>(hc);
 G15E4Ctx *e=g15E4Find(key);
 if(e && e->lrc!=(d0>>12)){++s[6];g15E4Drop(e,false);e=nullptr;}
 if(!e) {
  const uint16_t id=g15E4IdAlloc();
  e=id?g15E4Insert(key):nullptr;
  if(!e)g15E4Panic("sem id/tabela cheia",id,s[7],d0);
  e->lrc=d0>>12; e->id=id; e->cls=static_cast<uint8_t>(gc); e->st=5;
  if(gc==0 && lsz>=0x1000+g15LcW*4)g15LcNew(key,lrc,id);   // v8h32: antes de qualquer ajuste nosso
  if(gc==0)g15AuxFix(lrc);   // v8h33
  if(gc==0)g15InhNew(key,lrc);   // v8h34
  if(gc==0)g15PsmiImg(lrc);   // v8h17
  ++s[1]; if(++s[7]>s[8])s[8]=s[7];
  e->cpu=lrc; g15ClfCtx(e,lrc,lsz,true,0,0);   // v8h27: imagem e anel inteiros no 1o envio
 }
 else if(gc==0 && lsz>=0x1000+g15LcW*4)g15LcCheck(key,lrc);   // v8h32
 if(e && e->st!=5 && gc==0)g15InhSeen(key,lrc);   // v8h34 (contexto ja enviado antes)
 s[12]=e->id; g15E4LastHc=key; g15E4LastLrc=lrc; e->cpu=lrc; e->d0=d0;
 if(g15E4SelfPid) {   // etapa 8: dono do envio (o submit roda na thread do app; 0 = kernel)
  const int p=reinterpret_cast<int (*)()>(g15E4SelfPid)();
  e->ts=static_cast<uint32_t>(g15E8Now()/1000000000ULL);
  if(p>0){e->pid=static_cast<uint32_t>(p);if(s[15] && e->pid==s[15])g15E8WsTask=*reinterpret_cast<void *const *>(hc+0x58);}
 }
 if(gc==0)g15EirCheck(e->id,e->pid,d0,tail);   // v8h33
 if(g15V8HSt[5] && g15V8hHeld(e) && (g15E7Dead || (g15E8BanN && g15E8IsBanned(e))))g15V8hReleaseAll();   // v8h
 g15Clf(lrc+0x101C/4); __asm__ volatile("mfence":::"memory"); const uint32_t v8old=lrc[0x101C/4];   // v8: so o trecho novo
 const uint32_t v8from=g15V8hEnd(e);   // v8h: retido -> o trecho novo comeca no tail retido
 g15Trace(1,e->id|(static_cast<uint32_t>(e->cls)<<20),v8from,tail);   // v8h38
 g15SynSwFix(e,v8from,tail);   // v8h11
 g15PselFix(e,v8from,tail);    // v8h26
 g15ArbFix(e,v8from,tail);     // v8h31 (depois do Psel: ele procura o NOOP de alinhamento)
 g15SbaFix(e,v8from,tail);     // v8h35 (Wa_1607854226 no batch de midia do VADriver)
 g15FinWait(e);                // v8h37: o motor nao pode estar fechando outro contexto
 g15ClfCtx(e,lrc,lsz,false,v8from,tail);   // v8h27: trecho novo do anel
 if(g15SLOn())g15SLSubmit(e,v8from,tail,gc);   // v8d
 // v8h: espera de serializacao ainda nao satisfeita (ou contexto ja retido) -> o trecho fica no host: o tail nao vai a LRC
 // nem ao GuC ate o slot chegar (g15V8hPump). Fora: tarefa banida e GuC parado seguem o caminho antigo.
 if(g15V8hOn() && !g15E7Dead && !(g15E8BanN && g15E8IsBanned(e))) {
  g15V8hPump();
  if(g15V8hTry(e,v8from,tail)){g15Trace(2,e->id|(static_cast<uint32_t>(e->cls)<<20),v8from,tail);IOLockUnlock(g15E4Lock);return 1;}
 }
 lrc[0x101C/4]=tail; g15Clf(lrc+0x101C/4); __asm__ volatile("mfence":::"memory");
 // Etapa 8: tarefa banida -> o trabalho e descartado aqui (head = tail) e o stamp concluido; nada vai ao GuC
 if(g15E8BanN && g15E8IsBanned(e)) {
  XEGUCV8HFast::clearOwnSent(e->ownIdx,e->ownSent);
  if(g15V8()){g15V8Skip(e,v8old,tail);++g15V8C[4];}   // v8: vai ao GuC como NOP + stamps
  else {g15E8BanSubmit(e,tail);IOLockUnlock(g15E4Lock);return 1;}
 }
 // Etapa 7: com o GuC parado (ENGINE_FAILURE) o tail fica so na LRC; a recuperacao reenvia todo contexto com trabalho.
 if(g15E7Dead){XEGUCV8HFast::clearOwnSent(e->ownIdx,e->ownSent);++g15E7[25];if(g15SLOn())g15SLAdd(10,0xFF,gc,tail,e->id,e->pid,0);IOLockUnlock(g15E4Lock);return 1;}
 g15E4Run(e,tail);
 IOLockUnlock(g15E4Lock);
 return 1;
}
// registra (st 5) e liga/escalona o contexto no GuC 70 (sob g15E4Lock; o tail ja esta na LRC)
static void g15E4Run(G15E4Ctx *e,uint32_t tail) {
 auto &s=g15E4St; const uint32_t gc=e->cls, d0=e->d0;
 if(e->st==5) {   // novo, ou vindo de antes de uma recarga do GuC (etapa 7)
  // REGISTER_CONTEXT: flags KMD, idx, classe, mascara logica 1, wq 0, hwlrca = dw0 do descritor
  const uint32_t reg[12] {0x4502,1,e->id,gc,1,0,0,0,0,0,g15HwLrca(d0),0};
  if(g15SLOn())g15SLAdd(13,0xFF,gc,d0,e->id,e->pid,0);   // v8e
  g15E4Send(reg,12);
  // politicas do i915 (guc_context_policy_init_v70): prioridade KMD_NORMAL 2, quantum 1 ms, preempcao 640 ms, slpc 0
  uint32_t pol[10] {0x100B,e->id,(0x2003U<<16)|1,2,(0x2001U<<16)|1,g15E6Pol(0),(0x2002U<<16)|1,g15E6Pol(1),(0x2005U<<16)|1,0};
  g15E4Send(pol,10);
  e->st=1;
 }
 // Etapa 5: MODE_SET enable e SCHED_CONTEXT como FAST_REQUEST (__guc_add_request do i915: o MODE_DONE do enable chega
 // depois, pelo leitor; o H2G e em ordem, entao um SCHED_CONTEXT logo atras ja vale). -wex-g15-guc70-e4req = REQUEST.
 if(e->st!=3) {
  const uint32_t q[3] {0x1001,e->id,1};
  if(g15SLOn())g15SLAdd(14,0xFF,gc,tail,e->id,e->pid,static_cast<uint32_t>(g15E5PendOn));   // v8e: ligar (aux = pendentes)
  if(g15E5Req){g15E4Want(0x1002,e->id,1);g15E4Send(q,3);g15E4Wait(0x1002,e->id);g15E4Want(0,0);}
  else {__atomic_add_fetch(&g15E5PendOn,1,__ATOMIC_RELAXED);g15E4Fast(q,3);}
  e->st=3; ++s[2];
 } else {
  const uint32_t q[2] {0x1000,e->id};
  if(g15SLOn())g15SLAdd(19,0xFF,gc,tail,e->id,e->pid,0);   // v8e: SCHED_CONTEXT
  if(g15E5Req)g15E4Send(q,2); else g15E4Fast(q,2);
  ++s[3];
 }
}
// IGScheduler4::cleanupSharedPrivateData(this, hc): original = invalidateTLB(guc) + DetachContextDescFromGucContext (33).
// v8h7 (02/12): o Detach NAO e codigo morto. O initSharedPrivateData (sem gancho) faz o Attach: aloca uma vaga na
// tabela de contextos da Apple (allocContextId, ate 0x400 contextos GuC 33 com as entradas de 72 bytes no buffer
// guc+0x68) e poe o LRCA no hash guc+0xa30. O coletor (IGGarbageCollector, 1 s) so solta um contexto quando
// IGHardwareContext::check -> IGScheduler4::isContextIdle -> IGHardwareGuC::isKmdContextIdle diz ocioso: LRCA no hash e
// campo +0x50 da entrada = 0; LRCA fora do hash = "ocupado" para sempre. Sem o Detach as vagas nunca voltavam: com
// ~42 mil contextos a tabela enchia, o Attach dos novos falhava e NENHUM contexto novo era mais coletado (acumulo de
// contextos de processos mortos -> IDs do GuC 70 esgotados -> panic; Galerias de 02/12). O Detach so mexe em memoria
// (hash, releaseContextId, sem MMIO nem H2G). -wex-g15-guc70-nodetach volta ao comportamento antigo.
static void (*g15E4Detach)(void *,const void *) {};
static uint32_t g15E4DetachN {};
// v8h8 (02/12): IGScheduler4::isContextIdle(hc) (0x1e030, vtable+0x168) e a pergunta do coletor da Apple
// (IGHardwareContext::check) antes de soltar um contexto. O original vai ao isKmdContextIdle do 33, que le um campo do
// pool de contextos que so o firmware 33 escreve: no 70 o contexto valia "ocioso" logo apos o Attach, mesmo com trabalho
// na GPU. Aqui a resposta e a do GuC 70 (como o i915 so solta o contexto com os pedidos aposentados): ocupado so se esta
// ligado no GuC (st 3) com a LRC andando (head != tail) ou com trecho retido na fila do host; nao registrado, st 5
// (fora do GuC depois da recarga) ou tarefa banida = ocioso (nada mais vai rodar; o PreFree completa os stamps). GuC
// parado (recuperacao) = ocupado ate a recarga. Lock ocupado = ocupado (o coletor tenta de novo em 1 s).
// G15Guc70GcIdle: chamadas, ociosos, ocupados (LRC andando), ocupados (retido), lock/GuC parado.
// -wex-g15-guc70-nogcidle volta ao original.
// v8h14 (02/12): tambem ocupado enquanto o contexto ainda esta CARREGADO no motor (RING_START do motor = o da imagem e a
// fila de execucao valida, EXECLIST_STATUS bit 3). Provado na v8h13 (Galeria 141 s): o GuC parou de responder esperando o
// MODE_DONE do desligamento (MODE_SET 0, g15E4Drop) do contexto 227, que estava no RCS com o anel terminado; EXECLIST do
// RCS = Pending Load + Preempt to Idle Pending + Two Pending Loads (PRM): o preempt-to-idle de um contexto residente com
// uma carga nova chegando trava o motor e o reset nao fica pronto (engfail). E o papel do campo do firmware 33 que o
// isKmdContextIdle lia, e do i915: o contexto so e solto depois que o motor troca para outro (barreira do motor no
// intel_context_unpin). G15Guc70GcIdle[5] = ocupados por estarem no motor. -wex-g15-guc70-noresid desliga.
static uint32_t g15GcIdleSt[6] {};
static bool g15GcIdle(void *,const uint8_t *hc) {
 ++g15GcIdleSt[0];
 if(g15E7Dead || !g15E4Lock || !IOLockTryLock(g15E4Lock)){++g15GcIdleSt[4];return false;}
 bool idle=true;
 if(auto e=g15E4Find(reinterpret_cast<uint64_t>(hc))) {
  if(e->st==3 && !(g15E8BanN && g15E8IsBanned(e))) {
   if(g15V8HSt[5] && g15V8hHeld(e)){idle=false;++g15GcIdleSt[3];}
   else if(e->cpu) {
    g15Clf(e->cpu+0x1000/4); __asm__ volatile("mfence":::"memory");
    if((e->cpu[0x1014/4]&0x1FFFFC)!=(e->cpu[0x101C/4]&0x1FFFF8)){idle=false;++g15GcIdleSt[2];}
    else {   // v8h14: ainda no motor?
     if(g15GcResid<0)g15GcResid=checkKernelArgument("-wex-g15-guc70-noresid")?0:1;
     static const uint32_t eb[4] {0x2000,0x1C0000,0x1C8000,0x22000};   // classe GuC -> base do motor
     if(g15GcResid && g15HangMmio) {
      auto r=[&](uint32_t o){return *reinterpret_cast<volatile uint32_t *>(g15HangMmio+o);};
      const uint32_t b=eb[e->cls&3], rs=e->cpu[0x1024/4]&~0xFFFU;
      if(rs && (r(b+0x38)&~0xFFFU)==rs && (r(b+0x234)&8)){idle=false;++g15GcIdleSt[5];}
     }
    }
   }
  }
 }
 IOLockUnlock(g15E4Lock);
 if(idle)++g15GcIdleSt[1];
 return idle;
}
static void g15E4Free(void *sched,const uint8_t *hc) {
 void *guc=sched?*reinterpret_cast<void *const *>(static_cast<const uint8_t *>(sched)+0x488):nullptr;
 if(guc && g15E4InvTlb)g15E4InvTlb(guc);
 if(guc && hc && g15E4Detach){g15E4Detach(guc,hc+0x89);++g15E4DetachN;}
 IOLockLock(g15E4Lock);
 ++g15E4St[4];
 if(auto e=g15E4FindAny(reinterpret_cast<uint64_t>(hc)))g15E4Drop(e); else ++g15E4St[14];
 IOLockUnlock(g15E4Lock);
}
// Etapa 5: interrupcao GuC->host. A Apple ja liga o GUC2HOST no hardware (IGInterruptBridge::enableInterrupts grava
// GUC_SG_INTR_ENABLE 0x190038 = 0x80400000, MASK 0x1900E8 = 0) e a ponte entrega o bit 15 da identidade do GuC (DW0 bit 25)
// como 'igih' (indice 45) -> handleHardwareGuCToHostInterrupt -> interruptOccurred -> handleSoftwareGuCToHostInterrupt
// (0x22464) no workloop. Patch na entrada: le o G2H 70 (o original lia o CTB 33 e o log 33).
static void g15E5Irq(void *,void *,int) {
 ++g15E4St[21];
 if(!g15Ct70Up_[0] || g15E7Busy)return;   // CTB 70 ainda nao subiu; etapa 7: recuperacao le o G2H ela mesma
 uint32_t dummy[4],rn=0; g15Ct70Recv(0x10000,dummy,rn);
}
// Etapa 5: isGuCIdle/isContextIdle. No 33 liam a WQ da Apple e o process desc (+0x5a78) que o GuC 70 nao escreve (davam
// "ocioso" sempre). No 70: ocioso = em todo contexto ligado o head salvo na LRC (+0x1014) alcancou o tail (+0x101C) e o
// head vivo dos aneis RCS/BCS/VCS/VECS = tail. Sem bloquear: lock ocupado -> "ocupado" (o waitForGpuIdle tenta de novo).
static bool g15E5Idle() {
 auto &s=g15E4St;
 if(!g15E4Lock || !IOLockTryLock(g15E4Lock)){++s[25];return false;}
 bool idle=!g15V8HSt[5];   // v8h: trecho retido = ocupado
 for(uint32_t i=0,n=0;i<g15E4TabN && n<s[7] && idle;++i) {
  auto &e=g15E4Tab[i]; if(!e.st)continue; ++n;
  if(e.st!=3 || !e.cpu)continue;
  g15Clf(e.cpu+0x1000/4); __asm__ volatile("mfence":::"memory");
  if((e.cpu[0x1014/4]&0x1FFFFC)!=(e.cpu[0x101C/4]&0x1FFFF8))idle=false;
 }
 IOLockUnlock(g15E4Lock);
 if(idle && g15HangMmio) {
  static const uint32_t rings[4] {0x2000,0x22000,0x1C0000,0x1C8000};
  for(auto rb:rings) {
   const uint32_t h=*reinterpret_cast<volatile uint32_t *>(g15HangMmio+rb+0x34), t=*reinterpret_cast<volatile uint32_t *>(g15HangMmio+rb+0x30);
   if((h&0x1FFFFC)!=(t&0x1FFFF8)){idle=false;break;}
  }
 }
 if(!idle)++s[25];
 return idle;
}
static bool g15E5GucIdle(void *) {++g15E4St[24];return g15E5Idle();}
static bool g15E5CtxIdle(void *,uint32_t) {++g15E4St[26];return g15E5Idle();}
// Vigia da etapa 4 (a cada 10 s depois dos 25 s): publica G15Guc70E4 e panica com o estado se o 1o envio nao veio,
// se o envio parou com trabalho pendente no RCS por 30 s, ou se o WindowServer nao subiu em ~3 min.
static uintptr_t g15E4ProcName {};
// Etapa 6 v5: governador de frequencia proprio no modo GuC 70. A Apple nao chama o pmNotify no modo firmware (v4: 0
// janelas), entao a GT ficava em RPn (300 MHz). A cada 20 ms: g15GovPick (ocupacao pelo RC6, o mesmo do host) e, se mudou,
// GEN6_RPNSWREQ 0xA008 = f<<23 (unidades de 16,67 MHz) com forcewake GT num bit proprio (5). Desligar: debug.g15gtgov=0
// (para de pedir) ou -wex-g15-guc70-norps. Registro G15Guc70Rps = {pedidos, ultimo pedido, RPSTAT, caps}.
static thread_call_t g15E6RpsCall {};
// Etapa 8 (passos 3 e 4): +4 GT_PERF_LIMIT_REASONS 0x1381A8 (por que a GT nao passa de 1200 MHz), +5 HUC_STATUS2 0xD3B0
// (bit 7 = HuC verificado), +6 RPSTAT com forcewake, +7 leituras; uma vez por segundo, com o forcewake GT num bit proprio (5)
// +8/+9 MSR 0x601 VR_CURRENT_CONFIG (PL4: bits 12:0 em 1/8 A, bit 31 trava) baixo/alto, +10/+11 MSR 0x610 PKG_POWER_LIMIT
// (PL1 bits 14:0, PL2 bits 46:32, unidades do 0x606) baixo/alto, +12 MSR 0x606 (unidades): o teto de 1200 MHz e PL4 so no
// macOS (o Fedora chega a 1450): ver se o X86PlatformPlugin baixa o PL4. So leitura.
// 8b: +13 GEN6_RP_STATE_LIMITS (MCHBAR 0x145994: teto de razao da GT dado pelo BIOS/pcode, bits 7:0 em 50 MHz).
static uint32_t g15E6Rps[14] {};
static uint64_t g15Rdmsr(uint32_t m) {uint32_t lo,hi;__asm__ volatile("rdmsr":"=a"(lo),"=d"(hi):"c"(m));return (static_cast<uint64_t>(hi)<<32)|lo;}
// Teto de 1200 MHz (04/12): leitura pela caixa de correio OC (MSR 0x150), so sob pedido do root:
// sudo sysctl -w debug.g15ocmbox=1, depois sysctl debug.g15ocmbox_info. Por plano (0 nucleos, 1 GT, 2 cache):
// cmd 0x16 = ler IccMax (bits 9:0 em 1/4 A; throttled/throttlestop-linux), cmd 0x10 = ler V/F (razao max 7:0, alvo
// 19:8 em 1/1024 V, modo 20, offset 31:21 com sinal / 1,024 mV). Pedido = bit 63 | cmd << 32 | plano << 40; espera o
// bit 63 cair (ate 1 ms); resposta: codigo de conclusao nos bits 39:32 (0 = ok). So comandos de leitura; nada e gravado.
static uint64_t g15OcRes[3][2] {}; static uint32_t g15OcN {};
static uint64_t g15OcCmd(uint32_t cmd,uint32_t plane) {
 const uint64_t v=(1ULL<<63)|(static_cast<uint64_t>(cmd&0xFF)<<32)|(static_cast<uint64_t>(plane&7)<<40);
 __asm__ volatile("wrmsr"::"c"(0x150U),"a"(static_cast<uint32_t>(v)),"d"(static_cast<uint32_t>(v>>32)));
 uint64_t r=0; for(int i=0;i<1000;++i){r=g15Rdmsr(0x150);if(!(r>>63))break;IODelay(1);}
 return r;
}
static int g15OcSysctl SYSCTL_HANDLER_ARGS {
 (void)arg1;(void)arg2; int v=0; const int e=sysctl_handle_int(oidp,&v,0,req);
 if(e || !req->newptr || v!=1)return e;
 for(uint32_t p=0;p<3;++p){g15OcRes[p][0]=g15OcCmd(0x16,p);g15OcRes[p][1]=g15OcCmd(0x10,p);}
 ++g15OcN; return 0;
}
static int g15OcInfoSysctl SYSCTL_HANDLER_ARGS {
 (void)arg1;(void)arg2;
 static const char *nm[3] {"nucleos","GT","cache"};
 char t[600]; size_t L=0; t[0]=0;
 L+=snprintf(t+L,sizeof(t)-L,"leituras %u",g15OcN);
 for(int p=0;p<3 && L<sizeof(t);++p) {
  const uint64_t a=g15OcRes[p][0], b=g15OcRes[p][1];
  const uint32_t q=static_cast<uint32_t>(a&0x3FF); int off=static_cast<int>((b>>21)&0x7FF); if(off>=0x400)off-=0x800;
  L+=snprintf(t+L,sizeof(t)-L," | %s iccmax %u.%02u A (st %02x raw %016llx) razao %u alvo %u mV modo %u offset %d mV (st %02x raw %016llx)",
   nm[p],q/4,(q%4)*25,static_cast<uint32_t>((a>>32)&0xFF),a,static_cast<uint32_t>(b&0xFF),static_cast<uint32_t>(((b>>8)&0xFFF)*1000/1024),
   static_cast<uint32_t>((b>>20)&1),off*1000/1024,static_cast<uint32_t>((b>>32)&0xFF),b);
 }
 return sysctl_handle_string(oidp,t,0,req);
}
// MSRs de energia (04/12), so leitura e so desta lista (MSR fora dela pode dar #GP): sysctl debug.g15msr_info.
static const uint32_t g15MsrList[] {0x1A2,0x1AD,0x1B0,0x1FC,0x601,0x606,0x610,0x615,0x638,0x63A,0x640,
 0x642,0x64C,0x64F,0x65C,0x770,0x771,0x774};
static int g15MsrInfoSysctl SYSCTL_HANDLER_ARGS {
 (void)arg1;(void)arg2;
 static char t[1200]; size_t L=0; t[0]=0;
 for(auto m:g15MsrList) if(L<sizeof(t)-1) L+=snprintf(t+L,sizeof(t)-L,"%s%x %016llx",L?" | ":"",m,g15Rdmsr(m));
 return sysctl_handle_string(oidp,t,0,req);
}
SYSCTL_PROC(_debug,OID_AUTO,g15msr_info,CTLTYPE_STRING|CTLFLAG_RD|CTLFLAG_LOCKED,nullptr,0,g15MsrInfoSysctl,"A","");
// PL1 do pacote (04/12): saiu daqui para o IntelHybridCores 0.4.0 (hcpl1=55,157, debug.hc_pl1_info).
SYSCTL_PROC(_debug,OID_AUTO,g15ocmbox,CTLTYPE_INT|CTLFLAG_RW|CTLFLAG_LOCKED,nullptr,0,g15OcSysctl,"I","");
SYSCTL_PROC(_debug,OID_AUTO,g15ocmbox_info,CTLTYPE_STRING|CTLFLAG_RD|CTLFLAG_LOCKED,nullptr,0,g15OcInfoSysctl,"A","");
static void g15E6RpsFire(thread_call_param_t,thread_call_param_t) {
 auto m=g15HangMmio;
 if(m && g15GtGov) {
  auto r=[&](uint32_t a){return *reinterpret_cast<volatile uint32_t *>(m+a);};
  // SLPC (04/12): com -wex-g15-guc70-slpc a frequencia e do GuC; aqui so leitura (nada de 0xA008).
  const uint32_t caps=r(0x145998), f=g15Slpc()?0U:g15GovPick(m,caps);
  if(f) {
   const uint32_t enc=(f*3)<<23;
   if(enc!=g15E6Rps[1]) {
    *reinterpret_cast<volatile uint32_t *>(m+0xA188)=0x00200020;
    for(int i=0;i<500 && !(r(0x130044)&0x20);++i)IODelay(10);
    *reinterpret_cast<volatile uint32_t *>(m+0xA008)=enc; (void)r(0xA008);
    const uint32_t st=r(0xA01C);
    *reinterpret_cast<volatile uint32_t *>(m+0xA188)=0x00200000;
    g15E6Rps[1]=enc; ++g15E6Rps[0];
    g15Trace(7,0,enc,st);   // traco tipo 7: pedido de frequencia do governador (a1 RPNSWREQ, a2 RPSTAT)
   }
  }
  g15E6Rps[2]=r(0xA01C); g15E6Rps[3]=caps;
  if(g15Slpc()) {   // traco tipo 7, origem 1: mudanca vista no pedido (0xA008, gravado pelo SLPC) ou no RPSTAT (sem forcewake)
   static uint32_t lastReq=0,lastSt=0;
   const uint32_t req=r(0xA008)&(0x1FFU<<23), st=g15E6Rps[2]&(0x1FFU<<23);
   if((req && req!=lastReq) || (st && st!=lastSt)){g15Trace(7,1,r(0xA008),g15E6Rps[2]); if(req)lastReq=req; if(st)lastSt=st;}
  }
  static uint32_t tick=0;
  if(++tick>=50) {
   tick=0;
   *reinterpret_cast<volatile uint32_t *>(m+0xA188)=0x00200020;
   for(int i=0;i<500 && !(r(0x130044)&0x20);++i)IODelay(10);
   g15E6Rps[4]=r(0x1381A8); g15E6Rps[5]=r(0xD3B0); g15E6Rps[6]=r(0xA01C); ++g15E6Rps[7];
   const uint64_t vr=g15Rdmsr(0x601), pl=g15Rdmsr(0x610);
   g15E6Rps[8]=static_cast<uint32_t>(vr); g15E6Rps[9]=static_cast<uint32_t>(vr>>32);
   g15E6Rps[10]=static_cast<uint32_t>(pl); g15E6Rps[11]=static_cast<uint32_t>(pl>>32); g15E6Rps[12]=static_cast<uint32_t>(g15Rdmsr(0x606)); g15E6Rps[13]=r(0x145994);
   if(g15Slpc() && g15SlpcSt[1]==3 && !checkKernelArgument("-wex-g15-guc70-slpc-noarat")) {   // SLPC: ARAT continua desmascarado
    const uint32_t v=r(0xA168); g15SlpcSt[13]=v;
    if(v&0x200U){*reinterpret_cast<volatile uint32_t *>(m+0xA168)=v&~0x200U; ++g15SlpcSt[14];}
   }
   if(g15GucRc() && g15GucRcSt[0]) {   // GuCRC: o host regravou HW_ENABLE/EI_MODE?
    auto &g=g15GucRcSt; const uint32_t v=r(0xA090); ++g[6]; g[7]=v;
    if(v&0x88000000U){++g[4]; g[5]=v; *reinterpret_cast<volatile uint32_t *>(m+0xA090)=v&~0x88000000U;}
   }
   {   // PG_ENABLE como o Windows (teste do teto de 1200)
    const int w=g15PgGet(); const uint32_t v=r(0xA210); g15PgSt[0]=v; g15PgSt[1]=r(0xA0C4); ++g15PgSt[4];
    if(w>=0) {
     if(w && !g15PgSt[1]) *reinterpret_cast<volatile uint32_t *>(m+0xA0C4)=0x19;
     if(v!=static_cast<uint32_t>(w)) {
      static bool once=false; if(once)++g15PgSt[3]; once=true; ++g15PgSt[2];
      *reinterpret_cast<volatile uint32_t *>(m+0xA210)=static_cast<uint32_t>(w);
     }
    }
   }
   *reinterpret_cast<volatile uint32_t *>(m+0xA188)=0x00200000;
  }
 }
 uint64_t dl; clock_interval_to_deadline(20,kMillisecondScale,&dl); thread_call_enter_delayed(g15E6RpsCall,dl);
}
static void g15E6RpsStart() {
 if(g15E6RpsCall || checkKernelArgument("-wex-g15-guc70-norps"))return;
 g15E6RpsCall=thread_call_allocate(g15E6RpsFire,nullptr);
 if(g15E6RpsCall){uint64_t dl;clock_interval_to_deadline(20,kMillisecondScale,&dl);thread_call_enter_delayed(g15E6RpsCall,dl);}
}
// Etapa 6: leitura dos WAs de motor/contexto a cada volta da vigia, com forcewake RENDER num bit proprio (5).
// G15Guc70E6Wa = {0x20A0, 0x20E0, 0x20EC, 0xE4F4, 0xE48C, 0xE18C, 0x7018, 0x7300, 0x7304, 0xB004, 0xB020, 0xFDC,
// amostras, amostras com algum bit faltando, mascara dos que ja faltaram (bit i = registrador i), ack}
static uint32_t g15E6Wa[16] {};
static void g15E6Tick(volatile uint8_t *m) {
 if(!m)return;
 auto r=[&](uint32_t a){return *reinterpret_cast<volatile uint32_t *>(m+a);};
 *reinterpret_cast<volatile uint32_t *>(m+0xA278)=0x00200020;
 uint32_t ack=0; for(int i=0;i<500 && !((ack=r(0xD84))&0x20);++i)IODelay(10);
 static const uint32_t regs[12] {0x20A0,0x20E0,0x20EC,0xE4F4,0xE48C,0xE18C,0x7018,0x7300,0x7304,0xB004,0xB020,0xFDC};
 const uint32_t need[12] {1U<<19,g15E6[7]?(1U<<14):0,1U<<1,(1U<<8)|(1U<<14),1U<<9,1U<<15,1U<<13,1U<<6,1U<<9,0,0,0};
 bool bad=false;
 for(int i=0;i<12;++i){const uint32_t v=r(regs[i]);g15E6Wa[i]=v;if((v&need[i])!=need[i]){bad=true;g15E6Wa[14]|=1U<<i;}}
 *reinterpret_cast<volatile uint32_t *>(m+0xA278)=0x00200000;
 ++g15E6Wa[12]; if(bad)++g15E6Wa[13]; g15E6Wa[15]=ack;
 IORegistryEntry::getRegistryRoot()->setProperty("G15Guc70E6Wa",g15E6Wa,sizeof(g15E6Wa));
 IORegistryEntry::getRegistryRoot()->setProperty("G15Guc70E6",g15E6,sizeof(g15E6));
}
static void g15E4Census();   // v8h5
// v9 (08/12, WhateverXe#294, moliyu): o 0xC000 (GUC_STATUS) fica no dominio FORCEWAKE_GT; lido sem forcewake ele pode
// pegar a transicao do GuC RC6 (ex.: 0x800101ec / 0x800301ec, UKERNEL 0x01) e o vigia panicava com a GT sadia (panic
// de 08/12 11:13: 1a leitura 0x800101ec, a seguinte ja 0x8005f0ec). Se a leitura crua nao der READY, confirma com
// forcewake GT num bit proprio (8) e ate 20 ms antes de agir. Conta [transitorios, confirmados] em G15GucC000Fix.
// -xeguc-no-c000fix volta ao comportamento antigo.
static uint32_t g15GsFix[2] {};
static uint32_t g15GsConfirm(uint32_t raw,bool stopOnBusy) {
 auto m=g15HangMmio;
 if(!m || !raw || raw==0xFFFFFFFFU || ((raw>>8)&0xFF)==0xF0)return raw;
 static int off=-1; if(off<0)off=checkKernelArgument("-xeguc-no-c000fix")?1:0;
 if(off)return raw;
 auto r=[&](uint32_t a){return *reinterpret_cast<volatile uint32_t *>(m+a);};
 *reinterpret_cast<volatile uint32_t *>(m+0xA188)=0x01000100U;
 for(int i=0;i<500 && !(r(0x130044)&0x100);++i)IODelay(10);
 uint32_t gs=r(0xC000);
 for(int us=0;us<20000 && ((gs>>8)&0xFF)!=0xF0;us+=100) {
  if(stopOnBusy && (g15E7Busy || g15E7Dead))break;
  IODelay(100); gs=r(0xC000);
 }
 *reinterpret_cast<volatile uint32_t *>(m+0xA188)=0x01000000U;
 ++g15GsFix[((gs>>8)&0xFF)==0xF0?0:1];
 IORegistryEntry::getRegistryRoot()->setProperty("G15GucC000Fix",g15GsFix,sizeof(g15GsFix));
 return gs;
}
static bool g15E4Tick() {
 auto &s=g15E4St; ++s[16];
 auto m=g15HangMmio;
 auto r=[&](uint32_t a){return m?*reinterpret_cast<volatile uint32_t *>(m+a):0U;};
 if(!s[15] && g15E4ProcName) {
  for(int pid=1;pid<3000 && !s[15];++pid) {
   char nm[32] {}; reinterpret_cast<void (*)(int,char *,int)>(g15E4ProcName)(pid,nm,sizeof(nm));
   if(!strcmp(nm,"WindowServer"))s[15]=pid;
  }
 }
 {   // etapa 5: G2H tambem pela vigia (conta se havia algo que a interrupcao nao leu)
  const uint32_t before=g15Ct70Rx[1]; uint32_t dummy[4],rn=0; if(!g15E7Busy)g15Ct70Recv(0x10000,dummy,rn);
  if(g15Ct70Rx[1]!=before)++s[31];
 }
 if(!checkKernelArgument("-wex-g15-guc70-nowaread"))g15E6Tick(m);
 g15E6RpsStart();
 if(!g15E7Busy)g15E7Golden();   // etapa 7: golden contexts no ADS (RCS da imagem segura da Apple; demais de um contexto ocioso)
 IORegistryEntry::getRegistryRoot()->setProperty("G15Guc70E7",g15E7,sizeof(g15E7));
 IORegistryEntry::getRegistryRoot()->setProperty("G15Guc70E8",g15E8,sizeof(g15E8));IORegistryEntry::getRegistryRoot()->setProperty("G15Guc70V8",g15V8C,sizeof(g15V8C));
 IORegistryEntry::getRegistryRoot()->setProperty("G15Guc70StampIdx",g15SiStat,sizeof(g15SiStat));
 if(g15CapHdr[0]){static uint8_t cap[32+sizeof(g15CapBuf)]; memcpy(cap,g15CapHdr,32); memcpy(cap+32,g15CapBuf,g15CapLen);
  IORegistryEntry::getRegistryRoot()->setProperty("G15Guc70Capture",cap,32+g15CapLen);}
 IORegistryEntry::getRegistryRoot()->setProperty("G15Guc70V8h",g15V8HSt,sizeof(g15V8HSt));
 IORegistryEntry::getRegistryRoot()->setProperty("G15Guc70V8hFast",g15V8hFastSt,sizeof(g15V8hFastSt));
 g15E7HtFixOn();
 IORegistryEntry::getRegistryRoot()->setProperty("G15Guc70E7HtFix",g15E7HtFixSt,sizeof(g15E7HtFixSt));
 IORegistryEntry::getRegistryRoot()->setProperty("G15Guc70Rps",g15E6Rps,sizeof(g15E6Rps));
 if(g15Slpc())IORegistryEntry::getRegistryRoot()->setProperty("G15Guc70Slpc",g15SlpcSt,sizeof(g15SlpcSt));
 IORegistryEntry::getRegistryRoot()->setProperty("G15Guc70Cls",g15E8Cls,sizeof(g15E8Cls));
 IORegistryEntry::getRegistryRoot()->setProperty("G15Guc70Cat",g15E8CatLog,sizeof(g15E8CatLog));
 IORegistryEntry::getRegistryRoot()->setProperty("G15Guc70SemW",g15SemW,sizeof(g15SemW));
 if(g15SLOn())g15SLSample();
 g15V8NoSerial();   // v8e
 s[23]=static_cast<uint32_t>(g15E5PendOn); s[27]=r(0x190038); s[28]=r(0x1900E8); s[29]=r(0x130044); s[30]=r(0xA188);
 IORegistryEntry::getRegistryRoot()->setProperty("G15Guc70E4St",s,sizeof(g15E4St));
 g15E4Census();
 IORegistryEntry::getRegistryRoot()->setProperty("G15Guc70E4Ev",g15E4Ev,sizeof(g15E4Ev));
 IORegistryEntry::getRegistryRoot()->setProperty("G15Guc70E5Rx",g15Ct70Rx,sizeof(g15Ct70Rx));
 if(!s[0])g15E4Panic("vigia: nenhum submit",s[16],0,0);
 const bool pend=(r(0x2034)&0x1FFFFC)!=(r(0x2030)&0x1FFFF8);
 if(s[0]==s[17] && pend)++s[18]; else s[18]=0;
 s[17]=s[0];
 if(s[18]>=3) {
  if(g15E7HangPanic())g15E4Panic("vigia: envio parado com RCS pendente 30s",s[18],r(0x2034),r(0x2030));
  s[18]=0; __atomic_or_fetch(&g15E7Want,1U,__ATOMIC_RELAXED); g15E7Kick(0,4);   // etapa 7: recuperacao
 }
 // Etapa 5 v2 (29/11: 1 trava sem panic no desktop ao abrir um app pesado): a vigia passa a pegar GPU parada com o
 // sistema vivo. (a) cada anel com trabalho pendente e head parado por 30 s; (b) reset/falha de motor/crash do GuC
 // (sem recuperacao ate a etapa 7, o desktop congela: melhor panicar com o estado); (c) GuC fora do READY ou status de
 // CTB com erro. -wex-g15-guc70-vigiafraca volta a vigia da etapa 4.
 static int fraca=-1; if(fraca<0)fraca=checkKernelArgument("-wex-g15-guc70-vigiafraca")?1:0;
 if(!fraca) {
  static const uint32_t rb[4] {0x2000,0x22000,0x1C0000,0x1C8000};
  static uint32_t lastH[4] {}, still[4] {};
  for(int i=0;i<4;++i) {
   const uint32_t h=r(rb[i]+0x34)&0x1FFFFC, t=r(rb[i]+0x30)&0x1FFFF8;
   if(h!=t && h==lastH[i])++still[i]; else still[i]=0;
   lastH[i]=h;
   if(still[i]>=3) {
    if(g15E7HangPanic())g15E4Panic("vigia: anel parado 30s com trabalho (anel, head, tail)",static_cast<uint32_t>(i),h,t);
    still[i]=0; __atomic_or_fetch(&g15E7Want,1U<<i,__ATOMIC_RELAXED); g15E7Kick(0,4);   // etapa 7: recuperacao
   }
  }
  auto &e=g15E4Ev;
  // etapa 7: reset/falha de motor viram recuperacao; so crash/excecao do GuC (0x8004/0x8005) panicam
  if(g15E7HangPanic() ? (e[3] || e[4] || e[9]) : g15E7[30]!=0)
   g15E4Panic("vigia: G2H de reset/falha de motor/crash (reset, engfail, crash)",e[3],e[4],g15E7HangPanic()?e[9]:g15E7[30]);
  const uint32_t gs0=r(0xC000);
  if(!g15E7Busy && !g15E7Dead && gs0 && gs0!=0xFFFFFFFFU && ((gs0>>8)&0xFF)!=0xF0) {
   const uint32_t gs=g15GsConfirm(gs0,true);
   if(!g15E7Busy && !g15E7Dead && gs && gs!=0xFFFFFFFFU && ((gs>>8)&0xFF)!=0xF0) {
    // confirmado com forcewake: recuperacao completa (limitada pelo fusivel de 10 em 60 s); panic so com -hangpanic
    // ou com -xeguc-no-c000fix (comportamento antigo)
    if(g15E7HangPanic() || checkKernelArgument("-xeguc-no-c000fix"))g15E4Panic("vigia: GuC saiu do READY (c000; crua, confirmada)",gs0,gs,0);
    g15E7Dead=1; __atomic_or_fetch(&g15E7Want,0x10U,__ATOMIC_RELAXED); g15E7Kick(0,7);
   }
  }
  if(auto c=g15Guc70CtbVa;c && !g15E7Busy){g15Clf(c);g15Clf(c+0x800/4);__asm__ volatile("mfence":::"memory");
   if(c[2] || c[0x202])g15E4Panic("vigia: status de CTB com erro (H2G, G2H)",c[2],c[0x202],0);}
 }
 if(!s[15] && s[16]>=16)g15E4Panic("vigia: sem WindowServer em ~3 min",s[16],0,0);
 return true;
}
// Patch no lugar da entrada (12 bytes): movabs rax,fn; jmp rax. Confere o prologo do disco antes.
static const char *g15E3Entry(KernelPatcher &patcher,mach_vm_address_t address,size_t size,uint32_t off,const uint8_t (&pro)[12],const void *fn) {
 if(size<off+12)return "Size";
 auto site=reinterpret_cast<uint8_t *>(address+off);
 if(memcmp(site,pro,12))return "Mismatch";
 uint8_t rep[12] {0x48,0xb8,0,0,0,0,0,0,0,0,0xff,0xe0};
 const auto p=reinterpret_cast<uint64_t>(fn); memcpy(rep+2,&p,8);
 KernelPatcher::LookupPatch patch {&kextIntelTGL,pro,rep,12,1};
 patcher.applyLookupPatch(&patch,site,13);patcher.clearError();
 return memcmp(site,rep,12)?"PatchFailed":"Ready";
}
// 8b v8f (02/12): distribuicao dos indices de stamp como na producao. IGScheduler4::getNextStampIndex(cs,prio)
// (0x1e15a, vtable+0x140) so pula para IGScheduler::getNextStampIndex(cs), que devolve o proprio cs: TODA tarefa de
// RCS ganhava o indice 0 (e o video o 3, o BCS o 2, que na LUT normal tambem sao do RCS). Com o serializeSubmission
// (flag 0x10 do IGScheduler4) cada envio espera o valor anterior do PROPRIO indice: apps diferentes ficavam numa fila
// unica na GPU (o escritor parado atras do proximo = ENGINE_FAILURE, v8d2). IGGuC (0x1be78) e IGScheduler5 (0x38112):
// RCS por grupo de prioridade (IGAccelTask::getRCSStampIndex(prio) guarda um por tarefa e prioridade), grupos
// 0-3, 4-7, 8-19, 20-23, rodando dentro do grupo; outros motores rodam na faixa da LUT do cs (24-31, 32-35, 36-43,
// 44-51, 52-59; 60-63 = display). Com accel+0x1190 & 0x18000 (layout SCI) fica o original (indice = cs).
// IGScheduler4::rebind (0x1ddbe, vtable+0x1d0) devolve 0xFFFFFFFF e o IGHardwareContext::updateSchedPriority grava isso
// no canal (anel+0x38 = -1) quando um app muda a prioridade da fila: aqui devolve o indice atual (sem trocar).
// -wex-g15-guc70-nostampidx desliga tudo; -wex-g15-guc70-stampidxrcs so o RCS (video e BCS no original).
static bool g15SiRcsOnly {};
static uint32_t g15StampIdx(void *sched,uint32_t cs,uint8_t g) {
 auto accel=*reinterpret_cast<uint8_t **>(static_cast<uint8_t *>(sched)+0x10);
 if(!accel || (*reinterpret_cast<volatile uint32_t *>(accel+0x1190)&0x18000)){__atomic_add_fetch(&g15SiStat[5],1,__ATOMIC_RELAXED);return cs;}
 static const uint8_t lo[7] {0,24,32,36,44,52,60}, hi[7] {23,31,35,43,51,59,63};
 static const uint8_t glo[4] {0,4,8,20}, ghi[4] {3,7,19,23};
 if(cs==0) {
  if(g>3)g=3;
  const uint32_t n=__atomic_fetch_add(&g15SiCnt[g],1,__ATOMIC_RELAXED);
  __atomic_add_fetch(&g15SiStat[g],1,__ATOMIC_RELAXED);
  return glo[g]+n%(ghi[g]-glo[g]+1U);
 }
 if(cs>=6 || g15SiRcsOnly){__atomic_add_fetch(&g15SiStat[g15SiRcsOnly?8:5],1,__ATOMIC_RELAXED);return cs;}
 if(g15E7Lut && (g15E7Lut[lo[cs]]!=cs || g15E7Lut[hi[cs]]!=cs)){__atomic_add_fetch(&g15SiStat[5],1,__ATOMIC_RELAXED);return cs;}
 const uint32_t n=__atomic_fetch_add(&g15SiCnt[8+cs],1,__ATOMIC_RELAXED);
 __atomic_add_fetch(&g15SiStat[4],1,__ATOMIC_RELAXED);
 return lo[cs]+n%(hi[cs]-lo[cs]+1U);
}
static uint32_t g15StampRebind(void *,void *hc,uint8_t) {
 __atomic_add_fetch(&g15SiStat[6],1,__ATOMIC_RELAXED);
 auto ch=hc?*reinterpret_cast<uint8_t **>(static_cast<uint8_t *>(hc)+0xB8):nullptr;
 auto ring=ch?*reinterpret_cast<uint8_t **>(ch+0x130):nullptr;
 const int32_t idx=ring?*reinterpret_cast<int32_t *>(ring+0x38):-1;
 if(idx<0 || idx>63)__atomic_add_fetch(&g15SiStat[7],1,__ATOMIC_RELAXED);
 return static_cast<uint32_t>(idx);
}
// Etapa 7 v6: liberacao na ordem do i915 (guc_lrc_desc_unpin: desliga e desregistra no GuC e espera o DEREGISTER_DONE
// antes de soltar a memoria do contexto). O IGHardwareContext::free (16.0.0, 0x7c5d8) solta o anel (hc+0xb0) e o canal
// (hc+0xb8) ANTES do cleanupSharedPrivateData (vtable+0x138, nosso g15E4Free): com kill -9 o GuC podia rodar um contexto
// com o anel ja solto (CAT errors em rajada no R1, contextos "morrendo"). Patch no lugar em free+0x4a (0x7c622, 12 bytes:
// mov rdi,[rbx+0xb0]; test rdi,rdi; je +6) -> movabs rax,thunk; call rax. O thunk chama g15E7PreFree(hc = rbx), refaz o
// mov/test e, com o anel nulo, pula o release (retorno +6, como o je). -wex-g15-guc70-nopre desliga.
static uint32_t g15E7PreN {}, g15E7PreHit {};
extern "C" __attribute__((used)) void g15E7PreFree(const uint8_t *hc) {
 ++g15E7PreN;
 if(!g15E4Lock || !hc)return;
 IOLockLock(g15E4Lock);
 if(auto e=g15E4FindAny(reinterpret_cast<uint64_t>(hc))){++g15E7PreHit;g15E4Drop(e);}
 IOLockUnlock(g15E4Lock);
 g15E7[39]=g15E7PreHit;
}
// v8h5: censo da tabela (a cada 10 s, G15Guc70Tab): 0 entradas, 1 st1, 2 st3, 3 st5, 4 ociosas (head = tail na LRC),
// 5 retidas no host, 6 sem envio ha mais de 60 s, 7 pid morto, 8 fora do top 4, 9 achadas so pela varredura, 10 frees
// (IGHardwareContext::free), 11 frees com entrada, 12..19 top 4 (pid, entradas), 20 mais antigo (s sem envio),
// 21 Detach da Apple chamados (v8h7), 22 Detach resolvido
static uintptr_t g15E4ProcFind {}, g15E4ProcRele {};
static uint32_t g15E4Tab2[24] {};
static void g15E4Census() {
 uint32_t t[24] {};
 if(!g15E4Lock || !IOLockTryLock(g15E4Lock))return;
 const uint32_t now=static_cast<uint32_t>(g15E8Now()/1000000000ULL);
 uint32_t pid[4] {}, cnt[4] {};
 for(uint32_t i=0;i<g15E4TabN;++i) {
  auto &e=g15E4Tab[i]; if(!e.st)continue; ++t[0];
  if(e.st==1)++t[1]; else if(e.st==3)++t[2]; else if(e.st==5)++t[3];
  if(e.cpu){g15Clf(e.cpu+0x1000/4); __asm__ volatile("mfence":::"memory"); if((e.cpu[0x1014/4]&0x1FFFFC)==(e.cpu[0x101C/4]&0x1FFFF8))++t[4];}
  if(g15V8HSt[5] && g15V8hHeld(&e))++t[5];
  const uint32_t age=e.ts&&now>=e.ts?now-e.ts:0; if(age>60)++t[6]; if(age>t[20])t[20]=age;
  if(g15E4ProcFind && e.pid) {
   void *pr=reinterpret_cast<void *(*)(int)>(g15E4ProcFind)(static_cast<int>(e.pid));
   if(!pr)++t[7]; else if(g15E4ProcRele)reinterpret_cast<int (*)(void *)>(g15E4ProcRele)(pr);
  }
  uint32_t k=0; while(k<4 && cnt[k] && pid[k]!=e.pid)++k;
  if(k<4){pid[k]=e.pid;++cnt[k];} else ++t[8];
 }
 IOLockUnlock(g15E4Lock);
 t[9]=g15E4ScanHit; t[10]=g15E7PreN; t[11]=g15E7PreHit; t[21]=g15E4DetachN; t[22]=g15E4Detach?1:0;   // v8h7
 for(uint32_t k=0;k<4;++k){t[12+2*k]=pid[k];t[13+2*k]=cnt[k];}
 memcpy(g15E4Tab2,t,sizeof(t));
 // v8h6: primeiro censo com 150+ contextos de pid morto congela o registro de stamps (os ~10 s antes do acumulo)
 static bool frozen {};
 if(t[7]>=150 && !frozen && g15SLOn()){frozen=true; g15SLAdd(22,0xFF,0,t[7],t[0],0,t[20]);}
 g15SLEmDump();
 IORegistryEntry::getRegistryRoot()->setProperty("G15Guc70GcIdle",g15GcIdleSt,sizeof(g15GcIdleSt));   // v8h8
 IORegistryEntry::getRegistryRoot()->setProperty("G15Guc70Tab",g15E4Tab2,sizeof(g15E4Tab2));
 g15LcPublish();   // v8h32
}
extern "C" void g15E7FreeThunk();
__asm__(
 ".text\n.p2align 4\n_g15E7FreeThunk:\n"
 " subq $8,%rsp\n"
 " movq %rbx,%rdi\n"
 " call _g15E7PreFree\n"
 " addq $8,%rsp\n"
 " movq 0xb0(%rbx),%rdi\n"
 " testq %rdi,%rdi\n"
 " jnz 1f\n"
 " addq $6,(%rsp)\n"
 "1: ret\n");
static const char *g15E7PatchFree(KernelPatcher &patcher,mach_vm_address_t address,size_t size) {
 static const uint8_t pro[12] {0x48,0x8b,0xbb,0xb0,0x00,0x00,0x00,0x48,0x85,0xff,0x74,0x06};
 if(size<0x7c622+12)return "Size";
 auto site=reinterpret_cast<uint8_t *>(address+0x7c622);
 if(memcmp(site,pro,12))return "Mismatch";
 uint8_t rep[12] {0x48,0xb8,0,0,0,0,0,0,0,0,0xff,0xd0};
 const auto f=reinterpret_cast<uint64_t>(&g15E7FreeThunk); memcpy(rep+2,&f,8);
 KernelPatcher::LookupPatch patch {&kextIntelTGL,pro,rep,12,1};
 patcher.applyLookupPatch(&patch,site,13);patcher.clearError();
 return memcmp(site,rep,12)?"PatchFailed":"Ready";
}
static bool g15G70RouteSleep(KernelPatcher &patcher,mach_vm_address_t address,size_t size);
static void g15E3Install(KernelPatcher &patcher,mach_vm_address_t address,size_t size) {
 static const uint8_t pCtb[12] {0x55,0x48,0x89,0xe5,0x41,0x56,0x53,0x48,0x83,0xec,0x20,0x49};   // 0x203e6
 static const uint8_t pAct[12] {0x55,0x48,0x89,0xe5,0x48,0x89,0xf8,0x48,0x8b,0xbf,0x10,0x0a};   // 0x21810
 static const uint8_t pMmio[12] {0x55,0x48,0x89,0xe5,0x41,0x57,0x41,0x56,0x41,0x55,0x41,0x54};  // 0x2265a
 static const uint8_t pSub[12] {0x55,0x48,0x89,0xe5,0x41,0x57,0x41,0x56,0x41,0x55,0x41,0x54};   // 0x21baa
 static const uint8_t pCln[12] {0x55,0x48,0x89,0xe5,0x41,0x56,0x53,0x48,0x89,0xf3,0x49,0x89};   // 0x1e126
 static const uint8_t pIrq[12] {0x55,0x48,0x89,0xe5,0x41,0x56,0x53,0x48,0x83,0xec,0x20,0x49};   // 0x22464 handleSoftwareGuCToHostInterrupt
 static const uint8_t pGIdl[12] {0x55,0x48,0x89,0xe5,0x41,0x57,0x41,0x56,0x53,0x50,0x41,0xb6};  // 0x22382 isGuCIdle
 static const uint8_t pCIdl[12] {0x55,0x48,0x89,0xe5,0x41,0x57,0x41,0x56,0x41,0x55,0x41,0x54};  // 0x21b2c isContextIdle
 // etapa 4 (padrao): envio 70 definitivo + DEREGISTER no cleanupSharedPrivateData; -wex-g15-guc70-e3 = teste da etapa 3
 const bool e4=!checkKernelArgument("-wex-g15-guc70-e3");
 if(e4) {
  if(!g15E4Lock)g15E4Lock=IOLockAlloc();
  if(!g15Ct70RxLock)g15Ct70RxLock=IOLockAlloc();
  g15E5Req=checkKernelArgument("-wex-g15-guc70-e4req");
  g15E4InvTlb=reinterpret_cast<void (*)(void *)>(patcher.solveSymbol<mach_vm_address_t>(kextIntelTGL.loadIndex,
   "__ZN13IGHardwareGuC13invalidateTLBEv",address,size)); patcher.clearError();
  if(!checkKernelArgument("-wex-g15-guc70-nodetach")) {   // v8h7
   const auto d=patcher.solveSymbol<mach_vm_address_t>(kextIntelTGL.loadIndex,
    "__ZN13IGHardwareGuC31DetachContextDescFromGucContextERK21SGfxContextDescriptor",address,size); patcher.clearError();
   static const uint8_t pro[] {0x55,0x48,0x89,0xe5,0x41,0x57,0x41,0x56,0x41,0x55,0x41,0x54,0x53};
   if(d==address+0x22102 && !memcmp(reinterpret_cast<void *>(d),pro,sizeof(pro)))
    g15E4Detach=reinterpret_cast<void (*)(void *,const void *)>(d);
  }
  g15E4ProcName=patcher.solveSymbol(KernelPatcher::KernelID,"_proc_name"); patcher.clearError();
  g15E4SelfPid=patcher.solveSymbol(KernelPatcher::KernelID,"_proc_selfpid"); patcher.clearError();   // etapa 8
  g15E4ProcFind=patcher.solveSymbol(KernelPatcher::KernelID,"_proc_find"); patcher.clearError();   // v8h5: censo
  g15E4ProcRele=patcher.solveSymbol(KernelPatcher::KernelID,"_proc_rele"); patcher.clearError();
  // etapa 7: imagem limpa do contexto (restoreFromSafeImage + PDPs + registradores do anel, como o reset do host)
  g15E7BeginReset=reinterpret_cast<void (*)(void *)>(patcher.solveSymbol<mach_vm_address_t>(kextIntelTGL.loadIndex,
   "__ZN17IGHardwareContext10beginResetEv",address,size)); patcher.clearError();
  g15E7EndReset=reinterpret_cast<void (*)(void *)>(patcher.solveSymbol<mach_vm_address_t>(kextIntelTGL.loadIndex,
   "__ZN17IGHardwareContext8endResetEv",address,size)); patcher.clearError();
  if(g15E7BeginReset!=reinterpret_cast<void (*)(void *)>(address+0x7c8ec) || g15E7EndReset!=reinterpret_cast<void (*)(void *)>(address+0x7c99e))
   g15E7BeginReset=g15E7EndReset=nullptr;
 }
 if(e4 && !g15E7Call)g15E7Call=thread_call_allocate(g15E7Fire,nullptr);
 if(e4 && !g15V8hCall)g15V8hCall=thread_call_allocate(g15V8hFire,nullptr);   // v8h
 if(e4 && !checkKernelArgument("-wex-g15-guc70-nosleephook"))g15E8[43]=g15G70RouteSleep(patcher,address,size)?1:0x80;   // etapa 8 v5
 if(e4 && g15E4Lock && !checkKernelArgument("-wex-g15-guc70-nopre"))
  IORegistryEntry::getRegistryRoot()->setProperty("G15Guc70E7Pre",g15E7PatchFree(patcher,address,size));
 if(e4 && g15E4Lock && !checkKernelArgument("-wex-g15-guc70-nocanal")) {   // 7b: resetGraphicsEngine sem GDRST no modo 70
  static const uint8_t pRge[12] {0x55,0x48,0x89,0xe5,0x41,0x57,0x41,0x56,0x41,0x55,0x41,0x54};   // 0x43576
  IORegistryEntry::getRegistryRoot()->setProperty("G15Guc70E7Rge",g15E3Entry(patcher,address,size,0x43576,pRge,reinterpret_cast<const void *>(g15E7ResetEngine)));
 }
 if(e4 && g15E4Lock && !checkKernelArgument("-wex-g15-guc70-nogcidle")) {   // 8b v8h8: isContextIdle do coletor
  static const uint8_t pGcI[12] {0x55,0x48,0x89,0xe5,0x48,0x8b,0xbf,0x88,0x04,0x00,0x00,0x48};   // 0x1e030
  IORegistryEntry::getRegistryRoot()->setProperty("G15Guc70GcIdlePatch",g15E3Entry(patcher,address,size,0x1e030,pGcI,reinterpret_cast<const void *>(g15GcIdle)));
 }
 if(e4 && !checkKernelArgument("-wex-g15-guc70-nostampidx")) {   // 8b v8f
  static const uint8_t pNsi[12] {0x55,0x48,0x89,0xe5,0x48,0x8d,0x05,0x8b,0x92,0x0b,0x00,0x5d};   // 0x1e15a getNextStampIndex
  static const uint8_t pRbd[12] {0x55,0x48,0x89,0xe5,0xb8,0xff,0xff,0xff,0xff,0x5d,0xc3,0x90};   // 0x1ddbe rebind
  g15SiRcsOnly=checkKernelArgument("-wex-g15-guc70-stampidxrcs");
  static char si[64]; snprintf(si,sizeof(si),"nsi %s rebind %s%s",
   g15E3Entry(patcher,address,size,0x1e15a,pNsi,reinterpret_cast<const void *>(g15StampIdx)),
   g15E3Entry(patcher,address,size,0x1ddbe,pRbd,reinterpret_cast<const void *>(g15StampRebind)),g15SiRcsOnly?" rcs":"");
  IORegistryEntry::getRegistryRoot()->setProperty("G15Guc70StampIdxPatch",si);
 }
 // 8b v8g: com GraphicsSchedulerSelect=4 o IntelAccelerator::start (0x27c90, "[RefFirmware] Forcing SingleChannelIndex=1")
 // poe accel+0x1190 bits 15-16 = 1 (layout SCI: indice = cs, 10 stamps): todos os apps do motor num indice so, e com o
 // serializeSubmission do IGScheduler4 isso e uma fila unica que o GuC 70 reordena (espera presa). O Info.plist do TGL
 // tem SingleChannelIndex=0 e o IGGuC de producao roda assim (64 stamps, LUT normal). Aqui o "orq $0x8000" vira
 // "orq $0": fica o 0 do Info.plist. -wex-g15-guc70-sci mantem o original.
 if(e4 && checkKernelArgument("-wex-g15-guc70-sci0") && !checkKernelArgument("-wex-g15-guc70-nostampidx")) {   // v8h: so com -sci0 (v8g travava o login)
  static const uint8_t f[21] {0x48,0xc7,0xc0,0xff,0x7f,0xfe,0xff,0x49,0x23,0x84,0x24,0x90,0x11,0x00,0x00,0x48,0x0d,0x00,0x80,0x00,0x00};
  static const uint8_t r[21] {0x48,0xc7,0xc0,0xff,0x7f,0xfe,0xff,0x49,0x23,0x84,0x24,0x90,0x11,0x00,0x00,0x48,0x0d,0x00,0x00,0x00,0x00};
  const char *res="Size";
  if(size>=0x27c90+sizeof(f)) {
   auto site=reinterpret_cast<uint8_t *>(address+0x27c90);
   if(memcmp(site,f,sizeof(f)))res="Mismatch";
   else {KernelPatcher::LookupPatch p {&kextIntelTGL,f,r,sizeof(f),1};patcher.applyLookupPatch(&p,site,sizeof(f)+1);patcher.clearError();
    res=memcmp(site,r,sizeof(r))?"PatchFailed":"Ready";}
  }
  IORegistryEntry::getRegistryRoot()->setProperty("G15Guc70SciPatch",res);
 }
 const bool e4ok=!e4 || (g15E4Lock && g15Ct70RxLock && g15E4InvTlb==reinterpret_cast<void (*)(void *)>(address+0x20b0a));
 const char *st[5] {
  g15E3Entry(patcher,address,size,0x203e6,pCtb,reinterpret_cast<const void *>(g15E3RegCtb)),
  g15E3Entry(patcher,address,size,0x21810,pAct,reinterpret_cast<const void *>(g15E3Action)),
  g15E3Entry(patcher,address,size,0x2265a,pMmio,reinterpret_cast<const void *>(g15E3Action)),
  e4ok?g15E3Entry(patcher,address,size,0x21baa,pSub,e4?reinterpret_cast<const void *>(g15E4Submit):reinterpret_cast<const void *>(g15E3Submit)):"NoE4",
  !e4?"-":e4ok?g15E3Entry(patcher,address,size,0x1e126,pCln,reinterpret_cast<const void *>(g15E4Free)):"NoE4"};
 // etapa 5: interrupcao G2H e isGuCIdle/isContextIdle do 70 (-wex-g15-guc70-noirq / -noidle desligam)
 const bool e5irq=e4 && e4ok && !checkKernelArgument("-wex-g15-guc70-noirq");
 const bool e5idle=e4 && e4ok && !checkKernelArgument("-wex-g15-guc70-noidle");
 const char *s5[3] {
  e5irq?g15E3Entry(patcher,address,size,0x22464,pIrq,reinterpret_cast<const void *>(g15E5Irq)):"-",
  e5idle?g15E3Entry(patcher,address,size,0x22382,pGIdl,reinterpret_cast<const void *>(g15E5GucIdle)):"-",
  e5idle?g15E3Entry(patcher,address,size,0x21b2c,pCIdl,reinterpret_cast<const void *>(g15E5CtxIdle)):"-"};
 static char s[224]; snprintf(s,sizeof(s),"%s regctb %s acao %s mmio %s submit %s cleanup %s ps %d | e5 irq %s gucidle %s ctxidle %s %s",
  e4?"e4":"e3",st[0],st[1],st[2],st[3],st[4],g15E4ProcName?1:0,s5[0],s5[1],s5[2],g15E5Req?"req":"fast");
 g15Guc70E3=!strcmp(st[0],"Ready") && !strcmp(st[1],"Ready") && !strcmp(st[2],"Ready") && !strcmp(st[3],"Ready") &&
  (!e4 || !strcmp(st[4],"Ready"));
 g15Guc70E4=e4 && g15Guc70E3;
 IORegistryEntry::getRegistryRoot()->setProperty("G15Guc70E3",s);
 SYSLOG("igfx","G15 GuC 70 etapa 3/4: %s",s);
}
// Etapa 1 do GuC 70: a Apple ainda fala a interface 33 depois do READY, entao o boot de teste termina aqui com os valores.
__attribute__((noreturn,noinline)) static void g15Guc70ReadyPanic(uint64_t ret) {
 auto m=g15HangMmio;
 auto r=[&](uint32_t a){return m?*reinterpret_cast<volatile uint32_t *>(m+a):0xDEADBEEFU;};
 const uint32_t s0=r(0xC000);
 if(g15Guc70CtbVa && !checkKernelArgument("-wex-g15-guc70-noctb")) {   // etapa 2
  static char cm[900]; g15Guc70CtbTest(cm,sizeof(cm));
  static char msg2[1200];
  snprintf(msg2,sizeof(msg2),"G15 GuC70 etapa2: c000=%08x (ukernel %02x) fw %u.%u.%u ads %08x | %s | depois c000=%08x",
   s0,(s0>>8)&0xFF,(g15Guc70Ver>>16)&0xFF,(g15Guc70Ver>>8)&0xFF,g15Guc70Ver&0xFF,g15Guc70Rec[0],cm,r(0xC000));
  panic("%s",msg2);
 }
 IOSleep(500);
 const uint32_t s1=r(0xC000);
 uint32_t sc[9]; for(uint32_t i=0;i<9;++i)sc[i]=r(0xC180+4*i);
 uint32_t lg[8] {}; if(g15Guc70LogVa)for(int i=0;i<8;++i)lg[i]=g15Guc70LogVa[i];
 // v4: formatado antes (no boot 3 a mensagem do panic saiu com os argumentos embaralhados)
 static char msg[1400];
 snprintf(msg,sizeof(msg),"G15 GuC70 etapa1: load=%x c000=%08x (ukernel %02x) +500ms c000=%08x (ukernel %02x) | fw %u.%u.%u dma %x priv %x | "
  "scratch0-8 %08x %08x %08x %08x %08x %08x %08x %08x %08x | c050=%08x c340=%08x | ads %08x sz %x log %08x priv@%x devid %08x "
  "fuse %08x vd %x ve %x dbs %08x | estado %x | logst %08x %08x %08x %08x %08x %08x %08x %08x | boot: est %u c000 %08x c340 %08x gdrst %08x depois %08x",
  static_cast<uint32_t>(ret),s0,(s0>>8)&0xFF,s1,(s1>>8)&0xFF,(g15Guc70Ver>>16)&0xFF,(g15Guc70Ver>>8)&0xFF,g15Guc70Ver&0xFF,g15Guc70Dma,g15Guc70Priv,
  sc[0],sc[1],sc[2],sc[3],sc[4],sc[5],sc[6],sc[7],sc[8],r(0xC050),r(0xC340),
  g15Guc70Rec[0],g15Guc70Rec[1],g15Guc70Rec[2],g15Guc70Rec[3],g15Guc70Rec[4],g15Guc70Rec[5],g15Guc70Rec[6],g15Guc70Rec[7],
  g15Guc70Rec[8],g15Guc70Rec[9],lg[0],lg[1],lg[2],lg[3],lg[4],lg[5],lg[6],lg[7],
  g15GucBootRec[0],g15GucBootRec[1],g15GucBootRec[2],g15GucBootRec[7],g15GucBootRec[8]);
 panic("%s",msg);
}
__attribute__((noreturn,noinline)) static void g15Guc70ReadyPanicNow() { g15Guc70ReadyPanic(1); }
// v3 (29/11): o boot 2 travou depois do ADS sem nenhum dos dois panics. Vigia: 25 s depois do ADS (a espera da carga
// da Apple da 15 s), le os registradores e o log do GuC de outra thread e panica, mostre onde a carga parou.
static thread_call_t g15Guc70Watch {};
static void g15Guc70WatchFire(thread_call_param_t,thread_call_param_t) {
 auto m=g15HangMmio;
 auto r=[&](uint32_t a){return m?*reinterpret_cast<volatile uint32_t *>(m+a):0xDEADBEEFU;};
 static const uint32_t regs[] {0xC000,0xCEE8,0xC314,0xC310,0xC300,0xC304,0xC308,0xC30C,0xC340,0xC050,0xC064,0xC068,
  0xC184,0xC188,0xC18C,0xC190,0xC194,0xC198,0xA188,0x130044,0xA278,0xD84,0x13816C,0x9424};
 uint32_t v[arrsize(regs)]; for(size_t i=0;i<arrsize(regs);++i)v[i]=r(regs[i]);
 if(g15Guc70E4 && g15E4Tick()) {   // etapa 4: vigia periodica (10 s)
  uint64_t dl; clock_interval_to_deadline(10,kSecondScale,&dl); thread_call_enter_delayed(g15Guc70Watch,dl);
  return;
 }
 if(g15Guc70E3) {   // etapa 3: o 1o submitWorkItem nao veio em 25 s
  auto &a=g15E3Act; auto &u=g15Ct70Up_;
  panic("G15 GuC70 etapa3 vigia 25s: sem submit | vistos regctb %u acoes %u submit %u | ctbup %x selfcfg %08x ctl %08x | "
   "apple33 n %u: %x:%x %x:%x %x:%x %x:%x %x:%x %x:%x | c000=%08x fw a188 %08x ack %08x",
   g15E3Seen[0],g15E3Seen[1],g15E3Seen[2],u[0],u[2],u[8],g15E3ActN,a[0][0],a[0][1],a[1][0],a[1][1],a[2][0],a[2][1],
   a[3][0],a[3][1],a[4][0],a[4][1],a[5][0],a[5][1],v[0],v[18],v[19]);
 }
 uint32_t lg[16] {}; if(g15Guc70LogVa){for(int i=0;i<8;++i)lg[i]=g15Guc70LogVa[i];for(int i=0;i<8;++i)lg[8+i]=g15Guc70LogVa[0x400+i];}
 panic("G15 GuC70 vigia 25s: c000=%08x (ukernel %02x) cee8=%08x | dma ctl %08x sz %08x src %08x:%08x dst %08x:%08x | wopcm %08x %08x "
  "shim %08x %08x | prm %08x %08x %08x %08x %08x %08x | fw a188 %08x ack %08x a278 %08x d84 %08x | pm %08x 9424 %08x | "
  "logst %08x %08x %08x %08x %08x %08x %08x %08x | dbg %08x %08x %08x %08x %08x %08x %08x %08x",
  v[0],(v[0]>>8)&0xFF,v[1],v[2],v[3],v[4],v[5],v[6],v[7],v[8],v[9],v[10],v[11],v[12],v[13],v[14],v[15],v[16],v[17],
  v[18],v[19],v[20],v[21],v[22],v[23],lg[0],lg[1],lg[2],lg[3],lg[4],lg[5],lg[6],lg[7],lg[8],lg[9],lg[10],lg[11],lg[12],
  lg[13],lg[14],lg[15]);
}
static void g15Guc70WatchArm() {
 if(g15Guc70Watch || checkKernelArgument("-wex-g15-guc70-nowatch"))return;
 g15Guc70Watch=thread_call_allocate(g15Guc70WatchFire,nullptr);
 if(!g15Guc70Watch)return;
 uint64_t dl; clock_interval_to_deadline(25,kSecondScale,&dl); thread_call_enter_delayed(g15Guc70Watch,dl);
}
// G15 (28/11, v6): rastro do start no escalonador 4. Cada etapa escreve ">nome" antes e "<nome = r" depois, na tela
// (-v); a ultima linha numa foto mostra onde travou. So integer/ponteiro nos 6 registradores de argumento (todas as
// funcoes abaixo), so as 3 primeiras chamadas de cada.
static const char *g15TrNames[] {
 "__ZN11IGScheduler12initFirmwareEv","__ZN12IGScheduler412loadFirmwareEv",
 "__ZN13IGHardwareGuC15initWithOptionsEP16IntelAccelerator","__ZN13IGHardwareGuC16initSchedControlEv",
 "__ZN13IGHardwareGuC19initWorkItemHistoryEj","__ZN13IGHardwareGuC13initDoorbellsEv",
 "__ZN21IGHardwareGuCCTBuffer11withOptionsEP22IOGraphicsAccelerator2","__ZN13IGHardwareGuC14initInterruptsEv",
 "__ZN13IGHardwareGuC13loadGuCBinaryEv","__ZN13IGHardwareGuC31registerCommandTransportBuffersEv",
 "__ZN13IGHardwareGuC15createUkContextEy25UK_GEN11_CONTEXT_PRIORITY","__ZN13IGHardwareGuC16setupContextPoolEi",
 "__ZN13IGHardwareGuC15setupLogBuffersEjiii", // setupAdditionalDataStructs: rota propria (g15AdsWrap, v13)
 "__ZN17IGInterruptBridge6enableEv","__ZN16IntelAccelerator25populateResetRegisterListEv",
 "__ZN18IGGarbageCollector6enableEv",
 // 16..21 (29/11): start do acelerador entre o registerWithFramebufferController e o escalonador (muro do stage 4)
 "__ZN16IntelAccelerator19populateAccelConfigEP13IOAccelConfig","__ZN16IntelAccelerator13setInEmulatorEv",
 "__ZN15IGMemoryManager14registerEventsEv","__ZN19IGAccelEventMachine21enableSchedulerEventsEv",
 "__ZN16IntelAccelerator19initInterruptBridgeEv","__ZN11IGScheduler6createEP16IntelAccelerator",
 // 22..: framebuffer (v8)
 "__ZN31AppleIntelFramebufferController20initInterruptServiceEv","__ZN31AppleIntelFramebufferController17registerWithAICPMEPv",
 "__ZN31AppleIntelFramebufferController17getFeatureControlEv","__ZN31AppleIntelFramebufferController13getPMTControlEv",
 "__ZN31AppleIntelFramebufferController13getFBCControlEv","__ZN31AppleIntelFramebufferController20getUnifiedMemorySizeEv",
 "__ZN31AppleIntelFramebufferController26readEDIDOverridePropertiesEP9IOService",
 "__ZN31AppleIntelFramebufferController16setupBootDisplayEv","__ZN31AppleIntelFramebufferController18hwInitializeCStateEv",
 "__ZN31AppleIntelFramebufferController13getRCxControlEv","__ZN31AppleIntelFramebufferController13getCPGControlEv",
 "__ZN31AppleIntelFramebufferController19getPMCounterControlEv","__ZN31AppleIntelFramebufferController15initPMRegistersEv",
 "__ZN31AppleIntelFramebufferController20hwGetMemoryLayoutEFIEP21AppleIntelFramebuffer",
 "__ZN31AppleIntelFramebufferController15createMEIDriverEv","__ZN31AppleIntelFramebufferController23initPlatformWorkaroundsEv",
 "__ZN31AppleIntelFramebufferController35createAppleGraphicsDeviceControlnubEv",
 "__ZN31AppleIntelFramebufferController16_createReportersEv","__ZN31AppleIntelFramebufferController17addPMNotificationEv",
 "__ZN31AppleIntelFramebufferController24createMEClientControllerEv",
 "__ZN31AppleIntelFramebufferController16accelWillLoadGuCEyPv","__ZN31AppleIntelFramebufferController15accelDidLoadGuCEv",
 "__ZN31AppleIntelFramebufferController20accelFailedToLoadGuCEv",
 "__ZN31AppleIntelFramebufferController15deferredPMEventEP8OSObjectP22IOInterruptEventSourcei",
 "__ZN31AppleIntelFramebufferController8doPMWorkEjPvS0_S0_",
 "__ZN31AppleIntelFramebufferController16enableControllerEP21AppleIntelFramebuffer",
 "__ZN31AppleIntelFramebufferController20AGDCEnableControllerEP28AGDCVendorControllerEnable_t",
 "__ZN21AppleIntelFramebuffer5startEP9IOService"};
static constexpr size_t g15TrAccelCount=22;
static constexpr size_t g15TrCount=sizeof(g15TrNames)/sizeof(g15TrNames[0]);
static mach_vm_address_t g15TrOrg[g15TrCount] {};
static uint32_t g15TrSeen[g15TrCount] {};
static uint32_t g15TrSeq {};
// v17: WAs de motor do G15GtWa para o modo GuC (copia autossuficiente; no host ficam em tglCSBInitialize).
static void g15GucGtWaNow(volatile uint8_t *m) {
 if(!m || checkKernelArgument("-wex-g15-gtwa-off"))return;
 auto r=[&](uint32_t a){return *reinterpret_cast<volatile uint32_t *>(m+a);};
 auto w=[&](uint32_t a,uint32_t v){*reinterpret_cast<volatile uint32_t *>(m+a)=v;(void)*reinterpret_cast<volatile uint32_t *>(m+a);};
 w(0xA278,0x00010001);
 bool fw=false;for(unsigned i=0;i<500 && !fw;++i){fw=r(0xD84)&1;if(!fw)IODelay(100);}
 const uint32_t ff=r(0x20A0); if(ff!=~0U)w(0x20A0,ff|(1U<<19));
 const uint32_t sel=r(0xFDC); if(sel!=~0U)w(0xFDC,sel|0x80000000U);
 w(0xE4F4,(1U<<24)|(1U<<8)); w(0xE48C,(1U<<25)|(1U<<9)); w(0xE18C,(1U<<31)|(1U<<15));
 if(sel!=~0U)w(0xFDC,sel);
 uint32_t g[5] {static_cast<uint32_t>(fw),r(0x20A0),r(0xE4F4),r(0xE48C),r(0xE18C)};
 IORegistryEntry::getRegistryRoot()->setProperty("G15GucGtWa",g,sizeof(g));
 w(0xA278,0x00010000);
}
template <size_t I> static uint64_t g15TrWrap(uint64_t a,uint64_t b,uint64_t c,uint64_t d,uint64_t e,uint64_t f) {
 const uint32_t n=__atomic_add_fetch(&g15TrSeen[I],1,__ATOMIC_RELAXED);
 const uint32_t q=__atomic_add_fetch(&g15TrSeq,1,__ATOMIC_RELAXED);
 if(n<=3)SYSLOG("igfx","G15 rastro #%u >%s",q,g15TrNames[I]+3);
 const uint64_t r=reinterpret_cast<uint64_t(*)(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t)>(g15TrOrg[I])(a,b,c,d,e,f);
 if(n<=3)SYSLOG("igfx","G15 rastro #%u <%s = %llx",q,g15TrNames[I]+3,r);
 if(I==8 && g15Guc70On && !g15Guc70E3 && !checkKernelArgument("-wex-g15-guc70-nopanic"))g15Guc70ReadyPanic(r); // loadGuCBinary voltou (READY)
 // v17: o IGGarbageCollector::enable (15) nao rodou no GuC; v17b usa o createUkContext (10). Aplica ali os
 // WAs de motor do G15GtWa (no host so entram pelo tglCSBInitialize, que nao roda com GuC).
 if(I==10 && n==1)g15GucGtWaNow(g15HangMmio); // createUkContext: roda logo depois do GuC pronto (v17b)
 if(n<=3)IORegistryEntry::getRegistryRoot()->setProperty("G15Sched4TraceSeen",g15TrSeen,sizeof(g15TrSeen));
 return r;
}
template <size_t... I> struct g15TrSeq_ {};
template <size_t N, size_t... I> struct g15TrMake : g15TrMake<N-1,N-1,I...> {};
template <size_t... I> struct g15TrMake<0,I...> { using type=g15TrSeq_<I...>; };
template <size_t... I> static void g15TrFill(mach_vm_address_t *w,g15TrSeq_<I...>) {
 const mach_vm_address_t v[] {reinterpret_cast<mach_vm_address_t>(g15TrWrap<I>)...};
 for(size_t i=0;i<sizeof...(I);++i)w[i]=v[i];
}
__attribute__((noinline)) static void g15Sched4Trace(KernelPatcher &patcher,size_t index,mach_vm_address_t address,size_t size,bool fb=false) {
 mach_vm_address_t wraps[g15TrCount] {};
 g15TrFill(wraps,typename g15TrMake<g15TrCount>::type{});
 uint32_t ok=0;
 const size_t from=fb?g15TrAccelCount:0, to=fb?g15TrCount:g15TrAccelCount;
 // 07/12 (WhateverXe#294): cada etapa e um trampolim dos 4 KB de memoria executavel temporaria do Lilu, compartilhados
 // por todos os plugins (AppleALC, ganchos tardios de outras kexts ficavam sem espaco). Sem -xeguc-trace so entram as
 // etapas com funcao: 8 (loadGuCBinary: confere o READY) e 10 (createUkContext: WAs de motor do G15GtWa).
 const bool trace=checkKernelArgument("-xeguc-trace");
 for(size_t i=from;i<to;++i) {
  if(!trace && i!=8 && i!=10)continue;
  if(i==9 && g15Guc70E3)continue;   // etapa 3: registerCommandTransportBuffers trocado por patch na entrada
  KernelPatcher::RouteRequest req(g15TrNames[i],wraps[i],g15TrOrg[i]);
  if(patcher.routeMultiple(index,&req,1,address,size))++ok;
  patcher.clearError();
 }
 IORegistryEntry::getRegistryRoot()->setProperty(fb?"G15Sched4TraceFB":"G15Sched4Trace",ok,32);
 SYSLOG("igfx","G15 rastro %s: %u de %u etapas instaladas",fb?"FB":"acelerador",ok,static_cast<unsigned>(to-from));
}

// G15 (28/11, v9): troca do GuC v33.0.3 (pre-producao, recusado: GUC_STATUS ukernel 0x03 PREPROD_BUILD_MISMATCH com
// RSA aceito) pelo tgl_guc_35.2.0.bin do linux-firmware (1a versao de producao para TGL; i915 2d9c19044122: "GuC 35.2
// for Gen12 is interface-compatible with 33.0"). O binario NAO vai para o repositorio: a build local gera
// g15_guc35_fw.h (xxd -i) a partir de downloads/guc-35 do projeto. O carregador da Apple usa 0x66200 fixo (cabecalho +
// codigo; RSA logo depois); para o 35.2.0 sao 0x65EC0. Desligar: -wex-g15-guc35-off.
#if __has_include("g15_guc35_fw.h")
#include "g15_guc35_fw.h"
#define G15_HAVE_GUC35 1
#endif
__attribute__((noinline)) static const char *g15Guc35Swap(KernelPatcher &patcher,mach_vm_address_t address,size_t size) {
#ifndef G15_HAVE_GUC35
 (void)patcher;(void)address;(void)size;return "NotBuiltIn";
#else
 if(checkKernelArgument("-wex-g15-guc35-off"))return "Off";
 const uint8_t *fw=tgl_guc_35_2_0_bin; const size_t len=tgl_guc_35_2_0_bin_len;
 if(len!=0x65FC0 || fw[0]!=6 || *reinterpret_cast<const uint32_t *>(fw+0x40)!=0x00230200)return "BadEmbedded";
 if(size<0xE0400+0x66300)return "Size";
 auto dst=reinterpret_cast<uint8_t *>(address+0xE0400);
 if(dst[0]!=6 || *reinterpret_cast<const uint32_t *>(dst+0x40)!=0x00210003)return "NotV33";
 static const uint8_t s1[5] {0xba,0x00,0x62,0x06,0x00}, r1[5] {0xba,0xc0,0x5e,0x06,0x00};
 static const uint8_t s2[8] {0x42,0x8b,0xbc,0x3e,0x00,0x62,0x06,0x00}, r2[8] {0x42,0x8b,0xbc,0x3e,0xc0,0x5e,0x06,0x00};
 static const uint8_t s3[10] {0xc7,0x80,0x10,0xc3,0x00,0x00,0x00,0x62,0x06,0x00}, r3[10] {0xc7,0x80,0x10,0xc3,0x00,0x00,0xc0,0x5e,0x06,0x00};
 struct {mach_vm_address_t at;const uint8_t *f,*r;size_t n;} sites[] {{0x2015D,s1,r1,5},{0x20245,s2,r2,8},{0x20261,s3,r3,10}};
 for(auto &x:sites)if(memcmp(reinterpret_cast<void *>(address+x.at),x.f,x.n))return "SitesMismatch";
 if(MachInfo::setKernelWriting(true,KernelPatcher::kernelWriteLock)!=KERN_SUCCESS)return "NoWrite";
 memcpy(dst,fw,len); memset(dst+len,0,0x66300-len);
 MachInfo::setKernelWriting(false,KernelPatcher::kernelWriteLock);
 if(*reinterpret_cast<const uint32_t *>(dst+0x40)!=0x00230200)return "CopyFailed";
 for(auto &x:sites) {
  KernelPatcher::LookupPatch patch {&kextIntelTGL,x.f,x.r,x.n,1};
  patcher.applyLookupPatch(&patch,reinterpret_cast<uint8_t *>(address+x.at),x.n+1);patcher.clearError();
  if(memcmp(reinterpret_cast<void *>(address+x.at),x.r,x.n))return "PatchFailed";
 }
 return "Swapped35";
#endif
}

// G15 GuC 70, etapa 1 (29/11, docs/GUC70-PLANO.md): com -wex-g15-guc70 a troca e pelo tgl_guc_70.bin (linux-firmware;
// o i915 usa o de TGL no ADL-S/RPL-S). Os tamanhos saem do cabecalho CSS (nao fixos): cabecalho 128 B + ucode
// ((size_dw - header_size_dw) * 4) = copia e DMA; RSA (key_size_dw * 4 = 256 B) logo depois. O binario NAO vai para o
// repositorio: a build local gera g15_guc70_fw.h (xxd -i) de downloads/guc-70 do projeto.
#if __has_include("g15_guc70_fw.h")
#include "g15_guc70_fw.h"
#define G15_HAVE_GUC70 1
#endif
__attribute__((noinline)) static const char *g15Guc70Swap(KernelPatcher &patcher,mach_vm_address_t address,size_t size) {
 if(xgArg("-wex-g15-guc70-extfw")) {   // 9B.3: o XeGuC troca o firmware depois; aqui so o modo 70
  if(size<0xE0400+0x66300)return "ExtSize";
  g15Guc70AppleBlob=reinterpret_cast<const uint8_t *>(address+0xE0400);
  g15Guc70Ext=true; g15Guc70On=true;
  return "External";
 }
#ifndef G15_HAVE_GUC70
 (void)patcher;(void)address;(void)size;return "NotBuiltIn";
#else
 const uint8_t *fw=tgl_guc_70_bin; const size_t len=tgl_guc_70_bin_len;
 auto d=[&](size_t o){uint32_t v;memcpy(&v,fw+o,4);return v;};
 if(len<0x80 || d(0)!=6 || d(0x10)!=0x8086)return "BadEmbedded";
 const uint32_t hdw=d(4),sdw=d(0x18),key=d(0x1C),mod=d(0x20),ex=d(0x24),ver=d(0x40);
 if((hdw-key-mod-ex)*4!=0x80)return "BadCss";
 const uint32_t dma=0x80+(sdw-hdw)*4, rsa=key*4;
 if(rsa!=0x100 || sdw<=hdw || dma+rsa>len || len>0x66300 || (dma&3))return "BadSizes";
 if(((ver>>16)&0xFF)!=70)return "NotV70";
 if(size<0xE0400+0x66300)return "Size";
 auto dst=reinterpret_cast<uint8_t *>(address+0xE0400);
 if(dst[0]!=6 || *reinterpret_cast<const uint32_t *>(dst+0x40)!=0x00210003)return "NotV33";
 // os 3 pontos com 0x66200 fixo: memcpy (0x2015D), leitura da RSA para 0xC200 (0x20245), DMA_COPY_SIZE 0xC310 (0x20261)
 uint8_t s1[5] {0xba,0x00,0x62,0x06,0x00}, s2[8] {0x42,0x8b,0xbc,0x3e,0x00,0x62,0x06,0x00},
  s3[10] {0xc7,0x80,0x10,0xc3,0x00,0x00,0x00,0x62,0x06,0x00};
 uint8_t r1[5],r2[8],r3[10];
 memcpy(r1,s1,5);memcpy(r1+1,&dma,4); memcpy(r2,s2,8);memcpy(r2+4,&dma,4); memcpy(r3,s3,10);memcpy(r3+6,&dma,4);
 struct {mach_vm_address_t at;const uint8_t *f,*r;size_t n;} sites[] {{0x2015D,s1,r1,5},{0x20245,s2,r2,8},{0x20261,s3,r3,10}};
 for(auto &x:sites)if(memcmp(reinterpret_cast<void *>(address+x.at),x.f,x.n))return "SitesMismatch";
 if(MachInfo::setKernelWriting(true,KernelPatcher::kernelWriteLock)!=KERN_SUCCESS)return "NoWrite";
 memcpy(dst,fw,len); memset(dst+len,0,0x66300-len);
 MachInfo::setKernelWriting(false,KernelPatcher::kernelWriteLock);
 if(*reinterpret_cast<const uint32_t *>(dst+0x40)!=ver)return "CopyFailed";
 for(auto &x:sites) {
  KernelPatcher::LookupPatch patch {&kextIntelTGL,x.f,x.r,x.n,1};
  patcher.applyLookupPatch(&patch,reinterpret_cast<uint8_t *>(address+x.at),x.n+1);patcher.clearError();
  if(memcmp(reinterpret_cast<void *>(address+x.at),x.r,x.n))return "PatchFailed";
 }
 g15Guc70Ver=ver; g15Guc70Dma=dma; g15Guc70Priv=d(0x78); g15Guc70On=true; g15Guc70Fw=fw; g15Guc70FwLen=static_cast<uint32_t>(len);
 return "Swapped70";
#endif
}

// ADS da interface 70 (i915 intel_guc_ads.c / intel_guc_fwif.h). Blob proprio (o da Apple tem o layout 33 e e pequeno
// para os dados privados do 70): guc_ads | guc_policies | guc_gt_system_info | guc_engine_usage | (regsets: vazio) |
// golden contexts (zerados, como o i915 na 1a carga) | pagina de WA KLV (vazia: os KLVs sao de 12.70+) | pagina de
// capture nula (lista com 0 descritores) | dados privados (css private_data_size) | log do GuC (estado + debug 64K +
// crash 8K + capture 1M, padrao do i915).
struct G15GucRegSet70 {uint32_t address; uint16_t count, reserved;} __attribute__((packed));
struct G15GucAds70 {
 G15GucRegSet70 reg_state_list[16][32];
 uint32_t reserved0, scheduler_policies, gt_system_info, reserved1, control_data;
 uint32_t golden_context_lrca[16], eng_state_size[16], private_data, reserved2;
 uint32_t capture_instance[2][16], capture_class[2][16], capture_global[2];
 uint32_t wa_klv_addr_lo, wa_klv_addr_hi, wa_klv_size, reserved[11];
} __attribute__((packed));
struct G15GucPolicies70 {uint32_t submission_queue_depth[16], dpc_promote_time, is_valid, max_num_work_items, global_flags, reserved[4];} __attribute__((packed));
struct G15GucSysInfo70 {uint8_t mapping_table[16][32]; uint32_t engine_enabled_masks[16], generic_gt_sysinfo[16];} __attribute__((packed));
struct G15GucAdsBlob70 {G15GucAds70 ads; G15GucPolicies70 policies; G15GucSysInfo70 system_info; uint8_t engine_usage[16*32*32];} __attribute__((packed));
static_assert(sizeof(G15GucAds70)==0x11DC,"guc_ads 70");
static_assert(sizeof(G15GucPolicies70)==0x60 && sizeof(G15GucSysInfo70)==0x280,"policies/sysinfo 70");
static_assert(sizeof(G15GucAdsBlob70)==0x54BC,"ads blob 70");
static void *(*g15SmbWithOptions)(void *task,unsigned long size,unsigned int opt,unsigned int x) {};
static uint64_t (*g15SmbVa)(const void *buf) {};
static uint64_t (*g15MbGpuVa)(const void *buf) {};
static void (*g15AccelTransferOwn)(void *accel,const void *buf,int dir) {};
static void *g15Ads70Buf {};
// Etapa 7: o que a recuperacao precisa do ADS (golden, regset, dados privados) e o firmware num buffer GGTT proprio
// (o da Apple e solto no fim do loadGuCBinary).
static uint8_t *g15E7AdsVa {}, *g15E7Accel {}, *g15E7FwVa {};
static uint32_t g15E7GoldOff {}, g15E7RegOff {}, g15E7PrivOff {}, g15E7PrivSz {};
static uint64_t g15E7FwG {};
// Etapa 6 do GuC 70: lista de save/restore de MMIO por motor no ADS (i915 guc_mmio_regset_init / guc_mmio_reg_state_init).
// O GuC le esses registradores antes de um reset de motor e os devolve depois (value fica 0, como no i915). Por motor:
// RING_MODE (masked), HWS_PGA, IMR; lista de WAs do motor no ADL-S/RPL-S (engine_fake_wa_init: RING_CMD_CCTL; RCS:
// CS_DEBUG_MODE1 0x20EC, FF_THREAD_MODE 0x20A0, FF_SLICE_CS_CHICKEN1 0x20E0, ROW_CHICKEN2 0xE4F4, SAMPLER_MODE 0xE18C,
// ROW_CHICKEN4 0xE48C, GARBCNTL 0xB004), todas na forma MCR (steering padrao = fatia 0, 1a DSS ligada de 0x913C, como o
// __add_mcr_wa do i915); os 12 FORCE_TO_NONPRIV; LNCFCMOCS 0xB020..0xB09C sem steering (Gen12.0 nao e MCR ali); EU_PERF_CNTL0-6
// (MCR). Lista ordenada por offset, como o i915. -wex-g15-guc70-noregset deixa os regsets vazios (etapas 1-5).
struct G15GucMmioReg70 {uint32_t offset, value, flags, mask;} __attribute__((packed));
// 0 total, 1 RCS, 2 BCS, 3 VCS, 4 VECS, 5 flags de steering, 6 0x913C, 7 0x20E0 no batch de contexto, 8 resposta da politica
// global (UPDATE_SCHEDULING_POLICIES_KLV), 9 us da resposta, 10 ligado (regset), 11 motivo do ultimo ENGINE_FAILURE | g15E6: definido no topo
static uint32_t g15E6Regset(G15GucMmioReg70 *out,uint32_t base,bool rcs,uint32_t steer) {
 G15GucMmioReg70 t[80]; uint32_t n=0;
 auto add=[&](uint32_t off,bool masked,bool mcr) {
  for(uint32_t i=0;i<n;++i)if(t[i].offset==off)return;
  if(n<80)t[n++]={off,0,(masked?1U:0U)|(mcr?steer:0U),0};
 };
 add(base+0x29C,true,false); add(base+0x80,false,false); add(base+0xA8,false,false);
 add(base+0x98,false,false);                                // v8h19: RING_HWSTAM (Xe engine_sr, vai ao regset do GuC)
 add(base+0xC4,true,true);                                   // RING_CMD_CCTL (engine_fake_wa_init, Gen12+)
 if(rcs) {
  add(0x20EC,true,true); add(0xE4F4,true,true); add(0x20A0,false,true); add(0xE18C,true,true);
  add(0xE48C,true,true); add(0x20E0,true,true); add(0xB004,false,true);
  add(0x2050,true,false);                                    // v8h17: RING_PSMI_CTL (Wa_1607297627)
  if(!checkKernelArgument("-wex-g15-guc70-nogsync"))add(0xB0A0,false,false);   // v8h22: GSYNC desligado sobrevive ao reset do motor
 }
 for(uint32_t i=0;i<12;++i)add(base+0x4D0+4*i,false,false); // RING_FORCE_TO_NONPRIV
 for(uint32_t i=0;i<32;++i)add(0xB020+4*i,false,false);     // GEN9_LNCFCMOCS
 static const uint32_t eu[7] {0xE458,0xE558,0xE658,0xE758,0xE45C,0xE55C,0xE65C};
 for(auto a:eu)add(a,false,true);
 for(uint32_t i=1;i<n;++i){auto v=t[i];uint32_t j=i;while(j && t[j-1].offset>v.offset){t[j]=t[j-1];--j;}t[j]=v;}
 for(uint32_t i=0;i<n;++i)out[i]=t[i];
 return n;
}
// Monta o ADS 70 e grava os 6 parametros de boot (layout 70: LOG, WA, FEATURE, DEBUG, ADS, DEVID) em this+0x8C, que o
// loadGuCBinary copia para SOFT_SCRATCH(1..6). Estado em g15Guc70Rec[9]: 1 ok, 2 sem funcoes, 3 sem buffer, 4 endereco.
static void g15Ads70Build(void *guc,volatile uint8_t *mmio) {
 auto &rec=g15Guc70Rec;
 auto accel=*reinterpret_cast<uint8_t **>(static_cast<uint8_t *>(guc)+0x38);
 if(!accel || !g15SmbWithOptions || !g15SmbVa || !g15MbGpuVa){rec[9]=2;return;}
 constexpr uint32_t P=0x1000;
 auto al=[](uint32_t v){return (v+0xFFFU)&~0xFFFU;};
 // tamanhos de contexto do Gen12 (i915 intel_engine_context_size): RCS 14 paginas, demais 2; LRC_SKIP = PPHWSP + 80 dw
 const uint32_t rcsCtx=14*P, xcsCtx=2*P, skip=P+80*4;
 const uint32_t goldOff=al(sizeof(G15GucAdsBlob70)), goldSz=rcsCtx+3*xcsCtx;
 const uint32_t klvOff=al(goldOff+goldSz), regOff=klvOff+P, capOff=regOff+2*P, privOff=capOff+P, privSz=al(g15Guc70Priv);
 const uint32_t logOff=privOff+privSz, logSz=P+0x10000+0x2000+0x100000, ctbOff=logOff+logSz, slpcOff=ctbOff+0x6000;
 const uint32_t total=slpcOff+(g15Slpc()?0x2000U:0U);   // SLPC (04/12): slpc_shared_data (8 KB) depois do CTB
 auto buf=g15SmbWithOptions(*reinterpret_cast<void **>(accel+0x150),total,2,0);
 if(!buf){rec[9]=3;return;}
 auto va=reinterpret_cast<uint8_t *>(g15SmbVa(buf)); const uint64_t gva=g15MbGpuVa(buf);
 rec[0]=static_cast<uint32_t>(gva); rec[1]=total; rec[2]=static_cast<uint32_t>(gva+logOff); rec[3]=privOff;
 if(!va || (gva&0xFFF) || gva+total>0xFEE00000ULL){rec[9]=4;return;}
 g15Ads70Buf=buf;
 bzero(va,total);
 g15E7AdsVa=va; g15E7Accel=accel; if(g15E7GoldDone)++g15E8[39]; g15E7GoldDone=0; g15E7GoldOff=goldOff; g15E7RegOff=regOff; g15E7PrivOff=privOff; g15E7PrivSz=privSz;
 const uint32_t base=static_cast<uint32_t>(gva);
 auto b=reinterpret_cast<G15GucAdsBlob70 *>(va);
 // politicas globais (guc_policies_init): reset de motor ligado
 b->policies.dpc_promote_time=500000; b->policies.max_num_work_items=15; b->policies.global_flags=0; b->policies.is_valid=1;
 // motores: fusivel 0x9140 (bits = desligado), ADL-S tem VCS0/VCS2 e VECS0; A78B: VCS0, VECS0
 uint32_t vd=1,ve=1,dbs=0;
 if(mmio) {
  const uint32_t fuse=*reinterpret_cast<volatile uint32_t *>(mmio+0x9140); rec[5]=fuse;
  if(fuse!=~0U){vd=(~fuse&0xFF)&0x05;ve=(~(fuse>>16)&0xF)&0x01;if(!vd)vd=1;if(!ve)ve=1;}
  dbs=*reinterpret_cast<volatile uint32_t *>(mmio+0xD08);   // GEN12_DIST_DBS_POPULATED
 }
 rec[6]=vd; rec[7]=ve; rec[8]=dbs;
 auto &si=b->system_info;
 memset(si.mapping_table,32,sizeof(si.mapping_table));       // GUC_MAX_INSTANCES_PER_CLASS = invalido
 const uint32_t masks[5] {1,vd,ve,1,0};                        // classes GuC: RENDER, VIDEO, VIDEOENHANCE, BLITTER, COMPUTE
 for(int c=0;c<5;++c) {
  si.engine_enabled_masks[c]=masks[c];
  int logical=0; for(int i=0;i<32;++i)if(masks[c]&(1U<<i))si.mapping_table[c][logical++]=static_cast<uint8_t>(i);
 }
 si.generic_gt_sysinfo[0]=1;                                    // SLICE_ENABLED
 si.generic_gt_sysinfo[1]=vd&0x55;                              // VDBOX_SFC_SUPPORT_MASK (VCS pares)
 if(dbs!=~0U)si.generic_gt_sysinfo[2]=((dbs>>16)&0xFF)+1;       // DOORBELL_COUNT_PER_SQIDI
 // golden contexts: ordem das classes do i915 (render, video, videoenhance, copy) -> classe GuC 0,1,2,3
 uint32_t g=base+goldOff;
 const uint8_t order[4] {0,1,2,3};
 for(auto c:order){if(!masks[c])continue;const uint32_t sz=c==0?rcsCtx:xcsCtx;
  b->ads.golden_context_lrca[c]=g; b->ads.eng_state_size[c]=sz-skip; g+=sz;}
 // capture: tudo aponta para a pagina nula (cabecalho com 0 descritores)
 const uint32_t nul=base+capOff;
 for(int i=0;i<2;++i){for(int j=0;j<16;++j){b->ads.capture_instance[i][j]=nul;b->ads.capture_class[i][j]=nul;}b->ads.capture_global[i]=nul;}
 // 8b captura: listas do PF como as do i915 para o Gen12 (xe_lp): global (absoluto), por instancia de motor (relativo a
 // base do motor; o GuC soma a base), classe render (absoluto, SAMPLER/ROW_INSTDONE com steering da 1a DSS). Na mesma
 // pagina, depois do cabecalho nulo (16 bytes).
 if(!checkKernelArgument("-wex-g15-guc70-nocapture")) {
  uint32_t dss=mmio?*reinterpret_cast<volatile uint32_t *>(mmio+0x913C):0, ss=0; if(dss && dss!=~0U)ss=static_cast<uint32_t>(__builtin_ctz(dss));
  const uint32_t steer=(1U<<1)|((ss&0xF)<<20);
  uint32_t o=capOff+16;
  auto list=[&](const uint32_t *r,uint32_t n,uint32_t fl,uint32_t nfl)->uint32_t{
   const uint32_t at=o; auto h=reinterpret_cast<uint32_t *>(va+o); h[0]=n;
   auto e=reinterpret_cast<G15GucMmioReg70 *>(va+o+4);
   for(uint32_t i=0;i<n;++i)e[i]={r[i],0,i>=n-nfl?fl:0U,0};
   o+=4+n*sizeof(G15GucMmioReg70); o=(o+15)&~15U; return base+at;};
  static const uint32_t glob[] {0xCEC4,0xCEB8,0xCEBC,0x43F4,0xCF68,0xA188};
  static const uint32_t inst[] {0xB8,0xB4,0xB0,0x64,0x68,0x6C,0x70,0x140,0x168,0x110,0x1C0,0x74,0x5C,0x34,0x30,0x3C,0x9C,
   0x29C,0x80,0xA8,0x78,0x60,0x38,0x3A8,0x234,0x238,0x180,0xD0,0x94};
  static const uint32_t rcls[] {0x7100,0x7104,0x7108,0xE160,0xE164};   // os 2 ultimos com steering
  const uint32_t gl=list(glob,6,0,0), il=list(inst,29,0,0), rl=list(rcls,5,steer,2);
  b->ads.capture_global[0]=gl;
  for(int c=0;c<4;++c)if(masks[c])b->ads.capture_instance[0][c]=il;
  b->ads.capture_class[0][0]=rl;
  g15CapHdr[7]=o-capOff;   // bytes usados na pagina de captura (rec[10..15] sao os parametros de boot)
 }
 // etapa 6: regsets por motor (classe GuC, instancia) na pagina regOff
 if(!checkKernelArgument("-wex-g15-guc70-noregset")) {
  uint32_t dss=mmio?*reinterpret_cast<volatile uint32_t *>(mmio+0x913C):0; g15E6[6]=dss;
  uint32_t ss=0; if(dss && dss!=~0U)ss=static_cast<uint32_t>(__builtin_ctz(dss));
  const uint32_t steer=(1U<<1)|(0U<<12)|((ss&0xF)<<20);   // NEEDS_STEERING | grupo (fatia 0) | instancia (DSS)
  g15E6[5]=steer;
  struct En{uint8_t cls,inst;uint32_t base;bool on;} en[] {{0,0,0x2000,true},{3,0,0x22000,true},
   {1,0,0x1C0000,(vd&1)!=0},{1,2,0x1D0000,(vd&4)!=0},{2,0,0x1C8000,(ve&1)!=0}};
  auto rs=reinterpret_cast<G15GucMmioReg70 *>(va+regOff); uint32_t used=0;
  for(auto &e:en) {
   if(!e.on)continue;
   const uint32_t c=g15E6Regset(rs+used,e.base,e.cls==0,steer);
   b->ads.reg_state_list[e.cls][e.inst].address=base+regOff+used*sizeof(G15GucMmioReg70);
   b->ads.reg_state_list[e.cls][e.inst].count=static_cast<uint16_t>(c);
   used+=c; const uint32_t k=e.cls==0?1:e.cls==3?2:e.cls==1?3:4; g15E6[k]+=c;
  }
  g15E6[0]=used; g15E6[10]=1;
 }
 b->ads.scheduler_policies=base+offsetof(G15GucAdsBlob70,policies);
 b->ads.gt_system_info=base+offsetof(G15GucAdsBlob70,system_info);
 b->ads.private_data=base+privOff;
 g15Guc70LogVa=reinterpret_cast<volatile uint32_t *>(va+logOff);
 g15Guc70CtbVa=reinterpret_cast<volatile uint32_t *>(va+ctbOff); g15Guc70CtbG=base+ctbOff;   // etapa 2: CTB 70 (24K)
 if(g15Slpc()){g15SlpcVa=reinterpret_cast<volatile uint32_t *>(va+slpcOff); g15SlpcG=base+slpcOff;}
 // DEVID = (device << 16) | revisao, do IOPCIDevice
 uint32_t devid=0xA78B0000U;
 if(auto pci=OSDynamicCast(IOPCIDevice,reinterpret_cast<IOService *>(accel)->getProvider()))
  devid=(static_cast<uint32_t>(pci->configRead16(kIOPCIConfigDeviceID))<<16)|pci->configRead8(kIOPCIConfigRevisionID);
 rec[4]=devid;
 const uint32_t logG=base+logOff;
 uint32_t prm[6];
 prm[0]=1U|2U|4U|(1U<<4)|(15U<<6)|(0U<<10)|(logG&~0xFFFU);     // LOG: VALID|HALF_FULL|CAPTURE_1M, crash 8K, debug 64K, capture 1M
 prm[1]=(1U<<14)|(1U<<18)|(((g15Guc70Ver>>8)&0xFF)>=7?(1U<<22):0); // WA: PRE_PARSER, POLLCS, TSC_CHECK_ON_RC6 (70.7+)
 // v8h29 (03/12): WA igual ao driver Intel do Windows nesta maquina (SOFT_SCRATCH_2 = 0x00045840): bits 6 e 12 (sem nome
 // no Linux), 11 DUAL_QUEUE, 14 PRE_PARSER, 18 POLLCS; sem o 22 (TSC_CHECK_ON_RC6). v8h29b: travou aos 303 s com "GuC sem
 // resposta" -> padrao volta ao do Linux; -wex-g15-guc70-wawin liga o valor do Windows.
 if(checkKernelArgument("-wex-g15-guc70-wawin"))prm[1]=0x00045840U;
 if(checkKernelArgument("-wex-g15-gucwa-off"))prm[1]=0;
 // v8h28 (03/12): FEATURE como o Xe (guc_ctl_feature_flags) e o driver Intel do Windows nesta maquina (SOFT_SCRATCH_3 =
 // 0x0100003E): ENABLE_LITE_RESTORE (bit 4; o Xe liga sempre) e DISABLE_MULTI_QUEUE (bit 24; o Xe liga no GuC < 70.66, o
 // nosso e 70.49.5). Sem SLPC (governador proprio). -wex-g15-guc70-nolite / -wex-g15-guc70-multiq desligam cada um.
 prm[2]=(checkKernelArgument("-wex-g15-guc70-nolite")?0U:(1U<<4))|(checkKernelArgument("-wex-g15-guc70-multiq")?0U:(1U<<24));
 if(g15Slpc())prm[2]|=1U<<2;                                    // SLPC (04/12): GUC_CTL_ENABLE_SLPC, como o Windows
 prm[3]=0;                                                      // DEBUG: verbosidade baixa, log ligado
 prm[4]=(base>>12)<<1;                                          // ADS
 prm[5]=devid;                                                  // DEVID
 auto dst=reinterpret_cast<uint32_t *>(static_cast<uint8_t *>(guc)+0x8C);
 for(int i=0;i<6;++i){dst[i]=prm[i];rec[10+i]=prm[i];}
 __asm__ volatile("mfence":::"memory");
 if(g15AccelTransferOwn && (*reinterpret_cast<volatile uint32_t *>(accel+0x1190)&0x20))g15AccelTransferOwn(accel,buf,1);
 rec[9]=1; g15PsmiOk=false;   // v8h17: reaplica no 1o envio depois desta carga
 // etapa 7: copia do firmware (cabecalho + ucode + RSA) para a recarga depois de um reset
 if(!g15E7FwVa && g15Guc70Fw && g15Guc70Dma && g15Guc70Dma+0x100<=g15Guc70FwLen) {
  if(auto fb=g15SmbWithOptions(*reinterpret_cast<void **>(accel+0x150),al(g15Guc70Dma+0x100),2,0)) {
   auto fva=reinterpret_cast<uint8_t *>(g15SmbVa(fb)); const uint64_t fg=g15MbGpuVa(fb);
   if(fva && !(fg&0xFFF)){memcpy(fva,g15Guc70Fw,g15Guc70Dma+0x100);for(uint32_t o=0;o<g15Guc70Dma+0x100;o+=64)g15Clf(fva+o);
    __asm__ volatile("mfence":::"memory");g15E7FwVa=fva;g15E7FwG=fg;}
  }
 }
}

// ===== Etapa 7 do GuC 70: recuperacao (ver o comentario de g15E7 junto do g15Ct70OnEvent) =====
static uint64_t g15E7CatT {};
static void g15E7Kick(uint32_t ms,uint32_t trig) {
 if(!g15E7Call)return;
 if(trig)g15E7Trig=trig;
 if(trig==2)absolutetime_to_nanoseconds(mach_absolute_time(),&g15E7CatT);
 if(!ms)thread_call_enter(g15E7Call);
 else {uint64_t dl;clock_interval_to_deadline(ms,kMillisecondScale,&dl);thread_call_enter_delayed(g15E7Call,dl);}
}
static void g15E7Flush(volatile void *p,uint32_t n) {
 auto b=reinterpret_cast<volatile uint8_t *>(reinterpret_cast<uint64_t>(p)&~63ULL);
 const uint32_t span=n+static_cast<uint32_t>(reinterpret_cast<uint64_t>(p)&63);
 for(uint32_t o=0;o<span;o+=64)g15Clf(b+o);
 __asm__ volatile("mfence":::"memory");
}
// Golden contexts do ADS (i915 guc_init_golden_context: a imagem padrao do motor, "nao precisa ate um hang"). RCS = a
// imagem segura da Apple (accel+0x1268, IOBufferMemoryDescriptor gravado no startGraphicsEngine pelo copyContextImage dos
// contextos de inicializacao; e o que o IGHardwareContext::restoreFromSafeImage usa no reset do host), 14 paginas como o
// tamanho do i915 no Gen12. BCS/VCS/VECS: a Apple nao tem imagem padrao; copia a LRC (2 paginas) de um contexto ocioso da
// classe. Uma vez por classe. -wex-g15-guc70-nogoldrcs / -nogoldxcs deixam zerado.
static void g15E7Golden() {
 auto &done=g15E7GoldDone;
 auto va=g15E7AdsVa; if(!va || !g15E7Accel || done==0xF)return;
 if(g15HangMmio && !g15E7[27]){g15E7[27]=*reinterpret_cast<volatile uint32_t *>(g15HangMmio+0xC340);g15E7[28]=*reinterpret_cast<volatile uint32_t *>(g15HangMmio+0xC050);}
 auto b=reinterpret_cast<G15GucAdsBlob70 *>(va); const uint32_t base=g15Guc70Rec[0]; constexpr uint32_t P=0x1000;
 static int noR=-1,noX=-1; if(noR<0){noR=checkKernelArgument("-wex-g15-guc70-nogoldrcs")?1:0;noX=checkKernelArgument("-wex-g15-guc70-nogoldxcs")?1:0;}
 if(!(done&1)) {
  const uint32_t l=b->ads.golden_context_lrca[0];
  auto img=OSDynamicCast(IOBufferMemoryDescriptor,*reinterpret_cast<OSObject **>(g15E7Accel+0x1268));
  if(noR || !l)done|=1;
  else if(img && img->getBytesNoCopy() && img->getLength()>=14*P) {
   memcpy(va+(l-base),img->getBytesNoCopy(),14*P); g15E7Flush(va+(l-base),14*P); g15E7[20]=14*P; done|=1;
  }
 }
 for(uint32_t c=1;c<4;++c) {
  if(done&(1U<<c))continue;
  const uint32_t l=b->ads.golden_context_lrca[c];
  if(noX || !l){done|=1U<<c;continue;}
  if(!g15E4Lock || !IOLockTryLock(g15E4Lock))break;
  for(uint32_t i=0,n=0;i<g15E4TabN && n<g15E4St[7];++i) {
   auto &e=g15E4Tab[i]; if(!e.st)continue; ++n;
   if(e.st!=3 || e.cls!=c || !e.cpu)continue;
   g15E7Flush(e.cpu,2*P);
   if((e.cpu[0x1014/4]&0x1FFFFC)!=(e.cpu[0x101C/4]&0x1FFFF8))continue;
   memcpy(va+(l-base),const_cast<const uint32_t *>(e.cpu),2*P); g15E7Flush(va+(l-base),2*P); done|=1U<<c; break;
  }
  IOLockUnlock(g15E4Lock);
 }
 g15E7[21]=done;
}
// Troca por MI_NOOP os MI_BATCH_BUFFER_START (0x31) e MI_SEMAPHORE_WAIT (0x1C) do anel do contexto entre h e t (como o
// __i915_request_skip, que zera o corpo do pedido culpado e mantem o breadcrumb): os stamps que a Apple poe no anel depois
// de cada batch continuam e os pedidos aparecem concluidos. Anel = *(*(hc+0xb0)+0x80) (IGHardwareRingBuffer -> buffer
// compartilhado, CPU em +0x38), tamanho accel+0x119c << 10 (getRingBufferSize). Leitura por comando (MI: opcode < 0x10 = 1
// dw, senao len 7:0 + 2; tipos 2 e 3: len 7:0 + 2); comando estranho para a leitura (g15E7[18]).
static volatile uint32_t *g15E7Ring(const G15E4Ctx *e,uint32_t &sz) {
 auto hc=reinterpret_cast<uint8_t *>(e->hc);
 auto rb=*reinterpret_cast<uint8_t **>(hc+0xb0);
 auto mb=rb?*reinterpret_cast<uint8_t **>(rb+0x80):nullptr;
 auto ring=mb?*reinterpret_cast<volatile uint32_t **>(mb+0x38):nullptr;
 auto accel=*reinterpret_cast<uint8_t **>(hc+0x50);
 sz=accel?(*reinterpret_cast<uint32_t *>(accel+0x119c))<<10:0;
 if(!ring || (reinterpret_cast<uint64_t>(ring)>>47)!=0x1FFFF || sz<0x1000 || sz>0x200000 || (sz&(sz-1))){++g15E7[18];return nullptr;}
 return ring;
}
// Etapa 8: adr/na = so os MI_SEMAPHORE_WAIT com esse endereco (dw2 | dw3 << 32); col = coleta os enderecos em vez de anular.
static void g15E7Nop(const G15E4Ctx *e,uint32_t h,uint32_t t,bool semOnly=false,uint64_t *adr=nullptr,uint32_t *na=nullptr,bool col=false) {
 uint32_t sz=0; auto ring=g15E7Ring(e,sz); if(!ring)return;
 uint32_t p=(h&0x1FFFFC)&(sz-1); const uint32_t end=(t&0x1FFFF8)&(sz-1);
 uint32_t rem=(end+sz-p)&(sz-1);
 auto fl=[&](uint32_t a,uint32_t n){for(uint32_t o=0;o<n+64;o+=64)g15Clf(reinterpret_cast<volatile uint8_t *>(ring)+(((a&~63U)+o)&(sz-1)));__asm__ volatile("mfence":::"memory");};
 fl(p,rem);
 const uint32_t p0=p, rem0=rem;
 while(rem) {
  const uint32_t d=ring[p/4], ty=d>>29; uint32_t len=0, op=0xFF;
  if(ty==0){op=(d>>23)&0x3F;len=op<0x10?1:(d&0xFF)+2;}
  else if(ty==2 || ty==3)len=(d&0xFF)+2;
  else {++g15E7[18];break;}
  if(len*4>rem){++g15E7[18];break;}
  if(op==0x08 && !(d&1))++g15E8[15];   // MI_ARB_ON_OFF desligando a arbitragem (o motor nao preempta ate religar)
  if(adr && na && op==0x1C && len>=4) {
   const uint64_t a=(ring[((p+8)&(sz-1))/4]|(static_cast<uint64_t>(ring[((p+12)&(sz-1))/4]&0xFFFF)<<32))&~3ULL;
   if(col){bool have=false;for(uint32_t k=0;k<*na;++k)if(adr[k]==a)have=true;if(!have && *na<8){adr[(*na)++]=a;++g15E8[24];}}
   else if(!(g15V8() && g15V8Ser(e,ring,p,sz)))for(uint32_t k=0;k<*na;++k)if(adr[k]==a){for(uint32_t j=0;j<len;++j)ring[((p+4*j)&(sz-1))/4]=0;++g15E7[17];++g15E8[25];break;}
  }
  else if((op==0x31 && !semOnly) || op==0x1C) {
   if(op==0x1C && len>=4 && g15V8() && g15V8Ser(e,ring,p,sz)){p=(p+4*len)&(sz-1); rem-=4*len; continue;}
   for(uint32_t k=0;k<len;++k)ring[((p+4*k)&(sz-1))/4]=0;
   if(op==0x31)++g15E7[16]; else ++g15E7[17];
  }
  p=(p+4*len)&(sz-1); rem-=4*len;
 }
 fl(p0,rem0);
}
// Imagem do contexto pronta para reenvio a partir de h: com scrub, imagem limpa da Apple (beginReset/endReset: imagem
// segura no RCS, PDPs, registradores do anel), como o lrc_init_regs do i915, e o anel anulado de h ate o tail; sempre:
// head = h, tail mantido e BB_STATE = PPGTT fora de batch (sem retomar um batch velho da imagem; init_common_regs do i915).
// v4 (R1 16:21: page fault no initRingGPUVirtualAddress dentro do endReset: o contexto de um processo morto ja tinha o
// buffer do anel solto, antes do cleanupSharedPrivateData que o tira da nossa tabela). Contexto morrendo = sem anel, sem
// LRC ou sem tarefa: nao toca na Apple, so descarta o trabalho (head = tail).
static bool g15E7Alive(const G15E4Ctx *e) {
 auto hc=reinterpret_cast<const uint8_t *>(e->hc); if(!hc)return false;
 auto rb=*reinterpret_cast<uint8_t *const *>(hc+0xb0);
 return rb && *reinterpret_cast<void *const *>(rb+0x80) && *reinterpret_cast<void *const *>(hc+0x98) &&
  *reinterpret_cast<void *const *>(hc+0x58) && *reinterpret_cast<void *const *>(hc+0x50);
}
static uint32_t g15E7Dying {};
static void g15E7Fix(G15E4Ctx *e,uint32_t h,bool scrub) {
 auto lrc=e->cpu; if(!lrc)return;
 if(!g15E7Alive(e)) {
  ++g15E7Dying; g15E7[38]=g15E7Dying;
  g15E7Flush(lrc+0x1000/4,0x40); lrc[0x1014/4]=lrc[0x101C/4]&0x1FFFF8; g15E7Flush(lrc+0x1000/4,0x40);
  return;
 }
 g15E7Flush(lrc+0x1000/4,0x80);
 const uint32_t t=lrc[0x101C/4];
 if(scrub && g15E7BeginReset && g15E7EndReset) {
  g15E7BeginReset(reinterpret_cast<void *>(e->hc)); g15E7EndReset(reinterpret_cast<void *>(e->hc)); ++g15E7[15];
 }
 lrc[0x1014/4]=h&0x1FFFFC; lrc[0x101C/4]=t;
 if((lrc[0x1040/4]&0xFFF)==0x110 && (lrc[0x1038/4]&0xFFF)==0x140){lrc[0x1034/4]=0;lrc[0x103C/4]=0;lrc[0x1044/4]=0x20;}
 g15E7Flush(lrc+0x1000/4,0x80);
 if(scrub)g15E7Nop(e,h,t);
}
static void g15E7Enable(G15E4Ctx *e) {
 if(g15SLOn())g15SLAdd(14,0xFF,e->cls,0,e->id,e->pid,0xE7);   // v8e: ligar pela recuperacao/chute (aux = 0xE7)
 __atomic_add_fetch(&g15E5PendOn,1,__ATOMIC_RELAXED);   // o MODE_DONE ligado desconta no leitor
 g15E4Want(0x1002,e->id,1); const uint32_t q[3] {0x1001,e->id,1}; g15E4Send(q,3); g15E4Wait(0x1002,e->id); g15E4Want(0,0);
 e->st=3; ++g15E7[14];
}
// CONTEXT_RESET: o GuC ja resetou o motor e deixou o contexto desligado (i915 __guc_reset_context: clr_context_enabled).
static void g15E8Discard(G15E4Ctx *e);
static void g15E8StrikeAdd(const G15E4Ctx *e,uint64_t now);
static bool g15E8Pending(const G15E4Ctx *e);
static bool g15E8Complete(G15E4Ctx *e);
static uint32_t g15E7Light(uint32_t id) {
 G15E4Ctx *e=nullptr;
 for(uint32_t i=0;i<g15E4TabN && !e;++i)if(g15E4Tab[i].st && g15E4Tab[i].id==id)e=&g15E4Tab[i];
 if(!e || !e->cpu)return 0;
 ++g15E7[26];
 // etapa 8 v3 (01/12 10:05-10:09: o contexto 6 do WindowServer com 70 CONTEXT_RESET e 170 CAT em poucos minutos, a tela
 // congelada): o mesmo contexto 5 vezes em 10 s -> o trabalho pendente dele e descartado (stamps proprios concluidos) em
 // vez de reenviado; o proximo envio o religa. Culpa para a tarefa (o WindowServer nao e banido).
 if(!g15E8Off()) {
  static uint32_t lastId=0, n=0; static uint64_t t0=0; const uint64_t now=g15E8Now();
  if(id!=lastId || now-t0>10000000000ULL){lastId=id;n=0;t0=now;}
  if(++n>=5) {
   n=0; ++g15E8[28]; g15E8[29]=id; g15E8[30]=e->pid; g15E8StrikeAdd(e,now);
   if(e->st==3)e->st=1;
   g15E8Discard(e);
   g15E7Kick(0,0);
   return 1;
  }
 }
 if(e->st==3)e->st=1;
 g15E7Flush(e->cpu+0x1000/4,0x40);
 const uint32_t h=e->cpu[0x1014/4];
 g15E7Fix(e,h,true);
 if((h&0x1FFFFC)!=(e->cpu[0x101C/4]&0x1FFFF8) && e->st==1)g15E7Enable(e);
 return 1;
}
// v3 (R1 16:06: os 3 motores parados em MI_SEMAPHORE_WAIT esperando stamps de processos mortos pelo kill -9; cada
// GDRST resolvia um pedaco e voltava, ate o freio de 6 em 60 s): chute sem GDRST nos contextos com trabalho da classe do
// stamp que estourou. MODE_SET disable (o GuC tira o contexto do motor e salva a imagem), se o head salvo esta num
// MI_SEMAPHORE_WAIT anula so esse comando, MODE_SET enable. Contexto que nao sai do motor = o GuC reseta (CONTEXT_RESET).
static void g15E7KickRun(uint32_t kc) {
 for(uint32_t i=0;i<g15E4TabN && !g15E7Dead;++i) {
  auto &e=g15E4Tab[i];
  if(e.st!=3 || !e.cpu || !(kc&(1U<<e.cls)))continue;
  g15E7Flush(e.cpu+0x1000/4,0x40);
  if((e.cpu[0x1014/4]&0x1FFFFC)==(e.cpu[0x101C/4]&0x1FFFF8))continue;
  g15E4Want(0x1002,e.id,0); const uint32_t q[3] {0x1001,e.id,0}; g15E4Send(q,3); g15E4Wait(0x1002,e.id); g15E4Want(0,0);
  if(g15E7Dead)break;
  e.st=1; ++g15E7[33];
  g15E7Flush(e.cpu+0x1000/4,0x40);
  const uint32_t h=e.cpu[0x1014/4]&0x1FFFFC, t=e.cpu[0x101C/4]&0x1FFFF8;
  // v5: morrendo -> descarta o trabalho (a v4 deixava a LRC pendente e desligada: o 3o timeout via a classe "pendente" e
  // repetia a recuperacao completa ate o freio, R1 16:35)
  if(!g15E7Alive(&e)){g15E7Fix(&e,0,false);continue;}
  uint32_t sz=0; auto ring=g15E7Ring(&e,sz);
  if(ring && h!=t) {
   const uint32_t p=h&(sz-1); g15Clf(ring+p/4); __asm__ volatile("mfence":::"memory");
   const uint32_t d=ring[p/4];
   // v4: parado num semaforo -> anula todos os MI_SEMAPHORE_WAIT pendentes desse contexto (a v3 so o 1o: 7 recuperacoes
   // completas em 1 min no R1 de 16:19, o contexto parava no semaforo seguinte); os batches ficam
   if((d>>29)==0 && ((d>>23)&0x3F)==0x1C){++g15E7[34];g15E7Nop(&e,h,t,true);}
   else ++g15E7[35];
  }
  if(h!=t)g15E7Enable(&e);
 }
}
// Alguma LRC da classe GuC com trabalho pendente? (sem a trava: devolve true)
static bool g15E7ClassPending(uint32_t gc) {
 if(!g15E4Lock || !IOLockTryLock(g15E4Lock))return true;
 bool pend=g15V8HSt[5]!=0;   // v8h: retido conta como pendente (nada de stamp orfao)
 for(uint32_t i=0;i<g15E4TabN && !pend;++i) {
  auto &e=g15E4Tab[i]; if(!e.st || !e.cpu || e.cls!=gc || !g15E7Alive(&e))continue;   // v5: morrendo nao conta
  g15E7Flush(e.cpu+0x1000/4,0x40);
  pend=(e.cpu[0x1014/4]&0x1FFFFC)!=(e.cpu[0x101C/4]&0x1FFFF8);
 }
 IOLockUnlock(g15E4Lock);
 return pend;
}
// v7: algum contexto vivo dono do stamp idx com trabalho pendente? Dono = canal do contexto (hc+0xb8), indice do stamp
// em canal+0x20 (o mesmo que o eventTimeout da Apple compara). Sem a trava: true.
static bool g15E7IdxPending(uint32_t idx) {
 if(!g15E4Lock || !IOLockTryLock(g15E4Lock))return true;
 bool pend=g15V8HSt[5]!=0;   // v8h
 for(uint32_t i=0;i<g15E4TabN && !pend;++i) {
  auto &e=g15E4Tab[i]; if(!e.st || !e.cpu || !g15E7Alive(&e))continue;
  auto ch=*reinterpret_cast<uint8_t *const *>(reinterpret_cast<const uint8_t *>(e.hc)+0xb8);
  if(!ch || *reinterpret_cast<const uint32_t *>(ch+0x20)!=idx)continue;
  g15E7Flush(e.cpu+0x1000/4,0x40);
  pend=(e.cpu[0x1014/4]&0x1FFFFC)!=(e.cpu[0x101C/4]&0x1FFFF8);
 }
 IOLockUnlock(g15E4Lock);
 return pend;
}
// Stamp orfao (o produtor morreu e nenhuma LRC da classe tem trabalho): conclui como o stampban do host (27/11):
// slot = enviado, sfence, IntelAccelerator::signalStampUpdate. IOAccelEventMachineFast2 487.4.4: enviado = *(em+0xFC+idx*24),
// slot = (*(em+0x28))[idx]. Tambem solta os MI_SEMAPHORE_WAIT da GPU que leem esse slot.
static bool g15E7StampDone(void *em,uint32_t idx) {
 if(!g15E7SigStamp || !em || idx>=64)return false;
 auto m=static_cast<uint8_t *>(em); auto accel=*reinterpret_cast<uint8_t **>(m+0x10); if(!accel)return false;
 const int32_t lo=*reinterpret_cast<int32_t *>(accel+0x11A0),hi=*reinterpret_cast<int32_t *>(accel+0x11A4);
 if(lo<=static_cast<int32_t>(idx) && static_cast<int32_t>(idx)<=hi)return false;   // stamps do display
 const uint32_t sent=*reinterpret_cast<volatile uint32_t *>(m+0xFC+static_cast<size_t>(idx)*24);
 auto slots=*reinterpret_cast<volatile uint32_t *volatile **>(m+0x28);
 volatile uint32_t *slot=slots?slots[idx]:nullptr;
 if(!slot)return false;
 *slot=sent; __asm__ volatile("sfence":::"memory");
 const uint64_t mask=1ULL<<idx;
 reinterpret_cast<void (*)(void *,const uint64_t *)>(g15E7SigStamp)(accel,&mask);
 ++g15E7[36];
 return true;
}
// Etapa 7b: o caminho de canal da Apple no modo 70. O eventTimeout (nosso) devolve o canal do contexto dono do stamp e
// o IOAF2 faz o restart dele: IOAccelFIFOChannel2::restart marca a fence do pedido culpado com erro (o app recebe "GPU
// travou"), IGAccelFIFOChannel::resetHardwareAndReplay chama IGHardwareRingBuffer::resetGraphicsEngine(hc) e manda um stamp
// novo (incrementStamp + submitStampCommand -> nosso envio) e espera 1 s. No modo 70 o resetGraphicsEngine nao faz GDRST
// (o motor e do GuC): desliga o contexto no GuC, imagem limpa, anula batches e semaforos do anel (sobram os stamps, como o
// CS5::processGPUReset deixa so o stamp do culpado), religa e devolve true.
static G15E4Ctx *g15E7Owner(uint32_t idx,bool &pend) {   // sob g15E4Lock
 pend=false; g15V8hReleaseAll();   // v8h: o restart da Apple ve o anel inteiro
 for(uint32_t i=0;i<g15E4TabN;++i) {
  auto &e=g15E4Tab[i]; if(!e.st || !e.cpu || !g15E7Alive(&e))continue;
  auto ch=*reinterpret_cast<uint8_t *const *>(reinterpret_cast<const uint8_t *>(e.hc)+0xb8);
  if(!ch || *reinterpret_cast<const uint32_t *>(ch+0x20)!=idx)continue;
  g15E7Flush(e.cpu+0x1000/4,0x40);
  if((e.cpu[0x1014/4]&0x1FFFFC)!=(e.cpu[0x101C/4]&0x1FFFF8)){pend=true;return &e;}
 }
 return nullptr;
}
// 7b v2: descarta o trabalho pendente do contexto (desliga no GuC, head = tail) e conclui o stamp do canal dele
// (slot = enviado + signalStampUpdate), como o stampban do host. Para o restart que nao termina (R1 18:12: o mesmo idx
// voltou a estourar ate o freio, com o resetHardwareAndReplay do RCS repetindo enquanto o stamp novo nao chega).
static void g15E7Force(G15E4Ctx *e) {   // sob g15E4Lock
 if(!e || !e->cpu)return;
 if(e->st==3 && !g15E7Dead) {
  g15E4Want(0x1002,e->id,0); const uint32_t q[3] {0x1001,e->id,0}; g15E4Send(q,3); g15E4Wait(0x1002,e->id); g15E4Want(0,0);
  e->st=1;
 }
 // etapa 8 v3: conclui so os stamps do proprio contexto (o indice e compartilhado: slot = enviado concluia o trabalho
 // pendente de outros, ex. o WindowServer, que perdia a memoria com a GPU ainda usando -> rajada de CAT do contexto 6)
 if(g15V8() && g15E7Alive(e)) {   // v8: o restante vira NOP + stamps e roda (a espera orfa e anulada)
  g15E7Flush(e->cpu+0x1000/4,0x40);
  g15V8Skip(e,e->cpu[0x1014/4],e->cpu[0x101C/4]); ++g15V8C[5];
  if(e->st==1 && !g15E7Dead && g15E8Pending(e))g15E7Enable(e);
  return;
 }
 if(!g15E8Off() && g15E7Alive(e) && g15E8Pending(e)){if(g15E8Complete(e))++g15E8[32];else ++g15E8[33];}
 g15E7Flush(e->cpu+0x1000/4,0x40);
 g15E7Fix(e,e->cpu[0x101C/4],false);
}
static void g15E7ForceStamp(const uint8_t *hc) {
 auto accel=*reinterpret_cast<uint8_t *const *>(hc+0x50); auto ch=*reinterpret_cast<uint8_t *const *>(hc+0xb8);
 auto em=accel?*reinterpret_cast<void *const *>(accel+0x380):nullptr;
 if(em && ch && g15E7StampDone(em,*reinterpret_cast<const uint32_t *>(ch+0x20)))++g15E7[47];
}
// ===== Etapa 8 (ver o comentario de g15E8 junto do g15Ct70OnEvent) =====
static int32_t g15E8Idx(const G15E4Ctx *e) {   // indice do stamp do canal do contexto (hc+0xb8, +0x20); -1 = sem canal
 auto hc=reinterpret_cast<const uint8_t *>(e->hc); if(!hc)return -1;
 auto ch=*reinterpret_cast<uint8_t *const *>(hc+0xb8); if(!ch)return -1;
 const uint32_t i=*reinterpret_cast<const uint32_t *>(ch+0x20); return i<64?static_cast<int32_t>(i):-1;
}
static bool g15E8Pending(const G15E4Ctx *e) {
 if(g15V8hHeld(e))return true;   // v8h
 g15E7Flush(e->cpu+0x1000/4,0x40); return (e->cpu[0x1014/4]&0x1FFFFC)!=(e->cpu[0x101C/4]&0x1FFFF8);
}
static void *g15E8TaskOf(const G15E4Ctx *e) {
 auto hc=reinterpret_cast<const uint8_t *>(e->hc); return hc?*reinterpret_cast<void *const *>(hc+0x58):nullptr;
}
// O signalStampUpdate (a Apple ve o stamp concluido) roda no workloop do acelerador e fora do g15E4Lock (o sinal pode
// gerar envios): g15E8Signal no fim do g15E7Fire, com os indices de g15E8DoneMask.
static IOReturn g15E8SignalAct(OSObject *,void *a0,void *,void *,void *) {
 reinterpret_cast<void (*)(void *,const uint64_t *)>(g15E7SigStamp)(g15E7Accel,static_cast<const uint64_t *>(a0));
 return kIOReturnSuccess;
}
static void g15E8Signal() {   // sem o g15E4Lock
 uint64_t m=__atomic_exchange_n(&g15E8DoneMask,0,__ATOMIC_RELAXED);
 if(!m || !g15E7SigStamp || !g15E7Accel)return;
 auto svc=reinterpret_cast<IOService *>(g15E7Accel); auto wl=svc->getWorkLoop();
 if(wl)wl->runAction(g15E8SignalAct,svc,&m); else g15E8SignalAct(svc,&m,nullptr,nullptr,nullptr);
 g15E8[21]+=static_cast<uint32_t>(__builtin_popcountll(m));
}
// Desregistro (free/PreFree) com trabalho pendente: conclui o stamp do canal se nenhum outro contexto vivo do mesmo
// canal tem trabalho (o equivalente a sinalizar as fences do processo morto). Sob g15E4Lock, depois do DEREGISTER.
// v2 (R1 01/12 09:45 com a v1: os 5 desregistros pendentes recusados -> o indice do stamp e compartilhado entre canais;
// slot = "enviado" concluiria o trabalho dos outros). O slot so avanca ate o ultimo stamp do PROPRIO contexto (valor da
// escrita imediata no anel pendente: PIPE_CONTROL do RCS, MI_FLUSH_DW/MI_STORE_DATA_IMM dos outros; candidato = valor
// entre o slot atual e o enviado do indice), e para antes do 1o stamp pendente de outro contexto vivo do mesmo indice
// (os valores sao crescentes por indice: esse outro ainda escreve o dele).
static bool g15E8StampScan(const G15E4Ctx *e,uint32_t cur,uint32_t sent,uint32_t &lo,uint32_t &hi) {
 uint32_t sz=0; auto ring=g15E7Ring(e,sz); if(!ring)return false;
 g15E7Flush(e->cpu+0x1000/4,0x40);
 uint32_t p=(e->cpu[0x1014/4]&0x1FFFFC)&(sz-1); const uint32_t end=(e->cpu[0x101C/4]&0x1FFFF8)&(sz-1);
 uint32_t rem=(end+sz-p)&(sz-1);
 for(uint32_t o=0;o<rem+64;o+=64)g15Clf(reinterpret_cast<volatile uint8_t *>(ring)+(((p&~63U)+o)&(sz-1)));
 __asm__ volatile("mfence":::"memory");
 const uint32_t lim=sent-cur; bool any=false; uint32_t dlo=0,dhi=0;
 auto at=[&](uint32_t k){return ring[((p+4*k)&(sz-1))/4];};
 while(rem) {
  const uint32_t d=ring[p/4], ty=d>>29; uint32_t len=0, op=0xFF; bool w=false; uint32_t v=0;
  if(ty==0){op=(d>>23)&0x3F;len=op<0x10?1:(d&0xFF)+2;}
  else if(ty==2 || ty==3)len=(d&0xFF)+2;
  else break;
  if(len*4>rem)break;
  if(ty==3 && (d&0xFFFF0000U)==0x7A000000U && len>=6 && ((at(1)>>14)&3)==1){w=true;v=at(4);}   // PIPE_CONTROL
  else if(ty==0 && op==0x26 && len>=4 && ((d>>14)&3)==1){w=true;v=at(3);}                      // MI_FLUSH_DW
  else if(ty==0 && op==0x20 && len>=4){w=true;v=at(3);}                                          // MI_STORE_DATA_IMM
  if(w){const uint32_t dv=v-cur;if(dv && dv<=lim){if(!any || dv<dlo)dlo=dv;if(!any || dv>dhi)dhi=dv;any=true;}}
  p=(p+4*len)&(sz-1); rem-=4*len;
 }
 if(any){lo=cur+dlo;hi=cur+dhi;}
 return any;
}
// Sob g15E4Lock, com o anel pendente do contexto ainda intacto (antes do head = tail).
static bool g15E8Complete(G15E4Ctx *e) {
 if(g15E8Off() || !e->cpu || !g15E7Alive(e))return false;
 const int32_t idx=g15E8Idx(e); auto accel=g15E7Accel;
 auto em=accel?*reinterpret_cast<uint8_t *const *>(accel+0x380):nullptr;
 if(idx<0 || !em)return false;
 const int32_t dlo=*reinterpret_cast<const int32_t *>(accel+0x11A0),dhi=*reinterpret_cast<const int32_t *>(accel+0x11A4);
 if(dlo<=idx && idx<=dhi)return false;   // stamps do display
 auto slots=*reinterpret_cast<volatile uint32_t *volatile **>(em+0x28);
 volatile uint32_t *slot=slots?slots[idx]:nullptr; if(!slot)return false;
 const uint32_t sent=*reinterpret_cast<volatile uint32_t *>(em+0xFC+static_cast<size_t>(idx)*24);
 const uint32_t cur=*slot;
 uint32_t lo=0,hi=0;
 if(!g15E8StampScan(e,cur,sent,lo,hi)){++g15E8[26];return false;}
 uint32_t v=hi;
 for(uint32_t i=0;i<g15E4TabN;++i) {
  auto &o=g15E4Tab[i]; if(&o==e || !o.st || !o.cpu || !g15E7Alive(&o) || g15E8Idx(&o)!=idx || !g15E8Pending(&o))continue;
  uint32_t olo=0,ohi=0;
  if(g15E8StampScan(&o,cur,sent,olo,ohi) && olo-cur<=v-cur){v=olo-1;++g15E8[23];}
 }
 const uint32_t adv=v-cur;
 if(!adv || adv>sent-cur)return false;
 if(g15SLOn())g15SLAdd(6,static_cast<uint32_t>(idx),e->cls,v,e->id,e->pid,cur);
 *slot=v; __asm__ volatile("sfence":::"memory");
 __atomic_or_fetch(&g15E8DoneMask,1ULL<<idx,__ATOMIC_RELAXED);
 ++g15E8[4]; g15E8[27]=adv;
 return true;
}
// v8b: maior valor de stamp que o contexto o escreve no trabalho pendente, entre cur (exclusive) e d (inclusive), ou best.
static uint32_t g15V8Best(const G15E4Ctx *o,uint32_t cur,uint32_t sent,uint32_t d,uint32_t best) {
 uint32_t sz=0; auto ring=g15E7Ring(o,sz); if(!ring)return best;
 g15E7Flush(o->cpu+0x1000/4,0x40);
 uint32_t p=(o->cpu[0x1014/4]&0x1FFFFC)&(sz-1); const uint32_t end=(g15V8hEnd(o)&0x1FFFF8)&(sz-1);   // v8h: com o retido
 uint32_t rem=(end+sz-p)&(sz-1);
 for(uint32_t x=0;x<rem+64;x+=64)g15Clf(reinterpret_cast<volatile uint8_t *>(ring)+(((p&~63U)+x)&(sz-1)));
 __asm__ volatile("mfence":::"memory");
 auto at=[&](uint32_t k){return ring[((p+4*k)&(sz-1))/4];};
 while(rem) {
  const uint32_t w=ring[p/4], ty=w>>29; uint32_t len=0, op=0xFF; bool wr=false; uint32_t v=0;
  if(ty==0){op=(w>>23)&0x3F;len=op<0x10?1:(w&0xFF)+2;}
  else if(ty==2 || ty==3)len=(w&0xFF)+2;
  else break;
  if(len*4>rem)break;
  if(ty==3 && (w&0xFFFF0000U)==0x7A000000U && len>=6 && ((at(1)>>14)&3)==1){wr=true;v=at(4);}
  else if(ty==0 && op==0x26 && len>=4 && ((w>>14)&3)==1){wr=true;v=at(3);}
  else if(ty==0 && op==0x20 && len>=4){wr=true;v=at(3);}
  if(wr){const uint32_t dv=v-cur; if(dv && dv<=sent-cur && dv<=d-cur && dv>best-cur)best=v;}
  p=(p+4*len)&(sz-1); rem-=4*len;
 }
 return best;
}
// v8b: o MI_SEMAPHORE_WAIT em ring[p] e a serializacao do proprio indice do contexto e? Se for, rebaixa o valor esperado
// para o maior valor que ainda sera escrito (por um contexto vivo pendente do indice) abaixo dele, ou o slot atual; fica.
static bool g15V8Ser(const G15E4Ctx *e,volatile uint32_t *ring,uint32_t p,uint32_t sz) {
 if(!e || !g15E7Alive(e))return false;
 const uint64_t adr=(ring[((p+8)&(sz-1))/4]|(static_cast<uint64_t>(ring[((p+12)&(sz-1))/4]&0xFFFF)<<32))&~3ULL;
 const uint32_t d=ring[((p+4)&(sz-1))/4];
 const int32_t idx=g15E8Idx(e); auto hc=reinterpret_cast<const uint8_t *>(e->hc); auto accel=g15E7Accel;
 auto rb=*reinterpret_cast<const uint8_t *const *>(hc+0xb0);
 auto em=accel?*reinterpret_cast<uint8_t *const *>(accel+0x380):nullptr;
 if(idx<0 || !rb || !em)return false;
 const uint64_t base=*reinterpret_cast<const uint64_t *>(rb+0x28)&0xFFFFFFFFFFFCULL;
 if(!base || adr!=base+static_cast<uint64_t>(idx)*64)return false;   // nao e a serializacao do proprio indice
 auto slots=*reinterpret_cast<volatile uint32_t *volatile **>(em+0x28);
 volatile uint32_t *slot=slots?slots[idx]:nullptr; if(!slot)return false;
 const uint32_t cur=*slot, sent=*reinterpret_cast<volatile uint32_t *>(em+0xFC+static_cast<size_t>(idx)*24);
 ++g15V8C[2];
 if(static_cast<int32_t>(cur-d)>=0)return true;   // ja satisfeita
 uint32_t best=cur;
 for(uint32_t i=0;i<g15E4TabN;++i) {
  auto &o=g15E4Tab[i]; if(!o.st || !o.cpu || !g15E7Alive(&o) || g15E8Idx(&o)!=idx || !g15E8Pending(&o))continue;
  best=g15V8Best(&o,cur,sent,d,best);
 }
 // d (o valor do antecessor) ainda vem de um vivo: a espera esta certa; senao, o maior que vem abaixo dele
 if(best!=d){if(g15SLOn())g15SLAdd(7,static_cast<uint32_t>(idx),e->cls,d,e->id,e->pid,best); ring[((p+4)&(sz-1))/4]=best; g15Clf(ring+((p+4)&(sz-1))/4); __asm__ volatile("mfence":::"memory"); ++g15V8C[3];}
 return true;
}
// v8b: rebaixa as esperas de serializacao de todo contexto vivo com trabalho pendente (depois que trabalho sumiu).
// v8c (Galeria 11:50 com a v8b: a espera ja em execucao no motor nao rele o anel; so saia no ENGINE_FAILURE): com kick,
// o contexto que estava no GuC (st 3) e teve espera rebaixada sai do motor (MODE_SET 0, imagem salva com o head na
// espera) e volta (MODE_SET 1): o motor busca de novo o MI_SEMAPHORE_WAIT, ja com o valor novo.
static void g15V8RebaseAll(bool kick) {
 if(!g15V8())return;
 for(uint32_t i=0;i<g15E4TabN;++i) {
  const uint32_t before=g15V8C[3];
  auto &o=g15E4Tab[i]; if(!o.st || !o.cpu || !g15E7Alive(&o) || !g15E8Pending(&o))continue;
  uint32_t sz=0; auto ring=g15E7Ring(&o,sz); if(!ring)continue;
  uint32_t p=(o.cpu[0x1014/4]&0x1FFFFC)&(sz-1); const uint32_t end=(o.cpu[0x101C/4]&0x1FFFF8)&(sz-1);
  uint32_t rem=(end+sz-p)&(sz-1);
  for(uint32_t x=0;x<rem+64;x+=64)g15Clf(reinterpret_cast<volatile uint8_t *>(ring)+(((p&~63U)+x)&(sz-1)));
  __asm__ volatile("mfence":::"memory");
  while(rem) {
   const uint32_t w=ring[p/4], ty=w>>29; uint32_t len=0, op=0xFF;
   if(ty==0){op=(w>>23)&0x3F;len=op<0x10?1:(w&0xFF)+2;}
   else if(ty==2 || ty==3)len=(w&0xFF)+2;
   else break;
   if(len*4>rem)break;
   if(op==0x1C && len>=4)g15V8Ser(&o,ring,p,sz);
   p=(p+4*len)&(sz-1); rem-=4*len;
  }
  if(kick && g15V8C[3]!=before && o.st==3 && !g15E7Dead && !checkKernelArgument("-wex-g15-guc70-nokick")) {
   g15E4Want(0x1002,o.id,0); const uint32_t q[3] {0x1001,o.id,0}; g15E4Send(q,3); g15E4Wait(0x1002,o.id); g15E4Want(0,0);
   if(g15E7Dead){++g15V8C[9];return;}
   o.st=1; ++g15V8C[8]; if(g15SLOn())g15SLAdd(8,0xFF,o.cls,0,o.id,o.pid,0);
   if(g15E8Pending(&o))g15E7Enable(&o);
  }
 }
}
// v8d: registro de stamps. Entrada (8 u32): t ms, tipo | idx<<8 | classe<<16, valor, id do contexto, pid, slot e
// enviado do indice no momento, aux. Tipos: 1 escrita no envio, 2 espera de serializacao no envio (valor = esperado),
// 3 buraco (valor pulado; aux = tamanho), 4 perda no contexto solto, 5 troca de LRCA (sem ler a LRC velha), 6 conclusao pela CPU
// (aux = slot antes), 7 rebaixamento (aux = novo), 8 chute, 9 recuperacao completa, 10 envio com o GuC parado (valor = tail),
// 11 chegada (slot andou; aux = slot anterior), 12 contexto solto morrendo (sem anel). v8e (GuC; id em "ctx"):
// 13 REGISTER (valor = dw0 do descritor), 14 MODE_SET ligar (valor = tail; aux = pendentes ou 0xE7 recuperacao),
// 15 MODE_DONE (aux = estado), 16 DEREGISTER_DONE, 17 CONTEXT_RESET, 18 ENGINE_FAILURE (ctx = instancia, aux = motivo),
// 19 SCHED_CONTEXT (valor = tail). -wex-g15-guc70-nostamplog desliga.
struct G15SL {uint32_t t,k,val,id,pid,slot,sent,aux;};
static G15SL g15SL[4096]; static uint32_t g15SLN;
// v8d2: copia congelada do registro na 1a e na ultima recuperacao completa (a janela viva cobre so segundos de Galeria)
static G15SL g15SLF[2][4096]; static uint32_t g15SLFN[2], g15SLFK; static uint32_t g15SLLastW[64]; static uint32_t g15SLLastSlot[8];
static bool g15SLOn() {static int v=-1;if(v<0)v=checkKernelArgument("-wex-g15-guc70-nostamplog")?0:1;return v;}
static void g15SLAdd(uint32_t kind,uint32_t idx,uint32_t cls,uint32_t val,uint32_t id,uint32_t pid,uint32_t aux) {
 const uint32_t n=__atomic_fetch_add(&g15SLN,1,__ATOMIC_RELAXED);
 G15SL &x=g15SL[n&4095];
 x.t=static_cast<uint32_t>(g15E8Now()/1000000ULL); x.k=(kind&0xFF)|((idx&0xFF)<<8)|((cls&0xFF)<<16);
 x.val=val; x.id=id; x.pid=pid; x.aux=aux; x.slot=0; x.sent=0;
 auto accel=g15E7Accel; auto em=accel?*reinterpret_cast<uint8_t *const *>(accel+0x380):nullptr;
 if(em && idx<64) {
  auto slots=*reinterpret_cast<volatile uint32_t *volatile **>(em+0x28);
  if(slots && slots[idx])x.slot=*slots[idx];
  x.sent=*reinterpret_cast<volatile uint32_t *>(em+0xFC+static_cast<size_t>(idx)*24);
 }
 if(kind==9 || kind==22) {   // congela: 0 = primeira recuperacao/acumulo, 1 = a mais recente (v8h6: 22 = acumulo de contextos)
  const uint32_t f=g15SLFK++?1:0;
  memcpy(g15SLF[f],g15SL,sizeof(g15SL)); g15SLFN[f]=n+1;
 }
}
static uint64_t g15SLBase(const G15E4Ctx *e) {
 auto hc=reinterpret_cast<const uint8_t *>(e->hc); if(!hc)return 0;
 auto rb=*reinterpret_cast<const uint8_t *const *>(hc+0xb0); if(!rb)return 0;
 return *reinterpret_cast<const uint64_t *>(rb+0x28)&0xFFFFFFFFFFFCULL;
}
// percorre o anel de from a to; cb(tipo 1 escrita/2 espera, idx, valor)
template<typename F> static void g15SLWalk(const G15E4Ctx *e,uint32_t from,uint32_t to,F cb) {
 uint32_t sz=0; auto ring=g15E7Ring(e,sz); const uint64_t base=g15SLBase(e); if(!ring || !base)return;
 uint32_t p=(from&0x1FFFFC)&(sz-1); const uint32_t end=(to&0x1FFFF8)&(sz-1);
 uint32_t rem=(end+sz-p)&(sz-1);
 for(uint32_t x=0;x<rem+64;x+=64)g15Clf(reinterpret_cast<volatile uint8_t *>(ring)+(((p&~63U)+x)&(sz-1)));
 __asm__ volatile("mfence":::"memory");
 auto at=[&](uint32_t k){return ring[((p+4*k)&(sz-1))/4];};
 auto ix=[&](uint64_t a)->uint32_t{a&=~3ULL;return (a>=base && a<base+64*64 && !((a-base)&63))?static_cast<uint32_t>((a-base)>>6):0xFF;};
 while(rem) {
  const uint32_t w=ring[p/4], ty=w>>29; uint32_t len=0, op=0xFF;
  if(ty==0){op=(w>>23)&0x3F;len=op<0x10?1:(w&0xFF)+2;}
  else if(ty==2 || ty==3)len=(w&0xFF)+2;
  else break;
  if(len*4>rem)break;
  if(ty==3 && (w&0xFFFF0000U)==0x7A000000U && len>=6 && ((at(1)>>14)&3)==1){const uint32_t i=ix(at(2)|(static_cast<uint64_t>(at(3)&0xFFFF)<<32));if(i<64)cb(1,i,at(4));}
  else if(ty==0 && op==0x26 && len>=4 && ((w>>14)&3)==1){const uint32_t i=ix(at(1)|(static_cast<uint64_t>(at(2)&0xFFFF)<<32));if(i<64)cb(1,i,at(3));}
  else if(ty==0 && op==0x20 && len>=4){const uint32_t i=ix(at(1)|(static_cast<uint64_t>(at(2)&0xFFFF)<<32));if(i<64)cb(1,i,at(3));}
  else if(ty==0 && op==0x1C && len>=4){const uint32_t i=ix(at(2)|(static_cast<uint64_t>(at(3)&0xFFFF)<<32));if(i<64)cb(2,i,at(1));}
  p=(p+4*len)&(sz-1); rem-=4*len;
 }
}
static void g15SLSubmit(G15E4Ctx *e,uint32_t from,uint32_t to,uint32_t cls) {
 if(!g15E7Alive(e))return;
 g15SLWalk(e,from,to,[&](uint32_t k,uint32_t i,uint32_t v){
  if(k==1) {
   const uint32_t last=g15SLLastW[i];
   if(last && v-last>1 && v-last<0x10000){const uint32_t gap=v-last-1;for(uint32_t j=1;j<=gap && j<=4;++j)g15SLAdd(3,i,cls,last+j,e->id,e->pid,gap);}
   if(!last || static_cast<int32_t>(v-last)>0)g15SLLastW[i]=v;
  }
  g15SLAdd(k,i,cls,v,e->id,e->pid,0);
 });
}
static void g15SLDrop(G15E4Ctx *e,bool stamp) {
 if(!stamp){g15SLAdd(5,0xFF,e->cls,0,e->id,e->pid,0);return;}   // troca de LRCA: a LRC velha pode estar solta, nao le
 if(!e->cpu)return;
 if(!g15E7Alive(e)){g15SLAdd(12,0xFF,e->cls,0,e->id,e->pid,stamp);return;}
 g15E7Flush(e->cpu+0x1000/4,0x40);
 const uint32_t h=e->cpu[0x1014/4], t=e->cpu[0x101C/4];
 if((h&0x1FFFFC)==(t&0x1FFFF8))return;
 g15SLWalk(e,h,t,[&](uint32_t k,uint32_t i,uint32_t v){if(k==1)g15SLAdd(stamp?4:5,i,e->cls,v,e->id,e->pid,0);});
}
static void g15SLSample() {
 auto accel=g15E7Accel; auto em=accel?*reinterpret_cast<uint8_t *const *>(accel+0x380):nullptr; if(!em)return;
 auto slots=*reinterpret_cast<volatile uint32_t *volatile **>(em+0x28); if(!slots)return;
 for(uint32_t i=0;i<8;++i){if(!slots[i])continue;const uint32_t v=*slots[i];if(v!=g15SLLastSlot[i]){g15SLAdd(11,i,0,v,0,0,g15SLLastSlot[i]);g15SLLastSlot[i]=v;}}
}
// v8h6: estado da maquina de eventos da Apple por indice (em+0xF0, 24 bytes cada; o enviado fica em +0xC) e o slot
// (G15Guc70Em: 8 x [slot, 6 u32]). Contextos mortos acumulando com os slots andando = a Apple parou de aposentar stamps?
static uint32_t g15SLEm[8*7] {};
static void g15SLEmDump() {
 auto accel=g15E7Accel; auto em=accel?*reinterpret_cast<uint8_t *const *>(accel+0x380):nullptr; if(!em)return;
 auto slots=*reinterpret_cast<volatile uint32_t *volatile **>(em+0x28);
 for(uint32_t i=0;i<8;++i) {
  g15SLEm[7*i]=slots && slots[i]?*slots[i]:0;
  for(uint32_t j=0;j<6;++j)g15SLEm[7*i+1+j]=*reinterpret_cast<volatile uint32_t *>(em+0xF0+24*i+4*j);
 }
 IORegistryEntry::getRegistryRoot()->setProperty("G15Guc70Em",g15SLEm,sizeof(g15SLEm));
}
static bool g15SLOut(const G15SL *src,uint32_t n,OSSerialize *serializer) {
 static G15SL out[4097];
 const uint32_t c=n<4096?n:4096;
 out[0]=G15SL{n,c,0,0,0,0,0,0};
 for(uint32_t j=0;j<c;++j)out[1+j]=src[(n-c+j)&4095];
 auto data=OSData::withBytes(out,sizeof(G15SL)*(1+c));if(!data)return false;
 const bool ok=data->serialize(serializer);data->release();return ok;
}
static void g15V8NoSerial() {
 // v8e: -wex-g15-guc70-noserial tira o bit 0x10 (serializeSubmission) das flags do IGScheduler4 (sched+0xc; IGScheduler4::
 // initWithAccelerator passa 0x11). O i915 nao usa MI_SEMAPHORE_WAIT entre contextos com o GuC (I915_ENGINE_HAS_SEMAPHORES
 // comentado no intel_guc_submission.c); aqui a espera do proprio indice prende o motor sem preempcao -> ENGINE_FAILURE.
 // G15Guc70V8[9] recebe 0x5E10 quando aplicado (antes: chute sem MODE_DONE, raro).
  static int ns=-1; if(ns<0)ns=checkKernelArgument("-wex-g15-guc70-noserial")?1:0;
  if(ns==1 && g15E7Accel) {
   auto sch=*reinterpret_cast<uint8_t *const *>(g15E7Accel+0x1250);
   if(sch){auto fl=reinterpret_cast<volatile uint32_t *>(sch+0xc); if(*fl&0x10){*fl&=~0x10U; g15V8C[9]=0x5E10;} ns=2;}
  }
 }
static bool g15SLSerialize(void *,void *,OSSerialize *serializer) {return g15SLOut(g15SL,__atomic_load_n(&g15SLN,__ATOMIC_RELAXED),serializer);}
static bool g15SLSerialize1(void *,void *,OSSerialize *serializer) {return g15SLOut(g15SLF[0],g15SLFN[0],serializer);}
static bool g15SLSerialize2(void *,void *,OSSerialize *serializer) {return g15SLOut(g15SLF[1],g15SLFN[1],serializer);}
// v8: anula o anel de h ate t menos stamps/interrupcoes/PIPE_CONTROL e a espera de serializacao (rebaixada, g15V8Ser).
static void g15V8Skip(G15E4Ctx *e,uint32_t h,uint32_t t) {
 uint32_t sz=0; auto ring=g15E7Ring(e,sz); if(!ring)return;
 uint32_t p=(h&0x1FFFFC)&(sz-1); const uint32_t end=(t&0x1FFFF8)&(sz-1);
 uint32_t rem=(end+sz-p)&(sz-1); if(!rem)return;
 auto fl=[&](uint32_t a,uint32_t n){for(uint32_t o=0;o<n+64;o+=64)g15Clf(reinterpret_cast<volatile uint8_t *>(ring)+(((a&~63U)+o)&(sz-1)));__asm__ volatile("mfence":::"memory");};
 fl(p,rem); const uint32_t p0=p, rem0=rem;
 ++g15V8C[0];
 while(rem) {
  const uint32_t d=ring[p/4], ty=d>>29; uint32_t len=0, op=0xFF; bool keep=false;
  if(ty==0){op=(d>>23)&0x3F;len=op<0x10?1:(d&0xFF)+2;}
  else if(ty==2 || ty==3)len=(d&0xFF)+2;
  else {++g15E7[18];break;}
  if(len*4>rem){++g15E7[18];break;}
  if(ty==0)keep=op==0x00 || op==0x02 || op==0x20 || op==0x24 || op==0x26 ||
   (op==0x1C && len>=4 && g15V8Ser(e,ring,p,sz));
  else if(ty==3)keep=(d&0xFFFF0000U)==0x7A000000U;   // PIPE_CONTROL (post-sync = stamp; os flushes nao fazem mal)
  if(!keep){for(uint32_t k=0;k<len;++k)ring[((p+4*k)&(sz-1))/4]=0; g15V8C[1]+=len;}
  p=(p+4*len)&(sz-1); rem-=4*len;
 }
 fl(p0,rem0);
}
// Desregistro (free/PreFree) com trabalho pendente: conclui os stamps do proprio contexto (o equivalente a sinalizar as
// fences do processo morto). Sob g15E4Lock, depois do DEREGISTER.
// 8b v8h (02/12): fila no host por indice, como o i915 com o GuC (a dependencia e resolvida antes do envio; o GuC so recebe
// contexto pronto). A serializacao da Apple (IGScheduler4, SingleChannelIndex=1 forcado no modo 4) poe no inicio de cada
// envio um MI_SEMAPHORE_WAIT no slot do proprio indice esperando o valor do antecessor; o GuC 70 escolhe a ordem e o
// seguinte pegava o motor parado nessa espera (ENGINE_FAILURE, v8d2). Aqui: se a espera do trecho novo ainda nao esta
// satisfeita, o trecho fica retido (o tail nao vai a LRC); trechos seguintes do mesmo contexto se acumulam atras. A bomba
// (a cada envio e a cada 1 ms enquanto houver retido) solta trecho a trecho quando o slot chega: a espera ja satisfeita
// nao prende o motor. Espera retida ha mais de 100 ms passa pelo g15V8Ser (valor de contexto morto -> rebaixa). Recuperacao,
// restart, troca de LRCA/solta e recarga soltam tudo antes (o caminho antigo enxerga o anel inteiro). -wex-g15-guc70-nohold.
struct G15V8H {uint64_t hc; uint32_t tail, n; uint64_t t0, tser; uint8_t waitIdx; uint32_t seg[512];};   // v8h3: 512 (60 enchia na Galeria)   // hc: a tabela G15E4Ctx desloca no erase
static G15V8H g15V8H[64]; static uint32_t g15V8HN;   // g15V8hSerNow: um contexto saiu (valores podem ter se perdido)
static volatile uint64_t g15V8hWaitMask {};
static volatile uint32_t g15V8hIrqPending {};
static mach_vm_address_t g15V8hSigStampOrg {};
static bool g15V8hOn() {static int v=-1;if(v<0)v=checkKernelArgument("-wex-g15-guc70-nohold")?0:1;return v;}
static bool g15V8hFastOn() {static int v=-1;if(v<0){v=checkKernelArgument("-xeguc-no-fastv8h")?0:1;g15V8hFastSt[7]=static_cast<uint32_t>(v);}return v!=0;}
static void g15V8hRefreshMask() {
 uint64_t m=0;
 for(uint32_t i=0;i<g15V8HN;++i)m|=XEGUCV8HFast::waitMaskBit(static_cast<int32_t>(g15V8H[i].waitIdx));
 __atomic_store_n(&g15V8hWaitMask,m,__ATOMIC_RELEASE);
}
static void g15V8hSigStampWrap(void *accel,const uint64_t *mask) {
 if(g15V8hSigStampOrg)
  reinterpret_cast<void (*)(void *,const uint64_t *)>(g15V8hSigStampOrg)(accel,mask);
 if(!g15V8hFastOn())return;
 const uint64_t wm=__atomic_load_n(&g15V8hWaitMask,__ATOMIC_ACQUIRE);
 if(wm && mask && (*mask & wm) && g15V8hCall) {
  __atomic_store_n(&g15V8hIrqPending,1U,__ATOMIC_RELEASE);
  __atomic_add_fetch(&g15V8hFastSt[2],1U,__ATOMIC_RELAXED);
  thread_call_enter(g15V8hCall);
 }
}
static G15V8H *g15V8hFind(const G15E4Ctx *e) {for(uint32_t i=0;i<g15V8HN;++i)if(g15V8H[i].hc==e->hc)return &g15V8H[i];return nullptr;}
static bool g15V8hHeld(const G15E4Ctx *e) {return g15V8HN && g15V8hFind(e);}
static uint32_t g15V8hEnd(const G15E4Ctx *e) {auto h=g15V8HN?g15V8hFind(e):nullptr;return h?h->tail:e->cpu[0x101C/4];}
static uint64_t g15V8hNow() {uint64_t n=0;absolutetime_to_nanoseconds(mach_absolute_time(),&n);return n;}
static XEGUCV8HFast::SegmentScan g15V8hScan(const G15E4Ctx *e,uint32_t from,uint32_t to,volatile uint32_t *&ring,uint32_t &sz,int32_t &idx) {
 ring=g15E7Ring(e,sz); const uint64_t base=g15SLBase(e); idx=g15E8Idx(e);
 if(!ring || !base || idx<0 || sz<0x1000 || (sz&(sz-1))){XEGUCV8HFast::SegmentScan bad{};bad.parseOk=false;return bad;}
 const uint32_t p=(from&0x1FFFFC)&(sz-1), end=(to&0x1FFFF8)&(sz-1);
 uint32_t rem=(end+sz-p)&(sz-1); if(rem>16384U)rem=16384U;
 for(uint32_t x=0;x<rem+64;x+=64)g15Clf(reinterpret_cast<volatile uint8_t *>(ring)+(((p&~63U)+x)&(sz-1)));
 __asm__ volatile("mfence":::"memory");
 return XEGUCV8HFast::scanSegment(ring,sz,from,to,base+static_cast<uint64_t>(idx)*64ULL);
}
static bool g15V8hReady(const G15E4Ctx *e,uint32_t d) {
 auto accel=g15E7Accel; auto em=accel?*reinterpret_cast<uint8_t *const *>(accel+0x380):nullptr; const int32_t idx=g15E8Idx(e);
 if(!em || idx<0)return true;
 auto slots=*reinterpret_cast<volatile uint32_t *volatile **>(em+0x28); volatile uint32_t *slot=slots?slots[idx]:nullptr;
 return !slot || static_cast<int32_t>(*slot-d)>=0;
}
static void g15V8hArm() {
 if(!g15V8hCall)return; uint64_t dl=0; clock_interval_to_deadline(1,kMillisecondScale,&dl); thread_call_enter_delayed(g15V8hCall,dl);
}
static void g15V8hDel(G15V8H *h) {*h=g15V8H[--g15V8HN]; g15V8HSt[5]=g15V8HN; g15V8hRefreshMask();}
// trecho novo [from,tail) de e: retem? (sob g15E4Lock)
static bool g15V8hTry(G15E4Ctx *e,uint32_t from,uint32_t tail) {
 if(auto h=g15V8HN?g15V8hFind(e):nullptr) {
  if(h->n<512){h->seg[h->n++]=from; h->tail=tail; ++g15V8HSt[1]; return true;}
  h->tail=tail; ++g15V8HSt[7]; return true;   // v8h3 cheio: junta ao ultimo trecho (nunca solta espera nao satisfeita)
 }
 volatile uint32_t *ring=nullptr; uint32_t sz=0; int32_t idx=-1;
 const auto scan=g15V8hScan(e,from,tail,ring,sz,idx);
 const bool fast=g15V8hFastOn();
 if(scan.hasWait && !g15V8hReady(e,scan.waitVal)) {
  if(XEGUCV8HFast::canSelfBypass(fast,e->st==3,e->ownIdx,e->ownSent,idx,scan.waitVal)) {
   ++g15V8hFastSt[0];
  } else {
   if(g15V8HN>=64){++g15V8HSt[7];XEGUCV8HFast::clearOwnSent(e->ownIdx,e->ownSent);return false;}
   auto &h=g15V8H[g15V8HN++]; h.hc=e->hc; h.tail=tail; h.n=1; h.seg[0]=from; h.t0=h.tser=g15V8hNow();
   h.waitIdx=(idx>=0 && idx<64)?static_cast<uint8_t>(idx):0xFFU;
   ++g15V8HSt[0]; g15V8HSt[5]=g15V8HN; if(g15V8HN>g15V8HSt[6])g15V8HSt[6]=g15V8HN;
   g15V8hRefreshMask();
   if(g15SLOn())g15SLAdd(20,static_cast<uint32_t>(idx),e->cls,scan.waitVal,e->id,e->pid,tail);
   if(!__atomic_load_n(&g15V8hIrqPending,__ATOMIC_ACQUIRE))g15V8hArm();
   return true;
  }
 }
 if(fast) {
  if(XEGUCV8HFast::updateOwnSent(e->ownIdx,e->ownSent,idx,scan))++g15V8hFastSt[4];
  else if(!scan.parseOk)++g15V8hFastSt[6];
 }
 return false;
}
static void g15V8hGo(G15E4Ctx *e,uint32_t t,uint64_t held) {
 auto lrc=e->cpu; lrc[0x101C/4]=t; g15Clf(lrc+0x101C/4); __asm__ volatile("mfence":::"memory");
 if(g15SLOn())g15SLAdd(21,0xFF,e->cls,t,e->id,e->pid,static_cast<uint32_t>(held/1000000ULL));
 g15Trace(3,e->id|(static_cast<uint32_t>(e->cls)<<20),t,0);   // v8h38
 if(!g15E7Dead && g15E7Alive(e)){g15FinWait(e); g15E4Run(e,t);}   // v8h37c: a soltura tambem espera o fechamento
}
static void g15V8hReleaseAll() {   // sob g15E4Lock
 if(!g15V8HN)return;
 const uint64_t now=g15V8hNow();
 while(g15V8HN){auto &h=g15V8H[g15V8HN-1]; ++g15V8HSt[3]; if(auto e=g15E4Find(h.hc)){XEGUCV8HFast::clearOwnSent(e->ownIdx,e->ownSent);g15V8hGo(e,h.tail,now-h.t0);} g15V8hDel(&h);}
}
static void g15V8hDropOne(G15E4Ctx *e,bool lrcOk) {   // sob g15E4Lock: o contexto vai sair (solto/troca de LRCA)
 XEGUCV8HFast::clearOwnSent(e->ownIdx,e->ownSent);
 auto h=g15V8HN?g15V8hFind(e):nullptr; if(!h)return;
 if(lrcOk && e->cpu){e->cpu[0x101C/4]=h->tail; g15Clf(e->cpu+0x101C/4); __asm__ volatile("mfence":::"memory");}
 g15V8hDel(h);
}
static void g15V8hPump() {   // sob g15E4Lock
 if(!g15V8HN || g15E7Busy)return;
 const uint64_t now=g15V8hNow();
 const bool fast=g15V8hFastOn();
 for(uint32_t i=0;i<g15V8HN;) {
  auto &h=g15V8H[i]; G15E4Ctx *e=g15E4Find(h.hc);
  if(!e){g15V8hDel(&h);continue;}
  if(!e->cpu || !g15E7Alive(e) || g15E7Dead){XEGUCV8HFast::clearOwnSent(e->ownIdx,e->ownSent);g15V8hGo(e,h.tail,now-h.t0);g15V8hDel(&h);continue;}
  int16_t simIdx=e->ownIdx; uint32_t simSent=e->ownSent; bool simReady=(e->st==3);
  uint32_t k=0;
  while(k<h.n) {
   const uint32_t to=k+1<h.n?h.seg[k+1]:h.tail;
   volatile uint32_t *ring=nullptr; uint32_t sz=0; int32_t idx=-1;
   auto scan=g15V8hScan(e,h.seg[k],to,ring,sz,idx);
   if(scan.hasWait && !g15V8hReady(e,scan.waitVal)) {
    if(XEGUCV8HFast::canSelfBypass(fast,simReady,simIdx,simSent,idx,scan.waitVal)) {
     ++g15V8hFastSt[1];
    } else if(k==0 && (g15V8hSerNow || (now-h.t0>100000000ULL && now-h.tser>100000000ULL))) {   // espera velha: o valor ainda vem de alguem vivo?
     h.tser=now; const uint32_t r0=g15V8C[3]; g15V8Ser(e,ring,scan.waitOffset,sz); if(g15V8C[3]!=r0)++g15V8HSt[4];
     scan=g15V8hScan(e,h.seg[k],to,ring,sz,idx);
     if(scan.hasWait && !g15V8hReady(e,scan.waitVal) && !XEGUCV8HFast::canSelfBypass(fast,simReady,simIdx,simSent,idx,scan.waitVal))break;
    } else break;
   }
   if(fast) {
    if(XEGUCV8HFast::updateOwnSent(simIdx,simSent,idx,scan))++g15V8hFastSt[4];
    else if(!scan.parseOk)++g15V8hFastSt[6];
   }
   simReady=true;
   ++k;
  }
  if(!k){++i;continue;}
  if(fast){e->ownIdx=simIdx; e->ownSent=simSent;}
  ++g15V8HSt[2];
  if(k>=h.n){g15V8hGo(e,h.tail,now-h.t0);g15V8hDel(&h);continue;}
  g15V8hGo(e,h.seg[k],now-h.t0);
  for(uint32_t j=k;j<h.n;++j)h.seg[j-k]=h.seg[j];
  h.n-=k; h.t0=h.tser=now; ++i;
 }
 g15V8hSerNow=false;
 g15V8hRefreshMask();
}
static void g15V8hFire(thread_call_param_t,thread_call_param_t) {
 if(!g15E4Lock)return;
 const uint32_t wasIrq=__atomic_exchange_n(&g15V8hIrqPending,0U,__ATOMIC_ACQ_REL);
 if(!wasIrq)__atomic_add_fetch(&g15V8hFastSt[3],1U,__ATOMIC_RELAXED);
 IOLockLock(g15E4Lock); g15V8hPump(); const uint32_t n=g15V8HN; IOLockUnlock(g15E4Lock);
 if(n && !__atomic_load_n(&g15V8hIrqPending,__ATOMIC_ACQUIRE))g15V8hArm();
}
static void g15E8DropStamp(G15E4Ctx *e) {
 if(g15E8Off() || !e->cpu || !g15E7Alive(e) || !g15E8Pending(e))return;
 ++g15E8[5];
 if(g15E8NoDrop()){++g15E8[44];return;}   // 8b: -wex-g15-guc70-nodropstamp
 if(g15E8Complete(e))g15E7Kick(0,0);
}
static bool g15E8IsBanned(const G15E4Ctx *e) {
 if(!g15E8BanN)return false;
 auto t=g15E8TaskOf(e); if(!t)return false;
 const uint64_t now=g15E8Now();
 for(auto &b:g15E8Ban)if(b.task==t && b.t && now-b.t<120000000000ULL)return true;
 return false;
}
// Sob g15E4Lock: tira do GuC, descarta o trabalho (head = tail) e conclui o stamp do canal.
static void g15E8Discard(G15E4Ctx *e) {
 if(g15V8() && e->cpu && g15E7Alive(e)) {
  if(e->st==3 && !g15E7Dead) {
   g15E4Want(0x1002,e->id,0); const uint32_t q[3] {0x1001,e->id,0}; g15E4Send(q,3); g15E4Wait(0x1002,e->id); g15E4Want(0,0);
   e->st=1;
  }
  g15E7Flush(e->cpu+0x1000/4,0x40);
  g15V8Skip(e,e->cpu[0x1014/4],e->cpu[0x101C/4]); ++g15V8C[6];
  if(e->st==1 && !g15E7Dead && g15E8Pending(e))g15E7Enable(e);   // st 5 (fora do GuC): quem chamou registra
  return;
 }
 if(e->st==3 && !g15E7Dead) {
  g15E4Want(0x1002,e->id,0); const uint32_t q[3] {0x1001,e->id,0}; g15E4Send(q,3); g15E4Wait(0x1002,e->id); g15E4Want(0,0);
  e->st=1;
 }
 if(!e->cpu)return;
 if(g15E7Alive(e) && g15E8Pending(e))g15E8Complete(e);   // v2: antes do head = tail (le os stamps do anel pendente)
 g15E7Flush(e->cpu+0x1000/4,0x40);
 g15E7Fix(e,e->cpu[0x101C/4],false);
}
static void g15E8BanSubmit(G15E4Ctx *e,uint32_t) {++g15E8[3];g15E8Discard(e);g15E7Kick(0,0);}
// Culpa por tarefa: uma por recuperacao completa (now = inicio dela), janela de 60 s.
static void g15E8StrikeAdd(const G15E4Ctx *e,uint64_t now) {
 auto t=g15E8TaskOf(e); if(!t)return;
 G15E8Task *f=nullptr, *old=&g15E8Strike[0];
 for(auto &s:g15E8Strike){if(s.task==t){f=&s;break;}if(s.t<old->t)old=&s;}
 if(!f){f=old;*f=G15E8Task{t,0,0,0};}
 if(f->t==now && f->n)return;
 if(f->t && now-f->t>60000000000ULL)f->n=0;
 ++f->n; f->t=now; if(e->pid)f->pid=e->pid;
 if(f->n>g15E8[16])g15E8[16]=f->n;
}
static G15E8Task *g15E8Pick(uint64_t now,uint32_t need) {
 G15E8Task *b=nullptr;
 for(auto &s:g15E8Strike)if(s.task && s.n>=need && now-s.t<60000000000ULL && (!b || s.n>b->n))b=&s;
 return b;
}
// Sob g15E4Lock: bane a tarefa por 2 min (todos os contextos dela descartados). WindowServer nunca.
static bool g15E8BanTask(G15E8Task &s,uint64_t now) {
 if(s.task==g15E8WsTask || (s.pid && s.pid==g15E4St[15])){++g15E8[7];s.n=0;return false;}
 g15E8Ban[g15E8BanN%8]=G15E8Task{s.task,s.pid,s.n,now}; ++g15E8BanN; ++g15E8[0]; g15E8[1]=s.pid; g15E8[22]=s.n;
 uint32_t n=0;
 for(uint32_t i=0;i<g15E4TabN;++i){auto &e=g15E4Tab[i];if(!e.st || g15E8TaskOf(&e)!=s.task)continue;g15E8Discard(&e);++n;}
 g15E8[2]=n; s.n=0; s.t=0;
 bzero(g15E8BanName,sizeof(g15E8BanName));
 if(s.pid && g15E4ProcName)reinterpret_cast<void (*)(int,char *,int)>(g15E4ProcName)(static_cast<int>(s.pid),g15E8BanName,sizeof(g15E8BanName)-1);
 return true;
}
static bool g15E7ResetEngine(void *,void *hcv) {
 ++g15E7[42];
 if(!hcv || !g15E4Lock || g15E7Dead)return true;
 {   // 7b v2: o mesmo hc de novo em < 3 s = o stamp novo nao chegou -> descarta o trabalho e conclui o stamp
  static uint64_t lastHc=0, lastT=0; uint64_t now=0; absolutetime_to_nanoseconds(mach_absolute_time(),&now);
  const bool again=reinterpret_cast<uint64_t>(hcv)==lastHc && now-lastT<3000000000ULL;
  lastHc=reinterpret_cast<uint64_t>(hcv); lastT=now;
  if(again) {
   IOLockLock(g15E4Lock); g15V8hReleaseAll();
   auto e=g15E4Find(reinterpret_cast<uint64_t>(hcv)); if(e && g15E7Alive(e))g15E7Force(e);
   IOLockUnlock(g15E4Lock);
   if(g15E8Off())g15E7ForceStamp(static_cast<const uint8_t *>(hcv));   // o restart segura o hc vivo
   else g15E8Signal();   // v3: so os stamps do proprio contexto (g15E8Complete no g15E7Force)
   return true;
  }
 }
 IOLockLock(g15E4Lock); g15V8hReleaseAll();   // v8h
 if(auto e=g15E4Find(reinterpret_cast<uint64_t>(hcv)); e && e->cpu && g15E7Alive(e) && !g15E7Dead) {
  if(e->st==3) {
   g15E4Want(0x1002,e->id,0); const uint32_t q[3] {0x1001,e->id,0}; g15E4Send(q,3); g15E4Wait(0x1002,e->id); g15E4Want(0,0);
   e->st=1;
  }
  if(!g15E7Dead) {
   g15E7Flush(e->cpu+0x1000/4,0x40);
   const uint32_t h=e->cpu[0x1014/4];
   // etapa 8 v3: os MI_SEMAPHORE_WAIT pendentes deste contexto tem o endereco coletado e os outros contextos que esperam
   // o mesmo endereco tambem sao soltos (R1 01/12 10:02: contextos diferentes parando em sequencia no mesmo semaforo);
   // culpa da tarefa pelo caminho de canal, banimento com 5 em 60 s (WindowServer nunca)
   if(!g15E8Off()) {
    uint64_t adr[8] {}; uint32_t na=0;
    g15E7Nop(e,h,e->cpu[0x101C/4],true,adr,&na,true);
    if(na) {
     const uint32_t before=g15E8[25];
     for(uint32_t i=0;i<g15E4TabN;++i) {
      auto &o=g15E4Tab[i]; if(&o==e || !o.st || !o.cpu || !g15E7Alive(&o) || !g15E8Pending(&o))continue;
      g15E7Nop(&o,o.cpu[0x1014/4],o.cpu[0x101C/4],true,adr,&na,false);
     }
     g15E8[34]+=g15E8[25]-before;
    }
    const uint64_t now=g15E8Now(); g15E8StrikeAdd(e,now); ++g15E8[31];
    if(G15E8Task *c=g15E8Pick(now,5); c && c->task==g15E8TaskOf(e) && g15E8BanTask(*c,now)) {
     ++g15E8[35]; IOLockUnlock(g15E4Lock); g15E8Signal(); return true;
    }
    g15E7Flush(e->cpu+0x1000/4,0x40);
   }
   g15E7Fix(e,h,true); ++g15E7[43];
   if(e->st==1 && (h&0x1FFFFC)!=(e->cpu[0x101C/4]&0x1FFFF8))g15E7Enable(e);
  }
 }
 IOLockUnlock(g15E4Lock);
 return true;
}
// Recarga do GuC 70 depois do GDRST do GuC: a sequencia do IGHardwareGuC::loadGuCBinary (16.0.0, 0x20196-0x20325) com o
// firmware do buffer proprio. WOPCM (0xC340/0xC050) so se destravou (os valores do boot ficam em g15E7[27..28]).
static uint32_t g15E7Load() {
 auto m=g15HangMmio; auto accel=g15E7Accel;
 if(!m || !accel || !g15E7FwVa)return 0xDEAD0001U;
 auto r=[&](uint32_t a){return *reinterpret_cast<volatile uint32_t *>(m+a);};
 auto w=[&](uint32_t a,uint32_t v){*reinterpret_cast<volatile uint32_t *>(m+a)=v;};
 w(0x1984,1); w(0x13816C,1); w(0x9424,0x10);
 const uint64_t q=*reinterpret_cast<const uint64_t *>(accel+0xfc2);
 if(q&(1ULL<<31))w(0x9024,0xCB);
 if(q&(1ULL<<32)){w(0xA000,0x30FFF);w(0xA178,0x1F4);}
 w(0xC064,(static_cast<uint32_t>(q>>18)&0x8000U)^0x208617U);
 w(0xA178,0x1FF);
 for(uint32_t i=0;i<6;++i)w(0xC184+4*i,g15Guc70Rec[10+i]);
 const uint32_t *rsa=reinterpret_cast<const uint32_t *>(g15E7FwVa+g15Guc70Dma);
 for(uint32_t i=0;i<64;++i)w(0xC200+4*i,rsa[i]);
 w(0xC310,g15Guc70Dma); w(0xC300,static_cast<uint32_t>(g15E7FwG));
 w(0xC304,(static_cast<uint32_t>(g15E7FwG>>32)&0xFFFF)|0x80000); w(0xC308,0x2000); w(0xC30C,0x70000);
 w(0xC068,(r(0xC068)&~0x400U)|((r(0xB00)>>20)&0x400U));
 if(!(r(0xC340)&1) && g15E7[27])w(0xC340,g15E7[27]);
 if(!(r(0xC050)&1) && g15E7[28])w(0xC050,g15E7[28]);
 __asm__ volatile("sfence":::"memory");
 w(0xCEE8,1); for(int i=0;i<1000 && (r(0xCEE8)&1);++i)IODelay(10);
 w(0xC314,0xFFFF0011U);
 uint32_t st=0;
 for(int i=0;i<2000;++i) {
  st=r(0xC000); const uint32_t u=(st>>8)&0xFF;
  if(u==0xF0 || (st&0xFE)==0xA0 || u==0x60)break;
  IOSleep(1);
 }
 return st;
}
// Recuperacao completa (i915 intel_gt_reset no modo GuC, reduzida a motores + GuC): forcewake num bit proprio (6),
// estado dos motores (head, tail, CCID), copia dos registradores que o reset de motor zera (regset do ADS + a lista de
// reset da Apple, populateResetRegisterList), STOP_RING e preparo do reset (CAT error: desvia o READY_TO_RESET, HAS#396813),
// GDRST motores+GuC (nao o FULL: o FULL apagaria WAs globais, MOCS, PAT e interrupcoes), devolve os registradores,
// recarrega o GuC, sobe o CTB e reenvia os contextos com trabalho. Culpado = contexto do CAT error, contexto no CCID de
// um motor pedido (falha/vigia) ou com anel pendente (timeout); sem nenhum, os contextos com trabalho pendente na LRC
// (da classe dos motores pedidos). Culpado: imagem limpa + anel anulado; inocente no motor: retoma do head vivo.
// 8b v7: le o MI_SEMAPHORE_WAIT preso no motor i (0 RCS, 1 BCS) e procura quem escreve o endereco (ver g15SemW).
static G15E4Ctx *g15SemWCtx(uint32_t rs) {   // contexto cujo CTX_RING_START (+0x1024 da imagem) = RING_START do motor
 if(!rs)return nullptr;
 for(uint32_t k=0;k<g15E4TabN;++k){auto &e=g15E4Tab[k]; if(!e.st || !e.cpu)continue; g15E7Flush(e.cpu+0x1024/4,4);
  if((e.cpu[0x1024/4]&~0xFFFU)==rs)return &e;}
 return nullptr;
}
template<typename R> static void g15SemWSnap(int i,uint32_t b,uint32_t head,const uint32_t *rsAll,R r) {
 const uint32_t rs=rsAll[i];
 G15SemW q {}; q.seq=++g15SemWN; q.eng=static_cast<uint32_t>(i); q.ipehr=r(b+0x68); q.acthd=r(b+0x74); q.ctl=r(b+0x3C);
 q.mode=r(b+0x9C); q.head=head; q.sig=0xFFFFFFFF;
 G15E4Ctx *e=g15SemWCtx(rs);
 uint32_t sz=0; volatile uint32_t *ring=(e && g15E7Alive(e))?g15E7Ring(e,sz):nullptr;
 if(e){q.ctx=e->id; q.pid=e->pid;}
 uint64_t adr=0;
 if(ring) {
  g15E7Flush(ring,sz);
  for(uint32_t back=0;back<=32;back+=4) {   // o comando no head, ou o que cobre o head (ate 8 dw antes)
   const uint32_t p=(head+sz-back)&(sz-1), d=ring[p/4];
   if((d>>29)!=0 || ((d>>23)&0x3F)!=0x1C)continue;
   const uint32_t len=(d&0xFF)+2; if(len<4 || len*4<back)continue;   // v7c: head logo depois do comando (o parser ja o consumiu) conta
   q.hdr=d; q.data=ring[((p+4)&(sz-1))/4]; q.alo=ring[((p+8)&(sz-1))/4]; q.ahi=ring[((p+12)&(sz-1))/4]&0xFFFF;
   adr=(q.alo|(static_cast<uint64_t>(q.ahi)<<32))&~3ULL; break;
  }
 }
 q.widx=0xFF; q.own=0xFF;
 if(e && g15E7Alive(e)) {   // v7b: qual indice de stamp a espera le e o valor dele agora
  auto hc=reinterpret_cast<const uint8_t *>(e->hc);
  auto rb=*reinterpret_cast<const uint8_t *const *>(hc+0xb0); auto ch=*reinterpret_cast<const uint8_t *const *>(hc+0xb8);
  auto accel=*reinterpret_cast<const uint8_t *const *>(hc+0x50);
  auto em=accel?*reinterpret_cast<const uint8_t *const *>(accel+0x380):nullptr;
  if(ch)q.own=*reinterpret_cast<const uint32_t *>(ch+0x20);
  const uint64_t base=rb?(*reinterpret_cast<const uint64_t *>(rb+0x28)&0xFFFFFFFFFFFCULL):0;
  if(adr && base && adr>=base && adr<base+64*128 && !((adr-base)&63))q.widx=static_cast<uint32_t>((adr-base)>>6);
  if(em && q.widx<64) {
   auto slots=*reinterpret_cast<volatile uint32_t *volatile **>(const_cast<uint8_t *>(em)+0x28);
   if(slots && slots[q.widx])q.slot=*slots[q.widx];
   q.env=*reinterpret_cast<const volatile uint32_t *>(em+0xFC+static_cast<size_t>(q.widx)*24);
  }
 }
 if(adr) for(uint32_t k=0;k<g15E4TabN && q.sig==0xFFFFFFFF;++k) {   // quem escreve adr no trabalho pendente
  auto &o=g15E4Tab[k]; if(&o==e || !o.st || !o.cpu || !g15E7Alive(&o))continue;
  uint32_t osz=0; auto orr=g15E7Ring(&o,osz); if(!orr)continue;
  g15E7Flush(o.cpu+0x1000/4,0x40);
  uint32_t pp=(o.cpu[0x1014/4]&0x1FFFFC)&(osz-1); const uint32_t end=(o.cpu[0x101C/4]&0x1FFFF8)&(osz-1);
  uint32_t rem=(end+osz-pp)&(osz-1); if(!rem)continue;
  g15E7Flush(orr,osz);
  auto at=[&](uint32_t j){return orr[((pp+4*j)&(osz-1))/4];};
  while(rem) {
   const uint32_t d=orr[pp/4], ty=d>>29; uint32_t len=0, op=0xFF, kind=0; uint64_t a=0; uint32_t v=0;
   if(ty==0){op=(d>>23)&0x3F; len=op<0x10?1:(d&0xFF)+2;}
   else if(ty==2 || ty==3)len=(d&0xFF)+2;
   else break;
   if(len*4>rem)break;
   if(ty==0 && op==0x20 && len>=4){a=at(1)|(static_cast<uint64_t>(at(2)&0xFFFF)<<32); v=at(3); kind=1;}
   else if(ty==0 && op==0x26 && len>=4 && (d&0xC000)){a=at(1)|(static_cast<uint64_t>(at(2)&0xFFFF)<<32); v=at(3); kind=2;}
   else if((d>>16)==0x7A00 && len>=5 && (at(1)&0xC000)){a=at(2)|(static_cast<uint64_t>(at(3)&0xFFFF)<<32); v=at(4); kind=3;}
   if(kind && (a&~7ULL)==(adr&~7ULL)) {
    uint32_t onEng=0; for(int j=0;j<2;++j)if(rsAll[j] && (o.cpu[0x1024/4]&~0xFFFU)==rsAll[j])onEng|=1U<<j;
    q.sig=o.id|(static_cast<uint32_t>(o.cls)<<16)|(static_cast<uint32_t>(o.st&0xF)<<20)|(kind<<24)|(onEng<<28);
    q.sigpid=o.pid; q.sigval=v; break;
   }
   pp=(pp+4*len)&(osz-1); rem-=4*len;
  }
 }
 g15SemW[(q.seq-1)%8]=q; g15SemWLast[i]=q;
}
// v8h9 (02/12): fotografia dos motores no inicio da recuperacao completa, antes do STOP_RING e do GDRST. O G2H do
// ENGINE_FAILURE chega depois da recarga quando o GuC para de responder antes (Galeria 19:23: gatilho 5, depois o 0x1009),
// e o que o handler lia (G15Guc70E8 9..14: ACTHD 0, MI_MODE 0) ja era o motor resetado. G15Guc70HangRegs = 2 x 64 u32
// (1a e ultima recuperacao): 0 numero, 1 ms, 2 gatilho, 3 c000; 4..24 RCS e 25..45 BCS = HEAD TAIL START CTL ACTHD
// ACTHD_UDW IPEIR IPEHR INSTDONE INSTPS BBSTATE BBADDR BBADDR_UDW CCID EXECLIST_STATUS lo hi MI_MODE RESET_CTL EIR ESR
// CTX_TIMESTAMP; 46 SC_INSTDONE 47/48 SC_INSTDONE_EXTRA/2 49 SAMPLER_INSTDONE 50 ROW_INSTDONE 51 0xCEC4 52 0xCEB8
// 53 0xCEBC 54 RC_STATE 55 ack forcewake GT; 56/57 RCS id|cls<<16|st<<24, pid; 58/59 BCS; 60 ENGINE_FAILURE vistos
// 61 G2H vistos 62 ultimo classe<<8|inst. Decodificar com tools/macos-guc70-hangregs.py.
static uint32_t g15HrX[2][32] {};   // v8h30
static uint32_t g15HrHw[2][64] {}, g15HrHwH[2][8] {}, g15HrLive[4+3072] {};   // v8h36
static uint32_t g15Hr[2][64] {}; static uint32_t g15HrN {}; static uint32_t g15HrB[2][2][64] {}, g15HrBh[2][2][4] {};   // v8h12
// v8h12 (02/12): o motor trava dentro de um batch GGTT (BBSTATE 0, BBADDR 0x40xxxxxx nas 4 fotos), perto do
// BB_PER_CTX_PTR da imagem (0x402b1005). Copia 64 dw pela GGTT: PTE em BAR0+8 MB + (endereco >> 9), pagina fisica mapeada
// so para leitura. G15Guc70HangBb = 2 recuperacoes x 2 trechos (0 em volta do BBADDR do RCS, 1 o batch por contexto) x
// 64 u32; G15Guc70HangBbH = 2 x 2 x [endereco GGTT, PTE lo, PTE hi, estado (0 ok | deslocamento << 16; 1 PTE invalida,
// 2/3 sem mapa)].
static void g15GgttCopy(uint32_t ga,uint32_t *out,uint32_t *h) {
 bzero(out,64*4); h[0]=ga; h[1]=h[2]=0; h[3]=4;
 auto m=g15HangMmio; if(!m || !ga)return;
 const uint64_t pte=*reinterpret_cast<volatile uint64_t *>(m+0x800000+(static_cast<uint64_t>(ga&~0xFFFU)>>9));
 h[1]=static_cast<uint32_t>(pte); h[2]=static_cast<uint32_t>(pte>>32);
 if(!(pte&1)){h[3]=1;return;}
 auto md=IOMemoryDescriptor::withPhysicalAddress(static_cast<IOPhysicalAddress>(pte&0x7FFFFFF000ULL),4096,kIODirectionIn);
 if(!md){h[3]=2;return;}
 auto mp=md->createMappingInTask(kernel_task,0,kIOMapAnywhere|kIOMapReadOnly);
 if(!mp){md->release();h[3]=3;return;}
 auto va=reinterpret_cast<const volatile uint32_t *>(mp->getVirtualAddress());
 uint32_t off=ga&0xFFC; off=off>=0x80?off-0x80:0; if(off>4096-64*4)off=4096-64*4;
 for(int i=0;i<64;++i)out[i]=va[off/4+i];
 h[3]=off<<16;
 mp->release(); md->release();
}
// v8h25 (03/12): o 1o envio de processo novo chama um batch PPGTT (BB_START 18800101, bit 8) que o g15GgttCopy le errado
// (zeros). Copia fisica de ate 'len' bytes de uma pagina (pa alinhado dentro da pagina) e caminhada de 4 niveis do PPGTT
// a partir do PML4 da imagem (PDP0 0x2270/0x2274). G15Guc70HangPp = 2 x [0 va lo, 1 va hi, 2 pml4 lo, 3 pml4 hi,
// 4 estado (0 ok, 1..4 entrada ausente no nivel, 5 sem mapa, 8 sem PML4, 9 sem va), 5 PTE lo, 6 PTE hi, 7 bytes, 8.. dados 512 u32].
static bool g15PhysRead(uint64_t pa,void *out,uint32_t len) {
 if(!len || ((pa&0xFFF)+len)>4096)return false;
 auto md=IOMemoryDescriptor::withPhysicalAddress(static_cast<IOPhysicalAddress>(pa&~0xFFFULL),4096,kIODirectionIn);
 if(!md)return false;
 auto mp=md->createMappingInTask(kernel_task,0,kIOMapAnywhere|kIOMapReadOnly);
 if(!mp){md->release();return false;}
 auto va=reinterpret_cast<const volatile uint8_t *>(mp->getVirtualAddress())+(pa&0xFFF);
 auto o=static_cast<uint8_t *>(out); for(uint32_t i=0;i<len;++i)o[i]=va[i];
 mp->release(); md->release(); return true;
}
static uint32_t g15HrP[2][8+512] {};
static uint32_t g15PpWalk(uint64_t pml4,uint64_t va,uint64_t &pte) {
 const uint64_t am=0x00007FFFFFFFF000ULL; uint64_t t=pml4&am; pte=0;
 for(int lv=0;lv<4;++lv) {
  const unsigned idx=static_cast<unsigned>((va>>(39-9*lv))&511); uint64_t e=0;
  if(!g15PhysRead(t+idx*8,&e,8))return 5;
  pte=e; if(!(e&1))return 1+lv;
  if(lv==3)return 0;
  if((lv==1 || lv==2) && (e&0x80)){   // pagina grande (1 GB no PDP, 2 MB no PD): o "pte" aponta direto
   const uint64_t sz=lv==1?(1ULL<<30):(1ULL<<21); pte=(e&am&~(sz-1))|(va&(sz-1)&~0xFFFULL)|1; return 0;
  }
  t=e&am;
 }
 return 0;
}
static void g15PpCopy(uint64_t pml4,uint64_t va,uint32_t *h) {
 bzero(h,(8+512)*4); h[0]=static_cast<uint32_t>(va); h[1]=static_cast<uint32_t>(va>>32);
 h[2]=static_cast<uint32_t>(pml4); h[3]=static_cast<uint32_t>(pml4>>32);
 if(!(pml4&~0xFFFULL)){h[4]=8;return;} if(!va){h[4]=9;return;}
 uint32_t got=0; uint64_t v=va&~3ULL;
 while(got<512*4) {
  uint64_t pte=0; const uint32_t st=g15PpWalk(pml4,v,pte);
  if(!got){h[5]=static_cast<uint32_t>(pte);h[6]=static_cast<uint32_t>(pte>>32);}
  if(st){if(!got)h[4]=st;break;}
  uint32_t n=4096-static_cast<uint32_t>(v&0xFFF); if(n>512*4-got)n=512*4-got;
  if(!g15PhysRead((pte&0x00007FFFFFFFF000ULL)|(v&0xFFF),reinterpret_cast<uint8_t *>(h+8)+got,n)){if(!got)h[4]=5;break;}
  got+=n; v+=n;
 }
 h[7]=got;
} static uint32_t g15HrC[2][4][128] {};   // v8h10
static uint32_t g15HrR[2][4][64] {};
static uint32_t g15HrT[2][9] {};   // v8h18: 0 senha t0, 1 senha t1, 2 estado, 3 EXECLIST t1, 4 ACTHD t1, 5 HEAD t1, 6 EXECLIST t0, 7 ACTHD t0, 8 HEAD t0   // v8h16: anel inteiro (no motor: 0x100 antes do head; pendente: a partir do head)
template<class R> static void g15HrSnap(R r,const uint32_t *ccid) {
 uint32_t *s=g15Hr[g15HrN?1:0]; bzero(s,64*4); ++g15HrN;
 uint64_t now=0; absolutetime_to_nanoseconds(mach_absolute_time(),&now);
 s[0]=g15HrN; s[1]=static_cast<uint32_t>(now/1000000ULL); s[2]=g15E7Trig; s[3]=r(0xC000);
 static const uint32_t ro[21] {0x34,0x30,0x38,0x3C,0x74,0x5C,0x64,0x68,0x6C,0x70,0x110,0x140,0x168,0x180,0x234,0x238,
  0x9C,0xD0,0xB0,0xB8,0x3A8};
 static const uint32_t eb[2] {0x2000,0x22000};
 for(int i=0;i<2;++i)for(int j=0;j<21;++j)s[4+i*21+j]=r(eb[i]+ro[j]);
 static const uint32_t go[10] {0x7100,0x7104,0x7108,0xE160,0xE164,0xCEC4,0xCEB8,0xCEBC,0xA094,0x130044};
 for(int j=0;j<10;++j)s[46+j]=r(go[j]);
 for(int i=0;i<2;++i)if(ccid[i])for(uint32_t k=0;k<g15E4TabN;++k) {
  auto &o=g15E4Tab[k]; if(!o.st || !o.cpu || (o.cpu[0x1024/4]&~0xFFFU)!=ccid[i])continue;
  s[56+2*i]=o.id|(static_cast<uint32_t>(o.cls)<<16)|(static_cast<uint32_t>(o.st)<<24); s[57+2*i]=o.pid; break;
 }
 s[60]=g15E4Ev[4]; s[61]=g15E4Ev[0]; s[62]=g15E7[8];
 if(g15HrN==1)g15TraceFreeze();   // v8h38
 if(g15HrN==1)g15LcHangSnap(s[56]&0xFFFF);   // v8h32: imagem original do contexto travado (1a trava)
 { // v8h30: extras da pesquisa (STATE_ACK_DEBUG, CS_DEBUG_MODE2, CSB ptr/buf, SQ, MSG_IDLE_CS, GAM_DONE, MI_MODE, RING_MODE)
  uint32_t *x=g15HrX[g15HrN>1?1:0]; bzero(x,32*4);
  static const uint32_t xo[12] {0x20BC,0x20D8,0x23A0,0x2510,0x2514,0x8000,0xCF68,0x209C,0x229C,0x20EC,0x2234,0x2238};
  for(int j=0;j<12;++j)x[j]=r(xo[j]);
  for(int j=0;j<12;++j)x[12+j]=r(0x2370+4*j);
  x[24]=g15V8h30[0]; x[25]=g15V8h30[1]; x[26]=g15ArbN[0]; x[27]=g15ArbN[1]; x[28]=g15ArbN[2]; x[29]=g15ArbN[3];
 }
 {   // v8h36: HWSP do RCS (HWS_PGA 0x2080): CSB completo no Gen11+ (dw 0x10..0x27 = 12 entradas, 0x2f = ponteiro de escrita)
  const int bi=g15HrN>1?1:0; g15HrHwH[bi][4]=r(0x2080); g15HrHwH[bi][5]=r(0x23A0);
  g15GgttCopy(g15HrHwH[bi][4]&~0xFFFU,g15HrHw[bi],g15HrHwH[bi]);
 }
 if(g15HrN==1) {   // v8h36: imagem VIVA (depois do save do HW) do contexto no motor, LRC+0x1000, 3072 dw
  bzero(g15HrLive,sizeof(g15HrLive));
  for(uint32_t k=0;k<g15E4TabN;++k) {
   auto &o=g15E4Tab[k]; if(!o.st || !o.cpu || o.id!=(s[56]&0xFFFF) || o.cls!=0)continue;
   g15E7Flush(o.cpu+0x1000/4,g15LcW*4);
   g15HrLive[0]=o.id; g15HrLive[1]=o.pid; g15HrLive[2]=o.lrc; g15HrLive[3]=g15LcW;
   for(uint32_t i=0;i<g15LcW;++i)g15HrLive[4+i]=o.cpu[0x1000/4+i];
   break;
  }
 }
 // v8h10: imagem (LRC) do contexto no RCS e dos contextos RCS ligados com trabalho pendente (quem deveria entrar). Por
 // contexto, 128 u32: 0 id|cls<<16|st<<24|no-motor<<31, 1 pid, 2 lrc, 3 d0, 4 ts, 5 head e 6 tail da imagem, 7 tamanho do
 // anel; 8..23 PPHWSP dw 0..15; 24..103 estado de registradores dw 0..79 (LRI do CONTEXT_CONTROL, anel, BB, PDPs);
 // 104..119 anel a partir do head. Leitura depois do clflush (= o que esta na memoria). G15Guc70HangCtx = 2 x 4 x 128.
 uint32_t (*c)[128]=g15HrC[g15HrN>1?1:0]; bzero(c,4*128*4); uint32_t nc=0;
 uint32_t (*rr)[64]=g15HrR[g15HrN>1?1:0]; bzero(rr,4*64*4);
 auto put=[&](const G15E4Ctx &o,bool onEng) {
  if(nc>=4)return; uint32_t *d=c[nc++];
  d[0]=o.id|(static_cast<uint32_t>(o.cls)<<16)|(static_cast<uint32_t>(o.st&0x7F)<<24)|(onEng?0x80000000U:0);
  d[1]=o.pid; d[2]=o.lrc; d[3]=o.d0; d[4]=o.ts;
  g15E7Flush(o.cpu,0x40); g15E7Flush(o.cpu+0x1000/4,80*4);
  for(int j=0;j<16;++j)d[8+j]=o.cpu[j];
  for(int j=0;j<80;++j)d[24+j]=o.cpu[0x1000/4+j];
  d[5]=o.cpu[0x1014/4]; d[6]=o.cpu[0x101C/4];
  uint32_t sz=0; if(auto rg=g15E7Ring(&o,sz)) {
   d[7]=sz; const uint32_t h=(d[5]&0x1FFFFC)&(sz-1); g15E7Flush(rg,sz);
   for(int j=0;j<16;++j)d[104+j]=rg[((h+4*j)&(sz-1))/4];
   const uint32_t h0=onEng?((h+sz-0x100)&(sz-1)):h; uint32_t *q=rr[nc-1];
   for(int j=0;j<64;++j)q[j]=rg[((h0+4*j)&(sz-1))/4];
  }
 };
 const G15E4Ctx *on=nullptr;
 if(ccid[0])for(uint32_t k=0;k<g15E4TabN;++k){auto &o=g15E4Tab[k];if(o.st && o.cpu && (o.cpu[0x1024/4]&~0xFFFU)==ccid[0]){on=&o;put(o,true);break;}}
 for(uint32_t k=0;k<g15E4TabN && nc<4;++k) {
  auto &o=g15E4Tab[k]; if(&o==on || o.st!=3 || o.cls!=0 || !o.cpu || !g15E7Alive(&o))continue;
  g15E7Flush(o.cpu+0x1000/4,0x40);
  if((o.cpu[0x1014/4]&0x1FFFFC)!=(o.cpu[0x101C/4]&0x1FFFF8))put(o,false);
 }
 // v8h12: batch GGTT em que o RCS esta (BBADDR = s[4+11]) e o batch por contexto (0x21C0 na imagem do 1o fotografado)
 const int bi=g15HrN>1?1:0;
 g15GgttCopy(s[4+11]&~3U,g15HrB[bi][0],g15HrBh[bi][0]);
 uint32_t pc=0;
 for(int j=24;j+1<104 && !pc;++j)if(c[0][j]==0x21C0)pc=c[0][j+1]&~0xFFFU;
 g15GgttCopy(pc,g15HrB[bi][1],g15HrBh[bi][1]);
 {   // v8h25: batch PPGTT do contexto no motor: inicio pelo BB_START do anel (18800101 lo hi), senao a pagina do BBADDR
  uint32_t lo=0,hi=0,ql=0,qh=0;
  for(int j=24;j+1<104;++j){if(c[0][j]==0x2270)ql=c[0][j+1]; else if(c[0][j]==0x2274)qh=c[0][j+1];}
  for(int j=0;j+2<64;++j)if((rr[0][j]&0xFFFFFEFFU)==0x18800001U && (rr[0][j]&0x100)){lo=rr[0][j+1];hi=rr[0][j+2];}
  if(!lo){lo=s[4+11]&~0xFFFU;hi=0;}
  g15PpCopy((static_cast<uint64_t>(qh)<<32)|ql,(static_cast<uint64_t>(hi&0xFFFF)<<32)|lo,g15HrP[bi]);
 }
 {   // v8h18: senha da Apple (GGTT 0x40001000) e o RCS, duas vezes com 200 ms entre elas: anda ou nao anda
  uint32_t tb[64],th[4]; auto &T=g15HrT[bi];
  g15GgttCopy(0x40001000,tb,th); T[0]=tb[0]; T[2]=th[3]&0xFFFF; T[6]=r(0x2234); T[7]=r(0x2074); T[8]=r(0x2034);
  IOSleep(200);
  g15GgttCopy(0x40001000,tb,th); T[1]=tb[0]; T[3]=r(0x2234); T[4]=r(0x2074); T[5]=r(0x2034);
 }
}
struct G15E7Snap {uint32_t off,val;bool masked;};
static G15E7Snap g15E7Snaps[320] {};
static uint8_t g15E7G[g15E4TabN] {};
static bool g15E7Full() {
 auto m=g15HangMmio; if(!m)return false;
 g15PsmiOk=false;   // v8h17/v8h19: o GDRST zera PSMI, RING_MODE e HWSTAM; reaplica no 1o envio depois
 auto r=[&](uint32_t a){return *reinterpret_cast<volatile uint32_t *>(m+a);};
 auto w=[&](uint32_t a,uint32_t v){*reinterpret_cast<volatile uint32_t *>(m+a)=v;};
 uint64_t t0=0; absolutetime_to_nanoseconds(mach_absolute_time(),&t0);
 static const uint32_t fwr[4] {0xA188,0xA278,0xA540,0xA560};
 for(auto f:fwr)w(f,0x00400040);
 for(int i=0;i<500 && (!(r(0x130044)&0x40) || !(r(0xD84)&0x40));++i)IODelay(10);
 IODelay(50);
 const uint32_t vd=g15Guc70Rec[6], ve=g15Guc70Rec[7];
 static const uint32_t eb[4] {0x2000,0x22000,0x1C0000,0x1C8000};
 static const uint8_t engCls[4] {0,3,1,2};   // motor -> classe GuC
 const bool on[4] {true,true,(vd&1)!=0,(ve&1)!=0};
 uint32_t head[4] {}, tail[4] {}, ccid[4] {}, rctl[4] {}, rstctl[4] {};
 // v2: o contexto no motor pelo RING_START (base+0x38) = CTX_RING_START da imagem (+0x1024); no modo GuC o CCID nao tem a
 // LRCA (R1 15:52: 0x80)
 for(int i=0;i<4;++i)if(on[i]){head[i]=r(eb[i]+0x34)&0x1FFFFC;tail[i]=r(eb[i]+0x30)&0x1FFFF8;ccid[i]=r(eb[i]+0x38)&~0xFFFU;rctl[i]=r(eb[i]+0x3C);rstctl[i]=r(eb[i]+0xD0);}
 g15E7[22]=rstctl[0];
 g15HrSnap(r,ccid);   // v8h9
 if(!checkKernelArgument("-wex-g15-guc70-nosemw"))for(int i=0;i<2;++i)g15SemWSnap(i,eb[i],head[i],ccid,r);
 uint32_t n=0;
 auto add=[&](uint32_t off,bool masked){if(n<320){g15E7Snaps[n]={off,r(off),masked};++n;}};
 if(g15E7AdsVa && g15E6[10]) {
  auto rs=reinterpret_cast<const G15GucMmioReg70 *>(g15E7AdsVa+g15E7RegOff);
  for(uint32_t k=0;k<g15E6[0] && k<280;++k)add(rs[k].offset,(rs[k].flags&1)!=0);
 }
 static const struct {uint32_t o;bool m;} ap[] {{0x2080,false},{0x20C0,true},{0x7000,true},{0x7004,true},{0x209C,true},
  {0x2090,true},{0x4090,false},{0x20A0,false},{0x20E4,true},{0x7010,true},{0xE194,true},{0xB004,false},{0x20EC,true},
  {0x2580,true},{0x20E0,true},{0x229C,true}};
 for(auto &x:ap)add(x.o,x.m);
 const uint32_t flt=r(0xCEC4); if(flt&1){g15E7[2]=flt;g15E7[3]=r(0xCEB8);g15E7[4]=r(0xCEBC);}
 uint32_t idleMiss=0;
 for(int i=0;i<4;++i) {
  if(!on[i])continue;
  const uint32_t b=eb[i];
  w(b+0x9C,0x01000100); int k=0; for(;k<100 && !(r(b+0x9C)&0x200);++k)IODelay(10); if(k>=100)idleMiss|=1U<<i;
  const uint32_t ctl=r(b+0xD0);
  if(ctl&4){w(b+0xD0,0x00040004);for(k=0;k<70 && (r(b+0xD0)&4);++k)IODelay(10);}
  else if(!(ctl&2)){w(b+0xD0,0x00010001);for(k=0;k<70 && !(r(b+0xD0)&2);++k)IODelay(10);}
 }
 g15E7[29]=idleMiss;
 const uint32_t dom=0x2U|0x4U|0x8U|(on[2]?0x20U:0)|(on[3]?0x2000U:0);
 w(0x941C,dom); uint32_t us=0; for(;us<50000 && (r(0x941C)&dom);us+=10)IODelay(10);
 g15E7[23]=us; if(r(0x941C)&dom)++g15E7[31];
 IODelay(50);
 for(int i=0;i<4;++i)if(on[i])w(eb[i]+0xD0,0x00010000);
 if(flt&1)w(0xCEC4,flt&~1U);
 for(uint32_t k=0;k<n;++k) {
  auto &x=g15E7Snaps[k]; const uint32_t cur=r(x.off);
  if(x.masked){if((cur&0xFFFF)!=(x.val&0xFFFF))w(x.off,0xFFFF0000U|(x.val&0xFFFF));}
  else if(cur!=x.val)w(x.off,x.val);
 }
 if(g15E7AdsVa && g15E7PrivSz){bzero(g15E7AdsVa+g15E7PrivOff,g15E7PrivSz);g15E7Flush(g15E7AdsVa+g15E7PrivOff,g15E7PrivSz);}
 const uint32_t st=g15E7Load(); g15E7[12]=st;
 bool ok=((st>>8)&0xFF)==0xF0;
 if(ok) {
  g15Ct70PendFence=0x10000; g15Ct70RespFence=0x10000; g15E4Want(0,0); g15E5PendOn=0;
  g15E7Dead=0;
  ok=g15Ct70Up();
 }
 if(ok) {
  const bool htFix=g15E7HtFixOn();
  const uint32_t want=__atomic_exchange_n(&g15E7Want,0,__ATOMIC_RELAXED);
  XEGUCE7Recovery::EngineSnap esnap[4] {};
  uint32_t hung=0;
  for(int i=0;i<4;++i) {
   esnap[i]={on[i],head[i],tail[i],ccid[i],rctl[i],rstctl[i],(idleMiss&(1U<<i))!=0};
   if(XEGUCE7Recovery::isEngineHung(htFix,esnap[i],(want&(1U<<i))!=0,(want&0x10U)!=0))hung|=1U<<i;
  }
  static uint32_t catSeen=0; const uint32_t catN=g15E7CatN;
  uint32_t cat[4] {}, nc=0; for(uint32_t k=catSeen;k!=catN && nc<4;++k)cat[nc++]=g15E7Cat[k%4]; catSeen=catN;
  uint32_t ng=0;
  for(uint32_t i=0;i<g15E4TabN;++i) {
   auto &e=g15E4Tab[i]; g15E7G[i]=0; if(!e.st)continue;
   int eng=-1;
   if(e.cpu){g15E7Flush(e.cpu+0x1000/4,0x40);for(int j=0;j<4;++j)if(XEGUCE7Recovery::hasActiveHangContext(htFix,esnap[j],(want&(1U<<j))!=0,(hung&(1U<<j))!=0) && (e.cpu[0x1024/4]&~0xFFFU)==ccid[j])eng=j;}
   bool g=false; for(uint32_t k=0;k<nc;++k)if(cat[k]==e.id){g=true;g15E8[29]=e.id;g15E8[30]=e.pid;}   // e8 v3: dono do CAT
   if(eng>=0 && (hung&(1U<<eng)))g=true;
   g15E7G[i]=static_cast<uint8_t>((g?1:0)|(eng>=0?2+(eng<<2):0)); if(g)++ng;
  }
  // v2: presos fora do motor (ex. semaforo de um processo morto) so sao culpados se continuam com trabalho no MESMO head da
  // recuperacao anterior (a v1 limpava todo contexto pendente: 34 no R1 de 15:52, inclusive inocentes)
  for(uint32_t i=0;i<g15E4TabN;++i) {
   auto &e=g15E4Tab[i]; if(!e.st || !e.cpu || (g15E7G[i]&1))continue;
   g15E7Flush(e.cpu+0x1000/4,0x40);
   const uint32_t ih=e.cpu[0x1014/4]&0x1FFFFC;
   const bool pend=ih!=(e.cpu[0x101C/4]&0x1FFFF8);
   if(pend && ih==e.sh){g15E7G[i]|=1;++ng;}
   e.sh=pend?ih:1;
  }
  // etapa 8: culpa por tarefa (uma por recuperacao) e os MI_SEMAPHORE_WAIT dos outros contextos no mesmo endereco que os
  // semaforos pendentes dos culpados (esperam o mesmo produtor) anulados junto
  if(!g15E8Off()) {
   uint64_t adr[8] {}; uint32_t na=0;
   for(uint32_t i=0;i<g15E4TabN;++i) {
    auto &e=g15E4Tab[i]; if(!e.st || !(g15E7G[i]&1))continue;
    g15E8StrikeAdd(&e,t0);
    if(!e.cpu || !g15E7Alive(&e))continue;
    g15E7Flush(e.cpu+0x1000/4,0x40);
    const int eng=(g15E7G[i]>>2)&3; const uint32_t h=(g15E7G[i]&2)?head[eng]:e.cpu[0x1014/4];
    g15E7Nop(&e,h,e.cpu[0x101C/4],true,adr,&na,true);
   }
   if(na)for(uint32_t i=0;i<g15E4TabN;++i) {
    auto &e=g15E4Tab[i]; if(!e.st || (g15E7G[i]&1) || !e.cpu || !g15E7Alive(&e) || !g15E8Pending(&e))continue;
    g15E7Nop(&e,e.cpu[0x1014/4],e.cpu[0x101C/4],true,adr,&na,false);
   }
  }
  (void)engCls;
  if(g15SLOn())g15SLAdd(9,0xFF,0,0,0,0,0);   // v8d: recuperacao completa
  // Phase 1: reset/scrub/discard each context LRC before rebasing waiters so discarded stamps are reflected immediately.
  for(uint32_t i=0;i<g15E4TabN;++i) {
   auto &e=g15E4Tab[i]; if(!e.st)continue;
   e.st=5; XEGUCV8HFast::clearOwnSent(e.ownIdx,e.ownSent); if(!e.cpu)continue;
   const bool g=g15E7G[i]&1, run=g15E7G[i]&2; const int eng=(g15E7G[i]>>2)&3;
   g15E7Flush(e.cpu+0x1000/4,0x40);
   const bool alive=g15E7Alive(&e);
   const bool ban=alive && g15E8IsBanned(&e);
   const bool hwHt=run && head[eng]==tail[eng];
   const auto act=XEGUCE7Recovery::chooseResetAction(htFix,alive,g,run,hwHt,ban,g15V8());
   switch(act) {
    case XEGUCE7Recovery::ContextAction::SkipNotAlive:
     g15E7Fix(&e,0,false);
     break;
    case XEGUCE7Recovery::ContextAction::BanLegacyDiscard:
     g15E8Discard(&e);
     break;
    case XEGUCE7Recovery::ContextAction::HardDiscardBannedGuilty:
     ++g15E7HtFixSt[3];
     if(!g15E8Off() && g15E8Pending(&e) && g15E8Complete(&e))++g15E7HtFixSt[2];
     g15E7Flush(e.cpu+0x1000/4,0x40);
     g15E7Fix(&e,e.cpu[0x101C/4],true);
     e.sh=1;
     break;
    case XEGUCE7Recovery::ContextAction::HardDiscardHeadEqTail:
     ++g15E7HtFixSt[1];
     if(!g15E8Off() && g15E8Pending(&e) && g15E8Complete(&e))++g15E7HtFixSt[2];
     g15E7Flush(e.cpu+0x1000/4,0x40);
     g15E7Fix(&e,e.cpu[0x101C/4],true);
     e.sh=1;
     break;
    case XEGUCE7Recovery::ContextAction::BanSkipRequeue: {
     const uint32_t h=run?head[eng]:e.cpu[0x1014/4];
     if(g || run)g15E7Fix(&e,h,g);
     g15V8Skip(&e,h,e.cpu[0x101C/4]);++g15V8C[7];
     break;
    }
    case XEGUCE7Recovery::ContextAction::NormalRequeue: {
     const uint32_t h=run?head[eng]:e.cpu[0x1014/4];
     if(g || run)g15E7Fix(&e,h,g);
     break;
    }
   }
  }
  // Phase 2: rebase remaining waiters using post-Phase-1 slots and pending LRC rings.
  g15V8RebaseAll();   // v8b
  // Phase 3: re-register and re-enable only alive contexts that still have pending work.
  for(uint32_t i=0;i<g15E4TabN;++i) {
   auto &e=g15E4Tab[i]; if(!e.st || !e.cpu || !g15E7Alive(&e))continue;
   if(!g15E8Pending(&e))continue;   // sem trabalho: registra no proximo envio
   const uint32_t reg[12] {0x4502,1,e.id,e.cls,1,0,0,0,0,0,g15HwLrca(e.d0),0};
   g15E4Send(reg,12);
   uint32_t pol[10] {0x100B,e.id,(0x2003U<<16)|1,2,(0x2001U<<16)|1,g15E6Pol(0),(0x2002U<<16)|1,g15E6Pol(1),(0x2005U<<16)|1,0};
   g15E4Send(pol,10);
   e.st=1; ++g15E7[13];
   g15E7Enable(&e);
  }
 }
 for(auto f:fwr)w(f,0x00400000);
 uint64_t t1=0; absolutetime_to_nanoseconds(mach_absolute_time(),&t1);
 g15E7[11]=static_cast<uint32_t>((t1-t0)/1000); ++g15E7[10];
 return ok;
}

// Etapa 8 v4: o GuC foi recarregado pela Apple (despertar): nenhum contexto esta registrado nele. Sob g15E4Lock, com o
// CTB novo de pe: todos viram st 5 (registram no proximo envio, como na recuperacao completa) e os que tem trabalho
// pendente na LRC sao registrados e ligados ja (o trabalho de antes do repouso volta a andar).
static void g15E8Resync() {
 ++g15E8[36];
 uint32_t n=0;
 for(uint32_t i=0;i<g15E4TabN;++i) {
  auto &e=g15E4Tab[i]; if(!e.st)continue;
  e.st=5; e.sh=1; if(!e.cpu || !g15E7Alive(&e) || g15E7Dead)continue;
  if(g15E8IsBanned(&e)){if(!g15V8()){g15E8Discard(&e);continue;} g15E7Flush(e.cpu+0x1000/4,0x40);
   g15V8Skip(&e,e.cpu[0x1014/4],e.cpu[0x101C/4]);++g15V8C[7];}
  if(!g15E8Pending(&e))continue;
  const uint32_t reg[12] {0x4502,1,e.id,e.cls,1,0,0,0,0,0,g15HwLrca(e.d0),0};
  g15E4Send(reg,12);
  uint32_t pol[10] {0x100B,e.id,(0x2003U<<16)|1,2,(0x2001U<<16)|1,g15E6Pol(0),(0x2002U<<16)|1,g15E6Pol(1),(0x2005U<<16)|1,0};
  g15E4Send(pol,10);
  e.st=1; g15E7Enable(&e); ++n;
 }
 g15E8[37]+=n;
}
static bool g15E8ReloadBegin(uint32_t k) {
 if(k<=1 || !g15E4Lock || checkKernelArgument("-wex-g15-guc70-noresync"))return false;
 IOLockLock(g15E4Lock); g15V8hReleaseAll();
 g15Ct70PendFence=0x10000; g15Ct70RespFence=0x10000; g15E4Want(0,0); g15E5PendOn=0; g15E7Dead=0;
 return true;
}
static void g15E8ReloadEnd(bool again) {if(again){g15E8Resync();IOLockUnlock(g15E4Lock);}}
// Etapa 8 v5: no modo 70 o gancho de systemWillSleep/systemDidWake do host (installTGLCSB12) nao e instalado, entao o
// diagnostico do despertar e a conferencia do READY da v4 nunca rodavam (01/12 18:45: G15Guc70E8[17] = 0 depois de um
// repouso). Ganchos proprios, so quando os do host nao estao (g15OrgDidWake = 0).
static void g15E8OnWake() {
 if(!g15Guc70E4 || !g15HangMmio)return;
 ++g15E8[17]; g15E8[18]=*reinterpret_cast<volatile uint32_t *>(g15HangMmio+0xC000); g15E8[42]=g15E3Seen[0];
 if(auto c=g15Guc70CtbVa){g15Clf(c);__asm__ volatile("mfence":::"memory");g15E8[19]=c[0];g15E8[20]=c[1];}
 // v4: 3 s depois (a Apple pode recarregar o GuC depois deste ponto), o g15E7Fire confere o READY; sem ele, recuperacao
 // completa (recarga nossa + re-registro)
 if(!g15E7HangPanic() && !checkKernelArgument("-wex-g15-guc70-noresync")){g15E8WakeCheck=1;g15E7Kick(3000,0);}
 IORegistryEntry::getRegistryRoot()->setProperty("G15Guc70E8",g15E8,sizeof(g15E8));IORegistryEntry::getRegistryRoot()->setProperty("G15Guc70V8",g15V8C,sizeof(g15V8C));
}
static mach_vm_address_t g15G70OrgWill {}, g15G70OrgWake {};
static uint64_t g15G70WillSleep(void *acc) {
 ++g15E8[40]; if(g15HangMmio)g15E8[41]=*reinterpret_cast<volatile uint32_t *>(g15HangMmio+0xC000); g15E8[42]=g15E3Seen[0];
 return reinterpret_cast<uint64_t (*)(void *)>(g15G70OrgWill)(acc);
}
static uint64_t g15G70DidWake(void *acc) {
 const uint64_t r=reinterpret_cast<uint64_t (*)(void *)>(g15G70OrgWake)(acc);
 g15E8OnWake(); return r;
}
// v5 v2: definida aqui, no mesmo namespace da declaracao (a 1a v5 deixou o simbolo indefinido e o OpenCore descartou o kext)
static bool g15G70RouteSleep(KernelPatcher &patcher,mach_vm_address_t address,size_t size) {
 if(g15G70OrgWake)return true;   // no modo 70 o gancho do host (installTGLCSB12) nao e instalado
 KernelPatcher::RouteRequest r[] {{"__ZN16IntelAccelerator15systemWillSleepEv",g15G70WillSleep,g15G70OrgWill},
  {"__ZN16IntelAccelerator13systemDidWakeEv",g15G70DidWake,g15G70OrgWake}};
 const bool ok=patcher.routeMultiple(kextIntelTGL.loadIndex,r,2,address,size); patcher.clearError();
 return ok;
}

// Etapa 8b: completa as entradas novas do g15E8CatLog com o contexto (sob g15E4Lock, antes de qualquer reparo: o anel
// pendente ainda intacto). Le o anel de head a tail atras de MI_BATCH_BUFFER_START (0x31: dw1 baixo, dw2 alto).
static void g15E8CatResolve() {
 const uint32_t n=g15E8CatN; uint32_t k=g15E8CatDone;
 if(n-k>8)k=n-8;
 for(;k!=n;++k) {
  uint32_t *c=&g15E8CatLog[(k%8)*20];
  G15E4Ctx *e=nullptr;
  for(uint32_t i=0;i<g15E4TabN && !e;++i)if(g15E4Tab[i].st && g15E4Tab[i].id==c[0])e=&g15E4Tab[i];
  ++g15E8[45]; if((c[1]>>1)&3)++g15E8[47];
  if(!e || !e->cpu){c[15]=0xFF;continue;}
  c[11]=e->pid;
  g15E7Flush(e->cpu+0x1000/4,0x40);
  c[12]=e->cpu[0x1024/4];
  for(uint32_t o=0x1008;o<0x1200;o+=8)if((e->cpu[o/4]&0xFFF)==0x270){c[16]=e->cpu[o/4+1];if(o>=0x1010 && (e->cpu[o/4-2]&0xFFF)==0x274)c[17]=e->cpu[o/4-1];break;}
  const uint64_t va=(static_cast<uint64_t>(c[3]&0xF)<<44)|(static_cast<uint64_t>(c[2])<<12);
  uint32_t cls=0;
  const uint64_t bba=(static_cast<uint64_t>(c[7]&0xFFFF)<<32)|c[6];
  if(bba && va>=(bba&~0xFFFULL) && va<bba+0x100000)cls=2;
  uint32_t sz=0; auto ring=g15E7Alive(e)?g15E7Ring(e,sz):nullptr;
  if(ring) {
   if(c[3]&0x10 && va>=(c[12]&~0xFFFU) && va<(c[12]&~0xFFFU)+sz)cls=3;
   uint32_t p=(e->cpu[0x1014/4]&0x1FFFFC)&(sz-1); const uint32_t end=(e->cpu[0x101C/4]&0x1FFFF8)&(sz-1);
   uint32_t rem=(end+sz-p)&(sz-1), nb=0;
   for(uint32_t o=0;o<rem+64;o+=64)g15Clf(reinterpret_cast<volatile uint8_t *>(ring)+(((p&~63U)+o)&(sz-1)));
   __asm__ volatile("mfence":::"memory");
   while(rem) {
    const uint32_t d=ring[p/4], ty=d>>29; uint32_t len=0;
    if(ty==0){const uint32_t op=(d>>23)&0x3F;len=op<0x10?1:(d&0xFF)+2;
     if(op==0x31 && len>=3) {
      const uint32_t lo=ring[((p+4)&(sz-1))/4], hi=ring[((p+8)&(sz-1))/4];
      if(!nb){c[13]=lo;c[14]=hi&0xFFFF;}
      ++nb; const uint64_t b=(static_cast<uint64_t>(hi&0xFFFF)<<32)|(lo&~3U);
      if(!cls && va>=(b&~0xFFFULL) && va<b+0x100000)cls=1;
     }}
    else if(ty==2 || ty==3)len=(d&0xFF)+2;
    else break;
    if(len*4>rem)break;
    p=(p+4*len)&(sz-1); rem-=4*len;
   }
   c[14]|=(nb<0xFFFF?nb:0xFFFF)<<16;
  }
  c[15]=cls; if(cls==1 || cls==2)++g15E8[46];
 }
 g15E8CatDone=n;
}
// Agenda: G2H, timeout de stamp e vigia chamam g15E7Kick; roda sob o g15E4Lock (o envio da Apple espera). Laco: 6
// recuperacoes completas em 60 s = panic com o estado (nao converge).
static void g15E7Fire(thread_call_param_t,thread_call_param_t) {
 if(!g15E4Lock)return;
 IOLockLock(g15E4Lock);
 g15V8hReleaseAll();   // v8h: a recuperacao trabalha com o anel inteiro
 g15E7Busy=1;
 if(g15Ct70RxLock){IOLockLock(g15Ct70RxLock);IOLockUnlock(g15Ct70RxLock);}   // a leitura da interrupcao em curso termina
 if(!g15E7Dead){uint32_t d[4],rn=0;g15Ct70Recv(0x10000,d,rn);}
 if(g15E8CatN!=g15E8CatDone)g15E8CatResolve();   // 8b: antes de qualquer reparo
 static uint32_t catDone=0;
 uint64_t now=0; absolutetime_to_nanoseconds(mach_absolute_time(),&now);
 if(g15E8WakeCheck && g15HangMmio) {   // etapa 8 v4: GuC sem READY 3 s depois do despertar -> recuperacao completa
  g15E8WakeCheck=0; const uint32_t c=g15GsConfirm(*reinterpret_cast<volatile uint32_t *>(g15HangMmio+0xC000),false); g15E8[18]=c;
  if(((c>>8)&0xFF)!=0xF0){++g15E8[38];g15E7Dead=1;__atomic_or_fetch(&g15E7Want,0x10U,__ATOMIC_RELAXED);g15E7Trig=7;}
 }
 const bool catPend=g15E7CatN!=catDone;
 bool full=g15E7Dead || g15E7Want;
 uint32_t light=0;
 if(!full) {
  const uint32_t kc=__atomic_exchange_n(&g15E7KickCls,0,__ATOMIC_RELAXED);
  if(kc)g15E7KickRun(kc);
  const uint32_t n=__atomic_exchange_n(&g15E7RstN,0,__ATOMIC_RELAXED);
  for(uint32_t k=0;k<n && k<16;++k)light+=g15E7Light(g15E7RstQ[k]);
  if(light)catDone=g15E7CatN;   // o GuC resetou o contexto do CAT error sozinho
  else if(catPend) {
   if(now-g15E7CatT>=900000000ULL)full=true;
   else g15E7Kick(1000,0);
  }
 }
 if(full) {
  static uint64_t hist[10] {}; static uint32_t hi=0;   // 7b v2: freio de 6 para 10 em 60 s
  bool brake=hist[hi%10] && now-hist[hi%10]<60000000000ULL && !checkKernelArgument("-wex-g15-guc70-semlaco");
  // etapa 8: tarefa culpada em 3 recuperacoes em 60 s -> banida (TDR); no freio, a mais culpada (1+) e banida e o freio
  // recomeca; o 3o resgate em 5 min (nao converge) ou nenhum culpado banivel = panic como antes
  if(!g15E8Off()) {
   G15E8Task *c=g15E8Pick(now,brake?1:3);
   if(c && g15E8BanTask(*c,now) && brake) {
    static uint64_t resc[3] {}; static uint32_t ri=0;
    ++g15E8[6];
    if(!(resc[ri%3] && now-resc[ri%3]<300000000000ULL)){resc[ri++%3]=now;bzero(hist,sizeof(hist));brake=false;}
   }
  }
  if(brake)
   g15E4Panic("etapa 7: recuperacao em laco (10 em 60 s; gatilho, c000, culpados limpos)",g15E7Trig,g15E7[12],g15E7[15]);
  hist[hi++%10]=now;
  g15E7[24]=g15E7Trig; __atomic_exchange_n(&g15E7RstN,0,__ATOMIC_RELAXED);
  catDone=g15E7CatN;
  if(!g15E7Full())g15E4Panic("etapa 7: recarga do GuC falhou (c000, GDRST us, MODE_IDLE faltando)",g15E7[12],g15E7[23],g15E7[29]);
 }
 g15E7Trig=0; g15E7Busy=0;
 IOLockUnlock(g15E4Lock);
 g15E8Signal();   // etapa 8: stamps concluidos (desregistro, banimento) avisados a Apple, fora da trava
 if(g15HrN)IORegistryEntry::getRegistryRoot()->setProperty("G15Guc70HangRegs",g15Hr,sizeof(g15Hr));   // v8h9
 if(g15HrN)IORegistryEntry::getRegistryRoot()->setProperty("G15Guc70HangX",g15HrX,sizeof(g15HrX));   // v8h30
 if(g15TrFrozen){static uint32_t pub {}; if(!pub){pub=1; IORegistryEntry::getRegistryRoot()->setProperty("G15Guc70Trace",g15TrF,sizeof(g15TrF));
  IORegistryEntry::getRegistryRoot()->setProperty("G15Guc70TraceI",&g15TrFI,sizeof(g15TrFI));}}   // v8h38
 if(g15HrN){IORegistryEntry::getRegistryRoot()->setProperty("G15Guc70HangHwsp",g15HrHw,sizeof(g15HrHw));
  IORegistryEntry::getRegistryRoot()->setProperty("G15Guc70HangHwspH",g15HrHwH,sizeof(g15HrHwH));
  if(g15HrLive[3])IORegistryEntry::getRegistryRoot()->setProperty("G15LrcLive",g15HrLive,sizeof(g15HrLive));}   // v8h36
 if(g15LcSt[10])IORegistryEntry::getRegistryRoot()->setProperty("G15LrcHang",g15LcHang,sizeof(g15LcHang));   // v8h32
 g15LcPublish();
 if(g15HrN)IORegistryEntry::getRegistryRoot()->setProperty("G15Guc70HangCtx",g15HrC,sizeof(g15HrC));   // v8h10
 if(g15HrN)IORegistryEntry::getRegistryRoot()->setProperty("G15Guc70HangRing",g15HrR,sizeof(g15HrR));   // v8h16
 if(g15HrN)IORegistryEntry::getRegistryRoot()->setProperty("G15Guc70HangTicket",g15HrT,sizeof(g15HrT));   // v8h18
 if(g15HrWN)IORegistryEntry::getRegistryRoot()->setProperty("G15Guc70HangWait",g15HrW,sizeof(g15HrW));   // v8h13
 if(g15HrN){IORegistryEntry::getRegistryRoot()->setProperty("G15Guc70HangPp",g15HrP,sizeof(g15HrP));}   // v8h25
 if(g15HrN){IORegistryEntry::getRegistryRoot()->setProperty("G15Guc70HangBb",g15HrB,sizeof(g15HrB));IORegistryEntry::getRegistryRoot()->setProperty("G15Guc70HangBbH",g15HrBh,sizeof(g15HrBh));}   // v8h12
 IORegistryEntry::getRegistryRoot()->setProperty("G15Guc70E7",g15E7,sizeof(g15E7));
 IORegistryEntry::getRegistryRoot()->setProperty("G15Guc70E7HtFix",g15E7HtFixSt,sizeof(g15E7HtFixSt));
 IORegistryEntry::getRegistryRoot()->setProperty("G15Guc70E8",g15E8,sizeof(g15E8));IORegistryEntry::getRegistryRoot()->setProperty("G15Guc70V8",g15V8C,sizeof(g15V8C));
}

// G15 (28/11, v13): IGHardwareGuC::setupAdditionalDataStructs monta o ADS do GuC com gt_system_info em ADS+0x80
// (layout do i915 5.6/GuC 33-35: slice, rcs, reserved, bcs, vdbox_enable_mask, vdbox_sfc_support_mask, vebox_enable_mask)
// e grava 0 nas mascaras de video: o GuC acha que nao ha VCS/VECS e nunca escalona video (gpu_stamp=0 no stampIdx 3).
// Aqui, depois do original, grava as mascaras dos fusiveis (0x9140 VDBox/VEBox; A78B: 0x10001 -> VCS0, VECS0).
// O buffer do ADS esta em this+0x9E8; IGSharedMappedBuffer::getVirtualAddress = load em +0x38. -wex-g15-ads-off desliga.
// G15 (28/11, v14): no modo GuC, quando um stamp estoura (IGAccelEventMachine::eventTimeout), le os motores e o GuC e
// panica com os valores (o log unificado nao guarda as linhas do WEX; o panic fica salvo). -wex-g15-sched4-hangok so
// registra (G15GucHang) e segue.
static mach_vm_address_t g15EvtTimeoutOrg {};
static uint64_t g15EvtTimeoutWrap(void *self,uint64_t idx,uint64_t c,uint64_t d,uint64_t e,uint64_t f) {
 auto m=g15HangMmio;
 if(m) {
  auto r=[&](uint32_t a){return *reinterpret_cast<volatile uint32_t *>(m+a);};
  auto w=[&](uint32_t a,uint32_t v){*reinterpret_cast<volatile uint32_t *>(m+a)=v;};
  // etapa 7: no modo 70 sem panic o forcewake e num bit proprio (7) e solto no fim (o bit 0 e da Apple)
  const uint32_t fwb=(g15Guc70E4 && !g15E7HangPanic())?0x80U:0x1U;
  w(0xA188,(fwb<<16)|fwb);w(0xA278,(fwb<<16)|fwb);w(0xA540,(fwb<<16)|fwb);w(0xA560,(fwb<<16)|fwb);IODelay(200);
  struct E{const char *n;uint32_t b;};
  static const E eng[] {{"RCS",0x2000},{"BCS",0x22000},{"VCS",0x1C0000}};
  uint32_t v[3][9];
  for(int i=0;i<3;++i){auto b=eng[i].b;
   const uint32_t regs[9] {b+0x34,b+0x30,b+0x74,b+0x68,b+0x6C,b+0x110,b+0x9C,b+0x234,b+0x238};
   for(int j=0;j<9;++j)v[i][j]=r(regs[j]);}
  const uint32_t guc=r(0xC000),dw0=r(0x190018),dw1=r(0x19001C);
  // v15: falha de pagina (GEN12_RING_FAULT_REG 0xCEC4, FAULT_TLB_DATA0/1 0xCEB8/0xCEBC) e erro/inicio do BCS
  const uint32_t flt=r(0xCEC4),fd0=r(0xCEB8),fd1=r(0xCEBC),bes=r(0x220B8),bei=r(0x220B0),bst=r(0x22038),bctl=r(0x2203C),
   bacthdu=r(0x2205C),gs0=r(0xC180),gs1=r(0xC184),gp1=r(0xC188),gp2=r(0xC18C),gp3=r(0xC190),gp4=r(0xC194),gp5=r(0xC198);
  uint32_t rec[30] {static_cast<uint32_t>(idx),guc,dw0};
  for(int i=0;i<3;++i)for(int j=0;j<9;++j)rec[3+i*9+j]=v[i][j];
  IORegistryEntry::getRegistryRoot()->setProperty("G15GucHang",rec,sizeof(rec));
  // GuC 70 (etapa 5 v3): mesmo panic, mas com o estado do envio 70 (contadores, G2H, CTB, semaforos, CCID)
  // Etapa 7: sem -wex-g15-guc70-hangpanic o timeout vira recuperacao. No escalonador 4 o eventTimeout da Apple nao faz
  // nada (checkForProgress = 1, processGPUReset vazio): o mesmo indice com 2 timeouts seguidos (ate 30 s entre eles) pede a
  // recuperacao completa; culpados = contexto em cada motor com trabalho no anel (ou, sem nenhum, os contextos com trabalho
  // pendente na LRC, presos fora do motor, ex. em semaforo).
  if(g15Guc70E4 && g15E7HangPanic() && !checkKernelArgument("-wex-g15-sched4-hangok"))
   g15E4Panic("GuC hang (timeout de stamp; idx, RCS ipehr, RCS acthd)",static_cast<uint32_t>(idx),v[0][3],v[0][2]);
  if(g15Guc70E4) {
   w(0xA188,fwb<<16);w(0xA278,fwb<<16);w(0xA540,fwb<<16);w(0xA560,fwb<<16);
   static uint64_t lastT[64] {}; static uint32_t cnt[64] {};
   const uint32_t i=static_cast<uint32_t>(idx)&63; uint64_t now=0; absolutetime_to_nanoseconds(mach_absolute_time(),&now);
   cnt[i]=(lastT[i] && now-lastT[i]<30000000000ULL)?cnt[i]+1:1; lastT[i]=now; ++g15E7[19];
   // v3: 2o timeout = chute leve na classe do stamp; 3o = stamp orfao concluido (nenhuma LRC da classe pendente) ou
   // recuperacao completa
   uint32_t gc=0xFF;
   if(g15E7Lut && g15E7LutSci) {
    auto accel=*reinterpret_cast<uint8_t **>(static_cast<uint8_t *>(self)+0x10);
    if(accel) {
     const uint64_t fl=*reinterpret_cast<uint64_t *>(accel+0x1190);
     const uint32_t ty=((fl&0x18000)?g15E7LutSci:g15E7Lut)[i]; g15E7[37]=ty;
     static const uint8_t cls[6] {0,4,3,1,5,2}; if(ty<6)gc=cls[ty];
    }
   }
   // v7 (R1 17:11: CAT 0 e morrendo 0 com a v6, mas o laco de semaforos seguiu): o chute pega todas as classes (o BCS e o
   // VCS esperam stamps do RCS) e o stamp e orfao quando nenhum contexto vivo DONO dele (canal+0x20) tem trabalho
   (void)gc;
   // 7b: parada de fila (em+0x94 = 4, commandQueueStop/handleFinishChannelRestart) decide na hora; os outros no 2o
   // timeout. Dono pendente -> devolve o canal (restart da Apple + nosso resetGraphicsEngine). Sem dono pendente -> stamp
   // orfao concluido. O mesmo idx com 3 restarts em 30 s -> recuperacao completa. -wex-g15-guc70-nocanal volta a v7.
   static int noCanal=-1; if(noCanal<0)noCanal=checkKernelArgument("-wex-g15-guc70-nocanal")?1:0;
   const uint32_t rtype=*reinterpret_cast<volatile uint32_t *>(static_cast<uint8_t *>(self)+0x94);
   if(!noCanal && !g15E7Busy && !g15E7Dead && (rtype==4 || cnt[i]>=2) && g15E4Lock && IOLockTryLock(g15E4Lock)) {
    bool pend=false; G15E4Ctx *own=g15E7Owner(i,pend);
    void *ch=own?*reinterpret_cast<void **>(reinterpret_cast<uint8_t *>(own->hc)+0xb8):nullptr;
    IOLockUnlock(g15E4Lock);
    g15E7[46]=i; cnt[i]=0;
    if(ch && pend) {
     static uint64_t rT[64] {}; static uint32_t rN[64] {};
     rN[i]=(rT[i] && now-rT[i]<30000000000ULL)?rN[i]+1:1; rT[i]=now;
     if(rN[i]>=3){rN[i]=0;++g15E7[45];__atomic_or_fetch(&g15E7Want,0x10U,__ATOMIC_RELAXED);g15E7Kick(0,3);return 0;}
     if(rN[i]==2 && IOLockTryLock(g15E4Lock)) {   // 7b v2: 2o restart do idx em 30 s -> descarta e conclui o stamp
      bool p2=false; G15E4Ctx *o2=g15E7Owner(i,p2); if(o2)g15E7Force(o2);
      IOLockUnlock(g15E4Lock);
      if(g15E8Off()){if(g15E7StampDone(self,i))++g15E7[47];}
      else g15E8Signal();   // v3: conclusao limitada feita no g15E7Force
      return 0;
     }
     ++g15E7[40]; if(rtype==4)++g15E7[41];
     return reinterpret_cast<uint64_t>(ch);
    }
    if(g15E7StampDone(self,i))++g15E7[44];
    return 0;
   }
   if(noCanal) {
   if(cnt[i]==2 && !g15E7Busy){++g15E7[32];__atomic_or_fetch(&g15E7KickCls,0xFU,__ATOMIC_RELAXED);g15E7Kick(0,6);}
   else if(cnt[i]>=3 && !g15E7Busy) {
    cnt[i]=0;
    if(!(!g15E7IdxPending(i) && g15E7StampDone(self,i)))
     {__atomic_or_fetch(&g15E7Want,0x10U,__ATOMIC_RELAXED);g15E7Kick(0,3);}
   }
   }
   return reinterpret_cast<uint64_t(*)(void *,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t)>(g15EvtTimeoutOrg)(self,idx,c,d,e,f);
  }
  if(!checkKernelArgument("-wex-g15-sched4-hangok"))
   panic("G15 GuC hang idx=%u guc=%08x dw0=%08x dw1=%08x | RCS h=%x t=%x acthd=%x ipehr=%08x idone=%08x bb=%x mi=%x els=%08x:%08x"
    " | BCS h=%x t=%x acthd=%x ipehr=%08x idone=%08x bb=%x mi=%x els=%08x:%08x | VCS h=%x t=%x acthd=%x ipehr=%08x idone=%08x"
    " bb=%x mi=%x els=%08x:%08x | FAULT %08x tlb=%08x:%08x | BCS esr=%08x eir=%08x start=%08x ctl=%08x acthdu=%x | gs %08x prm %08x %08x %08x %08x %08x %08x",
    static_cast<unsigned>(idx),guc,dw0,dw1,
    v[0][0],v[0][1],v[0][2],v[0][3],v[0][4],v[0][5],v[0][6],v[0][7],v[0][8],
    v[1][0],v[1][1],v[1][2],v[1][3],v[1][4],v[1][5],v[1][6],v[1][7],v[1][8],
    v[2][0],v[2][1],v[2][2],v[2][3],v[2][4],v[2][5],v[2][6],v[2][7],v[2][8],
    flt,fd0,fd1,bes,bei,bst,bctl,bacthdu,gs0,gs1,gp1,gp2,gp3,gp4,gp5);
 }
 return reinterpret_cast<uint64_t(*)(void *,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t)>(g15EvtTimeoutOrg)(self,idx,c,d,e,f);
}
static mach_vm_address_t g15AdsOrg {};
// 9B.3: no modo -extfw o blob da Apple ja tem de estar trocado pelo XeGuC (withOptions roda antes do ADS). Sem o 70 la,
// o driver falaria 70 com o firmware 33: panic claro em vez de trava (falta o XeGuC ou o XeGuCFirmware.kext).
static void g15Guc70ExtLoad() {
 if(!g15Guc70Ext || g15Guc70Ver)return;
 const uint8_t *fw=g15Guc70AppleBlob; auto d=[&](size_t o){uint32_t v;memcpy(&v,fw+o,4);return v;};
 const uint32_t hdw=d(4),sdw=d(0x18),key=d(0x1C),ver=d(0x40), dma=0x80+(sdw-hdw)*4;
 const char *g15guc=nullptr;
 if(auto o=IORegistryEntry::getRegistryRoot()->getProperty("XeGuC"))if(auto st=OSDynamicCast(OSString,o))g15guc=st->getCStringNoCopy();
 if(d(0)!=6 || d(0x10)!=0x8086 || ((ver>>16)&0xFF)!=70 || key*4!=0x100 || sdw<=hdw || dma+0x100>0x66300)
  panic("G15 GuC 70 extfw: firmware 70 ausente no blob da Apple (versao %08x, XeGuC=%s); falta o XeGuC ou o XeGuCFirmware.kext",
   ver,g15guc?g15guc:"ausente");
 g15Guc70Ver=ver; g15Guc70Dma=dma; g15Guc70Priv=d(0x78); g15Guc70Fw=fw; g15Guc70FwLen=dma+0x100;
}

static uint64_t g15AdsWrap(void *guc) {
 g15Guc70ExtLoad();
 const uint64_t r=reinterpret_cast<uint64_t(*)(void *)>(g15AdsOrg)(guc);
 if(g15Guc70On && guc) {   // etapa 1 do GuC 70: ADS e parametros proprios (o ADS 33 da Apple fica sem uso)
  auto accel=*reinterpret_cast<uint8_t **>(static_cast<uint8_t *>(guc)+0x38);
  g15HangMmio=accel ? *reinterpret_cast<volatile uint8_t **>(accel+0x1240) : nullptr;
  if(r&0xFF)g15Ads70Build(guc,g15HangMmio);
  g15Guc70WatchArm();
  IORegistryEntry::getRegistryRoot()->setProperty("G15GucAds70",g15Guc70Rec,sizeof(g15Guc70Rec));
  SYSLOG("igfx","G15 GuC 70 ADS: estado %u ads %08x sz %x log %08x devid %08x prm %08x %08x %08x %08x %08x %08x",
   g15Guc70Rec[9],g15Guc70Rec[0],g15Guc70Rec[1],g15Guc70Rec[2],g15Guc70Rec[4],g15Guc70Rec[10],g15Guc70Rec[11],
   g15Guc70Rec[12],g15Guc70Rec[13],g15Guc70Rec[14],g15Guc70Rec[15]);
  return r;
 }
 uint32_t rec[6] {0xFFFFFFFF,0,0,0,0,0};
 if(guc && !checkKernelArgument("-wex-g15-ads-off")) {
  auto buf=*reinterpret_cast<uint8_t **>(static_cast<uint8_t *>(guc)+0x9E8);
  auto ads=buf ? *reinterpret_cast<uint8_t **>(buf+0x38) : nullptr;
  auto accel=*reinterpret_cast<uint8_t **>(static_cast<uint8_t *>(guc)+0x38);
  auto mmio=accel ? *reinterpret_cast<volatile uint8_t **>(accel+0x1240) : nullptr;
  g15HangMmio=mmio;
  uint32_t vd=1,ve=1;
  if(mmio){const uint32_t fuse=*reinterpret_cast<volatile uint32_t *>(mmio+0x9140);rec[0]=fuse;
   // 0x9140 = GEN11_GT_VEBOX_VDBOX_DISABLE (bits = desligado); ADL-S tem VCS0/VCS2 e VECS0 (i915 adl_s_info).
   if(fuse!=~0U){vd=(~fuse&0xFF)&0x05;ve=(~(fuse>>16)&0xF)&0x01;if(!vd)vd=1;if(!ve)ve=1;}}
  if(ads) {
   auto si=reinterpret_cast<uint32_t *>(ads+0x80);
   rec[1]=si[4];rec[2]=si[6];
   si[4]=vd; si[5]=vd; si[6]=ve;
   rec[3]=si[4];rec[4]=si[5];rec[5]=si[6];
  }
 }
 IORegistryEntry::getRegistryRoot()->setProperty("G15GucAds",rec,sizeof(rec));
 // v16: parametros de boot do GuC em this+0x8C (copiados para SOFT_SCRATCH 0xC184.. no loadGuCBinary, depois deste
 // ponto). Layout da interface 32-35 (i915 5.3/5.5): [0] CTXINFO, [1] LOG_PARAMS, [2] WA, [3] FEATURE, [4] DEBUG, [5] ADS
 // (confirmado: a Apple grava ADS no [5] e deixa o [2] em 0). Liga no [2] os WAs de Gen12
 // que o i915 passa ao GuC: PRE_PARSER (bit 14, Wa_22011802037) e POLLCS (bit 18, Wa_22012773006). -wex-g15-gucwa-off.
 if(guc) {
  auto prm=reinterpret_cast<uint32_t *>(static_cast<uint8_t *>(guc)+0x8C);
  uint32_t pr[12];
  for(int i=0;i<6;++i)pr[i]=prm[i];
  if(!checkKernelArgument("-wex-g15-gucwa-off"))prm[2]|=(1U<<14)|(1U<<18);
  for(int i=0;i<6;++i)pr[6+i]=prm[i];
  IORegistryEntry::getRegistryRoot()->setProperty("G15GucParams",pr,sizeof(pr));
 }
 return r;
}

__attribute__((noinline)) static void g15Sched4Diag(KernelPatcher &patcher,size_t index,mach_vm_address_t address,size_t size) {
 if(!xgArg("-wex-g15-sched4") || checkKernelArgument("-disablegfxfirmware"))return;
 const char *state="SymbolMismatch";
 const auto fn=patcher.solveSymbol<mach_vm_address_t>(index,"__ZN13IGHardwareGuC13loadGuCBinaryEv",address,size);
 patcher.clearError();
 static const uint8_t before[16] {0x8b,0x00,0x48,0x8d,0x3d,0x50,0x36,0x07,0x00,0x31,0xc0,0xe8,0,0,0,0};
 static uint8_t after[16] {0x48,0x89,0xc7,0x48,0xb8,0,0,0,0,0,0,0,0,0xff,0xd0,0x90};
 if(fn==address+0x20102 && size>0x203e5 && !memcmp(reinterpret_cast<void *>(address+0x203d5),before,12)) {
  auto site=reinterpret_cast<uint8_t *>(address+0x203d5);
  uint8_t find[16];memcpy(find,site,16);   // os 4 bytes do rel32 do call _panic vem do proprio kext
  const auto target=reinterpret_cast<uint64_t>(g15GuCFailPanic);
  memcpy(after+5,&target,8);
  KernelPatcher::LookupPatch patch {&kextIntelTGL,find,after,sizeof(after),1};
  patcher.applyLookupPatch(&patch,site,sizeof(after)+1);
  state=!memcmp(site,after,sizeof(after))?"Ready":"PatchFailed";patcher.clearError();
 }
 IORegistryEntry::getRegistryRoot()->setProperty("G15Sched4Diag",state);
 SYSLOG("igfx","G15 sched4 diag v2: %s",state);
 if(xgArg("-wex-g15-guc70")) {
  // etapa 1 do GuC 70: troca pelo 70, ADS/parametros 70 no g15AdsWrap e panic de diagnostico logo depois do READY
  g15SmbWithOptions=reinterpret_cast<decltype(g15SmbWithOptions)>(patcher.solveSymbol<mach_vm_address_t>(index,
   "__ZN20IGSharedMappedBuffer11withOptionsEP11IGAccelTaskmjj",address,size));patcher.clearError();
  g15SmbVa=reinterpret_cast<decltype(g15SmbVa)>(patcher.solveSymbol<mach_vm_address_t>(index,
   "__ZNK20IGSharedMappedBuffer17getVirtualAddressEv",address,size));patcher.clearError();
  g15MbGpuVa=reinterpret_cast<decltype(g15MbGpuVa)>(patcher.solveSymbol<mach_vm_address_t>(index,
   "__ZNK14IGMappedBuffer20getGPUVirtualAddressEv",address,size));patcher.clearError();
  g15AccelTransferOwn=reinterpret_cast<decltype(g15AccelTransferOwn)>(patcher.solveSymbol<mach_vm_address_t>(index,
   "__ZN16IntelAccelerator17transferOwnershipEPK20IGSharedMappedBufferi",address,size));patcher.clearError();
  const char *g70=g15Guc70Swap(patcher,address,size);
  { // etapa 7 v3: tabelas indice -> motor do eventTimeout (os dois LEA, como o stampban) e signalStampUpdate
   const auto et=patcher.solveSymbol<mach_vm_address_t>(index,"__ZN19IGAccelEventMachine12eventTimeoutEi",address,size);patcher.clearError();
   g15E7SigStamp=patcher.solveSymbol<mach_vm_address_t>(index,"__ZN16IntelAccelerator17signalStampUpdateERK8IGBitSetILm64EE",address,size);patcher.clearError();
   g15E7GetStamps=patcher.solveSymbol<mach_vm_address_t>(index,"__ZNK11IGAccelTask9getStampsEv",address,size);patcher.clearError();
   auto q=reinterpret_cast<const uint8_t *>(et);
   if(et && q[0x3B]==0x48 && q[0x3C]==0x8D && q[0x3D]==0x35 && q[0x45]==0x48 && q[0x46]==0x8D && q[0x47]==0x1D) {
    int32_t r1,r2; memcpy(&r1,q+0x3E,4); memcpy(&r2,q+0x48,4); g15E7LutSci=q+0x42+r1; g15E7Lut=q+0x4C+r2;
   }
  }
  IORegistryEntry::getRegistryRoot()->setProperty("G15Guc70",g70);
  SYSLOG("igfx","G15 GuC 70: %s",g70);
  // v2 (29/11): o panic do READY ia pelo rastro do loadGuCBinary, mas no 1o boot o Lilu ficou sem memoria de trampolim
  // ("not enough executable memory") e nao houve panic. Agora e patch no lugar, no caminho de sucesso (0x203a5, logo
  // depois de ler ukernel 0xF0): xor esi,esi; mov edx,7; call SafeForceWake (12 bytes) -> movabs rax,fn; call rax.
  // etapa 3 (padrao): o boot segue depois do READY ate o 1o submitWorkItem; -wex-g15-guc70-e2 / -noctb param antes
  if(g15Guc70On && !checkKernelArgument("-wex-g15-guc70-e2") && !checkKernelArgument("-wex-g15-guc70-noctb")
     && !checkKernelArgument("-wex-g15-guc70-nopanic"))g15E3Install(patcher,address,size);
  if(g15Guc70On && !g15Guc70E3 && !checkKernelArgument("-wex-g15-guc70-nopanic")) {
   static const uint8_t okFind[12] {0x31,0xf6,0xba,0x07,0x00,0x00,0x00,0xe8,0x79,0x88,0x00,0x00};
   uint8_t okRepl[12] {0x48,0xb8,0,0,0,0,0,0,0,0,0xff,0xd0};
   const auto fnp=reinterpret_cast<uint64_t>(g15Guc70ReadyPanicNow); memcpy(okRepl+2,&fnp,8);
   auto site=reinterpret_cast<uint8_t *>(address+0x203a5);
   const char *st="Mismatch";
   if(size>0x203b1 && !memcmp(site,okFind,sizeof(okFind))) {
    KernelPatcher::LookupPatch patch {&kextIntelTGL,okFind,okRepl,sizeof(okRepl),1};
    patcher.applyLookupPatch(&patch,site,sizeof(okRepl)+1);patcher.clearError();
    st=!memcmp(site,okRepl,sizeof(okRepl))?"Ready":"PatchFailed";
   }
   IORegistryEntry::getRegistryRoot()->setProperty("G15Guc70ReadyPanic",st);
   SYSLOG("igfx","G15 GuC 70 panic do READY: %s",st);
  }
 } else {
  const char *g35=g15Guc35Swap(patcher,address,size);
  IORegistryEntry::getRegistryRoot()->setProperty("G15Guc35",g35);
  SYSLOG("igfx","G15 GuC 35.2.0: %s",g35);
 }
 // G15 (28/11, v12): o -wex-g15-noccs so era aplicado em installTGLCSB12 (bloco do host). No modo GuC o CCS ficava
 // ligado (EnableMultiContext=1) e o RCS+CCS travavam juntos (v11, 02:55). Mesmo patch da chave aqui.
 {
  KernelPatcher::RouteRequest ads("__ZN13IGHardwareGuC26setupAdditionalDataStructsEv",g15AdsWrap,g15AdsOrg);
  const bool ok=patcher.routeMultiple(index,&ads,1,address,size);patcher.clearError();
  IORegistryEntry::getRegistryRoot()->setProperty("G15GucAdsRouted",ok);
 }
 {
  KernelPatcher::RouteRequest et("__ZN19IGAccelEventMachine12eventTimeoutEi",g15EvtTimeoutWrap,g15EvtTimeoutOrg);
  const bool ok=patcher.routeMultiple(index,&et,1,address,size);patcher.clearError();
  IORegistryEntry::getRegistryRoot()->setProperty("G15GucHangRouted",ok);
 }
 if(g15Guc70E4 && g15V8hOn() && g15V8hFastOn()) {
  KernelPatcher::RouteRequest sig("__ZN16IntelAccelerator17signalStampUpdateERK8IGBitSetILm64EE",g15V8hSigStampWrap,g15V8hSigStampOrg);
  const bool ok=patcher.routeMultiple(index,&sig,1,address,size);patcher.clearError();
  IORegistryEntry::getRegistryRoot()->setProperty("G15Guc70SigPatch",ok?"Ready":"Failed");
 } else {
  IORegistryEntry::getRegistryRoot()->setProperty("G15Guc70SigPatch","Off");
 }
 if(xgArg("-wex-g15-noccs")) {
  static const uint8_t f[]="EnableMultiContext",r[]="EnableMultiContexX";
  auto site=reinterpret_cast<uint8_t *>(address+0x94AC6);
  bool ok=size>0x94AC6+sizeof(f) && !memcmp(site,f,sizeof(f));
  if(ok) {
   KernelPatcher::LookupPatch patch {&kextIntelTGL,f,r,sizeof(f),1};
   patcher.applyLookupPatch(&patch,site,sizeof(f)+1);
   ok=!memcmp(site,r,sizeof(r));
  }
  patcher.clearError();
  IORegistryEntry::getRegistryRoot()->setProperty("G15NoCCS",ok);
  SYSLOG("igfx","G15 sched4 noccs: %s",ok?"ok":"FALHOU");
 }
 // v2 (29/11): no modo 70 o rastro do acelerador fica de fora (16 trampolins; o Lilu ficou sem memoria executavel)
 // 29/11: no modo 70 volta o rastro do acelerador (com as etapas do start) e sai o do FB (abaixo), pelos trampolins
 g15Sched4Trace(patcher,index,address,size);
}

// ---- entradas do XeGuC (kern_start.cpp) ----
void xegucSanitize(IOPCIDevice *pci) { g15GucBootSanitize(pci); }
void xegucProcessTgl(KernelPatcher &patcher, size_t index, mach_vm_address_t address, size_t size) {
	if (checkKernelArgument("-wex-g15-gtgov-off")) g15GtGov = 0;
	g15Sched4Diag(patcher, index, address, size);
	if (auto live = OSSerializer::forTarget(nullptr, g15SLSerialize)) {
		IORegistryEntry::getRegistryRoot()->setProperty("G15Guc70StampLog", live); live->release(); }
	if (auto live = OSSerializer::forTarget(nullptr, g15SLSerialize1)) {
		IORegistryEntry::getRegistryRoot()->setProperty("G15Guc70StampLog1", live); live->release(); }
	if (auto live = OSSerializer::forTarget(nullptr, g15SLSerialize2)) {
		IORegistryEntry::getRegistryRoot()->setProperty("G15Guc70StampLog2", live); live->release(); }
}
void xegucRegSysctls() {
	static bool done = false; if (done) return; done = true;
	sysctl_register_oid(&sysctl__debug_g15ocmbox); sysctl_register_oid(&sysctl__debug_g15ocmbox_info);
	sysctl_register_oid(&sysctl__debug_g15msr_info); sysctl_register_oid(&sysctl__debug_g15pg); sysctl_register_oid(&sysctl__debug_g15pg_info);
	sysctl_register_oid(&sysctl__debug_g15g70slpc_info); sysctl_register_oid(&sysctl__debug_g15g70synsw);
	sysctl_register_oid(&sysctl__debug_g15g70synsw_info); sysctl_register_oid(&sysctl__debug_g15g70arb_info);
	sysctl_register_oid(&sysctl__debug_g15g70inh_info); sysctl_register_oid(&sysctl__debug_g15g70sba_info);
	sysctl_register_oid(&sysctl__debug_g15g70sba_dump); sysctl_register_oid(&sysctl__debug_g15g70fin_info);
	sysctl_register_oid(&sysctl__debug_g15g70resid_info); sysctl_register_oid(&sysctl__debug_g15g70psmi_info);
}
