# XeGuC

**Firmware GuC 70 da Intel para a iGPU Gen12 Xe-LP no macOS** · [English](README.md)

Num notebook Alder Lake / Raptor Lake, a iGPU roda no macOS pelo [WhateverXe](https://github.com/b00t0x/WhateverXe) e pelo driver `AppleIntelTGLGraphics` da Apple. Esse driver pode deixar o microcontrolador GuC da GPU escalonar o trabalho (o "escalonador 4" da Apple), mas só conhece o firmware GuC 33 com que foi compilado, e nessas GPUs esse caminho não carrega ("GUC Binary Load Failure"). Por isso a configuração comum força o escalonador do host com `-disablegfxfirmware`.

O XeGuC é um plugin do [Lilu](https://github.com/acidanthera/Lilu) que faz o caminho do firmware funcionar com o GuC 70 atual da Intel (o que o Linux usa nessas GPUs): carrega o GuC 70 no lugar do blob da Apple e fala a interface do GuC 70 no lugar da antiga. Isso inclui as estruturas de dados adicionais, os buffers CT, o registro e o envio de contextos, o reset e a recuperação dos motores, e o repouso. Com o GuC 70, o firmware também assume a frequência da GPU (SLPC) e o RC6, como no Linux e no Windows.

| O quê | Resultado (i5-13450HX, UHD 0xA78B) |
|---|---|
| Escalonamento | pelo firmware GuC (escalonador 4 da Apple) em vez do host |
| Frequência da GPU | SLPC (pelo firmware), 300-1450 MHz |
| RC6 | pelo firmware (GuC RC6), ~90% em repouso |
| Power gating de mídia | ligado (`0xA210 = 0x7FFFE`, `0xA0C4 = 0x19`): mídia, sampler de mídia e motores de vídeo; o render não é desligado (com ele, 1 falha do RCS em 30 min). Sem isso a GT ficava em 1200 MHz |
| Metal, vídeo (Safari 4K, Chrome), repouso | funcionando |

> **Aviso:** o XeGuC altera o `AppleIntelTGLGraphics` **16.0.0** (instalado pelo pacote Graphics 0.4.4 do WhateverXe) em endereços fixos. Foi testado em **uma máquina**: i5-13450HX (UHD Raptor Lake, 0xA78B), **macOS 26.7.3 (25G342)**. Cada ponto é conferido byte a byte antes, mas se não bater o driver fica no modo firmware sem um GuC utilizável, o que dá panic no boot. Tenha um pendrive de resgate. Para voltar, ponha `-disablegfxfirmware` de novo nos boot-args (o XeGuC fica desligado sozinho).

## Requisitos

- Lilu 1.6.4 ou mais novo.
- WhateverXe **com suporte ao XeGuC**: ele entra no modo firmware ao ver o XeGuC (propriedade `XeGuC` na raiz do IORegistry). O WhateverXe oficial ainda não faz isso; use o build de [rodgod-rr/WhateverXe](https://github.com/rodgod-rr/WhateverXe) (ramo `g15-guc70`).
- Pacote Graphics 0.4.4 do WhateverXe (`/Library/Extensions/AppleIntelTGLGraphics.kext` 16.0.0).
- **Sem** `-disablegfxfirmware` nos boot-args.

## Instalação

1. Copie `XeGuC.kext` e `XeGuCFirmware.kext` para `EFI/OC/Kexts`.
2. No `config.plist` → `Kernel` → `Add`, depois do Lilu e do WhateverXe: `XeGuC.kext` e depois `XeGuCFirmware.kext` (o "OC Snapshot" do ProperTree põe os dois).
3. Tire o `-disablegfxfirmware` dos boot-args e reinicie.

Conferir:

```
ioreg -l -d1 -w0 -p IOService | grep -o -E '"(XeGuC|G15XeGuCSeen|G15Guc70)" = [^,]{0,50}'
sysctl debug.g15g70slpc_info debug.g15pg_info
```

Esperado: `"XeGuC" = "Swapped70 70.49.5 (wait 0 ms)"`, `"G15XeGuCSeen" = Yes`, `"G15Guc70" = "External"`, SLPC `RUNNING`.

## Boot-args

Nenhum é necessário. Interruptores:

| Boot-arg | Efeito |
|---|---|
| `-xegucoff` | o XeGuC não inicia; ponha também `-disablegfxfirmware`, senão o driver tenta o GuC 33 da Apple e dá panic |
| `-xeguc-noslpc` | frequência da GPU pelo driver em vez do GuC |
| `-xeguc-nogucrc` | RC6 pelo driver em vez do GuC |
| `-xeguc-nopg` | não grava o power gating (`0xA210` fica como o driver deixou, 0 aqui) |
| `-xeguc-ccs` | **só para depuração, não use:** mantém o motor de computação (CCS) da Apple ligado. O XeGuC só envia RCS, VCS, VECS e BCS ao GuC; o primeiro trabalho de compute no CCS dá panic ao entrar na sessão ("classe invalida"). Por padrão o CCS fica desligado: no Gen12 (Xe-LP) ele é um segundo contexto do motor de render, e RCS + CCS travam juntos |
| `-xeguc-finwait` | espera (até 500 µs) o contexto anterior do render fechar antes de um novo envio |
| `-xegucnochk` | sem o panic com o estado de cada peça quando o modo firmware não armou |
| `-xeguc-no-fastv8h` | desliga o fastv8h (passagem direta do próprio stamp e despertar pela conclusão da GPU; uma rota do Lilu) |
| `-xeguc-no-e7htfix` | desliga a correção da recuperação com o contexto parado em `RING_HEAD == RING_TAIL` |
| `-xeguc-no-c000fix` | o vigia dá panic na primeira leitura do `GUC_STATUS` sem READY, sem a confirmação com forcewake |

As chaves de diagnóstico do desenvolvimento (`-wex-g15-guc70-*`) continuam valendo; veja `src/kern_guc70.cpp`.

## Estados (propriedade `XeGuC`)

| Valor | Significado |
|---|---|
| `Loaded` → `Armed` | iniciado; driver encontrado e conferido |
| `Swapped70 70.x.y (wait N ms)` | GuC 70 carregado no lugar do GuC 33 da Apple |
| `FwMissing` | o XeGuCFirmware.kext não carregou |
| `FwBadCss`, `FwBadSizes`, `FwNotV70` | arquivo de firmware inutilizável |
| `TglSitesMismatch`, `SitesMismatch`, `BlobNotV33` | outra versão do `AppleIntelTGLGraphics` |
| `Off (-disablegfxfirmware)` | desligado: escalonador do host |

## Compilar

```
DEPS=/caminho/para/deps bash build.sh
```

`DEPS` tem o [MacKernelSDK](https://github.com/acidanthera/MacKernelSDK) e um `Lilu.kext` compilado. A saída vai para `build/`.

## Firmware

`firmware/tgl_guc_70.bin` é o arquivo da Intel do [linux-firmware](https://git.kernel.org/pub/scm/linux/kernel/git/firmware/linux-firmware.git) (`i915/tgl_guc_70.bin`), redistribuído sem modificação sob o [LICENSE.i915](firmware/LICENSE.i915); veja o [WHENCE](firmware/WHENCE). O XeGuC em si não contém firmware.

## Licença

XeGuC: MIT (veja [LICENSE](LICENSE)). A interface do GuC segue os drivers i915/xe do Linux (MIT). O firmware é da Intel ([LICENSE.i915](firmware/LICENSE.i915)).
