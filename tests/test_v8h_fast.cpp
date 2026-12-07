#include "../src/kern_v8h_fast.hpp"
#include <cassert>
#include <cstdio>
#include <cstring>
#include <vector>

using namespace XEGUCV8HFast;

static constexpr uint64_t kStampBase = 0x00000040001000ULL;

static void emitPipeControlWrite(std::vector<uint32_t> &ring, uint32_t &off, uint32_t sz, uint64_t addr, uint32_t val) {
	auto put = [&](uint32_t w) {
		ring[(off & (sz - 1)) / 4] = w;
		off = (off + 4) & (sz - 1);
	};
	put(0x7A000004U); // PIPE_CONTROL, len = 6 dwords
	put(1U << 14);    // Post-Sync Op = Write Immediate Data
	put(static_cast<uint32_t>(addr & 0xFFFFFFFFULL));
	put(static_cast<uint32_t>((addr >> 32) & 0xFFFFULL));
	put(val);
	put(0);
}

static void emitFlushDwWrite(std::vector<uint32_t> &ring, uint32_t &off, uint32_t sz, uint64_t addr, uint32_t val) {
	auto put = [&](uint32_t w) {
		ring[(off & (sz - 1)) / 4] = w;
		off = (off + 4) & (sz - 1);
	};
	// ty=0, op=0x26, post-sync=1 (bit 14), len=4 (dwords-2=2)
	put((0x26U << 23) | (1U << 14) | 2U);
	put(static_cast<uint32_t>(addr & 0xFFFFFFFFULL));
	put(static_cast<uint32_t>((addr >> 32) & 0xFFFFULL));
	put(val);
}

static void emitSemWait(std::vector<uint32_t> &ring, uint32_t &off, uint32_t sz, uint64_t addr, uint32_t val) {
	auto put = [&](uint32_t w) {
		ring[(off & (sz - 1)) / 4] = w;
		off = (off + 4) & (sz - 1);
	};
	// ty=0, op=0x1C (MI_SEMAPHORE_WAIT), len=4 (dwords-2=2)
	put((0x1CU << 23) | 2U);
	put(val);
	put(static_cast<uint32_t>(addr & 0xFFFFFFFFULL));
	put(static_cast<uint32_t>((addr >> 32) & 0xFFFFULL));
}

static void emitNoop(std::vector<uint32_t> &ring, uint32_t &off, uint32_t sz) {
	ring[(off & (sz - 1)) / 4] = 0U;
	off = (off + 4) & (sz - 1);
}

int main() {
	const uint32_t sz = 0x4000;
	std::vector<uint32_t> ringChrome(sz / 4, 0), ringWS(sz / 4, 0);
	const uint64_t rcsAddr = kStampBase + 0 * 64;
	const uint64_t bcsAddr = kStampBase + 2 * 64;

	// 1. Same-context back-to-back pipelining (Chrome submits 100, 101, 102, 103)
	int16_t chIdx = -1, wsIdx = -1;
	uint32_t chSent = 0, wsSent = 0;
	uint32_t chOff = 0, wsOff = 0;
	uint32_t hwSlot = 99;

	// Chrome seg 0: waits on 99 (already done), writes 100
	uint32_t f0 = chOff;
	emitSemWait(ringChrome, chOff, sz, rcsAddr, 99);
	emitPipeControlWrite(ringChrome, chOff, sz, rcsAddr, 100);
	auto s0 = scanSegment(ringChrome.data(), sz, f0, chOff, rcsAddr);
	assert(s0.parseOk && s0.hasWait && s0.waitVal == 99 && s0.hasWrite && s0.lastWriteVal == 100);
	assert(static_cast<int32_t>(hwSlot - s0.waitVal) >= 0); // ready in HW
	assert(updateOwnSent(chIdx, chSent, 0, s0));
	assert(chIdx == 0 && chSent == 100);

	// Chrome seg 1: waits on 100 (NOT in hwSlot=99 yet, but written by Chrome itself!)
	uint32_t f1 = chOff;
	emitSemWait(ringChrome, chOff, sz, rcsAddr, 100);
	emitPipeControlWrite(ringChrome, chOff, sz, rcsAddr, 101);
	auto s1 = scanSegment(ringChrome.data(), sz, f1, chOff, rcsAddr);
	assert(s1.parseOk && s1.hasWait && s1.waitVal == 100 && s1.hasWrite && s1.lastWriteVal == 101);
	assert(static_cast<int32_t>(hwSlot - s1.waitVal) < 0);
	assert(canSelfBypass(true, true, chIdx, chSent, 0, s1.waitVal));   // Fast ON -> bypass!
	assert(!canSelfBypass(false, true, chIdx, chSent, 0, s1.waitVal)); // Kill-switch -> hold!
	assert(!canSelfBypass(true, false, chIdx, chSent, 0, s1.waitVal)); // Not enabled -> hold!
	assert(updateOwnSent(chIdx, chSent, 0, s1));
	assert(chSent == 101);

	// 2. Cross-context WindowServer waits on 101 (written by Chrome, NOT WindowServer -> MUST HOLD!)
	uint32_t wf0 = wsOff;
	emitSemWait(ringWS, wsOff, sz, rcsAddr, 101);
	emitPipeControlWrite(ringWS, wsOff, sz, rcsAddr, 102);
	auto ws0 = scanSegment(ringWS.data(), sz, wf0, wsOff, rcsAddr);
	assert(ws0.parseOk && ws0.hasWait && ws0.waitVal == 101 && ws0.hasWrite && ws0.lastWriteVal == 102);
	assert(!canSelfBypass(true, true, wsIdx, wsSent, 0, ws0.waitVal)); // WS has no ownSent -> MUST HOLD!

	// 3. Chrome now submits 103 waiting on 102 (written by WindowServer -> Chrome MUST HOLD too!)
	uint32_t f2 = chOff;
	emitSemWait(ringChrome, chOff, sz, rcsAddr, 102);
	emitPipeControlWrite(ringChrome, chOff, sz, rcsAddr, 103);
	auto s2 = scanSegment(ringChrome.data(), sz, f2, chOff, rcsAddr);
	assert(!canSelfBypass(true, true, chIdx, chSent, 0, s2.waitVal)); // chSent=101 < 102 -> MUST HOLD!

	// 4. Multi-segment pump coalescing: WS appended seg1 (waits 102 -> writes 103) while held
	uint32_t wf1 = wsOff;
	emitSemWait(ringWS, wsOff, sz, rcsAddr, 102);
	emitPipeControlWrite(ringWS, wsOff, sz, rcsAddr, 103);
	auto ws1 = scanSegment(ringWS.data(), sz, wf1, wsOff, rcsAddr);
	// When hwSlot reaches 101, pump accepts ws0 -> updates simulated ownSent to 102 -> ws1 immediately self-bypasses!
	int16_t simIdx = wsIdx;
	uint32_t simSent = wsSent;
	hwSlot = 101;
	assert(static_cast<int32_t>(hwSlot - ws0.waitVal) >= 0);
	assert(updateOwnSent(simIdx, simSent, 0, ws0));
	assert(canSelfBypass(true, true, simIdx, simSent, 0, ws1.waitVal)); // Coalesced in 1 pump!
	assert(updateOwnSent(simIdx, simSent, 0, ws1));
	assert(simSent == 103);

	// 5. Ring wrap-around & BCS MI_FLUSH_DW (RING_TAIL is QWORD-aligned on Gen12)
	uint32_t bOff = sz - 16;
	uint32_t bf0 = bOff;
	emitSemWait(ringWS, bOff, sz, bcsAddr, 0xFFFFFFFEU);
	emitNoop(ringWS, bOff, sz);
	emitNoop(ringWS, bOff, sz);
	emitFlushDwWrite(ringWS, bOff, sz, bcsAddr, 0xFFFFFFFFU);
	auto bs0 = scanSegment(ringWS.data(), sz, bf0, bOff, bcsAddr);
	assert(bs0.parseOk && bs0.hasWait && bs0.waitVal == 0xFFFFFFFEU && bs0.hasWrite && bs0.lastWriteVal == 0xFFFFFFFFU);
	int16_t bIdx = -1;
	uint32_t bSent = 0;
	assert(updateOwnSent(bIdx, bSent, 2, bs0));
	// uint32_t wrap-around: 0x00000000 is ahead of 0xFFFFFFFF, while 0xFFFFFFFF == 0xFFFFFFFF
	assert(canSelfBypass(true, true, bIdx, bSent, 2, 0xFFFFFFFFU));
	assert(!canSelfBypass(true, true, bIdx, bSent, 2, 0x00000000U));
	// Next segment writes 0x00000000, wait on 0x00000000 passes, wait on 0x00000001 holds
	bSent = 0x00000000U;
	assert(canSelfBypass(true, true, bIdx, bSent, 2, 0xFFFFFFFFU));
	assert(canSelfBypass(true, true, bIdx, bSent, 2, 0x00000000U));
	assert(!canSelfBypass(true, true, bIdx, bSent, 2, 0x00000001U));

	// 6. Same-segment write-before-wait does NOT trigger hold
	uint32_t swOff = 0x100;
	uint32_t swf = swOff;
	emitPipeControlWrite(ringChrome, swOff, sz, rcsAddr, 200);
	emitSemWait(ringChrome, swOff, sz, rcsAddr, 200);
	auto sw = scanSegment(ringChrome.data(), sz, swf, swOff, rcsAddr);
	assert(sw.parseOk && !sw.hasWait && sw.hasWrite && sw.lastWriteVal == 200);

	// 7. Unknown opcode / malformed ring conservatively invalidates ownSent
	uint32_t badOff = 0x200;
	ringChrome[badOff / 4] = (5U << 29); // invalid command type
	auto bad = scanSegment(ringChrome.data(), sz, badOff, badOff + 8, rcsAddr);
	assert(!bad.parseOk);
	assert(!updateOwnSent(chIdx, chSent, 0, bad));
	assert(chIdx == -1 && chSent == 0);

	// 8. Reset/clearOwnSent and waitMaskBit bounds
	chIdx = 0; chSent = 500;
	clearOwnSent(chIdx, chSent);
	assert(chIdx == -1 && chSent == 0);
	assert(waitMaskBit(0) == 1ULL);
	assert(waitMaskBit(2) == 4ULL);
	assert(waitMaskBit(-1) == 0ULL);
	assert(waitMaskBit(64) == 0ULL);

	std::puts("PASS test_v8h_fast: self-pipelining, cross-context hold, pump coalescing, wrap-around, malformed fallback");
	return 0;
}
