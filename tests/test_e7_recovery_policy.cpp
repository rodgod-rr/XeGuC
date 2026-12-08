#include "../src/kern_e7_recovery_policy.hpp"
#include <cassert>
#include <cstdio>

using namespace XEGUCE7Recovery;

int main() {
	// 1. Exact 2026-12-08 14:04 incident snapshot on RCS:
	//    ENGINE_FAILURE on RCS (wantBit=true), RING_START=0x4aca7000, HEAD==TAIL==0x1170,
	//    RING_CTL=0x3001 (enabled), RESET_CTL=0x00000001 (REQUEST_RESET=1, READY_TO_RESET=0).
	EngineSnap rcs1404 {};
	rcs1404.enabled = true;
	rcs1404.head = 0x1170;
	rcs1404.tail = 0x1170;
	rcs1404.ccid = 0x4aca7000;
	rcs1404.ringCtrl = 0x3001;
	rcs1404.resetCtrl = 0x00000001;
	rcs1404.idleMissed = false;

	assert(isEngineHung(true, rcs1404, /*wantBit=*/true, /*wantAll=*/false));
	assert(hasActiveHangContext(true, rcs1404, /*wantBit=*/true, /*engineHung=*/true));
	// With kill-switch (-xeguc-no-e7htfix), reverts to legacy behavior (misses HEAD==TAIL).
	assert(!hasActiveHangContext(false, rcs1404, /*wantBit=*/true, /*engineHung=*/true));

	// Timeout-triggered (wantAll=true, wantBit=false) with RESET_CTL stuck or STOP_RING idleMissed:
	assert(isEngineHung(true, rcs1404, /*wantBit=*/false, /*wantAll=*/true));
	assert(!isEngineHung(false, rcs1404, /*wantBit=*/false, /*wantAll=*/true));

	EngineSnap rcsIdleMiss = rcs1404;
	rcsIdleMiss.resetCtrl = 0;
	rcsIdleMiss.idleMissed = true;
	assert(isEngineHung(true, rcsIdleMiss, false, true));
	assert(hasActiveHangContext(true, rcsIdleMiss, false, true));

	EngineSnap rcsCat = rcs1404;
	rcsCat.resetCtrl = 0x00000004; // CAT_ERROR bit 2
	assert(isEngineHung(true, rcsCat, false, true));
	assert(hasActiveHangContext(true, rcsCat, false, true));

	// 2. Healthy idle engine retaining stale RING_START (HEAD==TAIL, RESET_CTL=0, no idleMiss):
	//    MUST NOT be marked hung or matched on timeout or when another engine failed.
	EngineSnap idleBcs {};
	idleBcs.enabled = true;
	idleBcs.head = 0x2c10;
	idleBcs.tail = 0x2c10;
	idleBcs.ccid = 0x47cab000;
	idleBcs.ringCtrl = 0x3001;
	idleBcs.resetCtrl = 0;
	idleBcs.idleMissed = false;

	assert(!isEngineHung(true, idleBcs, /*wantBit=*/false, /*wantAll=*/true));
	assert(!hasActiveHangContext(true, idleBcs, /*wantBit=*/false, /*engineHung=*/false));
	// Even if READY_TO_RESET (bit 1) is already set alongside REQUEST_RESET (bit 0), not a reset stall:
	EngineSnap readyToReset = idleBcs;
	readyToReset.resetCtrl = 0x00000003;
	assert(!engineShowsResetStall(readyToReset));
	assert(!isEngineHung(true, readyToReset, false, true));
	assert(!hasActiveHangContext(true, readyToReset, false, false));

	// Ring disabled (RING_CTL bit 0 == 0): MUST NOT match HEAD==TAIL even on wantBit.
	EngineSnap disabledRing = rcs1404;
	disabledRing.ringCtrl = 0x3000;
	assert(!hasActiveHangContext(true, disabledRing, true, true));

	// Disabled engine or zero ccid: MUST NOT match.
	EngineSnap disabledEng = rcs1404;
	disabledEng.enabled = false;
	assert(!isEngineHung(true, disabledEng, true, true));
	assert(!hasActiveHangContext(true, disabledEng, true, true));
	EngineSnap zeroCcid = rcs1404;
	zeroCcid.ccid = 0;
	assert(!hasActiveHangContext(true, zeroCcid, true, true));

	// 3. Normal running engine (HEAD != TAIL): innocent context on non-hung engine still matches as running
	//    so it resumes from live hardware head (preserving legacy behavior).
	EngineSnap normalRun {};
	normalRun.enabled = true;
	normalRun.head = 0x1000;
	normalRun.tail = 0x1180;
	normalRun.ccid = 0x48000000;
	normalRun.ringCtrl = 0x3001;
	assert(hasActiveHangContext(true, normalRun, false, false));
	assert(hasActiveHangContext(false, normalRun, false, false));

	// 4. Phase 1 action selection:
	// 4a. Dead/dying context -> SkipNotAlive regardless of flags.
	assert(chooseResetAction(true, /*alive=*/false, true, true, true, true, true) == ContextAction::SkipNotAlive);

	// 4b. 14:04 Chrome ctx 63: alive, guilty, running, HEAD==TAIL, not banned -> HardDiscardHeadEqTail.
	assert(chooseResetAction(true, true, /*guilty=*/true, /*running=*/true, /*hwHeadEqTail=*/true, /*banned=*/false, true) ==
	       ContextAction::HardDiscardHeadEqTail);
	// With kill-switch off -> legacy NormalRequeue.
	assert(chooseResetAction(false, true, true, true, true, false, true) == ContextAction::NormalRequeue);

	// 4c. First-time banned bystander (e.g. UURemote banned, NOT guilty on this reset) -> preserves v8Skip!
	assert(chooseResetAction(true, true, /*guilty=*/false, false, false, /*banned=*/true, /*v8SkipOn=*/true) ==
	       ContextAction::BanSkipRequeue);
	// Without v8Skip -> legacy BanLegacyDiscard.
	assert(chooseResetAction(true, true, false, false, false, true, /*v8SkipOn=*/false) ==
	       ContextAction::BanLegacyDiscard);

	// 4d. Already-banned task STILL causing guilty hang (even when HEAD != TAIL) -> HardDiscardBannedGuilty!
	assert(chooseResetAction(true, true, /*guilty=*/true, /*running=*/true, /*hwHeadEqTail=*/false, /*banned=*/true, true) ==
	       ContextAction::HardDiscardBannedGuilty);
	assert(chooseResetAction(true, true, /*guilty=*/true, /*running=*/false, /*hwHeadEqTail=*/false, /*banned=*/true, true) ==
	       ContextAction::HardDiscardBannedGuilty);
	// With kill-switch off -> legacy BanSkipRequeue.
	assert(chooseResetAction(false, true, true, true, false, true, true) == ContextAction::BanSkipRequeue);

	// 4e. WindowServer is never banned (banned=false): normal guilty HEAD!=TAIL -> NormalRequeue (beginReset + nop batches).
	assert(chooseResetAction(true, true, /*guilty=*/true, /*running=*/true, /*hwHeadEqTail=*/false, /*banned=*/false, true) ==
	       ContextAction::NormalRequeue);
	// WindowServer innocent bystander -> NormalRequeue.
	assert(chooseResetAction(true, true, false, false, false, false, true) == ContextAction::NormalRequeue);

	std::puts("PASS test_e7_recovery_policy: HEAD==TAIL detection, idle zero-false-positive, banned-guilty hard-discard, WS preservation, kill-switch");
	return 0;
}
