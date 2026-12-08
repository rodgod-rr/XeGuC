// Host-testable recovery policy for XeGuC g15E7Full():
// 1) Detect hung engines even when hardware RING_HEAD == RING_TAIL (e.g. stuck on trailing PIPE_CONTROL / POCS)
// 2) Match the active hung context on that engine without false-matching healthy idle engines' stale RING_START
// 3) Decide when a hung/banned context must be hard-discarded (complete own stamps + clean LRC reset to HEAD==TAIL)
//    rather than re-submitted into an infinite ENGINE_FAILURE loop.
#ifndef XEGUC_KERN_E7_RECOVERY_POLICY_HPP
#define XEGUC_KERN_E7_RECOVERY_POLICY_HPP

#include <stdint.h>

namespace XEGUCE7Recovery {

enum class ContextAction : uint8_t {
	SkipNotAlive = 0,
	NormalRequeue = 1,
	BanSkipRequeue = 2,
	HardDiscardHeadEqTail = 3,
	HardDiscardBannedGuilty = 4,
	BanLegacyDiscard = 5,
};

struct EngineSnap {
	bool enabled = false;
	uint32_t head = 0;      // RING_HEAD & 0x1FFFFC
	uint32_t tail = 0;      // RING_TAIL & 0x1FFFF8
	uint32_t ccid = 0;      // RING_START & ~0xFFF
	uint32_t ringCtrl = 0;  // RING_CTL (bit 0 = ring enabled)
	uint32_t resetCtrl = 0; // RESET_CTL (bit 0 = REQUEST_RESET, bit 1 = READY_TO_RESET, bit 2 = CAT_ERROR)
	bool idleMissed = false;
};

// True when RESET_CTL shows an unresolved reset request / CAT error, or STOP_RING failed to reach MODE_IDLE.
inline bool engineShowsResetStall(const EngineSnap &s) {
	const bool reqNotReady = (s.resetCtrl & 1U) != 0 && (s.resetCtrl & 2U) == 0;
	const bool catError = (s.resetCtrl & 4U) != 0;
	return reqNotReady || catError || s.idleMissed;
}

// Determine whether engine `s` should be marked hung in g15E7Full().
// - wantBit: explicit engine failure bit (want & (1U << j))
// - wantAll: generic timeout/watchdog request (want & 0x10)
inline bool isEngineHung(bool fixOn, const EngineSnap &s, bool wantBit, bool wantAll) {
	if (!s.enabled) return false;
	if (wantBit) return true;
	if (!wantAll) return false;
	if (s.head != s.tail) return true;
	if (!fixOn) return false;
	return (s.ringCtrl & 1U) != 0 && engineShowsResetStall(s);
}

// Determine whether `s.ccid` represents a live/hung context currently on engine `s`.
// Preserves original behavior when head != tail (innocent running contexts resume from live head),
// and when fixOn is enabled also matches head == tail ONLY when the engine is actively hung with ring enabled
// (either explicitly flagged via wantBit or showing RESET_CTL/MODE_IDLE stall), avoiding stale idle ccids.
inline bool hasActiveHangContext(bool fixOn, const EngineSnap &s, bool wantBit, bool engineHung) {
	if (!s.enabled || !s.ccid) return false;
	if (s.head != s.tail) return true;
	if (!fixOn || !engineHung) return false;
	if ((s.ringCtrl & 1U) == 0) return false;
	return wantBit || engineShowsResetStall(s);
}

// Decide Phase 1 action for a context during g15E7Full().
// - fixOn: false disables the HEAD==TAIL and banned-guilty hard-discard paths (exact legacy behavior).
// - alive: g15E7Alive(&e)
// - guilty: g15E7G[i] & 1
// - running: g15E7G[i] & 2
// - hwHeadEqTail: running && (snap[eng].head == snap[eng].tail)
// - banned: g15E8IsBanned(&e) (always false for WindowServer)
// - v8SkipOn: g15V8()
inline ContextAction chooseResetAction(
	bool fixOn,
	bool alive,
	bool guilty,
	bool running,
	bool hwHeadEqTail,
	bool banned,
	bool v8SkipOn) {
	if (!alive) return ContextAction::SkipNotAlive;
	if (banned && !v8SkipOn) return ContextAction::BanLegacyDiscard;
	if (fixOn && banned && guilty) return ContextAction::HardDiscardBannedGuilty;
	if (fixOn && running && guilty && hwHeadEqTail) return ContextAction::HardDiscardHeadEqTail;
	if (banned) return ContextAction::BanSkipRequeue;
	return ContextAction::NormalRequeue;
}

} // namespace XEGUCE7Recovery

#endif // XEGUC_KERN_E7_RECOVERY_POLICY_HPP
