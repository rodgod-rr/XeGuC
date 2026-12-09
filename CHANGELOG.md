# Changelog

All notable changes to XeGuC. Patch sites are for `AppleIntelTGLGraphics` 16.0.0 (WhateverXe Graphics package 0.4.4);
each one is checked byte for byte before it is used.

## [Unreleased]

## [0.1.1] - 2026-12-09

Reference binaries for macOS 26.7.3 (25G342), tested on an i5-13450HX (UHD 0xA78B). `XeGuCFirmware.kext` is unchanged
(still 0.1.0, same `tgl_guc_70.bin`); only `XeGuC.kext` changes.

### Added
- fastv8h (by moliyu, WhateverXe#294): the v8h serialisation lets a context run straight through when it waits on its own
  earlier stamp (FIFO within one ring), coalesces pump passes, and wakes held work from `signalStampUpdate` (GPU
  completion) instead of only the 1 ms timer. One more Lilu route. Counters in `G15Guc70V8hFast`, route state in
  `G15Guc70SigPatch`; `-xeguc-no-fastv8h` turns it off.

### Fixed
- Step 7 recovery loop when the hung context sits at `RING_HEAD == RING_TAIL` (trailing `PIPE_CONTROL`/POCS, CAT error,
  `ENGINE_FAILURE` 31-32 times, then the "recuperacao em laco" panic) (by moliyu, WhateverXe#294): `RING_CTL` and
  `RESET_CTL` are read before the reset to find the guilty context; it, and an already banned context that is guilty
  again, is discarded instead of being resubmitted. No new Lilu route. Counters in `G15Guc70E7HtFix`;
  `-xeguc-no-e7htfix` turns it off.
- Watchdog false panic "GuC saiu do READY (c000)" (WhateverXe#294, reported by moliyu): `GUC_STATUS` (0xC000) is in the
  FORCEWAKE_GT domain, and read without forcewake it can catch a GuC RC6 transition (UKERNEL 0x01) on a healthy GPU.
  A non-READY raw read is now confirmed with forcewake GT (own bit 8) for up to 20 ms; a confirmed non-READY GuC goes to
  full recovery instead of a panic (panic only with `-wex-g15-guc70-hangpanic`). The 3 s post-wake check uses the same
  confirmation. Counters in `G15GucC000Fix` (transient, confirmed); `-xeguc-no-c000fix` restores the old behaviour.

## [0.1.0] - 2026-12-05

First public version. Reference binaries for macOS 26.7.3 (25G342), tested on an i5-13450HX (UHD 0xA78B).

### Added
- GuC 70 in place of Apple's GuC 33 (firmware from `XeGuCFirmware.kext`, Intel's `tgl_guc_70.bin` 70.49.5).
- GuC 70 interface: ADS (with engine register save/restore and capture lists), CT buffers, context registration and
  submission, completion and interrupts, workarounds, engine reset/recovery, sleep/wake.
- SLPC (GPU frequency by the firmware), GuC RC6 and media power gating (render not gated), on by default.
- No boot-args needed; WhateverXe (with XeGuC support) enters firmware mode when it sees XeGuC.
