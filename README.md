# XeGuC

**Intel GuC firmware 70 for the Gen12 Xe-LP iGPU on macOS** · [Português](README.pt-BR.md)

On an Alder Lake / Raptor Lake laptop, the iGPU runs on macOS through [WhateverXe](https://github.com/b00t0x/WhateverXe) and Apple's `AppleIntelTGLGraphics` driver. That driver can let the GPU's GuC microcontroller schedule the work (Apple's "scheduler 4"), but it only knows the GuC 33 firmware it was built with, and on these GPUs that path fails to load ("GUC Binary Load Failure"). So the usual setup forces the host scheduler with `-disablegfxfirmware`.

XeGuC is a [Lilu](https://github.com/acidanthera/Lilu) plugin that makes the firmware path work with Intel's current GuC 70 firmware (the one Linux uses on these GPUs): it loads GuC 70 in place of Apple's blob and speaks the GuC 70 interface in place of the old one. That covers the additional data structures, the CT buffers, context registration and submission, engine reset and recovery, sleep and wake. With GuC 70 the firmware also takes over GPU frequency (SLPC) and RC6, as on Linux and Windows.

| What | Result (i5-13450HX, UHD 0xA78B) |
|---|---|
| Scheduling | GuC firmware (Apple's scheduler 4) instead of the host scheduler |
| GPU frequency | SLPC (by the firmware), 300-1450 MHz |
| RC6 | by the firmware (GuC RC6), ~90% at idle |
| Media power gating | on (`0xA210 = 0x7FFFE`, `0xA0C4 = 0x19`): media, media sampler and video boxes; render is not gated (with it, one RCS engine failure in 30 min). Without it the GT stayed at 1200 MHz |
| Metal, video (Safari 4K, Chrome), sleep/wake | working |

> **Warning:** XeGuC patches `AppleIntelTGLGraphics` **16.0.0** (installed by the WhateverXe Graphics package 0.4.4) at fixed offsets. It was tested on **one machine**: i5-13450HX (Raptor Lake UHD, device 0xA78B), **macOS 26.7.3 (25G342)**. Every patch site is checked byte for byte first, but a mismatch still leaves the driver in firmware mode without a usable GuC, which panics at boot. Keep a rescue USB at hand. To go back, add `-disablegfxfirmware` to the boot-args (XeGuC then stays off by itself).

## Requirements

- Lilu 1.6.4 or newer.
- WhateverXe **with XeGuC support**: it enters firmware mode when it sees XeGuC (`XeGuC` property at the IORegistry root). The official WhateverXe does not do this yet; use the build from [rodgod-rr/WhateverXe](https://github.com/rodgod-rr/WhateverXe) (branch `g15-guc70`).
- WhateverXe Graphics package 0.4.4 (`/Library/Extensions/AppleIntelTGLGraphics.kext` 16.0.0).
- `-disablegfxfirmware` **removed** from the boot-args.

## Install

1. Copy `XeGuC.kext` and `XeGuCFirmware.kext` to `EFI/OC/Kexts`.
2. In `config.plist` → `Kernel` → `Add`, after Lilu and WhateverXe: `XeGuC.kext`, then `XeGuCFirmware.kext` (ProperTree's "OC Snapshot" adds them).
3. Remove `-disablegfxfirmware` from the boot-args and reboot.

Check:

```
ioreg -l -d1 -w0 -p IOService | grep -o -E '"(XeGuC|G15XeGuCSeen|G15Guc70)" = [^,]{0,50}'
sysctl debug.g15g70slpc_info debug.g15pg_info
```

Expected: `"XeGuC" = "Swapped70 70.49.5 (wait 0 ms)"`, `"G15XeGuCSeen" = Yes`, `"G15Guc70" = "External"`, SLPC `RUNNING`.

## Boot-args

None are needed. Switches:

| Boot-arg | Effect |
|---|---|
| `-xegucoff` | XeGuC does not start; also add `-disablegfxfirmware`, or the driver tries Apple's GuC 33 and panics |
| `-xeguc-noslpc` | GPU frequency by the driver instead of the GuC |
| `-xeguc-nogucrc` | RC6 by the driver instead of the GuC |
| `-xeguc-nopg` | no power gating write (`0xA210` stays as the driver left it, 0 here) |
| `-xeguc-ccs` | **debug only, do not use:** keeps Apple's compute engine (CCS) on. XeGuC submits only RCS, VCS, VECS and BCS to the GuC; the first compute job on the CCS panics at login ("classe invalida"). By default the CCS is off: on Gen12 (Xe-LP) it is a second context of the render engine, and RCS + CCS hang together |
| `-xeguc-finwait` | wait (up to 500 µs) for the previous render context to close before a new submission |
| `-xegucnochk` | no panic with the state of each part when firmware mode did not arm |
| `-xeguc-no-fastv8h` | turns off fastv8h (own-stamp pass-through and wake on GPU completion; one Lilu route) |
| `-xeguc-no-e7htfix` | turns off the recovery fix for a context hung at `RING_HEAD == RING_TAIL` |
| `-xeguc-no-c000fix` | the watchdog panics on the first non-READY `GUC_STATUS` read, without the forcewake confirmation |

The diagnostic switches of the original development (`-wex-g15-guc70-*`) still work; see `src/kern_guc70.cpp`.

## Status values (`XeGuC` property)

| Value | Meaning |
|---|---|
| `Loaded` → `Armed` | started; driver found and checked |
| `Swapped70 70.x.y (wait N ms)` | GuC 70 loaded in place of Apple's GuC 33 |
| `FwMissing` | XeGuCFirmware.kext not loaded |
| `FwBadCss`, `FwBadSizes`, `FwNotV70` | firmware file not usable |
| `TglSitesMismatch`, `SitesMismatch`, `BlobNotV33` | another `AppleIntelTGLGraphics` version |
| `Off (-disablegfxfirmware)` | off: host scheduler |

## Build

```
DEPS=/path/to/deps bash build.sh
```

`DEPS` holds [MacKernelSDK](https://github.com/acidanthera/MacKernelSDK) and a `Lilu.kext` build. The output goes to `build/`.

## Firmware

`firmware/tgl_guc_70.bin` is Intel's file from [linux-firmware](https://git.kernel.org/pub/scm/linux/kernel/git/firmware/linux-firmware.git) (`i915/tgl_guc_70.bin`), redistributed unmodified under [LICENSE.i915](firmware/LICENSE.i915); see [WHENCE](firmware/WHENCE). XeGuC itself contains no firmware.

## License

XeGuC: MIT (see [LICENSE](LICENSE)). The GuC interface follows the Linux i915/xe drivers (MIT). The firmware is Intel's ([LICENSE.i915](firmware/LICENSE.i915)).
