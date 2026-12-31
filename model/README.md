# 把 ak3223-v100 接入 QEMU 11.0.0

模型文件职责：

| 文件 | 放到 | 说明 |
| --- | --- | --- |
| `ak3223_v100.c` | `qemu/hw/arm/` | 机器模型（系统 RAM、LCD/触摸、按键与灯、NAND FTL、RTC、音频/视频 HLE 等） |
| `minimp3.h` | `qemu/hw/arm/` | 模型 `#include "minimp3.h"` 使用（header-only，public domain） |
| `glibc_c23_compat.c` | `qemu/hw/arm/` | glibc 2.38+ 的 `__isoc23_*` 转发层，老服务器 glibc 下也能编译链接 |

## 1. `qemu/hw/arm/meson.build` 末尾追加

```meson
# --- ak3223-v100 overlay ---
arm_ss.add(when: 'CONFIG_AK3223_V100', if_true: files('ak3223_v100.c'))
# glibc 2.38+ 的 __isoc23_* 转发层（兼容老服务器 glibc）
arm_ss.add(files('glibc_c23_compat.c'))
# AMR-NB 解码库：原构建机为 /home/user/amrnb-dec/build/libamrnb_dec.a，
# 其他环境用系统 libopencore-amrnb-dev（导出相同的 Decoder_Interface_* 符号）。
amrnb_dec = '/usr/lib/x86_64-linux-gnu/libopencore-amrnb.a'
if run_command('test', '-f', amrnb_dec, check: false).returncode() != 0
  amrnb_dec = '/home/user/amrnb-dec/build/libamrnb_dec.a'
endif
emulator_link_args += [amrnb_dec]
```

## 2. `qemu/hw/arm/Kconfig` 末尾追加

```
# --- ak3223-v100 overlay ---
config AK3223_V100
    bool
    default y
    depends on TCG && ARM
    select ARM_TIMER
    select SERIAL
```

## 3. 依赖

- QEMU 11.0.0 常规构建依赖（ninja、glib、pixman 等）
- AMR-NB 解码：`libopencore-amrnb-dev`（提供 `libopencore-amrnb.a`），或自备静态库放到上面的路径
- 运行时前端还需要：`ffmpeg`（视频/音频转码）、`libviddec.so` / `libjpgenc.so` 等包内库，以及解密固件 `firmware/V100U6.1.dec.bin`、`firmware/V100RU6.1.dec.bin`、NAND 镜像（可由 `frontend/build_nand.py` 重建）

## 4. 编译

```bash
mkdir build && cd build
../configure --target-list=arm-softmmu --disable-docs --disable-werror
ninja qemu-system-arm
```
