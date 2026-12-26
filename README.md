# 好记星 V100（ak3223）QEMU 全系统模型

2007 年的手持学习机 **好记星 V100**（AK3223 / ARM926EJ-S，Star OS 裸机 RTOS，240×320 电阻触摸屏）的 QEMU 全系统硬件模型。目标是让真实解密固件完整启动，并在不 patch 固件、不伪造 MMIO/FTL 语义的前提下复现真机的开机、触屏、实体键与数据持久化。

基于 **QEMU 11.0.0**，新增机器型号 `-M ak3223-v100`。

## 现状

已经做到的：

- 6.1 固件（`V100U6.1` + `V100RU6.1`）直接开机进桌面
- 触摸校准记录、保存的文件、记事，重启后仍在（NAND FTL 的 spare 块头、卷表、FAT32 都建了模型）
- 电阻屏单点触控：落笔只显示按下态，抬笔才提交；鼠标左键完整映射按下 / 停留 / 拖动 / 抬起
- 全部实体键：开关机（长按 1 秒）、方向键、play / stop / esc、锁屏、上翻下翻，支持按住连按
- `0x20040000` 音频接口块的时间模型（DMA 完成位不再饿死，媒体应用不再原地空转）

还没做到的：

- **声音**。`0x20050000` 那颗音频 DSP 尚未建模：固件上电把微码 + 波表下载进去，由 DSP 自己产生 PCM。已破出它的接口形态与内存映射（见 `docs/排障记录.md` 续一百一十二、续一百一十三），ISA 还没破译。
- 开机铃声在模型里没有被触发（上电后零音频寄存器访问）
- 录音回放会走完 PCM 直通的全部寄存器配方，但送进 DSP 的样点全为 0，说明文件数据没进缓冲

## 目录

```
model/ak3223_v100.c     机器模型（放进 qemu/hw/arm/ 编译）
frontend/run.py         浏览器前端：抓帧、收触摸/按键、控制 QEMU
frontend/build_nand.py  从固件重建可开机 NAND 镜像
frontend/*.patch        两处页级补丁
docs/排障记录.md         完整排障过程（113 节，含全部取证数据）
```

固件、NAND 镜像、编译好的二进制**不入库**，见 [Releases](../../releases)。

## 构建

```bash
git clone https://github.com/qemu/qemu.git -b v11.0.0
cp model/ak3223_v100.c qemu/hw/arm/
# 在 hw/arm/meson.build 里加入 ak3223_v100.c，并注册 machine
ninja -C qemu/build qemu-system-arm
```

## 运行

从 [Releases](../../releases) 下载完整包，解压后：

```bash
python3 run.py            # 或 Windows 下双击 start.cmd
```

浏览器打开提示的地址即可操作。NAND 镜像首次启动时由 `build_nand.py` 从固件现场重建（约 3 秒），所以包里不需要带 553 MB 的镜像。

## 说明

本仓库不含任何固件或受版权保护的资源文件，只包含自研的机器模型、前端脚本与排障记录。使用需要自备合法取得的固件。
