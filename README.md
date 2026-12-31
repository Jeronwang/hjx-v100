# 好记星 V100 学习机（全能冠军Q）QEMU 虚拟机

2007 年的手持学习机 **好记星 V100**（AK3223 / ARM926EJ-S，Star OS 裸机 RTOS，240×320 电阻触摸屏）的 QEMU 全系统硬件模型。目标是让真实解密固件完整启动，并在不 patch 固件、不伪造 MMIO/FTL 语义的前提下复现真机的开机、触屏、实体键、多媒体与数据持久化。

基于 **QEMU 11.0.0**，新增机器型号 `-M ak3223-v100`。

演示页面：http://211.154.22.184:50030/

## 现状

已经做到的：

- 6.1 固件（`V100U6.1` + `V100RU6.1`）直接开机进桌面；自动关机、屏幕保护（60 秒背光压暗、触摸恢复）按固件原生逻辑运行
- 触摸校准记录、保存的文件、记事，重启后仍在（NAND FTL 的 spare 块头、卷表、FAT32 都建了模型）
- 电阻屏单点触控：落笔只显示按下态，抬笔才提交；鼠标/触摸完整映射按下、拖动、抬起
- 全部实体键与前端虚拟按键：开关机（长按 1 秒）、方向键、确认、play / stop、esc、上翻下翻、音量、重启 / USB / U盘；按键灯按固件规则亮灭，充电与连接 USB 时也有原生灯效
- 音频：MP3、视频伴音、词典/成语发音、铃声试听、录音回放可出声（固件音频服务 HLE + 宿主解码）；MP3 菜单「退出时停止」取消勾选后退出窗口仍后台续播
- 图像：资源管理器双击图片由模型按固件软件后备路径的算法解码显示（YUV4:2:0 反量化 + 整数 IDCT，三平面输出，四档尺寸实测正确）
- 视频：MP4 / AVI 播放与全屏走固件原生播放器，不叠加额外视频窗口
- 横屏应用（MP4 全屏、名师讲堂等）：模型跟随固件 LCD 方向寄存器自动切换 240×320 / 320×240，前端同步旋转
- 资源管理器、电子书、词典、成语、名师讲堂、计算器等应用可用
- 连电脑只认「工具页 → U 盘」一个入口；前端提供 U 盘管理面板（浏览 / 上传 / 下载 / 删除 / 新建），拔线时整树写回 FAT32 并生成 `NP01` 页级补丁，模型热贴补丁后运行中的固件立即看到新卷；写回前自动生成 `NR01` 回滚备份
- 浏览器端：无损 PNG / 脏块差分取帧、无损音频流、手机触控与实体键布局

已知限制：

- 浏览器（尤其手机）禁止自动播放，首次需在界面点按一次启用声音；手机切后台/锁屏后音频可能需重新点按恢复
- 公网演示实例目前未加访问鉴权（仅作演示用，不要存放隐私文件）
- 少量多媒体边界情况仍可能触发固件自身异常，遇到花屏/卡死可点「重启」

## 目录

```
model/ak3223_v100.c      机器模型（放进 qemu/hw/arm/ 编译，含外设、LCD、触摸、NAND FTL、音频/视频 HLE）
model/minimp3.h          内置 MP3 解码头（public domain）
model/glibc_c23_compat.c glibc 2.38+ __isoc23_* 兼容转发层（老系统可编译）
model/README.md          模型接入 QEMU 11.0 的编译说明
frontend/run.py          浏览器前端：抓帧、触摸/按键、音频流、U 盘面板、NAND 写回与回滚
frontend/build_nand.py   从固件重建可开机 NAND 镜像
frontend/*.patch         两处页级补丁
frontend/README.txt      运行说明（Windows / WSL）
tools/smoke.py           只读冒烟检查（/status、/frame 非纯色、/usb/status）
tools/nand_restore.py    NR01 回滚备份还原工具（支持 --dry-run）
docs/排障记录.md         早期完整排障过程（142 节，含全部取证数据）
docs/FIRMWARE_MAP.md     6.1 固件地址/结构速查（窗口链、设置位、屏保、音频断点）
docs/HANDOVER.md         2026-12-30/31 更新记录与线上验收
docs/声音重建方案.md     声音 v3 方案与固件服务链分析
```

固件、NAND 镜像、编译好的二进制**不入库**，见 [Releases](../../releases)。

## 构建

```bash
git clone https://github.com/qemu/qemu.git -b v11.0.0
```

把模型接入 QEMU（完整说明见 `model/README.md`）：

1. 将 `model/ak3223_v100.c`、`model/minimp3.h`、`model/glibc_c23_compat.c` 复制到 `qemu/hw/arm/`；
2. 在 `qemu/hw/arm/meson.build` 加入 `ak3223_v100.c`、`glibc_c23_compat.c`，并链接 AMR-NB 静态库（`libopencore-amrnb-dev`）；
3. 在 `qemu/hw/arm/Kconfig` 注册 `config AK3223_V100`（`depends on TCG && ARM`，`select ARM_TIMER`、`SERIAL`）；
4. 常规 `configure` 后 `ninja qemu-system-arm`。

## 运行

从 [Releases](../../releases) 下载完整包，解压后：

```bash
python3 run.py            # 或 Windows 下双击 start.cmd
```

浏览器打开提示的地址即可操作。NAND 镜像首次启动时由 `build_nand.py` 从固件现场重建（约 3 秒），所以包里不需要带 553 MB 的镜像。

冒烟检查与写回回滚：

```bash
python3 tools/smoke.py --url http://127.0.0.1:50030
python3 tools/nand_restore.py nand/v100_nand.bin backups/nand/rollback-<ts>.nr01 --dry-run
```

## 说明

本仓库不含任何固件或受版权保护的资源文件，只包含自研的机器模型、前端脚本、工具与文档。使用需要自备合法取得的固件。
