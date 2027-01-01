# 好记星 V100（AK3223）6.1 固件地图 · 静态速查

> 给后来人（或下一次会话）看的"去哪查"清单：地址都经反汇编/运行期 dump 核对过。
> 事件与修复过程看 `HANDOVER.md`；这里只记"结构在哪、字段什么意思"。
> 固件：`firmware/V100U6.1.dec.bin`（md5 `6d44636e30784ef7c685b51b6693c520`，3MB），
> 装载基址 `0x30000000`，文件头 `0x24`：`off = VA - 0x30000000 + 0x24`；
> 复位后 PC = `0x30000024`。资源镜像 `V100RU6.1.dec.bin`。

## 1. 内存分区与关键常量

| 项 | 值 |
|---|---|
| 系统 RAM | `0x30000000-0x33FFFFFF`（64MB：固件、堆、栈） |
| LCD 帧缓冲 | `0x3068B9B0`（6.1；4.0 为 `0x302D06E8`），竖屏 240x320 RGB888 = 230400B |
| LCD 方向寄存器 | 命令端口 `idx=3`：`0xD000` 竖屏 / `0xD028` 横屏 320x240（模型 `g_lcd_dir_cfg`，`ak_orient_sync()` 跟随） |
| 触摸校准系数块 | `0x306DFFB4`（32B；`k[0x18]==0` 时固件不换算） |
| 全局设置块 | `0x30340F80`（字面量见 `0x3003838C` 等） |
| 窗口管理器控制块指针 | `*(u32)0x300040E0 = 0x302AF9E4` |
| MP3 窗口全局块 | `0x302B0704` |
| 屏保/背光状态块 | `0x303445E0` |
| 按键灯设置字节 | `0x303424AF`（0~5 档：0/5/10/30/60 秒、永远），时长表 `0x30246F4C` |

## 2. 设置块 `0x30340F80`（MP3 菜单两项）

| 偏移 | 地址 | 含义 | 切换代码 |
|---|---|---|---|
| `+0xA5` | `0x30341025` | 退出时停止（0/1） | 菜单项 0：`0x3003A368`，读原值取反写回 |
| `+0xA9` | `0x30341029` | 屏幕保护（0/1） | 菜单项 1：`0x3003A3C8`，切值并调 `0x3013FBEC`（关）或 `0x3013FC08(0x3C)`（开，60s） |

- MP3 菜单构建：`0x30038104`（读设置位在 `0x30038210`/`0x30038238`）。
- 菜单字符串（GBK）：退出时停止 `0x3003836C`，屏幕保护 `0x30038378`，退出 `0x30038384`。
- 窗口过程 `0x30039028` 的消息 `0x10`（关闭）分支（`0x3003A608`/`0x3003A658`）：
  - 先看 `[0x302B0704+0x24]`（`0x302B0728`，当前播放文件指针）是否为 0；
  - 非 0 且 `+0xA5==1` → 清 `[+0x24]`、`0x300093FC(wnd,1)`、`0x30032758`（停止播放）；
  - `+0xA5==0` → 只关窗口（`0x30002CC4`/`0x300030E0`），若 `+0xA9==1` 再调 `0x3013FBEC`，**不调任何停止/暂停接口**，底层播放任务继续喂流。

## 3. 窗口管理器（判断"哪个窗口在前台"）

沿指针链走（模型 `ak_mp3_wnd_is_front()` 同此逻辑）：

```
g    = *(u32)0x300040E0          // 0x302AF9E4 窗口管理器
act  = *(u32)(g + 0x14)          // 当前活动窗口实例（打开 MP3 时 0x307946B0，退出后换别的）
desc = *(u32)(act + 0x20)        // 窗口描述符（MP3=0x3078202C）
proc = *(u32)(desc + 0x5C)       // 窗口过程（MP3=0x30039028）
ttl  = *(u32)(desc + 0x60)       // 标题 C 字符串（MP3=0x0033504D "MP3"）
```

- `g + 0xC` 也曾用于取活动窗口（`0x302AF9F0`）；`g + 0x14` 在 MP3 开关时切换更可靠。
- MP3 窗口存在标志：`0x302B0724`（`0x302B0704+0x20`，`0x3003AAAC` 判它）。
- 窗口关闭消息处理函数常被误认：`0x300092CC`/`0x30008D2C` 是别的用途；关闭路径在 `0x30002CC4`/`0x300030E0`。

## 4. 屏幕保护 / 背光 / 按键灯（GPIO）

- 屏保状态块 `0x303445E0`：`+0x10` 背光关闭标志，`+0x14` 屏保使能，`+0x2C` 按键灯倒计时。
- 定时器：`0x3013FBEC` 清 `[+0x14]=0` 并写 `0x1E` 到 `[0x3013F3C8]`；`0x3013FC08(r0)` 置 `[+0x14]=1`、写 `max(r0,0x1E)` 并调 `0x3015A508`/`0x3015C1C8`。
- 周期 tick：`0x3013F984`（函数表见 `0x30140B14` 引用），倒计时到 0 → 置 `[+0x10]=1` 并 `0x3015A430(0)`。
- 背光输出 `0x3015A430(r0)`：`0`→`0x3015BA4C(0x12,1)+(0x13,1)`（两脚=1，灭）；`3`→两脚=0（亮）；`1`→(0x12=0,0x13=1)；`2`→(0x12=1,0x13=0)。
  - pin `0x12`/`0x13` = bank0 位 18/19（`ak_bl_latch`）；模型背光渲染：`(1,1)`→12%（近黑残影）、`(0,1)`→55%、`(0,0)`→112%。
- 恢复背光：`0x3013BC78`（SetBootBackLight）按 `[0x3033FF88+8]` 档位（0→(1)、1→(2)、其它→(3)）尾调 `0x3015A430`；触摸等输入刷新空闲计时后走这里并清 `[+0x10]`。
- 按键灯：pin `0x17` = bank0 位 23（输出锁存 `+0x10`）。事件 `0x3013A970` 读设置字节 `0x303424AF` 装载倒计时 `[+0x2C]`，`0x3015A4C4(1)`→`0x3015BA4C(0x17,1)` 点亮；tick 归零灭灯。只有实体键/矩阵键触发，触摸不点灯。

## 5. 音频 / 媒体 HLE 断点（模型侧 `ak_hle_add_bp`）

| 地址 | 语义 |
|---|---|
| `0x3017DAA0` | `Interface_Stop`（停播放/释放流） |
| `0x3017CFE0` | 按类型停止（停止服务内部例程） |
| `0x3017D090` | `Interface_PlayFromOffset`（MP4 恢复播放/重启音频流） |
| `0x3017B1AC` | `Interface_PlayFromFile` |
| `0x3017B808` | 按当前类型停服务（AMR 起播窗口保护） |
| `0x301B5E20` | JPEG 解码入口（宿主 stb 解码图片） |
| `0x3015ACA0` | 固件日志桩（崩溃现场记录） |
| `0x30140C3C` | 致命异常入口（undef/abort） |
| `0x3009D560`/`0x3009D890` | 主动断电调用点 |
| `0x3015BF3C`/`0x3015BF44` | 关机/复位相关断点 |
| `0x300BE35C` | 原生"播放列表下一音节"（词典/成语逐音节直调，需临时栈与关中断窗口） |
| `0x30002B40` | 窗口消息投递入口（矩阵键注入用） |

- 暂停/停止状态字：`[0x302AAF9D]`（`Interface_Pause` 标志）；MP4 播放态 `[0x306E5C30]==4`；AMR 播放忙标志 `[0x306E57A0]`（type 暂态 3 秒收尾）。
- HLE 输出到前端 `HJX_CTLOUT`（=FAST）的文件：`pcm.stream`（头 `PCM_MAGIC 0x00315541`）、`pcm.state`（`seq active preroll`）、`pcm.flow`（消费水位）、`orient.txt`、`keylight.state`、`backlight.state`、`usbwait.txt`、`nandreload.req/.done`、`nandpatch.bin`、`hlv.state`、`avi_win.req`。
- 模型暂停像素启发式（MP3 播放键只切图标不调底层暂停）只在 `ak_mp3_wnd_is_front()` 为真时启用。

## 6. NAND / USB 卷

- NAND 镜像 528MB：4 片 × `0x10000` 页 × 2112B（2048 数据 + 64 OOB）；片 ID 表 `0x3024C6A4`；C: 卷引导扇区物理偏移 `0xC600000`。
- 写回链路（`run.py`）：`Vol` 只改脏页 → `commit()` 同时产 `nandpatch.bin`（`NP01`）与回滚备份 `backups/nand/rollback-*.nr01`（`NR01`）→ 模型 tick 看到 `nandreload.req` 调 `ak_nand_reload()`：有 `NP01` 就只贴这几页（内存 `s->img`），否则整盘重读（mmap 走 `MADV_DONTNEED`）→ 写 `nandreload.done` 回执。
- 回滚：`python3 tools/nand_restore.py <nand.img> <rollback-*.nr01>`（停机或重启服务后执行）。

## 7. 常用排查入口

- 只读看屏：`curl -s http://<host>:<port>/frame -o now.png`；状态 `GET /status`。
- 模型日志：`<实例>/work/qemu.err`（含 `[hle]` `[nand]` `[lcd]` `[haltlog]`）；USB 流水账 `<实例>/work/usb_log.txt`。
- 实验机（不动线上）：`docs-scripts` 同级的 `fdis.py`（capstone 反汇编 `--range`）、ctl 的 `memsave <addr> <len> <file>` / `dump` / `tap` / `pen down|up` / `key` / `shot`。

## 8. 产品信息内嵌视频（`_预置资料`）

- 窗口过程 `0x300bb984`；创建消息（r1=1）分支 `0x300BBA30`：分配 `0x1c` 字节对象、写入播放器函数 `0x30180a30`，并调 `0x300bb70c`（播放启动/重试器）。
- `0x300bb70c` 经 `0x30051a48` 检查路径是否存在；存在才初始化播放列表并经 `0x30124af4` 间接调 `avi_play(0x30180a30, ...)`，随后 `PlayFromBuffer r3=2`（AVI 音轨走既有 MP3 HLE）；不存在则走 `0x300BB8AC` 轮转等待，**根本不会调 `avi_play`**。
- 固件写入的路径串：`0x300bb114` 附近为 `c:\_预置资料\[预置]心有大未来.avi`（目录串 `c:\_预置资料` 另见 `0x300ed124`）。因此线上 NAND 该文件的 LFN 必须是 `[预置]心有大未来.avi`（8.3 短名仍为 `心有大~1.avi`，LFN 校验和 `0xE2`），仅有无前缀名时前缀查找会失败。
- 视频窗口：固件写 LCD 命令端口 `cport idx 0x50..0x53`，值 `x0=11 x1=228 y0=80 y1=233`（矩形 `11,80` 宽 `218` 高 `154`）；blit 模式 `0x26/0x27` 循环送帧。实测素材 `_预置资料\心有大未来.avi`：MPEG-4/Xvid 320x240 25fps 4256 帧（约 2:50）+ MP3 44.1kHz stereo，11,532,932 字节。
- 叠加位置：静态底图图片框外框 x=8..231、y=83..242（3px 边框：灰/黑/白），框内图片内容区 `(11,86)-(228,239)` 恰为 `218x154`。播放器送显矩形 `(11,80,218x154)` 比图片控件内容区高 6px（x 一致）；模型 `hlv_composite()` 按**固件 cport 送显矩形**精确识别产品信息页（`x0==11 && y0==80 && ww==218 && wh==154`）时 `y0+=6` 对齐图片控件内容区（日志 `叠加窗口矩形 x0=11 y0=86 w=218 h=154 (对齐图片控件内容区)`）；MP4 播放器窗口 cport 为 `(13,87)-(225,246)` 即 `(13,87,213x160)`，比固件原生黑框 `(14,74)-(225,231)` 212x158 明显偏下；固件黑底内区实测 `(15,74)-(225,231)` 211x158；真实码流路径 `mvr` 与 `hlv_composite()` 识别该 cport 后统一铺满 `(15,74,211x158)`（日志 `叠加窗口矩形 x0=15 y0=74 w=211 h=158 (对齐 MP4 原生黑框)`），只保留 `x=14/226`、`y=73/232` 的原生 1px 深灰描边，使 mvr 未解出真实帧而由 hlv 顶上时也不错位、不露细黑边。片头素材（`avi1` 等）同样按 `g_vrect` 原样叠加。切窗口时按矩形变化打印一次叠加日志（`logged_x0/y0/ww/wh`）。
- 模型 HLV 帧桥：`hlv_open_now()` 取固件上下文指纹（`0x306e5c34`：w/h/fps/nf/ab/sr），在 `HJX_HLE_DIR/hle-assets/vframes/` 扫 `*.info` 匹配预解码素材（新格式 8 字段 `fps nf w h ab sr fw fh`，帧高宽上限 240x192；旧 5/6 字段素材回落 240x192）；未匹配时先写 `$HJX_CTLOUT/avi_win.req`（`vw vh vfps vnf vab vsr`），前端 `win_vid_export_loop()` 从 NAND 卷导出源 AVI 并 ffmpeg 预解码为 `win_<w>x<h>_<fps>fps_<nf>fr.yuv420/.info`（等比缩放至 ≤240x192 偶数宽高，320x240→240x180）；模型每 400ms 重扫，命中后 `hlv_open_asset()` 按原始起播时刻续播以对齐伴音。合成只在输出端按 `g_vrect`（仅产品信息页矩形按上述 +6 对齐）叠加到帧缓冲副本，不写客户机内存；停止由 `0x3017DAA0`（`Interface_Stop`）/`0x3017CFE0` 断点触发 `hlv_close()`，写 `hlv.state` 通知前端。
- 前端缓存：`win_*.yuv420` 体积随片源（本片约 264MB），长期缓存跨重启复用，**不打入发行包/更新包**。

## 9. 视频输出链路、方向同步与帧缓存（2026-12-31）

- 方向唯一真信号：固件 LCD 命令端口 `cport idx=3` 写 `0xd028` = 横屏 320x240、`0xd000` = 竖屏 240x320。`ak_orient_sync()` 连续 4 拍稳定后置 `ak_orient_land` 并原子写 `orient.txt`；`mvr_fs_land` 进入/退出、`mvr_composite()` 与 `hlv_composite()` 的竖屏叠加护栏均读 `ak_orient_land`，同拍切换，避免「方向已切、叠加未切」的竖条纹错位花屏。`hlv_is_on()` 包含 `mvr_fs_land`，确保高清帧桥未就绪时由 `mvr_composite()` 全屏清黑过渡。
- 全屏映射：固件原生横屏帧缓冲按 320 行宽正立排列（名师讲堂等同理）；`mvr_composite()` 全屏分支按正立写入 320x240（不再 180° 翻转），`fs_sx[320]/fs_sy[240]` 预计算索引，前端 CSS `rotate(-90deg)` 侧置显示、用户逆时针横拿即正立。
- 全屏高清帧桥：`mvr_tick()` 全屏分支在 `mvr.guest_path` 未握手时按上下文模式补做 `vid.req`/`vid.ok`（`C:\` + `ctx+0x298` 文件大小），随后写 `fs_vid.req` 请求 320x240 RGB24 预解码（与源 AVI 及横屏玻璃 1:1，左右不留黑边；历史 310x240 会多留左右各 5px 黑边并横向压缩片源）；`run.py::fs_vid_export_loop()` 写 `FAST/fs_vid.ok`（`gp\tsz\tout_p\trgb_p\tdw\tdh\tnf`）；worker 常开 fd 并以 `st_ino` 检测缓存文件原子替换，按 `ctx+0x78` 帧号 pread 合成。
- 窗口视频框：固件 MP4 播放器外沿深灰 1px 描边 `x=14/226`、`y=73/232`，黑底内区实测 `(15,74)-(225,231)` = 211x158（近似 4:3）。`mvr_set_window_rect()` 与 `hlv_composite()` 的 MP4 cport 分支统一铺满 `(15,74,211x158)`，所有片源（含 352x272 等略窄片源）按框铺满输出，既不按源比例缩进多留约 5px 黑边，也不在黑底内区四周留 1~2px 细黑边；产品信息 cport 仍对齐 `(11,86,218x154)`。`run.py::vid_export_loop()` 的窗口预解码默认/上限同步为 211x158，全屏仍 320x240。片源画面自带的信箱黑边（如 `[预置]心有大未来.avi` 原始 320x240 内画面仅 y=24..199、下黑边 40px，或文档动画帧的黑底）属于视频像素本身，真机同样显示，不做裁剪或拉伸伪造。
- 帧缓存复用：`run.py::_rgb_cache_find()` 查 `work/vidcache/` 下 `<prefix>_<size>_<w>x<h>.rgb`（兼容旧 `<prefix>_<slot>_<w>x<h>.rgb` + 同 slot `FAST/<src>_<slot>.avi` 大小核对），命中完整帧数即直接写 `vid.ok`/`fs_vid.ok`，免 ffmpeg 重解码约 950MB。
- 主动推帧：视频帧推进时模型置 `ak_auto_shot_dirty`，`ak_tick_cb` 同拍 `ak_fb_snapshot` + `ak_shot_publish` 到 `frame.shm`（seqlock）；`hlv.state=1` 时 `run.py::grab_raw()` 直读 shm 免发 `shot` 排队，`/frame` 视频态跳过脏带直发无损 PNG。

## 10. 机身侧面 HOLD 拨动开关（2027-01-01）

- 板级输入：GPIO bank0 `+0x00C`（MMIO `0x20090000 + 0x00C = 0x2009000C`）**bit9 = `0x200`** 为 HOLD 拨动开关电平；高电平=打开锁定，低电平=关闭解锁。与 bit10（电源检测 `HJX_PWRDET`）、bit11（USB/开机键检测）并列，互不混淆。
- 实证：开机 env `HJX_GPIO_IN=0xFFFFF3FF` 会锁屏，正是其中 bit9=1 所致；动态仅置 bit9 即弹出固件真实提示框「  按键屏幕已锁定  」（GBK 串 `0x3024B707`，系统提示表 `0x302A1C44` 的第 2 项），随后触屏与实体键全被固件忽略；清回 0 提示消失、输入恢复。提示框由固件在打开约 5 秒后自行关闭，但锁定态持续。
- 相关固件地址：`Key HOLD\n` 字符串 `0x3013DECC`，处理函数 `0x3013DEA8`（`ldr r1,[pc,#-0x6d8]` 从池 `0x3013D7D8` 取 `0x303445E0`，写 `[r1+8]`）；`Key Power\n` 在 `0x3013DE9C`，`0x3013DE64` 写 `[r1+0xC]`。实际动态输入屏蔽走 `+0x00C bit9` 电平检测，不依赖单独 poke `0x303445E8`。
- 模型接口：`HJX_HOLD=1` 开机即锁定（物理开关位置保持）；ctl `hold 0/1` 实时驱动输入线并原子写 `HJX_CTLOUT/hold.state`（前端只读此文件回显开关，绝不前端拦截输入）；`run.py` `/status` 的 `hold` 字段与 POST `/hold?on=0|1`。

## 11. 固件自动关机、断电巡检与 U 盘卷异常（2027-01-01）

- 断电死等判据：固件 PC `0x3015BB0C` 的 `b 0x3015BB0C` 自跳连续 200 拍（5ms×200=1s）即认为 PMU 已断电；模型写 `HJX_CTLOUT/shutdown.flag` 通知前端。`sd_reported` 锁存保证本次断电只打印 `[pwr]` 并 `ak_logring_dump("shutdown-detect")` 一次（shutdown.flag 持续写供前端巡检），`ak_halt_trace()` 总 dump 上限 3 次，防止 `qemu.err` 被重复 `[haltlog]` 刷爆。
- 前端断电回收：`HJX_V100_FAST=/run/hjx-v100-work`（systemd drop-in），`SHUTDOWN_FLAG` 与模型共用；`power_off()` 先 `SIGCONT` 解除可能的 U 盘冻结，再 `p.terminate()/p.wait(1.5)/p.kill()`，清 `state["proc"]=None`，并调用 `_find_qemu_children()`/`_kill_qemu_children()` 按 `/proc` 父子关系扫净 QEMU；`watch_shutdown()` 1 秒巡检在 `pwr.off` 为真且仍有 QEMU 子进程时补断电。
- U 盘卷异常语义：`run.py::VolError(Exception)` 替换原 `SystemExit`（5 处：引导扇区、截断、卷满、短名、长名）；`_transfer_start()`/`_usb_unplug()` 的 `_freeze(False)` 位于 `finally`，任何异常都不会把 QEMU 留在 `SIGSTOP`；`usb_watch()`/`usb_idle_watch()` 捕 `BaseException` 后继续巡检。
