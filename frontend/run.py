#!/usr/bin/env python3
"""好记星 V100 模拟器 · 前端（真 QEMU 在跑，不是回放）

- 屏幕：真帧缓冲，稳定后抓帧（避免拖动时出现撕裂虚影）
- 鼠标：短按=点按，移动=拖动（手写、滚动条）
- 按键：上翻/下翻/ESC/功能键
用法：
    python3 run.py --port 50030
"""
import argparse
import json
import mmap
import os
import shutil
import signal
import socket
import struct
import subprocess
import sys
import threading
import time
import webbrowser
import zlib
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from urllib.parse import urlparse, parse_qs

HERE = os.path.dirname(os.path.abspath(__file__))
WORK = os.path.join(HERE, "work")
# 抓帧握手文件（ctl.cmd / now.raw / now.ok / orient.txt / keylight.state / backlight.state）放本机 tmpfs：
# 包目录在 WSL 里是 /mnt/d（9p 挂载），实测写 230KB 一帧要 20-40ms、读回还要 10ms，
# QEMU 端写 + Python 端读一进一出就把每次取帧拖到 200ms 上下，按键到画面自然"发木"。
# 这些文件都是运行时瞬时状态，放 /dev/shm 不占持久盘，也不影响 NAND/固件。
FAST = os.environ.get("HJX_V100_FAST") or ("/dev/shm/hjx-v100-work" if os.path.isdir("/dev/shm") else WORK)
try:
    os.makedirs(FAST, exist_ok=True)
except OSError:
    FAST = WORK
CTL = os.path.join(FAST, "ctl.cmd")
NOW_RAW = os.path.join(FAST, "now.raw")
NOW_OK = os.path.join(FAST, "now.ok")
# ---- 共享内存帧通道（P2）：模型把快照发布到 FRAME_SHM，Python 直接读，省文件握手 ----
FRAME_SHM = os.environ.get("HJX_FRAME_SHM") or os.path.join(FAST, "frame.shm")
FRAME_SHM_ON = os.environ.get("HJX_FRAME_SHM", "") != "0"
FRAME_SHM_MAGIC = 0x46584A48        # '<4s' = b'HJXF'
FRAME_SHM_OFF = 4096
FRAME_SHM_BYTES = 320 * 240 * 3
FRAME_SHM_SIZE = FRAME_SHM_OFF + FRAME_SHM_BYTES
# 模型按 LCD 的 +0x10 寄存器写出当前屏方向（"240x320" 竖屏 / "320x240" 横屏）
ORIENT = os.path.join(FAST, "orient.txt")
# 模型除了帧数据，还有几样东西写在 HJX_CTLOUT 里（它只看这同一个目录）：
#   usbwait.txt（引脚 11 轮询速率）、shutdown.flag（固件自己断电等待）、nandreload.req（重读卷）
# 这些必须和 CTL 在同一个目录，否则前端读的是别处的旧文件：
#   - usbwait 读不到 → 进了 U 盘页也不接管存储，文件面板永远不弹
#   - nandreload 写错地方 → 拔线后设备不重读卷，新文件要重启才看得见
USB_WAIT = os.path.join(FAST, "usbwait.txt")
# 机身侧面 HOLD 拨动开关位置：由模型按 bank0 +0x00C bit9 的真实输入电平写出
HOLD_STATE = os.path.join(FAST, "hold.state")
SHUTDOWN_FLAG = os.path.join(FAST, "shutdown.flag")
NAND_RELOAD = os.path.join(FAST, "nandreload.req")
NAND_RELOAD_DONE = os.path.join(FAST, "nandreload.done")
NAND_PATCH = os.path.join(FAST, "nandpatch.bin")
# ---- 音频 PCM 流（模型桥接写入，前端 WebAudio 消费）----
PCM_STREAM = os.path.join(FAST, "pcm.stream")
PCM_STATE = os.path.join(FAST, "pcm.state")
PCM_FLOW = os.path.join(FAST, "pcm.flow")
HLV_STATE = os.path.join(FAST, "hlv.state")
PCM_MAGIC = 0x00315541
# U 盘全流程流水账：控制台窗口一重启输出就没了，事后没法查。
USB_LOG = os.path.join(WORK, "usb_log.txt")


def ulog(msg):
    try:
        with open(USB_LOG, "a", encoding="utf-8") as f:
            f.write("%s %s\n" % (time.strftime("%H:%M:%S"), msg))
    except OSError:
        pass

FW = os.path.join(HERE, "firmware", "V100U6.1.dec.bin")
NAND = os.environ.get("HJX_V100_NAND") or os.path.join(HERE, "nand", "v100_nand.bin")
# 写回前的页级回滚备份（与 NP01 补丁同格式，头标 NR01，内容是改动前的旧页）：
# 默认放在 NAND 目录的上一级 backups/nand/（线上即 /opt/hjx-v100/backups/nand/），
# 只保留最近 NAND_BACKUP_KEEP 份；用 tools/nand_restore.py 可把某一份贴回 NAND。
NAND_BACKUP_DIR = os.environ.get("HJX_NAND_BACKUP_DIR") or os.path.join(
    os.path.dirname(os.path.dirname(os.path.abspath(NAND))), "backups", "nand")
NAND_BACKUP_KEEP = 20
QEMU = os.path.join(HERE, "bin", "qemu-system-arm")

state = {"proc": None}
lock = threading.Lock()
shot_lock = threading.Lock()
qemu_lock = threading.Lock()   # 拉起/重启 QEMU 串行化：防止并发 start_qemu 绕过单实例护栏叠出两个 QEMU

# ---- 按键灯（蓝色）----
# 真机按键灯由固件原生驱动：引脚 0x17 = bank0 输出锁存 +0x10 的 bit23。
# 固件设置“系统设置→个性设置→按键灯光”（0秒/5秒/10秒/30秒/60秒/永远）决定亮灭时长：
# 按键事件 0x3013a970 装载倒计时并点亮 (0x3015a4c4(1)→0x3015ba4c(0x17,1))，
# 定时回调 0x3013f984 倒计时到 0 灭灯；只有实体键/矩阵键触发，触摸屏不点灯。
# 模型不自造计时器，只跟踪固件写出的 GPIO bit23，状态变化时写 HJX_CTLOUT/keylight.state，
# 前端按这个真实硬件灯态把实体键点亮/熄灭。
# 状态文件都在 HJX_CTLOUT（=FAST）里，由模型覆盖写、前端只读：
#   keylight.state   按键灯 0/1（固件 GPIO 引脚 0x17 输出电平）
#   backlight.state  背光引脚 0/1（bank1 +0x100 bit18 = 引脚 0x32）
#   bank0.state / bank1.state  GPIO 输出寄存器原值（仅 /pins 诊断用）
LIGHT_STATE = os.path.join(FAST, "keylight.state")
BACKLIGHT_STATE = os.path.join(FAST, "backlight.state")
BANK0_STATE = os.path.join(FAST, "bank0.state")
BANK1_STATE = os.path.join(FAST, "bank1.state")


def _read_state_int(path, default=0, base=10):
    try:
        with open(path) as f:
            return int(f.read().strip(), base)
    except (OSError, ValueError):
        return default


def light_on():
    """读模型按固件 GPIO 引脚 0x17 输出的键盘灯状态（1=亮 0=灭），文件不存在按灭处理。"""
    return 1 if _read_state_int(LIGHT_STATE, 0) else 0


def backlight_on():
    """读模型写的背光状态文件（0/1），不再解析 GPIO 全量日志。"""
    return 1 if _read_state_int(BACKLIGHT_STATE, 0) else 0


def cur_dims():
    """当前屏方向。读模型写的 orient.txt，读不到就按竖屏 240x320。"""
    try:
        with open(ORIENT) as f:
            w, h = f.read().strip().split("x")
            w, h = int(w), int(h)
            if w * h == 240 * 320:
                return w, h
    except Exception:
        pass
    return 240, 320


_PNG_TLS = threading.local()


def png_from_raw(raw, w=240, h=320):
    stride = w * 3
    # 线程局部可复用缓冲：避免每帧分配 h 个临时 bytes 再 join（全屏 320x240 时开销明显）
    need = (stride + 1) * h
    buf = getattr(_PNG_TLS, "buf", None)
    if buf is None or len(buf) != need:
        buf = bytearray(need)
        _PNG_TLS.buf = buf
    src = memoryview(raw)
    for y in range(h):
        o = y * (stride + 1)
        buf[o] = 0
        buf[o + 1:o + 1 + stride] = src[y * stride:(y + 1) * stride]

    def chunk(tag, data):
        c = struct.pack(">I", len(data)) + tag + data
        return c + struct.pack(">I", zlib.crc32(tag + data) & 0xFFFFFFFF)

    ihdr = struct.pack(">IIBBBBB", w, h, 8, 2, 0, 0, 0)
    return (b"\x89PNG\r\n\x1a\n" + chunk(b"IHDR", ihdr)
            + chunk(b"IDAT", zlib.compress(buf, 1)) + chunk(b"IEND", b""))


def bmp_from_raw(raw, w=240, h=320):
    """24 位自顶向下无压缩 BMP（用 C 速度切片把 RGB 重排为 BGR，省去 ~10ms 的 zlib PNG 压缩和浏览器解压）。"""
    row_bytes = w * 3
    pad = (4 - row_bytes % 4) % 4
    row_out = row_bytes + pad
    hdr = b"BM" + struct.pack("<IHHI", 54 + row_out * h, 0, 0, 54)
    info = struct.pack("<IiiHHIIiiII", 40, w, -h, 1, 24, 0, row_out * h, 2835, 2835, 0, 0)
    out = bytearray(54 + row_out * h)
    out[0:14] = hdr
    out[14:54] = info
    if pad == 0:
        out[54::3] = raw[2::3]
        out[55::3] = raw[1::3]
        out[56::3] = raw[0::3]
    else:
        for y in range(h):
            r0 = y * row_bytes
            base = 54 + y * row_out
            out[base:base + row_bytes:3] = raw[r0 + 2:r0 + row_bytes:3]
            out[base + 1:base + row_bytes:3] = raw[r0 + 1:r0 + row_bytes:3]
            out[base + 2:base + row_bytes:3] = raw[r0:r0 + row_bytes:3]
    return bytes(out)


_JPG_LIB = None
_JPG_BUF = None
jpg_lock = threading.Lock()


def jpg_from_raw(raw, w=240, h=320, quality=74):
    """远程/高 RTT 链路用 JPEG：自带纯 C 编码库 bin/libjpgenc.so（~1ms/帧，片头帧仅几 KB，约为 BMP 的 1/30）。
    若 .so 缺失返回 b""，由上层自动回退 PNG，保证只替换 run.py 也不会坏。"""
    global _JPG_LIB, _JPG_BUF
    so = os.path.join(HERE, "bin", "libjpgenc.so")
    if _JPG_LIB is None and os.path.exists(so):
        try:
            import ctypes
            lib = ctypes.CDLL(so)
            lib.jpg_encode_rgb.argtypes = [ctypes.c_char_p, ctypes.c_int, ctypes.c_int,
                                           ctypes.c_int, ctypes.c_char_p, ctypes.c_int]
            lib.jpg_encode_rgb.restype = ctypes.c_int
            _JPG_LIB = lib
            _JPG_BUF = ctypes.create_string_buffer(240 * 320 * 3 + 4096)
        except Exception:
            _JPG_LIB = False
    if not _JPG_LIB:
        return b""
    try:
        with jpg_lock:
            n = _JPG_LIB.jpg_encode_rgb(raw, w, h, quality, _JPG_BUF, len(_JPG_BUF))
            return _JPG_BUF.raw[:n] if n > 0 else b""
    except Exception:
        return b""


def video_overlay_on():
    try:
        with open(HLV_STATE, "rb") as f:
            return f.read(4).strip() == b"1"
    except OSError:
        return False


def push(cmd):
    with lock:
        with open(CTL, "a") as f:
            f.write(cmd + "\n")


def hold_on():
    """机身侧面 HOLD 拨动开关的真实位置：模型按 bank0 +0x00C bit9 电平写出（1=锁定）"""
    try:
        with open(HOLD_STATE) as f:
            return f.read().strip() == "1"
    except OSError:
        return False


def hold_set(on):
    """只驱动硬件输入线；「按键屏幕已锁定」与忽略输入全部由固件自己完成，前端不拦截"""
    want = 1 if on else 0
    alive = state["proc"] is not None and state["proc"].poll() is None
    if alive:
        push("hold %d" % want)
        t0 = time.time()
        while time.time() - t0 < 1.5:
            if hold_on() == bool(want):
                return True
            time.sleep(0.02)
    # 关机态下拨动开关是物理件：记下位置，下次开机经 HJX_HOLD 交给模型
    try:
        with open(HOLD_STATE + ".tmp", "w") as f:
            f.write("%d\n" % want)
        os.replace(HOLD_STATE + ".tmp", HOLD_STATE)
    except OSError:
        pass
    return True


def wait_ok(timeout=3.0):
    t0 = time.time()
    while time.time() - t0 < timeout:
        if os.path.exists(NOW_OK):
            try:
                os.unlink(NOW_OK)
            except OSError:
                pass
            return True
        time.sleep(0.002)          # 轮询间隔：10ms→2ms，减少"等文件出现"的固定延迟
    return False


# 仅用于 A/B 对比：设 HJX_LEGACY_SLEEP=0.12 可复现优化前"注入后固定等待"的行为，
# 默认 0 = 不等待。正常使用不要设这个变量。
LEGACY_SLEEP = float(os.environ.get("HJX_LEGACY_SLEEP", "0") or 0)


def legacy_pause():
    if LEGACY_SLEEP > 0:
        time.sleep(LEGACY_SLEEP)


LAST = {"raw": None, "changed": True, "mime": "image/png"}
pen_lock = threading.Lock()   # 保证 pen 的 down/move/up 按序落地
_SHM = {"mm": None, "ino": None}


def _shm_open():
    """打开模型共享内存帧区（只读）。模型只写 seq/frame_id 与帧数据。"""
    if not FRAME_SHM_ON:
        return None
    try:
        st = os.stat(FRAME_SHM)
        if st.st_size != FRAME_SHM_SIZE:
            return None
        if _SHM["mm"] is None or _SHM["ino"] != (st.st_ino, st.st_size):
            if _SHM["mm"] is not None:
                try:
                    _SHM["mm"].close()
                except Exception:
                    pass
                _SHM["mm"] = None
            fd = os.open(FRAME_SHM, os.O_RDONLY)
            try:
                mm = mmap.mmap(fd, FRAME_SHM_SIZE, access=mmap.ACCESS_READ)
            finally:
                os.close(fd)
            if struct.unpack_from("<I", mm, 0)[0] != FRAME_SHM_MAGIC:
                mm.close()
                return None
            _SHM["mm"] = mm
            _SHM["ino"] = (st.st_ino, st.st_size)
        return _SHM["mm"]
    except (OSError, ValueError):
        return None


def _shm_read(mm):
    """按 seqlock 读一帧：返回 (raw, frame_id)。"""
    for _ in range(2000):
        s1 = struct.unpack_from("<I", mm, 8)[0]
        if s1 & 1:
            continue
        raw = mm[FRAME_SHM_OFF:FRAME_SHM_OFF + FRAME_SHM_BYTES]
        s2 = struct.unpack_from("<I", mm, 8)[0]
        if s1 == s2:
            return raw, s1 >> 1
    return b"", 0


def latest_raw():
    """取模型最近一次发布的原始帧，不触发新快照。"""
    mm = _shm_open()
    if mm is not None:
        raw, _ = _shm_read(mm)
        if len(raw) == FRAME_SHM_BYTES:
            return raw
    try:
        with open(NOW_RAW, "rb") as f:
            return f.read()
    except OSError:
        return b""


def grab_raw(timeout=3.0):
    """取模型最新帧；优先共享内存，回退 now.raw/now.ok。
    视频叠加期间模型在帧号推进拍自动发布（ak_auto_shot_dirty），这里直接 seqlock 读，
    不再发 shot 等模型下一拍，避免多路并发取帧在 shot 上排队拖慢全屏帧率。"""
    mm = _shm_open()
    if mm is not None and video_overlay_on():
        raw, _ = _shm_read(mm)
        if len(raw) == FRAME_SHM_BYTES:
            return raw
    if mm is not None:
        s1 = struct.unpack_from("<I", mm, 8)[0]
        for _ in range(50):
            if not (s1 & 1):
                break
            time.sleep(0.0002)
            s1 = struct.unpack_from("<I", mm, 8)[0]
        prev = s1 >> 1
        push("shot")
        t0 = time.time()
        while time.time() - t0 < timeout:
            cur = struct.unpack_from("<I", mm, 8)[0]
            if not (cur & 1) and (cur >> 1) > prev:
                raw, _ = _shm_read(mm)
                if len(raw) == FRAME_SHM_BYTES:
                    return raw
            time.sleep(0.0002)        # 0.2ms 轮询，比原来 2ms 找 now.ok 少一次量级等待
        return b""
    push("shot")
    if not wait_ok(timeout):
        return b""            # 超时不能把上一帧当新帧返回（关机/重启瞬间会读到旧画面）
    try:
        with open(NOW_RAW, "rb") as f:
            return f.read()
    except OSError:
        return b""


def shot_raw(timeout=3.0, meta=None):
    """取当前帧原始像素并更新 LAST（changed 相对上一帧给前端的帧）。"""
    with shot_lock:
        raw = grab_raw(timeout)
        if len(raw) != 240 * 320 * 3:
            return b""
        prev = LAST["raw"]
        changed = (prev is None) or (prev != raw)
        LAST["changed"] = changed
        LAST["raw"] = raw
    if meta is not None:
        meta["changed"] = changed
    return raw


def shot(timeout=3.0, fmt="png", meta=None):
    """抓当前帧。模型端收到 shot 即刻快照（不再等两拍一致），这里只负责取。
    meta 非空时回填本次调用独立的 changed/mime，避免并发取帧时共享 LAST 串改。"""
    raw = shot_raw(timeout, meta)
    if len(raw) == 240 * 320 * 3:
        changed = (meta or {}).get("changed", LAST["changed"])
        mime = "image/png"
        out = b""
        if fmt == "bmp":
            mime = "image/bmp"
            out = bmp_from_raw(raw, *cur_dims())
        elif fmt == "jpg":
            out = jpg_from_raw(raw, *cur_dims(), quality=74)
            if out:
                mime = "image/jpeg"
        if not out:
            mime = "image/png"
            out = png_from_raw(raw, *cur_dims())
            LAST["png"] = out      # U 盘模式冻结 VM 时，前端靠这帧保持画面
        LAST["mime"] = mime
        if meta is not None:
            meta["changed"] = changed
            meta["mime"] = mime
        return out
    return b""


CAL_PTS = [(20, 20), (219, 20), (20, 299), (119, 159)] * 3   # 真机校准顺序：左上→右上→左下→中心
UI_WHITE = 30000                                               # 白像素超过这个数=已经不在校准页
PWR_LONG = 1.0                                                 # 长按电源键判定秒数（真机长按开机/关机；按用户要求缩短到 1 秒）
pwr = {"off": False, "timer": None, "down": 0.0, "auto": False, "off_dirty": False}
# 模型在"固件进入自动关机等待"时写下这个文件（真机此刻由 PMU 断电，模拟器照做）
SD_FLAG = SHUTDOWN_FLAG      # 模型写在 HJX_CTLOUT（=FAST）里


def read_raw(timeout=2.0):
    """读当前帧原始像素（同时用来判断是否还停在校准页）。"""
    return grab_raw(timeout)


def white_count(raw):
    n = min(len(raw) // 3, 240 * 320)
    c = 0
    for i in range(0, n * 3, 3):
        if raw[i] > 200 and raw[i + 1] > 200 and raw[i + 2] > 200:
            c += 1
    return c


def calib_thread():
    """替用户点校准十字。
    关键：启动阶段画面还是全黑（白像素 0）时必须等，不能盲点 —— 早期点击落在启动过渡期会被丢弃，
    等真出校准页时点击预算已经用光，表现就是"点了十几次还停在校准页"。"""
    time.sleep(1.0)
    t0 = time.time()
    i = 0
    while time.time() - t0 < 200:
        raw = read_raw()
        w = white_count(raw) if raw else 0
        if w > UI_WHITE:
            print("校准完成，进入界面（点了 %d 次，用时 %.1f 秒）" % (i, time.time() - t0))
            return
        if w == 0:                      # 还没画出校准页：只等不点
            time.sleep(0.4)
            continue
        x, y = CAL_PTS[i % len(CAL_PTS)]
        push("tap %d %d 12" % (x, y))
        i += 1
        time.sleep(0.9)
    print("校准点击超时结束（200 秒）")


BLACK_PNG = None
WHITE_PNG = None
BOOT_MAX = 120.0          # 开机白屏窗口上限：超过这么久还没画出东西，就照实显示（不粉饰卡死）


def white_screen():
    """开机白屏：真机从按满开机键到菜单出现这段屏幕是亮的（显示厂标），
    模型这段时间帧缓冲还是全零（黑），按真机观感改为亮白屏；固件一旦真正画出内容就切回真实帧。"""
    global WHITE_PNG
    if WHITE_PNG is None:
        WHITE_PNG = png_from_raw(b"\xff" * (240 * 320 * 3))
    return WHITE_PNG


def frame_drawn():
    """固件是否已经在帧缓冲里画过东西（非全零）。"""
    return any(latest_raw())


def black_screen():
    """关机态画面：全黑（PMU 断电后屏不显示）。"""
    global BLACK_PNG
    if BLACK_PNG is None:
        BLACK_PNG = png_from_raw(bytes(240 * 320 * 3))
    return BLACK_PNG


def watch_shutdown():
    """固件自己按设置"自动关机"（默认闲置 3 分钟）走到断电等待时，模型会写下 shutdown.flag。
    真机这时 PMU 直接切电、屏幕黑掉；这里照做，否则画面会永远停在最后一帧，看起来像卡死。
    同时做关机态一致性巡检：pwr.off 为真却还有本进程派生的 QEMU 在跑，说明断电漏了
    （线上实测曾残留 75.6% CPU + 3178 次 shutdown-detect 重复 dump），必须补杀。"""
    while True:
        try:
            time.sleep(1.0)
            if os.path.exists(SD_FLAG):
                try:
                    os.unlink(SD_FLAG)
                except OSError:
                    pass
                if not pwr["off"]:
                    pwr["auto"] = True
                    print("[pwr] 固件自动关机 → 按真机断电", flush=True)
                    power_off()
            if pwr["off"] and _find_qemu_children():
                print("[pwr] 关机态发现残留 QEMU → 按真机 PMU 补断电", flush=True)
                power_off()
        except BaseException as e:
            # 巡检线程绝不能静默退出，否则固件自动关机再也不会断电
            print("[pwr] watch_shutdown 异常（继续巡检）：%r" % (e,), flush=True)


def power_off():
    """长按电源键 / 固件自动关机 = 真机 PMU 断电。
    实测固件运行期并不轮询电源键引脚（按住 10 秒画面毫无反应），真机的"长按关机"由电源管理芯片完成，
    所以这里按硬件断电建模：先置关机态、再把本进程派生的 QEMU 全部收干净。
    已写入 NAND 的数据在 commit 时就 fwrite 落盘了，不受影响。"""
    usb_state["on"] = False
    usb_state["hits"] = 0
    # PMU 断电后上一会话的 PCM 残流必须清掉：否则关机后 /audio 仍报 X-Au-Active: 1，
    # 前端继续空轮询、已排程的音频也继续响，看起来像"关机了还有声音"。
    try:
        with open(PCM_STREAM, "wb"):
            pass
        with open(PCM_STATE, "w") as f:
            f.write("0 0 120\n")
        if os.path.exists(SD_FLAG):
            os.unlink(SD_FLAG)
    except OSError:
        pass
    with lock:
        pwr["off"] = True
        pwr["off_dirty"] = True   # 关机黑屏必须作为一次画面变化推给高 RTT 前端
        p = state.get("proc")
        if p is not None and p.poll() is None:
            # 若 QEMU 正被 U 盘导出冻结（SIGSTOP），SIGTERM 不会立即生效，先 SIGCONT
            try:
                os.kill(p.pid, signal.SIGCONT)
            except OSError:
                pass
            try:
                p.terminate()
            except OSError:
                pass
            try:
                p.wait(timeout=1.5)
            except subprocess.TimeoutExpired:
                try:
                    p.kill()
                except OSError:
                    pass
                try:
                    p.wait(timeout=1.5)
                except subprocess.TimeoutExpired:
                    pass
        state["proc"] = None
    # 双保险：按 /proc 父子关系扫掉一切残留 QEMU（含 Popen 对象失配、SIGSTOP 冻结态），
    # 保证 PMU 断电后 CPU 占用归零、固件死循环不再重复 dump haltlog。
    _kill_qemu_children()
    print("[pwr] 长按断电（关机）", flush=True)


def power_on():
    """关机态按键 = 冷启动（真机再按开关机键就是重新开机）。"""
    pwr["off"] = False
    pwr["auto"] = False
    # 开机亮屏与随后第一张真实画面都必须作为"画面变化"推给高 RTT 前端：
    # 否则画布一直停在关机黑屏，看起来像"按电源根本不开机"。
    pwr["off_dirty"] = True
    start_qemu()
    threading.Thread(target=calib_thread, daemon=True).start()
    print("[pwr] 开机")


def reboot_qemu():
    """强制重启：直接杀掉 QEMU 进程再拉起（死机时也能用，不依赖客户机状态）。
    关机态点重启也必须把 pwr.off 翻回 False，否则 QEMU 虽已起来、/frame 却一直回黑屏，
    界面看起来像死机；同时把 off_dirty 置 1，让高 RTT 前端把黑画布刷成开机画面。"""
    usb_state["on"] = False
    usb_state["hits"] = 0
    with lock:
        pwr["off"] = False
        pwr["auto"] = False
        pwr["off_dirty"] = True
        p = state.get("proc")
        if p is not None and p.poll() is None:
            try:
                os.kill(p.pid, signal.SIGCONT)
            except OSError:
                pass
            p.terminate()
            try:
                p.wait(timeout=1.5)
            except subprocess.TimeoutExpired:
                p.kill()
                try:
                    p.wait(timeout=1.5)
                except subprocess.TimeoutExpired:
                    pass
    _kill_qemu_children()
    state["proc"] = None
    for f in (CTL, NOW_OK):
        try:
            os.unlink(f)
        except OSError:
            pass
    time.sleep(0.3)
    return start_qemu()


def _find_qemu_children():
    """列出本进程派生的所有活着的 qemu-system-arm 子进程（看 /proc 而不是只信 state['proc']）。
    真机断电后不可能还有 CPU 在跑；只信 Popen 对象会在 Popen 失配或 SIGSTOP 时漏掉残留。"""
    me = os.getpid()
    out = []
    try:
        pids = [int(x) for x in os.listdir("/proc") if x.isdigit()]
    except OSError:
        return out
    for pid in pids:
        if pid == me:
            continue
        try:
            ppid = int(open("/proc/%d/stat" % pid).read().split(")")[-1].split()[1])
            if ppid != me:
                continue
            cmd = open("/proc/%d/cmdline" % pid, "rb").read().decode("utf-8", "replace")
        except (OSError, IndexError, ValueError):
            continue
        if "qemu-system-arm" in cmd:
            out.append(pid)
    return out


def _kill_qemu_children(keep_pid=None):
    """把本进程派生的 QEMU 子进程彻底收掉（不含 keep_pid）。
    SIGSTOP 冻结态的进程不处理 SIGTERM，所以先补 SIGCONT，再 SIGTERM，超时 SIGKILL。"""
    victims = [p for p in _find_qemu_children() if p != keep_pid]
    if not victims:
        return 0
    for pid in victims:
        for sig in (signal.SIGCONT, signal.SIGTERM):
            try:
                os.kill(pid, sig)
            except OSError:
                pass
    deadline = time.time() + 1.5
    while time.time() < deadline:
        if not any(os.path.exists("/proc/%d" % p) for p in victims):
            break
        time.sleep(0.05)
    for pid in victims:
        if os.path.exists("/proc/%d" % pid):
            print("[guard] SIGTERM 未退出，强杀 QEMU 子进程 %d" % pid, flush=True)
            try:
                os.kill(pid, signal.SIGKILL)
            except OSError:
                pass
    return len(victims)


def _kill_stray_qemu():
    """单实例护栏：一个模拟器只能有一个 QEMU。
    以前 U 盘模式是"杀掉 VM 再拉一个"，一旦有并发/漏 wait，就会在同一台机器上叠出
    多个实例，抢同一份 v100_nand.bin（互相覆盖卷内容）、把内存和 swap 吃满、把
    前端线程卡在取帧锁上。这里在每次拉起前把本进程遗留的 QEMU 子进程收干净。"""
    p = state.get("proc")
    keep = p.pid if (p is not None and p.poll() is None) else None
    n = _kill_qemu_children(keep_pid=keep)
    if n:
        print("[guard] 收掉遗留的 QEMU 子进程 %d 个" % n, flush=True)


def start_qemu():
    """串行化拉起：shutdown/reboot 与 power_on 可能并发，若各自跑 _kill_stray_qemu()
    后再 spawn，就会在同一份 NAND 上叠出两个 QEMU（实测 10:40:51 / 10:41:03 双实例）。"""
    with qemu_lock:
        return _start_qemu_locked()


def _start_qemu_locked():
    # 白屏窗口从"按下电源键"这一刻就开始，而不是等 QEMU 进程拉起来以后：
    # 之前这两行放在函数末尾（spawn 之后 3 秒），所以按下去大约 2.5 秒画面还是黑的。
    _kill_stray_qemu()
    state["boot_t0"] = time.time()
    state["drawn"] = False
    os.makedirs(WORK, exist_ok=True)
    if not os.path.exists(NAND):
        print("第一次运行：正在从固件重建 NAND 镜像（约 10 秒）…")
        subprocess.check_call([sys.executable, os.path.join(HERE, "build_nand.py"), HERE])
    for p in (CTL, NOW_OK, NOW_RAW, SD_FLAG, LIGHT_STATE,
              BACKLIGHT_STATE, BANK0_STATE, BANK1_STATE,
              PCM_STREAM, PCM_STATE, PCM_FLOW, HLV_STATE, ORIENT,
              os.path.join(FAST, "fs_vid.req"), os.path.join(FAST, "fs_vid.ok"),
              os.path.join(FAST, "vid.req"), os.path.join(FAST, "vid.ok"),
              os.path.join(FAST, "avi_win.req")):
        if os.path.exists(p):
            os.unlink(p)
    # 每次开机重建共享内存帧区（带 magic+version，尺寸固定 4KB 头 + 320x240 RGB）
    if FRAME_SHM_ON:
        if _SHM["mm"] is not None:
            try:
                _SHM["mm"].close()
            except Exception:
                pass
            _SHM["mm"] = None
            _SHM["ino"] = None
        try:
            with open(FRAME_SHM, "wb") as _sf:
                _sf.write(struct.pack("<II", FRAME_SHM_MAGIC, 1))
                _sf.truncate(FRAME_SHM_SIZE)
        except OSError:
            pass
    env = dict(os.environ)
    # 笔：只有前端点按时才落笔（原来让笔"常按"，那就是自己乱跳标签的根源）
    env["HJX_TOUCH"] = ""           # 笔完全由前端 ctl 点按驱动（模型不再自己常按）
    env["HJX_TSPEN"] = "0"
    env["HJX_IDFAM"] = "61"         # 6.1 固件家族
    env["HJX_FIFOCLR"] = "0"
    env["HJX_PINIDLE"] = "1"        # 实体按键引脚按"松开"建模（原来读成全部按住 → 一直翻页）
    env["HJX_CTL"] = CTL
    env["HJX_CTLOUT"] = FAST
    env["HJX_FRAME_SHM"] = FRAME_SHM if FRAME_SHM_ON else "0"
    env["LD_LIBRARY_PATH"] = os.path.join(HERE, "bin") + ((":" + env["LD_LIBRARY_PATH"]) if env.get("LD_LIBRARY_PATH") else "")
    env["HJX_NANDIMG"] = NAND
    env["HJX_TICK_MS"] = "5"        # 系统节拍 5ms（原来 10ms：界面大约每 2 秒才重画一次，现在约 0.7 秒）
    env["HJX_PWRPULSE"] = "1000"   # 开机脉冲 1 秒，与"长按 1 秒开机"的真机语义对齐（原来 800ms）
    env["HJX_MKHOLD"] = "300"
    env["HJX_HLE"] = "1"
    env["HJX_HLE_DIR"] = os.path.join(HERE, "hle-assets")
    env["HJX_BOOTSTUB"] = "1"
    env["HJX_LOWCOPY"] = "0x400"
    env["HJX_TICK_BIT"] = "9"
    env["HJX_TICK_BIT2"] = "24"      # 矩阵键最长按住节拍数：模型会自动"按住到被扫描读走再松"
    env["HJX_HOLD"] = "1" if hold_on() else "0"   # 机身侧面 HOLD 拨动开关位置（重启/开机保持真实拨动状态）
    # 不再启用 GPIO 全量日志（前端改读 backlight.state 等状态文件）；也清掉继承来的调试变量
    env.pop("HJX_GPIOLOG", None)
    lib = os.path.join(HERE, "bin", "lib")

    def _spawn(use_lib):
        e2 = dict(env)
        e2.pop("LD_LIBRARY_PATH", None)
        if use_lib and os.path.isdir(lib):
            e2["LD_LIBRARY_PATH"] = lib
        return subprocess.Popen(
            [QEMU, "-M", "ak3223-v100", "-kernel", FW, "-display", "none",
             "-serial", "file:" + os.path.join(WORK, "uart.log")],
            env=e2, stdout=subprocess.DEVNULL,
            stderr=open(os.path.join(WORK, "qemu.err"), "wb"))

    # 先用系统自带库启动：随包 bin/lib 来自构建机，若目标机 glibc 更老，
    # 设了 LD_LIBRARY_PATH 反而会让 qemu 立刻退出（GLIBC_2.4x not found）。
    # 起不来再退回随包库（系统缺 Qt/pixman 等依赖的情形）。
    proc = _spawn(False)
    time.sleep(1.5)
    if proc.poll() is not None:
        proc = _spawn(True)
        time.sleep(1.5)
    state["proc"] = proc
    return proc


# ======== U 盘（宿主侧读写 C: 卷，近似真机"插电脑变优盘"） ========
# 实测：资源管理器显示 V100 (C:) [FAT32]；引导扇区在 NAND 物理偏移 0xc600000，
# 逻辑第 p 页 ↔ 0xc600000 + p*2112（2048 数据 + 64 spare）。
USB_VOL_BASE = 0xc600000
USB_DIR = os.path.join(WORK, "usbdisk")
usb_lock = threading.RLock()   # 挂载(导出卷)与拔线(写回)互斥：两者都动同一个文件夹和卷
usb_state = {"on": False, "msg": "", "hits": 0, "cool_until": 0.0, "cable": False, "armed": False,
             "frame_dirty": False}
# armed：用户是从工具页的【U 盘】图标进的（真机唯一传文件入口）。
# 数据传输→与电脑同步 是刷机/同步入口，固件同样会拉引脚 11，但不能把卷挂成 U 盘。
USB_ARM_PT = (200, 72)      # 工具页 U 盘图标（240x320 设备坐标）
USB_DISARM_PT = (110, 190)  # 工具页 数据传输图标
USB_WAIT = os.path.join(FAST, "usbwait.txt")   # 模型写的引脚 11 轮询速率（与 CTL 同目录）


PAGE_DATA = 2048
SPARE = 64
PAGE = PAGE_DATA + SPARE
USB_VOL_BASE = 0xc600000


class VolError(Exception):
    """C: 卷镜像损坏或写回失败。
    以前这里用 raise SystemExit：它继承 BaseException，usb_watch/usb_idle_watch 的
    except Exception 捕不到，线程会静默退出；若恰在 _freeze(True) 之后触发，
    _freeze(False) 也被跳过，QEMU 永久 SIGSTOP、/frame 持续 503。"""


class Vol:
    """按 FAT32 语义读 C: 卷；写入先落在内存，最后 commit 回 NAND 镜像。"""

    def __init__(self, img_path, writable=False):
        self.path = img_path
        self.f = open(img_path, 'r+b' if writable else 'rb')
        self.dirty = {}          # page_no -> bytearray(2048)
        try:
            bs = self.read(0, 512)
            if bs[510:512] != b'\x55\xaa':
                raise VolError('卷首不是 FAT 引导扇区（0x55AA 缺失）')
        except BaseException:
            self.f.close()
            raise
        self.bps = struct.unpack('<H', bs[11:13])[0]
        self.spc = bs[13]
        self.rsvd = struct.unpack('<H', bs[14:16])[0]
        self.nfats = bs[16]
        self.root_entries = struct.unpack('<H', bs[17:19])[0]
        tot16 = struct.unpack('<H', bs[19:21])[0]
        self.fatsz = struct.unpack('<I', bs[36:40])[0]
        tot32 = struct.unpack('<I', bs[32:36])[0]
        self.total = tot16 or tot32
        self.root_cluster = struct.unpack('<I', bs[44:48])[0]
        self.cluster_size = self.spc * self.bps
        self.fat_off = self.rsvd * self.bps
        self.data_off = (self.rsvd + self.nfats * self.fatsz) * self.bps
        self.nclusters = (self.total * self.bps - self.data_off) // self.cluster_size
        self.fsinfo = struct.unpack('<H', bs[48:50])[0]

    # ---------- 物理读写 ----------
    def read(self, off, n):
        out = bytearray()
        while n > 0:
            pg, o = divmod(off, PAGE_DATA)
            take = min(n, PAGE_DATA - o)
            if pg in self.dirty:
                out += self.dirty[pg][o:o + take]
            else:
                self.f.seek(USB_VOL_BASE + pg * PAGE + o)
                b = self.f.read(take)
                if len(b) < take:
                    raise VolError('镜像被截断：page %d' % pg)
                out += b
            off += take
            n -= take
        return bytes(out)

    def write(self, off, data):
        i = 0
        while i < len(data):
            pg, o = divmod(off + i, PAGE_DATA)
            take = min(len(data) - i, PAGE_DATA - o)
            buf = self.dirty.get(pg)
            if buf is None:
                self.f.seek(USB_VOL_BASE + pg * PAGE)
                buf = bytearray(self.f.read(PAGE_DATA))
                self.dirty[pg] = buf
            buf[o:o + take] = data[i:i + take]
            i += take

    def commit(self, patch_path=None, rollback_path=None):
        recs = []
        old_recs = []
        for pg, buf in sorted(self.dirty.items()):
            off = USB_VOL_BASE + pg * PAGE
            self.f.seek(off)
            old = self.f.read(PAGE_DATA)
            if len(old) == PAGE_DATA:
                old_recs.append((off, old))     # 改前旧页：写回前留存，供回滚
            self.f.seek(off)
            self.f.write(buf)
            recs.append((off, buf))
        self.f.flush()
        n = len(self.dirty)
        self.dirty.clear()
        if patch_path:
            # 同时产出一份"页级补丁"：运行中的模拟器只贴这几页（几 KB），
            # 不再整卷 fread 528MB——那要好几秒，客户机在这期间会读到旧目录，
            # 正是"拔线后有时要重启才看见新文件"的来源。
            try:
                with open(patch_path, "wb") as pf:
                    pf.write(b"NP01")
                    pf.write(struct.pack("<I", len(recs)))
                    for off, buf in recs:
                        pf.write(struct.pack("<QI", off, len(buf)))
                        pf.write(buf)
            except OSError:
                pass
        if rollback_path and old_recs:
            try:
                with open(rollback_path, "wb") as rf:
                    rf.write(b"NR01")
                    rf.write(struct.pack("<I", len(old_recs)))
                    for off, buf in old_recs:
                        rf.write(struct.pack("<QI", off, len(buf)))
                        rf.write(buf)
            except OSError:
                pass
        return n

    # ---------- FAT ----------
    def fat_get(self, n):
        e = self.read(self.fat_off + n * 4, 4)
        return struct.unpack('<I', e)[0] & 0x0fffffff

    def fat_set(self, n, val):
        for k in range(self.nfats):
            off = self.fat_off + k * self.fatsz * self.bps + n * 4
            old = struct.unpack('<I', self.read(off, 4))[0]
            new = (old & 0xf0000000) | (val & 0x0fffffff)
            self.write(off, struct.pack('<I', new))

    def chain(self, start):
        out, n, guard = [], start, 0
        while 2 <= n < 0x0ffffff8 and guard < 0x40000:
            out.append(n)
            n = self.fat_get(n)
            guard += 1
        return out

    def cluster_off(self, n):
        return self.data_off + (n - 2) * self.cluster_size

    def cread(self, n):
        return self.read(self.cluster_off(n), self.cluster_size)

    # ---------- 目录 ----------
    @staticmethod
    def dec_name(entry):
        raw = entry[0:11]
        base = raw[0:8].rstrip(b' ')
        ext = raw[8:11].rstrip(b' ')
        if entry[12] & 0x08:      # NT 小写标志
            pass
        try:
            s = base.decode('gbk')
        except Exception:
            s = base.decode('latin1')
        if ext:
            try:
                s += '.' + ext.decode('gbk')
            except Exception:
                s += '.' + ext.decode('latin1')
        return s

    @staticmethod
    def _lfn_resolve(lfn, sfn11):
        """校验 LFN 链后解析长名；无效则返回 None 并回退 8.3 短名。
        lfn 为 [(seq, checksum, utf16_part), ...]，按磁盘顺序（首条带 0x40 且序号最大）。
        固件会把旧长名槽当"垃圾桶"复用而不更新校验和；不校验就会把
        "网盘"错读成前一个槽里的旧长名，进而同步时重复建目录。"""
        if not lfn or not (lfn[0][0] & 0x40):
            return None
        ck = Vol._lfn_checksum(sfn11)
        n = len(lfn)
        if any(x[1] != ck for x in lfn):
            return None
        if [x[0] & 0x3f for x in lfn] != list(range(n, 0, -1)):
            return None
        u = b''.join(x[2] for x in reversed(lfn)).decode('utf-16-le', 'replace').split('\x00')[0]
        if not u or not all(0x20 <= ord(c) and not (0xe000 <= ord(c) <= 0xf8ff)
                            and ord(c) != 0xfffd for c in u):
            return None
        return u

    def read_dir(self, cluster):
        raw = b''.join(self.cread(c) for c in self.chain(cluster))
        ents, lfn = [], []
        for i in range(0, len(raw), 32):
            e = raw[i:i + 32]
            if e[0] == 0x00:
                break
            if e[0] == 0xe5:
                lfn = []
                continue
            attr = e[11]
            if attr == 0x0f:
                # LFN 的 13 个 UTF-16 字符分三段：+1..+10(5)、+14..+25(6)、+28..+31(2)
                lfn.append((e[0], e[13], e[1:11] + e[14:26] + e[28:32]))
                continue
            name = self._lfn_resolve(lfn, e[0:11])
            lfn = []
            if not name:
                if attr & 0x08 or e[0] == '.':
                    continue
                name = self.dec_name(e)
            cl = struct.unpack('<H', e[20:22])[0] << 16 | struct.unpack('<H', e[26:28])[0]
            size = struct.unpack('<I', e[28:32])[0]
            ents.append({'name': name, 'attr': attr, 'cluster': cl, 'size': size,
                         'raw': e})
        return ents

    # ---------- 导出 ----------
    def export(self, dest):
        marks = {}
        self._export_dir(self.root_cluster, dest, '', marks)
        return marks

    def _export_dir(self, cluster, path, rel, marks):
        for e in self.read_dir(cluster):
            if e['name'] in ('.', '..'):
                continue
            full = os.path.join(path, e['name'])
            if e['attr'] & 0x10:
                os.makedirs(full, exist_ok=True)
                marks[rel + e['name'] + '/'] = ('dir', e['cluster'])
                self._export_dir(e['cluster'], full, rel + e['name'] + '/', marks)
            else:
                data = b''.join(self.cread(c) for c in self.chain(e['cluster']))[:e['size']]
                with open(full, 'wb') as f:
                    f.write(data)
                marks[rel + e['name']] = ('file', e['cluster'], e['size'])

    def walk(self):
        out = {}
        self._walk(self.root_cluster, '', out)
        return out

    def _walk(self, cluster, rel, out):
        for e in self.read_dir(cluster):
            if e['name'] in ('.', '..'):
                continue
            key = rel + e['name'] + ('/' if e['attr'] & 0x10 else '')
            out[key] = (e['attr'], e['cluster'], e['size'])
            if e['attr'] & 0x10:
                self._walk(e['cluster'], key, out)



    def entries_with_offsets(self, cluster):
        """返回 [(链内簇序号, 簇内偏移, entry11, resolved_name, attr, cluster_no, size)]，
        resolved_name 优先用 LFN，其次 8.3（GBK）。"""
        out = []
        lfn = []
        for ci, c in enumerate(self.chain(cluster)):
            raw = self.cread(c)
            for off in range(0, self.cluster_size, 32):
                e = raw[off:off + 32]
                if len(e) < 32 or e[0] == 0x00:
                    return out
                if e[0] == 0xe5:
                    lfn = []
                    continue
                if e[11] == 0x0f:
                    lfn.append((e[0], e[13], e[1:11] + e[14:26] + e[28:32]))
                    continue
                name = self._lfn_resolve(lfn, e[:11])
                lfn = []
                if not name:
                    if e[11] & 0x08 or e[0] == ord('.'):
                        continue
                    name = self.dec_name(e)
                cl = struct.unpack('<H', e[20:22])[0] << 16 | struct.unpack('<H', e[26:28])[0]
                sz = struct.unpack('<I', e[28:32])[0]
                out.append((ci, off, e[:11], name, e[11], cl, sz))
        return out

    # ---------- FAT 写侧（宿主侧实现 U 盘） ----------
    def fat_load(self):
        raw = self.read(self.fat_off, self.fatsz * self.bps)
        self._fat = bytearray(raw)
        self._fat_dirty = set()

    def _fat_entry(self, n):
        return struct.unpack('<I', self._fat[n * 4:n * 4 + 4])[0] & 0x0fffffff

    def _fat_put(self, n, val):
        old = struct.unpack('<I', self._fat[n * 4:n * 4 + 4])[0]
        new = (old & 0xf0000000) | (val & 0x0fffffff)
        self._fat[n * 4:n * 4 + 4] = struct.pack('<I', new)
        self._fat_dirty.add(n)

    def fat_flush(self):
        for n in sorted(self._fat_dirty):
            e = self._fat[n * 4:n * 4 + 4]
            for k in range(self.nfats):
                self.write(self.fat_off + k * self.fatsz * self.bps + n * 4, e)
        self._fat_dirty.clear()
        # FSInfo：空闲簇数与下一可用簇
        if self.fsinfo:
            base = self.fsinfo * self.bps
            free = sum(1 for n in range(2, self.nclusters + 2) if self._fat_entry(n) == 0)
            self.write(base + 488, struct.pack('<I', free))
            self.write(base + 492, struct.pack('<I', 0xffffffff))

    def alloc_chain(self, nbytes):
        need = max(1, (nbytes + self.cluster_size - 1) // self.cluster_size)
        free = []
        for n in range(2, self.nclusters + 2):
            if self._fat_entry(n) == 0:
                free.append(n)
                if len(free) == need:
                    break
        if len(free) < need:
            raise VolError('卷满：需要 %d 簇，只有 %d 簇空闲' % (need, len(free)))
        for i, c in enumerate(free):
            self._fat_put(c, free[i + 1] if i + 1 < len(free) else 0x0fffffff)
        return free

    def free_chain(self, start):
        for c in self.chain(start):
            self._fat_put(c, 0)

    def write_clusters(self, clusters, data):
        for i, c in enumerate(clusters):
            seg = data[i * self.cluster_size:(i + 1) * self.cluster_size]
            if len(seg) < self.cluster_size:
                seg = seg + b'\x00' * (self.cluster_size - len(seg))
            self.write(self.cluster_off(c), seg)

    @staticmethod
    def _dos_time(ts):
        import time as _t
        lt = _t.localtime(ts)
        d = ((max(1980, lt.tm_year) - 1980) << 9) | (lt.tm_mon << 5) | lt.tm_mday
        t = (lt.tm_hour << 11) | (lt.tm_min << 5) | (min(59, lt.tm_sec) // 2)
        return t, d

    @staticmethod
    def _sfn_ok(name):
        base, _, ext = name.rpartition('.')
        if not base:
            base, ext = name, ''
        try:
            b, e = base.encode('gbk'), ext.encode('gbk')
        except Exception:
            return None
        if len(b) > 8 or len(e) > 3 or not b or ' ' in base:
            return None
        return (b.ljust(8, b' ') + e.ljust(3, b' ')), True

    def _make_sfn(self, name, used):
        """给名字造一个不冲突的 8.3 短名；优先用原名，装不下就用 ~N。"""
        base, _, ext = name.rpartition('.')
        if not base:
            base, ext = name, ''
        try:
            e = ext.encode('gbk')[:3]
            b = base.encode('gbk')
        except Exception:
            e, b = b'', base.encode('latin1', 'replace')[:8]
        cand = None
        for n in range(1, 1000):
            suf = b'~%d' % n
            bs = b[:8 - len(suf)] + suf if len(b) > 8 or n > 1 else b
            bs = bs[:8]
            if not bs:
                bs = b'FILE~%d' % n
                bs = bs[:8]
            key = (bs.ljust(8, b' ') + e.ljust(3, b' '))
            if key.upper() not in used:
                cand = key
                break
        if cand is None:
            raise VolError('短名用尽：%s' % name)
        used.add(cand.upper())
        return cand

    @staticmethod
    def _lfn_checksum(sfn11):
        s = 0
        for c in sfn11:
            s = (((s & 1) << 7) + (s >> 1) + c) & 0xff
        return s

    def _lfn_entries(self, name, sfn11):
        u = name.encode('utf-16-le')
        chars = [u[i:i + 2] for i in range(0, len(u), 2)]
        if len(chars) > 13 * 20:
            raise VolError('文件名过长：%s' % name)
        ck = self._lfn_checksum(sfn11)
        groups = [chars[i:i + 13] for i in range(0, len(chars), 13)]
        out = []
        for i, g in enumerate(groups):
            seq = i + 1
            if i == len(groups) - 1:
                seq |= 0x40
            body = b''.join(g)
            body += b'\x00\x00' * (14 - len(g)) if len(g) < 13 else b''
            body = body[:26]
            if len(g) < 13:
                body = body[:len(g) * 2] + b'\x00\x00' + b'\xff\xff' * (13 - len(g) - 1)
            e = bytes([seq]) + body[0:10] + b'\x0f\x00' + bytes([ck]) + body[10:22] + b'\x00\x00' + body[22:26]
            out.append(e)
        return list(reversed(out))

    def _entry(self, sfn11, attr, cluster, size, mtime):
        t, d = self._dos_time(mtime)
        e = bytearray(32)
        e[0:11] = sfn11
        e[11] = attr
        e[13] = 0
        e[14:16] = struct.pack('<H', t)
        e[16:18] = struct.pack('<H', d)
        e[18:20] = struct.pack('<H', d)
        e[20:22] = struct.pack('<H', (cluster >> 16) & 0xffff)
        e[22:24] = struct.pack('<H', t)
        e[24:26] = struct.pack('<H', d)
        e[26:28] = struct.pack('<H', cluster & 0xffff)
        e[28:32] = struct.pack('<I', size)
        return bytes(e)

    def dir_slots(self, cluster, count, cluster_of_dir):
        """在目录里找 count 个连续空槽（0x00 或 0xE5），必要时扩簇。"""
        chain = self.chain(cluster)
        slots, run = [], 0
        for ci, c in enumerate(chain):
            raw = self.cread(c)
            for i in range(0, self.cluster_size, 32):
                if raw[i] == 0x00 or raw[i] == 0xE5:
                    run += 1
                    if run == 1:
                        first = (ci, i)
                    if run >= count:
                        return [(first[0], first[1] + 32 * k) for k in range(count)]
                else:
                    run = 0
        # 扩一簇
        new = self.alloc_chain(self.cluster_size)[0]
        self._fat_put(chain[-1], new)
        self._fat_put(new, 0x0fffffff)
        self.write(self.cluster_off(new), b'\x00' * self.cluster_size)
        ci = len(chain)
        return [(ci, 32 * k) for k in range(count)]

    def _write_slots(self, cluster, slots, entries):
        chain = self.chain(cluster)
        by_cluster = {}
        for (ci, off), ent in zip(slots, entries):
            by_cluster.setdefault(ci, []).append((off, ent))
        for ci, items in by_cluster.items():
            c = chain[ci]
            base = self.cluster_off(c)
            for off, ent in items:
                self.write(base + off, ent)

    def dir_used_names(self, cluster):
        used = set()
        for e in self.read_dir(cluster):
            used.add(e['raw'][0:11].upper())
        return used

    def add_file(self, dir_cluster, name, data, mtime=None):
        import time as _t
        self.fat_load()
        used = self.dir_used_names(dir_cluster)
        sfn = self._norm(name)
        ok = self._sfn_ok(name)
        entries = []
        if ok and sfn.upper() not in used:
            sfn11 = sfn
        else:
            sfn11 = self._make_sfn(name, used)
            if sfn11.upper() != sfn.upper():
                entries += self._lfn_entries(name, sfn11)
        clusters = self.alloc_chain(len(data))
        self.write_clusters(clusters, data)
        entries.append(self._entry(sfn11, 0x20, clusters[0], len(data), mtime or _t.time()))
        slots = self.dir_slots(dir_cluster, len(entries), dir_cluster)
        self._write_slots(dir_cluster, slots, entries)
        self.fat_flush()
        return sfn11

    def replace_file(self, dir_cluster, name, data, mtime=None):
        """同名覆盖：找到原目录项位置就地改写，簇重新分配。"""
        import time as _t
        self.fat_load()
        for ci, off, e11, nm, attr, cl, sz in self.entries_with_offsets(dir_cluster):
            if attr & 0x10 or (attr & 0x08):
                continue
            if nm != name and nm.lower() != name.lower():
                continue
            if cl:
                self.free_chain(cl)
            clusters = self.alloc_chain(len(data))
            self.write_clusters(clusters, data)
            chain = self.chain(dir_cluster)
            base = self.cluster_off(chain[ci]) + off
            e = bytearray(self.read(base, 32))
            t, d = self._dos_time(mtime or _t.time())
            e[20:22] = struct.pack('<H', (clusters[0] >> 16) & 0xffff)
            e[26:28] = struct.pack('<H', clusters[0] & 0xffff)
            e[28:32] = struct.pack('<I', len(data))
            e[22:24] = struct.pack('<H', t)
            e[24:26] = struct.pack('<H', d)
            self.write(base, bytes(e))
            self.fat_flush()
            return True
        return False

    def delete(self, dir_cluster, name):
        self.fat_load()
        hit = False
        for ci, off, e11, nm, attr, cl, sz in self.entries_with_offsets(dir_cluster):
            if nm in ('.', '..') or (attr & 0x08):
                continue
            if nm != name and nm.lower() != name.lower():
                continue
            if attr & 0x10 and cl:
                self._free_subtree(cl)
            elif cl:
                self.free_chain(cl)
            chain = self.chain(dir_cluster)
            base = self.cluster_off(chain[ci]) + off
            self.write(base, b'\xe5')
            hit = True
        if hit:
            self.fat_flush()
        return hit

    def _free_subtree(self, cluster):
        for e in self.read_dir(cluster):
            cl = struct.unpack('<H', e['raw'][20:22])[0] << 16 | struct.unpack('<H', e['raw'][26:28])[0]
            if e['name'] in ('.', '..'):
                continue
            if e['attr'] & 0x10 and cl:
                self._free_subtree(cl)
            elif cl:
                self.free_chain(cl)
        self.free_chain(cluster)

    def mkdir(self, dir_cluster, name, mtime=None):
        import time as _t
        self.fat_load()
        used = self.dir_used_names(dir_cluster)
        sfn = self._norm(name)
        ok = self._sfn_ok(name)
        entries = []
        if ok and sfn.upper() not in used:
            sfn11 = sfn
        else:
            sfn11 = self._make_sfn(name, used)
            entries += self._lfn_entries(name, sfn11)
        clusters = self.alloc_chain(self.cluster_size)
        c = clusters[0]
        mt = mtime or _t.time()
        dot = self._entry(b'.          ', 0x10, c, 0, mt)
        dotdot = self._entry(b'..         ', 0x10, 0 if dir_cluster == self.root_cluster else dir_cluster, 0, mt)
        self.write(self.cluster_off(c), dot + dotdot + b'\x00' * (self.cluster_size - 64))
        entries.append(self._entry(sfn11, 0x10, c, 0, mt))
        slots = self.dir_slots(dir_cluster, len(entries), dir_cluster)
        self._write_slots(dir_cluster, slots, entries)
        self.fat_flush()
        return c

    @staticmethod
    def _norm(name):
        base, _, ext = name.rpartition('.')
        if not base:
            base, ext = name, ''
        try:
            b = base.encode('gbk').ljust(8, b' ')[:8]
            e = ext.encode('gbk').ljust(3, b' ')[:3]
        except Exception:
            return None
        return b + e

    def import_tree(self, src, log=print, delete_missing=True, since=None):
        """把目录内容同步回卷：新增 → 建；内容变 → 覆盖；卷里多出来的 → 删。
        delete_missing=False 时只增/只改，不删卷里多出来的东西（空闲态补同步用）。
        since=<epoch> 时只处理修改时间晚于它的条目（导出前抢救刚拖进来的文件用）。"""
        self.fat_load()
        self._import_dir(self.root_cluster, src, '/', log, delete_missing, since)
        self.fat_flush()

    def _import_dir(self, cluster, path, rel, log, delete_missing=True, since=None):
        ents = {nm: {'attr': attr, 'cluster': cl, 'size': sz}
                for ci, off, e11, nm, attr, cl, sz in self.entries_with_offsets(cluster)
                if nm not in ('.', '..') and not (attr & 0x08)}
        local = sorted(os.listdir(path))
        if since is not None:
            local = [nm for nm in local
                     if os.path.getmtime(os.path.join(path, nm)) > since]
        for nm in local:
            full = os.path.join(path, nm)
            e = ents.get(nm)
            if os.path.isdir(full):
                if e is None:
                    sub = self.mkdir(cluster, nm, os.path.getmtime(full))
                    log('  + 目录 %s%s' % (rel, nm))
                elif e['attr'] & 0x10:
                    sub = e['cluster']
                else:
                    self.delete(cluster, nm)
                    sub = self.mkdir(cluster, nm, os.path.getmtime(full))
                    log('  ~ 目录 %s%s（原为文件）' % (rel, nm))
                self._import_dir(sub, full, rel + nm + '/', log, delete_missing, since)
            else:
                data = open(full, 'rb').read()
                if e is None:
                    self.add_file(cluster, nm, data, os.path.getmtime(full))
                    log('  + 文件 %s%s  %d 字节' % (rel, nm, len(data)))
                elif e['attr'] & 0x10:
                    self.delete(cluster, nm)
                    self.add_file(cluster, nm, data, os.path.getmtime(full))
                    log('  ~ 文件 %s%s（原为目录）' % (rel, nm))
                else:
                    old = b''.join(self.cread(c) for c in self.chain(e['cluster']))[:e['size']]
                    if old != data:
                        self.replace_file(cluster, nm, data, os.path.getmtime(full))
                        log('  * 覆盖 %s%s  %d → %d 字节' % (rel, nm, e['size'], len(data)))
        if not delete_missing:
            return
        for nm, e in ents.items():
            if nm not in local:
                self.delete(cluster, nm)
                log('  - 删除 %s%s' % (rel, nm))



EXPORT_STAMP = os.path.join(WORK, ".export_stamp")


def _export_rescue():
    """导出会整个清空 usbdisk 文件夹再按卷内容重建。
    用户可能在上一次导出之后、这一次挂载之前就往文件夹里拖了东西——那些文件
    这时还只存在于文件夹里，直接 rmtree 就把它们抹掉了（表现为"明明拷进去了，
    设备里却没有"）。这里先把这些"比上次导出还新"的文件写回卷，再重建。
    恢复后照常产出页级补丁，让运行中的固件也能拿到。"""
    try:
        stamp = os.path.getmtime(EXPORT_STAMP)
    except OSError:
        stamp = 0          # 还没导出过：文件夹里的东西一律当作要救的
    if not os.path.isdir(USB_DIR):
        return 0
    fresh = []
    for dp, dns, fns in os.walk(USB_DIR):
        for nm in fns:
            p = os.path.join(dp, nm)
            try:
                if stamp <= 0 or os.path.getmtime(p) > stamp:
                    fresh.append(p)
            except OSError:
                pass
    if not fresh:
        return 0
    try:
        v = Vol(NAND, writable=True)
        rb = _new_rollback_path()
        v.import_tree(USB_DIR, log=lambda s: ulog(s.strip()),
                      delete_missing=False, since=stamp)
        nresc = v.commit(patch_path=NAND_PATCH, rollback_path=rb)
        if nresc and rb and os.path.exists(rb):
            _prune_nand_backups()
            ulog("导出前抢救回滚备份：%s" % os.path.basename(rb))
    except Exception as e:
        ulog("导出前抢救失败（%d 个新文件没写回）：%r" % (len(fresh), e))
        return 0
    ulog("导出前抢救：文件夹里有 %d 个新文件，已先写回 NAND" % len(fresh))
    if os.path.exists(NAND_PATCH):
        try:
            if os.path.exists(NAND_RELOAD_DONE):
                os.unlink(NAND_RELOAD_DONE)
            with open(NAND_RELOAD, "w") as f:
                f.write("1")
        except OSError:
            pass
    return len(fresh)


def usb_export():
    """把 C: 卷展开成普通文件夹（用户直接拖文件进出）。"""
    _export_rescue()
    if os.path.isdir(USB_DIR):
        shutil.rmtree(USB_DIR)
    os.makedirs(USB_DIR, exist_ok=True)
    v = Vol(NAND)
    v.export(USB_DIR)
    try:
        names = sorted(os.listdir(USB_DIR))
    except OSError:
        names = []
    ulog("导出 C: 卷 → work/usbdisk（%d 项）：%s" % (len(names), " | ".join(names)))
    try:
        open(EXPORT_STAMP, "w").close()
    except OSError:
        pass
    _idle_sig[0] = _tree_sig(USB_DIR)
    return USB_DIR


def _new_rollback_path():
    """本次写回的回滚备份路径（backups/nand/rollback-<时间戳>.nr01），同名顺延不覆盖。"""
    try:
        os.makedirs(NAND_BACKUP_DIR, exist_ok=True)
    except OSError as e:
        ulog("创建 NAND 备份目录失败：%r" % (e,))
        return None
    base = "rollback-" + time.strftime("%Y%m%d-%H%M%S")
    p = os.path.join(NAND_BACKUP_DIR, base + ".nr01")
    k = 1
    while os.path.exists(p):
        k += 1
        p = os.path.join(NAND_BACKUP_DIR, "%s_%02d.nr01" % (base, k))
    return p


def _prune_nand_backups():
    """只保留最近 NAND_BACKUP_KEEP 份 .nr01 回滚备份（旧的先删）。"""
    try:
        fs = sorted(f for f in os.listdir(NAND_BACKUP_DIR) if f.endswith(".nr01"))
    except OSError:
        return
    for f in (fs[:-NAND_BACKUP_KEEP] if len(fs) > NAND_BACKUP_KEEP else []):
        try:
            os.unlink(os.path.join(NAND_BACKUP_DIR, f))
        except OSError:
            pass


def _request_nand_reload(timeout=3.0, why="写回后"):
    """请模型重新装载镜像（有 NP01 补丁就只贴那几页，没有就整盘重读），并等它回 done。
    模型在 tick 里每 ~100ms 看一次 nandreload.req；只有拿到 done 才说明运行中的固件
    之后读到的是宿主刚写回的卷内容。等不到再用 ctl 的 nandreload 兜一次。"""
    try:
        if os.path.exists(NAND_RELOAD_DONE):
            os.unlink(NAND_RELOAD_DONE)
    except OSError:
        pass
    t0 = time.time()
    ok = False
    try:
        with open(NAND_RELOAD, "w") as f:
            f.write("1")
    except OSError as e:
        ulog("写重载请求失败：%r" % (e,))
    while time.time() - t0 < timeout:
        if os.path.exists(NAND_RELOAD_DONE):
            ok = True
            break
        time.sleep(0.02)
    if not ok:
        try:
            push("nandreload")      # 兜底：同一个 reload 入口，走 ctl 命令
        except Exception:
            pass
        t1 = time.time()
        while time.time() - t1 < 1.0:
            if os.path.exists(NAND_RELOAD_DONE):
                ok = True
                break
            time.sleep(0.02)
    ms = (time.time() - t0) * 1000
    ulog("%s卷重载%s（%.0f ms）" % (why, "已确认" if ok else "未确认", ms))
    if not ok:
        ulog("警告：卷重载未确认——运行中的固件可能仍读到旧卷内容，必要时重启服务")
    return ok


def usb_sync(delete_missing=True, why="拔线"):
    """把文件夹内容写回 C: 卷（新增/覆盖/删除），只提交被改动的页。
    写回前把改动页的旧内容留一份 .nr01 回滚备份（backups/nand/）。"""
    ulog("写回开始（%s，delete_missing=%s）" % (why, delete_missing))
    v = Vol(NAND, writable=True)
    rb = _new_rollback_path()
    def _lg(s):
        print("[usb]" + s)
        ulog(s.strip())
    try:
        v.import_tree(USB_DIR, log=_lg, delete_missing=delete_missing)
        n = v.commit(patch_path=NAND_PATCH, rollback_path=rb)
    except Exception as e:
        ulog("写回失败：%r" % (e,))
        raise
    if n and rb and os.path.exists(rb):
        _prune_nand_backups()
        ulog("回滚备份：%s（%d 字节，%d 个变更页）" %
             (os.path.basename(rb), os.path.getsize(rb), n))
    ulog("写回完成：%d 个变更页，补丁 %s" % (n, "已生成" if os.path.exists(NAND_PATCH) else "未生成"))
    usb_verify()
    return n


def usb_verify():
    """写回后重新读一遍卷根目录，把条目名列出来。
    用来区分两种"看不见新文件"：写回没成（列表里没有），还是固件缓存没刷新（列表里有）。"""
    try:
        v = Vol(NAND)
        v.fat_load()
        names = [nm for ci, off, e11, nm, attr, cl, sz in v.entries_with_offsets(v.root_cluster)
                 if nm not in ('.', '..') and not (attr & 0x08)]
        ulog("NAND 根目录实际内容（%d 项）：%s" % (len(names), " | ".join(names)))
        return names
    except Exception as e:
        ulog("读回根目录失败：%r" % (e,))
        return []


# 空闲态补同步：文件夹在、设备没接管时，只要用户往文件夹里拷/改东西，
# 就直接写进 NAND（只增只改不删），不用再走一遍"插线→拔线"。
_idle_sig = [None]


def _tree_sig(root):
    """目录指纹：相对路径 / 大小 / 修改时间。够快，也能抓到同名覆盖。"""
    sig = []
    try:
        for dp, dns, fns in os.walk(root):
            for nm in dns:
                sig.append((os.path.relpath(os.path.join(dp, nm), root), -1, 0))
            for nm in fns:
                p = os.path.join(dp, nm)
                try:
                    st = os.stat(p)
                except OSError:
                    continue
                sig.append((os.path.relpath(p, root), st.st_size, int(st.st_mtime)))
    except OSError:
        return None
    return tuple(sorted(sig))


def usb_idle_watch():
    while True:
        time.sleep(1.5)
        try:
            # 与拔线写回互斥：否则拔线后 on 刚翻 False 的瞬间，监视线程会拿旧的
            # 指纹把同一批文件再写回一遍（重复出补丁、重复重载）。
            with usb_lock:
                if usb_state["on"] or not os.path.isdir(USB_DIR):
                    _idle_sig[0] = _tree_sig(USB_DIR) if os.path.isdir(USB_DIR) else None
                    continue
                sig = _tree_sig(USB_DIR)
                if sig is None:
                    continue
                if _idle_sig[0] is None:
                    _idle_sig[0] = sig          # 启动时先记录，不把旧残留当改动
                    continue
                if sig == _idle_sig[0]:
                    continue
                _idle_sig[0] = sig
                ulog("检测到 usbdisk 文件夹被改动（设备未接管）→ 只增不改删地写回")
                n = usb_sync(delete_missing=False, why="空闲文件夹改动")
                if n:
                    _request_nand_reload(timeout=2.0, why="空闲补同步后")
        except BaseException as e:
            # 同上：空闲补同步线程也必须永不静默退出
            ulog("空闲补同步出错（继续巡检）：%r" % (e,))


# ---- U 盘面板（云服务器/手机上用，替代"弹本地文件夹"）----
def _usb_path(rel):
    rel = (rel or "/").replace("\\", "/")
    p = os.path.normpath(os.path.join(USB_DIR, rel.lstrip("/")))
    base = os.path.normpath(USB_DIR)
    if p != base and not p.startswith(base + os.sep):
        raise ValueError("路径越界")
    return p


def usb_list(rel):
    p = _usb_path(rel)
    if not os.path.isdir(p):
        raise ValueError("不是目录")
    items = []
    for nm in os.listdir(p):
        fp = os.path.join(p, nm)
        try:
            st = os.stat(fp)
        except OSError:
            continue
        items.append({"name": nm, "dir": os.path.isdir(fp),
                      "size": st.st_size, "mtime": int(st.st_mtime)})
    items.sort(key=lambda x: (not x["dir"], x["name"].lower()))
    return items


def usb_save(rel_dir, name, data):
    name = os.path.basename(name.replace("\\", "/"))
    if not name or name in (".", ".."):
        raise ValueError("文件名非法")
    d = _usb_path(rel_dir)
    os.makedirs(d, exist_ok=True)
    with open(os.path.join(d, name), "wb") as f:
        f.write(data)
    return name


def usb_mkdir(rel_dir, name):
    name = os.path.basename(name.replace("\\", "/"))
    if not name:
        raise ValueError("目录名非法")
    d = _usb_path(rel_dir)
    os.makedirs(os.path.join(d, name), exist_ok=True)
    return name


def usb_rm(rel):
    p = _usb_path(rel)
    if os.path.normpath(p) == os.path.normpath(USB_DIR):
        raise ValueError("不能删根目录")
    if os.path.isdir(p):
        shutil.rmtree(p)
    elif os.path.exists(p):
        os.unlink(p)
    return True


def _raw_now(timeout=1.5):
    """取一帧原始 RGB（240x320x3），拿不到返回空。"""
    push("shot")
    if not wait_ok(timeout):
        return b""
    try:
        with open(NOW_RAW, "rb") as f:
            return f.read()
    except OSError:
        return b""


def _has_tabbar(raw):
    """顶部 tab 行（y 4..24）的黄色像素够多 = 站在桌面或某个分页上；
    没有 tab 栏 = 应用页或提示页。None 表示这帧没取到。"""
    if len(raw) < 240 * 320 * 3:
        return None
    n = 0
    for y in range(4, 25):
        base = y * 720
        for x in range(240):
            r = raw[base + x * 3]
            g = raw[base + x * 3 + 1]
            b = raw[base + x * 3 + 2]
            if r > 130 and 110 < g < 200 and b < 90:
                n += 1
    return n > 200


def _qemu_pid():
    p = state.get("proc")
    return p.pid if (p is not None and p.poll() is None) else None


def _freeze(on):
    """SIGSTOP/SIGCONT：把 QEMU 原地停住/放开。
    真机进 U 盘模式是 USB 控制器接管存储、CPU 不再跑文件系统；这里用冻结来对齐这个语义：
    进程还在、RAM 不丢、NAND 不再被写，拔线后原地继续，不重新开机。"""
    pid = _qemu_pid()
    if pid is None:
        return
    try:
        os.kill(pid, signal.SIGSTOP if on else signal.SIGCONT)
    except ProcessLookupError:
        pass


def usb_plug(on, why="面板开关"):
    with usb_lock:
        return _usb_plug(on, why)


def _usb_plug(on, why="面板开关"):
    """插/拔 USB 数据线：只动固件的连线检测脚（bank0 +0x00C bit11），不重启、不重开机。
    插线本身不等于进 U 盘模式——真机插着线待在桌面上只是充电；只有设备进到"U 盘"页，
    固件才会把存储交给电脑。所以这里只置脚，"冻结+导出卷"由 transfer_start() 负责。"""
    if on == usb_state["cable"]:
        return usb_state["msg"]
    if _qemu_pid() is None:
        return "模拟器没有在运行"
    usb_state["cable"] = bool(on)
    push("usb %d" % (1 if on else 0))
    usb_state["msg"] = ""          # 插拔只做动作，不往界面写说明文字
    print("[usb] " + usb_state["msg"])
    return usb_state["msg"]


def transfer_start():
    """设备已经在 U 盘页、线也插着 → 这一次才真正"交出存储"：抓帧、冻结 CPU、导出卷。
    这一步不改变任何设备状态，只是把已连接状态下的卷做成可编辑的文件夹。
    整个过程持 usb_lock：导出（会清空文件夹）和拔线写回不能交错，否则刚上传的文件
    会在写回之后被一次迟到的导出清掉。"""
    with usb_lock:
        return _transfer_start()


def _transfer_start():
    if usb_state["on"]:
        return usb_state["msg"]
    if _qemu_pid() is None:
        return "模拟器没有在运行"
    if not usb_state["cable"]:
        return "线已经拔了，不导出"
    try:
        shot(1.5)        # 抓一张"已连接"画面：冻结期间前端就盯着这一帧
        state["drawn"] = True
        usb_state["frame_dirty"] = True   # 高 RTT 前端只认 X-Changed=1，确保必然刷到"已连接"画面
    except Exception:
        pass
    # 只在"导出这一下"冻结：真机进 U 盘模式时 CPU 并不停，是 USB 控制器接管存储，
    # 固件仍在自己那套状态机里跑（所以它能看到插线/拔线的电平变化并去做重挂载）。
    # 以前整段会话都冻着，固件既看不到"已连接"的跳变、也看不到"拔线"的跳变，
    # 于是它 RAM 里的目录缓存永远不刷新——这才是"拔线后看不见新文件"的根。
    # 无论导出成功、VolError 还是任何异常，都必须在 finally 里解冻；
    # 早先 freeze 之后只有 except Exception 且 _freeze(False) 写在 try 外，
    # 一旦 Vol 抛 SystemExit（BaseException）就会把 QEMU 永久 SIGSTOP。
    _freeze(True)
    try:
        usb_export()
    except BaseException as e:
        msg = "导出 C: 卷失败：%s" % e
        print("[usb] " + msg, flush=True)
        ulog(msg)
        usb_state["msg"] = msg
        return msg
    finally:
        _freeze(False)
    note = os.path.join(WORK, "U盘说明.txt")
    try:
        with open(note, "w", encoding="gbk") as f:
            f.write("这个文件夹就是真机 C: 盘。\r\n"
                    "往里拖文件 = 往优盘里拷；删掉文件 = 从优盘删。\r\n"
                    "改完回页面把【USB 线】开关拨到“拔下”，内容会写进模拟器的 NAND，设备原地继续跑。\r\n")
    except OSError:
        pass
    if os.name == "nt" or os.environ.get("DISPLAY"):
        try:
            if os.name == "nt":
                os.startfile(USB_DIR)
            else:
                subprocess.Popen(["xdg-open", USB_DIR], stdout=subprocess.DEVNULL,
                                 stderr=subprocess.DEVNULL)
        except Exception:
            pass
    usb_state["on"] = True
    ulog("已接管存储：CPU 冻结，卷已导出为 work/usbdisk（现在往里拷文件）")
    usb_state["msg"] = "已连到电脑：在页面里的 U 盘面板中增删文件"
    print("[usb] " + usb_state["msg"])
    return usb_state["msg"]


def usb_open():
    """手动打开 U 盘管理面板（用户点【优盘管理】才调用，绝不自动弹窗、不拔线）。
    线已插上但卷还没导出（watch 尚未跑到）时补做一次导出；不改变连线状态。"""
    with usb_lock:
        return _usb_open()


def _usb_open():
    if _qemu_pid() is None:
        return {"ok": False, "msg": "模拟器没有在运行"}
    if not usb_state["cable"]:
        return {"ok": False, "msg": "USB 线未连接"}
    if not usb_state["on"]:
        # 遵守既有授权：只有从【工具→U 盘】图标进入才交出存储；
        # 与电脑同步/刷机等同样会显示“已连接”的入口不能借这个按钮挂卷。
        if not usb_state.get("armed"):
            return {"ok": False, "msg": "请先在设备的【工具】页点【U 盘】图标，再打开优盘管理"}
        msg = _transfer_start()
        if not usb_state["on"]:
            return {"ok": False, "msg": msg or "U盘未就绪"}
    return {"ok": True, "on": True, "msg": usb_state["msg"] or "已连到电脑"}


def usb_unplug():
    with usb_lock:
        return _usb_unplug()


def _usb_unplug():
    """拔线：若有未写回的卷先写回 → 放开冻结 → 检测脚拉低。固件实测会自己退回工具页。"""
    n = 0
    reload_ok = True
    ulog("拔线请求（on=%s cable=%s）" % (usb_state["on"], usb_state["cable"]))
    if not usb_state["on"]:
        ulog("注意：这次没有接管过存储（on=False），卷没有写回——"
             "如果此时往 usbdisk 拷过文件，那些文件不会进设备（空闲补同步会兜住，最多 1.5 秒后写回）")
    if usb_state["on"]:
        # 与 _transfer_start() 同理：写回路径的任何异常都不能把 QEMU 留在 SIGSTOP。
        _freeze(True)          # 写回期间不让固件碰 NAND（宿主改镜像的同一瞬间它可能在写）
        try:
            n = usb_sync()
        except BaseException as e:
            print("[usb] 写回失败：%s" % e, flush=True)
            ulog("写回失败：%s" % e)
        finally:
            _freeze(False)
        # 让模型重新装载卷（有 NP01 补丁就只贴那几页，否则整盘重读），
        # 保证之后真正读盘的路径拿到宿主刚写回的内容。必须解冻后模型才会处理请求
        # （SIGSTOP 期间进程是停的），这里等它回 done 标记；拿不到会再用 ctl 兜一次。
        # 注意：固件把 C: 的目录/FAT 缓存在 RAM 里，这一条不能替它刷新已缓存的目录列表。
        reload_ok = _request_nand_reload(timeout=3.0, why="拔线写回后")
        print("[usb] 卷重载%s" % ("已确认" if reload_ok else "未确认"))
        usb_state["on"] = False
        ulog("补丁确认后再拉低引脚（固件在运行中看到 1→0）" if reload_ok else
             "卷重载未确认，仍拉低引脚（固件可能仍看到旧卷）")
    usb_state["cable"] = False
    usb_state["hits"] = 0
    usb_state["cool_until"] = time.time() + 8.0
    usb_state["frame_dirty"] = True    # 退回工具页的首帧必须推给高 RTT 前端
    push("usb 0")
    time.sleep(0.9)                     # 等固件退回工具页
    usb_state["msg"] = ("已拔线，写回 %d 个变更页" % n) if n or usb_state["on"] else "USB 线已拔下"
    if not reload_ok:
        usb_state["msg"] += "（卷重载未确认，必要时重启服务）"
    # 刚写回的内容就是文件夹当前内容，刷新空闲监视指纹，避免 1.5s 后重复写回一遍
    try:
        _idle_sig[0] = _tree_sig(USB_DIR)
    except Exception:
        pass
    print("[usb] " + usb_state["msg"])
    return usb_state["msg"]


def _arm_from_tap():
    """只有"点了工具页的【U 盘】图标"才允许把卷挂成 U 盘；此后任何一次点屏幕
    （包括数据传输里三个选项、任何按钮）都立刻取消这个许可。
    这样 数据传输 → 与电脑同步 / 系统程序更新 / 系统资料更新 这三条刷机入口都不会弹文件面板，
    哪怕它们同样会让固件去死读引脚 11、同样显示"请在电脑上安全删除硬件"。"""
    p = state.get("pendn")
    state["pendn"] = None
    if not p:
        return
    def near(a, b, r=26):
        return abs(a[0] - b[0]) <= r and abs(a[1] - b[1]) <= r
    if near(p, USB_ARM_PT):
        usb_state["armed"] = True
        print("[usb] 点了【U 盘】图标 → 允许挂载")
    else:
        if usb_state["armed"]:
            print("[usb] 离开 U 盘入口（点了别处）→ 不再挂载")
        usb_state["armed"] = False


def usb_watch():
    """只做一件事：线已经插上（用户拨了开关）、设备又进到 U 盘页时，接管存储并导出卷。
    它不会替用户插线——插不插由面板上的【USB 线】开关决定。
    判据：固件停在 U 盘页等插线时会紧循环读引脚 11，模型每 100ms 把该窗口读数与插线状态
    写进 usbwait.txt（"次数 是否已插线"）；其它页面次数为 0。"""
    while True:
        time.sleep(0.4)
        try:
            if usb_state["on"] or pwr["off"] or _qemu_pid() is None:
                usb_state["hits"] = 0
                continue
            try:
                d = open(USB_WAIT).read().split()
                rate, conn = int(d[0]), int(d[1])
            except (OSError, IndexError, ValueError):
                usb_state["hits"] = 0
                continue
            # conn=1 表示固件已在"请在电脑上安全删除硬件后再拔线"状态；此时若计数还在跳，
            # 说明固件在等电脑侧动作，我们直接接管导出即可（不额外发任何设备指令）。
            if not usb_state["cable"]:
                usb_state["hits"] = 0
                continue
            # 判据只能用"固件在 U 盘页死读引脚 11"这一个特征：该页每 100ms 能到数千次，
            # 普通页面最多个位数。以前把阈值放在 rate>=8（还带上 conn），工具页偶然的小轮询
            # 也会命中，于是反复 SIGSTOP 冻结 + 写回，表现为整机定格。
            busy = rate >= 300
            if not busy:
                usb_state["hits"] = 0
                continue
            # 数据传输→与电脑同步 也是同一种"已连到电脑"屏，固件同样死读引脚 11，
            # 但它属于刷机/同步入口，不能把卷挂成 U 盘（用户明确要求）。
            if not usb_state["armed"]:
                usb_state["hits"] = 0
                usb_state["msg"] = "设备在【与电脑同步/刷机】状态：这个入口不挂 U 盘；要用 U 盘请从工具页的【U 盘】图标进入"
                if usb_state.get("_said") != "unarmed":
                    usb_state["_said"] = "unarmed"
                    ulog("看到固件在 U 盘/同步页死读引脚 11，但没有从【U 盘】图标进来 → 不挂载")
                continue
            usb_state["_said"] = ""
            usb_state["hits"] += 1
            if usb_state["hits"] >= 2 and time.time() > usb_state["cool_until"]:
                usb_state["hits"] = 0
                usb_state["armed"] = False      # 一次连接只认一次，避免状态粘住
                print("[usb] 线已插上且设备进入 U 盘页 → 导出卷（rate=%d conn=%d）" % (rate, conn))
                transfer_start()
        except BaseException as e:
            # 绝不让监视线程因 BaseException（SystemExit/KeyboardInterrupt 等）静默退出：
            # 以前 usb_watch 只捕 Exception，Vol 抛 SystemExit 时线程直接死掉。
            print("[usbwatch] 继续巡检：%r" % (e,), flush=True)


INDEX = """<!DOCTYPE html><html lang="zh-CN"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1,maximum-scale=1,user-scalable=no">
<title>好记星 V100 · 模拟器</title>
<link rel="icon" href="data:,">
<style>
 html,body{margin:0;height:100%;background:#10161c;color:#dfe9ee;touch-action:manipulation;-webkit-text-size-adjust:100%;
   font-family:-apple-system,"PingFang SC","Microsoft YaHei",sans-serif}
 body{display:flex;flex-direction:column;align-items:center;justify-content:center;gap:10px;padding:8px;box-sizing:border-box}
 /* 机身/屏幕边框尺寸固定 300x400（=240x320 的 3:4），横屏页只让画面在框内旋转，
    绝不再把边框也拉成横向 */
 #wrap{background:#0a0f13;border:1px solid #22323f;border-radius:10px;padding:8px;
   width:300px;height:400px;position:relative;overflow:hidden;flex:0 0 auto}
 #scr.land{position:absolute;left:50%;top:50%;width:400px;height:300px;
   margin-left:-200px;margin-top:-150px;transform:rotate(-90deg)}
 #scr{width:300px;height:400px;image-rendering:pixelated;display:block;cursor:crosshair;touch-action:none;
   user-select:none;-webkit-user-select:none;-moz-user-select:none;-webkit-user-drag:none;user-drag:none;
   -webkit-touch-callout:none;pointer-events:auto}
 .row{display:flex;gap:6px;flex-wrap:wrap;justify-content:center;max-width:340px}
 /* USB 线开关：它是"线插没插"，属于机外的东西，所以放在前端而不是设备按键里 */
 .sw{display:flex;align-items:center;gap:8px;font-size:12px;color:#9fb7c3;background:#132029;
     border:1px solid #2b4353;border-radius:8px;padding:6px 10px;cursor:pointer;user-select:none}
 .sw input{display:none}
 .sw .track{width:34px;height:18px;border-radius:9px;background:#243642;position:relative;transition:.15s}
 .sw .track:after{content:"";position:absolute;top:2px;left:2px;width:14px;height:14px;border-radius:50%;background:#7d94a1;transition:.15s}
 .sw input:checked+.track{background:#1f6f43}
 .sw input:checked+.track:after{left:18px;background:#eaf7f0}
 .sw b{color:#7fe0a8;font-weight:600}
 /* HOLD 与 USB 同为机身拨动开关形态，锁定时用琥珀色区分 */
 #bholdsw input:checked+.track{background:#8a5a1f}
 #bholdsw input:checked+.track:after{background:#fff4e0}
 /* 优盘管理：未插线时灰色不可按；插线后可点开/关文件管理弹窗（关窗不拔线） */
 #busb:disabled{opacity:.45;cursor:not-allowed;background:#121b22;border-color:#22323f;color:#647884;box-shadow:none}
 #busb:not(:disabled){color:#7fe0a8;border-color:#2c8a58}
 button{background:#132029;border:1px solid #2b4353;color:#9fb7c3;border-radius:8px;padding:7px 11px;font-size:12px;cursor:pointer;-webkit-user-select:none;user-select:none;-webkit-touch-callout:none;touch-action:none}
 button:active{background:#1d3543;color:#fff}
 button:disabled:active{background:#121b22;color:#647884}
 #log{font-size:12px;color:#6f8794;min-height:16px;text-align:center}
 #sndtip{position:fixed;left:50%;bottom:12px;transform:translateX(-50%);background:#b9531d;color:#fff;font-size:13px;padding:8px 16px;border-radius:20px;z-index:20;display:none;box-shadow:0 2px 10px rgba(0,0,0,.45);touch-action:manipulation;-webkit-user-select:none;user-select:none}
 #sndtip.on{display:block}
 /* 真机按键区：上/下/左/右围绕中间确认键，播放/停止分列左右（参照好记星 V100 真机）；
    按键大小与下方辅助键完全一致，仅位置按真机方向排列 */
 #pad{display:grid;grid-template-columns:repeat(5,48px);grid-template-rows:repeat(3,33px);
   gap:5px;justify-content:center;align-items:center;padding-top:2px;max-width:340px}
 #pad button{width:48px;height:33px;padding:0;font-size:12px;border-radius:8px;
   display:flex;align-items:center;justify-content:center;line-height:1;
   transition:background .12s,border-color .12s,box-shadow .12s,color .12s}
 #pad #bPlay{grid-column:1;grid-row:2}
 #pad #bStop{grid-column:5;grid-row:2}
 #pad #bL{grid-column:2;grid-row:2}
 #pad #bU{grid-column:3;grid-row:1}
 #pad #bok{grid-column:3;grid-row:2}
 #pad #bD{grid-column:3;grid-row:3}
 #pad #bR{grid-column:4;grid-row:2}
 /* 键盘灯：仅表示模型里固件 GPIO 引脚 0x17 输出的真实灯态，只有真机这 7 个按键泛蓝光 */
 #pad button.klit{background:#163f61;border-color:#4aa3e0;color:#eaf7ff;
   box-shadow:0 0 10px rgba(74,163,224,.75),inset 0 0 8px rgba(90,180,255,.35)}
 #toprow{flex-wrap:nowrap;gap:4px}
 #toprow button{width:42px;padding:7px 0}
 #toprow .sw{padding:6px 5px;gap:4px;font-size:11px}
 #toprow .track{width:30px;height:16px}
 #toprow .track:after{width:12px;height:12px}
 #toprow .sw input:checked+.track:after{left:16px}
 #keys{position:relative;padding-top:8px;gap:6px}
 #usbmask{position:fixed;inset:0;background:rgba(6,10,14,.92);display:none;align-items:center;justify-content:center;z-index:9}
 #usbmask.on{display:flex}
 #usbbox{width:min(340px,92vw);max-height:86vh;overflow:auto;background:#0e1720;border:1px solid #2b4353;border-radius:12px;padding:14px;font-size:13px;line-height:1.6;color:#cfe0ea}
 #usbbox b{color:#7fe0a8}
 #usblist{max-height:44vh;overflow:auto;border:1px solid #22323f;border-radius:8px;margin-top:8px}
 .uitem{display:flex;align-items:center;gap:8px;padding:8px;border-bottom:1px solid #17242e;font-size:12px}
 .uitem:active{background:#16232c}
 .uname{flex:1;overflow:hidden;text-overflow:ellipsis;white-space:nowrap;color:#cfe0ea}
 .usize{color:#6f8794;font-size:11px;white-space:nowrap}
 .udel{color:#d98a6a;padding:0 4px}
 .ubtn{display:inline-block;background:#132029;border:1px solid #2b4353;color:#9fb7c3;border-radius:8px;padding:7px 11px;font-size:12px}
</style></head><body data-off="0">
<div id="wrap"><canvas id="scr" width="240" height="320"></canvas></div>
<div class="row" id="toprow">
  <button id="bpwr" style="font-weight:700;color:#fff;background:#c0392b" title="短按开机 / 长按 1 秒关机">电源</button>
  <button id="brb" title="强制重启：杀掉 QEMU 进程再拉起">重启</button>
  <label class="sw" title="相当于把 USB 数据线插到电脑上；线插着且设备进到“工具→U 盘”页，才会把盘交给电脑">
    <input type="checkbox" id="bcab"><span class="track"></span><span>USB</span>
  </label>
  <label class="sw" id="bholdsw" title="机身侧面 HOLD 拨动开关：打开后由固件显示“按键屏幕已锁定”并忽略触屏与按键">
    <input type="checkbox" id="bhold"><span class="track"></span><span>HOLD</span>
  </label>
  <button id="busb" disabled title="插上 USB 线后才能打开文件管理弹窗；关闭弹窗不会拔线">U盘</button>
</div>
<div id="pad">
  <button id="bU">↑</button>
  <button id="bPlay">播放</button>
  <button id="bL">←</button>
  <button id="bok">确认</button>
  <button id="bR">→</button>
  <button id="bStop">停止</button>
  <button id="bD">↓</button>
</div>
<div class="row" id="keys">
  <button id="bup">上翻</button>
  <button id="bdn">下翻</button>
  <button id="besc">ESC</button>
  <button id="bfn">功能(0x2A)</button>
</div>
<div id="usbmask"><div id="usbbox">
  <div style="font-size:15px;color:#fff;margin-bottom:2px">U 盘 · 真机 C: 盘</div>
  <div style="font-size:11px;color:#7f9aa8;margin-bottom:6px">这台模拟器在云上，所以盘在这儿给你：可以直接上传/下载/删除，跟在资源管理器里一样。</div>
  <div id="usbcwd" style="font-size:12px;color:#8fb0c0;margin-bottom:2px">/</div>
  <div id="usblist"></div>
  <div class="row" style="margin-top:8px;gap:6px">
    <label class="ubtn">上传文件<input id="usbfile" type="file" multiple hidden></label>
    <button id="usbmkdirb">新建文件夹</button>
    <button id="usbup">上一级</button>
  </div>
  <button id="busbok" style="width:100%;margin-top:10px;padding:10px;font-size:13px" title="只关闭文件管理窗口，USB 线保持连接，不拔线">关闭窗口（不拔线）</button>
</div></div>
<div id="log"></div>
<div id="sndtip">点一下这里开启声音</div>
<script>
/* U 盘：连线与弹窗分开。
   插不插"线"由【USB 线】开关决定；线插着且设备进到 工具→U 盘 页，服务端导出卷但**不再自动弹窗**。
   插线后【优盘管理】按钮变为可按，点击才打开/关闭文件管理弹窗；关闭弹窗不拔线，
   只有把开关拨回"拔下"才写回并断开。 */
(function(){
  var mask=document.getElementById('usbmask'),
      okb=document.getElementById('busbok'), busb=document.getElementById('busb'),
      on=false, busy=false;
  var listEl=document.getElementById('usblist'), cwdEl=document.getElementById('usbcwd'),
      fileEl=document.getElementById('usbfile');
  var cwd='/';
  function enc(p){return p.split('/').map(encodeURIComponent).join('/');}
  function fmt(n){return n<1024?n+' B':(n<1048576?(n/1024).toFixed(1)+' KB':(n/1048576).toFixed(1)+' MB');}
  function setUI(){ mask.className = on ? 'on' : ''; }
  function closePanel(){ if(on){ on=false; setUI(); shot(); } }
  function render(d){
    cwdEl.textContent = cwd;
    listEl.innerHTML='';
    if(d.err){ listEl.innerHTML='<div class="uitem"><span class="uname">'+d.err+'</span></div>'; return; }
    if(!d.items.length){ listEl.innerHTML='<div class="uitem"><span class="uname" style="color:#6f8794">（空）</span></div>'; }
    d.items.forEach(function(it){
      var full=(cwd==='/'?'/':cwd+'/')+it.name;
      var row=document.createElement('div'); row.className='uitem';
      var nm=document.createElement('span'); nm.className='uname';
      nm.textContent=(it.dir?'[目录] ':'')+it.name;
      var sz=document.createElement('span'); sz.className='usize'; sz.textContent=it.dir?'':fmt(it.size);
      var del=document.createElement('span'); del.className='udel'; del.textContent='删除';
      del.onclick=function(ev){ ev.stopPropagation();
        if(!confirm('删除 '+it.name+' ？')) return;
        fetch('/usb/rm?path='+encodeURIComponent(full),{method:'POST'}).then(function(r){return r.json()})
          .then(function(j){ if(j.err) alert(j.err); load(cwd); }); };
      row.appendChild(nm); row.appendChild(sz); row.appendChild(del);
      row.onclick=function(){
        if(it.dir){ load(full); }
        else { var a=document.createElement('a'); a.href='/usb/dl?path='+encodeURIComponent(full);
               a.download=it.name; document.body.appendChild(a); a.click(); a.remove(); }
      };
      listEl.appendChild(row);
    });
  }
  function load(p){
    cwd=p||'/';
    fetch('/usb/list?path='+encodeURIComponent(cwd)).then(function(r){return r.json()})
      .then(render).catch(function(){ listEl.innerHTML='<div class="uitem"><span class="uname">读取失败</span></div>'; });
  }
  /* 显示层：跟着 /usb/status 同步"USB 线"开关与 U 盘面板。
     真正的插线动作只由用户拨开关触发，不会因为点进 U 盘页就自己连上。 */
  var cab=document.getElementById('bcab'), lastCable=false;
  cab.onchange=function(){
    /* 写回/导出进行中不接受二次拨动；用上一次服务端确认的状态回滚开关，避免 UI 与后端脱节 */
    if(busy){ cab.checked=lastCable; return; }
    busy=true;
    if(!cab.checked) closePanel();
    req('/usb/cable?on='+(cab.checked?1:0),{method:'POST'},60000).then(function(r){return r.text()})
      .then(function(t){ busy=false; document.getElementById('log').textContent=t; poll(); })
      .catch(function(){ busy=false; poll(); });
  };
  function poll(){
    fetch('/usb/status').then(function(r){return r.json()}).then(function(j){
      lastCable=!!j.cable;
      /* 拔线写回/导出期间后端 cable 还没翻下去，绝不能让轮询把用户刚拨下的开关顶回"打开"：
         等请求落地后由 .then 调 poll() 再按最终状态同步，避免 关→开→关 抖动。 */
      if(!busy && document.activeElement!==cab){ cab.checked=!!j.cable; }
      busb.disabled = !j.cable;
      /* 拔线 / 设备退出 U 盘接管时收起弹窗；绝不因 j.on 自动打开弹窗 */
      if(!j.cable || !j.on) closePanel();
    }).catch(function(){});
  }
  setInterval(poll,1000); poll();
  /* 机身 HOLD 拨动开关：只发硬件输入线命令，锁定与输入屏蔽全由固件完成，前端绝不拦截点击/按键 */
  var bhold=document.getElementById('bhold'), lastHold=false, holdBusy=false;
  bhold.onchange=function(){
    holdBusy=true;
    req('/hold?on='+(bhold.checked?1:0),{method:'POST'},60000).then(function(r){return r.json()})
      .then(function(j){ holdBusy=false; bhold.checked=!!j.on; lastHold=!!j.on; bumpFrames(8); })
      .catch(function(){ holdBusy=false; bhold.checked=lastHold; });
  };
  busb.onclick=function(){
    if(busb.disabled || busy) return; busy=true;
    req('/usb/open',{method:'POST'},60000).then(function(r){return r.json()}).then(function(j){
      busy=false;
      if(j.ok && j.on){ on=true; setUI(); cwd='/'; load('/'); }
      document.getElementById('log').textContent=j.msg||'';
    }).catch(function(){busy=false; document.getElementById('log').textContent='打开 U 盘管理失败';});
  };
  mask.onclick=function(e){ if(e.target===mask) closePanel(); };
  /* 面板里只保留一个"关闭窗口（不拔线）"按钮：只收起面板，USB 保持连接、卷保持接通。
     真正拔线仍由顶部【USB】开关拨到关来触发写回。 */
  okb.onclick=function(){ closePanel(); };
  document.getElementById('usbup').onclick=function(){
    if(cwd==='/'||cwd==='') return load('/');
    var parts=cwd.split('/').filter(Boolean); parts.pop();
    load('/'+(parts.length?parts.join('/'):''));
  };
  document.getElementById('usbmkdirb').onclick=function(){
    var n=prompt('新文件夹名字');
    if(!n) return;
    fetch('/usb/mkdir?path='+encodeURIComponent(cwd)+'&name='+encodeURIComponent(n),{method:'POST'})
      .then(function(r){return r.json()}).then(function(j){ if(j.err) alert(j.err); load(cwd); });
  };
  fileEl.onchange=function(){
    var fs=Array.prototype.slice.call(fileEl.files||[]);
    if(!fs.length) return;
    var i=0;
    function next(){
      if(i>=fs.length){ fileEl.value=''; load(cwd); return; }
      var f=fs[i++];
      fetch('/usb/up?path='+encodeURIComponent(cwd)+'&name='+encodeURIComponent(f.name),
            {method:'POST',body:f}).then(function(r){return r.json()})
        .then(function(j){ if(j.err) alert(f.name+': '+j.err); next(); })
        .catch(function(){ alert(f.name+' 上传失败'); next(); });
    }
    next();
  };
  setUI();
})();
var im=document.getElementById('scr'), ictx=im.getContext('2d'), down=null, downT=0, lastMove=0, moving=false;
try{ictx.imageSmoothingEnabled=false; ictx.fillStyle='#fff'; ictx.fillRect(0,0,im.width,im.height);}catch(e){}
var MINPRESS=40;   /* 最短落笔时间(ms)：保证按下态被捕获；真正的最短按住由模型侧采样门限(60ms)兜底 */
/* 换帧（画布版）：BMP/PNG 整帧仍走隐藏图解码，成功后 drawImage 到画布；
   原始像素差分包由 applyRaw 按 8 行脏带直接更新 ImageData。 */
var VAPPLIED=0, VREQID=0, RAW_SID=Math.random().toString(36).slice(2);
var RAW_W=0, RAW_H=0, RAW_IMG=null, RAW_U32=null, NEEDFULL=true, FASTN=0;
function setOrient(w,h){
  if(w>h){ if(!im.classList.contains('land')) im.classList.add('land'); }
  else { if(im.classList.contains('land')) im.classList.remove('land'); }
}
var RAWWAIT=0;
function setImg(b, rid, keepRaw){if(!b||b.size<100)return;
  if(typeof rid!=='number') rid=++VREQID;
  if(rid<VAPPLIED) return;
  if(keepRaw) RAWWAIT++;
  var u=URL.createObjectURL(b), probe=new Image();
  probe.onload=function(){
    if(rid<VAPPLIED){URL.revokeObjectURL(u); if(keepRaw&&RAWWAIT>0)RAWWAIT--; return;}
    VAPPLIED=rid;
    var nw=probe.naturalWidth||240, nh=probe.naturalHeight||320;
    if(im.width!==nw||im.height!==nh){im.width=nw;im.height=nh;}
    try{ictx.drawImage(probe,0,0);}catch(e){}
    setOrient(nw,nh);
    if(keepRaw){
      /* 服务端对大改动改发无损 PNG（图像内容=当前原始帧，服务端 RAW_SESS 基线已同步到该帧）。
         这里用解码后的画布初始化差分层，后续小改动继续按 8 行脏带在它上面打补丁，无需再传整帧。 */
      try{
        RAW_IMG=ictx.getImageData(0,0,nw,nh);
        RAW_U32=new Uint32Array(RAW_IMG.data.buffer);
        RAW_W=nw; RAW_H=nh; NEEDFULL=false;
      }catch(e){ RAW_IMG=null; RAW_U32=null; NEEDFULL=true; }
      if(RAWWAIT>0) RAWWAIT--;
    }else{
      RAW_IMG=null; RAW_U32=null; NEEDFULL=true;   /* 下一帧让服务端重发原始全量基线 */
    }
    URL.revokeObjectURL(u);
  };
  probe.onerror=function(){URL.revokeObjectURL(u); if(keepRaw&&RAWWAIT>0)RAWWAIT--;};
  probe.src=u;
}
function applyRaw(ab){
  if(!ab||ab.byteLength<28)return false;
  var dv=new DataView(ab);
  if(dv.getUint32(0,true)!==0x52584A48)return false;
  var ver=dv.getUint32(4,true), w=dv.getUint32(8,true), h=dv.getUint32(12,true);
  var flags=dv.getUint32(16,true), nb=dv.getUint32(24,true);
  if(ver!==1||w<1||h<1||w*h!==240*320)return false;
  if((flags&1)!==0||!RAW_IMG||RAW_W!==w||RAW_H!==h||!RAW_U32){
    if(im.width!==w||im.height!==h){im.width=w;im.height=h;}
    RAW_IMG=ictx.createImageData(w,h);
    RAW_U32=new Uint32Array(RAW_IMG.data.buffer);
    RAW_W=w; RAW_H=h;
  }
  var src=new Uint8Array(ab), off=28, row=w*3;
  for(var k=0;k<nb;k++){
    if(off+4>ab.byteLength) return false;
    var y=dv.getUint16(off,true), rows=dv.getUint16(off+2,true); off+=4;
    var n=rows*row;
    if(off+n>ab.byteLength) return false;
    for(var r=0;r<rows;r++){
      var si=off+r*row, di=(y+r)*w;
      for(var x=0;x<w;x++){
        var p=si+x*3;
        RAW_U32[di+x]=0xff000000|(src[p+2]<<16)|(src[p+1]<<8)|src[p];
      }
    }
    ictx.putImageData(RAW_IMG,0,0,0,y,w,rows);
    off+=n;
  }
  setOrient(w,h);
  return true;
}
function fetchPng(u){return fetch(u,{cache:'no-store'}).then(function(r){return r.ok?r.blob():null}).catch(function(){return null})}
/* 所有请求都带超时：连接卡住时不会把 busy2 永久锁死，界面不会假死 */
function req(url,opt,ms){
  var ctl=new AbortController();
  var to=setTimeout(function(){ctl.abort();}, ms||4000);
  var o=opt||{}; o.cache='no-store'; o.signal=ctl.signal; if(o.priority===undefined){ try{ o.priority = (url.indexOf('/frame')===0)?'low':'high'; }catch(_e){} }
  return fetch(url,o).then(function(r){clearTimeout(to);return r;},function(e){clearTimeout(to);throw e;});
}
function post(u){return req(u,{method:'POST'},6000).then(function(r){return r.ok?r.blob():null}).catch(function(){return null})}
var busy=false;
/* 按下期间必须继续刷画面：真机是"落笔就变色、抬笔才执行"。
   原来这里是 if(down)return，按住时完全不刷新，看起来就像"按下没反应"。 */
function shot(){if(busy)return;busy=true;
  fetchPng('/frame?t='+Date.now()).then(function(b){busy=false;if(b)setImg(b);})
  .catch(function(){busy=false;});}
function pos(e){
  /* 机身框固定 300x400 = 面板 240x320；横屏页的画面已在框内逆时针转了 90°，
     getBoundingClientRect 给的就是旋转后的外接框，所以这里两种方向都按面板尺寸折算即可。
     说明：横屏帧 (lx,ly) 与面板 (px,py) 的对应关系是 px=ly、py=319-lx（实测标定），
     画面逆时针转 90° 后恰好回到 px=显示x、py=显示y，不再需要额外折叠。 */
  var r=im.getBoundingClientRect();
  var px=Math.round((e.clientX-r.left)/r.width*239), py=Math.round((e.clientY-r.top)/r.height*319);
  return [Math.max(0,Math.min(239,px)), Math.max(0,Math.min(319,py))];}
/* 笔的请求必须按 down→move→up 的顺序落到模型上。它们是独立的 fetch，浏览器可能
   走不同的连接、服务端是多线程，一旦 up 抢在 down 前面被处理，模型就先"抬笔再落笔"，
   笔会一直按着：界面上表现成图标被选中/按住却没执行，下一次点击才把上一次的动作提交。
   所以这里和按键一样走一条串行队列。 */
var penQ=Promise.resolve();
function penPush(u){
  penQ=penQ.then(function(){ return post(u); }).catch(function(){});
  return penQ;
}
function penDown(x,y){penPush('/pen?act=down&x='+x+'&y='+y).then(function(){bumpFrames();});}
function penMove(x,y){penPush('/pen?act=move&x='+x+'&y='+y);}
function penUp(){penPush('/pen?act=up').then(function(b){if(b)setImg(b);bumpFrames();});}
im.addEventListener('dragstart',function(e){e.preventDefault();return false;});
im.addEventListener('selectstart',function(e){e.preventDefault();return false;});
im.addEventListener('contextmenu',function(e){e.preventDefault();return false;});
im.addEventListener('dblclick',function(e){e.preventDefault();e.stopPropagation();return false;});
im.addEventListener('pointerdown',function(e){
  if(e.button!==undefined && e.button!==0) return;
  e.preventDefault();e.stopPropagation();
  try{im.setPointerCapture(e.pointerId);}catch(err){}
  var p=pos(e); down=p; downT=Date.now(); lastMove=0; moving=false;
  armWatchdog();
  penDown(p[0],p[1]);});
im.addEventListener('pointermove',function(e){
  if(!down)return; e.preventDefault();
  var p=pos(e);
  if(!moving && Math.abs(p[0]-down[0])+Math.abs(p[1]-down[1])<=2) return;
  moving=true; var now=Date.now(); if(now-lastMove<60) return; lastMove=now;

  penMove(p[0],p[1]);});
var upTimer=null;
function release(){
  if(!down)return;
  var el=Date.now()-downT, d=down; down=null;
  if(upTimer){clearTimeout(upTimer);upTimer=null;}

  if(el<MINPRESS){ setTimeout(penUp, MINPRESS-el); } else { penUp(); }
}
/* 落笔后 5 秒还没等到抬笔（指针事件丢了、窗口切走、鼠标在窗口外松开），
   必须自己补一次抬笔，否则笔一直按着，后续点击全部失效。 */
function armWatchdog(){
  if(upTimer)clearTimeout(upTimer);
  upTimer=setTimeout(function(){ upTimer=null; if(down) release(); },5000);
}
im.addEventListener('pointerup',function(e){e.preventDefault();release();});
im.addEventListener('pointercancel',release);
/* 指针在画面外松开、窗口失焦、标签页隐藏，都要结束这一笔 */
window.addEventListener('pointerup',release,true);
window.addEventListener('mouseup',release,true);
window.addEventListener('blur',release);
document.addEventListener('visibilitychange',function(){if(document.hidden)release();});
/* 实体键 = 真按住：pointerdown 拉低引脚并一直保持，pointerup 才松开。
   真机方向键按住会连按，这个语义必须由"引脚保持低电平"实现，
   不能用一次性的 key 脉冲（以前按住只会选中按钮文字）。 */
/* 按键请求串行化：down 与 up 各是一次 HTTP 请求，每次都要等一帧渲染才返回。
   并发发出时两条请求可能乱序，出现"按下被后到的松开顶掉"→ 表现为点了没反应、
   或者键一直卡住。这里用一条队列保证 down 一定先于 up 落地。 */
var keyQ=Promise.resolve();
function keySend(pin,act){
  keyQ=keyQ.then(function(){
    /* 服务端收到按键立刻回 204，不再等一帧渲染（那一下要多花一整轮 30~60ms）。
       画面交给 frame() 的连拍：这里打一个连拍标记，按下后马上贴着重取几帧。 */
    return post('/key?pin='+pin+'&act='+act).then(function(){bumpFrames();});
  });
  return keyQ;
}
function keyHold(p){keySend(p,'down');}
function keyRelease(p){keySend(p,'up');}
/* 最短按住 120ms：真机手指按下就是这个量级，点得太快固件采样不到。
   模型侧也有同样的兜底（HJX_KEYMIN_MS），两边都做是为了按住时长看起来更接近真机。 */
var KEY_MIN_MS=120;
function bindKey(id,pin){
  var b=document.getElementById(id);
  var held=false, t0=0;
  function down(e){if(e)e.preventDefault();if(held)return;held=true;t0=Date.now();
    try{b.setPointerCapture(e&&e.pointerId);}catch(err){}
    keyHold(pin);}
  function up(e){if(e)e.preventDefault();if(!held)return;held=false;
    var w=KEY_MIN_MS-(Date.now()-t0); if(w<0)w=0;
    setTimeout(function(){keyRelease(pin);}, w);}
  b.addEventListener('pointerdown',down);
  b.addEventListener('pointerup',up);
  b.addEventListener('pointercancel',up);
  b.addEventListener('pointerleave',up);
  b.addEventListener('contextmenu',function(e){e.preventDefault();});
}
bindKey('bup','0x2d');   /* 标签上翻 */
bindKey('bdn','0x2f');   /* 标签下翻 */
bindKey('bok','0x2e');   /* 确认/回车 */
bindKey('besc','0x2c');
bindKey('bfn','0x2a');
/* 方向键与 play/stop 走键盘矩阵（mkey 序号见模型表：2=↑ 3=→ 4=↓ 5=← 0=STOP 1=PLAY）
   按住 = 矩阵键持续按下（mkeydown 一直保持），连按由固件自己的重复逻辑产生，
   前端不再自己编连发节奏；松手才 mkeyup。 */
/* 节奏：按下立刻走一格，之后每 REPEAT_MS 再走一格（用户要求约 0.3 秒一格）。
   固件自己的矩阵键重复太快，所以这里用等间隔的"重新按一下"，节奏由前端控制。 */
var REPEAT_MS=300;
function mkey(i){post('/mkey?i='+i).then(function(b){if(b)setImg(b);bumpFrames();});}
var heldDir=null, heldTimer=null;
function dirPress(i,who){
  if(heldDir===who) return;
  dirRelease();
  heldDir=who; mkey(i);
  heldTimer=setInterval(function(){ mkey(i); }, REPEAT_MS);
}
function dirRelease(who){
  if(who!==undefined && heldDir!==who) return;
  if(heldTimer){ clearInterval(heldTimer); heldTimer=null; }
  heldDir=null;
}
function bindDir(id,i){
  var b=document.getElementById(id), pressed=false;
  function down(e){if(e)e.preventDefault(); if(pressed)return; pressed=true;
    try{b.setPointerCapture(e&&e.pointerId);}catch(err){}
    dirPress(i,'b'+id);}
  function up(e){if(e)e.preventDefault(); if(!pressed)return; pressed=false; dirRelease('b'+id);}
  b.addEventListener('pointerdown',down);
  b.addEventListener('pointerup',up);
  b.addEventListener('pointercancel',up);
  b.addEventListener('pointerleave',up);
  b.addEventListener('contextmenu',function(e){e.preventDefault();});
}
bindDir('bL',5); bindDir('bU',2); bindDir('bD',4); bindDir('bR',3);
bindDir('bPlay',1); bindDir('bStop',0);

/* ---- 键盘 / 游戏手柄 → 方向键 ----
   和屏幕上的 ←↑↓→ 走同一条 mkey 通道（键盘矩阵注入），不另外伪造硬件状态。
   真机方向键按住会连按，所以这里也做成"按下先发一次，按住 450ms 后每 140ms 连发"。
   键位：方向键 或 W/A/S/D；手柄：十字键 12/13/14/15 或左摇杆。 */
var DIRS={ArrowUp:2,ArrowDown:4,ArrowLeft:5,ArrowRight:3,
          w:2,s:4,a:5,d:3,W:2,S:4,A:5,D:3};
/* 确认 / ESC 是引脚键（不是矩阵键），走 keyp/keyr 同一条通道。
   键盘 Enter→确认 0x2e、Esc→ESC 0x2c；手柄 A(按钮0)→确认、B(按钮1)→ESC。
   pinHeld 按"逻辑键名"记状态，避免手柄每帧轮询把同一个键反复按下。 */
var PINKEYS={Enter:'0x2e',Escape:'0x2c'};
var pinHeld={};
function pinDown(name,pin){ if(pinHeld[name]) return; pinHeld[name]=pin; keyHold(pin); }
function pinUp(name){ var p=pinHeld[name]; if(!p) return; delete pinHeld[name]; keyRelease(p); }
function pinReleaseAll(){ for(var n in pinHeld) pinUp(n); }
/* 按住不放 = 一直保持矩阵键按下，连按节奏交给固件；松手才释放。 */
function dirHoldStart(id,i){ dirPress(i,id); }
function dirHoldStop(id){ dirRelease(id); }
window.addEventListener('keydown',function(e){
  if(e.ctrlKey||e.altKey||e.metaKey) return;
  var t=e.target&&e.target.tagName;
  if(t==='INPUT'||t==='TEXTAREA') return;
  var kp=PINKEYS[e.key];
  if(kp!==undefined){ e.preventDefault(); if(e.repeat) return; pinDown('k'+e.key,kp); return; }
  var i=DIRS[e.key]; if(i===undefined) return;
  e.preventDefault();
  if(e.repeat) return;                 /* 连发节奏自己控，不用系统的重复 */
  dirHoldStart('k'+i,i);
},false);
window.addEventListener('keyup',function(e){
  if(PINKEYS[e.key]!==undefined){ pinUp('k'+e.key); return; }
  var i=DIRS[e.key]; if(i===undefined) return;
  dirHoldStop('k'+i);
},false);
window.addEventListener('blur',function(){ pinReleaseAll(); dirRelease(); });
/* 手柄轮询：十字键(12上 13下 14左 15右) + 左摇杆，阈值 0.5；A(0)=确认、B(1)=ESC、L(4)=上翻、R(5)=下翻 */
function gpLoop(){
  var gps=(navigator.getGamepads&&navigator.getGamepads())||[], g=null, gi=-1;
  for(var k=0;k<gps.length;k++){ if(gps[k]&&gps[k].connected){g=gps[k];gi=k;break;} }
  if(g){
    var st={};
    function btn(n){var b=g.buttons[n]; return !!(b&&(b.pressed||b.value>0.5));}
    st[2]=btn(12); st[4]=btn(13); st[5]=btn(14); st[3]=btn(15);
    var ax=g.axes||[];
    if(ax.length>1){
      if(ax[1]<-0.5) st[2]=true;
      if(ax[1]>0.5)  st[4]=true;
      if(ax[0]<-0.5) st[5]=true;
      if(ax[0]>0.5)  st[3]=true;
    }
    for(var i in st){
      var id='g'+gi+'_'+i;
      if(st[i]) dirHoldStart(id,+i); else if(heldDir===id) dirRelease(id);
    }
    /* A=确认、B=ESC：手柄按钮是电平，按下持续 true，这里用 pinHeld 去重只发一次 keyp */
    if(btn(0)) pinDown('g'+gi+'_a','0x2e'); else pinUp('g'+gi+'_a');
    if(btn(1)) pinDown('g'+gi+'_b','0x2c'); else pinUp('g'+gi+'_b');
    /* L(4)=上翻 0x2d、R(5)=下翻 0x2f：和 A/B 一样，按钮是电平，用 pinHeld 去重，
       按住只发一次 keyp，松开再 up，避免长按把翻页刷成连续多次。 */
    if(btn(4)) pinDown('g'+gi+'_l','0x2d'); else pinUp('g'+gi+'_l');
    if(btn(5)) pinDown('g'+gi+'_r','0x2f'); else pinUp('g'+gi+'_r');
  } else {
    /* 手柄拔掉/断开时，别把 A/B 留在按下态 */
    for(var n in pinHeld){ if(n.charAt(0)==='g') pinUp(n); }
  }
  requestAnimationFrame(gpLoop);
}
requestAnimationFrame(gpLoop);
document.getElementById('brb').onclick=function(){
  document.getElementById('log').textContent='重启中…重新开机约 30~50 秒';
  post('/reboot').then(function(b){if(b)setImg(b);});};

/* 电源键：真机长按开关机。按住 PWR_HOLD 秒（1 秒，与后端 PWR_LONG 一致）后端按硬件断电；
   关机态按一下就是冷启动。松手不到 PWR_HOLD 秒则取消，提示"需要长按"。 */
var PWR_HOLD=1.0;
var pb=document.getElementById('bpwr'), pdownT=0, pTimer=null, pTicker=null;
function pwrDown(e){if(e)e.preventDefault();
  if(pdownT)return; pdownT=Date.now();
  var off=document.body.dataset.off==='1';
  if(off){
    document.getElementById('log').textContent='开机中…';
    post('/power?act=down').then(function(b){if(b)setImg(b);});
    return;
  }
  document.getElementById('log').textContent='';
  post('/power?act=down');
  pTicker=setInterval(function(){
    var s=(Date.now()-pdownT)/1000;
    document.getElementById('log').textContent=(s>=PWR_HOLD?'正在关机…':'');
  },100);
}
function pwrUp(e){if(e)e.preventDefault(); if(!pdownT)return;
  var held=(Date.now()-pdownT)/1000; pdownT=0;
  if(pTicker){clearInterval(pTicker);pTicker=null;}
  post('/power?act=up');
  if(held<PWR_HOLD && document.body.dataset.off!=='1')
    document.getElementById('log').textContent='';
}
pb.addEventListener('pointerdown',pwrDown);
pb.addEventListener('pointerup',pwrUp);
pb.addEventListener('pointercancel',pwrUp);
pb.addEventListener('pointerleave',pwrUp);
pb.addEventListener('contextmenu',function(e){e.preventDefault();});
/* 键盘灯显示：/pins 的 lit 来自模型按固件 GPIO 引脚 0x17（bank0 +0x10 bit23）
   写出的 keylight.state，这里只切换实体键的蓝光，不参与任何亮灭计时。 */
var klLit=false;
function klShow(on){
  if(on===klLit) return; klLit=on;
  var els=document.querySelectorAll('#pad button');
  for(var i=0;i<els.length;i++) els[i].classList.toggle('klit',on);
}
function klPoll(){
  fetch('/pins',{cache:'no-store'}).then(function(r){return r.json()})
    .then(function(j){klShow(!!j.lit);}).catch(function(){});
}
var wasOff=false, VIEWGEN=0;
setInterval(klPoll,300); klPoll();
setInterval(function(){fetch('/status',{cache:'no-store'}).then(function(r){return r.json()})
  .then(function(j){
    document.body.dataset.off=j.off?'1':'0';
    if(j.off && !wasOff){
      /* 兜底立即清屏：高 RTT 下 /frame 只认 X-Changed=1，状态翻转先直接画黑并清差分层基线 */
      VIEWGEN++;
      try{
        ictx.fillStyle='#000'; ictx.fillRect(0,0,im.width,im.height);
        RAW_IMG=null; RAW_U32=null; NEEDFULL=true; VIDEOON=false;
      }catch(e){}
      document.getElementById('log').textContent = j.auto
        ? '设备已按设置自动关机（真机闲置自动关机）。按一下电源键开机。'
        : '设备已关机。按一下电源键开机。';
      document.getElementById('bpwr').textContent='电源';
    }
    if(!j.off && wasOff){
      VIEWGEN++;
      document.getElementById('bpwr').textContent='电源';
      document.getElementById('log').textContent='';   /* 清掉上一轮"设备已关机"提示，别带到开机界面 */
      /* 与关机兜底对称：状态翻到开机就先亮屏并清差分层基线，
         高 RTT 下即使第一张 /frame 还在路上，也不会停在关机黑屏 */
      try{
        ictx.fillStyle='#fff'; ictx.fillRect(0,0,im.width,im.height);
        RAW_IMG=null; RAW_U32=null; NEEDFULL=true; VIDEOON=false;
      }catch(e){}
    }
    var bh=document.getElementById('bhold');
    if(bh && !holdBusy && bh.checked!==!!j.hold){
      bh.checked=!!j.hold; lastHold=!!j.hold;
      /* 锁定提示由固件绘制；状态翻转时主动全刷，保证高 RTT 下也立刻看到提示框 */
      VIEWGEN++; NEEDFULL=true; RAW_IMG=null; RAW_U32=null; bumpFrames(8);
    }
    wasOff=!!j.off;
  }).catch(function(){});},1500);

/* 事件驱动刷新：画面变了立刻再取下一帧，没变就退避。
   以前固定 220ms 轮询，静置只有 4.5fps；现在上限由"取帧耗时"决定。 */
var CHANGED=false, busy2=false, VIDEOON=false;
/* 按键/落笔后要立刻看到反应：打一个连拍标记，接下来几帧不再走退避 */
var KBURST=0;
function bumpFrames(n){if(typeof n!=='number')n=8;KBURST=Math.max(KBURST,n);}
/* 链路往返平滑值：本机/WSL 一般 <15ms，跨公网代理常 >120ms。
   低 RTT 走原始像素脏块差分（无损）；高 RTT 用多路并发整帧无损 PNG + 无变化零字节返回。 */
var RTTAVG=15, VINFLIGHT=0, TICKN=0;
function frame(){
  var slow = RTTAVG >= 65;
  if(!slow){
    if(busy2 || VINFLIGHT>0 || RAWWAIT>0){ setTimeout(frame, 20); return; }
    busy2=true;
    var t0=performance.now(), g=VIEWGEN;
    var askFull=NEEDFULL || ((++FASTN % 240)===0);
    /* 低 RTT：原始像素 + 脏块差分（只回变化的 8 行带），本地几 KB 级别 */
    var url='/frame?t='+Date.now()+'&raw=1&nosame=1&sid='+RAW_SID+(askFull?'&full=1':'');
    req(url,null,4000).then(function(r){
      CHANGED = r.headers.get('X-Changed')==='1';
      VIDEOON = r.headers.get('X-Video')==='1';
      if(!r.ok) return null;
      var ct=r.headers.get('Content-Type')||'';
      if(ct.indexOf('application/octet-stream')===0){
        return r.arrayBuffer().then(function(ab){return ab.byteLength>28?ab:null;});
      }
      return r.blob().then(function(b){return (b&&b.size>=100)?b:null;});
    }).then(function(res){
      busy2=false;
      if(res && g===VIEWGEN){
        if(res instanceof ArrayBuffer){
          if(applyRaw(res)){ if(askFull) NEEDFULL=false; }
          else NEEDFULL=true;
        } else {
          /* 视频态每帧直接是无损 PNG，跳过差分层基线初始化（省一次 getImageData） */
          setImg(res, undefined, !VIDEOON);
        }
      }
      var cost=performance.now()-t0;
      RTTAVG = RTTAVG*0.85 + cost*0.15;
      var wait;
      if(VIDEOON) wait=Math.max(0,22-cost);
      else if(CHANGED) wait=Math.max(0, 16-cost);
      else if(KBURST>0) wait=0;
      else wait=(down?40:50);
      if(KBURST>0) KBURST--;
      setTimeout(frame, RTTAVG>=65 ? 0 : wait);
    }).catch(function(){busy2=false;NEEDFULL=true;setTimeout(frame,300);});
    return;
  }
  TICKN++;
  /* 公网高 RTT 自适应并发：原 maxIn=2 在 RTT~170ms 实测只有 ~10fps。
     按 RTT 动态取 4..8 并发、每轮最多补 2 个（防队列拥塞），普通菜单 20ms / 视频 16ms 一拍，实测稳定 30+fps。 */
  var maxIn = VIDEOON ? Math.max(3, Math.min(4, Math.ceil(RTTAVG/45)))
                      : Math.max(2, Math.min(3, Math.ceil(RTTAVG/70)));
  var toSpawn = Math.min(maxIn - VINFLIGHT, VIDEOON ? 2 : 1);
  for(var k=0; k<toSpawn; k++){
    var rid = ++VREQID;
    VINFLIGHT++;
    (function(rid){
      var t0=performance.now(), g=VIEWGEN;
      var force=(TICKN%40===0)?'&full=1':'';
      req('/frame?t='+Date.now()+'&r='+rid+'&png=1&nosame=1'+force, null, 5000).then(function(r){
        var chg = r.headers.get('X-Changed')==='1';
        if(g===VIEWGEN) VIDEOON = r.headers.get('X-Video')==='1';
        return r.ok ? r.blob().then(function(b){return {b:b, chg:chg};}) : {b:null, chg:false};
      }).then(function(o){
        VINFLIGHT--;
        var cost=performance.now()-t0;
        RTTAVG = RTTAVG*0.88 + cost*0.12;
        if(g===VIEWGEN && o.b && o.b.size>=100 && o.chg) setImg(o.b, rid);
      }).catch(function(){VINFLIGHT--;});
    })(rid);
  }
  setTimeout(frame, VIDEOON ? 16 : 20);
}
/* ---- 音频 PCM 流播放（PCM 由模型桥接写入 pcm.stream） ---- */
var auCtx=null, soundOn=true, auSeq=-1, auPos=0, auNextT=0, auBusy=false, auNodes=[], auLastFetch=0, auPreroll=0.12;
var auTries=0, auRebuilt=0, auInteracted=false, auLastTryMs=0, auRebuildPending=false, auBusyAt=0;
var auStats={chunks:0, lastHz:0, seq:-1, bytes:0, state:'none', err:'', tries:0, rebuilt:0};
window.auStats=auStats;
function auTip(on){
  try{
    var el=document.getElementById('sndtip');
    if(el) el.className = on ? 'on' : '';
  }catch(e){}
}
function auNewCtx(){
  var AC=window.AudioContext||window.webkitAudioContext;
  if(!AC) return false;
  try{auCtx=new AC();}catch(e){ auStats.err='new:'+(e&&e.message||e); return false; }
  auTries=0;
  try{ auCtx.onstatechange=function(){
    if(auCtx && auCtx.state==='running') auTries=0;
    auStats.state=auCtx?auCtx.state:'none'; auStats.tries=auTries; auStats.rebuilt=auRebuilt;
    auTip(!!auCtx && auCtx.state!=='running' && auInteracted);
  }; }catch(e){}
  /* 在用户手势里播一帧静音，帮助部分移动浏览器完成音频输出通路解锁 */
  try{
    var sb=auCtx.createBuffer(1,1,auCtx.sampleRate||48000);
    var ss=auCtx.createBufferSource(); ss.buffer=sb; ss.connect(auCtx.destination); ss.start(0);
  }catch(e){}
  return true;
}
function auInit(){
  /* 移动端 Safari/Chrome 要求 AudioContext 必须在用户手势里创建/恢复：
     不在页面加载时预建，等首次触摸/按键时才 new，之后每次手势再尝试 resume。 */
  auInteracted=true;
  /* iOS 17+：把网页音频声明为 play/pause 媒体会话，否则 WebAudio 走 ambient 通道会被
     侧边静音拨片/部分场景整体静音（表现为手机完全无声，电脑正常）。 */
  try{ if(navigator.audioSession && navigator.audioSession.type!=='playback') navigator.audioSession.type='playback'; }catch(e){}
  /* 手机从后台回来后浏览器把旧 AudioContext 的音频输出挂了（state 可能仍显示 running 但实际没声），
     在下一个手势里直接关掉重建，确保走一次全新的“手势内创建+resume”解锁。 */
  if(auRebuildPending){
    auRebuildPending=false;
    if(auCtx){ try{auCtx.close();}catch(e){} }
    auCtx=null; auNodes=[]; auNextT=0; auBusy=false; auTries=0; auRebuilt++;
  }
  if(!auCtx){
    if(!auNewCtx()) return;
  }
  if(auCtx.state!=='running'){
    var auNow=Date.now();
    /* iOS 某些版本旧 AudioContext 卡在 suspended/interrupted 后永远 resume 不回来：
       多个独立手势都起不来（tries>=3，且每次手势至少隔 700ms 只计一次，避免同一次
       触摸的 touchstart/mousedown/click 连发误计数）就在手势里关掉重建一个。 */
    if(auTries>=3 && auNow-auLastTryMs>500){
      try{ auCtx.close(); }catch(e){}
      auCtx=null; auNodes=[]; auNextT=0; auRebuilt++; auTries=0;
      if(!auNewCtx()) return;
    }else if(auNow-auLastTryMs>700){
      auTries++; auLastTryMs=auNow;
    }
    try{
      var p=auCtx.resume();
      if(p&&p.then) p.then(function(){ auStats.state=auCtx?auCtx.state:'none'; auTip(!!auCtx && auCtx.state!=='running' && auInteracted); }).catch(function(e){ auStats.err='resume:'+(e&&e.message||e); });
      else if(p&&p.catch) p.catch(function(e){ auStats.err='resume:'+(e&&e.message||e); });
    }catch(e){ auStats.err='resume:'+(e&&e.message||e); }
  }
  auStats.state=auCtx.state; auStats.tries=auTries; auStats.rebuilt=auRebuilt;
  auTip(auCtx.state!=='running' && auInteracted);
}
function auGesture(){ auInit(); }
['pointerdown','touchstart','touchend','pointerup','mousedown','click','keydown'].forEach(function(ev){
  window.addEventListener(ev, auGesture, {capture:true, passive:true});
});
document.addEventListener('visibilitychange', function(){
  if(document.hidden) return;
  /* 手机浏览器切后台再回来：旧 AudioContext 音频输出被挂起、在途 fetch 可能僵死，
     之前的代码只在非手势里 resume（真机上常被拒）→ 表现为没声音/画面像卡死。
     这里只清掉僵住的拉流标志并挂起重建请求，下一次触摸（一定是手势）重建 context。 */
  if(auCtx) auRebuildPending=true;
  auBusy=false; auLastFetch=0;
  auTip(auInteracted && !!auCtx);
});
window.addEventListener('pageshow', function(){ if(auCtx){ auRebuildPending=true; auTip(auInteracted); } });
setInterval(function(){
  auStats.state=auCtx?auCtx.state:'none';
  auStats.tries=auTries; auStats.rebuilt=auRebuilt;
  auTip(auInteracted && (auRebuildPending || !auCtx || auCtx.state!=='running'));
}, 800);
try{
  var tip=document.getElementById('sndtip');
  if(tip){
    tip.addEventListener('pointerdown', function(e){ if(e&&e.preventDefault) e.preventDefault(); auInit(); });
    tip.addEventListener('click', function(e){ if(e&&e.preventDefault) e.preventDefault(); auInit(); });
  }
}catch(e){}
function auSchedulePacket(buf, base, hz, ch, n){
  try{
    /* 手机浏览器对 createBuffer 的采样率支持不一致（部分只认设备采样率）：
       统一按 auCtx.sampleRate 建 Buffer，非等采样率时做线性插值重采样。 */
    var sr=(auCtx&&auCtx.sampleRate)||48000;
    var dv=new DataView(buf);
    var outN = (hz===sr) ? n : Math.max(1, Math.round(n*sr/hz));
    var ab=auCtx.createBuffer(ch, outN, sr);
    for(var c=0;c<ch;c++){
      var out=ab.getChannelData(c);
      var off=base+c*2;
      if(hz===sr){
        for(var i=0;i<n;i++){ out[i]=dv.getInt16(off+i*ch*2, true)/32768.0; }
      }else{
        for(var i=0;i<outN;i++){
          var sp=i*hz/sr, i0=Math.floor(sp), fr=sp-i0;
          if(i0>=n-1){ out[i]=dv.getInt16(off+(n-1)*ch*2,true)/32768.0; continue; }
          var s0=dv.getInt16(off+i0*ch*2,true)/32768.0;
          var s1=dv.getInt16(off+(i0+1)*ch*2,true)/32768.0;
          out[i]=s0+(s1-s0)*fr;
        }
      }
    }
    var src=auCtx.createBufferSource();
    src.buffer=ab; src.connect(auCtx.destination);
    if(auNextT===0 || auNextT < auCtx.currentTime) auNextT=auCtx.currentTime+((auNextT===0)?auPreroll:0.01);
    src.start(auNextT);
    auNextT += ab.duration;
    auNodes.push(src);
    auStats.chunks++; auStats.lastHz=hz;
    src.onended=function(){
      var k=auNodes.indexOf(src); if(k>=0) auNodes.splice(k,1);
    };
  }catch(e){ auStats.err='pkt:'+(e&&e.message||e); }
}
setInterval(function(){
  var nowMs=Date.now();
  if(auBusy && nowMs-auBusyAt>2000){ auBusy=false; }   /* 后台冻结/僵死请求兜底：不让一个挂起的 fetch 锁死声音 */
  if(!soundOn || !auCtx || auCtx.state!=='running' || auBusy) return;
  var leadMs=(auNextT>auCtx.currentTime)?Math.round((auNextT-auCtx.currentTime)*1000):0;
  /* q 上报排队音频毫秒数：队列高于 300ms 时只在每 120ms 心跳时刷一次 pcm.flow，低于 300ms 立即补货 */
  if(leadMs>=520 && nowMs-auLastFetch<80 && auNextT!==0) return;
  auBusy=true; auBusyAt=nowMs; auLastFetch=nowMs;
  req('/audio?pos='+auPos+'&seq='+auSeq+'&q='+leadMs+'&t='+nowMs, null, 2500)
    .then(function(r){
      auStats.seq=r.headers.get('X-Au-Seq');
      auStats.pos=r.headers.get('X-Au-Pos');
      return r.arrayBuffer().then(function(b){return {b:b, h:r.headers};});
    })
    .then(function(res){
      auBusy=false;
      var h=res.h, b=res.b;
      var seq=parseInt(h.get('X-Au-Seq')||'0',10);
      auPreroll=parseInt(h.get('X-Au-Preroll')||'120',10)/1000;
      var nextPos=parseInt(h.get('X-Au-Pos')||'0',10);
      var active=parseInt(h.get('X-Au-Active')||'1',10);
      if(!active){
        /* 断电/停止：停掉已排程的 PCM 节点，避免关机后还把队列里最后几百毫秒放完 */
        for(var i=0;i<auNodes.length;i++){try{auNodes[i].stop();}catch(e){}}
        auNodes=[]; auNextT=0; auPos=0; auSeq=-1; auStats.seq=-1;
        return;
      }
      if(seq!==auSeq){
        auSeq=seq; auStats.seq=seq;
        for(var i=0;i<auNodes.length;i++){try{auNodes[i].stop();}catch(e){}}
        auNodes=[]; auNextT=0;
      }
      if(b.byteLength>=16){
        var dv=new DataView(b), off=0;
        while(off+16<=b.byteLength){
          var magic=dv.getUint32(off,true);
          if(magic!==0x00315541){ off++; continue; }
          var hz=dv.getUint32(off+4,true), ch=dv.getUint32(off+8,true), n=dv.getUint32(off+12,true);
          var sz=16+n*ch*2;
          if(off+sz>b.byteLength) break;
          if(n>0 && ch>=1 && ch<=2) auSchedulePacket(b, off+16, hz, ch, n);
          off+=sz;
        }
      }
      auPos=nextPos;
      auStats.bytes+=b.byteLength;
    })
    .catch(function(){ auBusy=false; });
}, 15);  /* 15ms 检查一次队列余量，模型按 320ms 队列目标平滑供流 */

frame();
</script></body></html>"""


RAW_DIFF_MAGIC = 0x52584A48      # b'HJXR'
RAW_BAND_H = 8
RAW_SESS_LOCK = threading.Lock()
RAW_SESS = {}                    # sid -> ((w, h), raw)


def raw_packet(raw, sid="0", force_full=False):
    """按 8 行一组比对客户端上次收到的帧，只打包变化的行带。
    头部 <4sIIIIII>: magic, ver, w, h, flags(1=full), band_h, nbands
    每块 <HH>: y, rows + rows*w*3 原始 RGB。无变化返回 b""。"""
    if video_overlay_on():
        # 视频帧几乎整屏变化，脏带比对必然超阈值改发 PNG，直接跳过省一次 230KB 扫描
        return b""
    w, h = cur_dims()
    row = w * 3
    with RAW_SESS_LOCK:
        ent = RAW_SESS.get(sid)
        full = force_full or ent is None or ent[0] != (w, h)
        if full:
            bands = [(0, h, raw)]
            flags = 1
        else:
            base = ent[1]
            bands = []
            for y in range(0, h, RAW_BAND_H):
                rows = min(RAW_BAND_H, h - y)
                s = y * row
                e = s + rows * row
                if raw[s:e] != base[s:e]:
                    bands.append((y, rows, raw[s:e]))
            flags = 0
        RAW_SESS[sid] = ((w, h), raw)
        if len(RAW_SESS) > 16:
            RAW_SESS.pop(next(iter(RAW_SESS)))
    if not bands:
        return b""
    out = bytearray(struct.pack("<4sIIIIII", b"HJXR", 1, w, h, flags, RAW_BAND_H, len(bands)))
    for y, rows, data in bands:
        out += struct.pack("<HH", y, rows)
        out += data
    return bytes(out)


class H(BaseHTTPRequestHandler):
    disable_nagle_algorithm = True     # 关 Nagle，避免小包被攒到 40ms 再发
    protocol_version = "HTTP/1.1"      # 长连接：省掉每帧/每次轮询一次 TCP 握手（高 RTT 下尤其明显）
    timeout = 70                       # 空闲长连接最多挂 70s，避免浏览器关页后线程残留

    def log_message(self, *a):
        pass

    def _send(self, data, ctype="application/octet-stream", code=200, extra=None):
        self.send_response(code)
        if code not in (204, 304):
            self.send_header("Content-Type", ctype)
            self.send_header("Content-Length", str(len(data)))
        self.send_header("Cache-Control", "no-store")
        for k, v in (extra or {}).items():
            self.send_header(k, v)
        self.end_headers()
        if code in (204, 304):
            return
        try:
            self.wfile.write(data)
        except OSError:
            pass

    def _noframe(self):
        """按键类接口的回执：只表示命令已落到 ctl 文件，不等渲染。
        画面由前端 frame() 连拍取，按键这一下就不必再花一整轮抓帧时间。"""
        self.send_response(204)
        self.send_header("X-Changed", "0")
        self.send_header("Cache-Control", "no-store")
        self.end_headers()

    def _img(self):
        """回一帧给前端。取不到帧就 503，绝不回 200+空包：
        空包会被浏览器当成坏图，画成一个小问号/破图图标闪一下。"""
        p = shot()
        if not p:
            return self._send(b"", "image/png", 503)
        return self._send(p, "image/png", 200, {"X-Changed": "1" if LAST["changed"] else "0"})

    def do_GET(self):
        u = urlparse(self.path)
        if u.path in ("/", "/index.html"):
            return self._send(INDEX.encode("utf-8"), "text/html; charset=utf-8")
        if u.path == "/frame":
            if usb_state["on"]:
                # U 盘模式 CPU 被冻结：不能再发 shot 去等 now.ok；用冻结前最新 raw 帧出图
                # 接管/拔线瞬间的状态变化标一次 X-Changed=1，避免公网高 RTT 下漏刷"已连接"画面
                chg = "1" if usb_state.get("frame_dirty") else "0"
                usb_state["frame_dirty"] = False
                raw = LAST.get("raw")
                if raw:
                    if LAST.get("froz_src") is not raw or not LAST.get("png"):
                        LAST["png"] = png_from_raw(raw, *cur_dims())
                        LAST["froz_src"] = raw
                    return self._send(LAST["png"], "image/png", 200, {"X-Changed": chg})
                return self._send(LAST.get("png") or black_screen(), "image/png", 200,
                                  {"X-Changed": chg})
            if pwr["off"]:
                # 关机瞬间标 X-Changed=1，让公网高 RTT 分支也立即把画布刷成纯黑；
                # 之后标 0，避免持续重复解码同一张黑屏 PNG。
                chg = "1" if pwr.get("off_dirty") else "0"
                pwr["off_dirty"] = False
                return self._send(black_screen(), "image/png", 200,
                                  {"X-Changed": chg, "X-Video": "0"})
            now = time.time()
            if not state.get("drawn") and now - state.get("boot_t0", 0) < BOOT_MAX:
                # 开机前段：真机按键后屏幕立即亮（显示厂标），到菜单出现前一直亮。
                # 这里先无条件给亮屏（不等取帧，取帧在 QEMU 刚起时会把请求拖住几秒），
                # 每 0.5 秒探一次，固件一画出东西就切真实帧。
                if now - state.get("boot_t0", 0) >= 1.5 and now - state.get("last_probe", 0) >= 0.5:
                    state["last_probe"] = now
                    p = shot()
                    if p and frame_drawn():
                        first = not state.get("drawn")
                        state["drawn"] = True
                        boot_chg = bool(pwr.get("off_dirty"))
                        pwr["off_dirty"] = False
                        return self._send(p, "image/png", 200,
                                          {"X-Changed": "1" if (first or boot_chg or LAST["changed"]) else "0"})
                # 开机亮屏首帧也标 X-Changed=1（不在这里清 off_dirty，留给随后第一张真实帧）
                chg = "1" if pwr.get("off_dirty") else "0"
                return self._send(white_screen(), "image/png", 200, {"X-Changed": chg})
            # 画面一律无损 PNG：不再提供 JPEG 有损帧（历史页面即便还带 jpg=1 / bmp=1 也回 PNG）
            fmt = "png"
            want_nosame = "nosame=1" in (u.query or "")
            force_full = "full=1" in (u.query or "")
            vid_hdr = "1" if video_overlay_on() else "0"
            if "raw=1" in (u.query or "") and vid_hdr != "1":
                # 原始像素 + 脏块差分：段按 8 行一组，只回相对该客户端上次基线的变化块
                # 视频叠加期间几乎整屏每帧变化，直接走无损 PNG，省掉脏带扫描
                meta = {}
                raw = shot_raw(meta=meta)
                if not raw:
                    return self._send(b"", "application/octet-stream", 503)
                changed = bool(meta.get("changed", LAST["changed"])) or bool(pwr.get("off_dirty"))
                if want_nosame and not changed and not force_full:
                    return self._send(b"", "application/octet-stream", 200,
                                      {"X-Changed": "0", "X-Video": vid_hdr, "X-Raw": "1"})
                sid = (parse_qs(u.query).get("sid", ["0"])[0]) or "0"
                pkt = raw_packet(raw, sid, force_full)
                if not pkt:
                    return self._send(b"", "application/octet-stream", 200,
                                      {"X-Changed": "0", "X-Video": vid_hdr, "X-Raw": "1"})
                pwr["off_dirty"] = False
                # 整屏切换/大范围重绘的脏带包接近 230KB，公网传输要两三百毫秒；
                # 超过阈值时改发无损 PNG（界面画面仅约 12-15KB），前端解码后把该帧作为
                # 差分层基线（RAW_SESS 已同步到同一帧），后续小改动继续走脏带。
                if len(pkt) > 16384:
                    w2, h2 = cur_dims()
                    png = png_from_raw(raw, w2, h2)
                    if png:
                        return self._send(png, "image/png", 200,
                                          {"X-Changed": "1", "X-Video": vid_hdr, "X-Raw": "1"})
                return self._send(pkt, "application/octet-stream", 200,
                                  {"X-Changed": "1", "X-Video": vid_hdr, "X-Raw": "1"})
            meta = {}
            img = shot(fmt=fmt, meta=meta)
            if not img:
                return self._send(b"", "image/png", 503)
            changed = bool(meta.get("changed", LAST["changed"])) or bool(pwr.get("off_dirty"))
            if changed:
                pwr["off_dirty"] = False
            extra = {"X-Changed": "1" if changed else "0",
                     "X-Video": vid_hdr}
            if want_nosame and not changed and not force_full:
                return self._send(b"", meta.get("mime", "image/png"), 200, extra)
            return self._send(img, meta.get("mime", "image/png"), 200, extra)
        if u.path == "/usb/status":
            body = {"on": bool(usb_state["on"]), "cable": bool(usb_state["cable"]),
                    "msg": usb_state["msg"]}
            return self._send(json.dumps(body, ensure_ascii=False).encode("utf-8"),
                              "application/json; charset=utf-8")
        if u.path == "/usb/list":
            if not usb_state["on"]:
                return self._send(b'{"err":"U\xe7\x9b\x98\xe6\x9c\xaa\xe8\xbf\x9e\xe6\x8e\xa5"}',
                                  "application/json")
            rel = (parse_qs(u.query).get("path", ["/"])[0]) or "/"
            try:
                body = {"path": rel, "items": usb_list(rel)}
                data = json.dumps(body, ensure_ascii=False).encode("utf-8")
                return self._send(data, "application/json; charset=utf-8")
            except Exception as e:
                return self._send(json.dumps({"err": str(e)}, ensure_ascii=False).encode("utf-8"),
                                  "application/json; charset=utf-8", 400)
        if u.path == "/usb/dl":
            if not usb_state["on"]:
                return self._send(b"not on", "text/plain", 409)
            rel = parse_qs(u.query).get("path", ["/"])[0]
            try:
                p = _usb_path(rel)
                if not os.path.isfile(p):
                    raise ValueError("不是文件")
                data = open(p, "rb").read()
                fn = os.path.basename(p)
                from urllib.parse import quote
                return self._send(data, "application/octet-stream", 200,
                                  {"Content-Disposition":
                                   "attachment; filename*=UTF-8''" + quote(fn)})
            except Exception as e:
                return self._send(str(e).encode("utf-8"), "text/plain; charset=utf-8", 400)
        if u.path == "/pins":
            lit = 1 if light_on() else 0
            bl = backlight_on()
            bank0 = _read_state_int(BANK0_STATE, 0, 16)
            bank1 = _read_state_int(BANK1_STATE, 0, 16)
            return self._send(('{"bl":%d,"lit":%d,"bank1":%d,"bank0":%d}'
                               % (bl, lit, bank1, bank0)).encode(),
                              "application/json")
        if u.path == "/status":
            alive = state["proc"] is not None and state["proc"].poll() is None
            return self._send(b'{"alive":%s,"off":%s,"auto":%s,"hold":%s}' % (
                b"true" if alive else b"false",
                b"true" if pwr["off"] else b"false",
                b"true" if pwr["auto"] else b"false",
                b"true" if hold_on() else b"false"), "application/json")
        if u.path == "/audio":
            if pwr["off"] or state["proc"] is None or state["proc"].poll() is not None:
                # 断电态无音频源：明确报 active=0 + seq=-1，前端据此停掉已排程的残留声音
                return self._send(b"", "application/octet-stream", 200,
                                  {"X-Au-Seq": "-1", "X-Au-Pos": "0",
                                   "X-Au-Active": "0", "X-Au-Preroll": "120"})
            q = parse_qs(u.query)
            try:
                pos = int(q.get("pos", ["0"])[0])
                seq = int(q.get("seq", ["-1"])[0])
                qnodes = max(0, min(100000, int(q.get("q", ["0"])[0])))
            except ValueError:
                pos, seq, qnodes = 0, -1, 0
            # 浏览器未播队列反压反馈：模型读 pcm.flow 防队列无限积压
            try:
                _fv = "%d %d %d\n" % (qnodes, seq, pos)
                if globals().get("_PCM_FLOW_LAST") != _fv:
                    with open(PCM_FLOW + ".tmp", "w") as _wf:
                        _wf.write(_fv)
                    os.replace(PCM_FLOW + ".tmp", PCM_FLOW)
                    globals()["_PCM_FLOW_LAST"] = _fv
            except Exception:
                pass

            def _ast():
                try:
                    ps = open(PCM_STATE).read().split()
                    return int(ps[0]), int(ps[1]), (int(ps[2]) if len(ps) > 2 else 120)
                except Exception:
                    return 0, 0, 120

            data_out = b""
            cur_seq, active, preroll = _ast()
            new_pos = 0
            for _try in range(2):
                cur_seq, active, preroll = _ast()
                read_pos = 0 if (seq != cur_seq or pos < 0) else pos
                raw = b""
                try:
                    with open(PCM_STREAM, "rb") as f:
                        f.seek(0, os.SEEK_END)
                        fsz = f.tell()
                        if read_pos > fsz:
                            read_pos = 0
                        f.seek(read_pos)
                        raw = f.read(65536)
                except OSError:
                    raw = b""
                nraw = len(raw)
                off = 0
                end_ok = 0
                while off + 16 <= nraw:
                    magic, hz, ch, n = struct.unpack_from("<IIII", raw, off)
                    if magic != PCM_MAGIC or n < 1 or n > 1152 or ch < 1 or ch > 2 or hz < 8000 or hz > 96000:
                        off += 1
                        continue
                    tot = 16 + n * ch * 2
                    if off + tot > nraw:
                        break
                    off += tot
                    end_ok = off
                s2, a2, p2 = _ast()
                data_out = raw[:end_ok]
                new_pos = read_pos + end_ok
                s2, a2, p2 = _ast()
                if s2 == cur_seq:
                    cur_seq, active, preroll = s2, a2, p2
                    break
                cur_seq, active, preroll = s2, a2, p2
                seq = -1
            return self._send(data_out, "application/octet-stream", 200,
                              {"X-Au-Seq": str(cur_seq), "X-Au-Pos": str(new_pos),
                               "X-Au-Active": str(active), "X-Au-Preroll": str(preroll)})
        self._send(b"not found", "text/plain", 404)

    def do_POST(self):
        u = urlparse(self.path)
        q = parse_qs(u.query)
        g = lambda k, d=0: int(q.get(k, [d])[0])
        if u.path == "/tap":
            push("tap %d %d 6" % (g("x"), g("y")))       # 模型侧 ctl 语义=屏幕像素，内部自己翻 raw   # 60ms 短按：够 4 次采样，又不会变成"按住"
            legacy_pause()
            # 不再 sleep：模型侧已把"输入同批到达的 shot"顺延一拍，快照必在输入生效之后
            return self._img()
        if u.path == "/drag":
            n = max(2, min(20, g("n", 8)))
            push("drag %d %d %d %d %d" % (g("x1"), g("y1"), g("x2"), g("y2"), n))
            legacy_pause()
            return self._img()
        if u.path == "/pen":
            act = q.get("act", ["down"])[0]
            # 服务端是多线程：pen 的 down/move/up 必须按到达顺序写进命令通道。
            # 否则线程切换会让 up 抢在 down 前面落地，模型就先"抬笔再落笔"，笔会一直按着——
            # 界面上正是"图标被选中/按住却没打开，下一次点击才把上一次的动作提交"。
            with pen_lock:
                if act == "down":
                    try:
                        state["pendn"] = (int(g("x")), int(g("y")))
                    except ValueError:
                        pass
                    push("pen down %d %d" % (g("x"), g("y")))
                    return self._send(b"", "text/plain", 204)
                if act == "move":
                    push("pen move %d %d" % (g("x"), g("y")))
                    return self._send(b"", "text/plain", 204)
                push("pen up")
                _arm_from_tap()
            return self._noframe()
        if u.path == "/power":
            act = q.get("act", ["down"])[0]
            if act == "down":
                dead = pwr["off"] or state["proc"] is None or state["proc"].poll() is not None
                if dead:
                    # 关机态：短按一下即开机（按用户要求；真机 PMU 上电，不需要长按）
                    t = pwr.get("timer")
                    if t:
                        t.cancel()
                        pwr["timer"] = None
                    pwr["off"] = False          # 先同步翻掉关机态，避免紧接着的取帧又回黑屏
                    pwr["off_dirty"] = True     # 开机亮屏首帧必须带 X-Changed=1
                    threading.Thread(target=power_on, daemon=True).start()
                    return self._send(b"", "text/plain", 204)
                push("pwdown")          # 真机 PMU 同时把这根脚拉低
                pwr["down"] = time.time()
                t = pwr.get("timer")
                if t:
                    t.cancel()
                t = threading.Timer(PWR_LONG, power_off)
                t.daemon = True
                t.start()
                pwr["timer"] = t
                return self._send(b"", "text/plain", 204)
            t = pwr.get("timer")
            if t:
                t.cancel()
                pwr["timer"] = None
            if not pwr["off"] and state["proc"] is not None and state["proc"].poll() is None:
                push("pwup")          # 开机态松手：取消长按关机计时并抬起引脚；关机态松手=什么都没发生
            return self._send(b"", "text/plain", 204)
        if u.path == "/usb/up":
            if not usb_state["on"]:
                return self._send(b"not on", "text/plain", 409)
            q = parse_qs(u.query)
            rel = q.get("path", ["/"])[0]
            name = q.get("name", ["upload.bin"])[0]
            n = int(self.headers.get("Content-Length") or 0)
            data = self.rfile.read(n) if n else b""
            try:
                nm = usb_save(rel, name, data)
                return self._send(('{"ok":true,"name":%s}' % json.dumps(nm)).encode("utf-8"),
                                  "application/json; charset=utf-8")
            except Exception as e:
                return self._send(json.dumps({"err": str(e)}, ensure_ascii=False).encode("utf-8"),
                                  "application/json; charset=utf-8", 400)
        if u.path == "/usb/mkdir":
            if not usb_state["on"]:
                return self._send(b"not on", "text/plain", 409)
            q = parse_qs(u.query)
            try:
                nm = usb_mkdir(q.get("path", ["/"])[0], q.get("name", [""])[0])
                return self._send(('{"ok":true,"name":%s}' % json.dumps(nm)).encode("utf-8"),
                                  "application/json; charset=utf-8")
            except Exception as e:
                return self._send(json.dumps({"err": str(e)}, ensure_ascii=False).encode("utf-8"),
                                  "application/json; charset=utf-8", 400)
        if u.path == "/usb/rm":
            if not usb_state["on"]:
                return self._send(b"not on", "text/plain", 409)
            try:
                usb_rm(parse_qs(u.query).get("path", ["/"])[0])
                return self._send(b'{"ok":true}', "application/json")
            except Exception as e:
                return self._send(json.dumps({"err": str(e)}, ensure_ascii=False).encode("utf-8"),
                                  "application/json; charset=utf-8", 400)
        if u.path == "/usb/status":
            body = {"on": bool(usb_state["on"]), "cable": bool(usb_state["cable"]),
                    "msg": usb_state["msg"]}
            return self._send(json.dumps(body, ensure_ascii=False).encode("utf-8"),
                              "application/json; charset=utf-8")
        if u.path == "/usb/cable":
            on = parse_qs(u.query).get("on", ["0"])[0] in ("1", "true", "on")
            msg = usb_plug(on, "面板开关") if on else usb_unplug()
            return self._send(msg.encode("utf-8"), "text/plain; charset=utf-8")
        if u.path == "/usb/open":
            j = usb_open()
            return self._send(json.dumps(j, ensure_ascii=False).encode("utf-8"),
                              "application/json; charset=utf-8")
        if u.path == "/usb/enter":
            msg = usb_plug(True, "页面开关")
            return self._send(msg.encode("utf-8"), "text/plain; charset=utf-8")
        if u.path == "/usb/leave":
            msg = usb_unplug()
            return self._send(msg.encode("utf-8"), "text/plain; charset=utf-8")
        if u.path == "/hold":
            on = q.get("on", ["0"])[0] in ("1", "true", "on")
            ok = hold_set(on)
            print("[hold] 拨动开关 %s -> 固件报告 %s" % ("开" if on else "关", "锁定" if hold_on() else "解锁"))
            return self._send(json.dumps({"on": hold_on(), "ok": ok}).encode(),
                              "application/json")
        if u.path == "/reboot":
            print("强制重启 QEMU")
            reboot_qemu()
            time.sleep(1.0)
            return self._img()
        if u.path == "/mkey":
            push("mkey %d" % g("i"))
            return self._noframe()
        if u.path == "/mkeyhold":
            act = q.get("act", ["down"])[0]
            if act == "up":
                push("mkeyup")            # 松手：引脚抬起到固件真正扫到为止
            else:
                push("mkeydown %d" % g("i"))   # 按住：矩阵键一直保持按下，连按由固件自己产生
            return self._noframe()
        if u.path == "/key":
            pin = q.get("pin", ["0x2c"])[0]
            act = q.get("act", ["tap"])[0]
            if act == "down":
                push("keyp %s" % pin)      # 按住：引脚一直拉低
            elif act == "up":
                push("keyr")               # 松开
            else:
                push("key %s" % pin)
            return self._noframe()
        self._send(b"not found", "text/plain", 404)


def free_port(start=8090):
    """优先用起始端口：TIME_WAIT 里的旧连接不该把端口挤走
    （挤走了浏览器还停在 8090，页面就再也连不上新实例）。
    服务器端本来就开了 allow_reuse_address，这里同一口径探测。"""
    for p in range(start, start + 40):
        s = socket.socket()
        try:
            s.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
            s.bind(("127.0.0.1", p))
            s.close()
            return p
        except OSError:
            s.close()
    return 8099



def _vid_find_in_vol(v, guest_path, want_size):
    norm = str(guest_path or '').replace('/', '\\')
    parts = [x for x in norm.split('\\') if x]
    if parts and parts[0].endswith(':'):
        parts = parts[1:]

    def dir_ents(cl):
        try:
            return [e for e in v.read_dir(cl)
                    if e['name'] not in ('.', '..') and not (e['attr'] & 0x08)]
        except BaseException:
            return []

    def is_vid(e):
        return (not (e['attr'] & 0x10)) and e['name'].lower().endswith(('.avi', '.mp4'))

    found = None
    cur = v.root_cluster
    if parts:
        okp = True
        for i, comp in enumerate(parts):
            hit = next((e for e in dir_ents(cur) if e['name'].lower() == comp.lower()), None)
            if not hit:
                okp = False; break
            if i < len(parts) - 1:
                if not (hit['attr'] & 0x10):
                    okp = False; break
                cur = hit['cluster']
            else:
                if is_vid(hit):
                    found = hit
    if want_size and found and int(found['size']) != int(want_size):
        found = None
    if not found and want_size:
        # 兜底：根目录及一级子目录按精确大小匹配真实视频文件
        pool = list(dir_ents(v.root_cluster))
        for e in list(pool):
            if e['attr'] & 0x10:
                pool.extend(dir_ents(e['cluster']))
        found = next((e for e in pool if is_vid(e) and int(e['size']) == int(want_size)), None)
    return found


def _rgb_cache_find(prefix, src_prefix, sz, dw, dh):
    """查 work/vidcache 中已完整预解码的 RGB24 帧序列，命中则免 ffmpeg 重解码。
    新命名按文件大小+尺寸精确定位；旧 slot 命名用同 slot 源 AVI 大小核对，兼容历史缓存。"""
    cdir = os.path.join(HERE, 'work', 'vidcache')
    fb = dw * dh * 3
    if fb <= 0 or sz <= 0:
        return '', 0
    cand = os.path.join(cdir, '%s_%d_%dx%d.rgb' % (prefix, sz, dw, dh))
    if os.path.isfile(cand):
        nb = os.path.getsize(cand)
        if nb >= fb and nb % fb == 0:
            return cand, nb // fb
    for slot in range(4):
        old = os.path.join(cdir, '%s_%d_%dx%d.rgb' % (prefix, slot, dw, dh))
        src = os.path.join(FAST, '%s_%d.avi' % (src_prefix, slot))
        if os.path.isfile(old) and os.path.isfile(src) and os.path.getsize(src) == sz:
            nb = os.path.getsize(old)
            if nb >= fb and nb % fb == 0:
                return old, nb // fb
    return '', 0


def fs_vid_export_loop():
    """全屏横屏专用高清预解码（独立槽位与缓存，不干扰非全屏 211x158 帧桥）。
    监听 FAST/fs_vid.req (gp\tsz\tdw\tdh)，写 FAST/fs_vid.ok。"""
    req_p = os.path.join(FAST, 'fs_vid.req')
    ok_p = os.path.join(FAST, 'fs_vid.ok')
    done_key = None
    slot = 0
    while True:
        try:
            if not os.path.exists(req_p):
                time.sleep(0.25); continue
            with open(req_p, 'rb') as rf:
                line = rf.read(1024).decode('gbk', 'replace').strip()
            tab = line.find('\t')
            if tab <= 0:
                time.sleep(0.25); continue
            gp = line[:tab]
            rest = line[tab + 1:].split('\t')
            try: sz = int((rest[0] if rest else '0').strip() or '0')
            except Exception: sz = 0
            try: req_dw, req_dh = int(rest[1].strip()), int(rest[2].strip())
            except Exception: req_dw, req_dh = 320, 240
            if req_dw < 16 or req_dw > 320: req_dw = 320
            if req_dh < 16 or req_dh > 240: req_dh = 240
            key = (gp, sz, req_dw, req_dh)
            if key == done_key:
                time.sleep(0.25); continue
            cdir = os.path.join(HERE, 'work', 'vidcache')
            os.makedirs(cdir, exist_ok=True)
            # 先查磁盘缓存：重启/重复全屏时直接复用完整 RGB 帧序列，
            # 免 ffmpeg 重解码近 1GB（此前每次进全屏都要卡十几秒）
            rgb_p, rgb_nf = _rgb_cache_find('fsvid', 'fs_vid_src', sz, req_dw, req_dh)
            if rgb_p:
                ok_tmp = ok_p + '.tmp'
                with open(ok_tmp, 'w', encoding='gbk') as kf:
                    kf.write('%s\t%d\t%s\t%s\t%d\t%d\t%d\n' % (gp, sz, rgb_p, rgb_p, req_dw, req_dh, rgb_nf))
                os.replace(ok_tmp, ok_p)
                done_key = key
                print('[fsvid] 复用全屏高清帧缓存 %s: %d 帧 (%dx%d)' % (gp, rgb_nf, req_dw, req_dh), flush=True)
                time.sleep(0.15); continue
            v = Vol(NAND, writable=False)
            try:
                e = _vid_find_in_vol(v, gp, sz)
                if not e:
                    time.sleep(0.4); continue
                data = b''.join(v.cread(c) for c in v.chain(e['cluster']))[:e['size']]
                if len(data) < 1024 or len(data) != int(e['size']):
                    time.sleep(0.4); continue
            finally:
                try: v.f.close()
                except Exception: pass
            slot = (slot + 1) % 4
            out_p = os.path.join(FAST, 'fs_vid_src_%d.avi' % slot)
            tmp_p = out_p + '.tmp'
            with open(tmp_p, 'wb') as of: of.write(data)
            os.replace(tmp_p, out_p)
            cand = os.path.join(cdir, 'fsvid_%d_%dx%d.rgb' % (sz, req_dw, req_dh))
            tmp_rgb = cand + '.tmp.%d' % os.getpid()
            ff = os.path.join(HERE, 'bin', 'ffmpeg-static')
            if not os.path.isfile(ff) or not os.access(ff, os.X_OK):
                ff = 'ffmpeg' if subprocess.call(['which', 'ffmpeg'], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL) == 0 else None
            if ff:
                try:
                    r = subprocess.run([ff, '-v', 'error', '-y', '-i', out_p,
                                        '-vf', 'scale=%d:%d:flags=fast_bilinear' % (req_dw, req_dh),
                                        '-f', 'rawvideo', '-pix_fmt', 'rgb24', tmp_rgb],
                                       capture_output=True, timeout=90)
                    if r.returncode == 0 and os.path.isfile(tmp_rgb):
                        nb = os.path.getsize(tmp_rgb)
                        fb = req_dw * req_dh * 3
                        nf = nb // fb
                        if nf > 0 and nb == nf * fb:
                            os.replace(tmp_rgb, cand)
                            rgb_p, rgb_nf = cand, nf
                except Exception as ex:
                    print('[fsvid] 高清预解码异常: %r' % (ex,), flush=True)
            if os.path.exists(tmp_rgb):
                try: os.unlink(tmp_rgb)
                except OSError: pass
            ok_tmp = ok_p + '.tmp'
            with open(ok_tmp, 'w', encoding='gbk') as kf:
                if rgb_p and rgb_nf > 0:
                    kf.write('%s\t%d\t%s\t%s\t%d\t%d\t%d\n' % (gp, int(e['size']), out_p, rgb_p, req_dw, req_dh, rgb_nf))
            os.replace(ok_tmp, ok_p)
            done_key = key
            if rgb_p: print('[fsvid] 全屏高清预解码完成 %s: %d 帧 (%dx%d)' % (gp, rgb_nf, req_dw, req_dh), flush=True)
        except Exception:
            time.sleep(0.5)


def _win_find_preset_avi(v):
    """找“产品信息”页内嵌的预置视频：固件路径是 C:\\_预置资料\\[预置]心有大未来.avi；
    若 NAND 里的文件是历史上传的无前缀名，也按同目录同名回退。"""
    for gp in (r'C:\_预置资料\[预置]心有大未来.avi',
               r'C:\_预置资料\心有大未来.avi',
               r'C:\心有大未来.avi'):
        try:
            e = _vid_find_in_vol(v, gp, 0)
        except Exception:
            e = None
        if e:
            return gp, e

    def _scan_dir(cl, prefix):
        try:
            ents = v.read_dir(cl)
        except Exception:
            return None
        for e in ents:
            if e['name'] in ('.', '..') or (e['attr'] & 0x10):
                continue
            if e['name'].lower().endswith('.avi') and '心有大未来' in e['name']:
                return prefix + '\\' + e['name'], e
        return None

    try:
        root = v.read_dir(v.root_cluster)
    except Exception:
        root = []
    for e in root:
        if (e['attr'] & 0x10) and e['name'] == '_预置资料':
            hit = _scan_dir(e['cluster'], 'C:\\_预置资料')
            if hit:
                return hit
    hit = _scan_dir(v.root_cluster, 'C:')
    return hit if hit else (None, None)


def win_vid_export_loop():
    """按模型 avi_win.req（w h fps nf ab sr）把“产品信息”页内嵌 AVI 预解码成
    hle-assets/vframes/win_*.yuv420（≤240x192、逐行 yuv420p），供模型窗口内叠加。
    产物写入 hle-assets，跨重启复用；首次打开时 ffmpeg 解码约 1~2 秒。"""
    req_p = os.path.join(FAST, 'avi_win.req')
    vdir = os.path.join(HERE, 'hle-assets', 'vframes')
    done_key = None
    fail_until = 0.0
    while True:
        try:
            if not os.path.exists(req_p):
                time.sleep(0.3); continue
            try:
                txt = open(req_p, 'r').read().split()
            except OSError:
                time.sleep(0.3); continue
            if len(txt) < 6:
                time.sleep(0.3); continue
            try:
                vw, vh, vfps, vnf, vab, vsr = [int(x) for x in txt[:6]]
            except ValueError:
                time.sleep(0.3); continue
            if min(vw, vh, vfps, vnf) <= 0:
                time.sleep(0.3); continue
            key = (vw, vh, vfps, vnf, vab, vsr)
            stem = 'win_%dx%d_%dfps_%dfr' % (vw, vh, vfps, vnf)
            ipath = os.path.join(vdir, stem + '.info')
            ypath = os.path.join(vdir, stem + '.yuv420')
            if os.path.isfile(ipath) and os.path.isfile(ypath):
                if key != done_key:
                    try:
                        vals = [int(x) for x in open(ipath).read().split()]
                        if len(vals) >= 6 and tuple(vals[:6]) == key:
                            done_key = key
                    except Exception:
                        pass
                time.sleep(0.3); continue
            if key == done_key or time.time() < fail_until:
                time.sleep(0.3); continue

            v = None
            try:
                v = Vol(NAND, writable=False)
                gp, e = _win_find_preset_avi(v)
                if not e:
                    print('[winvid] 找不到预置视频（C:\\_预置资料\\[预置]心有大未来.avi），等待文件出现', flush=True)
                    fail_until = time.time() + 2.0
                    time.sleep(0.3); continue
                data = b''.join(v.cread(c) for c in v.chain(e['cluster']))[:e['size']]
                if len(data) < 1024 or len(data) != int(e['size']):
                    print('[winvid] 读取预置视频失败/长度不符 size=%d got=%d' % (int(e['size']), len(data)), flush=True)
                    fail_until = time.time() + 1.0
                    time.sleep(0.3); continue
            finally:
                if v is not None:
                    try: v.f.close()
                    except Exception: pass

            cdir = os.path.join(HERE, 'work', 'vidcache')
            os.makedirs(cdir, exist_ok=True)
            src_p = os.path.join(cdir, stem + '.src.avi')
            src_tmp = src_p + '.tmp.%d' % os.getpid()
            with open(src_tmp, 'wb') as of:
                of.write(data)
            os.replace(src_tmp, src_p)

            # 等比缩进 240x192 内且宽高保持偶数（320x240 -> 240x180），叠加时按源比例铺到固件视频窗口
            maxw, maxh = 240, 192
            if vw * maxh >= vh * maxw:
                dw = maxw; dh = int(round(maxw * vh / float(vw)))
            else:
                dh = maxh; dw = int(round(maxh * vw / float(vh)))
            if dw > maxw: dw = maxw
            if dh > maxh: dh = maxh
            dw &= ~1; dh &= ~1
            if dw < 16 or dh < 16:
                fail_until = time.time() + 1.0; time.sleep(0.3); continue

            ff = os.path.join(HERE, 'bin', 'ffmpeg-static')
            if not os.path.isfile(ff) or not os.access(ff, os.X_OK):
                ff = 'ffmpeg' if subprocess.call(['which', 'ffmpeg'], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL) == 0 else None
            if not ff:
                print('[winvid] 没有 ffmpeg，无法预解码产品信息视频', flush=True)
                fail_until = time.time() + 3.0; time.sleep(0.3); continue

            os.makedirs(vdir, exist_ok=True)
            tmp_y = ypath + '.tmp.%d' % os.getpid()
            t0 = time.time()
            r = subprocess.run([ff, '-v', 'error', '-y', '-i', src_p,
                                '-vf', 'scale=%d:%d:flags=fast_bilinear' % (dw, dh),
                                '-f', 'rawvideo', '-pix_fmt', 'yuv420p', tmp_y],
                               capture_output=True, timeout=300)
            fb = dw * dh * 3 // 2
            nf_actual = 0
            if r.returncode == 0 and os.path.isfile(tmp_y):
                nb = os.path.getsize(tmp_y)
                nf_actual = nb // fb
                if nf_actual <= 0 or nb != nf_actual * fb:
                    nf_actual = 0
            if nf_actual <= 0:
                try: os.unlink(tmp_y)
                except OSError: pass
                print('[winvid] ffmpeg 预解码失败 rc=%s %s' % (r.returncode, (r.stderr or b'')[:200],), flush=True)
                fail_until = time.time() + 2.0; time.sleep(0.3); continue
            if nf_actual != vnf:
                print('[winvid] 提示：实测帧数 %d 与固件指纹 %d 不同，按固件指纹登记' % (nf_actual, vnf), flush=True)
            os.replace(tmp_y, ypath)
            info_tmp = ipath + '.tmp.%d' % os.getpid()
            with open(info_tmp, 'w') as f:
                f.write('%d %d %d %d %d %d %d %d\n' % (vfps, vnf, vw, vh, vab, vsr, dw, dh))
            os.replace(info_tmp, ipath)
            done_key = key
            print('[winvid] 窗口视频预解码完成 %s: %d 帧 %dx%d (%.2fs, 源 %dx%d@%dfps) -> %s'
                  % (gp, nf_actual, dw, dh, time.time() - t0, vw, vh, vfps, stem), flush=True)
        except Exception as ex:
            print('[winvid] 预解码异常: %r' % (ex,), flush=True)
            fail_until = time.time() + 1.0
            time.sleep(0.5)


def vid_export_loop():
    """按模型 vid.req 把 C: 卷真实视频一次性导出到本地文件，供模型 libviddec 解真实码流。
    轮换 4 个槽位文件名，保证新文件路径字符串不同、触发解码器重新 open；固定小状态文件不超界。"""
    req_p = os.path.join(FAST, 'vid.req')
    ok_p = os.path.join(FAST, 'vid.ok')
    done_key = None
    slot = 0
    while True:
        try:
            if not os.path.exists(req_p):
                time.sleep(0.2)
                continue
            with open(req_p, 'rb') as rf:
                line = rf.read(1024).decode('gbk', 'replace').strip()
            tab = line.find('\t')
            if tab <= 0:
                time.sleep(0.2)
                continue
            gp = line[:tab]
            rest = line[tab + 1:].split('\t')
            try:
                sz = int((rest[0] if rest else '0').strip() or '0')
            except Exception:
                sz = 0
            req_dw, req_dh = 0, 0
            if len(rest) >= 3:
                try:
                    req_dw, req_dh = int(rest[1].strip()), int(rest[2].strip())
                except Exception:
                    req_dw, req_dh = 0, 0
            key = (gp, sz, req_dw, req_dh)
            if key == done_key:
                time.sleep(0.2)
                continue
            v = None
            try:
                v = Vol(NAND, writable=False)
                e = _vid_find_in_vol(v, gp, sz)
                if not e:
                    time.sleep(0.4)
                    continue
                data = b''.join(v.cread(c) for c in v.chain(e['cluster']))[:e['size']]
                if len(data) < 1024 or len(data) != int(e['size']):
                    time.sleep(0.4)
                    continue
                slot = (slot + 1) % 4
                out_p = os.path.join(FAST, 'vid_src_%d.avi' % slot)
                tmp_p = out_p + '.tmp'
                with open(tmp_p, 'wb') as of:
                    of.write(data)
                os.replace(tmp_p, out_p)
                # 用随包自包含静态 ffmpeg 预解码整段真实码流为固定宽高 RGB24 帧序列（存磁盘目录，不占 tmpfs），
                # 模型 mvr 按固件真实帧号 pread 读取合成进原生 MP4 窗口，彻底摆脱宿主 libavformat 依赖。
                rgb_p, rgb_nf = '', 0
                try:
                    ff = os.path.join(HERE, 'bin', 'ffmpeg-static')
                    if not os.path.isfile(ff) or not os.access(ff, os.X_OK):
                        ff = 'ffmpeg' if subprocess.call(['which', 'ffmpeg'], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL) == 0 else None
                    dw, dh = req_dw, req_dh
                    if dw < 16 or dh < 16:
                        dw, dh = 211, 158
                    if dw > 211: dw = 211
                    if dh > 158: dh = 158
                    rgb_p, rgb_nf = _rgb_cache_find('vid', 'vid_src', sz, dw, dh)
                    if rgb_p:
                        print('[mvr] 复用窗口码流帧缓存 %s: %d 帧 (%dx%d)' % (gp, rgb_nf, dw, dh), flush=True)
                    elif ff:
                        cdir = os.path.join(HERE, 'work', 'vidcache')
                        os.makedirs(cdir, exist_ok=True)
                        cand = os.path.join(cdir, 'vid_%d_%dx%d.rgb' % (sz, dw, dh))
                        tmp_rgb = cand + '.tmp.%d' % os.getpid()
                        r = subprocess.run([ff, '-v', 'error', '-y', '-i', out_p,
                                            '-vf', 'scale=%d:%d:flags=fast_bilinear' % (dw, dh),
                                            '-f', 'rawvideo', '-pix_fmt', 'rgb24', tmp_rgb],
                                           capture_output=True, timeout=90)
                        if r.returncode == 0 and os.path.isfile(tmp_rgb):
                            nb = os.path.getsize(tmp_rgb)
                            frame_bytes = dw * dh * 3
                            nf = nb // frame_bytes
                            if nf > 0 and nb == nf * frame_bytes:
                                os.replace(tmp_rgb, cand)
                                rgb_p, rgb_nf = cand, nf
                                print('[mvr] 真实码流预解码完成 %s: %d 帧 (%dx%d) -> %s' % (gp, nf, dw, dh, os.path.basename(cand)), flush=True)
                            else:
                                try: os.unlink(tmp_rgb)
                                except OSError: pass
                        elif os.path.exists(tmp_rgb):
                            try: os.unlink(tmp_rgb)
                            except OSError: pass
                except Exception as ex:
                    print('[mvr] 预解码异常回退 libviddec: %r' % (ex,), flush=True)
                ok_tmp = ok_p + '.tmp'
                with open(ok_tmp, 'w', encoding='gbk') as kf:
                    if rgb_p and rgb_nf > 0:
                        kf.write('%s\t%d\t%s\t%s\t%d\t%d\t%d\n' % (gp, int(e['size']), out_p, rgb_p, dw, dh, rgb_nf))
                    else:
                        kf.write('%s\t%d\t%s\n' % (gp, int(e['size']), out_p))
                os.replace(ok_tmp, ok_p)
                done_key = key
                print('[mvr] 已导出真实视频 %s -> %s (%d 字节)' % (gp, os.path.basename(out_p), len(data)), flush=True)
            finally:
                if v is not None:
                    try:
                        v.f.close()
                    except Exception:
                        pass
            time.sleep(0.15)
        except BaseException:
            time.sleep(0.5)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--port", type=int, default=0)
    ap.add_argument("--no-browser", action="store_true")
    a = ap.parse_args()

    for f, msg in ((QEMU, "缺 bin/qemu-system-arm"), (FW, "缺 firmware/V100U6.1.dec.bin")):
        if not os.path.exists(f):
            sys.exit("✗ " + msg)
    # NAND 缺失不要在这里报错：start_qemu() 会用 build_nand.py 自动重建（约 3 秒）

    print("启动 QEMU ……")
    start_qemu()
    threading.Thread(target=calib_thread, daemon=True).start()
    threading.Thread(target=watch_shutdown, daemon=True).start()
    threading.Thread(target=usb_watch, daemon=True).start()
    threading.Thread(target=usb_idle_watch, daemon=True).start()
    threading.Thread(target=vid_export_loop, daemon=True).start()
    threading.Thread(target=fs_vid_export_loop, daemon=True).start()
    threading.Thread(target=win_vid_export_loop, daemon=True).start()
    time.sleep(1.0)
    port = a.port or free_port()
    srv = ThreadingHTTPServer(("0.0.0.0", port), H)
    print("模拟器已启动：http://127.0.0.1:%d/" % port)
    print("（约 5 秒自动完成校准进桌面；进不去点页面上的“强制重启”）")
    if not a.no_browser:
        threading.Timer(2.0, lambda: webbrowser.open("http://127.0.0.1:%d/" % port)).start()
    try:
        srv.serve_forever()
    except KeyboardInterrupt:
        pass
    finally:
        if state["proc"]:
            state["proc"].terminate()


if __name__ == "__main__":
    main()
