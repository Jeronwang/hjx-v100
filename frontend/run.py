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
CTL = os.path.join(WORK, "ctl.cmd")
NOW_RAW = os.path.join(WORK, "now.raw")
NOW_OK = os.path.join(WORK, "now.ok")
# 模型按 LCD 的 +0x10 寄存器写出当前屏方向（"240x320" 竖屏 / "320x240" 横屏）
ORIENT = os.path.join(WORK, "orient.txt")

FW = os.path.join(HERE, "firmware", "V100U6.1.dec.bin")
NAND = os.environ.get("HJX_V100_NAND") or os.path.join(HERE, "nand", "v100_nand.bin")
QEMU = os.path.join(HERE, "bin", "qemu-system-arm")

state = {"proc": None}
lock = threading.Lock()
shot_lock = threading.Lock()

# ---- 按键灯（蓝色）----
# 真机的按键灯不是固件引脚控制的：实测（p60/p62/p63）固件里只有一路可控灯 ——
# bank1 +0x100 bit18（引脚 0x32，屏背光），且它始终为高、从不到时熄灭，GPIO/LCD 全量写日志里
# 没有第二条灯通道；固件设置菜单里的"按键灯光："（字符串 0x30246cfc）不驱动任何可观测引脚。
# 所以"按一下亮几秒就灭"是板上硬件定时做的。模型里已按板级语义补了这个控制器：
# 任意按键/触屏输入 → 灯亮 HJX_KEYLIGHT_MS（默认 5000ms）→ 自动熄灭，
# 状态写在 HJX_CTLOUT/keylight.state。
# 注：前端那个"按键灯小圆点"已按用户要求删除，界面上不再显示任何灯。
GPIO_LOG = os.path.join(WORK, "gpio.log")
LIGHT_STATE = os.path.join(WORK, "keylight.state")
# lamp: 0=电池供电（按键灯蓝） 1=充电中（红，未充满） 2=已充满（绿）
pins = {"bl": 0, "bank1": 0, "bank0": 0, "upd": 0.0}


def light_on():
    """读模型给的板级键盘灯状态（1=亮 0=灭），文件不存在按灭处理。"""
    try:
        with open(LIGHT_STATE) as f:
            return 1 if f.read().strip() == "1" else 0
    except OSError:
        return pins.setdefault("_last_light", 0)


def gpio_tail():
    """尾随模型的 GPIO 写日志，解析背光引脚状态（只读日志，不影响任何硬件语义）。"""
    pos = 0
    while True:
        try:
            sz = os.path.getsize(GPIO_LOG)
            if sz < pos:
                pos = 0
            if sz > pos:
                with open(GPIO_LOG, "rb") as f:
                    f.seek(pos)
                    buf = f.read()
                    pos = f.tell()
                for line in buf.decode("utf-8", "ignore").splitlines():
                    t = line.split()
                    if len(t) < 3 or t[0] != "W":
                        continue
                    try:
                        off = int(t[1], 16)
                        val = int(t[2], 16)
                    except ValueError:
                        continue
                    if off == 0x100:            # bank1 输出：bit18 = 引脚 0x32（背光/键盘灯）
                        pins["bank1"] = val
                        pins["bl"] = 1 if (val >> 18) & 1 else 0
                        pins["upd"] = time.time()
                    elif off == 0x000:          # bank0 输出：关机时序里拉高 0x12/0x13
                        pins["bank0"] = val
        except OSError:
            pass
        time.sleep(0.2)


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


def png_from_raw(raw, w=240, h=320):
    stride = w * 3
    rows = b"".join(b"\x00" + raw[y * stride:(y + 1) * stride] for y in range(h))

    def chunk(tag, data):
        c = struct.pack(">I", len(data)) + tag + data
        return c + struct.pack(">I", zlib.crc32(tag + data) & 0xFFFFFFFF)

    ihdr = struct.pack(">IIBBBBB", w, h, 8, 2, 0, 0, 0)
    return (b"\x89PNG\r\n\x1a\n" + chunk(b"IHDR", ihdr)
            + chunk(b"IDAT", zlib.compress(rows, 1)) + chunk(b"IEND", b""))


def push(cmd):
    with lock:
        with open(CTL, "a") as f:
            f.write(cmd + "\n")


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


LAST = {"raw": None, "changed": True}


def shot(timeout=3.0):
    """抓当前帧。模型端收到 shot 即刻快照（不再等两拍一致），这里只负责取。"""
    with shot_lock:
        push("shot")
        if not wait_ok(timeout):
            return b""            # 超时不能把上一帧当新帧返回（关机/重启瞬间会读到旧画面）
        try:
            with open(NOW_RAW, "rb") as f:
                raw = f.read()
        except OSError:
            return b""
    if len(raw) == 240 * 320 * 3:
        prev = LAST["raw"]
        LAST["changed"] = (prev is None) or (prev != raw)
        LAST["raw"] = raw
        png = png_from_raw(raw, *cur_dims())
        LAST["png"] = png          # U 盘模式冻结 VM 时，前端靠这帧保持画面
        return png
    return b""


CAL_PTS = [(20, 20), (219, 20), (20, 299), (119, 159)] * 3   # 真机校准顺序：左上→右上→左下→中心
UI_WHITE = 30000                                               # 白像素超过这个数=已经不在校准页
PWR_LONG = 1.0                                                 # 长按电源键判定秒数（真机长按开机/关机；按用户要求缩短到 1 秒）
pwr = {"off": False, "timer": None, "down": 0.0, "auto": False}
# 模型在"固件进入自动关机等待"时写下这个文件（真机此刻由 PMU 断电，模拟器照做）
SD_FLAG = os.path.join(WORK, "shutdown.flag")


def read_raw(timeout=2.0):
    """读当前帧原始像素（同时用来判断是否还停在校准页）。"""
    push("shot")
    if not wait_ok(timeout):
        return b""
    try:
        with open(NOW_RAW, "rb") as f:
            return f.read()
    except OSError:
        return b""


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
    try:
        with open(NOW_RAW, "rb") as f:
            raw = f.read()
    except OSError:
        return False
    return any(raw)


def black_screen():
    """关机态画面：全黑（PMU 断电后屏不显示）。"""
    global BLACK_PNG
    if BLACK_PNG is None:
        BLACK_PNG = png_from_raw(bytes(240 * 320 * 3))
    return BLACK_PNG


def watch_shutdown():
    """固件自己按设置"自动关机"（默认闲置 3 分钟）走到断电等待时，模型会写下 shutdown.flag。
    真机这时 PMU 直接切电、屏幕黑掉；这里照做，否则画面会永远停在最后一帧，看起来像卡死。"""
    while True:
        time.sleep(1.2)
        if os.path.exists(SD_FLAG):
            try:
                os.unlink(SD_FLAG)
            except OSError:
                pass
            if not pwr["off"]:
                pwr["auto"] = True
                print("[pwr] 固件自动关机 → 按真机断电")
                power_off()


def power_off():
    """长按电源键 = 真机 PMU 断电。
    实测固件运行期并不轮询电源键引脚（按住 10 秒画面毫无反应），真机的"长按关机"由电源管理芯片完成，
    所以这里按硬件断电建模：先置关机态、再停 VM。已写入 NAND 的数据在 commit 时就 fwrite 落盘了，不受影响。"""
    usb_state["on"] = False
    usb_state["hits"] = 0
    with lock:
        pwr["off"] = True
        p = state.get("proc")
        if p is not None and p.poll() is None:
            p.terminate()
            try:
                p.wait(timeout=3)
            except subprocess.TimeoutExpired:
                p.kill()
    print("[pwr] 长按断电（关机）")


def power_on():
    """关机态按键 = 冷启动（真机再按开关机键就是重新开机）。"""
    pwr["off"] = False
    pwr["auto"] = False
    start_qemu()
    threading.Thread(target=calib_thread, daemon=True).start()
    print("[pwr] 开机")


def reboot_qemu():
    """强制重启：直接杀掉 QEMU 进程再拉起（死机时也能用，不依赖客户机状态）"""
    usb_state["on"] = False
    usb_state["hits"] = 0
    with lock:
        p = state.get("proc")
        if p is not None and p.poll() is None:
            p.terminate()
            try:
                p.wait(timeout=3)
            except subprocess.TimeoutExpired:
                p.kill()
    for f in (CTL, NOW_OK):
        try:
            os.unlink(f)
        except OSError:
            pass
    time.sleep(0.3)
    return start_qemu()


def _kill_stray_qemu():
    """单实例护栏：一个模拟器只能有一个 QEMU。
    以前 U 盘模式是"杀掉 VM 再拉一个"，一旦有并发/漏 wait，就会在同一台机器上叠出
    多个实例，抢同一份 v100_nand.bin（互相覆盖卷内容）、把内存和 swap 吃满、把
    前端线程卡在取帧锁上。这里在每次拉起前把本进程遗留的 QEMU 子进程收干净。"""
    p = state.get("proc")
    keep = p.pid if (p is not None and p.poll() is None) else None
    me = os.getpid()
    try:
        pids = [int(x) for x in os.listdir("/proc") if x.isdigit()]
    except OSError:
        return
    for pid in pids:
        if pid == keep:
            continue
        try:
            ppid = int(open("/proc/%d/stat" % pid).read().split(")")[-1].split()[1])
            if ppid != me:
                continue
            cmd = open("/proc/%d/cmdline" % pid, "rb").read().decode("utf-8", "replace")
        except (OSError, IndexError, ValueError):
            continue
        if "qemu-system-arm" in cmd:
            print("[guard] 收掉遗留的 QEMU 子进程 %d" % pid)
            try:
                os.kill(pid, signal.SIGKILL)
            except OSError:
                pass


def start_qemu():
    # 白屏窗口从"按下电源键"这一刻就开始，而不是等 QEMU 进程拉起来以后：
    # 之前这两行放在函数末尾（spawn 之后 3 秒），所以按下去大约 2.5 秒画面还是黑的。
    _kill_stray_qemu()
    state["boot_t0"] = time.time()
    state["drawn"] = False
    os.makedirs(WORK, exist_ok=True)
    if not os.path.exists(NAND):
        print("第一次运行：正在从固件重建 NAND 镜像（约 10 秒）…")
        subprocess.check_call([sys.executable, os.path.join(HERE, "build_nand.py"), HERE])
    for p in (CTL, NOW_OK, NOW_RAW, SD_FLAG):
        if os.path.exists(p):
            os.unlink(p)
    env = dict(os.environ)
    # 笔：只有前端点按时才落笔（原来让笔"常按"，那就是自己乱跳标签的根源）
    env["HJX_TOUCH"] = ""           # 笔完全由前端 ctl 点按驱动（模型不再自己常按）
    env["HJX_TSPEN"] = "0"
    env["HJX_IDFAM"] = "61"         # 6.1 固件家族
    env["HJX_FIFOCLR"] = "0"
    env["HJX_PINIDLE"] = "1"        # 实体按键引脚按"松开"建模（原来读成全部按住 → 一直翻页）
    env["HJX_CTL"] = CTL
    env["HJX_CTLOUT"] = WORK
    env["HJX_NANDIMG"] = NAND
    env["HJX_TICK_MS"] = "5"        # 系统节拍 5ms（原来 10ms：界面大约每 2 秒才重画一次，现在约 0.7 秒）
    env["HJX_PWRPULSE"] = "1000"   # 开机脉冲 1 秒，与"长按 1 秒开机"的真机语义对齐（原来 800ms）
    env["HJX_MKHOLD"] = "300"      # 矩阵键最长按住节拍数：模型会自动"按住到被扫描读走再松"
    env["HJX_GPIOLOG"] = GPIO_LOG  # 只为读背光/按键灯引脚状态，日志本身不改变任何硬件语义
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
usb_state = {"on": False, "msg": "", "hits": 0, "cool_until": 0.0, "cable": False, "armed": False}
# armed：用户是从工具页的【U 盘】图标进的（真机唯一传文件入口）。
# 数据传输→与电脑同步 是刷机/同步入口，固件同样会拉引脚 11，但不能把卷挂成 U 盘。
USB_ARM_PT = (200, 72)      # 工具页 U 盘图标（240x320 设备坐标）
USB_DISARM_PT = (110, 190)  # 工具页 数据传输图标
USB_WAIT = os.path.join(WORK, "usbwait.txt")   # 模型写的引脚 11 轮询速率


PAGE_DATA = 2048
SPARE = 64
PAGE = PAGE_DATA + SPARE
USB_VOL_BASE = 0xc600000


class Vol:
    """按 FAT32 语义读 C: 卷；写入先落在内存，最后 commit 回 NAND 镜像。"""

    def __init__(self, img_path, writable=False):
        self.path = img_path
        self.f = open(img_path, 'r+b' if writable else 'rb')
        self.dirty = {}          # page_no -> bytearray(2048)
        bs = self.read(0, 512)
        if bs[510:512] != b'\x55\xaa':
            raise SystemExit('卷首不是 FAT 引导扇区（0x55AA 缺失）')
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
                    raise SystemExit('镜像被截断：page %d' % pg)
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

    def commit(self):
        for pg, buf in sorted(self.dirty.items()):
            self.f.seek(USB_VOL_BASE + pg * PAGE)
            self.f.write(buf)
        self.f.flush()
        n = len(self.dirty)
        self.dirty.clear()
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
                part = e[1:11] + e[14:26] + e[28:32]
                lfn.insert(0, part)
                continue
            name = None
            if lfn:
                u = b''.join(lfn).decode('utf-16-le', 'replace')
                u = u.split('\x00')[0]
                # 固件把长文件名槽当"垃圾桶"用（复用旧槽位、不写校验和），
                # 只有内容看起来像正常名字时才采纳，否则退回 8.3 短名。
                if u and all(0x20 <= ord(c) and not (0xe000 <= ord(c) <= 0xf8ff)
                             and ord(c) != 0xfffd for c in u):
                    name = u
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
                    lfn.insert(0, e[1:11] + e[14:26] + e[28:32])
                    continue
                name = None
                if lfn:
                    u = b''.join(lfn).decode('utf-16-le', 'replace').split('\x00')[0]
                    if u and all(0x20 <= ord(ch) and not (0xe000 <= ord(ch) <= 0xf8ff)
                                 and ord(ch) != 0xfffd for ch in u):
                        name = u
                    lfn = []
                if not name:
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
            raise SystemExit('卷满：需要 %d 簇，只有 %d 簇空闲' % (need, len(free)))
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
            raise SystemExit('短名用尽：%s' % name)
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
            raise SystemExit('文件名过长：%s' % name)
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

    def import_tree(self, src, log=print):
        """把目录内容同步回卷：新增 → 建；内容变 → 覆盖；卷里多出来的 → 删。"""
        self.fat_load()
        self._import_dir(self.root_cluster, src, '/', log)
        self.fat_flush()

    def _import_dir(self, cluster, path, rel, log):
        ents = {nm: {'attr': attr, 'cluster': cl, 'size': sz}
                for ci, off, e11, nm, attr, cl, sz in self.entries_with_offsets(cluster)
                if nm not in ('.', '..') and not (attr & 0x08)}
        local = sorted(os.listdir(path))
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
                self._import_dir(sub, full, rel + nm + '/', log)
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
        for nm, e in ents.items():
            if nm not in local:
                self.delete(cluster, nm)
                log('  - 删除 %s%s' % (rel, nm))



def usb_export():
    """把 C: 卷展开成普通文件夹（用户直接拖文件进出）。"""
    if os.path.isdir(USB_DIR):
        shutil.rmtree(USB_DIR)
    os.makedirs(USB_DIR, exist_ok=True)
    v = Vol(NAND)
    v.export(USB_DIR)
    return USB_DIR


def usb_sync():
    """把文件夹内容写回 C: 卷（新增/覆盖/删除），只提交被改动的页。"""
    v = Vol(NAND, writable=True)
    v.import_tree(USB_DIR, log=lambda s: print("[usb]" + s))
    n = v.commit()
    return n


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
    这一步不改变任何设备状态，只是把已连接状态下的卷做成可编辑的文件夹。"""
    if usb_state["on"]:
        return usb_state["msg"]
    if _qemu_pid() is None:
        return "模拟器没有在运行"
    try:
        shot(1.5)        # 抓一张"已连接"画面：冻结期间前端就盯着这一帧
        state["drawn"] = True
    except Exception:
        pass
    _freeze(True)        # 冻结：CPU 停在原地，RAM 保留，NAND 不再被写
    try:
        usb_export()
    except Exception as e:
        print("[usb] 导出卷失败：%s" % e)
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
    usb_state["msg"] = "已连到电脑：在页面里的 U 盘面板中增删文件"
    print("[usb] " + usb_state["msg"])
    return usb_state["msg"]


def usb_unplug():
    """拔线：若有未写回的卷先写回 → 放开冻结 → 检测脚拉低。固件实测会自己退回工具页。"""
    n = 0
    if usb_state["on"]:
        try:
            n = usb_sync()
        except Exception as e:
            print("[usb] 写回失败：%s" % e)
        # 让模型重新从磁盘装载卷：保证之后真正读盘的路径拿到宿主刚写回的内容。
        # 注意：固件把 C: 的目录/FAT 缓存在 RAM 里，这一条不能替它刷新已缓存的目录列表。
        try:
            with open(os.path.join(WORK, "nandreload.req"), "w") as f:
                f.write("1")
        except OSError:
            pass
        _freeze(False)
        usb_state["on"] = False
    usb_state["cable"] = False
    usb_state["hits"] = 0
    usb_state["cool_until"] = time.time() + 8.0
    push("usb 0")
    usb_state["msg"] = ("已拔线，写回 %d 个变更页" % n) if n or usb_state["on"] else "USB 线已拔下"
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
                continue
            usb_state["hits"] += 1
            if usb_state["hits"] >= 2 and time.time() > usb_state["cool_until"]:
                usb_state["hits"] = 0
                usb_state["armed"] = False      # 一次连接只认一次，避免状态粘住
                print("[usb] 线已插上且设备进入 U 盘页 → 导出卷（rate=%d conn=%d）" % (rate, conn))
                transfer_start()
        except Exception as e:
            print("[usbwatch] %s" % e)


INDEX = """<!DOCTYPE html><html lang="zh-CN"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1,maximum-scale=1,user-scalable=no">
<title>好记星 V100 · 模拟器</title>
<style>
 html,body{margin:0;height:100%;background:#10161c;color:#dfe9ee;touch-action:manipulation;-webkit-text-size-adjust:100%;
   font-family:-apple-system,"PingFang SC","Microsoft YaHei",sans-serif}
 body{display:flex;flex-direction:column;align-items:center;justify-content:center;gap:10px;padding:8px;box-sizing:border-box}
 /* 机身/屏幕边框尺寸固定 300x400（=240x320 的 3:4），横屏页只让画面在框内旋转，
    绝不再把边框也拉成横向 */
 #wrap{background:#0a0f13;border:1px solid #22323f;border-radius:10px;padding:8px;
   width:300px;height:400px;position:relative;overflow:hidden;flex:0 0 auto}
 img.land{position:absolute;left:50%;top:50%;width:400px;height:300px;
   margin-left:-200px;margin-top:-150px;transform:rotate(-90deg)}
 img{width:300px;height:400px;image-rendering:pixelated;display:block;cursor:crosshair;touch-action:none;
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
 button{background:#132029;border:1px solid #2b4353;color:#9fb7c3;border-radius:8px;padding:7px 11px;font-size:12px;cursor:pointer;-webkit-user-select:none;user-select:none;-webkit-touch-callout:none;touch-action:none}
 button:active{background:#1d3543;color:#fff}
 #log{font-size:12px;color:#6f8794;min-height:16px;text-align:center}
 #keys{position:relative;padding-top:10px;gap:6px}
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
</style></head><body>
<div id="wrap"><img id="scr" alt="" draggable="false" ondragstart="return false" oncontextmenu="return false"></div>
<div class="row">
  <button id="bpwr" style="flex:1.6;font-weight:700;color:#fff;background:#c0392b">电源</button>
</div>
<div class="row" id="keys">
  <button id="bup">上翻</button>
  <button id="bdn">下翻</button>
  <button id="bok">确认</button>
  <button id="besc">ESC</button>
  <button id="bfn">OK(0x2A)</button>
</div>
<div class="row">
  <button id="brb">强制重启</button>
  <label class="sw" title="相当于把 USB 数据线插到电脑上；线插着且设备进到“工具→U 盘”页，才会把盘交给电脑">
    <input type="checkbox" id="bcab"><span class="track"></span><span>USB 线</span>
  </label>
</div>
<div class="row">
  <button id="bL">←</button>
  <button id="bU">↑</button>
  <button id="bD">↓</button>
  <button id="bR">→</button>
  <button id="bPlay">播放</button>
  <button id="bStop">停止</button>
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
  <button id="busbok" style="width:100%;margin-top:10px;padding:10px;font-size:13px;color:#fff;background:#1f6f43;border-color:#2c8a58">拔线（安全删除）</button>
</div></div>
<div id="log">开机中…</div>
<script>
/* U 盘：面板只负责显示。
   插不插"线"由【USB 线】开关决定；线插着且设备进到 工具→U 盘 页，服务端就把卷冻结导出，
   这里跟着 /usb/status 显隐面板；把开关拨回"拔下"= 安全删除并写回，设备原地继续跑。 */
(function(){
  var mask=document.getElementById('usbmask'),
      okb=document.getElementById('busbok'), on=false, busy=false;
  var listEl=document.getElementById('usblist'), cwdEl=document.getElementById('usbcwd'),
      fileEl=document.getElementById('usbfile');
  var cwd='/';
  function enc(p){return p.split('/').map(encodeURIComponent).join('/');}
  function fmt(n){return n<1024?n+' B':(n<1048576?(n/1024).toFixed(1)+' KB':(n/1048576).toFixed(1)+' MB');}
  function setUI(){ mask.className = on ? 'on' : ''; }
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
  var cab=document.getElementById('bcab');
  cab.onchange=function(){
    if(busy) return; busy=true;
    fetch('/usb/cable?on='+(cab.checked?1:0),{method:'POST'}).then(function(r){return r.text()})
      .then(function(t){ busy=false; document.getElementById('log').textContent=t; poll(); })
      .catch(function(){ busy=false; });
  };
  function poll(){
    fetch('/usb/status').then(function(r){return r.json()}).then(function(j){
      if(document.activeElement!==cab){ cab.checked=!!j.cable; }
      if(j.on && !on){ on=true; setUI(); cwd='/'; load('/');
        document.getElementById('log').textContent=j.msg; }
      else if(!j.on && on){ on=false; setUI(); shot(); }
    }).catch(function(){});
  }
  setInterval(poll,1000); poll();
  okb.onclick=function(){
    if(busy) return; busy=true;
    req('/usb/cable?on=0',{method:'POST'},60000).then(function(r){return r.text()}).then(function(t){
      busy=false; on=false; setUI(); shot();
      document.getElementById('log').textContent=t;
    }).catch(function(){busy=false;});
  };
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
var im=document.getElementById('scr'), url=null, down=null, downT=0, lastMove=0, moving=false;
var MINPRESS=130;  /* 最短落笔时间(ms)：保证固件采样到并画出按下态；放开得早也补到 130ms 才抬笔 */
/* 换帧：先让一张隐藏图把数据解码成功，成功了才换到可见的 <img>。
   坏包/空包（0 字节）直接丢弃，屏幕上永远停在上一帧，绝不出现浏览器"破图问号"占位。 */
function setImg(b){if(!b||b.size<100)return;
  var u=URL.createObjectURL(b),probe=new Image();
  probe.onload=function(){var old=url;url=u;im.src=u;
    /* 横屏页（320x240）：面板玻璃本身仍是 240x320，所以按真机那样把画面在机身里逆时针转 90°，
       边框尺寸保持不变（原来是把宽度改成 320px，结果整个机身跟着变横了） */
    var nw=probe.naturalWidth||240, nh=probe.naturalHeight||320;
    if(nw>nh){ if(!im.classList.contains('land')) im.classList.add('land'); }
    else { if(im.classList.contains('land')) im.classList.remove('land'); }
    if(old)URL.revokeObjectURL(old);};
  probe.onerror=function(){URL.revokeObjectURL(u);};
  probe.src=u;}
function fetchPng(u){return fetch(u,{cache:'no-store'}).then(function(r){return r.ok?r.blob():null}).catch(function(){return null})}
/* 所有请求都带超时：连接卡住时不会把 busy2 永久锁死，界面不会假死 */
function req(url,opt,ms){
  var ctl=new AbortController();
  var to=setTimeout(function(){ctl.abort();}, ms||4000);
  var o=opt||{}; o.cache='no-store'; o.signal=ctl.signal;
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
function penDown(x,y){post('/pen?act=down&x='+x+'&y='+y);}
function penMove(x,y){post('/pen?act=move&x='+x+'&y='+y);}
function penUp(){post('/pen?act=up').then(function(b){if(b)setImg(b);});}
im.addEventListener('dragstart',function(e){e.preventDefault();return false;});
im.addEventListener('selectstart',function(e){e.preventDefault();return false;});
im.addEventListener('contextmenu',function(e){e.preventDefault();return false;});
im.addEventListener('dblclick',function(e){e.preventDefault();e.stopPropagation();return false;});
im.addEventListener('pointerdown',function(e){
  if(e.button!==undefined && e.button!==0) return;
  e.preventDefault();e.stopPropagation();
  try{im.setPointerCapture(e.pointerId);}catch(err){}
  var p=pos(e); down=p; downT=Date.now(); lastMove=0; moving=false;

  penDown(p[0],p[1]);});
im.addEventListener('pointermove',function(e){
  if(!down)return; e.preventDefault();
  var p=pos(e);
  if(!moving && Math.abs(p[0]-down[0])+Math.abs(p[1]-down[1])<=2) return;
  moving=true; var now=Date.now(); if(now-lastMove<60) return; lastMove=now;

  penMove(p[0],p[1]);});
function release(){
  if(!down)return;
  var el=Date.now()-downT, d=down; down=null;

  if(el<MINPRESS){ setTimeout(penUp, MINPRESS-el); } else { penUp(); }
}
im.addEventListener('pointerup',function(e){e.preventDefault();release();});
im.addEventListener('pointercancel',release);
window.addEventListener('blur',release);
/* 实体键 = 真按住：pointerdown 拉低引脚并一直保持，pointerup 才松开。
   真机方向键按住会连按，这个语义必须由"引脚保持低电平"实现，
   不能用一次性的 key 脉冲（以前按住只会选中按钮文字）。 */
/* 按键请求串行化：down 与 up 各是一次 HTTP 请求，每次都要等一帧渲染才返回。
   并发发出时两条请求可能乱序，出现"按下被后到的松开顶掉"→ 表现为点了没反应、
   或者键一直卡住。这里用一条队列保证 down 一定先于 up 落地。 */
var keyQ=Promise.resolve();
function keySend(pin,act){
  keyQ=keyQ.then(function(){
    return post('/key?pin='+pin+'&act='+act).then(function(b){if(b&&act==='up')setImg(b);});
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
/* 方向键与 play/stop 走键盘矩阵（mkey 序号见模型表：2=↑ 3=→ 4=↓ 5=← 0/1=两个未命名键）
   按住 = 矩阵键持续按下（mkeydown 一直保持），连按由固件自己的重复逻辑产生，
   前端不再自己编连发节奏；松手才 mkeyup。 */
/* 节奏：按下立刻走一格，之后每 REPEAT_MS 再走一格（用户要求约 0.3 秒一格）。
   固件自己的矩阵键重复太快，所以这里用等间隔的"重新按一下"，节奏由前端控制。 */
var REPEAT_MS=300;
function mkey(i){post('/mkey?i='+i).then(function(b){if(b)setImg(b);});}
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
bindDir('bPlay',0); bindDir('bStop',1);

/* ---- 键盘 / 游戏手柄 → 方向键 ----
   和屏幕上的 ←↑↓→ 走同一条 mkey 通道（键盘矩阵注入），不另外伪造硬件状态。
   真机方向键按住会连按，所以这里也做成"按下先发一次，按住 450ms 后每 140ms 连发"。
   键位：方向键 或 W/A/S/D；手柄：十字键 12/13/14/15 或左摇杆。 */
var DIRS={ArrowUp:2,ArrowDown:4,ArrowLeft:5,ArrowRight:3,
          w:2,s:4,a:5,d:3,W:2,S:4,A:5,D:3};
/* 按住不放 = 一直保持矩阵键按下，连按节奏交给固件；松手才释放。 */
function dirHoldStart(id,i){ dirPress(i,id); }
function dirHoldStop(id){ dirRelease(id); }
window.addEventListener('keydown',function(e){
  if(e.ctrlKey||e.altKey||e.metaKey) return;
  var t=e.target&&e.target.tagName;
  if(t==='INPUT'||t==='TEXTAREA') return;
  var i=DIRS[e.key]; if(i===undefined) return;
  e.preventDefault();
  if(e.repeat) return;                 /* 连发节奏自己控，不用系统的重复 */
  dirHoldStart('k'+i,i);
},false);
window.addEventListener('keyup',function(e){
  var i=DIRS[e.key]; if(i===undefined) return;
  dirHoldStop('k'+i);
},false);
window.addEventListener('blur',function(){ dirRelease(); });
/* 手柄轮询：十字键(12上 13下 14左 15右) + 左摇杆，阈值 0.5 */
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
  }
  requestAnimationFrame(gpLoop);
}
requestAnimationFrame(gpLoop);
document.getElementById('brb').onclick=function(){
  document.getElementById('log').textContent='强制重启中…重新开机约 30~50 秒';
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
var wasOff=false;
setInterval(function(){fetch('/status',{cache:'no-store'}).then(function(r){return r.json()})
  .then(function(j){
    document.body.dataset.off=j.off?'1':'0';
    if(j.off && !wasOff){
      document.getElementById('log').textContent = j.auto
        ? '设备已按设置自动关机（真机闲置自动关机）。长按电源键 1 秒开机。'
        : '设备已关机。长按电源键 1 秒开机。';
      document.getElementById('bpwr').textContent='电源';
    }
    if(!j.off && wasOff){ document.getElementById('bpwr').textContent='电源'; }
    wasOff=!!j.off;
  }).catch(function(){});},1500);

/* 事件驱动刷新：画面变了立刻再取下一帧，没变就退避。
   以前固定 220ms 轮询，静置只有 4.5fps；现在上限由"取帧耗时"决定。 */
var CHANGED=false, busy2=false;
function frame(){
  if(busy2) return; busy2=true;
  var t0=performance.now();
  req('/frame?t='+Date.now(),null,4000).then(function(r){
    CHANGED = r.headers.get('X-Changed')==='1';
    return r.ok?r.blob():null;
  }).then(function(b){
    busy2=false;
    if(b) setImg(b);
    var cost=performance.now()-t0;
    var wait;
    if(CHANGED) wait=Math.max(0, 16-cost);   /* 有变化：贴着 ~60fps 连拍 */
    else wait=(down?70:180);                 /* 无变化：退避，省带宽 */
    setTimeout(frame, wait);
  }).catch(function(){busy2=false;setTimeout(frame,300);});
}
frame();
</script></body></html>"""


class H(BaseHTTPRequestHandler):
    disable_nagle_algorithm = True     # 关 Nagle，避免小包被攒到 40ms 再发

    def log_message(self, *a):
        pass

    def _send(self, data, ctype="application/octet-stream", code=200, extra=None):
        self.send_response(code)
        self.send_header("Content-Type", ctype)
        self.send_header("Content-Length", str(len(data)))
        self.send_header("Cache-Control", "no-store")
        for k, v in (extra or {}).items():
            self.send_header(k, v)
        self.end_headers()
        try:
            self.wfile.write(data)
        except OSError:
            pass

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
                # U 盘模式 CPU 被冻结：不能再发 shot 去等 now.ok，否则请求会一直挂着
                return self._send(LAST.get("png") or black_screen(), "image/png", 200,
                                  {"X-Changed": "0"})
            if pwr["off"]:
                return self._send(black_screen(), "image/png")
            now = time.time()
            if not state.get("drawn") and now - state.get("boot_t0", 0) < BOOT_MAX:
                # 开机前段：真机按键后屏幕立即亮（显示厂标），到菜单出现前一直亮。
                # 这里先无条件给亮屏（不等取帧，取帧在 QEMU 刚起时会把请求拖住几秒），
                # 每 0.5 秒探一次，固件一画出东西就切真实帧。
                if now - state.get("boot_t0", 0) >= 1.5 and now - state.get("last_probe", 0) >= 0.5:
                    state["last_probe"] = now
                    p = shot()
                    if p and frame_drawn():
                        state["drawn"] = True
                        return self._send(p, "image/png", 200,
                                          {"X-Changed": "1" if LAST["changed"] else "0"})
                return self._send(white_screen(), "image/png", 200, {"X-Changed": "0"})
            png = shot()
            if not png:
                return self._send(b"", "image/png", 503)
            return self._send(png, "image/png", 200,
                              {"X-Changed": "1" if LAST["changed"] else "0"})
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
            return self._send(('{"bl":%d,"lit":%d,"bank1":%d,"bank0":%d}'
                               % (pins["bl"], lit, pins["bank1"], pins["bank0"])).encode(),
                              "application/json")
        if u.path == "/status":
            alive = state["proc"] is not None and state["proc"].poll() is None
            return self._send(b'{"alive":%s,"off":%s,"auto":%s}' % (
                b"true" if alive else b"false",
                b"true" if pwr["off"] else b"false",
                b"true" if pwr["auto"] else b"false"), "application/json")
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
            return self._img()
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
        if u.path == "/usb/enter":
            msg = usb_plug(True, "页面开关")
            return self._send(msg.encode("utf-8"), "text/plain; charset=utf-8")
        if u.path == "/usb/leave":
            msg = usb_unplug()
            return self._send(msg.encode("utf-8"), "text/plain; charset=utf-8")
        if u.path == "/reboot":
            print("强制重启 QEMU")
            reboot_qemu()
            time.sleep(1.0)
            return self._img()
        if u.path == "/mkey":
            push("mkey %d" % g("i"))
            return self._img()
        if u.path == "/mkeyhold":
            act = q.get("act", ["down"])[0]
            if act == "up":
                push("mkeyup")            # 松手：引脚抬起到固件真正扫到为止
            else:
                push("mkeydown %d" % g("i"))   # 按住：矩阵键一直保持按下，连按由固件自己产生
            return self._img()
        if u.path == "/key":
            pin = q.get("pin", ["0x2c"])[0]
            act = q.get("act", ["tap"])[0]
            if act == "down":
                push("keyp %s" % pin)      # 按住：引脚一直拉低
            elif act == "up":
                push("keyr")               # 松开
            else:
                push("key %s" % pin)
            return self._img()
        self._send(b"not found", "text/plain", 404)


def free_port(start=8090):
    for p in range(start, start + 40):
        s = socket.socket()
        try:
            s.bind(("127.0.0.1", p))
            s.close()
            return p
        except OSError:
            s.close()
    return 8099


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
    threading.Thread(target=gpio_tail, daemon=True).start()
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
