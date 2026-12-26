#!/usr/bin/env python3
"""好记星 V100 模拟器 · 前端（真 QEMU 在跑，不是回放）

- 屏幕：真帧缓冲，稳定后抓帧（避免拖动时出现撕裂虚影）
- 鼠标：短按=点按，移动=拖动（手写、滚动条）
- 按键：上翻/下翻/ESC/功能键
用法：
    python3 run.py --port 50030
"""
import argparse
import os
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

FW = os.path.join(HERE, "firmware", "V100U6.1.dec.bin")
NAND = os.path.join(HERE, "nand", "v100_nand.bin")
QEMU = os.path.join(HERE, "bin", "qemu-system-arm")

state = {"proc": None}
lock = threading.Lock()
shot_lock = threading.Lock()


def png_from_raw(raw):
    w, h = 240, 320
    stride = w * 3
    rows = b"".join(b"\x00" + raw[y * stride:(y + 1) * stride] for y in range(h))

    def chunk(tag, data):
        c = struct.pack(">I", len(data)) + tag + data
        return c + struct.pack(">I", zlib.crc32(tag + data) & 0xFFFFFFFF)

    ihdr = struct.pack(">IIBBBBB", w, h, 8, 2, 0, 0, 0)
    return (b"\x89PNG\r\n\x1a\n" + chunk(b"IHDR", ihdr)
            + chunk(b"IDAT", zlib.compress(rows, 3)) + chunk(b"IEND", b""))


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
        time.sleep(0.01)
    return False


def shot(timeout=3.0):
    """稳定抓帧：模型端连续两拍画面一致才落盘，这里只负责取。"""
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
        return png_from_raw(raw)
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


def start_qemu():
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


INDEX = """<!DOCTYPE html><html lang="zh-CN"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1,maximum-scale=1,user-scalable=no">
<title>好记星 V100 · 模拟器</title>
<style>
 html,body{margin:0;height:100%;background:#10161c;color:#dfe9ee;touch-action:manipulation;-webkit-text-size-adjust:100%;
   font-family:-apple-system,"PingFang SC","Microsoft YaHei",sans-serif}
 body{display:flex;flex-direction:column;align-items:center;justify-content:center;gap:10px;padding:8px;box-sizing:border-box}
 #wrap{background:#0a0f13;border:1px solid #22323f;border-radius:10px;padding:8px}
 img{width:300px;height:400px;image-rendering:pixelated;display:block;cursor:crosshair;touch-action:none;
   user-select:none;-webkit-user-select:none;-moz-user-select:none;-webkit-user-drag:none;user-drag:none;
   -webkit-touch-callout:none;pointer-events:auto}
 .row{display:flex;gap:6px;flex-wrap:wrap;justify-content:center;max-width:340px}
 button{background:#132029;border:1px solid #2b4353;color:#9fb7c3;border-radius:8px;padding:7px 11px;font-size:12px;cursor:pointer;-webkit-user-select:none;user-select:none;-webkit-touch-callout:none;touch-action:none}
 button:active{background:#1d3543;color:#fff}
 #log{font-size:12px;color:#6f8794;min-height:16px;text-align:center}
</style></head><body>
<div id="wrap"><img id="scr" alt="" draggable="false" ondragstart="return false" oncontextmenu="return false"></div>
<div class="row">
  <button id="bpwr" style="flex:1.6;font-weight:700;color:#fff;background:#c0392b">电源（长按 2.5 秒）</button>
</div>
<div class="row">
  <button id="bup">上翻</button>
  <button id="bdn">下翻</button>
  <button id="bok">确认</button>
  <button id="besc">ESC</button>
  <button id="bfn">OK(0x2A)</button>
  <button id="bshot">刷新</button>
  <button id="brb">强制重启</button>
</div>
<div class="row">
  <button id="bL">←</button>
  <button id="bU">↑</button>
  <button id="bD">↓</button>
  <button id="bR">→</button>
  <button id="bPlay">播放</button>
  <button id="bStop">停止</button>
</div>

<div id="log">开机中：约 5 秒后自动完成触摸校准并进入桌面（无需手动点十字）。</div>
<script>
var im=document.getElementById('scr'), url=null, down=null, downT=0, lastMove=0, moving=false;
var MINPRESS=130;  /* 最短落笔时间(ms)：保证固件采样到并画出按下态；放开得早也补到 130ms 才抬笔 */
function setImg(b){var old=url;url=URL.createObjectURL(b);
  im.onload=function(){if(old)URL.revokeObjectURL(old);im.onload=null};im.src=url;}
function fetchPng(u){return fetch(u,{cache:'no-store'}).then(function(r){return r.ok?r.blob():null}).catch(function(){return null})}
function post(u){return fetch(u,{method:'POST',cache:'no-store'}).then(function(r){return r.ok?r.blob():null}).catch(function(){return null})}
var busy=false;
/* 按下期间必须继续刷画面：真机是"落笔就变色、抬笔才执行"。
   原来这里是 if(down)return，按住时完全不刷新，看起来就像"按下没反应"。 */
function shot(){if(busy)return;busy=true;
  fetchPng('/frame?t='+Date.now()).then(function(b){busy=false;if(b)setImg(b);})
  .catch(function(){busy=false;});}
function pos(e){var r=im.getBoundingClientRect();
  var x=Math.round((e.clientX-r.left)/r.width*240), y=Math.round((e.clientY-r.top)/r.height*320);
  return [Math.max(0,Math.min(239,x)), Math.max(0,Math.min(319,y))];}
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
  document.getElementById('log').textContent='笔落在 ('+p[0]+','+p[1]+')';
  penDown(p[0],p[1]);});
im.addEventListener('pointermove',function(e){
  if(!down)return; e.preventDefault();
  var p=pos(e);
  if(!moving && Math.abs(p[0]-down[0])+Math.abs(p[1]-down[1])<=2) return;
  moving=true; var now=Date.now(); if(now-lastMove<60) return; lastMove=now;
  document.getElementById('log').textContent='笔在 ('+p[0]+','+p[1]+')';
  penMove(p[0],p[1]);});
function release(){
  if(!down)return;
  var el=Date.now()-downT, d=down; down=null;
  document.getElementById('log').textContent='抬笔 ('+d[0]+','+d[1]+')';
  if(el<MINPRESS){ setTimeout(penUp, MINPRESS-el); } else { penUp(); }
}
im.addEventListener('pointerup',function(e){e.preventDefault();release();});
im.addEventListener('pointercancel',release);
window.addEventListener('blur',release);
/* 实体键 = 真按住：pointerdown 拉低引脚并一直保持，pointerup 才松开。
   真机方向键按住会连按，这个语义必须由"引脚保持低电平"实现，
   不能用一次性的 key 脉冲（以前按住只会选中按钮文字）。 */
function keyHold(p){post('/key?pin='+p+'&act=down');}
function keyRelease(p){post('/key?pin='+p+'&act=up').then(function(b){if(b)setImg(b);});}
function bindKey(id,pin){
  var b=document.getElementById(id);
  var held=false;
  function down(e){if(e)e.preventDefault();if(held)return;held=true;
    try{b.setPointerCapture(e&&e.pointerId);}catch(err){}
    keyHold(pin);}
  function up(e){if(e)e.preventDefault();if(!held)return;held=false;keyRelease(pin);}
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
/* 方向键与 play/stop 走键盘矩阵（mkey 序号见模型表：2=↑ 3=→ 4=↓ 5=← 0/1=两个未命名键） */
function mkey(i){post('/mkey?i='+i).then(function(b){if(b)setImg(b);});}
document.getElementById('bL').onclick=function(){mkey(5)};
document.getElementById('bU').onclick=function(){mkey(2)};
document.getElementById('bD').onclick=function(){mkey(4)};
document.getElementById('bR').onclick=function(){mkey(3)};
document.getElementById('bPlay').onclick=function(){mkey(0)};
document.getElementById('bStop').onclick=function(){mkey(1)};
document.getElementById('bshot').onclick=shot;
document.getElementById('brb').onclick=function(){
  document.getElementById('log').textContent='强制重启中…重新开机约 30~50 秒';
  post('/reboot').then(function(b){if(b)setImg(b);});};

/* 电源键：真机长按开关机。按住 2.5 秒后端按硬件断电；关机态按一下就是冷启动。
   松手在 2.5 秒内则取消，提示"需要长按"。 */
var pb=document.getElementById('bpwr'), pdownT=0, pTimer=null, pTicker=null;
function pwrDown(e){if(e)e.preventDefault();
  if(pdownT)return; pdownT=Date.now();
  var off=document.body.dataset.off==='1';
  if(off){
    document.getElementById('log').textContent='开机中：约 5 秒自动校准进桌面…';
    post('/power?act=down').then(function(b){if(b)setImg(b);});
    return;
  }
  document.getElementById('log').textContent='电源键已按住…保持 2.5 秒关机';
  post('/power?act=down');
  pTicker=setInterval(function(){
    var s=(Date.now()-pdownT)/1000;
    document.getElementById('log').textContent=(s>=2.5?'正在关机…':'电源键已按住 '+s.toFixed(1)+' / 2.5 秒');
  },100);
}
function pwrUp(e){if(e)e.preventDefault(); if(!pdownT)return;
  var held=(Date.now()-pdownT)/1000; pdownT=0;
  if(pTicker){clearInterval(pTicker);pTicker=null;}
  post('/power?act=up');
  if(held<2.5 && document.body.dataset.off!=='1')
    document.getElementById('log').textContent='短按无效：真机需长按 2.5 秒开关机';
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
        ? '设备已按设置自动关机（真机闲置自动关机）。长按电源键 2.5 秒开机。'
        : '设备已关机。长按电源键 2.5 秒开机。';
      document.getElementById('bpwr').textContent='电源（长按开机）';
    }
    if(!j.off && wasOff){ document.getElementById('bpwr').textContent='电源（长按 2.5 秒）'; }
    wasOff=!!j.off;
  }).catch(function(){});},1500);

(function loop(){shot();setTimeout(loop,down?130:220);})();
shot();
</script></body></html>"""


class H(BaseHTTPRequestHandler):
    def log_message(self, *a):
        pass

    def _send(self, data, ctype="application/octet-stream", code=200):
        self.send_response(code)
        self.send_header("Content-Type", ctype)
        self.send_header("Content-Length", str(len(data)))
        self.send_header("Cache-Control", "no-store")
        self.end_headers()
        try:
            self.wfile.write(data)
        except OSError:
            pass

    def do_GET(self):
        u = urlparse(self.path)
        if u.path in ("/", "/index.html"):
            return self._send(INDEX.encode("utf-8"), "text/html; charset=utf-8")
        if u.path == "/frame":
            if pwr["off"]:
                return self._send(black_screen(), "image/png")
            png = shot()
            if not png:
                return self._send(b"", "image/png", 503)
            return self._send(png, "image/png")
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
            time.sleep(0.12)
            return self._send(shot() or b"", "image/png")
        if u.path == "/drag":
            n = max(2, min(20, g("n", 8)))
            push("drag %d %d %d %d %d" % (g("x1"), g("y1"), g("x2"), g("y2"), n))
            time.sleep(0.12)
            return self._send(shot() or b"", "image/png")
        if u.path == "/pen":
            act = q.get("act", ["down"])[0]
            if act == "down":
                push("pen down %d %d" % (g("x"), g("y")))
                return self._send(b"", "text/plain", 204)
            if act == "move":
                push("pen move %d %d" % (g("x"), g("y")))
                return self._send(b"", "text/plain", 204)
            push("pen up")
            time.sleep(0.1)
            return self._send(shot() or b"", "image/png")
        if u.path == "/power":
            act = q.get("act", ["down"])[0]
            if act == "down":
                dead = pwr["off"] or state["proc"] is None or state["proc"].poll() is not None
                if dead:
                    # 关机态：真机同样是"长按 1 秒"才开机（PMU 计时），短按不开
                    t = pwr.get("timer")
                    if t:
                        t.cancel()
                    t = threading.Timer(PWR_LONG, power_on)
                    t.daemon = True
                    t.start()
                    pwr["timer"] = t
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
        if u.path == "/reboot":
            print("强制重启 QEMU")
            reboot_qemu()
            time.sleep(1.0)
            return self._send(shot() or b"", "image/png")
        if u.path == "/mkey":
            push("mkey %d" % g("i"))
            time.sleep(0.2)
            return self._send(shot() or b"", "image/png")
        if u.path == "/key":
            pin = q.get("pin", ["0x2c"])[0]
            act = q.get("act", ["tap"])[0]
            if act == "down":
                push("keyp %s" % pin)      # 按住：引脚一直拉低
            elif act == "up":
                push("keyr")               # 松开
            else:
                push("key %s" % pin)
            time.sleep(0.2)
            return self._send(shot() or b"", "image/png")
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
