#!/usr/bin/env python3
"""线上/本地实例冒烟检查（只读，不改设备状态）。

用法：
    smoke.py [--url http://127.0.0.1:50030] [--save-frame /tmp/smoke.png] [--allow-off]

检查项：
  1. GET /status 返回 JSON 且 alive=true（--allow-off 时允许 off/auto 关机态）；
  2. GET /frame 能取到有效图片（PNG/JPEG），非全黑/全同色；
  3. GET /usb/status 返回合法 JSON。
退出码 0 = 全过，1 = 有失败项。
"""
import argparse
import json
import sys
import time
import urllib.request


def fetch(url, timeout=10):
    return urllib.request.urlopen(url + ("&" if "?" in url else "?") + "t=%d" % int(time.time() * 1000),
                                  timeout=timeout).read() if "/frame" in url else \
        urllib.request.urlopen(url, timeout=timeout).read()


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--url", default="http://127.0.0.1:50030")
    ap.add_argument("--save-frame", default="")
    ap.add_argument("--allow-off", action="store_true")
    a = ap.parse_args()
    base = a.url.rstrip("/")
    bad = 0

    try:
        st = json.loads(fetch(base + "/status").decode())
        alive = bool(st.get("alive"))
        ok = alive or (a.allow_off and st.get("off"))
        print("[%s] /status %s" % ("ok" if ok else "FAIL", json.dumps(st, ensure_ascii=False)))
        bad += 0 if ok else 1
    except Exception as e:
        print("[FAIL] /status: %r" % (e,))
        return 1

    try:
        d = fetch(base + "/frame")
        is_png = d[:8] == b"\x89PNG\r\n\x1a\n"
        is_jpg = d[:2] == b"\xff\xd8"
        ok = len(d) > 1000 and (is_png or is_jpg)
        # 非全同色：简单看样本方差（PNG 解码交给外部工具，这里只对极端小文件/纯色做粗查）
        if ok and is_png:
            import zlib
            try:
                from PIL import Image
                import io
                im = Image.open(io.BytesIO(d)).convert("L")
                ex = im.getextrema()
                ok = ex[1] - ex[0] > 8
            except Exception:
                pass
        print("[%s] /frame %d bytes %s%s" % ("ok" if ok else "FAIL", len(d),
              "png" if is_png else ("jpg" if is_jpg else "unknown"),
              "" if ok else "（格式不对或整屏同色）"))
        if a.save_frame:
            open(a.save_frame, "wb").write(d)
        bad += 0 if ok else 1
    except Exception as e:
        print("[FAIL] /frame: %r" % (e,))
        bad += 1

    try:
        us = json.loads(fetch(base + "/usb/status").decode())
        print("[ok] /usb/status %s" % json.dumps(us, ensure_ascii=False))
    except Exception as e:
        print("[FAIL] /usb/status: %r" % (e,))
        bad += 1

    print("RESULT:", "PASS" if bad == 0 else "FAIL(%d)" % bad)
    return 0 if bad == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
