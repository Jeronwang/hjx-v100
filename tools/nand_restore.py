#!/usr/bin/env python3
"""把一次写回留下的 NR01 回滚备份贴回 NAND 镜像。

用法：
    nand_restore.py <nand.img> <rollback.nr01> [--dry-run]

NR01 与模型用来热更新运行中镜像的 NP01 补丁同格式（大端头标 + 小端记录）：
    magic  : b"NR01"（回滚备份） / b"NP01"（正向补丁）
    nrec   : uint32  记录数
    每条   : off uint64（NAND 镜像内绝对偏移）, len uint32, data[len]
备份内容是"改动前的旧页"，所以把它贴回 NAND 就等于撤销那次写回。
写回只改这几页，恢复不影响其它文件；运行中的服务需重启（或在模型未运行时执行）。
"""
import os
import struct
import sys


def load_patch(path):
    with open(path, "rb") as f:
        data = f.read()
    if len(data) < 8:
        raise SystemExit("文件太短：%s" % path)
    magic = data[:4]
    if magic not in (b"NR01", b"NP01"):
        raise SystemExit("不认识的补丁头 %r（应为 NR01 或 NP01）" % magic)
    nrec = struct.unpack_from("<I", data, 4)[0]
    recs = []
    o = 8
    for i in range(nrec):
        if o + 12 > len(data):
            raise SystemExit("补丁在第 %d 条记录处截断" % i)
        off, ln = struct.unpack_from("<QI", data, o)
        o += 12
        if o + ln > len(data):
            raise SystemExit("补丁第 %d 条数据截断" % i)
        recs.append((off, data[o:o + ln]))
        o += ln
    return magic, recs


def main(argv):
    args = [a for a in argv[1:] if not a.startswith("--")]
    dry = "--dry-run" in argv
    if len(args) != 2:
        print(__doc__)
        return 2
    img_path, patch_path = args
    magic, recs = load_patch(patch_path)
    size = os.path.getsize(img_path)
    bad = [(off, len(b)) for off, b in recs if off + len(b) > size]
    if bad:
        raise SystemExit("补丁越界，镜像 %d 字节，越界记录 %d 条（起始偏移 %#x）" %
                         (size, len(bad), bad[0][0]))
    kind = "回滚备份" if magic == b"NR01" else "正向补丁"
    print("%s：%s，%d 条记录，覆盖 %d 字节" %
          (kind, os.path.basename(patch_path), len(recs), sum(len(b) for _, b in recs)))
    if dry:
        print("dry-run：未写入 %s" % img_path)
        return 0
    with open(img_path, "r+b") as f:
        for off, b in recs:
            f.seek(off)
            f.write(b)
        f.flush()
        os.fsync(f.fileno())
    print("已写入 %s（请重启模拟器服务让模型重新装载）" % img_path)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
