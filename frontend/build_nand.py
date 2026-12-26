#!/usr/bin/env python3
"""重建可开机 NAND：.flh 系统程序载荷 + 明文资料 + 补丁页"""
import os,sys,struct
PAGE_DATA=2048; PAGE_OOB=64; PAGE=PAGE_DATA+PAGE_OOB
IMG=(512*1024*1024//PAGE_DATA)*PAGE
def write_at(f,off,data):
    page=off//PAGE_DATA; inner=off%PAGE_DATA; pos=0
    while pos<len(data):
        n=min(PAGE_DATA-inner,len(data)-pos); f.seek(page*PAGE+inner)
        f.write(data[pos:pos+n]); pos+=n; page+=1; inner=0
def main(d):
    out=os.path.join(d,'nand','v100_nand.bin')
    if os.path.exists(out) and os.path.getsize(out)==IMG: print('exists',out); return
    os.makedirs(os.path.dirname(out),exist_ok=True)
    raw=open(os.path.join(d,'firmware','V100U6.1.flh'),'rb').read()
    sysp=raw[28:]
    res=open(os.path.join(d,'firmware','V100RU6.1.dec.bin'),'rb').read()
    with open(out,'wb') as f:
        f.truncate(IMG)
        write_at(f,0x80000,sysp); write_at(f,0x380000,res)
        write_at(f,0xc1dffc0,open(os.path.join(d,'nand','tail800.patch'),'rb').read())
        p=open(os.path.join(d,'nand','extra.patch'),'rb').read()
        assert p[:9]==b'HJXPATCH1'; n=struct.unpack('<I',p[9:13])[0]; pos=13
        for _ in range(n):
            off=struct.unpack('<Q',p[pos:pos+8])[0]; f.seek(off); f.write(p[pos+8:pos+8+PAGE]); pos+=8+PAGE
    print('built',out,os.path.getsize(out))
main(sys.argv[1] if len(sys.argv)>1 else '.')
