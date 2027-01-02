#!/usr/bin/env python3
"""preload.py <placement.json> <in.fasm> <image> <out.fasm> : a program image (tools/mkvmimage.py) in the staging RAM of a routed layout, where
the loader finds it after the SD card has had its turn ("PREL" and the length at 0x3FFF0).  The RAM is tdp_ram32's: a RAMB36E1 to a bit and 32K words."""
import json, struct, sys
P, F, I, O = sys.argv[1:]; pl = json.load(open(P)); d = open(I, 'rb').read()
if len(d) > 0x3FFF0: sys.exit('too long for the staging RAM')
n = len(d); d = d.ljust(0x3FFF0, b'\0') + b'PREL' + n.to_bytes(3, 'little') + bytes(9); w = struct.unpack('<65536I', d); rows = {}
for a, x in enumerate(w):
    for k in range(32):
        if x >> k & 1:
            t = pl[f'core_stage_ram_depth_{a >> 15}__bit__{k}__ram']['tile']; o = a & 32767; i = o >> 1
            rows.setdefault(f'{t}.RAMB18_Y{o & 1}.INIT_{i >> 8:02X}', set()).add(i & 255)
with open(F) as f, open(O, 'w') as g:
    for l in f:
        if l.split('[')[0] in rows:
            if '1' in l.split("'b")[1]: sys.exit('the staging RAM is not empty there')
            continue                          # a row of zeros: replaced below
        g.write(l)
    for r, s in sorted(rows.items()): g.write(f"{r}[255:0] = 256'b{''.join('1' if 255 - j in s else '0' for j in range(256))}\n")
print(f'{I}: {n} bytes, {len(rows)} rows of block RAM')
