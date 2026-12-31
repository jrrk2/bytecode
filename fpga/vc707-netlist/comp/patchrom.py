#!/usr/bin/env python3
"""patchrom.py mapped.json placement.json in.fasm old.hex new.hex out.fasm out.json : other words in comp.ml's code ROM, in a routed layout.
The ROM is prog_code_bram's: a RAMB36E1 to a bit and 32K words, x1.  Its INIT bits lie in the two RAMB18 halves by turns.  The old contents are checked
in the FASM before anything is changed, and out.json is the mapped netlist with the same change, for lvs_equiv."""
import json, re, sys
J, P, F, old, new, OF, OJ = sys.argv[1:]
rd = lambda f: [int(l.split('//')[0], 16) for l in open(f) if l.split('//')[0].strip()]
a, b = rd(old), rd(new)
if len(a) != len(b): sys.exit('the program has another length: the data ROM would have to change too')
d = json.load(open(J)); m = d['modules']['vc707_ethmin_vm']; pl = json.load(open(P)); ch = {}
for w, (x, y) in enumerate(zip(a, b)):
    for k in range(32):
        if (x ^ y) >> k & 1: ch[(w, k)] = y >> k & 1
want = {}
for (w, k), v in ch.items():
    n = f'core_prog_code_block_{w >> 15}_b{k}'; o = w & 32767; p = m['cells'][n]['parameters']; q = f'INIT_{o >> 8:02X}'; s = list(p.get(q, '0' * 256).rjust(256, '0'))
    assert s[255 - (o & 255)] == str(1 - v); s[255 - (o & 255)] = str(v); p[q] = ''.join(s)
    half = (o & 1); i = o >> 1; want[(pl[n]['tile'], half, i >> 8, i & 255)] = v; print(f'word {w} bit {k}: {n} at {pl[n]["tile"]} RAMB18_Y{half} INIT_{i >> 8:02X}[{i & 255}] -> {v}')
rows = {}
for t, h, r, i in want: rows.setdefault(f'{t}.RAMB18_Y{h}.INIT_{r:02X}', []).append((i, want[(t, h, r, i)]))
out = []
for l in open(F):
    k = l.split('[')[0]
    if k in rows:
        g = re.fullmatch(r"(\S+?)\[255:0\] = 256'b([01]{256})\n", l); s = list(g[2])
        for i, v in rows.pop(k): assert s[255 - i] == str(1 - v), 'the FASM has not the old contents there'; s[255 - i] = str(v)
        l = f"{g[1]}[255:0] = 256'b{''.join(s)}\n"
    out.append(l)
for k, l in rows.items():     # a row of zeros is not in the FASM
    s = ['0'] * 256
    for i, v in l: assert v == 1, 'the FASM has not the old contents there'; s[255 - i] = '1'
    out.append(f"{k}[255:0] = 256'b{''.join(s)}\n")
open(OF, 'w').writelines(out); json.dump(d, open(OJ, 'w'))
