#!/usr/bin/env python3
"""readrom.py <placement.json> <in.fasm> <program.hex> <data.hex> [image]: is the loader in this layout the one it should be?  Reads the block RAM's contents out of the FASM."""
import json, struct, sys
pl = json.load(open(sys.argv[1])); rows = {}
for l in open(sys.argv[2]):
    if '.INIT_' in l and "'b" in l: a, b = l.split('[')[0], l.split("'b")[1].strip(); rows[a] = b
rd = lambda f: [int(l.split('//')[0], 16) for l in open(f) if l.split('//')[0].strip()]
def bit(n, o):
    i = o >> 1; r = rows.get(f"{pl[n]['tile']}.RAMB18_Y{o & 1}.INIT_{i >> 8:02X}"); return 0 if r is None else int(r[255 - (i & 255)])
def cmp(what, want, name):
    bad = sum(bit(name(a, k), a & 32767) != (w >> k & 1) for a, w in enumerate(want) for k in range(32)); print(f'{what}: {len(want)} words, {bad} bits differ'); return bad
bad = cmp('loader code', rd(sys.argv[3]), lambda a, k: f'core_code_rom_i_b{k}') + cmp('loader data', rd(sys.argv[4]), lambda a, k: f'core_data_rom_i_b{k}')
if len(sys.argv) > 5:
    d = open(sys.argv[5], 'rb').read(); d = d.ljust(0x3FFF0, b'\0') + b'PREL' + len(d).to_bytes(3, 'little') + bytes(9)
    bad += cmp('image', struct.unpack('<65536I', d), lambda a, k: f'core_boot_rom_depth_{a >> 15}__bit__{k}__ram')
sys.exit(bad != 0)
