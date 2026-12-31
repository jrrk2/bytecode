#!/usr/bin/env python3
"""lutram.py mapped.json top placement.json layout.fasm : the initial contents of the distributed RAMs, in the layout as in the mapped netlist.
lvs_equiv compares a distributed RAM's address, data and enable and not what is in it, so this does.  Each cell is found by where nextpnr put it."""
import json, re, sys
m = json.load(open(sys.argv[1]))['modules'][sys.argv[2]]; pl = json.load(open(sys.argv[3])); init = {}
for l in open(sys.argv[4]):
    g = re.match(r"(\S+)\.(SLICE[LM]_X[01])\.([ABCD])LUT\.INIT\[63:0\] = 64'b([01]{64})", l)
    if g: init[g[1], g[2], g[3]] = g[4]
def at(k): v = pl[k]; return init.get((v['tile'], 'SLICEM_X0', v['bel'][0]), '0' * 64)      # the RAM-capable slice of a CLBLM tile is its X0
bad = n = b = 0
for c, x in m['cells'].items():
    t = x['type']; q = x['parameters'].get('INIT', '0').replace('x', '0')
    if t == 'RAM256X1S': want = q.rjust(256, '0'); got = ''.join(at(f'{c}/ADDR{i}') for i in (3, 2, 1, 0))
    elif t == 'RAM64X1D': want = q.rjust(64, '0') * 2; got = at(c + ('/SP' if c + '/SP' in pl else '/ADDR')) + at(c + '/DP')      # the single port shares the column that takes the address
    elif t.startswith('RAM') and not t.startswith('RAMB'): sys.exit('lutram: no rule for ' + t)
    else: continue
    n += 1; b += len(want); d = want != got; bad += d
    if d: print('  DIFFER', c)
print(f'lutram: {n} distributed RAMs, {b} bits of contents compared, {bad} RAMs differ'); sys.exit(bad > 0)
