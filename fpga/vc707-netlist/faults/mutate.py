#!/usr/bin/env python3
"""mutate.py <layout.fasm> <prjxray family db> <seed> <n,n,...> : single faults planted in a routed layout, one line of JSON each.
Only features that set configuration bits are touched, and only so that the bits change; what is changed is drawn at random within a class."""
import json, random, re, sys, os, glob
F, DB, seed, ns = sys.argv[1], sys.argv[2], int(sys.argv[3]), sys.argv[4]; R = random.Random(seed)
seg = {}
for f in glob.glob(DB + '/segbits_*.db'):
    if '.origin' in f: continue
    for l in open(f):
        p = l.split()
        if len(p) > 1 and not p[1].startswith('<'): seg[p[0]] = frozenset(p[1:])
fam = {}                      # tile type and destination -> the choices there
for k in seg: fam.setdefault(k.rsplit('.', 1)[0], []).append(k)
lines = open(F).read().split('\n'); cls = {}
def ty(l): t, _, r = l.partition('.'); return re.sub(r'_X\d+Y\d+$', '', t), r
for i, l in enumerate(lines):
    l = l.strip()
    if not l or l[0] == '#': continue
    t, r = ty(l.split(' = ')[0]); base = r.split('[')[0]
    if '.INIT[' in l and 'LUT' in l: cls.setdefault('LUT contents, one bit', []).append(i)
    elif re.search(r'RAMB18_Y\d\.INITP?_', l): cls.setdefault('block RAM contents, one bit', []).append(i)
    elif not ((t + '.' + base) in seg or any(k.startswith(t + '.' + base + '[') for k in fam.get((t + '.' + base).rsplit('.', 1)[0], []))): continue
    elif t.startswith('INT_'): cls.setdefault('route', []).append(i)
    elif t.startswith('CLB'): cls.setdefault('slice', []).append(i)
    elif t.startswith(('BRAM_', 'DSP_')) and ('RAMB' in base or 'DSP48' in base): cls.setdefault('hard', []).append(i)
    elif t.startswith(('HCLK', 'CLK_')): cls.setdefault('clock', []).append(i)
    elif t.startswith(('LIOB', 'RIOB')): cls.setdefault('io', []).append(i)
def flip(i):
    a, v = lines[i].split(" = "); h, b = v.split("'b"); k = R.randrange(len(b)); b = b[:k] + str(1 - int(b[k])) + b[k+1:]; return f"{a} = {h}'b{b}"
def swap(i):
    t, r = ty(lines[i].strip()); k = t + '.' + r; o = [x for x in fam.get(k.rsplit('.', 1)[0], []) if x != k and seg[x] != seg.get(k)]
    if not o: return None
    return lines[i].strip().split('.')[0] + '.' + R.choice(sorted(o)).split('.', 1)[1]
def out(c, i, new): print(json.dumps({'class': c, 'line': i, 'old': lines[i].strip(), 'new': new}))
n = [int(x) for x in ns.split(',')]
for c, m in (('LUT contents, one bit', n[0]), ('block RAM contents, one bit', n[1])):
    for i in R.sample(cls[c], min(m, len(cls[c]))): out(c, i, flip(i))
def draw(src, name, m, swaps):
    pool = cls[src][:]; R.shuffle(pool); k = 0
    for i in pool:
        if k == m: break
        if swaps:
            new = swap(i)
            if new is None: continue
        elif ' = ' in lines[i]: new = flip(i)
        else: new = ''
        out(name, i, new); k += 1
draw('route', 'route switched to another wire', n[2], True); draw('route', 'route cut', n[3], False)
draw('slice', 'slice setting changed for another', n[4], True); draw('slice', 'slice setting dropped', n[5], False)
draw('hard', 'block RAM or DSP setting', n[6], False); draw('clock', 'clock network', n[7], False); draw('io', 'pad electrical setting', n[8], False)
