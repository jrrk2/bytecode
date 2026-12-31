#!/usr/bin/env python3
"""settings.py mapped.json top placement.json layout.fasm : the settings of the cells that lvs_equiv does not compare, in the layout as in the mapped netlist.
Planted faults showed which: a flip-flop's value at power-up, whether it is a latch, whether its reset waits for the clock,
and that a second flip-flop's input is selected; the two halves of a
36 Kb block RAM, which must be set alike, and its output registers' values; the mode of a distributed RAM; the settings of the global clock buffers.  Contents of distributed RAM: lutram.py."""
import collections, json, re, sys
m = json.load(open(sys.argv[1]))['modules'][sys.argv[2]]; pl = json.load(open(sys.argv[3])); S = collections.defaultdict(dict); err = []; n = collections.Counter()
for l in open(sys.argv[4]):
    g = re.match(r"([^.\s]+)\.(SLICE[LM]_X[01]|RAMB18_Y[01]|BUFGCTRL\.BUFGCTRL_X\d+Y\d+)\.(\S+)(?: = \d+'b([01]+))?", l)
    if g and '.INIT' not in l and not g[3].startswith('INIT'): S[g[1], re.sub('SLICE[LM]_', '', g[2])][g[3]] = g[4] or '1'
one = lambda v: v in ('0', '1')
pl_of = {}
for q, v in pl.items(): pl_of.setdefault(q.split('/')[0], []).append((q, v))
for c, x in m['cells'].items():
    t, p, k = x['type'], x['parameters'], x['connections']
    if t.startswith('FD'):
        v = pl[c]; s = S[v['tile'], 'X' + str(int(re.search(r'X(\d+)', v['site'])[1]) % 2)]; b = v['bel']; n['flip-flops'] += 1
        want = int(p.get('INIT', '1' if t in ('FDSE', 'FDPE') else '0')[-1]); got = 0 if b + '.ZINI' in s else 1
        if want != got: err.append(f'{c}: starts at {got}, should at {want}')
        if b[1] == '5' and not {b + 'MUX.IN_A', b + 'MUX.IN_B'} & set(s): err.append(f'{c}: nothing is selected for its input')
        if 'LATCH' in s: err.append(f'{c}: is a latch')
        r = k.get({'FDRE': 'R', 'FDRE_1': 'R', 'FDSE': 'S', 'FDCE': 'CLR', 'FDPE': 'PRE'}[t], ['0'])[0]
        if not one(r) and ('FFSYNC' in s) != (t in ('FDRE', 'FDRE_1', 'FDSE')): err.append(f'{c}: its reset is ' + ('synchronous' if 'FFSYNC' in s else 'asynchronous'))
    elif t.startswith('RAM') and not t.startswith('RAMB'):
        n['distributed RAMs'] += 1
        for q, v in pl_of.get(c, []):
            if v['bel'].endswith('6LUT') and '$' not in q:
                s = S[v['tile'], 'X0']; b = v['bel'][0]
                if b + 'LUT.RAM' not in s: err.append(f'{q}: is not a RAM')
                if b + 'LUT.SRL' in s or b + 'LUT.SMALL' in s: err.append(f'{q}: has the shape of another RAM')
                if b != 'D' and not [z for z in s if z.startswith(b + 'LUT.DI1MUX.')]: err.append(f'{q}: nothing is selected for its data')
    elif t == 'RAMB36E1':
        a, b = (S[pl[c]['tile'], f'RAMB18_Y{i}'] for i in (0, 1)); n['36 Kb block RAMs'] += 1
        if a != b: err.append(f'{c}: halves differ in ' + ', '.join(sorted(q for q in set(a) | set(b) if a.get(q) != b.get(q))))
        for q in ('ZINIT_A[17:0]', 'ZINIT_B[17:0]', 'ZSRVAL_A[17:0]', 'ZSRVAL_B[17:0]'):
            if '0' in a.get(q, '0') or '0' in b.get(q, '0'): err.append(f'{c}: {q} is not all ones')
        if 'IN_USE' not in a: err.append(f'{c}: not in use')
    elif t == 'BUFG':
        v = pl[c]; s = [q for (tt, y), q in S.items() if y.startswith('BUFGCTRL') and tt == v['tile'] and q.get('IN_USE')]; n['clock buffers'] += 1
B = [set(q) for (tt, y), q in S.items() if y.startswith('BUFGCTRL')]; full = {'IN_USE', 'IS_IGNORE1_INVERTED', 'ZINV_CE0', 'ZINV_S0'}
if len(B) != n['clock buffers']: err.append(f"{len(B)} clock buffers set, {n['clock buffers']} wanted")
for q in B:
    if not full <= q: err.append('a clock buffer lacks ' + ', '.join(sorted(full - q)))
for e in err[:20]: print('  DIFFER', e)
print('settings: ' + ', '.join(f'{v} {q}' for q, v in n.items()) + f' checked, {len(err)} differ'); sys.exit(bool(err))
