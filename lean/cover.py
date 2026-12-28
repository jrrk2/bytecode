#!/usr/bin/env python3
"""cover.py dir... : which of the specified instructions the runs in these directories executed."""
import re, sys, os
spec = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'VmProof/Spec.lean')).read()
body = spec[spec.index('def decode'):spec.index('abbrev Code')]
ops = {int(n): o.strip() for n, o in re.findall(r'\| (\d+) => some (\([^|]*\)|\.\w+)', body)}
seen = {}
for d in sys.argv[1:]:
    code = [int(x, 16) for x in open(d + '/program.hex')]; prev = None
    for l in open(d + '/rtl.txt'):
        f = l.split(' ', 2)
        if f[0] == 'DECIDE_IMM' and prev != 'DECIDE_IMM':
            op = code[int(f[1]) - 1] & 255; seen[op] = seen.get(op, 0) + 1
        prev = f[0]
missing = [f'{n} {o}' for n, o in sorted(ops.items()) if n not in seen]
print(f'{len(ops) - len(missing)} of the {len(ops)} specified instructions were executed' + (': not ' + ', '.join(missing) if missing else ''))
sys.exit(1 if missing else 0)
