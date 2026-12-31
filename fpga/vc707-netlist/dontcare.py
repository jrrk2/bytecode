#!/usr/bin/env python3
"""dontcare.py mapped.json lvs.log : are all the differences lvs_equiv found settings that cannot matter?
Two can't, in a DSP48E1 with no register in use, its clock tied off and only P read: the clock's polarity, and the pattern detector's MASK.
(nextpnr leaves both at the bitstream's default, where the primitive's documented default is the other value.)  Anything else is a failure."""
import json, re, sys
m = json.load(open(sys.argv[1]))['modules']['vc707_vm_top']; log = open(sys.argv[2]).read()
t = re.search(r'(\d+) proved, (\d+) differ, (\d+) unknown', log); bad = [l for l in log.splitlines() if 'DIFFER' in l]
if not t or int(t[3]) or int(t[2]) != len(bad): sys.exit('verify: FAILED, see ' + sys.argv[2])
other = [l for l in bad if not re.fullmatch(r'\s*DIFFER\s+DSP_\w+_DSP_[01] (IS_CLK_INVERTED: gold 0, gate 1|MASK: gold 3f{11}, gate f{12})', l)]
if other: sys.exit('verify: FAILED\n' + '\n'.join(other))
used = {x for p in m['ports'].values() for x in p['bits']}
for c in m['cells'].values(): used.update(x for p, q in c['connections'].items() if c['port_directions'][p] != 'output' for x in q)
for n, c in m['cells'].items():
    if c['type'] != 'DSP48E1': continue
    k = c['connections']; live = [p for p, q in k.items() if c['port_directions'][p] == 'output' and p != 'P' and used & set(q)]
    regs = [p for p in ('ACASCREG', 'ADREG', 'ALUMODEREG', 'AREG', 'BCASCREG', 'BREG', 'CARRYINREG', 'CARRYINSELREG', 'CREG', 'DREG', 'INMODEREG', 'MREG', 'OPMODEREG', 'PREG') if int(c['parameters'].get(p, '1'), 2)]
    if live or regs or k['CLK'] != ['0']: sys.exit(f'verify: FAILED, {n} uses {live + regs or "its clock"}')
print(f'verify: {t[1]} proved; the other {len(bad)} are clock polarity and pattern mask of DSPs that use neither')
