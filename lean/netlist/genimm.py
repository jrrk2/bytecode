"""SetImm.lean: what `set_first` and `set_last` (Rtl.lean: where an operand goes) do to each register."""
import os, re
src = open(os.environ['LEAN_REPO'] + '/VmProof/Rtl.lean').read()
b = src[src.index('structure Rtl'):]; b = b[:b.index('\n\n')]; fs = []
for l in b.split('\n')[1:]:
    m = re.match(r'  ([\w ]+?) : ', l)
    if m: fs += m.group(1).split()
arms = {('set_first', 'nvars'): ['.closure'], ('set_first', 'alloc_wosize'): ['.makeblock'], ('set_last', 'nvars'): ['.closurerec'],
        ('set_last', 'offset'): ['.closure', '.brcmp _', '.branch', '.branchif', '.branchifnot'], ('set_last', 'alloc_tag'): ['.makeblock'],
        ('set_last', 'imm2'): ['.appterm', '.getglobalfield', '.pushgetglobalfield']}
o = 'import Codes\nnamespace Net\nopen Vm\n'; names = []
for fn in ('set_first', 'set_last'):
    for f in fs:
        o += f"theorem {fn}_{f} (op : Op) (w : BitVec 32) (r : Rtl) : ({fn} op w r).{f} = "
        if f == 'imm': o += "match op with " + " | ".join([''] + [x for k, v in arms.items() if k[0] == fn for x in v]) + " => r.imm | _ => w"
        elif (fn, f) in arms: o += "match op with " + " | ".join([''] + arms[(fn, f)]) + f" => w | _ => r.{f}"
        else: o += f"r.{f}"
        o += " := by cases op <;> rfl\n"; names.append(f"{fn}_{f}")
open('SetImm.lean', 'w').write(o + "end Net\n"); open('setimm.txt', 'w').write(", ".join(names))
