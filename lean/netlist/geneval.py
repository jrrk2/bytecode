#!/usr/bin/env python3
"""geneval.py Net.lean NetEval.lean : the same terms as Net.lean, evaluated once each, in order, so that the netlist can be run.
Only the names change: (net s) becomes an entry of an array, s.reg an entry of another, a memory an array."""
import re, sys
t = open(sys.argv[1]).read()
st = t[t.index("structure S where"):]; st = st[:st.index("\n\n")]
regs, mems = {}, {}
for n, w, d in re.findall(r"^  (\w+) : BitVec (\d+)(?: → BitVec (\d+))?$", st, re.M):
    if d: mems[n] = (int(w), int(d))
    else: regs[n] = (len(regs), int(w))
nets, nexts = {}, []
def sub(b):
    b = re.sub(r"s\.(%s) (?=\()" % "|".join(mems), lambda m: "rd %d m_%s " % (mems[m[1]][1], m[1]), b)
    def one(m):
        if m[1]: i, w = nets[m[1]]; return "(g v %d %d)" % (i, w)
        i, w = regs[m[2]]; return "(g r %d %d)" % (i, w)
    b = re.sub(r"\((\w+) s\)|\bs\.(\w+)", one, b)
    if " <<< (g" in b:                                       # by a shift amount that is a net: `shl` does not build the bits that fall off
        m = re.fullmatch(r"(\(.*\)) <<< (\(g .*\))", b) or sys.exit("shift " + b); b = "shl %s %s" % (m[1], m[2])
    return b
C = []; M = []
for n, w, d, b in re.findall(r"^@\[net\] def (\w+) \(s : S\) : BitVec (\d+)(?: → BitVec (\d+))? := (.*)$", t, re.M):
    if n.startswith("next_"):
        q = n[5:]
        if q in mems:
            m = re.fullmatch(r"if (.*) = 1#1 then \(fun a => if a = (.*) then (.*) else s\.%s a\) else s\.%s" % (q, q), b)
            M.append((q, sub(m[1]), sub(m[2]), sub(m[3])))
        else: nexts.append((q, sub(b)))
    else: C.append(sub(b)); nets[n] = (len(nets), int(w))
K = 100
P = " ".join("(m_%s : Array Nat)" % m for m in mems); A = " ".join("m_%s" % m for m in mems)
with open(sys.argv[2], "w") as f:
    p = lambda s: f.write(s + "\n")
    p("/- Made by geneval.py from Net.lean.  Do not edit. -/\nset_option linter.all false\nset_option maxRecDepth 100000\nnamespace NetEval\n@[inline] def g (v : Array Nat) (i w : Nat) : BitVec w := BitVec.ofNat w (v.getD i 0)\n@[inline] def rd {n : Nat} (w : Nat) (m : Array Nat) (a : BitVec n) : BitVec w := BitVec.ofNat w (m.getD a.toNat 0)\n@[inline] def shl {w n : Nat} (x : BitVec w) (y : BitVec n) : BitVec w := if w ≤ y.toNat then 0 else x <<< y.toNat\ntheorem shl_eq {w n : Nat} (x : BitVec w) (y : BitVec n) : shl x y = x <<< y := by\n  unfold shl; split\n  · rw [BitVec.shiftLeft_eq', BitVec.shiftLeft_eq_zero (by assumption)]; rfl\n  · rw [BitVec.shiftLeft_eq']")
    p("def regs : List (String × Nat) := [" + ", ".join('("%s", %d)' % (n, w) for n, (i, w) in regs.items()) + "]")
    for k in range(0, len(C), K):
        p("@[noinline] def c%d (r : Array Nat) %s (v : Array Nat) : Array Nat :=" % (k // K, P))
        for b in C[k:k+K]: p("  let v := v.push (%s).toNat" % b)
        p("  v")
    p("def nets (r : Array Nat) %s : Array Nat :=\n  let v := Array.emptyWithCapacity %d" % (P, len(C)))
    for k in range(0, len(C), K): p("  let v := c%d r %s v" % (k // K, A))
    p("  v")
    N = dict(nexts)
    p("def next (r : Array Nat) %s (v : Array Nat) : Array Nat := #[" % P + ",\n  ".join("(%s).toNat" % N[n] if n in N else "0" for n in regs) + "]")
    for q, we, a, d in M:
        p("def write_%s (r v : Array Nat) (m : Array Nat) : Array Nat := if %s = 1#1 then m.setIfInBounds (%s).toNat (%s).toNat else m" % (q, we, a, d))
    p("def ix (n : String) : Nat := (regs.findIdx? (·.1 == n)).get!")
    p("end NetEval")
