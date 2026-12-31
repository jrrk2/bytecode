"""Join.lean: the proofs of the states and of the instructions, as one theorem about any state; and a model state for a state of the netlist."""
import re
from recipe import num, fs, rel
from gentab import table
from execs import OUTC
L = open('states.txt').read().split(); X = open('execs.txt').read().split()
o = "".join("import %s\n" % f for f in ['Codes'] + L + X)
E = "Rel (next s i) (vm_edge (s.code_valid == 1#1) (s.code_oob == 1#1) s.code_rdata r)"
o += f'''set_option linter.all false
set_option maxRecDepth 100000
namespace Net
open Vm
/-- Where the model ends.  The machine stops there (UNCAUGHT, OUT_OF_MEMORY, STACK_OVERFLOW), or the model has nothing to say (OUTSIDE). -/
def ends : St → Bool
  | .OUTSIDE | .UNCAUGHT | .OUT_OF_MEMORY | .STACK_OVERFLOW => true
  | _ => false
/-- C_CALL2 with a primitive the model has. -/
def Prim2 (r : Rtl) : Prop := r.imm = 13#32 ∨ r.imm = 12#32 ∨ r.imm = 241#32 ∨ r.imm = 347#32 ∨ r.imm = 58#32 ∨ r.imm = 346#32 ∨ r.imm = 355#32
theorem step_EXEC {{s i : S}} {{r : Rtl}} (h : Rel s r) (e : Run s) (st : r.state = .EXEC)
    (out : (vm_edge (s.code_valid == 1#1) (s.code_oob == 1#1) s.code_rdata r).state ≠ .OUTSIDE)
    (prim : r.opcode = .ccall2 → Prim2 r) :
    {E} :=
  each (P := fun o op => s.opcode = o → r.opcode = op →
      {E})
'''
for c, op in table():
    a = " (prim p)" if c == 94 else " out" if c in OUTC else ""
    o += f"    (fun c p => step_EXEC_{c} h e st c{a})\n"
o += f'''    _ _ h.opcode rfl rfl

/-- **One clock edge.**  In every state, whatever comes in: if the netlist is in the state the model `r` says, then after the edge it is in the
state that the model says comes next. -/
theorem step {{s i : S}} {{r : Rtl}} (h : Rel s r) (e : Run s) (live : ends r.state = false)
    (out : (vm_edge (s.code_valid == 1#1) (s.code_oob == 1#1) s.code_rdata r).state ≠ .OUTSIDE)
    (prim : r.state = .EXEC → r.opcode = .ccall2 → Prim2 r) :
    {E} := by
  cases st : r.state
  case EXEC => exact step_EXEC h e st out (prim st)
  case FETCH =>
    cases hd : decode (s.code_rdata.setWidth 8) with
    | some op => exact step_FETCH h e st ⟨op, hd⟩
    | none => exact step_FETCH_NONE h e st hd out
  case CMP_TAG => exact step_CMP_TAG h e st out
  case DECIDE_IMM =>
    by_cases a : has_imm8 r.opcode = true
    · exact step_DECIDE_IMM_1 h e st a
    · by_cases b : has_imm16 r.opcode = true
      · exact step_DECIDE_IMM_2 h e st a b
      · exact step_DECIDE_IMM_3 h e st a b
'''
for s in num:
    if s in ('EXEC', 'FETCH', 'CMP_TAG', 'DECIDE_IMM'): continue
    if s in ('OUTSIDE', 'UNCAUGHT', 'OUT_OF_MEMORY', 'STACK_OVERFLOW'): o += f"  case {s} => rw [st] at live; cases live\n"
    else: o += f"  case {s} => exact step_{s} h e st\n"
# a model state for a netlist state
eq = re.findall(r'^  (\w+) : (.*?) = (.*)$', rel[rel.index('structure Rel'):], re.M)
f, g = [], []
for n, l, r in eq:
    if n in ('state', 'opcode', 'halted', 'dead', 'uncaught'): continue
    if r.startswith('num '): v = {'next_state_after_mem': 'a', 'bound_next': 'b'}[n]
    elif r.startswith('BitVec.ofBool '): v = f"({l} == 1#1)"
    else: v = f"{l}"
    (g if n.startswith('gc_') else f).append((r.split('.')[-1], v))
o += "\n/-- The registers of the netlist, as the model has them. -/\ndef rtlOf (s : S) (op : Op) (a b : St) : Rtl where\n  state := .FETCH\n  opcode := op\n" + "".join(f"  {n} := {v}\n" for n, v in f)
o += "  gc := {\n" + "".join(f"    {n} := {v}\n" for n, v in g) + "  }\n"
o += '''theorem ofBool_eq (x : BitVec 1) : x = BitVec.ofBool (x == 1#1) := by revert x; decide
/-- Between two instructions any state of the netlist is one of the model's, if the registers that hold the code of an opcode or a state hold one. -/
theorem rel_rtlOf {s : S} {op : Op} {a b : St} (h1 : s.state_q = 0#7) (h2 : decode s.opcode = some op) (h3 : s.halted = 0#1) (h4 : s.ecc_dead = 0#1)
    (h5 : s.uncaught_exn = 0#1) (h6 : s.next_state_after_mem = num a) (h7 : s.bound_next = num b) (h8 : a ≠ .UNCAUGHT) (h9 : b ≠ .UNCAUGHT) :
    Rel s (rtlOf s op a b) := by
  constructor <;> first | rfl | assumption | exact ofBool_eq _
#print axioms step
end Net
'''
open('Join.lean', 'w').write(o)
