import os, re, sys
rel=open('Rel.lean').read(); fs=re.findall(r'^  (\w+) : ',rel[rel.index('structure Rel'):],re.M)
num=dict(re.findall(r'\| \.(\w+) => (\d+#7)',rel))
OUT=('st_rd_a','st_rd_b','hm_rd_a','gm_rd_a','gc_hm_rd_b')
H=", ".join('h.'+f for f in fs if f not in('state','opcode','uncaught','nsm_real','bn_real')+OUT)
OH=", ".join('o_'+o for o in OUT)
PRE="".join(f"  have o_{o} := h.{o}\n" for o in OUT)+"  simp only [net] at "+" ".join('o_'+o for o in OUT)+"\n"
REC="Vm.gc_edge, Vm.alloc_field"
DEFS="Vm.Heap_index_of_ptr, Vm.Make_codeptr, Vm.Ptr_of_heap_index, Vm.Codeptr_val, Vm.Make_header, Vm.hdr_size, Vm.hdr_tag, Vm.Val_int, Vm.Int_val, Vm.off4, Vm.Sext32, Vm.ite', Vm.VAL_FALSE, Vm.VAL_TRUE, Vm.neg_if, Vm.points_to_from, Vm.div_bit"
HEAD='''import Norm
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option linter.all false
namespace Net
open Vm (Rtl St vm_edge)
'''
OUTH=' (out : (vm_edge (s.code_valid == 1#1) (s.code_oob == 1#1) s.code_rdata r).state ≠ .OUTSIDE)'
def outer(t):
    t=t.replace("constructor\n","constructor\n  all_goals revert out\n",1)
    t=t.replace("  all_goals try norm [vm_edge","  all_goals try norm [ne_eq, forall_const, false_implies, implies_true, vm_edge",1)
    return t.replace("  all_goals repeat' spl\n","  all_goals repeat' spl\n  all_goals try norm [ne_eq, forall_const, false_implies, implies_true]\n  all_goals try intro out\n",1)
def thm(name,st,extra='',goal='',pre='',cases='',defs='',out=False,mid='',rec='',prefin=''):
    a='all_goals ' if cases else ''
    if out: goal+=OUTH
    t=f'''theorem step_{name} {{s i : S}} {{r : Rtl}} (h : Rel s r) (e : Run s) (st : r.state = .{st}){goal} :
    Rel (next s i) (vm_edge (s.code_valid == 1#1) (s.code_oob == 1#1) s.code_rdata r) := by
  have hs : s.state_q = {num[st]} := h.state.trans (by rw [st]; rfl)
  have hu : s.uncaught_exn = 0#1 := h.uncaught.trans (by rw [st]; rfl)
  have hn1 := eq_false h.nsm_real
  have hn2 := eq_false h.bn_real
{PRE}{pre}{cases}  {a}constructor
  all_goals try (simp only [next]; netsimp [hs, hu, e.reset, e.load, {H}, {OH}{extra}])
  all_goals try norm [vm_edge, st, hn1, hn2, decide_false, decide_true, BitVec.ofBool_false, BitVec.ofBool_true, {REC}{rec}{extra}]
  all_goals try norm [{DEFS}{defs}{extra}, num, decide_false, decide_true, BitVec.ofBool_false, BitVec.ofBool_true]
  all_goals try (first | easy | exact h.opcode | exact h.nsm_real | exact h.bn_real)
{mid}  all_goals repeat' spl
  all_goals try norm [num, decide_false, decide_true, BitVec.ofBool_false, BitVec.ofBool_true]
  all_goals try (first | easy | exact h.opcode | exact h.nsm_real | exact h.bn_real)
{prefin}  all_goals close_it
  all_goals trace_state
  all_goals sorry
#print axioms Net.step_{name}
'''
    if out: t=outer(t)
    return t
