import Net
import VmProof.Rtl
/- What `simp` needs to clear up after the netlist has been specialised to one state. -/
namespace Net
theorem ext_hi {m i k : Nat} (x : BitVec m) (h : m ≤ i) : x.extractLsb' i k = 0#k := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_zero, BitVec.getLsbD_of_ge x (i + j) (by omega), Bool.and_false]
theorem ext_set {m w i k : Nat} (x : BitVec m) (h : i + k ≤ w) : (x.setWidth w).extractLsb' i k = x.extractLsb' i k := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, show i + j < w by omega, decide_true, Bool.true_and]
theorem ext_ext {m a b c d : Nat} (x : BitVec m) (h : c + d ≤ b) : (x.extractLsb' a b).extractLsb' c d = x.extractLsb' (a + c) d := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.getLsbD_extractLsb', show c + j < b by omega, decide_true, Bool.true_and, Nat.add_assoc]
theorem or_z {n : Nat} (x : BitVec n) : x ||| 0#n = x := BitVec.or_zero
theorem z_or {n : Nat} (x : BitVec n) : 0#n ||| x = x := BitVec.zero_or
theorem one_and (x : BitVec 1) : 1#1 &&& x = x := by revert x; decide
theorem and_one (x : BitVec 1) : x &&& 1#1 = x := by revert x; decide
theorem z_and {n : Nat} (x : BitVec n) : 0#n &&& x = 0#n := BitVec.zero_and
theorem and_z {n : Nat} (x : BitVec n) : x &&& 0#n = 0#n := BitVec.and_zero
theorem ofBool_one (b : Bool) : (BitVec.ofBool b = 1#1) = (b = true) := by cases b <;> decide
theorem ext_all {n : Nat} (x : BitVec n) : x.extractLsb' 0 n = x := by simp
theorem ite_bit (c : Prop) [Decidable c] : ((if c then 1#1 else 0#1) = 1#1) = c := by by_cases h : c <;> simp [h]
theorem ite_bit' (c : Prop) [Decidable c] : ((if c then 0#1 else 1#1) = 1#1) = ¬ c := by by_cases h : c <;> simp [h]
theorem not_one (x : BitVec 1) : (~~~x = 1#1) = ¬ (x = 1#1) := by revert x; decide
theorem or_one (x y : BitVec 1) : (x ||| y = 1#1) = (x = 1#1 ∨ y = 1#1) := by revert x y; decide
theorem and_is_one (x y : BitVec 1) : (x &&& y = 1#1) = (x = 1#1 ∧ y = 1#1) := by revert x y; decide
macro "netsimp" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [net, ext_hi, ext_set, ext_ext, Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul, Nat.reduceLeDiff, Nat.reduceLT, Nat.reduceEqDiff, BitVec.reduceEq, BitVec.reduceNe, BitVec.reduceLT, BitVec.reduceLE, BitVec.reduceExtractLsb', BitVec.reduceSetWidth, BitVec.reduceSignExtend, BitVec.reduceAnd, BitVec.reduceOr, BitVec.reduceNot, BitVec.reduceXOr, BitVec.reduceAdd, BitVec.reduceSub, BitVec.reduceMul, BitVec.reduceNeg, BitVec.reduceHShiftLeft, BitVec.reduceHShiftRight, BitVec.reduceSLT, BitVec.reduceSLE, BitVec.reduceAppend, BitVec.reduceHShiftLeft', BitVec.reduceHShiftRight', BitVec.reduceShiftLeftShiftLeft, ext_all, or_z, z_or, one_and, and_one, z_and, and_z, ofBool_one, ite_bit, ite_bit', not_one, or_one, and_is_one, decide_true, decide_false, decide_eq_true_eq, if_true, if_false,
      reduceIte, reduceCtorEq, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, true_and, and_true, false_and, and_false, or_false, false_or, or_true, true_or, Classical.not_not, ite_self, ite_not, $ls,*])
end Net
namespace Net
theorem ext0 {m k : Nat} (x : BitVec m) : x.extractLsb' 0 k = x.setWidth k := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, hj, decide_true, Bool.true_and, Nat.zero_add]
/-- `Rtl.lean` writes the memories' next values with `write`. -/
theorem write_eq {w : Nat} {α : Type} (m : BitVec w → α) (a b : BitVec w) (d e : α) (h : a = b) (h' : d = e) : (fun x => if x = a then d else m x) = Vm.write m b e := by subst h h'; rfl
theorem beq_one (x : BitVec 1) : ((x == 1#1) = true) = (x = 1#1) := by simp
theorem bnot_true (b : Bool) : ((!b) = true) = ¬ (b = true) := by cases b <;> simp
end Net
