import Ite
/- Both sides are put into one form: literals on the right, comparisons at the narrowest width. -/
open Lean Meta Simp
namespace Net
theorem eqSwap {α : Type} (a b : α) : (a = b) = (b = a) := propext eq_comm
def isLit (e : Expr) : Bool := e.isAppOfArity ``BitVec.ofNat 2 && (e.getArg! 1).isRawNatLit || e.isAppOf ``OfNat.ofNat || (e.isAppOfArity ``BitVec.ofNat 2 && (e.getArg! 1).isAppOf ``OfNat.ofNat)
simproc_decl litRight (@Eq (BitVec _) _ _) := fun e => do
  let_expr Eq ty a b := e | return .continue
  if isLit a && !isLit b then return .visit { expr := ← mkEq b a, proof? := ← mkAppM ``eqSwap #[a, b] } else return .continue
simproc_decl addRight ((_ + _ : BitVec _)) := fun e => do
  let a := e.getArg! 4; let b := e.getArg! 5
  if isLit a && !isLit b then return .visit { expr := ← mkAdd b a, proof? := ← mkAppM ``BitVec.add_comm #[a, b] } else return .continue
simproc_decl orRight ((_ ||| _ : BitVec _)) := fun e => do
  let a := e.getArg! 4; let b := e.getArg! 5
  if isLit a && !isLit b then return .visit { expr := ← mkAppM ``HOr.hOr #[b, a], proof? := ← mkAppM ``BitVec.or_comm #[a, b] } else return .continue
simproc_decl andRight ((_ &&& _ : BitVec _)) := fun e => do
  let a := e.getArg! 4; let b := e.getArg! 5
  if isLit a && !isLit b then return .visit { expr := ← mkAppM ``HAnd.hAnd #[b, a], proof? := ← mkAppM ``BitVec.and_comm #[a, b] } else return .continue
theorem set_eq {m w k : Nat} (x : BitVec m) (h : m ≤ w) (h' : k < 2 ^ m) : (x.setWidth w = BitVec.ofNat w k) = (x = BitVec.ofNat m k) := by
  have hp : 2 ^ m ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) h
  apply propext; constructor
  · intro e; apply BitVec.eq_of_toNat_eq; have := congrArg BitVec.toNat e
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le x.isLt hp), Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le h' hp)] at this
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h', this]
  · intro e; subst e; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h']
theorem set_set {m a b : Nat} (x : BitVec m) (h : b ≤ a ∨ m ≤ a) : (x.setWidth a).setWidth b = x.setWidth b := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.getLsbD_setWidth, hj, decide_true, Bool.true_and]
  by_cases g : j < a
  · simp [g]
  · rcases h with h | h
    · omega
    · simp [g, BitVec.getLsbD_of_ge x j (by omega)]
theorem set_self {m : Nat} (x : BitVec m) : x.setWidth m = x := by simp
theorem app_low {n m p : Nat} (a : BitVec n) (b : BitVec m) (h : p ≤ m) : (a ++ b).setWidth p = b.setWidth p := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  have : j < m := by omega
  simp [BitVec.getLsbD_append, hj, this]
theorem set_app {n p k : Nat} (a : BitVec n) (b : BitVec k) (h : p ≤ n) : (a ++ b).setWidth (p + k) = a.setWidth p ++ b := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_append, hj, decide_true, Bool.true_and]
  by_cases g : j < k
  · simp [g]
  · simp [g, show j - k < p by omega]
theorem set_add {w m : Nat} (a b : BitVec w) (h : m ≤ w) : (a + b).setWidth m = a.setWidth m + b.setWidth m := BitVec.setWidth_add _ _ h
theorem set_mul {w m : Nat} (a b : BitVec w) (h : m ≤ w) : (a * b).setWidth m = a.setWidth m * b.setWidth m := by
  apply BitVec.eq_of_toNat_eq; have : 2 ^ m ∣ 2 ^ w := Nat.pow_dvd_pow 2 h
  rw [BitVec.toNat_setWidth, BitVec.toNat_mul, BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_mod_of_dvd _ this, ← Nat.mul_mod]
theorem set_neg {w m : Nat} (a : BitVec w) (h : m ≤ w) : (-a).setWidth m = -(a.setWidth m) := by
  have e : (-a).setWidth m + a.setWidth m = 0#m := by rw [← set_add _ _ h, show -a + a = 0#w by rw [BitVec.add_comm, ← BitVec.sub_eq_add_neg, BitVec.sub_self]]; simp
  have : (-a).setWidth m + a.setWidth m - a.setWidth m = 0#m - a.setWidth m := by rw [e]
  rw [BitVec.add_sub_cancel] at this; rw [this]; simp
theorem set_sub {w m : Nat} (a b : BitVec w) (h : m ≤ w) : (a - b).setWidth m = a.setWidth m - b.setWidth m := by
  rw [BitVec.sub_eq_add_neg, set_add _ _ h, set_neg _ h, ← BitVec.sub_eq_add_neg]
theorem set_sext {n w m : Nat} (a : BitVec n) (h : m ≤ n) (h' : m ≤ w) : (a.signExtend w).setWidth m = a.setWidth m := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend, hj, decide_true, Bool.true_and, show j < w by omega, show j < n by omega, if_true]
theorem set_ext {n m i k : Nat} (a : BitVec n) (h : m ≤ k) : (a.extractLsb' i k).setWidth m = a.extractLsb' i m := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', hj, decide_true, Bool.true_and, show j < k by omega]
theorem shr2 (x : BitVec 36) : x >>> 2 = (x.extractLsb' 2 34).setWidth 36 := by
  apply BitVec.eq_of_toNat_eq; have := x.isLt
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]; omega
theorem ssr1 (x : BitVec 32) : x.sshiftRight' 1#32 = x.sshiftRight 1 := rfl
theorem words4 (x : BitVec 16) : (x.setWidth 18 <<< 2).setWidth 32 = x.setWidth 32 <<< 2 := by
  apply BitVec.eq_of_toNat_eq; have := x.isLt
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, Nat.shiftLeft_eq]; omega
theorem last4 (x : BitVec 32) : (x.setWidth 36 <<< 2).setWidth 8 = 4#8 * x.setWidth 8 := by
  apply BitVec.eq_of_toNat_eq; have := x.isLt
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
theorem top8 (x : BitVec 8) : (x ++ 0#24 : BitVec 32) = x.setWidth 32 <<< 24 := by
  apply BitVec.eq_of_toNat_eq; have := x.isLt; rw [app_toNat]
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
theorem cat_255 (x : BitVec 16) (y : BitVec 8) : (x ++ 255#8 ++ y : BitVec 32) = (x ++ (255#8 ++ y) : BitVec 32) := (cat_assoc _ _ _).symm
theorem shr_set {n m k : Nat} (x : BitVec n) : (x >>> k).setWidth m = x.extractLsb' k m := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_extractLsb', hj, decide_true, Bool.true_and]
theorem t255 (k : Nat) : Nat.testBit 255 k = decide (k < 8) := by have := Nat.testBit_two_pow_sub_one 8 k; simpa using this
theorem byte3 (x : BitVec 36) (b : BitVec 8) : (x &&& ~~~(255#36 <<< 24)) ||| b.setWidth 36 <<< 24 =
    (x.extractLsb' 32 4 ++ (b ++ (x.extractLsb' 16 8 ++ (x.extractLsb' 8 8 ++ x.setWidth 8))) : BitVec 36) := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', BitVec.getLsbD_ofNat, t255, hj]
  have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 ∨ j = 18 ∨ j = 19 ∨ j = 20 ∨ j = 21 ∨ j = 22 ∨ j = 23 ∨ j = 24 ∨ j = 25 ∨ j = 26 ∨ j = 27 ∨ j = 28 ∨ j = 29 ∨ j = 30 ∨ j = 31 ∨ j = 32 ∨ j = 33 ∨ j = 34 ∨ j = 35 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem byte2 (x : BitVec 36) (b : BitVec 8) : (x &&& ~~~(255#36 <<< 16)) ||| b.setWidth 36 <<< 16 =
    (x.extractLsb' 32 4 ++ (x.extractLsb' 24 8 ++ (b ++ (x.extractLsb' 8 8 ++ x.setWidth 8))) : BitVec 36) := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', BitVec.getLsbD_ofNat, t255, hj]
  have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 ∨ j = 18 ∨ j = 19 ∨ j = 20 ∨ j = 21 ∨ j = 22 ∨ j = 23 ∨ j = 24 ∨ j = 25 ∨ j = 26 ∨ j = 27 ∨ j = 28 ∨ j = 29 ∨ j = 30 ∨ j = 31 ∨ j = 32 ∨ j = 33 ∨ j = 34 ∨ j = 35 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem byte1 (x : BitVec 36) (b : BitVec 8) : (x &&& ~~~(255#36 <<< 8)) ||| b.setWidth 36 <<< 8 =
    (x.extractLsb' 32 4 ++ (x.extractLsb' 24 8 ++ (x.extractLsb' 16 8 ++ (b ++ x.setWidth 8))) : BitVec 36) := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', BitVec.getLsbD_ofNat, t255, hj]
  have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 ∨ j = 18 ∨ j = 19 ∨ j = 20 ∨ j = 21 ∨ j = 22 ∨ j = 23 ∨ j = 24 ∨ j = 25 ∨ j = 26 ∨ j = 27 ∨ j = 28 ∨ j = 29 ∨ j = 30 ∨ j = 31 ∨ j = 32 ∨ j = 33 ∨ j = 34 ∨ j = 35 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem byte0 (x : BitVec 36) (b : BitVec 8) : (x &&& ~~~(255#36 <<< 0)) ||| b.setWidth 36 <<< 0 =
    (x.extractLsb' 32 4 ++ (x.extractLsb' 24 8 ++ (x.extractLsb' 16 8 ++ (x.extractLsb' 8 8 ++ b))) : BitVec 36) := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', BitVec.getLsbD_ofNat, t255, hj]
  have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 ∨ j = 18 ∨ j = 19 ∨ j = 20 ∨ j = 21 ∨ j = 22 ∨ j = 23 ∨ j = 24 ∨ j = 25 ∨ j = 26 ∨ j = 27 ∨ j = 28 ∨ j = 29 ∨ j = 30 ∨ j = 31 ∨ j = 32 ∨ j = 33 ∨ j = 34 ∨ j = 35 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem byte3' (x : BitVec 36) (b : BitVec 8) : (x.extractLsb' 32 4 ++ (b ++ (x.extractLsb' 16 8 ++ (x.extractLsb' 8 8 ++ x.setWidth 8))) : BitVec 36) = x &&& 64441286655#36 ||| b.setWidth 36 <<< 24 := (byte3 x b).symm
theorem byte2' (x : BitVec 36) (b : BitVec 8) : (x.extractLsb' 32 4 ++ (x.extractLsb' 24 8 ++ (b ++ (x.extractLsb' 8 8 ++ x.setWidth 8))) : BitVec 36) = x &&& 68702765055#36 ||| b.setWidth 36 <<< 16 := (byte2 x b).symm
theorem byte1' (x : BitVec 36) (b : BitVec 8) : (x.extractLsb' 32 4 ++ (x.extractLsb' 24 8 ++ (x.extractLsb' 16 8 ++ (b ++ x.setWidth 8))) : BitVec 36) = x &&& 68719411455#36 ||| b.setWidth 36 <<< 8 := (byte1 x b).symm
theorem byte0' (x : BitVec 36) (b : BitVec 8) : (x.extractLsb' 32 4 ++ (x.extractLsb' 24 8 ++ (x.extractLsb' 16 8 ++ (x.extractLsb' 8 8 ++ b))) : BitVec 36) = x &&& 68719476480#36 ||| b.setWidth 36 <<< 0 := (byte0 x b).symm
theorem msb32 (x : BitVec 32) : x.msb = x.getLsbD 31 := BitVec.msb_eq_getLsbD_last x
theorem ult_lt {n : Nat} (a b : BitVec n) : (a.ult b = true) = (a < b) := by simp [BitVec.lt_def, BitVec.ult]
theorem ule_le {n : Nat} (a b : BitVec n) : (a.ule b = true) = (a ≤ b) := by simp [BitVec.le_def, BitVec.ule]
theorem shr_nat {n m : Nat} (x : BitVec n) (y : BitVec m) : x >>> y = x >>> y.toNat := rfl
theorem shl_nat {n m : Nat} (x : BitVec n) (y : BitVec m) : x <<< y = x <<< y.toNat := rfl
theorem sar_nat {n m : Nat} (x : BitVec n) (y : BitVec m) : x.sshiftRight' y = x.sshiftRight y.toNat := rfl
/-- The RTL compares signed, and says so for negative numbers; the model compares unsigned. -/
theorem neg_or_big (k : Nat) (h : k < 2 ^ 31) (x : BitVec 32) : (x.slt 0#32 = true ∨ (BitVec.ofNat 32 k).slt x = true) = (BitVec.ofNat 32 k < x) := by
  have := x.isLt
  simp only [BitVec.slt, BitVec.toInt_eq_toNat_cond, BitVec.lt_def, BitVec.toNat_ofNat, decide_eq_true_eq]
  apply propext; constructor <;> intro h <;> (repeat' split at h) <;> (repeat' split) <;> omega
theorem neg_or_big1 (x : BitVec 32) : (x.slt 0#32 = true ∨ (262139#32).slt x = true) = (262139#32 < x) := neg_or_big 262139 (by decide) x
theorem neg_or_big2 (x : BitVec 32) : (x.slt 0#32 = true ∨ (65535#32).slt x = true) = (65535#32 < x) := neg_or_big 65535 (by decide) x
theorem sub12 (x : BitVec 36) : x - 12#36 = x + 68719476724#36 := by bv_omega
theorem sub12' (x : BitVec 36) : x + 68719476724#36 = x - 12#36 := (sub12 x).symm
theorem top16 (x : BitVec 16) : (x ++ 0#16 : BitVec 32) = x.setWidth 32 <<< 16 := by
  apply BitVec.eq_of_toNat_eq; have := x.isLt; rw [app_toNat]
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
theorem sext4 (x : BitVec 32) : (@HAppend.hAppend (BitVec 4) (BitVec 32) (BitVec 36) (@BitVec.instHAppendHAddNat 4 32) (@BitVec.replicate 1 4 (BitVec.ofBool (x.getLsbD 31))) x) = x.signExtend 36 := by
  show (BitVec.replicate 4 (BitVec.ofBool (x.getLsbD 31)) ++ x : BitVec (1 * 4 + 32)) = x.signExtend 36
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  rw [BitVec.getLsbD_append, BitVec.getLsbD_signExtend, BitVec.getLsbD_replicate, BitVec.msb_eq_getLsbD_last]
  by_cases h : j < 32
  · simp only [h, if_true, show j < 36 by omega, decide_true, Bool.true_and]
  · have : j = 32 ∨ j = 33 ∨ j = 34 ∨ j = 35 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> simp
theorem cat_hdr (x : BitVec 16) (t : BitVec 8) : (x ++ 0#8 ++ t : BitVec 32) = (x ++ t.setWidth 16 : BitVec 32) := by
  apply BitVec.eq_of_toNat_eq; simp only [app_toNat, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; have := t.isLt; omega
theorem cat_fwd' (x : BitVec 18) : (32768#16 ++ (x ++ 0#2) : BitVec 36) = x.setWidth 36 <<< 2 ||| 34359738368#36 := by
  rw [cat_fwd, BitVec.or_comm]; rfl
theorem cat_code' (x : BitVec 24) : (32#10 ++ (x ++ 0#2) : BitVec 36) = x.setWidth 36 <<< 2 ||| 2147483648#36 := by
  rw [cat_code, BitVec.or_comm]; rfl
/-- one bit, taken as a Boolean -/
theorem bit_eq {m : Nat} (x : BitVec m) (i : Nat) : (x.extractLsb' i 1 = 1#1) = (x.getLsbD i = true) := by
  apply propext; constructor
  · intro h; have := congrArg (·.getLsbD 0) h; simpa [BitVec.getLsbD_extractLsb'] using this
  · intro h; apply BitVec.eq_of_getLsbD_eq; intro j hj; have : j = 0 := by omega
    subst this; simp [BitVec.getLsbD_extractLsb', h]
theorem ext_bit {m : Nat} (x : BitVec m) (i : Nat) : x.extractLsb' i 1 = BitVec.ofBool (x.getLsbD i) := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj; have : j = 0 := by omega
  subst this; simp [BitVec.getLsbD_extractLsb']
theorem set_bit {m : Nat} (x : BitVec m) : (x.setWidth 1 = 1#1) = (x.getLsbD 0 = true) := by rw [← ext0, bit_eq]
theorem not_bit {m : Nat} (x : BitVec m) (i : Nat) : ~~~(x.extractLsb' i 1) = BitVec.ofBool (!x.getLsbD i) := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj; have : j = 0 := by omega
  subst this; simp [BitVec.getLsbD_extractLsb', BitVec.getLsbD_not]
theorem not_ofBool (b : Bool) : ~~~(BitVec.ofBool b) = BitVec.ofBool (!b) := by cases b <;> rfl
theorem xor_ofBool (a b : Bool) : BitVec.ofBool a ^^^ BitVec.ofBool b = BitVec.ofBool (a ^^ b) := by cases a <;> cases b <;> rfl
theorem and_ofBool (a b : Bool) : BitVec.ofBool a &&& BitVec.ofBool b = BitVec.ofBool (a && b) := by cases a <;> cases b <;> rfl
theorem or_ofBool (a b : Bool) : BitVec.ofBool a ||| BitVec.ofBool b = BitVec.ofBool (a || b) := by cases a <;> cases b <;> rfl
theorem xor_true (a b : Bool) : ((a ^^ b) = true) = ¬ a = b := by cases a <;> cases b <;> decide
theorem beq_dec {α : Type} [DecidableEq α] (a b : α) : (a == b) = decide (a = b) := by by_cases h : a = b <;> simp [h]
theorem ofBool_ite (c : Prop) {_ : Decidable c} : (if c then 1#1 else 0#1) = BitVec.ofBool (decide c) := by by_cases h : c <;> simp [h]
theorem bne_true {α : Type} [BEq α] [LawfulBEq α] (a b : α) : ((a != b) = true) = ¬ a = b := by simp
theorem beq_true {α : Type} [BEq α] [LawfulBEq α] (a b : α) : ((a == b) = true) = (a = b) := by simp
theorem band_true (a b : Bool) : ((a && b) = true) = (a = true ∧ b = true) := by simp
theorem bor_true (a b : Bool) : ((a || b) = true) = (a = true ∨ b = true) := by simp
macro "norm" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [fld, BitVec.ofNat_eq_ofNat, litRight, addRight, orRight, andRight, set_eq, set_set, set_self, set_add, set_mul, set_sub, set_neg, set_sext, set_ext, shr2, shr_set, sext4, ne_eq, neg_or_big1, neg_or_big2, shr_nat, shl_nat, sar_nat, BitVec.reduceToNat, ult_lt, ule_le, ext_bit, ssr1, msb32, words4, last4, top8, top16, cat_255, cat_hdr, cat_fwd', cat_code', ext0, ext_ext, ext_set, ext_hi, bit_eq, set_bit, bne_true, beq_true, band_true, bor_true, bnot_true, decide_eq_true_eq,
     ofBool_one, xor_ofBool, and_ofBool, or_ofBool, xor_true, beq_dec, not_bit, not_ofBool, Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul, Nat.reducePow, Nat.reduceLeDiff, Nat.reduceLT, Nat.reduceEqDiff, BitVec.reduceGetLsb, BitVec.reduceEq, BitVec.reduceNe, BitVec.reduceLT, BitVec.reduceLE, BitVec.reduceExtractLsb',
     BitVec.reduceSetWidth, BitVec.reduceSignExtend, BitVec.reduceAnd, BitVec.reduceOr, BitVec.reduceNot, BitVec.reduceXOr, BitVec.reduceAdd, BitVec.reduceSub, BitVec.reduceMul, BitVec.reduceNeg, BitVec.reduceHShiftLeft,
     BitVec.reduceHShiftRight, BitVec.reduceSLT, BitVec.reduceSLE, BitVec.reduceAppend, BitVec.reduceHShiftLeft', BitVec.reduceHShiftRight', BitVec.reduceShiftLeftShiftLeft, or_z, z_or, z_and, and_z,
     if_true, if_false, reduceIte, not_true_eq_false, not_false_eq_true, true_and, and_true, false_and, and_false, or_false, false_or, or_true, true_or, Classical.not_not, ite_self, ite_not, Bool.false_eq_true, Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, reduceCtorEq, $ls,*] $[$loc]?)
macro "norm_all" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [fld, BitVec.ofNat_eq_ofNat, litRight, addRight, orRight, andRight, set_eq, set_set, set_self, set_add, set_mul, set_sub, set_neg, set_sext, set_ext, cat_hdr, cat_fwd', cat_code', ext0, ext_ext, ext_set, ext_hi, bit_eq, set_bit, bne_true, beq_true, band_true, bor_true, bnot_true, decide_eq_true_eq,
     ofBool_one, xor_ofBool, and_ofBool, or_ofBool, xor_true, beq_dec, not_bit, not_ofBool, Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul, Nat.reducePow, Nat.reduceLeDiff, Nat.reduceLT, Nat.reduceEqDiff, BitVec.reduceGetLsb, BitVec.reduceEq, BitVec.reduceNe, BitVec.reduceLT, BitVec.reduceLE, BitVec.reduceExtractLsb',
     BitVec.reduceSetWidth, BitVec.reduceSignExtend, BitVec.reduceAnd, BitVec.reduceOr, BitVec.reduceNot, BitVec.reduceXOr, BitVec.reduceAdd, BitVec.reduceSub, BitVec.reduceMul, BitVec.reduceNeg, BitVec.reduceHShiftLeft,
     BitVec.reduceHShiftRight, BitVec.reduceSLT, BitVec.reduceSLE, BitVec.reduceAppend, BitVec.reduceHShiftLeft', BitVec.reduceHShiftRight', BitVec.reduceShiftLeftShiftLeft, or_z, z_or, z_and, and_z,
     if_true, if_false, reduceIte, not_true_eq_false, not_false_eq_true, true_and, and_true, false_and, and_false, or_false, false_or, or_true, true_or, Classical.not_not, ite_self, ite_not, Bool.false_eq_true, Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, reduceCtorEq, $ls,*, *])
end Net
namespace Net
/-- What the environment does: no reset, and no image being loaded. -/
structure Run (s : S) : Prop where
  reset : s.reset = 0#1
  load : s.load_we = 0#1
theorem phase_cases (x : BitVec 3) : x = 0#3 ∨ x = 1#3 ∨ x = 2#3 ∨ x = 3#3 ∨ x = 4#3 ∨ x = 5#3 ∨ x = 6#3 ∨ x = 7#3 := by revert x; decide
theorem pair_cases (x : BitVec 2) : x = 0#2 ∨ x = 1#2 ∨ x = 2#2 ∨ x = 3#2 := by revert x; decide
macro "pairs" t:term : tactic => `(tactic| (rcases pair_cases $t with hp | hp | hp | hp <;> try norm [hp, BitVec.reduceToNat, byte0, byte1, byte2, byte3]))
macro "phases" t:term : tactic => `(tactic| (rcases phase_cases $t with hp | hp | hp | hp | hp | hp | hp | hp <;> try norm [hp]))
/-- One case split; what it says is then used in the goal. -/
macro "spl" : tactic => `(tactic| (split <;> rename_i hc <;> first | (exfalso; norm [] at hc; done) | (exfalso; exact hc rfl) | skip) <;> try norm [hc])
macro "easy" : tactic => `(tactic| with_reducible first | rfl | assumption)
macro "cell" : tactic => `(tactic| first
  | with_reducible rfl
  | with_reducible assumption
  | with_reducible_and_instances exact cat_fwd' _
  | with_reducible_and_instances exact cat_code' _
  | with_reducible_and_instances exact congrArg _ (cat_assoc _ _ _).symm
  | with_reducible_and_instances exact congrArg _ (cat_assoc _ _ _)
  | with_reducible_and_instances exact byte3' _ _
  | with_reducible_and_instances exact byte2' _ _
  | with_reducible_and_instances exact byte1' _ _
  | with_reducible_and_instances exact byte0' _ _
  | with_reducible ac_rfl
  | with_reducible bv_omega)
/-- bit by bit -/
macro "bits" : tactic => `(tactic| (
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_signExtend, BitVec.getLsbD_ofNat]
  repeat' split
  all_goals first | (simp_all <;> omega) | (simp_all; done) | (congr 1; omega) | omega))
macro "close_it" : tactic => `(tactic| try (first
  | contradiction
  | with_reducible rfl
  | (refine write_eq _ _ _ _ _ ?_ ?_ <;> cell)
  | cell
  | exact set_app _ _ (by omega)
  | exact (set_app _ _ (by omega)).symm
  | (refine congrArg _ ?_; cell)
  | (simp_all [num]; done)
  | bits
  | done))
end Net
