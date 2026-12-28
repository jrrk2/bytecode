import VmProof.Arith
/-
S_DIV_ITER: restoring division, one quotient bit a cycle, on magnitudes, with the signs put back at the end.
-/
namespace Vm
set_option linter.unusedSimpArgs false

/-- With `n` bits still to go: `P` is the part of the dividend already consumed, `L` the part still in
the top of div_quo, `q` the quotient bits so far in its bottom. -/
def DivInv (A D n Q R : Nat) : Prop :=
  ∃ P L q, A = P * 2 ^ n + L ∧ L < 2 ^ n ∧ P = q * D + R ∧ R < D ∧ Q = L * 2 ^ (32 - n) + q ∧ q < 2 ^ (32 - n)

theorem divInv_start {A D : Nat} (hA : A < 2 ^ 32) (hD : 0 < D) : DivInv A D 32 A 0 :=
  ⟨0, A, 0, by simp, hA, by simp, hD, by simp, by simp⟩

theorem divInv_end {A D Q R : Nat} (h : DivInv A D 0 Q R) : Q = A / D ∧ R = A % D := by
  obtain ⟨P, L, q, h1, h2, h3, h4, h5, _⟩ := h
  have hL : L = 0 := by simpa using h2
  subst hL
  have hQ : Q = q := by simpa using h5
  have hA : A = D * q + R := by rw [Nat.mul_comm]; simpa [h3] using h1
  subst hQ
  constructor
  · rw [hA, Nat.mul_add_div (by omega), Nat.div_eq_of_lt h4]; rfl
  · rw [hA, Nat.mul_add_mod, Nat.mod_eq_of_lt h4]

theorem divInv_step {A D m Q R : Nat} (hm : m < 32) (h : DivInv A D (m + 1) Q R) :
    let s := 2 * R + Q / 2 ^ 31
    let f := if s ≥ D then 1 else 0
    DivInv A D m (2 * (Q % 2 ^ 31) + f) (s - f * D) := by
  obtain ⟨P, L, q, h1, h2, h3, h4, h5, h6⟩ := h
  have e1 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
  have e2 : 32 - (m + 1) = 31 - m := by omega
  have e3 : 2 ^ (32 - m) = 2 * 2 ^ (31 - m) := by
    rw [show 32 - m = (31 - m) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  have e4 : 2 ^ m * 2 ^ (31 - m) = 2 ^ 31 := by rw [← Nat.pow_add]; congr 1; omega
  rw [e1] at h1 h2; rw [e2] at h5 h6
  have hX : 0 < 2 ^ m := Nat.two_pow_pos m
  simp only [DivInv, e3]
  generalize 2 ^ m = X at *
  generalize 2 ^ (31 - m) = Y at *
  have hL : L = L / X * X + L % X := by rw [Nat.mul_comm]; exact (Nat.div_add_mod L X).symm
  have hL' : L % X < X := Nat.mod_lt _ hX
  have hb : L / X < 2 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h2)
  generalize L / X = b at *
  generalize L % X = L' at *
  subst hL
  have hlow : L' * Y + q < 2 ^ 31 := by
    have : (L' + 1) * Y ≤ X * Y := Nat.mul_le_mul_right Y hL'
    rw [Nat.add_mul] at this; omega
  have hQ : Q = b * 2 ^ 31 + (L' * Y + q) := by
    rw [h5, Nat.add_mul, Nat.mul_assoc, e4]; omega
  have hQd : Q / 2 ^ 31 = b := by omega
  have hQm : Q % 2 ^ 31 = L' * Y + q := by omega
  rw [hQd, hQm]
  by_cases hs : 2 * R + b ≥ D
  · refine ⟨2 * P + b, L', 2 * q + 1, ?_, hL', ?_, ?_, ?_, ?_⟩
    · rw [h1]; grind
    · simp only [hs, if_true]; rw [h3]
      have : (2 * q + 1) * D = 2 * (q * D) + D := by grind
      omega
    · simp only [hs, if_true]; omega
    · simp only [hs, if_true]; grind
    · omega
  · refine ⟨2 * P + b, L', 2 * q, ?_, hL', ?_, ?_, ?_, ?_⟩
    · rw [h1]; grind
    · simp only [hs, if_false]; rw [h3]
      have : 2 * q * D = 2 * (q * D) := by grind
      omega
    · simp only [hs, if_false]; omega
    · simp only [hs, if_false]; grind
    · omega

/-- The hardware's step is the arithmetic one. -/
theorem div_bit_toNat (quo rem dsr : BitVec 32) (h : rem.toNat < dsr.toNat) :
    let s := 2 * rem.toNat + quo.toNat / 2 ^ 31
    let f := if s ≥ dsr.toNat then 1 else 0
    (div_bit quo rem dsr).1.toNat = 2 * (quo.toNat % 2 ^ 31) + f ∧
    (div_bit quo rem dsr).2.toNat = s - f * dsr.toNat := by
  have hq := quo.isLt
  have hd := dsr.isLt
  have hsh : (rem ++ quo.extractLsb' 31 1 : BitVec 33).toNat = 2 * rem.toNat + quo.toNat / 2 ^ 31 := by
    rw [BitVec.toNat_append, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, ← Nat.shiftLeft_add_eq_or_of_lt (by omega),
      Nat.shiftLeft_eq]; omega
  have htr : ((rem ++ quo.extractLsb' 31 1 : BitVec 33) - dsr.setWidth 33).toNat =
      (2 ^ 33 - dsr.toNat + (2 * rem.toNat + quo.toNat / 2 ^ 31)) % 2 ^ 33 := by
    rw [BitVec.toNat_sub, hsh, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : dsr.toNat < 2 ^ 33)]
  have hbit : ((rem ++ quo.extractLsb' 31 1 : BitVec 33) - dsr.setWidth 33).getLsbD 32 =
      decide (2 * rem.toNat + quo.toNat / 2 ^ 31 < dsr.toNat) := by
    rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq, htr]
    by_cases hs : 2 * rem.toNat + quo.toNat / 2 ^ 31 < dsr.toNat <;> simp only [hs, decide_true, decide_false, decide_eq_true_eq, decide_eq_false_iff_not] <;> omega
  have hlo : ∀ b : Bool, (quo.extractLsb' 0 31 ++ BitVec.ofBool b : BitVec 32).toNat = 2 * (quo.toNat % 2 ^ 31) + b.toNat := by
    intro b
    rw [BitVec.toNat_append, BitVec.extractLsb'_toNat, Nat.shiftRight_zero, BitVec.toNat_ofBool,
      ← Nat.shiftLeft_add_eq_or_of_lt (by cases b <;> decide), Nat.shiftLeft_eq]; omega
  simp only [div_bit, hbit, hlo]
  by_cases hs : 2 * rem.toNat + quo.toNat / 2 ^ 31 < dsr.toNat
  · have hs' : ¬ 2 * rem.toNat + quo.toNat / 2 ^ 31 ≥ dsr.toNat := by omega
    simp only [hs, hs', decide_true, Bool.not_true, Bool.toNat_false, if_false, BitVec.toNat_setWidth, hsh, Bool.false_eq_true, Nat.zero_mul]
    clear hsh htr hbit hlo; exact ⟨trivial, by omega⟩
  · have hs' : 2 * rem.toNat + quo.toNat / 2 ^ 31 ≥ dsr.toNat := by omega
    simp only [hs, hs', decide_false, Bool.not_false, Bool.toNat_true, if_true, BitVec.toNat_setWidth, htr, Nat.one_mul]
    clear hsh htr hbit hlo; exact ⟨trivial, by omega⟩

/-! ### Signs -/

theorem msb_sext (x : BitVec 31) : (x.signExtend 32).msb = x.msb := by
  rw [Bool.eq_iff_iff, BitVec.msb_eq_toInt, BitVec.msb_eq_toInt, toInt_sext]

theorem magnitude (x : BitVec 31) :
    (neg_if (x.signExtend 32).msb (x.signExtend 32)).toNat = (if x.msb then -x else x).toNat := by
  rw [msb_sext]
  have hx := x.isLt
  cases h : x.msb
  · have h' := BitVec.msb_eq_false_iff_two_mul_lt.1 h
    simp only [neg_if, Bool.false_eq_true, if_false, BitVec.toNat_signExtend, h, BitVec.toNat_setWidth]; omega
  · have h' := BitVec.msb_eq_true_iff_two_mul_ge.1 h
    simp only [neg_if, if_true, BitVec.toNat_signExtend, h, BitVec.toNat_setWidth, BitVec.toNat_neg]; omega

theorem trunc_neg_if (b : Bool) (q : BitVec 32) : (neg_if b q).setWidth 31 = if b then -(q.setWidth 31) else q.setWidth 31 := by
  cases b <;> simp [neg_if, BitVec.setWidth_neg_of_le]

theorem quotient_correct (x y : BitVec 31) (q : BitVec 32)
    (h : q.toNat = (if x.msb then -x else x).toNat / (if y.msb then -y else y).toNat) :
    (neg_if (x.msb ^^ y.msb) q).setWidth 31 = x.sdiv y := by
  have hq : q.setWidth 31 = (if x.msb then -x else x) / (if y.msb then -y else y) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, h, BitVec.toNat_udiv]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (BitVec.isLt _))
  rw [trunc_neg_if, hq, BitVec.sdiv_eq]
  cases x.msb <;> cases y.msb <;> simp

theorem remainder_correct (x y : BitVec 31) (m : BitVec 32)
    (h : m.toNat = (if x.msb then -x else x).toNat % (if y.msb then -y else y).toNat) :
    (neg_if x.msb m).setWidth 31 = x.srem y := by
  have hm : m.setWidth 31 = (if x.msb then -x else x) % (if y.msb then -y else y) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, h, BitVec.toNat_umod]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) (BitVec.isLt _))
  rw [trunc_neg_if, hm, BitVec.srem_eq]
  cases x.msb <;> cases y.msb <;> simp

end Vm
