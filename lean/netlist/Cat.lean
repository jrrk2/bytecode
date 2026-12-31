import NetLemmas
namespace Net
theorem app_toNat {m n : Nat} (a : BitVec m) (b : BitVec n) : (a ++ b).toNat = a.toNat * 2 ^ n + b.toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt b.isLt, Nat.shiftLeft_eq]
theorem or_top {n k : Nat} (x : BitVec n) (h : x.toNat < 2 ^ k) (hk : k < n) : (1#n <<< k ||| x).toNat = 2 ^ k + x.toNat := by
  have h2 : 2 ^ k < 2 ^ n := Nat.pow_lt_pow_right (by omega) hk
  have h1 : 1 % 2 ^ n = 1 := Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt Nat.one_le_two_pow h2)
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, h1, Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq, Nat.one_mul]; exact h2), ← Nat.shiftLeft_add_eq_or_of_lt h, Nat.shiftLeft_eq, Nat.one_mul]
theorem cat_fwd (x : BitVec 18) : (32768#16 ++ (x ++ 0#2) : BitVec 36) = 1#36 <<< 35 ||| (x.setWidth 36 <<< 2) := by
  apply BitVec.eq_of_toNat_eq; have := x.isLt
  have e : (x.setWidth 36 <<< 2).toNat = x.toNat * 4 := by simp only [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, Nat.shiftLeft_eq]; omega
  rw [or_top _ (by rw [e]; omega) (by omega), e, app_toNat, app_toNat]; simp only [BitVec.toNat_ofNat]; omega
theorem cat_code (x : BitVec 24) : (32#10 ++ (x ++ 0#2) : BitVec 36) = 1#36 <<< 31 ||| (x.setWidth 36 <<< 2) := by
  apply BitVec.eq_of_toNat_eq; have := x.isLt
  have e : (x.setWidth 36 <<< 2).toNat = x.toNat * 4 := by simp only [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, Nat.shiftLeft_eq]; omega
  rw [or_top _ (by rw [e]; omega) (by omega), e, app_toNat, app_toNat]; simp only [BitVec.toNat_ofNat]; omega
theorem cat_assoc (a : BitVec 16) (b c : BitVec 8) : (a ++ (b ++ c) : BitVec 32) = (a ++ b ++ c : BitVec 32) := by
  apply BitVec.eq_of_toNat_eq; rw [app_toNat, app_toNat]; simp only [app_toNat (a ++ b) c, app_toNat a b]; omega
theorem val32 (x : BitVec 32) : (1#32 ||| x <<< 1) = (x <<< 1 ||| 1#32) := BitVec.or_comm _ _
end Net
