import VmProof.Enc
/-
The combinational half: each arm of the datapath computes what the specification asks, for every
operand.  Then the sequential divider.
-/
namespace Vm
set_option linter.unusedSimpArgs false

theorem one_bit (w i : Nat) : (1#w).getLsbD i = (decide (0 < w) && decide (i = 0)) := by
  rw [BitVec.getLsbD_one]

theorem enc_int_bit (n : BitVec 31) (i : Nat) :
    (enc (.int n)).getLsbD i = if i = 0 then true else n.getLsbD (i - 1) := by
  simp only [enc, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, one_bit]
  by_cases h0 : i = 0
  · simp [h0]
  · by_cases h : i < 36
    · have h1 : i - 1 < 36 := by omega
      have h2 : ¬ i < 1 := by omega
      simp [h0, h, h1, h2]
    · have : 31 ≤ i - 1 := by omega
      simp [h0, h, BitVec.getLsbD_of_ge _ _ this]

theorem enc_int_toNat (n : BitVec 31) : (enc (.int n)).toNat = 2 * n.toNat + 1 := by
  have h := n.isLt
  have e : enc (.int n) = BitVec.ofNat 36 (2 * n.toNat + 1) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [enc_int_bit, BitVec.getLsbD_ofNat]
    cases i with
    | zero => simp [Nat.testBit_zero]
    | succ i =>
      have e : (2 * n.toNat + 1) / 2 = n.toNat := by omega
      simp [Nat.testBit_succ, BitVec.getLsbD, hi, e]
  rw [e, BitVec.toNat_ofNat]; omega

theorem enc_block_toNat (a : BitVec 18) : (enc (.block a)).toNat = 4 * a.toNat := by
  have := a.isLt
  simp only [enc, Ptr_of_heap_index, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, Nat.shiftLeft_eq]; omega

theorem Make_codeptr_eq (p : BitVec 24) : Make_codeptr p = BitVec.ofNat 36 (2 ^ 31 + 4 * p.toNat) := by
  have h : (1#36 <<< 31) &&& (p.setWidth 36 <<< 2) = 0#36 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, one_bit, BitVec.getLsbD_zero]
    by_cases hi : i = 31
    · subst hi; simp [BitVec.getLsbD_of_ge p 29 (by omega)]
    · by_cases h2 : i < 31
      · simp [h2]
      · have : i - 31 ≠ 0 := by omega
        simp [this]
  rw [Make_codeptr, ← BitVec.add_eq_or_of_and_eq_zero _ _ h]
  apply BitVec.eq_of_toNat_eq
  have := p.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, Nat.shiftLeft_eq, BitVec.toNat_ofNat]; omega

theorem enc_code_toNat (p : BitVec 24) : (enc (.code p)).toNat = 2 ^ 31 + 4 * p.toNat := by
  have := p.isLt
  rw [enc, Make_codeptr_eq, BitVec.toNat_ofNat]; omega

theorem getLsbD_zero_eq {w : Nat} (x : BitVec w) : x.getLsbD 0 = decide (x.toNat % 2 = 1) := by
  simp [BitVec.getLsbD, Nat.testBit_zero]

theorem enc_bit0 (v : Value) : (enc v).getLsbD 0 = match v with | .int _ => true | _ => false := by
  cases v <;> rw [getLsbD_zero_eq] <;> simp only [enc_int_toNat, enc_block_toNat, enc_code_toNat] <;>
    simp only [decide_eq_true_eq, decide_eq_false_iff_not] <;> omega

theorem enc_inj {v w : Value} (h : enc v = enc w) : v = w := by
  replace h := congrArg BitVec.toNat h
  cases v <;> cases w <;> rename_i a b <;> simp only [enc_int_toNat, enc_block_toNat, enc_code_toNat] at h <;>
    have := a.isLt <;> have := b.isLt <;> first
    | (exfalso; omega)
    | (congr 1; apply BitVec.eq_of_toNat_eq; omega)

/-! Taking addresses back out of words. -/

theorem Heap_index_enc (a : BitVec 18) : Heap_index_of_ptr (enc (.block a)) = a := by
  apply BitVec.eq_of_toNat_eq
  have := a.isLt
  rw [Heap_index_of_ptr, BitVec.extractLsb'_toNat, enc_block_toNat, Nat.shiftRight_eq_div_pow]; omega

theorem Codeptr_val_enc (p : BitVec 24) : Codeptr_val (enc (.code p)) = p := by
  apply BitVec.eq_of_toNat_eq
  have := p.isLt
  rw [Codeptr_val, BitVec.extractLsb'_toNat, enc_code_toNat, Nat.shiftRight_eq_div_pow]; omega

theorem Make_header_eq (size tag : BitVec 32) : Make_header size tag = encCell (.hdr (size.setWidth 16) (tag.setWidth 8)) := rfl

theorem hdr_toNat (size : BitVec 16) (tag : BitVec 8) : (encCell (.hdr size tag)).toNat = size.toNat * 65536 + tag.toNat := by
  have := size.isLt; have := tag.isLt
  simp only [encCell, BitVec.toNat_setWidth, BitVec.toNat_append, BitVec.toNat_ofNat]
  rw [← Nat.shiftLeft_add_eq_or_of_lt (by omega), ← Nat.shiftLeft_add_eq_or_of_lt (by omega)]
  simp only [Nat.shiftLeft_eq]; omega

theorem hdr_size_enc (size : BitVec 16) (tag : BitVec 8) : hdr_size (encCell (.hdr size tag)) = size := by
  apply BitVec.eq_of_toNat_eq
  have := size.isLt; have := tag.isLt
  rw [hdr_size, BitVec.extractLsb'_toNat, hdr_toNat, Nat.shiftRight_eq_div_pow]; omega

theorem hdr_tag_enc (size : BitVec 16) (tag : BitVec 8) : hdr_tag (encCell (.hdr size tag)) = tag := by
  apply BitVec.eq_of_toNat_eq
  have := size.isLt; have := tag.isLt
  rw [hdr_tag, BitVec.extractLsb'_toNat, hdr_toNat, Nat.shiftRight_eq_div_pow]; omega

theorem Val_int_eq (n : BitVec 32) : Val_int n = enc (.int (n.setWidth 31)) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [enc_int_bit]
  simp only [Val_int, BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, one_bit]
  by_cases h0 : i = 0
  · simp [h0]
  · have h2 : ¬ i < 1 := by omega
    by_cases h : i < 32
    · have h1 : i - 1 < 31 := by omega
      simp [h0, h, h1, h2, hi]
    · have h1 : ¬ i - 1 < 31 := by omega
      simp [h0, h, h1]

theorem sext_bit (x : BitVec 31) (i : Nat) (h : i < 31) {w : Nat} (hw : 31 ≤ w) :
    (x.signExtend w).getLsbD i = x.getLsbD i := by
  have : i < w := by omega
  rw [BitVec.getLsbD_signExtend]; simp only [h, this, decide_true, Bool.true_and, if_true]

theorem Int_val_enc (x : BitVec 31) : Int_val (enc (.int x)) = x.signExtend 32 := by
  have hb : ∀ j, j < 32 → ((enc (.int x)).setWidth 32).getLsbD j = if j = 0 then true else x.getLsbD (j - 1) := by
    intro j hj; rw [BitVec.getLsbD_setWidth, enc_int_bit]; simp only [hj, decide_true, Bool.true_and]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h32 : ¬ 32 ≤ i := by omega
  rw [Int_val, BitVec.getLsbD_sshiftRight, BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_signExtend, BitVec.msb_eq_getLsbD_last]
  by_cases h : i < 31
  · have h1 : 1 + i < 32 := by omega
    have h3 : 1 + i ≠ 0 := by omega
    have h2 : 1 + i - 1 = i := by omega
    rw [hb _ h1]
    simp [h, h1, h2, h3, h32, hi]
  · have h1 : ¬ 1 + i < 32 := by omega
    rw [hb (32 - 1) (by omega)]
    simp [h, h1, h32, hi]

theorem trunc_sext (x : BitVec 31) : (x.signExtend 32).setWidth 31 = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_setWidth, sext_bit _ _ hi (by omega)]; simp [hi]

theorem toInt_sext (x : BitVec 31) : (x.signExtend 32).toInt = x.toInt :=
  BitVec.toInt_signExtend_of_le (by omega)

theorem sext_inj {x y : BitVec 31} : x.signExtend 32 = y.signExtend 32 ↔ x = y :=
  ⟨fun h => by rw [← trunc_sext x, h, trunc_sext], fun h => by rw [h]⟩

theorem ite'_eq (b : Bool) : ite' b = enc (bool b) := by cases b <;> decide
theorem VAL_FALSE_eq : VAL_FALSE = enc (bool false) := by decide

theorem enc_beq (v w : Value) : (enc v == enc w) = decide (v = w) := by
  by_cases h : v = w
  · simp [h]
  · have : enc v ≠ enc w := fun e => h (enc_inj e)
    simp [h, this]

theorem small_toNat {y : BitVec 31} (h : y.toNat ≤ 31) : (y.signExtend 32).toNat = y.toNat := by
  have : y.msb = false := by rw [BitVec.msb_eq_false_iff_two_mul_lt]; omega
  rw [BitVec.toNat_signExtend]; simp [this]; omega

/-- Every one-cycle arithmetic arm. -/
theorem alu_correct (b : Bin) (x y r : BitVec 31) (hm : b ≠ .mul) (hd : b ≠ .div) (hr : b ≠ .mod)
    (h : b.eval x y = some r) : alu b (enc (.int x)) (enc (.int y)) = enc (.int r) := by
  cases b <;> simp only [Bin.eval, Option.some.injEq, Option.ite_none_right_eq_some, ne_eq, not_true, not_false_eq_true] at h hm hd hr
  case add => subst h; simp [alu, Val_int_eq, Int_val_enc, BitVec.setWidth_add, trunc_sext]
  case sub =>
    subst h
    simp only [alu, Val_int_eq, Int_val_enc]
    rw [BitVec.sub_eq_add_neg, BitVec.setWidth_add _ _ (by omega), BitVec.setWidth_neg_of_le (by omega), trunc_sext, trunc_sext,
      ← BitVec.sub_eq_add_neg]
  case and => subst h; simp [alu, Val_int_eq, Int_val_enc, trunc_sext]
  case or => subst h; simp [alu, Val_int_eq, Int_val_enc, trunc_sext]
  case xor => subst h; simp [alu, Val_int_eq, Int_val_enc, trunc_sext]
  case lsl =>
    obtain ⟨hy, rfl⟩ := h
    simp only [alu, Val_int_eq, Int_val_enc, small_toNat hy]
    congr 2
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have h1 : i < 32 := by omega
    have h2 : i - y.toNat < 32 := by omega
    have h3 : i - y.toNat < 31 := by omega
    rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_shiftLeft, sext_bit _ _ h3 (by omega)]
    simp only [hi, h1, decide_true, Bool.true_and]
  case lsr =>
    obtain ⟨hy, rfl⟩ := h
    simp only [alu, Int_val_enc, small_toNat hy]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [enc_int_bit, BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth,
      enc_int_bit, one_bit, BitVec.getLsbD_ushiftRight]
    by_cases h0 : i = 0
    · simp [h0]
    · have h1 : y.toNat + i ≠ 0 := by omega
      have h2 : y.toNat + i - 1 = y.toNat + (i - 1) := by omega
      by_cases h : y.toNat + i < 32
      · simp [h0, h1, h2, h, hi]
      · have : 31 ≤ y.toNat + (i - 1) := by omega
        simp [h0, h1, h2, h, hi, BitVec.getLsbD_of_ge _ _ this]
  case asr =>
    obtain ⟨hy, rfl⟩ := h
    simp only [alu, Val_int_eq, Int_val_enc, small_toNat hy]
    congr 2
    apply BitVec.eq_of_toInt_eq
    have e : ((x.signExtend 32).sshiftRight y.toNat) = (x.sshiftRight y.toNat).signExtend 32 := by
      apply BitVec.eq_of_toInt_eq
      rw [BitVec.toInt_sshiftRight, toInt_sext, toInt_sext, BitVec.toInt_sshiftRight]
    rw [e, trunc_sext]

theorem slt_sext (x y : BitVec 31) : (x.signExtend 32).slt (y.signExtend 32) = decide (x.toInt < y.toInt) := by
  rw [BitVec.slt, toInt_sext, toInt_sext]
theorem sle_sext (x y : BitVec 31) : (x.signExtend 32).sle (y.signExtend 32) = decide (x.toInt ≤ y.toInt) := by
  rw [BitVec.sle, toInt_sext, toInt_sext]

theorem cmp_correct (c : Cmp) (x y : BitVec 31) : cmp c (enc (.int x)) (enc (.int y)) = c.eval x y := by
  cases c <;> simp [cmp, Cmp.eval, Int_val_enc, slt_sext, sle_sext, enc_beq, bne]

theorem brcmp_correct (c : BrCmp) (i : BitVec 32) (x : BitVec 31) : brcmp c i (enc (.int x)) = c.eval i x := by
  have he : (i == x.signExtend 32) = decide (i.toInt = x.toInt) := by
    rw [← toInt_sext x]
    by_cases h : i = x.signExtend 32
    · simp [h]
    · have : i.toInt ≠ (x.signExtend 32).toInt := fun e => h (BitVec.eq_of_toInt_eq e)
      simp [h, this]
  have hb : (enc (.int x)).getLsbD 0 = true := by rw [enc_bit0]
  cases c <;> simp only [brcmp, hb, Bool.true_and, Bool.not_true, Bool.false_or] <;> simp [BrCmp.eval, Int_val_enc, BitVec.slt, BitVec.sle, BitVec.ult, BitVec.ule, toInt_sext, he, bne]

theorem Int_val_block (a : BitVec 18) : Int_val (enc (.block a)) = BitVec.ofNat 32 (2 * a.toNat) := by
  have := a.isLt
  have e : (enc (.block a)).setWidth 32 = BitVec.ofNat 32 (4 * a.toNat) := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, enc_block_toNat, BitVec.toNat_ofNat]
  rw [Int_val, e]
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_sshiftRight, BitVec.toInt_ofNat', BitVec.toInt_ofNat', Int.shiftRight_eq_div_pow]
  simp only [Int.bmod]; omega

/-- BEQ as it was: the block at heap word 96 was found equal to the constant 192, as in `B 3 == C192`. -/
theorem beq_before_fix_wrong (a : BitVec 18) : (BitVec.ofNat 32 (2 * a.toNat) == Int_val (enc (.block a))) = true := by
  simp [Int_val_block]

/-! ### The memories -/

theorem write_enc {w : Nat} (m : BitVec w → Value) (a : BitVec w) (v : Value) :
    write (fun a => enc (m a)) a (enc v) = fun x => enc (write m a v x) := by
  funext x; simp only [write]; split <;> rfl

theorem write_cell {w : Nat} (m : BitVec w → Cell) (a : BitVec w) (v : Cell) :
    write (fun a => encCell (m a)) a (encCell v) = fun x => encCell (write m a v x) := by
  funext x; simp only [write]; split <;> rfl

theorem write_val {w : Nat} (m : BitVec w → Cell) (a : BitVec w) (v : Value) :
    write (fun a => encCell (m a)) a (enc v) = fun x => encCell (write m a (.val v) x) := write_cell m a (.val v)

theorem lay_zero {w : Nat} {α : Type} (m : BitVec w → α) (b : BitVec w) (f : Nat → α) : lay m b 0 f = m := by
  funext x; simp [lay]

theorem sub_toNat {w : Nat} (x b : BitVec w) (i : Nat) (h : i < 2 ^ w) : (x - b).toNat = i ↔ x = b + BitVec.ofNat w i := by
  constructor
  · intro e
    have : x - b = BitVec.ofNat w i := by apply BitVec.eq_of_toNat_eq; rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
    rw [← this, BitVec.add_comm, BitVec.sub_add_cancel]
  · intro e
    have : x - b = BitVec.ofNat w i := by rw [e, BitVec.add_comm, BitVec.add_sub_cancel]
    rw [this, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-- One more word on top. -/
theorem lay_succ {w : Nat} {α : Type} (m : BitVec w → α) (b : BitVec w) (n : Nat) (f : Nat → α) (h : n < 2 ^ w) :
    lay m b (n + 1) f = write (lay m b n f) (b + BitVec.ofNat w n) (f n) := by
  funext x
  simp only [lay, write, ← sub_toNat x b n h]
  by_cases e : (x - b).toNat = n
  · simp [e]
  · have : (x - b).toNat < n + 1 ↔ (x - b).toNat < n := by omega
    simp only [this, e, if_false]

/-- One more word below. -/
theorem lay_down {w : Nat} {α : Type} (m : BitVec w → α) (b : BitVec w) (n : Nat) (f : Nat → α) (h : n < 2 ^ w - 1) (hw : 0 < w) :
    lay m (b - 1#w) (n + 1) f = write (lay m b n (fun i => f (i + 1))) (b - 1#w) (f 0) := by
  funext x
  have h1 : 1 < 2 ^ w := by cases w; omega; rw [Nat.pow_succ]; have := Nat.two_pow_pos ‹_›; omega
  have hx := (x - b).isLt
  have e : (x - (b - 1#w)).toNat = ((x - b).toNat + 1) % 2 ^ w := by
    have : x - (b - 1#w) = (x - b) + 1#w := by
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg, BitVec.add_assoc]
    rw [this, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1]
  have hz : x = b - 1#w ↔ (x - (b - 1#w)).toNat = 0 := by
    rw [sub_toNat _ _ 0 (by omega)]; simp
  simp only [lay, write, hz]
  rw [e]
  by_cases hl : (x - b).toNat + 1 = 2 ^ w
  · rw [hl, Nat.mod_self]; simp
  · rw [Nat.mod_eq_of_lt (by omega)]
    have : (x - b).toNat + 1 < n + 1 ↔ (x - b).toNat < n := by omega
    simp only [this, Nat.add_one_ne_zero, if_false]

theorem lay_congr {w : Nat} {α : Type} (m : BitVec w → α) (b : BitVec w) (n : Nat) (f g : Nat → α) (h : ∀ i, i < n → f i = g i) :
    lay m b n f = lay m b n g := by
  funext x; simp only [lay]; split
  · exact h _ ‹_›
  · rfl

theorem lay_one {w : Nat} {α : Type} (m : BitVec w → α) (b : BitVec w) (f : Nat → α) : lay m b 1 f = write m b (f 0) := by
  rw [lay_succ _ _ _ _ (Nat.two_pow_pos w), lay_zero]; simp

/-- S_MUL_MUL and S_MUL_DONE: a 36 x 36 signed product, of which 31 bits are kept. -/
theorem mul_correct (x y : BitVec 31) :
    Val_int ((((((Int_val (enc (.int x))).signExtend 36).signExtend 72) *
      (((Int_val (enc (.int y))).signExtend 36).signExtend 72)).extractLsb' 0 35).setWidth 32) = enc (.int (x * y)) := by
  have key : ∀ z : BitVec 31, (((z.signExtend 32).signExtend 36).signExtend 72).setWidth 31 = z := by
    intro z
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have h1 : i < 32 := by omega
    have h2 : i < 36 := by omega
    have h3 : i < 72 := by omega
    rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend, BitVec.getLsbD_signExtend]
    simp only [hi, h1, h2, h3, decide_true, Bool.true_and, if_true]
    exact sext_bit _ _ hi (by omega)
  rw [Val_int_eq, Int_val_enc, Int_val_enc]
  congr 2
  generalize hp : (((x.signExtend 32).signExtend 36).signExtend 72 * ((y.signExtend 32).signExtend 36).signExtend 72) = p
  have : ((p.extractLsb' 0 35).setWidth 32).setWidth 31 = p.setWidth 31 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have h1 : i < 32 := by omega
    have h2 : i < 35 := by omega
    simp [BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', hi, h1, h2]
  rw [this, ← hp, BitVec.setWidth_mul _ _ (by omega), key, key]

/-- The bug fixed on 25 December 2026, as a theorem: the old LSRINT arm does not meet the specification. -/
theorem lsr_before_fix_wrong : ∃ x y r : BitVec 31, Bin.lsr.eval x y = some r ∧
    lsr_before_fix (enc (.int x)) (enc (.int y)) ≠ enc (.int r) :=
  ⟨-2, 1, 0x3fffffff, by decide, by decide⟩

end Vm
