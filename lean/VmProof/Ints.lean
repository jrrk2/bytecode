import VmProof.Stack
/-
The integer, comparison and branch instructions, and SWITCH.
-/
namespace Vm
set_option linter.unusedSimpArgs false
variable {code : Code} {size : Nat}

/-- S_DIV_ITER runs to its last bit. -/
theorem div_loop {A : Nat} (n : Nat) (r : Rtl) (hst : r.state = .DIV_ITER) (hrd : r.rd_phase = false)
    (hb : r.div_bits_left.toNat = n) (hi : DivInv A r.div_dsr.toNat n r.div_quo.toNat r.div_rem.toNat) (hn : n ≤ 32) :
    Reach code size n r fun r' => ∃ q m, r' = { r with div_quo := q, div_rem := m, div_bits_left := 0 } ∧
      q.toNat = A / r.div_dsr.toNat ∧ m.toNat = A % r.div_dsr.toNat := by
  induction n generalizing r with
  | zero =>
    obtain ⟨e1, e2⟩ := divInv_end hi
    refine .here ⟨r.div_quo, r.div_rem, ?_, e1, e2⟩
    have : r.div_bits_left = 0 := BitVec.eq_of_toNat_eq (by simpa using hb)
    rw [← this]
  | succ n ih =>
    have hne : r.div_bits_left ≠ 0 := by intro e; rw [e] at hb; simp at hb
    have hlt : r.div_rem.toNat < r.div_dsr.toNat := by obtain ⟨_, _, _, _, _, _, h4, _⟩ := hi; exact h4
    have hbit := div_bit_toNat r.div_quo r.div_rem r.div_dsr hlt
    have hinv := divInv_step (by omega) hi
    generalize hdb : div_bit r.div_quo r.div_rem r.div_dsr = d at hbit
    obtain ⟨dq, dr⟩ := d
    have hb' : (r.div_bits_left - 1).toNat = n := by
      have h64 : r.div_bits_left.toNat < 64 := r.div_bits_left.isLt
      rw [BitVec.toNat_sub, hb]; simp; omega
    have hinv' : DivInv A r.div_dsr.toNat n dq.toNat dr.toNat := by rw [hbit.1, hbit.2]; exact hinv
    refine .step (by simp [quiet, hst]) ?_
    have e : step r = { r with div_quo := dq, div_rem := dr, div_bits_left := r.div_bits_left - 1 } := by
      simp only [step, vm_edge, hst, ne_eq, hne, not_false_eq_true, if_true, hdb, ← hrd]
    rw [e]
    exact (ih { r with div_quo := dq, div_rem := dr, div_bits_left := r.div_bits_left - 1 } hst hrd hb' hinv' (by omega))

theorem bin_ok (s : Spec) (j : Rtl) (b : Bin) : Does code size (some 35) s (atExec code s (.bin b) j) (exec code s (.bin b)) := by
  simp only [exec]
  split
  · rename_i x y hx hy
    split
    · -- division by zero
      rename_i hz
      obtain ⟨hb, rfl⟩ := hz
      have h0 : (Int_val (enc (s.stack s.sp)) = 0#32) = True := by rw [hy]; decide
      rcases hb with rfl | rfl <;>
      · refine Does.mono (k := 5 + 1 + 1 + 1 + 1) (.step rfl (.step rfl ?_)) (by omega)
        norm; simp only [h0, if_true]
        refine .step rfl (.step rfl ?_)
        norm
        exact raise_from (b := some 5) { s with pc := s.pc + 1, sp := s.sp + 1, accu := s.globals 5 } _ (At.intro rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) (fun k e => by cases e; omega)
    · rename_i hz
      cases hev : b.eval x y with
      | none => trivial
      | some v =>
        by_cases hm : b = .mul
        · subst hm
          simp only [Bin.eval, Option.some.injEq] at hev; subst hev
          fixed 4
          rw [hx, hy]; exact mul_correct x y
        · by_cases hd : b = .div ∨ b = .mod
          · have hy0 : y ≠ 0 := fun e => hz ⟨hd, e⟩
            have hne : (Int_val (enc (s.stack s.sp)) = 0#32) = False := by
              rw [hy, Int_val_enc]; exact eq_false fun e => hy0 (by rw [← trunc_sext y, e]; rfl)
            have hD : 0 < (neg_if (y.signExtend 32).msb (y.signExtend 32)).toNat := by
              rw [magnitude]
              have : (if y.msb = true then -y else y) ≠ 0 := by
                split
                · intro e; apply hy0; rw [← BitVec.neg_neg (x := y), e]; rfl
                · exact hy0
              exact Nat.pos_of_ne_zero fun e => this (BitVec.eq_of_toNat_eq (by simpa using e))
            have hdz : (neg_if (y.signExtend 32).msb (y.signExtend 32) = 0#32) = False :=
              eq_false fun e => by rw [e] at hD; simp at hD
            have ed : Int_val (enc (s.stack s.sp)) = y.signExtend 32 := by rw [hy, Int_val_enc]
            have en : Int_val (enc s.accu) = x.signExtend 32 := by rw [hx, Int_val_enc]
            refine ⟨2 + 32 + 1, fun k e => by cases e; omega, ?_⟩
            rw [show 2 + 32 + 1 = 33 + 1 + 1 from rfl]
            rcases hd with rfl | rfl <;>
            · norm; cyc
              refine Reach.step rfl ?_
              norm; simp only [hne, if_false]; simp only [ed, en]
              refine (div_loop (n := 32) _ rfl rfl rfl (divInv_start (BitVec.isLt _) hD) (by omega)).trans (n := 1) ?_
              rintro r' ⟨q, m, rfl, hq, hm⟩
              simp only [magnitude] at hq hm
              cyc
              simp only [hdz, if_false, msb_sext, reduceCtorEq, decide_false, decide_true, Bool.false_eq_true, if_true]
              have g1 := quotient_correct x y q hq
              have g2 := remainder_correct x y m hm
              simp only [Bin.eval, Option.some.injEq] at hev; subst hev
              finish
              rw [msb_sext] at hdz
              simp only [hdz, if_false, Val_int_eq, g1, g2]
          · have hd1 : b ≠ .div := fun e => hd (.inl e)
            have hd2 : b ≠ .mod := fun e => hd (.inr e)
            have h := alu_correct b x y v hm hd1 hd2 hev
            rw [← hx, ← hy] at h
            cases b <;> first
              | exact absurd rfl hm | exact absurd rfl hd1 | exact absurd rfl hd2
              | (fixed 2; exact h)
  · trivial

theorem cmp_ok (s : Spec) (j : Rtl) (c : Cmp) : Does code size (some 35) s (atExec code s (.cmp c) j) (exec code s (.cmp c)) := by
  have go : ∀ b : Bool, ((enc s.accu).getLsbD 0 || (enc (s.stack s.sp)).getLsbD 0) = true → cmp c (enc s.accu) (enc (s.stack s.sp)) = b →
      Does code size (some 35) s (atExec code s (.cmp c) j) (.next { s with pc := s.pc + 1, accu := bool b, sp := s.sp + 1 }) := by
    intro b hi hc
    refine .next 2 (by omega) ?_
    norm; cyc
    refine Reach.step rfl ?_
    norm; simp only [hi, hc, Bool.not_true, Bool.and_false, Bool.false_eq_true, if_false]
    finish
    exact ite'_eq b
  have ne : (s.accu ≠ s.stack s.sp) → ((enc s.accu).getLsbD 0 || (enc (s.stack s.sp)).getLsbD 0) = true →
      Does code size (some 35) s (atExec code s (.cmp c) j) (match (generalizing := false) c with
      | .eq => .next { s with pc := s.pc + 1, accu := bool false, sp := s.sp + 1 }
      | .neq => .next { s with pc := s.pc + 1, accu := bool true, sp := s.sp + 1 }
      | _ => .stuck) := by
    intro hne hbit
    cases c <;> first
      | trivial
      | exact go _ hbit (by simp only [cmp, bne, enc_beq, hne, decide_false, Bool.not_false])
  simp only [exec]
  split
  · rename_i x y hx hy
    exact go _ (by rw [hx, enc_bit0]; rfl) (by rw [hx, hy, cmp_correct])
  · rename_i x hx hn
    refine ne (fun e => ?_) (by rw [hx, enc_bit0]; rfl)
    exact hn x (by rw [← e, hx])
  · rename_i y hy hn
    refine ne (fun e => ?_) (by rw [hy, enc_bit0 (.int y)]; simp)
    exact hn y (by rw [e, hy])
  · rename_i a b ha hb
    have hbit : ((enc s.accu).getLsbD 0 || (enc (s.stack s.sp)).getLsbD 0) = false := by rw [ha, hb, enc_bit0, enc_bit0]; rfl
    have same : (enc s.accu == enc (s.stack s.sp)) = decide (a = b) := by rw [enc_beq, ha, hb]; simp
    split
    · rename_i n tag hh
      split
      · rename_i ht
        have e1 : (hdr_tag (encCell (s.heap (Heap_index_of_ptr (enc s.accu)))) = 253#8) = False := by rw [ha, Heap_index_enc, hh, hdr_tag_enc]; exact eq_false ht
        refine .next 4 (by omega) ?_
        norm; cyc
        refine Reach.step rfl ?_
        norm; simp only [hbit, Bool.not_false, Bool.and_true, if_true]
        cyc; refine Reach.step rfl ?_
        norm; simp only [e1, if_false, same, Bool.false_bne, Bool.false_xor]
        finish
        exact ite'_eq _
      · trivial
    · rename_i n tag hh
      split
      · rename_i ht
        have e1 : (hdr_tag (encCell (s.heap (Heap_index_of_ptr (enc s.accu)))) = 253#8) = False := by rw [ha, Heap_index_enc, hh, hdr_tag_enc]; exact eq_false ht
        refine .next 4 (by omega) ?_
        norm; cyc
        refine Reach.step rfl ?_
        norm; simp only [hbit, Bool.not_false, Bool.and_true, if_true]
        cyc; refine Reach.step rfl ?_
        norm; simp only [e1, if_false, same, Bool.true_bne, Bool.true_xor]
        finish
        rw [ite'_eq]; congr 2; simp
      · trivial
    · trivial
  · trivial

theorem neg_ok (s : Spec) (j : Rtl) : Does code size (some 35) s (atExec code s .neg j) (exec code s .neg) := by
  simp only [exec]; split
  · rename_i x hx
    fixed 1
    rw [hx, Int_val_enc, Val_int_eq, BitVec.setWidth_neg_of_le (show 31 ≤ 32 by omega), trunc_sext]
  · trivial

theorem boolnot_ok (s : Spec) (j : Rtl) : Does code size (some 35) s (atExec code s .boolnot j) (exec code s .boolnot) := by
  simp only [exec]; split
  · rename_i hx; fixed 1; exact (by rw [hx]; decide : ite' (enc s.accu == VAL_FALSE) = enc (bool true))
  · split
    · rename_i hx; fixed 1; exact (by rw [hx]; decide : ite' (enc s.accu == VAL_FALSE) = enc (bool false))
    · trivial

theorem isint_ok (s : Spec) (j : Rtl) : Does code size (some 35) s (atExec code s .isint j) (exec code s .isint) := by
  simp only [exec]; fixed 1; rw [enc_bit0, ite'_eq]; cases s.accu <;> rfl

theorem offsetint_ok (s : Spec) (j : Rtl) : Does code size (some 35) s (atExec code s .offsetint j) (exec code s .offsetint) := by
  simp only [exec]; split
  · rename_i x hx
    fixed 1
    rw [hx, Int_val_enc, Val_int_eq, BitVec.setWidth_add _ _ (show 31 ≤ 32 by omega), trunc_sext]
  · trivial

theorem small_const (k : BitVec 2) : Val_int (k.setWidth 32) = enc (.int (k.setWidth 31)) := by
  rw [Val_int_eq]; congr 2; bv_omega

theorem const_ok (s : Spec) (j : Rtl) (k : BitVec 2) : Does code size (some 35) s (atExec code s (.const k) j) (exec code s (.const k)) := by
  fixed 1; exact small_const k
theorem constint_ok (s : Spec) (j : Rtl) : Does code size (some 35) s (atExec code s .constint j) (exec code s .constint) := by
  fixed 1; exact Val_int_eq _
theorem pushconst_ok (s : Spec) (j : Rtl) (k : BitVec 2) :
    Does code size (some 35) s (atExec code s (.pushconst k) j) (exec code s (.pushconst k)) := by
  fixed 1 <;> first | exact small_const k | exact push_eq s
theorem pushconstint_ok (s : Spec) (j : Rtl) : Does code size (some 35) s (atExec code s .pushconstint j) (exec code s .pushconstint) := by
  fixed 1 <;> first | exact Val_int_eq _ | exact push_eq s

theorem branch_ok (s : Spec) (j : Rtl) : Does code size (some 35) s (atExec code s .branch j) (exec code s .branch) := by
  fixed 1; exact target_eq s.pc 1 _

theorem branchif_ok (s : Spec) (j : Rtl) : Does code size (some 35) s (atExec code s .branchif j) (exec code s .branchif) := by
  fixed 1
  have := target_eq s.pc 1 (code (s.pc + 1))
  by_cases hx : s.accu = bool false
  · simp [hx, VAL_FALSE_eq]
  · simp only [VAL_FALSE_eq, bne, enc_beq, hx, decide_false, Bool.not_false, if_true, not_false_eq_true]; exact this

theorem branchifnot_ok (s : Spec) (j : Rtl) : Does code size (some 35) s (atExec code s .branchifnot j) (exec code s .branchifnot) := by
  fixed 1
  have := target_eq s.pc 1 (code (s.pc + 1))
  by_cases hx : s.accu = bool false
  · simp only [VAL_FALSE_eq, enc_beq, hx, decide_true, if_true]; exact this
  · simp [hx, VAL_FALSE_eq, enc_beq]

theorem brcmp_ok (s : Spec) (j : Rtl) (c : BrCmp) : Does code size (some 35) s (atExec code s (.brcmp c) j) (exec code s (.brcmp c)) := by
  have go : ∀ b, brcmp c (code (s.pc + 1)) (enc s.accu) = b → Does code size (some 35) s (atExec code s (.brcmp c) j)
      (.next { s with pc := if b then target (s.pc + 2) (code (s.pc + 2)) else s.pc + 3 }) := by
    intro b hb
    fixed 1
    have := target_eq s.pc 2 (code (s.pc + 2))
    simp only [BitVec.ofNat_eq_ofNat] at hb
    rw [hb]; cases b
    · rfl
    · simp only [if_true]; exact this
  simp only [exec]; split
  · rename_i x hx; exact go _ (by rw [hx, brcmp_correct])
  · rename_i a hx
    have h : (enc (.block a)).getLsbD 0 = false := by rw [enc_bit0]
    cases c <;> first
      | trivial
      | exact go false (by rw [hx]; simp only [brcmp, h, Bool.false_and])
      | exact go true (by rw [hx]; simp only [brcmp, h, Bool.not_false, Bool.true_or])
  · trivial

/-- S_SWITCH_JUMP: wait for the table entry, then jump. -/
theorem switch_jump (t : Spec) (j : Rtl) (i : BitVec 24) (idx : W) (hi : idx.setWidth 24 = i) :
    Reach code size 2 { rep { t with pc := t.pc + i } j with state := .SWITCH_JUMP, rd_phase := false, temp_index := idx }
      (At .DONE { t with pc := target t.pc (code (t.pc + i)) }) := by
  have fin : ∀ j : Rtl, At .DONE { t with pc := target t.pc (code (t.pc + i)) }
      { rep { t with pc := t.pc + i } j with
        state := .DONE, rd_phase := false, temp_index := idx, pc := t.pc + i - idx.setWidth 24 + (code (t.pc + i)).setWidth 24 } := by
    intro j
    refine At.intro ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> try exact rfl
    simp only [hi, target]; bv_omega
  intro p
  by_cases hp : p = t.pc + i
  · subst hp
    refine ⟨1, _, t.pc + i + 1, by omega, ?_, fin j, rfl⟩
    simp only [cycles, cycle, vm_edge, rep, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, if_false, if_true]
  · have hb : (p == t.pc + i) = false := by simp [hp]
    refine ⟨2, _, t.pc + i + 1, by omega, ?_, fin j, rfl⟩
    simp only [cycles, cycle, vm_edge, rep, hb, beq_self_eq_true, Bool.not_true, Bool.not_false, Bool.false_eq_true, if_false, if_true]

theorem sext_trunc (x : BitVec 32) : (x.signExtend 36).setWidth 24 = x.setWidth 24 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h1 : i < 36 := by omega
  have h2 : i < 32 := by omega
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend, h1, h2, decide_true, Bool.true_and, if_true]

theorem switch_ok (s : Spec) (j : Rtl) : Does code size (some 35) s (atExec code s .switch j) (exec code s .switch) := by
  simp only [exec]; split
  · rename_i x hx
    split
    · refine .next 3 (by omega) ?_
      have hb : (enc s.accu).getLsbD 0 = true := by rw [hx, enc_bit0]
      have hv : (Int_val (enc s.accu)).setWidth 24 = x.setWidth 24 := by
        rw [hx, Int_val_enc, ← BitVec.setWidth_setWidth_of_le _ (show 24 ≤ 31 by omega), trunc_sext]
      norm
      refine Reach.step rfl ?_
      norm; simp only [hb, if_true, hv]
      refine switch_jump { s with pc := s.pc + 2 } { j with opcode := .switch, imm := code (s.pc + 1), nvars := 0, offset := 0, alloc_wosize := 0, alloc_tag := 0 }
        (x.setWidth 24) _ ?_
      rw [← hv]; exact sext_trunc _
    · trivial
  · rename_i a hx
    split
    · rename_i size' tag hh
      refine .next 5 (by omega) ?_
      have hb : (enc s.accu).getLsbD 0 = false := by rw [hx, enc_bit0]
      have ht : hdr_tag (encCell (s.heap (Heap_index_of_ptr (enc s.accu)))) = tag := by rw [hx, Heap_index_enc, hh, hdr_tag_enc]
      have hv : ((code (s.pc + 1)).setWidth 16).setWidth 24 + tag.setWidth 24 = BitVec.ofNat 24 ((code (s.pc + 1)).toNat % 65536 + tag.toNat) := by
        generalize code (s.pc + 1) = c; bv_omega
      norm
      refine Reach.step rfl ?_
      norm; simp only [hb, if_false, Bool.false_eq_true]
      cyc; refine Reach.step rfl ?_
      norm; simp only [ht, BitVec.ofNat_eq_ofNat] at hv ⊢
      simp only [hv]
      refine switch_jump { s with pc := s.pc + 2 }
        { j with opcode := .switch, imm := code (s.pc + 1), nvars := 0, offset := 0, alloc_wosize := 0, alloc_tag := 0,
                 hm_rd_a := _, temp_heap_addr := _ } _ _ ?_
      bv_omega
    · trivial
  · trivial

end Vm
