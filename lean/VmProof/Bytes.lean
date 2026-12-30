import VmProof.Prims
/-
Strings that are made and changed: C_CALL1 caml_create_bytes, SETBYTESCHAR, and GETBYTESCHAR.
-/
namespace Vm
set_option linter.unusedSimpArgs false
variable {code : Code} {size : Nat}

theorem char_of (c : BitVec 31) : (enc (.int c)).extractLsb' 1 8 = c.setWidth 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [BitVec.getLsbD_extractLsb', enc_int_bit, BitVec.getLsbD_setWidth]
  simp only [hk, decide_true, Bool.true_and, show ¬ 1 + k = 0 by omega, if_false, show 1 + k - 1 = k by omega]

/-- GETBYTESCHAR and GETSTRINGCHAR: the index is checked on the way (S_STRBOUND_HDR, S_STRBOUND_LAST). -/
theorem getbyte_ok (s : Spec) (j : Rtl) : Does code size (some 35) s (atExec code s .getbyte j) (exec code s .getbyte) := by
  simp only [exec]
  split
  · rename_i a i ha hi
    split
    · rename_i m hm
      obtain ⟨n, t, w, h1, h2, h3, h4, rfl⟩ := strlen_some hm
      have e1 := header_at ha h1
      have e2 : (Int_val (enc (s.stack s.sp))).signExtend 36 = (i.signExtend 32).signExtend 36 := by rw [hi, Int_val_enc]
      have e3 : ((encCell (s.heap (Heap_index_of_ptr (enc s.accu) + n.setWidth 18))).extractLsb' 24 8).toNat = (w >>> 24).toNat := by
        rw [ha, Heap_index_enc, h2]; exact raw_top w
      have le := str_le (i := i) (n := n) e3 (by omega)
      by_cases c : i.toNat < 4 * n.toNat - 1 - (w >>> 24).toNat
      · rw [if_pos c]
        split
        · rename_i u hu
          have hi31 : i.msb = false := by rw [BitVec.msb_eq_decide]; have := n.isLt; simp; omega
          have sx : (i.signExtend 32).signExtend 36 = i.setWidth 36 := by rw [sext_twice, BitVec.signExtend_eq_setWidth_of_msb_false hi31]
          have ix : (i.setWidth 36 : W).extractLsb' 2 18 = BitVec.ofNat 18 (i.toNat / 4) := by
            apply BitVec.eq_of_toNat_eq; have := i.isLt
            simp only [BitVec.extractLsb'_toNat, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; omega
          have bx : ((i.setWidth 36 : W).extractLsb' 0 2).toNat = i.toNat % 4 := by
            have := i.isLt
            simp only [BitVec.extractLsb'_toNat, BitVec.toNat_setWidth, Nat.shiftRight_zero]; omega
          refine .next 8 (by omega) ?_
          refine Reach.step rfl ?_
          norm
          refine Reach.step rfl ?_
          norm
          cycs 3
          refine Reach.step rfl ?_
          norm; simp only [e1, e2, le, c, not_true_eq_false, if_false]
          cycs 2
          finish
          show Val_int ((((encCell (s.heap (Heap_index_of_ptr (enc s.accu) + 1 + ((i.signExtend 32).signExtend 36).extractLsb' 2 18))) >>> (8 * (((i.signExtend 32).signExtend 36).extractLsb' 0 2).toNat)).setWidth 8).setWidth 32) = _
          rw [sx, ix, bx, ha, Heap_index_enc, hu]
          show Val_int ((((u.setWidth 36 : W) >>> (8 * (i.toNat % 4))).setWidth 8).setWidth 32) = _
          rw [byte_at u _ (by omega), Val_int_eq]; congr 2
          exact BitVec.setWidth_setWidth_of_le _ (by omega)
        · trivial
      · rw [if_neg c]
        refine Does.mono (k := 7 + 1 + 1 + 1 + 1 + 1 + 1) (.step rfl ?_) (by omega)
        norm
        refine .step rfl ?_
        norm
        refine .step rfl (.step rfl (.step rfl (.step rfl ?_)))
        norm; simp only [e1, e2, le, c, not_false_eq_true, if_true]
        exact bound_from (b := some 7) { s with pc := s.pc + 1, sp := s.sp + 1 } _ (At.intro rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) (fun k e => by cases e; omega)
    · trivial
  · trivial

/-- The byte is put into the 36-bit word as it is put into the 32 bits that matter. -/
theorem put_wide (w : BitVec 32) (k : Nat) (hk : k < 4) (b : BitVec 8) :
    (((w.setWidth 36 : W) &&& ~~~(255#36 <<< (8 * k))) ||| (b.setWidth 36 <<< (8 * k))) = encCell (.raw (putByte w k b)) := by
  unfold encCell putByte
  apply BitVec.eq_of_getLsbD_eq; intro n hn
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, hn, decide_true, Bool.true_and]
  by_cases h : n < 32
  · simp only [h, decide_true, Bool.true_and, show n - 8 * k < 36 by omega, show n - 8 * k < 32 by omega]
    have : (255#36).getLsbD (n - 8 * k) = (255#32).getLsbD (n - 8 * k) := by
      simp only [BitVec.getLsbD_ofNat, show n - 8 * k < 36 by omega, show n - 8 * k < 32 by omega, decide_true, Bool.true_and]
    rw [this]
  · have h1 : w.getLsbD n = false := BitVec.getLsbD_of_ge _ _ (by omega)
    have h2 : b.getLsbD (n - 8 * k) = false := BitVec.getLsbD_of_ge _ _ (by omega)
    simp only [h, h1, h2, decide_false, Bool.false_and, Bool.and_false, Bool.or_false]

/-- SETBYTESCHAR. -/
theorem setbyte_ok (s : Spec) (j : Rtl) : Does code size (some 35) s (atExec code s .setbyte j) (exec code s .setbyte) := by
  simp only [exec]
  split
  · rename_i a i b ha hi hb
    split
    · rename_i m hm
      obtain ⟨n, t, w, h1, h2, h3, h4, rfl⟩ := strlen_some hm
      have e1 := header_at ha h1
      have e2 : (Int_val (enc (s.stack s.sp))).signExtend 36 = (i.signExtend 32).signExtend 36 := by rw [hi, Int_val_enc]
      have e3 : ((encCell (s.heap (Heap_index_of_ptr (enc s.accu) + n.setWidth 18))).extractLsb' 24 8).toNat = (w >>> 24).toNat := by
        rw [ha, Heap_index_enc, h2]; exact raw_top w
      have le := str_le (i := i) (n := n) e3 (by omega)
      by_cases c : i.toNat < 4 * n.toNat - 1 - (w >>> 24).toNat
      · rw [if_pos c]
        split
        · rename_i u hu
          have hi31 : i.msb = false := by rw [BitVec.msb_eq_decide]; have := n.isLt; simp; omega
          have sx : (i.signExtend 32).signExtend 36 = i.setWidth 36 := by rw [sext_twice, BitVec.signExtend_eq_setWidth_of_msb_false hi31]
          have ix : (i.setWidth 36 : W).extractLsb' 2 18 = BitVec.ofNat 18 (i.toNat / 4) := by
            apply BitVec.eq_of_toNat_eq; have := i.isLt
            simp only [BitVec.extractLsb'_toNat, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; omega
          have bx : ((i.setWidth 36 : W).extractLsb' 0 2).toNat = i.toNat % 4 := by
            have := i.isLt
            simp only [BitVec.extractLsb'_toNat, BitVec.toNat_setWidth, Nat.shiftRight_zero]; omega
          refine .next 8 (by omega) ?_
          refine Reach.step rfl ?_
          norm
          refine Reach.step rfl ?_
          norm
          cycs 3
          refine Reach.step rfl ?_
          norm; simp only [e1, e2, le, c, not_true_eq_false, if_false]
          cycs 2
          finish
          show write (fun a => encCell (s.heap a)) (Heap_index_of_ptr (enc s.accu) + 1 + ((i.signExtend 32).signExtend 36).extractLsb' 2 18)
            ((encCell (s.heap (Heap_index_of_ptr (enc s.accu) + 1 + ((i.signExtend 32).signExtend 36).extractLsb' 2 18)) &&& ~~~(255#36 <<< (8 * (((i.signExtend 32).signExtend 36).extractLsb' 0 2).toNat))) |||
              (((enc (s.stack (s.sp + 1))).extractLsb' 1 8).setWidth 36 <<< (8 * (((i.signExtend 32).signExtend 36).extractLsb' 0 2).toNat))) = _
          rw [sx, ix, bx, hb, char_of, ha, Heap_index_enc, hu]
          show write _ _ (((u.setWidth 36 : W) &&& _) ||| _) = _
          rw [put_wide u _ (by omega), write_cell, lay_one]; rfl
        · trivial
      · rw [if_neg c]
        refine Does.mono (k := 7 + 1 + 1 + 1 + 1 + 1 + 1) (.step rfl ?_) (by omega)
        norm
        refine .step rfl ?_
        norm
        refine .step rfl (.step rfl (.step rfl (.step rfl ?_)))
        norm; simp only [e1, e2, le, c, not_false_eq_true, if_true]
        exact bound_from (b := some 7) { s with pc := s.pc + 1, sp := s.sp + 2, accu := .int 0 } _ (At.intro rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) (fun k e => by cases e; omega)
    · trivial
  · trivial

/-- C_CALL3 caml_bytes_set: the same. -/
theorem bytes_set_ok (s : Spec) (j : Rtl) (hp : code (s.pc + 1) = 68) : Does code size (some 35) s (atExec code s .ccall3 j) (exec code s .ccall3) := by
  have n1 : ¬ (code (s.pc + 1) = 15 ∨ code (s.pc + 1) = 14) := by rw [hp]; decide
  simp only [exec, if_neg n1, if_pos hp]
  simp only [BitVec.ofNat_eq_ofNat] at hp n1
  split
  · rename_i a i b ha hi hb
    split
    · rename_i m hm
      obtain ⟨n, t, w, h1, h2, h3, h4, rfl⟩ := strlen_some hm
      have e1 := header_at ha h1
      have e2 : (Int_val (enc (s.stack s.sp))).signExtend 36 = (i.signExtend 32).signExtend 36 := by rw [hi, Int_val_enc]
      have e3 : ((encCell (s.heap (Heap_index_of_ptr (enc s.accu) + n.setWidth 18))).extractLsb' 24 8).toNat = (w >>> 24).toNat := by
        rw [ha, Heap_index_enc, h2]; exact raw_top w
      have le := str_le (i := i) (n := n) e3 (by omega)
      by_cases c : i.toNat < 4 * n.toNat - 1 - (w >>> 24).toNat
      · rw [if_pos c]
        split
        · rename_i u hu
          have hi31 : i.msb = false := by rw [BitVec.msb_eq_decide]; have := n.isLt; simp; omega
          have sx : (i.signExtend 32).signExtend 36 = i.setWidth 36 := by rw [sext_twice, BitVec.signExtend_eq_setWidth_of_msb_false hi31]
          have ix : (i.setWidth 36 : W).extractLsb' 2 18 = BitVec.ofNat 18 (i.toNat / 4) := by
            apply BitVec.eq_of_toNat_eq; have := i.isLt
            simp only [BitVec.extractLsb'_toNat, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; omega
          have bx : ((i.setWidth 36 : W).extractLsb' 0 2).toNat = i.toNat % 4 := by
            have := i.isLt
            simp only [BitVec.extractLsb'_toNat, BitVec.toNat_setWidth, Nat.shiftRight_zero]; omega
          refine .next 8 (by omega) ?_
          refine Reach.step rfl ?_
          norm; simp only [if_neg n1, if_pos hp]
          refine Reach.step rfl ?_
          norm; simp only [if_neg n1, if_pos hp]
          cycs 3
          refine Reach.step rfl ?_
          norm; simp only [e1, e2, le, c, not_true_eq_false, if_false]
          cycs 2
          finish
          show write (fun a => encCell (s.heap a)) (Heap_index_of_ptr (enc s.accu) + 1 + ((i.signExtend 32).signExtend 36).extractLsb' 2 18)
            ((encCell (s.heap (Heap_index_of_ptr (enc s.accu) + 1 + ((i.signExtend 32).signExtend 36).extractLsb' 2 18)) &&& ~~~(255#36 <<< (8 * (((i.signExtend 32).signExtend 36).extractLsb' 0 2).toNat))) |||
              (((enc (s.stack (s.sp + 1))).extractLsb' 1 8).setWidth 36 <<< (8 * (((i.signExtend 32).signExtend 36).extractLsb' 0 2).toNat))) = _
          rw [sx, ix, bx, hb, char_of, ha, Heap_index_enc, hu]
          show write _ _ (((u.setWidth 36 : W) &&& _) ||| _) = _
          rw [put_wide u _ (by omega), write_cell, lay_one]; rfl
        · trivial
      · rw [if_neg c]
        refine Does.mono (k := 7 + 1 + 1 + 1 + 1 + 1 + 1) (.step rfl ?_) (by omega)
        norm; simp only [if_neg n1, if_pos hp]
        refine .step rfl ?_
        norm; simp only [if_neg n1, if_pos hp]
        refine .step rfl (.step rfl (.step rfl (.step rfl ?_)))
        norm; simp only [e1, e2, le, c, not_false_eq_true, if_true]
        exact bound_from (b := some 7) { s with pc := s.pc + 2, sp := s.sp + 2, accu := .int 0 } _ (At.intro rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) (fun k e => by cases e; omega)
    · trivial
  · trivial

theorem ccall3_ok (s : Spec) (j : Rtl) : Does code size (some 35) s (atExec code s .ccall3 j) (exec code s .ccall3) := by
  by_cases h1 : code (s.pc + 1) = 15 ∨ code (s.pc + 1) = 14
  · exact array_set_ok s j h1
  by_cases h2 : code (s.pc + 1) = 68
  · exact bytes_set_ok s j h2
  · simp only [exec, if_neg h1, if_neg h2]; trivial

/-! ### New strings -/

/-- The block: its header, then the fields. -/
def strCell (n i : Nat) : Cell := if i = 0 then .hdr (BitVec.ofNat 16 (n / 4 + 1)) 252 else blankCell n (i - 1)

/-- S_CREATE_BYTES with `i` fields written. -/
def strF (t : Spec) (n : Nat) (i : Nat) (j : Rtl) : Rtl :=
  { rep { t with heap := lay t.heap t.hp (i + 1) (strCell n) } j with
    state := .CREATE_BYTES, rd_phase := false, alloc_base := t.hp.setWidth 32, alloc_wosize := BitVec.ofNat 32 (n / 4 + 1), alloc_i := BitVec.ofNat 16 i, temp_index := BitVec.ofNat 36 n }

theorem str_loop (t : Spec) (n : Nat) (hn : n < 262140) : ∀ m i, i + m = n / 4 + 1 → ∀ r, r = strF t n i r →
    Reach code size (m + 1) r (At .DONE { t with accu := .block t.hp, hp := t.hp + BitVec.ofNat 18 (n / 4 + 1 + 1), heap := lay t.heap t.hp (n / 4 + 1 + 1) (strCell n) }) := by
  intro m
  induction m with
  | zero =>
    intro i hi r hr
    obtain rfl : i = n / 4 + 1 := by omega
    have c : ((BitVec.ofNat 16 (n / 4 + 1)).setWidth 32 = BitVec.ofNat 32 (n / 4 + 1)) = True := by
      refine eq_true (BitVec.eq_of_toNat_eq ?_); simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
    rw [hr]; simp only [strF, rep]
    refine Reach.step rfl ?_
    norm; simp only [c, if_true]
    finish
    · exact done_accu _
    · exact done_hp _ _
  | succ m ih =>
    intro i hi r hr
    have c : ((BitVec.ofNat 16 i).setWidth 32 = BitVec.ofNat 32 (n / 4 + 1)) = False := by
      refine eq_false fun e => ?_
      have := congrArg BitVec.toNat e; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this; omega
    have l : ((BitVec.ofNat 16 i).setWidth 32 = BitVec.ofNat 32 (n / 4 + 1) - 1#32) = (i = n / 4) := by
      apply propext; constructor
      · intro e; have := congrArg BitVec.toNat e; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_sub] at this; omega
      · intro e; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_sub]; omega
    refine Reach.step (by rw [hr]; rfl) ?_
    refine ih (i + 1) (by omega) _ ?_
    rw [hr]; simp only [strF, rep]
    have hv : (if i = n / 4 then ((((4#32 * BitVec.ofNat 32 (n / 4 + 1) - 1#32).setWidth 8 - (BitVec.ofNat 36 n).setWidth 8) ++ 0#24 : BitVec 32).setWidth 36 : W) else 0#36) = encCell (strCell n (i + 1)) := by
      unfold strCell blankCell; rw [if_neg (Nat.succ_ne_zero i), Nat.add_sub_cancel]
      by_cases h : i = n / 4
      · rw [if_pos h, if_pos h]; unfold encCell; congr 2
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_sub, BitVec.toNat_mul]; omega
      · rw [if_neg h, if_neg h]; rfl
    have hw : write (fun a => encCell (lay t.heap t.hp (i + 1) (strCell n) a)) ((t.hp.setWidth 32).setWidth 18 + 1#18 + (BitVec.ofNat 16 i).setWidth 18) (encCell (strCell n (i + 1))) =
        fun a => encCell (lay t.heap t.hp (i + 1 + 1) (strCell n) a) := by
      rw [write_cell, lay_succ _ _ (i + 1) _ (by omega)]
      rw [show (t.hp.setWidth 32).setWidth 18 + 1#18 + (BitVec.ofNat 16 i).setWidth 18 = t.hp + BitVec.ofNat 18 (i + 1) from by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; have := t.hp.isLt; omega]
    have hi' : BitVec.ofNat 16 i + 1#16 = BitVec.ofNat 16 (i + 1) := by rw [BitVec.ofNat_add]
    norm; simp only [c, if_false, l, hv, hw, hi']

/-- What S_EXEC makes of the length: whether it is too long (or negative), and how many words there will be. -/
theorem len_big (n : BitVec 31) : (262139#32 < Int_val (enc (.int n))) = ¬ n.toNat < 262140 := by
  rw [Int_val_enc, BitVec.lt_def, BitVec.toNat_signExtend, BitVec.msb_eq_decide]
  have := n.isLt
  apply propext
  by_cases h : 2 ^ (31 - 1) ≤ n.toNat
  · simp only [h, decide_true, if_true, BitVec.toNat_ofNat, BitVec.toNat_setWidth]; omega
  · simp only [h, decide_false, Bool.false_eq_true, if_false, BitVec.toNat_ofNat, BitVec.toNat_setWidth]; omega
theorem len_not {n : BitVec 31} (h : n.toNat < 262140) : ¬ 262139#32 < Int_val (enc (.int n)) := by rw [len_big]; simpa using h
theorem len_too {n : BitVec 31} (h : ¬ n.toNat < 262140) : 262139#32 < Int_val (enc (.int n)) := by rw [len_big]; exact h
theorem len_val {n : BitVec 31} (h : n.toNat < 262140) : Int_val (enc (.int n)) = BitVec.ofNat 32 n.toNat := by
  rw [Int_val_enc]; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_signExtend, if_neg (by rw [BitVec.msb_eq_decide]; simp; omega)]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
theorem len_words {n : Nat} (h : n < 262140) : BitVec.ofNat 32 n >>> 2 = BitVec.ofNat 32 (n / 4) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; omega
theorem create_need {s : Spec} {j : Rtl} {n : BitVec 31} (hp : code (s.pc + 1) = 82) (ha : s.accu = .int n) (h : n.toNat < 262140) :
    (alloc_need (atExec code s .ccall1 j)).toNat = n.toNat / 4 + 2 := by
  show (if code (s.pc + 1) = 82 then if 262139#32 < Int_val (enc s.accu) then (0 : BitVec 32) else (Int_val (enc s.accu) >>> 2) + 2 else 0).toNat = _
  rw [if_pos hp, ha, if_neg (len_not h), len_val h, len_words h, BitVec.toNat_add]
  simp only [BitVec.toNat_ofNat, show (2 : BitVec 32).toNat = 2 from rfl]; omega

theorem create_bytes_ok (s : Spec) (j : Rtl) (hp : code (s.pc + 1) = 82) : Does code size none s (atExec code s .ccall1 j) (exec code s .ccall1) := by
  have n1 : ¬ (code (s.pc + 1) = 278 ∨ code (s.pc + 1) = 247) := by rw [hp]; decide
  simp only [exec, if_neg n1, if_pos hp]
  split
  case h_2 => trivial
  rename_i n ha
  have hex : step (atExec code s .ccall1 j) = exec_arm (atExec code s .ccall1 j) := rfl
  by_cases c : n.toNat < 262140
  · rw [if_pos c]
    have needN := create_need (code := code) (s := s) (j := j) hp ha c
    unfold Spec.alloc
    rw [if_neg (by omega)]
    split
    · rename_i full
      have full : s.hp.toNat + (n.toNat / 4 + 1) + 1 > s.limit.toNat := full
      refine ⟨1, (fun k e => by cases e), Reach.step rfl (.here ?_)⟩
      rw [hex, need_true rfl (by omega) (by rw [needN]; show s.limit.toNat < s.hp.toNat + _; omega) (by omega)]
      exact ⟨s.pc + 2, .intro rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl⟩
    · rename_i room
      have room : ¬ s.hp.toNat + (n.toNat / 4 + 1) + 1 > s.limit.toNat := room
      have e : step (atExec code s .ccall1 j) = exec_body (atExec code s .ccall1 j) := by
        rw [hex]; exact need_false (by rw [needN]; show s.hp.toNat + _ ≤ s.limit.toNat; omega)
      refine ⟨n.toNat / 4 + 1 + 1 + 1, (fun k e => by cases e), Reach.step rfl ?_⟩
      rw [e]
      have := str_loop (code := code) (size := size) { s with pc := s.pc + 2 } n.toNat c (n.toNat / 4 + 1) 0 (by omega) (exec_body (atExec code s .ccall1 j)) (by
        have hw : write (fun a => encCell (s.heap a)) s.hp (Make_header (BitVec.ofNat 32 (n.toNat / 4 + 1)) 252#32) = fun a => encCell (lay s.heap s.hp (0 + 1) (strCell n.toNat) a) := by
          have : (BitVec.ofNat 32 (n.toNat / 4 + 1)).setWidth 16 = BitVec.ofNat 16 (n.toNat / 4 + 1) := by bv_omega
          rw [Make_header_eq, write_cell, lay_one, this]; rfl
        have hs : (BitVec.ofNat 32 n.toNat).signExtend 36 = BitVec.ofNat 36 n.toNat := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_signExtend, if_neg (by rw [BitVec.msb_eq_decide]; simp; omega)]
          simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
        have ho : BitVec.ofNat 32 (n.toNat / 4) + 1#32 = BitVec.ofNat 32 (n.toNat / 4 + 1) := by rw [BitVec.ofNat_add]
        simp only [BitVec.ofNat_eq_ofNat] at hp n1
        norm; simp only [if_neg n1, if_pos hp, ha, if_neg (len_not c)]
        simp only [len_val c, len_words c, hw, hs, ho, strF, rep]
        first | done | rfl)
      refine Eq.mp ?_ this; congr 1
  · rw [if_neg c]
    have need0 : (alloc_need (atExec code s .ccall1 j) != 0#32) = false := by
      show ((if code (s.pc + 1) = 82 then if 262139#32 < Int_val (enc s.accu) then (0 : BitVec 32) else (Int_val (enc s.accu) >>> 2) + 2 else 0) != 0#32) = false
      rw [if_pos hp, ha, if_pos (len_too c)]; decide
    refine Does.weaken (k := 7 + 1) (.step rfl ?_)
    have e : step (atExec code s .ccall1 j) = exec_body (atExec code s .ccall1 j) := by
      rw [hex]; unfold exec_arm; rw [show (0 : BitVec 32) = 0#32 from rfl, need0]; simp only [Bool.and_false, Bool.false_and, Bool.false_eq_true, if_false]
    rw [e]
    simp only [BitVec.ofNat_eq_ofNat] at hp n1
    norm; simp only [if_neg n1, if_pos hp, ha, if_pos (len_too c)]
    refine bound_from (b := some 7) { s with pc := s.pc + 2 } _ (At.intro rfl rfl rfl ?_ rfl rfl rfl rfl rfl rfl rfl rfl rfl) (fun k e => by cases e; omega)
    exact (congrArg enc ha).symm

theorem ccall1_ok (s : Spec) (j : Rtl) : Does code size none s (atExec code s .ccall1 j) (exec code s .ccall1) := by
  by_cases h1 : code (s.pc + 1) = 278 ∨ code (s.pc + 1) = 247
  · exact (string_length_ok s j h1).weaken
  by_cases h2 : code (s.pc + 1) = 82
  · exact create_bytes_ok s j h2
  by_cases h3 : code (s.pc + 1) = 356
  · simp only [exec, if_neg h1, if_neg h2, if_pos h3]
    simp only [BitVec.ofNat_eq_ofNat] at h1 h2 h3
    refine Does.weaken (k := 35) (.next 1 (by omega) ?_)
    refine Reach.step rfl ?_
    norm; simp only [if_neg h1, if_neg h2, if_pos h3, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, if_false]
    finish
  · simp only [exec, if_neg h1, if_neg h2, if_neg h3]; trivial

end Vm
