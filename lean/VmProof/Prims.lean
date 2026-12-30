import VmProof.Closures
/-
The C primitives that the machine does itself: lengths, elements of arrays and bytes of strings, with their bounds; new arrays; string equality.
-/
namespace Vm
set_option linter.unusedSimpArgs false
variable {code : Code} {size : Nat}

/-- From S_BOUND_ERROR: the exception made at reset is raised. -/
theorem bound_from (s : Spec) (r : Rtl) (h : At .BOUND_ERROR s r) {b : Option Nat} (hb : ∀ k, b = some k → 7 ≤ k) {s0 : Spec} :
    Does code size b s0 r (Spec.raise { s with accu := s.globals boundExn }) := by
  obtain ⟨j, rfl⟩ := h
  have go : Does code size (some (5 + 1 + 1)) s0 { rep s j with state := .BOUND_ERROR, rd_phase := false } (Spec.raise { s with accu := s.globals boundExn }) := by
    refine .step rfl (.step rfl ?_)
    norm
    exact raise_from (b := some 5) { s with accu := s.globals boundExn } _ (At.intro rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) (fun k e => by cases e; omega)
  cases b with
  | none => exact go.weaken
  | some k => exact go.mono (hb k rfl)

theorem sext_twice (i : BitVec 31) : (i.signExtend 32).signExtend 36 = i.signExtend 36 := by
  apply BitVec.eq_of_toInt_eq; rw [BitVec.toInt_signExtend_of_le (by omega), BitVec.toInt_signExtend_of_le (by omega), BitVec.toInt_signExtend_of_le (by omega)]
theorem idx_le (n : BitVec 16) (i : BitVec 31) : (n.setWidth 36 ≤ ((i.signExtend 32).signExtend 36)) = ¬ i.toNat < n.toNat := by
  rw [BitVec.le_def, BitVec.toNat_setWidth]
  have h1 := n.isLt; have h2 := i.isLt
  have e : ((i.signExtend 32).signExtend 36).toNat = if i.msb then i.toNat + (2 ^ 36 - 2 ^ 31) else i.toNat := by
    rw [sext_twice, BitVec.toNat_signExtend]
    split
    · simp only [BitVec.toNat_setWidth]; omega
    · simp only [BitVec.toNat_setWidth]; omega
  rw [e, BitVec.msb_eq_decide]
  apply propext
  by_cases h : 2 ^ (31 - 1) ≤ i.toNat
  · simp only [h, decide_true, if_true]; omega
  · simp only [h, decide_false, Bool.false_eq_true, if_false]; omega
theorem idx18 (i : BitVec 31) : ((i.signExtend 32).signExtend 36).setWidth 18 = i.setWidth 18 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [sext_twice]
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend, hk, show k < 31 by omega, show k < 36 by omega, decide_true, Bool.true_and, if_true]

theorem size_long (n : BitVec 16) : ((n.setWidth 36 <<< 1) ||| 1#36 : W) = enc (.int (n.setWidth 31)) := by
  rw [enc]; congr 2

theorem vectlength_ok (s : Spec) (j : Rtl) : Does code size (some 35) s (atExec code s .vectlength j) (exec code s .vectlength) := by
  simp only [exec]
  split
  · rename_i a ha
    split
    · rename_i n t hh
      fixed 4
      show ((hdr_size (encCell (s.heap (Heap_index_of_ptr (enc s.accu))))).setWidth 36 <<< 1) ||| 1 = _
      rw [ha, Heap_index_enc, hh, hdr_size_enc]; exact size_long n
    · trivial
  · trivial

/-! ### Elements of arrays -/

theorem header_at {s : Spec} {a : BitVec 18} {n : BitVec 16} {t : BitVec 8} (ha : s.accu = .block a) (hh : s.heap a = .hdr n t) :
    hdr_size (encCell (s.heap (Heap_index_of_ptr (enc s.accu)))) = n := by rw [ha, Heap_index_enc, hh, hdr_size_enc]

theorem array_get_ok (s : Spec) (j : Rtl) (hp : code (s.pc + 1) = 13 ∨ code (s.pc + 1) = 12) : Does code size (some 35) s (atExec code s .ccall2 j) (exec code s .ccall2) := by
  have n2 : ¬ code (s.pc + 1) = 241 := by rcases hp with h | h <;> rw [h] <;> decide
  simp only [exec, if_pos hp]
  simp only [BitVec.ofNat_eq_ofNat] at hp n2
  split
  · rename_i a i ha hi
    split
    · rename_i n t hh
      have e1 := header_at ha hh
      have e2 : (Int_val (enc (s.stack s.sp))).signExtend 36 = (i.signExtend 32).signExtend 36 := by rw [hi, Int_val_enc]
      by_cases c : i.toNat < n.toNat
      · rw [if_pos c]
        split
        · rename_i v hv
          refine .next 8 (by omega) ?_
          refine Reach.step rfl ?_
          norm; simp only [if_neg n2, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, if_false]
          refine Reach.step rfl ?_
          norm; simp only [if_pos hp]
          cycs 2
          refine Reach.step rfl ?_
          norm; simp only [e1, e2, idx_le, c, not_true_eq_false, if_false]
          cycs 3
          finish
          show encCell (s.heap (Heap_index_of_ptr (enc s.accu) + 1 + _)) = _
          rw [ha, Heap_index_enc, idx18, hv]; rfl
        · trivial
      · rw [if_neg c]
        refine Does.mono (k := 7 + 1 + 1 + 1 + 1 + 1) (.step rfl ?_) (by omega)
        norm; simp only [if_neg n2, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, if_false]
        refine .step rfl ?_
        norm; simp only [if_pos hp]
        refine .step rfl (.step rfl (.step rfl ?_))
        norm; simp only [e1, e2, idx_le, c, not_false_eq_true, if_true]
        exact bound_from (b := some 7) { s with pc := s.pc + 2, sp := s.sp + 1 } _ (At.intro rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) (fun k e => by cases e; omega)
    · trivial
  · trivial

theorem array_set_ok (s : Spec) (j : Rtl) (hp : code (s.pc + 1) = 15 ∨ code (s.pc + 1) = 14) : Does code size (some 35) s (atExec code s .ccall3 j) (exec code s .ccall3) := by
  simp only [exec, if_pos hp]
  simp only [BitVec.ofNat_eq_ofNat] at hp
  split
  · rename_i a i ha hi
    split
    · rename_i n t hh
      have e1 := header_at ha hh
      have e2 : (Int_val (enc (s.stack s.sp))).signExtend 36 = (i.signExtend 32).signExtend 36 := by rw [hi, Int_val_enc]
      by_cases c : i.toNat < n.toNat
      · rw [if_pos c]
        split
        · rename_i v hv
          refine .next 6 (by omega) ?_
          norm; refine Reach.step rfl ?_
          norm; simp only [if_pos hp]
          refine Reach.step rfl ?_
          norm; simp only [if_pos hp]
          cycs 2
          refine Reach.step rfl ?_
          norm; simp only [e1, e2, idx_le, c, not_true_eq_false, if_false]
          cyc
          finish
          show write (fun a => encCell (s.heap a)) (Heap_index_of_ptr (enc s.accu) + _ + 1) (enc (s.stack (s.sp + 1))) = _
          rw [ha, Heap_index_enc, idx18, write_val, show a + i.setWidth 18 + 1 = a + 1 + i.setWidth 18 by bv_omega, lay_one]
          rfl
        · trivial
      · rw [if_neg c]
        refine Does.mono (k := 7 + 1 + 1 + 1 + 1 + 1) (.step rfl ?_) (by omega)
        norm; simp only [if_pos hp]
        refine .step rfl ?_
        norm; simp only [if_pos hp]
        refine .step rfl (.step rfl (.step rfl ?_))
        norm; simp only [e1, e2, idx_le, c, not_false_eq_true, if_true]
        exact bound_from (b := some 7) { s with pc := s.pc + 2 } _ (At.intro rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) (fun k e => by cases e; omega)
    · trivial
  · trivial

/-- GETVECTITEM: caml_array_get without the C call. -/
theorem getvect_ok (s : Spec) (j : Rtl) : Does code size (some 35) s (atExec code s .getvect j) (exec code s .getvect) := by
  simp only [exec]
  split
  · rename_i a i ha hi
    split
    · rename_i n t hh
      have e1 := header_at ha hh
      have e2 : (Int_val (enc (s.stack s.sp))).signExtend 36 = (i.signExtend 32).signExtend 36 := by rw [hi, Int_val_enc]
      by_cases c : i.toNat < n.toNat
      · rw [if_pos c]
        split
        · rename_i v hv
          refine .next 8 (by omega) ?_
          refine Reach.step rfl ?_
          norm
          refine Reach.step rfl ?_
          norm
          cycs 2
          refine Reach.step rfl ?_
          norm; simp only [e1, e2, idx_le, c, not_true_eq_false, if_false]
          cycs 3
          finish
          show encCell (s.heap (Heap_index_of_ptr (enc s.accu) + 1 + _)) = _
          rw [ha, Heap_index_enc, idx18, hv]; rfl
        · trivial
      · rw [if_neg c]
        refine Does.mono (k := 7 + 1 + 1 + 1 + 1 + 1) (.step rfl ?_) (by omega)
        norm
        refine .step rfl ?_
        norm
        refine .step rfl (.step rfl (.step rfl ?_))
        norm; simp only [e1, e2, idx_le, c, not_false_eq_true, if_true]
        exact bound_from (b := some 7) { s with pc := s.pc + 1, sp := s.sp + 1 } _ (At.intro rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) (fun k e => by cases e; omega)
    · trivial
  · trivial

/-- SETVECTITEM. -/
theorem setvect_ok (s : Spec) (j : Rtl) : Does code size (some 35) s (atExec code s .setvect j) (exec code s .setvect) := by
  simp only [exec]
  split
  · rename_i a i ha hi
    split
    · rename_i n t hh
      have e1 := header_at ha hh
      have e2 : (Int_val (enc (s.stack s.sp))).signExtend 36 = (i.signExtend 32).signExtend 36 := by rw [hi, Int_val_enc]
      by_cases c : i.toNat < n.toNat
      · rw [if_pos c]
        split
        · rename_i v hv
          refine .next 6 (by omega) ?_
          norm; refine Reach.step rfl ?_
          norm
          refine Reach.step rfl ?_
          norm
          cycs 2
          refine Reach.step rfl ?_
          norm; simp only [e1, e2, idx_le, c, not_true_eq_false, if_false]
          cyc
          finish
          show write (fun a => encCell (s.heap a)) (Heap_index_of_ptr (enc s.accu) + _ + 1) (enc (s.stack (s.sp + 1))) = _
          rw [ha, Heap_index_enc, idx18, write_val, show a + i.setWidth 18 + 1 = a + 1 + i.setWidth 18 by bv_omega, lay_one]
          rfl
        · trivial
      · rw [if_neg c]
        refine Does.mono (k := 7 + 1 + 1 + 1 + 1 + 1) (.step rfl ?_) (by omega)
        norm
        refine .step rfl ?_
        norm
        refine .step rfl (.step rfl (.step rfl ?_))
        norm; simp only [e1, e2, idx_le, c, not_false_eq_true, if_true]
        exact bound_from (b := some 7) { s with pc := s.pc + 1 } _ (At.intro rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) (fun k e => by cases e; omega)
    · trivial
  · trivial

/-! ### Strings -/

theorem raw_top (w : BitVec 32) : ((w.setWidth 36 : W).extractLsb' 24 8).toNat = (w >>> 24).toNat := by
  have := w.isLt
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega

theorem strlen_some {s : Spec} {a : BitVec 18} {m : Nat} (h : s.strlen a = some m) : ∃ n t w, s.heap a = .hdr n t ∧ s.heap (a + n.setWidth 18) = .raw w ∧ n.toNat ≠ 0 ∧
    (w >>> 24).toNat < 4 * n.toNat ∧ m = 4 * n.toNat - 1 - (w >>> 24).toNat := by
  unfold Spec.strlen at h
  split at h
  · rename_i n t e1
    split at h
    · rename_i w e2
      split at h
      · rename_i c; cases h
        exact ⟨n, t, w, e1, e2, fun e => c.1 (BitVec.eq_of_toNat_eq (by simpa using e)), c.2, rfl⟩
      · cases h
    · cases h
  · cases h

theorem string_length_ok (s : Spec) (j : Rtl) (hp : code (s.pc + 1) = 278 ∨ code (s.pc + 1) = 247) : Does code size (some 35) s (atExec code s .ccall1 j) (exec code s .ccall1) := by
  have n1 : ¬ code (s.pc + 1) = 82#32 := by rcases hp with h | h <;> rw [h] <;> decide
  simp only [exec, if_pos hp]
  simp only [BitVec.ofNat_eq_ofNat] at hp n1
  split
  · rename_i a ha
    split
    · rename_i m hm
      obtain ⟨n, t, w, h1, h2, h3, h4, rfl⟩ := strlen_some hm
      have e1 := header_at ha h1
      refine .next 5 (by omega) ?_
      refine Reach.step rfl ?_
      norm; simp only [if_neg n1, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, if_false, if_pos hp]
      cycs 4
      finish
      show Val_int (((hdr_size (encCell (s.heap (Heap_index_of_ptr (enc s.accu))))).setWidth 32 <<< 2) - 1 -
        ((encCell (s.heap (Heap_index_of_ptr (enc s.accu) + (hdr_size (encCell (s.heap (Heap_index_of_ptr (enc s.accu))))).setWidth 18))).extractLsb' 24 8).setWidth 32) = _
      rw [e1, ha, Heap_index_enc, h2, Val_int_eq]
      have q := raw_top w
      generalize hv : ((w.setWidth 36 : W).extractLsb' 24 8) = v at q
      show enc (.int (((n.setWidth 32 <<< 2) - 1 - ((w.setWidth 36 : W).extractLsb' 24 8).setWidth 32).setWidth 31)) = _
      rw [hv]; congr 2
      apply BitVec.eq_of_toNat_eq
      have := n.isLt; have := v.isLt; have : (1 : BitVec 32).toNat = 1 := rfl
      simp only [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
    · trivial
  · trivial

theorem byte_at (w : BitVec 32) (k : Nat) (_ : k < 4) : (((w.setWidth 36 : W) >>> (8 * k)).setWidth 8).setWidth 32 = ((w >>> (8 * k)).setWidth 8).setWidth 32 := by
  congr 1

/-- S_STRBOUND_LAST's test: the index is at least four times the words, less one, less the last byte.  A negative index is a large one. -/
theorem str_le {i : BitVec 31} {n : BitVec 16} {v : BitVec 8} {k : Nat} (e3 : v.toNat = k) (kn : k < 4 * n.toNat) :
    ((n.setWidth 36 <<< 2) - 1#36 - v.setWidth 36 ≤ (i.signExtend 32).signExtend 36) = ¬ i.toNat < 4 * n.toNat - 1 - k := by
  have b1 := n.isLt; have b2 := i.isLt; have b3 := v.isLt
  have e : ((i.signExtend 32).signExtend 36).toNat = if i.msb then i.toNat + (2 ^ 36 - 2 ^ 31) else i.toNat := by
    rw [sext_twice, BitVec.toNat_signExtend]
    split <;> simp only [BitVec.toNat_setWidth] <;> omega
  have e' : ((n.setWidth 36 <<< 2) - 1#36 - v.setWidth 36).toNat = 4 * n.toNat - 1 - v.toNat := by
    simp only [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
  rw [BitVec.le_def, e, e', BitVec.msb_eq_decide, e3]
  apply propext
  by_cases h : 2 ^ (31 - 1) ≤ i.toNat
  · simp only [h, decide_true, if_true]; omega
  · simp only [h, decide_false, Bool.false_eq_true, if_false]; omega

theorem string_get_ok (s : Spec) (j : Rtl) (hp : code (s.pc + 1) = 347 ∨ code (s.pc + 1) = 58) : Does code size (some 35) s (atExec code s .ccall2 j) (exec code s .ccall2) := by
  have n1 : ¬ (code (s.pc + 1) = 13 ∨ code (s.pc + 1) = 12) := by rcases hp with h | h <;> rw [h] <;> decide
  have n2 : ¬ code (s.pc + 1) = 241 := by rcases hp with h | h <;> rw [h] <;> decide
  simp only [exec, if_neg n1, if_neg n2, if_pos hp]
  simp only [BitVec.ofNat_eq_ofNat] at hp n1 n2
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
          norm; simp only [if_neg n2, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, if_false]
          refine Reach.step rfl ?_
          norm; simp only [if_neg n1, if_neg n2, if_pos hp]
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
        norm; simp only [if_neg n2, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, if_false]
        refine .step rfl ?_
        norm; simp only [if_neg n1, if_neg n2, if_pos hp]
        refine .step rfl (.step rfl (.step rfl (.step rfl ?_)))
        norm; simp only [e1, e2, le, c, not_false_eq_true, if_true]
        exact bound_from (b := some 7) { s with pc := s.pc + 2, sp := s.sp + 1 } _ (At.intro rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) (fun k e => by cases e; omega)
    · trivial
  · trivial

/-! ### New arrays -/

/-- The block, as far as it has been written: its header, then `v` again and again. -/
def vecCell (n : Nat) (v : Value) (i : Nat) : Cell := if i = 0 then .hdr (BitVec.ofNat 16 n) 0 else .val v

/-- S_MAKEVECT with `i` fields written. -/
def vecF (t : Spec) (n : Nat) (v : Value) (i : Nat) (j : Rtl) : Rtl :=
  { rep { t with heap := lay t.heap t.hp (i + 1) (vecCell n v) } j with
    state := .MAKEVECT, rd_phase := false, alloc_base := t.hp.setWidth 32, alloc_wosize := BitVec.ofNat 32 n, alloc_i := BitVec.ofNat 16 i, vec_init := enc v }

theorem vec_loop (t : Spec) (n : Nat) (v : Value) (hn : n < 65536) : ∀ m i, i + m = n → ∀ r, r = vecF t n v i r →
    Reach code size (m + 1) r (At .DONE { t with accu := .block t.hp, hp := t.hp + BitVec.ofNat 18 (n + 1), heap := lay t.heap t.hp (n + 1) (vecCell n v) }) := by
  intro m
  induction m with
  | zero =>
    intro i hi r hr
    obtain rfl : i = n := by omega
    have c : ((BitVec.ofNat 16 i).setWidth 32 = BitVec.ofNat 32 i) = True := by
      refine eq_true (BitVec.eq_of_toNat_eq ?_); simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
    rw [hr]; simp only [vecF, rep]
    refine Reach.step rfl ?_
    norm; simp only [c, if_true]
    finish
    · exact done_accu _
    · exact done_hp _ _
  | succ m ih =>
    intro i hi r hr
    have c : ((BitVec.ofNat 16 i).setWidth 32 = BitVec.ofNat 32 n) = False := by
      refine eq_false fun e => ?_
      have := congrArg BitVec.toNat e; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this; omega
    refine Reach.step (by rw [hr]; rfl) ?_
    refine ih (i + 1) (by omega) _ ?_
    rw [hr]; simp only [vecF, rep]
    have hw : write (fun a => encCell (lay t.heap t.hp (i + 1) (vecCell n v) a)) ((t.hp.setWidth 32).setWidth 18 + 1#18 + (BitVec.ofNat 16 i).setWidth 18) (enc v) =
        fun a => encCell (lay t.heap t.hp (i + 1 + 1) (vecCell n v) a) := by
      rw [show enc v = encCell (vecCell n v (i + 1)) by simp only [vecCell, if_neg (Nat.succ_ne_zero i)]; rfl, write_cell, lay_succ _ _ (i + 1) _ (by omega)]
      rw [show (t.hp.setWidth 32).setWidth 18 + 1#18 + (BitVec.ofNat 16 i).setWidth 18 = t.hp + BitVec.ofNat 18 (i + 1) from by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; have := t.hp.isLt; omega]
    have hi' : BitVec.ofNat 16 i + 1#16 = BitVec.ofNat 16 (i + 1) := by rw [BitVec.ofNat_add]
    norm; simp only [c, if_false, hw, hi']

theorem make_vect_ok (s : Spec) (j : Rtl) (hp : code (s.pc + 1) = 241) : Does code size none s (atExec code s .ccall2 j) (exec code s .ccall2) := by
  have n1 : ¬ (code (s.pc + 1) = 13 ∨ code (s.pc + 1) = 12) := by rw [hp]; decide
  simp only [exec, if_neg n1, if_pos hp]
  simp only [BitVec.ofNat_eq_ofNat] at hp n1
  split
  case h_2 => trivial
  rename_i n ha
  have hv : Int_val (enc s.accu) = n.signExtend 32 := by rw [ha, Int_val_enc]
  have hs : (n.signExtend 32).toNat = if n.msb then n.toNat + 2 ^ 31 else n.toNat := by
    rw [BitVec.toNat_signExtend]; have := n.isLt
    split <;> simp only [BitVec.toNat_setWidth] <;> omega
  have big : (65535#32 < Int_val (enc s.accu)) = ¬ n.toNat < 65536 := by
    rw [hv, BitVec.lt_def, hs, BitVec.msb_eq_decide]
    apply propext
    by_cases h : 2 ^ (31 - 1) ≤ n.toNat
    · simp only [h, decide_true, if_true, BitVec.toNat_ofNat]; omega
    · simp only [h, decide_false, Bool.false_eq_true, if_false, BitVec.toNat_ofNat]; omega
  have hex : step (atExec code s .ccall2 j) = exec_arm (atExec code s .ccall2 j) := rfl
  by_cases c : n.toNat < 65536
  · rw [if_pos c]
    have hn : Int_val (enc s.accu) = BitVec.ofNat 32 n.toNat := by
      rw [hv]; apply BitVec.eq_of_toNat_eq
      rw [hs, if_neg (by rw [BitVec.msb_eq_decide]; simp; omega), BitVec.toNat_ofNat]; omega
    have need : alloc_need (atExec code s .ccall2 j) = BitVec.ofNat 32 (n.toNat + 1) := by
      norm; simp only [hp, big, c, not_true_eq_false, if_true, if_false]; rw [hn, BitVec.ofNat_add]
    have needN : (alloc_need (atExec code s .ccall2 j)).toNat = n.toNat + 1 := by rw [need, BitVec.toNat_ofNat]; omega
    unfold Spec.alloc
    rw [if_neg (by omega)]
    split
    · rename_i full
      refine ⟨1, (fun k e => by cases e), Reach.step rfl (.here ?_)⟩
      rw [hex, need_true rfl (by omega) (by rw [needN]; exact full) (by omega)]
      exact ⟨s.pc + 2, .intro rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl⟩
    · rename_i room
      have go : ∀ {o : Outcome}, Does code size none s (step (exec_body (atExec code s .ccall2 j))) o → Does code size none s (atExec code s .ccall2 j) o := by
        intro o h
        have e : step (atExec code s .ccall2 j) = exec_body (atExec code s .ccall2 j) := by
          rw [hex]; exact need_false (by rw [needN]; show s.hp.toNat + _ ≤ s.limit.toNat; have room : ¬ s.hp.toNat + n.toNat + 1 > s.limit.toNat := room; omega)
        have one : ∀ {r : Rtl} {o : Outcome}, quiet r = true → Does code size none s (step r) o → Does code size none s r o := by
          intro r o q h
          cases o with
          | stuck => trivial
          | next _ => obtain ⟨m, _, h⟩ := h; exact ⟨m + 1, (fun k e => by cases e), .step q h⟩
          | uncaught _ => obtain ⟨m, _, h⟩ := h; exact ⟨m + 1, (fun k e => by cases e), .step q h⟩
          | heapFull => obtain ⟨m, _, h⟩ := h; exact ⟨m + 1, (fun k e => by cases e), .step q h⟩
        refine one rfl ?_
        rw [e]; exact one rfl h
      refine go ?_
      have e2 : step (exec_body (atExec code s .ccall2 j)) = exec_body (exec_body (atExec code s .ccall2 j)) := by
        have e : step (exec_body (atExec code s .ccall2 j)) = exec_arm (exec_body (atExec code s .ccall2 j)) := rfl
        rw [e]; generalize hy : exec_body (atExec code s .ccall2 j) = y
        have : y.rd_phase = true := by rw [← hy]; rfl
        unfold exec_arm
        rw [this]; rfl
      rw [e2]
      by_cases z : n.toNat = 0
      · have z' : Int_val (enc s.accu) = 0#32 := by rw [hn, z]
        let t : Spec := { s with pc := s.pc + 2, sp := s.sp + 1 }
        have ok : (atomPlan 0 j).Ok :=
          { size := by simp [atomPlan], pre := Nat.zero_le _, nf := by simp [atomPlan], recPre := fun h => absurd rfl h, accu := fun h => by cases h }
        have fl : Fields code t (atomPlan 0 j) (fun _ => .val (s.stack s.sp)) :=
          { item := fun i _ h => by simp [atomPlan] at h
            pre := fun _ i h => by simp [atomPlan] at h
            recHdr := fun h => absurd rfl h, recCode := fun h => absurd rfl h, recInfo := fun h => absurd rfl h }
        have hb := build_ok (code := code) (size := size) t (atomPlan 0 j) _ ok fl (exec_body (exec_body (atExec code s .ccall2 j))) (by
          norm; simp only [if_neg n1, if_pos hp, z', BitVec.not_lt_zero, if_false, if_true, hdrF, atomPlan, Plan.regs, rep, t]; first | done | rfl)
        obtain ⟨m, hm⟩ : ∃ m, Reach code size m (exec_body (exec_body (atExec code s .ccall2 j))) (At .DONE (built t (atomPlan 0 j) (fun _ => .val (s.stack s.sp)) t.sp)) := by
          refine ⟨_, hb.trans (n := 1) fun r' ⟨pc, h1, h2⟩ => ?_⟩
          have := plain_done (code := code) (size := size) s t _ ok rfl rfl rfl _ pc r' (h1 rfl) h2
          simp only [atomPlan, Nat.sub_zero, Bool.false_eq_true, if_false, BitVec.ofNat_eq_ofNat, BitVec.add_zero] at this
          obtain ⟨m, h3, h4⟩ := this
          exact h4.mono (h3 1 rfl)
        refine ⟨m, (fun k e => by cases e), ?_⟩
        rw [z]; exact hm
      · have z' : ¬ Int_val (enc s.accu) = 0#32 := fun e => z (by rw [hn] at e; have := congrArg BitVec.toNat e; simp only [BitVec.toNat_ofNat] at this; omega)
        refine ⟨n.toNat + 1, (fun k e => by cases e), ?_⟩
        have := vec_loop (code := code) (size := size) { s with pc := s.pc + 2, sp := s.sp + 1 } n.toNat (s.stack s.sp) c n.toNat 0 (by omega) (exec_body (exec_body (atExec code s .ccall2 j))) (by
          have hw : write (fun a => encCell (s.heap a)) s.hp (Make_header (BitVec.ofNat 32 n.toNat) 0#32) = fun a => encCell (lay s.heap s.hp (0 + 1) (vecCell n.toNat (s.stack s.sp)) a) := by
            have : (BitVec.ofNat 32 n.toNat).setWidth 16 = BitVec.ofNat 16 n.toNat := by bv_omega
            rw [Make_header_eq, write_cell, lay_one, this]; rfl
          norm; simp only [if_neg n1, if_pos hp, big, c, not_true_eq_false, if_neg z', if_false]
          simp only [hn, hw, vecF, rep]
          first | done | rfl)
        refine Eq.mp ?_ this; congr 1
  · rw [if_neg c]
    have need0 : (alloc_need (atExec code s .ccall2 j) != 0#32) = false := by
      norm; simp only [hp, big, c, not_false_eq_true, if_true]; decide
    refine Does.weaken (k := 7 + 1 + 1) (.step rfl ?_)
    have e : step (atExec code s .ccall2 j) = exec_body (atExec code s .ccall2 j) := by
      rw [hex]; unfold exec_arm; rw [show (0 : BitVec 32) = 0#32 from rfl, need0]; simp only [Bool.and_false, Bool.false_and, Bool.false_eq_true, if_false]
    rw [e]
    refine .step rfl ?_
    norm; simp only [if_neg n1, if_pos hp, big, c, not_false_eq_true, if_true]
    exact bound_from (b := some 7) { s with pc := s.pc + 2, sp := s.sp + 1 } _ (At.intro rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) (fun k e => by cases e; omega)

/-! ### Equality of strings -/

theorem raw_cell {c : Cell} (h : c.isRaw = true) : ∃ w, c = .raw w := by cases c <;> first | exact ⟨_, rfl⟩ | cases h
theorem raw_eq {c d : Cell} (hc : c.isRaw = true) (hd : d.isRaw = true) : (encCell c = encCell d) = (c = d) := by
  obtain ⟨v, rfl⟩ := raw_cell hc; obtain ⟨w, rfl⟩ := raw_cell hd
  refine propext ⟨fun h => ?_, fun h => by rw [h]⟩
  have := congrArg (·.setWidth 32) h
  simp only [encCell, BitVec.setWidth_setWidth_of_le _ (show 32 ≤ 36 by omega), BitVec.setWidth_eq] at this
  rw [this]

/-- S_STREQ_WORD at word `i`. -/
def eqF (t : Spec) (a b : BitVec 18) (n : Nat) (g : Bool) (i : Nat) (j : Rtl) : Rtl :=
  { rep t j with state := .STREQ_WORD, rd_phase := false, temp_heap_addr := a, str2_addr := b, alloc_wosize := BitVec.ofNat 32 n, alloc_i := BitVec.ofNat 16 i, streq_negate := g }

theorem eq_loop (t : Spec) (a b : BitVec 18) (n : Nat) (g : Bool) (hn : n < 65536)
    (raw : ∀ i, i < n → (t.heap (a + 1#18 + BitVec.ofNat 18 i)).isRaw = true ∧ (t.heap (b + 1#18 + BitVec.ofNat 18 i)).isRaw = true) :
    ∀ m i, i + m = n → (∀ k, k < i → t.heap (a + 1#18 + BitVec.ofNat 18 k) = t.heap (b + 1#18 + BitVec.ofNat 18 k)) → ∀ r, r = eqF t a b n g i r →
    Reach code size (2 * m + 1) r (At .DONE { t with accu := bool (g ^^ (List.range n).all fun i => t.heap (a + 1#18 + BitVec.ofNat 18 i) = t.heap (b + 1#18 + BitVec.ofNat 18 i)) }) := by
  intro m
  induction m with
  | zero =>
    intro i hi he r hr
    obtain rfl : i = n := by omega
    have c : ((BitVec.ofNat 16 i).setWidth 32 = BitVec.ofNat 32 i) = True := by
      refine eq_true (BitVec.eq_of_toNat_eq ?_); simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
    have all : (List.range i).all (fun i => decide (t.heap (a + 1#18 + BitVec.ofNat 18 i) = t.heap (b + 1#18 + BitVec.ofNat 18 i))) = true := by
      rw [List.all_eq_true]; intro k hk; exact decide_eq_true (he k (List.mem_range.1 hk))
    rw [hr]; simp only [eqF, rep]
    refine Reach.step rfl ?_
    norm; simp only [c, if_true]
    finish
    show ite' _ = enc (bool (g ^^ _))
    rw [all, ite'_eq]; congr 2; cases g <;> rfl
  | succ m ih =>
    intro i hi he r hr
    have c : ((BitVec.ofNat 16 i).setWidth 32 = BitVec.ofNat 32 n) = False := by
      refine eq_false fun e => ?_
      have := congrArg BitVec.toNat e; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this; omega
    have w : (BitVec.ofNat 16 i).setWidth 18 = BitVec.ofNat 18 i := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
    obtain ⟨r1, r2⟩ := raw i (by omega)
    have req := raw_eq r1 r2
    have q0 : quiet r = true := by rw [hr]; rfl
    have s1 : step r = { eqF t a b n g i r with
        hm_rd_a := encCell (t.heap (a + 1#18 + BitVec.ofNat 18 i)), gc := { r.gc with hm_rd_b := encCell (t.heap (b + 1#18 + BitVec.ofNat 18 i)) }, rd_phase := true } := by
      rw [hr]; simp only [eqF, rep]; norm; simp only [c, if_false, w]
    refine Reach.mono (m := (2 * m + 1) + 1 + 1) (.step q0 ?_) (by omega)
    rw [s1]
    by_cases e : t.heap (a + 1#18 + BitVec.ofNat 18 i) = t.heap (b + 1#18 + BitVec.ofNat 18 i)
    · refine .step rfl ?_
      refine ih (i + 1) (by omega) (fun k hk => ?_) _ ?_
      · by_cases h : k = i
        · rw [h]; exact e
        · exact he k (by omega)
      · have hi' : BitVec.ofNat 16 i + 1#16 = BitVec.ofNat 16 (i + 1) := by rw [BitVec.ofNat_add]
        simp only [eqF, rep]; norm; simp only [c, if_false, req, e, not_true_eq_false, hi']
    · have all : (List.range n).all (fun i => decide (t.heap (a + 1#18 + BitVec.ofNat 18 i) = t.heap (b + 1#18 + BitVec.ofNat 18 i))) = false := by
        rw [Bool.eq_false_iff]; intro h; rw [List.all_eq_true] at h
        exact e (of_decide_eq_true (h i (List.mem_range.2 (by omega))))
      refine Reach.mono (m := 0 + 1) (.step rfl ?_) (by omega)
      simp only [eqF, rep]; norm; simp only [c, if_false, req, e, not_false_eq_true, if_true]
      finish
      show ite' _ = enc (bool (g ^^ _))
      rw [all, ite'_eq]; congr 2; cases g <;> rfl

theorem string_equal_ok (s : Spec) (j : Rtl) (hp : code (s.pc + 1) = 346 ∨ code (s.pc + 1) = 355) : Does code size none s (atExec code s .ccall2 j) (exec code s .ccall2) := by
  have n1 : ¬ (code (s.pc + 1) = 13 ∨ code (s.pc + 1) = 12) := by rcases hp with h | h <;> rw [h] <;> decide
  have n2 : ¬ code (s.pc + 1) = 241 := by rcases hp with h | h <;> rw [h] <;> decide
  have n3 : ¬ (code (s.pc + 1) = 347 ∨ code (s.pc + 1) = 58) := by rcases hp with h | h <;> rw [h] <;> decide
  simp only [exec, if_neg n1, if_neg n2, if_neg n3, if_pos hp]
  simp only [BitVec.ofNat_eq_ofNat] at hp n1 n2 n3
  have hg : (code (s.pc + 1#24) == 355#32) = decide (code (s.pc + 1#24) = 355#32) := by by_cases h : code (s.pc + 1#24) = 355#32 <;> simp [h]
  split
  case h_2 => trivial
  rename_i a b ha hb
  split
  case h_2 => trivial
  rename_i n t m u h1 h2
  have e1 := header_at ha h1
  have e2 : hdr_size (encCell (s.heap (Heap_index_of_ptr (enc (s.stack s.sp))))) = m := by rw [hb, Heap_index_enc, h2, hdr_size_enc]
  by_cases c : n = m
  · subst c
    rw [if_neg (by simp)]
    split
    case isFalse => trivial
    rename_i raw
    rw [List.all_eq_true] at raw
    refine Does.loop (2 * n.toNat + 1 + 1 + 1 + 1 + 1) (.step rfl ?_)
    norm; simp only [if_neg n2, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, if_false]
    refine .step rfl ?_
    norm; simp only [if_neg n1, if_neg n2, if_neg n3, if_pos hp]
    refine .step rfl (.step rfl ?_)
    norm; simp only [e1, e2, not_true_eq_false, if_false]
    refine eq_loop { s with pc := s.pc + 2, sp := s.sp + 1 } a b n.toNat _ n.isLt (fun i hi => ?_) n.toNat 0 (by omega) (fun k h => by omega) _ ?_
    · have := raw i (List.mem_range.2 hi); simpa using this
    · have w : n.setWidth 32 = BitVec.ofNat 32 n.toNat := by
        apply BitVec.eq_of_toNat_eq; have := n.isLt; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      have a' : Heap_index_of_ptr (enc s.accu) = a := by rw [ha, Heap_index_enc]
      have b' : Heap_index_of_ptr (enc (s.stack s.sp)) = b := by rw [hb, Heap_index_enc]
      simp only [eqF, rep, a', b', w, hg]
      first | done | rfl
  · rw [if_pos (by simpa using c)]
    refine Does.loop 4 ?_
    refine .step rfl ?_
    norm; simp only [if_neg n2, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, if_false]
    refine .step rfl ?_
    norm; simp only [if_neg n1, if_neg n2, if_neg n3, if_pos hp]
    refine .step rfl (.step rfl ?_)
    norm; simp only [e1, e2, c, not_false_eq_true, if_true]
    finish
    show ite' _ = _
    rw [ite'_eq, hg]

theorem ccall2_ok (s : Spec) (j : Rtl) : Does code size none s (atExec code s .ccall2 j) (exec code s .ccall2) := by
  by_cases h1 : code (s.pc + 1) = 13 ∨ code (s.pc + 1) = 12
  · exact (array_get_ok s j h1).weaken
  by_cases h2 : code (s.pc + 1) = 241
  · exact make_vect_ok s j h2
  by_cases h3 : code (s.pc + 1) = 347 ∨ code (s.pc + 1) = 58
  · exact (string_get_ok s j h3).weaken
  by_cases h4 : code (s.pc + 1) = 346 ∨ code (s.pc + 1) = 355
  · exact string_equal_ok s j h4
  · simp only [exec, if_neg h1, if_neg h2, if_neg h3, if_neg h4]; trivial

end Vm
