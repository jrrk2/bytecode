import VmProof.Follow
/-
The whole collection: roots, scan, self-check, swap.
-/
namespace Vm
set_option linter.unusedSimpArgs false
variable {code : Code} {size : Nat} {s : Spec} {f : Half} {to_ : Nat} {B : List Nat}

/-- States that never look at the fetch unit. -/
def St.alone : St → Bool
  | .FETCH | .DECIDE_IMM | .FETCH_IMM | .SWITCH_JUMP | .ALLOC_FIELD | .GC_DONE => false
  | _ => true

theorem quiet_of {r : Rtl} {st : St} (h : r.state = st) (hq : st.alone = true) : quiet r = true := by
  cases st <;> first | (exact absurd hq (by decide)) | simp only [quiet, h]

theorem has_of_points {g : Gc} {v : Value} (hf : g.from_lo = BitVec.ofNat 19 f.lo) (hs : g.semi = BitVec.ofNat 19 f.semi) (ht : f.lo + f.semi < 2 ^ 18) :
    (points_to_from g (enc v) = true ∧ ∃ b, v = .block b ∧ f.has b) ∨ (points_to_from g (enc v) = false ∧ ∀ b, v = .block b → ¬ f.has b) := by
  cases v with
  | block b =>
    rw [points_block g f hf hs ht]
    by_cases h : f.has b
    · exact .inl ⟨by simp [h], b, rfl, h⟩
    · exact .inr ⟨by simp [h], fun b' e => by cases e; exact h⟩
  | int n => exact .inr ⟨points_other _ _ (fun b e => by cases e), fun b e => by cases e⟩
  | code p => exact .inr ⟨points_other _ _ (fun b e => by cases e), fun b e => by cases e⟩

theorem forward_same {L : List Nat} {v : Value} (h : ∀ b, v = .block b → ¬ f.has b) : forward s f to_ L v = v := by
  cases v with
  | block b => simp only [forward]; rw [if_neg (h b rfl)]
  | _ => rfl
theorem black_same {L : List Nat} {v : Value} (h : ∀ b, v = .block b → ¬ f.has b) : Black s f L v := fun b e hb => absurd hb (h b e)

/-! ### Scanning the copy -/

/-- What scanning does not touch. -/
def frameS (r : Rtl) := (kept r, r.accu, r.env, r.stack_mem, r.globals_mem)

theorem frameS_of {r r' : Rtl} (h : frameG r' = frameG r) : frameS r' = frameS r := by
  simp only [frameG, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5, _⟩ := h
  simp only [frameS, h1, h2, h3, h4, h5]

/-- The fields of block `a`, from field `j` on. -/
theorem field_loop (so : Sound s f B) (hv : Halves f to_) {a : Nat} (hts : scanned (btag s a)) (D : List Nat) (d j : Nat) (hj : j + d = bsize s a)
    (R : List Nat) (hnd : a ∉ D) (r : Rtl) (hst : r.state = .GC_SCAN_FIELD) (hrd : r.rd_phase = false) (hoff : r.gc.infix_off = 0)
    (hjj : r.gc.j = BitVec.ofNat 16 j) (hsc : r.gc.scan = BitVec.ofNat 19 (to_ + tot (bsize s) D)) (hsz : r.gc.scan_size = BitVec.ofNat 16 (bsize s a))
    (h : Com s f to_ B (D ++ a :: R) (to_ + tot (bsize s) D + 1 + j) r) :
    Ev code size r fun r' => ∃ M, Com s f to_ B (D ++ a :: (R ++ M)) (to_ + tot (bsize s) (D ++ [a])) r' ∧ r'.state = .GC_SCAN ∧ r'.rd_phase = false ∧
      r'.gc.infix_off = 0 ∧ r'.gc.scan = BitVec.ofNat 19 (to_ + tot (bsize s) (D ++ [a])) ∧ frameS r' = frameS r := by
  have haL : ∀ R, a ∈ D ++ a :: R := fun R => by simp
  have pa : ∀ R, posn (bsize s) (D ++ a :: R) a = tot (bsize s) D := fun R => posn_new hnd R
  have hbs : bsize s a < 65536 := (so.blocks.mem (h.mem.sub a (haL R))).2.2.2.2
  have haB := h.mem.sub a (haL R)
  have ht := hv.top; have htop := so.top
  have hq : quiet r = true := quiet_of hst rfl
  have tD : tot (bsize s) (D ++ [a]) = tot (bsize s) D + 1 + bsize s a := by rw [tot_append]; simp only [tot]; omega
  induction d generalizing j R r with
  | zero =>
    obtain rfl : j = bsize s a := by omega
    have c1 : (r.gc.j = r.gc.scan_size) = True := by rw [hjj, hsz]; exact eq_true rfl
    have e1 : BitVec.ofNat 19 (to_ + tot (bsize s) D) + 1#19 + (BitVec.ofNat 16 (bsize s a)).setWidth 19 = BitVec.ofNat 19 (to_ + tot (bsize s) (D ++ [a])) := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    refine Ev.step hq (r1 := { r with rd_phase := false, gc := { r.gc with scan := BitVec.ofNat 19 (to_ + tot (bsize s) (D ++ [a])) }, state := .GC_SCAN })
      (by simp only [step, vm_edge, gc_edge, hst, c1, if_true]; rw [hsc, hsz, ← e1]; rfl) (.here ⟨[], ?_, rfl, rfl, hoff, rfl, rfl⟩)
    rw [List.append_nil]
    have e2 : to_ + tot (bsize s) D + 1 + bsize s a = to_ + tot (bsize s) (D ++ [a]) := by omega
    rw [e2] at h
    exact ⟨h.semi, h.from_lo, h.to_lo, h.free, h.mem, h.bound, h.live⟩
  | succ d ih =>
    have hfit := h.mem.fits so
    have hp := posn_le (sz := bsize s) (haL R)
    rw [pa] at hp
    have c1 : (r.gc.j = r.gc.scan_size) = False := by
      rw [hjj, hsz]; refine eq_false fun e => ?_
      have := congrArg BitVec.toNat e; simp only [BitVec.toNat_ofNat] at this; omega
    have eA : A (to_ + tot (bsize s) D) + 1#18 + (BitVec.ofNat 16 j).setWidth 18 = A (to_ + tot (bsize s) D + (j + 1)) := A_add _ _ (by omega)
    have hj1 : BitVec.ofNat 16 j + 1#16 = BitVec.ofNat 16 (j + 1) := by bv_omega
    have hw : r.heap_mem (A (to_ + tot (bsize s) D + (j + 1))) = encCell (s.heap (A (a + (j + 1)))) := by
      have := h.mem.copy a (haL R) (j + 1) (by omega)
      rw [pa] at this; rw [this, if_neg (by omega)]
    have hgc := so.fields a haB hts j (by omega)
    rw [show a + 1 + j = a + (j + 1) from by omega] at hgc
    -- read the field
    refine Ev.step hq (r1 := { r with hm_rd_a := encCell (s.heap (A (a + (j + 1)))), rd_phase := true })
      (by simp only [step, vm_edge, gc_edge, hst, c1, if_false, hrd, Bool.not_false, if_true]; rw [hsc, hjj, ofNat19]; simp only [BitVec.ofNat_eq_ofNat]; rw [eA, hw]) ?_
    have hq1 : ∀ x y, quiet { r with hm_rd_a := x, rd_phase := y } = true := fun x y => quiet_of (r := { r with hm_rd_a := x, rd_phase := y }) hst rfl
    have hS : to_ + tot (bsize s) D + 1 + j = to_ + posn (bsize s) (D ++ a :: R) a + (j + 1) := by rw [pa]; omega
    -- a field that stays as it is
    have stay : points_to_from r.gc (encCell (s.heap (A (a + (j + 1))))) = false →
        (∀ L, forwardCell s f to_ L (s.heap (A (a + (j + 1)))) = s.heap (A (a + (j + 1))) ∧ BlackCell s f L (s.heap (A (a + (j + 1))))) →
        Ev code size { r with hm_rd_a := encCell (s.heap (A (a + (j + 1)))), rd_phase := true } fun r' => ∃ M,
          Com s f to_ B (D ++ a :: (R ++ M)) (to_ + tot (bsize s) (D ++ [a])) r' ∧ r'.state = .GC_SCAN ∧ r'.rd_phase = false ∧
          r'.gc.infix_off = 0 ∧ r'.gc.scan = BitVec.ofNat 19 (to_ + tot (bsize s) (D ++ [a])) ∧ frameS r' = frameS r := by
      intro hpt hsame
      refine Ev.step (hq1 _ _) (r1 := { r with hm_rd_a := encCell (s.heap (A (a + (j + 1)))), rd_phase := false, gc := { r.gc with j := BitVec.ofNat 16 (j + 1) } })
        (by simp only [step, vm_edge, gc_edge, hst, c1, if_false, Bool.not_true, Bool.false_eq_true, hpt]; rw [hjj]; simp only [BitVec.ofNat_eq_ofNat, hj1]) ?_
      refine ih (j + 1) (by omega) R (r := { r with hm_rd_a := encCell (s.heap (A (a + (j + 1)))), rd_phase := false, gc := { r.gc with j := BitVec.ofNat 16 (j + 1) } })
        hst rfl hoff rfl hsc hsz ?_ (quiet_of (st := .GC_SCAN_FIELD) hst rfl)
      have hm := h.mem
      rw [hS] at hm
      refine ⟨h.semi, h.from_lo, h.to_lo, h.free, ?_, by have := h.bound; rw [tot_append] at *; simp only [tot] at *; omega, h.live⟩
      have := hm.scan (m' := r.heap_mem) (haL R) (by omega) (by omega) so hv hts (hsame _).2
        (by rw [(hsame _).1, pa, hw]) (fun _ _ _ => rfl)
      rw [pa] at this
      rwa [show to_ + tot (bsize s) D + 1 + (j + 1) = to_ + tot (bsize s) D + (j + 1) + 1 from by omega]
    generalize hc : s.heap (A (a + (j + 1))) = c at *
    cases c with
    | raw w => exact absurd hgc id
    | junk w => exact absurd hgc id
    | hdr n t =>
      have : t = infixTag := hgc
      subst this
      refine stay (points_odd _ _ ?_) (fun L => ⟨rfl, trivial⟩)
      rw [getLsbD_zero_eq, hdr_toNat]; have : infixTag.toNat = 249 := rfl
      simp only [decide_eq_true_eq]; omega
    | val v =>
      have hgv : Good s f B v := hgc
      rcases has_of_points (g := r.gc) (v := v) h.from_lo h.semi so.top with ⟨hpt, b, rfl, hin⟩ | ⟨hpt, hno⟩
      · -- a pointer into the old half
        have hlive : Live s f (base s b) := .field (h.live a (haL R)) hts (i := j) (by omega) (by rw [show a + 1 + j = a + (j + 1) from by omega]; exact hc) hin
        refine Ev.step (hq1 _ _) (r1 := { r with
            hm_rd_a := enc (.block b), rd_phase := false, gc := { r.gc with val := enc (.block b), return_to_scan := true }, state := .GC_FWD })
          (by simp only [step, vm_edge, gc_edge, hst, c1, if_false, Bool.not_true, Bool.false_eq_true, encCell, hpt, if_true]) ?_
        refine (fwd_ok (r := { r with
            hm_rd_a := enc (.block b), rd_phase := false, gc := { r.gc with val := enc (.block b), return_to_scan := true }, state := .GC_FWD })
          so hv hin hgv hlive (L := D ++ a :: R) (S := to_ + tot (bsize s) D + 1 + j)
          ⟨h.semi, h.from_lo, h.to_lo, h.free, h.mem, h.bound, h.live⟩ rfl rfl rfl hoff).trans ?_
        rintro r2 ⟨M, h1, h2, h3, h4, h5, h6⟩
        have hF := h4
        simp only [frameG, Prod.mk.injEq] at hF
        obtain ⟨_, _, _, _, _, _, _, f1, f2, f3, _⟩ := hF
        have h5 : r2.state = .GC_SCAN_WB := h5
        have eL : D ++ a :: R ++ M = D ++ a :: (R ++ M) := by simp
        rw [eL] at h1 h2 h3
        refine Ev.step (quiet_of h5 rfl) (r1 := { r2 with
            rd_phase := false
            heap_mem := write r2.heap_mem (A (to_ + tot (bsize s) D + (j + 1))) (enc (forward s f to_ (D ++ a :: (R ++ M)) (.block b)))
            gc := { r2.gc with infix_off := 0, j := BitVec.ofNat 16 (j + 1) }
            state := .GC_SCAN_FIELD })
          (by simp only [step, vm_edge, gc_edge, h5, f1, f2, hsc, hjj, ofNat19, BitVec.ofNat_eq_ofNat, eA, h3, hj1]) ?_
        have hrec := ih (j + 1) (by omega) (R ++ M) (r := { r2 with
            rd_phase := false
            heap_mem := write r2.heap_mem (A (to_ + tot (bsize s) D + (j + 1))) (enc (forward s f to_ (D ++ a :: (R ++ M)) (.block b)))
            gc := { r2.gc with infix_off := 0, j := BitVec.ofNat 16 (j + 1) }
            state := .GC_SCAN_FIELD }) rfl rfl rfl rfl (f1.trans hsc) (f3.trans hsz) ?_ rfl
        · refine hrec.mono ?_
          rintro r' ⟨M', k1, k2, k3, k4, k5, k6⟩
          refine ⟨M ++ M', ?_, k2, k3, k4, k5, k6.trans ?_⟩
          · rw [← List.append_assoc]; exact k1
          · exact Eq.trans (show _ = frameS r2 from rfl) ((frameS_of h4).trans rfl)
        · have hfit2 := h1.mem.fits so
          have hp2 := posn_le (sz := bsize s) (haL (R ++ M)); rw [pa] at hp2
          refine ⟨h1.semi, h1.from_lo, h1.to_lo, h1.free, ?_, by have := h1.bound; omega, h1.live⟩
          have hm := h1.mem
          rw [show to_ + tot (bsize s) D + 1 + j = to_ + posn (bsize s) (D ++ a :: (R ++ M)) a + (j + 1) from by rw [pa]; omega] at hm
          have := hm.scan (m' := write r2.heap_mem (A (to_ + tot (bsize s) D + (j + 1))) (enc (forward s f to_ (D ++ a :: (R ++ M)) (.block b))))
            (haL (R ++ M)) (by omega) (by omega) so hv hts (by rw [hc]; exact h2)
            (by rw [pa, hc]; simp only [write, if_true]; rfl)
            (fun n hn hne => by
              rw [pa] at hne
              simp only [write]; rw [if_neg]; rw [A_inj hn (by omega)]; exact hne)
          rw [pa] at this
          rwa [show to_ + tot (bsize s) D + 1 + (j + 1) = to_ + tot (bsize s) D + (j + 1) + 1 from by omega]
      · exact stay hpt (fun L => ⟨by simp only [forwardCell]; rw [forward_same hno], black_same hno⟩)

/-- The scan, from any block on. -/
theorem scan_loop (so : Sound s f B) (hv : Halves f to_) (m : Nat) (D R : List Nat) (hm : B.length ≤ D.length + m) (r : Rtl)
    (hst : r.state = .GC_SCAN) (hrd : r.rd_phase = false) (hoff : r.gc.infix_off = 0) (hsc : r.gc.scan = BitVec.ofNat 19 (to_ + tot (bsize s) D))
    (h : Com s f to_ B (D ++ R) (to_ + tot (bsize s) D) r) :
    Ev code size r fun r' => ∃ M, Com s f to_ B (D ++ R ++ M) (to_ + tot (bsize s) (D ++ R ++ M)) r' ∧ r'.state = .GC_CHECK ∧ r'.rd_phase = false ∧
      r'.gc.chk_ph = 0 ∧ r'.gc.chk_idx = r'.gc.to_lo ∧ r'.gc.chk_f = 0 ∧ frameS r' = frameS r := by
  have ht := hv.top; have htop := so.top
  have hfit := h.mem.fits so
  have hq : quiet r = true := quiet_of hst rfl
  have fin : R = [] → Ev code size r fun r' => ∃ M, Com s f to_ B (D ++ R ++ M) (to_ + tot (bsize s) (D ++ R ++ M)) r' ∧ r'.state = .GC_CHECK ∧ r'.rd_phase = false ∧
      r'.gc.chk_ph = 0 ∧ r'.gc.chk_idx = r'.gc.to_lo ∧ r'.gc.chk_f = 0 ∧ frameS r' = frameS r := by
    intro hR; subst hR
    rw [List.append_nil] at h
    have c1 : (r.gc.scan = r.gc.free) = True := by rw [hsc, h.free]; exact eq_true rfl
    refine Ev.step hq (r1 := { r with rd_phase := false, gc := { r.gc with chk_ph := 0, chk_idx := r.gc.to_lo, chk_f := 0 }, state := .GC_CHECK })
      (by simp only [step, vm_edge, gc_edge, hst, c1, if_true]) (.here ⟨[], ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    simp only [List.append_nil]
    exact ⟨h.semi, h.from_lo, h.to_lo, h.free, h.mem, h.bound, h.live⟩
  induction m generalizing D R r with
  | zero =>
    refine fin ?_
    have h1 := length_le h.mem.nodup h.mem.sub
    rw [List.length_append] at h1
    exact List.length_eq_zero_iff.1 (by omega)
  | succ m ih =>
    cases R with
    | nil => exact fin rfl
    | cons a R =>
      have haL : a ∈ D ++ a :: R := by simp
      have hnd : a ∉ D := by
        have := h.mem.nodup; rw [List.nodup_append] at this
        exact fun e => this.2.2 a e a (List.mem_cons_self ..) rfl
      have pa : posn (bsize s) (D ++ a :: R) a = tot (bsize s) D := posn_new hnd R
      have haB := h.mem.sub a haL
      have hb := so.blocks.mem haB
      have hp := posn_le (sz := bsize s) haL; rw [pa] at hp
      have tD : tot (bsize s) (D ++ [a]) = tot (bsize s) D + 1 + bsize s a := by rw [tot_append]; simp only [tot]; omega
      have eD : ∀ R, D ++ a :: R = D ++ [a] ++ R := fun R => by simp
      have c1 : (r.gc.scan = r.gc.free) = False := by
        rw [hsc, h.free]; refine eq_false fun e => ?_
        have := congrArg BitVec.toNat e; simp only [BitVec.toNat_ofNat] at this; omega
      have hw : r.heap_mem (A (to_ + tot (bsize s) D)) = encCell (.hdr (BitVec.ofNat 16 (bsize s a)) (btag s a)) := by
        have := h.mem.copy a haL 0 (Nat.zero_le _)
        rw [pa, Nat.add_zero, Nat.add_zero, if_neg (by omega), hb.2.2.1] at this; exact this
      refine Ev.step hq (r1 := { r with hm_rd_a := encCell (.hdr (BitVec.ofNat 16 (bsize s a)) (btag s a)), rd_phase := true })
        (by simp only [step, vm_edge, gc_edge, hst, c1, if_false, hrd, Bool.not_false, if_true]; rw [hsc, ofNat19, hw]) ?_
      have hz0 : (BitVec.ofNat 16 (bsize s a) = 0#16) = (bsize s a = 0) := by
        refine propext ⟨fun e => ?_, fun e => by rw [e]⟩
        have := congrArg BitVec.toNat e; simp only [BitVec.toNat_ofNat] at this; omega
      have next : ∀ (R' : List Nat) (r' : Rtl), r'.state = .GC_SCAN → r'.rd_phase = false → r'.gc.infix_off = 0 →
          r'.gc.scan = BitVec.ofNat 19 (to_ + tot (bsize s) (D ++ [a])) → Com s f to_ B (D ++ a :: R') (to_ + tot (bsize s) (D ++ [a])) r' → frameS r' = frameS r →
          (∃ M, R' = R ++ M) →
          Ev code size r' fun r' => ∃ M, Com s f to_ B (D ++ a :: R ++ M) (to_ + tot (bsize s) (D ++ a :: R ++ M)) r' ∧ r'.state = .GC_CHECK ∧ r'.rd_phase = false ∧
            r'.gc.chk_ph = 0 ∧ r'.gc.chk_idx = r'.gc.to_lo ∧ r'.gc.chk_f = 0 ∧ frameS r' = frameS r := by
        rintro R' r' h1 h2 h3 h4 h5 h6 ⟨M, rfl⟩
        rw [eD] at h5
        refine (ih (D ++ [a]) (R ++ M) (by rw [List.length_append]; simp only [List.length_cons, List.length_nil]; omega) r' h1 h2 h3 h4 h5
          (h5.mem.fits so) (quiet_of h1 rfl) ?_).mono ?_
        · intro hR
          have hc : (r'.gc.scan = r'.gc.free) = True := by rw [h4, h5.free, hR, List.append_nil]; exact eq_true rfl
          refine Ev.step (quiet_of h1 rfl) (r1 := { r' with rd_phase := false, gc := { r'.gc with chk_ph := 0, chk_idx := r'.gc.to_lo, chk_f := 0 }, state := .GC_CHECK })
            (by simp only [step, vm_edge, gc_edge, h1, hc, if_true]) (.here ⟨[], ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩)
          rw [hR] at h5 ⊢; simp only [List.append_nil] at h5 ⊢
          exact ⟨h5.semi, h5.from_lo, h5.to_lo, h5.free, h5.mem, h5.bound, h5.live⟩
        · rintro r2 ⟨M', k1, k2, k3, k4, k5, k6, k7⟩
          refine ⟨M ++ M', ?_, k2, k3, k4, k5, k6, k7.trans h6⟩
          have : D ++ a :: R ++ (M ++ M') = D ++ [a] ++ (R ++ M) ++ M' := by simp
          rw [this]; exact k1
      by_cases hsk : 251#8 ≤ btag s a ∨ bsize s a = 0
      · -- nothing to look at inside
        have e1 : BitVec.ofNat 19 (to_ + tot (bsize s) D) + 1#19 + (BitVec.ofNat 16 (bsize s a)).setWidth 19 = BitVec.ofNat 19 (to_ + tot (bsize s) (D ++ [a])) := by
          have := hb.2.2.2.2
          apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        refine Ev.step (quiet_of (r := { r with hm_rd_a := _, rd_phase := true }) hst rfl) (r1 := { r with
            hm_rd_a := encCell (.hdr (BitVec.ofNat 16 (bsize s a)) (btag s a))
            rd_phase := false
            gc := { r.gc with scan := BitVec.ofNat 19 (to_ + tot (bsize s) (D ++ [a])) } })
          (by simp only [step, vm_edge, gc_edge, hst, c1, if_false, Bool.not_true, Bool.false_eq_true, hdr_tag_enc, hdr_size_enc, BitVec.ofNat_eq_ofNat, hz0, hsk, if_true]; rw [hsc]; simp only [BitVec.ofNat_eq_ofNat, e1]) ?_
        refine next R { r with
            hm_rd_a := encCell (.hdr (BitVec.ofNat 16 (bsize s a)) (btag s a))
            rd_phase := false
            gc := { r.gc with scan := BitVec.ofNat 19 (to_ + tot (bsize s) (D ++ [a])) } } hst rfl hoff rfl ?_ rfl ⟨[], by simp⟩
        refine ⟨h.semi, h.from_lo, h.to_lo, h.free, h.mem.skip (by omega) ?_, by omega, h.live⟩
        intro b hbL i h0 hi hsc' h1 h2
        by_cases hba : b = a
        · subst hba
          rcases hsk with hsk | hsk
          · exact hsc' hsk
          · omega
        · have := posn_apart (sz := bsize s) hbL haL hba
          rw [pa] at this; omega
      · have hts : scanned (btag s a) := fun e => hsk (.inl e)
        refine Ev.step (quiet_of (r := { r with hm_rd_a := _, rd_phase := true }) hst rfl) (r1 := { r with
            hm_rd_a := encCell (.hdr (BitVec.ofNat 16 (bsize s a)) (btag s a))
            rd_phase := false
            gc := { r.gc with scan_size := BitVec.ofNat 16 (bsize s a), j := 0 }
            state := .GC_SCAN_FIELD })
          (by simp only [step, vm_edge, gc_edge, hst, c1, if_false, Bool.not_true, Bool.false_eq_true, hdr_tag_enc, hdr_size_enc, BitVec.ofNat_eq_ofNat, hz0, hsk]) ?_
        refine (field_loop so hv hts D (bsize s a) 0 (by omega) R hnd { r with
            hm_rd_a := encCell (.hdr (BitVec.ofNat 16 (bsize s a)) (btag s a))
            rd_phase := false
            gc := { r.gc with scan_size := BitVec.ofNat 16 (bsize s a), j := 0 }
            state := .GC_SCAN_FIELD } rfl rfl hoff rfl hsc rfl ?_).trans ?_
        · refine ⟨h.semi, h.from_lo, h.to_lo, h.free, h.mem.skip (by omega) ?_, by omega, h.live⟩
          intro b hbL i h0 hi hsc' h1 h2
          by_cases hba : b = a
          · subst hba; rw [pa] at h1 h2; omega
          · have := posn_apart (sz := bsize s) hbL haL hba
            rw [pa] at this; omega
        · rintro r' ⟨M, k1, k2, k3, k4, k5, k6⟩
          exact next (R ++ M) r' k2 k3 k4 k5 k1 k6 ⟨M, rfl⟩

end Vm
