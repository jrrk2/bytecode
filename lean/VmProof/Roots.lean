import VmProof.Collect
namespace Vm
set_option linter.unusedSimpArgs false
variable {code : Code} {size : Nat} {s : Spec} {f : Half} {to_ : Nat} {B : List Nat}

/-- A memory of roots whose words from `lo` up to `i` have been forwarded. -/
structure Done (s : Spec) (f : Half) (to_ : Nat) {w : Nat} (v : BitVec w → Value) (L : List Nat) (lo i : Nat) (m : BitVec w → W) : Prop where
  word : ∀ n, n < 2 ^ w → m (BitVec.ofNat w n) = enc (if lo ≤ n ∧ n < i then forward s f to_ L (v (BitVec.ofNat w n)) else v (BitVec.ofNat w n))
  black : ∀ n, lo ≤ n → n < i → Black s f L (v (BitVec.ofNat w n))

theorem Done.start {w : Nat} (v : BitVec w → Value) (L : List Nat) (lo : Nat) : Done s f to_ v L lo lo (fun a => enc (v a)) :=
  ⟨fun n _ => by rw [if_neg (by omega)], fun n h1 h2 => by omega⟩

theorem Done.grow {w : Nat} {v : BitVec w → Value} {L : List Nat} {lo i : Nat} {m : BitVec w → W} (h : Done s f to_ v L lo i m) (M : List Nat) :
    Done s f to_ v (L ++ M) lo i m := by
  refine ⟨fun n hn => ?_, fun n h1 h2 => (h.black n h1 h2).mono M⟩
  rw [h.word n hn]; congr 1; split
  · rename_i hc; rw [forward_append (h.black n hc.1 hc.2)]
  · rfl

theorem Done.same {w : Nat} {v : BitVec w → Value} {L : List Nat} {lo i : Nat} {m : BitVec w → W} (h : Done s f to_ v L lo i m)
    (hno : ∀ b, v (BitVec.ofNat w i) = .block b → ¬ f.has b) : Done s f to_ v L lo (i + 1) m := by
  refine ⟨fun n hn => ?_, fun n h1 h2 => ?_⟩
  · rw [h.word n hn]; congr 1
    by_cases e : n = i
    · subst e; rw [forward_same hno]; simp
    · have : (lo ≤ n ∧ n < i) ↔ (lo ≤ n ∧ n < i + 1) := by omega
      simp only [this]
  · by_cases e : n = i
    · subst e; exact black_same hno
    · exact h.black n h1 (by omega)

theorem Done.put {w : Nat} {v : BitVec w → Value} {L : List Nat} {lo i : Nat} {m : BitVec w → W} (h : Done s f to_ v L lo i m) (hlo : lo ≤ i) (hi : i < 2 ^ w)
    (hb : Black s f L (v (BitVec.ofNat w i))) :
    Done s f to_ v L lo (i + 1) (write m (BitVec.ofNat w i) (enc (forward s f to_ L (v (BitVec.ofNat w i))))) := by
  refine ⟨fun n hn => ?_, fun n h1 h2 => ?_⟩
  · simp only [write]
    by_cases e : n = i
    · subst e; rw [if_pos rfl, if_pos (by omega)]
    · rw [if_neg, h.word n hn]
      · have : (lo ≤ n ∧ n < i) ↔ (lo ≤ n ∧ n < i + 1) := by omega
        simp only [this]
      · intro e2; apply e
        have := congrArg BitVec.toNat e2; simp only [BitVec.toNat_ofNat] at this
        rwa [Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hi] at this
  · by_cases e : n = i
    · subst e; exact hb
    · exact h.black n h1 (by omega)

/-- At S_GC_ROOT with `L` copied and nothing scanned. -/
structure AtRoot (s : Spec) (f : Half) (to_ : Nat) (B L : List Nat) (ph : BitVec 3) (r : Rtl) : Prop where
  state : r.state = .GC_ROOT
  rd : r.rd_phase = false
  off : r.gc.infix_off = 0
  phase : r.gc.phase = ph
  com : Com s f to_ B L to_ r

/-- accu or env, whichever the phase says. -/
theorem reg_root (so : Sound s f B) (hv : Halves f to_) {L : List Nat} {ph : BitVec 3} {r : Rtl} (h : AtRoot s f to_ B L ph r) (v : Value)
    (hph : ph = 0 ∧ r.accu = enc v ∨ ph = 1 ∧ r.env = enc v) (hg : Good s f B v) (hl : ∀ b, v = .block b → f.has b → Live s f (base s b)) :
    Ev code size r fun r' => ∃ M, AtRoot s f to_ B (L ++ M) (ph + 1) r' ∧ Black s f (L ++ M) v ∧
      r'.accu = (if ph = 0 then enc (forward s f to_ (L ++ M) v) else r.accu) ∧ r'.env = (if ph = 0 then r.env else enc (forward s f to_ (L ++ M) v)) ∧
      kept r' = kept r ∧ r'.stack_mem = r.stack_mem ∧ r'.globals_mem = r.globals_mem ∧ r'.gc.i = r.gc.i ∧ r'.gc.scan = r.gc.scan := by
  have hq : quiet r = true := quiet_of h.state rfl
  have c := h.com
  rcases has_of_points (g := r.gc) (v := v) c.from_lo c.semi so.top with ⟨hpt, b, rfl, hin⟩ | ⟨hpt, hno⟩
  · refine Ev.step hq (r1 := { r with rd_phase := false, gc := { r.gc with val := enc (.block b), return_to_scan := false }, state := .GC_FWD }) ?_ ?_
    · rcases hph with ⟨rfl, ha⟩ | ⟨rfl, ha⟩ <;>
      simp only [step, vm_edge, gc_edge, h.state, h.phase, ha, hpt, if_true, if_false, BitVec.ofNat_eq_ofNat, BitVec.reduceEq]
    · refine (fwd_ok (r := { r with rd_phase := false, gc := { r.gc with val := enc (.block b), return_to_scan := false }, state := .GC_FWD })
        so hv hin hg (hl b rfl hin) (L := L) (S := to_) ⟨c.semi, c.from_lo, c.to_lo, c.free, c.mem, c.bound, c.live⟩ rfl rfl rfl h.off).trans ?_
      rintro r2 ⟨M, h1, h2, h3, h4, h5, h6⟩
      have hF := h4
      simp only [frameG, Prod.mk.injEq] at hF
      obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7, _⟩ := hF
      have h5 : r2.state = .GC_ROOT_WB := h5
      have g5 : r2.gc.phase = ph := g5.trans h.phase
      rcases hph with ⟨rfl, ha⟩ | ⟨rfl, ha⟩
      · refine Ev.step (quiet_of h5 rfl) (r1 := { r2 with rd_phase := false, state := .GC_ROOT, accu := r2.gc.new, gc := { r2.gc with infix_off := 0, phase := 1 } })
          (by simp only [step, vm_edge, gc_edge, h5, g5, if_true, BitVec.ofNat_eq_ofNat]) (.here ⟨M, ⟨rfl, rfl, rfl, rfl, ?_⟩, h2, ?_, ?_, g0, g3, g4, g6, g7⟩)
        · exact ⟨h1.semi, h1.from_lo, h1.to_lo, h1.free, h1.mem, h1.bound, h1.live⟩
        · simp only [if_true]; exact h3
        · simp only [if_true]; exact g2
      · refine Ev.step (quiet_of h5 rfl) (r1 := { r2 with rd_phase := false, state := .GC_ROOT, env := r2.gc.new, gc := { r2.gc with infix_off := 0, phase := 2 } })
          (by simp only [step, vm_edge, gc_edge, h5, g5, if_true, if_false, BitVec.ofNat_eq_ofNat, BitVec.reduceEq]) (.here ⟨M, ⟨rfl, rfl, rfl, rfl, ?_⟩, h2, ?_, ?_, g0, g3, g4, g6, g7⟩)
        · exact ⟨h1.semi, h1.from_lo, h1.to_lo, h1.free, h1.mem, h1.bound, h1.live⟩
        · rw [if_neg (by decide)]; exact g1
        · rw [if_neg (by decide)]; exact h3
  · refine Ev.step hq (r1 := { r with rd_phase := false, gc := { r.gc with val := enc v, return_to_scan := false, phase := ph + 1 } }) ?_
      (.here ⟨[], ⟨h.state, rfl, h.off, rfl, ?_⟩, black_same hno, ?_, ?_, rfl, rfl, rfl, rfl, rfl⟩)
    · rcases hph with ⟨rfl, ha⟩ | ⟨rfl, ha⟩ <;>
      simp only [step, vm_edge, gc_edge, h.state, h.phase, ha, hpt, if_true, if_false, BitVec.ofNat_eq_ofNat, BitVec.reduceEq, BitVec.reduceAdd, Bool.false_eq_true]
    · rw [List.append_nil]; exact ⟨c.semi, c.from_lo, c.to_lo, c.free, c.mem, c.bound, c.live⟩
    · rw [forward_same hno]; rcases hph with ⟨rfl, ha⟩ | ⟨rfl, ha⟩
      · rw [if_pos rfl]; exact ha
      · rw [if_neg (by decide)]
    · rw [forward_same hno]; rcases hph with ⟨rfl, ha⟩ | ⟨rfl, ha⟩
      · rw [if_pos rfl]
      · rw [if_neg (by decide)]; exact ha

/-- What the stack loop does not touch, and what the globals loop does not. -/
def frameT (r : Rtl) := (kept r, r.accu, r.env, r.globals_mem, r.gc.scan)
def frameU (r : Rtl) := (kept r, r.accu, r.env, r.stack_mem, r.gc.scan)

theorem stack_loop (so : Sound s f B) (hv : Halves f to_) (d i : Nat) (hi : i + d = 32767) (hsp : s.sp.toNat ≤ i) (L : List Nat) (r : Rtl)
    (h : AtRoot s f to_ B L 2 r) (hii : r.gc.i = BitVec.ofNat 16 i) (hm : Done s f to_ s.stack L s.sp.toNat i r.stack_mem) :
    Ev code size r fun r' => ∃ M, AtRoot s f to_ B (L ++ M) 3 r' ∧ r'.gc.i = 0 ∧ Done s f to_ s.stack (L ++ M) s.sp.toNat 32767 r'.stack_mem ∧ frameT r' = frameT r := by
  have hq : quiet r = true := quiet_of h.state rfl
  induction d generalizing i L r with
  | zero =>
    obtain rfl : i = 32767 := by omega
    have c := h.com
    refine Ev.step hq (r1 := { r with rd_phase := false, gc := { r.gc with i := 0, phase := 3 } })
      (by simp only [step, vm_edge, gc_edge, h.state, h.phase, hii, if_true, if_false, BitVec.ofNat_eq_ofNat, BitVec.reduceEq, BitVec.le_refl])
      (.here ⟨[], ⟨h.state, rfl, h.off, rfl, ?_⟩, rfl, ?_, rfl⟩)
    · rw [List.append_nil]; exact ⟨c.semi, c.from_lo, c.to_lo, c.free, c.mem, c.bound, c.live⟩
    · rw [List.append_nil]; exact hm
  | succ d ih =>
    have c := h.com
    have c1 : (32767#16 ≤ r.gc.i) = False := by
      rw [hii]; exact eq_false (by rw [BitVec.le_def]; simp only [BitVec.toNat_ofNat]; omega)
    have e15 : (BitVec.ofNat 16 i).setWidth 15 = BitVec.ofNat 15 i := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
    have hi1 : BitVec.ofNat 16 i + 1#16 = BitVec.ofNat 16 (i + 1) := by bv_omega
    have hrd : r.stack_mem (BitVec.ofNat 15 i) = enc (s.stack (BitVec.ofNat 15 i)) := by rw [hm.word i (by omega), if_neg (by omega)]
    refine Ev.step hq (r1 := { r with st_rd_a := enc (s.stack (BitVec.ofNat 15 i)), rd_phase := true })
      (by simp only [step, vm_edge, gc_edge, h.state, h.phase, h.rd, Bool.not_false, if_true, if_false, BitVec.ofNat_eq_ofNat, BitVec.reduceEq, c1]
          rw [hii, e15, hrd]) ?_
    have hq1 : quiet { r with st_rd_a := enc (s.stack (BitVec.ofNat 15 i)), rd_phase := true } = true := quiet_of (st := .GC_ROOT) h.state rfl
    rcases has_of_points (g := r.gc) (v := s.stack (BitVec.ofNat 15 i)) c.from_lo c.semi so.top with ⟨hpt, b, hb, hin⟩ | ⟨hpt, hno⟩
    · refine Ev.step hq1 (r1 := { r with
          st_rd_a := enc (s.stack (BitVec.ofNat 15 i)), rd_phase := false
          gc := { r.gc with val := enc (.block b), return_to_scan := false }, state := .GC_FWD })
        (by simp only [step, vm_edge, gc_edge, h.state, h.phase, Bool.not_true, Bool.false_eq_true, if_true, if_false, BitVec.ofNat_eq_ofNat, BitVec.reduceEq, c1, hpt]
            rw [hb]) ?_
      have hgb := so.stack i hsp (by omega); rw [hb] at hgb
      refine (fwd_ok (r := { r with
          st_rd_a := enc (s.stack (BitVec.ofNat 15 i)), rd_phase := false
          gc := { r.gc with val := enc (.block b), return_to_scan := false }, state := .GC_FWD })
        so hv hin hgb (.stack hsp (by omega) hb hin) (L := L) (S := to_) ⟨c.semi, c.from_lo, c.to_lo, c.free, c.mem, c.bound, c.live⟩ rfl rfl rfl h.off).trans ?_
      rintro r2 ⟨M, h1, h2, h3, h4, h5, h6⟩
      have hF := h4
      simp only [frameG, Prod.mk.injEq] at hF
      obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7, _⟩ := hF
      have h5 : r2.state = .GC_ROOT_WB := h5
      have g5 : r2.gc.phase = 2 := g5.trans h.phase
      refine Ev.step (quiet_of h5 rfl) (r1 := { r2 with
          rd_phase := false, state := .GC_ROOT
          stack_mem := write r2.stack_mem (BitVec.ofNat 15 i) (enc (forward s f to_ (L ++ M) (.block b)))
          gc := { r2.gc with infix_off := 0, i := BitVec.ofNat 16 (i + 1) } })
        (by simp only [step, vm_edge, gc_edge, h5, g5, if_true, if_false, BitVec.ofNat_eq_ofNat, BitVec.reduceEq]
            rw [show r2.gc.i = BitVec.ofNat 16 i from g6.trans hii, e15, hi1, h3]) ?_
      refine (ih (i + 1) (by omega) (by omega) (L ++ M) (r := { r2 with
          rd_phase := false, state := .GC_ROOT
          stack_mem := write r2.stack_mem (BitVec.ofNat 15 i) (enc (forward s f to_ (L ++ M) (.block b)))
          gc := { r2.gc with infix_off := 0, i := BitVec.ofNat 16 (i + 1) } }) ⟨rfl, rfl, rfl, g5, ?_⟩ rfl ?_ rfl).mono ?_
      · exact ⟨h1.semi, h1.from_lo, h1.to_lo, h1.free, h1.mem, h1.bound, h1.live⟩
      · show Done s f to_ s.stack (L ++ M) s.sp.toNat (i + 1) (write r2.stack_mem _ _)
        rw [show r2.stack_mem = r.stack_mem from g3, ← hb]
        exact (hm.grow M).put hsp (by omega) (by rw [hb]; exact h2)
      · rintro r' ⟨M', k1, k2, k3, k4⟩
        refine ⟨M ++ M', by rw [← List.append_assoc]; exact k1, k2, by rw [← List.append_assoc]; exact k3, k4.trans ?_⟩
        show (kept r2, r2.accu, r2.env, r2.globals_mem, r2.gc.scan) = _
        rw [g0, g1, g2, g4, g7]; rfl
    · refine Ev.step hq1 (r1 := { r with
          st_rd_a := enc (s.stack (BitVec.ofNat 15 i)), rd_phase := false
          gc := { r.gc with val := enc (s.stack (BitVec.ofNat 15 i)), return_to_scan := false, i := BitVec.ofNat 16 (i + 1) } })
        (by simp only [step, vm_edge, gc_edge, h.state, h.phase, Bool.not_true, Bool.false_eq_true, if_true, if_false, BitVec.ofNat_eq_ofNat, BitVec.reduceEq, c1, hpt]
            rw [hii, hi1]) ?_
      exact ih (i + 1) (by omega) (by omega) L (r := { r with
          st_rd_a := enc (s.stack (BitVec.ofNat 15 i)), rd_phase := false
          gc := { r.gc with val := enc (s.stack (BitVec.ofNat 15 i)), return_to_scan := false, i := BitVec.ofNat 16 (i + 1) } })
        ⟨h.state, rfl, h.off, h.phase, ⟨c.semi, c.from_lo, c.to_lo, c.free, c.mem, c.bound, c.live⟩⟩ rfl (hm.same hno) (quiet_of (st := .GC_ROOT) h.state rfl)

theorem globals_loop (so : Sound s f B) (hv : Halves f to_) (d i : Nat) (hi : i + d = 8192) (L : List Nat) (r : Rtl)
    (h : AtRoot s f to_ B L 3 r) (hii : r.gc.i = BitVec.ofNat 16 i) (hm : Done s f to_ s.globals L 0 i r.globals_mem) :
    Ev code size r fun r' => ∃ M, AtRoot s f to_ B (L ++ M) 4 r' ∧ Done s f to_ s.globals (L ++ M) 0 8192 r'.globals_mem ∧ frameU r' = frameU r := by
  have hq : quiet r = true := quiet_of h.state rfl
  induction d generalizing i L r with
  | zero =>
    obtain rfl : i = 8192 := by omega
    have c := h.com
    refine Ev.step hq (r1 := { r with rd_phase := false, gc := { r.gc with phase := 4 } })
      (by simp only [step, vm_edge, gc_edge, h.state, h.phase, hii, if_true, if_false, BitVec.ofNat_eq_ofNat, BitVec.reduceEq, BitVec.le_refl])
      (.here ⟨[], ⟨h.state, rfl, h.off, rfl, ?_⟩, ?_, rfl⟩)
    · rw [List.append_nil]; exact ⟨c.semi, c.from_lo, c.to_lo, c.free, c.mem, c.bound, c.live⟩
    · rw [List.append_nil]; exact hm
  | succ d ih =>
    have c := h.com
    have c1 : (8192#16 ≤ r.gc.i) = False := by
      rw [hii]; exact eq_false (by rw [BitVec.le_def]; simp only [BitVec.toNat_ofNat]; omega)
    have e15 : (BitVec.ofNat 16 i).setWidth 13 = BitVec.ofNat 13 i := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
    have hi1 : BitVec.ofNat 16 i + 1#16 = BitVec.ofNat 16 (i + 1) := by bv_omega
    have hrd : r.globals_mem (BitVec.ofNat 13 i) = enc (s.globals (BitVec.ofNat 13 i)) := by rw [hm.word i (by omega), if_neg (by omega)]
    refine Ev.step hq (r1 := { r with gm_rd_a := enc (s.globals (BitVec.ofNat 13 i)), rd_phase := true })
      (by simp only [step, vm_edge, gc_edge, h.state, h.phase, h.rd, Bool.not_false, if_true, if_false, BitVec.ofNat_eq_ofNat, BitVec.reduceEq, c1]
          rw [hii, e15, hrd]) ?_
    have hq1 : quiet { r with gm_rd_a := enc (s.globals (BitVec.ofNat 13 i)), rd_phase := true } = true := quiet_of (st := .GC_ROOT) h.state rfl
    rcases has_of_points (g := r.gc) (v := s.globals (BitVec.ofNat 13 i)) c.from_lo c.semi so.top with ⟨hpt, b, hb, hin⟩ | ⟨hpt, hno⟩
    · refine Ev.step hq1 (r1 := { r with
          gm_rd_a := enc (s.globals (BitVec.ofNat 13 i)), rd_phase := false
          gc := { r.gc with val := enc (.block b), return_to_scan := false }, state := .GC_FWD })
        (by simp only [step, vm_edge, gc_edge, h.state, h.phase, Bool.not_true, Bool.false_eq_true, if_true, if_false, BitVec.ofNat_eq_ofNat, BitVec.reduceEq, c1, hpt]
            rw [hb]) ?_
      have hgb := so.globals i (by omega); rw [hb] at hgb
      refine (fwd_ok (r := { r with
          gm_rd_a := enc (s.globals (BitVec.ofNat 13 i)), rd_phase := false
          gc := { r.gc with val := enc (.block b), return_to_scan := false }, state := .GC_FWD })
        so hv hin hgb (.globals (by omega) hb hin) (L := L) (S := to_) ⟨c.semi, c.from_lo, c.to_lo, c.free, c.mem, c.bound, c.live⟩ rfl rfl rfl h.off).trans ?_
      rintro r2 ⟨M, h1, h2, h3, h4, h5, h6⟩
      have hF := h4
      simp only [frameG, Prod.mk.injEq] at hF
      obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7, _⟩ := hF
      have h5 : r2.state = .GC_ROOT_WB := h5
      have g5 : r2.gc.phase = 3 := g5.trans h.phase
      refine Ev.step (quiet_of h5 rfl) (r1 := { r2 with
          rd_phase := false, state := .GC_ROOT
          globals_mem := write r2.globals_mem (BitVec.ofNat 13 i) (enc (forward s f to_ (L ++ M) (.block b)))
          gc := { r2.gc with infix_off := 0, i := BitVec.ofNat 16 (i + 1) } })
        (by simp only [step, vm_edge, gc_edge, h5, g5, if_true, if_false, BitVec.ofNat_eq_ofNat, BitVec.reduceEq]
            rw [show r2.gc.i = BitVec.ofNat 16 i from g6.trans hii, e15, hi1, h3]) ?_
      refine (ih (i + 1) (by omega) (L ++ M) (r := { r2 with
          rd_phase := false, state := .GC_ROOT
          globals_mem := write r2.globals_mem (BitVec.ofNat 13 i) (enc (forward s f to_ (L ++ M) (.block b)))
          gc := { r2.gc with infix_off := 0, i := BitVec.ofNat 16 (i + 1) } }) ⟨rfl, rfl, rfl, g5, ?_⟩ rfl ?_ rfl).mono ?_
      · exact ⟨h1.semi, h1.from_lo, h1.to_lo, h1.free, h1.mem, h1.bound, h1.live⟩
      · show Done s f to_ s.globals (L ++ M) 0 (i + 1) (write r2.globals_mem _ _)
        rw [show r2.globals_mem = r.globals_mem from g4, ← hb]
        exact (hm.grow M).put (Nat.zero_le _) (by omega) (by rw [hb]; exact h2)
      · rintro r' ⟨M', k1, k3, k4⟩
        refine ⟨M ++ M', by rw [← List.append_assoc]; exact k1, by rw [← List.append_assoc]; exact k3, k4.trans ?_⟩
        show (kept r2, r2.accu, r2.env, r2.stack_mem, r2.gc.scan) = _
        rw [g0, g1, g2, g3, g7]; rfl
    · refine Ev.step hq1 (r1 := { r with
          gm_rd_a := enc (s.globals (BitVec.ofNat 13 i)), rd_phase := false
          gc := { r.gc with val := enc (s.globals (BitVec.ofNat 13 i)), return_to_scan := false, i := BitVec.ofNat 16 (i + 1) } })
        (by simp only [step, vm_edge, gc_edge, h.state, h.phase, Bool.not_true, Bool.false_eq_true, if_true, if_false, BitVec.ofNat_eq_ofNat, BitVec.reduceEq, c1, hpt]
            rw [hii, hi1]) ?_
      exact ih (i + 1) (by omega) L (r := { r with
          gm_rd_a := enc (s.globals (BitVec.ofNat 13 i)), rd_phase := false
          gc := { r.gc with val := enc (s.globals (BitVec.ofNat 13 i)), return_to_scan := false, i := BitVec.ofNat 16 (i + 1) } })
        ⟨h.state, rfl, h.off, h.phase, ⟨c.semi, c.from_lo, c.to_lo, c.free, c.mem, c.bound, c.live⟩⟩ rfl (hm.same hno) (quiet_of (st := .GC_ROOT) h.state rfl)

/-! ### S_GC_CHECK only looks, and ends -/

def frameK (r : Rtl) := (frameS r, r.heap_mem, r.gc.free)

theorem check_globals (d i : Nat) (hi : i + d = 8192) (r : Rtl) (hst : r.state = .GC_CHECK) (hrd : r.rd_phase = false) (hph : r.gc.chk_ph = 4)
    (hii : r.gc.chk_i = BitVec.ofNat 16 i) : Ev code size r fun r' => r'.state = .GC_DONE ∧ r'.rd_phase = false ∧ frameK r' = frameK r := by
  have hq : quiet r = true := quiet_of hst rfl
  induction d generalizing i r with
  | zero =>
    obtain rfl : i = 8192 := by omega
    refine Ev.step hq (r1 := { r with rd_phase := false, gc := { r.gc with chk_ph := 5 } })
      (by simp only [step, vm_edge, gc_edge, hst, hph, hii, if_true, if_false, BitVec.ofNat_eq_ofNat, BitVec.reduceEq, BitVec.le_refl]) ?_
    refine Ev.step (quiet_of (st := .GC_CHECK) hst rfl) (r1 := { r with rd_phase := false, gc := { r.gc with chk_ph := 5 }, state := .GC_DONE })
      (by simp only [step, vm_edge, gc_edge, hst, if_false, BitVec.ofNat_eq_ofNat, BitVec.reduceEq]) (.here ⟨rfl, rfl, rfl⟩)
  | succ d ih =>
    have c1 : (8192#16 ≤ r.gc.chk_i) = False := by
      rw [hii]; exact eq_false (by rw [BitVec.le_def]; simp only [BitVec.toNat_ofNat]; omega)
    have hi1 : BitVec.ofNat 16 i + 1#16 = BitVec.ofNat 16 (i + 1) := by bv_omega
    refine Ev.step hq (r1 := { r with gm_rd_a := r.globals_mem (r.gc.chk_i.setWidth 13), rd_phase := true })
      (by simp only [step, vm_edge, gc_edge, hst, hph, hrd, Bool.not_false, if_true, if_false, BitVec.ofNat_eq_ofNat, BitVec.reduceEq, c1]) ?_
    refine Ev.step (quiet_of (st := .GC_CHECK) hst rfl) (r1 := { r with
        gm_rd_a := r.globals_mem (r.gc.chk_i.setWidth 13), rd_phase := false, gc := { r.gc with chk_i := BitVec.ofNat 16 (i + 1) } })
      (by simp only [step, vm_edge, gc_edge, hst, hph, Bool.not_true, Bool.false_eq_true, if_true, if_false, BitVec.ofNat_eq_ofNat, BitVec.reduceEq, c1]; rw [hii, hi1]) ?_
    exact ih (i + 1) (by omega) { r with
        gm_rd_a := r.globals_mem (r.gc.chk_i.setWidth 13), rd_phase := false, gc := { r.gc with chk_i := BitVec.ofNat 16 (i + 1) } }
      hst rfl hph rfl (quiet_of (st := .GC_CHECK) hst rfl)

theorem check_stack (d i : Nat) (hi : i + d = 32767) (r : Rtl) (hst : r.state = .GC_CHECK) (hrd : r.rd_phase = false) (hph : r.gc.chk_ph = 3)
    (hii : r.gc.chk_i = BitVec.ofNat 16 i) : Ev code size r fun r' => r'.state = .GC_DONE ∧ r'.rd_phase = false ∧ frameK r' = frameK r := by
  have hq : quiet r = true := quiet_of hst rfl
  induction d generalizing i r with
  | zero =>
    obtain rfl : i = 32767 := by omega
    refine Ev.step hq (r1 := { r with rd_phase := false, gc := { r.gc with chk_ph := 4, chk_i := 0 } })
      (by simp only [step, vm_edge, gc_edge, hst, hph, hii, if_true, if_false, BitVec.ofNat_eq_ofNat, BitVec.reduceEq, BitVec.le_refl]) ?_
    exact check_globals 8192 0 rfl { r with rd_phase := false, gc := { r.gc with chk_ph := 4, chk_i := 0 } } hst rfl rfl rfl
  | succ d ih =>
    have c1 : (32767#16 ≤ r.gc.chk_i) = False := by
      rw [hii]; exact eq_false (by rw [BitVec.le_def]; simp only [BitVec.toNat_ofNat]; omega)
    have hi1 : BitVec.ofNat 16 i + 1#16 = BitVec.ofNat 16 (i + 1) := by bv_omega
    refine Ev.step hq (r1 := { r with st_rd_a := r.stack_mem (r.gc.chk_i.setWidth 15), rd_phase := true })
      (by simp only [step, vm_edge, gc_edge, hst, hph, hrd, Bool.not_false, if_true, if_false, BitVec.ofNat_eq_ofNat, BitVec.reduceEq, c1]) ?_
    refine Ev.step (quiet_of (st := .GC_CHECK) hst rfl) (r1 := { r with
        st_rd_a := r.stack_mem (r.gc.chk_i.setWidth 15), rd_phase := false, gc := { r.gc with chk_i := BitVec.ofNat 16 (i + 1) } })
      (by simp only [step, vm_edge, gc_edge, hst, hph, Bool.not_true, Bool.false_eq_true, if_true, if_false, BitVec.ofNat_eq_ofNat, BitVec.reduceEq, c1]; rw [hii, hi1]) ?_
    exact ih (i + 1) (by omega) { r with
        st_rd_a := r.stack_mem (r.gc.chk_i.setWidth 15), rd_phase := false, gc := { r.gc with chk_i := BitVec.ofNat 16 (i + 1) } }
      hst rfl hph rfl (quiet_of (st := .GC_CHECK) hst rfl)

/-- The fields of one block. -/
theorem check_fields (n : Nat) (hn : n < 65536) (idx : Nat) (hx : idx < 2 ^ 18) (d j : Nat) (hj : j + d = n) (h1 : 1 ≤ j) (r : Rtl) (hst : r.state = .GC_CHECK)
    (hrd : r.rd_phase = false) (hph : r.gc.chk_ph = 2) (hidx : r.gc.chk_idx = BitVec.ofNat 19 idx) (hf : r.gc.chk_f = BitVec.ofNat 17 j)
    (hs : r.gc.chk_size = BitVec.ofNat 16 n) (hfree : (r.gc.free ≤ r.gc.chk_idx) = False) :
    Ev code size r fun r' => r'.state = .GC_CHECK ∧ r'.rd_phase = false ∧ r'.gc.chk_ph = 2 ∧ r'.gc.chk_idx = BitVec.ofNat 19 (idx + 1 + n) ∧ r'.gc.chk_f = 0 ∧ frameK r' = frameK r := by
  have hq : quiet r = true := quiet_of hst rfl
  have c0 : (r.gc.chk_f = 0#17) = False := by
    rw [hf]; refine eq_false fun e => ?_
    have := congrArg BitVec.toNat e; simp only [BitVec.toNat_ofNat] at this; omega
  induction d generalizing j r with
  | zero =>
    obtain rfl : j = n := by omega
    have c1 : (r.gc.chk_f = r.gc.chk_size.setWidth 17) = True := by
      rw [hf, hs]; refine eq_true (BitVec.eq_of_toNat_eq ?_); simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
    have e1 : BitVec.ofNat 19 idx + 1#19 + (BitVec.ofNat 16 j).setWidth 19 = BitVec.ofNat 19 (idx + 1 + j) := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    refine Ev.step hq (r1 := { r with hm_rd_a := r.heap_mem (r.gc.chk_idx.setWidth 18 + r.gc.chk_f.setWidth 18), rd_phase := true })
      (by simp only [step, vm_edge, gc_edge, hst, hph, hrd, hfree, Bool.not_false, if_true, if_false, BitVec.ofNat_eq_ofNat, BitVec.reduceEq]) ?_
    refine Ev.step (quiet_of (st := .GC_CHECK) hst rfl) (r1 := { r with
        hm_rd_a := r.heap_mem (r.gc.chk_idx.setWidth 18 + r.gc.chk_f.setWidth 18), rd_phase := false
        gc := { r.gc with chk_idx := BitVec.ofNat 19 (idx + 1 + j), chk_f := 0 } })
      (by simp only [step, vm_edge, gc_edge, hst, hph, hfree, Bool.not_true, Bool.false_eq_true, if_true, if_false, BitVec.ofNat_eq_ofNat, BitVec.reduceEq, c0, c1]; rw [hidx, hs, e1])
      (.here ⟨hst, rfl, hph, rfl, rfl, rfl⟩)
  | succ d ih =>
    have c1 : (r.gc.chk_f = r.gc.chk_size.setWidth 17) = False := by
      rw [hf, hs]; refine eq_false fun e => ?_
      have := congrArg BitVec.toNat e; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this; omega
    have e1 : BitVec.ofNat 17 j + 1#17 = BitVec.ofNat 17 (j + 1) := by bv_omega
    refine Ev.step hq (r1 := { r with hm_rd_a := r.heap_mem (r.gc.chk_idx.setWidth 18 + r.gc.chk_f.setWidth 18), rd_phase := true })
      (by simp only [step, vm_edge, gc_edge, hst, hph, hrd, hfree, Bool.not_false, if_true, if_false, BitVec.ofNat_eq_ofNat, BitVec.reduceEq]) ?_
    refine Ev.step (quiet_of (st := .GC_CHECK) hst rfl) (r1 := { r with
        hm_rd_a := r.heap_mem (r.gc.chk_idx.setWidth 18 + r.gc.chk_f.setWidth 18), rd_phase := false
        gc := { r.gc with chk_f := BitVec.ofNat 17 (j + 1) } })
      (by simp only [step, vm_edge, gc_edge, hst, hph, hfree, Bool.not_true, Bool.false_eq_true, if_true, if_false, BitVec.ofNat_eq_ofNat, BitVec.reduceEq, c0, c1]; rw [hf, e1]) ?_
    refine ih (j + 1) (by omega) (by omega) { r with
        hm_rd_a := r.heap_mem (r.gc.chk_idx.setWidth 18 + r.gc.chk_f.setWidth 18), rd_phase := false
        gc := { r.gc with chk_f := BitVec.ofNat 17 (j + 1) } } hst rfl hph hidx rfl hs hfree (quiet_of (st := .GC_CHECK) hst rfl) ?_
    refine eq_false fun e => ?_
    have := congrArg BitVec.toNat e; simp only [BitVec.toNat_ofNat] at this; omega

theorem check_heap (m : Nat) (r : Rtl) (hst : r.state = .GC_CHECK) (hrd : r.rd_phase = false) (hph : r.gc.chk_ph = 2) (hf : r.gc.chk_f = 0)
    (hfree : r.gc.free.toNat < 2 ^ 18) (hm : r.gc.free.toNat - r.gc.chk_idx.toNat ≤ m) :
    Ev code size r fun r' => r'.state = .GC_DONE ∧ r'.rd_phase = false ∧ frameK r' = frameK r := by
  have hq : quiet r = true := quiet_of hst rfl
  have fin : r.gc.free ≤ r.gc.chk_idx → Ev code size r fun r' => r'.state = .GC_DONE ∧ r'.rd_phase = false ∧ frameK r' = frameK r := by
    intro h
    refine Ev.step hq (r1 := { r with rd_phase := false, gc := { r.gc with chk_ph := 3, chk_i := r.sp.setWidth 16 } })
      (by simp only [step, vm_edge, gc_edge, hst, hph, h, if_true, if_false, BitVec.ofNat_eq_ofNat, BitVec.reduceEq]) ?_
    have hsp := r.sp.isLt
    refine check_stack (32767 - r.sp.toNat) r.sp.toNat (by omega) { r with rd_phase := false, gc := { r.gc with chk_ph := 3, chk_i := r.sp.setWidth 16 } } hst rfl rfl ?_
    exact BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat])
  induction m generalizing r with
  | zero => exact fin (by rw [BitVec.le_def]; omega)
  | succ m ih =>
    by_cases hle : r.gc.free ≤ r.gc.chk_idx
    · exact fin hle
    · have hlt : r.gc.chk_idx.toNat < r.gc.free.toNat := by rw [BitVec.le_def] at hle; omega
      have hle' := eq_false hle
      refine Ev.step hq (r1 := { r with hm_rd_a := r.heap_mem (r.gc.chk_idx.setWidth 18 + r.gc.chk_f.setWidth 18), rd_phase := true })
        (by simp only [step, vm_edge, gc_edge, hst, hph, hrd, hle', Bool.not_false, if_true, if_false, BitVec.ofNat_eq_ofNat, BitVec.reduceEq]) ?_
      generalize r.heap_mem (r.gc.chk_idx.setWidth 18 + r.gc.chk_f.setWidth 18) = w
      have hsz := (hdr_size w).isLt
      -- on to the next block
      have next : ∀ r', r'.state = .GC_CHECK → r'.rd_phase = false → r'.gc.chk_ph = 2 → r'.gc.chk_idx = BitVec.ofNat 19 (r.gc.chk_idx.toNat + 1 + (hdr_size w).toNat) →
          r'.gc.chk_f = 0 → frameK r' = frameK r → Ev code size r' fun r' => r'.state = .GC_DONE ∧ r'.rd_phase = false ∧ frameK r' = frameK r := by
        intro r' h1 h2 h3 h4 h5 h6
        have hfr : r'.gc.free = r.gc.free := by simp only [frameK, Prod.mk.injEq] at h6; exact h6.2.2
        have hidx' : r'.gc.chk_idx.toNat = r.gc.chk_idx.toNat + 1 + (hdr_size w).toNat := by rw [h4, BitVec.toNat_ofNat]; omega
        refine (ih r' h1 h2 h3 h5 (by rw [hfr]; exact hfree) (by rw [hfr, hidx']; omega) (quiet_of h1 rfl) ?_).mono fun r2 ⟨k1, k2, k3⟩ => ⟨k1, k2, k3.trans h6⟩
        intro h
        refine Ev.step (quiet_of h1 rfl) (r1 := { r' with rd_phase := false, gc := { r'.gc with chk_ph := 3, chk_i := r'.sp.setWidth 16 } })
          (by simp only [step, vm_edge, gc_edge, h1, h3, h, if_true, if_false, BitVec.ofNat_eq_ofNat, BitVec.reduceEq]) ?_
        have hsp := r'.sp.isLt
        refine check_stack (32767 - r'.sp.toNat) r'.sp.toNat (by omega) { r' with rd_phase := false, gc := { r'.gc with chk_ph := 3, chk_i := r'.sp.setWidth 16 } } h1 rfl rfl ?_
        exact BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat])
      have e1 : r.gc.chk_idx + 1#19 + (hdr_size w).setWidth 19 = BitVec.ofNat 19 (r.gc.chk_idx.toNat + 1 + (hdr_size w).toNat) := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have hf0 : (r.gc.chk_f = 0#17) = True := eq_true hf
      by_cases hc : 251#8 ≤ hdr_tag w ∨ hdr_size w = 0#16
      · refine Ev.step (quiet_of (st := .GC_CHECK) hst rfl) (r1 := { r with
            hm_rd_a := w, rd_phase := false
            gc := { r.gc with chk_size := hdr_size w, chk_idx := BitVec.ofNat 19 (r.gc.chk_idx.toNat + 1 + (hdr_size w).toNat) } })
          (by simp only [step, vm_edge, gc_edge, hst, hph, hle', Bool.not_true, Bool.false_eq_true, if_true, if_false, BitVec.ofNat_eq_ofNat, BitVec.reduceEq, hf0, hc, e1]) ?_
        exact next { r with
            hm_rd_a := w, rd_phase := false
            gc := { r.gc with chk_size := hdr_size w, chk_idx := BitVec.ofNat 19 (r.gc.chk_idx.toNat + 1 + (hdr_size w).toNat) } } hst rfl hph rfl hf rfl
      · have hz : 1 ≤ (hdr_size w).toNat := by
          refine Nat.pos_of_ne_zero fun e => hc (.inr (BitVec.eq_of_toNat_eq (by simpa using e)))
        refine Ev.step (quiet_of (st := .GC_CHECK) hst rfl) (r1 := { r with hm_rd_a := w, rd_phase := false, gc := { r.gc with chk_size := hdr_size w, chk_f := 1 } })
          (by simp only [step, vm_edge, gc_edge, hst, hph, hle', Bool.not_true, Bool.false_eq_true, if_true, if_false, BitVec.ofNat_eq_ofNat, BitVec.reduceEq, hf0, hc]) ?_
        refine (check_fields (hdr_size w).toNat hsz r.gc.chk_idx.toNat (by omega) ((hdr_size w).toNat - 1) 1 (by omega) (Nat.le_refl _)
          { r with hm_rd_a := w, rd_phase := false, gc := { r.gc with chk_size := hdr_size w, chk_f := 1 } } hst rfl hph (by simp) rfl (by simp) hle').trans ?_
        rintro r' ⟨h1, h2, h3, h4, h5, h6⟩
        exact next r' h1 h2 h3 h4 h5 (h6.trans rfl)

theorem check_ok (r : Rtl) (hst : r.state = .GC_CHECK) (hph : r.gc.chk_ph = 0) (hf : r.gc.chk_f = 0) (hfree : r.gc.free.toNat < 2 ^ 18) :
    Ev code size r fun r' => r'.state = .GC_DONE ∧ r'.rd_phase = false ∧ frameK r' = frameK r := by
  refine Ev.step (quiet_of hst rfl) (r1 := { r with rd_phase := false, gc := { r.gc with chk_ph := 1 } })
    (by simp only [step, vm_edge, gc_edge, hst, hph, if_true, BitVec.ofNat_eq_ofNat]) ?_
  refine Ev.step (quiet_of (st := .GC_CHECK) hst rfl) (r1 := { r with rd_phase := false, gc := { r.gc with chk_ph := 2 } })
    (by simp only [step, vm_edge, gc_edge, hst, if_true, if_false, BitVec.ofNat_eq_ofNat, BitVec.reduceEq]) ?_
  exact check_heap _ { r with rd_phase := false, gc := { r.gc with chk_ph := 2 } } hst rfl rfl hf hfree (Nat.le_refl _)

end Vm
