import VmProof.Roots
/-
What a collection does to the state, and the theorem that the hardware does it.
-/
namespace Vm
set_option linter.unusedSimpArgs false
variable {code : Code} {size : Nat} {s : Spec} {f : Half} {to_ : Nat} {B : List Nat}

/-- Field `i - 1` (or, for `i = 0`, the header) of block `a`, as it is in the copy. -/
def copyOf (s : Spec) (f : Half) (to_ : Nat) (L : List Nat) (a i : Nat) : Cell :=
  if i ≠ 0 ∧ scanned (btag s a) then forwardCell s f to_ L (s.heap (A (a + i))) else s.heap (A (a + i))

/-- `s'` is `s` after a collection: the blocks `L` moved, each to one new place, every pointer to them following. -/
structure Moved (s s' : Spec) (f : Half) (to_ : Nat) (L : List Nat) : Prop where
  pc : s'.pc = s.pc
  sp : s'.sp = s.sp
  extra : s'.extra = s.extra
  trap : s'.trap = s.trap
  accu : s'.accu = forward s f to_ L s.accu
  env : s'.env = forward s f to_ L s.env
  /-- the live stack: from sp to the word below the top, which is never used -/
  stack : ∀ i, s.sp.toNat ≤ i → i < 2 ^ 15 - 1 → s'.stack (BitVec.ofNat 15 i) = forward s f to_ L (s.stack (BitVec.ofNat 15 i))
  globals : ∀ i, i < 2 ^ 13 → s'.globals (BitVec.ofNat 13 i) = forward s f to_ L (s.globals (BitVec.ofNat 13 i))
  /-- block `a` is now at `to_ + posn a`: the same header, the same fields, their pointers forwarded -/
  block : ∀ a, a ∈ L → ∀ i, i ≤ bsize s a → s'.heap (A (to_ + posn (bsize s) L a + i)) = copyOf s f to_ L a i
  /-- the image's constants have not moved -/
  const : ∀ n, n < f.low → s'.heap (A n) = s.heap (A n)
  /-- exactly the blocks that can be reached were kept ... -/
  live : ∀ a, a ∈ L ↔ Live s f a
  /-- ... once each, and they are all that is in the heap now -/
  nodup : L.Nodup
  hp : s'.hp.toNat = to_ + tot (bsize s) L
  limit : s'.limit.toNat = to_ + f.semi

/-- Different blocks went to different places, so equality of pointers is preserved. -/
theorem Moved.apart {s' : Spec} {L : List Nat} (h : Moved s s' f to_ L) {a b : Nat} (ha : Live s f a) (hb : Live s f b) (hne : a ≠ b) :
    to_ + posn (bsize s) L a + bsize s a < to_ + posn (bsize s) L b ∨ to_ + posn (bsize s) L b + bsize s b < to_ + posn (bsize s) L a := by
  have := posn_apart (sz := bsize s) ((h.live a).2 ha) ((h.live b).2 hb) hne; omega

/-- The heap's registers say what the specification's do not: which half is in use. -/
structure Space (s : Spec) (f : Half) (to_ : Nat) (g : Gc) : Prop where
  heap_lo : g.heap_lo = BitVec.ofNat 19 f.low
  semi : g.semi = BitVec.ofNat 19 f.semi
  from_lo : g.from_lo = BitVec.ofNat 19 f.lo
  order : f.lo = f.low ∧ to_ = f.low + f.semi ∨ f.lo = f.low + f.semi ∧ to_ = f.low
  fits : f.low + 2 * f.semi < 2 ^ 18
  limit : s.limit.toNat = f.lo + f.semi

theorem Space.halves {g : Gc} (h : Space s f to_ g) : Halves f to_ := by
  have h1 := h.order; have h2 := h.fits
  exact ⟨by omega, by omega⟩

theorem black_of_live {L : List Nat} 
    (hf : ∀ a, a ∈ L → scanned (btag s a) → ∀ i, i < bsize s a → BlackCell s f L (s.heap (A (a + 1 + i))))
    (h1 : Black s f L s.accu) (h2 : Black s f L s.env) (h3 : ∀ i, s.sp.toNat ≤ i → i < 2 ^ 15 - 1 → Black s f L (s.stack (BitVec.ofNat 15 i)))
    (h4 : ∀ i, i < 2 ^ 13 → Black s f L (s.globals (BitVec.ofNat 13 i))) : ∀ a, Live s f a → a ∈ L := by
  intro a h
  induction h with
  | accu e hb => exact h1 _ e hb
  | env e hb => exact h2 _ e hb
  | stack l1 l2 e hb => exact h3 _ l1 l2 _ e hb
  | globals l e hb => exact h4 _ l _ e hb
  | field _ ht hi e hb ih => have := hf _ ih ht _ hi; rw [e] at this; exact this _ rfl hb

/-- The heap after a collection: the copy, the constants, and whatever is in the rest of memory. -/
noncomputable def newCell (s : Spec) (f : Half) (to_ : Nat) (L : List Nat) (hn : L.Nodup) (m : BitVec 18 → W) (n : Nat) : Cell :=
  if h : to_ ≤ n ∧ n - to_ < tot (bsize s) L then
    let a := Classical.choose (posn_cover hn h.2)
    copyOf s f to_ L a (n - to_ - posn (bsize s) L a)
  else if n < f.low then s.heap (A n) else .junk (m (A n))

theorem newCell_copy {L : List Nat} (hn : L.Nodup) (m : BitVec 18 → W) {a i : Nat} (ha : a ∈ L) (hi : i ≤ bsize s a) :
    newCell s f to_ L hn m (to_ + posn (bsize s) L a + i) = copyOf s f to_ L a i := by
  have hp := posn_le (sz := bsize s) ha
  have h : to_ ≤ to_ + posn (bsize s) L a + i ∧ to_ + posn (bsize s) L a + i - to_ < tot (bsize s) L := ⟨by omega, by omega⟩
  unfold newCell; rw [dif_pos h]
  obtain ⟨h1, h2, h3⟩ := Classical.choose_spec (posn_cover hn h.2)
  generalize Classical.choose (posn_cover hn h.2) = c at *
  have : c = a := Classical.byContradiction fun hne => by have := posn_apart (sz := bsize s) h1 ha hne; omega
  subst this
  simp only; congr 1; omega

/-- The collector, from S_GC_START to the end: the hardware's state then represents one that `Moved` describes, and it goes
back to the instruction it interrupted, or to S_OUT_OF_MEMORY when what is live and what is needed do not fit in a half. -/
theorem collection_ok (so : Sound s f B) {r : Rtl} (hr : At .GC_START s r) (sp : Space s f to_ r.gc) (hneed : r.gc.need.toNat < 2 ^ 31) :
    Ev code size r fun r' => ∃ s' L, Moved s s' f to_ L ∧
      At (if f.semi < tot (bsize s) L + r.gc.need.toNat then .OUT_OF_MEMORY else .EXEC) s' r' ∧
      (r'.opcode, r'.imm, r'.imm2, r'.nvars, r'.offset, r'.alloc_wosize, r'.alloc_tag) = (r.opcode, r.imm, r.imm2, r.nvars, r.offset, r.alloc_wosize, r.alloc_tag) ∧
      r'.gc.heap_lo = r.gc.heap_lo ∧ r'.gc.semi = r.gc.semi ∧ r'.gc.from_lo = BitVec.ofNat 19 to_ := by
  have hv := sp.halves
  have hord := sp.order; have hfits := sp.fits
  have hlow := so.low; have hsptop := s.sp.isLt
  obtain ⟨j, hj⟩ := hr
  have g_lo : (if r.gc.from_lo = r.gc.heap_lo then r.gc.heap_lo + r.gc.semi else r.gc.heap_lo) = BitVec.ofNat 19 to_ := by
    rw [sp.from_lo, sp.heap_lo, sp.semi]
    split
    · rename_i e
      have := congrArg BitVec.toNat e; simp only [BitVec.toNat_ofNat] at this
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    · rename_i e
      have : f.lo ≠ f.low := fun h => e (by rw [h])
      congr 1; omega
  -- S_GC_START
  let r1 : Rtl := { r with
    rd_phase := false, state := .GC_ROOT
    gc := { r.gc with to_lo := BitVec.ofNat 19 to_, free := BitVec.ofNat 19 to_, scan := BitVec.ofNat 19 to_, phase := 0, i := r.sp.setWidth 16, infix_off := 0 } }
  have hst : r.state = .GC_START := by rw [hj]
  have hsp : r.sp = s.sp := by rw [hj]; rfl
  refine Ev.step (quiet_of hst rfl) (r1 := r1) (by simp only [step, vm_edge, gc_edge, hst, g_lo, r1, BitVec.ofNat_eq_ofNat]) ?_
  have hmem : r.heap_mem = fun a => encCell (s.heap a) := by rw [hj]; rfl
  have at0 : AtRoot s f to_ B [] 0 r1 := by
    refine ⟨rfl, rfl, rfl, rfl, ⟨sp.semi, sp.from_lo, rfl, rfl, ?_, Nat.le_refl _, fun _ h => by cases h⟩⟩
    show Mem s f to_ B [] to_ r.heap_mem
    rw [hmem]; exact Mem.start ..
  have k1 : kept r1 = (r.opcode, r.imm, r.imm2, r.nvars, r.offset, r.alloc_wosize, r.alloc_tag, s.pc, s.sp, s.extra, s.trap, r.gc.need,
      r.gc.heap_lo, r.gc.semi, r.gc.from_lo, BitVec.ofNat 19 to_) := by
    have e1 : r.pc = s.pc := by rw [hj]; rfl
    have e2 : r.extra_args = s.extra := by rw [hj]; rfl
    have e3 : r.trapsp = s.trap := by rw [hj]; rfl
    simp only [kept, r1, e1, e2, e3, hsp]
  -- the roots
  refine (reg_root so hv at0 s.accu (.inl ⟨rfl, by show r.accu = _; rw [hj]; rfl⟩) so.accu (fun b e hb => .accu e hb)).trans ?_
  rintro r2 ⟨M1, at1, b1, a1, e1, kk1, st1, gl1, i1, sc1⟩
  simp only [if_true] at a1 e1
  refine (reg_root so hv at1 s.env (.inr ⟨by decide, by rw [e1]; show r.env = _; rw [hj]; rfl⟩) so.env (fun b e hb => .env e hb)).trans ?_
  rintro r3 ⟨M2, at2, b2, a2, e2, kk2, st2, gl2, i2, sc2⟩
  have hne : ¬ ((0 : BitVec 3) + 1 = 0) := by decide
  rw [if_neg hne] at a2 e2
  have hi3 : r3.gc.i = BitVec.ofNat 16 s.sp.toNat := by
    rw [i2, i1]; show r.sp.setWidth 16 = _; rw [hsp]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have hs3 : r3.stack_mem = fun a => enc (s.stack a) := by rw [st2, st1]; show r.stack_mem = _; rw [hj]; rfl
  refine (stack_loop so hv (32767 - s.sp.toNat) s.sp.toNat (by omega) (Nat.le_refl _) _ r3 at2 hi3 (by rw [hs3]; exact Done.start ..)).trans ?_
  rintro r4 ⟨M3, at3, i4, ds, fr4⟩
  simp only [frameT, Prod.mk.injEq] at fr4
  obtain ⟨kk4, a4, e4, gl4, sc4⟩ := fr4
  have hg4 : r4.globals_mem = fun a => enc (s.globals a) := by rw [gl4, gl2, gl1]; show r.globals_mem = _; rw [hj]; rfl
  refine (globals_loop so hv 8192 0 rfl _ r4 at3 i4 (by rw [hg4]; exact Done.start ..)).trans ?_
  rintro r5 ⟨M4, at4, dg, fr5⟩
  simp only [frameU, Prod.mk.injEq] at fr5
  obtain ⟨kk5, a5, e5, st5, sc5⟩ := fr5
  -- on to the scan
  have c := at4.com
  refine Ev.step (quiet_of at4.state rfl) (r1 := { r5 with rd_phase := false, state := .GC_SCAN })
    (by simp only [step, vm_edge, gc_edge, at4.state, at4.phase, if_false, BitVec.ofNat_eq_ofNat, BitVec.reduceEq]) ?_
  have e0 : to_ + tot (bsize s) [] = to_ := rfl
  have hsc : r5.gc.scan = BitVec.ofNat 19 (to_ + tot (bsize s) []) := by rw [sc5, sc4, sc2, sc1, e0]
  refine (scan_loop so hv B.length [] _ (by simp) { r5 with rd_phase := false, state := .GC_SCAN } rfl rfl at4.off hsc
    ⟨c.semi, c.from_lo, c.to_lo, c.free, c.mem, c.bound, c.live⟩).trans ?_
  rintro r6 ⟨M5, c6, st6, rd6, ph6, _, cf6, fr6⟩
  -- everything reached from the roots so far is still where it was
  have b1' := (((b1.mono M2).mono M3).mono M4).mono M5
  have b2' := ((b2.mono M3).mono M4).mono M5
  have ds' := (ds.grow M4).grow M5
  have dg' := dg.grow M5
  have f1 : forward s f to_ ([] ++ M1) s.accu = forward s f to_ ([] ++ M1 ++ M2 ++ M3 ++ M4 ++ M5) s.accu := by
    rw [forward_append (((b1.mono M2).mono M3).mono M4) M5, forward_append ((b1.mono M2).mono M3) M4, forward_append (b1.mono M2) M3, forward_append b1 M2]
  have f2 : forward s f to_ ([] ++ M1 ++ M2) s.env = forward s f to_ ([] ++ M1 ++ M2 ++ M3 ++ M4 ++ M5) s.env := by
    rw [forward_append ((b2.mono M3).mono M4) M5, forward_append (b2.mono M3) M4, forward_append b2 M3]
  simp only [List.nil_append] at c6
  simp only [List.nil_append] at b1' b2' ds' dg' f1 f2
  generalize hL : M1 ++ M2 ++ M3 ++ M4 ++ M5 = L at *
  have hfit := c6.mem.fits so
  have ht := hv.top
  have hfree : r6.gc.free.toNat = to_ + tot (bsize s) L := by rw [c6.free, BitVec.toNat_ofNat]; omega
  refine (check_ok r6 st6 ph6 cf6 (by omega)).trans ?_
  rintro r7 ⟨st7, rd7, fr7⟩
  simp only [frameK, Prod.mk.injEq] at fr7
  obtain ⟨fS, hm7, hfree7⟩ := fr7
  have fS := fS.trans fr6
  simp only [frameS, Prod.mk.injEq] at fS
  obtain ⟨kk7, a7, e7, st7', gl7⟩ := fS
  have K : kept r7 = (r.opcode, r.imm, r.imm2, r.nvars, r.offset, r.alloc_wosize, r.alloc_tag, s.pc, s.sp, s.extra, s.trap, r.gc.need,
      r.gc.heap_lo, r.gc.semi, r.gc.from_lo, BitVec.ofNat 19 to_) := by
    rw [kk7]; show kept r5 = _; rw [kk5, kk4, kk2, kk1, k1]
  simp only [kept, Prod.mk.injEq] at K
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16⟩ := K
  have hmem7 : ∀ x : BitVec 18, r7.heap_mem x = encCell (newCell s f to_ L c6.mem.nodup r6.heap_mem x.toNat) := by
    intro x
    have hx := x.isLt
    rw [hm7]
    by_cases h : to_ ≤ x.toNat ∧ x.toNat - to_ < tot (bsize s) L
    · obtain ⟨a, h1, h2, h3⟩ := posn_cover c6.mem.nodup h.2
      have hp := posn_le (sz := bsize s) h1
      have ex : x.toNat = to_ + posn (bsize s) L a + (x.toNat - to_ - posn (bsize s) L a) := by omega
      have hc := c6.mem.copy a h1 (x.toNat - to_ - posn (bsize s) L a) (by omega)
      rw [ex, newCell_copy _ _ h1 (by omega), copyOf]
      rw [← ex, A_of] at hc
      rw [hc]; congr 1
      have : to_ + posn (bsize s) L a + (x.toNat - to_ - posn (bsize s) L a) < to_ + tot (bsize s) L := by omega
      rw [← ex] at this
      simp only [this, and_true]
    · unfold newCell; rw [dif_neg h]
      split
      · rename_i hl
        have := c6.mem.other x.toNat hx (by omega) (by omega)
        rw [A_of] at this; rw [this, A_of]
      · show _ = r6.heap_mem _; rw [A_of]
  -- the state it represents
  let s' : Spec := { s with
    accu := forward s f to_ L s.accu
    env := forward s f to_ L s.env
    stack := fun a => if s.sp.toNat ≤ a.toNat ∧ a.toNat < 32767 then forward s f to_ L (s.stack a) else s.stack a
    globals := fun a => forward s f to_ L (s.globals a)
    heap := fun x => newCell s f to_ L c6.mem.nodup r6.heap_mem x.toNat
    hp := BitVec.ofNat 18 (to_ + tot (bsize s) L)
    limit := BitVec.ofNat 19 (to_ + f.semi) }
  have hA15 : ∀ i, i < 2 ^ 15 → (BitVec.ofNat 15 i).toNat = i := fun i hi => by rw [BitVec.toNat_ofNat]; omega
  have moved : Moved s s' f to_ L := by
    refine { pc := rfl, sp := rfl, extra := rfl, trap := rfl, accu := rfl, env := rfl, stack := ?_, globals := fun i _ => rfl, block := ?_, const := ?_
             live := ?_, nodup := c6.mem.nodup, hp := ?_, limit := ?_ }
    · intro i h1 h2
      show (if _ then _ else _) = _
      rw [hA15 i (by omega), if_pos ⟨h1, by omega⟩]
    · intro a ha i hi
      have hp := posn_le (sz := bsize s) ha
      show newCell s f to_ L c6.mem.nodup r6.heap_mem (A _).toNat = _
      rw [A_toNat (by omega)]; exact newCell_copy _ _ ha hi
    · intro n hn
      show newCell s f to_ L c6.mem.nodup r6.heap_mem (A n).toNat = _
      rw [A_toNat (by omega)]; unfold newCell; rw [dif_neg (by omega), if_pos hn]
    · intro a
      refine ⟨c6.live a, black_of_live ?_ b1' b2' (fun i h1 h2 => ds'.black i h1 (by omega)) (fun i h => dg'.black i (Nat.zero_le _) (by omega)) a⟩
      intro b hb ht i hi
      have hp := posn_le (sz := bsize s) hb
      have := c6.mem.black b hb ht (i + 1) (by omega) (by omega) (by omega)
      rwa [show b + (i + 1) = b + 1 + i from by omega] at this
    · show (BitVec.ofNat 18 _).toNat = _; exact A_toNat (by omega)
    · show (BitVec.ofNat 19 _).toNat = _; rw [BitVec.toNat_ofNat]; omega
  have hcond : (r7.gc.to_lo.setWidth 32 + r7.gc.semi.setWidth 32 < r7.gc.free.setWidth 32 + r7.gc.need) = (f.semi < tot (bsize s) L + r.gc.need.toNat) := by
    rw [p16, p14, sp.semi, hfree7, c6.free, p12]
    refine propext ?_
    rw [BitVec.lt_def]; simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have elim : r7.gc.to_lo + r7.gc.semi = BitVec.ofNat 19 (to_ + f.semi) := by rw [p16, p14, sp.semi]; bv_omega
  refine Ev.step_done st7 (r1 := { r7 with
      rd_phase := false
      gc := { r7.gc with from_lo := BitVec.ofNat 19 to_ }
      hp := BitVec.ofNat 18 (to_ + tot (bsize s) L)
      hp_limit := BitVec.ofNat 19 (to_ + f.semi)
      state := if f.semi < tot (bsize s) L + r.gc.need.toNat then .OUT_OF_MEMORY else .EXEC })
    (by simp only [step, vm_edge, gc_edge, st7, hcond, elim]; rw [hfree7, c6.free, ofNat19, p16]) (.here ⟨s', L, moved, ?_, ?_, p13, p14, rfl⟩)
  · refine At.intro rfl rfl p8 ?_ ?_ p10 p9 rfl rfl ?_ ?_ (funext hmem7) p11
    · show r7.accu = _; rw [a7]; show r5.accu = _; rw [a5, a4, a2, a1, List.nil_append, f1]
    · show r7.env = _; rw [e7]; show r5.env = _; rw [e5, e4, e2, List.nil_append, f2]
    · show r7.stack_mem = _; rw [st7']; show r5.stack_mem = _
      funext a
      have := ds'.word a.toNat a.isLt
      simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
      rw [st5]; exact this
    · show r7.globals_mem = _; rw [gl7]; show r5.globals_mem = _
      funext a
      have := dg'.word a.toNat a.isLt
      simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
      rw [this, if_pos ⟨Nat.zero_le _, a.isLt⟩]
  · show (r7.opcode, r7.imm, r7.imm2, r7.nvars, r7.offset, r7.alloc_wosize, r7.alloc_tag) = _
    rw [p1, p2, p3, p4, p5, p6, p7]

end Vm
