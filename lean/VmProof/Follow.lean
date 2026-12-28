import VmProof.Forward
namespace Vm
set_option linter.unusedSimpArgs false
variable {code : Code} {size : Nat}

/-- The collector at work: `L` copied, the copy forwarded up to `S`. -/
structure Com (s : Spec) (f : Half) (to_ : Nat) (B L : List Nat) (S : Nat) (r : Rtl) : Prop where
  semi : r.gc.semi = BitVec.ofNat 19 f.semi
  from_lo : r.gc.from_lo = BitVec.ofNat 19 f.lo
  to_lo : r.gc.to_lo = BitVec.ofNat 19 to_
  free : r.gc.free = BitVec.ofNat 19 (to_ + tot (bsize s) L)
  mem : Mem s f to_ B L S r.heap_mem
  bound : S ≤ to_ + tot (bsize s) L
  live : ∀ a, a ∈ L → Live s f a

/-- Where S_GC_FWD and S_GC_MARK go when they are done. -/
def after (r : Rtl) : St := if r.gc.return_to_scan then .GC_SCAN_WB else .GC_ROOT_WB

/-- The result of forwarding a pointer `o` words into block `a`. -/
def Forwarded (s : Spec) (f : Half) (to_ : Nat) (B L : List Nat) (S a o : Nat) (r r' : Rtl) : Prop :=
  ∃ M, Com s f to_ B (L ++ M) S r' ∧ a ∈ L ++ M ∧ r'.gc.new = enc (.block (A (to_ + posn (bsize s) (L ++ M) a + o))) ∧
    frameG r' = frameG r ∧ r'.state = after r ∧ r'.rd_phase = false

variable {s : Spec} {f : Half} {to_ : Nat} {B L : List Nat} {S : Nat}

/-- Copying a block that has not been copied. -/
theorem copy_ok (so : Sound s f B) (hv : Halves f to_) {r0 r : Rtl} {a o : Nat} (ha : a ∈ B) (hl : Live s f a) (hn : a ∉ L) (ho : o ≤ bsize s a)
    (h : Com s f to_ B L S r0) (hst : r.state = .GC_COPY)
    (hm : r.heap_mem = lay r0.heap_mem (A (to_ + tot (bsize s) L)) 1 (fun i => encCell (s.heap (A (a + i)))))
    (h1 : r.gc.rd = 0) (h2 : r.gc.copy_valid = false) (h3 : r.gc.wr = 0)
    (hC : frameC r = (frameG r0, r0.gc.free, BitVec.ofNat 19 a, r0.gc.free, BitVec.ofNat 16 (bsize s a), encCell (s.heap (A a)),
      enc (.block (A (to_ + tot (bsize s) L + o))))) :
    Ev code size r (Forwarded s f to_ B L S a o r0) := by
  have hb := so.blocks.mem ha
  have hfit := h.mem.fits_new so ha hn
  have ht := hv.top; have hap := hv.apart; have htop := so.top; have hroom := so.room
  have hF := hC
  simp only [frameC, Prod.mk.injEq] at hC
  obtain ⟨hG, hfree, hobj, hnew, hsize, hhdr, hval⟩ := hC
  rw [h.free] at hnew
  have hdr0 : s.heap (A a) = .hdr (BitVec.ofNat 16 (bsize s a)) (btag s a) := hb.2.2.1
  refine (copy_loop' a (to_ + tot (bsize s) L) (bsize s a) (fun i => encCell (s.heap (A (a + i)))) r0.heap_mem hb.2.2.2.2 (by omega) (by omega) (by omega)
    (fun i hi => h.mem.white a ha hn i hi) _ 0 (by omega) r hst hobj hnew hsize h1 (fun _ => ⟨h2, h3⟩) (fun h => absurd rfl h) hm hF).trans ?_
  rintro r1 ⟨hst1, hrd1, hc1, hm1, hF1⟩
  have hF1' := hF1
  simp only [frameC, Prod.mk.injEq] at hF1'
  refine (verify_loop (bsize s a) hb.2.2.2.2 _ _ (bsize s a + 1) 0 (by omega) r1 hst1 hrd1 hF1'.2.2.2.2.1 hc1 hm1 hF1).trans ?_
  rintro r2 ⟨hst2, hrd2, hms2, hm2, hF2⟩
  simp only [frameC, Prod.mk.injEq] at hF2
  obtain ⟨hG2, hfree2, hobj2, hnew2, hsize2, hhdr2, hval2⟩ := hF2
  rw [h.free] at hfree2 hnew2
  have hq2 : quiet r2 = true := by simp only [quiet, hst2]
  -- facts that need only the frame
  have fr : ∀ x : Rtl, frameG x = frameG r0 → x.gc.semi = BitVec.ofNat 19 f.semi ∧ x.gc.from_lo = BitVec.ofNat 19 f.lo ∧
      x.gc.to_lo = BitVec.ofNat 19 to_ ∧ x.gc.return_to_scan = r0.gc.return_to_scan := by
    intro x hx
    simp only [frameG, kept, Prod.mk.injEq] at hx
    exact ⟨hx.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h.semi, hx.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h.from_lo,
      hx.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans h.to_lo, hx.2.2.2.2.2.2.2.2.2.2⟩
  have copyw : ∀ i, i ≤ bsize s a → lay r0.heap_mem (A (to_ + tot (bsize s) L)) (bsize s a + 1) (fun i => encCell (s.heap (A (a + i))))
      (A (to_ + tot (bsize s) L + i)) = encCell (s.heap (A (a + i))) := by
    intro i hi
    have e : (A (to_ + tot (bsize s) L + i) - A (to_ + tot (bsize s) L)).toNat = i := by
      rw [BitVec.toNat_sub, A_toNat (by omega), A_toNat (by omega)]; omega
    simp only [lay, e]; rw [if_pos (by omega)]
  have copyr : ∀ n, n < 2 ^ 18 → ¬ (to_ + tot (bsize s) L ≤ n ∧ n ≤ to_ + tot (bsize s) L + bsize s a) →
      lay r0.heap_mem (A (to_ + tot (bsize s) L)) (bsize s a + 1) (fun i => encCell (s.heap (A (a + i)))) (A n) = r0.heap_mem (A n) := by
    intro n hn' hx
    have e : (A n - A (to_ + tot (bsize s) L)).toNat = (2 ^ 18 - (to_ + tot (bsize s) L) + n) % 2 ^ 18 := by
      rw [BitVec.toNat_sub, A_toNat hn', A_toNat (by omega)]
    simp only [lay, e]; rw [if_neg (by omega)]
  have pn : posn (bsize s) (L ++ [a]) a = tot (bsize s) L := posn_new hn []
  have tn : tot (bsize s) (L ++ [a]) = tot (bsize s) L + 1 + bsize s a := by rw [tot_append]; simp only [tot]; omega
  have live' : ∀ x, x ∈ L ++ [a] → Live s f x := by
    intro x hx; rcases List.mem_append.1 hx with hx | hx
    · exact h.live x hx
    · simp at hx; subst hx; exact hl
  by_cases hz : bsize s a = 0
  · -- an empty block
    have c0 : (r2.gc.size = 0#16) = True := by rw [hsize2, hz]; simp
    have e : Vm.step r2 = { r2 with
        rd_phase := false
        heap_mem := write r2.heap_mem (A a) (emptyMark (to_ + tot (bsize s) L))
        gc := { r2.gc with free := BitVec.ofNat 19 (to_ + tot (bsize s) (L ++ [a])) }
        state := after r2 } := by
      have e1 : BitVec.ofNat 19 (to_ + tot (bsize s) L) + 1#19 = BitVec.ofNat 19 (to_ + (tot (bsize s) L + 1 + 0)) := by bv_omega
      simp only [Vm.step, vm_edge, gc_edge, hst2, hms2, Bool.not_false, if_true, BitVec.ofNat_eq_ofNat, c0, hobj2, hnew2, hfree2, ofNat19, tn, hz, e1]; rfl
    refine Ev.step hq2 e (.here ⟨[a], ?_, by simp, ?_, hG2, ?_, rfl⟩)
    · obtain ⟨g1, g2, g3, g4⟩ := fr r2 hG2
      refine ⟨g1, g2, g3, rfl, ?_, (by have := h.bound; rw [tn]; omega), live'⟩
      refine h.mem.push so hv h.bound ha hn ?_ (fun h0 => absurd hz h0) (fun _ => ?_) ?_
      · intro i hi
        simp only [write]; rw [if_neg, hm2, copyw i hi]
        rw [A_inj (by omega) (by omega)]; omega
      · simp only [write, if_true]
      · intro n hn' h4 _ h6
        simp only [write]; rw [if_neg, hm2, copyr n hn' h6]
        rw [A_inj hn' (by omega)]; exact h4
    · show r2.gc.new = _; rw [hval2, pn]
    · show after r2 = after r0; simp only [after, (fr r2 hG2).2.2.2]
  · have c0 : (r2.gc.size = 0#16) = False := by
      refine eq_false fun e => ?_
      rw [hsize2] at e; have := congrArg BitVec.toNat e; simp only [BitVec.toNat_ofNat] at this; omega
    have hdrw : ((hdr_size r2.gc.hdr ++ 255#8 ++ hdr_tag r2.gc.hdr : BitVec 32).setWidth 36 : W) = markedHeader (bsize s a) (btag s a).toNat := by
      rw [hhdr2, hdr0, hdr_size_enc, hdr_tag_enc, markedHeader]; simp
    refine Ev.step hq2 (r1 := { r2 with
        rd_phase := false
        heap_mem := write r2.heap_mem (A a) (markedHeader (bsize s a) (btag s a).toNat)
        gc := { r2.gc with mark_second := true } })
      (by simp only [Vm.step, vm_edge, gc_edge, hst2, hms2, Bool.not_false, if_true, BitVec.ofNat_eq_ofNat, c0, if_false, hobj2, ofNat19]; rw [hdrw]) ?_
    have e : Vm.step { r2 with
        rd_phase := false
        heap_mem := write r2.heap_mem (A a) (markedHeader (bsize s a) (btag s a).toNat)
        gc := { r2.gc with mark_second := true } } =
        { r2 with
          rd_phase := false
          heap_mem := write (write r2.heap_mem (A a) (markedHeader (bsize s a) (btag s a).toNat)) (A (a + 1)) (enc (.block (A (to_ + tot (bsize s) L))))
          gc := { r2.gc with mark_second := true, free := BitVec.ofNat 19 (to_ + tot (bsize s) (L ++ [a])) }
          state := after r2 } := by
      have e1 : BitVec.ofNat 19 (to_ + tot (bsize s) L) + 1#19 + (BitVec.ofNat 16 (bsize s a)).setWidth 19 =
          BitVec.ofNat 19 (to_ + (tot (bsize s) L + 1 + bsize s a)) := by
        have := hb.2.2.2.2
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      simp only [Vm.step, vm_edge, gc_edge, hst2, Bool.not_true, Bool.false_eq_true, if_false, BitVec.ofNat_eq_ofNat, hobj2, hnew2, hfree2, hsize2,
        ofNat19, A_succ, tn, e1]; rfl
    refine Ev.step (by simp only [quiet, hst2]) e (.here ⟨[a], ?_, by simp, ?_, hG2, ?_, rfl⟩)
    · obtain ⟨g1, g2, g3, g4⟩ := fr r2 hG2
      refine ⟨g1, g2, g3, rfl, ?_, (by have := h.bound; rw [tn]; omega), live'⟩
      refine h.mem.push so hv h.bound ha hn ?_ (fun _ => ⟨?_, ?_⟩) (fun h0 => absurd h0 hz) ?_
      · intro i hi
        simp only [write]; rw [if_neg, if_neg, hm2, copyw i hi]
        · rw [A_inj (by omega) (by omega)]; omega
        · rw [A_inj (by omega) (by omega)]; omega
      · simp only [write]; rw [if_neg, if_pos trivial]
        rw [A_inj (by omega) (by omega)]; omega
      · simp only [write, if_true]
      · intro n hn' h4 h5 h6
        simp only [write]; rw [if_neg, if_neg, hm2, copyr n hn' h6]
        · rw [A_inj hn' (by omega)]; exact h4
        · rw [A_inj hn' (by omega)]; exact h5 hz
    · show r2.gc.new = _; rw [hval2, pn]
    · show after r2 = after r0; simp only [after, (fr r2 hG2).2.2.2]

/-- S_GC_FWD on a pointer to a block's own header. -/
theorem fwd_block (so : Sound s f B) (hv : Halves f to_) {r : Rtl} {a o : Nat} (ha : a ∈ B) (hl : Live s f a) (ho : o ≤ bsize s a)
    (h : Com s f to_ B L S r) (hst : r.state = .GC_FWD) (hrd : r.rd_phase = false)
    (hval : r.gc.val = enc (.block (A a))) (hoff : r.gc.infix_off = BitVec.ofNat 16 o) :
    Ev code size r (Forwarded s f to_ B L S a o r) := by
  have hb := so.blocks.mem ha
  have ht := hv.top; have htop := so.top; have hroom := so.room
  have hz : bsize s a < 65536 := hb.2.2.2.2
  have hdr0 : s.heap (A a) = .hdr (BitVec.ofNat 16 (bsize s a)) (btag s a) := hb.2.2.1
  refine Ev.step (by simp only [quiet, hst]) (r1 := { r with hm_rd_a := r.heap_mem (A a), rd_phase := true, gc := { r.gc with hm_rd_b := r.heap_mem (A (a + 1)) } })
    (by simp only [step, vm_edge, gc_edge, hst, hrd, Bool.not_false, if_true, hval, Heap_index_enc, BitVec.ofNat_eq_ofNat, A_succ]) ?_
  have hq : ∀ x y z, quiet { r with hm_rd_a := x, rd_phase := y, gc := { r.gc with hm_rd_b := z } } = true := by intros; simp only [quiet, hst]
  by_cases hL : a ∈ L
  · have hp := posn_le (sz := bsize s) hL
    have hfit := h.mem.fits so
    by_cases h0 : bsize s a = 0
    · have hw := h.mem.empty a hL h0
      obtain rfl : o = 0 := by omega
      refine Ev.step (hq _ _ _) rfl (.here ⟨[], ?_, by simpa using hL, ?_, ?_, ?_, ?_⟩)
      · rw [List.append_nil]
        have : Com s f to_ B L S r := h
        simp only [step, vm_edge, gc_edge, hst, Bool.not_true, Bool.false_eq_true, if_false, hw, empty_top, if_true]
        exact ⟨h.semi, h.from_lo, h.to_lo, h.free, h.mem, h.bound, h.live⟩
      · simp only [step, vm_edge, gc_edge, hst, Bool.not_true, Bool.false_eq_true, if_false, hw, empty_top, if_true, empty_ptr, List.append_nil, Nat.add_zero]
      · simp only [step, vm_edge, gc_edge, hst, Bool.not_true, Bool.false_eq_true, if_false, hw, empty_top, if_true]; rfl
      · simp only [step, vm_edge, gc_edge, hst, Bool.not_true, Bool.false_eq_true, if_false, hw, empty_top, if_true]; rfl
      · simp only [step, vm_edge, gc_edge, hst, Bool.not_true, Bool.false_eq_true, if_false, hw, empty_top, if_true]
    · obtain ⟨hw1, hw2⟩ := h.mem.mark a hL h0
      have t1 := marked_top (bsize s a) (btag s a).toNat hz (btag s a).isLt
      have t2 : (hdr_tag (markedHeader (bsize s a) (btag s a).toNat) = 249#8) = False := by
        rw [marked_tag _ _ hz (btag s a).isLt]; refine eq_false fun e => hb.2.2.2.1 ?_
        rw [show infixTag = 249#8 from rfl, ← e]; simp
      have t3 := marked_colour (bsize s a) (btag s a).toNat hz (btag s a).isLt
      have hnew : enc (.block (A (to_ + posn (bsize s) L a))) + off4 (BitVec.ofNat 16 o) = enc (.block (A (to_ + posn (bsize s) L a + o))) :=
        ptr_add _ _ (by omega) (by omega)
      refine Ev.step (hq _ _ _) rfl (.here ⟨[], ?_, by simpa using hL, ?_, ?_, ?_, ?_⟩)
      · rw [List.append_nil]
        simp only [step, vm_edge, gc_edge, hst, Bool.not_true, Bool.false_eq_true, if_false, hw1, t1, BitVec.ofNat_eq_ofNat, t2, t3, if_true]
        exact ⟨h.semi, h.from_lo, h.to_lo, h.free, h.mem, h.bound, h.live⟩
      · simp only [step, vm_edge, gc_edge, hst, Bool.not_true, Bool.false_eq_true, if_false, hw1, hw2, t1, BitVec.ofNat_eq_ofNat, t2, t3, if_true, List.append_nil, hoff, hnew]
      · simp only [step, vm_edge, gc_edge, hst, Bool.not_true, Bool.false_eq_true, if_false, hw1, t1, BitVec.ofNat_eq_ofNat, t2, t3, if_true]; rfl
      · simp only [step, vm_edge, gc_edge, hst, Bool.not_true, Bool.false_eq_true, if_false, hw1, t1, BitVec.ofNat_eq_ofNat, t2, t3, if_true]; rfl
      · simp only [step, vm_edge, gc_edge, hst, Bool.not_true, Bool.false_eq_true, if_false, hw1, t1, BitVec.ofNat_eq_ofNat, t2, t3, if_true]
  · have hfit := h.mem.fits_new so ha hL
    have hw := h.mem.white a ha hL 0 (Nat.zero_le _)
    rw [Nat.add_zero, hdr0] at hw
    have t1 := hdr_top (BitVec.ofNat 16 (bsize s a)) (btag s a)
    have t2 : (hdr_tag (encCell (.hdr (BitVec.ofNat 16 (bsize s a)) (btag s a))) = 249#8) = False := by
      rw [hdr_tag_enc]; exact eq_false hb.2.2.2.1
    have t3 : ((encCell (.hdr (BitVec.ofNat 16 (bsize s a)) (btag s a))).extractLsb' 8 8 = 255#8) = False := by
      rw [hdr_colour]; exact eq_false (by decide)
    have hnew : Ptr_of_heap_index (A (to_ + tot (bsize s) L)) + off4 (BitVec.ofNat 16 o) = enc (.block (A (to_ + tot (bsize s) L + o))) :=
      ptr_add _ _ (by omega) (by omega)
    have hobj : (A a).setWidth 19 = BitVec.ofNat 19 a := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
    refine Ev.step (hq _ _ _) rfl (copy_ok so hv (r0 := r) ha hl hL ho h ?_ ?_ ?_ ?_ ?_ ?_)
    all_goals simp only [step, vm_edge, gc_edge, hst, Bool.not_true, Bool.false_eq_true, if_false, hw, t1, BitVec.ofNat_eq_ofNat, t2, t3]
    · rw [lay_one, Nat.add_zero, hdr0, h.free, ofNat19]
    · simp only [frameC, frameG, kept, hval, Heap_index_enc, hdr_size_enc, h.free, ofNat19, hoff, hnew, hobj, hdr0]

/-- S_GC_FWD on any pointer into the half in use. -/
theorem fwd_ok (so : Sound s f B) (hv : Halves f to_) {r : Rtl} {b : BitVec 18} (hin : f.has b) (hg : Good s f B (.block b)) (hl : Live s f (base s b))
    (h : Com s f to_ B L S r) (hst : r.state = .GC_FWD) (hrd : r.rd_phase = false) (hval : r.gc.val = enc (.block b)) (hoff : r.gc.infix_off = 0) :
    Ev code size r fun r' => ∃ M, Com s f to_ B (L ++ M) S r' ∧ Black s f (L ++ M) (.block b) ∧ r'.gc.new = enc (forward s f to_ (L ++ M) (.block b)) ∧
      frameG r' = frameG r ∧ r'.state = after r ∧ r'.rd_phase = false := by
  obtain ⟨g1, g2, g3, g4⟩ := (hg b rfl).1 hin
  have hb := so.blocks.mem g1
  have hblt := b.isLt; have hroom := so.room
  have fin : ∀ r', Forwarded s f to_ B L S (base s b) (inner s b) r r' → ∃ M, Com s f to_ B (L ++ M) S r' ∧ Black s f (L ++ M) (.block b) ∧
      r'.gc.new = enc (forward s f to_ (L ++ M) (.block b)) ∧ frameG r' = frameG r ∧ r'.state = after r ∧ r'.rd_phase = false := by
    rintro r' ⟨M, h1, h2, h3, h4⟩
    refine ⟨M, h1, fun b' e _ => by cases e; exact h2, ?_, h4⟩
    rw [h3]; simp only [forward]; rw [if_pos hin]
  by_cases hi : inner s b = 0
  · refine (fwd_block so hv g1 hl (by omega) h hst hrd ?_ (by rw [hoff, hi]; rfl)).mono fin
    rw [hval, show base s b = b.toNat from by omega, A_of]
  · -- an infix header: go back to the block's
    obtain ⟨n, hn, hn'⟩ : ∃ n : BitVec 16, s.heap b = .hdr n infixTag ∧ inner s b = n.toNat := by
      unfold inner at hi ⊢
      split at hi
      · rename_i n t hh
        split at hi
        · rename_i ht; subst ht; exact ⟨n, hh, by simp⟩
        · exact absurd rfl hi
      · exact absurd rfl hi
    have hw : r.heap_mem b = encCell (.hdr n infixTag) := by
      have eb : A (base s b + inner s b) = b := by rw [g2, A_of]
      by_cases hL : base s b ∈ L
      · have := h.mem.rest _ hL (inner s b) (by omega) g3; rw [eb, hn] at this; exact this
      · have := h.mem.white _ g1 hL (inner s b) g3; rw [eb, hn] at this; exact this
    have t1 := hdr_top n infixTag
    have t2 : (hdr_tag (encCell (.hdr n infixTag)) = 249#8) = True := by rw [hdr_tag_enc]; exact eq_true rfl
    have hsub : enc (.block b) - off4 n = enc (.block (A (base s b))) := by
      rw [ptr_sub b n (by omega)]; congr 3; omega
    refine Ev.step (by simp only [quiet, hst]) (r1 := { r with hm_rd_a := r.heap_mem b, rd_phase := true, gc := { r.gc with hm_rd_b := r.heap_mem (b + 1#18) } })
      (by simp only [step, vm_edge, gc_edge, hst, hrd, Bool.not_false, if_true, hval, Heap_index_enc, BitVec.ofNat_eq_ofNat]) ?_
    refine Ev.step (by simp only [quiet, hst]) (r1 := { r with
        hm_rd_a := r.heap_mem b
        rd_phase := false
        gc := { r.gc with hm_rd_b := r.heap_mem (b + 1#18), val := enc (.block (A (base s b))), infix_off := n } }) ?_ ?_
    · simp only [step, vm_edge, gc_edge, hst, Bool.not_true, Bool.false_eq_true, if_false, hw, t1, t2, if_true, hdr_size_enc, hval, hsub, hoff,
        BitVec.ofNat_eq_ofNat, BitVec.zero_add]
    · refine (fwd_block (r := { r with hm_rd_a := _, rd_phase := false, gc := { r.gc with hm_rd_b := _, val := _, infix_off := n } }) so hv g1 hl g3
        ⟨h.semi, h.from_lo, h.to_lo, h.free, h.mem, h.bound, h.live⟩ hst rfl rfl (by rw [hn']; simp)).mono fin

end Vm
