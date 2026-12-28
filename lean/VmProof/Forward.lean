import VmProof.Copy
/-
The hardware's S_GC_FWD, S_GC_COPY, S_GC_VERIFY and S_GC_MARK: forwarding one pointer.
-/
namespace Vm
set_option linter.unusedSimpArgs false
variable {code : Code} {size : Nat}

/-- From `r` the machine gets to `P`, whatever its fetch unit is doing. -/
def Ev (code : Code) (size : Nat) (r : Rtl) (P : Rtl → Prop) : Prop :=
  ∀ p, ∃ m r' p', cycles code size m ⟨r, code p, p⟩ = ⟨r', code p', p'⟩ ∧ P r'

theorem Ev.here {r : Rtl} {P : Rtl → Prop} (h : P r) : Ev code size r P := fun p => ⟨0, r, p, rfl, h⟩
theorem Ev.trans {r : Rtl} {P Q : Rtl → Prop} (h : Ev code size r P) (g : ∀ r', P r' → Ev code size r' Q) : Ev code size r Q := by
  intro p
  obtain ⟨a, r1, p1, e1, h1⟩ := h p
  obtain ⟨b, r2, p2, e2, h2⟩ := g r1 h1 p1
  exact ⟨a + b, r2, p2, by rw [cycles_add, e1, e2], h2⟩
theorem Ev.step {r r1 : Rtl} {P : Rtl → Prop} (hq : quiet r = true) (e : step r = r1) (h : Ev code size r1 P) : Ev code size r P := by
  intro p
  have e1 : ∃ p1, cycle code size ⟨r, code p, p⟩ = ⟨r1, code p1, p1⟩ := by
    simp only [cycle, quiet_edge _ _ _ r hq, e]; exact ⟨_, rfl⟩
  obtain ⟨p1, e1⟩ := e1
  obtain ⟨m, r', p', e', h'⟩ := h p1
  exact ⟨m + 1, r', p', by rw [cycles, e1, e'], h'⟩
/-- S_GC_DONE, too, does not look at the fetch unit. -/
theorem Ev.step_done {r r1 : Rtl} {P : Rtl → Prop} (hq : r.state = .GC_DONE) (e : Vm.step r = r1) (h : Ev code size r1 P) : Ev code size r P := by
  intro p
  have e1 : ∃ p1, cycle code size ⟨r, code p, p⟩ = ⟨r1, code p1, p1⟩ := by
    have : ∀ v o d, vm_edge v o d r = Vm.step r := by intro v o d; simp only [Vm.step, vm_edge, hq]
    simp only [cycle, this, e]; exact ⟨_, rfl⟩
  obtain ⟨p1, e1⟩ := e1
  obtain ⟨m, r', p', e', h'⟩ := h p1
  exact ⟨m + 1, r', p', by rw [cycles, e1, e'], h'⟩
theorem Ev.mono {r : Rtl} {P Q : Rtl → Prop} (h : Ev code size r P) (g : ∀ r', P r' → Q r') : Ev code size r Q :=
  h.trans fun r' hr => .here (g r' hr)

/-- What the collector never touches: the interrupted instruction, and where the halves are. -/
def kept (r : Rtl) := (r.opcode, r.imm, r.imm2, r.nvars, r.offset, r.alloc_wosize, r.alloc_tag, r.pc, r.sp, r.extra_args, r.trapsp, r.gc.need,
  r.gc.heap_lo, r.gc.semi, r.gc.from_lo, r.gc.to_lo)
/-- What forwarding one pointer does not touch. -/
def frameG (r : Rtl) := (kept r, r.accu, r.env, r.stack_mem, r.globals_mem, r.gc.phase, r.gc.i, r.gc.scan, r.gc.j, r.gc.scan_size, r.gc.return_to_scan)
/-- What copying a block's fields does not touch. -/
def frameC (r : Rtl) := (frameG r, r.gc.free, r.gc.obj, r.gc.new_idx, r.gc.size, r.gc.hdr, r.gc.new)

/-! ### Words -/

theorem ofNat19 (n : Nat) : (BitVec.ofNat 19 n).setWidth 18 = A n := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
theorem A_add (a i : Nat) (hi : i < 65536) : A a + 1#18 + (BitVec.ofNat 16 i).setWidth 18 = A (a + (i + 1)) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
theorem A_add17 (a i : Nat) (hi : i < 131072) : A a + (BitVec.ofNat 17 i).setWidth 18 = A (a + i) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
theorem A_succ (a : Nat) : A a + 1#18 = A (a + 1) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
theorem A_plus (a i : Nat) : A a + A i = A (a + i) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem top_bit (x : W) (h : x.toNat < 2 ^ 35) : x.getLsbD 35 = false := by
  rw [BitVec.getLsbD]; exact Nat.testBit_lt_two_pow h

theorem hdr_top (n : BitVec 16) (t : BitVec 8) : (encCell (.hdr n t)).getLsbD 35 = false := by
  apply top_bit; rw [hdr_toNat]; have := n.isLt; have := t.isLt; omega

theorem hdr_colour (n : BitVec 16) (t : BitVec 8) : (encCell (.hdr n t)).extractLsb' 8 8 = 0#8 := by
  apply BitVec.eq_of_toNat_eq
  have := t.isLt
  rw [BitVec.extractLsb'_toNat, hdr_toNat, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]; omega

theorem marked_toNat (n t : Nat) (hn : n < 65536) (ht : t < 256) : (markedHeader n t).toNat = n * 65536 + 255 * 256 + t := by
  simp only [markedHeader, BitVec.toNat_setWidth, BitVec.toNat_append, BitVec.toNat_ofNat]
  rw [← Nat.shiftLeft_add_eq_or_of_lt (by omega), ← Nat.shiftLeft_add_eq_or_of_lt (by omega)]
  simp only [Nat.shiftLeft_eq]; omega
theorem marked_top (n t : Nat) (hn : n < 65536) (ht : t < 256) : (markedHeader n t).getLsbD 35 = false := by
  apply top_bit; rw [marked_toNat n t hn ht]; omega
theorem marked_colour (n t : Nat) (hn : n < 65536) (ht : t < 256) : (markedHeader n t).extractLsb' 8 8 = 255#8 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, marked_toNat n t hn ht, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]; omega
theorem marked_tag (n t : Nat) (hn : n < 65536) (ht : t < 256) : hdr_tag (markedHeader n t) = BitVec.ofNat 8 t := by
  apply BitVec.eq_of_toNat_eq
  rw [hdr_tag, BitVec.extractLsb'_toNat, marked_toNat n t hn ht, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]; omega

theorem ptr_toNat (p : BitVec 18) : (Ptr_of_heap_index p).toNat = 4 * p.toNat := enc_block_toNat p

theorem empty_toNat (p : Nat) : (emptyMark p).toNat = 2 ^ 35 + 4 * (A p).toNat := by
  have hp := (A p).isLt
  have h : (1#36 <<< 35) &&& Ptr_of_heap_index (A p) = 0#36 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_and]
    by_cases h35 : i = 35
    · subst h35; rw [top_bit (Ptr_of_heap_index (A p)) (by rw [ptr_toNat]; omega)]; simp
    · have : (1#36 <<< 35).getLsbD i = false := by
        rw [BitVec.getLsbD_shiftLeft]; have : i < 35 := by omega
        simp [this]
      rw [this]; simp
  rw [emptyMark, ← BitVec.add_eq_or_of_and_eq_zero _ _ h, BitVec.toNat_add, ptr_toNat]
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq] at hp ⊢; omega
theorem empty_top (p : Nat) : (emptyMark p).getLsbD 35 = true := by
  have hp := (A p).isLt
  rw [BitVec.getLsbD, empty_toNat, Nat.testBit_eq_decide_div_mod_eq]
  simp only [decide_eq_true_eq]; omega
theorem empty_ptr (p : Nat) : ((emptyMark p).setWidth 35).setWidth 36 = enc (.block (A p)) := by
  have hp := (A p).isLt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, empty_toNat, enc_block_toNat]; omega

theorem off4_toNat (o : BitVec 16) : (off4 o).toNat = 4 * o.toNat := by
  have := o.isLt
  simp only [off4, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, Nat.shiftLeft_eq]; omega
theorem ptr_add (p o : Nat) (ho : o < 65536) (hp : p + o < 2 ^ 18) : enc (.block (A p)) + off4 (BitVec.ofNat 16 o) = enc (.block (A (p + o))) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, enc_block_toNat, enc_block_toNat, off4_toNat, A_toNat (by omega), A_toNat hp, BitVec.toNat_ofNat]; omega
theorem ptr_sub (b : BitVec 18) (n : BitVec 16) (h : n.toNat ≤ b.toNat) : enc (.block b) - off4 n = enc (.block (A (b.toNat - n.toNat))) := by
  have := b.isLt; have := n.isLt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, enc_block_toNat, enc_block_toNat, off4_toNat, A_toNat (by omega)]; omega

/-- `gc_points_to_from` on what a word can hold. -/
theorem points_block (g : Gc) (f : Half) (hf : g.from_lo = BitVec.ofNat 19 f.lo) (hs : g.semi = BitVec.ofNat 19 f.semi) (ht : f.lo + f.semi < 2 ^ 18)
    (b : BitVec 18) : points_to_from g (enc (.block b)) = decide (f.has b) := by
  have hb := b.isLt
  have e0 : (enc (.block b)).getLsbD 0 = false := by rw [enc_bit0]
  have e31 : (enc (.block b)).getLsbD 31 = false := by
    rw [BitVec.getLsbD, enc_block_toNat]; exact Nat.testBit_lt_two_pow (by omega)
  have es : (enc (.block b) >>> 2).toNat = b.toNat := by
    rw [BitVec.toNat_ushiftRight, enc_block_toNat, Nat.shiftRight_eq_div_pow]; omega
  simp only [points_to_from, e0, e31, hf, hs, Bool.not_false, Bool.true_and, BitVec.le_def, BitVec.lt_def, es, Half.has, BitVec.toNat_add,
    BitVec.toNat_setWidth, BitVec.toNat_ofNat, ← Bool.decide_and]
  congr 1; apply propext
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> omega

theorem points_odd (g : Gc) (w : W) (h : w.getLsbD 0 = true) : points_to_from g w = false := by
  simp only [points_to_from, h, Bool.not_true, Bool.false_and]

theorem points_other (g : Gc) (v : Value) (h : ∀ b, v ≠ .block b) : points_to_from g (enc v) = false := by
  cases v with
  | int n => exact points_odd _ _ (by rw [enc_bit0])
  | block b => exact absurd rfl (h b)
  | code p =>
    have : (enc (.code p)).getLsbD 31 = true := by
      have := p.isLt
      rw [BitVec.getLsbD, enc_code_toNat, Nat.testBit_eq_decide_div_mod_eq]; simp only [decide_eq_true_eq]; omega
    simp only [points_to_from, this, Bool.not_true, Bool.false_and, Bool.and_false]

/-! ### Copying a block -/

theorem copy_loop' (a q n : Nat) (w : Nat → W) (m0 : BitVec 18 → W) (hn : n < 65536) (hq : q + n < 2 ^ 18) (ha : a + n < 2 ^ 18)
    (hap : a + n < q ∨ q + n < a) (hw : ∀ i, i ≤ n → m0 (A (a + i)) = w i) (F : _)
    (k : Nat) (hk : k ≤ n) (r : Rtl) (hst : r.state = .GC_COPY)
    (ho : r.gc.obj = BitVec.ofNat 19 a) (hi : r.gc.new_idx = BitVec.ofNat 19 q) (hs : r.gc.size = BitVec.ofNat 16 n)
    (h1 : r.gc.rd = BitVec.ofNat 16 k) (h2 : k = 0 → r.gc.copy_valid = false ∧ r.gc.wr = 0)
    (h3 : k ≠ 0 → r.gc.copy_valid = true ∧ r.gc.wr = BitVec.ofNat 16 (k - 1) ∧ r.gc.hm_rd_b = w k)
    (hm : r.heap_mem = lay m0 (A q) (max 1 k) w) (hF : frameC r = F) :
    Ev code size r fun r' => r'.state = .GC_VERIFY ∧ r'.rd_phase = false ∧ r'.gc.chk_f = 0 ∧ r'.heap_mem = lay m0 (A q) (n + 1) w ∧ frameC r' = F := by
  have hq' : quiet r = true := by simp only [quiet, hst]
  -- the read port does not see what has been written
  have rd : ∀ c i, c ≤ n + 1 → i ≤ n → lay m0 (A q) c w (A (a + i)) = w i := by
    intro c i hc hi'
    simp only [lay]; rw [if_neg, hw i hi']
    have : (A (a + i) - A q).toNat = (2 ^ 18 - q + (a + i)) % 2 ^ 18 := by
      rw [BitVec.toNat_sub, A_toNat (by omega), A_toNat (by omega)]
    rw [this]; omega
  generalize hmm : n - k = m
  induction m generalizing k r with
  | zero =>
    obtain rfl : k = n := by omega
    have c1 : (r.gc.rd < r.gc.size) = False := by rw [h1, hs]; exact eq_false (BitVec.lt_irrefl _)
    by_cases hz : k = 0
    · obtain ⟨h4, h5⟩ := h2 hz
      have c2 : ((0#16 = r.gc.size) ∧ r.gc.rd = r.gc.size) = True := by rw [h1, hs, hz]; simp
      refine Ev.step hq' rfl (.here ⟨?_, ?_, ?_, ?_, ?_⟩)
      · simp only [step, vm_edge, gc_edge, hst, h4, h5, Bool.false_eq_true, if_false, BitVec.ofNat_eq_ofNat, c2, if_true]
      · simp only [step, vm_edge, gc_edge, hst]
      · simp only [step, vm_edge, gc_edge, hst, h4, h5, Bool.false_eq_true, if_false, BitVec.ofNat_eq_ofNat, c2, if_true]
      · simp only [step, vm_edge, gc_edge, hst, h4, Bool.false_eq_true, if_false, hm, hz]; rfl
      · rw [← hF]; simp only [step, vm_edge, gc_edge, hst]; rfl
    · obtain ⟨h4, h5, h6⟩ := h3 hz
      have e5 : BitVec.ofNat 16 (k - 1) + 1#16 = BitVec.ofNat 16 k := by bv_omega
      have c2 : ((BitVec.ofNat 16 (k - 1) + 1#16 = r.gc.size) ∧ r.gc.rd = r.gc.size) = True := by rw [h1, hs, e5]; simp
      refine Ev.step hq' rfl (.here ⟨?_, ?_, ?_, ?_, ?_⟩)
      · simp only [step, vm_edge, gc_edge, hst, h4, h5, if_true, BitVec.ofNat_eq_ofNat, c2]
      · simp only [step, vm_edge, gc_edge, hst]
      · simp only [step, vm_edge, gc_edge, hst, h4, h5, if_true, BitVec.ofNat_eq_ofNat, c2]
      · simp only [step, vm_edge, gc_edge, hst, h4, h5, h6, if_true, hm, hi, ofNat19, BitVec.ofNat_eq_ofNat]
        rw [A_add _ _ (by omega), show k - 1 + 1 = k from by omega, lay_succ _ _ k _ (by omega), A_plus, show max 1 k = k from by omega]
      · rw [← hF]; simp only [step, vm_edge, gc_edge, hst]; rfl
  | succ m ih =>
    have hkn : k < n := by omega
    have c1 : (r.gc.rd < r.gc.size) = True := by
      rw [h1, hs]; exact eq_true (by rw [BitVec.lt_def]; simp only [BitVec.toNat_ofNat]; omega)
    have c3 : (r.gc.rd = r.gc.size) = False := by
      rw [h1, hs]; refine eq_false fun e => ?_
      have := congrArg BitVec.toNat e; simp only [BitVec.toNat_ofNat] at this; omega
    have e1 : BitVec.ofNat 16 k + 1#16 = BitVec.ofNat 16 (k + 1) := by bv_omega
    refine Ev.step hq' rfl (ih (k + 1) (by omega) _ ?_ ?_ ?_ ?_ ?_ (fun h => by omega) (fun _ => ⟨?_, ?_, ?_⟩) ?_ ?_ ?_ (by omega))
    · simp only [step, vm_edge, gc_edge, hst, c3, and_false, if_false]
    · simp only [step, vm_edge, gc_edge, hst, ho]
    · simp only [step, vm_edge, gc_edge, hst, hi]
    · simp only [step, vm_edge, gc_edge, hst, hs]
    · simp only [step, vm_edge, gc_edge, hst, c1, decide_true, if_true]; rw [h1]; exact e1
    · simp only [step, vm_edge, gc_edge, hst, c1, decide_true]
    · simp only [step, vm_edge, gc_edge, hst, Nat.add_sub_cancel]
      by_cases hz : k = 0
      · obtain ⟨h4, h5⟩ := h2 hz; simp only [h4, h5, hz, Bool.false_eq_true, if_false]; rfl
      · obtain ⟨h4, h5, h6⟩ := h3 hz
        simp only [h4, h5, if_true, BitVec.ofNat_eq_ofNat]; bv_omega
    · simp only [step, vm_edge, gc_edge, hst, c1, decide_true, if_true]
      simp only [h1, ho, ofNat19, BitVec.ofNat_eq_ofNat, hm]
      rw [A_add _ _ (by omega)]; exact rd (max 1 k) (k + 1) (by omega) (by omega)
    · simp only [step, vm_edge, gc_edge, hst, hm, hi, ofNat19, BitVec.ofNat_eq_ofNat]
      by_cases hz : k = 0
      · obtain ⟨h4, h5⟩ := h2 hz; simp only [h4, hz, Bool.false_eq_true, if_false]; rfl
      · obtain ⟨h4, h5, h6⟩ := h3 hz
        simp only [h4, h5, h6, if_true]
        rw [A_add _ _ (by omega), show k - 1 + 1 = k from by omega, show max 1 (k + 1) = k + 1 from by omega, lay_succ _ _ k _ (by omega), A_plus,
          show max 1 k = k from by omega]
    · rw [← hF]; simp only [step, vm_edge, gc_edge, hst]; rfl
    · simp only [quiet, step, vm_edge, gc_edge, hst, c3, and_false, if_false]

/-- S_GC_VERIFY only looks. -/
theorem verify_loop (n : Nat) (hn : n < 65536) (m0 : BitVec 18 → W) (F : _) (d c : Nat) (hc : c + d = n + 1) (r : Rtl) (hst : r.state = .GC_VERIFY)
    (hrd : r.rd_phase = false) (hs : r.gc.size = BitVec.ofNat 16 n) (h1 : r.gc.chk_f = BitVec.ofNat 17 c) (hm : r.heap_mem = m0) (hF : frameC r = F) :
    Ev code size r fun r' => r'.state = .GC_MARK ∧ r'.rd_phase = false ∧ r'.gc.mark_second = false ∧ r'.heap_mem = m0 ∧ frameC r' = F := by
  have hq' : quiet r = true := by simp only [quiet, hst]
  induction d generalizing c r with
  | zero =>
    have c1 : (r.gc.size.setWidth 17 < r.gc.chk_f) = True := by
      rw [h1, hs]; exact eq_true (by rw [BitVec.lt_def]; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega)
    refine Ev.step hq' rfl (.here ?_)
    simp only [step, vm_edge, gc_edge, hst, c1, if_true]
    exact ⟨trivial, trivial, trivial, hm, hF⟩
  | succ d ih =>
    have c1 : (r.gc.size.setWidth 17 < r.gc.chk_f) = False := by
      rw [h1, hs]; exact eq_false (by rw [BitVec.lt_def]; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega)
    have e1 : BitVec.ofNat 17 c + 1#17 = BitVec.ofNat 17 (c + 1) := by bv_omega
    refine Ev.step hq' (r1 := { r with hm_rd_a := _, rd_phase := true, gc := { r.gc with hm_rd_b := _ } })
      (by simp only [step, vm_edge, gc_edge, hst, c1, if_false, hrd, Bool.not_false, if_true]; rfl) ?_
    refine Ev.step (r1 := { r with hm_rd_a := _, rd_phase := false, gc := { r.gc with hm_rd_b := _, chk_f := _ } }) (by simp only [quiet, hst])
      (by simp only [step, vm_edge, gc_edge, hst, c1, if_false, Bool.not_true, Bool.false_eq_true]; rfl) ?_
    exact ih (c + 1) (by omega) _ hst rfl hs (by simp only [h1, BitVec.ofNat_eq_ofNat, e1]) hm hF (by simp only [quiet, hst])

end Vm
