import VmProof.Loops
/-
The allocator (S_ALLOC_HDR .. S_ALLOC_PUSH) and the instructions that use it: MAKEBLOCK, ATOM, CLOSURE,
CLOSUREREC and GRAB's partial application.
-/
namespace Vm
set_option linter.unusedSimpArgs false
variable {code : Code} {size : Nat}

/-- What S_EXEC asks of the allocator: a block of `size` fields, of which the first `pre` are the instruction's own
(code addresses, closinfo, environment) and the rest come from accu and the stack. -/
structure Plan where
  size : Nat
  tag : BitVec 32
  pre : Nat
  nf : Nat                -- CLOSUREREC's functions; 0 for the others
  useAccu : Bool
  cod : BitVec 24
  table : BitVec 24
  pushes : Bool
  returns : Bool

structure Plan.Ok (p : Plan) : Prop where
  size : p.size < 65536
  pre : p.pre ≤ p.size
  nf : p.nf < 256
  recPre : p.nf ≠ 0 → p.pre + 1 = 3 * p.nf
  accu : p.useAccu = true → p.pre < p.size

/-- The block in memory: its header, then the fields `f 0`, `f 1`, ... -/
def Plan.words (p : Plan) (f : Nat → Cell) (i : Nat) : Cell :=
  if i = 0 then .hdr (BitVec.ofNat 16 p.size) (p.tag.setWidth 8) else f (i - 1)

/-- The fields are what the allocator will compute. -/
structure Fields (code : Code) (t : Spec) (p : Plan) (f : Nat → Cell) : Prop where
  item : ∀ i, p.pre ≤ i → i < p.size → f i = .val (if p.useAccu then t.item (i - p.pre) else t.stack (t.sp + BitVec.ofNat 15 (i - p.pre)))
  pre : p.nf = 0 → ∀ i, i < p.pre → encCell (f i) = if i = 0 then Make_codeptr p.cod else if i = 1 then 5 else enc t.env
  recHdr : p.nf ≠ 0 → ∀ i, i < p.pre → (i + 1) % 3 = 0 → f i = .hdr (BitVec.ofNat 16 (3 * ((i + 1) / 3))) 249
  recCode : p.nf ≠ 0 → ∀ i, i < p.pre → (i + 1) % 3 = 1 →
    f i = .val (.code (target p.table (code (p.table + BitVec.ofNat 24 ((i + 1) / 3)))))
  recInfo : p.nf ≠ 0 → ∀ i, i < p.pre → (i + 1) % 3 = 2 → f i = .val (.int (BitVec.ofNat 31 (3 * (p.nf - (i + 1) / 3) - 1)))

/-- The allocator's registers. -/
def Plan.regs (p : Plan) (j : Rtl) : Rtl :=
  { j with
    alloc_wosize := BitVec.ofNat 32 p.size, alloc_tag := p.tag, alloc_prefix := BitVec.ofNat 16 p.pre, alloc_nfuncs := BitVec.ofNat 8 p.nf
    alloc_use_accu := p.useAccu, alloc_code := p.cod, alloc_table := p.table
    alloc_push_result := p.pushes, alloc_then_return := p.returns }

/-- S_ALLOC_FIELD with `i` fields written. -/
def fieldF (t : Spec) (p : Plan) (f : Nat → Cell) (i : Nat) (pc : BitVec 24) (r : Rtl) : Rtl :=
  p.regs { rep { t with pc := pc, heap := lay t.heap t.hp (i + 1) (p.words f) } r with
    state := .ALLOC_FIELD, rd_phase := false, alloc_base := t.hp.setWidth 32, alloc_i := BitVec.ofNat 16 i
    alloc_phase := BitVec.ofNat 2 ((i + 1) % 3), alloc_fn_i := BitVec.ofNat 8 ((i + 1) / 3), alloc_push_i := 0 }

theorem next_phase (i : Nat) : (if BitVec.ofNat 2 ((i + 1) % 3) = 2#2 then 0#2 else BitVec.ofNat 2 ((i + 1) % 3) + 1#2) = BitVec.ofNat 2 ((i + 1 + 1) % 3) := by
  have h : (i + 1) % 3 = 0 ∧ (i + 1 + 1) % 3 = 1 ∨ (i + 1) % 3 = 1 ∧ (i + 1 + 1) % 3 = 2 ∨ (i + 1) % 3 = 2 ∧ (i + 1 + 1) % 3 = 0 := by omega
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> decide

theorem next_fn (i : Nat) : (if BitVec.ofNat 2 ((i + 1) % 3) = 2#2 then BitVec.ofNat 8 ((i + 1) / 3) + 1#8 else BitVec.ofNat 8 ((i + 1) / 3)) = BitVec.ofNat 8 ((i + 1 + 1) / 3) := by
  have h : (i + 1) % 3 = 0 ∧ (i + 1 + 1) / 3 = (i + 1) / 3 ∨ (i + 1) % 3 = 1 ∧ (i + 1 + 1) / 3 = (i + 1) / 3 ∨
    (i + 1) % 3 = 2 ∧ (i + 1 + 1) / 3 = (i + 1) / 3 + 1 := by omega
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
  · rw [if_neg (by decide)]
  · rw [if_neg (by decide)]
  · rw [if_pos (by decide)]; bv_omega

theorem infix_offset (k : Nat) (h : k < 256) : (3#32 * (BitVec.ofNat 8 k).setWidth 32).setWidth 16 = BitVec.ofNat 16 (3 * k) := by
  have e : (BitVec.ofNat 8 k).setWidth 32 = BitVec.ofNat 32 k := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  rw [e]; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show k < 2 ^ 32 by omega)]; omega

theorem closinfo_eq (n k : Nat) (hn : n < 256) (hk : k < n) :
    (BitVec.ofNat 31 (3 * (n - k) - 1)).setWidth 36 = 3#36 * ((BitVec.ofNat 8 n).setWidth 36 - (BitVec.ofNat 8 k).setWidth 36) - 1#36 := by
  have e1 : (BitVec.ofNat 8 n).setWidth 36 - (BitVec.ofNat 8 k).setWidth 36 = BitVec.ofNat 36 (n - k) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have e2 : 3#36 * BitVec.ofNat 36 (n - k) = BitVec.ofNat 36 (3 * (n - k) - 1) + 1#36 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n - k < 2 ^ 36 by omega)]; omega
  rw [e1, e2, BitVec.add_sub_cancel]; apply BitVec.eq_of_toNat_eq
  have hb : 3 * (n - k) - 1 < 1000 := by omega
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  generalize 3 * (n - k) - 1 = m at hb; omega

/-- The write that ends each field, as a step of the invariant. -/
theorem field_write (t : Spec) (p : Plan) (f : Nat → Cell) (i : Nat) (v : W) (hi : i < 65536) (hv : encCell (f i) = v) :
    write (fun a => encCell (lay t.heap t.hp (i + 1) (p.words f) a)) ((t.hp.setWidth 32).setWidth 18 + 1#18 + (BitVec.ofNat 16 i).setWidth 18) v
      = fun a => encCell (lay t.heap t.hp (i + 1 + 1) (p.words f) a) := by
  have e : (t.hp.setWidth 32).setWidth 18 + 1#18 + (BitVec.ofNat 16 i).setWidth 18 = t.hp + BitVec.ofNat 18 (i + 1) := by bv_omega
  rw [← hv, e, write_cell, lay_succ _ _ (i + 1) _ (by omega)]
  simp only [Plan.words, Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel]

/-- One field: at most three cycles, a wait for the fetch unit included. -/
theorem field_ok (t : Spec) (p : Plan) (f : Nat → Cell) (ok : p.Ok) (hf : Fields code t p f) (i : Nat) (hi : i < p.size)
    (pc : BitVec 24) (r : Rtl) (hr : r = fieldF t p f i pc r) :
    Reach code size 3 r (fun r' => ∃ pc', (p.nf = 0 → pc' = pc) ∧ r' = fieldF t p f (i + 1) pc' r') := by
  have hs := ok.size
  have hp := ok.pre
  -- the comparisons, as facts about numbers
  have c1 : ((BitVec.ofNat 16 i).setWidth 32 = BitVec.ofNat 32 p.size) = False := by
    refine eq_false fun e => ?_
    have := congrArg BitVec.toNat e; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this; omega
  have c2 : (BitVec.ofNat 16 p.pre ≤ BitVec.ofNat 16 i) = (p.pre ≤ i) := by
    refine propext ?_; rw [BitVec.le_def]; simp only [BitVec.toNat_ofNat]; omega
  have c3 : (BitVec.ofNat 16 i < BitVec.ofNat 16 p.pre) = (i < p.pre) := by
    refine propext ?_; rw [BitVec.lt_def]; simp only [BitVec.toNat_ofNat]; omega
  have hi1 : BitVec.ofNat 16 i + 1#16 = BitVec.ofNat 16 (i + 1) := by bv_omega
  have ph := next_phase i
  have fn := next_fn i
  by_cases h1 : p.pre ≤ i
  · -- from accu or the stack
    have h2 : ¬ i < p.pre := by omega
    have h1' : (p.pre ≤ i) = True := eq_true h1
    have h2' : (i < p.pre) = False := eq_false h2
    have hit := hf.item i h1 hi
    by_cases h3 : p.useAccu = true ∧ i = p.pre
    · obtain ⟨h3, h4⟩ := h3
      have c4 : (BitVec.ofNat 16 i - BitVec.ofNat 16 p.pre == 0#16) = true := by rw [h4]; simp
      have hv : encCell (f i) = enc t.accu := by rw [hit, h3, h4]; simp [Spec.item, encCell]
      have hw := field_write t p f i _ (by omega) hv
      refine .mono (m := 1) ?_ (by omega)
      rw [hr]; simp only [fieldF, Plan.regs, rep]
      refine Reach.step ?_ (.here ⟨pc, fun _ => rfl, ?_⟩)
      · simp only [quiet, BitVec.ofNat_eq_ofNat, c2, h1', decide_true, Bool.or_true, Bool.true_or]
      · norm; simp only [alloc_field, BitVec.ofNat_eq_ofNat, c1, c2, c3, c4, h1', h2', h3, hi1, ph, fn, hw, if_false, if_true, decide_true, decide_false,
          Bool.and_true, Bool.true_and, Bool.not_true, Bool.false_and, Bool.and_false, Bool.false_eq_true, fieldF, Plan.regs, rep]
    · have c4 : (p.useAccu && (BitVec.ofNat 16 i - BitVec.ofNat 16 p.pre == 0#16)) = false := by
        by_cases h5 : p.useAccu = true
        · have h4 : i ≠ p.pre := fun e => h3 ⟨h5, e⟩
          have : ¬ BitVec.ofNat 16 i - BitVec.ofNat 16 p.pre = 0#16 := by
            intro e; have := congrArg BitVec.toNat e; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at this; omega
          simp [this]
        · simp only [h5, Bool.false_and]
      have hv : encCell (f i) = enc (t.stack (t.sp + (if p.useAccu = true then BitVec.ofNat 16 i - BitVec.ofNat 16 p.pre - 1#16
          else BitVec.ofNat 16 i - BitVec.ofNat 16 p.pre).setWidth 15)) := by
        rw [hit]; show enc _ = enc _
        by_cases h5 : p.useAccu = true
        · have h4 : i ≠ p.pre := fun e => h3 ⟨h5, e⟩
          have h6 : i - p.pre ≠ 0 := by omega
          have e : (BitVec.ofNat 16 i - BitVec.ofNat 16 p.pre - 1#16).setWidth 15 = BitVec.ofNat 15 (i - p.pre - 1) := by
            apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
          simp only [h5, if_true, Spec.item, h6, if_false, e]
        · have e : (BitVec.ofNat 16 i - BitVec.ofNat 16 p.pre).setWidth 15 = BitVec.ofNat 15 (i - p.pre) := by
            apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
          simp only [h5, if_false, Bool.false_eq_true, e]
      have hw := field_write t p f i _ (by omega) hv
      have hq : ∀ r : Rtl, r.state = .ALLOC_FIELD → r.alloc_prefix = BitVec.ofNat 16 p.pre → r.alloc_i = BitVec.ofNat 16 i → quiet r = true := by
        intro r e1 e2 e3; simp only [quiet, e1, e2, e3, c2, h1', decide_true, Bool.or_true, Bool.true_or]
      refine .mono (m := 1 + 1) ?_ (by omega)
      rw [hr]; simp only [fieldF, Plan.regs, rep]
      refine Reach.step (hq _ rfl rfl rfl) ?_
      norm; simp only [alloc_field, BitVec.ofNat_eq_ofNat, c1, c2, c3, c4, h1', h2', if_false, if_true, decide_true, decide_false,
          Bool.and_true, Bool.true_and, Bool.not_true, Bool.not_false, Bool.false_and, Bool.and_false, Bool.false_eq_true]
      refine Reach.step (hq _ rfl rfl rfl) (.here ⟨pc, fun _ => rfl, ?_⟩)
      norm; simp only [alloc_field, BitVec.ofNat_eq_ofNat, c1, c2, c3, c4, h1', h2', hi1, ph, fn, hw, if_false, if_true, decide_true, decide_false,
          Bool.and_true, Bool.true_and, Bool.not_true, Bool.not_false, Bool.false_and, Bool.and_false, Bool.false_eq_true, fieldF, Plan.regs, rep]
  · -- the instruction's own fields
    have h2 : i < p.pre := by omega
    have h1' : (p.pre ≤ i) = False := eq_false h1
    have h2' : (i < p.pre) = True := eq_true h2
    by_cases h0 : p.nf = 0
    · have c0 : (BitVec.ofNat 8 p.nf = 0#8) = True := by rw [h0]; simp
      have hv := hf.pre h0 i h2
      have z0 : (BitVec.ofNat 16 i = 0#16) = (i = 0) := by
        refine propext ⟨fun e => ?_, fun e => by rw [e]⟩
        have := congrArg BitVec.toNat e; simp only [BitVec.toNat_ofNat] at this; omega
      have z1 : (BitVec.ofNat 16 i = 1#16) = (i = 1) := by
        refine propext ⟨fun e => ?_, fun e => by rw [e]⟩
        have := congrArg BitVec.toNat e; simp only [BitVec.toNat_ofNat] at this; omega
      have hw := field_write t p f i _ (by omega) hv
      simp only [BitVec.ofNat_eq_ofNat] at hw
      refine .mono (m := 1) ?_ (by omega)
      rw [hr]; simp only [fieldF, Plan.regs, rep]
      refine Reach.step ?_ (.here ⟨pc, fun _ => rfl, ?_⟩)
      · simp only [quiet, h0]; rfl
      · norm; simp only [alloc_field, BitVec.ofNat_eq_ofNat, ne_eq, c0, c1, c2, c3, z0, z1, h1', h2', hi1, ph, fn, hw, if_false, if_true, decide_true, decide_false,
          not_true_eq_false, Bool.and_true, Bool.true_and, Bool.not_true, Bool.false_and, Bool.and_false, Bool.false_eq_true, fieldF, Plan.regs, rep]
    · have hn := ok.nf
      have hpre := ok.recPre h0
      have c0 : (BitVec.ofNat 8 p.nf = 0#8) = False := by
        refine eq_false fun e => ?_
        have := congrArg BitVec.toNat e; simp only [BitVec.toNat_ofNat] at this; omega
      have hfn : (i + 1) / 3 < p.nf := by omega
      have h3 : (i + 1) % 3 = 0 ∨ (i + 1) % 3 = 1 ∨ (i + 1) % 3 = 2 := by omega
      rcases h3 with h3 | h3 | h3
      · -- an infix header
        have q0 : (BitVec.ofNat 2 ((i + 1) % 3) = 0#2) = True := by rw [h3]; simp
        have q1 : (BitVec.ofNat 2 ((i + 1) % 3) == 1#2) = false := by rw [h3]; rfl
        have hv : encCell (f i) = Make_header (3#32 * (BitVec.ofNat 8 ((i + 1) / 3)).setWidth 32) 249#32 := by
          rw [hf.recHdr h0 i h2 h3, Make_header_eq]
          have : (3#32 * (BitVec.ofNat 8 ((i + 1) / 3)).setWidth 32).setWidth 16 = BitVec.ofNat 16 (3 * ((i + 1) / 3)) := by
            exact infix_offset _ (by omega)
          rw [this]; rfl
        have hw := field_write t p f i _ (by omega) hv
        refine .mono (m := 1) ?_ (by omega)
        rw [hr]; simp only [fieldF, Plan.regs, rep]
        refine Reach.step ?_ (.here ⟨pc, fun _ => rfl, ?_⟩)
        · simp only [quiet, bne, BitVec.ofNat_eq_ofNat, q1, Bool.not_false, Bool.or_true]
        · norm; simp only [alloc_field, BitVec.ofNat_eq_ofNat, ne_eq, c0, c1, c2, c3, q0, q1, h1', h2', hi1, ph, fn, hw, if_false, if_true, decide_true, decide_false,
            not_true_eq_false, not_false_eq_true, Bool.and_true, Bool.true_and, Bool.not_true, Bool.false_and, Bool.and_false, Bool.false_eq_true, fieldF, Plan.regs, rep]
      · -- a code address: its offset is read from the instruction stream
        have q0 : (BitVec.ofNat 2 ((i + 1) % 3) = 0#2) = False := by rw [h3]; decide
        have q1 : (BitVec.ofNat 2 ((i + 1) % 3) = 1#2) = True := by rw [h3]; simp
        have q1' : (BitVec.ofNat 2 ((i + 1) % 3) == 1#2) = true := by rw [h3]; rfl
        have ht : (BitVec.ofNat 8 ((i + 1) / 3)).setWidth 24 = BitVec.ofNat 24 ((i + 1) / 3) := by
          apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
        generalize ha : p.table + BitVec.ofNat 24 ((i + 1) / 3) = at_
        have hv : encCell (f i) = Make_codeptr (p.table + (code at_).setWidth 24) := by
          rw [hf.recCode h0 i h2 h3, ha]; rfl
        have hw := field_write t p f i _ (by omega) hv
        -- once pc is at the entry
        let r1 : Rtl := { fieldF t p f i pc r with pc := at_, rd_phase := true }
        have e1 : ∀ v o d, vm_edge v o d r = r1 := by
          intro v o d
          rw [hr]
          simp only [r1, fieldF, Plan.regs, rep]
          norm; simp only [alloc_field, BitVec.ofNat_eq_ofNat, ne_eq, c0, c1, c2, c3, q0, q1, q1', h1', h2', ht, ha, if_false, if_true, decide_true, decide_false,
            not_true_eq_false, not_false_eq_true, Bool.and_true, Bool.true_and, Bool.not_true, Bool.not_false, Bool.false_and, Bool.and_false, Bool.true_or, Bool.false_eq_true]
        have e2 : ∀ o d, vm_edge false o d r1 = r1 := by
          intro o d
          simp only [r1, fieldF, Plan.regs, rep]
          norm; simp only [alloc_field, BitVec.ofNat_eq_ofNat, ne_eq, c0, c1, c2, c3, q0, q1, q1', h1', h2', ht, ha, if_false, if_true, decide_true, decide_false,
            not_true_eq_false, not_false_eq_true, Bool.and_true, Bool.true_and, Bool.not_true, Bool.not_false, Bool.false_and, Bool.and_false, Bool.or_true, Bool.false_eq_true]
        have e3 : ∀ o, ∃ r', vm_edge true o (code at_) r1 = r' ∧ r' = fieldF t p f (i + 1) at_ r' := by
          intro o
          refine ⟨_, rfl, ?_⟩
          simp only [r1, fieldF, Plan.regs, rep]
          norm; simp only [alloc_field, BitVec.ofNat_eq_ofNat, ne_eq, c0, c1, c2, c3, q0, q1, q1', h1', h2', ht, ha, hi1, ph, fn, hw, if_false, if_true, decide_true, decide_false,
            not_true_eq_false, not_false_eq_true, Bool.and_true, Bool.true_and, Bool.not_true, Bool.not_false, Bool.false_and, Bool.and_false, Bool.or_false, Bool.false_eq_true]
        have hpc : r1.pc = at_ := rfl
        have kh : ∀ {o : Bool} (r' : Rtl), vm_edge true o (code at_) r1 = r' → half r' = half r := by
          intro o r' e
          rw [← e, edge_half _ _ _ r1 (by show St.ALLOC_FIELD ≠ _; decide), ← e1 true false 0, edge_half _ _ _ r (by rw [hr]; show St.ALLOC_FIELD ≠ _; decide)]
        intro q
        obtain ⟨q1, e4⟩ : ∃ q1, cycle code size ⟨r, code q, q⟩ = ⟨r1, code q1, q1⟩ := by
          simp only [cycle, e1]; exact ⟨_, rfl⟩
        by_cases hq : q1 = at_
        · rw [hq] at e4
          obtain ⟨r', e5, e6⟩ := e3 (decide (at_.toNat ≥ size))
          refine ⟨2, r', at_ + 1, by omega, ?_, ⟨at_, fun h => absurd h h0, e6⟩, kh _ e5⟩
          simp only [cycles, e4]
          simp only [cycle, hpc, beq_self_eq_true, e5, if_true]
        · have hb : (q1 == at_) = false := by simp [hq]
          obtain ⟨r', e5, e6⟩ := e3 (decide (at_.toNat ≥ size))
          refine ⟨3, r', at_ + 1, by omega, ?_, ⟨at_, fun h => absurd h h0, e6⟩, kh _ e5⟩
          simp only [cycles, e4]
          simp only [cycle, hpc, hb, beq_self_eq_true, e2, e5, if_true, if_false, Bool.false_eq_true]
      · -- closinfo
        have q0 : (BitVec.ofNat 2 ((i + 1) % 3) = 0#2) = False := by rw [h3]; decide
        have q1 : (BitVec.ofNat 2 ((i + 1) % 3) = 1#2) = False := by rw [h3]; decide
        have q1' : (BitVec.ofNat 2 ((i + 1) % 3) == 1#2) = false := by rw [h3]; rfl
        have hv : encCell (f i) = (3#36 * ((BitVec.ofNat 8 p.nf).setWidth 36 - (BitVec.ofNat 8 ((i + 1) / 3)).setWidth 36) - 1#36) <<< 1 ||| 1#36 := by
          rw [hf.recInfo h0 i h2 h3]
          show ((BitVec.ofNat 31 _).setWidth 36 <<< 1) ||| 1#36 = _
          rw [closinfo_eq _ _ hn hfn]
        have hw := field_write t p f i _ (by omega) hv
        refine .mono (m := 1) ?_ (by omega)
        rw [hr]; simp only [fieldF, Plan.regs, rep]
        refine Reach.step ?_ (.here ⟨pc, fun _ => rfl, ?_⟩)
        · simp only [quiet, bne, BitVec.ofNat_eq_ofNat, q1', Bool.not_false, Bool.or_true]
        · norm; simp only [alloc_field, BitVec.ofNat_eq_ofNat, ne_eq, c0, c1, c2, c3, q0, q1, q1', h1', h2', hi1, ph, fn, hw, if_false, if_true, decide_true, decide_false,
            not_true_eq_false, not_false_eq_true, Bool.and_true, Bool.true_and, Bool.not_true, Bool.false_and, Bool.and_false, Bool.false_eq_true, fieldF, Plan.regs, rep]

/-- S_ALLOC_HDR, about to start. -/
def hdrF (t : Spec) (p : Plan) (r : Rtl) : Rtl := p.regs { rep t r with state := .ALLOC_HDR, rd_phase := false }

/-- S_ALLOC_DONE, with the block written. -/
def builtF (t : Spec) (p : Plan) (f : Nat → Cell) (pc : BitVec 24) (r : Rtl) : Rtl :=
  p.regs { rep { t with pc := pc, heap := lay t.heap t.hp (p.size + 1) (p.words f) } r with
    state := .ALLOC_DONE, rd_phase := false, alloc_base := t.hp.setWidth 32, alloc_push_i := 0 }

/-- The allocator from S_ALLOC_HDR to S_ALLOC_DONE. -/
theorem build_ok (t : Spec) (p : Plan) (f : Nat → Cell) (ok : p.Ok) (hf : Fields code t p f) (r : Rtl) (hr : r = hdrF t p r) :
    Reach code size (1 + (3 * p.size + 1)) r (fun r' => ∃ pc', (p.nf = 0 → pc' = t.pc) ∧ r' = builtF t p f pc' r') := by
  have hs := ok.size
  have start : Reach code size 1 r (fun r' => r' = fieldF t p f 0 t.pc r') := by
    rw [hr]; simp only [hdrF, Plan.regs, rep]
    refine Reach.step rfl (.here ?_)
    have hw : write (fun a => encCell (t.heap a)) t.hp (Make_header (BitVec.ofNat 32 p.size) p.tag) = fun a => encCell (lay t.heap t.hp (0 + 1) (p.words f) a) := by
      have : (BitVec.ofNat 32 p.size).setWidth 16 = BitVec.ofNat 16 p.size := by bv_omega
      rw [Make_header_eq, write_cell, lay_one, this]; rfl
    norm; simp only [hw, fieldF, Plan.regs, rep]; rfl
  refine start.trans fun r1 h1 => ?_
  have loop : ∀ m i, i + m = p.size → ∀ pc r, (p.nf = 0 → pc = t.pc) → r = fieldF t p f i pc r →
      Reach code size (3 * m + 1) r (fun r' => ∃ pc', (p.nf = 0 → pc' = t.pc) ∧ r' = builtF t p f pc' r') := by
    intro m
    induction m with
    | zero =>
      intro i hi pc r hpc hr
      obtain rfl : i = p.size := by omega
      have c1 : ((BitVec.ofNat 16 p.size).setWidth 32 = BitVec.ofNat 32 p.size) = True := by
        refine eq_true (BitVec.eq_of_toNat_eq ?_); simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
      have hq : quiet r = true := by
        have c2 : (BitVec.ofNat 16 p.pre ≤ BitVec.ofNat 16 p.size) = True := by
          have := ok.pre
          refine eq_true ?_; rw [BitVec.le_def]; simp only [BitVec.toNat_ofNat]; omega
        rw [hr]; simp only [quiet, fieldF, Plan.regs, rep, c2, decide_true, Bool.or_true, Bool.true_or]
      refine Reach.step hq (.here ⟨pc, hpc, ?_⟩)
      rw [hr]; simp only [fieldF, Plan.regs, rep]
      norm; simp only [alloc_field, c1, if_true, builtF, Plan.regs, rep]
      try rfl
    | succ m ih =>
      intro i hi pc r hpc hr
      rw [show 3 * (m + 1) + 1 = 3 + (3 * m + 1) from by omega]
      refine (field_ok t p f ok hf i (by omega) pc r hr).trans ?_
      rintro r' ⟨pc', h1, h2⟩
      exact ih (i + 1) (by omega) pc' r' (fun h => by rw [h1 h, hpc h]) h2
  exact loop p.size 0 (by omega) t.pc r1 (fun _ => rfl) h1

/-! ### Whether it fits -/

/-- S_EXEC of an instruction that allocates: to the collector if the block does not fit, else on. -/
theorem need_true {r : Rtl} (h0 : r.rd_phase = false) (hn : (alloc_need r).toNat ≠ 0)
    (h : r.hp_limit.toNat < r.hp.toNat + (alloc_need r).toNat) (hb : (alloc_need r).toNat < 2 ^ 31) :
    exec_arm r = { r with gc := { r.gc with need := alloc_need r }, state := .GC_START } := by
  have h1 : (alloc_need r != 0) = true := by
    rw [bne_iff_ne]; intro e; rw [e] at hn; exact hn rfl
  have h2 : (r.hp_limit.setWidth 32).ult (r.hp.setWidth 32 + alloc_need r) = true := by
    have := r.hp.isLt; have := r.hp_limit.isLt
    simp only [BitVec.ult, BitVec.toNat_setWidth, BitVec.toNat_add, decide_eq_true_eq]; omega
  simp only [exec_arm, h0, h1, h2, Bool.not_false, Bool.true_and, Bool.and_true, if_true]

theorem need_false {r : Rtl} (h : r.hp.toNat + (alloc_need r).toNat ≤ r.hp_limit.toNat) : exec_arm r = exec_body r := by
  have h2 : (r.hp_limit.setWidth 32).ult (r.hp.setWidth 32 + alloc_need r) = false := by
    have := r.hp.isLt; have := r.hp_limit.isLt
    simp only [BitVec.ult, BitVec.toNat_setWidth, BitVec.toNat_add, decide_eq_false_iff_not]; omega
  simp only [exec_arm, h2, Bool.and_false, Bool.false_eq_true, if_false]

theorem Does.after {n b : Nat} {s : Spec} {r : Rtl} {P : Rtl → Prop} {o : Outcome} (hq : quiet r = true) (h : Reach code size n (Vm.step r) P)
    (g : ∀ r', P r' → Does code size (some b) s r' o) : Does code size none s r o := by
  have go : ∀ Q : Rtl → Prop, (∀ r', P r' → ∃ m, (∀ k, some b = some k → m ≤ k) ∧ Reach code size m r' Q) →
      ∃ m, (∀ k, none = some k → m ≤ k) ∧ Reach code size m r Q := by
    intro Q hQ
    refine ⟨n + b + 1, (fun k e => by cases e), .step hq (h.trans fun r' hr => ?_)⟩
    obtain ⟨m, h1, h2⟩ := hQ r' hr
    exact h2.mono (h1 b rfl)
  cases o with
  | stuck => trivial
  | next s' => exact go _ g
  | uncaught s' => exact go _ g
  | heapFull => exact go _ g

/-- From S_EXEC, an instruction whose specification is `alloc` of the plan's block. -/
theorem alloc_ok (s t : Spec) (p : Plan) (f : Nat → Cell) (k : Spec → Outcome) (r : Rtl) (b : Nat)
    (hsz : p.size < 65536 → p.Ok) (hf : Fields code t p f) (hst : r.state = .EXEC) (hrd : r.rd_phase = false)
    (hkeep : ∃ pc, At .GC_START { s with pc := pc } { r with gc := { r.gc with need := alloc_need r }, state := .GC_START })
    (hneed : p.size < 65536 → (alloc_need r).toNat = p.size + 1) (hhp : r.hp = t.hp) (hlim : r.hp_limit = t.limit)
    (hexec : exec_body r = hdrF t p (exec_body r))
    (hdone : p.size < 65536 → ∀ pc r', (p.nf = 0 → pc = t.pc) → r' = builtF t p f pc r' →
      Does code size (some b) s r' (k { t with
        accu := .block t.hp
        hp := t.hp + BitVec.ofNat 18 (p.size + 1)
        heap := lay t.heap t.hp (p.size + 1) (p.words f) })) :
    Does code size none s r (t.alloc p.size (p.tag.setWidth 8) f k) := by
  unfold Spec.alloc
  have hstep : step r = exec_arm r := by simp only [step, vm_edge, hst]
  have hq : quiet r = true := by simp only [quiet, hst]
  split
  · trivial
  · rename_i h1
    have hlt : p.size < 65536 := by omega
    have hn := hneed hlt
    split
    · rename_i h2
      refine ⟨1, (fun k e => by cases e), Reach.step hq (.here ?_)⟩
      rw [hstep, need_true hrd (by omega) (by rw [hn, hhp, hlim]; omega) (by omega)]
      exact hkeep
    · rename_i h2
      have e : step r = exec_body r := by rw [hstep, need_false (by rw [hn, hhp, hlim]; omega)]
      have hb := build_ok (size := size) t p f (hsz hlt) hf (exec_body r) hexec
      rw [← e] at hb
      exact Does.after hq hb fun r' ⟨pc, h3, h4⟩ => hdone hlt pc r' h3 h4

/-! ### The instructions -/

theorem ofNat_toNat (x : BitVec 32) : BitVec.ofNat 32 x.toNat = x := by simp

/-- Fields that are all taken from accu and the stack. -/
theorem items_fields (code : Code) (t : Spec) (p : Plan) (h0 : p.nf = 0) (hp : p.pre = 0) (hu : p.useAccu = true) :
    Fields code t p (fun i => .val (t.item i)) :=
  { item := fun i _ _ => by simp only [hp, hu, if_true, Nat.sub_zero]
    pre := fun _ i hi => by omega
    recHdr := fun h => absurd h0 h, recCode := fun h => absurd h0 h, recInfo := fun h => absurd h0 h }

/-- MAKEBLOCK's plan. -/
def blockPlan (n : Nat) (tag : BitVec 32) (j : Rtl) : Plan :=
  { size := n, tag := tag, pre := 0, nf := 0, useAccu := true, cod := j.alloc_code, table := j.alloc_table, pushes := false, returns := false }

theorem block_done (s t : Spec) (n : Nat) (h1 : 1 ≤ n) (h2 : n < 65536) (tag : BitVec 32) (j : Rtl) (f : Nat → Cell) (pc : BitVec 24) (r' : Rtl)
    (hpc : pc = t.pc) (hr : r' = builtF t (blockPlan n tag j) f pc r') :
    Does code size (some 1) s r' (.next (Spec.drop { t with
      accu := .block t.hp, hp := t.hp + BitVec.ofNat 18 (n + 1), heap := lay t.heap t.hp (n + 1) ((blockPlan n tag j).words f) } n)) := by
  subst hpc
  refine ⟨1, (fun k e => by cases e; omega), ?_⟩
  rw [hr]; simp only [builtF, blockPlan, Plan.regs, rep]
  cyc
  finish
  · show enc (.block _) = enc (.block _)
    congr 2; bv_omega
  · show t.sp + _ = t.sp + _
    congr 1
    show (BitVec.ofNat 32 n - 0#32 - 1#32).setWidth 15 = BitVec.ofNat 15 (n - 1)
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  · show (t.hp.setWidth 32 + 1#32 + BitVec.ofNat 32 n).setWidth 18 = t.hp + BitVec.ofNat 18 (n + 1)
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem makeblock_ok' (s t : Spec) (n : Nat) (tag : BitVec 32) (j r : Rtl) (hst : r.state = .EXEC) (hrd : r.rd_phase = false)
    (hkeep : ∃ pc, At .GC_START { s with pc := pc } { r with gc := { r.gc with need := alloc_need r }, state := .GC_START })
    (hneed : n < 65536 → (alloc_need r).toNat = n + 1) (hhp : r.hp = t.hp) (hlim : r.hp_limit = t.limit)
    (hexec : exec_body r = hdrF t (blockPlan n tag j) (exec_body r)) :
    Does code size none s r (Spec.makeblock t n tag) := by
  unfold Spec.makeblock
  split
  · trivial
  · rename_i hn
    have ok : n < 65536 → (blockPlan n tag j).Ok := fun h =>
      { size := h, pre := Nat.zero_le _, nf := by simp [blockPlan], recPre := fun h => absurd rfl h, accu := fun _ => by simp only [blockPlan]; omega }
    by_cases hlt : n < 65536
    · exact alloc_ok s t (blockPlan n tag j) _ _ r 1 ok (items_fields code t _ rfl rfl rfl) hst hrd hkeep hneed hhp hlim hexec
        fun _ pc r' h1 h2 => block_done s t n (by omega) hlt tag j _ pc r' (h1 rfl) h2
    · unfold Spec.alloc; rw [if_pos (by omega)]; trivial

theorem makeblock1_ok (s : Spec) (j : Rtl) : Does code size none s (atExec code s .makeblock1 j) (exec code s .makeblock1) :=
  makeblock_ok' s { s with pc := s.pc + 2 } 1 _ j _ rfl rfl ⟨s.pc + 2, .intro rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl⟩ (fun _ => rfl) rfl rfl rfl
theorem makeblock2_ok (s : Spec) (j : Rtl) : Does code size none s (atExec code s .makeblock2 j) (exec code s .makeblock2) :=
  makeblock_ok' s { s with pc := s.pc + 2 } 2 _ j _ rfl rfl ⟨s.pc + 2, .intro rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl⟩ (fun _ => rfl) rfl rfl rfl
theorem makeblock3_ok (s : Spec) (j : Rtl) : Does code size none s (atExec code s .makeblock3 j) (exec code s .makeblock3) :=
  makeblock_ok' s { s with pc := s.pc + 2 } 3 _ j _ rfl rfl ⟨s.pc + 2, .intro rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl⟩ (fun _ => rfl) rfl rfl rfl
theorem makeblock_ok (s : Spec) (j : Rtl) : Does code size none s (atExec code s .makeblock j) (exec code s .makeblock) := by
  refine makeblock_ok' s { s with pc := s.pc + 3 } (code (s.pc + 1)).toNat _ j _ rfl rfl ⟨s.pc + 3, .intro rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl⟩ (fun h => ?_) rfl rfl ?_
  · show (code (s.pc + 1) + 1#32).toNat = _
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  · simp only [hdrF, blockPlan, Plan.regs, ofNat_toNat]; rfl

end Vm
