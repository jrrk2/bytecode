import VmProof.Div
/-
Running the hardware model symbolically: what "the hardware represents this state" means, and how to
follow it for some cycles whatever its fetch unit happens to be doing.
-/
namespace Vm
set_option linter.unusedSimpArgs false

/-- The hardware registers and memories hold the specification's state; every other register is `j`'s. -/
def rep (s : Spec) (j : Rtl) : Rtl :=
  { j with
    pc := s.pc
    accu := enc s.accu
    env := enc s.env
    extra_args := s.extra
    trapsp := s.trap
    sp := s.sp
    hp := s.hp
    hp_limit := s.limit
    stack_mem := fun a => enc (s.stack a)
    globals_mem := fun a => enc (s.globals a)
    heap_mem := fun a => encCell (s.heap a) }

/-- In state `st`, holding `s`. -/
def At (st : St) (s : Spec) (r : Rtl) : Prop := ∃ j, r = { rep s j with state := st, rd_phase := false }

theorem At.intro {st : St} {s : Spec} {r : Rtl} (h1 : r.state = st) (h2 : r.rd_phase = false) (h3 : r.pc = s.pc)
    (h4 : r.accu = enc s.accu) (h5 : r.env = enc s.env) (h6 : r.extra_args = s.extra) (h7 : r.sp = s.sp) (h8 : r.hp = s.hp)
    (h9 : r.hp_limit = s.limit) (h10 : r.stack_mem = fun a => enc (s.stack a)) (h11 : r.globals_mem = fun a => enc (s.globals a))
    (h12 : r.heap_mem = fun a => encCell (s.heap a)) (h13 : r.trapsp = s.trap) : At st s r := by
  refine ⟨r, ?_⟩
  cases r; simp only [rep] at *; subst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13; rfl

/-- The machine, about to fetch, represents `s`. -/
def Ref (code : Code) (s : Spec) (y : Sys) : Prop := At .FETCH s y.vm ∧ y.code_q = code y.code_q_pc

theorem cycles_add (code : Code) (size m n : Nat) (y : Sys) :
    cycles code size (m + n) y = cycles code size n (cycles code size m y) := by
  induction m generalizing y with
  | zero => simp [cycles]
  | succ m ih => rw [Nat.succ_add]; exact ih _

/-- Which half of the heap is in use. -/
def half (r : Rtl) := (r.gc.heap_lo, r.gc.semi, r.gc.from_lo)

/-- No state but S_GC_DONE changes that. -/
theorem edge_half (v o : Bool) (d : BitVec 32) (r : Rtl) (h : r.state ≠ .GC_DONE) : half (vm_edge v o d r) = half r := by
  have first : ∀ op w (r : Rtl), half (set_first op w r) = half r := by intro op w r; cases op <;> rfl
  have last : ∀ op w (r : Rtl), half (set_last op w r) = half r := by intro op w r; cases op <;> rfl
  have ex : half (exec_body r) = half r := by
    cases ho : r.opcode
    case bin b => cases b <;> simp only [exec_body, ho, half, apply_ite Rtl.gc, apply_ite Gc.heap_lo, apply_ite Gc.semi, apply_ite Gc.from_lo, ite_self]
    case cmp c => cases c <;> simp only [exec_body, ho, half, apply_ite Rtl.gc, apply_ite Gc.heap_lo, apply_ite Gc.semi, apply_ite Gc.from_lo, ite_self]
    all_goals simp only [exec_body, ho, half, apply_ite Rtl.gc, apply_ite Gc.heap_lo, apply_ite Gc.semi, apply_ite Gc.from_lo, ite_self]
  cases hs : r.state <;> first | (exact absurd hs h) | skip
  case EXEC => simp only [vm_edge, hs, exec_arm]; split <;> first | rfl | exact ex
  case FETCH => simp only [vm_edge, hs]; repeat' (first | rfl | split)
  case DECIDE_IMM => simp only [vm_edge, hs, apply_ite half, first]; simp only [half, apply_ite Rtl.gc, apply_ite Gc.heap_lo, apply_ite Gc.semi, apply_ite Gc.from_lo, ite_self]
  case FETCH_IMM => simp only [vm_edge, hs, apply_ite half, last]; simp only [half, apply_ite Rtl.gc, apply_ite Gc.heap_lo, apply_ite Gc.semi, apply_ite Gc.from_lo, ite_self]
  all_goals simp only [vm_edge, hs, gc_edge, alloc_field, half, apply_ite Rtl.gc, apply_ite Gc.heap_lo, apply_ite Gc.semi, apply_ite Gc.from_lo, ite_self]

/-- From `r`, whatever address `p` the fetch unit read last, the machine gets to `P` within `n` cycles. -/
def Reach (code : Code) (size n : Nat) (r : Rtl) (P : Rtl → Prop) : Prop :=
  ∀ p, ∃ m r' p', m ≤ n ∧ cycles code size m ⟨r, code p, p⟩ = ⟨r', code p', p'⟩ ∧ P r' ∧ half r' = half r

variable {code : Code} {size : Nat}

theorem Reach.here {n : Nat} {r : Rtl} {P : Rtl → Prop} (h : P r) : Reach code size n r P :=
  fun p => ⟨0, r, p, Nat.zero_le _, rfl, h, rfl⟩

theorem Reach.trans {m n : Nat} {r : Rtl} {P Q : Rtl → Prop} (h : Reach code size m r P)
    (g : ∀ r', P r' → Reach code size n r' Q) : Reach code size (m + n) r Q := by
  intro p
  obtain ⟨a, r1, p1, l1, e1, h1, k1⟩ := h p
  obtain ⟨b, r2, p2, l2, e2, h2, k2⟩ := g r1 h1 p1
  exact ⟨a + b, r2, p2, by omega, by rw [cycles_add, e1, e2], h2, k2.trans k1⟩

theorem Reach.mono {m n : Nat} {r : Rtl} {P : Rtl → Prop} (h : Reach code size m r P) (l : m ≤ n) : Reach code size n r P := by
  intro p; obtain ⟨a, r1, p1, l1, e, h1⟩ := h p; exact ⟨a, r1, p1, by omega, e, h1⟩

/-- States that do not look at the fetch unit, and leave the heap where it is. -/
def quiet (r : Rtl) : Bool :=
  match r.state with
  | .FETCH | .DECIDE_IMM | .FETCH_IMM | .SWITCH_JUMP => false
  | .GC_DONE => false                   -- the only state that changes which half of the heap is in use
  | .ALLOC_FIELD => r.alloc_nfuncs == 0 || r.alloc_prefix ≤ r.alloc_i || r.alloc_phase != 1
  | _ => true

/-- The edge without the fetch unit. -/
def step (r : Rtl) : Rtl := vm_edge true false 0 r

theorem quiet_edge (v o : Bool) (d : BitVec 32) (r : Rtl) (h : quiet r = true) : vm_edge v o d r = step r := by
  unfold step
  cases hs : r.state <;> simp only [quiet, hs] at h <;> simp only [vm_edge, hs] <;> try contradiction
  -- S_ALLOC_FIELD
  simp only [alloc_field]
  by_cases h1 : r.alloc_nfuncs = 0
  · simp only [h1, ne_eq, not_true_eq_false, decide_false, Bool.false_and, if_false, Bool.false_eq_true]
  · by_cases h2 : r.alloc_prefix ≤ r.alloc_i
    · have h3 : ¬ r.alloc_i < r.alloc_prefix := by rw [BitVec.lt_def]; rw [BitVec.le_def] at h2; omega
      simp only [h3, decide_false, Bool.and_false, Bool.false_and, if_false, Bool.false_eq_true]
    · by_cases h3 : r.alloc_phase = 1
      · simp [h2, h3] at h; exact absurd h h1
      · have h4 : (r.alloc_phase == 1) = false := beq_eq_false_iff_ne.2 h3
        simp only [h4, Bool.and_false, Bool.false_and, if_false, Bool.false_eq_true, h3]

theorem Reach.step {n : Nat} {r : Rtl} {P : Rtl → Prop} (hq : quiet r = true) (h : Reach code size n (step r) P) :
    Reach code size (n + 1) r P := by
  intro p
  have e : ∃ p1, cycle code size ⟨r, code p, p⟩ = ⟨Vm.step r, code p1, p1⟩ := by
    simp only [cycle, quiet_edge _ _ _ r hq]; exact ⟨_, rfl⟩
  obtain ⟨p1, e⟩ := e
  obtain ⟨m, r', p', l, e', h', k⟩ := h p1
  refine ⟨m + 1, r', p', by omega, by rw [cycles, e, e'], h', k.trans (edge_half _ _ _ r fun e => ?_)⟩
  simp only [quiet, e, Bool.false_eq_true] at hq

/-! ### Fetch and operands -/

/-- At S_EXEC: the operands are in their registers and pc is past them. -/
def atExec (code : Code) (s : Spec) (op : Op) (j : Rtl) : Rtl :=
  let base : Rtl := { rep s j with
    state := .EXEC, opcode := op, rd_phase := false, imm := 0, nvars := 0, offset := 0, alloc_wosize := 0, alloc_tag := 0 }
  if has_imm8 op then set_last op (code (s.pc + 1)) { base with pc := s.pc + 2 }
  else if has_imm16 op then set_last op (code (s.pc + 2)) (set_first op (code (s.pc + 1)) { base with pc := s.pc + 3 })
  else { base with pc := s.pc + 1 }

theorem pc_succ_ne (p : BitVec 24) : (p + 1 == p) = false := by
  rw [beq_eq_false_iff_ne]; intro h; have := congrArg BitVec.toNat h
  rw [BitVec.toNat_add] at this; have := p.isLt; simp at *

theorem atExec_half (s : Spec) (op : Op) (j : Rtl) : half (atExec code s op j) = half j := by
  cases op <;> first | rfl | (rename_i k; cases k <;> rfl)

/-- S_FETCH, S_DECIDE_IMM and S_FETCH_IMM, from any state of the fetch unit. -/
theorem fetch_ok {s : Spec} {y : Sys} {op : Op} (h : Ref code s y)
    (hpc : s.pc.toNat < size) (hsp : 256 ≤ s.sp.toNat) (hop : decode ((code s.pc).setWidth 8) = some op) :
    ∃ n p j, 0 < n ∧ n ≤ 5 ∧ cycles code size n y = ⟨atExec code s op j, code p, p⟩ ∧ half (atExec code s op j) = half y.vm := by
  obtain ⟨vm, q, p⟩ := y
  obtain ⟨⟨j, hj⟩, hq⟩ := h
  simp only at hj hq; subst hj; subst hq
  have hsp' : ¬ s.sp < 256#15 := by simp [BitVec.lt_def]; omega
  have hs : ¬ size ≤ s.pc.toNat := by omega
  have a2 : s.pc + 1 + 1 = s.pc + 2 := by rw [BitVec.add_assoc]; rfl
  have a3 : s.pc + 2 + 1 = s.pc + 3 := by rw [BitVec.add_assoc]; rfl
  have ne2 : (s.pc + 2 == s.pc + 1) = false := by rw [← a2]; exact pc_succ_ne (s.pc + 1)
  -- with the opcode already in the fetch unit
  have go : ∃ n p j', 0 < n ∧ n ≤ 4 ∧
      cycles code size n ⟨{ rep s j with state := .FETCH, rd_phase := false }, code s.pc, s.pc⟩ = ⟨atExec code s op j', code p, p⟩ ∧ half (atExec code s op j') = half j := by
    have e1 : cycle code size ⟨{ rep s j with state := .FETCH, rd_phase := false }, code s.pc, s.pc⟩ =
        ⟨{ rep s j with state := .DECIDE_IMM, rd_phase := false, opcode := op, imm := 0, nvars := 0, offset := 0,
                        alloc_wosize := 0, alloc_tag := 0, pc := s.pc + 1 }, code (s.pc + 1), s.pc + 1⟩ := by
      simp only [cycle, vm_edge, rep, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, if_false, if_true, ge_iff_le,
        hs, hsp', hop, decide_false]
    by_cases i8 : has_imm8 op = true
    · refine ⟨4, s.pc + 2, j, by omega, by omega, ?_, atExec_half ..⟩
      simp only [cycles, e1]
      simp only [cycle, vm_edge, rep, i8, a2, a3, ne2, beq_self_eq_true, Bool.not_true, Bool.not_false,
        Bool.false_eq_true, if_false, if_true, atExec]
    · by_cases i16 : has_imm16 op = true
      · refine ⟨3, s.pc + 3, j, by omega, by omega, ?_, atExec_half ..⟩
        simp only [cycles, e1]
        cases op <;> first | (cases i16; done) | skip
        all_goals
          simp only [cycle, vm_edge, rep, has_imm8, has_imm16, set_first, set_last, a2, a3, beq_self_eq_true, Bool.not_true,
            Bool.not_false, Bool.false_eq_true, if_false, if_true, atExec]
      · refine ⟨2, s.pc + 2, j, by omega, by omega, ?_, atExec_half ..⟩
        simp only [cycles, e1]
        simp only [cycle, vm_edge, rep, i8, i16, a2, beq_self_eq_true, Bool.false_eq_true, if_false, if_true, atExec]
  by_cases h8 : p = s.pc
  · subst h8; obtain ⟨n, p, j', a, b, c, k⟩ := go; exact ⟨n, p, j', a, by omega, c, k⟩
  · obtain ⟨n, p', j', a, b, c, k⟩ := go
    refine ⟨1 + n, p', j', by omega, by omega, ?_, k⟩
    have hb : (p == s.pc) = false := by simp [h8]
    rw [cycles_add]
    have : cycles code size 1 ⟨{ rep s j with state := .FETCH, rd_phase := false }, code p, p⟩ =
        ⟨{ rep s j with state := .FETCH, rd_phase := false }, code s.pc, s.pc⟩ := by
      simp only [cycles, cycle, vm_edge, rep, hb, Bool.not_false, if_true, Bool.false_eq_true, if_false]
    rw [this, c]

theorem done_ok {s : Spec} {r : Rtl} {p : BitVec 24} (h : At .DONE s r) : Ref code s (cycle code size ⟨r, code p, p⟩) := by
  obtain ⟨j, rfl⟩ := h
  exact ⟨⟨j, rfl⟩, rfl⟩

end Vm
