import Join
import VmProof
import Compiler
/-
From the hand-written model to the netlist: the netlist, with the fetch unit around it, follows the model cycle by cycle, so what is
proved of the model (`program_correct`, `phrase_on_rtl`) holds of the netlist.
-/
set_option linter.all false
namespace Net
open Vm

/-- The netlist on `code`, one state for each clock cycle: no reset, no loading, and the fetch unit, which is outside the netlist: a synchronous
memory, `q n` being the address its output came from.  Everything else that comes in is free. -/
structure Chip (code : Code) (size : Nat) (σ : Nat → S) (q : Nat → BitVec 24) : Prop where
  edge : ∀ n, ∃ i, σ (n + 1) = next (σ n) i
  run : ∀ n, Run (σ n)
  valid : ∀ n, (σ n).code_valid = BitVec.ofBool (q n == (σ n).pc_q)
  oob : ∀ n, (σ n).code_oob = BitVec.ofBool (decide ((q n).toNat ≥ size))
  rdata : ∀ n, (σ n).code_rdata = code (q n)
  fetch : ∀ n, q (n + 1) = if q n == (σ n).pc_q then (σ n).pc_q + 1 else (σ n).pc_q

/-- The model beside it. -/
structure Beside (code : Code) (s : S) (q : BitVec 24) (y : Sys) : Prop where
  rel : Rel s y.vm
  pc : y.code_q_pc = q
  word : y.code_q = code y.code_q_pc

theorem ofBool_beq (b : Bool) : (BitVec.ofBool b == 1#1) = b := by cases b <;> rfl
variable {code : Code} {size : Nat} {σ : Nat → S} {q : Nat → BitVec 24}

theorem edge_eq (C : Chip code size σ q) {n : Nat} {y : Sys} (b : Beside code (σ n) (q n) y) :
    (cycle code size y).vm = vm_edge ((σ n).code_valid == 1#1) ((σ n).code_oob == 1#1) (σ n).code_rdata y.vm := by
  rw [C.valid, C.oob, C.rdata, ofBool_beq, ofBool_beq, b.rel.pc]; simp only [cycle, b.pc, b.word]

theorem beside_next (C : Chip code size σ q) {n : Nat} {y : Sys} (b : Beside code (σ n) (q n) y) (live : ends y.vm.state = false)
    (out : (cycle code size y).vm.state ≠ .OUTSIDE) (prim : y.vm.state = .EXEC → y.vm.opcode = .ccall2 → Prim2 y.vm) :
    Beside code (σ (n + 1)) (q (n + 1)) (cycle code size y) := by
  obtain ⟨i, hi⟩ := C.edge n
  have e := edge_eq C b
  refine ⟨?_, ?_, rfl⟩
  · rw [hi, e]; rw [e] at out; exact step b.rel (C.run n) live out prim
  · rw [C.fetch, b.rel.pc]; simp only [cycle, b.pc]

/-! The ends of the model are ends. -/
def calm (r : Rtl) : Rtl := { r with rd_phase := false }
theorem end_stays {r : Rtl} (h : ends r.state = true) (v o : Bool) (d : BitVec 32) : vm_edge v o d r = calm r := by
  cases st : r.state <;> rw [st] at h <;> first | (cases h; done) | simp only [vm_edge, gc_edge, st, calm]
theorem ends_stay : ∀ (n : Nat) {y : Sys}, ends y.vm.state = true → calm (cycles code size n y).vm = calm y.vm
  | 0, _, _ => rfl
  | n + 1, y, h => by
    have e : (cycle code size y).vm = calm y.vm := end_stays h _ _ _
    have := ends_stay n (y := cycle code size y) (by rw [e]; exact h)
    rw [cycles, this, e]; rfl
theorem calm_state (r : Rtl) : (calm r).state = r.state := rfl
theorem cycles_succ (n : Nat) (y : Sys) : cycles code size (n + 1) y = cycle code size (cycles code size n y) := by
  have := cycles_add code size n 1 y; exact this

/-- C_CALL2 with a primitive that the model does not have: two edges on, the model says so. -/
theorem prim2_of {y : Sys} (e : y.vm.state = .EXEC) (o : y.vm.opcode = .ccall2)
    (h1 : (cycle code size y).vm.state ≠ .OUTSIDE) (h2 : (cycle code size y).vm.state = .EXEC → (cycle code size (cycle code size y)).vm.state ≠ .OUTSIDE) :
    Prim2 y.vm := by
  have gone : ∀ r : Rtl, r.state = .EXEC → r.opcode = .ccall2 → ¬ Prim2 r → r.rd_phase = true → ∀ v ob d, (vm_edge v ob d r).state = .OUTSIDE := by
    intro r e o np rp v ob d
    simp only [Prim2, not_or] at np
    obtain ⟨a, b, c, f, g, h, i⟩ := np
    simp [vm_edge, e, exec_arm, exec_body, o, rp, a, b, c, f, g, h, i]
  refine Classical.byContradiction fun np => ?_
  cases rp : y.vm.rd_phase
  · have np' := np
    simp only [Prim2, not_or] at np
    obtain ⟨a, b, c, f, g, h, i⟩ := np
    have k : (cycle code size y).vm = { y.vm with st_rd_a := y.vm.stack_mem y.vm.sp, rd_phase := true } := by
      simp [cycle, vm_edge, e, exec_arm, exec_body, Vm.alloc_need, o, rp, c]
    exact h2 (by rw [k]; exact e) (gone _ (by rw [k]; exact e) (by rw [k]; exact o) (by rw [k]; exact np') (by rw [k]) _ _ _)
  · exact h1 (gone _ e o np rp _ _ _)

/-- **The netlist follows the model.**  Start them together.  If the model is, after `N` cycles, anywhere but in the middle of an instruction it does
not have, then up to there the netlist is in the state the model says, on every cycle; or the machine has stopped (no stack, no memory, an
exception without a handler), and was up to that moment. -/
theorem follows (C : Chip code size σ q) {y : Sys} (b : Beside code (σ 0) (q 0) y) (N : Nat)
    (h : (cycles code size N y).vm.state ≠ .OUTSIDE) (h' : (cycles code size N y).vm.state ≠ .EXEC) :
    ∀ n, n ≤ N → (∀ m, m < n → ends (cycles code size m y).vm.state = false) → Beside code (σ n) (q n) (cycles code size n y) := by
  have back : ∀ m, m ≤ N → (cycles code size m y).vm.state ≠ .OUTSIDE := by
    intro m hm e
    have := ends_stay (code := code) (size := size) (N - m) (y := cycles code size m y) (by rw [e]; rfl)
    rw [← cycles_add, show m + (N - m) = N by omega] at this
    exact h (by rw [← calm_state, this, calm_state, e])
  intro n
  induction n with
  | zero => intro _ _; exact b
  | succ n ih =>
    intro hn hl
    have b := ih (by omega) fun m hm => hl m (by omega)
    rw [cycles_succ]
    refine beside_next C b (hl n (by omega)) ?_ fun e o => prim2_of (code := code) (size := size) e o ?_ (fun e2 => ?_)
    · rw [← cycles_succ]; exact back _ hn
    · rw [← cycles_succ]; exact back _ hn
    · rw [← cycles_succ] at e2
      have : n + 1 ≠ N := fun x => h' (x ▸ e2)
      rw [← cycles_succ, ← cycles_succ]; exact back _ (by omega)

/-- So where the model gets to, the netlist gets to. -/
theorem reaches (C : Chip code size σ q) {y : Sys} (b : Beside code (σ 0) (q 0) y) (N : Nat)
    (h : (cycles code size N y).vm.state ≠ .OUTSIDE) (h' : (cycles code size N y).vm.state ≠ .EXEC) :
    ∃ n, n ≤ N ∧ Beside code (σ n) (q n) (cycles code size n y) ∧ calm (cycles code size n y).vm = calm (cycles code size N y).vm ∧
      (ends (cycles code size N y).vm.state = false → n = N) := by
  by_cases l : ∃ m, m < N ∧ ends (cycles code size m y).vm.state = true
  · -- the first such cycle
    obtain ⟨m, hm, hl⟩ := l
    have : ∃ m, m < N ∧ ends (cycles code size m y).vm.state = true ∧ ∀ k, k < m → ends (cycles code size k y).vm.state = false := by
      induction m using Nat.strongRecOn with
      | ind m ih =>
        by_cases l : ∃ k, k < m ∧ ends (cycles code size k y).vm.state = true
        · obtain ⟨k, a, b⟩ := l; exact ih k a (by omega) b
        · exact ⟨m, hm, hl, fun k hk => by cases e : ends (cycles code size k y).vm.state; rfl; exact absurd ⟨k, hk, e⟩ l⟩
    obtain ⟨m, hm, hl, first⟩ := this
    have e := ends_stay (code := code) (size := size) (N - m) (y := cycles code size m y) hl
    rw [← cycles_add, show m + (N - m) = N by omega] at e
    refine ⟨m, by omega, follows C b N h h' m (by omega) first, e.symm, fun x => ?_⟩
    rw [← calm_state, e, calm_state, hl] at x; cases x
  · exact ⟨N, Nat.le_refl _, follows C b N h h' N (Nat.le_refl _) fun k hk => by
      cases e : ends (cycles code size k y).vm.state; rfl; exact absurd ⟨k, hk, e⟩ l, rfl, fun _ => rfl⟩

/-! ### What is proved of the model, of the netlist -/

/-- The netlist, about to fetch, holds the state `s` of the specification: its registers, the stack, the globals and the heap. -/
structure Holds (s : Spec) (n : S) : Prop where
  state : n.state_q = 0#7
  phase : n.rd_phase = 0#1
  pc : n.pc_q = s.pc
  accu : n.accu_q = enc s.accu
  env : n.env_q = enc s.env
  extra : n.extra_args_q = s.extra
  trap : n.trapsp_q = s.trap
  sp : n.sp_q = s.sp
  hp : n.hp_q = s.hp
  limit : n.hp_limit_q = s.limit
  stack : n.stack_mem = fun a => enc (s.stack a)
  globals : n.globals_mem = fun a => enc (s.globals a)
  heap : n.heap_mem = fun a => encCell (s.heap a)

theorem Holds.of {s : Spec} {n : S} {r : Rtl} (h : Rel n r) (a : At .FETCH s r) : Holds s n := by
  obtain ⟨j, rfl⟩ := a
  exact ⟨h.state, h.rd_phase, h.pc, h.accu, h.env, h.extra_args, h.trapsp, h.sp, h.hp, h.hp_limit, h.stack_mem, h.globals_mem, h.heap_mem⟩

/-- What the netlist needs besides, to start: it is not stopped, and the registers for an opcode and for the state after a read hold the code of one
(as after reset, when they are 0). -/
structure Sane (n : S) : Prop where
  op : ∃ op, decode n.opcode = some op
  halted : n.halted = 0#1
  dead : n.ecc_dead = 0#1
  uncaught : n.uncaught_exn = 0#1
  after : ∃ a, a ≠ St.UNCAUGHT ∧ n.next_state_after_mem = num a
  bound : ∃ b, b ≠ St.UNCAUGHT ∧ n.bound_next = num b

/-- A model state for such a state of the netlist. -/
theorem model_of {s : Spec} {n : S} {q : BitVec 24} (h : Holds s n) (g : Sane n) : ∃ y : Sys, Beside code n q y ∧ Ref code s y ∧
    y.vm.gc = (rtlOf n .neg .DONE .DONE).gc := by
  obtain ⟨op, ho⟩ := g.op; obtain ⟨a, a1, a2⟩ := g.after; obtain ⟨b, b1, b2⟩ := g.bound
  refine ⟨⟨rtlOf n op a b, code q, q⟩, ⟨rel_rtlOf h.state ho g.halted g.dead g.uncaught a2 b2 a1 b1, rfl, rfl⟩, ⟨At.intro rfl ?_ h.pc h.accu h.env h.extra h.sp h.hp h.limit h.stack h.globals h.heap h.trap, rfl⟩, rfl⟩
  show (n.rd_phase == 1#1) = false
  rw [h.phase]; rfl

/-- **Whole programs, on the netlist.**  If the specification of OCaml's bytecode goes from `s` to `s'` in `k` instructions, the netlist that Verilator
made from the RTL goes from holding `s` to holding `s'`. -/
theorem program_on_netlist {k : Nat} {s s' : Spec} (h : Runs code size k s s') (C : Chip code size σ q) (h0 : Holds s (σ 0)) (g : Sane (σ 0)) :
    ∃ n, k ≤ n ∧ Holds s' (σ n) := by
  obtain ⟨y, b, r, _⟩ := model_of (code := code) (q := q 0) h0 g
  obtain ⟨n, hk, r'⟩ := program_correct h r
  have st : (cycles code size n y).vm.state = .FETCH := by obtain ⟨j, e⟩ := r'.1; rw [e]
  obtain ⟨m, _, b', _, e⟩ := reaches C b n (by rw [st]; decide) (by rw [st]; decide)
  have e := e (by rw [st]; rfl); subst e
  exact ⟨m, hk, Holds.of b'.rel r'.1⟩

/-- An exception that no handler is there for: the netlist reaches the halt (S_DONE with uncaught_exn), with the exception in accu. -/
theorem uncaught_on_netlist {k : Nat} {s s' s'' : Spec} (h : Runs code size k s s') (hpc : s'.pc.toNat < size) (hsp : 256 ≤ s'.sp.toNat)
    (hs : Spec.step code s' = .uncaught s'') (C : Chip code size σ q) (h0 : Holds s (σ 0)) (g : Sane (σ 0)) :
    ∃ n, (σ n).state_q = 4#7 ∧ (σ n).uncaught_exn = 1#1 ∧ (σ n).accu_q = enc s''.accu := by
  obtain ⟨y, b, r, _⟩ := model_of (code := code) (q := q 0) h0 g
  obtain ⟨n, _, r'⟩ := program_correct h r
  obtain ⟨m, j, e⟩ := uncaught_correct r' hpc hsp hs
  rw [← cycles_add] at e
  obtain ⟨m', _, b', c, _⟩ := reaches C b (n + m) (by rw [e]; simp) (by rw [e]; simp)
  have s1 : (cycles code size m' y).vm.state = .UNCAUGHT := by rw [← calm_state, c, calm_state, e]
  have a1 : (cycles code size m' y).vm.accu = enc s''.accu := (congrArg Rtl.accu c).trans (by rw [e]; rfl)
  exact ⟨m', b'.rel.state.trans (by rw [s1]; rfl), b'.rel.uncaught.trans (by rw [s1]; rfl), b'.rel.accu.trans a1⟩

end Net

/-! ### From source to netlist -/
namespace Net
open Vm Ml Vm.St

/-- The collector's registers. -/
def gcOf (n : S) : Gc := (rtlOf n .neg .DONE .DONE).gc
/-- `Stopped`, seen on the netlist: S_OUT_OF_MEMORY, or no stack left, or too many arguments waiting. -/
def StoppedN (F : Mem) (n : S) : Prop := n.state_q = 89#7 ∨ ∃ s, Holds s n ∧ (Full s ∨ Crowded F s)

theorem carry {F : Mem} (C : Chip F.code F.size σ q) {y : Sys} (b : Beside F.code (σ 0) (q 0) y) {P : Spec → Prop} {c : Nat}
    (h : (∃ τ, P τ ∧ Holds2 F τ (cycles F.code F.size c y)) ∨ Stopped F (cycles F.code F.size c y)) :
    ∃ m, (∃ τ, P τ ∧ Holds τ (σ m) ∧ m = c) ∨ StoppedN F (σ m) := by
  have go : ∀ {τ}, Holds2 F τ (cycles F.code F.size c y) → Holds τ (σ c) := by
    intro τ h
    have st : (cycles F.code F.size c y).vm.state = .FETCH := by obtain ⟨j, e⟩ := h.ref.1; rw [e]
    obtain ⟨m, _, b', _, e⟩ := reaches C b c (by rw [st]; decide) (by rw [st]; decide)
    have e := e (by rw [st]; rfl); subst e; exact Holds.of b'.rel h.ref.1
  rcases h with ⟨τ, p, h⟩ | h | ⟨τ, h, f⟩
  · exact ⟨c, .inl ⟨τ, p, go h, rfl⟩⟩
  · obtain ⟨m, _, b', e, _⟩ := reaches C b c (by rw [h]; decide) (by rw [h]; decide)
    exact ⟨m, .inr (.inl (b'.rel.state.trans (by rw [← calm_state, e, calm_state, h]; rfl)))⟩
  · exact ⟨c, .inr (.inr ⟨τ, go h, f⟩)⟩

/-- **From source to netlist**: `phrase_on_rtl`, said of the netlist that Verilator made. -/
theorem phrase_on_netlist (Γ : Ctx) (p : Phrase) (ok : p.ok) (m : Nat) (s t : Ml.St) (h : compPhrase Γ m p s = some t)
    (F : Mem) (hF : ∀ w, s.cp ≤ w → w < t.cp → F.get w = some (word (t.code w)))
    (z : Spec) (pc : BitVec 24) (en : Value) (x : BitVec 31) (Ca : Called z s.cp pc en x) (rm : Room z) (W : World) (μ : Store) (O : Ok F W μ z)
    (C : Chip F.code F.size σ q) (h0 : Holds z (σ 0)) (g : Sane (σ 0)) (sp : Space z (F.half z) (F.to z) (gcOf (σ 0))) (n : Nat) :
    match p.eval Γ n μ with
    | .val v μ' => ∃ c, (∃ τ, (∃ W', Returned F W z pc en x v μ' W' τ) ∧ Holds τ (σ c)) ∨ StoppedN F (σ c)
    | .raised v μ' => ∃ c, (∃ τ, Raised F W z z.sp.toNat v μ' τ ∧ Holds τ (σ c)) ∨ StoppedN F (σ c)
    | .timeout => ∃ c, (n ≤ c ∧ ∃ τ, Holds τ (σ c)) ∨ StoppedN F (σ c)
    | .wrong => True := by
  obtain ⟨y, b, r, e⟩ := model_of (code := F.code) (q := q 0) h0 g
  have := phrase_on_rtl Γ p ok m s t h F hF z pc en x Ca rm W μ O y ⟨r, by rw [e]; exact sp⟩ n
  generalize p.eval Γ n μ = r at this ⊢
  cases r with
  | val v μ' =>
    obtain ⟨c, h⟩ := this
    obtain ⟨m, h⟩ := carry C b (P := fun τ => ∃ W', Returned F W z pc en x v μ' W' τ) (h.imp_left fun ⟨W', τ, a, b⟩ => ⟨τ, ⟨W', b⟩, a⟩)
    exact ⟨m, h.imp_left fun ⟨τ, a, b, _⟩ => ⟨τ, a, b⟩⟩
  | raised v μ' =>
    obtain ⟨c, h⟩ := this
    obtain ⟨m, h⟩ := carry C b (P := fun τ => Raised F W z z.sp.toNat v μ' τ) (h.imp_left fun ⟨τ, a, b⟩ => ⟨τ, b, a⟩)
    exact ⟨m, h.imp_left fun ⟨τ, a, b, _⟩ => ⟨τ, a, b⟩⟩
  | timeout =>
    obtain ⟨c, h⟩ := this
    obtain ⟨m, h⟩ := carry C b (P := fun _ => n ≤ c) (h.imp_left fun ⟨l, τ, a⟩ => ⟨τ, l, a⟩)
    exact ⟨m, h.imp_left fun ⟨τ, a, b, e⟩ => ⟨e ▸ a, τ, b⟩⟩
  | wrong => trivial
end Net
#print axioms Net.phrase_on_netlist
#print axioms Net.step
#print axioms Net.follows
#print axioms Net.program_on_netlist
#print axioms Net.uncaught_on_netlist
