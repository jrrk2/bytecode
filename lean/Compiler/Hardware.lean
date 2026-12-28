import Compiler.Phrase
import VmProof.Resume
/- From source to hardware: the theorem about phrases, for the RTL. -/
namespace Ml
open Vm St
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option autoImplicit false

variable {F : Mem} {Γ : Ctx} {P : Nat → Spec → Prop}

/-- Below the stack margin, the next fetch raises Stack_overflow. -/
theorem overflow_correct {s : Spec} {y : Sys} (h : Ref F.code s y) (hpc : s.pc.toNat < F.size) (hf : Full s) : ∃ n, (cycles F.code F.size n y).vm.state = .STACK_OVERFLOW := by
  obtain ⟨vm, q, p⟩ := y
  obtain ⟨⟨j, hj⟩, hq⟩ := h
  simp only at hj hq; subst hj; subst hq
  have hsp' : s.sp < 256#15 := by have hf : s.sp.toNat < 256 := hf; simp [BitVec.lt_def]; omega
  have hs : ¬ F.size ≤ s.pc.toNat := by omega
  have go : (cycle F.code F.size ⟨{ rep s j with state := .FETCH, rd_phase := false }, F.code s.pc, s.pc⟩).vm.state = .STACK_OVERFLOW := by
    simp only [cycle, vm_edge, rep, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, if_false, if_true, ge_iff_le, hs, hsp', decide_false]
  by_cases h8 : p = s.pc
  · subst h8; exact ⟨1, go⟩
  · refine ⟨2, ?_⟩
    have hb : (p == s.pc) = false := by simp [h8]
    have : cycle F.code F.size ⟨{ rep s j with state := .FETCH, rd_phase := false }, F.code p, p⟩ = ⟨{ rep s j with state := .FETCH, rd_phase := false }, F.code s.pc, s.pc⟩ := by
      simp only [cycle, vm_edge, rep, hb, Bool.not_false, if_true, Bool.false_eq_true, if_false]
    simp only [cycles, this]; exact go

/-- The hardware `y` holds state `s`, and its collector knows which half of the heap is in use. -/
structure Holds2 (F : Mem) (s : Spec) (y : Sys) : Prop where
  ref : Ref F.code s y
  space : Space s (F.half s) (F.to s) y.vm.gc

/-- What can stop a program that has done nothing wrong: no memory left after a collection; no stack left (the next fetch raises
Stack_overflow, `overflow_correct`); or more than 256 arguments waiting to be taken, which extra_args cannot count. -/
def Stopped (F : Mem) (y : Sys) : Prop := y.vm.state = .OUT_OF_MEMORY ∨ ∃ s, Holds2 F s y ∧ (Full s ∨ Crowded F s)

/-- Whatever `Must` promises, the hardware does. -/
theorem must_on_rtl {k : Nat} {s : Spec} (m : Must F P k s) : ∀ {y : Sys}, Holds2 F s y →
    ∃ c, (∃ j t, P j t ∧ j ≤ k + c ∧ Holds2 F t (cycles F.code F.size c y)) ∨ Stopped F (cycles F.code F.size c y) := by
  induction m with
  | done h => intro y hy; exact ⟨0, .inl ⟨_, _, h, by omega, hy⟩⟩
  | full h => intro y hy; exact ⟨0, .inr (.inr ⟨_, hy, .inl h⟩)⟩
  | crowded h => intro y hy; exact ⟨0, .inr (.inr ⟨_, hy, .inr h⟩)⟩
  | @step k s u st _ ih =>
    intro y hy
    rcases room_or s with rm | f
    case inr => exact ⟨0, .inr (.inr ⟨_, hy, .inl f⟩)⟩
    obtain ⟨n, h0, _, h3, h4⟩ := instruction_correct hy.ref st.1 rm st.2
    have hl : u.limit = s.limit := by
      have hn := st.2
      simp only [Spec.step] at hn; split at hn
      · exact exec_limit _ _ _ hn
      · cases hn
    have e1 : F.half u = F.half s := half_congr hl
    have e2 : F.to u = F.to s := by unfold Mem.to; rw [hl]
    simp only [half, Prod.mk.injEq] at h4
    have sp := hy.space
    have hy' : Holds2 F u (cycles F.code F.size n y) := ⟨h3, by
      rw [e1, e2]
      exact { heap_lo := h4.1.trans sp.heap_lo, semi := h4.2.1.trans sp.semi, from_lo := h4.2.2.trans sp.from_lo, order := sp.order, fits := sp.fits, limit := by rw [hl]; exact sp.limit }⟩
    obtain ⟨c, h⟩ := ih hy'
    refine ⟨n + c, ?_⟩
    rw [cycles_add]
    rcases h with ⟨j, t, h1, h2, h3⟩ | h
    · exact .inl ⟨j, t, h1, by omega, h3⟩
    · exact .inr h
  | @gc k s st fit so ex _ ih =>
    intro y hy
    rcases room_or s with rm | f
    case inr => exact ⟨0, .inr (.inr ⟨_, hy, .inl f⟩)⟩
    obtain ⟨B, so⟩ := so
    obtain ⟨s', L, need, mv, _, _, h | ⟨_, h3, h4⟩⟩ := instruction_after_collection hy.ref hy.space so st.1 rm st.2
    · obtain ⟨n, h⟩ := h.2; exact ⟨n, .inr (.inl h)⟩
    · obtain ⟨u, st'⟩ := ex s' L mv h3
      obtain ⟨n, h0, h5, h6⟩ := h4 u st'.2
      have hl : u.limit = s'.limit := by
        have hn := st'.2
        simp only [Spec.step] at hn; split at hn
        · exact exec_limit _ _ _ hn
        · cases hn
      obtain ⟨_, f2, f3⟩ := fit_other (σ' := u) fit (by rw [hl]; exact mv.limit)
      obtain ⟨c, h⟩ := ih s' L u mv h3 st' (y := cycles F.code F.size n y) ⟨h5, by rw [f2, f3]; exact h6⟩
      refine ⟨n + c, ?_⟩
      rw [cycles_add]
      rcases h with ⟨j, t, h1, h2, h3⟩ | h
      · exact .inl ⟨j, t, h1, by omega, h3⟩
      · exact .inr h

/-- **From source to hardware.**  Take a phrase -- an expression, `let x = e`, or `let rec f = ... and ...` -- that comp.ml's code generator accepts
(`compPhrase`), a code memory that holds what it emitted, and the hardware `y` about to run it, in state `σ`; the heap and the globals hold the
source's store `μ` (`Ok`).  Then, after some number of clock cycles, and of garbage collections, the hardware holds a state in which the phrase
has returned what it means; or is at the division that raises Division_by_zero (`DivZero`); or is at the RAISE of Match_failure (`Failed`); or is still running after `n` cycles, for every `n`, if the
phrase never ends; unless it has run out of memory, of stack, or of room to count arguments (`Stopped`).

Nothing is said of a phrase that means nothing (`wrong`): one that does not type-check, or that OCaml leaves open, like 1 lsl 40. -/
theorem phrase_on_rtl (Γ : Ctx) (p : Phrase) (ok : p.ok) (m : Nat) (s t : St) (h : compPhrase Γ m p s = some t)
    (F : Mem) (hF : ∀ w, s.cp ≤ w → w < t.cp → F.get w = some (word (t.code w)))
    (σ : Spec) (pc : BitVec 24) (en : Value) (x : BitVec 31) (C : Called σ s.cp pc en x) (rm : Room σ) (W : World) (μ : Store) (O : Ok F W μ σ)
    (y : Sys) (hy : Holds2 F σ y) (n : Nat) :
    match p.eval Γ n μ with
    | .val v μ' => ∃ c, (∃ W' τ, Holds2 F τ (cycles F.code F.size c y) ∧ Returned F W σ pc en x v μ' W' τ) ∨ Stopped F (cycles F.code F.size c y)
    | .divZero => ∃ c, (∃ τ, Holds2 F τ (cycles F.code F.size c y) ∧ DivZero F τ) ∨ Stopped F (cycles F.code F.size c y)
    | .noMatch => ∃ c, (∃ τ, Holds2 F τ (cycles F.code F.size c y) ∧ Failed F τ) ∨ Stopped F (cycles F.code F.size c y)
    | .timeout => ∃ c, (n ≤ c ∧ ∃ τ, Holds2 F τ (cycles F.code F.size c y)) ∨ Stopped F (cycles F.code F.size c y)
    | .wrong => True := by
  have M := fun P D => phrase_must Γ p ok m s t h F hF σ pc en x C rm W μ O n P D
  generalize p.eval Γ n μ = r at M ⊢
  cases r with
  | val v μ' =>
    obtain ⟨c, h⟩ := must_on_rtl (M (fun _ τ => ∃ W', Returned F W σ pc en x v μ' W' τ) fun j y _ hq => .done hq) hy
    exact ⟨c, h.imp_left fun ⟨j, τ, ⟨W', r⟩, _, hh⟩ => ⟨W', τ, hh, r⟩⟩
  | divZero =>
    obtain ⟨c, h⟩ := must_on_rtl (M (fun _ τ => DivZero F τ ∧ Room τ) fun j y _ h1 h2 => .done ⟨h1, h2⟩) hy
    exact ⟨c, h.imp_left fun ⟨j, τ, f, _, hh⟩ => ⟨τ, hh, f.1⟩⟩
  | noMatch =>
    obtain ⟨c, h⟩ := must_on_rtl (M (fun _ τ => Failed F τ) fun j y _ h => .done h) hy
    exact ⟨c, h.imp_left fun ⟨j, τ, f, _, hh⟩ => ⟨τ, hh, f⟩⟩
  | timeout =>
    obtain ⟨c, h⟩ := must_on_rtl (M (fun j _ => n ≤ j) fun j y h => .done (by omega)) hy
    exact ⟨c, h.imp_left fun ⟨j, τ, h1, h2, hh⟩ => ⟨by omega, τ, hh⟩⟩
  | wrong => trivial

/-- What comes next where Match_failure is to be raised: the exception in the accumulator goes to the innermost handler, as `Spec.raise` says
(and the RTL does it: `Vm.instruction_correct`, or `Vm.uncaught_correct` if there is no handler). -/
theorem failed_raises {y : Spec} (h : Failed F y) : Step F y (Spec.raise { y with pc := y.pc + 1 }) := by
  obtain ⟨c, b, pc, g, _⟩ := h
  have := step_loc (σ := y) g (op := .raise) rfl
  rw [at_self pc] at this; exact this

/-! ### One phrase after another -/

/-- `F'` is `F` with more code after it, as when the next phrase has been compiled. -/
structure Grows (F F' : Mem) : Prop where
  same : ∀ w v, F.get w = some v → F'.get w = some v
  low : F'.low = F.low
  semi : F'.semi = F.semi

theorem FnCode.grow {F' : Mem} (g : Grows F F') {ps : List String} {b : Expr} {caps : List String} {q : Nat} (h : FnCode F Γ ps b caps q) : FnCode F' Γ ps b caps q := by
  induction h with
  | mk s t Q w n h1 h2 hc ag hq _ ih =>
    exact .mk s t Q w n (fun u => ⟨(h1 u).1, g.same _ _ (h1 u).2.1, g.same _ _ (h1 u).2.2.1, g.same _ _ (h1 u).2.2.2.1, (h1 u).2.2.2.2⟩) h2 hc
      (fun w u1 u2 u3 => g.same _ _ (ag w u1 u2 u3)) (fun it h1 h2 => g.same _ _ (hq it h1 h2)) ih

/-- What was right before the next phrase was compiled is right afterwards: `Returned.ok` is what the next phrase needs. -/
theorem Ok.grow {F' : Mem} (g : Grows F F') {W : World} {μ : Store} {σ : Spec} (O : Ok F W μ σ) : Ok F' W μ σ := by
  have hh : F'.half σ = F.half σ := by unfold Mem.half; rw [g.low, g.semi]
  refine { fit := by have := O.fit; unfold Mem.Fit at *; rw [g.low, g.semi]; exact this, snd := by rw [hh]; exact O.snd, mem := fun a o h => ?_, inj := O.inj, fresh := O.fresh, globs := O.globs }
  obtain ⟨h1, h2, h3⟩ := O.mem a o h
  refine ⟨h1, h2, ?_⟩
  cases o with
  | cell l => exact h3
  | clo c q caps tie => obtain ⟨u1, u2, u3, u4, u5, u6⟩ := h3; exact ⟨u1, u2, u3, u4, u5.grow g, u6⟩
  | pap c args q caps => exact h3
  | data _ _ => exact h3

/-- A heap about which nothing is known yet but that the collector can work on it: what is in it stands for nothing. -/
theorem start_ok {σ : Spec} {B : List Nat} (fit : F.Fit σ) (so : Sound σ (F.half σ) B) : Ok F ⟨B, fun _ => none⟩ ⟨fun _ _ => none, fun _ => none, 0⟩ σ :=
  { fit, snd := so, mem := (fun _ _ h => by cases h), inj := (fun _ _ _ h => by cases h), fresh := (fun _ _ h => by cases h), globs := (fun _ _ h => by cases h) }

end Ml
