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
has returned what it means; or, if it means an exception that it does not handle, a state whose next instruction raises that exception (`Raised`: at a RAISE,
or at a division by zero), for the handler that was installed before the phrase was called; or is still running after `n` cycles, for every `n`, if the
phrase never ends; unless it has run out of memory, of stack, or of room to count arguments (`Stopped`).

Nothing is said of a phrase that means nothing (`wrong`): one that does not type-check, or that OCaml leaves open, like 1 lsl 40. -/
theorem phrase_on_rtl (Γ : Ctx) (p : Phrase) (ok : p.ok) (m : Nat) (s t : St) (h : compPhrase Γ m p s = some t)
    (F : Mem) (hF : ∀ w, s.cp ≤ w → w < t.cp → F.get w = some (word (t.code w)))
    (σ : Spec) (pc : BitVec 24) (en : Value) (x : BitVec 31) (C : Called σ s.cp pc en x) (rm : Room σ) (W : World) (μ : Store) (O : Ok F W μ σ)
    (y : Sys) (hy : Holds2 F σ y) (n : Nat) :
    match p.eval Γ n μ with
    | .val v μ' => ∃ c, (∃ W' τ, Holds2 F τ (cycles F.code F.size c y) ∧ Returned F W σ pc en x v μ' W' τ) ∨ Stopped F (cycles F.code F.size c y)
    | .raised v μ' => ∃ c, (∃ τ, Holds2 F τ (cycles F.code F.size c y) ∧ Raised F W σ σ.sp.toNat v μ' τ) ∨ Stopped F (cycles F.code F.size c y)
    | .timeout => ∃ c, (n ≤ c ∧ ∃ τ, Holds2 F τ (cycles F.code F.size c y)) ∨ Stopped F (cycles F.code F.size c y)
    | .wrong => True := by
  have M := fun P D => phrase_must Γ p ok m s t h F hF σ pc en x C rm W μ O n P D
  generalize p.eval Γ n μ = r at M ⊢
  cases r with
  | val v μ' =>
    obtain ⟨c, h⟩ := must_on_rtl (M (fun _ τ => ∃ W', Returned F W σ pc en x v μ' W' τ) fun j y _ hq => .done hq) hy
    exact ⟨c, h.imp_left fun ⟨j, τ, ⟨W', r⟩, _, hh⟩ => ⟨W', τ, hh, r⟩⟩
  | raised v μ' =>
    obtain ⟨c, h⟩ := must_on_rtl (M (fun _ τ => Raised F W σ σ.sp.toNat v μ' τ) fun j y _ h => .done h) hy
    exact ⟨c, h.imp_left fun ⟨j, τ, f, _, hh⟩ => ⟨τ, hh, f⟩⟩
  | timeout =>
    obtain ⟨c, h⟩ := must_on_rtl (M (fun j _ => n ≤ j) fun j y h => .done (by omega)) hy
    exact ⟨c, h.imp_left fun ⟨j, τ, h1, h2, hh⟩ => ⟨by omega, τ, hh⟩⟩
  | wrong => trivial

/-- Where an exception goes that a phrase does not handle, if no handler was installed: the hardware stops, in its state for that, with the exception in the accumulator. -/
theorem uncaught_on_rtl {W : World} {σ τ : Spec} {lo : Nat} {v : Val} {μ : Store} {y : Sys} (h : Raised F W σ lo v μ τ) (hy : Holds2 F τ y) (no : σ.trap = noTrap) :
    ∃ n W' z, Vm.At .UNCAUGHT z (cycles F.code F.size n y).vm ∧ VR W' v z.accu ∧ Ok F W' μ z := by
  obtain ⟨W', z, st, rm, r, O, t, _, _⟩ := h
  have st := st.eq (o' := .uncaught z) (by unfold Spec.raise; rw [if_pos (t.trans no)])
  obtain ⟨n, h⟩ := uncaught_correct hy.ref st.1 rm st.2
  exact ⟨n, W', z, h, r, O⟩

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
  refine { fit := by have := O.fit; unfold Mem.Fit at *; rw [g.low, g.semi]; exact this, snd := by rw [hh]; exact O.snd, mem' := fun a o h nx => ?_, inj' := O.inj', fresh' := O.fresh', byt := O.byt, globs := O.globs, exn1 := O.exn1, exns := O.exns, bound := O.bound
           strs := fun a s h => ⟨(O.strs a s h).at_, (O.strs a s h).place.imp_right fun q => by rw [g.low]; exact q⟩
           exn := fun a k h => by have := O.exn a k h; exact ⟨this.small, by rw [g.low]; exact this.low, this.plain, by rw [g.low]; exact this.name⟩ }
  obtain ⟨h1, h2, h3⟩ := O.mem a o h nx
  refine ⟨h1, h2, ?_⟩
  cases o with
  | cell l _ => exact h3
  | clo c q caps tie => obtain ⟨u1, u2, u3, u4, u5, u6⟩ := h3; exact ⟨u1, u2, u3, u4, u5.grow g, u6⟩
  | pap c args q caps => exact h3
  | data _ _ => exact h3
  | exn _ => trivial
  | str _ => trivial
  | bytes _ _ => trivial

/-- What there is before the first phrase.  The predefined exceptions, as OCaml's runtime (or the image) makes them: twelve different blocks among the constants, at `ex 0`,
`ex 1`, ..., in the globals 0 to 11; the first field of each is its name.  And what the machine makes as it comes out of reset, in the last global, at `be`:
Invalid_argument with its message, a string at `mb`. -/
structure Boot (F : Mem) (B : List Nat) (σ : Spec) (ex : Nat → BitVec 18) (mb be : BitVec 18) : Prop where
  apart : ∀ i j, i < 12 → j < 12 → ex i = ex j → i = j
  low : ∀ k, k < 12 → (ex k).toNat < F.low ∧ (cellAt (ex k) 0).toNat < F.low
  header : ∀ k, k < 12 → Plainly σ.heap (ex k)
  name : ∀ k, k < 12 → ∃ b, σ.heap (cellAt (ex k) 0) = .val (.block b) ∧ b.toNat < F.low ∧ ∀ j, j < 12 → ex j ≠ b
  globals : ∀ k, k < 12 → σ.globals (BitVec.ofNat 13 k) = .block (ex k)
  msg : StrAt σ.heap mb boundMsg ∧ mb.toNat ∈ B
  bad : be.toNat ∈ B ∧ σ.heap be = .hdr 2 0 ∧ σ.heap (cellAt be 0) = .val (.block (ex 3)) ∧ σ.heap (cellAt be 1) = .val (.block mb)
  last : σ.globals boundExn = .block be

open Classical in
/-- The world before the first phrase: only these stand for something. -/
noncomputable def World.start (B : List Nat) (ex : Nat → BitVec 18) (mb be : BitVec 18) : World where
  B := B
  obj := fun a => if h : ∃ k, k < 12 ∧ ex k = a then some (.exn h.choose) else if a = mb then some (.str boundMsg) else if a = be then some (.data 0 [.exn 3, .str boundMsg]) else none

/-- A heap about which nothing else is known yet but that the collector can work on it. -/
theorem start_ok {σ : Spec} {B : List Nat} {ex : Nat → BitVec 18} {mb be : BitVec 18} (fit : F.Fit σ) (so : Sound σ (F.half σ) B) (b : Boot F B σ ex mb be) :
    Ok F (World.start B ex mb be) ⟨fun _ _ => none, fun _ => none, 0⟩ σ := by
  have high : ∀ {a : BitVec 18}, a.toNat ∈ B → F.low ≤ a.toNat := fun h => by have := (so.blocks.mem h).1; have := (fit_halves fit).2.2; omega
  have nex : ∀ {a : BitVec 18}, a.toNat ∈ B → ¬ ∃ k, k < 12 ∧ ex k = a := fun h ⟨k, hk, e⟩ => by have := high h; have := (b.low k hk).1; rw [e] at this; omega
  have ne : be ≠ mb := fun e => by have := b.bad.2.1; rw [e, b.msg.1.hdr] at this; exact absurd (Cell.hdr.inj this).2 (by decide)
  have o1 : (World.start B ex mb be).obj mb = some (.str boundMsg) := by simp only [World.start]; rw [dif_neg (nex b.msg.2)]; simp
  have o2 : (World.start B ex mb be).obj be = some (.data 0 [.exn 3, .str boundMsg]) := by simp only [World.start]; rw [dif_neg (nex b.bad.1), if_neg ne]; simp
  have back : ∀ {a o}, (World.start B ex mb be).obj a = some o → (∃ k, k < 12 ∧ a = ex k ∧ o = .exn k) ∨ (a = mb ∧ o = .str boundMsg) ∨ (a = be ∧ o = .data 0 [.exn 3, .str boundMsg]) := fun {a o} h => by
    simp only [World.start] at h
    split at h
    · next q => cases h; exact .inl ⟨_, q.choose_spec.1, q.choose_spec.2.symm, rfl⟩
    · split at h
      · next e => cases h; exact .inr (.inl ⟨e, rfl⟩)
      · split at h
        · next e => cases h; exact .inr (.inr ⟨e, rfl⟩)
        · cases h
  have at_ : ∀ {k}, k < 12 → (World.start B ex mb be).obj (ex k) = some (.exn k) := fun {k} hk => by
    have q : ∃ j, j < 12 ∧ ex j = ex k := ⟨k, hk, rfl⟩
    simp only [World.start]; rw [dif_pos q, b.apart _ _ q.choose_spec.1 hk q.choose_spec.2]
  have noname : ∀ {a o l}, (World.start B ex mb be).obj a = some o → o.name ≠ some l := fun {a o l} h n => by
    rcases back h with ⟨k, _, _, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;> subst e <;> cases n
  refine { fit, snd := so, mem' := fun a o h n => ?_, inj' := fun a a' o o' l h _ n => absurd n (noname h), fresh' := fun a o l h n => absurd n (noname h), byt := fun a l n h => absurd rfl (noname (l := l) h), globs := (fun _ _ h => by cases h), exn := fun a k h => ?_, exn1 := fun a a' k h h' => ?_
           exns := fun k hk => ⟨ex k, b.globals k hk, at_ hk⟩, strs := fun a s h => ?_, bound := ⟨be, b.last, o2⟩ }
  · rcases back h with ⟨k, _, _, e⟩ | ⟨_, e⟩ | ⟨rfl, rfl⟩
    · subst e; exact absurd trivial n
    · subst e; exact absurd trivial n
    · obtain ⟨h1, h2, h3, h4⟩ := b.bad
      have sz : bsize σ a.toNat = 2 := by unfold bsize; rw [A_of, h2]; rfl
      have tg : btag σ a.toNat = 0 := by unfold btag; rw [A_of, h2]
      rw [sz, tg]
      refine ⟨h1, ⟨by decide, fun t vs e => by cases e; rfl⟩, rfl, fun j v hv => ?_⟩
      match j, hv with
      | 0, hv => cases hv; exact ⟨_, h3, _, rfl, at_ (by omega)⟩
      | 1, hv => cases hv; exact ⟨_, h4, _, rfl, o1⟩
      | j + 2, hv => simp at hv
  · rcases back h with ⟨j, hj, rfl, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;> cases e
    obtain ⟨c, n1, n2, n3⟩ := b.name k hj
    refine ⟨hj, (b.low k hj).1, b.header k hj, (b.low k hj).2, c, n1, n2, ?_⟩
    simp only [World.start]; rw [dif_neg, if_neg, if_neg]
    · rintro rfl; have := high b.bad.1; omega
    · rintro rfl; have := high b.msg.2; omega
    · rintro ⟨i, hi, e⟩; exact n3 i hi e
  · rcases back h with ⟨j, _, rfl, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;> cases e
    rcases back h' with ⟨j, _, rfl, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;> cases e; rfl
  · rcases back h with ⟨j, _, _, e⟩ | ⟨rfl, e⟩ | ⟨_, e⟩ <;> cases e
    exact ⟨b.msg.1, .inl b.msg.2⟩

/-! ### String literals

The compiler makes a literal's string itself, in the heap; it is no value of the session's until it is in a global.  `Ok.learn` says that it can be counted as one,
and `literal_must` that install_literal's four instructions put it there: after that, `Ctx.lits` may have it. -/

theorem Ok.learn {W : World} {μ : Store} {σ : Spec} (O : Ok F W μ σ) {a : BitVec 18} {s : Bytes} (st : StrAt σ.heap a s) (ha : a.toNat ∈ W.B) (n : W.obj a = none) :
    Ok F ⟨W.B, fun b => if b = a then some (.str s) else W.obj b⟩ μ σ := by
  have ca : ∀ x, Carry W x ⟨W.B, fun b => if b = a then some (.str s) else W.obj b⟩ x := fun x => by
    cases x with
    | int _ => rfl
    | code _ => rfl
    | block b => intro o h; exact ⟨b, rfl, by show (if _ then _ else _) = _; rw [if_neg]; · exact h
                                              rintro rfl; rw [n] at h; cases h⟩
  have back : ∀ {b o}, (if b = a then some (.str s) else W.obj b) = some o → (b = a ∧ o = .str s) ∨ W.obj b = some o := fun {b o} h => by
    split at h
    · next e => cases h; exact .inl ⟨e, rfl⟩
    · exact .inr h
  refine { fit := O.fit, snd := O.snd, mem' := fun b o h nx => ?_, inj' := fun b b' o o' l h1 h2 n1 n2 => ?_, fresh' := fun b o l h n1 => ?_, globs := fun k v h => ⟨(O.globs k v h).1, (O.globs k v h).2.carry (ca _)⟩
           exn := fun b k h => ?_, exn1 := fun b b' k h1 h2 => ?_, exns := fun k hk => (O.exns k hk).carry (ca _), strs := fun b t h => ?_, byt := fun b l k h => ?_, bound := O.bound.carry (ca _) }
  · rcases back h with ⟨_, e⟩ | h
    · subst e; exact absurd trivial nx
    · obtain ⟨h1, h2, h3⟩ := O.mem b o h nx
      exact ⟨h1, h2, objOk_mono h3 fun i y _ hy => ⟨y, hy, ca y⟩⟩
  · rcases back h1 with ⟨_, e⟩ | h1
    · subst e; cases n1
    rcases back h2 with ⟨_, e⟩ | h2
    · subst e; cases n2
    exact O.inj' b b' o o' l h1 h2 n1 n2
  · rcases back h with ⟨_, e⟩ | h
    · subst e; cases n1
    exact O.fresh' b o l h n1
  · rcases back h with ⟨_, e⟩ | h
    · cases e
    refine (O.exn b k h).keep (fun _ _ => rfl) fun b' hb hn => ?_
    show (if _ then _ else _) = _; rw [if_neg]; · exact hn
    rintro rfl; have := O.inHalf ha; have := (fit_halves O.fit).2.2; omega
  · rcases back h1 with ⟨_, e⟩ | h1
    · cases e
    rcases back h2 with ⟨_, e⟩ | h2
    · cases e
    exact O.exn1 b b' k h1 h2
  · rcases back h with ⟨rfl, e⟩ | h
    · cases e; exact ⟨st, .inl ha⟩
    · exact ⟨(O.strs b t h).at_, (O.strs b t h).place⟩
  · rcases back h with ⟨_, e⟩ | h
    · cases e
    · exact (O.byt b l k h).world (O.byt b l k h).place

/-- install_literal: ACC 0; SETGLOBAL slot; CONSTINT 0; RETURN 1. -/
def compLit (slot : Nat) (s : St) : St := (((((((s.emit 8).emit 0).emit 57).emit slot).emit 103).emit 0).emit 40).emit 1

attribute [local irreducible] St.emit in
theorem literal_must (j : Nat) (hj : 12 ≤ j ∧ j < 8191) (s : St) (w : WF s) (nt : s.tent = none) (hF : ∀ w, s.cp ≤ w → w < (compLit j s).cp → F.get w = some (word ((compLit j s).code w)))
    (σ : Spec) (pc : BitVec 24) (en : Value) (x : BitVec 31) (C : Called σ s.cp pc en x) (rm : Room σ) (W : World) (μ : Store) (O : Ok F W μ σ) (v : Val) (r : VR W v (σ.stack σ.sp))
    (P : Nat → Spec → Prop) (D : ∀ k W' τ, Returned F W σ pc en x (.int 0) (μ.setGlob j v) W' τ → P k τ) : Must F P 0 σ := by
  have x1 := acc_ext w 0
  have A : Adds ((s.emit 8).emit (0 : Nat)) ((((s.emit 8).emit (0 : Nat)).emit 57).emit j) 2 ∧ ((((s.emit 8).emit (0 : Nat)).emit 57).emit j).code ((s.emit 8).emit (0 : Nat)).cp = (57 : Nat) ∧
    ((((s.emit 8).emit (0 : Nat)).emit 57).emit j).code (((s.emit 8).emit (0 : Nat)).cp + 1) = j := adds1 x1.wf plain_br.2.2.2.2.2.2.2.2 rfl j
  have x3 := const_ext A.1.ext.wf 0
  have rk := return_keeps x3.wf 1 _ rfl
  have hu : compLit j s = (((((((s.emit 8).emit (0 : Nat)).emit 57).emit j).emit 103).emit (0 : BitVec 31).toInt).emit 40).emit (1 : Nat) := rfl
  rw [hu] at hF
  have fz : s.fz = s.cp := by unfold St.fz; rw [nt]; rfl
  have hx : At s σ σ := (at_none nt).2 ⟨(at_self C.pc).symm, rm⟩
  have e2 := A.1.ext.trans x3
  have a0 : AgreeH F ((((((s.emit 8).emit (0 : Nat)).emit 57).emit j).emit 103).emit (0 : BitVec 31).toInt) s.fz ((((((s.emit 8).emit (0 : Nat)).emit 57).emit j).emit 103).emit (0 : BitVec 31).toInt).fz := fun w' u1 u2 _ => by
    have := x3.wf.le
    rw [hF w' (by omega) (by omega), rk.2 w' u2]
  have a1 : AgreeH F ((((((((s.emit 8).emit (0 : Nat)).emit 57).emit j).emit 103).emit (0 : BitVec 31).toInt).emit 40).emit (1 : Nat)) ((((((s.emit 8).emit (0 : Nat)).emit 57).emit j).emit 103).emit (0 : BitVec 31).toInt).fz _ := fun w' u1 u2 _ => by
    have := (x1.trans e2).le
    exact hF w' (by omega) u2
  have hr := C.frame.room
  have T0 : Tail W σ (σ.sp.toNat + 1) [] [""] W σ := ⟨rfl, by rw [C.extra]; rfl, fun i v h => by simp at h, fun _ _ _ => .refl _ _, ⟨pc, en, x, C.frame⟩, rfl⟩
  refine Must.acc w 0 0 rfl (a0.left e2) hx fun j1 y1 hj1 hy1 => ?_
  rw [Nat.add_zero, slot_of] at hy1
  have g1 : G F W σ (σ.stack σ.sp) := by have := O.stk (i := σ.sp.toNat) (Nat.le_refl _) (by omega); rwa [show BitVec.ofNat 15 σ.sp.toNat = σ.sp from slot_of _] at this
  have O1 := O.set_accu g1
  have b1 := a0.right x1.le
  refine Must.adds A.1 x1.wf (by simp) (b1.left x3) hy1 fun j2 hj2 rm2 ax => ?_
  refine .step (setglobal_step (j := j) (by rw [ax _ (Nat.le_refl _) (by omega), A.2.1]) (by rw [ax _ (by omega) (by omega), A.2.2])) ?_
  have O2 := O1.glob_set hj (v := v) r
  refine Must.const (σ := { σ with accu := .int 0, globals := fun a => if a = BitVec.ofNat 13 j then σ.stack σ.sp else σ.globals a }) A.1.ext.wf 0 _ rfl (b1.right A.1.ext.le) (A.1.at.2 ⟨by rw [A.1.cp], rm⟩) fun j3 y3 hj3 hy3 => ?_
  refine Must.return x3.wf (env := [""]) rfl hy3 (O2.set_accu (G.int 0)) (T0.kept (n := 0) ⟨rfl, rfl, .refl _ _, fun _ _ _ => .refl _ _, rfl⟩) (v := .int 0) rfl a1 fun j4 y4 hj4 h => ?_
  rw [Post.ret, if_pos rfl] at h
  obtain ⟨W', p', en', x', O', r', fr', hpc, ce, ex, sp, bl, tr⟩ := h
  have fr := C.frame
  have h1 := fr'.code; rw [fr.code] at h1; cases h1
  have h2 := fr'.env; rw [fr.env] at h2; subst h2
  have h3 := fr'.extra.1; rw [fr.extra.1] at h3; cases h3
  exact .done (D _ W' y4 ⟨hpc, r', ce, ex, by omega, fun i h1 h2 => bl i (by omega) h2, tr, O'⟩)

end Ml
