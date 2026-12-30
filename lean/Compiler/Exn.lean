import Compiler.Arms
/- Exceptions: their values, `raise`, `try`, and what the handlers use. -/
namespace Ml
open Vm St
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option autoImplicit false
attribute [local irreducible] St.emit

variable {F : Mem} {ap : Val → List Val → Store → Res} {N : Nat} {P : Nat → Spec → Prop} {σ τ : Spec} {W : World} {μ : Store}

theorem exn_ok (n : Nat) : Correct F ap N (.exn n) := by
  intro Γ cap tl env s t h w ag it W x σ ρ μ k P K hx O E T D
  simp only [comp] at h; cases h
  simp only [evalE] at D
  split at D
  case isFalse => exact D.elim
  next hn =>
  exact Must.global w n ag hx fun j y hj hy => D j y hj (.inl ⟨W, _, hy, O.exns n hn, ⟨rfl, rfl, .refl _ _, fun _ _ _ => .refl _ _, rfl⟩, O.set_accu (O.glob (by omega))⟩)

theorem raise_ok {a : Expr} (ha : Correct F ap N a) : Correct F ap N (.raise a) := by
  intro Γ cap tl env s t h w ag it W x σ ρ μ k P K hx O E T D
  simp only [comp, Option.map_eq_some_iff] at h
  obtain ⟨s1, h1, rfl⟩ := h
  have x1 := comp_ext a h1 w
  have A := adds0 x1.wf plain_exn.2.2 rfl
  simp only [evalE] at D
  refine ha Γ cap false env s s1 h1 w (ag.left A.1.ext) (it.left A.1.ext) W x σ ρ μ k P K hx O E .no (D.bind fun v μ j y hj hy D => ?_)
  rcases hy with ⟨W1, τ, hy, rv, kp, O1⟩ | ⟨h, _⟩
  case inr => cases h
  refine Must.adds A.1 x1.wf (by simp) (ag.right x1.le) hy fun j2 hj2 rm ax => ?_
  split at D
  case isFalse => exact D.elim
  exact D _ _ hj2 (.inl (raise_here (by rw [ax _ (Nat.le_refl _) (by omega), A.2]) kp rm rv O1))

/-- GETFIELD i, on a value that has such a part. -/
theorem part_ok {s : St} (w : WF s) (i : Nat) {k : Nat} {v u : Val} (ag : AgreeH F ((s.emit 71).emit i) s.fz ((s.emit 71).emit i).fz) {x : Spec} (hx : At s x σ) (O : Ok F W μ σ) (r : VR W v σ.accu) (h : v.sub μ i = some u)
    (g : ∀ j y a, k ≤ j → At ((s.emit 71).emit i) y { σ with accu := a } → VR W u a → Ok F W μ { σ with accu := a } → Must F P j y) : Must F P k x := by
  obtain ⟨n, A, code⟩ := field_adds w (.inl ⟨rfl, rfl⟩) i
  obtain ⟨b, z, e, hz, rz, gz⟩ := sub_cell O r h
  refine Must.adds A w (by simp) ag hx fun j2 hj2 rm ax => ?_
  refine .step (getfield_step (F := F) (c := s.cp) (σ := σ) (a := b) (i := i) (n := n) (v := z) (by
    rcases code with ⟨u1, u2, rfl⟩ | ⟨u0, u1, rfl⟩
    · exact .inl ⟨by rw [ax _ (Nat.le_refl _) (by omega), u1], by rw [ax _ (by omega) (by omega), u2], rfl⟩
    · exact .inr ⟨u0, by rw [ax _ (Nat.le_refl _) (by omega), u1], rfl⟩) e hz) ?_
  exact g _ _ z (by omega) (A.at.2 ⟨by rw [A.cp], rm⟩) rz (O.set_accu gz)

theorem exnArg_ok {a : Expr} (ha : Correct F ap N a) : Correct F ap N (.exnArg a) := by
  intro Γ cap tl env s t h w ag it W x σ ρ μ k P K hx O E T D
  simp only [comp, Option.map_eq_some_iff] at h
  obtain ⟨s1, h1, rfl⟩ := h
  have x1 := comp_ext a h1 w
  have x2 := getfield_ext x1.wf 1
  simp only [evalE] at D
  refine ha Γ cap false env s s1 h1 w (ag.left x2) (it.left x2) W x σ ρ μ k P K hx O E .no (D.bind fun v μ j y hj hy D => ?_)
  rcases hy with ⟨W1, τ, hy, rv, kp, O1⟩ | ⟨h, _⟩
  case inr => cases h
  split at D
  · exact part_ok x1.wf 1 (ag.right x1.le) hy O1 rv (u := _) (by rfl) fun j2 y2 z hj2 hy2 rz O2 => D j2 y2 hj2 (.inl ⟨W1, _, hy2, rz, kp.same rfl rfl rfl rfl, O2⟩)
  · exact D.elim

/-- EQ, between an exception of the runtime's, in the accumulator, and some other value. -/
theorem eq_exn {c n : Nat} {b : Bool} (h : F.get c = some (word (121 : Nat))) (O : Ok F W μ σ) (r : VR W (.exn n) σ.accu)
    (hb : ∀ a, W.obj a = some (.exn n) → (σ.stack σ.sp = .block a ↔ b = true)) (hc : ∀ p, σ.stack σ.sp ≠ .code p) :
    Step F (σ.at c) (.next ({ σ with accu := Vm.bool b, sp := σ.sp + 1 }.at (c + 1))) := by
  obtain ⟨a, e, o⟩ := r
  obtain ⟨m, tag, e1, e2⟩ := (O.exn a n o).plain
  have S := step_loc (σ := σ) h (op := .cmp .eq) rfl
  have q1 : (σ.at c).accu = .block a := e
  have q2 : (σ.at c).stack (σ.at c).sp = σ.stack σ.sp := rfl
  have q3 : (σ.at c).heap a = .hdr m tag := e1
  have hb := hb a o
  refine S.eq ?_
  cases hs : σ.stack σ.sp with
  | code p => exact absurd hs (hc p)
  | int x =>
    rw [hs] at hb
    have : b = false := by cases b with
      | false => rfl
      | true => have := hb.2 rfl; cases this
    subst this
    simp only [exec, q1, q2, hs, at_pc, loc_one]; rfl
  | block a' =>
    rw [hs] at hb
    simp only [exec, q1, q2, q3, hs, at_pc, loc_one, if_pos e2]
    have : (a = a' : Prop) ↔ b = true := ⟨fun h => hb.1 (by rw [h]), fun h => by have := hb.2 h; cases this; rfl⟩
    have : decide (a = a') = b := by cases b <;> simp [this]
    rw [this]; rfl

theorem exnIs_ok (n : Nat) {a : Expr} (ha : Correct F ap N a) : Correct F ap N (.exnIs n a) := by
  intro Γ cap tl env s t h w ag it W x σ ρ μ k P K hx O E T D
  simp only [comp, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨s1, h1, h2⟩ := h; cases h2
  have x1 := comp_ext a h1 w
  have x2 : Ext s1 (if exnHasArg n then (s1.emit 71).emit 0 else s1) := by
    split
    · exact getfield_ext x1.wf 0
    · exact .refl x1.wf
  have p2 : (if exnHasArg n then (s1.emit 71).emit 0 else s1).fz = (if exnHasArg n then (s1.emit 71).emit 0 else s1).fz := rfl
  generalize hs2 : (if exnHasArg n then (s1.emit 71).emit 0 else s1) = s2 at *
  have x3 := (push_ext x2.wf).1
  have x4 := global_ext x3.wf n
  have A := adds0 x4.wf (op_plain (.cmp .eq)).1 (op_plain (.cmp .eq)).2
  have e4 := A.1.ext
  have e3 := x4.trans e4
  have e2 := x3.trans e3
  have hlen := E.len
  simp only [evalE] at D
  refine ha Γ cap false env s s1 h1 w (ag.left (x2.trans e2)) (it.left (x2.trans e2)) W x σ ρ μ k P K hx O E .no (D.bind fun v μ j y hj hy D => ?_)
  rcases hy with ⟨W1, τ, hy, rv, kp, O1⟩ | ⟨h, _⟩
  case inr => cases h
  have a1 := ag.right x1.le
  have hsp := kp.sp
  -- from where the value to compare is in the accumulator
  have rest : ∀ (b : Bool) j y z, k ≤ j → At s2 y { τ with accu := z } → Ok F W1 μ { τ with accu := z } → (∀ a, W1.obj a = some (.exn n) → (z = .block a ↔ b = true)) → (∀ p, z ≠ .code p) → n < 12 →
      Ends F P N (Fin F tl K ((((s2.emit 9).emit 53).emit n).emit 121) W σ) j (.val (.bool b) μ) → Must F P j y := by
    intro b j y z hj hy O2 hb hc hn D
    refine Must.push x2.wf e3 (a1.right x2.le) hy fun j2 y2 hj2 rm hy2 => ?_
    have p : 0 < ({ τ with accu := z } : Spec).sp.toNat := by have rm : 256 ≤ τ.sp.toNat := rm; show 0 < τ.sp.toNat; omega
    have O3 := O2.push p
    refine Must.global x3.wf n (((a1.right x2.le).right x3.le).left e4) hy2 fun j3 y3 hj3 hy3 => ?_
    have O4 := O3.set_accu (O3.glob (i := n) (by omega))
    refine Must.adds A.1 x4.wf (by simp) (((a1.right x2.le).right x3.le).right x4.le) hy3 fun j4 hj4 rm4 ax => ?_
    have top : ({ τ with accu := z } : Spec).push.stack ({ τ with accu := z } : Spec).push.sp = z := by simp [Spec.push]
    have psp : ({ τ with accu := z } : Spec).push.sp.toNat = τ.sp.toNat - 1 := sub_one' p
    have p : 0 < τ.sp.toNat := p
    have hadd : (({ τ with accu := z } : Spec).push.sp + 1).toNat = τ.sp.toNat := by rw [add_one (by omega), psp]; omega
    refine .step (eq_exn (n := n) (b := b) (by rw [ax _ (Nat.le_refl _) (by omega), A.2]; rfl) O4 (O3.exns n hn) (fun a o => by show (({ τ with accu := z } : Spec).push.stack ({ τ with accu := z } : Spec).push.sp = _ ↔ _); rw [top]; exact hb a o)
      (fun p => by show ({ τ with accu := z } : Spec).push.stack ({ τ with accu := z } : Spec).push.sp ≠ _; rw [top]; exact hc p)) ?_
    refine D _ _ (by omega) (.inl ⟨W1, _, A.1.at.2 ⟨by rw [A.1.cp], ?_⟩, (by show Vm.bool b = _; rfl), ?_, O4.up (G.vbool b) (by show _ ≤ (({ τ with accu := z } : Spec).push.sp + 1).toNat; rw [hadd]; exact Nat.le_trans (Nat.le_of_eq psp) (Nat.sub_le _ _))⟩)
    · show 256 ≤ (({ τ with accu := z } : Spec).push.sp + 1).toNat; rw [hadd]; exact rm
    · have kq := Kept.push (W := W1) (σ := { τ with accu := z }) p
      refine Kept.pop (m := 0) (n := 1) (τ := { τ with accu := z }.push) ?_ (by rw [psp]; exact hadd.trans (by omega)) rfl rfl rfl
      have k0 : Kept 0 W σ W1 { τ with accu := z } := kp.same rfl rfl rfl rfl
      exact k0.trans kq
  have low : ∀ {a a' : BitVec 18} {o : Obj}, W1.obj a = some (.exn n) → W1.obj a' = some o → o ≠ .exn n → a' ≠ a := fun h1 h2 ne e => by subst e; rw [h1] at h2; cases h2; exact ne rfl
  have nc : ∀ {v : Val} {z : Value}, VR W1 v z → ∀ p, z ≠ .code p := fun {v z} r p e => by subst e; cases v <;> simp [VR, Vm.bool] at r
  -- another exception, or this one
  have same : ∀ {j : Nat} {z : Value}, VR W1 (.exn j) z → ∀ a, W1.obj a = some (.exn n) → (z = .block a ↔ decide (j = n) = true) := by
    intro j z ⟨a', e, o'⟩ a o
    subst e
    refine ⟨fun h => ?_, fun h => ?_⟩
    · cases h; rw [o] at o'; cases o'; simp
    · have := of_decide_eq_true h; subst this; rw [O1.exn1 a a' _ o o']
  cases hv : v.isExn n with
  | none => rw [hv] at D; exact D.elim
  | some b =>
    rw [hv] at D; simp only at D
    split at D
    case isFalse => exact D.elim
    next hn =>
    unfold Val.isExn at hv
    split at hv
    · next i =>
      cases ar : exnHasArg n with
      | true =>
        simp only [ar, Bool.not_true, Bool.false_and, Option.some.injEq] at hv; subst hv
        rw [ar, if_pos rfl] at hs2; subst hs2
        -- its name is no exception
        obtain ⟨b', e, o⟩ := rv
        obtain ⟨_, u, u1, u2, u3⟩ := (O1.exn b' i o).name
        obtain ⟨m, B, code⟩ := field_adds x1.wf (.inl ⟨rfl, rfl⟩) 0
        refine Must.adds B x1.wf (by simp) (a1.left e2) hy fun j2 hj2 rm ax => ?_
        refine .step (getfield_step (F := F) (c := s1.cp) (σ := τ) (a := b') (i := 0) (n := m) (v := .block u) (by
          rcases code with ⟨u1, u2, rfl⟩ | ⟨u0, u1, rfl⟩
          · exact .inl ⟨by rw [ax _ (Nat.le_refl _) (by omega), u1], by rw [ax _ (by omega) (by omega), u2], rfl⟩
          · exact .inr ⟨u0, by rw [ax _ (Nat.le_refl _) (by omega), u1], rfl⟩) e u1) ?_
        refine rest false _ _ (.block u) (by omega) (B.at.2 ⟨by rw [B.cp], rm⟩) (O1.set_accu ?_) (fun a oa => ⟨fun h => ?_, fun h => by cases h⟩) (by nofun) hn (D.later (by omega))
        · intro b h; cases h
          have := (fit_halves O1.fit); have := O1.snd.top
          exact ⟨fun h => by have := h.1; omega, fun _ => by simp only [Mem.half]; omega⟩
        · cases h; rw [oa] at u3; cases u3
      | false =>
        simp only [ar, Bool.not_false, Bool.true_and, Option.some.injEq] at hv; subst hv
        rw [ar, if_neg (by simp)] at hs2; subst hs2
        exact rest _ j y τ.accu hj hy O1 (same rv) (nc rv) hn (D.later (Nat.le_refl _))
    · next i u us =>
      cases ar : exnHasArg n with
      | true =>
        simp only [ar, Bool.true_and, Option.some.injEq] at hv; subst hv
        rw [ar, if_pos rfl] at hs2; subst hs2
        exact part_ok x1.wf 0 (a1.left e2) hy O1 rv (u := .exn i) rfl fun j2 y2 z hj2 hy2 rz O2 => rest _ j2 y2 z (by omega) hy2 O2 (same rz) (nc rz) hn (D.later hj2)
      | false =>
        simp only [ar, Bool.false_and, Option.some.injEq] at hv; subst hv
        rw [ar, if_neg (by simp)] at hs2; subst hs2
        refine rest _ j y τ.accu hj hy O1 (fun a oa => ⟨fun h => ?_, fun h => by cases h⟩) (nc rv) hn D
        obtain ⟨b', e, o⟩ := rv
        rw [e] at h; cases h; rw [oa] at o; cases o
    · cases hv

/-! ### `try` -/

/-- PUSHTRAP. -/
theorem pushtrap_step {c c' : Nat} (h1 : F.get c = some (word (89 : Nat))) (h2 : F.get (c + 1) = some (word ((c' : Int) - (c + 1 : Nat)))) :
    Step F (σ.at c) (.next (({ σ with sp := σ.sp - 4, trap := σ.sp - 4, stack := lay σ.stack (σ.sp - 4) 4 (ofList [.code (loc c'), .int (σ.trap.setWidth 31), σ.env, .int (σ.extra.setWidth 31)]) } : Spec).at (c + 2))) := by
  refine (step_loc h1 (op := .pushtrap) rfl).eq ?_
  simp only [exec, at_pc, loc_one, loc_two, (F.of_get h2).1, target_loc]; rfl

/-- `try`, given that the handler is right (`H`): it starts at `s5`, with the exception in the accumulator and the stack as it was before the `try`. -/
theorem try_frame {a h : Expr} (ha : Correct F ap N a) {Γ : Ctx} {cap env : List String} {tl : Bool} {s s2 s5 s6 t : St} {x : Spec} {ρ : Locals} {k : Nat} {K : Ans → Store → Spec → Prop} {nm : String}
    (h2 : comp Γ cap false ("" :: "" :: "" :: "" :: env) a (s.br 89) = some s2) (w : WF s)
    (e5 : s5 = ((s2.emit 90).br 84).here.patch (s.cp + 1) ((s2.emit 90).br 84).cp) (x6 : Ext s5 s6) (e7 : t = s6.here.patch ((s2.emit 90).cp + 1) s6.cp)
    (ag : AgreeH F t s.fz t.fz) (it : Items F Γ t s.fz) (hx : At s x σ) (O : Ok F W μ σ) (E : EnvOk W σ env cap ρ (Uses a))
    (H : WF s5 → AgreeH F s6 s5.fz s6.fz → Items F Γ s6 s5.fz → ∀ (v : Val) (W' : World) (υ y : Spec) (μ' : Store) (j : Nat) (P : Nat → Spec → Prop), At s5 y υ → Ok F W' μ' υ → Kept 0 W σ W' υ → VR W' v υ.accu →
      Ends F P N (Norm F 0 s6 W σ) j (evalE ap N Γ h (Locals.caught ρ nm v) μ') → Must F P j y)
    (D : Ends F P N (Fin F tl K t W σ) k (match evalE ap N Γ a ρ μ with
      | .raised v μ => evalE ap N Γ h (Locals.caught ρ nm v) μ
      | r => r)) : Must F P k x := by
  have a1 := br_adds w plain_exn.1 rfl
  have x2 := comp_ext a h2 a1.1.ext.wf
  have A := adds0 x2.wf plain_exn.2.1 rfl
  have x3 := x2.trans A.1.ext
  have a2 := br_adds x3.wf plain_br.2.1 rfl
  have pA : (s2.emit 90).pending = s2.pending := by simp
  have cA := A.1.cp; have fA := A.1.fz
  generalize hs3 : s2.emit 90 = s3 at *
  obtain ⟨w5, n5, c5, f5, _, n7, c7, f7, l6, l1, f2, c2, l23, l3, l56, k1, o1, p1, k3, o2, p2, k6, la, lb, pt, p3, p6, posa, posb⟩ :=
    IfParts.facts ⟨.refl w, ⟨a1.1, a1.2, rfl⟩, x3, ⟨a2.1, a2.2, rfl⟩, e5, x6, e7⟩ (by simp) (by simp)
  have h1h := w.holes
  have l22 := x2.le; have lw2 := x2.wf.le
  have hol : ∀ it, it ∈ t.pending → it.pos ≠ s.cp ∧ it.pos ≠ s.cp + 1 ∧ it.pos ≠ s3.cp ∧ it.pos ≠ s3.cp + 1 ∧ it.pos ≠ s2.cp := fun it hi => by
    rw [pt] at hi
    rcases List.mem_append.1 hi with hi | hi
    · have := posb it hi; omega
    · rw [← p3] at hi; rw [pA] at hi
      have := x2.wf.holes it hi
      rcases List.mem_append.1 (p3 ▸ pA ▸ hi : it ∈ la ++ s.pending) with hi | hi
      · have := posa it hi; omega
      · have := h1h it hi; omega
  have q1 : AgreeH F s s.fz s.cp := ag.part (Nat.le_refl _) (by omega) (fun w _ u2 => k1 w u2) fun it hi => by
    rw [pt] at hi
    rcases List.mem_append.1 hi with hi | hi
    · have := posb it hi; right; right; omega
    · rcases List.mem_append.1 hi with hi | hi
      · have := posa it hi; right; right; omega
      · exact .inl hi
  have q3 : AgreeH F s3 (s.br 89).fz s3.cp := ag.part (by omega) (by omega) (fun w u1 u2 => k3 w (by omega) u2) fun it hi => by
    rw [pt] at hi
    rcases List.mem_append.1 hi with hi | hi
    · have := posb it hi; right; right; omega
    · left; rw [p3]; exact hi
  have q6 : AgreeH F s6 s5.fz s6.cp := ag.part (by omega) (by omega) (fun w u1 u2 => k6 w u1) fun it hi => by
    left; rw [p6, p3]; rw [pt] at hi; exact hi
  have short : ∀ {u : St} {a b c : Nat}, AgreeH F u a b → c ≤ b → AgreeH F u a c := fun h l w u1 u2 => h w u1 (by omega)
  have i3 : Items F Γ s3 (s.br 89).fz := it.sub (by omega) fun i h => by rw [pt]; rw [p3] at h; simp at h ⊢; exact .inr h
  have i6 : Items F Γ s6 s5.fz := it.sub (by omega) fun i h => by rw [pt]; rw [p6, p3] at h; exact h
  have gt : ∀ {x : Nat} {z : Int}, s.fz ≤ x → x < t.fz → (∀ it, it ∈ t.pending → it.pos ≠ x) → t.code x = z → F.get x = some (word z) := fun u1 u2 u3 u4 => by rw [ag _ u1 u2 u3, u4]
  have q3' := short q3 l3
  have q2 : AgreeH F s2 (s.br 89).fz s2.fz := q3'.left (hs3 ▸ A.1.ext)
  have i2 : Items F Γ s2 (s.br 89).fz := i3.left (hs3 ▸ A.1.ext)
  have hlen := E.len
  refine Must.settle w hx (q1.words h1h) fun j hj rm => ?_
  have rm : 256 ≤ σ.sp.toNat := rm
  refine .step (pushtrap_step (c' := s3.cp + 2) (gt (by omega) (by omega) (fun it h => (hol it h).1) o1) (gt (by omega) (by omega) (fun it h => (hol it h).2.1) p1)) ?_
  -- the trap frame
  have hsp : (σ.sp - 4).toNat = σ.sp.toNat - 4 := by rw [BitVec.toNat_sub]; have := σ.sp.isLt; show (2 ^ 15 - 4 + _) % _ = _; omega
  have ly : ∀ j, j < 4 → lay σ.stack (σ.sp - 4) 4 (ofList [.code (loc (s3.cp + 2)), .int (σ.trap.setWidth 31), σ.env, .int (σ.extra.setWidth 31)]) (slot (σ.sp.toNat - 4 + j)) =
      ofList [.code (loc (s3.cp + 2)), .int (σ.trap.setWidth 31), σ.env, .int (σ.extra.setWidth 31)] j := fun j hj => by
    have : (slot (σ.sp.toNat - 4 + j) - (σ.sp - 4)).toNat = j := by rw [BitVec.toNat_sub, hsp, slot_nat (by omega)]; omega
    unfold lay; rw [this, if_pos hj]
  have lo : ∀ i, σ.sp.toNat ≤ i → i < 2 ^ 15 → lay σ.stack (σ.sp - 4) 4 (ofList [.code (loc (s3.cp + 2)), .int (σ.trap.setWidth 31), σ.env, .int (σ.extra.setWidth 31)]) (slot i) = σ.stack (slot i) := fun i h h' => by
    unfold lay; rw [if_neg]; rw [BitVec.toNat_sub, hsp, slot_nat h']; omega
  generalize hL : lay σ.stack (σ.sp - 4) 4 (ofList [.code (loc (s3.cp + 2)), .int (σ.trap.setWidth 31), σ.env, .int (σ.extra.setWidth 31)]) = L at ly lo
  have O1 : Ok F W μ { σ with sp := σ.sp - 4, trap := σ.sp - 4, stack := L } := O.regs rfl rfl rfl rfl O.accu O.env fun i h h' => by
    have h : (σ.sp - 4).toNat ≤ i := h
    show G F W σ (L (slot i))
    by_cases c : i < σ.sp.toNat
    · have e := ly (i - (σ.sp.toNat - 4)) (by omega)
      rw [show σ.sp.toNat - 4 + (i - (σ.sp.toNat - 4)) = i by omega] at e
      rw [e]
      have : i - (σ.sp.toNat - 4) = 0 ∨ i - (σ.sp.toNat - 4) = 1 ∨ i - (σ.sp.toNat - 4) = 2 ∨ i - (σ.sp.toNat - 4) = 3 := by omega
      rcases this with e | e | e | e <;> rw [e]
      · exact G.code _
      · exact G.int _
      · exact O.env
      · exact G.int _
    · rw [lo i (by omega) (by omega)]; exact O.stk (by omega) h'
  -- but for the handler, the surroundings are the same
  have kp : Kept 4 W σ W { σ with sp := σ.sp - 4, stack := L } := ⟨by show (σ.sp - 4).toNat + 4 = _; omega, rfl, .refl _ _, fun i h h' => by
    show Carry _ _ _ (L (slot i)); rw [lo i h (by omega)]; exact .refl _ _, rfl⟩
  have E1 := E.kept kp
  have E1 : EnvOk W { σ with sp := σ.sp - 4, trap := σ.sp - 4, stack := L } ("" :: "" :: "" :: "" :: env) cap ρ (Uses a) := ⟨E1.len, E1.loc, E1.capt, E1.out⟩
  rcases room_or { σ with sp := σ.sp - 4, trap := σ.sp - 4, stack := L } with rm1 | fu
  case inr => exact .full fu
  -- what is in the frame when it is used
  have tw : ((σ.trap.setWidth 31).setWidth 15 : BitVec 15) = σ.trap := by apply BitVec.eq_of_toNat_eq; have := σ.trap.isLt; simp only [BitVec.toNat_setWidth]; omega
  have xw : ((σ.extra.setWidth 31).setWidth 8 : BitVec 8) = σ.extra := by apply BitVec.eq_of_toNat_eq; have := σ.extra.isLt; simp only [BitVec.toNat_setWidth]; omega
  have tl' : (σ.trap.setWidth 31 : BitVec 31).toNat < 2 ^ 15 := by have := σ.trap.isLt; simp only [BitVec.toNat_setWidth]; omega
  have xl' : (σ.extra.setWidth 31 : BitVec 31).toNat < 256 := by have := σ.extra.isLt; simp only [BitVec.toNat_setWidth]; omega
  have st1 : ∀ j, ({ σ with sp := σ.sp - 4, trap := σ.sp - 4, stack := L } : Spec).stack (slot (σ.sp.toNat - 4 + j)) = L (slot (σ.sp.toNat - 4 + j)) := fun _ => rfl
  refine ha Γ cap false _ (s.br 89) s2 h2 a1.1.ext.wf q2 i2 W _ { σ with sp := σ.sp - 4, trap := σ.sp - 4, stack := L } ρ μ (j + 1) P K (a1.1.at.2 ⟨by rw [a1.1.cp], rm1⟩) O1 E1 .no ?_
  generalize evalE ap N Γ a ρ μ = r at D
  cases r with
  | wrong => exact D
  | timeout => exact fun j2 y h => D j2 y (by omega)
  | val v μ1 =>
    intro j2 y hj2 hy
    rcases hy with ⟨W1, τ, hy, rv, kq, O2⟩ | ⟨h, _⟩
    case inr => cases h
    subst hs3
    have hs := kq.sp
    have hs : τ.sp.toNat = σ.sp.toNat - 4 := by have : τ.sp.toNat + 0 = (σ.sp - 4).toNat := hs; omega
    refine Must.adds A.1 x2.wf (by simp) (q3'.right l22) hy fun j3 hj3 rm3 ax => ?_
    have t1 : τ.stack (τ.sp + 1) = .int (σ.trap.setWidth 31) := by
      have := kq.stack (σ.sp.toNat - 4 + 1) (by show (σ.sp - 4).toNat ≤ _; omega) (by omega)
      rw [st1, ly 1 (by omega)] at this
      have e : τ.sp + 1 = slot (σ.sp.toNat - 4 + 1) := by rw [← hs, slot_sp]; rfl
      rw [e]; exact this
    have hadd : (τ.sp + 4).toNat = σ.sp.toNat := by have := add_nat (a := τ.sp) (k := 4) (by omega); rw [hs] at this; exact this.trans (by omega)
    have S := step_loc (σ := τ) (c := s2.cp) (m := 90) (op := .poptrap) (by rw [ax _ (Nat.le_refl _) (by omega), A.2]) rfl
    have t1' : (τ.at s2.cp).stack ((τ.at s2.cp).sp + 1) = .int (σ.trap.setWidth 31) := t1
    have S : Step F (τ.at s2.cp) (.next (({ τ with trap := σ.trap, sp := τ.sp + 4 } : Spec).at (s2.emit 90).cp)) := S.eq (by
      simp only [exec, t1', if_pos tl', tw, at_pc, loc_one, A.1.cp]; rfl)
    refine .step S (.step (branch_step (t := s6.cp) (gt (by omega) (by omega) (fun it h => (hol it h).2.2.1) o2) (gt (by omega) (by omega) (fun it h => (hol it h).2.2.2.1) p2)) ?_)
    refine D _ _ (by omega) (.inl ⟨W1, { τ with trap := σ.trap, sp := τ.sp + 4 }, (at_none n7).2 ⟨by rw [c7], ?_⟩, rv, ⟨?_, kq.extra, kq.env, fun i h1 h2 => ?_, rfl⟩,
      O2.regs rfl rfl rfl rfl O2.accu O2.env fun i h h' => O2.stk (by have h : (τ.sp + 4).toNat ≤ i := h; omega) h'⟩)
    · show 256 ≤ (τ.sp + 4).toNat; omega
    · show (τ.sp + 4).toNat + 0 = _; omega
    · have := kq.stack i (by show (σ.sp - 4).toNat ≤ _; omega) h2
      rw [show ({ σ with sp := σ.sp - 4, trap := σ.sp - 4, stack := L } : Spec).stack (slot i) = L (slot i) from rfl, lo i h1 (by omega)] at this
      exact this
  | raised v μ1 =>
    intro j2 y hj2 hy
    rcases hy with ⟨W1, z, st, rmy, rv, O2, ht, hzs, sk⟩ | ⟨h, _⟩
    case inr => cases h
    have ht : z.trap = σ.sp - 4 := ht
    have hzs : z.sp.toNat ≤ σ.sp.toNat - 4 := by have : z.sp.toNat ≤ (σ.sp - 4).toNat := hzs; omega
    have fr : ∀ j, j < 4 → Carry W (ofList [.code (loc (s3.cp + 2)), .int (σ.trap.setWidth 31), σ.env, .int (σ.extra.setWidth 31)] j) W1 (z.stack (slot (σ.sp.toNat - 4 + j))) := fun j hj => by
      have := sk (σ.sp.toNat - 4 + j) (by show (σ.sp - 4).toNat ≤ _; omega) (by show (σ.sp - 4).toNat ≤ _; omega) (by omega)
      rw [st1, ly j hj] at this; exact this
    have ts : ∀ n : Nat, n < 4 → (σ.sp - 4) + BitVec.ofNat 15 n = slot (σ.sp.toNat - 4 + n) := fun n _ => by rw [← hsp, slot_sp]
    have f0 : z.stack z.trap = .code (loc (s3.cp + 2)) := by have := fr 0 (by omega); rw [← ts 0 (by omega), show σ.sp - 4 + BitVec.ofNat 15 0 = σ.sp - 4 from BitVec.add_zero _] at this; rw [ht]; exact this
    have f1 : z.stack (z.trap + 1) = .int (σ.trap.setWidth 31) := by have := fr 1 (by omega); rw [← ts 1 (by omega)] at this; rw [ht]; exact this
    have f3 : z.stack (z.trap + 3) = .int (σ.extra.setWidth 31) := by have := fr 3 (by omega); rw [← ts 3 (by omega)] at this; rw [ht]; exact this
    have f2 : Carry W σ.env W1 (z.stack (z.trap + 2)) := by have := fr 2 (by omega); rw [← ts 2 (by omega)] at this; rw [ht]; exact this
    have nt : z.trap ≠ noTrap := fun h => by rw [ht] at h; have := congrArg BitVec.toNat h; rw [hsp] at this; have q : noTrap.toNat = 32767 := rfl; have := σ.sp.isLt; omega
    have hadd : (z.trap + 4).toNat = σ.sp.toNat := by have := add_nat (a := σ.sp - 4) (k := 4) (by omega); rw [ht]; exact this.trans (by omega)
    have g2 : G F W1 z (z.stack (z.trap + 2)) := by
      rw [ht, show σ.sp - 4 + 2 = slot (σ.sp.toNat - 4 + 2) from ts 2 (by omega)]; exact O2.stk (by omega) (by omega)
    have S : Step F y (.next (({ z with trap := σ.trap, env := z.stack (z.trap + 2), extra := σ.extra, sp := z.trap + 4 } : Spec).at s5.cp)) := st.eq (by
      unfold Spec.raise; rw [if_neg nt]; simp only [f0, f1, f3, if_pos (And.intro xl' tl'), tw, xw, c5]; rfl)
    refine .step S (H w5 (short q6 l6) i6 v W1 { z with trap := σ.trap, env := z.stack (z.trap + 2), extra := σ.extra, sp := z.trap + 4 } _ μ1 (j2 + 1) P ((at_none n5).2 ⟨rfl, by show 256 ≤ (z.trap + 4).toNat; omega⟩) ?_ ?_ rv ?_)
    · refine O2.regs rfl rfl rfl rfl O2.accu g2 fun i h h' => ?_
      have h : (z.trap + 4).toNat ≤ i := h
      exact O2.stk (by omega) h'
    · refine ⟨?_, rfl, f2, fun i h1 h2 => ?_, rfl⟩
      · show (z.trap + 4).toNat + 0 = _; omega
      · have := sk i (by show (σ.sp - 4).toNat ≤ _; omega) (by show (σ.sp - 4).toNat ≤ _; omega) h2
        rw [show ({ σ with sp := σ.sp - 4, trap := σ.sp - 4, stack := L } : Spec).stack (slot i) = L (slot i) from rfl, lo i h1 (by omega)] at this
        exact this
    · have D : Ends F P N (Fin F tl K t W σ) k (evalE ap N Γ h (Locals.caught ρ nm v) μ1) := D
      refine (D.later (by omega)).ret.bind fun u μ2 j3 y3 hj3 hy3 D => ?_
      obtain ⟨W2, υ, hy3, ru, kr, O3⟩ := hy3
      refine Must.settle x6.wf hy3 ((q6.right l56).words x6.wf.holes) fun j4 hj4 rm2 => ?_
      exact D _ _ hj4 (.inl ⟨_, _, (at_none n7).2 ⟨by rw [c7], rm2⟩, ru, kr, O3⟩)

theorem tryw_ok (z : String) {a b : Expr} (ha : Correct F ap N a) (hb : Correct F ap N b) (hz : z = "_" → "_" ∉ freeIn b [] []) : Correct F ap N (.tryw a z b) := by
  intro Γ cap tl env s t h w ag it W x σ ρ μ k P K hx O E T D
  simp only [comp, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨s2, h2, h⟩ := h
  simp only [evalE] at D
  have a1 := br_adds w plain_exn.1 rfl
  have x2 := comp_ext a h2 a1.1.ext.wf
  have x3 := x2.trans (adds0 x2.wf plain_exn.2.1 rfl).1.ext
  have a2 := br_adds x3.wf plain_br.2.1 rfl
  have x4 := here_ext a2.1.ext.wf
  have x5 := patch_wf x4.1.wf x4.2.1 (s.cp + 1) ((s2.emit 90).br 84).cp
  have hlen := E.len
  split at h <;> simp only [Option.bind_eq_some_iff] at h <;> obtain ⟨s5, h5, h6⟩ := h
  · next hz' =>
    have x6 := comp_ext b h5 x5.1
    refine try_frame ha (nm := z) h2 w rfl x6 (Option.some.inj h6).symm ag it hx O (E.sub fun x h => .inl h) (fun w5 q6 i6 v W' υ y μ' j P hy O' kp rv D => ?_) D
    have hc : Locals.caught ρ z v = ρ := by unfold Locals.caught; rw [if_pos hz']
    rw [hc] at D
    refine hb Γ cap false env _ s5 h5 w5 q6 i6 W' _ υ ρ μ' j P (fun _ _ _ => True) hy O' (EnvOk.kept (E.sub fun x h => ?_) kp) .no (D.imp fun a μ y h => ?_)
    · refine .inr ⟨h, fun e => hz hz' ?_⟩
      rw [free_mem]; rw [e, hz'] at h; exact .inr ⟨h, by simp⟩
    · have h := h.resolve_right fun h => by cases h.1
      cases a with
      | exn v => exact Raised.kept h kp
      | ret v => obtain ⟨W2, τ, g1, g2, g3, g4⟩ := h; exact ⟨W2, τ, g1, g2, kp.trans g3, g4⟩
  · next hz' =>
    have xp := (push_ext x5.1).1
    have x6 := comp_ext b h5 xp.wf
    have x7 := pop_ext x6.wf 1
    refine try_frame ha (nm := z) h2 w rfl (xp.trans (x6.trans x7)) (Option.some.inj h6).symm ag it hx O (E.sub fun x h => .inl h) (fun w5 q6 i6 v W' υ y μ' j P hy O' kp rv D => ?_) D
    have hc : Locals.caught ρ z v = (z, v) :: ρ := by unfold Locals.caught; rw [if_neg hz']
    rw [hc] at D
    refine Must.push w5 (x6.trans x7) q6 hy fun j2 y2 hj2 rm hy2 => ?_
    have p : 0 < υ.sp.toNat := by have rm : 256 ≤ υ.sp.toNat := rm; omega
    have kq := Kept.push (W := W') p
    have hsp := kp.sp; have hsq := kq.sp
    have E2 : EnvOk W' υ.push (z :: env) cap ((z, v) :: ρ) (Uses b) :=
      (EnvOk.name (((E.sub (S' := fun x => Uses b x ∧ x ≠ z) fun x h => .inr h).kept kp).kept kq) z (by rw [push_top]; exact rv)).sub fun y u => by
        by_cases c : y = z
        · exact .inr c
        · exact .inl ⟨u, c⟩
    refine hb Γ cap false _ _ s5 h5 xp.wf ((q6.right xp.le).left x7) ((i6.right xp.le).left x7) W' y2 υ.push _ μ' j2 P (fun _ _ _ => True) hy2 (O'.push p) E2 .no
      ((D.later hj2).ret.bind (fun u μ j3 y3 hj3 hy3 D => ?_) fun v μ y h => Raised.kept (h.resolve_right fun h => by cases h.1) (kp.trans kq))
    rcases hy3 with ⟨W2, ω, hy3, ru, kr, O2⟩ | ⟨h, _⟩
    case inr => cases h
    have hsr := kr.sp
    have hadd : (ω.sp + BitVec.ofNat 15 1).toNat = ω.sp.toNat + 1 := add_nat (by omega)
    refine Must.pop x6.wf 1 1 rfl ((q6.right xp.le).right x6.le) hy3 fun j4 y4 hj4 hy4 => D j4 y4 hj4 ⟨W2, _, hy4, ru, ?_, O2.up O2.accu (by omega)⟩
    exact Kept.pop (m := 0) (n := 1) (kp.trans (kq.trans kr)) hadd rfl rfl rfl

end Ml
