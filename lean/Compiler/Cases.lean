import Compiler.LetRec
/- The remaining forms of expression, one by one. -/
namespace Ml
open Vm St
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option autoImplicit false
attribute [local irreducible] St.emit

variable {F : Mem} {ap : Val → List Val → Store → Res} {N : Nat} {P : Nat → Spec → Prop}

theorem Ends.ret {Q : Ans → Store → Spec → Prop} {k : Nat} {r : Res} (h : Ends F P N Q k r) : Ends F P N Q k (r.bind .val) := by cases r <;> exact h

/-- Agreement for a part of the code, whose own pending operands are among those of the whole. -/
theorem AgreeH.part {u v : St} {a b a' b' : Nat} (h : AgreeH F u a b) (l1 : a ≤ a') (l2 : b' ≤ b) (c : ∀ w, a' ≤ w → w < b' → u.code w = v.code w)
    (p : ∀ it, it ∈ u.pending → it ∈ v.pending ∨ it.pos < a' ∨ b' ≤ it.pos) : AgreeH F v a' b' := fun w h1 h2 hw => by
  rw [← c w h1 h2]
  refine h w (by omega) (by omega) fun it hi => ?_
  rcases p it hi with q | q | q
  · exact hw it q
  · omega
  · omega
theorem Items.sub {Γ : Ctx} {u v : St} {a a' : Nat} (h : Items F Γ u a) (l : a ≤ a') (p : ∀ it, it ∈ v.pending → it ∈ u.pending) : Items F Γ v a' := fun it hi hp => h it (p it hi) (by omega)

theorem int_ok (n : BitVec 31) : Correct F ap N (.int n) := by
  intro Γ cap tl env s t h w ag it W x σ ρ μ k P K hx O E T D
  simp only [comp] at h; cases h
  exact Must.const w n _ rfl ag hx fun j y hj hy => D j y hj (.inl ⟨W, _, hy, rfl, ⟨rfl, rfl, .refl _ _, fun _ _ _ => .refl _ _, rfl⟩, O.set_accu (G.int n)⟩)
theorem bool_ok (b : Bool) : Correct F ap N (.bool b) := by
  intro Γ cap tl env s t h w ag it W x σ ρ μ k P K hx O E T D
  simp only [comp] at h; cases h
  exact Must.const w (if b then 1 else 0) (if b then 1 else 0) (by cases b <;> rfl) ag hx fun j y hj hy =>
    D j y hj (.inl ⟨W, _, hy, rfl, ⟨rfl, rfl, .refl _ _, fun _ _ _ => .refl _ _, rfl⟩, O.set_accu (G.int _)⟩)

theorem variable_ok (z : String) (hz : z ≠ "") : Correct F ap N (.var z) := by
  intro Γ cap tl env s t h w ag it W x σ ρ μ k P K hx O E T D
  simp only [comp] at h
  have go : ∀ v, Means Γ ρ μ z v → Ends F P N (Fin F tl K t W σ) k (.val v μ) → Must F P k x := fun v m D =>
    var_ok h w ag hx O E rfl hz m fun j y a hj hy r O => D j y hj (.inl ⟨W, _, hy, r, ⟨rfl, rfl, .refl _ _, fun _ _ _ => .refl _ _, rfl⟩, O⟩)
  simp only [evalE] at D
  cases l : ρ.lookup z with
  | some v => rw [l] at D; exact go v (.inl l) D
  | none =>
    rw [l] at D
    cases g : Γ.globals.lookup z with
    | none => rw [g] at D; exact D.elim
    | some i =>
      rw [g] at D; simp only at D
      cases m : μ.globs i with
      | none => rw [m] at D; exact D.elim
      | some v => rw [m] at D; exact go v (.inr ⟨l, i, g, m⟩) D

theorem binop_ok (o : Op2) {a b : Expr} (ha : Correct F ap N a) (hb : Correct F ap N b) : Correct F ap N (.binop o a b) := by
  intro Γ cap tl env s t h w ag it W x σ ρ μ k P K hx O E T D
  have Ea := E.sub (S' := Uses a) fun x h => .inl h
  have Eb := E.sub (S' := Uses b) fun x h => .inr h
  unfold comp at h
  split at h
  · rw [evalE, if_pos (.inl rfl)] at D; simp only [binop_gt] at D
    exact two_ok ha hb (.cmp .lt) h w ag it hx O Ea Eb D
  · rw [evalE, if_pos (.inr rfl)] at D; simp only [binop_ge] at D
    exact two_ok ha hb (.cmp .le) h w ag it hx O Ea Eb D
  · next h1 h2 =>
    rw [evalE, if_neg (fun h => h.elim h1 h2)] at D
    exact two_ok hb ha o h w ag it hx O Eb Ea D

theorem ite_ok {c a b : Expr} (hc : Correct F ap N c) (ha : Correct F ap N a) (hb : Correct F ap N b) : Correct F ap N (.ite c a b) := by
  intro Γ cap tl env s t h w ag it W x σ ρ μ k P K hx O E T D
  simp only [comp, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨s1, h1, s3, h3, s6, h6, h7⟩ := h
  have x1 := comp_ext c h1 w
  have a1 := br_adds x1.wf plain_br.1 rfl
  have x3 := comp_ext a h3 a1.1.ext.wf
  have a2 := br_adds x3.wf plain_br.2.1 rfl
  have x4 := here_ext a2.1.ext.wf
  have x5 := patch_wf x4.1.wf x4.2.1 (s1.cp + 1) (s3.br 84).cp
  have x6 := comp_ext b h6 x5.1
  obtain ⟨w5, n5, c5, f5, e7, n7, c7, f7, l6, l1, f2, c2, l23, l3, l56, k1, o1, p1, k3, o2, p2, k6, la, lb, pt, p3, p6, posa, posb⟩ :=
    IfParts.facts ⟨x1, ⟨a1.1, a1.2, rfl⟩, x3, ⟨a2.1, a2.2, rfl⟩, rfl, x6, (Option.some.inj h7).symm⟩ (by simp) (by simp)
  have le1 := x1.le
  have h1h := x1.wf.holes
  have hol : ∀ it, it ∈ t.pending → it.pos ≠ s1.cp ∧ it.pos ≠ s1.cp + 1 ∧ it.pos ≠ s3.cp ∧ it.pos ≠ s3.cp + 1 := fun it hi => by
    rw [pt] at hi
    rcases List.mem_append.1 hi with hi | hi
    · have := posb it hi; omega
    · rcases List.mem_append.1 hi with hi | hi
      · have := posa it hi; omega
      · have := h1h it hi; omega
  have q1 : AgreeH F s1 s.fz s1.cp := ag.part (Nat.le_refl _) (by omega) (fun w _ u2 => k1 w u2) fun it hi => by
    rw [pt] at hi
    rcases List.mem_append.1 hi with hi | hi
    · have := posb it hi; right; right; omega
    · rcases List.mem_append.1 hi with hi | hi
      · have := posa it hi; right; right; omega
      · exact .inl hi
  have q3 : AgreeH F s3 (s1.br 86).fz s3.cp := ag.part (by omega) (by omega) (fun w u1 u2 => k3 w (by omega) u2) fun it hi => by
    rw [pt] at hi
    rcases List.mem_append.1 hi with hi | hi
    · have := posb it hi; right; right; omega
    · left; rw [p3]; exact hi
  have q6 : AgreeH F s6 (((s3.br 84).here).patch (s1.cp + 1) (s3.br 84).cp).fz s6.cp := ag.part (by omega) (by omega) (fun w u1 u2 => k6 w u1) fun it hi => by
    left; rw [p6, p3]; rw [pt] at hi; exact hi
  have short : ∀ {u : St} {a b c : Nat}, AgreeH F u a b → c ≤ b → AgreeH F u a c := fun h l w u1 u2 => h w u1 (by omega)
  have i1 : Items F Γ s1 s.fz := it.sub (Nat.le_refl _) fun i h => by rw [pt]; simp [h]
  have i3 : Items F Γ s3 (s1.br 86).fz := it.sub (by omega) fun i h => by rw [pt]; rw [p3] at h; simp at h ⊢; exact .inr h
  have i6 : Items F Γ s6 (((s3.br 84).here).patch (s1.cp + 1) (s3.br 84).cp).fz := it.sub (by omega) fun i h => by rw [pt]; rw [p6, p3] at h; exact h
  simp only [evalE] at D
  refine hc Γ cap false env s s1 h1 w (short q1 l1) i1 W x σ ρ μ k P K hx O (E.sub fun x h => .inl h) .no (D.bind fun v μ j y hj hy D => ?_)
  rcases hy with ⟨W1, τ, hy, rv, kp, O1⟩ | ⟨h, _⟩
  case inr => cases h
  refine Must.settle x1.wf hy ((q1.right le1).words h1h) fun j2 hj2 rm => ?_
  cases v with
  | int _ => exact D.elim
  | ref _ => exact D.elim
  | clo _ _ _ _ _ => exact D.elim
  | pap _ _ _ _ _ _ => exact D.elim
  | block _ _ => exact D.elim
  | exn _ => exact D.elim
  | str _ => exact D.elim
  | arr _ _ => exact D.elim
  | bytes _ _ => exact D.elim
  | bool b' =>
    have gt : ∀ {x : Nat} {z : Int}, s.fz ≤ x → x < t.fz → (∀ it, it ∈ t.pending → it.pos ≠ x) → t.code x = z → F.get x = some (word z) := fun u1 u2 u3 u4 => by rw [ag _ u1 u2 u3, u4]
    refine .step (ifnot_step (t := s3.cp + 2) (gt (by omega) (by omega) (fun it h => (hol it h).1) o1) (gt (by omega) (by omega) (fun it h => (hol it h).2.1) p1) b' rv) ?_
    have fin : ∀ {u : St} {W2 : World} {υ : Spec} {v : Val} {μ : Store} {j : Nat}, Kept 0 W1 τ W2 υ → Ok F W2 μ υ → VR W2 v υ.accu → Room υ → Ends F P N (Fin F tl K t W σ) j (.val v μ) → Must F P j (υ.at s6.cp) :=
      fun kq O2 ru rm2 D => D _ _ (Nat.le_refl _) (.inl ⟨_, _, (at_none n7).2 ⟨by rw [c7], rm2⟩, ru, kp.trans kq, O2⟩)
    cases b' with
    | true =>
      simp only [if_true]
      rw [show s1.cp + 2 = (s1.br 86).cp from a1.1.cp.symm]
      refine ha Γ cap tl env _ s3 h3 a1.1.ext.wf (short q3 l3) i3 W1 _ τ ρ μ (j2 + 1) P K (a1.1.at.2 ⟨rfl, rm⟩) O1 ((E.sub fun x h => .inr (.inl h)).kept kp) (T.kept kp) ((D.later (by omega)).ret.bind fun v μ j3 y3 hj3 hy3 D => ?_)
      rcases hy3 with ⟨W2, υ, hy3, ru, kq, O2⟩ | h
      · refine Must.settle x3.wf hy3 ((q3.right l23).words x3.wf.holes) fun j4 hj4 rm2 => ?_
        refine .step (branch_step (t := s6.cp) (gt (by omega) (by omega) (fun it h => (hol it h).2.2.1) o2) (gt (by omega) (by omega) (fun it h => (hol it h).2.2.2) p2)) ?_
        exact fin (u := t) kq O2 ru rm2 (D.later (by omega))
      · exact D j3 y3 (Nat.le_refl _) (.inr h)
    | false =>
      simp only [Bool.false_eq_true, if_false]
      rw [show s3.cp + 2 = _ from c5.symm]
      refine hb Γ cap tl env _ s6 h6 w5 (short q6 l6) i6 W1 _ τ ρ μ (j2 + 1) P K ((at_none n5).2 ⟨rfl, rm⟩) O1 ((E.sub fun x h => .inr (.inr h)).kept kp) (T.kept kp) ((D.later (by omega)).ret.bind fun v μ j3 y3 hj3 hy3 D => ?_)
      rcases hy3 with ⟨W2, υ, hy3, ru, kq, O2⟩ | h
      · refine Must.settle x6.wf hy3 ((q6.right l56).words x6.wf.holes) fun j4 hj4 rm2 => ?_
        exact fin (u := t) kq O2 ru rm2 (D.later (by omega))
      · exact D j3 y3 (Nat.le_refl _) (.inr h)

theorem letin_ok (z : String) {a b : Expr} (ha : Correct F ap N a) (hb : Correct F ap N b) : Correct F ap N (.letin z a b) := by
  intro Γ cap tl env s t h w ag it W x σ ρ μ k P K hx O E T D
  simp only [comp, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨s1, c1, s2, c2, h⟩ := h; cases h
  have x1 := comp_ext a c1 w
  have x2 := (push_ext x1.wf).1
  have x3 := comp_ext b c2 x2.wf
  have x4 := pop_ext x3.wf 1
  have e3 := x3.trans x4
  have a1 := ag.right x1.le; have i1 := it.right x1.le
  have hlen := E.len
  simp only [evalE] at D
  refine ha Γ cap false env s s1 c1 w (ag.left (x2.trans e3)) (it.left (x2.trans e3)) W x σ ρ μ k P K hx O (E.sub fun x h => .inl h) .no (D.bind fun v μ j y hj hy D => ?_)
  rcases hy with ⟨W1, τ, hy, rv, kp, O1⟩ | ⟨h, _⟩
  case inr => cases h
  refine Must.push x1.wf e3 a1 hy fun j2 y2 hj2 rm hy2 => ?_
  have p : 0 < τ.sp.toNat := by have rm : 256 ≤ τ.sp.toNat := rm; omega
  have kq := Kept.push (W := W1) p
  have hsp := kp.sp; have hsq := kq.sp
  have E2 : EnvOk W1 τ.push (z :: env) cap ((z, v) :: ρ) (Uses b) :=
    (EnvOk.name (((E.sub (S' := fun x => Uses b x ∧ x ≠ z) fun x h => .inr h).kept kp).kept kq) z (by rw [push_top]; exact rv)).sub fun y u => by
      by_cases c : y = z
      · exact .inr c
      · exact .inl ⟨u, c⟩
  refine hb Γ cap tl _ _ s2 c2 x2.wf ((a1.right x2.le).left x4) ((i1.right x2.le).left x4) W1 y2 τ.push _ μ j2 P K hy2 (O1.push p) E2 (((T.kept kp).kept kq).names (by simp)) ((D.later hj2).ret.bind (fun u μ j3 y3 hj3 hy3 D => ?_) (Fin.up (kp.trans kq)))
  rcases hy3 with ⟨W2, υ, hy3, ru, kr, O2⟩ | h
  · have hsr := kr.sp
    have hadd : (υ.sp + BitVec.ofNat 15 1).toNat = υ.sp.toNat + 1 := add_nat (by omega)
    refine Must.pop x3.wf 1 1 rfl ((a1.right x2.le).right x3.le) hy3 fun j4 y4 hj4 hy4 => D j4 y4 hj4 (.inl ⟨W2, _, hy4, ru, ?_, O2.up O2.accu (by omega)⟩)
    exact Kept.pop (m := 0) (n := 1) (kp.trans (kq.trans kr)) hadd rfl rfl rfl
  · exact D j3 y3 (Nat.le_refl _) (.inr h)

theorem while_ok {c b : Expr} (hc : Correct F ap N c) (hb : Correct F ap N b) : Correct F ap N (.while c b) := by
  intro Γ cap tl env s t h w ag it W x σ ρ μ k P K hx O E T D
  simp only [comp, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨s2, h2, s4, h4, h5⟩ := h; cases h5
  have x1 := here_ext w
  have x2 := comp_ext c h2 x1.1.wf
  have a1 := br_adds x2.wf plain_br.1 rfl
  have x4 := comp_ext b h4 a1.1.ext.wf
  have a2 := br_adds x4.wf plain_br.2.1 rfl
  have WP : WhileParts s s.here s2 (s2.br 86) s4 (s4.br 84) _ (s2.cp + 1) := ⟨rfl, x2, ⟨a1.1, a1.2, rfl⟩, x4, a2, rfl⟩
  obtain ⟨e1, n1, f1, c1, e6, n6, c6, f6, l2, l2', c3, f3, l4, l4', k2, o1, p1, k4, o2, p2, la, lb, pt, pa, pb, posa, posb⟩ := WP.facts w (by simp) (by simp)
  generalize hu : ((s4.br 84).patch (s4.cp + 1) s.here.cp).here.patch (s2.cp + 1) (s4.br 84).cp = s6 at *
  have K0 := const_ext e6.wf 0
  have a6 := ag.left K0
  have ls := w.le
  have hs := w.holes
  have it6 := it.left K0
  have hol : ∀ it, it ∈ s6.pending → it.pos ≠ s2.cp ∧ it.pos ≠ s2.cp + 1 ∧ it.pos ≠ s4.cp ∧ it.pos ≠ s4.cp + 1 := fun it hi => by
    rw [pt] at hi
    rcases List.mem_append.1 hi with hi | hi
    · have := posb it hi; omega
    · rcases List.mem_append.1 hi with hi | hi
      · have := posa it hi; omega
      · have := hs it hi; omega
  have q2 : AgreeH F s2 s.cp s2.cp := a6.part ls (by omega) (fun w _ u2 => k2 w u2) fun it hi => by
    rw [pt] at hi
    rcases List.mem_append.1 hi with hi | hi
    · have := posb it hi; right; right; omega
    · left; rw [pa]; exact hi
  have q4 : AgreeH F s4 (s2.br 86).fz s4.cp := a6.part (by omega) (by omega) (fun w u1 u2 => k4 w (by omega) u2) fun it hi => by
    left; rw [pb, pa]; rw [pt] at hi; exact hi
  have short : ∀ {u : St} {a b c : Nat}, AgreeH F u a b → c ≤ b → AgreeH F u a c := fun h l w u1 u2 => h w u1 (by omega)
  have i2 : Items F Γ s2 s.here.fz := it6.sub (by omega) fun i h => by rw [pt]; rw [pa] at h; exact List.mem_append_right _ h
  have i4 : Items F Γ s4 (s2.br 86).fz := it6.sub (by omega) fun i h => by rw [pt]; rw [pb, pa] at h; exact h
  have gt : ∀ {x : Nat} {z : Int}, s.fz ≤ x → x < s6.fz → (∀ it, it ∈ s6.pending → it.pos ≠ x) → s6.code x = z → F.get x = some (word z) := fun u1 u2 u3 u4 => by rw [a6 _ u1 u2 u3, u4]
  simp only [evalE] at D
  refine Must.settle w hx (fun w' u1 u2 => ?_) fun j hj rm => ?_
  · rw [a6 w' u1 (by omega) fun it hi => ?_, k2 w' (by omega), x2.same w' (by omega)]; rfl
    rw [pt] at hi
    rcases List.mem_append.1 hi with hi | hi
    · have := posb it hi; omega
    · rcases List.mem_append.1 hi with hi | hi
      · have := posa it hi; omega
      · have := hs it hi; omega
  · refine while_loop (exit_ := s4.cp + 2) (N := N) (fc := evalE ap N Γ c ρ) (fb := evalE ap N Γ b ρ) (Q := Fin F tl K _ W σ) x2.wf x4.wf ?_ ?_ ((q2.right l2).words x2.wf.holes) ((q4.right l4).words x4.wf.holes)
      (gt (by omega) (by omega) (fun it h => (hol it h).1) o1) (gt (by omega) (by omega) (fun it h => (hol it h).2.1) p1) (gt (by omega) (by omega) (fun it h => (hol it h).2.2.1) o2)
      (gt (by omega) (by omega) (fun it h => (hol it h).2.2.2) p2) Fin.passes ?_ N (Nat.le_refl _) W σ μ j P rm (.refl _ _) O (D.later hj)
    · intro W' τ μ k P rm kp O D
      exact hc Γ cap false env s.here s2 h2 e1.wf (short (by rw [f1]; exact q2) l2') i2 W' _ τ ρ μ k P K ((at_none n1).2 ⟨by rw [c1], rm⟩) O ((E.sub fun x h => .inl h).kept kp) .no
        (D.imp fun v μ y h => h.resolve_right fun h => by cases h.1)
    · intro W' τ μ k P rm kp O D
      exact hb Γ cap false env _ s4 h4 a1.1.ext.wf (short q4 l4') i4 W' _ τ ρ μ k P K (a1.1.at.2 ⟨by rw [c3], rm⟩) O ((E.sub fun x h => .inr h).kept kp) .no
        (D.imp fun v μ y h => h.resolve_right fun h => by cases h.1)
    · intro W' τ μ k P rm kp O D
      refine Must.const e6.wf 0 0 rfl (ag.right e6.le) (σ := τ) ((at_none n6).2 ⟨by rw [c6], rm⟩) fun j y hj hy => ?_
      exact D j y hj (.inl ⟨W', _, hy, rfl, kp.same rfl rfl rfl rfl, O.set_accu (G.int 0)⟩)

theorem field_ok (f : String) {a : Expr} (ha : Correct F ap N a) : Correct F ap N (.field a f) := by
  intro Γ cap tl env s t h w ag it W x σ ρ μ k P K hx O E T D
  simp only [comp] at h
  cases hf : Γ.fields f with
  | none => rw [hf] at h; cases h
  | some i =>
    rw [hf] at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨s1, h1, h2⟩ := h; cases h2
    have x1 := comp_ext a h1 w
    obtain ⟨n, A, code⟩ := field_adds x1.wf (.inl ⟨rfl, rfl⟩) i
    simp only [evalE, hf] at D
    refine ha Γ cap false env s s1 h1 w (ag.left A.ext) (it.left A.ext) W x σ ρ μ k P K hx O E .no (D.bind fun v μ j y hj hy D => ?_)
    rcases hy with ⟨W1, τ, hy, rv, kp, O1⟩ | ⟨h, _⟩
    case inr => cases h
    refine Must.adds A x1.wf (by simp) (ag.right x1.le) hy fun j2 hj2 rm ax => ?_
    cases v with
    | int _ => exact D.elim
    | bool _ => exact D.elim
    | clo _ _ _ _ _ => exact D.elim
    | pap _ _ _ _ _ _ => exact D.elim
    | block _ _ => exact D.elim
    | exn _ => exact D.elim
    | str _ => exact D.elim
    | arr _ _ => exact D.elim
    | bytes _ _ => exact D.elim
    | ref l =>
      simp only at D
      cases hv : μ.cells l i with
      | none => rw [hv] at D; exact D.elim
      | some u =>
        rw [hv] at D
        obtain ⟨b, e, ob⟩ := rv
        obtain ⟨m1, m2, m3⟩ := O1.mem b _ ob
        obtain ⟨hi, z, hz, r⟩ := m3.2 i u hv
        have st := getfield_step (F := F) (c := s1.cp) (σ := τ) (a := b) (i := i) (n := n) (v := z) (by
          rcases code with ⟨u1, u2, rfl⟩ | ⟨u0, u1, rfl⟩
          · exact .inl ⟨by rw [ax _ (Nat.le_refl _) (by omega), u1], by rw [ax _ (by omega) (by omega), u2], rfl⟩
          · exact .inr ⟨u0, by rw [ax _ (Nat.le_refl _) (by omega), u1], rfl⟩) e hz
        refine .step st (D _ _ (by omega) (.inl ⟨W1, { τ with accu := z }, A.at.2 ⟨by rw [A.cp], rm⟩, r, kp.same rfl rfl rfl rfl, O1.set_accu (O1.fld ob hi hz)⟩))

theorem setfield_ok (f : String) {a v : Expr} (ha : Correct F ap N a) (hv : Correct F ap N v) : Correct F ap N (.setfield a f v) := by
  intro Γ cap tl env s t h w ag it W x σ ρ μ k P K hx O E T D
  simp only [comp] at h
  cases hf : Γ.fields f with
  | none => rw [hf] at h; cases h
  | some i =>
    rw [hf] at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨s1, h1, s2, h2, h3⟩ := h; cases h3
    have x1 := comp_ext v h1 w
    have xp := (push_ext x1.wf).1
    have x2 := comp_ext a h2 xp.wf
    obtain ⟨n, A, code⟩ := field_adds x2.wf (.inr ⟨rfl, rfl⟩) i
    have e2 := x2.trans A.ext
    have a1 := ag.right x1.le; have i1 := it.right x1.le
    have hlen := E.len
    simp only [evalE, hf] at D
    refine hv Γ cap false env s s1 h1 w (ag.left (xp.trans e2)) (it.left (xp.trans e2)) W x σ ρ μ k P K hx O (E.sub fun x h => .inr h) .no (D.bind fun u μ j y hj hy D => ?_)
    rcases hy with ⟨W1, τ, hy, ru, kp, O1⟩ | ⟨h, _⟩
    case inr => cases h
    refine Must.push x1.wf e2 a1 hy fun j2 y2 hj2 rm hy2 => ?_
    have p : 0 < τ.sp.toNat := by have rm : 256 ≤ τ.sp.toNat := rm; omega
    have kq := Kept.push (W := W1) p
    have hsp := kp.sp; have hsq := kq.sp
    refine ha Γ cap false _ _ s2 h2 xp.wf ((a1.right xp.le).left A.ext) ((i1.right xp.le).left A.ext) W1 y2 τ.push ρ μ j2 P K hy2 (O1.push p) (((E.sub fun x h => .inl h).kept kp).kept kq) .no
      ((D.later hj2).bind (fun r μ j3 y3 hj3 hy3 D => ?_) (Fin.up (kp.trans kq)))
    rcases hy3 with ⟨W2, υ, hy3, rr, kr, O2⟩ | ⟨h, _⟩
    case inr => cases h
    have hsr := kr.sp
    refine Must.adds A x2.wf (by simp) ((a1.right xp.le).right x2.le) hy3 fun j4 hj4 rm4 ax => ?_
    have top := ru.carry (top_after p kr (by omega))
    cases r with
    | int _ => exact D.elim
    | bool _ => exact D.elim
    | clo _ _ _ _ _ => exact D.elim
    | pap _ _ _ _ _ _ => exact D.elim
    | block _ _ => exact D.elim
    | exn _ => exact D.elim
    | str _ => exact D.elim
    | arr _ _ => exact D.elim
    | bytes _ _ => exact D.elim
    | ref l =>
      simp only at D
      cases ho : μ.cells l i with
      | none => rw [ho] at D; exact D.elim
      | some old =>
        rw [ho] at D; simp only [Option.isSome_some, if_true] at D
        obtain ⟨b, e, ob⟩ := rr
        obtain ⟨m1, m2, m3⟩ := O2.mem b _ ob
        obtain ⟨hi, z, hz, _⟩ := m3.2 i old ho
        have st := setfield_step (F := F) (c := s2.cp) (σ := υ) (a := b) (i := i) (n := n) (v := z) (by
          rcases code with ⟨u1, u2, rfl⟩ | ⟨u0, u1, rfl⟩
          · exact .inl ⟨by rw [ax _ (Nat.le_refl _) (by omega), u1], by rw [ax _ (by omega) (by omega), u2], rfl⟩
          · exact .inr ⟨u0, by rw [ax _ (Nat.le_refl _) (by omega), u1], rfl⟩) e hz
        have hadd : (υ.sp + 1).toNat = υ.sp.toNat + 1 := add_one (by omega)
        have gy : G F W2 υ (υ.stack υ.sp) := by rw [← slot_of υ.sp]; exact O2.stk (Nat.le_refl _) (by omega)
        refine .step st ?_
        generalize hω : ({ υ with accu := .int 0, sp := υ.sp + 1, heap := lay υ.heap (b + 1 + BitVec.ofNat 18 i) 1 fun _ => .val (υ.stack υ.sp) } : Spec) = ω
        have w1 : ω.heap = lay υ.heap (cellAt b i) 1 fun _ => .val (υ.stack υ.sp) := by rw [← hω]; rfl
        have w2 : ω.sp = υ.sp + 1 := by rw [← hω]
        have val : ∀ z, ω.heap z = if z = cellAt b i then .val (υ.stack υ.sp) else υ.heap z := by
          intro z; rw [w1]; unfold lay
          by_cases e : z = cellAt b i
          · subst e; simp
          · rw [if_neg, if_neg e]
            intro q
            have q0 : (z - cellAt b i).toNat = 0 := by omega
            have : z - cellAt b i = 0 := BitVec.eq_of_toNat_eq (by simpa using q0)
            exact e (by have := congrArg (· + cellAt b i) this; simpa [BitVec.sub_add_cancel] using this)
        have O3 : Ok F W2 (μ.set l i u) ω := by
          refine write_ok O2 m1 m2.1 hi hz gy w1 (by rw [← hω]) (by rw [← hω]) (by rw [← hω]) (by rw [← hω]; exact G.int 0) (by rw [← hω]; exact O2.env)
            (fun i' h h' => by rw [w2] at h; rw [← hω]; exact O2.stk (by omega) h') rfl rfl (O2.set_apart ob) fun c o hc _ hh => ?_
          by_cases ne : c = b
          · subst ne; rw [ob] at hc; cases hc
            refine ⟨m3.1, fun i' v' hv' => ?_⟩
            simp only [Store.set] at hv'
            by_cases q : i' = i
            · subst q; rw [if_pos (by simp)] at hv'; cases hv'
              exact ⟨hi, _, by rw [val, if_pos rfl], top⟩
            · rw [if_neg fun h => q h.2] at hv'
              obtain ⟨g1, z', g2, g3⟩ := m3.2 i' v' hv'
              exact ⟨g1, z', by rw [val, if_neg fun h => q (O2.cell_ne m1 m1 g1 hi h).2]; exact g2, g3⟩
          · have := hh ne
            cases o with
            | cell l' k' =>
              have nl : l' ≠ l := fun h => ne (O2.inj c b l _ _ (h ▸ hc) ob)
              refine ⟨this.1, fun i' v' hv' => ?_⟩
              simp only [Store.set] at hv'
              rw [if_neg fun h => nl h.1] at hv'
              exact this.2 i' v' hv'
            | clo _ _ _ _ => exact this
            | pap _ _ _ _ => exact this
            | data _ _ => exact this
            | exn _ => exact this
            | str _ => exact this
            | bytes _ _ => exact this
        have kf : Kept 0 W σ W2 ω := Kept.pop (m := 0) (n := 1) (kp.trans (kq.trans kr)) (by rw [w2]; exact hadd) (by rw [← hω]) (by rw [← hω]) (by rw [← hω]) (by rw [← hω])
        refine D _ _ (by omega) (.inl ⟨W2, ω, A.at.2 ⟨by rw [A.cp], ?_⟩, by rw [← hω]; rfl, kf, O3⟩)
        have rm4 : 256 ≤ υ.sp.toNat := rm4
        show 256 ≤ ω.sp.toNat; rw [w2, hadd]; omega

theorem fun_ok {ps : List String} {b : Expr} (ok : b.ok ∧ 0 < ps.length ∧ ps.length < 256 ∧ (freeIn b (hideDups ps) []).length < 65000) : Correct F ap N (.fn ps b) := by
  intro Γ cap tl env s t h w ag it W x σ ρ μ k P K hx O E T D
  simp only [comp, Option.map_eq_some_iff] at h
  obtain ⟨⟨t', caps⟩, h1, rfl⟩ := h
  simp only [evalE] at D
  refine compFn_ok (grp := []) (tie := none) h1 w ag it ok (fun x u n => .inl ⟨u, n⟩) (fun x _ h => by cases h) (fun x h => by cases h) (fun _ => rfl) hx O E fun j y W' a τ q hj hy e o O' kp => ?_
  exact D j y hj (.inl ⟨W', τ, hy, ⟨a, q, caps, e, o⟩, kp, O'⟩)

/-- A name for a word of the stack whose value is known. -/
theorem EnvOk.bind {W : World} {σ : Spec} {env cap : List String} {ρ : Locals} {S : String → Prop} {z : String} {i : Nat} {v : Val} (h : EnvOk W σ env cap ρ S) (hi : z ≠ "" → stackIdx env z = some i)
    (hv : VR W v (σ.stack (slot (σ.sp.toNat + i)))) : EnvOk W σ env cap ((z, v) :: ρ) (fun y => S y ∨ y = z) := by
  have look : ∀ y, y ≠ z → ((z, v) :: ρ).lookup y = ρ.lookup y := fun y hy => by
    have : (y == z) = false := by simp [hy]
    simp [List.lookup, this]
  have out : ∀ y, y ≠ "" → y ∉ env → y ≠ z := fun y hy he e => by
    subst e; exact absurd (hi hy) (by rw [idx_none.2 he]; simp)
  refine ⟨h.len, fun y j s hy e => ?_, fun y s hy e hc => ?_, fun y s hy e hc => ?_⟩
  · by_cases c : y = z
    · subst c; rw [hi hy] at e; cases e; exact ⟨v, by simp [List.lookup], hv⟩
    · rw [look y c]; exact h.loc y j (s.resolve_right c) hy e
  · rw [look y (out y hy e)]; exact h.capt y (s.resolve_right (out y hy e)) hy e hc
  · rw [look y (out y hy e)]; exact h.out y (s.resolve_right (out y hy e)) hy e hc

theorem for_ok (z : String) (up : Bool) {lo hi b : Expr} (hl : Correct F ap N lo) (hh : Correct F ap N hi) (hb : Correct F ap N b) : Correct F ap N (.for z lo hi up b) := by
  intro Γ cap tl env s t h w ag it W x σ ρ μ k P K hx O E T D
  simp only [comp, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨sa, h1, sb, h2, s4, h4, h5⟩ := h; cases h5
  have xa := comp_ext lo h1 w
  have xp := (push_ext xa.wf).1
  have xb := comp_ext hi h2 xp.wf
  have xq := (push_ext xb.wf).1
  have e2 := test_ext xq.wf (plain_test up).1 (plain_test up).2
  have e3 := here_ext (br_adds e2.wf plain_br.1 rfl).1.ext.wf
  have x4 := comp_ext b h4 e3.1.wf
  have FP := for_parts xq.wf _ (plain_test up) (if up then 1 else -1) x4
  obtain ⟨w3, n3, c3, f3, e9, n9, c9, f9, l2, l34, l45, l5, c6, f6, l67, l7, k2, o1, p1, k5, o2, p2, k7, o3, p3, l, pt, pb, pos⟩ := FP.facts (by simp) (by simp)
  have A6 := FP.br2.1
  have w5 := FP.t2.wf
  have w7 := FP.st.wf
  generalize hs9 : ((((((s4.test 122).br 86).bump (if up then 1 else -1)).br 84).patch ((((s4.test 122).br 86).bump (if up then 1 else -1)).cp + 1) (((sb.emit 9).test (if up then 124 else 126)).br 86).here.cp).here.patch (((sb.emit 9).test (if up then 124 else 126)).cp + 1)
    ((((s4.test 122).br 86).bump (if up then 1 else -1)).br 84).cp).here.patch ((s4.test 122).cp + 1) ((((s4.test 122).br 86).bump (if up then 1 else -1)).br 84).cp = s9 at *
  have xP := pop_ext e9.wf 2
  have xK := const_ext xP.wf 0
  have ePK := xP.trans xK
  have eb' := xq.trans (e9.trans ePK)
  have ea' := xb.trans eb'
  have hlen := E.len
  simp only [evalE] at D
  -- the limits
  refine hl Γ cap false env s sa h1 w (ag.left (xp.trans ea')) (it.left (xp.trans ea')) W x σ ρ μ k P K hx O (E.sub fun x h => .inl h) .no (D.bind fun v μ j y hj hy D => ?_)
  rcases hy with ⟨W1, τ, hy, rv, kp, O1⟩ | ⟨h, _⟩
  case inr => cases h
  have a1 := ag.right xa.le; have i1 := it.right xa.le
  refine Must.push xa.wf ea' a1 hy fun j1 y1 hj1 rm hy1 => ?_
  have rm : 256 ≤ τ.sp.toNat := rm
  have p : 0 < τ.sp.toNat := by omega
  have kq := Kept.push (W := W1) p
  have hsp := kp.sp; have hsq := kq.sp
  have a1 := a1.right xp.le; have i1 := i1.right xp.le
  refine hh Γ cap false _ _ sb h2 xp.wf (a1.left eb') (i1.left eb') W1 y1 τ.push ρ μ j1 P K hy1 (O1.push p) (((E.sub fun x h => .inr (.inl h)).kept kp).kept kq) .no ((D.later hj1).bind (fun u μ j2 y2 hj2 hy2 D => ?_) (Fin.up (kp.trans kq)))
  rcases hy2 with ⟨W2, υ, hy2, ru, kr, O2⟩ | ⟨h, _⟩
  case inr => cases h
  have a2 := a1.right xb.le; have i2 := i1.right xb.le
  refine Must.push xb.wf (e9.trans ePK) a2 hy2 fun j3 y3 hj3 rm3 hy3 => ?_
  have rm3 : 256 ≤ υ.sp.toNat := rm3
  have p' : 0 < υ.sp.toNat := by omega
  have ks := Kept.push (W := W2) p'
  have hsr := kr.sp; have hss := ks.sp
  have a3 := a2.right xq.le; have i3 := i2.right xq.le
  cases v with
  | bool _ => exact D.elim
  | ref _ => exact D.elim
  | clo _ _ _ _ _ => exact D.elim
  | pap _ _ _ _ _ _ => exact D.elim
  | block _ _ => exact D.elim
  | exn _ => exact D.elim
  | str _ => exact D.elim
  | arr _ _ => exact D.elim
  | bytes _ _ => exact D.elim
  | int l0 =>
  cases u with
  | bool _ => exact D.elim
  | ref _ => exact D.elim
  | clo _ _ _ _ _ => exact D.elim
  | pap _ _ _ _ _ _ => exact D.elim
  | block _ _ => exact D.elim
  | exn _ => exact D.elim
  | str _ => exact D.elim
  | arr _ _ => exact D.elim
  | bytes _ _ => exact D.elim
  | int hh0 =>
  simp only at D
  have lτ : τ.sp.toNat ≤ 2 ^ 15 - 1 := by omega
  have I0 : Inv W1 τ W2 υ.push l0 hh0 := by
    refine ⟨kq.trans (kr.trans ks), ?_, ?_⟩
    · rw [push_top]; exact ru
    · rw [show υ.push.sp.toNat + 1 = υ.sp.toNat by omega, push_old p' (Nat.le_refl _) (by omega)]
      have := rv.carry (top_after p kr lτ); rw [slot_of]; exact this
  have a9 := a3.left ePK; have i9 := i3.left ePK
  have aPK := a3.right e9.le
  have r1 := e2.le
  have hsb := xq.wf.holes
  have hol : ∀ it, it ∈ s9.pending → it.pos ≠ ((sb.emit 9).test (if up then 124 else 126)).cp ∧ it.pos ≠ ((sb.emit 9).test (if up then 124 else 126)).cp + 1 ∧ it.pos ≠ (s4.test 122).cp ∧ it.pos ≠ (s4.test 122).cp + 1 ∧
      it.pos ≠ (((s4.test 122).br 86).bump (if up then 1 else -1)).cp ∧ it.pos ≠ (((s4.test 122).br 86).bump (if up then 1 else -1)).cp + 1 := fun it hi => by
    rw [pt] at hi
    rcases List.mem_append.1 hi with hi | hi
    · have := pos it hi; omega
    · have := hsb it hi; omega
  have gt : ∀ {x : Nat} {z : Int}, (sb.emit 9).fz ≤ x → x < s9.fz → (∀ it, it ∈ s9.pending → it.pos ≠ x) → s9.code x = z → F.get x = some (word z) := fun u1 u2 u3 u4 => by rw [a9 _ u1 u2 u3, u4]
  have q2 : AgreeH F ((sb.emit 9).test (if up then 124 else 126)) (sb.emit 9).fz ((sb.emit 9).test (if up then 124 else 126)).fz := a9.part (Nat.le_refl _) (by omega) (fun w _ u2 => k2 w (by omega)) fun it hi => by
    rw [pt] at hi
    rcases List.mem_append.1 hi with hi | hi
    · have := pos it hi; right; right; omega
    · left; rw [test_pending]; exact hi
  have q4 : AgreeH F s4 (((sb.emit 9).test (if up then 124 else 126)).br 86).here.fz s4.fz := a9.part (by omega) (by omega) (fun w u1 u2 => by rw [k5 w (by omega) (by omega), FP.t2.same w u2]) fun it hi => by
    left; rw [pb]; rw [pt] at hi; exact hi
  have q5 : AgreeH F (s4.test 122) s4.fz (s4.test 122).fz := a9.part (by omega) (by omega) (fun w u1 u2 => k5 w (by omega) (by omega)) fun it hi => by
    left; rw [test_pending, pb]; rw [pt] at hi; exact hi
  have q7 : AgreeH F (((s4.test 122).br 86).bump (if up then 1 else -1)) ((s4.test 122).br 86).fz (((s4.test 122).br 86).bump (if up then 1 else -1)).fz := a9.part (by omega) (by omega)
    (fun w u1 u2 => k7 w (by omega) (by omega)) fun it hi => by
    left; rw [bump_pending, br_pending, test_pending, pb]; rw [pt] at hi; exact hi
  have i4 : Items F Γ s4 (((sb.emit 9).test (if up then 124 else 126)).br 86).here.fz := i9.sub (by omega) fun i h => by rw [pt]; rw [pb] at h; exact h
  -- the end
  have fin : ∀ i W' σ' μ k P, Room σ' → Inv W1 τ W' σ' i hh0 → Ok F W' μ σ' → Ends F P N (Fin F tl K ((((s9.emit 19).emit 2).emit 103).emit 0) W σ) k (.val (.int 0) μ) →
      Must F P k (σ'.at ((((s4.test 122).br 86).bump (if up then 1 else -1)).cp + 2)) := by
    intro i W' σ' μ k P rm v O D
    have hsv := v.kept.sp
    have hadd : (σ'.sp + BitVec.ofNat 15 2).toNat = σ'.sp.toNat + 2 := add_nat (by omega)
    refine Must.pop e9.wf 2 2 rfl (aPK.left xK) (σ := σ') ((at_none n9).2 ⟨by rw [c9], rm⟩) fun j y hj hy => ?_
    refine Must.const xP.wf 0 0 rfl (aPK.right xP.le) hy fun j2 y2 hj2 hy2 => D j2 y2 (by omega) (.inl ⟨W', _, hy2, rfl, ?_, (O.up O.accu (by omega)).set_accu (G.int 0)⟩)
    have kf := Kept.pop (m := 0) (n := 2) (by rw [Nat.zero_add]; exact v.kept) (υ := { σ' with sp := σ'.sp + BitVec.ofNat 15 2, accu := .int 0 }) hadd rfl rfl rfl
    exact kp.trans kf
  -- the first test
  refine test_ok xq.wf (if up then .le else .ge) (by cases up <;> rfl) (Ext.refl e2.wf) (by
      have := adds0 (s := ((((sb.emit 9).emit 8).emit 0).emit 9).emit 8 |>.emit 2) (acc_ext (push_ext (acc_ext xq.wf 0).wf).1.wf 2).wf (plain_test up).1 (plain_test up).2; exact this.1.tent) q2 hy3 I0 (O2.push p') lτ fun j4 τ1 hj4 ev1 kt O3 => ?_
  rcases room_or τ1 with rm4 | f
  case inr => exact .full f
  have I1 := I0.on kt lτ
  refine .step (ifnot_step (t := (((s4.test 122).br 86).bump (if up then 1 else -1)).cp + 2) (gt (by omega) (by omega) (fun it h => (hol it h).1) o1) (gt (by omega) (by omega) (fun it h => (hol it h).2.1) p1) _ ev1) ?_
  have loopR := for_loop (F := F) (P := P) (N := N) (h := hh0) (W := W1) (base := τ) (up := up) (s4 := s4) (t := s4) (top := ((sb.emit 9).test (if up then 124 else 126)).cp + 2) (exit_ := (((s4.test 122).br 86).bump (if up then 1 else -1)).cp + 2)
    (fb := fun i => evalE ap N Γ b ((z, .int i) :: ρ)) (Q := Fin F tl K ((((s9.emit 19).emit 2).emit 103).emit 0) W σ) lτ x4.wf ?_ ?_ ?_ (Fin.passes.kept kp) fin
  · -- how the loop starts
    have D := D.later (k' := j4 + 1 + 1) (by omega)
    unfold forLoop at D
    cases up with
    | true =>
      simp only [if_true] at D loopR fin ⊢
      by_cases c : l0.toInt ≤ hh0.toInt
      · have : (Cmp.le).eval l0 hh0 = true := by simp [Cmp.eval, c]
        rw [this]; rw [if_pos c] at D; exact loopR _ l0 W2 τ1 μ _ (by omega) rm4 I1 O3 D
      · have : (Cmp.le).eval l0 hh0 = false := by simp [Cmp.eval]; omega
        rw [this]; rw [if_neg c] at D; exact fin l0 W2 τ1 μ _ P rm4 I1 O3 D
    | false =>
      simp only [Bool.false_eq_true, if_false] at D loopR fin ⊢
      by_cases c : l0.toInt ≥ hh0.toInt
      · have : (Cmp.ge).eval l0 hh0 = true := by simp [Cmp.eval]; omega
        rw [this]; rw [if_pos c] at D; exact loopR _ l0 W2 τ1 μ _ (by omega) rm4 I1 O3 D
      · have : (Cmp.ge).eval l0 hh0 = false := by simp [Cmp.eval]; omega
        rw [this]; rw [if_neg c] at D; exact fin l0 W2 τ1 μ _ P rm4 I1 O3 D
  · -- the body
    intro i W' σ' μ k P rm v O D
    rw [← c3]
    have E1 := (E.sub (S' := fun x => Uses b x ∧ x ≠ z) fun x h => .inr (.inr h)).kept (kp.trans v.kept)
    have E2 : EnvOk W' σ' (["", z] ++ env) cap ρ (fun x => (Uses b x ∧ x ≠ z) ∧ x ∉ ["", z]) := EnvOk.rename E1 fun x h => h
    have E3 := (E2.bind (z := z) (i := 1) (v := .int i) (fun hz => by simp [stackIdx, hz.symm]) v.var)
    have E3 : EnvOk W' σ' ("" :: z :: env) cap ((z, .int i) :: ρ) (Uses b) := by
      refine ⟨E3.len, fun x j u hx => E3.loc x j ?_ hx, fun x u hx => E3.capt x ?_ hx, fun x u hx => E3.out x ?_ hx⟩ <;>
      · by_cases c : x = z
        · exact .inr c
        · exact .inl ⟨⟨u, c⟩, by simp [hx, c]⟩
    exact hb Γ cap false ("" :: z :: env) _ s4 h4 w3 q4 i4 W' _ σ' _ μ k P K ((at_none n3).2 ⟨rfl, rm⟩) O E3 .no (D.imp fun v μ y h => h.resolve_right fun h => by cases h.1)
  · -- the test at the end
    intro i W' σ' μ k P x hx v O g
    refine test_ok x4.wf .neq rfl (Ext.refl w5) (by
      have := adds0 (s := (((s4.emit 8).emit 0).emit 9).emit 8 |>.emit 2) (acc_ext (push_ext (acc_ext x4.wf 0).wf).1.wf 2).wf plain_br.2.2.1 rfl; exact this.1.tent) q5 hx v O lτ fun j τ' hj ev k' O' => ?_
    rcases room_or τ' with rm' | f
    · refine .step (ifnot_step (t := (((s4.test 122).br 86).bump (if up then 1 else -1)).cp + 2) (gt (by omega) (by omega) (fun it h => (hol it h).2.2.1) o2) (gt (by omega) (by omega) (fun it h => (hol it h).2.2.2.1) p2) _ ev) ?_
      exact g _ τ' (by omega) (v.on k' lτ) O' rm'
    · exact .full f
  · -- the step
    intro i W' σ' μ k P rm v O g
    refine bump_ok A6.ext.wf (if up then 1 else -1) (Ext.refl w7) q7 (σ := σ') (A6.at.2 ⟨by rw [c6], rm⟩) v O lτ fun j τ' hj rm' v' O' => ?_
    refine .step (branch_step (t := ((sb.emit 9).test (if up then 124 else 126)).cp + 2) (gt (by omega) (by omega) (fun it h => (hol it h).2.2.2.2.1) o3) (gt (by omega) (by omega) (fun it h => (hol it h).2.2.2.2.2) (by rw [p3, c3]))) ?_
    exact g _ τ' (by omega) v' O' rm'

end Ml
