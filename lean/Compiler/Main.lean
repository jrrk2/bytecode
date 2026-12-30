import Compiler.Exn
import Compiler.Prims
/- Calls, and the main theorem for expressions. -/
namespace Ml
open Vm St
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option autoImplicit false
attribute [local irreducible] St.emit

variable {F : Mem} {ap : Val → List Val → Store → Res} {N : Nat} {P : Nat → Spec → Prop}

/-- PUSH_RETADDR: the return frame, to be used by the APPLY that comes after the arguments. -/
theorem retaddr_step {σ : Spec} {c c' : Nat} (h1 : F.get c = some (word (31 : Nat))) (h2 : F.get (c + 1) = some (word ((c' : Int) - (c + 1 : Nat)))) :
    Step F (σ.at c) (.next (({ σ with sp := σ.sp - 3, stack := lay σ.stack (σ.sp - 3) 3 (ofList [.code (loc c'), σ.env, .int (σ.extra.setWidth 31)]) } : Spec).at (c + 2))) := by
  refine (step_loc h1 (op := .push_retaddr) rfl).eq ?_
  simp only [exec, at_pc, loc_one, loc_two, (F.of_get h2).1, target_loc, Spec.frame]; rfl

theorem app_ok (A : ApOk F ap N) (S : Strict ap) {f : Expr} {args : List Expr} (hf : Correct F ap (N + 1) f) (ha : ArgsOk F ap (N + 1) args) (l0 : 0 < args.length) (l1 : args.length < 256) : Correct F ap (N + 1) (.app f args) := by
  intro Γ cap tl env s t h w ag it W x σ ρ μ k P K hx O E T D
  simp only [evalE] at D
  simp only [comp] at h
  have hlen := E.len
  have ne : ∀ {vs : List Val}, vs.length = args.length → vs ≠ [] := fun h e => by subst e; simp at h; omega
  by_cases big : args.length > 3 ∧ tl = false
  · -- the frame first
    rw [if_pos big] at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨s2, h2, s3, h3, h4⟩ := h; cases h4
    have a1 := br_adds w plain_calls.2.1 rfl
    have x2 := compArgs_ext args h2 a1.1.ext.wf
    have x3 := comp_ext f h3 x2.wf
    have cc : compCall false args.length 0 s3 = (s3.emit 32).emit args.length := by
      unfold compCall; rw [if_neg (by simp), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    rw [cc] at ag it D
    have A3 : Adds s3 ((s3.emit 32).emit args.length) 2 ∧ ((s3.emit 32).emit args.length).code s3.cp = (32 : Nat) ∧ ((s3.emit 32).emit args.length).code (s3.cp + 1) = args.length := adds1 x3.wf plain_calls.2.2.1 rfl args.length
    have hh := here_ext A3.1.ext.wf
    have be := big_ext w x2 (x3.trans A3.1.ext)
    have e24 := x2.trans (x3.trans A3.1.ext)
    generalize hu : ((s3.emit 32).emit args.length) = s4 at *
    have pw := patch_wf hh.1.wf hh.2.1 (s.cp + 1) s4.cp
    have c4 : s4.here.cp = s4.cp := rfl
    rw [c4] at ag it D
    have hf4 : (s4.here.patch (s.cp + 1) s4.cp).fz = s4.cp := by rw [pw.2.2.1, hh.2.2]
    have hcp : s4.cp = s3.cp + 2 := A3.1.cp
    have hfz4 : s4.fz = s3.cp + 2 := A3.1.fz
    have l2 := x2.le; have l3 := x3.le; have ls := w.le; have lb := a1.1.fz; have l33 := x3.wf.le
    have pe4 : (s4.here.patch (s.cp + 1) s4.cp).pending = s4.pending := rfl
    have code1 : ∀ w, w ≠ s.cp + 1 → (s4.here.patch (s.cp + 1) s4.cp).code w = s4.code w := fun w h => upd_other h
    have code2 : (s4.here.patch (s.cp + 1) s4.cp).code (s.cp + 1) = (s4.cp : Int) - (s.cp + 1 : Nat) := upd_same
    obtain ⟨nl, n1, n2⟩ := e24.new
    have hol : ∀ it, it ∈ s4.pending → it.pos ≠ s.cp ∧ it.pos ≠ s.cp + 1 := fun it hi => by
      rw [n1, br_pending] at hi
      rcases List.mem_append.1 hi with hi | hi
      · have := n2 it hi; omega
      · have := w.holes it hi; omega
    have g1 : F.get s.cp = some (word (31 : Nat)) := by
      rw [ag _ (by omega) (by omega) (fun it h => (hol it h).1), code1 _ (by omega), e24.same _ (by omega), a1.2]
    have g2 : F.get (s.cp + 1) = some (word ((s4.cp : Int) - (s.cp + 1 : Nat))) := by
      rw [ag _ (by omega) (by omega) (fun it h => (hol it h).2), code2]
    have ag4 : AgreeH F s4 (s.br 31).fz s4.fz := fun w u1 u2 u3 => by rw [ag w (by omega) (by omega) u3, code1 w (by omega)]
    have it4 : Items F Γ s4 (s.br 31).fz := it.sub (by omega) fun i h => h
    refine Must.settle w hx (fun w' u1 u2 => by
      rw [ag w' u1 (by omega) (fun it hi => ?_), code1 _ (by omega), e24.same _ (by omega), a1.1.same w' u2]
      have hi : it ∈ s4.pending := hi
      rw [n1, br_pending] at hi
      rcases List.mem_append.1 hi with hi | hi
      · have := n2 it hi; omega
      · have := w.holes it hi; omega) fun j hj rm => ?_
    have rm : 256 ≤ σ.sp.toNat := rm
    refine .step (retaddr_step g1 g2) ?_
    have hsp : (σ.sp - 3).toNat = σ.sp.toNat - 3 := by rw [BitVec.toNat_sub]; have := σ.sp.isLt; show (2 ^ 15 - 3 + _) % _ = _; omega
    have ly : ∀ j, j < 3 → lay σ.stack (σ.sp - 3) 3 (ofList [.code (loc s4.cp), σ.env, .int (σ.extra.setWidth 31)]) (slot (σ.sp.toNat - 3 + j)) = ofList [.code (loc s4.cp), σ.env, .int (σ.extra.setWidth 31)] j := fun j hj => by
      have : (slot (σ.sp.toNat - 3 + j) - (σ.sp - 3)).toNat = j := by rw [BitVec.toNat_sub, hsp, slot_nat (by omega)]; omega
      unfold lay; rw [this, if_pos hj]
    have lo : ∀ i, σ.sp.toNat ≤ i → i < 2 ^ 15 → lay σ.stack (σ.sp - 3) 3 (ofList [.code (loc s4.cp), σ.env, .int (σ.extra.setWidth 31)]) (slot i) = σ.stack (slot i) := fun i h h' => by
      unfold lay; rw [if_neg]; rw [BitVec.toNat_sub, hsp, slot_nat h']; omega
    generalize hL : lay σ.stack (σ.sp - 3) 3 (ofList [.code (loc s4.cp), σ.env, .int (σ.extra.setWidth 31)]) = L at ly lo
    have O1 : Ok F W μ { σ with sp := σ.sp - 3, stack := L } := O.regs rfl rfl rfl rfl O.accu O.env fun i h h' => by
      have h : (σ.sp - 3).toNat ≤ i := h
      show G F W σ (L (slot i))
      by_cases c : i < σ.sp.toNat
      · have e := ly (i - (σ.sp.toNat - 3)) (by omega)
        rw [show σ.sp.toNat - 3 + (i - (σ.sp.toNat - 3)) = i by omega] at e
        rw [e]
        have : i - (σ.sp.toNat - 3) = 0 ∨ i - (σ.sp.toNat - 3) = 1 ∨ i - (σ.sp.toNat - 3) = 2 := by omega
        rcases this with e | e | e <;> rw [e]
        · exact G.code _
        · exact O.env
        · exact G.int _
      · rw [lo i (by omega) (by omega)]; exact O.stk (by omega) h'
    have kp : Kept 3 W σ W { σ with sp := σ.sp - 3, stack := L } := ⟨by show (σ.sp - 3).toNat + 3 = _; omega, rfl, .refl _ _, fun i h h' => by
      show Carry _ _ _ (L (slot i)); rw [lo i h (by omega)]; exact .refl _ _, rfl⟩
    rcases room_or { σ with sp := σ.sp - 3, stack := L } with rm1 | fu
    case inr => exact .full fu
    refine ha Γ cap ("" :: "" :: "" :: env) (s.br 31) s2 h2 a1.1.ext.wf (ag4.left (x3.trans A3.1.ext)) (it4.left (x3.trans A3.1.ext)) W _ { σ with sp := σ.sp - 3, stack := L } ρ μ (j + 1) P _ _
      (a1.1.at.2 ⟨by rw [a1.1.cp], rm1⟩) O1 ((E.sub fun x h => .inr h).kept kp) (Fin.passes.kept kp) (D.later (by omega)) fun vs μ1 W1 τ y j1 hj1 lv hy O2 kq sl D => ?_
    refine hf Γ cap false _ s2 s3 h3 x2.wf ((ag4.right x2.le).left A3.1.ext) ((it4.right x2.le).left A3.1.ext) W1 y τ ρ μ1 j1 P K hy O2 (((E.sub fun x h => .inl h).kept kp).kept kq) .no (D.bind (fun v μ2 j2 y2 hj2 hy2 D => ?_) (Fin.up (kp.trans kq)))
    rcases hy2 with ⟨W2, υ, hy2, rv, kr, O3⟩ | ⟨h, _⟩
    case inr => cases h
    have hs1 := kp.sp; have hs2 := kq.sp; have hs3 := kr.sp
    have hs0 : ({ σ with sp := σ.sp - 3, stack := L } : Spec).sp.toNat = σ.sp.toNat - 3 := hsp
    refine Must.adds A3.1 x3.wf (by rw [← hu]; simp) ((ag4.right x2.le).right x3.le) hy2 fun j3 hj3 rm3 ax => ?_
    have kt := kq.trans kr
    have f0 : ∀ j, j < 3 → Carry W (ofList [.code (loc s4.cp), σ.env, .int (σ.extra.setWidth 31)] j) W2 (υ.stack (slot (υ.sp.toNat + args.length + j))) := fun j hj => by
      have := kt.stack (σ.sp.toNat - 3 + j) (by omega) (by omega)
      rw [show ({ σ with sp := σ.sp - 3, stack := L } : Spec).stack (slot (σ.sp.toNat - 3 + j)) = L (slot (σ.sp.toNat - 3 + j)) from rfl, ly j hj] at this
      rw [show υ.sp.toNat + args.length + j = σ.sp.toNat - 3 + j by omega]; exact this
    have kall := (kp.trans kt)
    refine call_big (P := P) (N := N) (W := W2) (W1 := W) (σ := σ) (c' := s4.cp) (en := υ.stack (slot (υ.sp.toNat + args.length + 1))) (x := σ.extra.setWidth 31) (t := s4.here.patch (s.cp + 1) s4.cp)
      A S (v := v) (vs := vs) (by omega) l1 (by rw [ax _ (Nat.le_refl _) (by omega), A3.2.1]) (by rw [ax _ (by omega) (by omega), A3.2.2]) lv.symm pw.2.1 pw.2.2.2 O3 rv ?_ ⟨f0 0 (by omega), rfl, ⟨f0 2 (by omega), ?_⟩, by omega⟩ (by omega) ?_ (f0 1 (by omega))
      (fun i h1 h2 => kall.stack i h1 h2) kall.trap ((D.later (by omega)).imp fun v μ y h => .inl h)
    · rw [show υ.sp.toNat = τ.sp.toNat by omega]; exact sl.kept kr (Nat.le_refl _) (by omega)
    · have := σ.extra.isLt; rw [BitVec.toNat_setWidth]; omega
    · apply BitVec.eq_of_toNat_eq; have := σ.extra.isLt; simp only [BitVec.toNat_setWidth]; omega
  · rw [if_neg big] at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨s2, h2, s3, h3, h4⟩ := h; cases h4
    have x2 := compArgs_ext args h2 w
    have x3 := comp_ext f h3 x2.wf
    have xc := (compCall_ext x3.wf tl args.length (args.length + env.length)).1
    refine ha Γ cap env s s2 h2 w (ag.left (x3.trans xc)) (it.left (x3.trans xc)) W x σ ρ μ k P _ _ hx O (E.sub fun x h => .inr h) Fin.passes D fun vs μ1 W1 τ y j1 hj1 lv hy O2 kq sl D => ?_
    refine hf Γ cap false _ s2 s3 h3 x2.wf ((ag.right x2.le).left xc) ((it.right x2.le).left xc) W1 y τ ρ μ1 j1 P K hy O2 ((E.sub fun x h => .inl h).kept kq) .no (D.bind fun v μ2 j2 y2 hj2 hy2 D => ?_)
    rcases hy2 with ⟨W2, υ, hy2, rv, kr, O3⟩ | ⟨h, _⟩
    case inr => cases h
    have hs2 := kq.sp; have hs3 := kr.sp
    have sl' : Slots W2 υ υ.sp.toNat vs := by rw [show υ.sp.toNat = τ.sp.toNat by omega]; exact sl.kept kr (Nat.le_refl _) (by omega)
    have kt : Kept args.length W σ W2 υ := kq.trans kr
    have ag3 := (ag.right x2.le).right x3.le
    cases tl with
    | false =>
      -- APPLY1 to APPLY3
      have n3 : args.length ≤ 3 := by simp at big; omega
      have go : ∀ (m : Nat), m = 32 + args.length → Plain m → nops m = 0 → compCall false args.length (args.length + env.length) s3 = s3.emit m → Must F P j2 y2 := by
        intro m hm pm nm e
        rw [e] at ag3 D
        have A3 := adds0 x3.wf pm nm
        refine Must.adds A3.1 x3.wf (by simp) ag3 hy2 fun j3 hj3 rm3 ax => ?_
        exact call_small (P := P) (N := N) A S (t := s3.emit m) (W1 := W) (σ := σ) (v := v) (vs := vs) (by omega) n3 (by rw [ax _ (Nat.le_refl _) (by omega), A3.2, hm]) lv.symm A3.1.tent A3.1.cp rm3 O3 rv sl' kt (by omega)
          ((D.later (by omega)).imp fun v μ y h => .inl h)
      have : args.length = 1 ∨ args.length = 2 ∨ args.length = 3 := by omega
      obtain ⟨_, _, _, p33, p34, p35, _⟩ := plain_calls
      rcases this with e | e | e
      · exact go 33 (by omega) p33 rfl (by unfold compCall; simp [e])
      · exact go 34 (by omega) p34 rfl (by unfold compCall; simp [e])
      · exact go 35 (by omega) p35 rfl (by unfold compCall; simp [e])
    | true =>
      obtain ⟨W0, σ0, q, bs, rfl, T0⟩ := T rfl
      have T' := T0.kept kt
      have D' : Ends F P (N + 1) (Post F W0 σ0 q bs) j2 (ap v vs μ2) := D.imp fun v μ y h => .inr ⟨rfl, h⟩
      obtain ⟨_, _, _, _, _, _, p36, p37, p38, p39, _⟩ := plain_calls
      have go1 : ∀ (m : Nat) (op : Op), Plain m → nops m = 1 → compCall true args.length (args.length + env.length) s3 = (s3.emit m).emit (args.length + env.length : Nat) → decode ((word m).setWidth 8) = some op →
          (op = .appterm ∨ op = .appterm1 ∨ op = .appterm2 ∨ op = .appterm3) → (∀ σ' : Spec, exec F.code σ' op = σ'.tailcall (word args.length) (F.code (σ'.pc + 1))) → Must F P j2 y2 := by
        intro m op pm nm e hd ho hex
        rw [e] at ag3
        have A3 := adds1 x3.wf pm nm (args.length + env.length : Nat)
        refine Must.adds A3.1 x3.wf (by simp) ag3 hy2 fun j3 hj3 rm3 ax => ?_
        exact tailcall_ok A S (P := P) (N := N) (op := op) ⟨m, by rw [ax _ (Nat.le_refl _) (by omega), A3.2.1], hd⟩ ho
          (by rw [hex, at_pc, loc_one, (F.of_get (ax _ (by omega) (by omega))).1, A3.2.2]) lv.symm rfl l1 O3 rv (ne lv) sl' T' (D'.later (by omega))
      by_cases e1 : args.length = 1
      · exact go1 37 .appterm1 p37 rfl (by unfold compCall; rw [if_pos rfl, if_pos e1]; rfl) rfl (by simp) fun σ' => by simp only [exec, e1]; rfl
      by_cases e2 : args.length = 2
      · exact go1 38 .appterm2 p38 rfl (by unfold compCall; rw [if_pos rfl, if_neg e1, if_pos e2]; rfl) rfl (by simp) fun σ' => by simp only [exec, e2]; rfl
      by_cases e3 : args.length = 3
      · exact go1 39 .appterm3 p39 rfl (by unfold compCall; rw [if_pos rfl, if_neg e1, if_neg e2, if_pos e3]; rfl) rfl (by simp) fun σ' => by simp only [exec, e3]; rfl
      have e : compCall true args.length (args.length + env.length) s3 = ((s3.emit (36 : Nat)).emit args.length).emit (args.length + env.length : Nat) := by
        unfold compCall; rw [if_pos rfl, if_neg e1, if_neg e2, if_neg e3]; rfl
      rw [e] at ag3
      have A3 := adds2 x3.wf p36 (by omega) rfl args.length (args.length + env.length : Nat)
      refine Must.adds A3.1 x3.wf (by simp) ag3 hy2 fun j3 hj3 rm3 ax => ?_
      exact tailcall_ok A S (P := P) (N := N) (op := .appterm) ⟨36, by rw [ax _ (Nat.le_refl _) (by omega), A3.2.1], rfl⟩ (.inl rfl)
        (by simp only [exec, at_pc, loc_one, loc_two]
            rw [(F.of_get (ax _ (by omega) (by omega))).1, (F.of_get (ax _ (by omega) (by omega))).1, A3.2.2.1, A3.2.2.2]) lv.symm rfl l1 O3 rv (ne lv) sl' T' (D'.later (by omega))

mutual
theorem comp_ok (A : ApOk F ap N) (S : Strict ap) : ∀ e : Expr, e.ok → Correct F ap (N + 1) e
  | .int n, _ => int_ok n
  | .bool b, _ => bool_ok b
  | .var x, h => variable_ok x h
  | .binop o a b, h => binop_ok o (comp_ok A S a h.1) (comp_ok A S b h.2)
  | .ite c a b, h => ite_ok (comp_ok A S c h.1) (comp_ok A S a h.2.1) (comp_ok A S b h.2.2)
  | .letin x a b, h => letin_ok x (comp_ok A S a h.1) (comp_ok A S b h.2)
  | .while c b, h => while_ok (comp_ok A S c h.1) (comp_ok A S b h.2)
  | .for x lo hi up b, h => for_ok x up (comp_ok A S lo h.1) (comp_ok A S hi h.2.1) (comp_ok A S b h.2.2)
  | .field a f, h => field_ok f (comp_ok A S a h)
  | .setfield a f v, h => setfield_ok f (comp_ok A S a h.1) (comp_ok A S v h.2)
  | .fn ps b, h => fun_ok h
  | .app f args, h => app_ok A S (comp_ok A S f h.1) (args_ok A S args h.2.1) h.2.2.1 h.2.2.2
  | .letrec bs b, h => letrec_ok (comp_ok A S b h.1) h.2.1 h.2.2.1 h.2.2.2 (uses_ne b h.1)
  | .tuple es, h => tuple_ok (exprs_ok' A S es h.1) h.2
  | .con c es, h => con_ok c (exprs_ok' A S es h.1) h.2
  | .record fs, h => record_ok (fields_ok A S fs h)
  | .update a fs, h => update_ok (comp_ok A S a h.1) (fields_ok A S fs h.2)
  | .match a arms, h => match_ok (comp_ok A S a h.1) (arms_ok A S arms h.2)
  | .exn k, _ => exn_ok k
  | .raise a, h => raise_ok (comp_ok A S a h)
  | .tryw a x b, h => tryw_ok x (comp_ok A S a h.1) (comp_ok A S b h.2.1) h.2.2
  | .exnIs k a, h => exnIs_ok k (comp_ok A S a h)
  | .exnArg a, h => exnArg_ok (comp_ok A S a h)
  | .str v, _ => str_ok v
  | .arr es, h => arr_ok (exprs_ok' A S es h.1) h.2
  | .prim p es, h => prim_ok p (exprs_ok' A S es h)
theorem args_ok (A : ApOk F ap N) (S : Strict ap) : ∀ l : List Expr, okArgs l → ArgsOk F ap (N + 1) l
  | [], _ => args_nil
  | a :: r, h => args_cons (comp_ok A S a h.1) (args_ok A S r h.2)
theorem exprs_ok' (A : ApOk F ap N) (S : Strict ap) : ∀ l : List Expr, okArgs l → ∀ e, e ∈ l → Correct F ap (N + 1) e
  | [], _, e, h => by cases h
  | a :: r, h, e, he => (List.mem_cons.1 he).elim (fun q => by rw [q]; exact comp_ok A S a h.1) (exprs_ok' A S r h.2 e)
theorem fields_ok (A : ApOk F ap N) (S : Strict ap) : ∀ l : List (String × Expr), okFields l → ∀ f e, (f, e) ∈ l → Correct F ap (N + 1) e
  | [], _, f, e, h => by cases h
  | (g, a) :: r, h, f, e, he => (List.mem_cons.1 he).elim (fun q => by cases q; exact comp_ok A S a h.1) (fields_ok A S r h.2 f e)
theorem arms_ok (A : ApOk F ap N) (S : Strict ap) : ∀ l : List (Pat × Option Expr × Expr), okArms l → ArmsOk F ap (N + 1) l
  | [], _, a, h => by cases h
  | (p, none, b) :: r, h, a, ha => (List.mem_cons.1 ha).elim (fun q => by subst q; exact ⟨fun g h => (by cases h), comp_ok A S b h.1⟩) (arms_ok A S r h.2 a)
  | (p, some g, b) :: r, h, a, ha => (List.mem_cons.1 ha).elim (fun q => by subst q; exact ⟨fun g' h' => (by cases h'; exact comp_ok A S g h.1), comp_ok A S b h.2.1⟩) (arms_ok A S r h.2.2 a)
end

/-- Functions are applied right, however deep the calls go. -/
theorem all_apply (F : Mem) (n : Nat) : ApOk F (apply n) n := apply_ok (fun n A e h => comp_ok A (apply_strict n) e h) n
/-- **The code generator is right about every expression.** -/
theorem all_correct (F : Mem) (n : Nat) (e : Expr) (h : e.ok) : Correct F (apply n) (n + 1) e := comp_ok (all_apply F n) (apply_strict n) e h

end Ml
