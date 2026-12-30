import Compiler.Main
/- Whole phrases: what run_phrase_body compiles, with the bodies that were set aside. -/
namespace Ml
open Vm St
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option autoImplicit false
attribute [local irreducible] St.emit

variable {F : Mem} {Γ : Ctx}

/-! ### The bodies set aside -/

/-- Everything that was set aside is compiled in the end, and its CLOSURE leads to it; and nothing else that was there has changed. -/
theorem pending_ok {a : Nat} : ∀ (k : Nat) {s T : St}, compPending Γ k s = some T → (∀ it, it ∈ s.pending → a ≤ it.pos ∧ it.pos < s.cp) → (s.pending.map (·.pos)).Nodup → a ≤ s.cp →
    s.cp ≤ T.cp ∧ (∀ w, w < s.cp → (∀ it, it ∈ s.pending → it.pos ≠ w) → T.code w = s.code w) ∧
    ((∀ w, a ≤ w → w < T.cp → F.get w = some (word (T.code w))) → ∀ it, it ∈ s.pending → ∃ q : Nat, F.get it.pos = some (word ((q : Int) - it.pos)) ∧ FnCode F Γ it.ps it.body it.caps q) := by
  classical
  intro k
  induction k with
  | zero =>
    intro s T h hp hn ha
    unfold compPending at h
    cases e : s.pending with
    | nil => rw [e] at h; cases h; exact ⟨Nat.le_refl _, fun _ _ _ => rfl, fun _ it h => by cases h⟩
    | cons it r => rw [e] at h; cases h
  | succ k ih =>
    intro s T h hp hn ha
    unfold compPending at h
    cases e : s.pending with
    | nil => rw [e] at h; cases h; exact ⟨Nat.le_refl _, fun _ _ _ => rfl, fun _ it h => by cases h⟩
    | cons it rest =>
      rw [e] at h hp hn
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨t1, h1, h2⟩ := h
      simp only [List.map_cons, List.nodup_cons] at hn
      have hit := hp it (List.mem_cons_self ..)
      have hrest : ∀ i, i ∈ rest → a ≤ i.pos ∧ i.pos < s.cp ∧ i.pos ≠ it.pos := fun i hi => by
        have := hp i (List.mem_cons_of_mem _ hi)
        exact ⟨this.1, this.2, fun e => hn.1 (e ▸ List.mem_map.2 ⟨i, hi, rfl⟩)⟩
      obtain ⟨w0, n0, f0, c0⟩ := reset_wf { s with pending := rest } (fun i hi => (hrest i hi).2.1) hn.2
      have p0 : ({ s with pending := rest } : St).reset.pending = rest := rfl
      have k0 : ({ s with pending := rest } : St).reset.code = s.code := rfl
      have c0 : ({ s with pending := rest } : St).reset.cp = s.cp := rfl
      unfold compBody at h1
      generalize ({ s with pending := rest } : St).reset = r at *
      -- RESTART
      have S1 : ∃ s1 q, s1 = (if it.ps.length > 1 then r.emit 41 else r) ∧ WF s1 ∧ s1.cp = q ∧ s1.pending = rest ∧ s.cp ≤ q ∧ (∀ w, w < s.cp → s1.code w = s.code w) ∧
          (it.ps.length > 1 → q = s.cp + 1 ∧ s1.code s.cp = (41 : Nat)) := by
        by_cases g : it.ps.length > 1
        · have A := adds0 w0 plain_calls.2.2.2.2.2.2.2.2.2.2.1 rfl
          refine ⟨r.emit 41, s.cp + 1, by rw [if_pos g], A.1.ext.wf, by rw [← c0]; exact A.1.cp, by rw [emit_pending]; exact p0, by omega, fun w h => ?_, fun _ => ⟨rfl, by rw [← c0]; exact A.2⟩⟩
          rw [← k0]; exact A.1.same w (by omega)
        · exact ⟨r, s.cp, by rw [if_neg g], w0, c0, p0, Nat.le_refl _, fun w _ => by rw [k0], fun h => absurd h g⟩
      obtain ⟨s1, q, e1, w1, c1, p1, l1, k1, r1⟩ := S1
      simp only [← e1] at h1
      have x2 := here_ext w1
      have x3 := patch_wf x2.1.wf x2.2.1 it.pos s1.here.cp
      have code3 : ∀ w, w ≠ it.pos → (s1.here.patch it.pos s1.here.cp).code w = s1.code w := fun w h => upd_other h
      have codep : (s1.here.patch it.pos s1.here.cp).code it.pos = (q : Int) - it.pos := by rw [← c1]; exact upd_same
      have c3 : (s1.here.patch it.pos s1.here.cp).cp = q := c1
      have f3 : (s1.here.patch it.pos s1.here.cp).fz = q := by rw [x3.2.2.1, x2.2.2, c1]
      have p3 : (s1.here.patch it.pos s1.here.cp).pending = rest := p1
      generalize s1.here.patch it.pos s1.here.cp = s3 at *
      -- GRAB
      have S4 : ∃ s4, s4 = (if it.ps.length > 1 then (s3.emit 42).emit (it.ps.length - 1 : Nat) else s3) ∧ WF s4 ∧ s4.tent = none ∧ s4.pending = rest ∧ (∀ w, w < q → s4.code w = s3.code w) ∧
          s4.fz = s4.cp ∧ (it.ps.length > 1 → s4.cp = q + 2 ∧ s4.code q = (42 : Nat) ∧ s4.code (q + 1) = (it.ps.length - 1 : Nat)) ∧ (it.ps.length ≤ 1 → s4.cp = q) := by
        by_cases g : it.ps.length > 1
        · have A := adds1 x3.1 plain_calls.2.2.2.2.2.2.2.2.2.2.2 rfl (it.ps.length - 1 : Nat)
          rw [c3] at A
          refine ⟨(s3.emit 42).emit (it.ps.length - 1 : Nat), by rw [if_pos g], A.1.ext.wf, A.1.tent, by rw [emit_pending, emit_pending]; exact p3, fun w h => A.1.same w (by omega), ?_, fun _ => ⟨A.1.cp.trans (by omega), A.2.1, A.2.2⟩, fun h => by omega⟩
          exact A.1.fz.trans A.1.cp.symm
        · exact ⟨s3, by rw [if_neg g], x3.1, x3.2.1, p3, fun _ _ => rfl, by rw [f3, c3], fun h => absurd h g, fun _ => c3⟩
      obtain ⟨s4, e4, w4, n4, p4, k4, f4, r4, r4'⟩ := S4
      simp only [← e4] at h1
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h1
      obtain ⟨t', h1, h5⟩ := h1; cases h5
      have x5 := comp_ext it.body h1 w4
      have rk := return_keeps x5.wf it.ps.length _ rfl
      have pt : ((t'.emit 40).emit it.ps.length).pending = t'.pending := by simp
      obtain ⟨l, n1, n2⟩ := x5.new
      have l4 : q ≤ s4.cp := by by_cases g : it.ps.length > 1; · have := (r4 g).1; omega
                                · have := r4' (by omega); omega
      have le5 := x5.le
      generalize hu : (t'.emit 40).emit it.ps.length = t1 at *
      have pos1 : ∀ i, i ∈ t1.pending → a ≤ i.pos ∧ i.pos < t1.cp := fun i hi => by
        rw [pt] at hi
        have h6 := x5.wf.holes i hi
        refine ⟨?_, by omega⟩
        rw [n1, p4] at hi
        rcases List.mem_append.1 hi with hi | hi
        · have := n2 i hi; omega
        · exact (hrest i hi).1
      obtain ⟨g1, g2, g3⟩ := ih h2 pos1 (by rw [pt]; exact x5.wf.uniq) (by omega)
      -- the code before the body, in the end
      have early : ∀ w, w < s4.cp → (∀ i, i ∈ rest → i.pos ≠ w) → T.code w = s4.code w := fun w h h' => by
        rw [g2 w (by omega) fun i hi => ?_, rk.2 w (by omega), x5.same w (by omega)]
        rw [pt, n1, p4] at hi
        rcases List.mem_append.1 hi with hi | hi
        · have := n2 i hi; omega
        · exact h' i hi
      refine ⟨by omega, fun w h h' => ?_, fun hF i hi => ?_⟩
      · rw [early w (by omega) fun i hi => h' i (List.mem_cons_of_mem _ hi), k4 w (by omega), code3 w fun e => h' it (List.mem_cons_self ..) e.symm, k1 w h]
      · rcases List.mem_cons.1 hi with rfl | hi
        · -- this one
          have hq := g3 hF
          have big : ∀ w, s.cp ≤ w → ∀ j, j ∈ rest → j.pos ≠ w := fun w h j hj => by have := (hrest j hj).2.1; omega
          refine ⟨q, by rw [hF _ hit.1 (by omega), early _ (by omega) (fun j hj => (hrest j hj).2.2), k4 _ (by omega), codep], ?_⟩
          refine .mk s4 t' (fun j => if h : ∃ q : Nat, F.get j.pos = some (word ((q : Int) - j.pos)) ∧ FnCode F Γ j.ps j.body j.caps q then h.choose else 0) w4 n4 (fun g => ?_) r4' h1 ?_ (fun j hj hp => ?_) (fun j hj hp => ?_)
          · obtain ⟨u1, u2⟩ := r1 g; obtain ⟨u3, u4, u5⟩ := r4 g
            refine ⟨by omega, ?_, ?_, ?_, u3⟩
            · rw [show q - 1 = s.cp by omega, hF _ ha (by omega), early _ (by omega) (big _ (Nat.le_refl _)), k4 _ (by omega), code3 _ (by omega), u2]
            · rw [hF _ (by omega) (by omega), early _ (by omega) (big _ l1), u4]
            · rw [hF _ (by omega) (by omega), early _ (by omega) (big _ (by omega)), u5]
          · rw [hu]; intro w u1 u2 u3
            rw [hF w (by omega) (by omega), g2 w u2 u3]
          · have := hq j (by rw [pt]; exact hj)
            rw [dif_pos this]; exact this.choose_spec.1
          · have := hq j (by rw [pt]; exact hj)
            rw [dif_pos this]; exact this.choose_spec.2
        · exact g3 hF i (by rw [pt, n1, p4]; exact List.mem_append_right _ hi)

/-! ### Globals -/

def Store.setGlob (μ : Store) (k : Nat) (v : Val) : Store := { μ with globs := fun j => if j = k then some v else μ.globs j }

variable {σ τ : Spec} {W W' : World} {μ : Store} {P : Nat → Spec → Prop} {k N : Nat}

theorem Ok.glob_set (O : Ok F W μ σ) {j : Nat} (hj : 12 ≤ j ∧ j < 8191) {v : Val} (r : VR W v σ.accu) :
    Ok F W (μ.setGlob j v) { σ with accu := .int 0, globals := fun a => if a = BitVec.ofNat 13 j then σ.accu else σ.globals a } := by
  have so := O.snd
  refine { fit := O.fit, snd := ?_, mem' := ?_, inj' := O.inj', fresh' := O.fresh', globs := ?_, exn := O.exn, exn1 := O.exn1, exns := fun i hi => ?_, strs := O.strs, byt := fun a l n h => ⟨(O.byt a l n h).text, (O.byt a l n h).place⟩, bound := ?_ }
  · refine { blocks := Blocks.sub so.blocks fun _ _ => rfl, room := so.room, top := so.top, low := so.low, fields := fun a ha ht i hi => ?_, accu := G.int (F := F) (W := W) (σ := σ) 0, env := so.env, stack := so.stack, globals := fun i hi => ?_ }
    · have := so.fields a ha ht i hi
      show GoodCell _ _ _ (σ.heap (A (a + 1 + i)))
      generalize σ.heap (A (a + 1 + i)) = c at this ⊢
      cases c <;> exact this
    · show Good σ _ _ (if BitVec.ofNat 13 i = _ then _ else _)
      split
      · exact O.accu
      · exact so.globals i hi
  · intro a o h nx
    obtain ⟨h1, h2, h3⟩ := O.mem a o h nx
    refine ⟨h1, h2, ?_⟩
    cases o <;> exact h3
  · intro i u hu
    simp only [Store.setGlob] at hu
    by_cases e : i = j
    · subst e; rw [if_pos rfl] at hu; cases hu
      exact ⟨by omega, by show VR W _ (if _ then _ else _); rw [if_pos rfl]; exact r⟩
    · rw [if_neg e] at hu
      obtain ⟨h1, h2⟩ := O.globs i u hu
      refine ⟨h1, ?_⟩
      show VR W _ (if _ then _ else _); rw [if_neg]; · exact h2
      intro q; have := congrArg BitVec.toNat q; simp only [BitVec.toNat_ofNat] at this; omega
  · show VR W _ (if _ then _ else _); rw [if_neg]; · exact O.exns i hi
    intro q; have := congrArg BitVec.toNat q; simp only [BitVec.toNat_ofNat] at this; omega
  · show VR W _ (if _ then _ else _); rw [if_neg]; · exact O.bound
    intro q; have := congrArg BitVec.toNat q; rw [BitVec.toNat_ofNat, show boundExn.toNat = 8191 from rfl] at this; omega

/-- SETGLOBAL -/
theorem setglobal_step {c j : Nat} (h1 : F.get c = some (word (57 : Nat))) (h2 : F.get (c + 1) = some (word j)) :
    Step F (σ.at c) (.next (({ σ with accu := .int 0, globals := fun a => if a = BitVec.ofNat 13 j then σ.accu else σ.globals a } : Spec).at (c + 2))) := by
  refine (step_loc h1 (op := .setglobal) rfl).eq ?_
  simp only [exec, at_pc, loc_one, loc_two, (F.of_get h2).1, word13]
  have : lay σ.globals (BitVec.ofNat 13 j) 1 (fun _ => σ.accu) = fun a => if a = BitVec.ofNat 13 j then σ.accu else σ.globals a := by
    funext a; unfold lay
    by_cases q : a = BitVec.ofNat 13 j
    · subst q; simp
    · rw [if_neg q, if_neg]; intro hh
      have h0 : (a - BitVec.ofNat 13 j).toNat = 0 := by omega
      have : a - BitVec.ofNat 13 j = 0 := BitVec.eq_of_toNat_eq (by simpa using h0)
      exact q (by have := congrArg (· + BitVec.ofNat 13 j) this; simpa [BitVec.sub_add_cancel] using this)
  rw [← this]; rfl

/-! ### Phrases -/

/-- What a phrase means: its value, and the store with the globals it defines. -/
def Phrase.eval (Γ : Ctx) (n : Nat) (μ : Store) : Phrase → Res
  | .expr e => Ml.eval Γ n e [] μ
  | .define j e => (Ml.eval Γ n e [] μ).bind fun v μ => .val v (μ.setGlob j v)
  | .defineRec ds => .val (.int 0) (ds.foldl (fun μ d => μ.setGlob d.1 (.clo Γ d.2.1 d.2.2 [] [])) μ)

/-- What the parser guarantees, and that there are globals left.  The first twelve are the predefined exceptions, and the last is the machine's: what it raises for an index out of bounds. -/
def Phrase.ok : Phrase → Prop
  | .expr e => e.ok
  | .define j e => e.ok ∧ 12 ≤ j ∧ j < 8191
  | .defineRec ds => ∀ d, d ∈ ds → (12 ≤ d.1 ∧ d.1 < 8191) ∧ d.2.2.ok ∧ 0 < d.2.1.length ∧ d.2.1.length < 256 ∧ (freeIn d.2.2 (hideDups d.2.1) []).length < 65000

/-- A phrase has been called: its argument, which it ignores, is on the stack, and under it the frame to return to. -/
structure Called (σ : Spec) (start : Nat) (p : BitVec 24) (en : Value) (x : BitVec 31) : Prop where
  pc : σ.pc = loc start
  extra : σ.extra = 0
  frame : Frame σ (σ.sp.toNat + 1) p en x

/-- It has returned, with `v`: to the right place, with the argument and the frame gone and the rest of the stack as it was
(but for blocks that a collection has moved: `W` and `W'` say what the blocks were and are). -/
structure Returned (F : Mem) (W : World) (σ : Spec) (p : BitVec 24) (en : Value) (x : BitVec 31) (v : Val) (μ : Store) (W' : World) (τ : Spec) : Prop where
  pc : τ.pc = p
  accu : VR W' v τ.accu
  env : Carry W en W' τ.env
  extra : τ.extra = x.setWidth 8
  sp : τ.sp.toNat = σ.sp.toNat + 4
  stack : ∀ i, σ.sp.toNat + 4 ≤ i → i < 2 ^ 15 - 1 → Carry W (σ.stack (slot i)) W' (τ.stack (slot i))
  trap : τ.trap = σ.trap
  /-- the store -- records, closures, globals -- is as the source says, and the next phrase can start from here -/
  ok : Ok F W' μ τ

/-- How a phrase ends: it has returned; or it is about to raise an exception that it does not handle itself.  That goes to the handler that was there before the phrase
was called (`Spec.raise`), with the stack below the phrase's as it was; or, if there was none, the machine stops there, with the exception in the accumulator. -/
def Ended (F : Mem) (W : World) (σ : Spec) (p : BitVec 24) (en : Value) (x : BitVec 31) (a : Ans) (μ : Store) (τ : Spec) : Prop :=
  match a with
  | .ret v => ∃ W', Returned F W σ p en x v μ W' τ
  | .exn v => Raised F W σ σ.sp.toNat v μ τ

theorem env_empty {S : String → Prop} : EnvOk W σ [] [] [] S :=
  ⟨by simpa using σ.sp.isLt, fun x i _ _ h => (by cases h), fun x _ _ _ h => (by cases h), fun x _ _ _ _ => rfl⟩

theorem compDefs_ext : ∀ {ds : List (Nat × List String × Expr)} {s t : St}, compDefs Γ ds s = some t → WF s → Ext s t
  | [], s, t, h, w => by cases h; exact .refl w
  | (j, ps, b) :: r, s, t, h, w => by
    simp only [compDefs, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨s1, caps⟩, h1, h2⟩ := h
    have x1 := compFn_ext h1 w
    have x2 := (adds1 x1.wf plain_br.2.2.2.2.2.2.2.2 rfl j).1.ext
    exact x1.trans (x2.trans (compDefs_ext h2 x2.wf))

theorem compDefs_ok : ∀ {ds : List (Nat × List String × Expr)} {s t : St}, compDefs Γ ds s = some t → WF s → AgreeH F t s.fz t.fz → Items F Γ t s.fz → (Phrase.defineRec ds).ok →
    ∀ {W : World} {σ x : Spec} {μ : Store} {k : Nat}, At s x σ → Ok F W μ σ →
    (∀ j y W' τ, k ≤ j → At t y τ → Ok F W' (ds.foldl (fun μ d => μ.setGlob d.1 (.clo Γ d.2.1 d.2.2 [] [])) μ) τ → Kept 0 W σ W' τ → Must F P j y) → Must F P k x
  | [], s, t, h, w, ag, it, ok, W, σ, x, μ, k, hx, O, g => by cases h; exact g k x W σ (Nat.le_refl _) hx O (.refl _ _)
  | (j, ps, b) :: r, s, t, h, w, ag, it, ok, W, σ, x, μ, k, hx, O, g => by
    simp only [compDefs, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨s1, caps⟩, h1, h2⟩ := h
    have x1 := compFn_ext h1 w
    have A : Adds s1 ((s1.emit 57).emit j) 2 ∧ ((s1.emit 57).emit j).code s1.cp = (57 : Nat) ∧ ((s1.emit 57).emit j).code (s1.cp + 1) = j := adds1 x1.wf plain_br.2.2.2.2.2.2.2.2 rfl j
    have x3 := compDefs_ext h2 A.1.ext.wf
    have ok1 := ok _ (List.mem_cons_self ..)
    refine compFn_ok (grp := []) (tie := none) (S := fun x => Uses b x ∧ x ∉ ps) h1 w (ag.left (A.1.ext.trans x3)) (it.left (A.1.ext.trans x3)) ok1.2 (fun x u n => .inl ⟨u, n⟩) (fun x _ h => by cases h) (fun x h => by cases h) (fun _ => rfl) hx O env_empty
      fun j1 y W1 a τ q hj hy e1 e2 O1 kp => ?_
    refine Must.adds A.1 x1.wf (by simp) ((ag.right x1.le).left x3) hy fun j2 hj2 rm ax => ?_
    refine .step (setglobal_step (j := j) (by rw [ax _ (Nat.le_refl _) (by omega), A.2.1]) (by rw [ax _ (by omega) (by omega), A.2.2])) ?_
    exact compDefs_ok (σ := { τ with accu := .int 0, globals := fun a => if a = BitVec.ofNat 13 j then τ.accu else τ.globals a }) h2 A.1.ext.wf ((ag.right x1.le).right A.1.ext.le) ((it.right x1.le).right A.1.ext.le) (fun d h => ok d (List.mem_cons_of_mem _ h)) (A.1.at.2 ⟨by rw [A.1.cp], rm⟩)
      (O1.glob_set ok1.1 (v := .clo Γ ps b [] []) ⟨a, q, caps, e1, e2⟩) fun j3 y3 W3 υ hj3 hy3 O3 k3 => g j3 y3 W3 υ (by omega) hy3 O3 (kp.trans ⟨k3.sp, k3.extra, k3.env, k3.stack, k3.trap⟩)

/-- The code generator is right about phrases: whatever the collector does, if every state in which the phrase has returned what it should is good (`P`), the machine gets to a good one. -/
theorem phrase_must (Γ : Ctx) (p : Phrase) (ok : p.ok) (m : Nat) (s t : St) (h : compPhrase Γ m p s = some t)
    (F : Mem) (hF : ∀ w, s.cp ≤ w → w < t.cp → F.get w = some (word (t.code w)))
    (σ : Spec) (pc : BitVec 24) (en : Value) (x : BitVec 31) (C : Called σ s.cp pc en x) (rm : Room σ) (W : World) (μ : Store) (O : Ok F W μ σ) (n : Nat) (P : Nat → Spec → Prop)
    (D : Ends F P n (Ended F W σ pc en x) 0 (p.eval Γ n μ)) : Must F P 0 σ := by
  have h : ∃ u, (match p with
      | .expr e => (comp Γ [] false [] e ({ s with pending := [] } : St).reset).bind fun s => some ((s.emit 40).emit 1)
      | .define slot e => (comp Γ [] false [] e ({ s with pending := [] } : St).reset).bind fun s => some ((((((s.emit 9).emit 57).emit slot).emit 8).emit 0).emit 40 |>.emit 2)
      | .defineRec ds => (compDefs Γ ds ({ s with pending := [] } : St).reset).bind fun s => some ((((s.emit 103).emit 0).emit 40).emit 1)) = some u ∧ compPending Γ m u = some t := by
    cases p <;>
    · simp only [compPhrase, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
      obtain ⟨v, h1, u, h2, h3⟩ := h
      exact ⟨u, ⟨v, h1, h2⟩, h3⟩
  obtain ⟨u, h1, h2⟩ := h
  obtain ⟨w0, n0, f0, c0⟩ := reset_wf { s with pending := [] } (fun _ h => by cases h) List.nodup_nil
  have p0 : ({ s with pending := [] } : St).reset.pending = [] := rfl
  have c0 : ({ s with pending := [] } : St).reset.cp = s.cp := rfl
  have f0 : ({ s with pending := [] } : St).reset.fz = s.cp := f0
  have hx : At ({ s with pending := [] } : St).reset σ σ := (at_none n0).2 ⟨by rw [c0]; exact (at_self C.pc).symm, rm⟩
  generalize ({ s with pending := [] } : St).reset = r at *
  -- all of them end with RETURN, after `v`
  have fin : ∀ (v : St) (n' : Nat), Ext r v → u = (v.emit 40).emit n' → AgreeH F ((v.emit 40).emit n') v.fz ((v.emit 40).emit n').cp ∧ AgreeH F v r.fz v.fz ∧ Items F Γ v r.fz := by
    intro v n' xv e
    have rk := return_keeps xv.wf n' _ rfl
    have pe : ((v.emit 40).emit n').pending = v.pending := by simp
    subst e
    have le := xv.le
    have hol := xv.wf.holes
    have pos : ∀ i, i ∈ v.pending → s.cp ≤ i.pos := fun i hi => by
      obtain ⟨l, n1, n2⟩ := xv.new
      rw [n1, p0, List.append_nil] at hi; have := n2 i hi; omega
    obtain ⟨g1, g2, g3⟩ := pending_ok (F := F) (a := s.cp) m h2 (fun i hi => by rw [pe] at hi; have := pos i hi; have := hol i hi; omega) (by rw [pe]; exact xv.wf.uniq) (by omega)
    refine ⟨fun w u1 u2 u3 => by rw [hF w (by omega) (by omega), g2 w u2 u3], fun w u1 u2 u3 => ?_, fun i hi _ => ?_⟩
    · rw [hF w (by omega) (by omega), g2 w (by omega) (by rw [pe]; exact u3), rk.2 w u2]
    · exact g3 hF i (by rw [pe]; exact hi)
  have back : ∀ {v μ y}, Post F W σ (σ.sp.toNat + 1) [] (.ret v) μ y → ∃ W', Returned F W σ pc en x v μ W' y := by
    intro v μ y h
    rw [Post.ret, if_pos rfl] at h
    obtain ⟨W', p', en', x', O, r, fr', hpc, ce, ex, sp, bl, tr⟩ := h
    have fr := C.frame
    have h1 := fr'.code; rw [fr.code] at h1; cases h1
    have h2 := fr'.env; rw [fr.env] at h2; subst h2
    have h3 := fr'.extra.1; rw [fr.extra.1] at h3; cases h3
    exact ⟨W', hpc, r, ce, ex, by omega, fun i h1 h2 => bl i (by omega) h2, tr, O⟩
  have hr := C.frame.room
  -- the argument is a word of the phrase's own frame
  have T0 : Tail W σ (σ.sp.toNat + 1) [] [""] W σ := ⟨rfl, by rw [C.extra]; rfl, fun i v h => by simp at h, fun _ _ _ => .refl _ _, ⟨pc, en, x, C.frame⟩, rfl⟩
  have mono : ∀ {r : Res} {Q : Ans → Store → Spec → Prop}, Ends F P n Q 0 r → Ends F P (n + 1) Q 0 r := fun h => h.mono (Nat.le_refl _) (by omega)
  cases p with
  | expr e =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h1
    obtain ⟨v, h1, h3⟩ := h1
    have xv := comp_ext e h1 w0
    obtain ⟨a1, a2, a3⟩ := fin v 1 xv (Option.some.inj h3).symm
    have D : Ends F P n _ 0 (Ml.eval Γ n e [] μ) := D
    refine all_correct F n e ok Γ [] false [] r v h1 w0 a2 a3 W σ σ [] μ 0 P (fun _ _ _ => True) hx O env_empty .no ((mono D).ret.bind (fun z μ' j y hj hy D => ?_) fun v μ y h => h.elim id fun h => nomatch h.1)
    rcases hy with ⟨W1, τ, hy, rv, kp, O1⟩ | ⟨h, _⟩
    case inr => cases h
    exact Must.return xv.wf (env := [""]) rfl hy O1 (T0.kept kp) rv a1 fun j y hj h => D j y hj (back h)
  | define sl e =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h1
    obtain ⟨s1, h1, h3⟩ := h1
    have x1 := comp_ext e h1 w0
    have x2 := (push_ext x1.wf).1
    have A : Adds (s1.emit 9) (((s1.emit 9).emit 57).emit sl) 2 ∧ (((s1.emit 9).emit 57).emit sl).code (s1.emit 9).cp = (57 : Nat) ∧
      (((s1.emit 9).emit 57).emit sl).code ((s1.emit 9).cp + 1) = sl := adds1 x2.wf plain_br.2.2.2.2.2.2.2.2 rfl sl
    have x4 := acc_ext A.1.ext.wf 0
    have e2 := A.1.ext.trans x4
    obtain ⟨a1, a2, a3⟩ := fin _ 2 (x1.trans (x2.trans e2)) (Option.some.inj h3).symm
    simp only [Phrase.eval] at D
    refine all_correct F n e ok.1 Γ [] false [] r s1 h1 w0 (a2.left (x2.trans e2)) (a3.left (x2.trans e2)) W σ σ [] μ 0 P (fun _ _ _ => True) hx O env_empty .no ((mono D).bind (fun z μ' j y hj hy D => ?_) fun v μ y h => h.elim id fun h => nomatch h.1)
    rcases hy with ⟨W1, τ, hy, rv, kp, O1⟩ | ⟨h, _⟩
    case inr => cases h
    have b1 := a2.right x1.le
    refine Must.push x1.wf e2 b1 hy fun j2 y2 hj2 rm2 hy2 => ?_
    have hs := kp.sp
    have p : 0 < τ.sp.toNat := by have rm2 : 256 ≤ τ.sp.toNat := rm2; omega
    have kq := Kept.push (W := W1) p
    have hsq := kq.sp
    have b2 := b1.right x2.le
    refine Must.adds A.1 x2.wf (by simp) (b2.left x4) hy2 fun j3 hj3 rm3 ax => ?_
    refine .step (setglobal_step (j := sl) (by rw [ax _ (Nat.le_refl _) (by omega), A.2.1]) (by rw [ax _ (by omega) (by omega), A.2.2])) ?_
    have O2 := (O1.push p).glob_set ok.2 (v := z) rv
    refine Must.acc A.1.ext.wf 0 0 rfl (b2.right A.1.ext.le) (σ := { τ.push with accu := .int 0, globals := fun a => if a = BitVec.ofNat 13 sl then τ.push.accu else τ.push.globals a })
      (A.1.at.2 ⟨by rw [A.1.cp], rm3⟩) fun j4 y4 hj4 hy4 => ?_
    have top : ({ τ.push with accu := .int 0, globals := fun a => if a = BitVec.ofNat 13 sl then τ.push.accu else τ.push.globals a } : Spec).stack (slot (τ.push.sp.toNat + 0)) = τ.accu := push_top
    rw [show ({ τ.push with accu := .int 0, globals := fun a => if a = BitVec.ofNat 13 sl then τ.push.accu else τ.push.globals a } : Spec).sp = τ.push.sp from rfl, top] at hy4
    have kk : Kept 1 W σ W1 { τ.push with accu := τ.accu, globals := fun a => if a = BitVec.ofNat 13 sl then τ.push.accu else τ.push.globals a } := by
      have := kp.trans kq; exact ⟨this.sp, this.extra, this.env, this.stack, this.trap⟩
    refine Must.return x4.wf (env := ["", ""]) rfl hy4 (O2.set_accu (x := τ.accu) O1.accu) ?_ (v := z) rv a1 fun j y hj h => D j y (by omega) (back h)
    exact T0.kept kk
  | defineRec ds =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h1
    obtain ⟨s1, h1, h3⟩ := h1
    have x1 := compDefs_ext h1 w0
    have x2 := const_ext x1.wf 0
    obtain ⟨a1, a2, a3⟩ := fin _ 1 (x1.trans x2) (Option.some.inj h3).symm
    simp only [Phrase.eval] at D
    refine compDefs_ok h1 w0 (a2.left x2) (a3.left x2) ok hx O fun j y W1 τ hj hy O1 kp => ?_
    refine Must.const x1.wf 0 0 rfl (a2.right x1.le) hy fun j2 y2 hj2 hy2 => ?_
    exact Must.return x2.wf (env := [""]) rfl hy2 (O1.set_accu (G.int 0)) (T0.kept (kp.same (υ := { τ with accu := .int 0 }) rfl rfl rfl rfl)) (v := .int 0) rfl a1 fun j y hj h => D j y (Nat.zero_le _) (back h)

end Ml
