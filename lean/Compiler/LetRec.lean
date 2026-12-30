import Compiler.Close
/- `let rec`: the closures are made first and tied together afterwards. -/
namespace Ml
open Vm St
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option autoImplicit false
attribute [local irreducible] St.emit

variable {F : Mem} {σ τ υ : Spec} {W W' W0 W1 : World} {σ0 : Spec} {μ : Store} {P : Nat → Spec → Prop} {k q N n : Nat}

abbrev Defs := List (String × List String × Expr)
def names (bs : Defs) : List String := bs.map (·.1)

/-! ### Names on the stack -/

theorem idx_in {env : List String} {x : String} : ∀ {l : List String}, x ∈ l → stackIdx (l ++ env) x = stackIdx l x
  | [], h => by cases h
  | y :: r, h => by
    simp only [List.cons_append, stackIdx]
    by_cases c : y = x
    · rw [if_pos c, if_pos c]
    · rw [if_neg c, if_neg c, idx_in ((List.mem_cons.1 h).resolve_left fun e => c e.symm)]
theorem idx_out {env : List String} {x : String} : ∀ {l : List String}, x ∉ l → stackIdx (l ++ env) x = (stackIdx env x).map (· + l.length)
  | [], h => by simp
  | y :: r, h => by
    simp only [List.mem_cons, not_or] at h
    simp only [List.cons_append, stackIdx, if_neg (fun e : y = x => h.1 e.symm), idx_out h.2, Option.map_map, List.length_cons]
    rfl

/-- The temporaries get names, which do not matter yet. -/
theorem EnvOk.rename {env cap : List String} {ρ : Locals} {S S' : String → Prop} {l : List String} (h : EnvOk W σ (List.replicate l.length "" ++ env) cap ρ S) (g : ∀ x, S' x → S x ∧ x ∉ l) :
    EnvOk W σ (l ++ env) cap ρ S' := by
  have nm : ∀ x, x ≠ "" → x ∉ l → (x ∉ l ++ env ↔ x ∉ List.replicate l.length "" ++ env) := fun x hx hl => by
    simp only [List.mem_append, List.mem_replicate, not_or]; exact ⟨fun h => ⟨fun e => hx e.2, h.2⟩, fun h => ⟨hl, h.2⟩⟩
  refine ⟨by have := h.len; simpa using this, fun x i s hx e => ?_, fun x s hx e hc => ?_, fun x s hx e hc => ?_⟩
  · obtain ⟨s, hl⟩ := g x s
    rw [idx_out hl] at e
    exact h.loc x i s hx (by rw [idx_pad hx]; exact e)
  · obtain ⟨s, hl⟩ := g x s; exact h.capt x s hx ((nm x hx hl).1 e) hc
  · obtain ⟨s, hl⟩ := g x s; exact h.out x s hx ((nm x hx hl).1 e) hc

/-! ### The slots -/

theorem dummies_env : ∀ (bs : Defs) (env : List String) (s : St), (dummies bs env s).1 = (names bs).reverse ++ env
  | [], env, s => rfl
  | (x, _) :: r, env, s => by simp only [dummies, dummies_env r, names, List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append]

theorem dummies_ok : ∀ {bs : Defs} {env : List String} {s : St} {σ x : Spec} {k : Nat}, WF s → AgreeH F (dummies bs env s).2 s.fz (dummies bs env s).2.fz → At s x σ → Ok F W μ σ →
    (∀ j y τ, k ≤ j → At (dummies bs env s).2 y τ → Ok F W μ τ → Kept bs.length W σ W τ → Must F P j y) → Must F P k x
  | [], env, s, σ, x, k, w, ag, hx, O, g => g k x σ (Nat.le_refl _) hx O (.refl _ _)
  | (z, d) :: r, env, s, σ, x, k, w, ag, hx, O, g => by
    have x1 := const_ext w 0
    have x2 := (push_ext x1.wf).1
    have x3 := (dummies_ext (bs := r) (env := z :: env) x2.wf).1
    refine Must.const w 0 0 rfl (ag.left (x2.trans x3)) hx fun j y hj hy => ?_
    refine Must.push x1.wf x3 (ag.right x1.le) hy fun j2 y2 hj2 rm hy2 => ?_
    have p : 0 < σ.sp.toNat := by have rm : 256 ≤ σ.sp.toNat := rm; omega
    have kp := Kept.push (W := W) (σ := { σ with accu := .int 0 }) p
    refine dummies_ok (bs := r) x2.wf ((ag.right x1.le).right x2.le) hy2 ((O.set_accu (G.int 0)).push p) fun j3 y3 τ hj3 hy3 O3 kq => ?_
    exact g j3 y3 τ (by omega) hy3 O3 (by
      have := (show Kept 1 W σ W ({ σ with accu := .int 0 } : Spec).push from ⟨kp.sp, kp.extra, kp.env, kp.stack, kp.trap⟩).trans kq
      rwa [Nat.add_comm] at this)

/-- ASSIGN i -/
theorem assign_step {c i : Nat} (h1 : F.get c = some (word (20 : Nat))) (h2 : F.get (c + 1) = some (word i)) :
    Step F (σ.at c) (.next (({ σ with accu := .int 0, stack := fun a => if a = slot (σ.sp.toNat + i) then σ.accu else σ.stack a } : Spec).at (c + 2))) := by
  refine (step_loc h1 (op := .assign) rfl).eq ?_
  simp only [exec, at_pc, loc_one, loc_two, (F.of_get h2).1, word_nat15]
  have : lay σ.stack (σ.sp + BitVec.ofNat 15 i) 1 (fun _ => σ.accu) = fun a => if a = slot (σ.sp.toNat + i) then σ.accu else σ.stack a := by
    funext a; rw [slot_sp]; unfold lay
    by_cases q : a = σ.sp + BitVec.ofNat 15 i
    · subst q; simp
    · rw [if_neg q, if_neg]; intro hh
      have h0 : (a - (σ.sp + BitVec.ofNat 15 i)).toNat = 0 := by omega
      have : a - (σ.sp + BitVec.ofNat 15 i) = 0 := BitVec.eq_of_toNat_eq (by simpa using h0)
      exact q (by have := congrArg (· + (σ.sp + BitVec.ofNat 15 i)) this; simpa [BitVec.sub_add_cancel] using this)
  rw [← this]; rfl

/-! ### The closures -/

/-- The function that `d` defines, in a `let rec` with definitions `bs`. -/
def fnOf (Γ : Ctx) (ρ : Locals) (bs : Defs) (d : String × List String × Expr) : Fn := ⟨Γ, d.2.1, d.2.2, ρ, bs⟩

/-- The closure of `x`, which captured `caps`, is made and in its slot; it has mark `t`. -/
def Made (Γ : Ctx) (ρ : Locals) (bs : Defs) (env2 : List String) (t : Nat) (W : World) (τ : Spec) (x : String) (caps : List String) (a : BitVec 18) : Prop :=
  ∃ d q i, d ∈ bs ∧ d.1 = x ∧ stackIdx env2 x = some i ∧ τ.stack (slot (τ.sp.toNat + i)) = .block a ∧ W.obj a = some (.clo (fnOf Γ ρ bs d) q caps (some t))

theorem build_ok {Γ : Ctx} {ρ : Locals} {cap env : List String} {bs : Defs} {tk : Nat} {S : String → Prop} (ok : okDefs bs) (hS : ∀ x, UsesDefs bs x → x ∉ names bs → S x) (hnn : "" ∉ names bs)
    (E : EnvOk W0 σ0 env cap ρ S) :
    ∀ {r : Defs} {made made' : List (String × List String)} {s t : St}, build Γ cap ((names bs).reverse ++ env) r made s = some (made', t) → WF s → AgreeH F t s.fz t.fz → Items F Γ t s.fz →
    (∀ d, d ∈ r → d ∈ bs) → (names r).Nodup → (∀ z, z ∈ made → z.1 ∉ names r) →
    ∀ {W : World} {σ x : Spec} {k : Nat}, At s x σ → Ok F W μ σ → Kept bs.length W0 σ0 W σ → (∀ z, z ∈ made → ∃ a, Made Γ ρ bs ((names bs).reverse ++ env) tk W σ z.1 z.2 a) →
    (∀ j y W' τ, k ≤ j → At t y τ → Ok F W' μ τ → Kept bs.length W0 σ0 W' τ → (∀ z, z ∈ made' → ∃ a, Made Γ ρ bs ((names bs).reverse ++ env) tk W' τ z.1 z.2 a) →
      (∀ x, x ∈ names r ∨ x ∈ made.map (·.1) → x ∈ made'.map (·.1)) → Must F P j y) → Must F P k x := by
  have okd : ∀ {l : Defs}, okDefs l → ∀ d, d ∈ l → d.2.2.ok ∧ 0 < d.2.1.length ∧ d.2.1.length < 256 ∧ (freeIn d.2.2 (hideDups d.2.1) []).length < 65000 := by
    intro l
    induction l with
    | nil => intro _ d h; cases h
    | cons e r ih =>
      intro h d hd
      obtain ⟨h1, h2, h3, h4, h5⟩ := h
      rcases List.mem_cons.1 hd with rfl | hd
      · exact ⟨h1, h2, h3, h4⟩
      · exact ih h5 d hd
  have usd : ∀ {l : Defs}, ∀ d, d ∈ l → ∀ x, Uses d.2.2 x → x ∉ d.2.1 → UsesDefs l x := by
    intro l
    induction l with
    | nil => intro d h; cases h
    | cons e r ih =>
      intro d hd x u1 u2
      rcases List.mem_cons.1 hd with rfl | hd
      · exact .inl ⟨u1, u2⟩
      · exact .inr (ih d hd x u1 u2)
  intro r
  induction r with
  | nil => intro made made' s t h w ag it _ _ _ W σ x k hx O kp hm g; cases h; exact g k x W σ (Nat.le_refl _) hx O kp hm fun x h => h.resolve_left (by simp [names])
  | cons d r ih =>
    intro made made' s t h w ag it hsub hnd hdis W σ x k hx O kp hm g
    obtain ⟨z, ps, b⟩ := d
    simp only [build, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨s1, caps⟩, h1, i, hi, h2⟩ := h
    have x1 := compFn_ext h1 w
    have A : Adds s1 ((s1.emit 20).emit i) 2 ∧ ((s1.emit 20).emit i).code s1.cp = (20 : Nat) ∧ ((s1.emit 20).emit i).code (s1.cp + 1) = i := adds1 x1.wf plain_calls.1 rfl i
    have x3 := build_ext h2 A.1.ext.wf
    have hd := hsub _ (List.mem_cons_self ..)
    have hz : z ∈ names bs := List.mem_map.2 ⟨_, hd, rfl⟩
    have hz' : z ∈ (names bs).reverse := List.mem_reverse.2 hz
    have hil : i < bs.length := by have := hi; rw [idx_in hz'] at this; have := idx_lt this; simpa [names] using this
    have E2 : EnvOk W σ ((names bs).reverse ++ env) cap ρ (fun x => S x ∧ x ∉ names bs) := by
      refine EnvOk.rename (S := S) ?_ fun x h => ⟨h.1, fun m => h.2 (List.mem_reverse.1 m)⟩
      rw [show (names bs).reverse.length = bs.length by simp [names]]; exact E.kept kp
    have hlen := E.len; have hsp := kp.sp
    refine compFn_ok (grp := bs) (tie := some tk) (S := fun x => S x ∧ x ∉ names bs) h1 w (ag.left (A.1.ext.trans x3)) (it.left (A.1.ext.trans x3)) (okd ok _ hd) (fun x u1 u2 => ?_) (fun x h => h.2)
      (fun x h => List.mem_append_left _ (List.mem_reverse.2 h)) (fun h => by cases h) hx O E2 fun j y W1 a τ q hj hy e1 e2 O1 kq => ?_
    · by_cases m : x ∈ names bs
      · exact .inr m
      · exact .inl ⟨hS x (usd _ hd x u1 u2) m, m⟩
    have hs1 := kq.sp
    refine Must.adds A.1 x1.wf (by simp) ((ag.right x1.le).left x3) hy fun j2 hj2 rm ax => ?_
    refine .step (assign_step (i := i) (by rw [ax _ (Nat.le_refl _) (by omega), A.2.1]) (by rw [ax _ (by omega) (by omega), A.2.2])) ?_
    have ne : ∀ i', i' < 2 ^ 15 - τ.sp.toNat → i' ≠ i → slot (τ.sp.toNat + i') ≠ slot (τ.sp.toNat + i) := fun i' h h' e => by
      have := congrArg BitVec.toNat e; rw [slot_nat (by omega), slot_nat (by omega)] at this; omega
    have O2 : Ok F W1 μ { τ with accu := .int 0, stack := fun a => if a = slot (τ.sp.toNat + i) then τ.accu else τ.stack a } := by
      refine O1.regs rfl rfl rfl rfl (G.int 0) O1.env fun i h h' => ?_
      show G F W1 τ (if BitVec.ofNat 15 i = _ then _ else _)
      split
      · exact O1.accu
      · exact O1.stk h h'
    have kr : Kept bs.length W0 σ0 W1 { τ with accu := .int 0, stack := fun a => if a = slot (τ.sp.toNat + i) then τ.accu else τ.stack a } := by
      have := kp.trans kq
      refine ⟨this.sp, this.extra, this.env, fun i' u1 u2 => ?_, this.trap⟩
      show Carry _ _ _ (if slot i' = _ then _ else _)
      have nn := ne (i' - τ.sp.toNat) (by omega) (by omega)
      rw [show τ.sp.toNat + (i' - τ.sp.toNat) = i' by omega] at nn
      rw [if_neg nn]
      exact this.stack i' u1 u2
    refine ih (σ := { τ with accu := .int 0, stack := fun a => if a = slot (τ.sp.toNat + i) then τ.accu else τ.stack a }) h2 A.1.ext.wf ((ag.right x1.le).right A.1.ext.le) ((it.right x1.le).right A.1.ext.le) (fun d h => hsub d (List.mem_cons_of_mem _ h)) (List.nodup_cons.1 hnd).2 (fun u hu => ?_)
      ((A.1.at).2 ⟨by rw [A.1.cp], rm⟩) O2 kr (fun u hu => ?_) fun j3 y3 W3 υ hj3 hy3 O3 k3 hm3 hc3 => ?_
    · rcases List.mem_cons.1 hu with rfl | hu
      · exact (List.nodup_cons.1 hnd).1
      · exact fun h => hdis u hu (List.mem_cons_of_mem _ h)
    · rcases List.mem_cons.1 hu with rfl | hu
      · refine ⟨a, (z, ps, b), q, i, hd, rfl, hi, ?_, e2⟩
        show (if slot (τ.sp.toNat + i) = slot (τ.sp.toNat + i) then _ else _) = _
        rw [if_pos rfl]; exact e1
      · obtain ⟨a', d', q', i', g1, g2, g3, g4, g5⟩ := hm u hu
        have hi' : i' < bs.length := by
          have m : u.1 ∈ (names bs).reverse := List.mem_reverse.2 (List.mem_map.2 ⟨_, g1, g2⟩)
          have := g3; rw [idx_in m] at this; have := idx_lt this; simpa [names] using this
        have nei : i' ≠ i := fun e => by
          subst e; have q1 := idx_get g3; have q2 := idx_get hi; rw [q1] at q2
          exact hdis u hu (by rw [Option.some.inj q2]; exact List.mem_cons_self ..)
        have c := kq.stack (σ.sp.toNat + i') (by omega) (by omega)
        rw [g4] at c
        obtain ⟨a'', c1, c2⟩ := c _ g5
        refine ⟨a'', d', q', i', g1, g2, g3, ?_, c2⟩
        show (if slot (τ.sp.toNat + i') = slot (τ.sp.toNat + i) then _ else _) = _
        rw [if_neg (ne _ (by omega) nei), show τ.sp.toNat = σ.sp.toNat by omega]; exact c1
    · refine g j3 y3 W3 υ (by omega) hy3 O3 k3 hm3 fun x h => hc3 x ?_
      rcases h with h | h
      · rcases List.mem_cons.1 h with rfl | h
        · exact .inr (by simp)
        · exact .inl h
      · exact .inr (by simp only [List.map_cons, List.mem_cons]; exact .inr h)

/-! ### Tying them together -/

/-- Field p of `x`, which captured `c`, another function of the group, now has it. -/
def Fld (env2 : List String) (τ : Spec) (heap : BitVec 18 → Cell) (x : String) (p : Nat) (c : String) : Prop :=
  ∃ i j a a', stackIdx env2 x = some i ∧ stackIdx env2 c = some j ∧ τ.stack (slot (τ.sp.toNat + i)) = .block a ∧ τ.stack (slot (τ.sp.toNat + j)) = .block a' ∧ heap (cellAt a (2 + p)) = .val (.block a')

/-- `made`: every closure of the group is there. -/
structure Group (Γ : Ctx) (ρ : Locals) (bs : Defs) (env2 : List String) (t : Nat) (made : List (String × List String)) (W : World) (τ : Spec) : Prop where
  all : ∀ z, z ∈ made → ∃ a, Made Γ ρ bs env2 t W τ z.1 z.2 a
  cover : ∀ x, x ∈ names bs → ∃ caps, (x, caps) ∈ made
  ne : "" ∉ names bs
  low : ∀ x i, x ∈ names bs → stackIdx env2 x = some i → τ.sp.toNat + i < 2 ^ 15 - 1

/-- The stack and the registers that matter are as in `τ`. -/
structure Same (τ υ : Spec) : Prop where
  sp : υ.sp = τ.sp
  env : υ.env = τ.env
  extra : υ.extra = τ.extra
  stack : ∀ i, τ.sp.toNat ≤ i → i < 2 ^ 15 → υ.stack (slot i) = τ.stack (slot i)
  trap : υ.trap = τ.trap

section tie
variable {Γ : Ctx} {ρ : Locals} {bs : Defs} {env2 : List String} {tk : Nat} {made : List (String × List String)}

/-- What has been tied stays so. -/
def Stays (env2 : List String) (bs : Defs) (made : List (String × List String)) (τ : Spec) (h h' : BitVec 18 → Cell) : Prop :=
  ∀ x caps p c, (x, caps) ∈ made → caps[p]? = some c → c ∈ names bs → Fld env2 τ h x p c → Fld env2 τ h' x p c

theorem patchOne_ok (Gr : Group Γ ρ bs env2 tk made W τ) {x : String} {full : List String} (hm : (x, full) ∈ made) :
    ∀ {caps pre : List String} {s t : St}, patchOne env2 (names bs) x caps pre.length s = some t → full = pre ++ caps → WF s → AgreeH F t s.fz t.fz →
    ∀ {σ y : Spec} {k : Nat}, At s y σ → Ok F W μ σ → Same τ σ →
    (∀ j y υ, k ≤ j → At t y υ → Ok F W μ υ → Same τ υ → Stays env2 bs made τ σ.heap υ.heap → (∀ p c, pre.length ≤ p → full[p]? = some c → c ∈ names bs → Fld env2 τ υ.heap x p c) → Must F P j y) →
    Must F P k y := by
  intro caps
  induction caps with
  | nil =>
    intro pre s t h e w ag σ y k hy O S g; cases h
    refine g k y σ (Nat.le_refl _) hy O S (fun _ _ _ _ _ _ _ h => h) fun p c hp hc _ => ?_
    have := (List.getElem?_eq_some_iff.mp hc).1; rw [e] at this; simp at this; omega
  | cons c r ih =>
    intro pre s t h e w ag σ y k hy O S g
    have e' : full = (pre ++ [c]) ++ r := by rw [e]; simp
    have hl : (pre ++ [c]).length = pre.length + 1 := by simp
    simp only [patchOne] at h
    by_cases hc : c ∈ names bs
    case neg =>
      rw [if_neg hc] at h
      refine ih (pre := pre ++ [c]) (by rw [hl]; exact h) e' w ag hy O S fun j y υ hj hy O S st fl => g j y υ hj hy O S st fun p c' hp h1 h2 => ?_
      by_cases q : p = pre.length
      · subst q; rw [e, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at h1; cases h1; exact absurd h2 hc
      · exact fl p c' (by omega) h1 h2
    rw [if_pos hc] at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨i, hi, j, hj, h⟩ := h
    have x1 := acc_ext w i
    have x2 := (push_ext x1.wf).1
    have x3 := acc_ext x2.wf j
    obtain ⟨n, A, code⟩ := field_adds x3.wf (.inr ⟨rfl, rfl⟩) (2 + pre.length)
    have x4 := (patchOne_ext h A.ext.wf).1
    -- where the two closures are
    obtain ⟨a, d, q, ix, d1, d2, d3, d4, d5⟩ := Gr.all _ hm
    simp only at d2 d3 d5
    have hxn : x ∈ names bs := List.mem_map.2 ⟨d, d1, d2⟩
    obtain ⟨capc, hcm⟩ := Gr.cover c hc
    obtain ⟨a', d', q', ic, c1, c2, c3, c4, c5⟩ := Gr.all _ hcm
    simp only at c2 c3 c5
    rw [hi] at c3; cases c3
    have lx := Gr.low x ix hxn d3
    have lc := Gr.low c i hc hi
    have hx0 : x ≠ "" := by rintro rfl; exact Gr.ne hxn
    have hj' : j = ix + 1 := by
      simp only [stackIdx, if_neg (fun e : "" = x => hx0 e.symm)] at hj
      rw [d3] at hj; cases hj; rfl
    subst hj'
    have hs : σ.sp.toNat = τ.sp.toNat := congrArg BitVec.toNat S.sp
    refine Must.acc w i _ rfl (ag.left (x2.trans (x3.trans (A.ext.trans x4)))) hy fun j1 y1 hj1 hy1 => ?_
    rw [hs, S.stack _ (by omega) (by omega), c4] at hy1
    have ga : G F W σ (.block a') := by
      have := O.stk (i := τ.sp.toNat + i) (by rw [hs]; omega) lc
      rw [show BitVec.ofNat 15 (τ.sp.toNat + i) = slot (τ.sp.toNat + i) from rfl, S.stack _ (by omega) (by omega), c4] at this; exact this
    refine Must.push x1.wf (x3.trans (A.ext.trans x4)) (ag.right x1.le) hy1 fun j2 y2 hj2 rm hy2 => ?_
    have rm : 256 ≤ σ.sp.toNat := rm
    have p0 : 0 < σ.sp.toNat := by omega
    have hsp : ({ σ with accu := .block a' } : Spec).push.sp.toNat = σ.sp.toNat - 1 := sub_one' p0
    refine Must.acc x2.wf (ix + 1) _ rfl (((ag.right x1.le).right x2.le).left (A.ext.trans x4)) hy2 fun j3 y3 hj3 hy3 => ?_
    rw [hsp, show σ.sp.toNat - 1 + (ix + 1) = σ.sp.toNat + ix by omega, push_old (σ := { σ with accu := .block a' }) p0 (by show σ.sp.toNat ≤ _; omega) (by rw [hs]; omega)] at hy3
    rw [show ({ σ with accu := .block a' } : Spec).stack (slot (σ.sp.toNat + ix)) = .block a by show σ.stack _ = _; rw [hs, S.stack _ (by omega) (by omega), d4]] at hy3
    refine Must.adds A x3.wf (by simp) ((((ag.right x1.le).right x2.le).right x3.le).left x4) hy3 fun j4 hj4 rm4 ax => ?_
    -- the write
    obtain ⟨m1, m2, m3⟩ := O.mem a _ d5
    obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8⟩ := m3
    have hp : full[pre.length]? = some c := by rw [e, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
    have hpl := (List.getElem?_eq_some_iff.mp hp).1
    obtain ⟨old, o1, _⟩ := n8 _ _ hp
    generalize hs3 : (((((s.emit 8).emit i).emit 9).emit 8).emit ((ix + 1 : Nat) : Int)) = s3 at *
    have hpos : (F.get s3.cp = some (word (77 : Nat)) ∧ F.get (s3.cp + 1) = some (word (2 + pre.length : Nat)) ∧ n = 2) ∨
        (2 + pre.length ≤ 3 ∧ F.get s3.cp = some (word (73 + (2 + pre.length) : Nat)) ∧ n = 1) := by
      rcases code with ⟨k1, k2, k3⟩ | ⟨k1, k2, k3⟩
      · exact .inl ⟨by rw [ax _ (Nat.le_refl _) (by omega), k1], by rw [ax _ (by omega) (by omega), k2], k3⟩
      · exact .inr ⟨k1, by rw [ax _ (Nat.le_refl _) (by omega), k2], k3⟩
    have st := setfield_step (σ := { ({ σ with accu := .block a' } : Spec).push with accu := .block a }) (i := 2 + pre.length) hpos rfl o1
    have top : ({ σ with accu := .block a' } : Spec).push.stack ({ σ with accu := .block a' } : Spec).push.sp = .block a' := by
      have := push_top (σ := { σ with accu := .block a' }); rwa [slot_of] at this
    rw [show ({ ({ σ with accu := .block a' } : Spec).push with accu := .block a } : Spec).stack ({ ({ σ with accu := .block a' } : Spec).push with accu := .block a } : Spec).sp = .block a' from top] at st
    have back : σ.sp - 1 + 1 = σ.sp := BitVec.sub_add_cancel ..
    refine .step st ?_
    generalize hυ : ({ ({ σ with accu := .block a' } : Spec).push with accu := .int 0, sp := σ.sp - 1 + 1, heap := lay σ.heap (a + 1 + BitVec.ofNat 18 (2 + pre.length)) 1 fun _ => .val (.block a') } : Spec) = υ
    have u1 : υ.sp = σ.sp := by rw [← hυ]; exact back
    have u2 : υ.heap = lay σ.heap (cellAt a (2 + pre.length)) 1 fun _ => .val (.block a') := by rw [← hυ]; rfl
    have u3 : ∀ i, σ.sp.toNat ≤ i → i < 2 ^ 15 → υ.stack (slot i) = σ.stack (slot i) := fun i h h' => by rw [← hυ]; exact push_old (σ := { σ with accu := .block a' }) p0 h h'
    have val : ∀ z, υ.heap z = if z = cellAt a (2 + pre.length) then .val (.block a') else σ.heap z := by
      intro z; rw [u2]; unfold lay
      by_cases e : z = cellAt a (2 + pre.length)
      · subst e; simp
      · rw [if_neg, if_neg e]
        intro q
        have q0 : (z - cellAt a (2 + pre.length)).toNat = 0 := by omega
        have : z - cellAt a (2 + pre.length) = 0 := BitVec.eq_of_toNat_eq (by simpa using q0)
        exact e (by have := congrArg (· + cellAt a (2 + pre.length)) this; simpa [BitVec.sub_add_cancel] using this)
    have cne : ∀ j, j < bsize σ a.toNat → j ≠ 2 + pre.length → cellAt a j ≠ cellAt a (2 + pre.length) := fun j h h' e => h' (O.cell_ne m1 m1 h (by omega) e).2
    have O' : Ok F W μ υ := by
      refine write_ok (τ := υ) O (a := a) (i := 2 + pre.length) (y := .block a') m1 m2.1 (by omega) o1 ga u2 (by rw [← hυ]; rfl) (by rw [← hυ]; rfl) (by rw [← hυ]; rfl) (by rw [← hυ]; exact G.int 0)
        (by rw [← hυ]; exact O.env) (fun i h h' => ?_) rfl rfl (fun _ _ _ _ _ => rfl) fun b o hb _ hh => ?_
      · rw [u1] at h; rw [show BitVec.ofNat 15 i = slot i from rfl, u3 i h (by omega)]; exact O.stk h h'
      · by_cases ne : b = a
        · subst ne; rw [d5] at hb; cases hb
          refine ⟨n1, ?_, n3, n4, n5, n6, n7, fun j z hz => ?_⟩
          · rw [val, if_neg (cne 0 (by omega) (by omega))]; exact n2
          · by_cases q : j = pre.length
            · subst q; rw [hp] at hz; cases hz
              exact ⟨_, by rw [val, if_pos rfl], fun h => h.elim (fun h => by cases h) fun h => absurd hc h⟩
            · obtain ⟨w, w1, w2⟩ := n8 j z hz
              have := (List.getElem?_eq_some_iff.mp hz).1
              exact ⟨w, by rw [val, if_neg (cne _ (by omega) (by omega))]; exact w1, w2⟩
        · exact hh ne
    have S' : Same τ υ := ⟨u1.trans S.sp, by rw [← hυ]; exact S.env, by rw [← hυ]; exact S.extra, fun i h h' => by rw [u3 i (by rw [hs]; exact h) h', S.stack i h h'], by rw [← hυ]; exact S.trap⟩
    have stays : Stays env2 bs made τ σ.heap υ.heap := by
      intro x' caps' p' c' hm' hp' hc' ⟨i1, i2, b1, b2, f1, f2, f3, f4, f5⟩
      refine ⟨i1, i2, b1, b2, f1, f2, f3, f4, ?_⟩
      rw [val]; split
      · next e =>
        obtain ⟨b1', _, _, i1', _, _, g3, g4, g5⟩ := Gr.all _ hm'
        simp only at g3 g5
        rw [f1] at g3; cases g3; rw [f3] at g4; cases g4
        obtain ⟨r1, _, r3⟩ := O.mem b1 _ g5
        have := (List.getElem?_eq_some_iff.mp hp').1
        obtain ⟨e1, e2⟩ := O.cell_ne r1 m1 (by rw [r3.1]; omega) (by omega) e
        subst e1; rw [d5] at g5
        have g6 := (Obj.clo.inj (Option.some.inj g5)).2.2.1; subst g6
        have : p' = pre.length := by omega
        subst this; rw [hp] at hp'; cases hp'
        rw [hi] at f2; cases f2; rw [c4] at f4; cases f4; rfl
      · exact f5
    have here : Fld env2 τ υ.heap x pre.length c := ⟨ix, i, a, a', d3, hi, d4, c4, by rw [val, if_pos rfl]⟩
    have hat : At ((s3.emit 77).emit ((2 + pre.length : Nat) : Int)) (υ.at _) υ := A.at.2 ⟨rfl, by show 256 ≤ υ.sp.toNat; rw [u1]; exact rm⟩
    rw [A.cp] at hat
    have := ih (pre := pre ++ [c]) (by rw [hl]; exact h) e' A.ext.wf (((ag.right x1.le).right x2.le).right x3.le |>.right A.ext.le) (k := j4 + 1) hat O' S' fun j y υ' hj hy O S st fl =>
      g j y υ' (by omega) hy O S (fun x caps p c m1 m2 m3 m4 => st x caps p c m1 m2 m3 (stays x caps p c m1 m2 m3 m4)) fun p c' hp' h1 h2 => by
        by_cases q : p = pre.length
        · subst q; rw [hp] at h1; cases h1; exact st x full _ c hm hp hc here
        · exact fl p c' (by omega) h1 h2
    rw [← hυ] at this; exact this

theorem patchAll_ok (Gr : Group Γ ρ bs env2 tk made W τ) : ∀ {l : List (String × List String)} {s t : St}, patchAll env2 (names bs) l s = some t → (∀ z, z ∈ l → z ∈ made) → WF s → AgreeH F t s.fz t.fz →
    ∀ {σ y : Spec} {k : Nat}, At s y σ → Ok F W μ σ → Same τ σ →
    (∀ j y υ, k ≤ j → At t y υ → Ok F W μ υ → Same τ υ → Stays env2 bs made τ σ.heap υ.heap → (∀ x caps p c, (x, caps) ∈ l → caps[p]? = some c → c ∈ names bs → Fld env2 τ υ.heap x p c) → Must F P j y) →
    Must F P k y := by
  intro l
  induction l with
  | nil => intro s t h _ w ag σ y k hy O S g; cases h; exact g k y σ (Nat.le_refl _) hy O S (fun _ _ _ _ _ _ _ h => h) fun _ _ _ _ h => by cases h
  | cons d r ih =>
    intro s t h hsub w ag σ y k hy O S g
    obtain ⟨x, caps⟩ := d
    simp only [patchAll, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨s1, h1, h2⟩ := h
    have x1 := patchOne_ext h1 w
    have x2 := patchAll_ext h2 x1.1.wf
    refine patchOne_ok Gr (hsub _ (List.mem_cons_self ..)) (pre := []) h1 rfl w (ag.left x2.1) hy O S fun j1 y1 υ1 hj1 hy1 O1 S1 st1 fl1 => ?_
    refine ih h2 (fun z hz => hsub z (List.mem_cons_of_mem _ hz)) x1.1.wf (ag.right x1.1.le) hy1 O1 S1 fun j2 y2 υ2 hj2 hy2 O2 S2 st2 fl2 => ?_
    refine g j2 y2 υ2 (by omega) hy2 O2 S2 (fun x caps p c m1 m2 m3 m4 => st2 x caps p c m1 m2 m3 (st1 x caps p c m1 m2 m3 m4)) fun x' caps' p c hm h1 h2 => ?_
    rcases List.mem_cons.1 hm with e | hm
    · cases e; exact st2 x caps p c (hsub _ (List.mem_cons_self ..)) h1 h2 (fl1 p c (Nat.zero_le _) h1 h2)
    · exact fl2 x' caps' p c hm h1 h2

/-! ### Ready -/

theorem fresh_mark (W : World) : ∃ t, ∀ (a : BitVec 18) c q caps, W.obj a ≠ some (.clo c q caps (some t)) := by
  have : ∀ n : Nat, ∃ T, ∀ (a : BitVec 18) c q caps t, a.toNat < n → W.obj a = some (.clo c q caps (some t)) → t < T := by
    intro n
    induction n with
    | zero => exact ⟨0, fun a _ _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
    | succ n ih =>
      obtain ⟨T, h⟩ := ih
      by_cases e : ∃ (a : BitVec 18) (c : Fn) (q : Nat) (caps : List String) (t : Nat), a.toNat = n ∧ W.obj a = some (.clo c q caps (some t))
      · obtain ⟨a, c, q, caps, t, e1, e2⟩ := e
        refine ⟨max T (t + 1), fun a' c' q' caps' t' h1 h2 => ?_⟩
        by_cases g : a'.toNat = n
        · have : a' = a := BitVec.eq_of_toNat_eq (by omega)
          subst this; rw [e2] at h2; cases h2; omega
        · have := h a' c' q' caps' t' (by omega) h2; omega
      · exact ⟨T, fun a' c' q' caps' t' h1 h2 => h a' c' q' caps' t' (by
          have : a'.toNat ≠ n := fun g => e ⟨a', c', q', caps', t', g, h2⟩
          omega) h2⟩
  obtain ⟨T, h⟩ := this (2 ^ 18)
  exact ⟨T, fun a c q caps e => Nat.lt_irrefl _ (h a c q caps T a.isLt e)⟩

/-- The closures with mark `t` at the addresses `A` are ready. -/
noncomputable def World.ready (W : World) (t : Nat) (A : BitVec 18 → Prop) : World where
  B := W.B
  obj := fun a => match W.obj a with
    | some (.clo c q caps (some t')) => by classical exact if t' = t ∧ A a then some (.clo c q caps none) else some (.clo c q caps (some t'))
    | o => o

theorem ready_same {t : Nat} {A : BitVec 18 → Prop} {a : BitVec 18} {o : Obj} (h : W.obj a = some o) (n : ∀ c q caps, o ≠ .clo c q caps (some t)) : (W.ready t A).obj a = some o := by
  simp only [World.ready, h]
  cases o with
  | cell l _ => rfl
  | pap c as q caps => rfl
  | data _ _ => rfl
  | exn _ => rfl
  | str _ => rfl
  | bytes _ _ => rfl
  | clo c q caps tie =>
    cases tie with
    | none => rfl
    | some t' => simp only; rw [if_neg]; rintro ⟨rfl, _⟩; exact n c q caps rfl
theorem ready_new {t : Nat} {A : BitVec 18 → Prop} {a : BitVec 18} {c : Fn} {q : Nat} {caps : List String} (h : W.obj a = some (.clo c q caps (some t))) (g : A a) :
    (W.ready t A).obj a = some (.clo c q caps none) := by
  simp only [World.ready, h]; rw [if_pos ⟨rfl, g⟩]
theorem ready_back {t : Nat} {A : BitVec 18 → Prop} {a : BitVec 18} {o : Obj} (h : (W.ready t A).obj a = some o) :
    W.obj a = some o ∨ (A a ∧ ∃ c q caps, W.obj a = some (.clo c q caps (some t)) ∧ o = .clo c q caps none) := by
  simp only [World.ready] at h
  split at h
  · next c q caps t' e =>
    split at h
    · next g => obtain ⟨rfl, g⟩ := g; cases h; exact .inr ⟨g, c, q, caps, e, rfl⟩
    · exact .inl (e.trans h)
  · exact .inl h

theorem ready_vr {t : Nat} {A : BitVec 18 → Prop} {v : Val} {y : Value} (h : VR W v y) : VR (W.ready t A) v y := by
  cases v with
  | int n => exact h
  | bool b => exact h
  | ref l => obtain ⟨a, e, h⟩ := h; exact ⟨a, e, ready_same h fun _ _ _ g => by cases g⟩
  | clo Γ ps b ρ grp => obtain ⟨a, q, caps, e, h⟩ := h; exact ⟨a, q, caps, e, ready_same h fun _ _ _ g => by cases g⟩
  | pap Γ ps b ρ grp args => obtain ⟨a, q, caps, e, h⟩ := h; exact ⟨a, q, caps, e, ready_same h fun _ _ _ g => by cases g⟩
  | block t vs => obtain ⟨a, e, h⟩ := h; exact ⟨a, e, ready_same h fun _ _ _ g => by cases g⟩
  | exn k => obtain ⟨a, e, h⟩ := h; exact ⟨a, e, ready_same h fun _ _ _ g => by cases g⟩
  | str _ => obtain ⟨a, e, h⟩ := h; exact ⟨a, e, ready_same h fun _ _ _ g => by cases g⟩
  | arr _ _ => obtain ⟨a, e, h⟩ := h; exact ⟨a, e, ready_same h fun _ _ _ g => by cases g⟩
  | bytes _ _ => obtain ⟨a, e, h⟩ := h; exact ⟨a, e, ready_same h fun _ _ _ g => by cases g⟩

theorem objOk_ready {t : Nat} {A : BitVec 18 → Prop} {heap : BitVec 18 → Cell} {a : BitVec 18} {m : Nat} {o : Obj} (h : ObjOk F W μ heap a m o) : ObjOk F (W.ready t A) μ heap a m o := by
  cases o with
  | cell l _ => exact ⟨h.1, fun i v hv => by obtain ⟨h1, y, h2, h3⟩ := h.2 i v hv; exact ⟨h1, y, h2, ready_vr h3⟩⟩
  | clo c q caps tie =>
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
    refine ⟨h1, h2, h3, h4, h5, h6, h7, fun j x hx => ?_⟩
    obtain ⟨y, hy, r⟩ := h8 j x hx
    exact ⟨y, hy, fun hr => (r hr).imp fun v hv => ⟨hv.1, ready_vr hv.2⟩⟩
  | pap c args q caps =>
    obtain ⟨h1, h2, h3, h4, ⟨b, h5, h6⟩, h7⟩ := h
    exact ⟨h1, h2, h3, h4, ⟨b, h5, ready_same h6 fun _ _ _ g => by cases g⟩, fun j v hv => by obtain ⟨y, h1, h2⟩ := h7 j v hv; exact ⟨y, h1, ready_vr h2⟩⟩
  | data i vs => exact ⟨h.1, fun j v hv => by obtain ⟨y, h1, h2⟩ := h.2 j v hv; exact ⟨y, h1, ready_vr h2⟩⟩
  | exn _ => trivial
  | str _ => trivial
  | bytes _ _ => trivial

theorem ready_carry {t : Nat} {A : BitVec 18 → Prop} {x y : Value} (h : Carry W0 x W y) (n : ∀ (a : BitVec 18) c q caps, W0.obj a ≠ some (.clo c q caps (some t))) : Carry W0 x (W.ready t A) y := by
  cases x with
  | int _ => exact h
  | code _ => exact h
  | block a =>
    intro o ho; obtain ⟨a', e, h'⟩ := h o ho
    exact ⟨a', e, ready_same h' fun c q caps g => n a c q caps (g ▸ ho)⟩

theorem group_in {bs : Defs} {Γ : Ctx} {ρ R : Locals} (nd : (names bs).Nodup) {d : String × List String × Expr} (hd : d ∈ bs) :
    (group Γ ρ bs ++ R).lookup d.1 = some (fnOf Γ ρ bs d).val := by
  unfold group
  have : ∀ l : Defs, (names l).Nodup → d ∈ l → ((l.map fun e => (e.1, Val.clo Γ e.2.1 e.2.2 ρ bs)) ++ R).lookup d.1 = some (fnOf Γ ρ bs d).val := by
    intro l
    induction l with
    | nil => intro _ h; cases h
    | cons e r ih =>
      intro nd h
      simp only [names, List.map_cons, List.nodup_cons] at nd
      rcases List.mem_cons.1 h with rfl | h
      · simp [List.lookup, fnOf, Fn.val]
      · have : (d.1 == e.1) = false := by simp; intro q; exact nd.1 (q ▸ List.mem_map.2 ⟨_, h, rfl⟩)
        simp only [List.map_cons, List.cons_append, List.lookup, this]; exact ih nd.2 h
  exact this bs nd hd

/-- The addresses of the group's closures. -/
def Addr (env2 : List String) (made : List (String × List String)) (τ : Spec) (a : BitVec 18) : Prop :=
  ∃ x caps i, (x, caps) ∈ made ∧ stackIdx env2 x = some i ∧ τ.stack (slot (τ.sp.toNat + i)) = .block a

/-- **The knot is tied**: with all of them in place, each closure is what it should be. -/
theorem tied_ok (nd : (names bs).Nodup) (Gr : Group Γ ρ bs env2 tk made W τ) (O : Ok F W μ σ) (S : Same τ σ)
    (fl : ∀ x caps p c, (x, caps) ∈ made → caps[p]? = some c → c ∈ names bs → Fld env2 τ σ.heap x p c) :
    Ok F (W.ready tk (Addr env2 made τ)) μ σ ∧ ∀ d, d ∈ bs → ∃ i, stackIdx env2 d.1 = some i ∧ VR (W.ready tk (Addr env2 made τ)) (fnOf Γ ρ bs d).val (σ.stack (slot (σ.sp.toNat + i))) := by
  have hs : σ.sp.toNat = τ.sp.toNat := congrArg BitVec.toNat S.sp
  -- the closure of a name
  have clo : ∀ d, d ∈ bs → ∃ i a q caps, stackIdx env2 d.1 = some i ∧ τ.stack (slot (τ.sp.toNat + i)) = .block a ∧ (W.ready tk (Addr env2 made τ)).obj a = some (.clo (fnOf Γ ρ bs d) q caps none) := by
    intro d hd
    obtain ⟨caps, hm⟩ := Gr.cover d.1 (List.mem_map.2 ⟨d, hd, rfl⟩)
    obtain ⟨a, d', q, i, h1, h2, h3, h4, h5⟩ := Gr.all _ hm
    have : d' = d := by
      have e1 := group_in (Γ := Γ) (ρ := ρ) (R := []) nd h1
      have key : ∀ l : Defs, (names l).Nodup → d' ∈ l → d ∈ l → d' = d := by
        intro l
        induction l with
        | nil => intro _ h; cases h
        | cons e r ih =>
          intro nd h h'
          simp only [names, List.map_cons, List.nodup_cons] at nd
          rcases List.mem_cons.1 h with rfl | u1 <;> rcases List.mem_cons.1 h' with rfl | u2
          · rfl
          · exact absurd (show d'.1 ∈ List.map (·.1) r from List.mem_map.2 ⟨d, u2, h2.symm⟩) nd.1
          · exact absurd (show d.1 ∈ List.map (·.1) r from List.mem_map.2 ⟨d', u1, h2⟩) nd.1
          · exact ih nd.2 u1 u2
      exact key bs nd h1 hd
    subst this
    exact ⟨i, a, q, caps, h3, h4, ready_new h5 ⟨_, caps, i, hm, h3, h4⟩⟩
  refine ⟨{ fit := O.fit, snd := O.snd, mem' := ?_, inj' := ?_, fresh' := ?_, globs := ?_, exn := ?_, exn1 := ?_, exns := fun k hk => ready_vr (O.exns k hk), strs := fun a s h => ?_, byt := fun a l n h => ?_, bound := ready_vr O.bound }, fun d hd => ?_⟩
  · intro a o h nx
    rcases ready_back h with h | ⟨⟨x, caps, i, hm, hi, ha⟩, c, q, caps', hw, rfl⟩
    · obtain ⟨h1, h2, h3⟩ := O.mem a o h nx; exact ⟨h1, h2, objOk_ready h3⟩
    · obtain ⟨h1, h2, h3⟩ := O.mem a _ hw
      obtain ⟨a1, d, q1, i1, g1, g2, g3, g4, g5⟩ := Gr.all _ hm
      simp only at g3; rw [hi] at g3; cases g3; rw [ha] at g4; cases g4
      rw [hw] at g5
      obtain ⟨e1, e2, e3, _⟩ := Obj.clo.inj (Option.some.inj g5)
      simp only at e3; subst e1; subst e3
      obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8⟩ := h3
      refine ⟨h1, ⟨h2.1, fun _ _ g => by cases g⟩, k1, k2, k3, k4, k5, k6, k7, fun j z hz => ?_⟩
      obtain ⟨y, hy, r⟩ := k8 j z hz
      refine ⟨y, hy, fun _ => ?_⟩
      by_cases m : z ∈ names bs
      · obtain ⟨d', hd', e⟩ := List.mem_map.1 m
        obtain ⟨i2, j2, a2, a3, f1, f2, f3, f4, f5⟩ := fl x caps' j z hm hz m
        rw [hi] at f1; cases f1; rw [ha] at f3; cases f3
        rw [hy] at f5; cases f5
        obtain ⟨i3, a4, q4, caps4, c1, c2, c3⟩ := clo d' hd'
        rw [e, f2] at c1; cases c1; rw [f4] at c2; cases c2
        refine ⟨(fnOf Γ ρ bs d').val, ?_, a3, q4, caps4, rfl, c3⟩
        rw [← e]; exact group_in nd hd'
      · obtain ⟨v, v1, v2⟩ := r (.inr m); exact ⟨v, v1, ready_vr v2⟩
  · intro a a' o o' l h1 h2 n1 n2
    refine O.inj' a a' o o' l ?_ ?_ n1 n2
    · rcases ready_back h1 with h | ⟨_, _, _, _, _, h⟩
      · exact h
      · subst h; cases n1
    · rcases ready_back h2 with h | ⟨_, _, _, _, _, h⟩
      · exact h
      · subst h; cases n2
  · intro a o l h n
    rcases ready_back h with h | ⟨_, _, _, _, _, h⟩
    · exact O.fresh' a o l h n
    · subst h; cases n
  · intro k v hv; obtain ⟨h1, h2⟩ := O.globs k v hv; exact ⟨h1, ready_vr h2⟩
  · intro a k h
    rcases ready_back h with h | ⟨_, _, _, _, _, h⟩
    · exact (O.exn a k h).keep (fun _ _ => rfl) fun b _ hb => by simp only [World.ready, hb]
    · cases h
  · intro a a' k h1 h2
    refine O.exn1 a a' k ?_ ?_
    · rcases ready_back h1 with h | ⟨_, _, _, _, _, h⟩
      · exact h
      · cases h
    · rcases ready_back h2 with h | ⟨_, _, _, _, _, h⟩
      · exact h
      · cases h
  · rcases ready_back h with h | ⟨_, _, _, _, _, h⟩
    · exact ⟨(O.strs a s h).at_, (O.strs a s h).place⟩
    · cases h
  · rcases ready_back h with h | ⟨_, _, _, _, _, h⟩
    · exact (O.byt a l n h).world (O.byt a l n h).place
    · cases h
  · obtain ⟨i, a, q, caps, h1, h2, h3⟩ := clo d hd
    refine ⟨i, h1, a, q, caps, ?_, h3⟩
    have := Gr.low d.1 i (List.mem_map.2 ⟨d, hd, rfl⟩) h1
    rw [hs, S.stack _ (by omega) (by omega)]; exact h2

end tie

/-- **`let rec`** is right, if its body is. -/
theorem letrec_ok {ap : Val → List Val → Store → Res} {bs : Defs} {b : Expr} (hb : Correct F ap N b) (ok : okDefs bs) (nd : (names bs).Nodup) (ne : "" ∉ names bs) (hub : ¬ Uses b "") : Correct F ap N (.letrec bs b) := by
  intro Γ cap tl env s t h w ag it W x σ ρ μ k P K hx O E T D
  simp only [comp, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨made, s2⟩, h2, s3, h3, s4, h4, h5⟩ := h; cases h5
  have de := dummies_env bs env s
  rw [de] at h2 h3 h4
  have x1 := (dummies_ext (bs := bs) (env := env) w).1
  have x2 := build_ext h2 x1.wf
  have x3 := (patchAll_ext h3 x2.wf).1
  have x4 := comp_ext b h4 x3.wf
  have x5 := pop_ext x4.wf bs.length
  have e4 := x4.trans x5
  have e3 := x3.trans e4
  have e2 := x2.trans e3
  have hlen := E.len
  have nl : (names bs).reverse.length = bs.length := by simp [names]
  obtain ⟨tk, fr⟩ := fresh_mark W
  simp only [evalE] at D
  refine dummies_ok w (ag.left e2) hx O fun j1 y1 τ1 hj1 hy1 O1 kp1 => ?_
  have a1 := ag.right x1.le; have i1 := it.right x1.le
  refine build_ok (tk := tk) (S := Uses (.letrec bs b)) ok (fun x u n => ⟨.inr u, n⟩) ne E h2 x1.wf (a1.left e3) (i1.left e3) (fun _ h => h) nd (fun z h => by cases h) hy1 O1 kp1 (fun z h => by cases h)
    fun j2 y2 W2 τ hj2 hy2 O2 kp2 hm hc => ?_
  have hsp := kp2.sp
  have Gr : Group Γ ρ bs ((names bs).reverse ++ env) tk made W2 τ := by
    refine ⟨hm, fun x h => ?_, ne, fun x i h e => ?_⟩
    · obtain ⟨z, h1, h2⟩ := List.mem_map.1 (hc x (.inl h)); exact ⟨z.2, h2 ▸ h1⟩
    · rw [idx_in (List.mem_reverse.2 h)] at e; have := idx_lt e; omega
  have a2 := a1.right x2.le
  refine patchAll_ok Gr h3 (fun _ h => h) x2.wf (a2.left e4) hy2 O2 ⟨rfl, rfl, rfl, fun _ _ _ => rfl, rfl⟩ fun j3 y3 υ hj3 hy3 O3 S3 _ fl => ?_
  obtain ⟨O4, hv⟩ := tied_ok nd Gr O3 S3 fl
  generalize hW : W2.ready tk (Addr ((names bs).reverse ++ env) made τ) = W4 at O4 hv
  have hs3 : υ.sp.toNat = τ.sp.toNat := congrArg BitVec.toNat S3.sp
  have kp4 : Kept bs.length W σ W4 υ := by
    refine ⟨by omega, S3.extra.trans kp2.extra, ?_, fun i h1 h2 => ?_, S3.trap.trans kp2.trap⟩
    · rw [S3.env, ← hW]; exact ready_carry kp2.env fr
    · rw [S3.stack i (by omega) (by omega), ← hW]; exact ready_carry (kp2.stack i h1 h2) fr
  have E4 : EnvOk W4 υ ((names bs).reverse ++ env) cap (group Γ ρ bs ++ ρ) (Uses b) := by
    have E5 : EnvOk W4 υ ((names bs).reverse ++ env) cap ρ (fun x => Uses (.letrec bs b) x ∧ x ∉ names bs) := by
      refine EnvOk.rename (S := Uses (.letrec bs b)) ?_ fun x h => ⟨h.1, fun m => h.2 (List.mem_reverse.1 m)⟩
      rw [nl]; exact E.kept kp4
    refine ⟨E5.len, fun x i u hx e => ?_, fun x u hx e hc => ?_, fun x u hx e hc => ?_⟩
    · by_cases m : x ∈ names bs
      · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 m
        obtain ⟨i', e1, r⟩ := hv d hd
        rw [e] at e1; cases e1
        exact ⟨_, group_in nd hd, r⟩
      · obtain ⟨v, v1, v2⟩ := E5.loc x i ⟨⟨.inl u, m⟩, m⟩ hx e; exact ⟨v, (group_out m).trans v1, v2⟩
    · have m : x ∉ names bs := fun m => e (List.mem_append_left _ (List.mem_reverse.2 m))
      obtain ⟨c, q, a, v, v1, v2, v3, v4⟩ := E5.capt x ⟨⟨.inl u, m⟩, m⟩ hx e hc; exact ⟨c, q, a, v, v1, v2, (group_out m).trans v3, v4⟩
    · have m : x ∉ names bs := fun m => e (List.mem_append_left _ (List.mem_reverse.2 m))
      exact (group_out m).trans (E5.out x ⟨⟨.inl u, m⟩, m⟩ hx e hc)
  have a3 := a2.right x3.le
  refine hb Γ cap tl _ s3 s4 h4 x3.wf (a3.left x5) (((i1.right x2.le).right x3.le).left x5) W4 y3 υ _ μ j3 P K hy3 O4 E4 ((T.kept kp4).names (by simp [names])) ?_
  have D := D.later (k' := j3) (by omega)
  revert D
  generalize evalE ap N Γ b (group Γ ρ bs ++ ρ) μ = r
  intro D
  have D : Ends F P N (Fin F tl K ((s4.emit 19).emit bs.length) W σ) j3 (r.bind .val) := by cases r <;> exact D
  refine D.bind fun v μ' j4 y4 hj4 hy4 D => ?_
  rcases hy4 with ⟨W5, ω, hy4, rv, kq, O5⟩ | h
  · refine Must.pop x4.wf bs.length _ rfl (a3.right x4.le) hy4 fun j5 y5 hj5 hy5 => ?_
    have hs5 := kq.sp
    have hadd : (ω.sp + BitVec.ofNat 15 bs.length).toNat = ω.sp.toNat + bs.length := add_nat (by omega)
    exact D j5 y5 hj5 (.inl ⟨W5, _, hy5, rv, Kept.pop (m := 0) (n := bs.length) (by have := kp4.trans kq; rwa [Nat.add_comm] at this) hadd rfl rfl rfl, O5.up O5.accu (by omega)⟩)
  · exact D j4 y4 (Nat.le_refl _) (.inr h)

end Ml
