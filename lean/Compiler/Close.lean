import Compiler.Calls
/- Making a closure: what it captures, and the block. -/
namespace Ml
open Vm St
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option autoImplicit false
attribute [local irreducible] St.emit

variable {F : Mem} {σ τ υ : Spec} {W W' W0 : World} {μ : Store} {P : Nat → Spec → Prop} {k q N : Nat}

/-! ### free_in finds the names that are used -/

theorem note_mem {bound acc : List String} {x y : String} : x ∈ note bound acc y ↔ x ∈ acc ∨ (x = y ∧ x ∉ bound) := by
  unfold note
  by_cases h : y ∈ bound
  · rw [if_pos h]; exact ⟨.inl, fun g => g.elim id fun g => absurd (g.1 ▸ h) g.2⟩
  · rw [if_neg h]
    by_cases h2 : y ∈ acc
    · rw [if_pos h2]; exact ⟨.inl, fun g => g.elim id fun g => g.1 ▸ h2⟩
    · rw [if_neg h2, List.mem_cons]
      exact ⟨fun g => g.elim (fun e => .inr ⟨e, e ▸ h⟩) .inl, fun g => g.elim .inr fun g => .inl g.1⟩

mutual
theorem vars_app : ∀ (p : Pat) (bound : List String), p.vars bound = p.vars [] ++ bound
  | .wild, _ | .int _, _ | .bool _, _ => by simp [Pat.vars]
  | .var x, _ => by simp [Pat.vars]
  | .tuple ps, _ | .con _ ps, _ => by simp only [Pat.vars]; exact varsAll_app ps _
  | .recd fs, _ => by simp only [Pat.vars]; exact varsRec_app fs _
theorem varsAll_app : ∀ (ps : List Pat) (bound : List String), varsAll ps bound = varsAll ps [] ++ bound
  | [], _ => by simp [varsAll]
  | p :: r, bound => by simp only [varsAll]; rw [varsAll_app r (p.vars bound), varsAll_app r (p.vars []), vars_app p bound, List.append_assoc]
theorem varsRec_app : ∀ (fs : List (String × Pat)) (bound : List String), varsRec fs bound = varsRec fs [] ++ bound
  | [], _ => by simp [varsRec]
  | (_, p) :: r, bound => by simp only [varsRec]; rw [varsRec_app r (p.vars bound), varsRec_app r (p.vars []), vars_app p bound, List.append_assoc]
end
theorem vars_mem {p : Pat} {bound : List String} {x : String} : x ∈ p.vars bound ↔ x ∈ p.vars [] ∨ x ∈ bound := by rw [vars_app, List.mem_append]

mutual
theorem free_mem : ∀ (e : Expr) (bound acc : List String) (x : String), x ∈ freeIn e bound acc ↔ x ∈ acc ∨ (Uses e x ∧ x ∉ bound)
  | .int _, bound, acc, x => by simp [freeIn, Uses]
  | .bool _, bound, acc, x => by simp [freeIn, Uses]
  | .var y, bound, acc, x => by simp only [freeIn, Uses, note_mem]
  | .binop _ a b, bound, acc, x => by simp only [freeIn, Uses, free_mem b, free_mem a]; grind
  | .ite c a b, bound, acc, x => by simp only [freeIn, Uses, free_mem b, free_mem a, free_mem c]; grind
  | .letin y a b, bound, acc, x => by simp only [freeIn, Uses, free_mem b, free_mem a, List.mem_cons]; grind
  | .while c b, bound, acc, x => by simp only [freeIn, Uses, free_mem b, free_mem c]; grind
  | .for y lo hi _ b, bound, acc, x => by simp only [freeIn, Uses, free_mem b, free_mem hi, free_mem lo, List.mem_cons]; grind
  | .field a _, bound, acc, x => by simp only [freeIn, Uses, free_mem a]
  | .setfield a _ v, bound, acc, x => by simp only [freeIn, Uses, free_mem a, free_mem v]; grind
  | .fn ps b, bound, acc, x => by simp only [freeIn, Uses, free_mem b, List.mem_append, List.mem_reverse]; grind
  | .app f args, bound, acc, x => by simp only [freeIn, Uses, freeArgs_mem args, free_mem f]; grind
  | .letrec bs b, bound, acc, x => by simp only [freeIn, Uses, free_mem b, freeDefs_mem bs, List.mem_append]; grind
  | .tuple es, bound, acc, x => by simp only [freeIn, Uses, freeArgs_mem es]
  | .con _ es, bound, acc, x => by simp only [freeIn, Uses, freeArgs_mem es]
  | .record fs, bound, acc, x => by simp only [freeIn, Uses, freeFields_mem fs]
  | .update a fs, bound, acc, x => by simp only [freeIn, Uses, freeFields_mem fs, free_mem a]; grind
  | .match a arms, bound, acc, x => by simp only [freeIn, Uses, freeArms_mem arms, free_mem a]; grind
  | .exn _, bound, acc, x => by simp [freeIn, Uses]
  | .raise a, bound, acc, x => by simp only [freeIn, Uses, free_mem a]
  | .exnIs _ a, bound, acc, x => by simp only [freeIn, Uses, free_mem a]
  | .exnArg a, bound, acc, x => by simp only [freeIn, Uses, free_mem a]
  | .str _, bound, acc, x => by simp [freeIn, Uses]
  | .arr es, bound, acc, x => by simp only [freeIn, Uses, freeArgs_mem es]
  | .prim _ es, bound, acc, x => by simp only [freeIn, Uses, freeArgs_mem es]
  | .tryw a y h, bound, acc, x => by simp only [freeIn, Uses, free_mem h, free_mem a, List.mem_cons]; grind
theorem freeArgs_mem : ∀ (l : List Expr) (bound acc : List String) (x : String), x ∈ freeArgs l bound acc ↔ x ∈ acc ∨ (UsesArgs l x ∧ x ∉ bound)
  | [], bound, acc, x => by simp [freeArgs, UsesArgs]
  | a :: r, bound, acc, x => by simp only [freeArgs, UsesArgs, freeArgs_mem r, free_mem a]; grind
theorem freeDefs_mem : ∀ (l : List (String × List String × Expr)) (bound acc : List String) (x : String), x ∈ freeDefs l bound acc ↔ x ∈ acc ∨ (UsesDefs l x ∧ x ∉ bound)
  | [], bound, acc, x => by simp [freeDefs, UsesDefs]
  | (_, ps, b) :: r, bound, acc, x => by simp only [freeDefs, UsesDefs, freeDefs_mem r, free_mem b, List.mem_append, List.mem_reverse]; grind
theorem freeFields_mem : ∀ (l : List (String × Expr)) (bound acc : List String) (x : String), x ∈ freeFields l bound acc ↔ x ∈ acc ∨ (UsesFields l x ∧ x ∉ bound)
  | [], bound, acc, x => by simp [freeFields, UsesFields]
  | (_, a) :: r, bound, acc, x => by simp only [freeFields, UsesFields, freeFields_mem r, free_mem a]; grind
theorem freeArms_mem : ∀ (l : List (Pat × Option Expr × Expr)) (bound acc : List String) (x : String), x ∈ freeArms l bound acc ↔ x ∈ acc ∨ (UsesArms l x ∧ x ∉ bound)
  | [], bound, acc, x => by simp [freeArms, UsesArms]
  | (p, none, b) :: r, bound, acc, x => by simp only [freeArms, UsesArms, freeArms_mem r, free_mem b, vars_mem (bound := bound)]; grind
  | (p, some g, b) :: r, bound, acc, x => by simp only [freeArms, UsesArms, freeArms_mem r, free_mem b, free_mem g, vars_mem (bound := bound)]; grind
end

mutual
theorem uses_ne : ∀ (e : Expr), e.ok → ¬ Uses e ""
  | .int _, _ => id
  | .bool _, _ => id
  | .var y, h => fun u => h u.symm
  | .binop _ a b, h => by have := uses_ne a h.1; have := uses_ne b h.2; simp only [Uses]; grind
  | .ite c a b, h => by have := uses_ne c h.1; have := uses_ne a h.2.1; have := uses_ne b h.2.2; simp only [Uses]; grind
  | .letin y a b, h => by have := uses_ne a h.1; have := uses_ne b h.2; simp only [Uses]; grind
  | .while c b, h => by have := uses_ne c h.1; have := uses_ne b h.2; simp only [Uses]; grind
  | .for y lo hi _ b, h => by have := uses_ne lo h.1; have := uses_ne hi h.2.1; have := uses_ne b h.2.2; simp only [Uses]; grind
  | .field a _, h => uses_ne a h
  | .setfield a _ v, h => by have := uses_ne a h.1; have := uses_ne v h.2; simp only [Uses]; grind
  | .fn ps b, h => by have := uses_ne b h.1; simp only [Uses]; grind
  | .app f args, h => by have := uses_ne f h.1; have := usesArgs_ne args h.2.1; simp only [Uses]; grind
  | .letrec bs b, h => by have := uses_ne b h.1; have := usesDefs_ne bs h.2.1; simp only [Uses]; grind
  | .tuple es, h => usesArgs_ne es h.1
  | .con _ es, h => usesArgs_ne es h.1
  | .record fs, h => usesFields_ne fs h
  | .update a fs, h => by have := uses_ne a h.1; have := usesFields_ne fs h.2; simp only [Uses]; grind
  | .match a arms, h => by have := uses_ne a h.1; have := usesArms_ne arms h.2; simp only [Uses]; grind
  | .exn _, _ => id
  | .raise a, h => uses_ne a h
  | .exnIs _ a, h => uses_ne a h
  | .exnArg a, h => uses_ne a h
  | .str _, _ => id
  | .arr es, h => usesArgs_ne es h.1
  | .prim _ es, h => usesArgs_ne es h
  | .tryw a _ b, h => by have := uses_ne a h.1; have := uses_ne b h.2.1; simp only [Uses]; grind
theorem usesArgs_ne : ∀ (l : List Expr), okArgs l → ¬ UsesArgs l ""
  | [], _ => id
  | a :: r, h => by have := uses_ne a h.1; have := usesArgs_ne r h.2; simp only [UsesArgs]; grind
theorem usesDefs_ne : ∀ (l : List (String × List String × Expr)), okDefs l → ¬ UsesDefs l ""
  | [], _ => id
  | (_, ps, b) :: r, h => by have := uses_ne b h.1; have := usesDefs_ne r h.2.2.2.2; simp only [UsesDefs]; grind
theorem usesFields_ne : ∀ (l : List (String × Expr)), okFields l → ¬ UsesFields l ""
  | [], _ => id
  | (_, a) :: r, h => by have := uses_ne a h.1; have := usesFields_ne r h.2; simp only [UsesFields]; grind
theorem usesArms_ne : ∀ (l : List (Pat × Option Expr × Expr)), okArms l → ¬ UsesArms l ""
  | [], _ => id
  | (_, none, b) :: r, h => by have := uses_ne b h.1; have := usesArms_ne r h.2; simp only [UsesArms]; grind
  | (_, some g, b) :: r, h => by have := uses_ne g h.1; have := uses_ne b h.2.1; have := usesArms_ne r h.2.2; simp only [UsesArms]; grind
end

theorem captures_mem {cap env ps : List String} {b : Expr} {x : String} (hx : x ≠ "") : x ∈ captures cap env ps b ↔ (Uses b x ∧ x ∉ ps) ∧ (x ∈ env ∨ x ∈ cap) := by
  have so : ∀ l : List String, (stackIdx l x).isSome = true ↔ x ∈ l := fun l => by
    rw [Option.isSome_iff_ne_none, ne_eq, idx_none, Classical.not_not]
  simp only [captures, List.mem_reverse, List.mem_filter, free_mem, List.not_mem_nil, false_or, Bool.or_eq_true, so, hide_mem hx]
theorem captures_ne {cap env ps : List String} {b : Expr} (h : b.ok) : "" ∉ captures cap env ps b := by
  simp only [captures, List.mem_reverse, List.mem_filter, free_mem, List.not_mem_nil, false_or]
  exact fun g => uses_ne b h g.1.1
theorem captures_len {cap env ps : List String} {b : Expr} : (captures cap env ps b).length ≤ (freeIn b (hideDups ps) []).length := by
  simp only [captures, List.length_reverse]; exact List.length_filter_le _ _

/-- A name that is not in the group is found outside it. -/
theorem group_out {Γ : Ctx} {ρ R : Locals} {grp : List (String × List String × Expr)} {x : String} (hx : x ∉ grp.map (·.1)) : (group Γ ρ grp ++ R).lookup x = R.lookup x := by
  unfold group
  have : ∀ l : List (String × List String × Expr), x ∉ l.map (·.1) → ((l.map fun d => (d.1, Val.clo Γ d.2.1 d.2.2 ρ grp)) ++ R).lookup x = R.lookup x := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons d r ih =>
      intro h
      simp only [List.map_cons, List.mem_cons, not_or] at h
      have e : (x == d.1) = false := by simp [h.1]
      simp only [List.map_cons, List.cons_append, List.lookup, e]; exact ih h.2
  exact this grp hx

/-! ### Loading what is captured -/

/-- A name's value `a`, if the name is one whose value is known. -/
def Holds (W : World) (ρ : Locals) (S : String → Prop) (x : String) (a : Value) : Prop := S x → ∃ v, ρ.lookup x = some v ∧ VR W v a

theorem name_ok {Γ : Ctx} {cap env : List String} {S : String → Prop} {ρ : Locals} {z : String} {s t : St} (h : compVar Γ cap env z s = some t) (w : WF s) (ag : AgreeH F t s.fz t.fz)
    {x : Spec} (hx : At s x σ) (O : Ok F W μ σ) (E : EnvOk W σ env cap ρ S) (hz : z ≠ "") (hS : z ∈ env ∨ (S z ∧ z ∈ cap))
    (g : ∀ j y a, k ≤ j → At t y { σ with accu := a } → Holds W ρ S z a → Ok F W μ { σ with accu := a } → Must F P j y) : Must F P k x := by
  by_cases s0 : S z
  · -- a known value
    have : ∃ v, ρ.lookup z = some v := by
      by_cases m : z ∈ env
      · cases hi : stackIdx env z with
        | none => exact absurd m (idx_none.1 hi)
        | some i => obtain ⟨v, l, _⟩ := E.loc z i s0 hz hi; exact ⟨v, l⟩
      · obtain ⟨_, _, _, v, _, _, l, _⟩ := E.capt z s0 hz m (hS.resolve_left m).2; exact ⟨v, l⟩
    obtain ⟨v, l⟩ := this
    exact var_ok h w ag hx O E s0 hz (.inl l) fun j y a hj hy r O => g j y a hj hy (fun _ => ⟨v, l, r⟩) O
  · have m : z ∈ env := hS.resolve_right fun h => s0 h.1
    unfold compVar at h
    cases hi : stackIdx env z with
    | none => exact absurd m (idx_none.1 hi)
    | some i =>
      rw [hi] at h; cases h
      have := idx_lt hi; have := E.len
      exact Must.acc w i _ rfl ag hx fun j y hj hy => g j y _ hj hy (fun h => absurd h s0) (O.set_accu (O.stk (by omega) (by omega)))

theorem pushVars_ok {Γ : Ctx} {cap : List String} {S : String → Prop} {ρ : Locals} : ∀ {l env : List String} {s t : St}, pushVars Γ cap env l s = some t → WF s → AgreeH F t s.fz t.fz →
    ∀ {σ x : Spec} {k : Nat}, At s x σ → Ok F W μ σ → EnvOk W σ env cap ρ S → (∀ z, z ∈ l → z ≠ "" ∧ (z ∈ env ∨ (S z ∧ z ∈ cap))) →
    (∀ j y τ, k ≤ j → At t y τ → Ok F W μ τ → Kept l.length W σ W τ → (∀ i z, l.reverse[i]? = some z → Holds W ρ S z (τ.stack (slot (τ.sp.toNat + i)))) → Must F P j y) → Must F P k x := by
  intro l
  induction l with
  | nil => intro env s t h w ag σ x k hx O E _ g; cases h; exact g k x σ (Nat.le_refl _) hx O (.refl _ _) fun i z h => by simp at h
  | cons z r ih =>
    intro env s t h w ag σ x k hx O E hl g
    simp only [pushVars, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨s1, h1, h2⟩ := h
    have x1 := compVar_ext h1 w
    have x2 := (push_ext x1.1.wf).1
    have x3 := pushVars_ext h2 x2.wf
    have e := x2.trans x3.1
    refine name_ok h1 w (ag.left e) hx O E (hl z (List.mem_cons_self ..)).1 (hl z (List.mem_cons_self ..)).2 fun j y a hj hy r1 O1 => ?_
    refine Must.push x1.1.wf x3.1 (ag.right x1.1.le) hy fun j2 y2 hj2 rm hy2 => ?_
    have p : 0 < σ.sp.toNat := by have rm : 256 ≤ σ.sp.toNat := rm; omega
    have hlen := E.len
    have kp : Kept 1 W σ W ({ σ with accu := a } : Spec).push := by
      have := Kept.push (W := W) (σ := { σ with accu := a }) p; exact ⟨this.sp, this.extra, this.env, this.stack, this.trap⟩
    refine ih h2 x2.wf ((ag.right x1.1.le).right x2.le) hy2 (O1.push p) (E.kept kp) (fun z' h => ?_) fun j3 y3 τ hj3 hy3 O3 kq hv => ?_
    · obtain ⟨a1, a2⟩ := hl z' (List.mem_cons_of_mem _ h)
      exact ⟨a1, a2.imp (fun h => by simp [h]) id⟩
    · refine g j3 y3 τ (by omega) hy3 O3 (by have := kp.trans kq; rwa [Nat.add_comm] at this) fun i z' h => ?_
      have hs1 := kp.sp; have hs2 := kq.sp
      rw [List.reverse_cons] at h
      by_cases c : i < r.length
      · rw [List.getElem?_append_left (by simpa using c)] at h; exact hv i z' h
      · rw [List.getElem?_append_right (by simp; omega)] at h
        have : i - r.reverse.length = 0 := by have := (List.getElem?_eq_some_iff.mp h).1; simp at this ⊢; omega
        rw [this] at h; cases h
        have hi : i = r.length := by simp at this; omega
        intro hs
        obtain ⟨v, l1, l2⟩ := r1 hs
        refine ⟨v, l1, ?_⟩
        have top : ({ σ with accu := a } : Spec).push.stack (slot ({ σ with accu := a } : Spec).push.sp.toNat) = a := push_top
        have := kq.stack _ (Nat.le_refl _) (by omega)
        rw [top] at this
        rw [show τ.sp.toNat + i = ({ σ with accu := a } : Spec).push.sp.toNat by omega]; exact l2.carry this

/-! ### CLOSURE -/

def cloVal (σ : Spec) (q : Nat) : Nat → Value
  | 0 => .code (loc q)
  | 1 => .int 2
  | i + 2 => σ.item i

theorem clos_run {c n q : Nat} (h1 : F.get c = some (word (43 : Nat))) (h2 : F.get (c + 1) = some (word n)) (h3 : F.get (c + 2) = some (word ((q : Int) - (c + 2 : Nat)))) (hn : n < 65500) (pc : σ.pc = loc c) :
    Step F σ (if σ.hp.toNat + (2 + n) + 1 > σ.limit.toNat then .heapFull else
      .next ({ allocd σ (2 + n) closureTag (cloVal σ q) with sp := σ.sp + BitVec.ofNat 15 (n - 1) }.at (c + 3))) := by
  have := step_loc (σ := σ) h1 (op := .closure) rfl
  rw [at_self pc] at this
  refine this.eq ?_
  have e1 : (F.code (σ.pc + 1)).toNat = n := by rw [pc, loc_one, (F.of_get h2).1]; exact word_nat (by omega)
  have e2 : target (σ.pc + 2) (F.code (σ.pc + 2)) = loc q := by rw [pc, loc_two, (F.of_get h3).1, target_loc]
  simp only [exec, e1, e2]
  rw [alloc_val (v := cloVal σ q) (by omega) (fun i => by rcases i with _ | _ | i <;> rfl)]
  have e3 : σ.pc + 3 = loc (c + 3) := by rw [pc, loc_add]; rfl
  have e4 : (allocd σ (2 + n) closureTag (cloVal σ q)).pc + 3 = loc (c + 3) := e3
  simp only [Spec.drop]; rw [e4]; rfl

/-- What a closure stands for: the function, what it captures, and where the values are. -/
structure Making (F : Mem) (W : World) (σ : Spec) (c : Fn) (q : Nat) (caps : List String) (tie : Option Nat) : Prop where
  ps : 0 < c.ps.length ∧ c.ps.length < 256
  ok : c.b.ok
  code : FnCode F c.Γ (hideDups c.ps) c.b caps q
  uses : ∀ x, Uses c.b x → x ∉ c.ps → x ∈ caps ∨ c.outer.lookup x = none
  ne : "" ∉ caps
  len : caps.length < 65500
  vals : ∀ j x, caps[j]? = some x → tie = none ∨ x ∉ c.grp.map (·.1) → ∃ v, c.outer.lookup x = some v ∧ VR W v (σ.item j)

theorem closure_ok' {c0 : Nat} {c : Fn} {caps : List String} {tie : Option Nat} (h1 : F.get c0 = some (word (43 : Nat))) (h2 : F.get (c0 + 1) = some (word caps.length))
    (h3 : F.get (c0 + 2) = some (word ((q : Int) - (c0 + 2 : Nat)))) (M : Making F W σ c q caps tie) (O : Ok F W μ σ) (pc : σ.pc = loc c0) (hl : σ.sp.toNat + (caps.length - 1) < 2 ^ 15)
    (nf : σ.step F.code ≠ .heapFull)
    (g : ∀ j W' a τ, k ≤ j → τ.accu = .block a → W'.obj a = some (.clo c q caps tie) → Ok F W' μ τ → Kept 0 W { σ with sp := σ.sp + BitVec.ofNat 15 (caps.length - 1) } W' τ → Must F P j (τ.at (c0 + 3))) :
    ∃ u, Step F σ (.next u) ∧ Must F P (k + 1) u := by
  have hln := M.len
  have run := clos_run h1 h2 h3 M.len pc
  have room : ¬ σ.hp.toNat + (2 + caps.length) + 1 > σ.limit.toNat := fun h => nf (by rw [run.2, if_pos h])
  rw [if_neg room] at run
  have hlim : σ.limit.toNat < 2 ^ 18 := by have := F.fits; obtain ⟨_, h⟩ := O.fit; omega
  have cell : ∀ i, i < 2 + caps.length → (allocd σ (2 + caps.length) closureTag (cloVal σ q)).heap (cellAt σ.hp i) = .val (cloVal σ q i) :=
    fun i hi => new_cell (by omega) (by omega)
  have O' := alloc_ok O (n := 2 + caps.length) (tag := closureTag) (v := cloVal σ q) (o := .clo c q caps tie) (by omega) (by omega) scanned_clos.1 scanned_clos.2
    (fun i hi => by
      rcases i with _ | _ | i
      · exact G.code _
      · exact G.int _
      · show G F W σ (σ.item i)
        unfold Spec.item; split
        · exact O.accu
        · rw [← slot_sp]; exact O.stk (by omega) (by omega)) ⟨fun l _ h => (by cases h), fun _ _ h => (by cases h), id⟩
    ⟨rfl, cell 0 (by omega), M.ps, M.ok, M.code, M.uses, M.ne, fun j x hx => ⟨_, cell _ (by have := (List.getElem?_eq_some_iff.mp hx).1; omega), fun hr => by
      obtain ⟨v, l1, l2⟩ := M.vals j x hx hr
      refine ⟨v, l1, ?_⟩
      rw [show 2 + j = j + 2 by omega]; exact l2.carry (carry_add O _)⟩⟩
  have hs : (σ.sp + BitVec.ofNat 15 (caps.length - 1)).toNat = σ.sp.toNat + (caps.length - 1) := add_nat hl
  exact ⟨_, run, g (k + 1) (W.add σ.hp (.clo c q caps tie)) σ.hp { allocd σ (2 + caps.length) closureTag (cloVal σ q) with sp := σ.sp + BitVec.ofNat 15 (caps.length - 1) }
    (by omega) rfl (by simp [World.add]) (O'.up O'.accu (by show σ.sp.toNat ≤ _; omega)) ⟨rfl, rfl, carry_add O _, fun i _ _ => carry_add O _, rfl⟩⟩

theorem closure_ok {c0 : Nat} {c : Fn} {caps : List String} {tie : Option Nat} (h1 : F.get c0 = some (word (43 : Nat))) (h2 : F.get (c0 + 1) = some (word caps.length))
    (h3 : F.get (c0 + 2) = some (word ((q : Int) - (c0 + 2 : Nat)))) (M : Making F W σ c q caps tie) (O : Ok F W μ σ) (hl : σ.sp.toNat + (caps.length - 1) < 2 ^ 15)
    (g : ∀ j W' a τ, k ≤ j → τ.accu = .block a → W'.obj a = some (.clo c q caps tie) → Ok F W' μ τ → Kept 0 W { σ with sp := σ.sp + BitVec.ofNat 15 (caps.length - 1) } W' τ → Must F P j (τ.at (c0 + 3))) :
    Must F P k (σ.at c0) := by
  have run := clos_run (σ := σ.at c0) h1 h2 h3 M.len rfl
  by_cases full : (σ.at c0).hp.toNat + (2 + caps.length) + 1 > (σ.at c0).limit.toNat
  · rw [if_pos full] at run
    refine Must.collect (O.at c0) run fun W' σ' O' kp ca pc' nf => ?_
    have hs : σ'.sp.toNat = σ.sp.toNat := kp.sp
    have hs' : σ'.sp = σ.sp := BitVec.eq_of_toNat_eq hs
    have ht : (σ.sp + BitVec.ofNat 15 (caps.length - 1)).toNat = σ.sp.toNat + (caps.length - 1) := add_nat hl
    refine closure_ok' (tie := tie) h1 h2 h3 ⟨M.ps, M.ok, M.code, M.uses, M.ne, M.len, fun j x hx hr => ?_⟩ O' (pc'.trans rfl) (by omega) nf fun j W'' a τ hj e1 e2 e3 e4 => ?_
    · obtain ⟨v, l1, l2⟩ := M.vals j x hx hr
      refine ⟨v, l1, ?_⟩
      have := (List.getElem?_eq_some_iff.mp hx).1
      unfold Spec.item at l2 ⊢
      by_cases c : j = 0
      · rw [if_pos c] at l2 ⊢; exact l2.carry ca
      · rw [if_neg c] at l2 ⊢; rw [hs', ← slot_sp]; rw [← slot_sp] at l2
        exact l2.carry (kp.stack _ (by show σ.sp.toNat ≤ _; omega) (by omega))
    · refine g j W'' a τ hj e1 e2 e3 ⟨?_, e4.extra.trans kp.extra, kp.env.trans e4.env, fun i i1 i2 => (kp.stack i ?_ i2).trans (e4.stack i ?_ i2), e4.trap.trans kp.trap⟩
      · have := e4.sp; rw [← hs']; exact this
      · have i1 : (σ.sp + BitVec.ofNat 15 (caps.length - 1)).toNat ≤ i := i1; show σ.sp.toNat ≤ i; omega
      · show (σ'.sp + BitVec.ofNat 15 (caps.length - 1)).toNat ≤ i; rw [hs']; exact i1
  · obtain ⟨u, st, m⟩ := closure_ok' (σ := σ.at c0) (P := P) (k := k) h1 h2 h3 ⟨M.ps, M.ok, M.code, M.uses, M.ne, M.len, M.vals⟩ (O.at c0) rfl hl (fun h => by rw [run.2, if_neg full] at h; cases h)
      fun j W' a τ h1 h2 h3 h4 h5 => g j W' a τ h1 h2 h3 h4 ⟨h5.sp, h5.extra, h5.env, h5.stack, h5.trap⟩
    exact .step st m

/-- A function's closure is made. -/
theorem compFn_ok {Γ : Ctx} {cap env ps : List String} {b : Expr} {caps : List String} {s t : St} (h : compFn Γ cap env ps b s = some (t, caps)) (w : WF s) (ag : AgreeH F t s.fz t.fz) (it : Items F Γ t s.fz)
    (ok : b.ok ∧ 0 < ps.length ∧ ps.length < 256 ∧ (freeIn b (hideDups ps) []).length < 65000)
    {ρ : Locals} {grp : List (String × List String × Expr)} {tie : Option Nat} {S : String → Prop} (hS : ∀ x, Uses b x → x ∉ ps → S x ∨ x ∈ grp.map (·.1)) (hgS : ∀ x, S x → x ∉ grp.map (·.1))
    (hg : ∀ x, x ∈ grp.map (·.1) → x ∈ env) (hr : tie = none → grp = [])
    {x : Spec} (hx : At s x σ) (O : Ok F W μ σ) (E : EnvOk W σ env cap ρ S)
    (g : ∀ j y W' a τ q, k ≤ j → At t y τ → τ.accu = .block a → W'.obj a = some (.clo ⟨Γ, ps, b, ρ, grp⟩ q caps tie) → Ok F W' μ τ → Kept 0 W σ W' τ → Must F P j y) : Must F P k x := by
  obtain ⟨hc, s1, s2, h1, h2, ht⟩ := compFn_parts h
  have cm : ∀ x, x ∈ caps → x ≠ "" ∧ (Uses b x ∧ x ∉ ps) ∧ (x ∈ env ∨ x ∈ cap) := fun x hx => by
    have ne : x ≠ "" := by rintro rfl; rw [hc] at hx; exact captures_ne ok.1 hx
    exact ⟨ne, by rw [hc] at hx; exact (captures_mem ne).1 hx⟩
  have cl : caps.length < 65500 := by have := captures_len (cap := cap) (env := env) (ps := ps) (b := b); rw [hc]; omega
  have look : ∀ x, x ∉ grp.map (·.1) → (group Γ ρ grp ++ ρ).lookup x = ρ.lookup x := fun x hx => group_out hx
  have x1 := pushVars_ext h1 w
  have x2 : Ext s1 s2 := by
    cases caps with
    | nil => simp only at h2; subst h2; exact Ext.refl x1.1.wf
    | cons f r => exact (compVar_ext h2 x1.1.wf).1
  have x3 := clos_ok x2.wf caps.length (hideDups ps) b caps
  simp only [← ht] at x3
  obtain ⟨x3, tn, tc, tf, same, k1, k2, pe⟩ := x3
  have want : ∀ z, z ∈ caps → z ≠ "" ∧ (z ∈ env ∨ (S z ∧ z ∈ cap)) := fun z hz => by
    obtain ⟨a1, a2, a3⟩ := cm z hz
    refine ⟨a1, ?_⟩
    rcases a3 with a3 | a3
    · exact .inl a3
    · rcases hS z a2.1 a2.2 with h | h
      · exact .inr ⟨h, a3⟩
      · exact .inl (hg z h)
  have le1 := x1.1.le; have le2 := x2.le; have hs2 := x2.wf.le
  -- the last step
  have fin : ∀ j y τ, k ≤ j → At s2 y τ → Ok F W μ τ → Kept (caps.length - 1) W σ W τ → (∀ i z, caps[i]? = some z → Holds W ρ S z (τ.item i)) → Must F P j y := by
    intro j y τ hj hy O2 kp hv
    have hlen := E.len; have hs := kp.sp
    obtain ⟨q, hq1, hq2⟩ := it ⟨s2.cp + 2, hideDups ps, b, caps⟩ (by rw [pe]; exact List.mem_cons_self ..) (by show s.fz ≤ s2.cp + 2; omega)
    have hol : ∀ x, s2.fz ≤ x → x < s2.cp + 2 → ∀ it, it ∈ t.pending → it.pos ≠ x := fun x u1 u2 it hi => by
      rw [pe] at hi
      rcases List.mem_cons.1 hi with rfl | hi
      · show s2.cp + 2 ≠ x; omega
      · have := x2.wf.holes it hi; omega
    refine Must.settle x2.wf hy (fun x u1 u2 => by rw [ag x (by omega) (by omega) (hol x u1 (by omega)), same x u2]) fun j2 hj2 rm => ?_
    refine closure_ok (q := q) (c := ⟨Γ, ps, b, ρ, grp⟩) (caps := caps) (tie := tie) (by rw [ag _ (by omega) (by omega) (hol _ hs2 (by omega)), k1])
      (by rw [ag _ (by omega) (by omega) (hol _ (by omega) (by omega)), k2]) hq1
      ⟨⟨ok.2.1, ok.2.2.1⟩, ok.1, hq2, fun x u1 u2 => ?_, by rw [hc]; exact captures_ne ok.1, cl, fun i x hx hr' => ?_⟩ O2 (by omega) fun j3 W' a υ hj3 e1 e2 e3 e4 => ?_
    · by_cases m : x ∈ env ∨ x ∈ cap
      · left; rw [hc]; exact (captures_mem (by rintro rfl; exact uses_ne b ok.1 u1)).2 ⟨⟨u1, u2⟩, m⟩
      · right
        have m1 : x ∉ env := fun h => m (.inl h)
        have hx : x ∉ grp.map (·.1) := fun h => m1 (hg x h)
        show (group Γ ρ grp ++ ρ).lookup x = none
        rw [look x hx]
        exact E.out x ((hS x u1 u2).resolve_right hx) (by rintro rfl; exact uses_ne b ok.1 u1) m1 fun h => m (.inr h)
    · have hx' : x ∉ grp.map (·.1) := hr'.elim (fun h => by rw [hr h]; simp) id
      obtain ⟨_, a2, _⟩ := cm x (List.mem_of_getElem? hx)
      obtain ⟨v, l1, l2⟩ := hv i x hx ((hS x a2.1 a2.2).resolve_right hx')
      exact ⟨v, (look x hx').trans l1, l2⟩
    · have hsp : (τ.sp + BitVec.ofNat 15 (caps.length - 1)).toNat = σ.sp.toNat := by rw [add_nat (by omega)]; omega
      have kq : Kept 0 W σ W' υ := by
        have := (show Kept (0 + (caps.length - 1)) W σ W τ by rw [Nat.zero_add]; exact kp).pop (υ := { τ with sp := τ.sp + BitVec.ofNat 15 (caps.length - 1) }) (by show (τ.sp + BitVec.ofNat 15 (caps.length - 1)).toNat = _; rw [hsp]; omega) rfl rfl rfl
        exact this.trans e4
      rcases room_or υ with rm' | f
      · exact g j3 _ W' a υ q (by omega) ((at_none tn).2 ⟨by rw [tc], rm'⟩) e1 e2 e3 kq
      · exact .full f
  -- the captured values
  cases caps with
  | nil =>
    simp only at h2; subst h2; cases h1
    exact fin k x σ (Nat.le_refl _) hx O (.refl _ _) fun i z h => by simp at h
  | cons f r =>
    simp only [List.tail_cons] at h1 h2
    refine pushVars_ok h1 w (ag.left (x2.trans x3)) hx O E (fun z hz => want z (by simp at hz; simp [hz])) fun j y τ hj hy O1 kp hv => ?_
    have kp' := kp; simp only [List.length_reverse] at kp'
    have wf0 := want f (List.mem_cons_self ..)
    refine name_ok h2 x1.1.wf ((ag.right x1.1.le).left x3) hy O1 (E.kept kp) wf0.1 (wf0.2.imp (fun h => by simp [h]) id) fun j2 y2 a hj2 hy2 ha O2 => ?_
    refine fin j2 y2 _ (by omega) hy2 O2 ⟨kp'.sp, kp'.extra, kp'.env, kp'.stack, kp'.trap⟩ fun i z hz => ?_
    cases i with
    | zero => cases hz; exact ha
    | succ i =>
      have := hv i z (by simpa using hz)
      show Holds W ρ S z (τ.stack (τ.sp + BitVec.ofNat 15 i)); rw [← slot_sp]; exact this

end Ml
