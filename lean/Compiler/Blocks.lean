import Compiler.Cases
/- Tuples, constructors with arguments, and records: a new block, whose fields are computed one after another, last first. -/
namespace Ml
open Vm St
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option autoImplicit false
attribute [local irreducible] St.emit

variable {F : Mem} {σ τ : Spec} {W W' W0 : World} {σ0 : Spec} {μ : Store} {P : Nat → Spec → Prop} {k N : Nat} {ap : Val → List Val → Store → Res}

/-! ### MAKEBLOCK -/

/-- What a new block stands for: a constructor with its arguments, or a tuple; or a record or an array, which gets the next name. -/
def Fresh (t : Nat) (vs : List Val) (μ μ' : Store) (v : Val) (o : Obj) : Prop :=
  (v = .block t vs ∧ o = .data t vs ∧ μ' = μ) ∨ (v = .ref μ.next ∧ o = .cell μ.next none ∧ μ' = μ.new vs) ∨ (v = .arr μ.next vs.length ∧ o = .cell μ.next (some vs.length) ∧ μ' = μ.new vs)

/-- The code of mkBlock, from `c` to `c'`. -/
def BlockCode (F : Mem) (n tag c c' : Nat) : Prop :=
  (n ≤ 3 ∧ c' = c + 2 ∧ F.get c = some (word (62 + n : Nat)) ∧ F.get (c + 1) = some (word tag)) ∨
  (c' = c + 3 ∧ F.get c = some (word (62 : Nat)) ∧ F.get (c + 1) = some (word n) ∧ F.get (c + 2) = some (word tag))

theorem tag_ok {tag : Nat} (h : tag < 246) : scanned (BitVec.ofNat 8 tag) ∧ BitVec.ofNat 8 tag ≠ infixTag ∧ (word tag).setWidth 8 = BitVec.ofNat 8 tag ∧ (word tag).toNat = tag := by
  refine ⟨?_, fun e => ?_, word_setWidth 8 tag (by omega), word_nat (by omega)⟩
  · unfold scanned; simp only [BitVec.le_def, BitVec.toNat_ofNat]; omega
  · have := congrArg BitVec.toNat e; rw [BitVec.toNat_ofNat, show infixTag.toNat = 249 from rfl] at this; omega

theorem block_run {n tag c c' : Nat} (h0 : 0 < n) (hn : n < 65536) (ht : tag < 246) (h : BlockCode F n tag c c') (pc : σ.pc = loc c) :
    Step F σ (if σ.hp.toNat + n + 1 > σ.limit.toNat then .heapFull else
      .next ({ allocd σ n (BitVec.ofNat 8 tag) σ.item with sp := σ.sp + BitVec.ofNat 15 (n - 1) }.at c')) := by
  obtain ⟨_, _, t1, t2⟩ := tag_ok ht
  have mk : ∀ s : Spec, s = { σ with pc := loc c' } → Spec.makeblock s n (word tag) = (if σ.hp.toNat + n + 1 > σ.limit.toNat then .heapFull else
      .next ({ allocd σ n (BitVec.ofNat 8 tag) σ.item with sp := σ.sp + BitVec.ofNat 15 (n - 1) }.at c')) := by
    intro s e; subst e
    rw [Spec.makeblock, if_neg (by omega), t1, alloc_val (v := ({ σ with pc := loc c' } : Spec).item) hn (fun i => rfl)]; rfl
  rcases h with ⟨h3, rfl, h1, h2⟩ | ⟨rfl, h1, h2, h3⟩
  · have : n = 1 ∨ n = 2 ∨ n = 3 := by omega
    rcases this with rfl | rfl | rfl <;>
    · have := step_loc (σ := σ) h1 rfl
      rw [at_self pc] at this
      refine this.eq ?_
      simp only [exec]; rw [pc, loc_one, loc_two, (F.of_get h2).1]; exact mk _ rfl
  · have := step_loc (σ := σ) h1 (op := .makeblock) rfl
    rw [at_self pc] at this
    refine this.eq ?_
    simp only [exec]; rw [pc, loc_one, loc_two, (F.of_get h2).1, (F.of_get h3).1, word_nat (by omega), show loc c + 3 = loc (c + 3) by rw [loc_add]; rfl]; exact mk _ rfl

theorem block_ok' {tag c c' : Nat} {v0 v : Val} {vs : List Val} {μ' : Store} {o : Obj} (hn : vs.length + 1 < 65536) (ht : tag < 246) (h : BlockCode F (vs.length + 1) tag c c') (O : Ok F W μ σ)
    (r : VR W v0 σ.accu) (sl : Slots W σ σ.sp.toNat vs) (fr : Fresh tag (v0 :: vs) μ μ' v o) (kp : Kept vs.length W0 σ0 W σ) (hl : σ0.sp.toNat < 2 ^ 15) (pc : σ.pc = loc c)
    (g : ∀ j W' τ, k ≤ j → Ok F W' μ' τ → VR W' v τ.accu → Kept 0 W0 σ0 W' τ → Must F P j (τ.at c')) (nf : σ.step F.code ≠ .heapFull) : ∃ u, Step F σ (.next u) ∧ Must F P (k + 1) u := by
  have run := block_run (Nat.succ_pos _) hn ht h pc
  have room : ¬ σ.hp.toNat + (vs.length + 1) + 1 > σ.limit.toNat := fun h => nf (by rw [run.2, if_pos h])
  rw [if_neg room] at run
  have hs := kp.sp
  obtain ⟨t1, t2, _, _⟩ := tag_ok ht
  have hlim : σ.limit.toNat < 2 ^ 18 := by have := F.fits; obtain ⟨_, h⟩ := O.fit; omega
  have cell : ∀ i, i < vs.length + 1 → (allocd σ (vs.length + 1) (BitVec.ofNat 8 tag) σ.item).heap (cellAt σ.hp i) = .val (σ.item i) := fun i hi => new_cell (by omega) hi
  have item : ∀ i u, (v0 :: vs)[i]? = some u → i < vs.length + 1 ∧ VR W u (σ.item i) := by
    intro i u hu
    have hi := (List.getElem?_eq_some_iff.mp hu).1
    refine ⟨by simpa using hi, ?_⟩
    cases i with
    | zero => cases hu; exact r
    | succ i =>
      show VR W u (σ.stack (σ.sp + BitVec.ofNat 15 i)); rw [← slot_sp]; exact sl i u hu
  have flds : ∀ i u, (v0 :: vs)[i]? = some u → i < vs.length + 1 ∧ ∃ y, (allocd σ (vs.length + 1) (BitVec.ofNat 8 tag) σ.item).heap (cellAt σ.hp i) = .val y ∧ VR (W.add σ.hp o) u y := fun i u hu =>
    ⟨(item i u hu).1, _, cell i (item i u hu).1, (item i u hu).2.carry (carry_add O _)⟩
  have gi : ∀ i, i < vs.length + 1 → G F W σ (σ.item i) := by
    intro i hi
    cases i with
    | zero => exact O.accu
    | succ i => show G F W σ (σ.stack (σ.sp + BitVec.ofNat 15 i)); rw [← slot_sp]; exact O.stk (by omega) (by omega)
  have fin : Ok F (W.add σ.hp o) μ' (allocd σ (vs.length + 1) (BitVec.ofNat 8 tag) σ.item) ∧ VR (W.add σ.hp o) v (.block σ.hp) := by
    rcases fr with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨alloc_new O hn (by omega) ⟨t1, fun t vs' e => by cases e; rfl⟩ t2 gi (fun l k e => by cases e) id rfl (Nat.le_refl _) (fun _ _ _ => rfl) ⟨by simp, fun j u hu => (flds j u hu).2⟩,
        σ.hp, rfl, by simp [World.add]⟩
    · refine ⟨alloc_new O hn (by omega) ⟨t1, fun t vs' e => by cases e⟩ t2 gi (fun l k e => ?_) id rfl (Nat.le_succ _) (fun l i hl => ?_) ⟨fun m e => (by cases e), fun i u hu => ?_⟩, σ.hp, rfl, by simp [World.add]⟩
      · cases e; exact ⟨rfl, Nat.lt_succ_self _⟩
      · simp only [Store.new]; rw [if_neg (by omega)]
      · simp only [Store.new, if_true] at hu; exact flds i u hu
    · refine ⟨alloc_new O hn (by omega) ⟨t1, fun t vs' e => by cases e⟩ t2 gi (fun l k e => ?_) id rfl (Nat.le_succ _) (fun l i hl => ?_) ⟨fun m e => (by cases e; rfl), fun i u hu => ?_⟩, σ.hp, rfl, by simp [World.add]⟩
      · cases e; exact ⟨rfl, Nat.lt_succ_self _⟩
      · simp only [Store.new]; rw [if_neg (by omega)]
      · simp only [Store.new, if_true] at hu; exact flds i u hu
  have hadd : (σ.sp + BitVec.ofNat 15 (vs.length + 1 - 1)).toNat = σ.sp.toNat + vs.length := by rw [Nat.add_sub_cancel]; exact add_nat (by omega)
  refine ⟨_, run, g (k + 1) (W.add σ.hp o) { allocd σ (vs.length + 1) (BitVec.ofNat 8 tag) σ.item with sp := σ.sp + BitVec.ofNat 15 (vs.length + 1 - 1) } (by omega) ?_ fin.2 ?_⟩
  · exact fin.1.regs rfl rfl rfl rfl fin.1.accu fin.1.env fun i h h' => fin.1.stk (by have h : (σ.sp + BitVec.ofNat 15 (vs.length + 1 - 1)).toNat ≤ i := h; show σ.sp.toNat ≤ i; omega) h'
  · refine Kept.pop (m := 0) (n := vs.length) (τ := σ) ?_ hadd rfl rfl rfl
    rw [Nat.zero_add]; exact kp.world fun x => carry_add O x

theorem block_ok {tag c c' : Nat} {v0 v : Val} {vs : List Val} {μ' : Store} {o : Obj} (hn : vs.length + 1 < 65536) (ht : tag < 246) (h : BlockCode F (vs.length + 1) tag c c') (O : Ok F W μ σ)
    (r : VR W v0 σ.accu) (sl : Slots W σ σ.sp.toNat vs) (fr : Fresh tag (v0 :: vs) μ μ' v o) (kp : Kept vs.length W0 σ0 W σ) (hl : σ0.sp.toNat < 2 ^ 15) (pc : σ.pc = loc c)
    (g : ∀ j W' τ, k ≤ j → Ok F W' μ' τ → VR W' v τ.accu → Kept 0 W0 σ0 W' τ → Must F P j (τ.at c')) : Must F P k σ := by
  have run := block_run (σ := σ) (Nat.succ_pos _) hn ht h pc
  have hs := kp.sp
  by_cases full : σ.hp.toNat + (vs.length + 1) + 1 > σ.limit.toNat
  · rw [if_pos full] at run
    refine Must.collect O run fun W' σ' O' kq ca pc' nf => ?_
    have hq := kq.sp
    exact block_ok' hn ht h O' (r.carry ca) (by rw [show σ'.sp.toNat = σ.sp.toNat from hq]; exact sl.kept kq (Nat.le_refl _) (by omega)) fr (kp.trans kq) hl (pc'.trans pc) g nf
  · obtain ⟨u, st, m⟩ := block_ok' hn ht h O r sl fr kp hl pc g (fun h => by rw [run.2, if_neg full] at h; cases h)
    exact .step st m

/-! ### The parts of a block -/

/-- The code of a part is right: with `i` words on the stack above the surroundings `W0`, `σ0`, it computes what `r` says. -/
def PartOk (F : Mem) (N : Nat) (Γ : Ctx) (W0 : World) (σ0 : Spec) (p : Part) (r : Store → Res) : Prop :=
  ∀ (i : Nat) (s t : St), p i s = some t → WF s → AgreeH F t s.fz t.fz → Items F Γ t s.fz →
  ∀ (W : World) (x σ : Spec) (μ : Store) (k : Nat) (P : Nat → Spec → Prop), At s x σ → Ok F W μ σ → Kept i W0 σ0 W σ → Ends F P N (Norm F 0 t W σ) k (r μ) → Must F P k x

theorem expr_part {Γ : Ctx} {cap env : List String} {ρ : Locals} {e : Expr} (h : Correct F ap N e) (E : EnvOk W0 σ0 env cap ρ (Uses e)) :
    PartOk F N Γ W0 σ0 (fun i s => comp Γ cap false (List.replicate i "" ++ env) e s) (fun μ => evalE ap N Γ e ρ μ) :=
  fun i s t c w ag it W x σ μ k P hx O kp D => h Γ cap false _ s t c w ag it W x σ ρ μ k P (fun _ _ _ => True) hx O (E.kept kp) .no (D.imp fun v μ y h => h.resolve_right fun h => by cases h.1)

theorem parts_ok {Γ : Ctx} {W0 : World} {σ0 : Spec} (hl : σ0.sp.toNat < 2 ^ 15) {ps : List Part} {rs : List (Store → Res)} (H : Zip (PartOk F N Γ W0 σ0) ps rs) (px : ∀ p, p ∈ ps → PartExt p) :
    ∀ {s t : St}, pushParts ps s = some t → WF s → AgreeH F t s.fz t.fz → Items F Γ t s.fz →
    ∀ {x : Spec} {μ : Store} {k : Nat} {P : Nat → Spec → Prop} {Q : Ans → Store → Spec → Prop} {κ : List Val → Store → Res}, At s x σ0 → Ok F W0 μ σ0 → Passes F W0 σ0 Q → Ends F P N Q k (evalParts rs μ κ) →
    (∀ vs μ' W' τ y j, k ≤ j → vs.length = ps.length → At t y τ → Ok F W' μ' τ → Kept ps.length W0 σ0 W' τ → Slots W' τ τ.sp.toNat vs → Ends F P N Q j (κ vs μ') → Must F P j y) →
    Must F P k x := by
  induction H with
  | nil =>
    intro s t h w ag it x μ k P Q κ hx O X D g
    cases h; simp only [evalParts] at D
    exact g [] μ W0 σ0 x k (Nat.le_refl _) rfl hx O (.refl _ _) (fun i v h => by simp at h) D
  | @cons p r ps rs hp _ ih =>
    intro s t h w ag it x μ k P Q κ hx O X D g
    simp only [pushParts, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨s1, h1, s2, h2, h3⟩ := h; cases h3
    have px' := fun p hp => px p (List.mem_cons_of_mem _ hp)
    have x1 := pushParts_ext px' h1 w
    have x2 := px p (List.mem_cons_self ..) _ _ _ h2 x1.wf
    have x3 := (push_ext x2.wf).1
    simp only [evalParts] at D
    refine ih px' h1 w (ag.left (x2.trans x3)) (it.left (x2.trans x3)) hx O X D fun vs μ1 W1 τ y j hj l1 hy O1 kp sl D => ?_
    refine hp _ s1 s2 h2 x1.wf ((ag.right x1.le).left x3) ((it.right x1.le).left x3) W1 y τ μ1 j P hy O1 kp (D.bind (fun v μ2 j2 y2 hj2 hy2 D => ?_) (X _ _ _ kp))
    obtain ⟨W2, υ, hy2, rv, kq, O2⟩ := hy2
    have hs1 := kp.sp; have hs2 := kq.sp
    refine Must.push x2.wf (Ext.refl x3.wf) ((ag.right x1.le).right x2.le) hy2 fun j3 y3 hj3 rm hy3 => ?_
    have p0 : 0 < υ.sp.toNat := by have rm : 256 ≤ υ.sp.toNat := rm; omega
    refine g (v :: vs) μ2 W2 υ.push y3 j3 (by omega) (by simp [l1]) hy3 (O2.push p0) (by have := (kp.trans kq).trans (Kept.push (W := W2) p0); exact this) ?_ (D.later (by omega))
    refine Slots.push ?_ rv p0 (by omega)
    rw [show υ.sp.toNat = τ.sp.toNat by omega]
    exact sl.kept kq (Nat.le_refl _) (by omega)

/-- comp_block. -/
theorem blockParts_ok {Γ : Ctx} {W0 : World} {σ0 : Spec} (hl : σ0.sp.toNat < 2 ^ 15) {p : Part} {ps : List Part} {r : Store → Res} {rs : List (Store → Res)} {tag : Nat}
    (H : Zip (PartOk F N Γ W0 σ0) (p :: ps) (r :: rs)) (px : ∀ q, q ∈ p :: ps → PartExt q) (hn : ps.length + 1 < 65536) (ht : tag < 246) {s t : St} (h : blockParts tag (p :: ps) s = some t) (w : WF s)
    (ag : AgreeH F t s.fz t.fz) (it : Items F Γ t s.fz) {x : Spec} {μ : Store} {k : Nat} {P : Nat → Spec → Prop} (v' : List Val → Store → Val) (μ' : List Val → Store → Store)
    (fr : ∀ vs μ, ∃ o, Fresh tag vs μ (μ' vs μ) (v' vs μ) o) (hx : At s x σ0) (O : Ok F W0 μ σ0)
    (D : Ends F P N (Norm F 0 t W0 σ0) k (evalParts (r :: rs) μ fun vs μ => .val (v' vs μ) (μ' vs μ))) : Must F P k x := by
  simp only [blockParts, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨s1, h1, s2, h2, h3⟩ := h; cases h3
  cases H with
  | cons hp H =>
  have px' := fun p hp => px p (List.mem_cons_of_mem _ hp)
  have x1 := pushParts_ext px' h1 w
  have x2 := px p (List.mem_cons_self ..) _ _ _ h2 x1.wf
  obtain ⟨n, A, pe, code⟩ := mk_adds x2.wf (Nat.succ_pos ps.length) tag
  simp only [evalParts] at D
  refine parts_ok hl H px' h1 w (ag.left (x2.trans A.ext)) (it.left (x2.trans A.ext)) hx O Norm.passes D fun vs μ1 W1 τ y j hj l1 hy O1 kp sl D => ?_
  refine hp _ s1 s2 h2 x1.wf ((ag.right x1.le).left A.ext) ((it.right x1.le).left A.ext) W1 y τ μ1 j P hy O1 kp (D.bind (fun v μ2 j2 y2 hj2 hy2 D => ?_) (Norm.passes (t := mkBlock (ps.length + 1) tag s2) _ _ _ kp))
  obtain ⟨W2, υ, hy2, rv, kq, O2⟩ := hy2
  have hs1 := kp.sp; have hs2 := kq.sp
  refine Must.adds A x2.wf pe ((ag.right x1.le).right x2.le) hy2 fun j3 hj3 rm ax => ?_
  obtain ⟨o, fr⟩ := fr (v :: vs) μ2
  have bc : BlockCode F (vs.length + 1) tag s2.cp (mkBlock (ps.length + 1) tag s2).cp := by
    rw [l1, A.cp]
    rcases code with ⟨n3, rfl, c1, c2⟩ | ⟨rfl, c1, c2, c3⟩
    · exact .inl ⟨n3, rfl, by rw [ax _ (Nat.le_refl _) (by omega), c1], by rw [ax _ (by omega) (by omega), c2]⟩
    · exact .inr ⟨rfl, by rw [ax _ (Nat.le_refl _) (by omega), c1], by rw [ax _ (by omega) (by omega), c2], by rw [ax _ (by omega) (by omega), c3]⟩
  have kall := kp.trans kq
  refine block_ok (σ := υ.at s2.cp) (W0 := W0) (σ0 := σ0) (vs := vs) (v0 := v) (by omega) ht bc (O2.at _) rv (show Slots W2 υ υ.sp.toNat vs from ?_) fr (by rw [l1]; exact ⟨kall.sp, kall.extra, kall.env, kall.stack, kall.trap⟩) hl rfl fun j4 W3 ω hj4 O3 r3 k3 => ?_
  · rw [show υ.sp.toNat = τ.sp.toNat by omega]; exact sl.kept kq (Nat.le_refl _) (by omega)
  · refine D j4 _ (by omega) ⟨W3, ω, A.at.2 ⟨rfl, ?_⟩, r3, k3, O3⟩
    have := k3.sp; have rm : 256 ≤ υ.sp.toNat := rm
    show 256 ≤ ω.sp.toNat; omega

/-! ### The expressions -/

theorem Fin.norm {tl : Bool} {K : Ans → Store → Spec → Prop} {t : St} {r : Res} (D : Ends F P N (Fin F tl K t W σ) k r) : Ends F P N (Norm F 0 t W σ) k r := D.imp fun _ _ _ h => .inl h

theorem exprs_zip {Γ : Ctx} {cap env : List String} {ρ : Locals} : ∀ {es : List Expr}, (∀ e, e ∈ es → Correct F ap N e) → EnvOk W0 σ0 env cap ρ (UsesArgs es) →
    Zip (PartOk F N Γ W0 σ0) (compParts Γ cap env es) (es.map fun e μ => evalE ap N Γ e ρ μ)
  | [], _, _ => by simp only [compParts]; exact .nil
  | e :: r, h, E => by
    simp only [compParts]
    exact .cons (expr_part (h e (List.mem_cons_self ..)) (E.sub fun x h => .inl h)) (exprs_zip (fun e he => h e (List.mem_cons_of_mem _ he)) (E.sub fun x h => .inr h))
theorem args_parts {Γ : Ctx} {ρ : Locals} : ∀ {es : List Expr} {μ : Store} {κ : List Val → Store → Res}, evalArgs ap N Γ es ρ μ κ = evalParts (es.map fun e μ => evalE ap N Γ e ρ μ) μ κ
  | [], μ, κ => by simp only [evalArgs, List.map_nil, evalParts]
  | e :: r, μ, κ => by simp only [evalArgs, List.map_cons, evalParts]; exact args_parts
theorem compParts_len {Γ : Ctx} {cap env : List String} : ∀ es : List Expr, (compParts Γ cap env es).length = es.length
  | [] => by simp [compParts]
  | e :: r => by simp [compParts, compParts_len r]

/-- A block whose fields are expressions. -/
theorem exprs_ok {Γ : Ctx} {cap env : List String} {ρ : Locals} {es : List Expr} (H : ∀ e, e ∈ es → Correct F ap N e) (ne : es ≠ []) (hn : es.length < 65536) {tag : Nat} (ht : tag < 246) {s t : St}
    (h : blockParts tag (compParts Γ cap env es) s = some t) (w : WF s) (ag : AgreeH F t s.fz t.fz) (it : Items F Γ t s.fz) {x : Spec} (hx : At s x σ) (O : Ok F W μ σ) (E : EnvOk W σ env cap ρ (UsesArgs es))
    (D : Ends F P N (Norm F 0 t W σ) k (evalArgs ap N Γ es ρ μ fun vs μ => .val (.block tag vs) μ)) : Must F P k x := by
  cases es with
  | nil => exact absurd rfl ne
  | cons e r =>
    have z := exprs_zip (Γ := Γ) (cap := cap) (env := env) H E
    have px := compParts_ext (Γ := Γ) (e :: r) (cap := cap) (env := env)
    rw [args_parts] at D
    simp only [compParts, List.map_cons] at h z px D
    have := E.len
    exact blockParts_ok (by omega) z px (by rw [compParts_len]; simpa using hn) ht h w ag it (fun vs _ => .block tag vs) (fun _ μ => μ) (fun vs μ => ⟨_, .inl ⟨rfl, rfl, rfl⟩⟩) hx O D

theorem tuple_ok {es : List Expr} (H : ∀ e, e ∈ es → Correct F ap N e) (hn : es.length < 65536) : Correct F ap N (.tuple es) := by
  intro Γ cap tl env s t h w ag it W x σ ρ μ k P K hx O E T D
  simp only [comp] at h; simp only [evalE] at D
  split at D
  · exact D.elim
  · next ne => exact exprs_ok H ne hn (by omega) h w ag it hx O E (Fin.norm D)

theorem con_ok (c : String) {es : List Expr} (H : ∀ e, e ∈ es → Correct F ap N e) (hn : es.length < 65536) : Correct F ap N (.con c es) := by
  intro Γ cap tl env s t h w ag it W x σ ρ μ k P K hx O E T D
  simp only [comp] at h; simp only [evalE] at D
  cases hk : Γ.ctors c with
  | none => rw [hk] at h; cases h
  | some c =>
    rw [hk] at h D; simp only at h D
    have m := c.mine; have sm := c.small
    split at D
    · exact D.elim
    next hl =>
    by_cases a0 : c.arity = 0
    · rw [if_pos a0] at h D m; cases h
      have e : (BitVec.ofNat 31 c.idx).toInt = c.idx := by rw [BitVec.toInt_eq_toNat_of_lt (by rw [BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat]; omega
      exact Must.const w (BitVec.ofNat 31 c.idx) _ e.symm ag hx fun j y hj hy => D j y hj (.inl ⟨W, _, hy, rfl, ⟨rfl, rfl, .refl _ _, fun _ _ _ => .refl _ _, rfl⟩, O.set_accu (G.int _)⟩)
    · rw [if_neg a0] at h D m
      exact exprs_ok H (by rintro rfl; simp at hl; omega) hn (by omega) h w ag it hx O E (Fin.norm D)

/-- What is found for each name, for the code and for the meaning. -/
theorem order_zip {Q : Part → (Store → Res) → Prop} {fs : List (String × Part)} {gs : List (String × (Store → Res))} {d : String → Option Part} {d' : String → Option (Store → Res)}
    (h : ∀ f p r, fs.lookup f = some p → gs.lookup f = some r → Q p r) (hn : ∀ f, fs.lookup f = none ↔ gs.lookup f = none) (hd : ∀ f p r, d f = some p → d' f = some r → Q p r) :
    ∀ {names : List String} {ps : List Part} {rs : List (Store → Res)}, inOrder fs d names = some ps → inOrder gs d' names = some rs → Zip Q ps rs := by
  intro names
  induction names with
  | nil => intro ps rs h1 h2; simp [inOrder] at h1 h2; subst h1; subst h2; exact .nil
  | cons f r ih =>
    intro ps rs h1 h2
    simp only [inOrder, List.mapM_cons, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff, Option.some.injEq] at h1 h2
    obtain ⟨p, a1, ps, a2, rfl⟩ := h1
    obtain ⟨q, b1, rs, b2, rfl⟩ := h2
    refine Zip.cons ?_ (ih a2 b2)
    cases l1 : fs.lookup f with
    | none => rw [l1] at a1; rw [(hn f).1 l1] at b1; exact hd f p q a1 b1
    | some p' =>
      cases l2 : gs.lookup f with
      | none => rw [(hn f).2 l2] at l1; cases l1
      | some q' => rw [l1] at a1; rw [l2] at b1; cases a1; cases b1; exact h f p q l1 l2

theorem fields_zip {Γ : Ctx} {cap env : List String} {ρ : Locals} : ∀ {fs : List (String × Expr)}, (∀ f e, (f, e) ∈ fs → Correct F ap N e) → EnvOk W0 σ0 env cap ρ (UsesFields fs) →
    (∀ f p r, (compFields Γ cap env fs).lookup f = some p → (evalFields ap N Γ fs ρ).lookup f = some r → PartOk F N Γ W0 σ0 p r) ∧
    ∀ f, (compFields Γ cap env fs).lookup f = none ↔ (evalFields ap N Γ fs ρ).lookup f = none
  | [], _, _ => by simp [compFields, evalFields]
  | (g, e) :: r, h, E => by
    have ih := fields_zip (Γ := Γ) (cap := cap) (env := env) (fun f e he => h f e (List.mem_cons_of_mem _ he)) (E.sub (S' := UsesFields r) fun x h => .inr h)
    simp only [compFields, evalFields, List.lookup]
    refine ⟨fun f p q h1 h2 => ?_, fun f => ?_⟩
    · split at h1
      · next c => simp only [c] at h2; cases h1; cases h2; exact expr_part (h g e (List.mem_cons_self ..)) (E.sub fun x h => .inl h)
      · next c => simp only [c] at h2; exact ih.1 f p q h1 h2
    · split
      · simp
      · exact ih.2 f

theorem inOrder_len {α : Type} {fs : List (String × α)} {d : String → Option α} : ∀ {names : List String} {ps : List α}, inOrder fs d names = some ps → ps.length = names.length
  | [], ps, h => by simp [inOrder] at h; subst h; rfl
  | f :: r, ps, h => by
    simp only [inOrder, List.mapM_cons, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨p, _, q, h2, rfl⟩ := h; simpa using inOrder_len h2

/-- A new record. -/
theorem record_parts {Γ : Ctx} {W0 : World} {σ0 : Spec} (hl : σ0.sp.toNat < 2 ^ 15) {fs : List (String × Part)} {gs : List (String × (Store → Res))} {d : String → Option Part} {d' : String → Option (Store → Res)} {names : List String} {ps : List Part}
    (h1 : inOrder fs d names = some ps) (hn : names.length < 65536) (px : ∀ q, q ∈ ps → PartExt q) (z : ∀ rs, inOrder gs d' names = some rs → Zip (PartOk F N Γ W0 σ0) ps rs)
    {s t : St} (h : blockParts 0 ps s = some t) (w : WF s) (ag : AgreeH F t s.fz t.fz) (it : Items F Γ t s.fz) {x : Spec} (hx : At s x σ0) (O : Ok F W0 μ σ0)
    (D : Ends F P N (Norm F 0 t W0 σ0) k (newRecord (inOrder gs d' names) μ)) : Must F P k x := by
  cases h2 : inOrder gs d' names with
  | none => rw [h2] at D; exact D.elim
  | some rs =>
    rw [h2] at D
    have z := z rs h2
    have l := inOrder_len h1
    cases z with
    | nil => exact D.elim
    | @cons p r ps rs a b =>
      exact blockParts_ok hl (.cons a b) px (by simp at l; omega) (by omega) h w ag it (fun _ μ => .ref μ.next) (fun vs μ => μ.new vs) (fun vs μ => ⟨_, .inr (.inl ⟨rfl, rfl, rfl⟩)⟩) hx O D

theorem recNames_small {α : Type} (Γ : Ctx) (fs : List (String × α)) : (recNames Γ fs).length < 65536 := by
  cases fs with
  | nil => simp [recNames]
  | cons a r => exact Γ.small _

theorem record_ok {fs : List (String × Expr)} (H : ∀ f e, (f, e) ∈ fs → Correct F ap N e) : Correct F ap N (.record fs) := by
  intro Γ cap tl env s t h w ag it W x σ ρ μ k P K hx O E T D
  simp only [comp, Option.bind_eq_bind, Option.bind_eq_some_iff] at h; simp only [evalE] at D
  obtain ⟨ps, h1, h2⟩ := h
  have := E.len
  have fz := fields_zip (Γ := Γ) (cap := cap) (env := env) H E
  exact record_parts (by omega) h1 (recNames_small Γ fs) (inOrder_all h1 (compFields_ext fs) (fun _ _ h => by cases h)) (fun rs h => order_zip fz.1 fz.2 (fun _ _ _ h => by cases h) h1 h) h2 w ag it hx O (Fin.norm D)

/-- A field that `{ a with ... }` takes from `a`, which is on top of the stack of the surroundings. -/
theorem kept_part {Γ : Ctx} {l i : Nat} (hl : σ0.sp.toNat < 2 ^ 15 - 1) (r : VR W0 (.ref l) (σ0.stack (slot σ0.sp.toNat))) :
    PartOk F N Γ W0 σ0 (fun d s => some ((((s.emit 8).emit d).emit 71).emit i)) (fun μ => readField l i μ) := by
  intro d s t h w ag it W x σ μ k P hx O kp D
  cases h
  have x1 := acc_ext w d
  obtain ⟨n, A, code⟩ := field_adds x1.wf (.inl ⟨rfl, rfl⟩) i
  have hs := kp.sp
  refine Must.acc w d d rfl (ag.left A.ext) hx fun j y hj hy => ?_
  rw [hs] at hy
  have r := r.carry (kp.stack _ (Nat.le_refl _) (by omega))
  refine Must.adds A x1.wf (by simp) (ag.right x1.le) hy fun j2 hj2 rm ax => ?_
  have D : Ends F P N _ k (readField l i μ) := D
  unfold readField at D
  cases hv : μ.cells l i with
  | none => rw [hv] at D; exact D.elim
  | some u =>
    rw [hv] at D
    obtain ⟨b, e, ob⟩ := r
    obtain ⟨m1, m2, m3⟩ := O.mem b _ ob
    obtain ⟨hi, z, hz, r⟩ := m3.2 i u hv
    have st := getfield_step (F := F) (c := ((s.emit 8).emit d).cp) (σ := { σ with accu := σ.stack (slot σ0.sp.toNat) }) (a := b) (i := i) (n := n) (v := z) (by
      rcases code with ⟨u1, u2, rfl⟩ | ⟨u0, u1, rfl⟩
      · exact .inl ⟨by rw [ax _ (Nat.le_refl _) (by omega), u1], by rw [ax _ (by omega) (by omega), u2], rfl⟩
      · exact .inr ⟨u0, by rw [ax _ (Nat.le_refl _) (by omega), u1], rfl⟩) e hz
    exact .step st (D _ _ (by omega) ⟨W, { σ with accu := z }, A.at.2 ⟨by rw [A.cp], rm⟩, r, ⟨rfl, rfl, .refl _ _, fun _ _ _ => .refl _ _, rfl⟩, O.set_accu (O.fld ob hi hz)⟩)

theorem update_ok {a : Expr} {fs : List (String × Expr)} (ha : Correct F ap N a) (H : ∀ f e, (f, e) ∈ fs → Correct F ap N e) : Correct F ap N (.update a fs) := by
  intro Γ cap tl env s t h w ag it W x σ ρ μ k P K hx O E T D
  simp only [comp] at h
  split at h
  · cases h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h; simp only [evalE] at D
  obtain ⟨s1, h1, ps, h2, s3, h3, h4⟩ := h; cases h4
  have x1 := comp_ext a h1 w
  have x2 := (push_ext x1.wf).1
  have px := inOrder_all (Q := PartExt) h2 (compFields_ext fs) (fun f p hp => by
    obtain ⟨i, _, rfl⟩ := Option.map_eq_some_iff.1 hp
    intro d s t h w; cases h
    exact (acc_ext w d).trans (getfield_ext (acc_ext w d).wf i))
  have x3 := blockParts_ext px h3 x2.wf
  have x4 := pop_ext x3.wf 1
  have e3 := x3.trans x4
  have a1 := ag.right x1.le; have i1 := it.right x1.le
  have hlen := E.len
  refine ha Γ cap false env s s1 h1 w (ag.left (x2.trans e3)) (it.left (x2.trans e3)) W x σ ρ μ k P K hx O (E.sub fun x h => .inl h) .no (D.bind fun v μ j y hj hy D => ?_)
  rcases hy with ⟨W1, τ, hy, rv, kp, O1⟩ | ⟨h, _⟩
  case inr => cases h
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
  refine Must.push x1.wf e3 a1 hy fun j2 y2 hj2 rm hy2 => ?_
  have p : 0 < τ.sp.toNat := by have rm : 256 ≤ τ.sp.toNat := rm; omega
  have kq := Kept.push (W := W1) p
  have hsp := kp.sp; have hsq := kq.sp
  have E2 : EnvOk W1 τ.push ("" :: env) cap ρ (UsesFields fs) := ((E.sub (S' := UsesFields fs) fun x h => .inr h).kept kp).kept kq
  have fz := fields_zip (Γ := Γ) (cap := cap) (env := "" :: env) H E2
  have rd : ∀ f p r, ((stackIdx (recNames Γ fs) f).map fun (i : Nat) (d : Nat) (s : St) => some ((((s.emit 8).emit d).emit 71).emit i)) = some p → ((stackIdx (recNames Γ fs) f).map fun i μ => readField l i μ) = some r →
      PartOk F N Γ W1 τ.push p r := fun f p r h1 h2 => by
    obtain ⟨i, e1, rfl⟩ := Option.map_eq_some_iff.1 h1
    obtain ⟨i', e2, rfl⟩ := Option.map_eq_some_iff.1 h2
    rw [e1] at e2; cases e2
    exact kept_part (by omega) (by rw [push_top]; exact rv)
  refine record_parts (by omega) h2 (recNames_small Γ fs) px (fun rs h => order_zip fz.1 fz.2 rd h2 h) h3 x2.wf ((a1.right x2.le).left x4) ((i1.right x2.le).left x4) hy2 (O1.push p) (((D.later (by omega)).ret).bind (fun u μ j3 y3 hj3 hy3 D => ?_) (Norm.up (kp.trans kq)))
  obtain ⟨W2, υ, hy3, ru, kr, O2⟩ := hy3
  have hsr := kr.sp
  have hadd : (υ.sp + BitVec.ofNat 15 1).toNat = υ.sp.toNat + 1 := add_nat (by omega)
  refine Must.pop x3.wf 1 1 rfl ((a1.right x2.le).right x3.le) hy3 fun j4 y4 hj4 hy4 => D j4 y4 hj4 (.inl ⟨W2, _, hy4, ru, ?_, O2.up O2.accu (by omega)⟩)
  exact Kept.pop (m := 0) (n := 1) (kp.trans (kq.trans kr)) hadd rfl rfl rfl

end Ml
