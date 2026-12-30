import Compiler.Blocks
/- Patterns: the tests, and the variables. -/
namespace Ml
open Vm St
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option autoImplicit false
attribute [local irreducible] St.emit

variable {F : Mem} {σ τ : Spec} {W W' W0 : World} {σ0 : Spec} {μ : Store} {P : Nat → Spec → Prop} {k N : Nat} {ap : Val → List Val → Store → Res} {Γ : Ctx}

/-! ### Parts of a value -/

/-- What is at the end of a path of field numbers. -/
def Val.at (μ : Store) : List Nat → Val → Option Val
  | [], v => some v
  | i :: r, v => (v.sub μ i).bind (Val.at μ r)
theorem at_snoc {i : Nat} : ∀ {path : List Nat} {v : Val}, Val.at μ (path ++ [i]) v = (Val.at μ path v).bind fun w => w.sub μ i
  | [], v => by simp [Val.at]
  | j :: r, v => by
    simp only [List.cons_append, Val.at]
    cases v.sub μ j with
    | none => rfl
    | some w => exact at_snoc

theorem sub_cell (O : Ok F W μ σ) {w u : Val} {i : Nat} {x : Value} (r : VR W w x) (h : w.sub μ i = some u) : ∃ a y, x = .block a ∧ σ.heap (cellAt a i) = .val y ∧ VR W u y ∧ G F W σ y := by
  cases w with
  | int _ => cases h
  | bool _ => cases h
  | clo _ _ _ _ _ => cases h
  | pap _ _ _ _ _ _ => cases h
  | exn _ => cases h
  | str _ => cases h
  | arr _ _ => cases h
  | bytes _ _ => cases h
  | ref l =>
    obtain ⟨a, e, o⟩ := r
    obtain ⟨m1, m2, m3⟩ := O.mem a _ o
    obtain ⟨hi, y, hy, r⟩ := m3.2 i u h
    exact ⟨a, y, e, hy, r, O.fld o hi hy⟩
  | block t vs =>
    obtain ⟨a, e, o⟩ := r
    obtain ⟨m1, m2, m3, m4⟩ := O.mem a _ o
    obtain ⟨y, hy, r⟩ := m4 i u h
    exact ⟨a, y, e, hy, r, O.fld o (by rw [m3]; exact (List.getElem?_eq_some_iff.mp h).1) hy⟩

theorem gets_ok : ∀ {path : List Nat} {s : St} {x σ : Spec} {w u : Val} {k : Nat}, WF s → AgreeH F (path.foldl (fun (s : St) (i : Nat) => (s.emit 71).emit i) s) s.fz (path.foldl (fun (s : St) (i : Nat) => (s.emit 71).emit i) s).fz →
    At s x σ → Ok F W μ σ → VR W w σ.accu → Val.at μ path w = some u →
    (∀ j y a, k ≤ j → At (path.foldl (fun (s : St) (i : Nat) => (s.emit 71).emit i) s) y { σ with accu := a } → VR W u a → Ok F W μ { σ with accu := a } → Must F P j y) → Must F P k x
  | [], s, x, σ, w, u, k, _, _, hx, O, r, h, g => by cases h; exact g k x σ.accu (Nat.le_refl _) hx r O
  | i :: path, s, x, σ, w, u, k, wf, ag, hx, O, r, h, g => by
    simp only [Val.at, Option.bind_eq_some_iff] at h
    obtain ⟨w', h1, h2⟩ := h
    simp only [List.foldl_cons] at ag g
    obtain ⟨n, A, code⟩ := field_adds wf (.inl ⟨rfl, rfl⟩) i
    have x2 := (gets_ext (path := path) A.ext.wf).1
    obtain ⟨a, y, e, hy, r', gy⟩ := sub_cell O r h1
    refine Must.adds A wf (by simp) (ag.left x2) hx fun j2 hj2 rm ax => ?_
    have st := getfield_step (F := F) (c := s.cp) (σ := σ) (a := a) (i := i) (n := n) (v := y) (by
      rcases code with ⟨u1, u2, rfl⟩ | ⟨u0, u1, rfl⟩
      · exact .inl ⟨by rw [ax _ (Nat.le_refl _) (by omega), u1], by rw [ax _ (by omega) (by omega), u2], rfl⟩
      · exact .inr ⟨u0, by rw [ax _ (Nat.le_refl _) (by omega), u1], rfl⟩) e hy
    exact .step st (gets_ok (σ := { σ with accu := y }) A.ext.wf (ag.right A.ext.le) (A.at.2 ⟨by rw [A.cp], rm⟩) (O.set_accu gy) r' h2 fun j y' a hj hy' => g j y' a (by omega) hy')

/-- ACC d; GETFIELD i; ...: what is at the end of the path, from the value that has `d` words on top of it. -/
theorem path_ok {d : Nat} {path : List Nat} {s : St} {x : Spec} {v u : Val} (wf : WF s) (ag : AgreeH F (compPath d path s) s.fz (compPath d path s).fz) (hx : At s x σ) (O : Ok F W μ σ)
    (hl : σ.sp.toNat + d < 2 ^ 15 - 1) (r : VR W v (σ.stack (slot (σ.sp.toNat + d)))) (h : Val.at μ path v = some u)
    (g : ∀ j y a, k ≤ j → At (compPath d path s) y { σ with accu := a } → VR W u a → Ok F W μ { σ with accu := a } → Must F P j y) : Must F P k x := by
  have x1 := acc_ext wf d
  have x2 := (gets_ext (path := path) x1.wf).1
  refine Must.acc wf d d rfl (ag.left x2) hx fun j y hj hy => ?_
  exact gets_ok x1.wf (ag.right x1.le) hy (O.set_accu (O.stk (by omega) hl)) r h fun j y a hj h r O => g j y a (by omega) h r O

/-! ### SWITCH -/

theorem data_hdr (O : Ok F W μ σ) {a : BitVec 18} {t : Nat} {vs : List Val} (o : W.obj a = some (.data t vs)) : ∃ n, σ.heap a = .hdr n (BitVec.ofNat 8 t) := by
  obtain ⟨m1, m2, _⟩ := O.mem a _ o
  have h := (O.snd.blocks.mem m1).2.2.1
  rw [A_of] at h
  have t1 := m2.2 t vs rfl
  unfold btag at t1; rw [A_of, h] at t1
  exact ⟨_, by rw [h]; exact congrArg _ t1⟩

/-- The entry of the table that a value takes. -/
def entry (c b : Nat) : Val → Nat → Prop
  | .int x, j => j = x.toNat ∧ x.toNat < c
  | .block t _, j => j = c + t ∧ t < b
  | _, _ => False

theorem switch_step (O : Ok F W μ σ) {c0 c b j t : Nat} {v : Val} (hc : c < 65536) (hb : b ≤ 246) (h1 : F.get c0 = some (word (87 : Nat))) (h2 : F.get (c0 + 1) = some (word (c + b * 65536 : Nat)))
    (h3 : F.get (c0 + 2 + j) = some (word ((t : Int) - (c0 + 2 : Nat)))) (r : VR W v σ.accu) (e : entry c b v j) : Step F (σ.at c0) (.next (σ.at t)) := by
  have S := step_loc (σ := σ) h1 (op := .switch) rfl
  have e1 : (word (c + b * 65536 : Nat)).toNat % 65536 = c := by rw [word_nat (by omega)]; omega
  have tb : ∀ i, i = j → target (loc (c0 + 2)) (F.code (loc (c0 + 2) + BitVec.ofNat 24 i)) = loc t := fun i h => by
    subst h; rw [← loc_add, (F.of_get h3).1, target_loc]
  refine S.eq ?_
  have hw : (σ.at c0).accu = σ.accu := rfl
  have hh : (σ.at c0).heap = σ.heap := rfl
  cases v with
  | bool _ => exact e.elim
  | ref _ => exact e.elim
  | clo _ _ _ _ _ => exact e.elim
  | pap _ _ _ _ _ _ => exact e.elim
  | exn _ => exact e.elim
  | str _ => exact e.elim
  | arr _ _ => exact e.elim
  | bytes _ _ => exact e.elim
  | int x =>
    obtain ⟨rfl, hx⟩ := e
    have ex : σ.accu = .int x := r
    rw [show σ.at t = { σ.at c0 with pc := loc t, accu := .int x } by rw [← ex]; rfl]
    simp only [exec, at_pc, loc_one, loc_two, (F.of_get h2).1, e1, hw, ex, if_pos hx]
    rw [show x.setWidth 24 = BitVec.ofNat 24 x.toNat from by apply BitVec.eq_of_toNat_eq; simp, tb _ rfl]
  | block i vs =>
    obtain ⟨rfl, hi⟩ := e
    obtain ⟨a, ea, o⟩ := r
    obtain ⟨n, hn⟩ := data_hdr O o
    rw [show σ.at t = { σ.at c0 with pc := loc t, accu := .block a, heap := σ.heap } by rw [← ea]; rfl]
    simp only [exec, at_pc, loc_one, loc_two, (F.of_get h2).1, e1, hw, hh, ea, hn]
    rw [show c + (BitVec.ofNat 8 i).toNat = c + i by rw [BitVec.toNat_ofNat]; omega, tb _ rfl]

/-! ### Tests -/

/-- The final code is what a test has emitted, but for the branches it has left open; these lead to `tgt`. -/
structure TestCode (F : Mem) (s t : St) (fails : List Nat) (tgt : Nat) : Prop where
  code : ∀ w, s.fz ≤ w → w < t.fz → w ∉ fails → F.get w = some (word (t.code w))
  fail : ∀ a, a ∈ fails → s.fz ≤ a → F.get a = some (word ((tgt : Int) - a))

theorem TestCode.left {s t u : St} {f1 f2 f3 : List Nat} {tgt : Nat} (h : TestCode F s u f3 tgt) (a : TestOut s t f1 f2) (b : TestOut t u f2 f3) : TestCode F s t f2 tgt := by
  obtain ⟨l, e, _, r⟩ := b.new
  have := b.ext.le
  refine ⟨fun w h1 h2 h3 => ?_, fun x hx hs => h.fail x (by rw [e]; exact List.mem_append_right _ hx) hs⟩
  rw [h.code w h1 (by omega) ?_, b.ext.same w h2]
  rw [e]; intro hm
  rcases List.mem_append.1 hm with hm | hm
  · have := r w hm; omega
  · exact h3 hm
theorem TestCode.right {s t u : St} {f : List Nat} {tgt : Nat} (h : TestCode F s u f tgt) (l : s.fz ≤ t.fz) : TestCode F t u f tgt :=
  ⟨fun w h1 => h.code w (by omega), fun a h1 h2 => h.fail a h1 (by omega)⟩

/-- A test, from `s` to `t`, of something with the outcome `r`: if it matches, the code goes on; if not, the machine gets to `tgt`. -/
def TestOk (F : Mem) (W : World) (μ : Store) (v : Val) (tgt : Nat) (s t : St) (fails fails' : List Nat) (r : Option Locals) : Prop :=
  TestCode F s t fails' tgt → (∀ a, a ∈ fails → a < s.fz) → ∀ (σ x : Spec) (k : Nat) (P : Nat → Spec → Prop), At s x σ → Ok F W μ σ → VR W v (σ.stack (slot σ.sp.toNat)) → σ.sp.toNat < 2 ^ 15 - 1 →
    (∀ j y τ, (∃ bs, r = some bs) → k ≤ j → At t y τ → Kept 0 W σ W τ → Ok F W μ τ → Must F P j y) →
    (∀ j τ a, r = none → a ∈ fails' → s.fz ≤ a → k ≤ j → Room τ → Kept 0 W σ W τ → Ok F W μ τ → Must F P j (τ.at tgt)) → Must F P k x

theorem TestOk.refl {v : Val} {tgt : Nat} {s : St} {f : List Nat} {b : Locals} : TestOk F W μ v tgt s s f f (some b) :=
  fun _ _ σ x k P hx O r hl g _ => g k x σ ⟨b, rfl⟩ (Nat.le_refl _) hx (.refl _ _) O

theorem top_kept {v : Val} (h : VR W v (σ.stack (slot σ.sp.toNat))) (kp : Kept 0 W σ W' τ) (hl : σ.sp.toNat < 2 ^ 15 - 1) : VR W' v (τ.stack (slot τ.sp.toNat)) := by
  have := kp.stack _ (Nat.le_refl _) hl
  have e := kp.sp
  rw [show τ.sp.toNat = σ.sp.toNat by omega]; exact h.carry this

theorem TestOk.seq {v : Val} {tgt : Nat} {s t u : St} {f1 f2 f3 : List Nat} {r1 r2 r : Option Locals} (a : TestOut s t f1 f2) (b : TestOut t u f2 f3) (h1 : TestOk F W μ v tgt s t f1 f2 r1)
    (h0 : r1 = none → r = none) (h2 : (∃ bs, r1 = some bs) → TestOk F W μ v tgt t u f2 f3 r2 ∧ ((∃ bs, r2 = some bs) → ∃ bs, r = some bs) ∧ (r2 = none → r = none)) : TestOk F W μ v tgt s u f1 f3 r := by
  intro c old σ x k P hx O tp hl g g'
  obtain ⟨l, e, _, _⟩ := b.new
  obtain ⟨l', e', _, r'⟩ := a.new
  have l1 := a.ext.le
  have old2 : ∀ a, a ∈ f2 → a < t.fz := fun a ha => by
    rw [e'] at ha
    rcases List.mem_append.1 ha with ha | ha
    · exact (r' a ha).2
    · have := old a ha; omega
  refine h1 (c.left a b) old σ x k P hx O tp hl (fun j y τ hr hj hy kp O1 => ?_) fun j τ x hr hx hs hj rm kp O1 => g' j τ x (h0 hr) (by rw [e]; exact List.mem_append_right _ hx) hs hj rm kp O1
  have e1 := kp.sp
  obtain ⟨h2, q1, q2⟩ := h2 hr
  exact h2 (c.right a.ext.le) old2 τ y j P hy O1 (top_kept tp kp hl) (by omega) (fun j2 y2 υ hr hj2 hy2 kq O2 => g j2 y2 υ (q1 hr) (by omega) hy2 (kp.trans kq) O2)
    fun j2 υ x hr hx hs hj2 rm kq O2 => g' j2 υ x (q2 hr) hx (by omega) (by omega) rm (kp.trans kq) O2

/-- Comparing with a constant. -/
theorem constTest_ok {v u : Val} {tgt : Nat} {path : List Nat} {n m : BitVec 31} {s : St} {f : List Nat} {r : Option Locals} (w : WF s) (h : Val.at μ path v = some u) (hu : ∀ a, VR W u a → a = .int m)
    (hr : r = if m = n then some [] else none) : TestOk F W μ v tgt s ((testConst path n.toInt s).br 86) f (((testConst path n.toInt s).cp + 1) :: f) r := by
  intro c old σ x k P hx O tp hl g g'
  have x1 := path_ext w 0 path
  have x2 := (push_ext x1.1.wf).1
  have x3 := const_ext x2.wf n
  have A : Adds ((((compPath 0 path s).emit 9).emit 103).emit n.toInt) (testConst path n.toInt s) 1 ∧ (testConst path n.toInt s).code ((((compPath 0 path s).emit 9).emit 103).emit n.toInt).cp = (121 : Nat) :=
    adds0 (m := 121) x3.wf (by simp only [Plain]; omega) rfl
  have B : Adds (testConst path n.toInt s) ((testConst path n.toInt s).br 86) 2 ∧ ((testConst path n.toInt s).br 86).code (testConst path n.toInt s).cp = (86 : Nat) := br_adds A.1.ext.wf plain_br.1 rfl
  have e3 := x3.trans A.1.ext
  have e2 := x2.trans e3
  have e0 := x1.1.trans e2
  have fb := B.1.fz; have cb := B.1.cp; have fa := A.1.fz; have ca := A.1.cp
  have hw := w.holes
  have ag : AgreeH F (testConst path n.toInt s) s.fz (testConst path n.toInt s).fz := fun z h1 h2 _ => by
    have h2 : z < _ := h2
    have hz : z < (testConst path n.toInt s).cp := by have : (testConst path n.toInt s).fz = (testConst path n.toInt s).cp := fa.trans ca.symm; omega
    rw [c.code z h1 (by omega) ?_, B.1.same z hz]
    intro hm
    rcases List.mem_cons.1 hm with hm | hm
    · omega
    · have := old z hm; omega
  have le1 := x1.1.le; have le2 := x2.le; have le3 := x3.le; have wl3 := x3.wf.le
  refine path_ok w (ag.left e2) hx O (by omega) tp h fun j y a hj hy ra O1 => ?_
  have ag1 := ag.right x1.1.le
  refine Must.push x1.1.wf e3 ag1 hy fun j2 y2 hj2 rm hy2 => ?_
  have p : 0 < σ.sp.toNat := by have rm : 256 ≤ σ.sp.toNat := rm; omega
  have ag2 := ag1.right x2.le
  refine Must.const x2.wf n _ rfl (ag2.left A.1.ext) hy2 fun j3 y3 hj3 hy3 => ?_
  refine Must.adds A.1 x3.wf (by simp [testConst]) (ag2.right x3.le) hy3 fun j4 hj4 rm4 ax => ?_
  have O2 := (O1.push (by exact p)).set_accu (G.int n)
  have top : ({ σ with accu := a } : Spec).push.stack ({ σ with accu := a } : Spec).push.sp = .int m := by
    rw [← slot_of ({ σ with accu := a } : Spec).push.sp, push_top]; exact hu a ra
  have st := binop_step (F := F) (c := (((compPath 0 path s).emit 9).emit 103 |>.emit n.toInt).cp) (μ := μ) (W := W) (σ := { ({ σ with accu := a } : Spec).push with accu := .int n }) (.cmp .eq) (.int n) (.int m) rfl top
    (by rw [ax _ (Nat.le_refl _) (by omega), A.2]; rfl)
  obtain ⟨_, z, rz, st⟩ := st
  refine .step st ?_
  have p1 : ({ σ with accu := a } : Spec).push.sp.toNat = σ.sp.toNat - 1 := sub_one' p
  have sp1 : (({ σ with accu := a } : Spec).push.sp + 1).toNat = σ.sp.toNat := by rw [add_one (by omega)]; omega
  have kp : Kept 0 W σ W { ({ σ with accu := a } : Spec).push with accu := .int z, sp := ({ σ with accu := a } : Spec).push.sp + 1 } := by
    have := Kept.push (W := W) (σ := { σ with accu := a }) p
    exact Kept.pop (m := 0) (n := 1) (W := W) (σ := σ) (τ := ({ σ with accu := a } : Spec).push) ⟨this.sp, this.extra, this.env, this.stack, this.trap⟩ (by show (({ σ with accu := a } : Spec).push.sp + 1).toNat = _; rw [sp1]; omega) rfl rfl rfl
  have O3 := O2.up (x := .int z) (sp := ({ σ with accu := a } : Spec).push.sp + 1) (G.int z) (by show ({ σ with accu := a } : Spec).push.sp.toNat ≤ _; rw [sp1]; omega)
  have rm5 : Room ({ ({ σ with accu := a } : Spec).push with accu := .int z, sp := ({ σ with accu := a } : Spec).push.sp + 1 } : Spec) := by
    have rm : 256 ≤ σ.sp.toNat := rm
    show 256 ≤ (({ σ with accu := a } : Spec).push.sp + 1).toNat; rw [sp1]; exact rm
  have hb : (.int z : Value) = Vm.bool (Cmp.eq.eval n m) := rz
  have wf0 := w.le
  have c0 : (testConst path n.toInt s).cp = (((compPath 0 path s).emit 9).emit 103 |>.emit n.toInt).cp + 1 := ca
  have f1 : F.get (testConst path n.toInt s).cp = some (word (86 : Nat)) := by
    rw [c.code _ (by omega) (by omega) ?_, B.2]
    intro hm
    rcases List.mem_cons.1 hm with hm | hm
    · omega
    · have := old _ hm; omega
  have f2 := c.fail _ (List.mem_cons_self ..) (by omega)
  rw [← c0]
  refine .step (ifnot_step f1 f2 _ hb) ?_
  by_cases e : m = n
  · subst e
    rw [if_pos rfl] at hr
    rw [show Cmp.eq.eval m m = true by simp [Cmp.eval], if_pos rfl]
    exact g _ _ _ ⟨[], hr⟩ (by omega) (B.1.at.2 ⟨by rw [cb], rm5⟩) kp O3
  · rw [if_neg e] at hr
    rw [show Cmp.eq.eval n m = false by simp only [Cmp.eval]; exact decide_eq_false fun h => e h.symm, if_neg (by decide)]
    exact g' _ _ _ hr (List.mem_cons_self ..) (by omega) (by omega) rm5 kp O3

/-- The test for a constructor. -/
theorem conTest_ok {v u : Val} {tgt : Nat} {path : List Nat} {c : Ctor} {s s0 s1 s2 s3 : St} {f : List Nat} {r : Option Locals} {j : Nat} (w : WF s) (cp : ConParts s path c s0 s1 s2 s3) (h : Val.at μ path v = some u)
    (e : entry c.consts c.blocks u j) (hr : r = if j = (if c.arity = 0 then c.idx else c.consts + c.idx) then some [] else none) : TestOk F W μ v tgt s s3 f ((s1.cp + 1) :: f) r := by
  intro tc old σ x k P hx O tp hl g g'
  obtain ⟨x0, c1, c2, c3, f3, t3, x3, p3, p0, k1, k2, k3, k4, k5⟩ := cp.facts w
  have e0 := cp.e0
  have ls := x0.le; have lw := x0.wf.le
  have fx : ∀ z, s.fz ≤ z → z < s3.fz → z ≠ s1.cp + 1 → F.get z = some (word (s3.code z)) := fun z h1 h2 h3 => tc.code z h1 h2 fun hm => by
    rcases List.mem_cons.1 hm with hm | hm
    · exact h3 hm
    · have := old z hm; omega
  have hj : j < c.consts + c.blocks := by
    cases u with
    | int x => obtain ⟨h1, h2⟩ := e; omega
    | block t vs => obtain ⟨h1, h2⟩ := e; omega
    | _ => exact e.elim
  have a0 : ∀ z, s.fz ≤ z → z < s0.cp → F.get z = some (word (s0.code z)) := fun z h1 h2 => by rw [fx z h1 (by omega) (by omega), k5 z h2]
  refine path_ok (path := path) (d := 0) w (fun z h1 h2 _ => ?_) hx O (by omega) tp h fun j1 y a hj1 hy ra O1 => ?_
  · rw [← e0] at h2 ⊢; exact a0 z h1 (by omega)
  rw [← e0] at hy
  refine Must.settle x0.wf hy (fun z h1 h2 => a0 z (by omega) h2) fun j2 hj2 rm => ?_
  have st := switch_step (c0 := s0.cp) (F := F) O1 c.small.1 c.small.2 (by rw [fx _ (by omega) (by omega) (by omega), k1]) (by rw [fx _ (by omega) (by omega) (by omega), k2]) (by rw [fx _ (by omega) (by omega) (by omega), k3 j hj]) ra e
  refine .step st ?_
  have kp : Kept 0 W σ W { σ with accu := a } := ⟨rfl, rfl, .refl _ _, fun _ _ _ => .refl _ _, rfl⟩
  by_cases q : j = (if c.arity = 0 then c.idx else c.consts + c.idx)
  · rw [if_pos q] at hr ⊢
    exact g _ _ _ ⟨[], hr⟩ (by omega) ((at_none t3).2 ⟨by rw [c3], rm⟩) kp O1
  · rw [if_neg q] at hr ⊢
    refine .step (branch_step (t := tgt) (by rw [fx _ (by omega) (by omega) (by omega), k4]) (tc.fail _ (List.mem_cons_self ..) (by omega))) ?_
    exact g' _ _ _ hr (List.mem_cons_self ..) (by omega) (by omega) rm kp O1

/-- Which entry a constructor pattern goes with. -/
theorem con_fit {c : Ctor} {q : String} (hk : Γ.ctors q = some c) {ps : List Pat} {u : Val} {r : Option Locals} (h : (Pat.con q ps).fit Γ μ u = some r) :
    ∃ j, entry c.consts c.blocks u j ∧ (j ≠ (if c.arity = 0 then c.idx else c.consts + c.idx) → r = none) ∧
      (j = (if c.arity = 0 then c.idx else c.consts + c.idx) → fitAll Γ μ ps u 0 = some r ∧ (c.arity = 0 → ps = [])) := by
  have m := c.mine
  simp only [Pat.fit, hk] at h
  cases u with
  | bool _ => cases h
  | ref _ => cases h
  | clo _ _ _ _ _ => cases h
  | pap _ _ _ _ _ _ => cases h
  | exn _ => cases h
  | str _ => cases h
  | arr _ _ => cases h
  | bytes _ _ => cases h
  | int x =>
    simp only at h
    split at h
    · next hx =>
      refine ⟨x.toNat, ⟨rfl, hx⟩, fun q => ?_, fun q => ?_⟩
      · rw [if_neg] at h
        · exact (Option.some.inj h).symm
        · rintro ⟨a, b⟩; rw [if_pos a] at q; exact q b
      · by_cases a : c.arity = 0
        · rw [if_pos a] at q m; rw [if_pos ⟨a, q⟩] at h
          split at h
          · next l => have := List.length_eq_zero_iff.1 l; subst this; cases h; exact ⟨by simp only [fitAll], fun _ => rfl⟩
          · cases h
        · rw [if_neg a] at q; omega
    · cases h
  | block t vs =>
    simp only at h
    split at h
    · next ht =>
      refine ⟨c.consts + t, ⟨rfl, ht⟩, fun q => ?_, fun q => ?_⟩
      · rw [if_neg] at h
        · exact (Option.some.inj h).symm
        · rintro ⟨a, b⟩; rw [if_neg a] at q; omega
      · by_cases a : c.arity = 0
        · rw [if_pos a] at q m; omega
        · rw [if_neg a] at q; rw [if_pos ⟨a, by omega⟩] at h
          split at h
          · exact ⟨h, fun h => absurd h a⟩
          · cases h
    · cases h

mutual
/-- comp_test is right. -/
theorem test_ok' : ∀ (p : Pat) {path : List Nat} {s t : St} {fails fails' : List Nat} {v u : Val} {tgt : Nat} {r : Option Locals}, compTest Γ path p (s, fails) = some (t, fails') → WF s → Val.at μ path v = some u →
    p.fit Γ μ u = some r → TestOk F W μ v tgt s t fails fails' r
  | .wild, path, s, t, fails, fails', v, u, tgt, r, h, w, hu, hf => by simp only [compTest] at h; cases h; simp only [Pat.fit] at hf; cases hf; exact .refl
  | .var x, path, s, t, fails, fails', v, u, tgt, r, h, w, hu, hf => by simp only [compTest] at h; cases h; simp only [Pat.fit] at hf; cases hf; exact .refl
  | .int n, path, s, t, fails, fails', v, u, tgt, r, h, w, hu, hf => by
    simp only [compTest] at h; cases h
    cases u <;> simp only [Pat.fit] at hf <;> cases hf
    exact constTest_ok w hu (fun a h => h) rfl
  | .bool b, path, s, t, fails, fails', v, u, tgt, r, h, w, hu, hf => by
    simp only [compTest] at h; cases h
    cases u <;> simp only [Pat.fit] at hf <;> cases hf
    next c =>
    have := constTest_ok (F := F) (W := W) (tgt := tgt) (f := fails) (n := if b then 1 else 0) (m := if c then 1 else 0) (r := if c = b then some [] else none) w hu (fun a h => h) (by cases b <;> cases c <;> rfl)
    rw [show (if b then (1 : BitVec 31) else 0).toInt = if b then 1 else 0 by cases b <;> rfl] at this
    exact this
  | .recd fs, path, s, t, fails, fails', v, u, tgt, r, h, w, hu, hf => by
    simp only [compTest] at h
    cases u <;> simp only [Pat.fit] at hf <;> first | exact testRec_ok fs h w hu hf | cases hf
  | .tuple ps, path, s, t, fails, fails', v, u, tgt, r, h, w, hu, hf => by
    simp only [compTest] at h
    cases u with
    | block i vs =>
      cases i with
      | zero =>
        simp only [Pat.fit] at hf
        split at hf
        · exact testAll_ok ps h w hu hf
        · cases hf
      | succ i => simp only [Pat.fit] at hf; cases hf
    | _ => simp only [Pat.fit] at hf; cases hf
  | .con q ps, path, s, t, fails, fails', v, u, tgt, r, h, w, hu, hf => by
    simp only [compTest] at h
    split at h
    · cases h
    next c hk =>
    obtain ⟨j, e, h1, h2⟩ := con_fit hk hf
    have T := conTest_ok (F := F) (W := W) (tgt := tgt) (f := fails) (c := c) (r := _) w ⟨rfl, rfl, rfl, rfl⟩ hu e rfl
    obtain ⟨x0, c1, c2, c3, f3, t3, x3, p3, p0, _⟩ := ConParts.facts w (k := c) (path := path) ⟨rfl, rfl, rfl, rfl⟩
    have l0 := x0.le; have l1 := x0.wf.le
    have To : TestOut s _ fails _ := ⟨x0.trans x3, p3, [(switch c.consts c.blocks (compPath 0 path s)).cp + 1], rfl, by simp, fun x hx => by rw [List.mem_singleton.1 hx, f3]; omega⟩
    by_cases ha : c.arity = 0
    · simp only [if_pos ha] at h h1 h2 T; cases h
      by_cases q : j = c.idx
      · obtain ⟨h2, h3⟩ := h2 q; rw [h3 ha] at h2; simp only [fitAll] at h2; cases h2; rw [if_pos q] at T; exact T
      · rw [if_neg q] at T; rw [h1 q]; exact T
    · simp only [if_neg ha] at h h1 h2 T To x3
      refine TestOk.seq To (testAll_ext ps h x3.wf) T (r2 := r) (fun hn => h1 fun q => by rw [if_pos q] at hn; cases hn) fun ⟨bs, hs⟩ => ?_
      have q : j = c.consts + c.idx := by
        by_cases q : j = c.consts + c.idx
        · exact q
        · rw [if_neg q] at hs; cases hs
      exact ⟨testAll_ok ps h x3.wf hu (h2 q).1, id, id⟩
theorem testAll_ok : ∀ (ps : List Pat) {path : List Nat} {i : Nat} {s t : St} {fails fails' : List Nat} {v u : Val} {tgt : Nat} {r : Option Locals}, testAll Γ path ps i (s, fails) = some (t, fails') → WF s →
    Val.at μ path v = some u → fitAll Γ μ ps u i = some r → TestOk F W μ v tgt s t fails fails' r
  | [], path, i, s, t, fails, fails', v, u, tgt, r, h, w, hu, hf => by simp only [testAll] at h; cases h; simp only [fitAll] at hf; cases hf; exact .refl
  | p :: ps, path, i, s, t, fails, fails', v, u, tgt, r, h, w, hu, hf => by
    simp only [testAll, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨s1, f1⟩, h1, h2⟩ := h
    have x1 := compTest_ext p h1 w
    simp only [fitAll] at hf
    split at hf
    · cases hf
    next u' hu' =>
    have ht : Val.at μ (path ++ [i]) v = some u' := by rw [at_snoc, hu]; exact hu'
    cases hp : p.fit Γ μ u' with
    | none => rw [hp] at hf; cases hf
    | some r1 =>
      rw [hp] at hf
      have T1 : TestOk F W μ v tgt s s1 fails f1 r1 := test_ok' p h1 w ht hp
      cases r1 with
      | none => cases hf; exact T1.seq x1 (testAll_ext ps h2 x1.ext.wf) (r2 := none) (fun _ => rfl) fun ⟨_, h⟩ => by cases h
      | some b =>
        simp only at hf
        cases hr : fitAll Γ μ ps u (i + 1) with
        | none => rw [hr] at hf; cases hf
        | some r2 =>
          rw [hr] at hf
          refine T1.seq x1 (testAll_ext ps h2 x1.ext.wf) (r2 := r2) (fun h => by cases h) fun _ => ⟨testAll_ok ps h2 x1.ext.wf hu hr, ?_, ?_⟩
          · rintro ⟨_, rfl⟩; cases hf; exact ⟨_, rfl⟩
          · rintro rfl; cases hf; rfl
theorem testRec_ok : ∀ (fs : List (String × Pat)) {path : List Nat} {s t : St} {fails fails' : List Nat} {v u : Val} {tgt : Nat} {r : Option Locals}, testRec Γ path fs (s, fails) = some (t, fails') → WF s →
    Val.at μ path v = some u → fitRec Γ μ fs u = some r → TestOk F W μ v tgt s t fails fails' r
  | [], path, s, t, fails, fails', v, u, tgt, r, h, w, hu, hf => by simp only [testRec] at h; cases h; simp only [fitRec] at hf; cases hf; exact .refl
  | (f, p) :: ps, path, s, t, fails, fails', v, u, tgt, r, h, w, hu, hf => by
    simp only [testRec] at h
    split at h
    · cases h
    next i hi =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨s1, f1⟩, h1, h2⟩ := h
    have x1 := compTest_ext p h1 w
    simp only [fitRec, hi, Option.bind_some] at hf
    split at hf
    · cases hf
    next u' hu' =>
    have ht : Val.at μ (path ++ [i]) v = some u' := by rw [at_snoc, hu]; exact hu'
    cases hp : p.fit Γ μ u' with
    | none => rw [hp] at hf; cases hf
    | some r1 =>
      rw [hp] at hf
      have T1 : TestOk F W μ v tgt s s1 fails f1 r1 := test_ok' p h1 w ht hp
      cases r1 with
      | none => cases hf; exact T1.seq x1 (testRec_ext ps h2 x1.ext.wf) (r2 := none) (fun _ => rfl) fun ⟨_, h⟩ => by cases h
      | some b =>
        simp only at hf
        cases hr : fitRec Γ μ ps u with
        | none => rw [hr] at hf; cases hf
        | some r2 =>
          rw [hr] at hf
          refine T1.seq x1 (testRec_ext ps h2 x1.ext.wf) (r2 := r2) (fun h => by cases h) fun _ => ⟨testRec_ok ps h2 x1.ext.wf hu hr, ?_, ?_⟩
          · rintro ⟨_, rfl⟩; cases hf; exact ⟨_, rfl⟩
          · rintro rfl; cases hf; rfl
end

/-! ### The variables -/

/-- comp_bind, from `s` to `t`: the variables of a pattern that has matched are pushed, `bs` in the source. -/
def BindOk (F : Mem) (W : World) (μ : Store) (v : Val) (cap env env' : List String) (n n' : Nat) (s t : St) (bs : Locals) (vars : List String) : Prop :=
  AgreeH F t s.fz t.fz → ∀ (σ x : Spec) (k : Nat) (P : Nat → Spec → Prop) (ρ : Locals) (S : String → Prop), At s x σ → Ok F W μ σ → VR W v (σ.stack (slot (σ.sp.toNat + n))) → σ.sp.toNat + n < 2 ^ 15 - 1 →
    EnvOk W σ env cap ρ S → (∀ j y τ m, k ≤ j → n' = n + m → env'.length = env.length + m → At t y τ → Kept m W σ W τ → Ok F W μ τ → EnvOk W τ env' cap (bs ++ ρ) (fun x => S x ∨ x ∈ vars) → Must F P j y) → Must F P k x

theorem BindOk.refl {v : Val} {cap env : List String} {n : Nat} {s : St} : BindOk F W μ v cap env env n n s s [] [] :=
  fun _ σ x k P ρ S hx O r hl E g => g k x σ 0 (Nat.le_refl _) rfl rfl hx (.refl _ _) O (E.sub fun x h => h.resolve_right (by simp))
theorem BindOk.seq {v : Val} {cap e1 e2 e3 : List String} {n1 n2 n3 : Nat} {s t u : St} {b1 b2 : Locals} {v1 v2 : List String} (x1 : Ext s t) (x2 : Ext t u)
    (h1 : BindOk F W μ v cap e1 e2 n1 n2 s t b1 v1) (h2 : BindOk F W μ v cap e2 e3 n2 n3 t u b2 v2) : BindOk F W μ v cap e1 e3 n1 n3 s u (b2 ++ b1) (v2 ++ v1) := by
  intro ag σ x k P ρ S hx O r hl E g
  refine h1 (ag.left x2) σ x k P ρ S hx O r hl E fun j y τ m hj en el hy kp O1 E1 => ?_
  have hs := kp.sp
  refine h2 (ag.right x1.le) τ y j P _ _ hy O1 (by have := kp.stack _ (by omega) hl; rw [show τ.sp.toNat + n2 = σ.sp.toNat + n1 by omega]; exact r.carry this) (by omega) E1 fun j2 y2 υ m2 hj2 en2 el2 hy2 kq O2 E2 => ?_
  refine g j2 y2 υ (m + m2) (by omega) (by omega) (by omega) hy2 (kp.trans kq) O2 ?_
  rw [List.append_assoc]
  exact E2.sub fun x h => by simp only [List.mem_append] at h; rcases h with h | h | h <;> simp [h]

theorem var_bind {v u : Val} {cap env : List String} {n : Nat} {path : List Nat} {s : St} {z : String} (w : WF s) (hu : Val.at μ path v = some u) :
    BindOk F W μ v cap env (z :: env) n (n + 1) s ((compPath n path s).emit 9) [(z, u)] [z] := by
  intro ag σ x k P ρ S hx O r hl E g
  have x1 := path_ext w n path
  have x2 := (push_ext x1.1.wf).1
  refine path_ok w (ag.left x2) hx O hl r hu fun j y a hj hy ra O1 => ?_
  refine Must.push x1.1.wf (.refl x2.wf) (ag.right x1.1.le) hy fun j2 y2 hj2 rm hy2 => ?_
  have p : 0 < σ.sp.toNat := by have rm : 256 ≤ σ.sp.toNat := rm; omega
  have kp : Kept 1 W σ W ({ σ with accu := a } : Spec).push := by
    have := Kept.push (W := W) (σ := { σ with accu := a }) p
    exact ⟨this.sp, this.extra, this.env, this.stack, this.trap⟩
  refine g j2 y2 _ 1 (by omega) rfl rfl hy2 kp (O1.push p) ?_
  exact (EnvOk.name (E.kept kp) z (by rw [push_top]; exact ra)).sub fun y h => by simpa using h

mutual
theorem bind_ok : ∀ (p : Pat) {path : List Nat} {s t : St} {cap env env' : List String} {n n' : Nat} {v u : Val} {bs : Locals}, compBind Γ path p (env, n, s) = some (env', n', t) → WF s → Val.at μ path v = some u →
    p.fit Γ μ u = some (some bs) → BindOk F W μ v cap env env' n n' s t bs (p.vars [])
  | .wild, path, s, t, cap, env, env', n, n', v, u, bs, h, w, hu, hf => by simp only [compBind] at h; cases h; simp only [Pat.fit] at hf; cases hf; exact .refl
  | .int _, path, s, t, cap, env, env', n, n', v, u, bs, h, w, hu, hf => by
    simp only [compBind] at h; cases h
    cases u <;> simp only [Pat.fit] at hf <;> try contradiction
    split at hf <;> cases hf; exact .refl
  | .bool _, path, s, t, cap, env, env', n, n', v, u, bs, h, w, hu, hf => by
    simp only [compBind] at h; cases h
    cases u <;> simp only [Pat.fit] at hf <;> try contradiction
    split at hf <;> cases hf; exact .refl
  | .var z, path, s, t, cap, env, env', n, n', v, u, bs, h, w, hu, hf => by simp only [compBind] at h; cases h; simp only [Pat.fit] at hf; cases hf; exact var_bind w hu
  | .recd fs, path, s, t, cap, env, env', n, n', v, u, bs, h, w, hu, hf => by
    simp only [compBind] at h
    cases u <;> simp only [Pat.fit] at hf <;> first | exact bindRec_ok fs h w hu hf | cases hf
  | .tuple ps, path, s, t, cap, env, env', n, n', v, u, bs, h, w, hu, hf => by
    simp only [compBind] at h
    cases u with
    | block i vs =>
      cases i with
      | zero =>
        simp only [Pat.fit] at hf
        split at hf
        · exact bindAll_ok ps h w hu hf
        · cases hf
      | succ i => simp only [Pat.fit] at hf; cases hf
    | _ => simp only [Pat.fit] at hf; cases hf
  | .con q ps, path, s, t, cap, env, env', n, n', v, u, bs, h, w, hu, hf => by
    simp only [compBind] at h
    cases hk : Γ.ctors q with
    | none => simp only [Pat.fit, hk] at hf; cases hf
    | some c =>
      obtain ⟨j, _, h1, h2⟩ := con_fit hk hf
      refine bindAll_ok ps h w hu (h2 ?_).1
      exact Classical.byContradiction fun g => by have := h1 g; cases this
theorem bindAll_ok : ∀ (ps : List Pat) {path : List Nat} {i : Nat} {s t : St} {cap env env' : List String} {n n' : Nat} {v u : Val} {bs : Locals}, bindAll Γ path ps i (env, n, s) = some (env', n', t) → WF s →
    Val.at μ path v = some u → fitAll Γ μ ps u i = some (some bs) → BindOk F W μ v cap env env' n n' s t bs (varsAll ps [])
  | [], path, i, s, t, cap, env, env', n, n', v, u, bs, h, w, hu, hf => by simp only [bindAll] at h; cases h; simp only [fitAll] at hf; cases hf; exact .refl
  | p :: ps, path, i, s, t, cap, env, env', n, n', v, u, bs, h, w, hu, hf => by
    simp only [bindAll, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨e1, n1, s1⟩, h1, h2⟩ := h
    have x1 := (compBind_ext p h1 w).1
    simp only [fitAll] at hf
    split at hf
    · cases hf
    next u' hu' =>
    have ht : Val.at μ (path ++ [i]) v = some u' := by rw [at_snoc, hu]; exact hu'
    split at hf
    · cases hf
    · cases hf
    next b hp =>
    split at hf
    · cases hf
    · cases hf
    next b' hr =>
    cases hf
    rw [show varsAll (p :: ps) [] = varsAll ps [] ++ p.vars [] by simp only [varsAll]; exact varsAll_app ps _]
    exact BindOk.seq x1 (bindAll_ext ps h2 x1.wf).1 (bind_ok p h1 w ht hp) (bindAll_ok ps h2 x1.wf hu hr)
theorem bindRec_ok : ∀ (fs : List (String × Pat)) {path : List Nat} {s t : St} {cap env env' : List String} {n n' : Nat} {v u : Val} {bs : Locals}, bindRec Γ path fs (env, n, s) = some (env', n', t) → WF s →
    Val.at μ path v = some u → fitRec Γ μ fs u = some (some bs) → BindOk F W μ v cap env env' n n' s t bs (varsRec fs [])
  | [], path, s, t, cap, env, env', n, n', v, u, bs, h, w, hu, hf => by simp only [bindRec] at h; cases h; simp only [fitRec] at hf; cases hf; exact .refl
  | (f, p) :: ps, path, s, t, cap, env, env', n, n', v, u, bs, h, w, hu, hf => by
    simp only [bindRec] at h
    split at h
    · cases h
    next i hi =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨e1, n1, s1⟩, h1, h2⟩ := h
    have x1 := (compBind_ext p h1 w).1
    simp only [fitRec, hi, Option.bind_some] at hf
    split at hf
    · cases hf
    next u' hu' =>
    have ht : Val.at μ (path ++ [i]) v = some u' := by rw [at_snoc, hu]; exact hu'
    split at hf
    · cases hf
    · cases hf
    next b hp =>
    split at hf
    · cases hf
    · cases hf
    next b' hr =>
    cases hf
    rw [show varsRec ((f, p) :: ps) [] = varsRec ps [] ++ p.vars [] by simp only [varsRec]; exact varsRec_app ps _]
    exact BindOk.seq x1 (bindRec_ext ps h2 x1.wf).1 (bind_ok p h1 w ht hp) (bindRec_ok ps h2 x1.wf hu hr)
end

end Ml
