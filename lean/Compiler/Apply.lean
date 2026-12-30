import Compiler.Return
/- Applying a function: GRAB, RESTART, and the body. -/
namespace Ml
open Vm St
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option autoImplicit false

variable {F : Mem} {σ τ : Spec} {W W' W0 : World} {σ0 : Spec} {μ : Store} {P : Nat → Spec → Prop} {k q N : Nat} {ap : Val → List Val → Store → Res}

/-! ### Parameters -/

@[simp] theorem hide_len : ∀ ps : List String, (hideDups ps).length = ps.length
  | [] => rfl
  | x :: r => by simp [hideDups, hide_len r]
theorem hide_mem {x : String} (hx : x ≠ "") : ∀ {ps : List String}, x ∈ hideDups ps ↔ x ∈ ps
  | [] => by simp [hideDups]
  | y :: r => by
    simp only [hideDups, List.mem_cons, hide_mem hx]
    by_cases h : y ∈ r
    · rw [if_pos h]; exact ⟨fun g => .inr (g.resolve_left hx), fun g => .inr (g.elim (fun e => e ▸ h) id)⟩
    · rw [if_neg h]
theorem look_out {x : String} : ∀ {ps : List String} {as : List Val} {R : Locals}, x ∉ ps → ((ps.zip as).reverse ++ R).lookup x = R.lookup x
  | [], as, R, _ => by simp
  | y :: r, [], R, _ => by simp
  | y :: r, a :: as, R, h => by
    simp only [List.mem_cons, not_or] at h
    simp only [List.zip_cons_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
    rw [look_out h.2]
    have : (x == y) = false := by simp [h.1]
    simp [List.lookup, this]
theorem look_in {x : String} (hx : x ≠ "") : ∀ {ps : List String} {as : List Val} {R : Locals} {i : Nat}, ps.length = as.length → stackIdx (hideDups ps) x = some i →
    ∃ v, as[i]? = some v ∧ ((ps.zip as).reverse ++ R).lookup x = some v
  | [], as, R, i, _, h => by cases h
  | y :: r, [], R, i, l, h => by simp at l
  | y :: r, a :: as, R, i, l, h => by
    simp only [List.zip_cons_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
    simp only [hideDups, stackIdx] at h
    by_cases c : (if y ∈ r then "" else y) = x
    · rw [if_pos c] at h; cases h
      by_cases m : y ∈ r
      · rw [if_pos m] at c; exact absurd c.symm hx
      · rw [if_neg m] at c; subst c
        exact ⟨a, rfl, by rw [look_out m]; simp [List.lookup]⟩
    · rw [if_neg c] at h
      obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨v, h1, h2⟩ := look_in hx (R := (y, a) :: R) (by simpa using l) hj
      exact ⟨v, by simpa using h1, h2⟩

/-- What the body sees when it starts. -/
theorem body_env {c : Fn} {k0 : Nat} {caps : List String} {a : BitVec 18} {as : List Val} {n : Nat} (en : σ.env = .block a) (o : W.obj a = some (.clo c k0 caps none))
    (O : ObjOk F W μ σ.heap a n (.clo c k0 caps none)) (l : as.length = c.ps.length) (sl : Slots W σ σ.sp.toNat as) (hl : σ.sp.toNat + c.ps.length < 2 ^ 15) :
    EnvOk W σ (hideDups c.ps) caps (inside c.Γ c.ps c.ρ c.grp as) (Uses c.b) := by
  obtain ⟨_, _, _, _, _, m6, _, m8⟩ := O
  refine ⟨by simpa using hl, fun x i _ hx h => ?_, fun x u hx h hc => ?_, fun x u hx h hc => ?_⟩
  · obtain ⟨v, h1, h2⟩ := look_in hx l.symm h (R := c.outer)
    exact ⟨v, h2, sl i v h1⟩
  · rw [hide_mem hx] at h
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hc
    obtain ⟨y, _, r⟩ := m8 i x hi
    obtain ⟨v, r1, _⟩ := r (.inl rfl)
    exact ⟨c, k0, a, v, en, o, by rw [← r1]; exact look_out h, r1⟩
  · rw [hide_mem hx] at h
    rw [show (inside c.Γ c.ps c.ρ c.grp as).lookup x = c.outer.lookup x from look_out h]
    exact (m6 x u h).resolve_left hc

/-! ### Too few arguments -/

theorem ret_extra (s : Spec) (e : BitVec 8) : Spec.ret { s with extra := e } = Spec.ret s := rfl

theorem word_nat {n : Nat} (h : n < 2 ^ 32) : (word n).toNat = n := by simp only [word, BitVec.toNat_ofInt]; omega

theorem alloc_val {s : Spec} {size : Nat} {tag : BitVec 8} {f : Nat → Cell} {v : Nat → Value} {k : Spec → Outcome} (h : size < 65536) (hf : ∀ i, f i = .val (v i)) :
    s.alloc size tag f k = if s.hp.toNat + size + 1 > s.limit.toNat then .heapFull else k (allocd s size tag v) := by
  rw [Spec.alloc, if_neg (by omega), show f = fun i => .val (v i) from funext hf]; rfl

/-- The fields of a function that waits for arguments. -/
def papVal (σ : Spec) : Nat → Value
  | 0 => .code (σ.pc - 1)
  | 1 => .int 2
  | 2 => σ.env
  | i + 3 => σ.stack (σ.sp + BitVec.ofNat 15 i)

theorem grab_run {k0 n : Nat} (h1 : F.get k0 = some (word (42 : Nat))) (h2 : F.get (k0 + 1) = some (word (n : Nat))) (hn : σ.extra.toNat < n) (hn' : n < 256) (pc : σ.pc = loc k0) :
    Step F σ (if σ.hp.toNat + (4 + σ.extra.toNat) + 1 > σ.limit.toNat then .heapFull else
      Spec.ret { allocd σ (4 + σ.extra.toNat) closureTag (papVal σ) with sp := σ.sp + BitVec.ofNat 15 (1 + σ.extra.toNat) }) := by
  have e : (F.code (σ.pc + 1)).toNat = n := by rw [pc, loc_one, (F.of_get h2).1]; exact word_nat (by omega)
  have := step_loc (σ := σ) h1 (op := .grab) rfl
  rw [at_self pc] at this
  refine this.eq ?_
  simp only [exec, e]; rw [if_neg (by omega), alloc_val (v := papVal σ) (by omega) (fun i => by rcases i with _ | _ | _ | i <;> rfl)]; rfl

/-- The fields of a new block. -/
theorem new_cell {n : Nat} {tag : BitVec 8} {v : Nat → Value} {i : Nat} (hn : σ.hp.toNat + n + 1 ≤ 2 ^ 18) (hi : i < n) : (allocd σ n tag v).heap (cellAt σ.hp i) = .val (v i) := by
  have := lay_nat σ.heap σ.hp (n + 1) (fun i => if i = 0 then Cell.hdr (BitVec.ofNat 16 n) tag else .val (v (i - 1))) (i := i + 1) (by omega) (by omega)
  rw [← cell_A, show σ.hp.toNat + 1 + i = σ.hp.toNat + (i + 1) by omega]
  exact this.trans (by rw [if_neg (by omega)]; rfl)

/-- GRAB, with too few arguments: a block that holds them. -/
theorem grab_few' {k0 n : Nat} {c : Fn} {caps : List String} {a : BitVec 18} {as : List Val} (hk : 1 ≤ k0) (h1 : F.get k0 = some (word (42 : Nat))) (h2 : F.get (k0 + 1) = some (word (n : Nat)))
    (hn : n + 1 = c.ps.length) (O : Ok F W μ σ) (en : σ.env = .block a) (o : W.obj a = some (.clo c k0 caps none)) (sl : Slots W σ σ.sp.toNat as) (ex : σ.extra.toNat + 1 = as.length)
    (few : as.length < c.ps.length) (pc : σ.pc = loc k0) (T : Tail W0 σ0 q [] (List.replicate as.length "") W { σ with extra := 0#8 })
    (g : ∀ j y, k ≤ j → Post F W0 σ0 q [] (.ret (c.part as)) μ y → Must F P j y) (nf : σ.step F.code ≠ .heapFull) : ∃ u, Step F σ (.next u) ∧ Must F P (k + 1) u := by
  have hps := ((O.mem a _ o).2.2.2.2.1).2
  have hsp := T.sp; simp only [List.length_replicate] at hsp
  obtain ⟨p, en', x, fr⟩ := T.frame
  have hr := fr.room
  have run := grab_run h1 h2 (by omega) (by omega) pc
  have room : ¬ σ.hp.toNat + (4 + σ.extra.toNat) + 1 > σ.limit.toNat := fun h => nf (by rw [run.2, if_pos h])
  rw [if_neg room] at run
  have sz : 4 + σ.extra.toNat = 3 + as.length := by omega
  have hlim : σ.limit.toNat < 2 ^ 18 := by have := F.fits; obtain ⟨_, h⟩ := O.fit; omega
  have ha : a ≠ σ.hp := fun h => by rw [h, O.hp_new] at o; cases o
  have cell : ∀ i, i < 3 + as.length → (allocd σ (4 + σ.extra.toNat) closureTag (papVal σ)).heap (cellAt σ.hp i) = .val (papVal σ i) :=
    fun i hi => new_cell (by omega) (by omega)
  have O' := alloc_ok O (n := 4 + σ.extra.toNat) (tag := closureTag) (v := papVal σ) (o := .pap c as k0 caps) (by omega) (by omega) scanned_clos.1 scanned_clos.2
    (fun i hi => by
      rcases i with _ | _ | _ | i
      · exact G.code _
      · exact G.int _
      · exact O.env
      · show G F W σ (σ.stack (σ.sp + BitVec.ofNat 15 i)); rw [← slot_sp]; exact O.stk (by omega) (by omega)) ⟨fun l _ h => (by cases h), fun _ _ h => (by cases h), id⟩
    ⟨sz, by rw [cell 0 (by omega)]; show Cell.val (.code (σ.pc - 1)) = _
            rw [pc, show loc k0 - 1 = loc (k0 - 1) by rw [show loc k0 = loc (k0 - 1) + 1 by rw [loc_one]; congr 1; omega, BitVec.add_sub_cancel]],
      by omega, few, ⟨a, by rw [cell 2 (by omega)]; exact congrArg Cell.val en, by simp only [World.add, if_neg ha]; exact o⟩,
      fun j v hv => ⟨_, cell _ (by have := (List.getElem?_eq_some_iff.mp hv).1; omega), by
        rw [show 3 + j = j + 3 by omega]; show VR _ v (σ.stack (σ.sp + BitVec.ofNat 15 j)); rw [← slot_sp]
        exact (sl j v hv).carry (carry_add O _)⟩⟩
  have en : (σ.sp + BitVec.ofNat 15 (1 + σ.extra.toNat)).toNat = q := by rw [add_nat (by omega)]; omega
  have O2 : Ok F (W.add σ.hp (.pap c as k0 caps)) μ { allocd σ (4 + σ.extra.toNat) closureTag (papVal σ) with sp := σ.sp + BitVec.ofNat 15 (1 + σ.extra.toNat), extra := 0#8 } :=
    O'.regs rfl rfl rfl rfl O'.accu O'.env fun i h h' => O'.stk (by have h : (σ.sp + BitVec.ofNat 15 (1 + σ.extra.toNat)).toNat ≤ i := h; show σ.sp.toNat ≤ i; omega) h'
  have T2 : Tail W0 σ0 q [] [] (W.add σ.hp (.pap c as k0 caps)) { allocd σ (4 + σ.extra.toNat) closureTag (papVal σ) with sp := σ.sp + BitVec.ofNat 15 (1 + σ.extra.toNat), extra := 0#8 } :=
    ⟨en, rfl, fun i v h => by simp at h, fun i h1 h2 => (T.below i h1 h2).trans (carry_add O _), T.frame, T.trap⟩
  rcases back_ok (v := c.part as) O2 T2 ⟨σ.hp, k0, caps, rfl, by simp [World.add]⟩ with h | ⟨z, e, h⟩
  · exact absurd rfl h.1
  · refine ⟨z, run.eq ?_, g _ z (by omega) h⟩
    rw [← e]; simp only [Spec.back, if_true]; rfl

theorem grab_few {k0 n : Nat} {c : Fn} {caps : List String} {a : BitVec 18} {as : List Val} (hk : 1 ≤ k0) (h1 : F.get k0 = some (word (42 : Nat))) (h2 : F.get (k0 + 1) = some (word (n : Nat)))
    (hn : n + 1 = c.ps.length) (O : Ok F W μ σ) (en : σ.env = .block a) (o : W.obj a = some (.clo c k0 caps none)) (sl : Slots W σ σ.sp.toNat as) (ex : σ.extra.toNat + 1 = as.length)
    (few : as.length < c.ps.length) (pc : σ.pc = loc k0) (T : Tail W0 σ0 q [] (List.replicate as.length "") W { σ with extra := 0#8 })
    (g : ∀ j y, k ≤ j → Post F W0 σ0 q [] (.ret (c.part as)) μ y → Must F P j y) : Must F P k σ := by
  have run := grab_run h1 h2 (σ := σ) (by omega) (by have := ((O.mem a _ o).2.2.2.2.1).2; omega) pc
  by_cases full : σ.hp.toNat + (4 + σ.extra.toNat) + 1 > σ.limit.toNat
  · rw [if_pos full] at run
    refine Must.collect O run fun W' σ' O' kp _ pc' nf => ?_
    have ev := kp.env; rw [en] at ev
    obtain ⟨a', e', o'⟩ := ev _ o
    have hs : σ'.sp.toNat = σ.sp.toNat := kp.sp
    have hsp := T.sp; simp only [List.length_replicate] at hsp
    obtain ⟨p, en', x, fr⟩ := T.frame
    have hr := fr.room
    refine grab_few' hk h1 h2 hn O' e' o' ?_ (by rw [kp.extra]; exact ex) few (pc'.trans pc) ?_ g nf
    · rw [hs]; exact sl.kept kp (Nat.le_refl _) (by simp at hr; omega)
    · exact ⟨by rw [show ({ σ' with extra := 0#8 } : Spec).sp.toNat = σ.sp.toNat from hs]; exact T.sp, rfl, fun i v h => by simp at h,
        T.below.trans (σ := { σ with extra := 0#8 }) (τ := { σ' with extra := 0#8 }) (n := 0) ⟨hs, rfl, kp.env, kp.stack, kp.trap⟩ (by simp; omega), T.frame, kp.trap.trans T.trap⟩
  · obtain ⟨u, st, m⟩ := grab_few' hk h1 h2 hn O en o sl ex few pc T g (fun h => by rw [run.2, if_neg full] at h; exact absurd h (by unfold Spec.ret; split <;> (try split) <;> simp))
    exact .step st m

/-! ### The body -/

/-- A function's body, run with as many arguments as it takes; `bs` are those left over. -/
theorem run_body (C : ∀ e : Expr, e.ok → Correct F ap N e) {c : Fn} {k0 : Nat} {caps : List String} {a : BitVec 18} {as bs : List Val} {pc0 : Nat}
    (hpc : pc0 = if c.ps.length > 1 then k0 + 2 else k0)
    (O : Ok F W μ σ) (en : σ.env = .block a) (o : W.obj a = some (.clo c k0 caps none)) (l : as.length = c.ps.length) (sl : Slots W σ σ.sp.toNat as)
    (T : Tail W0 σ0 q bs (hideDups c.ps) W σ)
    (D : Ends F P N (Post F W0 σ0 q bs) k (evalE ap N c.Γ c.b (inside c.Γ c.ps c.ρ c.grp as) μ)) : Must F P k (σ.at pc0) := by
  obtain ⟨m1, m2, mo⟩ := O.mem a _ o
  have mo' := mo
  obtain ⟨_, _, _, bok, code, _⟩ := mo
  cases code with
  | mk s t Q w0 n0 h1 h2 hc ag hq hi =>
    have hcp : s.cp = pc0 := by
      simp only [hide_len] at h1 h2
      by_cases g : c.ps.length > 1
      · rw [hpc, if_pos g]; exact (h1 g).2.2.2.2
      · rw [hpc, if_neg g]; exact h2 (by omega)
    obtain ⟨p, en', x, fr⟩ := T.frame
    have hr := fr.room; have hsp := T.sp; simp only [hide_len] at hsp
    have x1 := comp_ext c.b hc w0
    have hfz : s.fz = s.cp := by rw [St.fz, n0]; rfl
    have rk := return_keeps x1.wf (hideDups c.ps).length _ rfl
    have ag1 : AgreeH F t s.fz t.fz := fun w u1 u2 hw => by
      rw [ag w (by omega) (by omega) (by simpa using hw), rk.2 w u2]
    have E := body_env en o mo' l sl (by omega)
    rcases room_or σ with rm | f
    case inr => exact .full f
    rw [← hcp]
    refine C c.b bok c.Γ caps true (hideDups c.ps) s t hc w0 ag1 (fun it hm hp => ⟨_, hq it hm (by omega), hi it hm (by omega)⟩) W _ σ _ μ k P (Post F W0 σ0 q bs)
      ((at_none n0).2 ⟨rfl, rm⟩) O E (fun _ => ⟨W0, σ0, q, bs, rfl, T⟩) ?_
    revert D
    generalize evalE ap N c.Γ c.b (inside c.Γ c.ps c.ρ c.grp as) μ = r
    intro D
    have D : Ends F P N (Post F W0 σ0 q bs) k (r.bind .val) := by cases r <;> exact D
    refine D.bind (fun v μ' j y hj hy D => ?_) fun v μ' y h => h.elim T.raised (·.2)
    rcases hy with ⟨W1, τ, hy, rv, kp, O1⟩ | ⟨_, h⟩
    · exact Must.return x1.wf rfl hy O1 (T.kept kp) rv (ag.right (by have := x1.le; omega)) fun j y hj h => D j y hj h
    · exact D j y (Nat.le_refl _) h

/-! ### RESTART -/

theorem hdr_of {a : BitVec 18} (h : 0 < bsize σ a.toNat) : ∃ n t, σ.heap a = .hdr n t ∧ n.toNat = bsize σ a.toNat := by
  unfold bsize at h ⊢; rw [A_of] at h ⊢
  cases e : σ.heap a with
  | hdr n t => exact ⟨n, t, rfl, rfl⟩
  | _ => rw [e] at h; exact absurd h (Nat.lt_irrefl _)

/-- RESTART puts the arguments that a function already has back on the stack. -/
theorem restart_ok {k0 : Nat} {c : Fn} {caps : List String} {a : BitVec 18} {had as : List Val} (h1 : F.get (k0 - 1) = some (word (41 : Nat)))
    (O : Ok F W μ σ) (en : σ.env = .block a) (o : W.obj a = some (.pap c had k0 caps)) (hk : 1 ≤ k0) (sl : Slots W σ σ.sp.toNat as) (ex : σ.extra.toNat + 1 = as.length)
    (pc : σ.pc = loc (k0 - 1)) (hl : σ.sp.toNat + as.length ≤ 2 ^ 15 - 1)
    (g : ∀ y, y.pc = loc k0 → (∃ b, y.env = .block b ∧ W.obj b = some (.clo c k0 caps none)) → y.sp.toNat + had.length = σ.sp.toNat → y.extra.toNat + 1 = had.length + as.length →
      Slots W y y.sp.toNat (had ++ as) → (∀ i, σ.sp.toNat ≤ i → i < 2 ^ 15 → y.stack (slot i) = σ.stack (slot i)) → Ok F W μ y → y.trap = σ.trap → Must F P (k + 1) y) : Must F P k σ := by
  rcases room_or σ with rm | f
  case inr => exact .full f
  have rm : 256 ≤ σ.sp.toNat := rm
  obtain ⟨m1, m2, n1, f0, pos, few, ⟨b, f2, ob⟩, f3⟩ := O.mem a _ o
  have hps := ((O.mem b _ ob).2.2.2.2.1).2
  obtain ⟨sz, tg, eh, hn⟩ := hdr_of (σ := σ) (a := a) (by omega)
  rw [n1] at hn
  have S := step_loc (σ := σ) h1 (op := .restart) rfl
  rw [at_self pc] at S
  have a3 : a + 3 = cellAt a 2 := by simp only [cellAt, BitVec.add_assoc]; rfl
  have a4 : ∀ i, a + 4 + BitVec.ofNat 18 i = cellAt a (3 + i) := fun i => by
    apply BitVec.eq_of_toNat_eq
    have e1 : (1 : BitVec 18).toNat = 1 := rfl
    have e4 : (4 : BitVec 18).toNat = 4 := rfl
    simp only [cellAt, BitVec.toNat_add, BitVec.toNat_ofNat, e1, e4]; omega
  have nn : sz.toNat - 3 = had.length := by omega
  have all : ((List.range had.length).all fun i => (σ.heap (cellAt a (3 + i))).isVal) = true := by
    rw [List.all_eq_true]; intro i hi
    rw [List.mem_range] at hi
    obtain ⟨y, hy, _⟩ := f3 i had[i] (List.getElem?_eq_getElem hi)
    rw [hy]; rfl
  have gv : ∀ i, i < had.length → G F W σ (σ.heap (cellAt a (3 + i))).get := fun i hi => by
    obtain ⟨y, hy, _⟩ := f3 i had[i] (List.getElem?_eq_getElem hi)
    have := O.fld o (by rw [n1]; omega) hy
    rw [hy]; exact this
  by_cases cr : σ.extra.toNat + had.length < 256
  · have hsp : (σ.sp - BitVec.ofNat 15 had.length).toNat = σ.sp.toNat - had.length := by
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show had.length < 2 ^ 15 by omega)]; have := σ.sp.isLt; omega
    have lay1 : ∀ i, i < had.length → lay σ.stack (σ.sp - BitVec.ofNat 15 had.length) had.length (fun i => (σ.heap (cellAt a (3 + i))).get) (slot (σ.sp.toNat - had.length + i)) =
        (σ.heap (cellAt a (3 + i))).get := fun i hi => by
      have : (slot (σ.sp.toNat - had.length + i) - (σ.sp - BitVec.ofNat 15 had.length)).toNat = i := by
        rw [BitVec.toNat_sub, hsp, slot_nat (by have := σ.sp.isLt; omega)]; have := σ.sp.isLt; omega
      unfold lay; rw [this, if_pos hi]
    have lay2 : ∀ i, σ.sp.toNat ≤ i → i < 2 ^ 15 → lay σ.stack (σ.sp - BitVec.ofNat 15 had.length) had.length (fun i => (σ.heap (cellAt a (3 + i))).get) (slot i) = σ.stack (slot i) := fun i h h' => by
      unfold lay; rw [if_neg]
      rw [BitVec.toNat_sub, hsp, slot_nat h']; omega
    generalize hL : lay σ.stack (σ.sp - BitVec.ofNat 15 had.length) had.length (fun i => (σ.heap (cellAt a (3 + i))).get) = L at lay1 lay2
    refine .step (u := { σ with pc := loc k0, sp := σ.sp - BitVec.ofNat 15 had.length, env := .block b, extra := BitVec.ofNat 8 (σ.extra.toNat + had.length), stack := L }) (S.eq ?_) (g _ rfl ⟨b, rfl, ob⟩ ?_ ?_ ?_ lay2 ?_ rfl)
    · simp only [exec, en, eh, nn, a3, a4, f2]
      rw [if_pos ⟨by omega, cr, rfl, all⟩, pc, loc_one, show k0 - 1 + 1 = k0 by omega, ← hL]; rfl
    · show (σ.sp - BitVec.ofNat 15 had.length).toNat + _ = _; omega
    · show (BitVec.ofNat 8 (σ.extra.toNat + had.length)).toNat + 1 = _
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    · intro i v hv
      show VR W v (L (slot ((σ.sp - BitVec.ofNat 15 had.length).toNat + i)))
      rw [hsp]
      by_cases h : i < had.length
      · rw [List.getElem?_append_left h] at hv
        rw [lay1 i h]
        obtain ⟨y, hy, r⟩ := f3 i v hv
        rw [hy]; exact r
      · rw [List.getElem?_append_right (by omega)] at hv
        have := (List.getElem?_eq_some_iff.mp hv).1
        rw [lay2 _ (by omega) (by omega)]
        have := sl _ v hv
        rw [show σ.sp.toNat - had.length + i = σ.sp.toNat + (i - had.length) by omega]; exact this
    · refine O.regs rfl rfl rfl rfl O.accu (O.fld o (by rw [n1]; omega) f2) fun i h h' => ?_
      have h : (σ.sp - BitVec.ofNat 15 had.length).toNat ≤ i := h
      rw [hsp] at h
      show G F W σ (L (slot i))
      by_cases q : i < σ.sp.toNat
      · have := lay1 (i - (σ.sp.toNat - had.length)) (by omega)
        rw [show σ.sp.toNat - had.length + (i - (σ.sp.toNat - had.length)) = i by omega] at this
        rw [this]; exact gv _ (by omega)
      · rw [lay2 i (by omega) (by omega)]; exact O.stk (by omega) h'
  · refine .crowded ⟨by omega, S.eq ?_, .restart, ?_, by simp⟩
    · simp only [exec, en, eh, nn]; rw [if_neg]; exact fun h => cr h.2.1
    · rw [pc, (F.of_get h1).1]; rfl

/-! ### Rounds -/

theorem with_round (body) (m : Nat) (c : Fn) (had args : List Val) (μ : Store) :
    rounds body (m + 1) (c.with had) args μ = rounds.round body m c.Γ c.ps c.b c.ρ c.grp (had ++ args) μ := by
  unfold Fn.with
  split
  · next h => subst h; simp only [Fn.val, rounds, List.nil_append]
  · simp only [Fn.part, rounds]

/-- **Applying a function is right**, if the code generator is right about the bodies. -/
theorem rounds_ok (C : ∀ e : Expr, e.ok → Correct F ap N e) : ∀ (m : Nat) (v : Val) (args bs : List Val) (y : Spec) (q : Nat) (W : World) (μ : Store) (k : Nat), args ≠ [] → args.length ≤ m →
    NotFn v ∨ (Enters W v (args ++ bs) q y ∧ Ok F W μ y ∧ Below W0 σ0 (q + args.length + bs.length) W y ∧ (∃ p en x, Frame σ0 (q + args.length + bs.length) p en x) ∧ y.trap = σ0.trap) →
    Ends F P N (Post F W0 σ0 (q + args.length) bs) k (rounds (fun Γ ps b ρ grp args μ => evalE ap N Γ b (inside Γ ps ρ grp args) μ) m v args μ) → Must F P k y := by
  intro m
  induction m with
  | zero => intro v args bs y q W μ k ne l _ _; exact absurd (List.length_eq_zero_iff.mp (by omega)) ne
  | succ m ih =>
    intro v args bs y q W μ k ne l h D
    rcases h with h | ⟨ent, O, bl, ⟨p, en', x, fr⟩, tr⟩
    · cases v <;> first | exact absurd h id | (simp only [rounds] at D; exact D.elim)
    have hr := fr.room
    have hargs : 0 < args.length := List.length_pos_iff.mpr ne
    -- once all the arguments there are are on the stack
    have direct : ∀ (y : Spec) (k : Nat) (c : Fn) (had : List Val) (k0 : Nat) (caps : List String) (a : BitVec 18), y.env = .block a → W.obj a = some (.clo c k0 caps none) → y.pc = loc k0 →
        y.sp.toNat + had.length = q → y.extra.toNat + 1 = had.length + (args ++ bs).length → (had.length < c.ps.length ∨ had = []) → Slots W y y.sp.toNat (had ++ (args ++ bs)) →
        Ok F W μ y → Below W0 σ0 (q + args.length + bs.length) W y → y.trap = σ0.trap →
        Ends F P N (Post F W0 σ0 (q + args.length) bs) k (rounds.round (fun Γ ps b ρ grp args μ => evalE ap N Γ b (inside Γ ps ρ grp args) μ) m c.Γ c.ps c.b c.ρ c.grp (had ++ args) μ) → Must F P k y := by
      intro y k c had k0 caps a en o pc sp ex hd sl O bl tr D
      obtain ⟨_, _, mo⟩ := O.mem a _ o
      obtain ⟨_, _, hps, _, code, _⟩ := mo
      have hhad : had.length < c.ps.length := hd.elim id fun h => by rw [h]; exact hps.1
      simp only [List.length_append] at ex
      have cw : c.ps.length > 1 → 1 ≤ k0 ∧ F.get k0 = some (word (42 : Nat)) ∧ F.get (k0 + 1) = some (word (c.ps.length - 1 : Nat)) := fun g => by
        cases code with
        | mk s t Q w0 n0 h1 => simp only [hide_len] at h1; exact ⟨(h1 g).1, (h1 g).2.2.1, (h1 g).2.2.2.1⟩
      have sl' : Slots W y y.sp.toNat (had ++ args) := fun i v hv => sl i v (by
        rw [← List.append_assoc, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hv).1]; exact hv)
      unfold rounds.round at D
      by_cases few : (had ++ args).length < c.ps.length
      · rw [if_pos few] at D
        have few' := few; simp only [List.length_append] at few'
        by_cases hb : bs = []
        · subst hb
          simp only [List.length_nil, Nat.add_zero] at bl fr ex few'
          obtain ⟨g1, g2, g3⟩ := cw (by omega)
          refine grab_few g1 g2 g3 (by omega) O en o sl' (by simp; omega) few pc ⟨by simp; omega, rfl, fun i v h => by simp at h, bl, ⟨p, en', x, fr⟩, tr⟩ fun j z hj hz => D j z hj hz
        · refine D k y (Nat.le_refl _) ?_
          rw [Post.ret]; rw [if_neg hb]
          refine .inr ⟨W, O, .direct c (had ++ args) k0 caps a ?_ en o pc (by simp; omega) (by simp; omega) (.inl few) (by rw [List.append_assoc]; exact sl), bl, tr⟩
          unfold Fn.with; rw [if_neg (by simp [ne])]; rfl
      · rw [if_neg few] at D
        have few' := few; simp only [List.length_append] at few'
        -- GRAB leaves the rest
        have hlen : ((had ++ args).drop c.ps.length ++ bs).length + c.ps.length = y.extra.toNat + 1 := by simp; omega
        have cut : had ++ (args ++ bs) = (had ++ args).take c.ps.length ++ ((had ++ args).drop c.ps.length ++ bs) := by
          rw [← List.append_assoc, ← List.append_assoc (List.take _ _), List.take_append_drop]
        have go : ∀ k (y' : Spec), y'.sp = y.sp → y'.env = y.env → y'.stack = y.stack → y'.trap = y.trap → y'.extra.toNat = ((had ++ args).drop c.ps.length ++ bs).length → Ok F W μ y' →
            Ends F P N (Post F W0 σ0 (y.sp.toNat + c.ps.length) ((had ++ args).drop c.ps.length ++ bs)) k (evalE ap N c.Γ c.b (inside c.Γ c.ps c.ρ c.grp ((had ++ args).take c.ps.length)) μ) →
            Must F P k (y'.at (if c.ps.length > 1 then k0 + 2 else k0)) := by
          intro k y' e1 e2 e3 et e4 O' D
          have q2 : y.sp.toNat + c.ps.length + ((had ++ args).drop c.ps.length ++ bs).length = q + args.length + bs.length := by simp; omega
          refine run_body C rfl O' (e2.trans en) o (as := (had ++ args).take c.ps.length) (by simp; omega) ?_ ⟨by simp [e1], e4, ?_, ?_, ⟨p, en', x, ?_⟩, et.trans tr⟩ D
          · intro i v hv; rw [e1, e3]
            exact sl i v (by rw [cut, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hv).1]; exact hv)
          · intro i v hv; rw [e3, Nat.add_assoc]
            have : ((had ++ args).take c.ps.length).length = c.ps.length := by simp; omega
            exact sl _ v (by rw [cut, List.getElem?_append_right (by omega), this, Nat.add_sub_cancel_left]; exact hv)
          · rw [q2]; intro i h1 h2; rw [e3]; exact bl i h1 h2
          · rw [q2]; exact fr
        have grab : ∀ k, (∀ k', k ≤ k' → Ends F P N (Post F W0 σ0 (y.sp.toNat + c.ps.length) ((had ++ args).drop c.ps.length ++ bs)) k'
            (evalE ap N c.Γ c.b (inside c.Γ c.ps c.ρ c.grp ((had ++ args).take c.ps.length)) μ)) → Must F P k y := by
          intro k D
          by_cases g : c.ps.length > 1
          · obtain ⟨g1, g2, g3⟩ := cw g
            have S := step_loc (σ := y) g2 (op := .grab) rfl
            have e : (F.code (y.pc + 1)).toNat = c.ps.length - 1 := by rw [pc, loc_one, (F.of_get g3).1]; exact word_nat (by omega)
            rw [at_self pc] at S
            have hx := y.extra.isLt
            have := go (k + 1) { y with extra := BitVec.ofNat 8 (y.extra.toNat - (c.ps.length - 1)) } rfl rfl rfl rfl
              (by show (BitVec.ofNat 8 (y.extra.toNat - (c.ps.length - 1))).toNat = _; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
              (O.regs rfl rfl rfl rfl O.accu O.env fun i h h' => O.stk h h') (D _ (by omega))
            rw [if_pos g] at this
            refine .step (S.eq ?_) this
            simp only [exec, e]; rw [if_pos (by omega), pc, loc_two]; rfl
          · have := go k y rfl rfl rfl rfl (by omega) O (D _ (Nat.le_refl _))
            rw [if_neg g, at_self pc] at this; exact this
        refine grab k fun k' hk' => ?_
        have D := D.later hk'
        cases hrest : (had ++ args).drop c.ps.length with
        | nil =>
          rw [hrest] at D
          have : (had ++ args).length = c.ps.length := by have := congrArg List.length hrest; simp at this; simp; omega
          have h2 : (had ++ args).take c.ps.length = had ++ args := List.take_of_length_le (by omega)
          rw [h2, List.nil_append, show y.sp.toNat + c.ps.length = q + args.length by simp at this; omega]; exact D
        | cons r0 rr =>
          rw [hrest] at D
          have hl : (r0 :: rr).length = had.length + args.length - c.ps.length := by rw [← hrest]; simp
          refine D.bind (fun v μ' j z hj hz D => ?_) fun v μ' z h => ?_
          case refine_2 =>
            have h : Raised F W0 σ0 _ v μ' z := h
            rw [List.length_append, ← Nat.add_assoc, show y.sp.toNat + c.ps.length + (r0 :: rr).length = q + args.length by omega] at h; exact h
          rw [Post.ret] at hz; rw [if_neg (by simp)] at hz
          have q3 : y.sp.toNat + c.ps.length + (r0 :: rr).length = q + args.length := by omega
          rcases hz with h | ⟨W', o1, o2, o3, o4⟩
          · exact ih v (r0 :: rr) bs z (y.sp.toNat + c.ps.length) W μ' j (by simp) (by omega) (.inl h) (by rw [q3]; exact D)
          · rw [List.length_append, ← Nat.add_assoc, q3] at o3
            exact ih v (r0 :: rr) bs z (y.sp.toNat + c.ps.length) W' μ' j (by simp) (by omega) (.inr ⟨o2, o1, by rw [q3]; exact o3, ⟨p, en', x, by rw [q3]; exact fr⟩, o4⟩) (by rw [q3]; exact D)
    cases ent with
    | direct c had k0 caps a e en o pc sp ex hd s =>
      subst e; rw [with_round] at D
      exact direct y k c had k0 caps a en o pc sp ex hd s O bl tr D
    | waits c had k0 caps a e en o pc sp ex s =>
      subst e
      obtain ⟨_, _, n1, _, pos, few, ⟨b, _, ob⟩, _⟩ := O.mem a _ o
      have hw : c.part had = c.with had := by unfold Fn.with; rw [if_neg]; rintro rfl; simp at pos
      rw [hw, with_round] at D
      have code := (O.mem b _ ob).2.2.2.2.2.2.1
      have cw : 1 ≤ k0 ∧ F.get (k0 - 1) = some (word (41 : Nat)) := by
        cases code with
        | mk s t Q w0 n0 h1 => simp only [hide_len] at h1; exact ⟨(h1 (by omega)).1, (h1 (by omega)).2.1⟩
      refine restart_ok cw.2 O en o cw.1 (by rw [sp]; exact s) ex pc (by simp; omega) fun z pc' ⟨b', en', o'⟩ sp' ex' sl' st' O' tr' => ?_
      refine direct z (k + 1) c had k0 caps b' en' o' pc' (by omega) ex' (.inl few) sl' O' (fun i h1 h2 => by rw [st' i (by omega) (by omega)]; exact bl i h1 h2) (tr'.trans tr) (D.later (by omega))

/-- Applying functions is right, by induction on how deep the calls go. -/
theorem apply_ok (C : ∀ n, ApOk F (apply n) n → ∀ e : Expr, e.ok → Correct F (apply n) (n + 1) e) : ∀ n, ApOk F (apply n) n
  | 0 => fun v args bs y q W μ W0 σ0 P k _ _ D => by
    cases v <;> simp only [apply] at D <;> first | exact D.elim | exact D k y (by omega)
  | n + 1 => fun v args bs y q W μ W0 σ0 P k ne h D => rounds_ok (C n (apply_ok C n)) args.length v args bs y q W μ k ne (Nat.le_refl _) h D

/-- What is no function cannot be applied. -/
def Strict (ap : Val → List Val → Store → Res) : Prop := ∀ v args μ, NotFn v → args ≠ [] → ap v args μ = .wrong
theorem apply_strict : ∀ n, Strict (apply n)
  | 0, v, args, μ, h, _ => by cases v <;> first | exact absurd h id | rfl
  | n + 1, v, a :: r, μ, h, _ => by cases v <;> first | exact absurd h id | simp only [apply, List.length_cons, rounds]
  | _, _, [], _, _, h => absurd rfl h

end Ml
