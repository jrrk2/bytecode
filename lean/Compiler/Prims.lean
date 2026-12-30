import Compiler.Blocks
/- Strings and arrays: literals, and the C primitives that the machine does itself. -/
namespace Ml
open Vm St
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option autoImplicit false
attribute [local irreducible] St.emit

variable {F : Mem} {σ τ : Spec} {W W' W0 : World} {σ0 : Spec} {μ : Store} {P : Nat → Spec → Prop} {k N : Nat} {ap : Val → List Val → Store → Res}

/-! ### One primitive -/

/-- The code of primCode, from `c` to `c'`. -/
def PrimCode (F : Mem) (p : Prim) (c c' : Nat) : Prop :=
  (∃ m, p.one = some m ∧ c' = c + 1 ∧ F.get c = some (word (m : Nat))) ∨
  (p.one = none ∧ c' = c + 2 ∧ F.get c = some (word (92 + p.arity : Nat)) ∧ F.get (c + 1) = some (word p.num))

/-- An array is a block of as many fields. -/
theorem arr_hdr (O : Ok F W μ σ) {a : BitVec 18} {l n : Nat} (o : W.obj a = some (.cell l (some n))) :
    bsize σ a.toNat = n ∧ ∃ m tag, σ.heap a = .hdr m tag ∧ m.toNat = n := by
  obtain ⟨m1, m2, m3⟩ := O.mem a _ o
  have hn := m3.1 n rfl
  obtain ⟨_, _, h, _, l⟩ := O.snd.blocks.mem m1
  rw [A_of] at h
  refine ⟨hn, _, _, h, ?_⟩
  rw [BitVec.toNat_ofNat]; omega

theorem index_cell (a : BitVec 18) (i : BitVec 31) : a + 1 + i.setWidth 18 = cellAt a i.toNat := by unfold cellAt; rw [BitVec.ofNat_toNat]

/-- A write to a record's field or an array's element. -/
theorem elem_write (O : Ok F W μ σ) {b : BitVec 18} {l i : Nat} {n : Option Nat} {old u : Val} {z : Value} (ob : W.obj b = some (.cell l n)) (ho : μ.cells l i = some old)
    (r : VR W u z) (gz : G F W σ z) : Ok F W (μ.set l i u) { σ with accu := .int 0, heap := lay σ.heap (cellAt b i) 1 fun _ => .val z } := by
  obtain ⟨m1, m2, m3⟩ := O.mem b _ ob
  obtain ⟨hi, y, hy, _⟩ := m3.2 i old ho
  have val : ∀ x, lay σ.heap (cellAt b i) 1 (fun _ => Cell.val z) x = if x = cellAt b i then .val z else σ.heap x := by
    intro x; unfold lay
    by_cases e : x = cellAt b i
    · subst e; simp
    · rw [if_neg, if_neg e]
      intro q
      have q0 : (x - cellAt b i).toNat = 0 := by omega
      have : x - cellAt b i = 0 := BitVec.eq_of_toNat_eq (by simpa using q0)
      exact e (by have := congrArg (· + cellAt b i) this; simpa [BitVec.sub_add_cancel] using this)
  refine write_ok O m1 m2.1 hi hy gz rfl rfl rfl rfl (G.int 0) O.env (fun i h h' => O.stk h h') rfl rfl (O.set_apart ob) fun c o hc _ hh => ?_
  by_cases ne : c = b
  · subst ne; rw [ob] at hc; cases hc
    refine ⟨m3.1, fun i' v' hv' => ?_⟩
    simp only [Store.set] at hv'
    by_cases q : i' = i
    · subst q; rw [if_pos (by simp)] at hv'; cases hv'
      exact ⟨hi, _, (val _).trans (if_pos rfl), r⟩
    · rw [if_neg fun h => q h.2] at hv'
      obtain ⟨g1, z', g2, g3⟩ := m3.2 i' v' hv'
      exact ⟨g1, z', (val _).trans ((if_neg fun h => q (O.cell_ne m1 m1 g1 hi h).2).trans g2), g3⟩
  · have := hh ne
    cases o with
    | cell l' k' =>
      have nl : l' ≠ l := fun h => ne (O.inj c b l _ _ (h ▸ hc) ob)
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

/-- A write to a byte. -/
theorem byte_write (O : Ok F W μ σ) {a : BitVec 18} {l n : Nat} (o : W.obj a = some (.bytes l n)) {i : BitVec 31} (hi : i.toNat < n) (b : BitVec 31) :
    ∃ w, σ.heap (cellAt a (i.toNat / 4)) = .raw w ∧
      Ok F W (μ.set l i.toNat (.int ((b.setWidth 8).setWidth 31))) { σ with accu := .int 0, heap := lay σ.heap (cellAt a (i.toNat / 4)) 1 fun _ => .raw (putByte w (i.toNat % 4) (b.setWidth 8)) } := by
  have B := O.byt a l n o
  obtain ⟨t, h1, h2, h3⟩ := B.text
  subst h1
  have hw : i.toNat / 4 < strWords t := by unfold strWords; omega
  have h4 := h2.word _ hw
  refine ⟨_, h4, ?_⟩
  refine write_gen O (a := a) (i := i.toNat / 4) (x := .raw (strWord t (i.toNat / 4))) (y := .raw (putByte (strWord t (i.toNat / 4)) (i.toNat % 4) (b.setWidth 8)))
    B.place (fun s h => by rw [o] at h; cases h) (by rw [B.size.1]; exact hw) h4 (fun _ _ h => by cases h) (fun _ _ h => by cases h) (fun h => by rw [B.size.2] at h; exact absurd h (by decide)) rfl rfl rfl rfl (G.int 0) O.env
    (fun i h h' => O.stk h h') rfl rfl (fun c o' hc _ hh => ?_) (fun c l' n' hc hh => ?_)
  · have ne : c ≠ a := fun e => by subst e; rw [o] at hc; cases hc; rename_i nx; exact nx trivial
    refine objOk_store (fun l' k j e => ?_) (hh ne)
    simp only [Store.set]; rw [if_neg]; rintro ⟨rfl, _⟩
    subst e; exact ne (O.inj' c a _ _ l' hc o rfl rfl)
  · by_cases e : c = a
    · subst e; rw [o] at hc; cases hc
      have hs : strWords (t.set i.toNat (b.setWidth 8)) = strWords t := by unfold strWords; rw [List.length_set]
      refine ⟨⟨t.set i.toNat (b.setWidth 8), List.length_set, ⟨by rw [hs]; exact h2.small, ?_, fun j hj => ?_⟩, fun j v hv => ?_⟩, B.place⟩
      · show lay σ.heap (cellAt c (i.toNat / 4)) 1 (fun _ => .raw (putByte (strWord t (i.toNat / 4)) (i.toNat % 4) (b.setWidth 8))) c = _
        rw [hs, ← h2.hdr]; refine lay_ne fun e => ?_
        have := h4; rw [← e, h2.hdr] at this; cases this
      · show lay σ.heap (cellAt c (i.toNat / 4)) 1 (fun _ => .raw (putByte (strWord t (i.toNat / 4)) (i.toNat % 4) (b.setWidth 8))) (cellAt c j) = _
        rw [hs] at hj
        by_cases q : j = i.toNat / 4
        · subst q; rw [lay_eq, put_word hi]
        · rw [lay_ne fun e => q ?_, h2.word j hj, word_same q hi]
          have sz := B.size.1
          exact (O.cell_ne B.place B.place (by rw [sz]; exact hj) (by rw [sz]; exact hw) e).2
      · simp only [Store.set] at hv
        by_cases q : j = i.toNat
        · subst q; rw [if_pos (by simp)] at hv; cases hv
          exact ⟨by rw [List.length_set]; exact hi, by rw [List.getElem_set_self]⟩
        · rw [if_neg fun h => q h.2] at hv
          obtain ⟨g1, g2⟩ := h3 j v hv
          exact ⟨by rw [List.length_set]; exact g1, by rw [List.getElem_set_ne (fun h => q h.symm)]; exact g2⟩
    · have k := hh e
      refine k.keep (fun j => ?_) rfl (fun _ _ => rfl) k.place
      simp only [Store.set]; rw [if_neg]; rintro ⟨rfl, _⟩
      exact e (O.inj' c a _ _ l' hc o rfl rfl)

theorem mapM_some {α β : Type} {f : α → Option β} : ∀ {l : List α} {r : List β}, l.mapM f = some r → r.length = l.length ∧ ∀ i, (h : i < l.length) → (h' : i < r.length) → f l[i] = some r[i]
  | [], r, h => by simp at h; subst h; exact ⟨rfl, fun i h => absurd h (Nat.not_lt_zero _)⟩
  | a :: l, r, h => by
    rw [List.mapM_cons] at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨b, h1, r', h2, h3⟩ := h; cases h3
    obtain ⟨e, g⟩ := mapM_some h2
    refine ⟨by simp [e], fun i hi hi' => ?_⟩
    cases i with
    | zero => exact h1
    | succ i => exact g i (by simpa using hi) (by simpa using hi')
/-- What a string or bytes says is what its block says. -/
theorem text_at (O : Ok F W μ σ) {v : Val} {x : Value} {s : Bytes} (r : VR W v x) (h : v.text μ = some s) : ∃ a, x = .block a ∧ StrAt σ.heap a s := by
  cases v with
  | str t => cases h; obtain ⟨a, e, o⟩ := r; exact ⟨a, e, (O.strs a _ o).at_⟩
  | bytes l n =>
    obtain ⟨a, e, o⟩ := r
    obtain ⟨t, h1, h2, h3⟩ := (O.byt a l n o).text
    obtain ⟨g1, g2⟩ := mapM_some h
    rw [List.length_range] at g1
    have : s = t := List.ext_getElem (by omega) fun i i1 i2 => by
      have := g2 i (by rw [List.length_range]; omega) i1
      rw [List.getElem_range] at this
      split at this
      · next c hc =>
        obtain ⟨_, e⟩ := h3 i _ hc
        cases e; rw [← Option.some.inj this]
        exact (BitVec.setWidth_setWidth_of_le _ (by omega)).trans (BitVec.setWidth_eq _)
      · cases this
    exact ⟨a, e, this ▸ h2⟩
  | _ => cases h

/-- What `prim_step` says, when the primitive means `r`. -/
def PrimPost (F : Mem) (W : World) (μ : Store) (σ : Spec) (p : Prim) (v0 : Val) (vs : List Val) (c c' : Nat) (r : Res) : Prop :=
    match r with
    | .val v μ' => (p = .make ∧ ∃ n : BitVec 31, n.toNat < 65536 ∧ v0 = .int n) ∨ (p = .create ∧ ∃ n : BitVec 31, n.toNat < 262140 ∧ v0 = .int n) ∨
        ∃ τ, Step F (σ.at c) (.next (τ.at c')) ∧ Ok F W μ' τ ∧ VR W v τ.accu ∧ τ.sp.toNat = σ.sp.toNat + vs.length ∧ τ.extra = σ.extra ∧ τ.env = σ.env ∧ τ.stack = σ.stack ∧ τ.trap = σ.trap
    | .raised v μ' => μ' = μ ∧ ∃ z, Step F (σ.at c) (Spec.raise z) ∧ VR W v z.accu ∧ Ok F W μ z ∧ z.trap = σ.trap ∧ z.sp.toNat ≤ σ.sp.toNat + vs.length ∧ z.stack = σ.stack
    | .timeout => False
    | .wrong => True

/-- What a primitive that allocates nothing does, with its first argument in the accumulator and the others on the stack. -/
theorem prim_step {p : Prim} (np : p ≠ .same) {c c' : Nat} {v0 : Val} {vs : List Val} (h : PrimCode F p c c') (O : Ok F W μ σ) (r : VR W v0 σ.accu) (sl : Slots W σ σ.sp.toNat vs)
    (room : σ.sp.toNat + vs.length < 2 ^ 15) :
    PrimPost F W μ σ p v0 vs c c' (prim p (v0 :: vs) μ) := by
  have s0 : ∀ {v : Val} {r : List Val}, vs = v :: r → VR W v (σ.stack σ.sp) := fun {v r} e => by
    have := sl 0 v (by rw [e]; rfl); rwa [Nat.add_zero, slot_of] at this
  have s1 : ∀ {v v' : Val} {r : List Val}, vs = v :: v' :: r → VR W v' (σ.stack (σ.sp + 1)) := fun {v v' r} e => by
    have := sl 1 v' (by rw [e]; rfl); rwa [slot_sp] at this
  -- the word after the opcode
  have num : p.one = none → c' = c + 2 ∧ F.get c = some (word (92 + p.arity : Nat)) ∧ F.code (loc c + 1) = word p.num := fun ne => by
    rcases h with ⟨m, e, _⟩ | ⟨_, h1, h2, h3⟩
    · rw [ne] at e; cases e
    · exact ⟨h1, h2, by rw [loc_one, (F.of_get h3).1]⟩
  have one : ∀ {m}, p.one = some m → c' = c + 1 ∧ F.get c = some (word (m : Nat)) := fun {m} e => by
    rcases h with ⟨m', e', h1, h2⟩ | ⟨e', _⟩
    · rw [e] at e'; cases e'; exact ⟨h1, h2⟩
    · rw [e] at e'; cases e'
  have up1 : ∀ {x : Value}, vs.length = 1 → G F W σ x → Ok F W μ { σ with accu := x, sp := σ.sp + 1 } := fun l g => O.up g (by rw [add_one (by omega)]; omega)
  have gb : G F W σ (σ.globals boundExn) := O.glob (i := 8191) (by omega)
  -- out of bounds, with one argument on the stack
  have bad : ∀ (pc'), vs.length = 1 → Step F (σ.at c) (Spec.raise { σ with pc := pc', sp := σ.sp + 1, accu := σ.globals boundExn }) →
      ∃ z, Step F (σ.at c) (Spec.raise z) ∧ VR W .badIndex z.accu ∧ Ok F W μ z ∧ z.trap = σ.trap ∧ z.sp.toNat ≤ σ.sp.toNat + vs.length ∧ z.stack = σ.stack := fun _ l st =>
    ⟨_, st, O.bound, (up1 l gb).regs rfl rfl rfl rfl gb O.env fun i h h' => (up1 l gb).stk h h', rfl, by show (σ.sp + 1).toNat ≤ _; rw [add_one (by omega)]; omega, rfl⟩
  unfold prim
  split
  · -- String.length
    next v heq =>
    cases heq
    split
    case h_2 => trivial
    next s hs =>
    obtain ⟨a, e, st⟩ := text_at O r hs
    obtain ⟨rfl, h2, h3⟩ := num rfl
    refine .inr (.inr ⟨{ σ with accu := .int (BitVec.ofNat 31 s.length) }, ?_, O.set_accu (G.int _), rfl, rfl, rfl, rfl, rfl, rfl⟩)
    refine (step_loc h2 (op := .ccall1) rfl).eq ?_
    simp only [exec, at_pc, h3]
    rw [if_pos (by decide)]
    have e' : (σ.at c).accu = .block a := e
    have l : (σ.at c).strlen a = some s.length := strlen_eq st
    simp only [e', l, loc_two]; rfl
  · -- s.[i]
    next v i heq =>
    cases heq
    split
    case h_2 => trivial
    next s hs =>
    obtain ⟨a, e, st⟩ := text_at O r hs
    have q : σ.stack σ.sp = .int i := s0 rfl
    obtain ⟨rfl, h2, h3⟩ := num rfl
    have S := step_loc (σ := σ) h2 (op := .ccall2) rfl
    have e' : (σ.at c).accu = .block a := e
    have q' : (σ.at c).stack (σ.at c).sp = .int i := q
    have l : (σ.at c).strlen a = some s.length := strlen_eq st
    split
    · next ch hc =>
      obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hc
      obtain ⟨w, w1, w2⟩ := strget_eq st hi
      refine .inr (.inr ⟨{ σ with accu := .int (s[i.toNat].setWidth 31), sp := σ.sp + 1 }, S.eq ?_, up1 rfl (G.int _), rfl, add_one (by simp at room; omega), rfl, rfl, rfl, rfl⟩)
      simp only [exec, at_pc, h3]
      rw [if_neg (by decide), if_neg (by decide), if_pos (by decide)]
      have w1' : (σ.at c).heap (a + 1 + BitVec.ofNat 18 (i.toNat / 4)) = .raw w := w1
      simp only [e', q', l, if_pos hi, w1', w2, loc_two]; rfl
    · next hc =>
      have hi : ¬ i.toNat < s.length := by simpa using hc
      refine ⟨rfl, bad (loc c + 2) rfl (S.eq ?_)⟩
      simp only [exec, at_pc, h3]
      rw [if_neg (by decide), if_neg (by decide), if_pos (by decide)]
      simp only [e', q', l, if_neg hi]; rfl
  · -- string_equal
    next v w heq =>
    cases heq
    split
    case h_2 => trivial
    next s t hs ht =>
    obtain ⟨a, e, st⟩ := text_at O r hs
    obtain ⟨b, q, st'⟩ := text_at O (s0 rfl) ht
    obtain ⟨rfl, h2, h3⟩ := num rfl
    have e' : (σ.at c).accu = .block a := e
    have q' : (σ.at c).stack (σ.at c).sp = .block b := q
    refine .inr (.inr ⟨{ σ with accu := Vm.bool (decide (s = t)), sp := σ.sp + 1 }, (step_loc h2 (op := .ccall2) rfl).eq ?_, up1 rfl (G.vbool _), rfl, add_one (by simp at room; omega), rfl, rfl, rfl, rfl⟩)
    simp only [exec, at_pc, h3]
    rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (by decide)]
    have g1 : (σ.at c).heap a = .hdr (BitVec.ofNat 16 (strWords s)) 252#8 := st.hdr
    have g2 : (σ.at c).heap b = .hdr (BitVec.ofNat 16 (strWords t)) 252#8 := st'.hdr
    simp only [e', q', g1, g2]
    by_cases n : strWords s = strWords t
    · obtain ⟨u1, u2⟩ := streq_eq (σ := σ.at c) st st' n
      rw [if_neg (fun h => h ((words_ne st.small st'.small).2 n)), size16 st.small, u1, u2, if_pos rfl]
      have z : ∀ x : Bool, (decide (word (Prim.streq.num : Nat) = 355) ^^ x) = x := by intro x; cases x <;> decide
      rw [z]; simp only [loc_two]; rfl
    · rw [if_pos (fun h => n ((words_ne st.small st'.small).1 h))]
      have : decide (s = t) = false := by simp; rintro rfl; exact n rfl
      rw [this]; simp only [loc_two]; rfl
  · -- Array.length
    next l n heq =>
    cases heq
    obtain ⟨a, e, o⟩ := r
    obtain ⟨_, m, tag, g1, g2⟩ := arr_hdr O o
    obtain ⟨rfl, h2⟩ := one rfl
    refine .inr (.inr ⟨{ σ with accu := .int (BitVec.ofNat 31 n) }, (step_loc h2 (op := .vectlength) rfl).eq ?_, O.set_accu (G.int _), rfl, rfl, rfl, rfl, rfl, rfl⟩)
    have e' : (σ.at c).accu = .block a := e
    have g' : (σ.at c).heap a = .hdr m tag := g1
    simp only [exec, at_pc, e', g', loc_one, ← g2, BitVec.ofNat_toNat]; rfl
  · -- Array.get
    next l n i heq =>
    cases heq
    obtain ⟨a, e, o⟩ := r
    have q : σ.stack σ.sp = .int i := s0 rfl
    obtain ⟨rfl, h2, h3⟩ := num rfl
    obtain ⟨_, m, tag, g1, g2⟩ := arr_hdr O o
    have S := step_loc (σ := σ) h2 (op := .ccall2) rfl
    have e' : (σ.at c).accu = .block a := e
    have q' : (σ.at c).stack (σ.at c).sp = .int i := q
    have g' : (σ.at c).heap a = .hdr m tag := g1
    split
    · next hi =>
      unfold readField
      split
      · next v hv =>
        obtain ⟨_, _, m3⟩ := O.mem a _ o
        obtain ⟨hj, y, hy, ry⟩ := m3.2 _ _ hv
        refine .inr (.inr ⟨{ σ with accu := y, sp := σ.sp + 1 }, S.eq ?_, up1 rfl (O.fld o hj hy), ry, add_one (by simp at room; omega), rfl, rfl, rfl, rfl⟩)
        have hy' : (σ.at c).heap (cellAt a i.toNat) = .val y := hy
        simp only [exec, at_pc, h3]
        rw [if_pos (by decide)]
        simp only [e', q', g', g2, if_pos hi, index_cell, hy', loc_two]; rfl
      · trivial
    · next hi =>
      refine ⟨rfl, bad (loc c + 2) rfl (S.eq ?_)⟩
      simp only [exec, at_pc, h3]
      rw [if_pos (by decide)]
      simp only [e', q', g', g2, if_neg hi]; rfl
  · -- Array.set
    next l n i v heq =>
    cases heq
    obtain ⟨a, e, o⟩ := r
    have q : σ.stack σ.sp = .int i := s0 rfl
    have rv := s1 (v := .int i) (v' := v) (r := []) rfl
    obtain ⟨rfl, h2, h3⟩ := num rfl
    obtain ⟨_, m, tag, g1, g2⟩ := arr_hdr O o
    have S := step_loc (σ := σ) h2 (op := .ccall3) rfl
    have e' : (σ.at c).accu = .block a := e
    have q' : (σ.at c).stack (σ.at c).sp = .int i := q
    have g' : (σ.at c).heap a = .hdr m tag := g1
    split
    · next hi =>
      split
      · next hs =>
        obtain ⟨old, ho⟩ := Option.isSome_iff_exists.1 hs
        obtain ⟨_, _, m3⟩ := O.mem a _ o
        obtain ⟨hj, y, hy, _⟩ := m3.2 _ _ ho
        have room : σ.sp.toNat + 2 < 2 ^ 15 := room
        have sp2 : (σ.sp + 2).toNat = σ.sp.toNat + 2 := add_nat (k := 2) (by omega)
        have gv : G F W σ (σ.stack (σ.sp + 1)) := by have := O.stk (i := σ.sp.toNat + 1) (by omega) (by omega); rwa [show BitVec.ofNat 15 (σ.sp.toNat + 1) = σ.sp + 1 from slot_sp _ 1] at this
        have O' := elem_write O o ho rv gv
        refine .inr (.inr ⟨{ σ with accu := .int 0, sp := σ.sp + 2, heap := lay σ.heap (cellAt a i.toNat) 1 fun _ => .val (σ.stack (σ.sp + 1)) }, S.eq ?_, O'.up (G.int _) (by show σ.sp.toNat ≤ _; omega), rfl, sp2, rfl, rfl, rfl, rfl⟩)
        have hy' : (σ.at c).heap (cellAt a i.toNat) = .val y := hy
        simp only [exec, at_pc, h3]
        rw [if_pos (by decide)]
        simp only [e', q', g', g2, if_pos hi, index_cell, hy', loc_two]; rfl
      · trivial
    · next hi =>
      refine ⟨rfl, _, S.eq (o' := Spec.raise { σ with pc := loc c + 2, accu := σ.globals boundExn }) ?_, O.bound, (O.set_accu gb).regs rfl rfl rfl rfl gb O.env fun i h h' => O.stk h h', rfl, Nat.le_add_right _ _, rfl⟩
      simp only [exec, at_pc, h3]
      rw [if_pos (by decide)]
      simp only [e', q', g', g2, if_neg hi]; rfl
  · -- Array.make
    next n v heq =>
    cases heq
    have r : σ.accu = .int n := r
    split
    · next hn => exact .inl ⟨rfl, n, hn, rfl⟩
    · next hn =>
      obtain ⟨rfl, h2, h3⟩ := num rfl
      have e' : (σ.at c).accu = .int n := r
      refine ⟨rfl, bad (loc c + 2) rfl ((step_loc h2 (op := .ccall2) rfl).eq ?_)⟩
      simp only [exec, at_pc, h3]
      rw [if_neg (by decide), if_pos (by decide)]
      simp only [e', if_neg hn]; rfl
  · -- create_bytes
    next n heq =>
    cases heq
    have r : σ.accu = .int n := r
    split
    · next hn => exact .inr (.inl ⟨rfl, n, hn, rfl⟩)
    · next hn =>
      obtain ⟨rfl, h2, h3⟩ := num rfl
      have e' : (σ.at c).accu = .int n := r
      refine ⟨rfl, _, (step_loc h2 (op := .ccall1) rfl).eq (o' := Spec.raise { σ with pc := loc c + 2, accu := σ.globals boundExn }) ?_, O.bound, (O.set_accu gb).regs rfl rfl rfl rfl gb O.env fun i h h' => O.stk h h', rfl, Nat.le_add_right _ _, rfl⟩
      simp only [exec, at_pc, h3]
      rw [if_neg (by decide), if_pos (by decide)]
      simp only [e', if_neg hn]; rfl
  · -- bytes_get
    next v i heq =>
    cases heq
    split
    case h_2 => trivial
    next s hs =>
    obtain ⟨a, e, st⟩ := text_at O r hs
    have q : σ.stack σ.sp = .int i := s0 rfl
    obtain ⟨rfl, h2⟩ := one rfl
    have S := step_loc (σ := σ) h2 (op := .getbyte) rfl
    have e' : (σ.at c).accu = .block a := e
    have q' : (σ.at c).stack (σ.at c).sp = .int i := q
    have l : (σ.at c).strlen a = some s.length := strlen_eq st
    split
    · next ch hc =>
      obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hc
      obtain ⟨w, w1, w2⟩ := strget_eq st hi
      refine .inr (.inr ⟨{ σ with accu := .int (s[i.toNat].setWidth 31), sp := σ.sp + 1 }, S.eq ?_, up1 rfl (G.int _), rfl, add_one (by simp at room; omega), rfl, rfl, rfl, rfl⟩)
      have w1' : (σ.at c).heap (a + 1 + BitVec.ofNat 18 (i.toNat / 4)) = .raw w := w1
      simp only [exec, at_pc, e', q', l, if_pos hi, w1', w2, loc_one]; rfl
    · next hc =>
      have hi : ¬ i.toNat < s.length := by simpa using hc
      refine ⟨rfl, bad (loc c + 1) rfl (S.eq ?_)⟩
      simp only [exec, at_pc, e', q', l, if_neg hi]; rfl
  · -- bytes_set
    next l n i b heq =>
    cases heq
    obtain ⟨a, e, o⟩ := r
    have q : σ.stack σ.sp = .int i := s0 rfl
    have q2 : σ.stack (σ.sp + 1) = .int b := s1 (v := .int i) (v' := .int b) (r := []) rfl
    obtain ⟨rfl, h2⟩ := one rfl
    have room : σ.sp.toNat + 2 < 2 ^ 15 := room
    have sp2 : (σ.sp + 2).toNat = σ.sp.toNat + 2 := add_nat (k := 2) (by omega)
    have S := step_loc (σ := σ) h2 (op := .setbyte) rfl
    have e' : (σ.at c).accu = .block a := e
    have q' : (σ.at c).stack (σ.at c).sp = .int i := q
    have q2' : (σ.at c).stack ((σ.at c).sp + 1) = .int b := q2
    obtain ⟨t, t1, t2, _⟩ := (O.byt a l n o).text
    have len : (σ.at c).strlen a = some n := by rw [← t1]; exact strlen_eq t2
    split
    · next hi =>
      obtain ⟨w, w1, O'⟩ := byte_write O o hi b
      refine .inr (.inr ⟨{ σ with accu := .int 0, sp := σ.sp + 2, heap := lay σ.heap (cellAt a (i.toNat / 4)) 1 fun _ => .raw (putByte w (i.toNat % 4) (b.setWidth 8)) }, S.eq ?_, O'.up (G.int _) (by show σ.sp.toNat ≤ _; omega), rfl, sp2, rfl, rfl, rfl, rfl⟩)
      have w1' : (σ.at c).heap (a + 1 + BitVec.ofNat 18 (i.toNat / 4)) = .raw w := w1
      simp only [exec, at_pc, e', q', q2', len, if_pos hi, w1', loc_one]; rfl
    · next hi =>
      refine ⟨rfl, { σ with pc := loc c + 1, sp := σ.sp + 2, accu := σ.globals boundExn }, S.eq ?_, O.bound, (O.up (sp := σ.sp + 2) gb (by omega)).regs rfl rfl rfl rfl gb O.env fun i h h' => (O.up (sp := σ.sp + 2) gb (by omega)).stk h h', rfl, by show (σ.sp + 2).toNat ≤ _; rw [sp2]; exact Nat.le_refl _, rfl⟩
      simp only [exec, at_pc, e', q', q2', len, if_neg hi]; rfl
  · exact absurd rfl np
  · trivial

/-! ### The two that make an array -/

/-- An array of `n` elements that are all `z`, just made. -/
theorem fresh_arr (O : Ok F W μ σ) {n : Nat} {vs : List Val} {y : Nat → Value} (hn : n < 65536) (hl : vs.length = n) (hr : σ.hp.toNat + n + 1 ≤ σ.limit.toNat) (gy : ∀ i, i < n → G F W σ (y i))
    (ry : ∀ i u, vs[i]? = some u → VR W u (y i)) :
    Ok F (W.add σ.hp (.cell μ.next (some n))) (μ.new vs) (allocd σ n 0 y) ∧ VR (W.add σ.hp (.cell μ.next (some n))) (.arr μ.next n) (.block σ.hp) := by
  have hlim : σ.limit.toNat < 2 ^ 18 + 1 := by have := F.fits; obtain ⟨_, h⟩ := O.fit; omega
  refine ⟨alloc_new O hn hr ⟨by decide, fun t vs' e => by cases e⟩ (by decide) gy (fun l k e => ?_) id rfl (Nat.le_succ _) (fun l i hl => ?_) ⟨fun m e => (by cases e; rfl), fun i u hu => ?_⟩, σ.hp, rfl, by simp [World.add]⟩
  · cases e; exact ⟨rfl, Nat.lt_succ_self _⟩
  · simp only [Store.new]; rw [if_neg (by omega)]
  · simp only [Store.new, if_true] at hu
    have hi : i < n := hl ▸ (List.getElem?_eq_some_iff.mp hu).1
    exact ⟨hi, _, new_cell (by omega) hi, (ry i u hu).carry (carry_add O _)⟩

theorem vect_run {c : Nat} {n : BitVec 31} (hn : n.toNat < 65536) (h2 : F.get c = some (word (94 : Nat))) (h3 : F.code (loc c + 1) = word (241 : Nat)) (e : σ.accu = .int n) (pc : σ.pc = loc c) :
    Step F σ (if σ.hp.toNat + n.toNat + 1 > σ.limit.toNat then .heapFull else .next ({ allocd σ n.toNat 0 (fun _ => σ.stack σ.sp) with sp := σ.sp + 1 }.at (c + 2))) := by
  have S := step_loc (σ := σ) h2 (op := .ccall2) rfl
  rw [at_self pc] at S
  refine S.eq ?_
  simp only [exec, pc, h3]
  rw [if_neg (by decide), if_pos (by decide)]
  simp only [e, if_pos hn, loc_two]
  rw [alloc_val (v := fun _ => σ.stack σ.sp) hn (fun i => rfl)]; rfl

theorem vect_ok' {c : Nat} {n : BitVec 31} {v : Val} (hn : n.toNat < 65536) (h2 : F.get c = some (word (94 : Nat))) (h3 : F.code (loc c + 1) = word (241 : Nat)) (O : Ok F W μ σ) (e : σ.accu = .int n)
    (r : VR W v (σ.stack (slot σ.sp.toNat))) (kp : Kept 1 W0 σ0 W σ) (hl : σ0.sp.toNat < 2 ^ 15) (pc : σ.pc = loc c)
    (g : ∀ j W' τ, k ≤ j → Ok F W' (μ.new (List.replicate n.toNat v)) τ → VR W' (.arr μ.next n.toNat) τ.accu → Kept 0 W0 σ0 W' τ → Must F P j (τ.at (c + 2))) (nf : σ.step F.code ≠ .heapFull) :
    ∃ u, Step F σ (.next u) ∧ Must F P (k + 1) u := by
  have run := vect_run (F := F) hn h2 h3 e pc
  have room : ¬ σ.hp.toNat + n.toNat + 1 > σ.limit.toNat := fun h => nf (by rw [run.2, if_pos h])
  rw [if_neg room] at run
  have hs := kp.sp
  rw [slot_of] at r
  have gz : G F W σ (σ.stack σ.sp) := by have := O.stk (i := σ.sp.toNat) (Nat.le_refl _) (by omega); rwa [show BitVec.ofNat 15 σ.sp.toNat = σ.sp from slot_of _] at this
  have fin := fresh_arr O (vs := List.replicate n.toNat v) (y := fun _ => σ.stack σ.sp) hn (by simp) (by omega) (fun _ _ => gz) (fun i u hu => by
    have := List.mem_of_getElem? hu; rw [List.eq_of_mem_replicate this]; exact r)
  have hadd : (σ.sp + 1).toNat = σ.sp.toNat + 1 := add_one (by omega)
  refine ⟨_, run, g (k + 1) (W.add σ.hp (.cell μ.next (some n.toNat))) { allocd σ n.toNat 0 (fun _ => σ.stack σ.sp) with sp := σ.sp + 1 } (by omega) ?_ fin.2 ?_⟩
  · exact fin.1.regs rfl rfl rfl rfl fin.1.accu fin.1.env fun i h h' => fin.1.stk (by have h : (σ.sp + 1).toNat ≤ i := h; show σ.sp.toNat ≤ i; omega) h'
  · refine Kept.pop (m := 0) (n := 1) (τ := σ) ?_ hadd rfl rfl rfl
    exact kp.world fun x => carry_add O x

/-- C_CALL2 caml_make_vect. -/
theorem vect_ok {c : Nat} {n : BitVec 31} {v : Val} (hn : n.toNat < 65536) (h2 : F.get c = some (word (94 : Nat))) (h3 : F.code (loc c + 1) = word (241 : Nat)) (O : Ok F W μ σ) (e : σ.accu = .int n)
    (r : VR W v (σ.stack (slot σ.sp.toNat))) (kp : Kept 1 W0 σ0 W σ) (hl : σ0.sp.toNat < 2 ^ 15) (pc : σ.pc = loc c)
    (g : ∀ j W' τ, k ≤ j → Ok F W' (μ.new (List.replicate n.toNat v)) τ → VR W' (.arr μ.next n.toNat) τ.accu → Kept 0 W0 σ0 W' τ → Must F P j (τ.at (c + 2))) : Must F P k σ := by
  have run := vect_run (F := F) hn h2 h3 e pc
  have hs := kp.sp
  by_cases full : σ.hp.toNat + n.toNat + 1 > σ.limit.toNat
  · rw [if_pos full] at run
    refine Must.collect O run fun W' σ' O' kq ca pc' nf => ?_
    have hq := kq.sp
    have e2 : σ'.accu = .int n := by rw [e] at ca; exact ca
    have r2 := r.carry (kq.stack σ.sp.toNat (Nat.le_refl _) (by omega))
    rw [show σ.sp.toNat = σ'.sp.toNat from hq.symm] at r2
    exact vect_ok' hn h2 h3 O' e2 r2 (kp.trans kq) hl (pc'.trans pc) g nf
  · obtain ⟨u, st, m⟩ := vect_ok' hn h2 h3 O e r kp hl pc g (fun h => by rw [run.2, if_neg full] at h; cases h)
    exact .step st m

/-- New bytes, all zero. -/
theorem fresh_bytes (O : Ok F W μ σ) {n : Nat} (hn : n < 262140) (hr : σ.hp.toNat + (n / 4 + 1) + 1 ≤ σ.limit.toNat) :
    Ok F (W.add σ.hp (.bytes μ.next n)) (μ.new (List.replicate n (.int 0))) (allocc σ (n / 4 + 1) 252 (blankCell n)) ∧
      VR (W.add σ.hp (.bytes μ.next n)) (.bytes μ.next n) (.block σ.hp) := by
  have hlim : σ.limit.toNat < 2 ^ 18 + 1 := by have := F.fits; obtain ⟨_, h⟩ := O.fit; omega
  refine ⟨alloc_gen O (by omega) hr (by decide) (fun h => absurd h (by decide)) (fun l e => ?_) ⟨(fun k e => by cases e), (fun s e => by cases e)⟩ rfl (Nat.le_succ _) (fun l i hl => ?_)
    (fun h => absurd trivial h) (fun l k e => ?_), σ.hp, rfl, by simp [World.add]⟩
  · cases e; exact ⟨rfl, Nat.lt_succ_self _⟩
  · simp only [Store.new]; rw [if_neg (by omega)]
  · cases e
    have at_ : ∀ i, i < n / 4 + 1 + 1 → (allocc σ (n / 4 + 1) 252 (blankCell n)).heap (A (σ.hp.toNat + i)) = if i = 0 then .hdr (BitVec.ofNat 16 (n / 4 + 1)) 252 else blankCell n (i - 1) := fun i hi =>
      lay_nat σ.heap σ.hp (n / 4 + 1 + 1) (fun i => if i = 0 then Cell.hdr (BitVec.ofNat 16 (n / 4 + 1)) 252 else blankCell n (i - 1)) (by omega) hi
    refine ⟨⟨List.replicate n 0#8, List.length_replicate, ⟨by rw [strWords_zero]; omega, ?_, fun i hi => ?_⟩, fun i v hv => ?_⟩, by simp [World.add]⟩
    · have := at_ 0 (by omega); rw [show A (σ.hp.toNat + 0) = σ.hp from A_of _] at this; rw [strWords_zero]; exact this
    · rw [strWords_zero] at hi
      have := at_ (i + 1) (by omega)
      rw [show σ.hp.toNat + (i + 1) = σ.hp.toNat + 1 + i by omega, cell_A, if_neg (by omega)] at this
      rw [blank_word hi]; exact this
    · simp only [Store.new, if_true] at hv
      have hi : i < n := by simpa using (List.getElem?_eq_some_iff.mp hv).1
      have := List.eq_of_mem_replicate (List.mem_of_getElem? hv)
      exact ⟨by simpa using hi, by rw [this, List.getElem_replicate]; rfl⟩

theorem create_run {c : Nat} {n : BitVec 31} (hn : n.toNat < 262140) (h2 : F.get c = some (word (93 : Nat))) (h3 : F.code (loc c + 1) = word (82 : Nat)) (e : σ.accu = .int n) (pc : σ.pc = loc c) :
    Step F σ (if σ.hp.toNat + (n.toNat / 4 + 1) + 1 > σ.limit.toNat then .heapFull else .next ((allocc σ (n.toNat / 4 + 1) 252 (blankCell n.toNat)).at (c + 2))) := by
  have S := step_loc (σ := σ) h2 (op := .ccall1) rfl
  rw [at_self pc] at S
  refine S.eq ?_
  simp only [exec, pc, h3]
  rw [if_neg (by decide), if_pos (by decide)]
  simp only [e, if_pos hn, loc_two]
  unfold Spec.alloc; rw [if_neg (by omega)]; rfl

/-- C_CALL1 caml_create_bytes. -/
theorem create_ok {c : Nat} {n : BitVec 31} (hn : n.toNat < 262140) (h2 : F.get c = some (word (93 : Nat))) (h3 : F.code (loc c + 1) = word (82 : Nat)) (O : Ok F W μ σ) (e : σ.accu = .int n)
    (kp : Kept 0 W0 σ0 W σ) (pc : σ.pc = loc c)
    (g : ∀ j W' τ, k ≤ j → Ok F W' (μ.new (List.replicate n.toNat (.int 0))) τ → VR W' (.bytes μ.next n.toNat) τ.accu → Kept 0 W0 σ0 W' τ → Must F P j (τ.at (c + 2))) : Must F P k σ := by
  have key : ∀ (W' : World) (σ' : Spec), Ok F W' μ σ' → Kept 0 W0 σ0 W' σ' → σ'.accu = .int n → σ'.pc = loc c → σ'.step F.code ≠ .heapFull → ∃ u, Step F σ' (.next u) ∧ Must F P (k + 1) u := by
    intro W' σ' O' kq e' pc' nf
    have run := create_run (F := F) hn h2 h3 e' pc'
    have room : ¬ σ'.hp.toNat + (n.toNat / 4 + 1) + 1 > σ'.limit.toNat := fun h => nf (by rw [run.2, if_pos h])
    rw [if_neg room] at run
    have fin := fresh_bytes O' hn (by omega)
    exact ⟨_, run, g (k + 1) _ _ (by omega) fin.1 fin.2 ((kq.world fun x => carry_add O' x).same rfl rfl rfl rfl)⟩
  have run := create_run (F := F) hn h2 h3 e pc
  by_cases full : σ.hp.toNat + (n.toNat / 4 + 1) + 1 > σ.limit.toNat
  · rw [if_pos full] at run
    exact Must.collect O run fun W' σ' O' kq ca pc' nf => key W' σ' O' (kp.trans kq) (by rw [e] at ca; exact ca) (pc'.trans pc) nf
  · obtain ⟨u, st, m⟩ := key W σ O kp e pc (fun h => by rw [run.2, if_neg full] at h; cases h)
    exact .step st m

theorem atom_run {c : Nat} (h : F.get c = some (word (58 : Nat))) (pc : σ.pc = loc c) :
    Step F σ (if σ.hp.toNat + 0 + 1 > σ.limit.toNat then .heapFull else .next ((allocd σ 0 0 fun _ => .int 0).at (c + 1))) := by
  have S := step_loc (σ := σ) h (op := .atom0) rfl
  rw [at_self pc] at S
  refine S.eq ?_
  have hh : (lay σ.heap σ.hp (0 + 1) fun i => if i = 0 then Cell.hdr (BitVec.ofNat 16 0) 0 else .raw 0) = lay σ.heap σ.hp (0 + 1) fun i => if i = 0 then Cell.hdr (BitVec.ofNat 16 0) 0 else .val (.int 0) := by
    funext x; unfold lay; split
    · next q => simp only [show (x - σ.hp).toNat = 0 by omega, if_true]
    · rfl
  simp only [exec, Spec.atom, pc, loc_one]
  rw [if_neg (by decide), Spec.alloc, if_neg (by omega)]
  show (if σ.hp.toNat + 0 + 1 > σ.limit.toNat then _ else _) = _
  split
  · rfl
  · show Outcome.next _ = Outcome.next _
    simp only [show BitVec.setWidth 8 (0 : BitVec 32) = 0 from rfl]
    rw [hh]; rfl

/-- ATOM0: the empty array. -/
theorem atom_ok {c : Nat} (h : F.get c = some (word (58 : Nat))) (O : Ok F W μ σ) (pc : σ.pc = loc c)
    (g : ∀ j W' τ, k ≤ j → Ok F W' (μ.new []) τ → VR W' (.arr μ.next 0) τ.accu → Kept 0 W σ W' τ → Must F P j (τ.at (c + 1))) : Must F P k σ := by
  have key : ∀ (W' : World) (σ' : Spec), Ok F W' μ σ' → Kept 0 W σ W' σ' → σ'.pc = loc c → σ'.step F.code ≠ .heapFull → ∃ u, Step F σ' (.next u) ∧ Must F P (k + 1) u := by
    intro W' σ' O' kq pc' nf
    have run := atom_run (F := F) h pc'
    have room : ¬ σ'.hp.toNat + 0 + 1 > σ'.limit.toNat := fun h => nf (by rw [run.2, if_pos h])
    rw [if_neg room] at run
    have fin := fresh_arr O' (n := 0) (vs := []) (y := fun _ => .int 0) (by omega) rfl (by omega) (fun i h => by omega) (fun i u h => by simp at h)
    exact ⟨_, run, g (k + 1) _ _ (by omega) fin.1 fin.2 ((kq.world fun x => carry_add O' x).same rfl rfl rfl rfl)⟩
  have run := atom_run (F := F) h pc
  by_cases full : σ.hp.toNat + 0 + 1 > σ.limit.toNat
  · rw [if_pos full] at run
    exact Must.collect O run fun W' σ' O' kq ca pc' nf => key W' σ' O' kq (pc'.trans pc) nf
  · obtain ⟨u, st, m⟩ := key W σ O (.refl _ _) pc (fun h => by rw [run.2, if_neg full] at h; cases h)
    exact .step st m

/-! ### The expressions -/

theorem str_ok (v : List (BitVec 8)) : Correct F ap N (.str v) := by
  intro Γ cap tl env s t h w ag it W x σ ρ μ k P K hx O E T D
  simp only [comp, Option.map_eq_some_iff] at h
  obtain ⟨n, hn, rfl⟩ := h
  simp only [evalE, hn, Option.bind_some] at D
  split at D
  · next v' hv =>
    split at D
    · next e =>
      subst e
      obtain ⟨hk, r⟩ := O.globs n _ hv
      exact Must.global w n ag hx fun j y hj hy => D j y hj (.inl ⟨W, _, hy, r, ⟨rfl, rfl, .refl _ _, fun _ _ _ => .refl _ _, rfl⟩, O.set_accu (O.glob hk)⟩)
    · exact D.elim
  · exact D.elim

/-- comp_prim. -/
theorem primParts_ok {Γ : Ctx} {W0 : World} {σ0 : Spec} (hl : σ0.sp.toNat < 2 ^ 15) {q : Prim} {p : Part} {ps : List Part} {r : Store → Res} {rs : List (Store → Res)}
    (H : Zip (PartOk F N Γ W0 σ0) (p :: ps) (r :: rs)) (px : ∀ q, q ∈ p :: ps → PartExt q) {s t : St} (h : primParts q (p :: ps) s = some t) (w : WF s)
    (ag : AgreeH F t s.fz t.fz) (it : Items F Γ t s.fz) {x : Spec} {μ : Store} {k : Nat} {P : Nat → Spec → Prop} (hx : At s x σ0) (O : Ok F W0 μ σ0)
    (D : Ends F P N (Norm F 0 t W0 σ0) k (evalParts (r :: rs) μ fun vs μ => prim q vs μ)) : Must F P k x := by
  simp only [primParts, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨s1, h1, s2, h2, h3⟩ := h; cases h3
  cases H with
  | cons hp H =>
  have px' := fun p hp => px p (List.mem_cons_of_mem _ hp)
  have x1 := pushParts_ext px' h1 w
  have x2 := px p (List.mem_cons_self ..) _ _ _ h2 x1.wf
  have xe : Ext s2 (primCode q s2) := by
    by_cases ns : q = .same
    · subst ns; exact .refl x2.wf
    · obtain ⟨_, A, _⟩ := prim_adds x2.wf q ns; exact A.ext
  simp only [evalParts] at D
  refine parts_ok hl H px' h1 w (ag.left (x2.trans xe)) (it.left (x2.trans xe)) hx O Norm.passes D fun vs μ1 W1 τ y j hj l1 hy O1 kp sl D => ?_
  refine hp _ s1 s2 h2 x1.wf ((ag.right x1.le).left xe) ((it.right x1.le).left xe) W1 y τ μ1 j P hy O1 kp (D.bind (fun v μ2 j2 y2 hj2 hy2 D => ?_) (Norm.passes (t := primCode q s2) _ _ _ kp))
  obtain ⟨W2, υ, hy2, rv, kq, O2⟩ := hy2
  have hs1 := kp.sp; have hs2 := kq.sp
  by_cases ns : q = .same
  · -- no code: the value is its own
    subst ns
    have D : Ends F P N (Norm F 0 s2 W0 σ0) j2 (prim .same (v :: vs) μ2) := D
    cases vs with
    | nil =>
      have z : ps.length = 0 := by simpa using l1.symm
      rw [z] at kp
      exact D _ _ (Nat.le_refl _) ⟨W2, υ, hy2, rv, kp.trans kq, O2⟩
    | cons _ _ => exact D.elim
  obtain ⟨n, A, pe, code⟩ := prim_adds x2.wf q ns
  refine Must.adds A x2.wf pe ((ag.right x1.le).right x2.le) hy2 fun j3 hj3 rm ax => ?_
  have pc : PrimCode F q s2.cp (primCode q s2).cp := by
    rcases code with ⟨m, e, rfl, c1⟩ | ⟨e, rfl, c1, c2⟩
    · exact .inl ⟨m, e, by rw [A.cp], by rw [ax _ (Nat.le_refl _) (by omega), c1]⟩
    · exact .inr ⟨e, by rw [A.cp], by rw [ax _ (Nat.le_refl _) (by omega), c1], by rw [ax _ (by omega) (by omega), c2]⟩
  have kall := kp.trans kq
  have rm : 256 ≤ υ.sp.toNat := rm
  have sl2 : Slots W2 υ υ.sp.toNat vs := by rw [show υ.sp.toNat = τ.sp.toNat by omega]; exact sl.kept kq (Nat.le_refl _) (by omega)
  have room : υ.sp.toNat + vs.length < 2 ^ 15 := by rw [l1]; omega
  have S := prim_step ns pc O2 rv sl2 room
  have D2 : Ends F P N (Norm F 0 (primCode q s2) W0 σ0) j2 (prim q (v :: vs) μ2) := D
  cases hr : prim q (v :: vs) μ2 with
  | val u μ' =>
    rw [hr] at S D2
    rcases S with ⟨rfl, m, hm, rfl⟩ | ⟨rfl, m, hm, rfl⟩ | ⟨ω, st, O3, r3, e1, e2, e3, e4, e5⟩
    · -- Array.make
      have hv : ∃ z, vs = [z] := by
        match vs, hr with
        | [z], _ => exact ⟨z, rfl⟩
        | [], h => simp only [prim] at h; cases h
        | _ :: _ :: _, h => simp only [prim] at h; cases h
      obtain ⟨z, rfl⟩ := hv
      simp only [prim, if_pos hm] at hr; cases hr
      rcases pc with ⟨_, h, _⟩ | ⟨_, h1, h2, h3⟩
      · cases h
      refine vect_ok (σ := υ.at s2.cp) (W0 := W0) (σ0 := σ0) (v := z) hm h2 (by rw [loc_one, (F.of_get h3).1]; rfl) (O2.at _) rv (by have := sl2 0 z rfl; exact this) (by
        have : ps.length = 1 := by simpa using l1.symm
        rw [this] at kall; exact ⟨kall.sp, kall.extra, kall.env, kall.stack, kall.trap⟩) hl rfl fun j4 W3 ω hj4 O3 r3 k3 => ?_
      refine D2 j4 _ (by omega) ⟨W3, ω, A.at.2 ⟨by rw [h1], ?_⟩, r3, k3, O3⟩
      have := k3.sp; show 256 ≤ ω.sp.toNat; omega
    · -- create_bytes
      have hv : vs = [] := by
        match vs, hr with
        | [], _ => rfl
        | _ :: _, h => simp only [prim] at h; cases h
      subst hv
      simp only [prim, if_pos hm] at hr; cases hr
      rcases pc with ⟨_, h, _⟩ | ⟨_, h1, h2, h3⟩
      · cases h
      have z : ps.length = 0 := by simpa using l1.symm
      rw [z] at kall
      refine create_ok (σ := υ.at s2.cp) (W0 := W0) (σ0 := σ0) hm h2 (by rw [loc_one, (F.of_get h3).1]; rfl) (O2.at _) rv ⟨kall.sp, kall.extra, kall.env, kall.stack, kall.trap⟩ rfl fun j4 W3 ω hj4 O3 r3 k3 => ?_
      refine D2 j4 _ (by omega) ⟨W3, ω, A.at.2 ⟨by rw [h1], ?_⟩, r3, k3, O3⟩
      have := k3.sp; have := kall.sp; show 256 ≤ ω.sp.toNat; omega
    · refine .step st (D2 _ _ (by omega) ⟨W2, ω, A.at.2 ⟨rfl, by show 256 ≤ ω.sp.toNat; omega⟩, r3, ?_, O3⟩)
      exact Kept.pop (m := 0) (n := vs.length) (τ := υ) (by rw [Nat.zero_add, l1]; exact kall) e1 e2 e3 e4 e5
  | raised u μ' =>
    rw [hr] at S D2
    obtain ⟨rfl, z, st, r3, O3, e1, e2, e3⟩ := S
    exact D2 _ _ hj3 (Raised.now kall st rm r3 O3 e1 (by omega) e3)
  | timeout => rw [hr] at S; exact S.elim
  | wrong => rw [hr] at D2; exact D2.elim

theorem prim_ok (p : Prim) {es : List Expr} (H : ∀ e, e ∈ es → Correct F ap N e) : Correct F ap N (.prim p es) := by
  intro Γ cap tl env s t h w ag it W x σ ρ μ k P K hx O E T D
  simp only [comp] at h; simp only [evalE] at D
  split at h
  case isFalse => cases h
  next hl =>
  cases es with
  | nil => cases p <;> cases hl
  | cons e r =>
    have z := exprs_zip (Γ := Γ) (cap := cap) (env := env) H E
    have px := compParts_ext (Γ := Γ) (e :: r) (cap := cap) (env := env)
    rw [args_parts] at D
    simp only [compParts, List.map_cons] at h z px D
    have := E.len
    exact primParts_ok (by omega) z px h w ag it hx O (Fin.norm D)

theorem arr_ok {es : List Expr} (H : ∀ e, e ∈ es → Correct F ap N e) (hn : es.length < 65536) : Correct F ap N (.arr es) := by
  intro Γ cap tl env s t h w ag it W x σ ρ μ k P K hx O E T D
  simp only [comp] at h; simp only [evalE] at D
  split at h
  · next e =>
    subst e; cases h
    have A := adds0 w plain_prim.1 rfl
    simp only [evalArgs] at D
    refine Must.adds A.1 w (by simp) ag hx fun j2 hj2 rm ax => ?_
    refine atom_ok (σ := σ.at s.cp) (by rw [ax _ (Nat.le_refl _) (by omega), A.2]) (O.at _) rfl fun j W' τ hj O' r kp => ?_
    have := kp.sp; have rm : 256 ≤ σ.sp.toNat := rm; have this : τ.sp.toNat = σ.sp.toNat := this
    exact D _ _ (by omega) (.inl ⟨W', τ, A.1.at.2 ⟨by rw [A.1.cp], by show 256 ≤ τ.sp.toNat; omega⟩, r, ⟨kp.sp, kp.extra, kp.env, kp.stack, kp.trap⟩, O'⟩)
  · next ne =>
    cases es with
    | nil => exact absurd rfl ne
    | cons e r =>
      have z := exprs_zip (Γ := Γ) (cap := cap) (env := env) H E
      have px := compParts_ext (Γ := Γ) (e :: r) (cap := cap) (env := env)
      rw [args_parts] at D
      simp only [compParts, List.map_cons] at h z px D
      have := E.len
      exact blockParts_ok (by omega) z px (by rw [compParts_len]; simpa using hn) (by omega) h w ag it (fun vs μ => .arr μ.next vs.length) (fun vs μ => μ.new vs) (fun vs μ => ⟨_, .inr (.inr ⟨rfl, rfl, rfl⟩)⟩) hx O (Fin.norm D)

end Ml
