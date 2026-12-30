import Compiler.World
/- A new block, and a write to a field of an old one. -/
namespace Ml
open Vm
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option autoImplicit false
variable {F : Mem} {σ τ σ' : Spec} {W W' : World} {μ : Store}

theorem lay_nat {α : Type} (f : BitVec 18 → α) (b : BitVec 18) (n : Nat) (v : Nat → α) {i : Nat} (hn : b.toNat + n ≤ 2 ^ 18) (hi : i < n) :
    lay f b n v (A (b.toNat + i)) = v i := by
  have : (A (b.toNat + i) - b).toNat = i := by rw [BitVec.toNat_sub, A_toNat (by omega)]; omega
  unfold lay; rw [this, if_pos hi]
theorem lay_out {α : Type} (f : BitVec 18 → α) (b : BitVec 18) (n : Nat) (v : Nat → α) (hn : b.toNat + n ≤ 2 ^ 18) {x : BitVec 18} (hx : x.toNat < b.toNat) :
    lay f b n v x = f x := by
  unfold lay; rw [if_neg]; rw [BitVec.toNat_sub]; have := x.isLt; omega

theorem Blocks.snoc {lo hi : Nat} {B : List Nat} (h : Blocks σ lo hi B) {n : BitVec 16} {t : BitVec 8} (e : σ.heap (A hi) = .hdr n t) (ht : t ≠ infixTag) :
    Blocks σ lo (hi + 1 + n.toNat) (B ++ [hi]) := by
  induction h with
  | done a => exact .block e ht (.done _)
  | block h1 h2 _ ih => exact .block h1 h2 (ih e)
theorem Blocks.sub {lo hi : Nat} {B : List Nat} (h : Blocks σ lo hi B) (e : ∀ a, a ∈ B → τ.heap (A a) = σ.heap (A a)) : Blocks τ lo hi B := by
  induction h with
  | done a => exact .done a
  | block h1 h2 _ ih => exact .block (by rw [e _ (List.mem_cons_self ..)]; exact h1) h2 (ih fun a ha => e a (List.mem_cons_of_mem _ ha))

/-- If the headers are as they were, what could be followed still can. -/
theorem good_keep {f : Half} {B B' : List Nat} (hB : ∀ a, a ∈ B → a ∈ B') (hh : ∀ a, a ∈ B → bsize τ a = bsize σ a)
    (hb : ∀ b : BitVec 18, f.has b → base σ b ∈ B → base σ b + inner σ b = b.toNat → inner σ b ≤ bsize σ (base σ b) → base τ b = base σ b ∧ inner τ b = inner σ b)
    {v : Value} (h : Good σ f B v) : Good τ f B' v := by
  intro b e
  obtain ⟨h1, h2⟩ := h b e
  refine ⟨fun hin => ?_, h2⟩
  obtain ⟨g1, g2, g3, g4⟩ := h1 hin
  obtain ⟨e1, e2⟩ := hb b hin g1 g2 g3
  rw [e1, e2, hh _ g1]; exact ⟨hB _ g1, g2, g3, g4⟩

/-- The new block in the world. -/
def World.add (W : World) (a : BitVec 18) (o : Obj) : World where
  B := W.B ++ [a.toNat]
  obj := fun b => if b = a then some o else W.obj b

/-- The state after an allocation of `n` fields `v 0`, `v 1`, ...: accu has the block. -/
def allocd (σ : Spec) (n : Nat) (tag : BitVec 8) (v : Nat → Value) : Spec :=
  { σ with accu := .block σ.hp, hp := σ.hp + BitVec.ofNat 18 (n + 1),
           heap := lay σ.heap σ.hp (n + 1) fun i => if i = 0 then .hdr (BitVec.ofNat 16 n) tag else .val (v (i - 1)) }
/-- The same, whatever the fields are. -/
def allocc (σ : Spec) (n : Nat) (tag : BitVec 8) (v : Nat → Cell) : Spec :=
  { σ with accu := .block σ.hp, hp := σ.hp + BitVec.ofNat 18 (n + 1),
           heap := lay σ.heap σ.hp (n + 1) fun i => if i = 0 then .hdr (BitVec.ofNat 16 n) tag else v (i - 1) }

theorem Ok.hp_new (O : Ok F W μ σ) : W.obj σ.hp = none := by
  cases h : W.obj σ.hp with
  | none => rfl
  | some o =>
    have h2 := (fit_halves O.fit).2.2; have h3 := O.snd.blocks.le
    cases o with
    | exn k => have h1 := (O.exn _ k h).low; omega
    | str s =>
      rcases (O.strs _ s h).place with h1 | h1
      · have := O.inHalf h1; omega
      · omega
    | bytes l n => have := O.inHalf (O.byt _ l n h).place; omega
    | _ => have := O.inHalf (O.mem _ _ h).1; omega

theorem carry_add (O : Ok F W μ σ) {o : Obj} (x : Value) : Carry W x (W.add σ.hp o) x := by
  cases x with
  | int _ => rfl
  | code _ => rfl
  | block a =>
    intro o' h; refine ⟨a, rfl, ?_⟩
    simp only [World.add]; rw [if_neg]; · exact h
    rintro rfl; rw [O.hp_new] at h; cases h

theorem objOk_store {μ' : Store} {heap : BitVec 18 → Cell} {a : BitVec 18} {n : Nat} {o : Obj} (g : ∀ l k i, o = .cell l k → μ'.cells l i = μ.cells l i) (h : ObjOk F W μ heap a n o) : ObjOk F W μ' heap a n o := by
  cases o with
  | cell l k => exact ⟨h.1, fun i v hv => by rw [g l k i rfl] at hv; exact h.2 i v hv⟩
  | clo _ _ _ _ => exact h
  | pap _ _ _ _ => exact h
  | data _ _ => exact h
  | exn _ => exact h
  | str _ => exact h
  | bytes _ _ => exact h

/-- **Allocation.**  What is new in the store gets the next name. -/
theorem alloc_gen (O : Ok F W μ σ) {μ' : Store} {n : Nat} {tag : BitVec 8} {v : Nat → Cell} {o : Obj} (hn : n < 65536) (hr : σ.hp.toNat + n + 1 ≤ σ.limit.toNat)
    (ht' : tag ≠ infixTag) (hv : scanned tag → ∀ i, i < n → ∃ x, v i = .val x ∧ G F W σ x) (hrec : ∀ l, o.name = some l → l = μ.next ∧ μ.next < μ'.next)
    (hx : (∀ k, o ≠ .exn k) ∧ ∀ s, o ≠ .str s)
    (hglob : μ'.globs = μ.globs) (hnext : μ.next ≤ μ'.next) (hold : ∀ l i, l < μ.next → μ'.cells l i = μ.cells l i)
    (ho : ¬ o.still → TagOk o tag ∧ ObjOk F (W.add σ.hp o) μ' (allocc σ n tag v).heap σ.hp n o)
    (hb : ∀ l k, o = .bytes l k → BytesOk (W.add σ.hp o) μ' (allocc σ n tag v).heap σ.hp l k) :
    Ok F (W.add σ.hp o) μ' (allocc σ n tag v) := by
  have so := O.snd
  have hf := (fit_halves O.fit).2
  have hlim : σ.limit.toNat = (F.half σ).lo + (F.half σ).semi := by
    obtain ⟨h0, h⟩ := O.fit; simp only [Mem.half]; omega
  have htop := so.top
  have hN : σ.hp.toNat + (n + 1) ≤ 2 ^ 18 := by omega
  have old : ∀ x : BitVec 18, x.toNat < σ.hp.toNat → (allocc σ n tag v).heap x = σ.heap x := fun x hx => by
    exact lay_out σ.heap σ.hp (n + 1) (fun i => if i = 0 then Cell.hdr (BitVec.ofNat 16 n) tag else v (i - 1)) hN hx
  have hdr : (allocc σ n tag v).heap (A σ.hp.toNat) = .hdr (BitVec.ofNat 16 n) tag := by
    have := lay_nat σ.heap σ.hp (n + 1) (fun i => if i = 0 then Cell.hdr (BitVec.ofNat 16 n) tag else v (i - 1)) (i := 0) hN (by omega)
    exact this
  have new : ∀ i, i < n → (allocc σ n tag v).heap (A (σ.hp.toNat + 1 + i)) = v i := fun i hi => by
    have := lay_nat σ.heap σ.hp (n + 1) (fun i => if i = 0 then Cell.hdr (BitVec.ofNat 16 n) tag else v (i - 1)) (i := i + 1) hN (by omega)
    rw [show σ.hp.toNat + 1 + i = σ.hp.toNat + (i + 1) by omega]
    rw [show (allocc σ n tag v).heap = lay σ.heap σ.hp (n + 1) fun i => if i = 0 then .hdr (BitVec.ofNat 16 n) tag else v (i - 1) from rfl, this]
    rw [if_neg (by omega)]; rfl
  have inB : ∀ a, a ∈ W.B → a + 1 + bsize σ a ≤ σ.hp.toNat := fun a ha => (O.inHalf ha).2.1
  have hpB : σ.hp.toNat ∉ W.B := fun h => by have := inB _ h; omega
  have hA : ∀ a, a ∈ W.B → (allocc σ n tag v).heap (A a) = σ.heap (A a) := fun a ha => old _ (by have := inB a ha; rw [A_toNat (by omega)]; omega)
  have hs : ∀ a, a ∈ W.B → bsize (allocc σ n tag v) a = bsize σ a ∧ btag (allocc σ n tag v) a = btag σ a := fun a ha => by
    simp only [bsize, btag, hA a ha, and_self]
  have hsn : bsize (allocc σ n tag v) σ.hp.toNat = n ∧ btag (allocc σ n tag v) σ.hp.toNat = tag := by
    simp only [bsize, btag, hdr, and_true, BitVec.toNat_ofNat]; omega
  have hl : F.half (allocc σ n tag v) = F.half σ := half_congr rfl
  have keep : ∀ {w : Value}, G F W σ w → Good (allocc σ n tag v) (F.half σ) (W.add σ.hp o).B w := fun {w} hw =>
    good_keep (fun a ha => List.mem_append_left _ ha) (fun a ha => (hs a ha).1) (fun b _ g1 g2 g3 => by
      have := inB _ g1
      have e := old b (by omega)
      constructor
      · unfold base; rw [e]
      · unfold inner; rw [e]) hw
  have hself : Good (allocc σ n tag v) (F.half σ) (W.add σ.hp o).B (.block σ.hp) := by
    intro b e; cases e
    have h1 := base_plain (s := allocc σ n tag v) (b := σ.hp) (by rw [← A_of σ.hp]; exact hdr) ht'
    refine ⟨fun _ => ?_, fun h => absurd ⟨?_, ?_⟩ h⟩
    · rw [h1.1, h1.2]; exact ⟨by simp [World.add], rfl, Nat.zero_le _, by omega⟩
    · have := so.blocks.le; omega
    · omega
  have hpn : (allocc σ n tag v).hp.toNat = σ.hp.toNat + (n + 1) := by
    show (σ.hp + BitVec.ofNat 18 (n + 1)).toNat = _; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have low : F.low ≤ σ.hp.toNat := by have := (fit_halves O.fit).2.2; have := so.blocks.le; omega
  have hexn : ∀ a k, (W.add σ.hp o).obj a = some (.exn k) → W.obj a = some (.exn k) := fun a k h => by
    simp only [World.add] at h
    split at h
    · cases h; exact absurd rfl (hx.1 k)
    · exact h
  refine { fit := O.fit, snd := ?_, mem' := ?_, inj' := ?_, fresh' := ?_, globs := ?_, exn := ?_, exn1 := fun a a' k h1 h2 => O.exn1 a a' k (hexn _ _ h1) (hexn _ _ h2)
           exns := fun k hk => (O.exns k hk).carry (carry_add O _), strs := ?_, byt := ?_, bound := O.bound.carry (carry_add O _) }
  · rw [hl]
    refine { blocks := ?_, room := by rw [hpn]; omega, top := htop, low := so.low, fields := ?_, accu := hself, env := keep O.env
             stack := fun i h1 h2 => keep (O.stk h1 h2), globals := fun i hi => keep (O.glob hi) }
    · have := Blocks.snoc (Blocks.sub so.blocks hA) hdr ht'
      rw [hpn]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      rw [show σ.hp.toNat + (n + 1) = σ.hp.toNat + 1 + n by omega]; exact this
    · intro a ha ht i hi
      rcases List.mem_append.1 ha with ha | ha
      · rw [(hs a ha).2] at ht; rw [(hs a ha).1] at hi
        have h1 := inB a ha
        rw [old _ (by rw [A_toNat (by omega)]; omega)]
        have := so.fields a ha ht i hi
        generalize σ.heap (A (a + 1 + i)) = c at this ⊢
        cases c with
        | val w => exact keep this
        | hdr n t => exact this
        | raw w => exact this
        | junk w => exact this
      · rw [List.mem_singleton.1 ha] at hi ⊢; rw [hsn.1] at hi
        obtain ⟨x, e, g⟩ := hv (by rw [List.mem_singleton.1 ha, hsn.2] at ht; exact ht) i hi
        rw [new i hi, e]; exact keep g
  · intro a o' h nx
    simp only [World.add] at h
    split at h
    · next e => subst e; cases h; rw [hsn.1, hsn.2]; exact ⟨by simp [World.add], ho nx⟩
    · obtain ⟨m1, m2, m3⟩ := O.mem a o' h nx
      rw [(hs _ m1).1, (hs _ m1).2]
      refine ⟨List.mem_append_left _ m1, m2, objOk_store (μ := μ) (fun l k i e => hold l i (O.fresh a l k (e ▸ h))) <| objOk_mono m3 fun i y hi hy => ⟨y, ?_, carry_add O y⟩⟩
      have := inB _ m1
      rw [old _ (by rw [cell_nat (by omega)]; omega)]; exact hy
  · intro a a' o1 o2 l h1 h2 n1 n2
    simp only [World.add] at h1 h2
    split at h1
    · next e1 =>
      cases h1
      split at h2
      · next e2 => rw [e1, e2]
      · have := O.fresh' a' _ l h2 n2; have := (hrec l n1).1; omega
    · split at h2
      · cases h2; have := O.fresh' a _ l h1 n1; have := (hrec l n2).1; omega
      · exact O.inj' a a' _ _ l h1 h2 n1 n2
  · intro a o1 l h n1
    simp only [World.add] at h
    split at h
    · cases h; have := hrec l n1; omega
    · have := O.fresh' a _ l h n1; omega
  · intro k w hw
    rw [hglob] at hw
    obtain ⟨hk, r⟩ := O.globs k w hw
    exact ⟨hk, r.carry (carry_add O _)⟩
  · intro a k h
    refine (O.exn a k (hexn a k h)).keep (fun x hx => old x (by omega)) fun b hb hn => ?_
    simp only [World.add]; rw [if_neg (fun e => by subst e; omega)]; exact hn
  · intro a s h
    simp only [World.add] at h
    split at h
    · cases h; exact absurd rfl (hx.2 s)
    · obtain ⟨st, pl⟩ := O.strs a s h
      have l : a.toNat + 1 + strWords s ≤ σ.hp.toNat := by
        rcases pl with h1 | h1
        · have := inB _ h1
          have sz : bsize σ a.toNat = strWords s := by unfold bsize; rw [A_of, st.hdr]; exact size16 st.small
          omega
        · omega
      exact ⟨st.keep (old _ (by omega)) fun i hi => old _ (by rw [cell_nat (by omega)]; omega), pl.imp_left (List.mem_append_left _)⟩
  · intro a l k h
    simp only [World.add] at h
    split at h
    · next e => subst e; cases h; exact hb l k rfl
    · have st := O.byt a l k h
      have := inB _ st.place; rw [st.size.1] at this
      exact st.keep (fun i => hold l i (O.fresh' a _ l h rfl)) (old _ (by omega)) (fun i hi => old _ (by rw [cell_nat (by omega)]; omega)) (List.mem_append_left _ st.place)

/-- When the fields are values. -/
theorem alloc_new (O : Ok F W μ σ) {μ' : Store} {n : Nat} {tag : BitVec 8} {v : Nat → Value} {o : Obj} (hn : n < 65536) (hr : σ.hp.toNat + n + 1 ≤ σ.limit.toNat)
    (ht : TagOk o tag) (ht' : tag ≠ infixTag) (hv : ∀ i, i < n → G F W σ (v i)) (hrec : ∀ l k, o = .cell l k → l = μ.next ∧ μ.next < μ'.next)
    (hx : ¬ o.still)
    (hglob : μ'.globs = μ.globs) (hnext : μ.next ≤ μ'.next) (hold : ∀ l i, l < μ.next → μ'.cells l i = μ.cells l i)
    (ho : ObjOk F (W.add σ.hp o) μ' (allocd σ n tag v).heap σ.hp n o) :
    Ok F (W.add σ.hp o) μ' (allocd σ n tag v) := by
  refine alloc_gen O (v := fun i => .val (v i)) hn hr ht' (fun _ i hi => ⟨_, rfl, hv i hi⟩) (fun l e => ?_) ⟨fun k e => ?_, fun s e => ?_⟩ hglob hnext hold (fun _ => ⟨ht, ho⟩) (fun l k e => ?_)
  · cases o with
    | cell l' k => cases e; exact hrec l k rfl
    | bytes _ _ => exact absurd trivial hx
    | _ => cases e
  all_goals subst e; exact absurd trivial hx

theorem alloc_ok (O : Ok F W μ σ) {n : Nat} {tag : BitVec 8} {v : Nat → Value} {o : Obj} (hn : n < 65536) (hr : σ.hp.toNat + n + 1 ≤ σ.limit.toNat)
    (ht : scanned tag) (ht' : tag ≠ infixTag) (hv : ∀ i, i < n → G F W σ (v i)) (hrec : (∀ l k, o ≠ .cell l k) ∧ (∀ t vs, o ≠ .data t vs) ∧ ¬ o.still)
    (ho : ObjOk F (W.add σ.hp o) μ (allocd σ n tag v).heap σ.hp n o) :
    Ok F (W.add σ.hp o) μ (allocd σ n tag v) :=
  alloc_new O hn hr ⟨ht, fun t vs e => absurd e (hrec.2.1 t vs)⟩ ht' hv (fun l k e => absurd e (hrec.1 l k)) hrec.2.2 rfl (Nat.le_refl _) (fun _ _ _ => rfl) ho

/-- Fields of different blocks are different words. -/
theorem Ok.cell_ne (O : Ok F W μ σ) {a b : BitVec 18} (ha : a.toNat ∈ W.B) (hb : b.toNat ∈ W.B) {i j : Nat} (hi : i < bsize σ a.toNat) (hj : j < bsize σ b.toNat)
    (h : cellAt a i = cellAt b j) : a = b ∧ i = j := by
  have h1 := O.inHalf ha; have h2 := O.inHalf hb; have := O.snd.top
  have := congrArg BitVec.toNat h
  rw [cell_nat (by omega), cell_nat (by omega)] at this
  by_cases e : a.toNat = b.toNat
  · exact ⟨BitVec.eq_of_toNat_eq e, by omega⟩
  · have := O.snd.blocks.apart ha hb e; omega

/-- **A write** to field `i` of block `a`: the store may change with it, as long as `a`'s own meaning is right (`ho`). -/
theorem write_gen (O : Ok F W μ σ) {a : BitVec 18} {i : Nat} {x y : Cell} {μ' : Store} (ha : a.toNat ∈ W.B) (hstr : ∀ s, W.obj a ≠ some (.str s))
    (hi : i < bsize σ a.toNat) (hx : σ.heap (cellAt a i) = x) (nx : ∀ n t, x ≠ .hdr n t) (ny : ∀ n t, y ≠ .hdr n t) (hy : scanned (btag σ a.toNat) → ∃ v, y = .val v ∧ G F W σ v)
    (hh : τ.heap = lay σ.heap (cellAt a i) 1 fun _ => y) (hp : τ.hp = σ.hp) (l : τ.limit = σ.limit) (g : τ.globals = σ.globals)
    (ga : G F W σ τ.accu) (ge : G F W σ τ.env) (gs : ∀ i, τ.sp.toNat ≤ i → i < 2 ^ 15 - 1 → G F W σ (τ.stack (BitVec.ofNat 15 i)))
    (hglob : μ'.globs = μ.globs) (hnext : μ'.next = μ.next)
    (ho : ∀ b o, W.obj b = some o → ¬ o.still → (b ≠ a → ObjOk F W μ τ.heap b (bsize σ b.toNat) o) → ObjOk F W μ' τ.heap b (bsize σ b.toNat) o)
    (hb : ∀ b l n, W.obj b = some (.bytes l n) → (b ≠ a → BytesOk W μ τ.heap b l n) → BytesOk W μ' τ.heap b l n) :
    Ok F W μ' τ := by
  have so := O.snd
  have h1 := O.inHalf ha; have htop := so.top
  have val : ∀ z, τ.heap z = if z = cellAt a i then y else σ.heap z := by
    intro z; rw [hh]; unfold lay
    by_cases e : z = cellAt a i
    · subst e; simp
    · rw [if_neg, if_neg e]
      intro q
      have q0 : (z - cellAt a i).toNat = 0 := by omega
      have : z - cellAt a i = 0 := BitVec.eq_of_toNat_eq (by simpa using q0)
      exact e (by have := congrArg (· + cellAt a i) this; simpa [BitVec.sub_add_cancel] using this)
  -- no header is written
  have hdrs : ∀ b, b ∈ W.B → τ.heap (A b) = σ.heap (A b) := by
    intro b hb
    rw [val, if_neg]
    intro e
    have h2 := O.inHalf hb
    have := congrArg BitVec.toNat e
    rw [A_toNat (by omega), cell_nat (by omega)] at this
    by_cases q : a.toNat = b
    · omega
    · have := so.blocks.apart ha hb q; omega
  have hsz : ∀ b, b ∈ W.B → bsize τ b = bsize σ b ∧ btag τ b = btag σ b := fun b hb => by simp only [bsize, btag, hdrs b hb, and_self]
  have hl : F.half τ = F.half σ := half_congr l
  have keep : ∀ {w : Value}, G F W σ w → Good τ (F.half σ) W.B w := fun {w} hw =>
    good_keep (fun _ h => h) (fun b hb => (hsz b hb).1) (fun b _ g1 g2 g3 => by
      by_cases e : b = cellAt a i
      · -- the old field was no header, and the new one is none
        have pl : ∀ (s : Spec) (c : Cell), s.heap b = c → (∀ n t, c ≠ .hdr n t) → base s b = b.toNat ∧ inner s b = 0 := by
          intro s c h1 h2; unfold base inner; rw [h1]; cases c with
          | hdr n t => exact absurd rfl (h2 n t)
          | _ => exact ⟨rfl, rfl⟩
        have o1 := pl σ x (by rw [e]; exact hx) nx
        have n1 := pl τ y (by rw [val, if_pos e]) ny
        rw [o1.1, o1.2, n1.1, n1.2]; exact ⟨rfl, rfl⟩
      · have : τ.heap b = σ.heap b := by rw [val, if_neg e]
        unfold base inner; rw [this]; exact ⟨rfl, rfl⟩) hw
  refine { fit := by have := O.fit; unfold Mem.Fit at *; rw [l]; exact this, snd := ?_, mem' := ?_, inj' := O.inj', fresh' := fun a o l h n => by rw [hnext]; exact O.fresh' a o l h n, globs := ?_, exn1 := O.exn1, exns := by rw [g]; exact O.exns
           exn := fun b k h => (O.exn b k h).keep (fun x hx => by
             rw [val, if_neg]; rintro rfl; have h3 := (fit_halves O.fit).2.2; rw [cell_nat (by omega)] at hx; omega) fun _ _ h => h
           strs := fun b s h => ?_, byt := fun b l' n h => hb b l' n h fun ne => ?_, bound := by rw [g]; exact O.bound }
  · rw [hl]
    refine { blocks := by rw [hp]; exact Blocks.sub so.blocks hdrs, room := by rw [hp]; exact so.room, top := so.top, low := so.low, fields := ?_
             accu := keep ga, env := keep ge, stack := fun i h1 h2 => keep (gs i h1 h2), globals := fun i hi => by rw [g]; exact keep (O.glob hi) }
    intro b hb ht j hj
    rw [(hsz b hb).2] at ht; rw [(hsz b hb).1] at hj
    rw [val]; split
    · next e =>
      rw [show A (b + 1 + j) = cellAt (A b) j by have := O.inHalf hb; rw [← cell_A, A_toNat (by omega)]] at e
      have hb' : (A b).toNat = b := by have := O.inHalf hb; exact A_toNat (by omega)
      have ea := (O.cell_ne (a := A b) (b := a) (by rw [hb']; exact hb) ha (by rw [hb']; exact hj) hi e).1
      obtain ⟨v, rfl, g⟩ := hy (by rw [← ea, hb']; exact ht)
      exact keep g
    · have := so.fields b hb ht j hj
      generalize σ.heap (A (b + 1 + j)) = c at this ⊢
      cases c with
      | val w => exact keep this
      | hdr n t => exact this
      | raw w => exact this
      | junk w => exact this
  · intro b o hb nx
    obtain ⟨m1, m2, m3⟩ := O.mem b o hb nx
    rw [(hsz _ m1).1, (hsz _ m1).2]
    refine ⟨m1, m2, ho b o hb nx fun ne => objOk_mono m3 fun j z hj hz => ⟨z, ?_, .refl _ _⟩⟩
    rw [val, if_neg]; · exact hz
    intro e; exact ne (O.cell_ne m1 ha hj hi e).1
  · intro k w hw; rw [hglob] at hw; rw [g]; exact O.globs k w hw
  · -- a string's words are where they were: `a` is none
    obtain ⟨st, pl⟩ := O.strs b s h
    have h3 := (fit_halves O.fit).2.2
    have sz := st.size.1
    have out : ∀ j, j < strWords s → cellAt b j ≠ cellAt a i := fun j hj e => by
      rcases pl with pl | pl
      · have := (O.cell_ne pl ha (by rw [sz]; exact hj) hi e).1; subst this; exact hstr s h
      · have := congrArg BitVec.toNat e; rw [cell_nat (by omega), cell_nat (by omega)] at this; omega
    refine ⟨st.keep ?_ fun j hj => by rw [val, if_neg (out j hj)], pl⟩
    rw [val, if_neg]; intro e; have := st.hdr; rw [e, hx] at this; exact nx _ _ this
  · have st := O.byt b l' n h
    have sz := st.size.1
    refine st.keep (fun _ => rfl) ?_ (fun j hj => ?_) st.place
    · rw [val, if_neg]; intro e; obtain ⟨s, _, g, _⟩ := st.text; have := g.hdr; rw [e, hx] at this; exact nx _ _ this
    · rw [val, if_neg]; intro e; exact ne (O.cell_ne st.place ha (by rw [sz]; exact hj) hi e).1

/-- Bytes are not changed by a write to a record or an array. -/
theorem Ok.set_apart (O : Ok F W μ σ) {b : BitVec 18} {l i : Nat} {k : Option Nat} {v : Val} (ob : W.obj b = some (.cell l k)) :
    ∀ b' l' n j, W.obj b' = some (.bytes l' n) → (μ.set l i v).cells l' j = μ.cells l' j := by
  intro b' l' n j h
  simp only [Store.set]; rw [if_neg]
  rintro ⟨rfl, _⟩
  have := O.inj' b' b _ _ l' h ob rfl rfl; subst this; rw [h] at ob; cases ob

/-- A field that is a value, of a record or an array. -/
theorem write_ok (O : Ok F W μ σ) {a : BitVec 18} {i : Nat} {x y : Value} {μ' : Store} (ha : a.toNat ∈ W.B) (hs : scanned (btag σ a.toNat))
    (hi : i < bsize σ a.toNat) (hx : σ.heap (cellAt a i) = .val x) (hy : G F W σ y)
    (hh : τ.heap = lay σ.heap (cellAt a i) 1 fun _ => .val y) (hp : τ.hp = σ.hp) (l : τ.limit = σ.limit) (g : τ.globals = σ.globals)
    (ga : G F W σ τ.accu) (ge : G F W σ τ.env) (gs : ∀ i, τ.sp.toNat ≤ i → i < 2 ^ 15 - 1 → G F W σ (τ.stack (BitVec.ofNat 15 i)))
    (hglob : μ'.globs = μ.globs) (hnext : μ'.next = μ.next) (hcells : ∀ b l' n j, W.obj b = some (.bytes l' n) → μ'.cells l' j = μ.cells l' j)
    (ho : ∀ b o, W.obj b = some o → ¬ o.still → (b ≠ a → ObjOk F W μ τ.heap b (bsize σ b.toNat) o) → ObjOk F W μ' τ.heap b (bsize σ b.toNat) o) :
    Ok F W μ' τ := by
  refine write_gen O ha (fun s h => ?_) hi hx (fun _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ => ⟨y, rfl, hy⟩) hh hp l g ga ge gs hglob hnext ho fun b l' n h k => ?_
  · have := (O.strs a s h).at_.size.2; rw [this] at hs; exact absurd hs (by decide)
  · have ne : b ≠ a := fun e => by subst e; rw [(O.byt b l' n h).size.2] at hs; exact absurd hs (by decide)
    have k := k ne
    exact k.keep (fun j => hcells b l' n j h) rfl (fun _ _ => rfl) k.place

/-! ### The registers, once more -/

theorem Ok.at (O : Ok F W μ σ) (c : Nat) : Ok F W μ (σ.at c) := O.regs rfl rfl rfl rfl O.accu O.env fun i h h' => O.stk h h'
theorem Ok.set_accu (O : Ok F W μ σ) {x : Value} (h : G F W σ x) : Ok F W μ { σ with accu := x } := O.regs rfl rfl rfl rfl h O.env fun i h h' => O.stk h h'
theorem Ok.up (O : Ok F W μ σ) {x : Value} {sp : BitVec 15} (h : G F W σ x) (hs : σ.sp.toNat ≤ sp.toNat) : Ok F W μ { σ with accu := x, sp := sp } :=
  O.regs rfl rfl rfl rfl h O.env fun i h h' => O.stk (Nat.le_trans hs h) h'

theorem sub_one' {a : BitVec 15} (h : 0 < a.toNat) : (a - 1).toNat = a.toNat - 1 := by
  have := a.isLt; rw [BitVec.toNat_sub]; simp; omega
theorem Ok.push (O : Ok F W μ σ) (p : 0 < σ.sp.toNat) : Ok F W μ σ.push := by
  refine O.regs rfl rfl rfl rfl O.accu O.env fun i h h' => ?_
  have h : σ.sp.toNat - 1 ≤ i := by have := sub_one' p; exact this ▸ h
  simp only [Spec.push]
  split
  · exact O.accu
  · next e =>
    refine O.stk ?_ h'
    by_cases q : i = σ.sp.toNat - 1
    · exact absurd (BitVec.eq_of_toNat_eq (by rw [sub_one' p, BitVec.toNat_ofNat]; omega)) e
    · omega

/-! ### Runs -/

/-- An APPTERM or a RESTART that would leave more than 256 arguments pending, which this machine has no room to count. -/
def Crowded (F : Mem) (s : Spec) : Prop :=
  0 < s.extra.toNat ∧ Step F s .stuck ∧ ∃ op, decode ((F.code s.pc).setWidth 8) = some op ∧ (op = .appterm ∨ op = .appterm1 ∨ op = .appterm2 ∨ op = .appterm3 ∨ op = .restart)

/-- Whatever the collector does, the machine gets from `s` to a state where `P` holds, in `n` steps altogether if `k` were taken before;
unless it runs out of stack, of memory (that is: no new state after a collection), or of room to count arguments. -/
inductive Must (F : Mem) (P : Nat → Spec → Prop) : Nat → Spec → Prop
  | done {k : Nat} {s : Spec} : P k s → Must F P k s
  | full {k : Nat} {s : Spec} : Full s → Must F P k s
  | crowded {k : Nat} {s : Spec} : Crowded F s → Must F P k s
  | step {k : Nat} {s u : Spec} : Step F s (.next u) → Must F P (k + 1) u → Must F P k s
  | gc {k : Nat} {s : Spec} : Step F s .heapFull → F.Fit s → (∃ B, Sound s (F.half s) B) →
      (∀ s' L, Moved s s' (F.half s) (F.to s) L → s'.step F.code ≠ .heapFull → ∃ u, Step F s' (.next u)) →
      (∀ s' L u, Moved s s' (F.half s) (F.to s) L → s'.step F.code ≠ .heapFull → Step F s' (.next u) → Must F P (k + 1) u) → Must F P k s

theorem Go.must {P : Nat → Spec → Prop} : ∀ {j k : Nat} {x y : Spec}, Go F j x y → Must F P (k + j) y → Must F P k x
  | 0, k, x, y, h, m => by cases h; exact m
  | j + 1, k, x, y, ⟨u, r, h, g⟩, m => .step h (g.must (by rw [show k + 1 + j = k + (j + 1) by omega]; exact m))

/-- Straight-line code: a lemma that says where the machine gets to, or that the stack is full there. -/
theorem Must.from {P : Nat → Spec → Prop} {k : Nat} {x : Spec} {Q : Spec → Prop} (h : ∃ j y, Go F j x y ∧ (Q y ∨ Full y)) (g : ∀ j y, k ≤ j → Q y → Must F P j y) : Must F P k x := by
  obtain ⟨j, y, g1, h | h⟩ := h
  · exact g1.must (g _ y (by omega) h)
  · exact g1.must (.full h)

theorem Must.settle {P : Nat → Spec → Prop} {k : Nat} {s : St} (w : WF s) {x σ : Spec} (h : At s x σ) (a : Agree F s s.fz s.cp)
    (g : ∀ j, k ≤ j → Room σ → Must F P j (σ.at s.cp)) : Must F P k x := by
  obtain ⟨j, g1⟩ := Ml.settle w h a
  rcases room_or σ with r | r
  · exact g1.must (g _ (by omega) r)
  · exact g1.must (.full r)

end Ml
