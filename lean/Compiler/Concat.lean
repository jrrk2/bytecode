import Compiler.Hardware
/-
Strings put together.  `^` is no primitive: a program (comp.ml itself, for one) defines it, with create_bytes, bytes_set and two loops.  Here is that definition, and that
it means what it should: the characters of the one, then those of the other, in new bytes, with everything else in the store as it was.  That the machine then does it is
`phrase_on_rtl`, as for any other program.
-/
namespace Ml
set_option autoImplicit false

/-- What is between `let (^) a b =` and the end:
    let n = string_length a in let m = string_length b in let r = create_bytes (n + m) in
    for i = 0 to n - 1 do bytes_set r i (string_get a i) done;
    for i = 0 to m - 1 do bytes_set r (n + i) (string_get b i) done;
    bytes_to_string r -/
def concat : Expr :=
  .letin "n" (.prim .strlen [.var "a"]) <| .letin "m" (.prim .strlen [.var "b"]) <|
  .letin "r" (.prim .create [.binop (.arith .add) (.var "n") (.var "m")]) <|
  .letin "_" (.for "i" (.int 0) (.binop (.arith .sub) (.var "n") (.int 1)) true (.prim .bset [.var "r", .var "i", .prim .strget [.var "a", .var "i"]])) <|
  .letin "_" (.for "i" (.int 0) (.binop (.arith .sub) (.var "m") (.int 1)) true (.prim .bset [.var "r", .binop (.arith .add) (.var "n") (.var "i"), .prim .strget [.var "b", .var "i"]])) <|
  .prim .same [.var "r"]

/-- Nothing but `l` is different. -/
structure But (l : Nat) (μ μ' : Store) : Prop where
  globs : μ'.globs = μ.globs
  next : μ'.next = μ.next
  cells : ∀ l' i, l' ≠ l → μ'.cells l' i = μ.cells l' i

/-- Not the bytes `l`. -/
def Val.notBytes (l : Nat) : Val → Prop
  | .bytes l' _ => l' ≠ l
  | _ => True

theorem text_same {μ μ' : Store} {v : Val} {l : Nat} (b : ∀ l' i, l' ≠ l → μ'.cells l' i = μ.cells l' i) (n : v.notBytes l) : v.text μ' = v.text μ := by
  cases v with
  | bytes l' k => simp only [Val.text, b l' _ n]
  | _ => rfl

def chr (c : BitVec 8) : Val := .int (c.setWidth 31)

theorem mapM_all {α β : Type} {f : α → Option β} : ∀ {l : List α} {r : List β}, r.length = l.length → (∀ i, (h : i < l.length) → (h' : i < r.length) → f l[i] = some r[i]) → l.mapM f = some r
  | [], [], _, _ => by simp
  | a :: l, b :: r, h, g => by
    rw [List.mapM_cons, show f a = some b from g 0 (by simp) (by simp), mapM_all (l := l) (r := r) (by simpa using h) fun i h1 h2 => g (i + 1) (by simpa using h1) (by simpa using h2)]; rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h

/-- A loop that puts the characters of `s` into bytes `l` from place `o` up. -/
theorem turns_fill {f : BitVec 31 → Store → Res} {l o : Nat} {s : List (BitVec 8)} {μ0 : Store} (small : s.length < 2 ^ 30)
    (hf : ∀ j μ, (h : j < s.length) → But l μ0 μ → f (BitVec.ofNat 31 j) μ = .val (.int 0) (μ.set l (o + j) (chr s[j]))) :
    ∀ k i μ, i + k + 1 = s.length → But l μ0 μ → ∃ μ', turns f true k (BitVec.ofNat 31 i) μ = .val (.int 0) μ' ∧ But l μ0 μ' ∧
      ∀ x, μ'.cells l x = if o + i ≤ x ∧ x < o + s.length then s[x - o]?.map chr else μ.cells l x := by
  have set : ∀ {μ : Store} {i : Nat} {v : Val}, But l μ0 μ → But l μ0 (μ.set l i v) := fun b =>
    ⟨b.globs, b.next, fun l' i' h => by simp only [Store.set]; rw [if_neg fun q => h q.1]; exact b.cells l' i' h⟩
  intro k
  induction k with
  | zero =>
    intro i μ hi b
    refine ⟨_, by rw [turns, hf i μ (by omega) b]; rfl, set b, fun x => ?_⟩
    simp only [Store.set, true_and]
    by_cases e : x = o + i
    · subst e; rw [if_pos rfl, if_pos (by omega), Nat.add_sub_cancel_left, List.getElem?_eq_getElem (by omega)]; rfl
    · rw [if_neg e, if_neg (by omega)]
  | succ k ih =>
    intro i μ hi b
    obtain ⟨μ', h1, h2, h3⟩ := ih (i + 1) (μ.set l (o + i) (chr s[i])) (by omega) (set b)
    refine ⟨μ', ?_, h2, fun x => ?_⟩
    · rw [turns, hf i μ (by omega) b]
      simp only [Res.bind, if_true]
      rw [show BitVec.ofNat 31 i + 1 = BitVec.ofNat 31 (i + 1) by rw [BitVec.ofNat_add]; rfl]; exact h1
    · rw [h3 x]
      simp only [Store.set, true_and]
      by_cases e : x = o + i
      · subst e; rw [if_neg (by omega), if_pos rfl, if_pos (by omega), Nat.add_sub_cancel_left, List.getElem?_eq_getElem (by omega)]; rfl
      · rw [if_neg e]
        by_cases c : o + i ≤ x ∧ x < o + s.length
        · rw [if_pos (by omega), if_pos c]
        · rw [if_neg (by omega), if_neg c]

/-- for i = 0 to length s - 1. -/
theorem for_fill {f : BitVec 31 → Store → Res} {l o : Nat} {s : List (BitVec 8)} {μ0 μ : Store} (small : s.length < 2 ^ 30) (b : But l μ0 μ)
    (hf : ∀ j μ, (h : j < s.length) → But l μ0 μ → f (BitVec.ofNat 31 j) μ = .val (.int 0) (μ.set l (o + j) (chr s[j]))) :
    ∃ μ', forLoop f true 0 (BitVec.ofNat 31 s.length - 1) μ = .val (.int 0) μ' ∧ But l μ0 μ' ∧
      ∀ x, μ'.cells l x = if o ≤ x ∧ x < o + s.length then s[x - o]?.map chr else μ.cells l x := by
  have hi : (BitVec.ofNat 31 s.length - 1).toInt = (s.length : Int) - 1 := by
    have e1 : (BitVec.ofNat 31 s.length).toInt = s.length := by
      have : (BitVec.ofNat 31 s.length).toNat = s.length := by rw [BitVec.toNat_ofNat]; omega
      rw [BitVec.toInt_eq_toNat_of_lt (by omega), this]
    rw [BitVec.toInt_sub, e1, show BitVec.toInt (1 : BitVec 31) = 1 from by decide, Int.bmod_eq_of_le (by omega) (by omega)]
  have lo : (0 : BitVec 31).toInt = 0 := rfl
  unfold forLoop
  rw [if_pos rfl, hi, lo]
  by_cases z : s.length = 0
  · rw [if_neg (by omega)]
    exact ⟨μ, rfl, b, fun x => by rw [if_neg (by omega)]⟩
  · rw [if_pos (by omega)]
    exact turns_fill (o := o) small hf (((s.length : Int) - 1 - 0).toNat) 0 μ (by omega) b

theorem let_val {ap : Val → List Val → Store → Res} {N : Nat} {Γ : Ctx} {x : String} {a b : Expr} {ρ : Locals} {μ μ' : Store} {v : Val} (h : evalE ap N Γ a ρ μ = .val v μ') :
    evalE ap N Γ (.letin x a b) ρ μ = evalE ap N Γ b ((x, v) :: ρ) μ' := by simp only [evalE, h, Res.bind]
theorem for_val {ap : Val → List Val → Store → Res} {N : Nat} {Γ : Ctx} {x : String} {a b c : Expr} {up : Bool} {ρ : Locals} {μ : Store} {l h : BitVec 31}
    (h1 : evalE ap N Γ a ρ μ = .val (.int l) μ) (h2 : evalE ap N Γ b ρ μ = .val (.int h) μ) :
    evalE ap N Γ (.for x a b up c) ρ μ = forLoop (fun i => evalE ap N Γ c ((x, .int i) :: ρ)) up l h μ := by simp only [evalE, h1, h2, Res.bind]

/-- **`a ^ b`** is the characters of `a`, then those of `b`: in new bytes, and nothing that was in the store is different. -/
theorem concat_means {ap : Val → List Val → Store → Res} {N : Nat} {Γ : Ctx} {ρ : Locals} {μ : Store} {va vb : Val} {s t : List (BitVec 8)} (ha : ρ.lookup "a" = some va) (hb : ρ.lookup "b" = some vb)
    (hs : va.text μ = some s) (ht : vb.text μ = some t) (na : va.notBytes μ.next) (nb : vb.notBytes μ.next) (small : s.length + t.length < 262140) :
    ∃ μ', evalE ap N Γ concat ρ μ = .val (.bytes μ.next (s.length + t.length)) μ' ∧ (Val.bytes μ.next (s.length + t.length)).text μ' = some (s ++ t) ∧
      μ'.globs = μ.globs ∧ μ'.next = μ.next + 1 ∧ ∀ l i, l ≠ μ.next → μ'.cells l i = μ.cells l i := by
  let l := μ.next
  let μ1 := μ.new (List.replicate (s.length + t.length) (.int 0))
  have b0 : ∀ l' i, l' ≠ l → μ1.cells l' i = μ.cells l' i := fun l' i h => by show (if l' = μ.next then _ else _) = _; rw [if_neg h]
  have sum : BitVec.ofNat 31 s.length + BitVec.ofNat 31 t.length = BitVec.ofNat 31 (s.length + t.length) := (BitVec.ofNat_add ..).symm
  have sumN : (BitVec.ofNat 31 (s.length + t.length)).toNat = s.length + t.length := by rw [BitVec.toNat_ofNat]; omega
  have byte : ∀ c : BitVec 8, ((c.setWidth 31).setWidth 8).setWidth 31 = c.setWidth 31 := fun c => by
    congr 1; exact (BitVec.setWidth_setWidth_of_le _ (by omega)).trans (BitVec.setWidth_eq _)
  have bb : ∀ {μ2}, But l μ1 μ2 → ∀ l' i, l' ≠ l → μ2.cells l' i = μ.cells l' i := fun b l' i h => (b.cells l' i h).trans (b0 l' i h)
  -- the first loop
  obtain ⟨μ2, r2, B2, c2⟩ := for_fill (o := 0) (s := s) (μ0 := μ1) (μ := μ1) (l := l) (by omega) ⟨rfl, rfl, fun _ _ _ => rfl⟩
    (f := fun i => evalE ap N Γ (.prim .bset [.var "r", .var "i", .prim .strget [.var "a", .var "i"]])
      (("i", .int i) :: ("r", .bytes l (s.length + t.length)) :: ("m", .int (BitVec.ofNat 31 t.length)) :: ("n", .int (BitVec.ofNat 31 s.length)) :: ρ)) (fun j μ' h b => by
      have e : (BitVec.ofNat 31 j).toNat = j := by rw [BitVec.toNat_ofNat]; omega
      have tx : va.text μ' = some s := (text_same (bb b) na).trans hs
      simp [evalE, evalArgs, List.lookup, ha, Res.bind, prim, tx, e, List.getElem?_eq_getElem h, chr, show j < s.length + t.length by omega])
  -- the second
  obtain ⟨μ3, r3, B3, c3⟩ := for_fill (o := s.length) (s := t) (μ0 := μ1) (μ := μ2) (l := l) (by omega) B2
    (f := fun i => evalE ap N Γ (.prim .bset [.var "r", .binop (.arith .add) (.var "n") (.var "i"), .prim .strget [.var "b", .var "i"]])
      (("i", .int i) :: ("_", .int 0) :: ("r", .bytes l (s.length + t.length)) :: ("m", .int (BitVec.ofNat 31 t.length)) :: ("n", .int (BitVec.ofNat 31 s.length)) :: ρ)) (fun j μ' h b => by
      have e : (BitVec.ofNat 31 j).toNat = j := by rw [BitVec.toNat_ofNat]; omega
      have e2 : (BitVec.ofNat 31 s.length + BitVec.ofNat 31 j).toNat = s.length + j := by rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
      have tx : vb.text μ' = some t := (text_same (bb b) nb).trans ht
      simp [evalE, evalArgs, List.lookup, hb, Res.bind, prim, binop, Vm.Bin.eval, tx, e, e2, List.getElem?_eq_getElem h, chr, show s.length + j < s.length + t.length by omega])
  refine ⟨μ3, ?_, ?_, B3.globs, B3.next, bb B3⟩
  · have ty : ∀ {μ' v w}, evalE ap N Γ (.binop (.arith .sub) (.var "n") (.int 1)) (("r", v) :: ("m", w) :: ("n", .int (BitVec.ofNat 31 s.length)) :: ρ) μ' = .val (.int (BitVec.ofNat 31 s.length - 1)) μ' := by
      intro μ' v w; simp [evalE, Res.bind, binop, Vm.Bin.eval, List.lookup]
    rw [concat, let_val (v := .int (BitVec.ofNat 31 s.length)) (μ' := μ) (by simp [evalE, evalArgs, ha, Res.bind, prim, hs]),
      let_val (v := .int (BitVec.ofNat 31 t.length)) (μ' := μ) (by simp [evalE, evalArgs, List.lookup, hb, Res.bind, prim, ht]),
      let_val (v := .bytes l (s.length + t.length)) (μ' := μ1) (by simp [evalE, evalArgs, List.lookup, Res.bind, prim, binop, Vm.Bin.eval, sum, sumN, small, l, μ1]),
      let_val (v := .int 0) (μ' := μ2) ((for_val (l := 0) (h := BitVec.ofNat 31 s.length - 1) rfl ty).trans r2),
      let_val (v := .int 0) (μ' := μ3) ((for_val (l := 0) (h := BitVec.ofNat 31 t.length - 1) rfl (by simp [evalE, Res.bind, binop, Vm.Bin.eval, List.lookup])).trans r3)]
    simp [evalE, evalArgs, List.lookup, Res.bind, prim, l]
  · refine mapM_all (by rw [List.length_range, List.length_append]) fun i h1 h2 => ?_
    rw [List.length_range] at h1
    rw [List.getElem_range]
    have : μ3.cells l i = some (chr (s ++ t)[i]) := by
      rw [c3 i, c2 i]
      by_cases h : i < s.length
      · rw [if_neg (by omega), if_pos (by omega), Nat.sub_zero, List.getElem?_eq_getElem h, List.getElem_append_left h]; rfl
      · rw [if_pos (by omega), List.getElem?_eq_getElem (by omega), List.getElem_append_right (by omega)]; rfl
    show (match μ3.cells l i with | some (.int c) => some (c.setWidth 8) | _ => none) = _
    rw [this]; exact congrArg some ((BitVec.setWidth_setWidth_of_le _ (by omega)).trans (BitVec.setWidth_eq _))

/-- The function itself, called. -/
theorem concat_call {N : Nat} {Γ : Ctx} {ρ : Locals} {grp : List (String × List String × Expr)} {μ : Store} {va vb : Val} {s t : List (BitVec 8)}
    (hs : va.text μ = some s) (ht : vb.text μ = some t) (na : va.notBytes μ.next) (nb : vb.notBytes μ.next) (small : s.length + t.length < 262140) :
    ∃ μ', apply (N + 1) (.clo Γ ["a", "b"] concat ρ grp) [va, vb] μ = .val (.bytes μ.next (s.length + t.length)) μ' ∧ (Val.bytes μ.next (s.length + t.length)).text μ' = some (s ++ t) ∧
      μ'.globs = μ.globs ∧ μ'.next = μ.next + 1 ∧ ∀ l i, l ≠ μ.next → μ'.cells l i = μ.cells l i := by
  have h := concat_means (ap := apply N) (N := N + 1) (Γ := Γ) (ρ := inside Γ ["a", "b"] ρ grp [va, vb]) (va := va) (vb := vb) (by simp [inside, List.lookup]) (by simp [inside, List.lookup]) hs ht na nb small
  obtain ⟨μ', h1, h2⟩ := h
  exact ⟨μ', by simp [apply, rounds, rounds.round, h1], h2⟩

/-- It is a program that the compiler's theorem is about. -/
theorem concat_ok : concat.ok := by simp [concat, Expr.ok, okArgs, Prim.arity]

end Ml
