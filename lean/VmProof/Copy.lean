import VmProof.Refine
/-
Cheney's copying collector, without the clock: which blocks have been copied, where they went, and what each word
of memory holds meanwhile.
-/
namespace Vm

/-- A heap address. -/
abbrev A (n : Nat) : BitVec 18 := BitVec.ofNat 18 n

theorem A_toNat {n : Nat} (h : n < 2 ^ 18) : (A n).toNat = n := by rw [BitVec.toNat_ofNat]; omega
theorem A_of (b : BitVec 18) : A b.toNat = b := by simp
theorem A_inj {m n : Nat} (hm : m < 2 ^ 18) (hn : n < 2 ^ 18) : A m = A n ↔ m = n := by
  constructor
  · intro e; have := congrArg BitVec.toNat e; rwa [A_toNat hm, A_toNat hn] at this
  · intro e; rw [e]

/-! ### The order of copying gives every block its new place -/

/-- Words taken by the blocks of `L`: a header and the fields of each. -/
def tot (sz : Nat → Nat) : List Nat → Nat
  | [] => 0
  | b :: L => sz b + 1 + tot sz L

/-- Where in the copy block `a` starts. -/
def posn (sz : Nat → Nat) : List Nat → Nat → Nat
  | [], _ => 0
  | b :: L, a => if b = a then 0 else sz b + 1 + posn sz L a

theorem tot_append (sz : Nat → Nat) (L M : List Nat) : tot sz (L ++ M) = tot sz L + tot sz M := by
  induction L with
  | nil => simp [tot]
  | cons b L ih => simp only [List.cons_append, tot, ih]; omega

theorem posn_append {sz : Nat → Nat} {L : List Nat} {a : Nat} (h : a ∈ L) (M : List Nat) : posn sz (L ++ M) a = posn sz L a := by
  induction L with
  | nil => cases h
  | cons b L ih =>
    simp only [List.cons_append, posn]
    split
    · rfl
    · rename_i hb
      rw [ih (by cases h with | head => exact absurd rfl hb | tail _ h => exact h)]

theorem posn_new {sz : Nat → Nat} {L : List Nat} {a : Nat} (h : a ∉ L) (M : List Nat) : posn sz (L ++ a :: M) a = tot sz L := by
  induction L with
  | nil => simp [posn, tot]
  | cons b L ih =>
    have h1 : b ≠ a := fun e => h (by rw [e]; exact List.mem_cons_self ..)
    simp only [List.cons_append, posn, tot, if_neg h1]
    rw [ih fun h2 => h (List.mem_cons_of_mem _ h2)]

theorem posn_le {sz : Nat → Nat} {L : List Nat} {a : Nat} (h : a ∈ L) : posn sz L a + sz a + 1 ≤ tot sz L := by
  induction L with
  | nil => cases h
  | cons b L ih =>
    simp only [posn, tot]
    split
    · rename_i e; subst e; omega
    · rename_i hb
      have := ih (by cases h with | head => exact absurd rfl hb | tail _ h => exact h)
      omega

/-- The copies do not overlap. -/
theorem posn_apart {sz : Nat → Nat} {L : List Nat} {a b : Nat} (ha : a ∈ L) (hb : b ∈ L) (hne : a ≠ b) :
    posn sz L a + sz a + 1 ≤ posn sz L b ∨ posn sz L b + sz b + 1 ≤ posn sz L a := by
  induction L with
  | nil => cases ha
  | cons c L ih =>
    simp only [posn]
    by_cases h1 : c = a
    · subst h1; rw [if_pos rfl, if_neg hne]; left; omega
    · by_cases h2 : c = b
      · subst h2; rw [if_pos rfl, if_neg h1]; right; omega
      · rw [if_neg h1, if_neg h2]
        have h3 := ih (by cases ha with | head => exact absurd rfl h1 | tail _ h => exact h)
          (by cases hb with | head => exact absurd rfl h2 | tail _ h => exact h)
        omega

theorem posn_inj {sz : Nat → Nat} {L : List Nat} {a b : Nat} (ha : a ∈ L) (hb : b ∈ L) (h : posn sz L a = posn sz L b) : a = b :=
  Classical.byContradiction fun hne => by have := posn_apart (sz := sz) ha hb hne; omega

/-- Every word of the copy is in some block's copy. -/
theorem posn_cover {sz : Nat → Nat} {L : List Nat} (hn : L.Nodup) {x : Nat} (h : x < tot sz L) :
    ∃ a, a ∈ L ∧ posn sz L a ≤ x ∧ x ≤ posn sz L a + sz a := by
  induction L generalizing x with
  | nil => simp [tot] at h
  | cons b L ih =>
    simp only [tot] at h
    by_cases h1 : x ≤ sz b
    · exact ⟨b, List.mem_cons_self .., by simp [posn], by simp [posn]; exact h1⟩
    · obtain ⟨a, h2, h3, h4⟩ := ih (List.nodup_cons.1 hn).2 (x := x - (sz b + 1)) (by omega)
      have hba : b ≠ a := fun e => (List.nodup_cons.1 hn).1 (e ▸ h2)
      refine ⟨a, List.mem_cons_of_mem _ h2, ?_, ?_⟩ <;> simp only [posn, if_neg hba] <;> omega

theorem tot_erase {sz : Nat → Nat} {B : List Nat} {b : Nat} (h : b ∈ B) : tot sz B = sz b + 1 + tot sz (B.erase b) := by
  induction B with
  | nil => cases h
  | cons c B ih =>
    by_cases hc : c = b
    · subst hc; simp [tot]
    · have h' : b ∈ B := by cases h with | head => exact absurd rfl hc | tail _ h => exact h
      rw [List.erase_cons_tail (by simp [hc])]
      simp only [tot, ih h']; omega

/-- What is copied is no bigger than what there was. -/
theorem tot_le {sz : Nat → Nat} {L B : List Nat} (hn : L.Nodup) (hs : ∀ a, a ∈ L → a ∈ B) : tot sz L ≤ tot sz B := by
  induction L generalizing B with
  | nil => simp [tot]
  | cons b L ih =>
    have hb := hs b (List.mem_cons_self ..)
    rw [tot_erase hb]; simp only [tot]
    have := ih (B := B.erase b) (List.nodup_cons.1 hn).2 (fun a ha => by
      have hne : a ≠ b := fun e => (List.nodup_cons.1 hn).1 (e ▸ ha)
      exact (List.mem_erase_of_ne hne).2 (hs a (List.mem_cons_of_mem _ ha)))
    omega

theorem length_le {L B : List Nat} (hn : L.Nodup) (hs : ∀ a, a ∈ L → a ∈ B) : L.length ≤ B.length := by
  have h : ∀ M : List Nat, tot (fun _ => 0) M = M.length := by
    intro M; induction M with
    | nil => rfl
    | cons b M ih => simp only [tot, ih, List.length_cons]; omega
  have := tot_le (sz := fun _ => 0) hn hs
  rwa [h, h] at this

/-! ### A heap the collector can work on -/

/-- The number of fields of the block whose header is at `a`. -/
def bsize (s : Spec) (a : Nat) : Nat := match s.heap (A a) with | .hdr n _ => n.toNat | _ => 0
def btag (s : Spec) (a : Nat) : BitVec 8 := match s.heap (A a) with | .hdr _ t => t | _ => 0

/-- The blocks `B` lie one after another from `lo` to `hi`. -/
inductive Blocks (s : Spec) : Nat → Nat → List Nat → Prop
  | done (a) : Blocks s a a []
  | block {a hi n t B} : s.heap (A a) = .hdr n t → t ≠ infixTag → Blocks s (a + 1 + n.toNat) hi B → Blocks s a hi (a :: B)

/-- The half in use: `lo` .. `lo + semi`.  The image's constants, which never move, are below `low`. -/
structure Half where
  low : Nat
  lo : Nat
  semi : Nat

def Half.has (f : Half) (b : BitVec 18) : Prop := f.lo ≤ b.toNat ∧ b.toNat < f.lo + f.semi
instance (f : Half) (b : BitVec 18) : Decidable (f.has b) := inferInstanceAs (Decidable (_ ∧ _))

/-- The block a pointer belongs to, and how far into it the pointer is: not 0 for a closure inside a CLOSUREREC block. -/
def base (s : Spec) (b : BitVec 18) : Nat := match s.heap b with | .hdr n t => if t = infixTag then b.toNat - n.toNat else b.toNat | _ => b.toNat
def inner (s : Spec) (b : BitVec 18) : Nat := match s.heap b with | .hdr n t => if t = infixTag then n.toNat else 0 | _ => 0

/-- A value the collector can follow: a pointer into the half in use points at a block, or at an infix header in one;
any other pointer is to a constant. -/
def Good (s : Spec) (f : Half) (B : List Nat) (v : Value) : Prop :=
  ∀ b, v = .block b → (f.has b → base s b ∈ B ∧ base s b + inner s b = b.toNat ∧ inner s b ≤ bsize s (base s b) ∧ inner s b ≠ 1) ∧
    (¬ f.has b → b.toNat < f.low)

/-- What a field of a block may be, if the block's tag says that the collector looks inside. -/
def GoodCell (s : Spec) (f : Half) (B : List Nat) : Cell → Prop
  | .val v => Good s f B v
  | .hdr _ t => t = infixTag
  | _ => False

def scanned (t : BitVec 8) : Prop := ¬ 251#8 ≤ t
instance (t : BitVec 8) : Decidable (scanned t) := inferInstanceAs (Decidable (¬ _))

/-- The state is one the collector can work on. -/
structure Sound (s : Spec) (f : Half) (B : List Nat) : Prop where
  blocks : Blocks s f.lo s.hp.toNat B
  room : s.hp.toNat ≤ f.lo + f.semi
  top : f.lo + f.semi < 2 ^ 18
  low : f.low ≤ f.lo
  fields : ∀ a, a ∈ B → scanned (btag s a) → ∀ i, i < bsize s a → GoodCell s f B (s.heap (A (a + 1 + i)))
  accu : Good s f B s.accu
  env : Good s f B s.env
  stack : ∀ i, s.sp.toNat ≤ i → i < 2 ^ 15 - 1 → Good s f B (s.stack (BitVec.ofNat 15 i))
  globals : ∀ i, i < 2 ^ 13 → Good s f B (s.globals (BitVec.ofNat 13 i))

/-- The blocks a program can still reach: from accu, env, the stack and the globals, through fields. -/
inductive Live (s : Spec) (f : Half) : Nat → Prop
  | accu {b} : s.accu = .block b → f.has b → Live s f (base s b)
  | env {b} : s.env = .block b → f.has b → Live s f (base s b)
  | stack {i b} : s.sp.toNat ≤ i → i < 2 ^ 15 - 1 → s.stack (BitVec.ofNat 15 i) = .block b → f.has b → Live s f (base s b)
  | globals {i b} : i < 2 ^ 13 → s.globals (BitVec.ofNat 13 i) = .block b → f.has b → Live s f (base s b)
  | field {a i b} : Live s f a → scanned (btag s a) → i < bsize s a → s.heap (A (a + 1 + i)) = .val (.block b) → f.has b → Live s f (base s b)

theorem Blocks.le {s : Spec} {lo hi : Nat} {B : List Nat} (h : Blocks s lo hi B) : lo + tot (bsize s) B = hi := by
  induction h with
  | done => simp [tot]
  | @block a hi n t B h1 _ _ ih =>
    have e : bsize s a = n.toNat := by simp only [bsize, h1]
    simp only [tot, e]; omega

theorem Blocks.mem {s : Spec} {lo hi : Nat} {B : List Nat} (h : Blocks s lo hi B) {a : Nat} (ha : a ∈ B) :
    lo ≤ a ∧ a + 1 + bsize s a ≤ hi ∧ s.heap (A a) = .hdr (BitVec.ofNat 16 (bsize s a)) (btag s a) ∧ btag s a ≠ infixTag ∧ bsize s a < 65536 := by
  induction h with
  | done => cases ha
  | @block a' hi n t B h1 h2 h3 ih =>
    cases ha with
    | head =>
      have := h3.le; have := n.isLt
      refine ⟨Nat.le_refl _, ?_, ?_, ?_, ?_⟩ <;> simp only [bsize, btag, h1]
      · omega
      · simp
      · exact h2
      · omega
    | tail _ ha => have := ih ha; exact ⟨by omega, this.2⟩

theorem Blocks.apart {s : Spec} {lo hi : Nat} {B : List Nat} (h : Blocks s lo hi B) {a b : Nat} (ha : a ∈ B) (hb : b ∈ B) (hne : a ≠ b) :
    a + bsize s a < b ∨ b + bsize s b < a := by
  induction h with
  | done => cases ha
  | @block a' hi n t B h1 h2 h3 ih =>
    have e : bsize s a' = n.toNat := by simp only [bsize, h1]
    cases ha with
    | head => cases hb with
      | head => exact absurd rfl hne
      | tail _ hb => have := (h3.mem hb).1; left; omega
    | tail _ ha => cases hb with
      | head => have := (h3.mem ha).1; right; omega
      | tail _ hb => exact ih ha hb

/-! ### Forwarding -/

/-- Where a value points once the blocks of `L` are copied, in that order, to `to_`. -/
def forward (s : Spec) (f : Half) (to_ : Nat) (L : List Nat) (v : Value) : Value :=
  match v with
  | .block b => if f.has b then .block (A (to_ + posn (bsize s) L (base s b) + inner s b)) else v
  | v => v

def forwardCell (s : Spec) (f : Half) (to_ : Nat) (L : List Nat) : Cell → Cell
  | .val v => .val (forward s f to_ L v)
  | c => c

/-- Everything `v` points to has been copied. -/
def Black (s : Spec) (f : Half) (L : List Nat) (v : Value) : Prop := ∀ b, v = .block b → f.has b → base s b ∈ L
def BlackCell (s : Spec) (f : Half) (L : List Nat) : Cell → Prop
  | .val v => Black s f L v
  | _ => True

theorem Black.mono {s : Spec} {f : Half} {L : List Nat} {v : Value} (h : Black s f L v) (M : List Nat) : Black s f (L ++ M) v :=
  fun b e hb => List.mem_append_left _ (h b e hb)
theorem BlackCell.mono {s : Spec} {f : Half} {L : List Nat} {c : Cell} (h : BlackCell s f L c) (M : List Nat) : BlackCell s f (L ++ M) c := by
  cases c <;> first | exact Black.mono h M | trivial

/-- Copying more blocks later moves nothing that has been copied. -/
theorem forward_append {s : Spec} {f : Half} {to_ : Nat} {L : List Nat} {v : Value} (h : Black s f L v) (M : List Nat) :
    forward s f to_ (L ++ M) v = forward s f to_ L v := by
  cases v with
  | block b =>
    simp only [forward]; split
    · rename_i hb; rw [posn_append (h b rfl hb)]
    · rfl
  | _ => rfl
theorem forwardCell_append {s : Spec} {f : Half} {to_ : Nat} {L : List Nat} {c : Cell} (h : BlackCell s f L c) (M : List Nat) :
    forwardCell s f to_ (L ++ M) c = forwardCell s f to_ L c := by
  cases c <;> first | rfl | (simp only [forwardCell]; rw [forward_append h])

/-- A copied block's header, and an empty block's, as the collector leaves them. -/
def markedHeader (n t : Nat) : W := (BitVec.ofNat 16 n ++ 255#8 ++ BitVec.ofNat 8 t : BitVec 32).setWidth 36
def emptyMark (p : Nat) : W := (1#36 <<< 35) ||| Ptr_of_heap_index (A p)

/-- The heap words while `L` has been copied, and the words of the copy below address `S` have been forwarded. -/
structure Mem (s : Spec) (f : Half) (to_ : Nat) (B L : List Nat) (S : Nat) (m : BitVec 18 → W) : Prop where
  copy : ∀ a, a ∈ L → ∀ i, i ≤ bsize s a → m (A (to_ + posn (bsize s) L a + i)) =
    encCell (if i ≠ 0 ∧ scanned (btag s a) ∧ to_ + posn (bsize s) L a + i < S then forwardCell s f to_ L (s.heap (A (a + i))) else s.heap (A (a + i)))
  black : ∀ a, a ∈ L → scanned (btag s a) → ∀ i, 0 < i → i ≤ bsize s a → to_ + posn (bsize s) L a + i < S → BlackCell s f L (s.heap (A (a + i)))
  mark : ∀ a, a ∈ L → bsize s a ≠ 0 → m (A a) = markedHeader (bsize s a) (btag s a).toNat ∧ m (A (a + 1)) = enc (.block (A (to_ + posn (bsize s) L a)))
  empty : ∀ a, a ∈ L → bsize s a = 0 → m (A a) = emptyMark (to_ + posn (bsize s) L a)
  rest : ∀ a, a ∈ L → ∀ i, 2 ≤ i → i ≤ bsize s a → m (A (a + i)) = encCell (s.heap (A (a + i)))
  white : ∀ a, a ∈ B → a ∉ L → ∀ i, i ≤ bsize s a → m (A (a + i)) = encCell (s.heap (A (a + i)))
  other : ∀ n, n < 2 ^ 18 → ¬ (f.lo ≤ n ∧ n < f.lo + f.semi) → ¬ (to_ ≤ n ∧ n < to_ + f.semi) → m (A n) = encCell (s.heap (A n))
  nodup : L.Nodup
  sub : ∀ a, a ∈ L → a ∈ B

/-- The two halves. -/
structure Halves (f : Half) (to_ : Nat) : Prop where
  top : to_ + f.semi < 2 ^ 18
  apart : f.lo + f.semi ≤ to_ ∨ to_ + f.semi ≤ f.lo

theorem Mem.start (s : Spec) (f : Half) (to_ : Nat) (B : List Nat) (S : Nat) : Mem s f to_ B [] S (fun a => encCell (s.heap a)) :=
  { copy := fun _ h => (by cases h), black := fun _ h => (by cases h), mark := fun _ h => (by cases h), empty := fun _ h => (by cases h)
    rest := fun _ h => (by cases h), white := fun _ _ _ _ _ => rfl, other := fun _ _ _ _ => rfl, nodup := List.nodup_nil, sub := fun _ h => (by cases h) }

theorem Mem.fits {s : Spec} {f : Half} {to_ : Nat} {B L : List Nat} {S : Nat} {m : BitVec 18 → W} (h : Mem s f to_ B L S m) (so : Sound s f B) :
    tot (bsize s) L ≤ f.semi := by
  have h1 := tot_le (sz := bsize s) h.nodup h.sub
  have h2 := so.blocks.le; have h3 := so.room
  omega

theorem Mem.fits_new {s : Spec} {f : Half} {to_ : Nat} {B L : List Nat} {S : Nat} {m : BitVec 18 → W} (h : Mem s f to_ B L S m) (so : Sound s f B)
    {a : Nat} (ha : a ∈ B) (hn : a ∉ L) : tot (bsize s) L + bsize s a + 1 ≤ f.semi := by
  have hnd : (L ++ [a]).Nodup := by
    rw [List.nodup_append]; refine ⟨h.nodup, by simp, ?_⟩
    intro x hx y hy; simp at hy; subst hy; intro e; exact hn (e ▸ hx)
  have h1 := tot_le (sz := bsize s) (B := B) hnd (fun x hx => by
    rcases List.mem_append.1 hx with hx | hx
    · exact h.sub x hx
    · simp at hx; subst hx; exact ha)
  have h2 := so.blocks.le; have h3 := so.room
  rw [tot_append] at h1; simp only [tot] at h1; omega

/-- One more block copied: the invariant for the memory with its copy, its mark and its forward pointer. -/
theorem Mem.push {s : Spec} {f : Half} {to_ : Nat} {B L : List Nat} {S : Nat} {m m' : BitVec 18 → W} (h : Mem s f to_ B L S m) (so : Sound s f B)
    (ha2 : Halves f to_) (hS : S ≤ to_ + tot (bsize s) L) {a : Nat} (ha : a ∈ B) (hn : a ∉ L)
    (hc : ∀ i, i ≤ bsize s a → m' (A (to_ + tot (bsize s) L + i)) = encCell (s.heap (A (a + i))))
    (hm : bsize s a ≠ 0 → m' (A a) = markedHeader (bsize s a) (btag s a).toNat ∧ m' (A (a + 1)) = enc (.block (A (to_ + tot (bsize s) L))))
    (he : bsize s a = 0 → m' (A a) = emptyMark (to_ + tot (bsize s) L))
    (hr : ∀ n, n < 2 ^ 18 → n ≠ a → (bsize s a ≠ 0 → n ≠ a + 1) → ¬ (to_ + tot (bsize s) L ≤ n ∧ n ≤ to_ + tot (bsize s) L + bsize s a) → m' (A n) = m (A n)) :
    Mem s f to_ B (L ++ [a]) S m' := by
  have hfit := h.fits_new so ha hn
  have ht := ha2.top; have hap := ha2.apart; have htop := so.top; have hroom := so.room
  have hba := so.blocks.mem ha
  have pn : posn (bsize s) (L ++ [a]) a = tot (bsize s) L := posn_new hn []
  have po : ∀ b, b ∈ L → posn (bsize s) (L ++ [a]) b = posn (bsize s) L b := fun b hb => posn_append hb _
  have mem' : ∀ b, b ∈ L ++ [a] → b ∈ L ∨ b = a := fun b hb => by simpa using hb
  have old : ∀ b, b ∈ L → f.lo ≤ b ∧ b + 1 + bsize s b ≤ s.hp.toNat ∧ (a + bsize s a < b ∨ b + bsize s b < a) := fun b hb => by
    have h1 := so.blocks.mem (h.sub b hb)
    have h2 := so.blocks.apart ha (h.sub b hb) (fun e => hn (e ▸ hb))
    exact ⟨h1.1, h1.2.1, h2⟩
  refine { copy := ?_, black := ?_, mark := ?_, empty := ?_, rest := ?_, white := ?_, other := ?_, nodup := ?_, sub := ?_ }
  · intro b hb i hi
    rcases mem' b hb with hb | rfl
    · rw [po b hb]
      have hp := posn_le (sz := bsize s) hb
      rw [hr _ (by omega) (by omega) (fun _ => by omega) (by omega), h.copy b hb i hi]
      congr 1; split
      · rename_i hc'; rw [forwardCell_append (h.black b hb hc'.2.1 i (by omega) hi hc'.2.2)]
      · rfl
    · rw [pn, hc i hi, if_neg (by omega)]
  · intro b hb ht i h0 hi hlt
    rcases mem' b hb with hb | rfl
    · rw [po b hb] at hlt; exact (h.black b hb ht i h0 hi hlt).mono _
    · rw [pn] at hlt; omega
  · intro b hb h0
    rcases mem' b hb with hb | rfl
    · have h1 := old b hb
      rw [po b hb, hr b (by omega) (by omega) (fun _ => by omega) (by omega), hr (b + 1) (by omega) (by omega) (fun _ => by omega) (by omega)]
      exact h.mark b hb h0
    · rw [pn]; exact hm h0
  · intro b hb h0
    rcases mem' b hb with hb | rfl
    · have h1 := old b hb
      rw [po b hb, hr b (by omega) (by omega) (fun _ => by omega) (by omega)]; exact h.empty b hb h0
    · rw [pn]; exact he h0
  · intro b hb i h2 hi
    rcases mem' b hb with hb | rfl
    · have h1 := old b hb
      rw [hr _ (by omega) (by omega) (fun _ => by omega) (by omega)]; exact h.rest b hb i h2 hi
    · rw [hr _ (by omega) (by omega) (fun _ => by omega) (by omega)]; exact h.white _ ha hn i hi
  · intro b hb hnb i hi
    have hnl : b ∉ L := fun e => hnb (List.mem_append_left _ e)
    have hne : a ≠ b := fun e => hnb (by rw [e]; simp)
    have h1 := so.blocks.mem hb; have h2 := so.blocks.apart ha hb hne
    rw [hr _ (by omega) (by omega) (fun _ => by omega) (by omega)]; exact h.white b hb hnl i hi
  · intro n hn' h1 h2
    rw [hr n hn' (by omega) (fun _ => by omega) (by omega)]; exact h.other n hn' h1 h2
  · rw [List.nodup_append]; refine ⟨h.nodup, by simp, ?_⟩
    intro x hx y hy; simp at hy; subst hy; intro e; exact hn (e ▸ hx)
  · intro b hb
    rcases mem' b hb with hb | rfl
    · exact h.sub b hb
    · exact ha

/-- Field `i` of the block being scanned: forwarded, and written back. -/
theorem Mem.scan {s : Spec} {f : Half} {to_ : Nat} {B L : List Nat} {m m' : BitVec 18 → W} {a i : Nat} (ha : a ∈ L) (h0 : 0 < i) (hi : i ≤ bsize s a)
    (h : Mem s f to_ B L (to_ + posn (bsize s) L a + i) m) (so : Sound s f B) (ha2 : Halves f to_) (ht : scanned (btag s a))
    (hb : BlackCell s f L (s.heap (A (a + i))))
    (hw : m' (A (to_ + posn (bsize s) L a + i)) = encCell (forwardCell s f to_ L (s.heap (A (a + i)))))
    (hr : ∀ n, n < 2 ^ 18 → n ≠ to_ + posn (bsize s) L a + i → m' (A n) = m (A n)) :
    Mem s f to_ B L (to_ + posn (bsize s) L a + i + 1) m' := by
  have hfit := h.fits so
  have hp := posn_le (sz := bsize s) ha
  have htop := ha2.top; have hap := ha2.apart; have htop' := so.top; have hroom := so.room
  have old : ∀ b, b ∈ B → f.lo ≤ b ∧ b + 1 + bsize s b ≤ s.hp.toNat := fun b hb => ⟨(so.blocks.mem hb).1, (so.blocks.mem hb).2.1⟩
  refine { copy := ?_, black := ?_, mark := ?_, empty := ?_, rest := ?_, white := ?_, other := ?_, nodup := h.nodup, sub := h.sub }
  · intro b hb' k hk
    have hpb := posn_le (sz := bsize s) hb'
    by_cases e : to_ + posn (bsize s) L b + k = to_ + posn (bsize s) L a + i
    · have hab : b = a := Classical.byContradiction fun hne => by
        have := posn_apart (sz := bsize s) hb' ha hne; omega
      subst hab
      obtain rfl : k = i := by omega
      rw [hw, if_pos ⟨by omega, ht, by omega⟩]
    · rw [hr _ (by omega) e, h.copy b hb' k hk]
      have : to_ + posn (bsize s) L b + k < to_ + posn (bsize s) L a + i + 1 ↔ to_ + posn (bsize s) L b + k < to_ + posn (bsize s) L a + i := by omega
      simp only [this]
  · intro b hb' ht' k h0' hk hlt
    by_cases e : to_ + posn (bsize s) L b + k = to_ + posn (bsize s) L a + i
    · have hab : b = a := Classical.byContradiction fun hne => by
        have := posn_apart (sz := bsize s) hb' ha hne; omega
      subst hab
      obtain rfl : k = i := by omega
      exact hb
    · exact h.black b hb' ht' k h0' hk (by omega)
  · intro b hb' hz
    have := old b (h.sub b hb')
    rw [hr _ (by omega) (by omega), hr _ (by omega) (by omega)]; exact h.mark b hb' hz
  · intro b hb' hz
    have := old b (h.sub b hb')
    rw [hr _ (by omega) (by omega)]; exact h.empty b hb' hz
  · intro b hb' k h2 hk
    have := old b (h.sub b hb')
    rw [hr _ (by omega) (by omega)]; exact h.rest b hb' k h2 hk
  · intro b hb' hnb k hk
    have := old b hb'
    rw [hr _ (by omega) (by omega)]; exact h.white b hb' hnb k hk
  · intro n hn h1 h2
    rw [hr _ hn (by omega)]; exact h.other n hn h1 h2

/-- The frontier passes words that need no forwarding. -/
theorem Mem.skip {s : Spec} {f : Half} {to_ : Nat} {B L : List Nat} {S S' : Nat} {m : BitVec 18 → W} (h : Mem s f to_ B L S m) (hS : S ≤ S')
    (hf : ∀ a, a ∈ L → ∀ i, 0 < i → i ≤ bsize s a → scanned (btag s a) → S ≤ to_ + posn (bsize s) L a + i → to_ + posn (bsize s) L a + i < S' → False) :
    Mem s f to_ B L S' m := by
  refine { h with copy := ?_, black := ?_ }
  · intro a ha i hi
    rw [h.copy a ha i hi]
    have : (i ≠ 0 ∧ scanned (btag s a) ∧ to_ + posn (bsize s) L a + i < S) ↔ (i ≠ 0 ∧ scanned (btag s a) ∧ to_ + posn (bsize s) L a + i < S') := by
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, by omega⟩
      · rintro ⟨h1, h2, h3⟩
        refine ⟨h1, h2, Classical.byContradiction fun h4 => hf a ha i (by omega) hi h2 (by omega) h3⟩
    simp only [this]
  · intro a ha ht i h0 hi hlt
    exact h.black a ha ht i h0 hi (Classical.byContradiction fun h4 => hf a ha i h0 hi ht (by omega) hlt)

end Vm
