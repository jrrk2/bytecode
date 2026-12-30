import VmProof.Collection
/-
Running through collections: the heap is well formed again afterwards, and the interrupted instruction completes.
-/
namespace Vm
set_option linter.unusedSimpArgs false
variable {code : Code} {size : Nat} {s : Spec} {f : Half} {to_ : Nat} {B : List Nat}

/-! ### After a collection the heap can be collected again -/

theorem copy_header {s' : Spec} {L : List Nat} (so : Sound s f B) (h : Moved s s' f to_ L) (hB : ∀ a, a ∈ L → a ∈ B) {a : Nat} (ha : a ∈ L) :
    s'.heap (A (to_ + posn (bsize s) L a)) = .hdr (BitVec.ofNat 16 (bsize s a)) (btag s a) := by
  have := h.block a ha 0 (Nat.zero_le _)
  rw [Nat.add_zero] at this
  rw [this, copyOf, if_neg (by omega), Nat.add_zero]; exact (so.blocks.mem (hB a ha)).2.2.1

theorem live_in (so : Sound s f B) {a : Nat} (h : Live s f a) : a ∈ B := by
  induction h with
  | accu e hb => exact ((so.accu _ e).1 hb).1
  | env e hb => exact ((so.env _ e).1 hb).1
  | stack l1 l2 e hb => exact ((so.stack _ l1 l2 _ e).1 hb).1
  | globals l e hb => exact ((so.globals _ l _ e).1 hb).1
  | field _ ht hi e hb ih => have := so.fields _ ih ht _ hi; rw [e] at this; exact ((this _ rfl).1 hb).1

/-- The half in use afterwards. -/
def other (f : Half) (to_ : Nat) : Half := { low := f.low, lo := to_, semi := f.semi }

theorem base_plain {b : BitVec 18} {n : BitVec 16} {t : BitVec 8} (h : s.heap b = .hdr n t) (ht : t ≠ infixTag) : base s b = b.toNat ∧ inner s b = 0 := by
  constructor
  · unfold base; rw [h]; simp only [ht, if_false]
  · unfold inner; rw [h]; simp only [ht, if_false]
theorem base_infix {b : BitVec 18} {n : BitVec 16} (h : s.heap b = .hdr n infixTag) : base s b = b.toNat - n.toNat ∧ inner s b = n.toNat := by
  constructor
  · unfold base; rw [h]; simp only [if_true]
  · unfold inner; rw [h]; simp only [if_true]

theorem good_forward {s' : Spec} {L : List Nat} (so : Sound s f B) (h : Moved s s' f to_ L) (hv : Halves f to_) (hfit : tot (bsize s) L ≤ f.semi) (hlow : f.low ≤ to_)
    {v : Value} (hg : Good s f B v) (hb : Black s f L v) : Good s' (other f to_) (L.map fun a => to_ + posn (bsize s) L a) (forward s f to_ L v) := by
  have hB : ∀ a, a ∈ L → a ∈ B := fun a ha => live_in so ((h.live a).1 ha)
  have ht := hv.top
  intro b' e
  cases v with
  | int n => cases e
  | code p => cases e
  | block b =>
    simp only [forward] at e
    split at e
    · rename_i hin
      cases e
      have hbL := hb b rfl hin
      obtain ⟨g1, g2, g3, g4⟩ := (hg b rfl).1 hin
      have hp := posn_le (sz := bsize s) hbL
      have hhd := copy_header so h hB hbL
      have hbm := so.blocks.mem g1
      have hval : (A (to_ + posn (bsize s) L (base s b) + inner s b)).toNat = to_ + posn (bsize s) L (base s b) + inner s b := A_toNat (by omega)
      have key : base s' (A (to_ + posn (bsize s) L (base s b) + inner s b)) = to_ + posn (bsize s) L (base s b) ∧
          inner s' (A (to_ + posn (bsize s) L (base s b) + inner s b)) = inner s b := by
        by_cases hi : inner s b = 0
        · rw [hi, Nat.add_zero] at hval ⊢
          have := base_plain hhd hbm.2.2.2.1
          rw [hval] at this; exact this
        · obtain ⟨n, hn, hn'⟩ : ∃ n : BitVec 16, s.heap b = .hdr n infixTag ∧ inner s b = n.toNat := by
            unfold inner at hi ⊢
            split at hi
            · rename_i n t hh
              split at hi
              · rename_i ht; subst ht; exact ⟨n, hh, by simp⟩
              · exact absurd rfl hi
            · exact absurd rfl hi
          have hc := h.block _ hbL (inner s b) g3
          have eb : A (base s b + inner s b) = b := by rw [g2, A_of]
          have hc' : s'.heap (A (to_ + posn (bsize s) L (base s b) + inner s b)) = .hdr n infixTag := by
            rw [hc, copyOf, eb, hn]; split <;> rfl
          have := base_infix hc'
          rw [hval, ← hn'] at this; exact ⟨by omega, this.2⟩
      have hsz : bsize s' (to_ + posn (bsize s) L (base s b)) = bsize s (base s b) := by
        simp only [bsize, hhd]; rw [BitVec.toNat_ofNat]; have := hbm.2.2.2.2; simp only [bsize] at this ⊢; omega
      refine ⟨fun _ => ⟨?_, ?_, ?_, ?_⟩, fun hn => absurd ?_ hn⟩
      · rw [key.1]; exact List.mem_map.2 ⟨_, hbL, rfl⟩
      · rw [key.1, key.2, hval]
      · rw [key.1, key.2, hsz]; exact g3
      · rw [key.2]; exact g4
      · simp only [Half.has, other, hval]; omega
    · rename_i hout
      cases e
      have := (hg _ rfl).2 hout
      exact ⟨fun hin => by simp only [Half.has, other] at hin; omega, fun _ => this⟩

theorem moved_sound {s' : Spec} {L : List Nat} (so : Sound s f B) (h : Moved s s' f to_ L) (hv : Halves f to_) (hfit : tot (bsize s) L ≤ f.semi) (hlow : f.low ≤ to_) :
    Sound s' (other f to_) (L.map fun a => to_ + posn (bsize s) L a) := by
  have hB : ∀ a, a ∈ L → a ∈ B := fun a ha => live_in so ((h.live a).1 ha)
  have ht := hv.top
  have hd : ∀ a, a ∈ L → bsize s' (to_ + posn (bsize s) L a) = bsize s a ∧ btag s' (to_ + posn (bsize s) L a) = btag s a := by
    intro a ha
    have := (so.blocks.mem (hB a ha)).2.2.2.2
    have hh := copy_header so h hB ha
    refine ⟨?_, by simp only [btag, hh]⟩
    simp only [bsize, hh]; rw [BitVec.toNat_ofNat]; simp only [bsize] at this ⊢; omega
  refine { blocks := ?_, room := by rw [h.hp]; simp only [other]; omega, top := by simp only [other]; omega, low := hlow, fields := ?_
           accu := ?_, env := ?_, stack := ?_, globals := ?_ }
  · -- the copies one after another
    have go : ∀ R D : List Nat, D ++ R = L → Blocks s' (to_ + tot (bsize s) D) (to_ + tot (bsize s) L) (R.map fun a => to_ + posn (bsize s) L a) := by
      intro R
      induction R with
      | nil => intro D e; rw [List.append_nil] at e; subst e; exact .done _
      | cons a R ih =>
        intro D e
        have haL : a ∈ L := by rw [← e]; simp
        have hnd : a ∉ D := by
          have := h.nodup; rw [← e, List.nodup_append] at this
          exact fun e' => this.2.2 a e' a (List.mem_cons_self ..) rfl
        have pa : posn (bsize s) L a = tot (bsize s) D := by rw [← e]; exact posn_new hnd R
        have := ih (D ++ [a]) (by rw [← e]; simp)
        rw [tot_append] at this; simp only [tot] at this
        have hbm := so.blocks.mem (hB a haL)
        have hh := copy_header so h hB haL
        rw [List.map_cons, pa]; rw [pa] at hh
        refine .block hh hbm.2.2.2.1 ?_
        have e2 : (BitVec.ofNat 16 (bsize s a)).toNat = bsize s a := by rw [BitVec.toNat_ofNat]; have := hbm.2.2.2.2; omega
        rw [e2]
        rwa [show to_ + tot (bsize s) D + 1 + bsize s a = to_ + (tot (bsize s) D + (bsize s a + 1 + 0)) from by omega]
    have := go L [] rfl
    rw [show to_ + tot (bsize s) [] = to_ from rfl, ← h.hp] at this; exact this
  · intro a' ha' ht' i hi
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ha'
    rw [(hd a ha).2] at ht'; rw [(hd a ha).1] at hi
    have hc := h.block a ha (i + 1) (by omega)
    rw [show to_ + posn (bsize s) L a + 1 + i = to_ + posn (bsize s) L a + (i + 1) from by omega, hc, copyOf, if_pos ⟨by omega, ht'⟩]
    have hf := so.fields a (hB a ha) ht' i hi
    have hbl : BlackCell s f L (s.heap (A (a + 1 + i))) := by
      generalize hcc : s.heap (A (a + 1 + i)) = c
      cases c with
      | val v => intro b e hb; subst e; exact (h.live _).2 (.field ((h.live a).1 ha) ht' hi hcc hb)
      | _ => trivial
    rw [show a + 1 + i = a + (i + 1) from by omega] at hf hbl
    generalize s.heap (A (a + (i + 1))) = c at hf hbl
    cases c with
    | val v => exact good_forward so h hv hfit hlow hf hbl
    | hdr n t => exact hf
    | raw w => exact absurd hf id
    | junk w => exact absurd hf id
  · rw [h.accu]; exact good_forward so h hv hfit hlow so.accu fun b e hb => (h.live _).2 (.accu e hb)
  · rw [h.env]; exact good_forward so h hv hfit hlow so.env fun b e hb => (h.live _).2 (.env e hb)
  · intro i h1 h2
    rw [h.sp] at h1
    rw [h.stack i h1 h2]; exact good_forward so h hv hfit hlow (so.stack i h1 h2) fun b e hb => (h.live _).2 (.stack h1 h2 e hb)
  · intro i hi
    rw [h.globals i hi]; exact good_forward so h hv hfit hlow (so.globals i hi) fun b e hb => (h.live _).2 (.globals hi e hb)

/-! ### When the specification says that the heap is full -/

theorem enter_full (t : Spec) : t.enter ≠ .heapFull := by unfold Spec.enter; split <;> intro h <;> cases h
theorem ret_full (t : Spec) : t.ret ≠ .heapFull := by
  unfold Spec.ret; split
  · split <;> intro h <;> cases h
  · intro h; cases h
theorem tail_full (t : Spec) (n m : BitVec 32) : t.tailcall n m ≠ .heapFull := by
  unfold Spec.tailcall; split
  · exact enter_full _
  · intro h; cases h
theorem call_full (t : Spec) (p : BitVec 24) (n : Nat) : t.call p n ≠ .heapFull := enter_full _

theorem alloc_full {t : Spec} {n : Nat} {tag : BitVec 8} {g : Nat → Cell} {k : Spec → Outcome} (hk : ∀ u, k u ≠ .heapFull) (h : t.alloc n tag g k = .heapFull) :
    n < 65536 ∧ t.limit.toNat < t.hp.toNat + (n + 1) := by
  unfold Spec.alloc at h
  split at h
  · cases h
  · split at h
    · exact ⟨by omega, by omega⟩
    · exact absurd h (hk _)

/-- C_CALL2 allocates only for caml_make_vect. -/
theorem vect_full {s : Spec} (h : exec code s .ccall2 = .heapFull) : ∃ n, s.accu = .int n ∧ code (s.pc + 1) = 241 ∧ n.toNat < 65536 ∧ s.limit.toNat < s.hp.toNat + (n.toNat + 1) := by
  have rs : ∀ t : Spec, Spec.raise t ≠ .heapFull := fun t h => by unfold Spec.raise at h; repeat' (first | cases h; done | split at h)
  simp only [exec] at h
  split at h
  · repeat' (first | (cases h; done) | exact absurd h (rs _) | split at h)
  · split at h
    · rename_i hp
      split at h
      · rename_i n ha
        split at h
        · rename_i hn
          exact ⟨n, ha, hp, hn, (alloc_full (fun u => by intro h; cases h) h).2⟩
        · exact absurd h (rs _)
      · cases h
    · repeat' (first | (cases h; done) | exact absurd h (rs _) | split at h)

/-- C_CALL1 allocates only for caml_create_bytes. -/
theorem bytes_full {s : Spec} (h : exec code s .ccall1 = .heapFull) : ∃ n, s.accu = .int n ∧ code (s.pc + 1) = 82 ∧ n.toNat < 262140 ∧ s.limit.toNat < s.hp.toNat + (n.toNat / 4 + 2) := by
  have rs : ∀ t : Spec, Spec.raise t ≠ .heapFull := fun t h => by unfold Spec.raise at h; repeat' (first | cases h; done | split at h)
  simp only [exec] at h
  split at h
  · repeat' (first | (cases h; done) | split at h)
  · split at h
    · rename_i hp
      split at h
      · rename_i n ha
        split at h
        · rename_i hn
          exact ⟨n, ha, hp, hn, (alloc_full (fun u => by intro h; cases h) h).2⟩
        · exact absurd h (rs _)
      · cases h
    · split at h <;> cases h

/-- Then the hardware's `alloc_need` is more than there is room for. -/
theorem full_need (s : Spec) (op : Op) (j : Rtl) (h : exec code s op = .heapFull) :
    (alloc_need (atExec code s op j)).toNat ≠ 0 ∧ (alloc_need (atExec code s op j)).toNat < 2 ^ 31 ∧
      s.limit.toNat < s.hp.toNat + (alloc_need (atExec code s op j)).toNat := by
  have mk : ∀ (t : Spec) (n : Nat) (tag : BitVec 32), t.makeblock n tag = .heapFull → n < 65536 ∧ t.limit.toNat < t.hp.toNat + (n + 1) := by
    intro t n tag h
    unfold Spec.makeblock at h; split at h
    · cases h
    · exact alloc_full (fun u => by intro h; cases h) h
  have at' : ∀ (t : Spec) (tag : BitVec 32), t.atom tag = .heapFull → t.limit.toNat < t.hp.toNat + 1 := by
    intro t tag h
    unfold Spec.atom at h; split at h
    · cases h
    · exact (alloc_full (fun u => by intro h; cases h) h).2
  have rs : ∀ t : Spec, Spec.raise t ≠ .heapFull := fun t h => by unfold Spec.raise at h; repeat' (first | cases h; done | split at h)
  cases op
  case raise => exact absurd h (rs _)
  case bin b =>
    simp only [exec] at h
    split at h
    · split at h
      · exact absurd h (rs _)
      · split at h <;> cases h
    · cases h
  case makeblock1 => have := mk _ _ _ h; exact ⟨(by decide : (2#32).toNat ≠ 0), (by decide : (2#32).toNat < 2 ^ 31), this.2⟩
  case makeblock2 => have := mk _ _ _ h; exact ⟨(by decide : (3#32).toNat ≠ 0), (by decide : (3#32).toNat < 2 ^ 31), this.2⟩
  case makeblock3 => have := mk _ _ _ h; exact ⟨(by decide : (4#32).toNat ≠ 0), (by decide : (4#32).toNat < 2 ^ 31), this.2⟩
  case makeblock =>
    have := mk _ _ _ h
    have e : (alloc_need (atExec code s .makeblock j)).toNat = (code (s.pc + 1)).toNat + 1 := by
      show (code (s.pc + 1) + 1#32).toNat = _
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [e]; exact ⟨by omega, by omega, this.2⟩
  case atom0 => exact ⟨(by decide : (1#32).toNat ≠ 0), (by decide : (1#32).toNat < 2 ^ 31), at' { s with pc := s.pc + 1 } 0 h⟩
  case atom => exact ⟨(by decide : (1#32).toNat ≠ 0), (by decide : (1#32).toNat < 2 ^ 31), at' { s with pc := s.pc + 2 } (code (s.pc + 1)) h⟩
  case pushatom0 => exact ⟨(by decide : (1#32).toNat ≠ 0), (by decide : (1#32).toNat < 2 ^ 31), at' { s.push with pc := s.pc + 1 } 0 h⟩
  case pushatom => exact ⟨(by decide : (1#32).toNat ≠ 0), (by decide : (1#32).toNat < 2 ^ 31), at' { s.push with pc := s.pc + 2 } (code (s.pc + 1)) h⟩
  case closure =>
    simp only [exec] at h
    have := alloc_full (fun u => by intro h; cases h) h
    have e : (alloc_need (atExec code s .closure j)).toNat = (code (s.pc + 1)).toNat + 3 := by
      show (3#32 + code (s.pc + 1)).toNat = _
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [e]; exact ⟨by omega, by omega, by omega⟩
  case closurerec =>
    simp only [exec] at h
    split at h
    · rename_i hf
      have := alloc_full (fun u => by intro h; cases h) h
      have e : (alloc_need (atExec code s .closurerec j)).toNat = 3 * (code (s.pc + 1)).toNat + (code (s.pc + 2)).toNat := by
        show (3#32 * code (s.pc + 1) + code (s.pc + 2)).toNat = _
        rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
      rw [e]; exact ⟨by omega, by omega, by omega⟩
    · cases h
  case grab =>
    simp only [exec] at h
    split at h
    · cases h
    · rename_i hn
      have := alloc_full (fun u => ret_full _) h
      have hx := s.extra.isLt
      have e : (alloc_need (atExec code s .grab j)).toNat = s.extra.toNat + 5 := by
        show (if s.extra.setWidth 32 < code (s.pc + 1) then 5#32 + s.extra.setWidth 32 else 0#32).toNat = _
        rw [if_pos (by rw [BitVec.lt_def, BitVec.toNat_setWidth]; omega), BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
      rw [e]; exact ⟨by omega, by omega, by omega⟩
  case apply1 => exact absurd h (call_full _ _ _)
  case apply2 => exact absurd h (call_full _ _ _)
  case apply3 => exact absurd h (call_full _ _ _)
  case appterm => exact absurd h (tail_full _ _ _)
  case appterm1 => exact absurd h (tail_full _ _ _)
  case appterm2 => exact absurd h (tail_full _ _ _)
  case appterm3 => exact absurd h (tail_full _ _ _)
  case apply =>
    simp only [exec] at h; split at h
    · exact absurd h (enter_full _)
    · cases h
  case «return» =>
    simp only [exec] at h; split at h
    · exact absurd h (ret_full _)
    · exact absurd h (enter_full _)
  case ccall2 =>
    obtain ⟨n, ha, hp, hn, hr⟩ := vect_full h
    have hv : (n.signExtend 32).toNat = n.toNat := by
      rw [BitVec.toNat_signExtend, if_neg (by rw [BitVec.msb_eq_decide]; simp; omega)]; simp only [BitVec.toNat_setWidth]; omega
    have e : (alloc_need (atExec code s .ccall2 j)).toNat = n.toNat + 1 := by
      show (if code (s.pc + 1) = 241 then if 65535#32 < Int_val (enc s.accu) then (0 : BitVec 32) else Int_val (enc s.accu) + 1 else 0).toNat = _
      rw [if_pos hp, ha, Int_val_enc, if_neg (by rw [BitVec.lt_def, hv]; simp; omega), BitVec.toNat_add, hv]; show (n.toNat + 1) % 2 ^ 32 = _; omega
    rw [e]; exact ⟨by omega, by omega, hr⟩
  case ccall1 =>
    obtain ⟨n, ha, hp, hn, hr⟩ := bytes_full h
    rw [create_need hp ha hn]; exact ⟨by omega, by omega, hr⟩
  all_goals
    exfalso
    simp only [exec] at h
    repeat' (first | (cases h; done) | exact absurd h (rs _) | split at h)

/-! ### Instructions do not resize the heap -/

def Keeps (l : BitVec 19) (o : Outcome) : Prop := ∀ s', o = .next s' → s'.limit = l

theorem enter_keeps (t : Spec) : Keeps t.limit t.enter := by
  unfold Spec.enter; intro s' h; split at h <;> cases h; rfl
theorem ret_keeps (t : Spec) : Keeps t.limit t.ret := by
  unfold Spec.ret; intro s' h; split at h
  · split at h <;> cases h; rfl
  · cases h
theorem tail_keeps (t : Spec) (n m : BitVec 32) : Keeps t.limit (t.tailcall n m) := by
  unfold Spec.tailcall; split
  · exact enter_keeps _
  · intro s' h; cases h
theorem alloc_keeps {t : Spec} {n : Nat} {tag : BitVec 8} {g : Nat → Cell} {k : Spec → Outcome} (hk : ∀ u : Spec, Keeps u.limit (k u)) :
    Keeps t.limit (t.alloc n tag g k) := by
  unfold Spec.alloc; split
  · intro s' h; cases h
  · split
    · intro s' h; cases h
    · exact hk _
theorem block_keeps (t : Spec) (n : Nat) (tag : BitVec 32) : Keeps t.limit (t.makeblock n tag) := by
  unfold Spec.makeblock; split
  · intro s' h; cases h
  · exact alloc_keeps fun u s' h => by cases h; rfl
theorem atom_keeps (t : Spec) (tag : BitVec 32) : Keeps t.limit (t.atom tag) := by
  unfold Spec.atom; split
  · intro s' h; cases h
  · exact alloc_keeps fun u s' h => by cases h; rfl

theorem raise_keeps (t : Spec) : Keeps t.limit (Spec.raise t) := by
  unfold Spec.raise; intro s' h; repeat' (first | (cases h; first | rfl | done) | split at h)
theorem exec_limit (s : Spec) (op : Op) : Keeps s.limit (exec code s op) := by
  cases op
  case raise => exact raise_keeps _
  case bin b =>
    simp only [exec]
    split
    · split
      · exact raise_keeps _
      · split <;> (intro s' h; cases h) <;> rfl
    · intro s' h; cases h
  case makeblock1 => exact block_keeps _ _ _
  case makeblock2 => exact block_keeps _ _ _
  case makeblock3 => exact block_keeps _ _ _
  case makeblock => exact block_keeps _ _ _
  case atom0 => exact atom_keeps _ _
  case atom => exact atom_keeps _ _
  case pushatom0 => exact atom_keeps _ _
  case pushatom => exact atom_keeps _ _
  case closure => simp only [exec]; exact alloc_keeps fun u s' h => by cases h; rfl
  case closurerec =>
    simp only [exec]; split
    · exact alloc_keeps fun u s' h => by cases h; rfl
    · intro s' h; cases h
  case grab =>
    simp only [exec]; split
    · intro s' h; cases h; rfl
    · exact alloc_keeps fun u => ret_keeps _
  case apply1 => exact enter_keeps _
  case apply2 => exact enter_keeps _
  case apply3 => exact enter_keeps _
  case appterm => exact tail_keeps _ _ _
  case appterm1 => exact tail_keeps _ _ _
  case appterm2 => exact tail_keeps _ _ _
  case appterm3 => exact tail_keeps _ _ _
  case apply =>
    simp only [exec]; split
    · exact enter_keeps _
    · intro s' h; cases h
  case «return» =>
    simp only [exec]; split
    · exact ret_keeps _
    · exact enter_keeps _
  all_goals
    intro s' h
    simp only [exec] at h
    repeat' (first | (cases h; first | done | rfl) | (have := raise_keeps _ s' h; exact this) | (have := alloc_keeps (fun u s' h => by cases h; rfl) s' h; exact this) | split at h)

/-! ### One instruction, with a collection if it needs one -/

theorem sound_pc (so : Sound s f B) (p : BitVec 24) : Sound { s with pc := p } f B := by
  have hb : ∀ {lo hi : Nat} {B : List Nat}, Blocks s lo hi B → Blocks { s with pc := p } lo hi B := by
    intro lo hi B h
    induction h with
    | done a => exact .done a
    | block h1 h2 _ ih => exact .block h1 h2 ih
  exact { blocks := hb so.blocks, room := so.room, top := so.top, low := so.low, fields := so.fields, accu := so.accu, env := so.env
          stack := so.stack, globals := so.globals }

theorem live_pc {p : BitVec 24} {a : Nat} : Live { s with pc := p } f a ↔ Live s f a := by
  constructor <;> intro h
  · induction h with
    | accu e hb => exact .accu e hb
    | env e hb => exact .env e hb
    | stack l1 l2 e hb => exact .stack l1 l2 e hb
    | globals l e hb => exact .globals l e hb
    | field _ ht hi e hb ih => exact .field ih ht hi e hb
  · induction h with
    | accu e hb => exact .accu (s := { s with pc := p }) e hb
    | env e hb => exact .env (s := { s with pc := p }) e hb
    | stack l1 l2 e hb => exact .stack (s := { s with pc := p }) l1 l2 e hb
    | globals l e hb => exact .globals (s := { s with pc := p }) l e hb
    | field _ ht hi e hb ih => exact .field (s := { s with pc := p }) ih ht hi e hb

/-- The operands of the instruction at pc, wherever pc has moved on to. -/
theorem moved_pc {s' : Spec} {L : List Nat} {p : BitVec 24} (h : Moved { s with pc := p } s' f to_ L) : Moved s { s' with pc := s.pc } f to_ L :=
  { pc := rfl, sp := h.sp, extra := h.extra, trap := h.trap, accu := h.accu, env := h.env, stack := h.stack, globals := h.globals, block := h.block
    const := h.const, live := fun a => (h.live a).trans live_pc, nodup := h.nodup, hp := h.hp, limit := h.limit }

/-- What a collection leaves is the interrupted instruction at S_EXEC, in the new state. -/
theorem atExec_opcode (s : Spec) (op : Op) (j : Rtl) : (atExec code s op j).opcode = op := by
  cases op <;> first | rfl | (rename_i k; cases k <;> rfl)

/-- Only C_CALL1 and C_CALL2 look at the accumulator to see how much it needs. -/
theorem need_same {r r' : Rtl} (h1 : r.opcode = r'.opcode) (h2 : r.imm = r'.imm) (h3 : r.nvars = r'.nvars) (h4 : r.alloc_wosize = r'.alloc_wosize)
    (h5 : r.extra_args = r'.extra_args) (hc : r'.opcode ≠ .ccall2) (hc1 : r'.opcode ≠ .ccall1) : alloc_need r = alloc_need r' := by
  simp only [alloc_need, h1, h2, h3, h4, h5]
  split <;> first | rfl | exact absurd (by assumption) hc | exact absurd (by assumption) hc1

theorem exec_again {s s' : Spec} {op : Op} {j r : Rtl} (h : At .EXEC s' r) (hp : s'.pc = (atExec code s op j).pc)
    (ho : (r.opcode, r.imm, r.imm2, r.nvars, r.offset, r.alloc_wosize, r.alloc_tag) =
      ((atExec code s op j).opcode, (atExec code s op j).imm, (atExec code s op j).imm2, (atExec code s op j).nvars, (atExec code s op j).offset,
        (atExec code s op j).alloc_wosize, (atExec code s op j).alloc_tag)) :
    r = atExec code { s' with pc := s.pc } op r := by
  obtain ⟨j', hj⟩ := h
  have e : r = { rep s' r with
      state := .EXEC, rd_phase := false, pc := (atExec code s op j).pc, opcode := (atExec code s op j).opcode, imm := (atExec code s op j).imm
      imm2 := (atExec code s op j).imm2, nvars := (atExec code s op j).nvars, offset := (atExec code s op j).offset
      alloc_wosize := (atExec code s op j).alloc_wosize, alloc_tag := (atExec code s op j).alloc_tag } := by
    simp only [Prod.mk.injEq] at ho
    obtain ⟨o1, o2, o3, o4, o5, o6, o7⟩ := ho
    rw [← o1, ← o2, ← o3, ← o4, ← o5, ← o6, ← o7, ← hp]
    rw [hj]; rfl
  have hi2 : (atExec code { s' with pc := s.pc } op r).imm2 = r.imm2 ∨ (atExec code { s' with pc := s.pc } op r).imm2 = (atExec code s op j).imm2 := by
    cases op <;> first | exact .inl rfl | exact .inr rfl | (rename_i k; cases k <;> exact .inl rfl)
  have hr2 : r.imm2 = (atExec code s op j).imm2 := by simp only [Prod.mk.injEq] at ho; exact ho.2.2.1
  have hi3 : (atExec code { s' with pc := s.pc } op r).imm2 = (atExec code s op j).imm2 := by rcases hi2 with h | h; exact h.trans hr2; exact h
  refine e.trans ?_
  rw [← hi3]
  clear hi3 hi2 hr2 e ho hp hj
  cases op <;> first | rfl | (rename_i k; cases k <;> rfl)

/-- An instruction that finds the heap full.  The hardware collects; the state is then as `Moved` says, and sound; and either
what is live leaves no room (S_OUT_OF_MEMORY), or the instruction is carried out from the new state. -/
theorem instruction_after_collection {y : Sys} (h : Ref code s y) (sp : Space s f to_ y.vm.gc) (so : Sound s f B)
    (hpc : s.pc.toNat < size) (hsp : 256 ≤ s.sp.toNat) (hs : Spec.step code s = .heapFull) :
    ∃ s' L need, Moved s s' f to_ L ∧ Sound s' (other f to_) (L.map fun a => to_ + posn (bsize s) L a) ∧ need < 2 ^ 31 ∧
      ((f.semi < tot (bsize s) L + need ∧ ∃ n, (cycles code size n y).vm.state = .OUT_OF_MEMORY) ∨
       (tot (bsize s) L + need ≤ f.semi ∧ Spec.step code s' ≠ .heapFull ∧ ∀ s'', Spec.step code s' = .next s'' →
          ∃ n, 0 < n ∧ Ref code s'' (cycles code size n y) ∧ Space s'' (other f to_) f.lo (cycles code size n y).vm.gc)) := by
  have hs0 := hs
  simp only [Spec.step] at hs
  split at hs
  · rename_i op hop
    obtain ⟨n1, p1, j, l0, _, e1, k1⟩ := fetch_ok h hpc hsp hop
    obtain ⟨need1, need2, need3⟩ := full_need s op j hs
    have hj : ∃ j', atExec code s op j = { rep { s with pc := (atExec code s op j).pc } j' with state := .EXEC, rd_phase := false } :=
      ⟨atExec code s op j, by cases op <;> first | rfl | (rename_i k; cases k <;> rfl)⟩
    have hst : (atExec code s op j).state = .EXEC := by obtain ⟨j', e⟩ := hj; rw [e]
    have hrd : (atExec code s op j).rd_phase = false := by obtain ⟨j', e⟩ := hj; rw [e]
    have hhp : (atExec code s op j).hp = s.hp := by obtain ⟨j', e⟩ := hj; rw [e]; rfl
    have hli : (atExec code s op j).hp_limit = s.limit := by obtain ⟨j', e⟩ := hj; rw [e]; rfl
    generalize hE : atExec code s op j = E at *
    let r1 : Rtl := { E with gc := { E.gc with need := alloc_need E }, state := .GC_START }
    have hstep : step E = r1 := by
      simp only [step, vm_edge, hst]
      exact need_true hrd need1 (by rw [hli, hhp]; exact need3) need2
    have hat : At .GC_START { s with pc := E.pc } r1 := by
      obtain ⟨j', e⟩ := hj
      exact .intro rfl (by show E.rd_phase = _; rw [e]) rfl (by show E.accu = _; rw [e]; rfl) (by show E.env = _; rw [e]; rfl)
        (by show E.extra_args = _; rw [e]; rfl) (by show E.sp = _; rw [e]; rfl) (by show E.hp = _; rw [e]; rfl) (by show E.hp_limit = _; rw [e]; rfl)
        (by show E.stack_mem = _; rw [e]; rfl) (by show E.globals_mem = _; rw [e]; rfl) (by show E.heap_mem = _; rw [e]; rfl) (by show E.trapsp = _; rw [e]; rfl)
    have sp1 : Space { s with pc := E.pc } f to_ r1.gc := by
      simp only [half, Prod.mk.injEq] at k1
      exact { heap_lo := k1.1.trans sp.heap_lo, semi := k1.2.1.trans sp.semi, from_lo := k1.2.2.trans sp.from_lo, order := sp.order, fits := sp.fits, limit := sp.limit }
    obtain ⟨n2, r2, p2, e2, s', L, mv, at2, op2, g1, g2, g3⟩ :=
      (Ev.step (code := code) (size := size) (by simp only [quiet, hst]) hstep (collection_ok (sound_pc so E.pc) hat sp1 need2)) p1
    have mv' := moved_pc mv
    have hv := sp.halves
    have hord := sp.order
    have hfit : tot (bsize s) L ≤ f.semi := by
      have := tot_le (sz := bsize s) (B := B) mv'.nodup (fun a ha => live_in so ((mv'.live a).1 ha))
      have h1 := so.blocks.le; have h2 := so.room; omega
    have so' := moved_sound so mv' hv hfit (by have := so.low; omega)
    have hneed : r1.gc.need.toNat = (alloc_need E).toNat := rfl
    have hbs : bsize { s with pc := E.pc } = bsize s := rfl
    rw [hneed, hbs] at at2
    refine ⟨{ s' with pc := s.pc }, L, (alloc_need E).toNat, mv', so', need2, ?_⟩
    by_cases hoom : f.semi < tot (bsize s) L + (alloc_need E).toNat
    · refine .inl ⟨hoom, n1 + n2, ?_⟩
      rw [cycles_add, e1, e2]
      rw [if_pos hoom] at at2; obtain ⟨j', e⟩ := at2; rw [e]
    · refine .inr ⟨by omega, ?_, ?_⟩
      all_goals
        rw [if_neg hoom] at at2
        have hr2 : r2 = atExec code { s' with pc := s.pc } op r2 := by
          subst hE; exact exec_again at2 mv.pc op2
        have hstep' : Spec.step code { s' with pc := s.pc } = exec code { s' with pc := s.pc } op := by
          simp only [Spec.step, hop]
      · -- there is room now
        rw [hstep']; intro hf
        obtain ⟨_, _, q3⟩ := full_need { s' with pc := s.pc } op r2 hf
        have : alloc_need (atExec code { s' with pc := s.pc } op r2) = alloc_need E := by
          rw [← hr2]
          simp only [Prod.mk.injEq] at op2
          have hx : r2.extra_args = E.extra_args := by
            obtain ⟨j', e⟩ := at2; obtain ⟨j'', e'⟩ := hj
            rw [e, e']; exact mv.extra
          have hE' : E.opcode = op := by rw [← hE]; exact atExec_opcode ..
          by_cases hc : op = .ccall2 ∨ op = .ccall1
          · -- the length asked for is an integer, which the collector leaves alone
            obtain ⟨n, hn⟩ : ∃ n, s.accu = .int n := by
              rcases hc with rfl | rfl
              · obtain ⟨n, hn, _⟩ := vect_full hs; exact ⟨n, hn⟩
              · obtain ⟨n, hn, _⟩ := bytes_full hs; exact ⟨n, hn⟩
            have ha : r2.accu = E.accu := by
              obtain ⟨j', e⟩ := at2; obtain ⟨j'', e'⟩ := hj
              have h1 : r2.accu = enc s'.accu := by rw [e]; rfl
              have h2 : E.accu = enc s.accu := by rw [e']; rfl
              have h3 : s'.accu = s.accu := by rw [mv.accu]; show forward _ _ _ _ s.accu = s.accu; rw [hn]; rfl
              rw [h1, h2, h3]
            simp only [alloc_need, op2.1, op2.2.1, op2.2.2.2.1, op2.2.2.2.2.2.1, hx, r1, ha]
          · exact need_same op2.1 op2.2.1 op2.2.2.2.1 op2.2.2.2.2.2.1 hx (by rw [hE']; exact fun h => hc (.inl h)) (by rw [hE']; exact fun h => hc (.inr h))
        rw [this] at q3
        have h1 := mv'.hp; have h2 := mv'.limit
        simp only at h1 h2 q3; omega
      · intro s'' hn
        rw [hstep'] at hn
        have h2 := exec_ok (code := code) (size := size) { s' with pc := s.pc } op r2
        rw [hn, ← hr2] at h2
        obtain ⟨b, _, h2⟩ := h2
        obtain ⟨n3, r3, p3, _, e3, h3, k3⟩ := h2 p2
        refine ⟨n1 + n2 + n3 + 1, by omega, ?_, ?_⟩
        · rw [cycles_add, cycles_add, cycles_add, e1, e2, e3]; exact done_ok h3
        · rw [cycles_add, cycles_add, cycles_add, e1, e2, e3]
          have k4 : half (cycles code size 1 ⟨r3, code p3, p3⟩).vm = half r3 := by obtain ⟨j', rfl⟩ := h3; rfl
          have k := k4.trans k3
          simp only [half, Prod.mk.injEq] at k k1
          have hl := exec_limit (code := code) { s' with pc := s.pc } op s'' hn
          refine { heap_lo := ?_, semi := ?_, from_lo := ?_, order := ?_, fits := sp.fits, limit := ?_ }
          · exact (k.1.trans g1).trans (k1.1.trans sp.heap_lo)
          · exact (k.2.1.trans g2).trans (k1.2.1.trans sp.semi)
          · exact k.2.2.trans g3
          · simp only [other]; omega
          · rw [hl]; exact mv'.limit
  · cases hs

/-! ### Whole programs -/

/-- `k` instructions, with a collection before any that found the heap full.  `f` is the half in use, `to_` where the other is. -/
inductive RunsGc (code : Code) : Nat → Spec → Half → Nat → Spec → Half → Nat → Prop
  | refl (s : Spec) (f : Half) (to_ : Nat) : RunsGc code 0 s f to_ s f to_
  | step {k s f to_ s' t g u} : Spec.step code s = .next s' → RunsGc code k s' f to_ t g u → RunsGc code (k + 1) s f to_ t g u
  | collect {k s f to_ s' L s'' t g u} : Spec.step code s = .heapFull → Moved s s' f to_ L → Spec.step code s' = .next s'' →
      RunsGc code k s'' (other f to_) f.lo t g u → RunsGc code (k + 1) s f to_ t g u

/-- For `k` instructions the program does nothing the specification leaves out, and its heap is sound when it is full. -/
def Fine (code : Code) (size : Nat) : Nat → Spec → Half → Nat → Prop
  | 0, _, _, _ => True
  | k + 1, s, f, to_ => s.pc.toNat < size ∧ 256 ≤ s.sp.toNat ∧
      ((∃ s', Spec.step code s = .next s' ∧ Fine code size k s' f to_) ∨
       (Spec.step code s = .heapFull ∧ (∃ B, Sound s f B) ∧ ∀ s' L, Moved s s' f to_ L → Spec.step code s' ≠ .heapFull →
          ∃ s'', Spec.step code s' = .next s'' ∧ Fine code size k s'' (other f to_) f.lo))

/-- Any number of instructions and of collections: the hardware does what the specification says, unless it runs out of memory. -/
theorem program_with_collections (k : Nat) : ∀ {s : Spec} {f : Half} {to_ : Nat} {y : Sys}, Fine code size k s f to_ → Ref code s y →
    Space s f to_ y.vm.gc → (∃ n, (cycles code size n y).vm.state = .OUT_OF_MEMORY) ∨
      ∃ n t g u, k ≤ n ∧ RunsGc code k s f to_ t g u ∧ Ref code t (cycles code size n y) ∧ Space t g u (cycles code size n y).vm.gc := by
  induction k with
  | zero => intro s f to_ y _ h1 h2; exact .inr ⟨0, s, f, to_, Nat.le_refl _, .refl .., h1, h2⟩
  | succ k ih =>
    intro s f to_ y hf h1 h2
    obtain ⟨hpc, hsp, hf⟩ := hf
    have more : ∀ {s' : Spec} {f' : Half} {to' n : Nat}, 0 < n → Fine code size k s' f' to' → Ref code s' (cycles code size n y) → Space s' f' to' (cycles code size n y).vm.gc →
        (∀ {t g u}, RunsGc code k s' f' to' t g u → RunsGc code (k + 1) s f to_ t g u) →
        (∃ n, (cycles code size n y).vm.state = .OUT_OF_MEMORY) ∨
          ∃ n t g u, k + 1 ≤ n ∧ RunsGc code (k + 1) s f to_ t g u ∧ Ref code t (cycles code size n y) ∧ Space t g u (cycles code size n y).vm.gc := by
      intro s' f' to' n h0 a1 a2 a3 a4
      rcases ih a1 a2 a3 with ⟨m, h⟩ | ⟨m, t, g, u, l, h, h', h''⟩
      · exact .inl ⟨n + m, by rw [cycles_add]; exact h⟩
      · exact .inr ⟨n + m, t, g, u, by omega, a4 h, by rw [cycles_add]; exact h', by rw [cycles_add]; exact h''⟩
    rcases hf with ⟨s', hn, hf⟩ | ⟨hh, ⟨B, so⟩, hf⟩
    · obtain ⟨n, h0, _, h3, h4⟩ := instruction_correct h1 hpc hsp hn
      simp only [half, Prod.mk.injEq] at h4
      have hl : s'.limit = s.limit := by
        simp only [Spec.step] at hn; split at hn
        · exact exec_limit _ _ _ hn
        · cases hn
      exact more h0 hf h3 { heap_lo := h4.1.trans h2.heap_lo, semi := h4.2.1.trans h2.semi, from_lo := h4.2.2.trans h2.from_lo
                            order := h2.order, fits := h2.fits, limit := by rw [hl]; exact h2.limit } (fun h => .step hn h)
    · obtain ⟨s', L, need, mv, _, _, h | ⟨_, h3, h4⟩⟩ := instruction_after_collection h1 h2 so hpc hsp hh
      · obtain ⟨n, h⟩ := h.2; exact .inl ⟨n, h⟩
      · obtain ⟨s'', hn, hf'⟩ := hf s' L mv h3
        obtain ⟨n, h0, h5, h6⟩ := h4 s'' hn
        exact more h0 hf' h5 h6 (fun h => .collect hh mv hn h)

end Vm
