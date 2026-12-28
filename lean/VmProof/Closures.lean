import VmProof.Alloc
/-
ATOM, CLOSURE, GRAB and CLOSUREREC.
-/
namespace Vm
set_option linter.unusedSimpArgs false
variable {code : Code} {size : Nat}

/-- The state S_ALLOC_DONE leaves. -/
def built (t : Spec) (p : Plan) (f : Nat → Cell) (sp : BitVec 15) : Spec :=
  { t with
    accu := .block t.hp
    hp := t.hp + BitVec.ofNat 18 (p.size + 1)
    heap := lay t.heap t.hp (p.size + 1) (p.words f)
    sp := sp }

theorem done_sp (t : Spec) (p : Plan) (ok : p.Ok) :
    t.sp + (BitVec.ofNat 32 p.size - (BitVec.ofNat 16 p.pre).setWidth 32 - (BitVec.ofBool p.useAccu).setWidth 32).setWidth 15
      = t.sp + BitVec.ofNat 15 (p.size - p.pre - (if p.useAccu then 1 else 0)) := by
  congr 1
  have h1 := ok.size; have h2 := ok.pre; have h3 := ok.accu
  have e : BitVec.ofNat 32 p.size - (BitVec.ofNat 16 p.pre).setWidth 32 - (BitVec.ofBool p.useAccu).setWidth 32
      = BitVec.ofNat 32 (p.size - p.pre - (if p.useAccu then 1 else 0)) := by
    apply BitVec.eq_of_toNat_eq
    cases hu : p.useAccu
    · rw [show (BitVec.ofBool false).setWidth 32 = 0#32 from rfl]
      simp only [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat, Bool.false_eq_true, if_false]; omega
    · have := h3 hu
      rw [show (BitVec.ofBool true).setWidth 32 = 1#32 from rfl]
      simp only [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat, if_true]; omega
  rw [e]
  generalize p.size - p.pre - (if p.useAccu then 1 else 0) = m
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega

theorem done_hp (h : BitVec 18) (n : Nat) : (h.setWidth 32 + 1#32 + BitVec.ofNat 32 n).setWidth 18 = h + BitVec.ofNat 18 (n + 1) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem done_accu (h : BitVec 18) : Ptr_of_heap_index ((h.setWidth 32).setWidth 18) = enc (.block h) := by
  show enc (.block _) = enc (.block _)
  congr 2; bv_omega

/-- With nothing more to do. -/
theorem plain_done (s t : Spec) (p : Plan) (ok : p.Ok) (h0 : p.nf = 0) (h1 : p.pushes = false) (h2 : p.returns = false) (f : Nat → Cell)
    (pc : BitVec 24) (r' : Rtl) (hpc : pc = t.pc) (hr : r' = builtF t p f pc r') :
    Does code size (some 1) s r' (.next (built t p f (t.sp + BitVec.ofNat 15 (p.size - p.pre - (if p.useAccu then 1 else 0))))) := by
  subst hpc
  refine ⟨1, (fun k e => by cases e; omega), ?_⟩
  rw [hr]; simp only [builtF, Plan.regs, rep]
  refine Reach.step rfl ?_
  norm; simp only [h0, h1, h2, not_true_eq_false, Bool.false_eq_true, if_false]
  finish
  · exact done_accu _
  · exact done_sp t p ok
  · exact done_hp _ _

/-! ### ATOM -/

def atomPlan (tag : BitVec 32) (j : Rtl) : Plan :=
  { size := 0, tag := tag, pre := 0, nf := 0, useAccu := false, cod := j.alloc_code, table := j.alloc_table, pushes := false, returns := false }

theorem atom_ok' (s t : Spec) (tag : BitVec 32) (j r : Rtl) (hst : r.state = .EXEC) (hrd : r.rd_phase = false)
    (hkeep : ∃ pc, At .GC_START { s with pc := pc } { r with gc := { r.gc with need := alloc_need r }, state := .GC_START })
    (hneed : (alloc_need r).toNat = 1) (hhp : r.hp = t.hp) (hlim : r.hp_limit = t.limit)
    (hexec : exec_body r = hdrF t (atomPlan tag j) (exec_body r)) :
    Does code size none s r (Spec.atom t tag) := by
  unfold Spec.atom
  split
  · trivial
  · have ok : (atomPlan tag j).Ok :=
      { size := by simp [atomPlan], pre := Nat.zero_le _, nf := by simp [atomPlan], recPre := fun h => absurd rfl h, accu := fun h => by cases h }
    have fl : Fields code t (atomPlan tag j) (fun _ => .raw 0) :=
      { item := fun i _ h => by simp [atomPlan] at h
        pre := fun _ i h => by simp [atomPlan] at h
        recHdr := fun h => absurd rfl h, recCode := fun h => absurd rfl h, recInfo := fun h => absurd rfl h }
    refine alloc_ok s t (atomPlan tag j) _ .next r 1 (fun _ => ok) fl hst hrd hkeep (fun _ => hneed) hhp hlim hexec fun hs pc r' h1 h2 => ?_
    have := plain_done (code := code) (size := size) s t _ ok rfl rfl rfl _ pc r' (h1 rfl) h2
    simp only [built, atomPlan, Nat.sub_zero, Bool.false_eq_true, if_false, BitVec.ofNat_eq_ofNat, BitVec.add_zero] at this
    exact this

theorem atom0_ok (s : Spec) (j : Rtl) : Does code size none s (atExec code s .atom0 j) (exec code s .atom0) :=
  atom_ok' s { s with pc := s.pc + 1 } 0 j _ rfl rfl ⟨s.pc + 1, .intro rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl⟩ rfl rfl rfl rfl
theorem atom_ok (s : Spec) (j : Rtl) : Does code size none s (atExec code s .atom j) (exec code s .atom) :=
  atom_ok' s { s with pc := s.pc + 2 } _ j _ rfl rfl ⟨s.pc + 2, .intro rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl⟩ rfl rfl rfl rfl
theorem pushatom0_ok (s : Spec) (j : Rtl) : Does code size none s (atExec code s .pushatom0 j) (exec code s .pushatom0) := by
  refine atom_ok' s { s.push with pc := s.pc + 1 } 0 j _ rfl rfl ⟨s.pc + 1, .intro rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl⟩ rfl rfl rfl ?_
  have := push_eq s
  norm at this ⊢; simp only [this, hdrF, atomPlan, Plan.regs, rep]; rfl
theorem pushatom_ok (s : Spec) (j : Rtl) : Does code size none s (atExec code s .pushatom j) (exec code s .pushatom) := by
  refine atom_ok' s { s.push with pc := s.pc + 2 } _ j _ rfl rfl ⟨s.pc + 2, .intro rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl⟩ rfl rfl rfl ?_
  have := push_eq s
  norm at this ⊢; simp only [this, hdrF, atomPlan, Plan.regs, rep]; rfl

/-! ### CLOSURE -/

theorem ne_zero_iff (v : BitVec 32) : (decide (v ≠ 0) = true) ↔ v.toNat ≠ 0 := by
  rw [decide_eq_true_iff]; constructor
  · intro h e; exact h (BitVec.eq_of_toNat_eq (by simpa using e))
  · intro h e; apply h; rw [e]; rfl

def closurePlan (s : Spec) (nvars ofs : BitVec 32) (j : Rtl) : Plan :=
  { size := 2 + nvars.toNat, tag := 247, pre := 2, nf := 0, useAccu := decide (nvars ≠ 0), cod := target (s.pc + 2) ofs, table := j.alloc_table
    pushes := false, returns := false }

theorem closure_ok (s : Spec) (j : Rtl) : Does code size none s (atExec code s .closure j) (exec code s .closure) := by
  let nv := code (s.pc + 1)
  let P := closurePlan s nv (code (s.pc + 2)) j
  let F : Nat → Cell := fun i => match i with
    | 0 => .val (.code (target (s.pc + 2) (code (s.pc + 2))))
    | 1 => .val (.int 2)
    | i + 2 => .val (s.item i)
  have hu := ne_zero_iff nv
  have ok : P.size < 65536 → P.Ok := fun h =>
    { size := h, pre := by simp only [P, closurePlan]; omega, nf := by simp [P, closurePlan], recPre := fun h => absurd rfl h
      accu := fun h => by have := hu.1 h; simp only [P, closurePlan]; omega }
  have fl : Fields code { s with pc := s.pc + 3 } P F :=
    { item := fun i h1 h2 => by
        simp only [P, closurePlan] at h1 h2 ⊢
        have h3 : decide (nv ≠ 0) = true := hu.2 (by omega)
        rw [if_pos h3]
        obtain ⟨k, rfl⟩ : ∃ k, i = k + 2 := ⟨i - 2, by omega⟩
        rfl
      pre := fun _ i h => by
        simp only [P, closurePlan] at h
        have : i = 0 ∨ i = 1 := by omega
        rcases this with rfl | rfl
        · rfl
        · exact (by decide : enc (.int 2) = (5 : W))
      recHdr := fun h => absurd rfl h, recCode := fun h => absurd rfl h, recInfo := fun h => absurd rfl h }
  show Does code size none s _ (Spec.alloc { s with pc := s.pc + 3 } P.size (P.tag.setWidth 8) F (fun t => .next (t.drop nv.toNat)))
  refine alloc_ok s { s with pc := s.pc + 3 } P F _ _ 1 ok fl rfl rfl
    ⟨s.pc + 3, .intro rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl⟩ (fun h => ?_) rfl rfl ?_ fun hs pc r' h1 h2 => ?_
  · simp only [P, closurePlan] at h ⊢
    show (3#32 + nv).toNat = _
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  · have e1 : BitVec.ofNat 32 (2 + nv.toNat) = 2#32 + nv := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod, Nat.mod_add_mod]
    have e2 := target_eq s.pc 2 (code (s.pc + 2))
    simp only [BitVec.ofNat_eq_ofNat] at e2
    norm
    simp only [hdrF, P, closurePlan, Plan.regs, rep, e1, nv, BitVec.ofNat_eq_ofNat, ← e2]; rfl
  · have := plain_done (code := code) (size := size) s _ P (ok hs) rfl rfl rfl F pc r' (h1 rfl) h2
    have e : P.size - P.pre - (if P.useAccu = true then 1 else 0) = nv.toNat - 1 := by
      simp only [P, closurePlan]
      split
      · omega
      · rename_i h; have : nv.toNat = 0 := Classical.byContradiction fun g => h (hu.2 g)
        omega
    rw [e] at this
    exact this

/-! ### GRAB -/

def grabPlan (s : Spec) (j : Rtl) : Plan :=
  { size := 4 + s.extra.toNat, tag := 247, pre := 3, nf := 0, useAccu := false, cod := s.pc - 1, table := j.alloc_table
    pushes := false, returns := true }

theorem Does.step' {k : Nat} {s : Spec} {r r1 : Rtl} {o : Outcome} (hq : quiet r = true) (e : Vm.step r = r1) (h : Does code size (some k) s r1 o) :
    Does code size (some (k + 1)) s r o := .step hq (by rw [e]; exact h)

theorem Does.weaken {k : Nat} {s : Spec} {r : Rtl} {o : Outcome} (h : Does code size (some k) s r o) : Does code size none s r o := by
  cases o with
  | stuck => trivial
  | _ => obtain ⟨n, _, h⟩ := h; exact ⟨n, (fun k' e => by cases e), h⟩

theorem grab_ok (s : Spec) (j : Rtl) : Does code size none s (atExec code s .grab j) (exec code s .grab) := by
  simp only [exec]
  split
  · -- enough arguments
    rename_i h
    refine .loop 1 ?_
    have h1 : (s.extra.setWidth 32 < code (s.pc + 1)) = False := by
      refine eq_false ?_; rw [BitVec.lt_def, BitVec.toNat_setWidth]; have := s.extra.isLt; omega
    have h2 : (code (s.pc + 1) ≤ s.extra.setWidth 32) = True := by
      refine eq_true ?_; rw [BitVec.le_def, BitVec.toNat_setWidth]; have := s.extra.isLt; omega
    norm
    refine Reach.step rfl ?_
    norm at h1 h2 ⊢; simp only [h1, h2, if_false, if_true, BitVec.ofNat_eq_ofNat, bne_self_eq_false, Bool.false_and, Bool.false_eq_true]
    finish
    · show (s.extra.setWidth 32 - code (s.pc + 1)).setWidth 8 = BitVec.ofNat 8 (s.extra.toNat - (code (s.pc + 1)).toNat)
      generalize code (s.pc + 1) = c at h; bv_omega
  · -- too few
    rename_i h
    let P := grabPlan s j
    let F : Nat → Cell := fun i => match i with
      | 0 => .val (.code (s.pc - 1))
      | 1 => .val (.int 2)
      | 2 => .val s.env
      | i + 3 => .val (s.stack (s.sp + BitVec.ofNat 15 i))
    have hx := s.extra.isLt
    have ok : P.Ok :=
      { size := by simp only [P, grabPlan]; omega, pre := by simp only [P, grabPlan]; omega, nf := by simp [P, grabPlan]
        recPre := fun h => absurd rfl h, accu := fun h => by cases h }
    have fl : Fields code { s with pc := s.pc + 2 } P F :=
      { item := fun i h1 h2 => by
          simp only [P, grabPlan] at h1 h2 ⊢
          obtain ⟨k, rfl⟩ : ∃ k, i = k + 3 := ⟨i - 3, by omega⟩
          rfl
        pre := fun _ i h => by
          simp only [P, grabPlan] at h
          have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
          rcases this with rfl | rfl | rfl
          · rfl
          · exact (by decide : enc (.int 2) = (5 : W))
          · rfl
        recHdr := fun h => absurd rfl h, recCode := fun h => absurd rfl h, recInfo := fun h => absurd rfl h }
    have h1 : (s.extra.setWidth 32 < code (s.pc + 1)) = True := by
      refine eq_true ?_; rw [BitVec.lt_def, BitVec.toNat_setWidth]; omega
    have h2 : (code (s.pc + 1) ≤ s.extra.setWidth 32) = False := by
      refine eq_false ?_; rw [BitVec.le_def, BitVec.toNat_setWidth]; omega
    show Does code size none s _ (Spec.alloc { s with pc := s.pc + 2 } P.size (P.tag.setWidth 8) F
      (fun s => Spec.ret { s with sp := s.sp + BitVec.ofNat 15 (1 + s.extra.toNat) }))
    refine alloc_ok s { s with pc := s.pc + 2 } P F _ _ 8 (fun _ => ok) fl rfl rfl
      ⟨s.pc + 2, .intro rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl⟩ (fun _ => ?_) rfl rfl ?_ fun _ pc r' h1 h2 => ?_
    · show (if s.extra.setWidth 32 < code (s.pc + 1) then 5#32 + s.extra.setWidth 32 else 0#32).toNat = _
      rw [if_pos (of_eq_true h1), BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      simp only [P, grabPlan]; omega
    · have e1 : BitVec.ofNat 32 (4 + s.extra.toNat) = 4#32 + s.extra.setWidth 32 := by bv_omega
      have e2 : s.pc - 1#24 = s.pc + 2#24 - 3#24 := by bv_omega
      norm at h2 ⊢
      simp only [hdrF, P, grabPlan, Plan.regs, rep, e1, e2, h2, if_false, BitVec.ofNat_eq_ofNat]
    · have h1 := h1 rfl; subst h1
      have hb := return_frame (code := code) (size := size) (n := 7) (b := some 7) s
        { built { s with pc := s.pc + 2 } P F (s.sp + BitVec.ofNat 15 (1 + s.extra.toNat)) with pc := s.pc + 2 } r' 0 (by omega) (fun k e => by cases e; omega)
      have hz : ∀ x : BitVec 15, x + (0#32).setWidth 15 = x := fun x => by bv_omega
      simp only [BitVec.ofNat_eq_ofNat, hz] at hb
      refine Does.step' (r1 := _) (by rw [h2]; rfl) ?_ hb
      have e1 := done_sp { s with pc := s.pc + 2 } P ok
      have e2 := done_hp s.hp P.size
      have e3 := done_accu s.hp
      have e4 : P.size - P.pre - (if P.useAccu = true then 1 else 0) = 1 + s.extra.toNat := by
        simp only [P, grabPlan, Bool.false_eq_true, if_false]; omega
      rw [e4] at e1
      rw [h2]
      simp only [builtF, Plan.regs, rep]
      norm at e1 e2 e3 ⊢
      simp only [e1, e2, e3, built, rep]
      rfl

/-! ### CLOSUREREC -/

/-- S_ALLOC_PUSH, with `k` of the `n` closures pushed. -/
def pushF (u : Spec) (hp : BitVec 18) (n k : Nat) (r : Rtl) : Rtl :=
  { rep { u with
      sp := u.sp - BitVec.ofNat 15 k
      stack := lay u.stack (u.sp - BitVec.ofNat 15 k) k (fun i => .block (hp + BitVec.ofNat 18 (3 * (k - 1 - i)))) } r with
    state := .ALLOC_PUSH, rd_phase := false, alloc_base := hp.setWidth 32, alloc_push_i := BitVec.ofNat 8 k, alloc_nfuncs := BitVec.ofNat 8 n }

theorem push_loop (u : Spec) (hp : BitVec 18) (n : Nat) (hn : n < 256) (m k : Nat) (hk : k + m = n) (r : Rtl) (hr : r = pushF u hp n k r) :
    Reach code size (m + 1) r (At .DONE { u with
      sp := u.sp - BitVec.ofNat 15 n
      stack := lay u.stack (u.sp - BitVec.ofNat 15 n) n (fun i => .block (hp + BitVec.ofNat 18 (3 * (n - 1 - i)))) }) := by
  induction m generalizing k r with
  | zero =>
    obtain rfl : k = n := by omega
    rw [hr]; simp only [pushF, rep]
    refine Reach.step rfl ?_
    norm
    finish
  | succ m ih =>
    have hc : (BitVec.ofNat 8 k = BitVec.ofNat 8 n) = False := by
      refine eq_false fun e => ?_
      have := congrArg BitVec.toNat e; simp only [BitVec.toNat_ofNat] at this; omega
    have e1 : u.sp - BitVec.ofNat 15 k - 1#15 = u.sp - BitVec.ofNat 15 (k + 1) := by bv_omega
    have e2 : BitVec.ofNat 8 k + 1#8 = BitVec.ofNat 8 (k + 1) := by bv_omega
    have e3 : (hp.setWidth 32 + 3#32 * (BitVec.ofNat 8 k).setWidth 32).setWidth 18 = hp + BitVec.ofNat 18 (3 * k) := by
      have : (BitVec.ofNat 8 k).setWidth 32 = BitVec.ofNat 32 k := by bv_omega
      rw [this]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show k < 2 ^ 32 by omega)]
      omega
    have hw : write (fun a => enc (lay u.stack (u.sp - BitVec.ofNat 15 k) k (fun i => .block (hp + BitVec.ofNat 18 (3 * (k - 1 - i)))) a))
        (u.sp - BitVec.ofNat 15 k - 1#15) (Ptr_of_heap_index ((hp.setWidth 32 + 3#32 * (BitVec.ofNat 8 k).setWidth 32).setWidth 18))
        = fun a => enc (lay u.stack (u.sp - BitVec.ofNat 15 (k + 1)) (k + 1) (fun i => .block (hp + BitVec.ofNat 18 (3 * (k + 1 - 1 - i)))) a) := by
      rw [e3]
      refine (write_enc _ _ (.block _)).trans ?_
      rw [← e1, lay_down _ _ _ _ (by omega) (by omega)]
      funext a; congr 2
      · refine lay_congr _ _ _ _ _ fun i hi => ?_
        congr 4; omega
    rw [hr]; simp only [pushF, rep]
    refine Reach.step rfl ?_
    norm; simp only [hc, if_false, hw]; simp only [e1, e2]
    exact ih (k + 1) (by omega) _ rfl

def recPlan (s : Spec) (f nvars : BitVec 32) (j : Rtl) : Plan :=
  { size := 3 * f.toNat - 1 + nvars.toNat, tag := 247, pre := 3 * f.toNat - 1, nf := f.toNat, useAccu := decide (nvars ≠ 0)
    cod := j.alloc_code, table := s.pc + 3, pushes := true, returns := false }

theorem closurerec_ok (s : Spec) (j : Rtl) : Does code size none s (atExec code s .closurerec j) (exec code s .closurerec) := by
  simp only [exec]
  split
  · rename_i hf
    obtain ⟨hf1, hf2⟩ := hf
    let f := code (s.pc + 1)
    let nv := code (s.pc + 2)
    let P := recPlan s f nv j
    let F := recField code s (s.pc + 3) f.toNat
    have hf1 : 1 ≤ f.toNat := hf1
    have hf2 : f.toNat < 256 := hf2
    have hu := ne_zero_iff nv
    have ok : P.size < 65536 → P.Ok := fun h =>
      { size := h, pre := by simp only [P, recPlan]; omega, nf := hf2, recPre := fun _ => by simp only [P, recPlan]; omega
        accu := fun h => by have := hu.1 h; simp only [P, recPlan]; omega }
    have fl : Fields code { s with pc := s.pc + 3 } P F :=
      { item := fun i h1 h2 => by
          simp only [P, recPlan] at h1 h2 ⊢
          have h3 : decide (nv ≠ 0) = true := hu.2 (by omega)
          rw [if_pos h3]; simp only [F, recField]; rw [if_pos (by omega)]; rfl
        pre := fun h => by simp only [P, recPlan] at h; omega
        recHdr := fun _ i h1 h2 => by
          simp only [P, recPlan] at h1
          simp only [F, recField, h2]; rw [if_neg (by omega)]; rfl
        recCode := fun _ i h1 h2 => by
          simp only [P, recPlan] at h1
          simp only [F, recField, h2]; rw [if_neg (by omega)]; rfl
        recInfo := fun _ i h1 h2 => by
          simp only [P, recPlan] at h1
          simp only [F, recField, h2]; rw [if_neg (by omega)]; rfl }
    show Does code size none s _ (Spec.alloc { s with pc := s.pc + 3 } P.size (P.tag.setWidth 8) F (fun t =>
      .next { t.drop nv.toNat with
        pc := s.pc + 3 + BitVec.ofNat 24 f.toNat
        sp := (t.drop nv.toNat).sp - BitVec.ofNat 15 f.toNat
        stack := lay s.stack ((t.drop nv.toNat).sp - BitVec.ofNat 15 f.toNat) f.toNat
          (fun i => .block (s.hp + BitVec.ofNat 18 (3 * (f.toNat - 1 - i)))) }))
    refine alloc_ok s { s with pc := s.pc + 3 } P F _ _ (f.toNat + 1 + 1) ok fl rfl rfl
      ⟨s.pc + 3, .intro rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl⟩ (fun h => ?_) rfl rfl ?_ fun hs pc r' h1 h2 => ?_
    · simp only [P, recPlan] at h ⊢
      show (3#32 * f + nv).toNat = _
      rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
    · have e1 : BitVec.ofNat 32 (3 * f.toNat - 1 + nv.toNat) = 3#32 * f - 1#32 + nv := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
      have e2 : BitVec.ofNat 16 (3 * f.toNat - 1) = (3#32 * f - 1#32).setWidth 16 := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
      have e3 : BitVec.ofNat 8 f.toNat = f.setWidth 8 := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      norm
      simp only [hdrF, P, recPlan, Plan.regs, rep, e1, e2, e3]
      rfl
    · -- the block is built: push the closures
      have c0 : (BitVec.ofNat 8 f.toNat = 0#8) = False := by
        refine eq_false fun e => ?_
        have := congrArg BitVec.toNat e; simp only [BitVec.toNat_ofNat] at this; omega
      have g1 := done_sp { s with pc := s.pc + 3 } P (ok hs)
      have g2 := done_hp s.hp P.size
      have g3 := done_accu s.hp
      have g4 : P.size - P.pre - (if P.useAccu = true then 1 else 0) = nv.toNat - 1 := by
        simp only [P, recPlan]
        split
        · omega
        · rename_i h; have : nv.toNat = 0 := Classical.byContradiction fun g => h (hu.2 g)
          omega
      have g5 : s.pc + 3#24 + (BitVec.ofNat 8 f.toNat).setWidth 24 = s.pc + 3#24 + BitVec.ofNat 24 f.toNat := by
        congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
      rw [g4] at g1
      let U : Spec := { built { s with pc := s.pc + 3 } P F (s.sp + BitVec.ofNat 15 (nv.toNat - 1)) with pc := s.pc + 3 + BitVec.ofNat 24 f.toNat }
      refine ⟨f.toNat + 1 + 1, (fun k e => by cases e; omega), Reach.step (by rw [h2]; rfl)
        (push_loop U s.hp f.toNat hf2 f.toNat 0 (by omega) _ ?_)⟩
      rw [h2]
      simp only [builtF, Plan.regs, rep]
      norm at g1 g2 g3 g5 ⊢
      have p1 : P.pushes = true := rfl
      have p2 : P.nf = f.toNat := rfl
      have p3 : P.table = s.pc + 3#24 := rfl
      simp only [p1, p2, p3, c0, g1, g2, g3, g5, not_false_eq_true, if_true, pushF, U, built, rep, lay_zero, BitVec.ofNat_eq_ofNat, BitVec.sub_zero]
  · trivial

end Vm
