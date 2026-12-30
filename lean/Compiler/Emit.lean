import Compiler.Source
/-
The emitter and `comp` of io/comp.ml, transcribed (with compiler/comp.patch and compiler/comp2.patch), for the
expressions of Source.lean.  `St` is the emitter's state: comp.ml's references cp, em_last, em_op, ...; -1 there is
`none` here.  Code words are OCaml ints; the machine keeps their low 32 bits (`word`).
-/
namespace Ml

/-- A function's body still to be compiled (pending_bodies): the CLOSURE operand to patch, the parameters, the body and
what it captures. -/
structure Item where
  pos : Nat
  ps : List String
  body : Expr
  caps : List String

structure St where
  code : Nat → Int          -- code_rd, code_wr
  cp : Nat
  last : Option Nat         -- where the latest instruction starts
  op : Nat                  -- its opcode, as it is now (a merge changes it)
  pend : Nat                -- operand words still to come
  nth : Nat
  prev : Option Nat         -- the instruction before that, and its opcode
  prevOp : Nat
  barrier : Option Nat
  retAdd : Int
  pending : List Item

def upd (f : Nat → Int) (a : Nat) (v : Int) : Nat → Int := fun x => if x = a then v else f x

namespace St

def reset (s : St) : St := { s with last := none, op := 0, pend := 0, nth := 0, prev := none, prevOp := 0, barrier := none, retAdd := 0 }

def nops (op : Nat) : Nat :=
  if op = 36 ∨ op = 43 ∨ op = 55 ∨ op = 56 ∨ op = 62 ∨ op = 98 then 2
  else if op = 8 ∨ op = 18 ∨ op = 19 ∨ op = 20 ∨ op = 25 ∨ op = 30 ∨ op = 31 ∨ op = 32
          ∨ (op ≥ 37 ∧ op ≤ 40) ∨ op = 42 ∨ op = 53 ∨ op = 54 ∨ op = 57 ∨ op = 59 ∨ op = 61
          ∨ (op ≥ 63 ∧ op ≤ 65) ∨ op = 71 ∨ op = 77 ∨ op = 84 ∨ op = 85 ∨ op = 86 ∨ op = 87
          ∨ op = 89 ∨ (op ≥ 93 ∧ op ≤ 97) ∨ op = 103 ∨ op = 108 ∨ op = 127 ∨ op = 128 then 1
  else 0

/-- The opcode that is this one followed by PUSH. -/
def pushedForm (op : Nat) : Option Nat :=
  if op ≤ 7 then some (op + 10)
  else if op = 8 then some 18
  else if op ≥ 21 ∧ op ≤ 24 then some (op + 5)
  else if op = 25 then some 30
  else if op = 53 then some 54
  else if op ≥ 99 ∧ op ≤ 102 then some (op + 5)
  else if op = 103 then some 108
  else none

/-- em_fuse, with q = !em_last. -/
def fuse (s : St) (q : Nat) : St :=
  match pushedForm s.op, s.prev with
  | some f, some p =>
    if s.prevOp = 9 ∧ p + 1 = q ∧ s.barrier ≠ some q then
      let hasOperand : Bool := s.op = 8 ∨ s.op = 25 ∨ s.op = 53 ∨ s.op = 103
      let c := if hasOperand then upd s.code (p + 1) (s.code (q + 1)) else s.code
      { s with code := upd c p f, cp := p + (if hasOperand then 2 else 1), last := some p, op := f, prev := none, prevOp := 0 }
    else s
  | _, _ => s

/-- The one-word form of the instruction at q, if its operand is `lo` .. `hi`: opcode `base` + operand. -/
def short (s : St) (q : Nat) (lo hi : Int) (base : Nat) : St :=
  let n := s.code (q + 1)
  if lo ≤ n ∧ n ≤ hi then { s with code := upd s.code q (base + n), cp := q + 1, op := base + n.toNat } else s

/-- em_done, with q = !em_last. -/
def done (s : St) (q : Nat) : St :=
  let op := s.op
  if op = 8 then (s.short q 0 7 0).fuse q
  else if op = 25 then (s.short q 1 4 20).fuse q
  else if op = 103 then (s.short q 0 3 99).fuse q
  else if op = 53 then s.fuse q
  else if op ≤ 7 then s.fuse q
  else if op = 71 then s.short q 0 3 67
  else if op = 77 then s.short q 0 3 73
  else if op = 19 then
    match s.prev with
    | some p =>
      if s.prevOp = 19 ∧ p + 2 = q ∧ s.barrier ≠ some q then
        { s with code := upd s.code (p + 1) (s.code (p + 1) + s.code (q + 1)), cp := q, last := some p, prev := none, prevOp := 0 }
      else s
    | none => s
  else if op = 40 ∧ s.retAdd > 0 then
    { s with code := upd s.code (q + 1) (s.code (q + 1) + s.retAdd), retAdd := 0 }
  else s

def finished (s : St) : St :=
  if s.pend = 0 then match s.last with
    | some q => s.done q
    | none => s
  else s

/-- POP k just before a RETURN n is RETURN (n + k): the POP is taken back. -/
def unpop (s : St) (w : Int) : St :=
  match s.last with
  | some q =>
    if w = 40 ∧ s.op = 19 ∧ s.barrier ≠ some s.cp ∧ q + 2 = s.cp then
      { s with retAdd := s.code (q + 1), cp := q, last := s.prev, op := s.prevOp, prev := none, prevOp := 0 }
    else s
  | none => s

/-- An opcode is a small positive number, so `toNat` changes nothing.  SWITCH's first operand says how many follow. -/
def emit (s : St) (w : Int) : St :=
  if s.pend > 0 then
    finished { s with code := upd s.code s.cp w, cp := s.cp + 1, nth := s.nth + 1,
                      pend := if s.op = 87 ∧ s.nth = 0 then w.toNat % 65536 + w.toNat / 65536 else s.pend - 1 }
  else
    let s := s.unpop w
    finished { s with code := upd s.code s.cp w, prev := s.last, prevOp := s.op, last := some s.cp, op := w.toNat,
                      cp := s.cp + 1, pend := nops w.toNat, nth := 0 }

/-- here (): the place is marked; what it returns is `cp`. -/
def here (s : St) : St := { s with barrier := some s.cp }
/-- patch_branch at (here ()), and code_wr. -/
def patch (s : St) (at_ target : Nat) : St := { s with code := upd s.code at_ (target - at_ : Int) }

/-- A branch whose operand, one word after the opcode, is patched later (`let p = here () in emit 0`). -/
def br (s : St) (m : Nat) : St := (s.emit m).here.emit 0
/-- ACC 0; PUSH; ACC 2; a comparison: the variable of a `for` with its limit. -/
def test (s : St) (m : Nat) : St := (((((s.emit 8).emit 0).emit 9).emit 8).emit 2).emit m
/-- ACC 1; OFFSETINT d; ASSIGN 1: the variable is stepped. -/
def bump (s : St) (d : Int) : St := (((((s.emit 8).emit 1).emit 127).emit d).emit 20).emit 1

end St
open St

def opcode : Op2 → Nat
  | .arith .add => 110 | .arith .sub => 111 | .arith .mul => 112 | .arith .div => 113 | .arith .mod => 114
  | .arith .and => 115 | .arith .or => 116 | .arith .xor => 117 | .arith .lsl => 118 | .arith .lsr => 119
  | .arith .asr => 120
  | .cmp .eq => 121 | .cmp .neq => 122 | .cmp .lt => 123 | .cmp .le => 124 | .cmp .gt => 125 | .cmp .ge => 126

/-! ### Free variables: free_in, which adds to `acc` the names used and not bound, each once -/

def note (bound acc : List String) (x : String) : List String :=
  if x ∈ bound then acc else if x ∈ acc then acc else x :: acc

mutual
/-- pat_vars -/
def Pat.vars : Pat → List String → List String
  | .var x, bound => x :: bound
  | .tuple ps, bound | .con _ ps, bound => varsAll ps bound
  | .recd fs, bound => varsRec fs bound
  | .wild, bound | .int _, bound | .bool _, bound => bound
def varsAll : List Pat → List String → List String
  | [], bound => bound
  | p :: r, bound => varsAll r (p.vars bound)
def varsRec : List (String × Pat) → List String → List String
  | [], bound => bound
  | (_, p) :: r, bound => varsRec r (p.vars bound)
end

mutual
def freeIn : Expr → List String → List String → List String
  | .int _, _, acc | .bool _, _, acc => acc
  | .var x, bound, acc => note bound acc x
  | .binop _ a b, bound, acc => freeIn b bound (freeIn a bound acc)
  | .ite c a b, bound, acc => freeIn b bound (freeIn a bound (freeIn c bound acc))
  | .letin x a b, bound, acc => freeIn b (x :: bound) (freeIn a bound acc)
  | .while c b, bound, acc => freeIn b bound (freeIn c bound acc)
  | .for x lo hi _ b, bound, acc => freeIn b (x :: bound) (freeIn hi bound (freeIn lo bound acc))
  | .field a _, bound, acc => freeIn a bound acc
  | .setfield a _ v, bound, acc => freeIn v bound (freeIn a bound acc)
  | .fn ps b, bound, acc => freeIn b (ps.reverse ++ bound) acc
  | .app f args, bound, acc => freeArgs args bound (freeIn f bound acc)
  | .letrec bs b, bound, acc =>
    let bound2 := bs.map (·.1) ++ bound
    freeIn b bound2 (freeDefs bs bound2 acc)
  | .tuple es, bound, acc | .con _ es, bound, acc => freeArgs es bound acc
  | .record fs, bound, acc => freeFields fs bound acc
  | .update a fs, bound, acc => freeFields fs bound (freeIn a bound acc)
  | .match a arms, bound, acc => freeArms arms bound (freeIn a bound acc)
  | .exn _, _, acc => acc
  | .raise a, bound, acc | .exnIs _ a, bound, acc | .exnArg a, bound, acc => freeIn a bound acc
  | .str _, _, acc => acc
  | .arr es, bound, acc | .prim _ es, bound, acc => freeArgs es bound acc
  | .tryw a x h, bound, acc => freeIn h (x :: bound) (freeIn a bound acc)
def freeArgs : List Expr → List String → List String → List String
  | [], _, acc => acc
  | a :: r, bound, acc => freeArgs r bound (freeIn a bound acc)
def freeDefs : List (String × List String × Expr) → List String → List String → List String
  | [], _, acc => acc
  | (_, ps, b) :: r, bound, acc => freeDefs r bound (freeIn b (ps.reverse ++ bound) acc)
def freeFields : List (String × Expr) → List String → List String → List String
  | [], _, acc => acc
  | (_, e) :: r, bound, acc => freeFields r bound (freeIn e bound acc)
def freeArms : List (Pat × Option Expr × Expr) → List String → List String → List String
  | [], _, acc => acc
  | (p, none, b) :: r, bound, acc => freeArms r bound (freeIn b (p.vars bound) acc)
  | (p, some g, b) :: r, bound, acc => freeArms r bound (freeIn b (p.vars bound) (freeIn g (p.vars bound) acc))
end

/-- hide_dups -/
def hideDups : List String → List String
  | [] => []
  | x :: r => (if x ∈ r then "" else x) :: hideDups r

/-- What a function captures: `keep` of its free variables, those that are locals or captured here. -/
def captures (cap env ps : List String) (b : Expr) : List String :=
  ((freeIn b (hideDups ps) []).filter fun x => (stackIdx env x).isSome || (stackIdx cap x).isSome).reverse

/-- A variable: on the stack, captured, or a global. -/
def compVar (Γ : Ctx) (cap env : List String) (x : String) (s : St) : Option St :=
  match stackIdx env x with
  | some i => some ((s.emit 8).emit i)
  | none => match stackIdx cap x with
    | some c => some ((s.emit 25).emit (2 + c : Nat))
    | none => match Γ.globals.lookup x with
      | some k => some ((s.emit 53).emit k)
      | none => none

/-- The captured variables but the first, last first, each pushed. -/
def pushVars (Γ : Ctx) (cap : List String) : List String → List String → St → Option St
  | _, [], s => some s
  | env, x :: r, s => do
    let s ← compVar Γ cap env x s
    pushVars Γ cap ("" :: env) r (s.emit 9)

/-- A closure; and what it captures. -/
def compFn (Γ : Ctx) (cap env ps : List String) (b : Expr) (s : St) : Option (St × List String) :=
  let caps := captures cap env ps b
  let pushed := caps.tail.reverse
  do
  let s ← pushVars Γ cap env pushed s
  let s ← match caps with
    | [] => some s
    | first :: _ => compVar Γ cap (List.replicate pushed.length "" ++ env) first s
  let s := (s.emit 43).emit caps.length
  some ({ s.here.emit 0 with pending := ⟨s.cp, hideDups ps, b, caps⟩ :: s.pending }, caps)

/-- `let rec`: a slot for each function, 0 for now. -/
def dummies : List (String × List String × Expr) → List String → St → List String × St
  | [], env, s => (env, s)
  | (x, _) :: r, env, s => dummies r (x :: env) (((s.emit 103).emit 0).emit 9)

/-- Each closure is made and put in its slot; `made`, latest first, says what each captured. -/
def build (Γ : Ctx) (cap env2 : List String) : List (String × List String × Expr) → List (String × List String) → St → Option (List (String × List String) × St)
  | [], made, s => some (made, s)
  | (x, ps, b) :: r, made, s => do
    let (s, caps) ← compFn Γ cap env2 ps b s
    let i ← stackIdx env2 x
    build Γ cap env2 r ((x, caps) :: made) ((s.emit 20).emit i)

/-- The slots that closure `x` captured are put in it: field 2 + p for the p-th capture. -/
def patchOne (env2 names : List String) (x : String) : List String → Nat → St → Option St
  | [], _, s => some s
  | c :: r, p, s =>
    if c ∈ names then do
      let i ← stackIdx env2 c
      let j ← stackIdx ("" :: env2) x
      let s := ((s.emit 8).emit i).emit 9
      patchOne env2 names x r (p + 1) ((((s.emit 8).emit j).emit 77).emit (2 + p : Nat))
    else patchOne env2 names x r (p + 1) s
def patchAll (env2 names : List String) : List (String × List String) → St → Option St
  | [], s => some s
  | (x, caps) :: r, s => do patchAll env2 names r (← patchOne env2 names x caps 0 s)

/-- The call itself: `n` arguments; in tail position the frame of `slots` words is given up. -/
def compCall (t : Bool) (n slots : Nat) (s : St) : St :=
  if t then
    if n = 1 then (s.emit 37).emit slots
    else if n = 2 then (s.emit 38).emit slots
    else if n = 3 then (s.emit 39).emit slots
    else ((s.emit 36).emit n).emit slots
  else if n = 1 then s.emit 33
  else if n = 2 then s.emit 34
  else if n = 3 then s.emit 35
  else (s.emit 32).emit n

/-! ### Blocks -/

/-- A part of a block (comp_block's fields but as code generators): given how many words the parts after it have pushed. -/
abbrev Part := Nat → St → Option St

/-- The parts, last first, each pushed. -/
def pushParts : List Part → St → Option St
  | [], s => some s
  | p :: r, s => do
    let s ← pushParts r s
    let s ← p r.length s
    some (s.emit 9)

/-- MAKEBLOCK1 .. 3, or MAKEBLOCK n. -/
def mkBlock (n tag : Nat) (s : St) : St :=
  if n ≤ 3 then (s.emit (62 + n : Nat)).emit tag else ((s.emit 62).emit n).emit tag

/-- comp_block: field 0 comes from the accumulator, the rest from the stack. -/
def blockParts (tag : Nat) : List Part → St → Option St
  | [], s => some ((s.emit 103).emit 0)
  | p :: r, s => do
    let s ← pushParts r s
    let s ← p r.length s
    some (mkBlock (r.length + 1) tag s)

/-! ### Primitives: comp_prim -/

/-- The primitive's number in the machine's table of C functions. -/
def Prim.num : Prim → Nat
  | .strlen => 278 | .strget => 347 | .streq => 346 | .arrlen => 0 | .arrget => 13 | .arrset => 15 | .make => 241 | .create => 82 | .bget | .bset | .same => 0
/-- The primitives that are one opcode: VECTLENGTH, GETBYTESCHAR, SETBYTESCHAR. -/
def Prim.one : Prim → Option Nat
  | .arrlen => some 79 | .bget => some 82 | .bset => some 83 | _ => none
/-- That, or C_CALL1, 2 or 3; or nothing at all. -/
def primCode (p : Prim) (s : St) : St := match p.one with
  | some k => s.emit k
  | none => if p = .same then s else (s.emit (92 + p.arity : Nat)).emit p.num
/-- The first argument goes into the accumulator, the others on the stack, last first. -/
def primParts (p : Prim) : List Part → St → Option St
  | [], _ => none
  | q :: r, s => do
    let s ← pushParts r s
    let s ← q r.length s
    some (primCode p s)

/-! ### match

The scrutinee stays on the stack while the arms are tried.  `fails` are the branches to be patched to lead to where a value goes that a
pattern does not match.  comp.ml calls the scrutinee's slot " scrut"; here it is "", like the other temporaries, as no program can use either. -/

/-- comp_path -/
def compPath (d : Nat) (path : List Nat) (s : St) : St := path.foldl (fun (s : St) (i : Nat) => (s.emit 71).emit i) ((s.emit 8).emit d)

/-- The value there is compared with a constant. -/
def testConst (path : List Nat) (n : Int) (s : St) : St := ((((compPath 0 path s).emit 9).emit 103).emit n).emit 121

def zeros : Nat → St → St
  | 0, s => s
  | k + 1, s => zeros k (s.emit 0)
/-- SWITCH, with a table for `c` constant constructors and `b` others, to be filled in; the table starts at (this).cp - (c + b). -/
def switch (c b : Nat) (s : St) : St := zeros (c + b) ((s.emit 87).emit (c + b * 65536 : Nat)).here
/-- Entries k, k + 1, ..., of the table at `base` lead to `f k`, ...  (An operand of SWITCH is relative to the table's start.) -/
def fill (base : Nat) (f : Nat → Nat) : Nat → Nat → St → St
  | _, 0, s => s
  | k, n + 1, s => fill base f (k + 1) n { s with code := upd s.code (base + k) (f k - base : Int) }
/-- All of `l` lead to `target`. -/
def patches (l : List Nat) (target : Nat) (s : St) : St := l.foldl (fun s a => s.patch a target) s

mutual
/-- comp_test -/
def compTest (Γ : Ctx) : List Nat → Pat → St × List Nat → Option (St × List Nat)
  | _, .wild, x | _, .var _, x => some x
  | path, .int n, (s, fails) => let s := testConst path n.toInt s; some (s.br 86, (s.cp + 1) :: fails)
  | path, .bool b, (s, fails) => let s := testConst path (if b then 1 else 0) s; some (s.br 86, (s.cp + 1) :: fails)
  | path, .recd fs, x => testRec Γ path fs x
  | path, .tuple ps, x => testAll Γ path ps 0 x
  | path, .con c ps, (s, fails) =>
    match Γ.ctors c with
    | none => none
    | some k =>
      let s1 := switch k.consts k.blocks (compPath 0 path s)
      let total := k.consts + k.blocks
      let base := s1.cp - total
      let away := s1.cp
      let s2 := (s1.here.br 84).here
      let want := if k.arity = 0 then k.idx else k.consts + k.idx
      let s3 := fill base (fun j => if j = want then s2.cp else away) 0 total s2
      let fails := (away + 1) :: fails
      if k.arity = 0 then some (s3, fails) else testAll Γ path ps 0 (s3, fails)
/-- comp_subtests -/
def testAll (Γ : Ctx) : List Nat → List Pat → Nat → St × List Nat → Option (St × List Nat)
  | _, [], _, x => some x
  | path, p :: r, i, x => do testAll Γ path r (i + 1) (← compTest Γ (path ++ [i]) p x)
def testRec (Γ : Ctx) : List Nat → List (String × Pat) → St × List Nat → Option (St × List Nat)
  | _, [], x => some x
  | path, (f, p) :: r, x => match Γ.fields f with
    | none => none
    | some i => do testRec Γ path r (← compTest Γ (path ++ [i]) p x)
end

mutual
/-- comp_bind: the pattern's variables are pushed; `n` of the arm's are already. -/
def compBind (Γ : Ctx) : List Nat → Pat → List String × Nat × St → Option (List String × Nat × St)
  | path, .var x, (env, n, s) => some (x :: env, n + 1, (compPath n path s).emit 9)
  | _, .wild, x | _, .int _, x | _, .bool _, x => some x
  | path, .tuple ps, x | path, .con _ ps, x => bindAll Γ path ps 0 x
  | path, .recd fs, x => bindRec Γ path fs x
/-- comp_binds -/
def bindAll (Γ : Ctx) : List Nat → List Pat → Nat → List String × Nat × St → Option (List String × Nat × St)
  | _, [], _, x => some x
  | path, p :: r, i, x => do bindAll Γ path r (i + 1) (← compBind Γ (path ++ [i]) p x)
def bindRec (Γ : Ctx) : List Nat → List (String × Pat) → List String × Nat × St → Option (List String × Nat × St)
  | _, [], x => some x
  | path, (f, p) :: r, x => match Γ.fields f with
    | none => none
    | some i => do bindRec Γ path r (← compBind Γ (path ++ [i]) p x)
end

/-- emit_match_failure: CONSTINT 0; PUSH; GETGLOBAL 7; MAKEBLOCK2 0; RAISE -/
def matchFailure (s : St) : St := (((((((s.emit 103).emit 0).emit 9).emit 53).emit 7).emit 64).emit 0).emit 91

/-- arm_slot: the entry of a SWITCH that a pattern takes; or any of them; or it is no constructor. -/
inductive Slot
  | at (k : Nat) | any | no
  deriving DecidableEq
def armSlot (Γ : Ctx) : Pat → Slot
  | .wild | .var _ => .any
  | .con c _ => match Γ.ctors c with
    | some k => .at (if k.arity = 0 then k.idx else k.consts + k.idx)
    | none => .no
  | _ => .no

/-- dispatch_shape: how many constant constructors and others, if the whole match can be one SWITCH.  A catch-all with a `when` rules it out. -/
def dispatchShape (Γ : Ctx) : List (Pat × Option Expr × Expr) → Option (Nat × Nat) → Nat → Option (Nat × Nat)
  | [], shape, count => if count ≥ 2 then shape else none
  | (.wild, none, _) :: r, shape, count | (.var _, none, _) :: r, shape, count => dispatchShape Γ r shape count
  | (.con c _, _, _) :: r, shape, count => match Γ.ctors c with
    | none => none
    | some k => match shape with
      | none => dispatchShape Γ r (some (k.consts, k.blocks)) (count + 1)
      | some (a, b) => if a = k.consts ∧ b = k.blocks then dispatchShape Γ r shape (count + 1) else none
  | _ :: _, _, _ => none

/-- Whether two patterns could take the same value. -/
def Slot.meets (a b : Slot) : Bool := a = b ∨ a = .any ∨ b = .any
/-- The first pattern, counting from `k`, that could take what entry `sl` stands for, if it is after `i`: next_arm. -/
def nextArm (Γ : Ctx) (i : Nat) (sl : Slot) : Nat → List Pat → Option Nat
  | _, [] => none
  | k, p :: r => if k > i ∧ (armSlot Γ p).meets sl then some k else nextArm Γ i sl (k + 1) r
/-- first_arm -/
def firstArm (Γ : Ctx) (sl : Nat) : Nat → List Pat → Option Nat
  | _, [] => none
  | k, p :: r => if armSlot Γ p = .at sl ∨ armSlot Γ p = .any then some k else firstArm Γ sl (k + 1) r

/-- In a SWITCH the constructor is known already: only what is inside it is tested. -/
def subTest (Γ : Ctx) (p : Pat) (s : St) : Option (St × List Nat) :=
  match p with
  | .con _ ps => testAll Γ [] ps 0 (s, [])
  | _ => some (s, [])

/-- POP n, if there is anything to pop. -/
def popAny (n : Nat) (s : St) : St := if n > 0 then (s.emit 19).emit n else s

/-- What the arms of one SWITCH leave to be done at the end: where each arm starts; the branches that lead to a later arm (or to
Match_failure); and those that lead to the end. -/
structure Loose where
  labels : List (Nat × Nat)
  pend : List (Option Nat × Nat)
  ends : List Nat

mutual
/-- comp: `none` is an error.  `env` is what is on the stack, innermost first; "" is a temporary.  `cap` is what the
function being compiled has captured, in field order.  `t` is tail_now: the value is the function's result. -/
def comp (Γ : Ctx) (cap : List String) (t : Bool) (env : List String) (e : Expr) (s : St) : Option St :=
  match e with
  | .int n => some ((s.emit 103).emit n.toInt)
  | .bool b => some ((s.emit 103).emit (if b then 1 else 0))
  | .var x => compVar Γ cap env x s
  | .binop o a b =>
    match o with
    | .cmp .gt => do                                   -- a > b is b < a
      let s ← comp Γ cap false env a s
      let s ← comp Γ cap false ("" :: env) b (s.emit 9)
      some (s.emit 123)
    | .cmp .ge => do
      let s ← comp Γ cap false env a s
      let s ← comp Γ cap false ("" :: env) b (s.emit 9)
      some (s.emit 124)
    | o => do
      let s ← comp Γ cap false env b s
      let s ← comp Γ cap false ("" :: env) a (s.emit 9)
      some (s.emit (opcode o))
  | .ite c a b => do
    let s1 ← comp Γ cap false env c s
    let s3 ← comp Γ cap t env a (s1.br 86)
    let s4 := s3.br 84
    let s6 ← comp Γ cap t env b (s4.here.patch (s1.cp + 1) s4.cp)
    some (s6.here.patch (s3.cp + 1) s6.cp)
  | .letin x a b => do
    let s ← comp Γ cap false env a s
    let s ← comp Γ cap t (x :: env) b (s.emit 9)
    some ((s.emit 19).emit 1)
  | .while c b => do
    let s2 ← comp Γ cap false env c s.here
    let s4 ← comp Γ cap false env b (s2.br 86)
    let s5 := s4.br 84
    let s6 := (s5.patch (s4.cp + 1) s.here.cp).here.patch (s2.cp + 1) s5.cp
    some ((s6.emit 103).emit 0)
  | .for x lo hi up b => do
    let s ← comp Γ cap false env lo s
    let s ← comp Γ cap false ("" :: env) hi (s.emit 9)
    let s2 := (s.emit 9).test (if up then 124 else 126)      -- is the variable within the limit?
    let s3 := (s2.br 86).here
    let s4 ← comp Γ cap false ("" :: x :: env) b s3
    let s5 := s4.test 122                                    -- has it reached the limit?
    let s6 := s5.br 86
    let s7 := s6.bump (if up then 1 else -1)
    let s8 := s7.br 84
    let s9 := ((s8.patch (s7.cp + 1) s3.cp).here.patch (s2.cp + 1) s8.cp).here.patch (s5.cp + 1) s8.cp
    some ((((s9.emit 19).emit 2).emit 103).emit 0)
  | .field a f =>
    match Γ.fields f with
    | none => none
    | some i => do
      let s ← comp Γ cap false env a s
      some ((s.emit 71).emit i)
  | .setfield a f v =>
    match Γ.fields f with
    | none => none
    | some i => do
      let s ← comp Γ cap false env v s
      let s ← comp Γ cap false ("" :: env) a (s.emit 9)
      some ((s.emit 77).emit i)
  | .fn ps b => (compFn Γ cap env ps b s).map (·.1)
  | .app f args =>
    let n := args.length
    if n > 3 ∧ t = false then do
      -- APPLY1..3 make their own return frame; beyond that PUSH_RETADDR puts one there first: three words
      let s1 := s.br 31
      let env := "" :: "" :: "" :: env
      let s2 ← compArgs Γ cap env args s1
      let s3 ← comp Γ cap false (List.replicate n "" ++ env) f s2
      let s4 := (compCall false n 0 s3).here
      some (s4.patch (s.cp + 1) s4.cp)
    else do
      let s2 ← compArgs Γ cap env args s
      let s3 ← comp Γ cap false (List.replicate n "" ++ env) f s2
      some (compCall t n (n + env.length) s3)
  | .letrec bs b => do
    let (env2, s) := dummies bs env s
    let (made, s) ← build Γ cap env2 bs [] s
    let s ← patchAll env2 (bs.map (·.1)) made s
    let s ← comp Γ cap t env2 b s
    some ((s.emit 19).emit bs.length)
  | .tuple es => blockParts 0 (compParts Γ cap env es) s
  | .con c es => match Γ.ctors c with
    | none => none
    | some k => if k.arity = 0 then some ((s.emit 103).emit k.idx) else blockParts k.idx (compParts Γ cap env es) s
  | .record fs => do
    let ps ← inOrder (compFields Γ cap env fs) (fun _ => none) (recNames Γ fs)
    blockParts 0 ps s
  | .update a fs => do
    let names := recNames Γ fs
    if names = [] then none
    else
      let s ← comp Γ cap false env a s
      let read : String → Option Part := fun g => (stackIdx names g).map fun (i : Nat) d s => some ((((s.emit 8).emit d).emit 71).emit i)
      let ps ← inOrder (compFields Γ cap ("" :: env) fs) read names
      let s ← blockParts 0 ps (s.emit 9)
      some ((s.emit 19).emit 1)
  | .match a arms => do
    let s ← comp Γ cap false env a s
    let s := s.emit 9
    match dispatchShape Γ arms none 0 with
    | none => do
      let (s, ends) ← compChain Γ cap t ("" :: env) arms [] s
      let s := s.here
      some (((patches ends s.cp s).emit 19).emit 1)
    | some (c, b) => do
      let pats := arms.map (·.1)
      let s := switch c b s
      let base := s.cp - (c + b)
      let (s, l) ← compSwitch Γ cap t ("" :: env) pats arms 0 ⟨[], [], []⟩ s
      let s := s.here
      let failed := s.cp
      let isOpen := (List.range (c + b)).any (fun j => (firstArm Γ j 0 pats).isNone) || l.pend.any (·.1.isNone)
      let s := (if isOpen then matchFailure s else s).here
      let fin := s.cp
      let place : Option Nat → Nat := fun t => (t.bind fun t => l.labels.lookup t).getD failed
      let s := l.pend.foldl (fun s q => s.patch q.2 (place q.1)) s
      let s := fill base (fun j => place (firstArm Γ j 0 pats)) 0 (c + b) s
      let s := patches l.ends fin s
      some ((s.emit 19).emit 1)
  | .exn k => some ((s.emit 53).emit k)
  | .raise a => (comp Γ cap false env a s).map (·.emit 91)
  | .tryw a x h => do
    let s1 := s.br 89
    let s2 ← comp Γ cap false ("" :: "" :: "" :: "" :: env) a s1
    let s3 := (s2.emit 90).br 84
    let s4 := s3.here.patch (s.cp + 1) s3.cp
    if x = "_" then do
      let s5 ← comp Γ cap false env h s4
      some (s5.here.patch ((s2.emit 90).cp + 1) s5.cp)
    else do
      let s5 ← comp Γ cap false (x :: env) h (s4.emit 9)
      let s6 := (s5.emit 19).emit 1
      some (s6.here.patch ((s2.emit 90).cp + 1) s6.cp)
  | .exnIs k a => do
    let s ← comp Γ cap false env a s
    let s := if exnHasArg k then (s.emit 71).emit 0 else s
    some ((((s.emit 9).emit 53).emit k).emit 121)
  | .exnArg a => (comp Γ cap false env a s).map fun s => (s.emit 71).emit 1
  | .str v => (Γ.lits.lookup v).map fun (k : Nat) => (s.emit 53).emit k
  | .arr es => if es = [] then some (s.emit 58) else blockParts 0 (compParts Γ cap env es) s      -- ATOM0
  | .prim p es => if es.length = p.arity then primParts p (compParts Γ cap env es) s else none

/-- comp_match_chain: the arms, each after the tests of those before it. -/
def compChain (Γ : Ctx) (cap : List String) (t : Bool) (env : List String) (arms : List (Pat × Option Expr × Expr)) (ends : List Nat) (s : St) : Option (St × List Nat) :=
  match arms with
  | [] => some (matchFailure s, ends)
  | (p, none, b) :: r => do
    let (s, fails) ← compTest Γ [] p (s, [])
    let (env2, n, s) ← compBind Γ [] p (env, 0, s)
    let s ← comp Γ cap t env2 b s
    let s := popAny n s
    let ends := (s.cp + 1) :: ends
    let s := (s.br 84).here
    compChain Γ cap t env r ends (patches fails s.cp s)
  | (p, some g, b) :: r => do
    let (s, fails) ← compTest Γ [] p (s, [])
    let (env2, n, s) ← compBind Γ [] p (env, 0, s)
    let s ← comp Γ cap false env2 g s
    let gfail := s.cp + 1
    let s ← comp Γ cap t env2 b (s.br 86)
    let s := popAny n s
    let ends := (s.cp + 1) :: ends
    let s := (s.br 84).here
    -- a `when` that is false: the variables are popped and the next arm is tried
    let s := (popAny n (s.patch gfail s.cp)).here
    compChain Γ cap t env r ends (patches fails s.cp s)

/-- comp_match_switch: the arms; i is the number of the first of them, `pats` all the patterns. -/
def compSwitch (Γ : Ctx) (cap : List String) (t : Bool) (env : List String) (pats : List Pat) (arms : List (Pat × Option Expr × Expr)) (i : Nat) (l : Loose) (s : St) : Option (St × Loose) :=
  match arms with
  | [] => some (s, l)
  | (p, none, b) :: r => do
    let s := s.here
    let labels := (i, s.cp) :: l.labels
    let nxt := nextArm Γ i (armSlot Γ p) 0 pats
    let (s, fails) ← subTest Γ p s
    let (env2, n, s) ← compBind Γ [] p (env, 0, s)
    let s ← comp Γ cap t env2 b s
    let s := popAny n s
    let ends := (s.cp + 1) :: l.ends
    let s := s.br 84
    compSwitch Γ cap t env pats r (i + 1) ⟨labels, (fails.map fun a => (nxt, a)).reverse ++ l.pend, ends⟩ s
  | (p, some g, b) :: r => do
    let s := s.here
    let labels := (i, s.cp) :: l.labels
    let nxt := nextArm Γ i (armSlot Γ p) 0 pats
    let (s, fails) ← subTest Γ p s
    let (env2, n, s) ← compBind Γ [] p (env, 0, s)
    let s ← comp Γ cap false env2 g s
    let gfail := s.cp + 1
    let s ← comp Γ cap t env2 b (s.br 86)
    let s := popAny n s
    let ends := (s.cp + 1) :: l.ends
    let s := (s.br 84).here
    let s := popAny n (s.patch gfail s.cp)
    compSwitch Γ cap t env pats r (i + 1) ⟨labels, (fails.map fun a => (nxt, a)).reverse ++ (nxt, s.cp + 1) :: l.pend, ends⟩ (s.br 84)

/-- The fields of a block. -/
def compParts (Γ : Ctx) (cap env : List String) : List Expr → List Part
  | [] => []
  | e :: r => (fun i s => comp Γ cap false (List.replicate i "" ++ env) e s) :: compParts Γ cap env r
def compFields (Γ : Ctx) (cap env : List String) : List (String × Expr) → List (String × Part)
  | [] => []
  | (f, e) :: r => (f, fun i s => comp Γ cap false (List.replicate i "" ++ env) e s) :: compFields Γ cap env r

/-- The arguments, last first, each pushed. -/
def compArgs (Γ : Ctx) (cap env : List String) (args : List Expr) (s : St) : Option St :=
  match args with
  | [] => some s
  | a :: r => do
    let s ← compArgs Γ cap env r s
    let s ← comp Γ cap false (List.replicate r.length "" ++ env) a s
    some (s.emit 9)
end

/-- A function's body: RESTART and GRAB if it takes more than one argument, the body in tail position, RETURN. -/
def compBody (Γ : Ctx) (it : Item) (s : St) : Option St := do
  let n := it.ps.length
  let s := if n > 1 then s.emit 41 else s
  let s := s.here
  let s := s.patch it.pos s.cp
  let s := if n > 1 then (s.emit 42).emit (n - 1 : Nat) else s
  let s ← comp Γ it.caps true it.ps it.body s
  some ((s.emit 40).emit n)

/-- comp_pending: the bodies set aside, each where the code is up to; a body may set more aside.  (`k` bounds how many, for Lean.) -/
def compPending (Γ : Ctx) : Nat → St → Option St
  | k, s =>
    match s.pending, k with
    | [], _ => some s
    | _ :: _, 0 => none
    | it :: rest, k + 1 => do compPending Γ k (← compBody Γ it { s with pending := rest }.reset)

mutual
/-- What the parser guarantees (no empty names, a function has a parameter and a call an argument, the names of a `let rec` differ), and
the limits of the machine: fewer than 256 parameters or arguments, and closures that fit in a block. -/
def Expr.ok : Expr → Prop
  | .int _ | .bool _ => True
  | .var x => x ≠ ""
  | .binop _ a b => a.ok ∧ b.ok
  | .ite c a b => c.ok ∧ a.ok ∧ b.ok
  | .letin _ a b => a.ok ∧ b.ok
  | .while c b => c.ok ∧ b.ok
  | .for _ lo hi _ b => lo.ok ∧ hi.ok ∧ b.ok
  | .field a _ => a.ok
  | .setfield a _ v => a.ok ∧ v.ok
  | .fn ps b => b.ok ∧ 0 < ps.length ∧ ps.length < 256 ∧ (freeIn b (hideDups ps) []).length < 65000
  | .app f args => f.ok ∧ okArgs args ∧ 0 < args.length ∧ args.length < 256
  | .letrec bs b => b.ok ∧ okDefs bs ∧ (bs.map (·.1)).Nodup ∧ "" ∉ bs.map (·.1)
  | .tuple es => okArgs es ∧ es.length < 65536
  | .con _ es => okArgs es ∧ es.length < 65536
  | .record fs => okFields fs
  | .update a fs => a.ok ∧ okFields fs
  | .match a arms => a.ok ∧ okArms arms
  | .exn _ => True
  | .raise a | .exnIs _ a | .exnArg a => a.ok
  | .str _ => True
  | .arr es => okArgs es ∧ es.length < 65536
  | .prim _ es => okArgs es
  | .tryw a x h => a.ok ∧ h.ok ∧ (x = "_" → "_" ∉ freeIn h [] [])      -- `_` is no variable
def okArgs : List Expr → Prop
  | [] => True
  | a :: r => a.ok ∧ okArgs r
def okDefs : List (String × List String × Expr) → Prop
  | [] => True
  | (_, ps, b) :: r => b.ok ∧ 0 < ps.length ∧ ps.length < 256 ∧ (freeIn b (hideDups ps) []).length < 65000 ∧ okDefs r
def okFields : List (String × Expr) → Prop
  | [] => True
  | (_, e) :: r => e.ok ∧ okFields r
def okArms : List (Pat × Option Expr × Expr) → Prop
  | [] => True
  | (_, none, b) :: r => b.ok ∧ okArms r
  | (_, some g, b) :: r => g.ok ∧ b.ok ∧ okArms r
end

/-- A phrase: an expression; `let x = e`, with the slot of its global; or `let rec f = fun ps -> b and ...`, likewise
(a top-level group is compiled with every name already a global). -/
inductive Phrase
  | expr (e : Expr)
  | define (slot : Nat) (e : Expr)
  | defineRec (ds : List (Nat × List String × Expr))

def compDefs (Γ : Ctx) : List (Nat × List String × Expr) → St → Option St
  | [], s => some s
  | (k, ps, b) :: r, s => do
    let (s, _) ← compFn Γ [] [] ps b s
    compDefs Γ r ((s.emit 57).emit k)

/-- run_phrase_body -/
def compPhrase (Γ : Ctx) (k : Nat) (p : Phrase) (s : St) : Option St := do
  let s := { s with pending := [] }.reset
  let s ← match p with
    | .expr e => do
      let s ← comp Γ [] false [] e s
      some ((s.emit 40).emit 1)
    | .define slot e => do
      let s ← comp Γ [] false [] e s
      some ((((((s.emit 9).emit 57).emit slot).emit 8).emit 0).emit 40 |>.emit 2)
    | .defineRec ds => do
      let s ← compDefs Γ ds s
      some ((((s.emit 103).emit 0).emit 40).emit 1)
  compPending Γ k s

end Ml
