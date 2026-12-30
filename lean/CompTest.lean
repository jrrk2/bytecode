import Compiler.Emit
/- Reads what comptest.ml printed, compiles each expression with the Lean transcription, and compares the code. -/
open Ml Vm

def opNames : List (String × Op2) :=
  [("+", .arith .add), ("-", .arith .sub), ("*", .arith .mul), ("/", .arith .div), ("mod", .arith .mod), ("land", .arith .and),
   ("lor", .arith .or), ("lxor", .arith .xor), ("lsl", .arith .lsl), ("lsr", .arith .lsr), ("=", .cmp .eq), ("<>", .cmp .neq),
   ("<", .cmp .lt), ("<=", .cmp .le), (">", .cmp .gt), (">=", .cmp .ge)]

def primNames : List (String × Prim) := [("strlen", .strlen), ("strget", .strget), ("streq", .streq), ("arrlen", .arrlen), ("arrget", .arrget), ("arrset", .arrset), ("make", .make), ("create", .create), ("bget", .bget), ("bset", .bset), ("same", .same)]
def bytes (n : Nat) (r : List String) : List (BitVec 8) × List String := ((r.take n).map fun b => BitVec.ofNat 8 b.toNat!, r.drop n)
partial def parseLits : Nat → List String → List (List (BitVec 8) × Nat) × List String
  | n + 1, k :: l :: r => let (s, r) := bytes l.toNat! r; let (t, r) := parseLits n r; ((s, k.toNat!) :: t, r)
  | _, r => ([], r)

mutual
partial def parse : List String → Option (Expr × List String)
  | "I" :: n :: r => some (.int (BitVec.ofInt 31 n.toInt!), r)
  | "T" :: r => some (.bool true, r)
  | "N" :: r => some (.bool false, r)
  | "V" :: x :: r => some (.var x, r)
  | "O" :: o :: r => do let (a, r) ← parse r; let (b, r) ← parse r; some (.binop (← opNames.lookup o) a b, r)
  | "?" :: r => do let (c, r) ← parse r; let (a, r) ← parse r; let (b, r) ← parse r; some (.ite c a b, r)
  | "L" :: x :: r => do let (a, r) ← parse r; let (b, r) ← parse r; some (.letin x a b, r)
  | "W" :: r => do let (a, r) ← parse r; let (b, r) ← parse r; some (.while a b, r)
  | "U" :: x :: r => do let (a, r) ← parse r; let (b, r) ← parse r; let (c, r) ← parse r; some (.for x a b true c, r)
  | "D" :: x :: r => do let (a, r) ← parse r; let (b, r) ← parse r; let (c, r) ← parse r; some (.for x a b false c, r)
  | "G" :: f :: r => do let (a, r) ← parse r; some (.field a f, r)
  | "S" :: f :: r => do let (a, r) ← parse r; let (b, r) ← parse r; some (.setfield a f b, r)
  | "P" :: n :: r => do
    let n := n.toNat!; let (b, r') ← parse (r.drop n); some (.fn (r.take n) b, r')
  | "A" :: n :: r => do let (f, r) ← parse r; let (l, r) ← parseL n.toNat! r; some (.app f l, r)
  | "TU" :: n :: r => do let (l, r) ← parseL n.toNat! r; some (.tuple l, r)
  | "C" :: c :: n :: r => do let (l, r) ← parseL n.toNat! r; some (.con c l, r)
  | "RE" :: n :: r => do let (l, r) ← parseF n.toNat! r; some (.record l, r)
  | "WI" :: r => do
    let (a, r) ← parse r
    match r with | n :: r => do let (l, r) ← parseF n.toNat! r; some (.update a l, r) | [] => none
  | "M" :: r => do
    let (a, r) ← parse r
    match r with | n :: r => do let (l, r) ← parseArms n.toNat! r; some (.match a l, r) | [] => none
  | "ST" :: n :: r => some (.str (bytes n.toNat! r).1, (bytes n.toNat! r).2)
  | "AL" :: n :: r => do let (l, r) ← parseL n.toNat! r; some (.arr l, r)
  | "PM" :: p :: n :: r => do let (l, r) ← parseL n.toNat! r; some (.prim (← primNames.lookup p) l, r)
  | "X" :: k :: r => some (.exn k.toNat!, r)
  | "RA" :: r => do let (a, r) ← parse r; some (.raise a, r)
  | "TR" :: x :: r => do let (a, r) ← parse r; let (h, r) ← parse r; some (.tryw a x h, r)
  | "XI" :: k :: r => do let (a, r) ← parse r; some (.exnIs k.toNat! a, r)
  | "XA" :: r => do let (a, r) ← parse r; some (.exnArg a, r)
  | "R" :: n :: r => do let (l, r) ← parseD n.toNat! r; let (b, r) ← parse r; some (.letrec l b, r)
  | _ => none
partial def parseL : Nat → List String → Option (List Expr × List String)
  | 0, r => some ([], r)
  | n + 1, r => do let (a, r) ← parse r; let (l, r) ← parseL n r; some (a :: l, r)
partial def parseF : Nat → List String → Option (List (String × Expr) × List String)
  | n + 1, f :: r => do let (a, r) ← parse r; let (l, r) ← parseF n r; some ((f, a) :: l, r)
  | _, r => some ([], r)
partial def parseArms : Nat → List String → Option (List (Pat × Option Expr × Expr) × List String)
  | 0, r => some ([], r)
  | n + 1, r => do
    let (p, r) ← parseP r
    match r with
    | "1" :: r => do let (g, r) ← parse r; let (b, r) ← parse r; let (l, r) ← parseArms n r; some ((p, some g, b) :: l, r)
    | "0" :: r => do let (b, r) ← parse r; let (l, r) ← parseArms n r; some ((p, none, b) :: l, r)
    | _ => none
partial def parseP : List String → Option (Pat × List String)
  | "_" :: r => some (.wild, r)
  | "PV" :: x :: r => some (.var x, r)
  | "PI" :: n :: r => some (.int (BitVec.ofInt 31 n.toInt!), r)
  | "PB" :: b :: r => some (.bool (b = "1"), r)
  | "PT" :: n :: r => do let (l, r) ← parsePs n.toNat! r; some (.tuple l, r)
  | "PC" :: c :: n :: r => do let (l, r) ← parsePs n.toNat! r; some (.con c l, r)
  | "PR" :: n :: r => do let (l, r) ← parseFs n.toNat! r; some (.recd l, r)
  | _ => none
partial def parsePs : Nat → List String → Option (List Pat × List String)
  | 0, r => some ([], r)
  | n + 1, r => do let (a, r) ← parseP r; let (l, r) ← parsePs n r; some (a :: l, r)
partial def parseFs : Nat → List String → Option (List (String × Pat) × List String)
  | n + 1, f :: r => do let (a, r) ← parseP r; let (l, r) ← parseFs n r; some ((f, a) :: l, r)
  | _, r => some ([], r)
partial def parseD : Nat → List String → Option (List (String × List String × Expr) × List String)
  | 0, r => some ([], r)
  | n + 1, x :: r => do
    let (a, r) ← parse r; let (l, r) ← parseD n r
    match a with | .fn ps b => some ((x, ps, b) :: l, r) | _ => none
  | _, _ => none
end

/-- The types: each a list of its constructors, with how many arguments they take. -/
def types : List (List (String × Nat)) :=
  [[("A", 0), ("B", 1), ("C", 2), ("D", 0), ("E", 3)], [("[]", 0), ("::", 2)], [("None", 0), ("Some", 1)],
   [("U0", 0), ("U1", 0), ("U2", 0), ("U3", 0), ("U4", 0), ("U5", 0), ("U6", 1)], [("V0", 1), ("V1", 1), ("V2", 2), ("V3", 1), ("V4", 5), ("V5", 1), ("V6", 1)]]
/-- What comp.ml's ctor_layout says of `c`. -/
def layout (types : List (List (String × Nat))) (c : String) : Option Ctor := do
  let t ← types.find? (·.any (·.1 = c))
  let arity ← t.lookup c
  let kind := t.filter fun d => decide (d.2 = 0) = decide (arity = 0)
  let idx := kind.findIdx (·.1 = c); let consts := (t.filter (·.2 = 0)).length; let blocks := (t.filter (·.2 ≠ 0)).length
  if h : (consts < 65536 ∧ blocks ≤ 246) ∧ (if arity = 0 then idx < consts else idx < blocks) then some ⟨consts, blocks, arity, idx, h.1, h.2⟩ else none
def recs (f : String) : List String :=
  if f ∈ ["f0", "f1", "f2", "f3", "f4", "f5"] then ["f0", "f1", "f2", "f3", "f4", "f5"] else if f ∈ ["u", "w"] then ["u", "w"] else if f = "contents" then ["contents"] else []
theorem recs_small (f : String) : (recs f).length < 65536 := by unfold recs; repeat' split
                                                                all_goals decide

def ctx : Ctx := { globals := [("g1", 2049), ("a", 7), ("g0", 2048)], recs, small := recs_small, ctors := layout types, lits := [] }

def tryLine (l : String) : Option (Bool × Nat × Bool) := do
  let (lits, toks) ← match l.splitOn " " with
    | "LT" :: n :: r => some (parseLits n.toNat! r)
    | _ => none
  let ctx := { ctx with lits }
  let isRec := toks.head? = some "Q"
  let (es, r) ← if isRec then parseL 2 (toks.drop 1) else do let (e, r) ← parse toks; some ([e], r)
  match r with
  | slot :: start :: ":" :: words =>
    let cp := start.toNat!
    let st : St := { code := fun _ => 0, cp, last := none, op := 0, pend := 0, nth := 0, prev := none, prevOp := 0, barrier := none, retAdd := 0, pending := [] }
    let p : Phrase ← match es with
      | [.fn p1 b1, .fn p2 b2] => some (.defineRec [(slot.toNat!, p1, b1), (slot.toNat! + 1, p2, b2)])
      | [e] => some (if slot = "-1" then .expr e else .define slot.toNat! e)
      | _ => none
    let Γ := if isRec then { ctx with globals := ("g", slot.toNat! + 1) :: ("f", slot.toNat!) :: ctx.globals } else ctx
    let mine := match compPhrase Γ 10000 p st with
      | none => ["none"]
      | some s => (List.range (s.cp - cp)).map fun i => toString (BitVec.ofInt 32 (s.code (cp + i))).toNat
    some (mine = words, words.length, mine ≠ ["none"])
  | _ => none

/-- The string literals among the tokens. -/
partial def literals : List String → List (List (BitVec 8))
  | "ST" :: n :: r => let (s, r) := bytes n.toNat! r; s :: literals r
  | _ :: r => literals r
  | [] => []

/-- `eval` mode, for semtest.py: the literals are in the globals from 100 up, and there are the globals k0 = 5, q0 = true and the references ra = 3, rb = -4. -/
def evalTypes : List (List (String × Nat)) :=
  [[("A", 0), ("B", 1), ("C", 2), ("D", 0), ("E", 3)], [("[]", 0), ("::", 2)], [("None", 0), ("Some", 1)],
   [("V0", 1), ("V1", 1), ("V2", 2), ("V3", 1), ("V4", 5), ("V5", 1), ("V6", 1)]]
def evalLine (l : String) : String := Id.run do
  let texts := (literals (l.splitOn " ")).toArray
  let Γ : Ctx := { globals := [("k0", 0), ("q0", 1), ("ra", 2), ("rb", 3)], recs, small := recs_small, ctors := layout evalTypes, lits := texts.toList.zipIdx 100 }
  let γ : Nat → Option Val := fun k => match k with | 0 => some (.int 5) | 1 => some (.bool true) | 2 => some (.ref 0) | 3 => some (.ref 1) | k => (texts[k - 100]?).map .str
  let μ : Store := { globs := γ, cells := fun l i => if i = 0 ∧ l < 2 then some (.int (if l = 0 then 3 else -4)) else none, next := 2 }
  let sh : Val → String := fun v => match v with | .int n => toString n.toInt | .bool b => toString b | _ => "other"
  match parse (l.splitOn " ") with
  | none => "cannot read"
  | some (e, _) => match eval Γ 300 e [] μ with
    | .val v μ => s!"{sh v} {((μ.cells 0 0).map sh).getD "?"} {((μ.cells 1 0).map sh).getD "?"}"
    | .raised (.exn k) μ | .raised (.block 0 (.exn k :: _)) μ =>
      s!"exception {k} {((μ.cells 0 0).map sh).getD "?"} {((μ.cells 1 0).map sh).getD "?"}"
    | .raised _ _ => "exception ?"
    | .timeout => "timeout"
    | .wrong => "wrong"

def main (args : List String) : IO UInt32 := do
  if args[0]! = "eval" then
    for l in (← IO.FS.lines args[1]!) do IO.println (evalLine l)
    return 0
  let h ← IO.FS.Handle.mk args[0]! .read
  let mut n := 0; let mut ok := 0; let mut bad := 0; let mut words := 0
  repeat
    let l := (← h.getLine)
    if l.isEmpty then break
    let l := l.trimAsciiEnd.toString
    n := n + 1
    match tryLine l with
    | none => IO.println s!"cannot read: {l}"; bad := bad + 1
    | some (true, k, c) => if c then { ok := ok + 1; words := words + k }
    | some (false, _, _) => bad := bad + 1; if bad < 5 then IO.println s!"different: {l}"
  IO.println s!"{n} phrases: {ok} compiled to the same {words} words, {n - ok - bad} refused by both, {bad} different"
  return if bad = 0 then 0 else 1
