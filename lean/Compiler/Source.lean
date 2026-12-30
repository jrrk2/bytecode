import VmProof.Spec
/-
The language of io/comp.ml, steps 1 to 5: integers, booleans, variables, `let`, `if` (and so && and ||), `;`,
`while`, `for`, functions, calls with any number of arguments, `let rec ... and ...`, tuples, constructors, records,
references, `match`, `try`, handlers and `raise`, for OCaml's predefined exceptions (the only ones in comp.ml), arrays and strings.  What programs MEAN: read this file, the theorems are only as good as it is.

As in comp.ml, there is no unit value: () is the integer 0, and that is what a loop and an assignment return.
Ints have 31 bits.  Names are resolved as comp.ml resolves them: the innermost local, then the latest global.
-/
namespace Ml
open Vm (Bin Cmp)

/-- comp.ml's `Binop`.  `asr` and floats are not covered. -/
inductive Op2
  | arith (b : Bin)
  | cmp (c : Cmp)
  deriving DecidableEq, Repr

/-- The C primitives for strings and arrays that comp.ml's `external` knows (prim_table), String.length, s.[i],
string_equal, Array.length, Array.get, Array.set and Array.make; create_bytes, and bytes_get and bytes_set (%bytes_unsafe_get, %bytes_unsafe_set: the machine checks the index of these too);
and `same`, which is bytes_to_string and every other name for %bytes_to_string and %identity, such as char_of_int.  comp.ml's `Prim`; a primitive used as a value is `fn ps (prim p ps)`. -/
inductive Prim
  | strlen | strget | streq | arrlen | arrget | arrset | make | create | bget | bset | same
  deriving DecidableEq, Repr
def Prim.arity : Prim → Nat
  | .strlen | .arrlen | .create | .same => 1
  | .strget | .streq | .arrget | .make | .bget => 2
  | .arrset | .bset => 3

/-- Patterns.  `x :: r` is the constructor `::`, and `[]` is one too. -/
inductive Pat
  | wild
  | var (x : String)
  | int (n : BitVec 31)
  | bool (b : Bool)
  | tuple (ps : List Pat)
  | con (c : String) (ps : List Pat)
  | recd (fs : List (String × Pat))          -- { f = p; ... }: some of the fields

inductive Expr
  | int (n : BitVec 31)
  | bool (b : Bool)
  | var (x : String)
  | binop (o : Op2) (a b : Expr)
  | ite (c a b : Expr)
  | letin (x : String) (a b : Expr)          -- also `a; b`, which is `let _ = a in b`
  | while (c b : Expr)
  | for (x : String) (lo hi : Expr) (up : Bool) (b : Expr)
  | field (a : Expr) (f : String)            -- !r is r.contents
  | setfield (a : Expr) (f : String) (v : Expr)   -- a.f <- v, and r := v is r.contents <- v
  | fn (ps : List String) (b : Expr)         -- fun p1 p2 ... -> b: as many parameters as there are together
  | app (f : Expr) (args : List Expr)        -- f a1 a2 ...: as many arguments as there are together
  | letrec (bs : List (String × List String × Expr)) (b : Expr)   -- let rec f = fun ps -> e and ... in b
  | tuple (es : List Expr)
  | con (c : String) (es : List Expr)        -- None, Some e, [], a :: b
  | record (fs : List (String × Expr))       -- { f = e; ... }, and ref e is { contents = e }
  | update (a : Expr) (fs : List (String × Expr))   -- { a with f = e; ... }
  | «match» (a : Expr) (arms : List (Pat × Option Expr × Expr))   -- match a with p when g -> b | ...
  | exn (k : Nat)                            -- a predefined exception, by its number.  Not_found is `exn 6`; Failure s is `tuple [exn 2, s]`: a block of the two
  | raise (a : Expr)
  | tryw (a : Expr) (x : String) (h : Expr)  -- try a with x -> h; the parser makes x "_exn", and of a list of handlers h, with `ite`, `exnIs`, `exnArg`,
                                             -- and at the end `raise _exn`
  | exnIs (k : Nat) (a : Expr)               -- whether `a` is exception `k`, with its argument if it has one
  | exnArg (a : Expr)                        -- its argument
  | str (s : List (BitVec 8))                -- a string literal
  | arr (es : List Expr)                     -- [| a; b; ... |]
  | prim (p : Prim) (es : List Expr)         -- a primitive with all its arguments

/-- The predefined exceptions, numbered as OCaml's runtime does (exn_slot): 0 Out_of_memory, 1 Sys_error, 2 Failure, 3 Invalid_argument, 4 End_of_file,
5 Division_by_zero, 6 Not_found, 7 Match_failure, 8 Stack_overflow, 9 Sys_blocked_io, 10 Assert_failure, 11 Undefined_recursive_module.
These have an argument (exn_has_arg): -/
def exnHasArg (k : Nat) : Bool := k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 7 ∨ k = 10

/-- What there is to know of a constructor `c`: how many constant constructors its type has, and how many with arguments; how many
arguments `c` takes; and its number among those of its own kind.  The limits are the machine's (and OCaml's). -/
structure Ctor where
  consts : Nat
  blocks : Nat
  arity : Nat
  idx : Nat
  small : consts < 65536 ∧ blocks ≤ 246
  mine : if arity = 0 then idx < consts else idx < blocks

/-- What is fixed when a piece of code is compiled: the session's globals; for each field, the names of all the fields of its record, in
order; and the constructors. -/
structure Ctx where
  globals : List (String × Nat)              -- name and slot, latest first
  recs : String → List String
  small : ∀ f, (recs f).length < 65536
  ctors : String → Option Ctor
  lits : List (List (BitVec 8) × Nat)        -- the string literals of the session so far, each with the global that holds it

/-- Where `x` is first in a list: stack_idx, field_index. -/
def stackIdx : List String → String → Option Nat
  | [], _ => none
  | n :: r, x => if n = x then some 0 else (stackIdx r x).map (· + 1)
/-- The number of a field in its record. -/
def Ctx.fields (Γ : Ctx) (f : String) : Option Nat := stackIdx (Γ.recs f) f

/-- `clo` is a function: where it was compiled, its parameters and body, the locals it was made with, and the group
of the `let rec` that made it ([] if none did), whose names its body sees too.
`pap` is one that has been given fewer arguments than it takes.
A constant constructor is its number, an `int`: that is what = and < compare.  `block` is a constructor with its arguments, or a tuple (number 0). -/
inductive Val
  | int (n : BitVec 31)
  | bool (b : Bool)
  | ref (l : Nat)                            -- a record or a reference, by its name in the store
  | clo (Γ : Ctx) (ps : List String) (b : Expr) (ρ : List (String × Val)) (grp : List (String × List String × Expr))
  | pap (Γ : Ctx) (ps : List String) (b : Expr) (ρ : List (String × Val)) (grp : List (String × List String × Expr)) (args : List Val)
  | block (t : Nat) (vs : List Val)
  | str (s : List (BitVec 8))                -- a string that nothing can change: a literal, or the machine's own
  | arr (l n : Nat)                          -- an array, by its name in the store, and its length
  | bytes (l n : Nat)                        -- `bytes`, by its name in the store, and its length: element i is character i, an int from 0 to 255.  What bytes_to_string
                                             -- makes of it is the same thing: if the bytes change later, so does the string (in OCaml's Bytes.unsafe_to_string too)
  | exn (k : Nat)                            -- a predefined exception; one with an argument is block 0 [exn k, argument]

abbrev Locals := List (String × Val)

/-- What can change: field number `i` of record `l`, or element `i` of array `l`, or character `i` of the bytes `l`; and the slots of the globals.  They are made with the names 0, 1, 2, ... -/
structure Store where
  cells : Nat → Nat → Option Val
  globs : Nat → Option Val
  next : Nat
def Store.set (μ : Store) (l i : Nat) (v : Val) : Store := { μ with cells := fun l' i' => if l' = l ∧ i' = i then some v else μ.cells l' i' }

/-- A new record or array. -/
def Store.new (μ : Store) (vs : List Val) : Store := { μ with cells := fun l i => if l = μ.next then vs[i]? else μ.cells l i, next := μ.next + 1 }

inductive Res
  | val (v : Val) (μ : Store)
  | raised (v : Val) (μ : Store)             -- exception `v` is raised
  | timeout                                  -- it is still running after `n` turns of a loop, or `n` calls deep
  | wrong                                    -- the type checker refuses it, or OCaml does not define it (1 lsl 40)

/-- Division_by_zero, raised by the machine; and Match_failure, as comp.ml raises it: with 0, not the place in the source. -/
def Val.divZero : Val := .exn 5
def Val.noMatch : Val := .block 0 [.exn 7, .int 0]
/-- Invalid_argument "index out of bounds", raised by the machine for an index outside an array or a string; and for a length that Array.make cannot do,
where OCaml's message is "Array.make". -/
def boundMsg : List (BitVec 8) := "index out of bounds".toList.map fun c => BitVec.ofNat 8 c.toNat
def Val.badIndex : Val := .block 0 [.exn 3, .str boundMsg]

def Res.bind (r : Res) (f : Val → Store → Res) : Res :=
  match r with
  | .val v μ => f v μ
  | r => r

def binop (o : Op2) (a b : Val) (μ : Store) : Res :=
  match o, a, b with
  | .arith o, .int x, .int y =>
    if (o = .div ∨ o = .mod) ∧ y = 0 then .raised .divZero μ
    else match o.eval x y with
      | some r => .val (.int r) μ
      | none => .wrong
  | .cmp c, .int x, .int y => .val (.bool (c.eval x y)) μ
  | .cmp c, .bool x, .bool y => .val (.bool (c.eval (if x then 1 else 0) (if y then 1 else 0))) μ
  | _, _, _ => .wrong                        -- = on records, arrays and strings compares addresses in comp.ml: not specified

/-- `while c do b done`, at most `n` turns. -/
def loop (c b : Store → Res) : Nat → Store → Res
  | 0, _ => .timeout
  | n + 1, μ => (c μ).bind fun v μ =>
    match v with
    | .bool true => (b μ).bind fun _ μ => loop c b n μ
    | .bool false => .val (.int 0) μ
    | _ => .wrong

/-- The body for i, then for the `k` values after it. -/
def turns (b : BitVec 31 → Store → Res) (up : Bool) : Nat → BitVec 31 → Store → Res
  | 0, i, μ => (b i μ).bind fun _ μ => .val (.int 0) μ
  | k + 1, i, μ => (b i μ).bind fun _ μ => turns b up k (if up then i + 1 else i - 1) μ

def forLoop (b : BitVec 31 → Store → Res) (up : Bool) (lo hi : BitVec 31) (μ : Store) : Res :=
  if up then if lo.toInt ≤ hi.toInt then turns b up (hi.toInt - lo.toInt).toNat lo μ else .val (.int 0) μ
  else if lo.toInt ≥ hi.toInt then turns b up (lo.toInt - hi.toInt).toNat lo μ else .val (.int 0) μ

/-- The functions of a `let rec`, by name; each sees them all. -/
def group (Γ : Ctx) (ρ : Locals) (grp : List (String × List String × Expr)) : Locals := grp.map fun d => (d.1, .clo Γ d.2.1 d.2.2 ρ grp)

/-- What a function's body sees: its parameters (of two with the same name, the later), its group, and where it was made. -/
def inside (Γ : Ctx) (ps : List String) (ρ : Locals) (grp : List (String × List String × Expr)) (args : List Val) : Locals :=
  (ps.zip args).reverse ++ (group Γ ρ grp ++ ρ)

/-! ### Patterns -/

/-- Field `i` of a value. -/
def Val.sub (μ : Store) : Val → Nat → Option Val
  | .block _ vs, i => vs[i]?
  | .ref l, i => μ.cells l i
  | _, _ => none

mutual
/-- Match `v` with a pattern: `none` if the types do not fit; `some none` if it does not match; else the names it gives, latest first. -/
def Pat.fit (Γ : Ctx) (μ : Store) : Pat → Val → Option (Option Locals)
  | .wild, _ => some (some [])
  | .var x, v => some (some [(x, v)])
  | .int n, .int k => some (if k = n then some [] else none)
  | .bool b, .bool c => some (if c = b then some [] else none)
  | .tuple ps, .block 0 vs => if ps.length = vs.length then fitAll Γ μ ps (.block 0 vs) 0 else none
  | .con c ps, v => match Γ.ctors c with
    | none => none
    | some k => match v with
      | .int x => if x.toNat < k.consts then
          if k.arity = 0 ∧ x.toNat = k.idx then if ps.length = 0 then some (some []) else none else some none
        else none
      | .block t vs => if t < k.blocks then
          if k.arity ≠ 0 ∧ t = k.idx then if ps.length = vs.length then fitAll Γ μ ps (.block t vs) 0 else none else some none
        else none
      | _ => none
  | .recd fs, .ref l => fitRec Γ μ fs (.ref l)
  | _, _ => none
/-- The patterns for fields i, i + 1, ...: from the left, and no further than the first that does not match. -/
def fitAll (Γ : Ctx) (μ : Store) : List Pat → Val → Nat → Option (Option Locals)
  | [], _, _ => some (some [])
  | p :: r, v, i => match v.sub μ i with
    | none => none
    | some w => match p.fit Γ μ w with
      | none => none
      | some none => some none
      | some (some b) => match fitAll Γ μ r v (i + 1) with
        | none => none
        | some none => some none
        | some (some b') => some (some (b' ++ b))
def fitRec (Γ : Ctx) (μ : Store) : List (String × Pat) → Val → Option (Option Locals)
  | [], _ => some (some [])
  | (f, p) :: r, v => match (Γ.fields f).bind (v.sub μ) with
    | none => none
    | some w => match p.fit Γ μ w with
      | none => none
      | some none => some none
      | some (some b) => match fitRec Γ μ r v with
        | none => none
        | some none => some none
        | some (some b') => some (some (b' ++ b))
end

/-- Whether `v` can be of the type that a constructor pattern `p` says: the type checker sees to it. -/
def Pat.typed (Γ : Ctx) (v : Val) : Pat → Bool
  | .con c _ => match Γ.ctors c, v with
    | some k, .int x => x.toNat < k.consts
    | some k, .block t _ => t < k.blocks
    | _, _ => false
  | _ => true

/-- Expressions to be evaluated, last first; then `k` with their values, in order. -/
def evalParts : List (Store → Res) → Store → (List Val → Store → Res) → Res
  | [], μ, k => k [] μ
  | p :: r, μ, k => evalParts r μ fun vs μ => (p μ).bind fun v μ => k (v :: vs) μ

/-- For each name, what the first expression with that name does; a name without one does `d`. -/
def inOrder {α : Type} (fs : List (String × α)) (d : String → Option α) (names : List String) : Option (List α) :=
  names.mapM fun f => match fs.lookup f with
    | some x => some x
    | none => d f

/-- The type of a record is known by its first field. -/
def recNames {α : Type} (Γ : Ctx) : List (String × α) → List String
  | (f, _) :: _ => Γ.recs f
  | [] => []

/-- `v` is an exception; is it exception `k`?  (`none`: it is none, and the type checker has seen to it.) -/
def Val.isExn (k : Nat) : Val → Option Bool
  | .exn j => some (!exnHasArg k && j = k)
  | .block 0 (.exn j :: _ :: _) => some (exnHasArg k && j = k)
  | _ => none

/-- `try ... with x -> h`: what `h` sees. -/
def Locals.caught (ρ : Locals) (x : String) (v : Val) : Locals := if x = "_" then ρ else (x, v) :: ρ

def readField (l i : Nat) (μ : Store) : Res :=
  match μ.cells l i with
  | some v => .val v μ
  | none => .wrong

/-- The characters of a string, or of bytes. -/
def Val.text (μ : Store) : Val → Option (List (BitVec 8))
  | .str s => some s
  | .bytes l n => (List.range n).mapM fun i => match μ.cells l i with
    | some (.int c) => some (c.setWidth 8)
    | _ => none
  | _ => none

/-- What the primitives do.  The type checker sees to the arguments; an index or a length that is negative is, as an unsigned number, too big. -/
def prim (p : Prim) (vs : List Val) (μ : Store) : Res :=
  match p, vs with
  | .strlen, [v] => match v.text μ with
    | some s => .val (.int (BitVec.ofNat 31 s.length)) μ
    | none => .wrong
  | .strget, [v, .int i] => match v.text μ with
    | some s => match s[i.toNat]? with
      | some c => .val (.int (c.setWidth 31)) μ
      | none => .raised .badIndex μ
    | none => .wrong
  | .streq, [v, w] => match v.text μ, w.text μ with
    | some s, some t => .val (.bool (s = t)) μ
    | _, _ => .wrong
  | .arrlen, [.arr _ n] => .val (.int (BitVec.ofNat 31 n)) μ
  | .arrget, [.arr l n, .int i] => if i.toNat < n then readField l i.toNat μ else .raised .badIndex μ
  | .arrset, [.arr l n, .int i, v] =>
    if i.toNat < n then if (μ.cells l i.toNat).isSome then .val (.int 0) (μ.set l i.toNat v) else .wrong
    else .raised .badIndex μ
  | .make, [.int n, v] =>
    if n.toNat < 65536 then .val (.arr μ.next n.toNat) (μ.new (List.replicate n.toNat v)) else .raised .badIndex μ
  -- all zero; OCaml leaves the contents open, and its message for a length that cannot be done is "Bytes.create"
  | .create, [.int n] =>
    if n.toNat < 262140 then .val (.bytes μ.next n.toNat) (μ.new (List.replicate n.toNat (.int 0))) else .raised .badIndex μ
  -- OCaml leaves these undefined outside the string; this machine checks them like the rest
  | .bget, [v, .int i] => match v.text μ with
    | some s => match s[i.toNat]? with
      | some c => .val (.int (c.setWidth 31)) μ
      | none => .raised .badIndex μ
    | none => .wrong
  | .bset, [.bytes l n, .int i, .int c] => if i.toNat < n then .val (.int 0) (μ.set l i.toNat (.int ((c.setWidth 8).setWidth 31))) else .raised .badIndex μ
  | .same, [v] => .val v μ
  | _, _ => .wrong

/-- A new record, given what computes each of its fields. -/
def newRecord : Option (List (Store → Res)) → Store → Res
  | none, _ | some [], _ => .wrong
  | some ps, μ => evalParts ps μ fun vs μ => .val (.ref μ.next) (μ.new vs)

mutual
/-- `n` bounds the turns of each `while`; `ap` applies a function; `ρ` is the locals, innermost first. -/
def evalE (ap : Val → List Val → Store → Res) (n : Nat) (Γ : Ctx) : Expr → Locals → Store → Res
  | .int k, _, μ => .val (.int k) μ
  | .bool b, _, μ => .val (.bool b) μ
  | .var x, ρ, μ =>
    match ρ.lookup x with
    | some v => .val v μ
    | none => match Γ.globals.lookup x with
      | some k => match μ.globs k with
        | some v => .val v μ
        | none => .wrong
      | none => .wrong
  -- The right operand is evaluated first, as ocamlc does; for > and >= comp.ml does the left one first.
  -- (OCaml leaves the order open.)
  | .binop o a b, ρ, μ =>
    if o = .cmp .gt ∨ o = .cmp .ge then
      (evalE ap n Γ a ρ μ).bind fun va μ => (evalE ap n Γ b ρ μ).bind fun vb μ => binop o va vb μ
    else
      (evalE ap n Γ b ρ μ).bind fun vb μ => (evalE ap n Γ a ρ μ).bind fun va μ => binop o va vb μ
  | .ite c a b, ρ, μ => (evalE ap n Γ c ρ μ).bind fun v μ =>
    match v with
    | .bool true => evalE ap n Γ a ρ μ
    | .bool false => evalE ap n Γ b ρ μ
    | _ => .wrong
  | .letin x a b, ρ, μ => (evalE ap n Γ a ρ μ).bind fun v μ => evalE ap n Γ b ((x, v) :: ρ) μ
  | .while c b, ρ, μ => loop (evalE ap n Γ c ρ) (evalE ap n Γ b ρ) n μ
  | .for x lo hi up b, ρ, μ => (evalE ap n Γ lo ρ μ).bind fun l μ =>
    (evalE ap n Γ hi ρ μ).bind fun h μ =>                    -- x is not in scope in the limit
      match l, h with
      | .int l, .int h => forLoop (fun i => evalE ap n Γ b ((x, .int i) :: ρ)) up l h μ
      | _, _ => .wrong
  | .field a f, ρ, μ => (evalE ap n Γ a ρ μ).bind fun v μ =>
    match v, Γ.fields f with
    | .ref l, some i => match μ.cells l i with
      | some v => .val v μ
      | none => .wrong
    | _, _ => .wrong
  | .setfield a f e, ρ, μ => (evalE ap n Γ e ρ μ).bind fun v μ => (evalE ap n Γ a ρ μ).bind fun r μ =>
    match r, Γ.fields f with
    | .ref l, some i => if (μ.cells l i).isSome then .val (.int 0) (μ.set l i v) else .wrong
    | _, _ => .wrong
  | .fn ps b, ρ, μ => .val (.clo Γ ps b ρ []) μ
  -- the last argument first, the function last, as ocamlc does
  | .app f args, ρ, μ => evalArgs ap n Γ args ρ μ fun vs μ => (evalE ap n Γ f ρ μ).bind fun v μ => ap v vs μ
  | .letrec bs b, ρ, μ => evalE ap n Γ b (group Γ ρ bs ++ ρ) μ
  | .tuple es, ρ, μ => if es = [] then .wrong else evalArgs ap n Γ es ρ μ fun vs μ => .val (.block 0 vs) μ
  | .con c es, ρ, μ => match Γ.ctors c with
    | none => .wrong
    | some k => if es.length ≠ k.arity then .wrong
      else if k.arity = 0 then .val (.int (BitVec.ofNat 31 k.idx)) μ
      else evalArgs ap n Γ es ρ μ fun vs μ => .val (.block k.idx vs) μ
  -- the fields in the order of the type declaration, last first, as ocamlc does
  | .record fs, ρ, μ => newRecord (inOrder (evalFields ap n Γ fs ρ) (fun _ => none) (recNames Γ fs)) μ
  -- a field that is not given is read when its turn comes
  | .update a fs, ρ, μ => (evalE ap n Γ a ρ μ).bind fun v μ =>
    match v with
    | .ref l => newRecord (inOrder (evalFields ap n Γ fs ρ) (fun g => (stackIdx (recNames Γ fs) g).map fun i μ => readField l i μ) (recNames Γ fs)) μ
    | _ => .wrong
  | .match a arms, ρ, μ => (evalE ap n Γ a ρ μ).bind fun v μ =>
    if arms.all fun a => a.1.typed Γ v then evalArms ap n Γ arms v ρ μ else .wrong
  | .exn k, _, μ => if k < 12 then .val (.exn k) μ else .wrong
  | .raise a, ρ, μ => (evalE ap n Γ a ρ μ).bind fun v μ => if (v.isExn 0).isSome then .raised v μ else .wrong
  | .tryw a x h, ρ, μ => match evalE ap n Γ a ρ μ with
    | .raised v μ => evalE ap n Γ h (Locals.caught ρ x v) μ
    | r => r
  | .exnIs k a, ρ, μ => (evalE ap n Γ a ρ μ).bind fun v μ => match v.isExn k with
    | some b => if k < 12 then .val (.bool b) μ else .wrong
    | none => .wrong
  | .exnArg a, ρ, μ => (evalE ap n Γ a ρ μ).bind fun v μ => match v with
    | .block 0 (.exn _ :: w :: _) => .val w μ
    | _ => .wrong
  -- the literal has a global of its own, where it was put before the phrase was compiled (install_literal)
  | .str s, _, μ => match (Γ.lits.lookup s).bind μ.globs with
    | some (.str s') => if s' = s then .val (.str s) μ else .wrong
    | _ => .wrong
  | .arr es, ρ, μ => evalArgs ap n Γ es ρ μ fun vs μ => .val (.arr μ.next vs.length) (μ.new vs)
  | .prim p es, ρ, μ => evalArgs ap n Γ es ρ μ fun vs μ => Ml.prim p vs μ

/-- The arguments, last first; then `k` with their values, in order. -/
def evalArgs (ap : Val → List Val → Store → Res) (n : Nat) (Γ : Ctx) : List Expr → Locals → Store → (List Val → Store → Res) → Res
  | [], _, μ, k => k [] μ
  | a :: r, ρ, μ, k => evalArgs ap n Γ r ρ μ fun vs μ => (evalE ap n Γ a ρ μ).bind fun v μ => k (v :: vs) μ
/-- What the expression of each field does. -/
def evalFields (ap : Val → List Val → Store → Res) (n : Nat) (Γ : Ctx) : List (String × Expr) → Locals → List (String × (Store → Res))
  | [], _ => []
  | (f, e) :: r, ρ => (f, fun μ => evalE ap n Γ e ρ μ) :: evalFields ap n Γ r ρ
/-- The first arm that matches and whose `when` is true. -/
def evalArms (ap : Val → List Val → Store → Res) (n : Nat) (Γ : Ctx) : List (Pat × Option Expr × Expr) → Val → Locals → Store → Res
  | [], _, _, μ => .raised .noMatch μ
  | (p, g, b) :: r, v, ρ, μ => match p.fit Γ μ v with
    | none => .wrong
    | some none => evalArms ap n Γ r v ρ μ
    | some (some bs) => match g with
      | none => evalE ap n Γ b (bs ++ ρ) μ
      | some g => (evalE ap n Γ g (bs ++ ρ) μ).bind fun c μ =>
        match c with
        | .bool true => evalE ap n Γ b (bs ++ ρ) μ
        | .bool false => evalArms ap n Γ r v ρ μ
        | _ => .wrong
end

/-- Apply `v` to `args`; `body` says what a function's body gives for as many arguments as it takes.  With too few arguments, it waits
for the rest; what it returns is applied to those left over.  (`m`, for Lean, counts such rounds: there are no more than arguments.) -/
def rounds (body : Ctx → List String → Expr → Locals → List (String × List String × Expr) → List Val → Store → Res) : Nat → Val → List Val → Store → Res
  | 0, _, _, _ => .wrong
  | m + 1, .clo Γ ps b ρ grp, args, μ => round m Γ ps b ρ grp args μ
  | m + 1, .pap Γ ps b ρ grp had, args, μ => round m Γ ps b ρ grp (had ++ args) μ
  | _ + 1, _, _, _ => .wrong
where
  round (m : Nat) (Γ : Ctx) (ps : List String) (b : Expr) (ρ : Locals) (grp : List (String × List String × Expr)) (args : List Val) (μ : Store) : Res :=
    if args.length < ps.length then .val (.pap Γ ps b ρ grp args) μ
    else match args.drop ps.length with
      | [] => body Γ ps b ρ grp args μ
      | rest => (body Γ ps b ρ grp (args.take ps.length) μ).bind fun v μ => rounds body m v rest μ

/-- Function application, for functions that call at most `n` deep. -/
def apply : Nat → Val → List Val → Store → Res
  | 0, .clo .., _, _ | 0, .pap .., _, _ => .timeout
  | 0, _, _, _ => .wrong                     -- not a function
  | n + 1, v, args, μ => rounds (fun Γ ps b ρ grp args μ => evalE (apply n) (n + 1) Γ b (inside Γ ps ρ grp args) μ) args.length v args μ

/-- What an expression means, for at most `n + 1` turns of each `while` and calls at most `n` deep. -/
def eval (Γ : Ctx) (n : Nat) (e : Expr) (ρ : Locals) (μ : Store) : Res := evalE (apply n) (n + 1) Γ e ρ μ

end Ml
