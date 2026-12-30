/-
What the instructions MEAN: 132 of the 149 instructions of OCaml 4.14 bytecode (interp.c), on a machine
whose int is 31 bits and whose heap is 2^18 words.  Nothing here mentions the hardware.

`stuck` means OCaml does not define the result, or it is outside what is specified here (for example two
blocks compared with =).  `heapFull` means the garbage collector must run first: what it does is `Moved`, in Collection.lean.
-/
namespace Vm

/-- An OCaml value: an immediate integer, a pointer to a block (the address of its header), or a code
address (in closures and return frames). -/
inductive Value
  | int (n : BitVec 31)
  | block (a : BitVec 18)
  | code (p : BitVec 24)
  deriving DecidableEq, Repr

/-- A word of the heap: a field, a block's header, bytes of a string or a float, or what a collection has left
behind in memory that is no longer in use (`junk`). -/
inductive Cell
  | val (v : Value)
  | hdr (size : BitVec 16) (tag : BitVec 8)
  | raw (w : BitVec 32)
  | junk (w : BitVec 36)
  deriving DecidableEq, Repr

def Cell.isVal : Cell → Bool
  | .val _ => true
  | _ => false
def Cell.get : Cell → Value
  | .val v => v
  | _ => .int 0

def closureTag : BitVec 8 := 247
def infixTag : BitVec 8 := 249

inductive Bin | add | sub | mul | div | mod | and | or | xor | lsl | lsr | asr
  deriving DecidableEq, Repr
inductive Cmp | eq | neq | lt | le | gt | ge
  deriving DecidableEq, Repr
/-- Compare-with-immediate-and-branch: BEQ BNEQ BLTINT BLEINT BGTINT BGEINT BULTINT BUGEINT. -/
inductive BrCmp | eq | neq | lt | le | gt | ge | ult | uge
  deriving DecidableEq, Repr

inductive Op
  | bin (b : Bin)
  | cmp (c : Cmp)
  | neg | boolnot | isint | offsetint
  | const (k : BitVec 2) | constint
  | pushconst (k : BitVec 2) | pushconstint
  | branch | branchif | branchifnot
  | brcmp (c : BrCmp)
  -- An `Arg` is a number built into the opcode (ACC0 .. ACC7), or `none` for one that follows it (ACC n).
  | acc (k : Option (BitVec 32)) | push | pushacc (k : Option (BitVec 32)) | pop | assign
  | envacc (k : Option (BitVec 32)) | pushenvacc (k : Option (BitVec 32))
  | getfield (k : Option (BitVec 32)) | setfield (k : Option (BitVec 32))
  | offsetclosure (k : Option (BitVec 32)) | pushoffsetclosure (k : Option (BitVec 32))
  | getglobal | pushgetglobal | setglobal | getglobalfield | pushgetglobalfield
  | push_retaddr | apply | apply1 | apply2 | apply3
  | appterm | appterm1 | appterm2 | appterm3 | «return» | grab | restart
  | closure | closurerec
  | makeblock | makeblock1 | makeblock2 | makeblock3
  | atom0 | atom | pushatom0 | pushatom
  | switch | check_signals
  | pushtrap | poptrap | raise
  | getbyte | setbyte                          -- GETBYTESCHAR and GETSTRINGCHAR; SETBYTESCHAR: this machine checks the index
  | getvect | setvect                          -- GETVECTITEM, SETVECTITEM: this machine checks the index of these too
  | vectlength | ccall1 | ccall2 | ccall3       -- and the number of the C primitive follows
  deriving DecidableEq, Repr

/-- Opcode numbers, from OCaml 4.14's instruct.h. -/
def decode (b : BitVec 8) : Option Op :=
  match b.toNat with
  | 0 => some (.acc (some 0)) | 1 => some (.acc (some 1)) | 2 => some (.acc (some 2)) | 3 => some (.acc (some 3))
  | 4 => some (.acc (some 4)) | 5 => some (.acc (some 5)) | 6 => some (.acc (some 6)) | 7 => some (.acc (some 7))
  | 8 => some (.acc none) | 9 => some .push
  | 10 => some (.pushacc (some 0)) | 11 => some (.pushacc (some 1)) | 12 => some (.pushacc (some 2)) | 13 => some (.pushacc (some 3))
  | 14 => some (.pushacc (some 4)) | 15 => some (.pushacc (some 5)) | 16 => some (.pushacc (some 6)) | 17 => some (.pushacc (some 7))
  | 18 => some (.pushacc none) | 19 => some .pop | 20 => some .assign
  | 21 => some (.envacc (some 1)) | 22 => some (.envacc (some 2)) | 23 => some (.envacc (some 3)) | 24 => some (.envacc (some 4))
  | 25 => some (.envacc none)
  | 26 => some (.pushenvacc (some 1)) | 27 => some (.pushenvacc (some 2)) | 28 => some (.pushenvacc (some 3)) | 29 => some (.pushenvacc (some 4))
  | 30 => some (.pushenvacc none)
  | 31 => some .push_retaddr | 32 => some .apply | 33 => some .apply1 | 34 => some .apply2 | 35 => some .apply3
  | 36 => some .appterm | 37 => some .appterm1 | 38 => some .appterm2 | 39 => some .appterm3
  | 40 => some .return | 41 => some .restart | 42 => some .grab | 43 => some .closure | 44 => some .closurerec
  | 45 => some (.offsetclosure (some (-3))) | 46 => some (.offsetclosure (some 0)) | 47 => some (.offsetclosure (some 3))
  | 48 => some (.offsetclosure none)
  | 49 => some (.pushoffsetclosure (some (-3))) | 50 => some (.pushoffsetclosure (some 0))
  | 51 => some (.pushoffsetclosure (some 3)) | 52 => some (.pushoffsetclosure none)
  | 53 => some .getglobal | 54 => some .pushgetglobal | 55 => some .getglobalfield | 56 => some .pushgetglobalfield
  | 57 => some .setglobal | 58 => some .atom0 | 59 => some .atom | 60 => some .pushatom0 | 61 => some .pushatom
  | 62 => some .makeblock | 63 => some .makeblock1 | 64 => some .makeblock2 | 65 => some .makeblock3
  | 67 => some (.getfield (some 0)) | 68 => some (.getfield (some 1)) | 69 => some (.getfield (some 2)) | 70 => some (.getfield (some 3))
  | 71 => some (.getfield none)
  | 73 => some (.setfield (some 0)) | 74 => some (.setfield (some 1)) | 75 => some (.setfield (some 2)) | 76 => some (.setfield (some 3))
  | 77 => some (.setfield none)
  | 84 => some .branch | 85 => some .branchif | 86 => some .branchifnot
  | 82 => some .getbyte | 148 => some .getbyte | 83 => some .setbyte
  | 80 => some .getvect | 81 => some .setvect
  | 79 => some .vectlength | 93 => some .ccall1 | 94 => some .ccall2 | 95 => some .ccall3
  | 89 => some .pushtrap | 90 => some .poptrap
  | 91 => some .raise | 146 => some .raise | 147 => some .raise       -- RERAISE, RAISE_NOTRACE: this machine keeps no backtrace
  | 87 => some .switch | 88 => some .boolnot | 92 => some .check_signals
  | 99 => some (.const 0) | 100 => some (.const 1) | 101 => some (.const 2) | 102 => some (.const 3)
  | 103 => some .constint
  | 104 => some (.pushconst 0) | 105 => some (.pushconst 1)
  | 106 => some (.pushconst 2) | 107 => some (.pushconst 3)
  | 108 => some .pushconstint
  | 109 => some .neg
  | 110 => some (.bin .add) | 111 => some (.bin .sub) | 112 => some (.bin .mul)
  | 113 => some (.bin .div) | 114 => some (.bin .mod) | 115 => some (.bin .and)
  | 116 => some (.bin .or) | 117 => some (.bin .xor) | 118 => some (.bin .lsl)
  | 119 => some (.bin .lsr) | 120 => some (.bin .asr)
  | 121 => some (.cmp .eq) | 122 => some (.cmp .neq) | 123 => some (.cmp .lt)
  | 124 => some (.cmp .le) | 125 => some (.cmp .gt) | 126 => some (.cmp .ge)
  | 127 => some .offsetint
  | 129 => some .isint
  | 131 => some (.brcmp .eq) | 132 => some (.brcmp .neq) | 133 => some (.brcmp .lt)
  | 134 => some (.brcmp .le) | 135 => some (.brcmp .gt) | 136 => some (.brcmp .ge)
  | 139 => some (.brcmp .ult) | 140 => some (.brcmp .uge)
  | _ => none

abbrev Code := BitVec 24 → BitVec 32

/-- trapsp when no handler is installed: the top of the stack. -/
def noTrap : BitVec 15 := 32767

/-- The registers and memories of interp.c.  `extra` is extra_args, which this machine keeps in 8 bits. -/
structure Spec where
  pc : BitVec 24
  accu : Value
  env : Value
  extra : BitVec 8
  trap : BitVec 15              -- trapsp: the innermost trap frame, or `noTrap`
  sp : BitVec 15
  stack : BitVec 15 → Value
  globals : BitVec 13 → Value
  heap : BitVec 18 → Cell
  hp : BitVec 18                -- the next free word
  limit : BitVec 19             -- the end of the current space

inductive Outcome
  | next (s : Spec)
  | uncaught (s : Spec)       -- an exception, in accu, has been raised, and there is no handler: the machine stops
  | heapFull                  -- the collector must run first
  | stuck                     -- not defined by OCaml, or outside this specification

def bool (b : Bool) : Value := .int (if b then 1 else 0)

/-- Integer arithmetic.  Shifts are defined by OCaml only for 0 .. Sys.int_size. -/
def Bin.eval (b : Bin) (x y : BitVec 31) : Option (BitVec 31) :=
  match b with
  | .add => some (x + y)
  | .sub => some (x - y)
  | .mul => some (x * y)
  | .div => some (x.sdiv y)       -- rounds toward zero
  | .mod => some (x.srem y)       -- takes the sign of x
  | .and => some (x &&& y)
  | .or  => some (x ||| y)
  | .xor => some (x ^^^ y)
  | .lsl => if y.toNat ≤ 31 then some (x <<< y.toNat) else none
  | .lsr => if y.toNat ≤ 31 then some (x >>> y.toNat) else none
  | .asr => if y.toNat ≤ 31 then some (x.sshiftRight y.toNat) else none

def Cmp.eval (c : Cmp) (x y : BitVec 31) : Bool :=
  match c with
  | .eq => x = y | .neq => x ≠ y
  | .lt => x.toInt < y.toInt | .le => x.toInt ≤ y.toInt
  | .gt => x.toInt > y.toInt | .ge => x.toInt ≥ y.toInt

/-- The immediate is on the left.  `ult`/`uge` compare as unsigned machine words. -/
def BrCmp.eval (c : BrCmp) (i : BitVec 32) (x : BitVec 31) : Bool :=
  match c with
  | .eq => i.toInt = x.toInt | .neq => i.toInt ≠ x.toInt
  | .lt => i.toInt < x.toInt | .le => i.toInt ≤ x.toInt
  | .gt => i.toInt > x.toInt | .ge => i.toInt ≥ x.toInt
  | .ult => i.toNat < (x.signExtend 32).toNat
  | .uge => i.toNat ≥ (x.signExtend 32).toNat

/-- Memory `m` with `n` words laid from address `base` up: word `i` is `f i`. -/
def lay {w : Nat} {α : Type} (m : BitVec w → α) (base : BitVec w) (n : Nat) (f : Nat → α) : BitVec w → α :=
  fun a => if (a - base).toNat < n then f (a - base).toNat else m a

def Spec.push (s : Spec) : Spec :=
  { s with sp := s.sp - 1, stack := fun a => if a = s.sp - 1 then s.accu else s.stack a }

/-- A branch offset is relative to the word that holds it. -/
def target (at_ : BitVec 24) (ofs : BitVec 32) : BitVec 24 := at_ + ofs.setWidth 24

/-- Field `k` of a block (which may be a closure inside a larger block). -/
def Spec.field (s : Spec) (b : Value) (k : BitVec 32) : Option Value :=
  match b with
  | .block a => match s.heap (a + 1 + k.setWidth 18) with
    | .val v => some v
    | _ => none
  | _ => none

/-- Jump into the closure in accu: its code address is field 0. -/
def Spec.enter (s : Spec) : Outcome :=
  match s.field s.accu 0 with
  | some (.code p) => .next { s with pc := p, env := s.accu }
  | _ => .stuck

/-- env + n words: a sibling in the same recursive closure block. -/
def sibling (env : Value) (n : BitVec 32) : Option Value :=
  match env with
  | .block a =>
    let i := (a.toNat : Int) + n.toInt
    if 0 ≤ i ∧ i < 2 ^ 18 then some (.block (BitVec.ofInt 18 i)) else none
  | _ => none

/-- A return frame: code address, environment, extra_args. -/
def Spec.frame (s : Spec) (ret : BitVec 24) : List Value := [.code ret, s.env, .int (s.extra.setWidth 31)]

/-! C primitives that the machine does itself: arrays and strings. -/

/-- An index outside its array or string: Invalid_argument "index out of bounds", which the machine built coming out of reset and keeps in its last global. -/
def boundExn : BitVec 13 := 8191

/-- The length in bytes of the string at `a`: OCaml pads the last word, and its last byte says by how much. -/
def Spec.strlen (s : Spec) (a : BitVec 18) : Option Nat :=
  match s.heap a with
  | .hdr n _ => match s.heap (a + n.setWidth 18) with
    | .raw w => if n ≠ 0 ∧ (w >>> 24).toNat < 4 * n.toNat then some (4 * n.toNat - 1 - (w >>> 24).toNat) else none
    | _ => none
  | _ => none

def Cell.isRaw : Cell → Bool
  | .raw _ => true
  | _ => false

/-- The word `w` with its byte `k` (0 is the lowest) replaced by `b`. -/
def putByte (w : BitVec 32) (k : Nat) (b : BitVec 8) : BitVec 32 := (w &&& ~~~(255#32 <<< (8 * k))) ||| (b.setWidth 32 <<< (8 * k))

/-- The fields of a new string of `n` bytes, all zero: the last word is padded, and its last byte says by how much. -/
def blankCell (n i : Nat) : Cell := if i = n / 4 then .raw (BitVec.ofNat 8 (3 - n % 4) ++ 0#24) else .raw 0

def ofList (l : List Value) (i : Nat) : Value := l.getD i (.int 0)

/-- Call with `n` arguments on the stack: a return frame goes in under them. -/
def Spec.call (s : Spec) (ret : BitVec 24) (n : Nat) : Outcome :=
  let args := (List.range n).map fun i => s.stack (s.sp + BitVec.ofNat 15 i)
  Spec.enter { s with sp := s.sp - 3, extra := BitVec.ofNat 8 (n - 1),
                      stack := lay s.stack (s.sp - 3) (n + 3) (ofList (args ++ s.frame ret)) }

/-- Tail call: the `n` arguments slide up over the rest of a frame of `slot` words. -/
def Spec.tailcall (s : Spec) (n slot : BitVec 32) : Outcome :=
  if 1 ≤ n.toNat ∧ n.toNat ≤ slot.toNat ∧ slot.toNat ≤ 2 ^ 15 ∧ s.extra.toNat + n.toNat ≤ 256 then
    let sp' := s.sp + (slot - n).setWidth 15
    Spec.enter { s with sp := sp', extra := BitVec.ofNat 8 (s.extra.toNat + n.toNat - 1),
                        stack := lay s.stack sp' n.toNat fun i => s.stack (s.sp + BitVec.ofNat 15 i) }
  else .stuck

/-- Return through the frame at sp. -/
def Spec.ret (s : Spec) : Outcome :=
  match s.stack s.sp, s.stack (s.sp + 2) with
  | .code p, .int x =>
    if x.toNat < 256 then .next { s with pc := p, env := s.stack (s.sp + 1), extra := x.setWidth 8, sp := s.sp + 3 }
    else .stuck
  | _, _ => .stuck

/-- Raise the exception in accu: the stack goes back to the innermost trap frame, which is
handler, the frame below it, environment, extra_args. -/
def Spec.raise (s : Spec) : Outcome :=
  if s.trap = noTrap then .uncaught s
  else match s.stack s.trap, s.stack (s.trap + 1), s.stack (s.trap + 3) with
    | .code p, .int t, .int x =>
      if x.toNat < 256 ∧ t.toNat < 2 ^ 15 then
        .next { s with pc := p, trap := t.setWidth 15, env := s.stack (s.trap + 2), extra := x.setWidth 8, sp := s.trap + 4 }
      else .stuck
    | _, _, _ => .stuck

/-- A new block at `hp`, of `size` fields `f 0`, `f 1`, ...; accu points to it. -/
def Spec.alloc (s : Spec) (size : Nat) (tag : BitVec 8) (f : Nat → Cell) (k : Spec → Outcome) : Outcome :=
  if size ≥ 65536 then .stuck
  else if s.hp.toNat + size + 1 > s.limit.toNat then .heapFull
  else k { s with accu := .block s.hp, hp := s.hp + BitVec.ofNat 18 (size + 1),
                  heap := lay s.heap s.hp (size + 1) fun i =>
                    if i = 0 then .hdr (BitVec.ofNat 16 size) tag else f (i - 1) }

/-- What MAKEBLOCK and CLOSURE put in a block: accu, then the top of the stack downwards. -/
def Spec.item (s : Spec) (i : Nat) : Value := if i = 0 then s.accu else s.stack (s.sp + BitVec.ofNat 15 (i - 1))

/-- `n` such items used up: all but the first came off the stack. -/
def Spec.drop (s : Spec) (n : Nat) : Spec := { s with sp := s.sp + BitVec.ofNat 15 (n - 1) }

def Spec.makeblock (s : Spec) (size : Nat) (tag : BitVec 32) : Outcome :=
  if size = 0 ∨ tag.toNat ≥ 256 then .stuck
  else s.alloc size (tag.setWidth 8) (fun i => .val (s.item i)) fun s => .next (s.drop size)

def Spec.atom (s : Spec) (tag : BitVec 32) : Outcome :=
  if tag.toNat ≥ 256 then .stuck else s.alloc 0 (tag.setWidth 8) (fun _ => .raw 0) .next

/-- The `f` closures and the variables of a CLOSUREREC block.  Each closure is code, closinfo; between them
are infix headers.  `table` is where the instruction's list of code offsets starts. -/
def recField (code : Code) (s : Spec) (table : BitVec 24) (f : Nat) (i : Nat) : Cell :=
  let j := (i + 1) / 3
  if i ≥ 3 * f - 1 then .val (s.item (i - (3 * f - 1)))
  else match (i + 1) % 3 with
    | 0 => .hdr (BitVec.ofNat 16 (3 * j)) infixTag
    | 1 => .val (.code (target table (code (table + BitVec.ofNat 24 j))))
    | _ => .val (.int (BitVec.ofNat 31 (3 * (f - j) - 1)))

def exec (code : Code) (s : Spec) : Op → Outcome
  | .bin b =>
    match s.accu, s.stack s.sp with
    | .int x, .int y =>
      if (b = .div ∨ b = .mod) ∧ y = 0 then
        Spec.raise { s with pc := s.pc + 1, sp := s.sp + 1, accu := s.globals 5 }     -- Division_by_zero
      else match b.eval x y with
        | some r => .next { s with pc := s.pc + 1, accu := .int r, sp := s.sp + 1 }
        | none => .stuck
    | _, _ => .stuck
  | .cmp c =>
    match s.accu, s.stack s.sp with
    | .int x, .int y => .next { s with pc := s.pc + 1, accu := bool (c.eval x y), sp := s.sp + 1 }
    | .int _, _ | _, .int _ => match c with          -- an integer is never equal to a block
      | .eq => .next { s with pc := s.pc + 1, accu := bool false, sp := s.sp + 1 }
      | .neq => .next { s with pc := s.pc + 1, accu := bool true, sp := s.sp + 1 }
      | _ => .stuck
    | .block a, .block b => match c, s.heap a with   -- the same block?  (The machine compares boxed floats as numbers: not covered.)
      | .eq, .hdr _ tag => if tag ≠ 253#8 then .next { s with pc := s.pc + 1, accu := bool (a = b), sp := s.sp + 1 } else .stuck
      | .neq, .hdr _ tag => if tag ≠ 253#8 then .next { s with pc := s.pc + 1, accu := bool (a ≠ b), sp := s.sp + 1 } else .stuck
      | _, _ => .stuck
    | _, _ => .stuck
  | .neg => match s.accu with
    | .int x => .next { s with pc := s.pc + 1, accu := .int (-x) }
    | _ => .stuck
  | .boolnot =>
    if s.accu = bool false then .next { s with pc := s.pc + 1, accu := bool true }
    else if s.accu = bool true then .next { s with pc := s.pc + 1, accu := bool false }
    else .stuck
  | .isint => .next { s with pc := s.pc + 1, accu := bool (match s.accu with | .int _ => true | _ => false) }
  | .offsetint => match s.accu with
    | .int x => .next { s with pc := s.pc + 2, accu := .int (x + (code (s.pc + 1)).setWidth 31) }
    | _ => .stuck
  | .const k => .next { s with pc := s.pc + 1, accu := .int (k.setWidth 31) }
  | .constint => .next { s with pc := s.pc + 2, accu := .int ((code (s.pc + 1)).setWidth 31) }
  | .pushconst k => .next { s.push with pc := s.pc + 1, accu := .int (k.setWidth 31) }
  | .pushconstint => .next { s.push with pc := s.pc + 2, accu := .int ((code (s.pc + 1)).setWidth 31) }
  | .branch => .next { s with pc := target (s.pc + 1) (code (s.pc + 1)) }
  | .branchif =>
    .next { s with pc := if s.accu ≠ bool false then target (s.pc + 1) (code (s.pc + 1)) else s.pc + 2 }
  | .branchifnot =>
    .next { s with pc := if s.accu = bool false then target (s.pc + 1) (code (s.pc + 1)) else s.pc + 2 }
  | .brcmp c => match s.accu with
    | .int x =>
      .next { s with pc := if c.eval (code (s.pc + 1)) x then target (s.pc + 2) (code (s.pc + 2)) else s.pc + 3 }
    | .block _ =>                                    -- as when `x == None` finds a block: they are not equal
      match c with
      | .eq => .next { s with pc := s.pc + 3 }
      | .neq => .next { s with pc := target (s.pc + 2) (code (s.pc + 2)) }
      | _ => .stuck
    | _ => .stuck

  | .acc k =>
    let (n, pc) := operand k
    .next { s with pc := pc, accu := s.stack (s.sp + n.setWidth 15) }
  | .push => .next { s.push with pc := s.pc + 1 }
  | .pushacc k =>
    let (n, pc) := operand k
    .next { s.push with pc := pc, accu := s.push.stack (s.push.sp + n.setWidth 15) }
  | .pop => .next { s with pc := s.pc + 2, sp := s.sp + (code (s.pc + 1)).setWidth 15 }
  | .assign => .next { s with pc := s.pc + 2, accu := .int 0,
                              stack := lay s.stack (s.sp + (code (s.pc + 1)).setWidth 15) 1 fun _ => s.accu }
  | .envacc k =>
    let (n, pc) := operand k
    match s.field s.env n with
    | some v => .next { s with pc := pc, accu := v }
    | none => .stuck
  | .pushenvacc k =>
    let (n, pc) := operand k
    match s.field s.env n with
    | some v => .next { s.push with pc := pc, accu := v }
    | none => .stuck
  | .getfield k =>
    let (n, pc) := operand k
    match s.field s.accu n with
    | some v => .next { s with pc := pc, accu := v }
    | none => .stuck
  | .setfield k =>
    let (n, pc) := operand k
    match s.accu, s.field s.accu n with
    | .block a, some _ =>
      .next { s with pc := pc, accu := .int 0, sp := s.sp + 1,
                     heap := lay s.heap (a + 1 + n.setWidth 18) 1 fun _ => .val (s.stack s.sp) }
    | _, _ => .stuck
  | .offsetclosure k =>
    let (n, pc) := operand k
    match sibling s.env n with
    | some v => .next { s with pc := pc, accu := v }
    | none => .stuck
  | .pushoffsetclosure k =>
    let (n, pc) := operand k
    match sibling s.env n with
    | some v => .next { s.push with pc := pc, accu := v }
    | none => .stuck
  | .getglobal => .next { s with pc := s.pc + 2, accu := s.globals ((code (s.pc + 1)).setWidth 13) }
  | .pushgetglobal => .next { s.push with pc := s.pc + 2, accu := s.globals ((code (s.pc + 1)).setWidth 13) }
  | .setglobal => .next { s with pc := s.pc + 2, accu := .int 0,
                                 globals := lay s.globals ((code (s.pc + 1)).setWidth 13) 1 fun _ => s.accu }
  | .getglobalfield =>
    match s.field (s.globals ((code (s.pc + 1)).setWidth 13)) (code (s.pc + 2)) with
    | some v => .next { s with pc := s.pc + 3, accu := v }
    | none => .stuck
  | .pushgetglobalfield =>
    match s.field (s.globals ((code (s.pc + 1)).setWidth 13)) (code (s.pc + 2)) with
    | some v => .next { s.push with pc := s.pc + 3, accu := v }
    | none => .stuck
  | .push_retaddr =>
    .next { s with pc := s.pc + 2, sp := s.sp - 3,
                   stack := lay s.stack (s.sp - 3) 3 (ofList (s.frame (target (s.pc + 1) (code (s.pc + 1))))) }
  | .apply =>
    let n := (code (s.pc + 1)).toNat
    if 1 ≤ n ∧ n ≤ 256 then Spec.enter { s with extra := BitVec.ofNat 8 (n - 1) } else .stuck
  | .apply1 => s.call (s.pc + 1) 1
  | .apply2 => s.call (s.pc + 1) 2
  | .apply3 => s.call (s.pc + 1) 3
  | .appterm => s.tailcall (code (s.pc + 1)) (code (s.pc + 2))
  | .appterm1 => s.tailcall 1 (code (s.pc + 1))
  | .appterm2 => s.tailcall 2 (code (s.pc + 1))
  | .appterm3 => s.tailcall 3 (code (s.pc + 1))
  | .return =>
    let s := { s with sp := s.sp + (code (s.pc + 1)).setWidth 15 }
    if s.extra = 0#8 then s.ret
    else Spec.enter { s with extra := s.extra - 1 }                       -- arguments left: apply the result
  | .grab =>
    let required := (code (s.pc + 1)).toNat
    if s.extra.toNat ≥ required then
      .next { s with pc := s.pc + 2, extra := BitVec.ofNat 8 (s.extra.toNat - required) }
    else                                                                  -- too few: return a partial application
      s.alloc (4 + s.extra.toNat) closureTag
        (fun i => match i with
          | 0 => .val (.code (s.pc - 1))                                  -- the RESTART before this GRAB
          | 1 => .val (.int 2)                                            -- closinfo
          | 2 => .val s.env
          | i + 3 => .val (s.stack (s.sp + BitVec.ofNat 15 i)))
        fun s => Spec.ret { s with sp := s.sp + BitVec.ofNat 15 (1 + s.extra.toNat) }
  | .restart =>
    match s.env with
    | .block a => match s.heap a with
      | .hdr size _ =>
        let n := size.toNat - 3
        let saved := fun i => s.heap (a + 4 + BitVec.ofNat 18 i)
        if 3 ≤ size.toNat ∧ s.extra.toNat + n < 256 ∧ (s.heap (a + 3)).isVal ∧ (List.range n).all fun i => (saved i).isVal then
          .next { s with pc := s.pc + 1, sp := s.sp - BitVec.ofNat 15 n, env := (s.heap (a + 3)).get,
                         extra := BitVec.ofNat 8 (s.extra.toNat + n),
                         stack := lay s.stack (s.sp - BitVec.ofNat 15 n) n fun i => (saved i).get }
        else .stuck
      | _ => .stuck
    | _ => .stuck
  | .closure =>
    let nvars := (code (s.pc + 1)).toNat
    s.alloc (2 + nvars) closureTag
      (fun i => match i with
        | 0 => .val (.code (target (s.pc + 2) (code (s.pc + 2))))
        | 1 => .val (.int 2)                                              -- closinfo
        | i + 2 => .val (s.item i))
      fun s => .next { s.drop nvars with pc := s.pc + 3 }
  | .closurerec =>
    let f := (code (s.pc + 1)).toNat
    let nvars := (code (s.pc + 2)).toNat
    if 1 ≤ f ∧ f < 256 then
      s.alloc (3 * f - 1 + nvars) closureTag (recField code s (s.pc + 3) f) fun t =>
        let t := t.drop nvars
        .next { t with pc := s.pc + 3 + BitVec.ofNat 24 f, sp := t.sp - BitVec.ofNat 15 f,
                       stack := lay s.stack (t.sp - BitVec.ofNat 15 f) f fun i =>
                         .block (s.hp + BitVec.ofNat 18 (3 * (f - 1 - i))) }
    else .stuck
  | .makeblock => Spec.makeblock { s with pc := s.pc + 3 } (code (s.pc + 1)).toNat (code (s.pc + 2))
  | .makeblock1 => Spec.makeblock { s with pc := s.pc + 2 } 1 (code (s.pc + 1))
  | .makeblock2 => Spec.makeblock { s with pc := s.pc + 2 } 2 (code (s.pc + 1))
  | .makeblock3 => Spec.makeblock { s with pc := s.pc + 2 } 3 (code (s.pc + 1))
  | .atom0 => Spec.atom { s with pc := s.pc + 1 } 0
  | .atom => Spec.atom { s with pc := s.pc + 2 } (code (s.pc + 1))
  | .pushatom0 => Spec.atom { s.push with pc := s.pc + 1 } 0
  | .pushatom => Spec.atom { s.push with pc := s.pc + 2 } (code (s.pc + 1))
  | .switch =>
    let sizes := code (s.pc + 1)
    let consts := sizes.toNat % 65536
    let table := s.pc + 2
    match s.accu with
    | .int x =>
      if x.toNat < consts then .next { s with pc := target table (code (table + x.setWidth 24)) } else .stuck
    | .block a => match s.heap a with
      | .hdr _ tag => .next { s with pc := target table (code (table + BitVec.ofNat 24 (consts + tag.toNat))) }
      | _ => .stuck
    | _ => .stuck
  | .check_signals => .next { s with pc := s.pc + 1 }
  | .pushtrap =>
    .next { s with pc := s.pc + 2, sp := s.sp - 4, trap := s.sp - 4,
                   stack := lay s.stack (s.sp - 4) 4 (ofList [.code (target (s.pc + 1) (code (s.pc + 1))), .int (s.trap.setWidth 31), s.env, .int (s.extra.setWidth 31)]) }
  | .poptrap => match s.stack (s.sp + 1) with
    | .int t => if t.toNat < 2 ^ 15 then .next { s with pc := s.pc + 1, trap := t.setWidth 15, sp := s.sp + 4 } else .stuck
    | _ => .stuck
  | .raise => Spec.raise { s with pc := s.pc + 1 }
  | .getbyte => match s.accu, s.stack s.sp with
    | .block a, .int i => match s.strlen a with
      | some n =>
        if i.toNat < n then match s.heap (a + 1 + BitVec.ofNat 18 (i.toNat / 4)) with
          | .raw w => .next { s with pc := s.pc + 1, sp := s.sp + 1, accu := .int (((w >>> (8 * (i.toNat % 4))).setWidth 8).setWidth 31) }
          | _ => .stuck
        else Spec.raise { s with pc := s.pc + 1, sp := s.sp + 1, accu := s.globals boundExn }
      | none => .stuck
    | _, _ => .stuck
  | .setbyte => match s.accu, s.stack s.sp, s.stack (s.sp + 1) with
    | .block a, .int i, .int c => match s.strlen a with
      | some n =>
        if i.toNat < n then match s.heap (a + 1 + BitVec.ofNat 18 (i.toNat / 4)) with
          | .raw w => .next { s with pc := s.pc + 1, sp := s.sp + 2, accu := .int 0,
                                     heap := lay s.heap (a + 1 + BitVec.ofNat 18 (i.toNat / 4)) 1 fun _ => .raw (putByte w (i.toNat % 4) (c.setWidth 8)) }
          | _ => .stuck
        else Spec.raise { s with pc := s.pc + 1, sp := s.sp + 2, accu := s.globals boundExn }
      | none => .stuck
    | _, _, _ => .stuck
  | .getvect => match s.accu, s.stack s.sp with
    | .block a, .int i => match s.heap a with
      | .hdr n _ =>
        if i.toNat < n.toNat then match s.heap (a + 1 + i.setWidth 18) with
          | .val v => .next { s with pc := s.pc + 1, sp := s.sp + 1, accu := v }
          | _ => .stuck
        else Spec.raise { s with pc := s.pc + 1, sp := s.sp + 1, accu := s.globals boundExn }
      | _ => .stuck
    | _, _ => .stuck
  | .setvect => match s.accu, s.stack s.sp with
    | .block a, .int i => match s.heap a with
      | .hdr n _ =>
        if i.toNat < n.toNat then match s.heap (a + 1 + i.setWidth 18) with
          | .val _ => .next { s with pc := s.pc + 1, sp := s.sp + 2, accu := .int 0, heap := lay s.heap (a + 1 + i.setWidth 18) 1 fun _ => .val (s.stack (s.sp + 1)) }
          | _ => .stuck
        else Spec.raise { s with pc := s.pc + 1, accu := s.globals boundExn }
      | _ => .stuck
    | _, _ => .stuck
  | .vectlength => match s.accu with
    | .block a => match s.heap a with
      | .hdr n _ => .next { s with pc := s.pc + 1, accu := .int (n.setWidth 31) }
      | _ => .stuck
    | _ => .stuck
  | .ccall1 =>
    let p := code (s.pc + 1)
    if p = 278 ∨ p = 247 then match s.accu with                    -- caml_ml_string_length, caml_ml_bytes_length
      | .block a => match s.strlen a with
        | some n => .next { s with pc := s.pc + 2, accu := .int (BitVec.ofNat 31 n) }
        | none => .stuck
      | _ => .stuck
    else if p = 82 then match s.accu with                          -- caml_create_bytes
      | .int n =>
        if n.toNat < 262140 then { s with pc := s.pc + 2 }.alloc (n.toNat / 4 + 1) 252 (blankCell n.toNat) fun u => .next u
        else Spec.raise { s with pc := s.pc + 2, accu := s.globals boundExn }
      | _ => .stuck
    else if p = 356 then .next { s with pc := s.pc + 2 }           -- caml_string_of_bytes: the same block
    else .stuck
  | .ccall2 =>
    let p := code (s.pc + 1)
    let t := { s with pc := s.pc + 2, sp := s.sp + 1 }
    if p = 13 ∨ p = 12 then match s.accu, s.stack s.sp with        -- caml_array_get, caml_array_get_addr
      | .block a, .int i => match s.heap a with
        | .hdr n _ =>
          if i.toNat < n.toNat then match s.heap (a + 1 + i.setWidth 18) with
            | .val v => .next { t with accu := v }
            | _ => .stuck
          else Spec.raise { t with accu := s.globals boundExn }
        | _ => .stuck
      | _, _ => .stuck
    else if p = 241 then match s.accu with                         -- caml_make_vect
      | .int n =>
        if n.toNat < 65536 then t.alloc n.toNat 0 (fun _ => .val (s.stack s.sp)) fun u => .next u
        else Spec.raise { t with accu := s.globals boundExn }
      | _ => .stuck
    else if p = 347 ∨ p = 58 then match s.accu, s.stack s.sp with  -- caml_string_get, caml_bytes_get
      | .block a, .int i => match s.strlen a with
        | some n =>
          if i.toNat < n then match s.heap (a + 1 + BitVec.ofNat 18 (i.toNat / 4)) with
            | .raw w => .next { t with accu := .int (((w >>> (8 * (i.toNat % 4))).setWidth 8).setWidth 31) }
            | _ => .stuck
          else Spec.raise { t with accu := s.globals boundExn }
        | none => .stuck
      | _, _ => .stuck
    else if p = 346 ∨ p = 355 then match s.accu, s.stack s.sp with -- caml_string_equal, caml_string_notequal
      | .block a, .block b => match s.heap a, s.heap b with
        | .hdr n _, .hdr m _ =>
          if n ≠ m then .next { t with accu := bool (p = 355) }
          else if (List.range n.toNat).all fun i => (s.heap (a + 1 + BitVec.ofNat 18 i)).isRaw ∧ (s.heap (b + 1 + BitVec.ofNat 18 i)).isRaw then
            .next { t with accu := bool ((p = 355) ^^ (List.range n.toNat).all fun i => s.heap (a + 1 + BitVec.ofNat 18 i) = s.heap (b + 1 + BitVec.ofNat 18 i)) }
          else .stuck
        | _, _ => .stuck
      | _, _ => .stuck
    else .stuck
  | .ccall3 =>
    let p := code (s.pc + 1)
    if p = 15 ∨ p = 14 then match s.accu, s.stack s.sp with        -- caml_array_set, caml_array_set_addr
      | .block a, .int i => match s.heap a with
        | .hdr n _ =>
          if i.toNat < n.toNat then match s.heap (a + 1 + i.setWidth 18) with
            | .val _ => .next { s with pc := s.pc + 2, sp := s.sp + 2, accu := .int 0, heap := lay s.heap (a + 1 + i.setWidth 18) 1 fun _ => .val (s.stack (s.sp + 1)) }
            | _ => .stuck
          else Spec.raise { s with pc := s.pc + 2, accu := s.globals boundExn }
        | _ => .stuck
      | _, _ => .stuck
    else if p = 68 then match s.accu, s.stack s.sp, s.stack (s.sp + 1) with      -- caml_bytes_set
      | .block a, .int i, .int c => match s.strlen a with
        | some n =>
          if i.toNat < n then match s.heap (a + 1 + BitVec.ofNat 18 (i.toNat / 4)) with
            | .raw w => .next { s with pc := s.pc + 2, sp := s.sp + 2, accu := .int 0,
                                       heap := lay s.heap (a + 1 + BitVec.ofNat 18 (i.toNat / 4)) 1 fun _ => .raw (putByte w (i.toNat % 4) (c.setWidth 8)) }
            | _ => .stuck
          else Spec.raise { s with pc := s.pc + 2, sp := s.sp + 2, accu := s.globals boundExn }
        | none => .stuck
      | _, _, _ => .stuck
    else .stuck
where
  /-- A built-in number, or the word after the opcode; and the next instruction's address. -/
  operand (k : Option (BitVec 32)) : BitVec 32 × BitVec 24 :=
    match k with
    | some n => (n, s.pc + 1)
    | none => (code (s.pc + 1), s.pc + 2)

def Spec.step (code : Code) (s : Spec) : Outcome :=
  match decode ((code s.pc).setWidth 8) with
  | some op => exec code s op
  | none => .stuck

end Vm
