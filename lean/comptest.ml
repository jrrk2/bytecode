(* comptest.ml, appended to io/comp.ml in place of its MAIN: random expressions through the real code generator.
   A line is the expression in prefix form, its slot (-1: not a let), where its code starts, ":", and the code. *)
let seed = ref 1
let rnd n = seed := (!seed * 1103515245 + 12345) land 0x3FFFFFFF; (!seed lsr 8) mod n
let names = [| "a"; "b"; "c"; "x"; "g0"; "g1" |]
let flds = [| "contents"; "f0"; "f1"; "f2"; "f3"; "f4"; "f5"; "u"; "w" |]
let ops = [| "+"; "-"; "*"; "/"; "mod"; "land"; "lor"; "lxor"; "lsl"; "lsr"; "="; "<>"; "<"; "<="; ">"; ">=" |]
let fnames = [| "f"; "g"; "h" |]
let bigs = [| 0; 1; 2; 3; 4; 7; 8; 255; 65536; 16777215; 16777216; 20000000; 1073741823; 0-1; 0-2; 0-5; 0-16777216; 0-1073741824 |]
(* t: two constant constructors and three others; u: six and one; v: seven others *)
let ctors = [| ("A", 0); ("B", 1); ("C", 2); ("D", 0); ("E", 3); ("[]", 0); ("::", 2); ("None", 0); ("Some", 1); ("U0", 0); ("U1", 0); ("U2", 0); ("U3", 0); ("U4", 0); ("U5", 0); ("U6", 1);
  ("V0", 1); ("V1", 1); ("V2", 2); ("V3", 1); ("V4", 5); ("V5", 1); ("V6", 1) |]
let exns = [| "Out_of_memory"; "Sys_error"; "Failure"; "Invalid_argument"; "End_of_file"; "Division_by_zero"; "Not_found"; "Match_failure"; "Stack_overflow"; "Sys_blocked_io"; "Assert_failure"; "Undefined_recursive_module" |]
(* the primitives, as externals: name, comp.ml's (kind, code, arity), and what CompTest.lean calls it *)
let prims = [| ("e_len", (2, 278, 1), "strlen"); ("e_get", (2, 347, 2), "strget"); ("e_eq", (2, 346, 2), "streq"); ("e_alen", (1, 79, 1), "arrlen"); ("e_aget", (2, 13, 2), "arrget");
  ("e_aset", (2, 15, 3), "arrset"); ("e_make", (2, 241, 2), "make"); ("e_create", (2, 82, 1), "create"); ("e_bget", (1, 82, 2), "bget"); ("e_bset", (1, 83, 3), "bset"); ("e_same", (0, 0, 1), "same") |]
let rec prim_at x k = if k = 11 then (0 - 1) else match array_get prims k with (n, _, _) -> if string_equal n x then k else prim_at x (k + 1)
let texts = [| ""; "a"; "abc"; "abcd"; "hello, world"; "index out of bounds"; "\\\n\255\000" |]
let ty_first = [| 0; 5; 7; 9; 16; 23 |]
let num () = if rnd 3 = 0 then array_get bigs (rnd 18) else rnd 12
let rec gen_pat d =
  let rec pats k = if k = 0 then [] else let p = gen_pat (d - 1) in p :: pats (k - 1) in
  match rnd (if d <= 0 then 6 else 12) with
  | 0 -> PWild | 1 -> PWild
  | 2 -> PInt (num ()) | 3 -> PBool (rnd 2 = 0)
  | 6 -> PTuple (pats (1 + rnd 3))
  | 7 -> let rec go k = if k = 0 then [] else let f = array_get flds (rnd 9) in let p = gen_pat (d - 1) in (f, p) :: go (k - 1) in PRec (go (1 + rnd 3))
  | n -> if n < 8 then PVar (array_get names (rnd 6)) else let (c, a) = array_get ctors (rnd 23) in PCon (c, if rnd 30 = 0 then pats (rnd 3) else pats a)
let rec gen d =
  let name () = array_get names (rnd 6) in
  let rec funs k b = if k = 0 then b else Fun (name (), funs (k - 1) b) in
  let rec apps_ k f = if k = 0 then f else apps_ (k - 1) (App (f, gen (if k > 2 then 0 else d - 1))) in
  let fvar () = if rnd 3 = 0 then name () else array_get fnames (rnd 3) in
  if d <= 0 then (match rnd 5 with 0 -> Bool (rnd 2 = 0) | 1 -> Int (num ()) | 2 -> Int (num ()) | _ -> Var (name ()))
  else
  let rec gens k = if k = 0 then [] else let e = gen (d-1) in e :: gens (k - 1) in
  let arm p = let g = rnd 4 in let g = if g = 0 then Some (gen (d-1)) else None in let b = gen (d-1) in (p, match g with Some g -> Guard (g, b) | None -> b) in
  let rec arms k = if k = 0 then [] else let a = arm (gen_pat 2) in a :: arms (k - 1) in
  let given l = let rec go l = match l with [] -> [] | f :: r -> let e = gen (d-1) in if rnd 12 = 0 then go r else (f, e) :: go r in
    let l = go l in if rnd 3 = 0 then rev_acc l [] else l in
  let six = ["f0"; "f1"; "f2"; "f3"; "f4"; "f5"] in
  match rnd 57 with
    | 49 -> Str (array_get texts (rnd 7))
    | 50 -> ArrLit (gens (rnd 6))
    | 51 -> let e = gen (d-1) in Let (false, name (), e, ArrLit (gens (1 + rnd 3)))
    | 52 -> let (x, _, _) = array_get prims (rnd 11) in Var x
    | 53 -> let (x, (_, _, n), _) = array_get prims (rnd 11) in apps_ (1 + rnd n) (Var x)
    | n when n > 53 -> let (x, (_, _, n), _) = array_get prims (rnd 11) in apps_ n (Var x)
    | 27 -> Tuple (gens (1 + rnd 5))
    | 28 -> let (c, a) = array_get ctors (rnd 23) in Con (c, gens (if rnd 40 = 0 then rnd 3 else a))
    | 29 -> let (c, a) = array_get ctors (rnd 23) in Con (c, gens a)
    | 30 -> let n = rnd 9 in Record (given (if n = 0 then six else if n < 5 then ["u"; "w"] else ["contents"]))
    | 31 -> let e = gen (d-1) in let k = rnd 6 in With (e, match k with
              | 0 -> [("contents", gen (d-1))] | 1 -> let a = gen (d-1) in [("f4", a); ("f1", gen (d-1))] | 2 -> [("w", gen (d-1))] | 3 -> [("u", gen (d-1))] | 4 -> [("f0", gen (d-1))]
              | _ -> let a = gen (d-1) in [("w", a); ("u", gen (d-1))])
    | 32 -> let e = gen (d-1) in Match (e, arms (1 + rnd 4))
    | 33 -> let e = gen (d-1) in Match (e, arms (1 + rnd 3))
    | n when n > 33 && n < 38 ->
      (* arms that one SWITCH can do, most of the time *)
      let e = gen (d-1) in let t = rnd 5 in let lo = array_get ty_first t in let hi = array_get ty_first (t + 1) in
      let rec pats k = if k = 0 then [] else let p = gen_pat (rnd 2) in p :: pats (k - 1) in
      let rec go k = if k = 0 then [] else
        let p = match rnd 8 with 0 -> PWild | 1 -> PVar (array_get names (rnd 6)) | _ -> let (c, a) = array_get ctors (lo + rnd (hi - lo)) in PCon (c, pats a) in
        let a = arm p in a :: go (k - 1) in
      Match (e, go (2 + rnd 4))
    | 41 -> let e = gen (d-1) in Reraise e
    | 42 -> let e = gen (d-1) in App (Var "raise", e)
    | 43 -> if rnd 2 = 0 then ExnVal (array_get exns (rnd 12)) else Con (array_get exns (rnd 12), gens (rnd 3))
    | 44 -> let e = gen (d-1) in ExnIs (array_get exns (rnd 12), e)
    | 45 -> let e = gen (d-1) in if rnd 2 = 0 then ExnArg e else ExnIs (array_get exns (rnd 12), e)
    | 46 -> let e = gen (d-1) in Try (e, "_", gen (d-1))
    | 47 -> let e = gen (d-1) in Try (e, name (), gen (d-1))
    | 48 ->
      (* as the parser makes them *)
      let v = "_exn" in
      let rec chain k = if k = 0 then (if rnd 3 = 0 then gen (d-1) else Reraise (Var v)) else
        let c = array_get exns (rnd 12) in let h = gen (d-1) in
        let h = if rnd 2 = 0 then Let (false, name (), ExnArg (Var v), h) else h in If (ExnIs (c, Var v), h, chain (k - 1)) in
      let e = gen (d-1) in Try (e, v, chain (1 + rnd 3))
    | 0 -> Bool true
    | 1 -> Int (num ())
    | 2 -> Var (name ())
    | 3 -> let c = gen (d-1) in let a = gen (d-1) in If (c, a, gen (d-1))
    | 4 -> let c = gen (d-1) in let a = gen (d-1) in If (c, a, gen (d-1))
    | 5 -> let a = gen (d-1) in Let (false, name (), a, gen (d-1))
    | 6 -> let a = gen (d-1) in Let (false, name (), a, gen (d-1))
    | 7 -> let a = gen (d-1) in Let (false, name (), a, gen (d-1))
    | 8 -> let c = gen (d-1) in While (c, gen (d-1))
    | 9 -> let a = gen (d-1) in let b = gen (d-1) in let up = rnd 2 = 0 in For (name (), a, b, up, gen (d-1))
    | 10 -> let a = gen (d-1) in Field (a, array_get flds (rnd 7))
    | 11 -> let a = gen (d-1) in SetField (a, array_get flds (rnd 7), gen (d-1))
    | 17 -> let b = gen (d-1) in funs (1 + rnd 4) b
    | 18 -> let b = gen (d-1) in Let (false, array_get fnames (rnd 3), funs (1 + rnd 5) b, gen (d-1))
    | 19 -> let b = gen (d-1) in Let (false, array_get fnames (rnd 3), funs (1 + rnd 5) b, gen (d-1))
    | 20 -> apps_ (1 + rnd 5) (Var (fvar ()))
    | 21 -> apps_ (1 + rnd 3) (Var (fvar ()))
    (* comp.ml does not make a tail call of what is left over after a primitive's arguments, so not raise here *)
    | 22 -> let rec head f = match f with App (f, _) -> head f | Var x -> prim_at x 0 | _ -> 0 - 1 in
      let f = (match gen (d-1) with App (Var "raise", a) -> Reraise a | f -> if head f >= 0 then Var "a" else f) in apps_ (1 + rnd 5) f
    | 23 -> let b = gen (d-1) in Let (true, array_get fnames (rnd 3), funs (1 + rnd 5) b, gen (d-1))
    | 24 -> let b = gen (d-1) in let c = gen (d-1) in
      LetRecs ([("f", funs (1 + rnd 3) b); ("g", funs (1 + rnd 5) c)], gen (d-1))
    | 25 -> let b = gen (d-1) in let c = gen (d-1) in let e = gen (d-1) in
      LetRecs ([("g", funs (1 + rnd 3) b); ("h", funs (1 + rnd 5) c); ("f", funs (1 + rnd 5) e)], gen (d-1))
    | _ -> let a = gen (d-1) in Binop (array_get ops (rnd 16), a, gen (d-1))
let sp () = putc ' '
let rec show e = match e with
  | App (Var "raise", a) -> puts "RA "; show a
  | Reraise a -> puts "RA "; show a
  | ExnVal c -> puts "X "; put_int (exn_slot c); sp ()
  | Con (c, l) when exn_slot c >= 0 && count_list l = 0 -> puts "X "; put_int (exn_slot c); sp ()
  | Con (c, l) when exn_slot c >= 0 -> puts "TU "; many (ExnVal c :: l)
  | ExnIs (c, a) -> puts "XI "; put_int (exn_slot c); sp (); show a
  | ExnArg a -> puts "XA "; show a
  | Try (a, x, b) -> puts "TR "; puts x; sp (); show a; show b
  | Fun (_, _) ->
    let rec go e n = match e with Fun (_, b) -> go b (n + 1) | _ -> n in
    let rec ps e = match e with Fun (x, b) -> puts x; sp (); ps b | _ -> show e in
    puts "P "; put_int (go e 0); sp (); ps e
  | Str t -> puts "ST "; show_str t
  | ArrLit l -> puts "AL "; many l
  | Var x when prim_at x 0 >= 0 ->
    (* a primitive as a value *)
    let (_, (_, _, n), p) = array_get prims (prim_at x 0) in
    let rec ps k = if k <= n then begin puts "_p"; put_int k; sp (); ps (k + 1) end in
    let rec vs k = if k <= n then begin puts "V _p"; put_int k; sp (); vs (k + 1) end in
    puts "P "; put_int n; sp (); ps 1; puts "PM "; puts p; sp (); put_int n; sp (); vs 1
  | App (_, _) ->
    let rec spine e acc = match e with App (f, a) -> spine f (a :: acc) | _ -> (e, acc) in
    let (f, l) = spine e [] in
    let k = match f with Var x -> prim_at x 0 | _ -> 0 - 1 in
    if k >= 0 && (let (_, (_, _, n), _) = array_get prims k in count_list l = n) then begin
      let (_, _, p) = array_get prims k in puts "PM "; puts p; sp (); many l
    end else begin
    puts "A "; put_int (count_list l); sp (); show f;
    let rec all l = match l with [] -> () | a :: r -> show a; all r in all l end
  | Let (true, x, a, b) -> puts "R 1 "; puts x; sp (); show a; show b
  | LetRecs (l, b) ->
    puts "R "; put_int (count_list l); sp ();
    let rec all l = match l with [] -> () | (x, a) :: r -> puts x; sp (); show a; all r in all l; show b
  | Int n -> puts "I "; put_int n; sp ()
  | Bool b -> puts (if b then "T " else "N ")
  | Var x -> puts "V "; puts x; sp ()
  | Binop (o, a, b) -> puts "O "; puts o; sp (); show a; show b
  | If (c, a, b) -> puts "? "; show c; show a; show b
  | Let (_, x, a, b) -> puts "L "; puts x; sp (); show a; show b
  | While (c, b) -> puts "W "; show c; show b
  | For (x, a, b, up, c) -> puts (if up then "U " else "D "); puts x; sp (); show a; show b; show c
  | Field (a, f) -> puts "G "; puts f; sp (); show a
  | SetField (a, f, v) -> puts "S "; puts f; sp (); show a; show v
  | Tuple l -> puts "TU "; many l
  | Con (c, l) -> puts "C "; puts c; sp (); many l
  | Record l -> puts "RE "; fields_ l
  | With (e, l) -> puts "WI "; show e; fields_ l
  | Match (e, l) -> puts "M "; show e; put_int (count_list l); sp ();
    let rec all l = match l with [] -> () | (p, b) :: r -> show_pat p; (match b with Guard (g, b) -> puts "1 "; show g; show b | b -> puts "0 "; show b); all r in all l
  | _ -> puts "?? "
and show_str t = put_int (string_length t); sp (); let rec go i = if i < string_length t then begin put_int (int_of_char (string_get t i)); sp (); go (i + 1) end in go 0
and many l = put_int (count_list l); sp (); let rec all l = match l with [] -> () | a :: r -> show a; all r in all l
and fields_ l = put_int (count_list l); sp (); let rec all l = match l with [] -> () | (f, a) :: r -> puts f; sp (); show a; all r in all l
and show_pat p =
  let all l = put_int (count_list l); sp (); let rec go l = match l with [] -> () | a :: r -> show_pat a; go r in go l in
  match p with
  | PWild -> puts "_ " | PVar x -> puts "PV "; puts x; sp () | PInt n -> puts "PI "; put_int n; sp () | PBool b -> puts (if b then "PB 1 " else "PB 0 ")
  | PTuple l -> puts "PT "; all l
  | PCon (c, l) -> puts "PC "; puts c; sp (); all l
  | PRec l -> puts "PR "; put_int (count_list l); sp (); let rec go l = match l with [] -> () | (f, a) :: r -> puts f; sp (); show_pat a; go r in go l
let lits () = puts "LT "; put_int (count_list !literals); sp (); let rec all l = match l with [] -> () | (t, k) :: r -> put_int k; sp (); show_str t; all r in all !literals
let () =
  fields := ("f0", ("r", [], TEVar "'a")) :: ("f1", ("r", [], TEVar "'a")) :: ("f2", ("r", [], TEVar "'a"))
         :: ("f3", ("r", [], TEVar "'a")) :: ("f4", ("r", [], TEVar "'a")) :: ("f5", ("r", [], TEVar "'a")) :: !fields;
  rec_order := ("r", ["f0"; "f1"; "f2"; "f3"; "f4"; "f5"]) :: !rec_order;
  fields := ("u", ("s", [], TEVar "'a")) :: ("w", ("s", [], TEVar "'a")) :: !fields; rec_order := ("s", ["u"; "w"]) :: !rec_order;
  let rec args k = if k = 0 then [] else TEVar "'a" :: args (k - 1) in
  let decl t lo hi =
    let l = ref [] in for i = hi - 1 downto lo do let (c, a) = array_get ctors i in l := c :: !l; constructors := (c, (t, [], args a)) :: !constructors done;
    type_ctors := (t, !l) :: !type_ctors in
  decl "t" 0 5; decl "u" 9 16; decl "v" 16 23;
  externals := ("raise", (1, 91, 1)) :: !externals;
  let rec all k = if k < 11 then begin (let (x, d, _) = array_get prims k in externals := (x, d) :: !externals); all (k + 1) end in all 0;
  img_mode := true;
  for i = 1 to 200000 do
    globals := [("g1", 2049); ("a", 7); ("g0", 2048)]; next_global := 3000 + rnd 100;
    cp := 1 + rnd 70000; literals := [];
    let start = !cp and slot = !next_global and kind = rnd 6 in
    let e = match gen (rnd 6) with
      | Let (_, x, _, Var y) when string_equal x y -> Int 0
      | LetRecs (_, Var _) -> Int 0
      | e -> e in   (* those are let phrases *)
    (if kind = 0 then begin
       (* a top-level let rec *)
       let rec funs k b = if k = 0 then b else Fun (array_get names (rnd 6), funs (k - 1) b) in
       let l = [("f", funs (1 + rnd 3) (gen (rnd 5))); ("g", funs (1 + rnd 5) e)] in
       let r = run_phrase_body (LetRecs (l, Var "f")) "" in
       let rec all l = match l with [] -> () | (_, a) :: r -> show a; all r in
       lits (); puts "Q "; all l; put_int (slot + count_list !literals); sp (); put_int start; puts " :";
       (match r with
        | Err _ -> puts " none"
        | Ok _ -> for k = start to !cp - 1 do sp (); put_int (code_rd k land 0xFFFFFFFF) done)
     end else begin
       let islet = kind < 3 in
       let r = run_phrase_body (if islet then Let (false, "zz", e, Var "zz") else e) "" in
       lits (); show e; put_int (if islet then slot + count_list !literals else 0 - 1); sp (); put_int start; puts " :";
       (match r with
        | Err _ -> puts " none"
        | Ok _ -> for k = start to !cp - 1 do sp (); put_int (code_rd k land 0xFFFFFFFF) done)
     end);
    putc '\n'
  done
