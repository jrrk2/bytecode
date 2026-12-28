(* exceptions: caught near and far, raised again, in loops and in tail position, by division, and with collections while handlers are installed *)
external ( + ) : int -> int -> int = "%addint"
external ( - ) : int -> int -> int = "%subint"
external ( * ) : int -> int -> int = "%mulint"
external ( / ) : int -> int -> int = "%divint"
external ( mod ) : int -> int -> int = "%modint"
external ( = ) : int -> int -> bool = "%eq"
external int_in : string -> int = "%identity"      (* the predefined exceptions need no C call to be made *)
external str_of : int -> string = "%identity"
external ( == ) : 'a -> 'a -> bool = "%eq"
external ( != ) : 'a -> 'a -> bool = "%noteq"
external raise : exn -> 'a = "%raise"
external reraise : exn -> 'a = "%reraise"
external raise_notrace : exn -> 'a = "%raise_notrace"
type 'a ref = { mutable contents : 'a }
let rec build n = if n = 0 then [] else (n, [n; n + 1]) :: build (n - 1)
let rec sum l = match l with [] -> 0 | (a, [b; c]) :: r -> a + b * c + sum r | _ -> raise Not_found
let rec deep n = if n = 0 then raise (Failure (str_of 7)) else 1 + deep (n - 1)
let safe f x = try f x with Failure k -> let k = int_in k in k * 100 | Not_found -> 1
let div a b = try a / b with Division_by_zero -> 0 - a
let md a b = try a mod b with _ -> 77
let again n = try (try deep n with Not_found -> 5) with Failure k -> let k = int_in k in k + n
let thrice n = try (try (try deep n with Failure k -> let k = int_in k in raise (Failure (str_of (k + 1)))) with (Failure _) as e -> reraise e) with Failure k -> let k = int_in k in k
let quiet n = try raise_notrace (Failure (str_of n)) with Failure k -> let k = int_in k in k + 1
let many a b c d e = try if a = 0 then raise (Failure (str_of e)) else a + b + c + d + e with Failure k -> let k = int_in k in k - d
let over f = let k = try f 0 with Failure k -> int_in k in fun b -> k * b        (* the handler gives back the arguments that wait *)
let thrower _ = raise (Failure (str_of 9))
let l1 = [1] and l2 = [1]
let same a b = (if a == b then 1 else 2) + (if a != b then 10 else 20)
let part = many 0 1
let r = { contents = 0 }
let () =
  let i = { contents = 0 } in
  while (if i.contents = 60 then false else true) do
    let l = build 12 in
    r.contents <- r.contents + (try sum l + safe deep i.contents + (let m = build 9 in if i.contents mod 3 = 0 then raise (Failure (str_of (sum m))) else sum m)
                                with Failure k -> let k = int_in k in k + sum l);
    r.contents <- (r.contents + div i.contents (i.contents mod 4) + md 9 (i.contents mod 2) + again 5 + thrice 4 + quiet i.contents + part 2 3 4 + over thrower 11 + same l1 l2 + 3 * same l1 l1) mod 100000;
    i.contents <- i.contents + 1
  done
let last = try 1 / 0 with Division_by_zero -> r.contents
let () = raise (Invalid_argument (str_of last))
