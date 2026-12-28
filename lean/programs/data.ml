(* Blocks: tuples, records with mutable fields, lists, trees, variants with constant and block cases (SWITCH),
   module blocks and their fields, physical equality, integer division. *)
external ( + ) : int -> int -> int = "%addint"
external ( - ) : int -> int -> int = "%subint"
external ( * ) : int -> int -> int = "%mulint"
external ( / ) : int -> int -> int = "%divint"
external ( mod ) : int -> int -> int = "%modint"
external ( land ) : int -> int -> int = "%andint"
external ( < ) : int -> int -> bool = "%lessthan"
external ( == ) : 'a -> 'a -> bool = "%eq"
type e = Zero | One | Two | Num of int | Add of e * e | Mul of e * e | Neg of e | If of e * e * e * int | Wide of int * int * int * int * int * int
let rec ev = function
  | Zero -> 0 | One -> 1 | Two -> 2 | Num n -> n | Add (a, b) -> ev a + ev b | Mul (a, b) -> (ev a * ev b) land 0xFFFF
  | Neg a -> 0 - ev a | If (c, a, b, k) -> if ev c < k then ev a else ev b | Wide (a, b, c, d, e, f) -> a + b - c + d * e - f
let rec build n = if n < 1 then One else match n mod 8 with
  | 0 -> Add (build (n / 2), Num n) | 1 -> Mul (Two, build (n - 1)) | 2 -> Neg (build (n / 3)) | 3 -> If (build (n / 4), Zero, build (n - 2), n)
  | 4 -> Wide (n, n + 1, n + 2, n * 2, 5, 6) | 5 -> Two | 6 -> Num (0 - n) | _ -> Add (build (n / 2), build (n / 3))
type r = { mutable a : int; mutable b : int; mutable c : e; mutable d : int; mutable e : int; mutable f : int; g : int }
type tree = Leaf | Node of tree * int * tree
let rec insert x = function Leaf -> Node (Leaf, x, Leaf)
  | Node (l, y, r) as t -> if x < y then Node (insert x l, y, r) else if y < x then Node (l, y, insert x r) else t
let rec sum = function Leaf -> 0 | Node (l, x, r) -> sum l + x + sum r
let rec map f = function [] -> [] | x :: l -> let y = f x in y :: map f l
let rec fold f acc = function [] -> acc | x :: l -> fold f (f acc x) l
let rec rev acc = function [] -> acc | x :: l -> rev (x :: acc) l
module M = struct let x = 41 let y = [1; 2; 3] let z = (1, (2, 3)) let u = fun a -> a + x let v = 5 let w = 6 end
module F (X : sig val x : int val u : int -> int end) = struct let k = X.u X.x let g n = X.u n + k end
module A = F (M)
module B = F (struct let x = A.k let u n = A.g n - 1 end)
let rec work n acc =
  if n < 1 then acc else begin
    let t = build n in
    let r = { a = n; b = acc; c = t; d = 1; e = 2; f = 3; g = 4 } in
    r.a <- r.b + r.d; r.b <- ev r.c; r.d <- r.a * 3; r.e <- r.d - 1; r.f <- r.e / 7; r.c <- Num (r.f mod 5);
    let l = map (fun x -> x + n) (rev M.y M.y) in
    let tr = fold (fun t x -> insert (x * 7 mod 31) t) Leaf (rev [n; n * 5; n * 11] l) in
    let same = if t == Zero then 1 else if r.c == One then 2 else 3 in
    let (p, (q, s)) = M.z in
    work (n - 1) ((r.a + r.b + ev r.c + r.f + r.g + fold (fun a b -> a + b) 0 l + sum tr + same + p + q + s + M.v + M.w + B.g n) land 0xFFFFF)
  end
let result = work 60 7
