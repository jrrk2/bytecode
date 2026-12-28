(* Closures: free variables of every count, mutual recursion with variables (CLOSUREREC, OFFSETCLOSURE forms). *)
external ( + ) : int -> int -> int = "%addint"
external ( - ) : int -> int -> int = "%subint"
external ( * ) : int -> int -> int = "%mulint"
external ( land ) : int -> int -> int = "%andint"
external ( lxor ) : int -> int -> int = "%xorint"
external ( = ) : int -> int -> bool = "%equal"
let family a b c d e f =
  let g0 () = 1 in
  let g1 x = x + a in let g2 x = x + a * b in let g3 x = x + a * b - c in
  let g4 x = x + a * b - c * d in let g5 x = x + a * b - c * d + e in
  let g6 x = x + a * b - c * d + e * f in
  let k x y z = let h () = ((x + y) * z) lxor g1 x in h () + g6 y - z in
  g0 () + g1 1 + g2 2 + g3 3 + g4 4 + g5 5 + g6 6 + k a b c + k d e f
let parity k =
  let rec even n = if n = 0 then k else odd (n - 1)
  and odd n = if n = 0 then 0 - k else even (n - 1) in
  even k + odd k
let three a b c n =
  let rec f n = if n = 0 then a else g (n - 1) + h (n - 1)
  and g n = if n = 0 then b else h (n - 1) - f (n - 1)
  and h n = if n = 0 then c else let r = f in r (n - 1) + pick 0 n (n - 1)
  and pick i m n = (if i = 0 then f else if i = 1 then g else h) (if n = 0 then 0 else n - 1) + m * a
  and self n = if n = 0 then 0 else self (n - 1) + b in
  f n + g n + h n + pick 1 n n + pick 2 n n + self n
let rec down n = if n = 0 then 0 else 1 + down (n - 1)
let rec loop n acc = if n = 0 then acc else
  loop (n - 1) ((acc + family n 2 3 n 5 6 + parity n + three 1 n 3 (n land 7) + down n) land 0xFFFFFF)
let r = loop 15 0
