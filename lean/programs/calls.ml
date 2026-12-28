(* Calls of every shape: known arity, partial and over-application, tail calls that shrink and grow the frame,
   curried closures applied piece by piece. *)
external ( + ) : int -> int -> int = "%addint"
external ( - ) : int -> int -> int = "%subint"
external ( * ) : int -> int -> int = "%mulint"
external ( land ) : int -> int -> int = "%andint"
external ( < ) : int -> int -> bool = "%lessthan"
let f1 a = a + 1
let f2 a b = a - b * 2
let f3 a b c = a + b * 3 - c
let f5 a b c d e = a + b * 2 + c * 3 + d * 5 + e * 7
let f8 a b c d e f g h = a + b * 2 + c * 3 + d * 5 + e * 7 + f * 11 + g * 13 + h * 17
let f10 a b c d e f g h i j = f8 a b c d e f g h - i * 19 + j * 23
let apply1 f a = f a
let apply2 f a b = f a b
let apply3 f a b c = f a b c
let apply4 f a b c d = f a b c d
let apply5 f a b c d e = f a b c d e
let apply7 f a b c d e g h = f a b c d e g h
let apply8 f a b c d e g h i = f a b c d e g h i
let ( |> ) x f = f x
let twice f x = f (f x)
let compose f g x = f (g x)
let rec grow n a = if n < 1 then a else grow2 (n - 1) a n
and grow2 n a b = if n < 1 then a + b else grow3 (n - 1) a b n
and grow3 n a b c = if n < 1 then a + b + c else grow4 (n - 1) a b c n
and grow4 n a b c d = if n < 1 then a + b + c + d else grow8 (n - 1) a b c d n a b
and grow8 n a b c d e f g = if n < 1 then f8 n a b c d e f g else grow (n - 1) ((a + b + c + d + e + f + g) land 1023)
(* called with arguments to spare, these make a call before they return: the frame holds extra_args *)
let late a = let x = f1 a in let y = f2 x a in fun b -> x + y * b
let later a b = let g = late (f1 b) in fun c -> fun d e -> g c - d * e + a
let rec many n acc =
  if n < 1 then acc
  else begin
    let p5 = f5 n in let p5b = p5 2 3 in let p10 = f10 1 2 3 in let p10b = p10 n 5 in
    let s = apply1 f1 n + apply2 f2 n 3 + apply3 f3 1 n 2 + apply5 f5 1 2 3 4 n + p5b 4 5 + p10b 6 7 8 9 n in
    let s = s + apply2 (apply3 f5 1 n 3) 4 5 + apply1 (apply7 f8 1 2 3 4 5 6 n) 8 + apply8 f8 n 1 2 3 4 5 6 7 in
    let s = s + twice (twice (f2 n)) 5 + compose f1 (f2 3) n + (n |> f3 1 2) + apply4 (fun a b -> fun c d -> a * c - b * d) n 2 3 4 in
    let s = s + apply3 (fun a -> let k = a * 2 in fun b c -> k + b - c + n) 1 2 3 + apply2 (apply2 f3 1) 2 3 in
    let s = s + apply2 late n 3 + apply5 later n 2 3 4 5 + apply4 (later 1) n 3 4 5 + later n n n n n in
    many (n - 1) ((acc + s + grow n 1) land 0xFFFFF)
  end
let r = many 12 0
let _ = many 5 r
