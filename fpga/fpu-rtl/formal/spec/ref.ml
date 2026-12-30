(* reads "op a b", writes "op a b want": what Rocq's SpecFloat says *)
module Q = Z
open Sf
module Z = Q
let zi = Z.of_int
let mask = 0xfffffffffffffL
let of_bits x = let s = Int64.compare x 0L < 0 and e = Int64.to_int (Int64.logand (Int64.shift_right_logical x 52) 2047L) and f = Int64.logand x mask in
  if e = 2047 then (if f = 0L then S754_infinity s else S754_nan)
  else if e = 0 then (if f = 0L then S754_zero s else S754_finite (s, Z.of_int64 f, zi (-1074)))
  else S754_finite (s, Z.of_int64 (Int64.logor f 0x10000000000000L), zi (e - 1075))
let to_bits r = let sg s x = if s then Int64.logor x Int64.min_int else x in match r with
  | S754_zero s -> sg s 0L | S754_infinity s -> sg s 0x7ff0000000000000L | S754_nan -> 0x7ff8000000000000L
  | S754_finite (s, m, e) -> let m = Z.to_int64 m and e = Z.to_int e in
    if Int64.logand m 0x10000000000000L = 0L then (assert (e = -1074); sg s m) else sg s (Int64.logor (Int64.shift_left (Int64.of_int (e + 1075)) 52) (Int64.logand m mask))
let hex s = Int64.of_string ("0x" ^ s)
let () = try while true do
    let l = input_line stdin in
    match String.split_on_char ' ' l with
    | op :: a :: b :: _ -> let x = of_bits (hex a) and y = of_bits (hex b) in let bo b = if b then 1L else 0L in
      let w = match op with "0" -> to_bits (add0 x y) | "1" -> to_bits (sub0 x y) | "2" -> to_bits (mul0 x y) | "3" -> to_bits (div x y) | "4" -> to_bits (sqrt x)
        | "5" -> bo (ltb0 x y) | "6" -> bo (leb0 x y) | _ -> bo (eqb0 x y) in
      Printf.printf "%s %s %s %Lx\n" op a b w
    | _ -> () done with End_of_file -> ()
