(* Handwritten and unproved: only number conversion, printing and the checks.

   build.sh appends this to the extracted code to make coq_fact.ml.  No Stdlib (the VM runs
   ocamlc -nopervasives programs), so the few operators used are declared here. *)

type chan
external open_out : int -> chan = "caml_ml_open_descriptor_out"
external output_char : chan -> char -> unit = "caml_ml_output_char"
external flush : chan -> unit = "caml_ml_flush"
external ( + ) : int -> int -> int = "%addint"
external ( - ) : int -> int -> int = "%subint"
external ( * ) : int -> int -> int = "%mulint"
external ( / ) : int -> int -> int = "%divint"
external ( mod ) : int -> int -> int = "%modint"
external ieq : int -> int -> bool = "%eq"
external ilt : int -> int -> bool = "%lessthan"
external char_of_digit : int -> char = "%identity"
external length : string -> int = "%string_length"
external get : string -> int -> char = "%string_safe_get"
external string_equal : string -> string -> bool = "caml_string_equal"

let out = open_out 1
let rec puts_from s i = if ilt i (length s) then (output_char out (get s i); puts_from s (i + 1))
let puts s = puts_from s 0

let rec nat_of_int n = if ieq n 0 then O else S (nat_of_int (n - 1))
let rec pos_of_int n =
  if ieq n 1 then XH
  else if ieq (n mod 2) 1 then XI (pos_of_int (n / 2)) else XO (pos_of_int (n / 2))
let z_of_int n =
  if ieq n 0 then Z0 else if ilt 0 n then Zpos (pos_of_int n) else Zneg (pos_of_int (0 - n))

(* Decimal digits, least significant first, so nothing is limited to the machine word. *)
let rec dbl c = function
  | [] -> if ieq c 0 then [] else [c]
  | d :: r -> let v = 2 * d + c in (v mod 10) :: dbl (v / 10) r
let rec digits = function
  | XH -> [1] | XO p -> dbl 0 (digits p) | XI p -> dbl 1 (digits p)
let rec put_digits = function [] -> () | d :: r -> put_digits r; output_char out (char_of_digit (48 + d))
let put_z = function
  | Z0 -> puts "0" | Zpos p -> put_digits (digits p) | Zneg p -> puts "-"; put_digits (digits p)

let show n =
  puts "fact "; put_z (z_of_int n); puts " = ";
  (match eval (nat_of_int 1000) (fact_calc (z_of_int n)) with
   | Some (Tm_nat z) -> put_z z
   | Some _ -> puts "not a number"
   | None -> puts "out of fuel");
  puts "\n"
let rec show_to i n = if ilt n i then () else (show i; show_to (i + 1) n)

let () =
  show_to 0 10; show 25; show (0 - 1);
  (* The term whose type the original reduce changed: it must come back as it was. *)
  let i n = nat_of_int n and nn = Ty_arrow (Ty_Nat, Ty_Nat) in
  (match reduce (Tm_abs (i 1, Ty_Nat, Tm_app
      (Tm_abs (i 0, nn, Tm_abs (i 1, nn, Tm_var (i 0))),
       Tm_abs (i 2, Ty_Nat, Tm_var (i 1))))) with
   | Tm_abs (_, _, Tm_app (Tm_abs _, Tm_abs _)) -> puts "capture example unchanged\n"
   | _ -> puts "capture example CHANGED\n");
  flush out
