(* more live memory than the block RAM heap has: a table of 200 lists of 5000, summed; then garbage enough to collect *)
external ( + ) : int -> int -> int = "%addint"  external ( - ) : int -> int -> int = "%subint"  external ( * ) : int -> int -> int = "%mulint"
external ( / ) : int -> int -> int = "%divint"  external ( mod ) : int -> int -> int = "%modint"  external ( = ) : int -> int -> bool = "%equal"
external ( < ) : int -> int -> bool = "%lessthan"  external ( land ) : int -> int -> int = "%andint"
external set : 'a array -> int -> 'a -> unit = "%array_safe_set"  external get : 'a array -> int -> 'a = "%array_safe_get"  external make : int -> 'a -> 'a array = "caml_make_vect"
type out external out_desc : int -> out = "caml_ml_open_descriptor_out"  external output_char : out -> char -> unit = "caml_ml_output_char"  external chr : int -> char = "%identity"
type 'a ref = { mutable contents : 'a }  external ( ! ) : 'a ref -> 'a = "%field0"  external ( := ) : 'a ref -> 'a -> unit = "%setfield0"  external ref : 'a -> 'a ref = "%makemutable"
external flush : out -> unit = "caml_ml_flush"
external len : string -> int = "%string_length"  external sget : string -> int -> char = "%string_safe_get"
let o = out_desc 1
let puts s = for i = 0 to len s - 1 do output_char o (sget s i) done
let rec dec n = if 9 < n then dec (n / 10); output_char o (chr (48 + n mod 10))
let rec build n acc = if n = 0 then acc else build (n - 1) (n :: acc)
let rec sum l acc = match l with [] -> acc | x :: r -> sum r ((acc + x) land 0xFFFFFF)
let t = make 200 []
let () =
  for i = 0 to 199 do set t i (build 5000 [i]) done;
  let s = ref 0 in for i = 0 to 199 do s := (!s + sum (get t i) 0) land 0xFFFFFF done;
  puts "1000000 cells: "; dec !s; puts "\n";
  for k = 1 to 300 do s := (!s + sum (build 2000 [k; 0]) 0) land 0xFFFFFF done;
  set t 7 []; for i = 0 to 199 do s := (!s + sum (get t i) 0) land 0xFFFFFF done;
  puts "after churning: "; dec !s; puts "\n"; flush o
