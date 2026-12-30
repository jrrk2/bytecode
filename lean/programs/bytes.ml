(* Strings that are made and changed: caml_create_bytes, SETBYTESCHAR, GETBYTESCHAR, GETSTRINGCHAR (this machine checks their index), caml_bytes_set, and what is made of them; with enough garbage for
   the collector.  Ends with an exception that nothing handles, its payload a check of all that went before. *)
type 'a ref = { mutable contents : 'a }
external ( ! ) : 'a ref -> 'a = "%field0"
external ( := ) : 'a ref -> 'a -> unit = "%setfield0"
external ( + ) : int -> int -> int = "%addint"
external ( - ) : int -> int -> int = "%subint"
external ( * ) : int -> int -> int = "%mulint"
external ( land ) : int -> int -> int = "%andint"
external ( < ) : int -> int -> bool = "%lessthan"
external ( = ) : int -> int -> bool = "%equal"
external raise : exn -> 'a = "%raise"
external create : int -> bytes = "caml_create_bytes"
external set : bytes -> int -> int -> unit = "%bytes_unsafe_set"
external get : bytes -> int -> int = "%bytes_unsafe_get"
external cset : bytes -> int -> int -> unit = "caml_bytes_set"
external cget : bytes -> int -> int = "caml_bytes_get"
external uget : string -> int -> int = "%string_unsafe_get"
external sget : string -> int -> int = "caml_string_get"
external slen : string -> int = "%string_length"
external blen : bytes -> int = "%bytes_length"
external str : bytes -> string = "%bytes_to_string"
external eq : string -> string -> bool = "caml_string_equal"
external make : int -> 'a -> 'a array = "caml_make_vect"
external aget : 'a array -> int -> 'a = "caml_array_get"
external aset : 'a array -> int -> 'a -> unit = "caml_array_set"
external identity : 'a -> 'b = "%identity"
let sum = { contents = 0 }
let note x = sum := (!sum * 31 + x) land 0xFFFFFF
let nb b = note (if b then 1 else 2)
let ( ^ ) a b =
  let n = slen a in let m = slen b in let r = create (n + m) in
  for i = 0 to n - 1 do set r i (sget a i) done;
  for i = 0 to m - 1 do set r (n + i) (sget b i) done;
  str r
let () =
  for n = 0 to 13 do
    let b = create n in
    note (blen b); note (slen (str b));
    for i = 0 to n - 1 do note (get b i) done;                          (* zeros *)
    for i = 0 to n - 1 do set b i (i * 77 - 300) done;                  (* the low byte of each *)
    for i = 0 to n - 1 do note (get b i); note (uget (str b) i); note (sget (str b) i) done;
    note (blen b);
    let s = str b in
    for i = 0 to n - 1 do let old = get b i in set b i (old + 1); nb (eq s (str b)); note (uget s i); set b i old done;
    let c = create n in
    for i = n - 1 downto 0 do nb (eq s (str c)); set c i (get b i) done;
    nb (eq s (str c))
  done;
  let tryc n = note (try blen (create n) with Invalid_argument s -> 1000 + slen s) in
  tryc (0 - 1); tryc (0 - 0x3FFFFFFF - 1); tryc 262140; tryc 262144; tryc 0x3FFFFFFF;
  (* inside and outside the string: nothing else changes, and each access outside raises *)
  for n = 0 to 9 do
    let b = create n in let near = create n in
    let at i =
      note (try get b i with Invalid_argument s -> 1000 + slen s);
      note (try uget (str b) i with Invalid_argument s -> 2000 + slen s);
      note (try cget b i with Invalid_argument s -> 3000 + slen s);
      note (try set b i (i + 65); 1 with Invalid_argument s -> 4000 + slen s);
      note (try cset near i (i + 66); 1 with Invalid_argument s -> 5000 + slen s);
      note (blen b); note (blen near);
      for j = 0 to n - 1 do note (get b j); note (cget near j) done in
    for i = 0 - 5 to n + 5 do at i done;
    at 262143; at 262144; at 1048576; at 0x3FFFFFFF; at (0 - 0x3FFFFFFF - 1); at (0 - 0x3FFFFFFF); at (0 - 1048576)
  done;
  let kept = make 8 "" in
  for r = 1 to 40 do
    let k = r land 7 in
    let s = aget kept k ^ (aget kept ((r * 3) land 7) ^ "x-y") in
    aset kept k (if 60 < slen s then "ab" else s);
    let t = aget kept ((r * 5) land 7) in
    note (slen t); for i = 0 to slen t - 1 do note (uget t i) done;
    nb (eq t (t ^ "")); nb (eq (t ^ "a") (t ^ "b"))
  done;
  raise (Invalid_argument (identity !sum))
