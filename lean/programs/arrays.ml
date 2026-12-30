(* Arrays and strings through the C primitives that the machine does itself, and their bounds errors.  Ends with an exception that nothing
   handles, its payload a check of all that went before. *)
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
external length : 'a array -> int = "%array_length"
external get : 'a array -> int -> 'a = "caml_array_get"
external set : 'a array -> int -> 'a -> unit = "caml_array_set"
external get_addr : 'a array -> int -> 'a = "caml_array_get_addr"
external set_addr : 'a array -> int -> 'a -> unit = "caml_array_set_addr"
external make : int -> 'a -> 'a array = "caml_make_vect"
external ug : int array -> int -> int = "%array_unsafe_get"            (* GETVECTITEM and SETVECTITEM: this machine checks their index *)
external us : int array -> int -> int -> unit = "%array_unsafe_set"
external ub : int array array -> int -> int array = "%array_unsafe_get"
external usb : int array array -> int -> int array -> unit = "%array_unsafe_set"
external slen : string -> int = "%string_length"
external blen : string -> int = "caml_ml_bytes_length"
external sget : string -> int -> int = "caml_string_get"
external bget : string -> int -> int = "caml_bytes_get"
external eq : string -> string -> bool = "caml_string_equal"
external ne : string -> string -> bool = "caml_string_notequal"
external identity : 'a -> 'b = "%identity"
type l = Nil | Cons of int array * l
let sum = { contents = 0 }
let note x = sum := (!sum * 31 + x) land 0xFFFFFF
let nb b = note (if b then 1 else 2)
let tryi f x = note (try f x with Invalid_argument s -> 1000 + slen s)
let str (s : string) = s and int (n : int) = n          (* so that the arrays are not constants, which would be copied by a C call *)
let words = [| str ""; "a"; "ab"; "abc"; "abcd"; "abcde"; "abcdefg"; "abcdefgh"; "abcdefgx"; "\255\254\000\001"; "index out of bounds" |]
let () =
  let a = [| int 5; 6; 7 |] in
  for i = 0 - 2 to 5 do tryi (get a) i; tryi (get_addr a) i done;
  for i = 0 - 2 to 5 do tryi (fun i -> set a i (i * i); 1) i; tryi (fun i -> set_addr a i (i + 9); 2) i done;
  tryi (get a) 0x3FFFFFFF; tryi (get a) (0 - 0x3FFFFFFF - 1); tryi (fun i -> set a i 3; 0) (0 - 0x3FFFFFFF - 1);
  for i = 0 to 2 do note (get a i) done;
  for n = 0 to 7 do                                       (* inside and outside: nothing else changes *)
    let v = make n 1 in let near = make n 2 in
    let at i =
      tryi (fun i -> ug v i) i; tryi (fun i -> us v i (i * 3 + n); 1) i; tryi (fun i -> us near i (i + 40); 2) i;
      note (length v); note (length near);
      for j = 0 to n - 1 do note (ug v j); note (get near j) done in
    for i = 0 - 4 to n + 4 do at i done;
    at 65535; at 65536; at 262143; at 262144; at 0x3FFFFFFF; at (0 - 0x3FFFFFFF - 1); at (0 - 0x3FFFFFFF); at (0 - 262144)
  done;
  let e = [| |] in
  note (length e); tryi (get e) 0;
  for i = 0 to 10 do
    let s = get_addr words i in
    note (slen s); note (blen s);
    for j = 0 - 1 to slen s + 4 do tryi (sget s) j; tryi (bget s) j done;
    for k = 0 to 10 do nb (eq s (get words k)); nb (ne (get words k) s) done
  done;
  tryi (sget "abc") 0x3FFFFFFF; tryi (sget "abc") (0 - 0x3FFFFFFF - 1);
  for n = 0 - 2 to 9 do
    tryi (fun n -> let v = make n (n + 3) in note (length v); for i = 0 to length v - 1 do note (get v i); set v i i done; for i = 0 to length v - 1 do note (get v i) done; 7) n
  done;
  tryi (fun n -> length (make n 0)) 65536; tryi (fun n -> length (make n 0)) 0x3FFFFFFF; tryi (fun n -> length (make n 0)) (0 - 0x3FFFFFFF - 1);
  (* arrays of arrays, with enough garbage for the collector *)
  let grid = make 8 [| 0 |] in
  for r = 1 to 60 do
    set grid (r land 7) (make (r land 15) r);
    usb grid ((r * 3) land 7) (make (r land 3) r); tryi (fun k -> length (ub grid k)) ((r land 15) - 3);
    let row = ub grid ((r * 5) land 7) in
    note (length row); if 0 < length row then note (get row (length row - 1));
    let rec build n = if n = 0 then Nil else Cons (make n n, build (n - 1)) in
    let rec total l = match l with Nil -> 0 | Cons (v, r) -> length v + get v 0 + total r in
    note (total (build (r land 7)));
    nb (eq (get_addr words (r land 7)) "abc")
  done;
  raise (Invalid_argument (identity !sum))
