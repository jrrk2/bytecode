(* Fills the heap: the run ends where the collector would start. *)
external ( + ) : int -> int -> int = "%addint"
type l = Nil | Cons of int * l
let rec go n l = go (n + 1) (if n == 5 then Nil else Cons (n, Cons (n + 1, l)))
and ( == ) (a : int) b = false
let _ = go 0 Nil
