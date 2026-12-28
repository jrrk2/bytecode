(* One empty block, shared by many: copied again for every reference it would outgrow its half of the heap. *)
external ( + ) : int -> int -> int = "%addint"
external ( < ) : int -> int -> bool = "%lessthan"
type e = int array
type l = Nil | Cons of e * e * e * e * e * e * e * l
type i = I | J of int * i
let rec build e n l = if n < 1 then l else build e (n + (-1)) (Cons (e, e, e, e, e, e, e, l))
let keep = build [||] 60 Nil
let rec churn n = if n < 1 then 0 else (let _ = J (n, J (n, I)) in churn (n + (-1)))
let r = churn 900
let rec len l n = match l with Nil -> n | Cons (_, _, _, _, _, _, _, r) -> len r (n + 1)
let count = len keep 0
