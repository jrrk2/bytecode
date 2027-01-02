(* What HOL Light's kernel needs of OCaml's library and of lib.ml, for a processor with no structural comparison and no string concatenation. *)
type out_channel
external ( + ) : int -> int -> int = "%addint" external ( - ) : int -> int -> int = "%subint" external ( / ) : int -> int -> int = "%divint" external ( mod ) : int -> int -> int = "%modint"
external ( = ) : int -> int -> bool = "%eq" external ( <> ) : int -> int -> bool = "%noteq"
external ( < ) : int -> int -> bool = "%ltint" external ( > ) : int -> int -> bool = "%gtint" external ( <= ) : int -> int -> bool = "%leint"
external ( == ) : 'a -> 'a -> bool = "%eq" external ( && ) : bool -> bool -> bool = "%sequand" external ( || ) : bool -> bool -> bool = "%sequor" external not : bool -> bool = "%boolnot"
type 'a ref = { mutable contents : 'a }
external ref : 'a -> 'a ref = "%makemutable" external ( ! ) : 'a ref -> 'a = "%field0" external ( := ) : 'a ref -> 'a -> unit = "%setfield0"
external raise : exn -> 'a = "%raise" external fst : 'a * 'b -> 'a = "%field0" external snd : 'a * 'b -> 'b = "%field1"
external string_length : string -> int = "%string_length" external sget : string -> int -> char = "%string_safe_get" external code : char -> int = "%identity" external chr : int -> char = "%identity"
external create_bytes : int -> bytes = "caml_create_bytes" external bset : bytes -> int -> char -> unit = "%bytes_safe_set" external to_string : bytes -> string = "%bytes_to_string"
external output_char : out_channel -> char -> unit = "caml_ml_output_char" external open_out_fd : int -> out_channel = "caml_ml_open_descriptor_out"
let stdout = open_out_fd 1
let print_char c = output_char stdout c
let print_string s = for i = 0 to string_length s - 1 do print_char (sget s i) done
let rec print_int n = if n > 9 then print_int (n / 10); print_char (chr (48 + n mod 10))
let ( ^ ) a b = let n = string_length a in let m = string_length b in let r = create_bytes (n + m) in
  for i = 0 to n - 1 do bset r i (sget a i) done; for i = 0 to m - 1 do bset r (n + i) (sget b i) done; to_string r
let cmp_string a b = let n = string_length a in let m = string_length b in
  let rec go i = if i = n then (if i = m then 0 else -1) else if i = m then 1 else let c = code (sget a i) - code (sget b i) in if c <> 0 then c else go (i + 1) in go 0
module String = struct let rec concat s l = match l with [] -> "" | [x] -> x | x :: r -> x ^ s ^ concat s r end
let failwith s = raise (Failure s)
let compose f g x = f (g x)
let rec length l = match l with [] -> 0 | _ :: t -> 1 + length t
let rec map f l = match l with [] -> [] | h :: t -> let y = f h in y :: map f t
let rec ( @ ) a b = match a with [] -> b | h :: t -> h :: (t @ b)
let is_nil l = match l with [] -> true | _ -> false
let can f x = try (let _ = f x in true) with Failure _ -> false
let rec itlist f l b = match l with [] -> b | h :: t -> f h (itlist f t b)
let rec exists p l = match l with [] -> false | h :: t -> p h || exists p t
let rec forall p l = match l with [] -> true | h :: t -> p h && forall p t
let rec filter p l = match l with [] -> l | h :: t -> let t' = filter p t in if p h then (if t' == t then l else h :: t') else t'
let rec partition p l = match l with [] -> [], l | h :: t -> let y, n = partition p t in if p h then h :: y, n else y, h :: n
let rec sort c l = match l with [] -> [] | p :: r -> let a, b = partition (c p) r in sort c b @ (p :: sort c a)
let rec qmap f l = match l with h :: t -> let h' = f h in let t' = qmap f t in if h' == h && t' == t then l else h' :: t' | _ -> l
let rec assoc a l = match l with (x, y) :: t -> if cmp_string x a = 0 then y else assoc a t | [] -> failwith "find"
let mem_by c x l = exists (fun y -> c x y = 0) l
let union_by c a b = itlist (fun x l -> if mem_by c x l then l else x :: l) a b
let subtract_by c a b = filter (fun x -> not (mem_by c x b)) a
let subset_by c a b = forall (fun x -> mem_by c x b) a
let rec rev_assocd_by c a l d = match l with [] -> d | (x, y) :: t -> if c y a = 0 then x else rev_assocd_by c a t d
let rec cmp_list c a b = match a, b with [], [] -> 0 | [], _ -> -1 | _, [] -> 1 | x :: s, y :: t -> let d = c x y in if d <> 0 then d else cmp_list c s t
;;
(* ========================================================================= *)
(* Complete HOL kernel of types, terms and theorems.                         *)
(*                                                                           *)
(*       John Harrison, University of Cambridge Computer Laboratory          *)
(*                                                                           *)
(*            (c) Copyright, University of Cambridge 1998                    *)
(*              (c) Copyright, John Harrison 1998-2007                       *)
(* ========================================================================= *)


module type Hol_kernel =
  sig
      type hol_type = private
        Tyvar of string
      | Tyapp of string *  hol_type list

      type term = private
        Var of string * hol_type
      | Const of string * hol_type
      | Comb of term * term
      | Abs of term * term

      type thm

      val types: unit -> (string * int)list
      val get_type_arity : string -> int
      val new_type : (string * int) -> unit
      val mk_type: (string * hol_type list) -> hol_type
      val mk_vartype : string -> hol_type
      val dest_type : hol_type -> (string * hol_type list)
      val dest_vartype : hol_type -> string
      val is_type : hol_type -> bool
      val is_vartype : hol_type -> bool
      val tyvars : hol_type -> hol_type list
      val type_subst : (hol_type * hol_type)list -> hol_type -> hol_type
      val bool_ty : hol_type
      val aty : hol_type

      val constants : unit -> (string * hol_type) list
      val get_const_type : string -> hol_type
      val new_constant : string * hol_type -> unit
      val type_of : term -> hol_type
      val alphaorder : term -> term -> int
      val is_var : term -> bool
      val is_const : term -> bool
      val is_abs : term -> bool
      val is_comb : term -> bool
      val mk_var : string * hol_type -> term
      val mk_const : string * (hol_type * hol_type) list -> term
      val mk_abs : term * term -> term
      val mk_comb : term * term -> term
      val dest_var : term -> string * hol_type
      val dest_const : term -> string * hol_type
      val dest_comb : term -> term * term
      val dest_abs : term -> term * term
      val frees : term -> term list
      val freesl : term list -> term list
      val freesin : term list -> term -> bool
      val vfree_in : term -> term -> bool
      val type_vars_in_term : term -> hol_type list
      val variant : term list -> term -> term
      val vsubst : (term * term) list -> term -> term
      val inst : (hol_type * hol_type) list -> term -> term
      val rand: term -> term
      val rator: term -> term
      val dest_eq: term -> term * term

      val dest_thm : thm -> term list * term
      val hyp : thm -> term list
      val concl : thm -> term
      val r_REFL : term -> thm
      val r_TRANS : thm -> thm -> thm
      val r_MK_COMB : thm * thm -> thm
      val r_ABS : term -> thm -> thm
      val r_BETA : term -> thm
      val r_ASSUME : term -> thm
      val r_EQ_MP : thm -> thm -> thm
      val r_DEDUCT_ANTISYM_RULE : thm -> thm -> thm
      val r_INST_TYPE : (hol_type * hol_type) list -> thm -> thm
      val r_INST : (term * term) list -> thm -> thm
      val axioms : unit -> thm list
      val new_axiom : term -> thm
      val definitions : unit -> thm list
      val new_basic_definition : term -> thm
      val new_basic_type_definition :
              string -> string * string -> thm -> thm * thm
end;;

(* ------------------------------------------------------------------------- *)
(* This is the implementation of those primitives.                           *)
(* ------------------------------------------------------------------------- *)

module Hol : Hol_kernel = struct

  type hol_type = Tyvar of string
                | Tyapp of string *  hol_type list

  type term = Var of string * hol_type
            | Const of string * hol_type
            | Comb of term * term
            | Abs of term * term

  type thm = Sequent of (term list * term)

  let rec cmp_type a b = if a == b then 0 else match a, b with
      Tyvar s, Tyvar t -> cmp_string s t | Tyvar _, _ -> -1 | _, Tyvar _ -> 1
    | Tyapp (s, l), Tyapp (t, m) -> let c = cmp_string s t in if c <> 0 then c else cmp_list cmp_type l m
  let rec cmp_term a b = if a == b then 0 else match a, b with
      Var (s, t), Var (u, v) -> let c = cmp_string s u in if c <> 0 then c else cmp_type t v | Var _, _ -> -1 | _, Var _ -> 1
    | Const (s, t), Const (u, v) -> let c = cmp_string s u in if c <> 0 then c else cmp_type t v | Const _, _ -> -1 | _, Const _ -> 1
    | Comb (s, t), Comb (u, v) -> let c = cmp_term s u in if c <> 0 then c else cmp_term t v | Comb _, _ -> -1 | _, Comb _ -> 1
    | Abs (s, t), Abs (u, v) -> let c = cmp_term s u in if c <> 0 then c else cmp_term t v
  let union_ty = union_by cmp_type let assocd_ty = rev_assocd_by cmp_type let subset_ty = subset_by cmp_type
  let union_tm = union_by cmp_term let assocd_tm = rev_assocd_by cmp_term let subtract_tm = subtract_by cmp_term let mem_tm = mem_by cmp_term

(* ------------------------------------------------------------------------- *)
(* List of current type constants with their arities.                        *)
(*                                                                           *)
(* Initially we just have the boolean type and the function space            *)
(* constructor. Later on we add as primitive the type of individuals.        *)
(* All other new types result from definitional extension.                   *)
(* ------------------------------------------------------------------------- *)

  let the_type_constants = ref ["bool",0; "fun",2]

(* ------------------------------------------------------------------------- *)
(* Return all the defined types.                                             *)
(* ------------------------------------------------------------------------- *)

  let types() = !the_type_constants

(* ------------------------------------------------------------------------- *)
(* Lookup function for type constants. Returns arity if it succeeds.         *)
(* ------------------------------------------------------------------------- *)

  let get_type_arity s = assoc s (!the_type_constants)

(* ------------------------------------------------------------------------- *)
(* Declare a new type.                                                       *)
(* ------------------------------------------------------------------------- *)

  let new_type(name,arity) =
    if can get_type_arity name then
      failwith ("new_type: type "^name^" has already been declared")
    else the_type_constants := (name,arity)::(!the_type_constants)

(* ------------------------------------------------------------------------- *)
(* Basic type constructors.                                                  *)
(* ------------------------------------------------------------------------- *)

  let mk_type(tyop,args) =
    let arity = try get_type_arity tyop with Failure _ ->
      failwith ("mk_type: type "^tyop^" has not been defined") in
    if arity = length args then
      Tyapp(tyop,args)
    else failwith ("mk_type: wrong number of arguments to "^tyop)

  let mk_vartype v = Tyvar(v)

(* ------------------------------------------------------------------------- *)
(* Basic type destructors.                                                   *)
(* ------------------------------------------------------------------------- *)

  let dest_type =
    function
        (Tyapp (s,ty)) -> s,ty
      | (Tyvar _) -> failwith "dest_type: type variable not a constructor"

  let dest_vartype =
    function
        (Tyapp(_,_)) -> failwith "dest_vartype: type constructor not a variable"
      | (Tyvar s) -> s

(* ------------------------------------------------------------------------- *)
(* Basic type discriminators.                                                *)
(* ------------------------------------------------------------------------- *)

  let is_type = can dest_type

  let is_vartype = can dest_vartype

(* ------------------------------------------------------------------------- *)
(* Return the type variables in a type and in a list of types.               *)
(* ------------------------------------------------------------------------- *)

  let rec tyvars =
      function
          (Tyapp(_,args)) -> itlist (compose union_ty tyvars) args []
        | (Tyvar v as tv) -> [tv]

(* ------------------------------------------------------------------------- *)
(* Substitute types for type variables.                                      *)
(*                                                                           *)
(* NB: non-variables in subst list are just ignored (a check would be        *)
(* repeated many times), as are repetitions (first possibility is taken).    *)
(* ------------------------------------------------------------------------- *)

  let rec type_subst i ty =
    match ty with
      Tyapp(tycon,args) ->
          let args' = qmap (type_subst i) args in
          if args' == args then ty else Tyapp(tycon,args')
      | _ -> assocd_ty ty i ty

  let bool_ty = Tyapp("bool",[])

  let aty = Tyvar "A"

(* ------------------------------------------------------------------------- *)
(* List of term constants and their types.                                   *)
(*                                                                           *)
(* We begin with just equality (over all types). Later, the Hilbert choice   *)
(* operator is added. All other new constants are defined.                   *)
(* ------------------------------------------------------------------------- *)

  let the_term_constants =
     ref ["=",Tyapp("fun",[aty;Tyapp("fun",[aty;bool_ty])])]

(* ------------------------------------------------------------------------- *)
(* Return all the defined constants with generic types.                      *)
(* ------------------------------------------------------------------------- *)

  let constants() = !the_term_constants

(* ------------------------------------------------------------------------- *)
(* Gets type of constant if it succeeds.                                     *)
(* ------------------------------------------------------------------------- *)

  let get_const_type s = assoc s (!the_term_constants)

(* ------------------------------------------------------------------------- *)
(* Declare a new constant.                                                   *)
(* ------------------------------------------------------------------------- *)

  let new_constant(name,ty) =
    if can get_const_type name then
      failwith ("new_constant: constant "^name^" has already been declared")
    else the_term_constants := (name,ty)::(!the_term_constants)

(* ------------------------------------------------------------------------- *)
(* Finds the type of a term (assumes it is well-typed).                      *)
(* ------------------------------------------------------------------------- *)

  let rec type_of tm =
    match tm with
      Var(_,ty) -> ty
    | Const(_,ty) -> ty
    | Comb(s,_) -> (match type_of s with Tyapp("fun",[dty;rty]) -> rty)
    | Abs(Var(_,ty),t) -> Tyapp("fun",[ty;type_of t])

(* ------------------------------------------------------------------------- *)
(* Primitive discriminators.                                                 *)
(* ------------------------------------------------------------------------- *)

  let is_var = function (Var(_,_)) -> true | _ -> false

  let is_const = function (Const(_,_)) -> true | _ -> false

  let is_abs = function (Abs(_,_)) -> true | _ -> false

  let is_comb = function (Comb(_,_)) -> true | _ -> false

(* ------------------------------------------------------------------------- *)
(* Primitive constructors.                                                   *)
(* ------------------------------------------------------------------------- *)

  let mk_var(v,ty) = Var(v,ty)

  let mk_const(name,theta) =
    let uty = try get_const_type name with Failure _ ->
      failwith "mk_const: not a constant name" in
    Const(name,type_subst theta uty)

  let mk_abs(bvar,bod) =
    match bvar with
      Var(_,_) -> Abs(bvar,bod)
    | _ -> failwith "mk_abs: not a variable"

  let mk_comb(f,a) =
    match type_of f with
      Tyapp("fun",[ty;_]) when cmp_type ty (type_of a) = 0
        -> Comb(f,a)
    | _ -> failwith "mk_comb: types do not agree"

(* ------------------------------------------------------------------------- *)
(* Primitive destructors.                                                    *)
(* ------------------------------------------------------------------------- *)

  let dest_var =
    function (Var(s,ty)) -> s,ty | _ -> failwith "dest_var: not a variable"

  let dest_const =
    function (Const(s,ty)) -> s,ty | _ -> failwith "dest_const: not a constant"

  let dest_comb =
    function (Comb(f,x)) -> f,x | _ -> failwith "dest_comb: not a combination"

  let dest_abs =
    function (Abs(v,b)) -> v,b | _ -> failwith "dest_abs: not an abstraction"

(* ------------------------------------------------------------------------- *)
(* Finds the variables free in a term (list of terms).                       *)
(* ------------------------------------------------------------------------- *)

  let rec frees tm =
    match tm with
      Var(_,_) -> [tm]
    | Const(_,_) -> []
    | Abs(bv,bod) -> subtract_tm (frees bod) [bv]
    | Comb(s,t) -> union_tm (frees s) (frees t)

  let freesl tml = itlist (compose union_tm frees) tml []

(* ------------------------------------------------------------------------- *)
(* Whether all free variables in a term appear in a list.                    *)
(* ------------------------------------------------------------------------- *)

  let rec freesin acc tm =
    match tm with
      Var(_,_) -> mem_tm tm acc
    | Const(_,_) -> true
    | Abs(bv,bod) -> freesin (bv::acc) bod
    | Comb(s,t) -> freesin acc s && freesin acc t

(* ------------------------------------------------------------------------- *)
(* Whether a variable (or constant in fact) is free in a term.               *)
(* ------------------------------------------------------------------------- *)

  let rec vfree_in v tm =
    match tm with
      Abs(bv,bod) -> cmp_term v bv <> 0 && vfree_in v bod
    | Comb(s,t) -> vfree_in v s || vfree_in v t
    | _ -> cmp_term tm v = 0

(* ------------------------------------------------------------------------- *)
(* Finds the type variables (free) in a term.                                *)
(* ------------------------------------------------------------------------- *)

  let rec type_vars_in_term tm =
    match tm with
      Var(_,ty)        -> tyvars ty
    | Const(_,ty)      -> tyvars ty
    | Comb(s,t)        -> union_ty (type_vars_in_term s) (type_vars_in_term t)
    | Abs(Var(_,ty),t) -> union_ty (tyvars ty) (type_vars_in_term t)

(* ------------------------------------------------------------------------- *)
(* For name-carrying syntax, we need this early.                             *)
(* ------------------------------------------------------------------------- *)

  let rec variant avoid v =
    if not(exists (vfree_in v) avoid) then v else
    match v with
      Var(s,ty) -> variant avoid (Var(s^"'",ty))
    | _ -> failwith "variant: not a variable"

(* ------------------------------------------------------------------------- *)
(* Substitution primitive (substitution for variables only!)                 *)
(* ------------------------------------------------------------------------- *)

  let vsubst =
    let rec vsubst ilist tm =
      match tm with
        Var(_,_) -> assocd_tm tm ilist tm
      | Const(_,_) -> tm
      | Comb(s,t) -> let s' = vsubst ilist s and t' = vsubst ilist t in
                     if s' == s && t' == t then tm else Comb(s',t')
      | Abs(v,s) -> let ilist' = filter (fun (t,x) -> cmp_term x v <> 0) ilist in
                    if is_nil ilist' then tm else
                    let s' = vsubst ilist' s in
                    if s' == s then tm else
                    if exists (fun (t,x) -> vfree_in v t && vfree_in x s) ilist'
                    then let v' = variant [s'] v in
                         Abs(v',vsubst ((v',v)::ilist') s)
                    else Abs(v,s') in
    fun theta ->
      if is_nil theta then (fun tm -> tm) else
      if forall (function (t,Var(_,y)) -> cmp_type (type_of t) y = 0
                        | _ -> false) theta
      then vsubst theta else failwith "vsubst: Bad substitution list"

(* ------------------------------------------------------------------------- *)
(* Type instantiation primitive.                                             *)
(* ------------------------------------------------------------------------- *)

  exception Clash of term

  let inst =
    let rec inst env tyin tm =
      match tm with
        Var(n,ty)   -> let ty' = type_subst tyin ty in
                       let tm' = if ty' == ty then tm else Var(n,ty') in
                       if cmp_term (assocd_tm tm' env tm) tm = 0
                       then tm'
                       else raise (Clash tm')
      | Const(c,ty) -> let ty' = type_subst tyin ty in
                       if ty' == ty then tm else Const(c,ty')
      | Comb(f,x)   -> let f' = inst env tyin f and x' = inst env tyin x in
                       if f' == f && x' == x then tm else Comb(f',x')
      | Abs(y,t)    -> let y' = inst [] tyin y in
                       let env' = (y,y')::env in
                       try let t' = inst env' tyin t in
                           if y' == y && t' == t then tm else Abs(y',t')
                       with (Clash(w') as ex) ->
                       if cmp_term w' y' <> 0 then raise ex else
                       let ifrees = map (inst [] tyin) (frees t) in
                       let y'' = variant ifrees y' in
                       let z = Var(fst(dest_var y''),snd(dest_var y)) in
                       inst env tyin (Abs(z,vsubst[z,y] t)) in
    fun tyin -> if is_nil tyin then fun tm -> tm else inst [] tyin

(* ------------------------------------------------------------------------- *)
(* A few bits of general derived syntax.                                     *)
(* ------------------------------------------------------------------------- *)

  let rator tm =
    match tm with
      Comb(l,r) -> l
    | _ -> failwith "rator: Not a combination"

  let rand tm =
    match tm with
      Comb(l,r) -> r
    | _ -> failwith "rand: Not a combination"

(* ------------------------------------------------------------------------- *)
(* Syntax operations for equations.                                          *)
(* ------------------------------------------------------------------------- *)

  let safe_mk_eq l r =
    let ty = type_of l in
    Comb(Comb(Const("=",Tyapp("fun",[ty;Tyapp("fun",[ty;bool_ty])])),l),r)

  let dest_eq tm =
    match tm with
      Comb(Comb(Const("=",_),l),r) -> l,r
    | _ -> failwith "dest_eq"

(* ------------------------------------------------------------------------- *)
(* Useful to have term union modulo alpha-conversion for assumption lists.   *)
(* ------------------------------------------------------------------------- *)

  let rec ordav env x1 x2 =
    match env with
      [] -> cmp_term x1 x2
    | (t1,t2)::oenv -> if cmp_term x1 t1 = 0
                       then if cmp_term x2 t2 = 0
                            then 0 else -1
                       else if cmp_term x2 t2 = 0 then 1
                       else ordav oenv x1 x2

  let rec orda env tm1 tm2 =
    if tm1 == tm2 && forall (fun (x,y) -> cmp_term x y = 0) env then 0 else
    match (tm1,tm2) with
      Var(x1,ty1),Var(x2,ty2) -> ordav env tm1 tm2
    | Const(x1,ty1),Const(x2,ty2) -> cmp_term tm1 tm2
    | Comb(s1,t1),Comb(s2,t2) ->
          let c = orda env s1 s2 in if c <> 0 then c else orda env t1 t2
    | Abs(Var(_,ty1) as x1,t1),Abs(Var(_,ty2) as x2,t2) ->
          let c = cmp_type ty1 ty2 in
          if c <> 0 then c else orda ((x1,x2)::env) t1 t2
    | Const(_,_),_ -> -1
    | _,Const(_,_) -> 1
    | Var(_,_),_ -> -1
    | _,Var(_,_) -> 1
    | Comb(_,_),_ -> -1
    | _,Comb(_,_) -> 1

  let alphaorder = orda []

  let rec term_union l1 l2 =
    match (l1,l2) with
      ([],l2) -> l2
    | (l1,[]) -> l1
    | (h1::t1,h2::t2) -> let c = alphaorder h1 h2 in
                         if c = 0 then h1::(term_union t1 t2)
                         else if c < 0 then h1::(term_union t1 l2)
                         else h2::(term_union l1 t2)

  let rec term_remove t l =
    match l with
      s::ss -> let c = alphaorder t s in
               if c > 0 then
                 let ss' = term_remove t ss in
                 if ss' == ss then l else s::ss'
               else if c = 0 then ss else l
    | [] -> l

  let rec term_image f l =
    match l with
      h::t -> let h' = f h and t' = term_image f t in
              if h' == h && t' == t then l else term_union [h'] t'
    | [] -> l

(* ------------------------------------------------------------------------- *)
(* Basic theorem destructors.                                                *)
(* ------------------------------------------------------------------------- *)

  let dest_thm (Sequent(asl,c)) = (asl,c)

  let hyp (Sequent(asl,c)) = asl

  let concl (Sequent(asl,c)) = c

(* ------------------------------------------------------------------------- *)
(* Basic equality properties; r_TRANS is derivable but included for efficiency *)
(* ------------------------------------------------------------------------- *)

  let r_REFL tm =
    Sequent([],safe_mk_eq tm tm)

  let r_TRANS (Sequent(asl1,c1)) (Sequent(asl2,c2)) =
    match (c1,c2) with
      Comb((Comb(Const("=",_),_) as eql),m1),Comb(Comb(Const("=",_),m2),r)
        when alphaorder m1 m2 = 0 -> Sequent(term_union asl1 asl2,Comb(eql,r))
    | _ -> failwith "TRANS"

(* ------------------------------------------------------------------------- *)
(* Congruence properties of equality.                                        *)
(* ------------------------------------------------------------------------- *)

  let r_MK_COMB(Sequent(asl1,c1),Sequent(asl2,c2)) =
     match (c1,c2) with
       Comb(Comb(Const("=",_),l1),r1),Comb(Comb(Const("=",_),l2),r2) ->
        (match type_of r1 with
           Tyapp("fun",[ty;_]) when cmp_type ty (type_of r2) = 0
             -> Sequent(term_union asl1 asl2,
                        safe_mk_eq (Comb(l1,l2)) (Comb(r1,r2)))
         | _ -> failwith "MK_COMB: types do not agree")
     | _ -> failwith "MK_COMB: not both equations"

  let r_ABS v (Sequent(asl,c)) =
    match (v,c) with
      Var(_,_),Comb(Comb(Const("=",_),l),r) when not(exists (vfree_in v) asl)
         -> Sequent(asl,safe_mk_eq (Abs(v,l)) (Abs(v,r)))
    | _ -> failwith "ABS";;

(* ------------------------------------------------------------------------- *)
(* Trivial case of lambda calculus beta-conversion.                          *)
(* ------------------------------------------------------------------------- *)

  let r_BETA tm =
    match tm with
      Comb(Abs(v,bod),arg) when cmp_term arg v = 0
        -> Sequent([],safe_mk_eq tm bod)
    | _ -> failwith "BETA: not a trivial beta-redex"

(* ------------------------------------------------------------------------- *)
(* Rules connected with deduction.                                           *)
(* ------------------------------------------------------------------------- *)

  let r_ASSUME tm =
    if cmp_type (type_of tm) bool_ty = 0 then Sequent([tm],tm)
    else failwith "ASSUME: not a proposition"

  let r_EQ_MP (Sequent(asl1,eq)) (Sequent(asl2,c)) =
    match eq with
      Comb(Comb(Const("=",_),l),r) when alphaorder l c = 0
        -> Sequent(term_union asl1 asl2,r)
    | _ -> failwith "EQ_MP"

  let r_DEDUCT_ANTISYM_RULE (Sequent(asl1,c1)) (Sequent(asl2,c2)) =
    let asl1' = term_remove c2 asl1 and asl2' = term_remove c1 asl2 in
    Sequent(term_union asl1' asl2',safe_mk_eq c1 c2)

(* ------------------------------------------------------------------------- *)
(* Type and term instantiation.                                              *)
(* ------------------------------------------------------------------------- *)

  let r_INST_TYPE theta (Sequent(asl,c)) =
    let inst_fn = inst theta in
    Sequent(term_image inst_fn asl,inst_fn c)

  let r_INST theta (Sequent(asl,c)) =
    let inst_fun = vsubst theta in
    Sequent(term_image inst_fun asl,inst_fun c)

(* ------------------------------------------------------------------------- *)
(* Handling of axioms.                                                       *)
(* ------------------------------------------------------------------------- *)

  let the_axioms = ref ([]:thm list)

  let axioms() = !the_axioms

  let new_axiom tm =
    if cmp_type (type_of tm) bool_ty = 0 then
      let th = Sequent([],tm) in
       (the_axioms := th::(!the_axioms); th)
    else failwith "new_axiom: Not a proposition"

(* ------------------------------------------------------------------------- *)
(* Handling of (term) definitions.                                           *)
(* ------------------------------------------------------------------------- *)

  let the_definitions = ref ([]:thm list)

  let definitions() = !the_definitions

  let new_basic_definition tm =
    match tm with
      Comb(Comb(Const("=",_),Var(cname,ty)),r) ->
        if not(freesin [] r) then
          failwith ("new_definition: term not closed: " ^
              (String.concat ", " (map (fun (Var (name,_)) -> name) (frees r))))
        else if not (subset_ty (type_vars_in_term r) (tyvars ty))
        then failwith "new_definition: Type variables not reflected in constant"
        else let c = new_constant(cname,ty); Const(cname,ty) in
             let dth = Sequent([],safe_mk_eq c r) in
             the_definitions := dth::(!the_definitions); dth
    | Comb(Comb(Const("=",_),Const(cname,ty)),r) ->
      failwith ("new_basic_definition: '" ^ cname ^ "' is already defined")
    | _ -> failwith "new_basic_definition"

(* ------------------------------------------------------------------------- *)
(* Handling of type definitions.                                             *)
(*                                                                           *)
(* This function now involves no logical constants beyond equality.          *)
(*                                                                           *)
(*             |- P t                                                        *)
(*    ---------------------------                                            *)
(*        |- abs(rep a) = a                                                  *)
(*     |- P r = (rep(abs r) = r)                                             *)
(*                                                                           *)
(* Where "abs" and "rep" are new constants with the nominated names.         *)
(* ------------------------------------------------------------------------- *)

  let new_basic_type_definition tyname (absname,repname) (Sequent(asl,c)) =
    if exists (can get_const_type) [absname; repname] then
      failwith "new_basic_type_definition: Constant(s) already in use" else
    if not (is_nil asl) then
      failwith "new_basic_type_definition: Assumptions in theorem" else
    let p,x = try dest_comb c
              with Failure _ ->
                failwith "new_basic_type_definition: Not a combination" in
    if not(freesin [] p) then
      failwith "new_basic_type_definition: Predicate is not closed" else
    let tyvars = sort (fun a b -> cmp_type a b <= 0) (type_vars_in_term p) in
    let _ = try new_type(tyname,length tyvars)
            with Failure _ ->
                failwith "new_basic_type_definition: Type already defined" in
    let aty = Tyapp(tyname,tyvars)
    and rty = type_of x in
    let absty = Tyapp("fun",[rty;aty]) and repty = Tyapp("fun",[aty;rty]) in
    let abs = (new_constant(absname,absty); Const(absname,absty))
    and rep = (new_constant(repname,repty); Const(repname,repty)) in
    let a = Var("a",aty) and r = Var("r",rty) in
    Sequent([],safe_mk_eq (Comb(abs,mk_comb(rep,a))) a),
    Sequent([],safe_mk_eq (Comb(p,r))
                          (safe_mk_eq (mk_comb(rep,mk_comb(abs,r))) r))

end;;

include Hol;;

(* ------------------------------------------------------------------------- *)
(* Stuff that didn't seem worth putting in.                                  *)
(* ------------------------------------------------------------------------- *)

let mk_fun_ty ty1 ty2 = mk_type("fun",[ty1; ty2]);;
let bty = mk_vartype "B";;

let is_eq tm =
  match tm with
    Comb(Comb(Const("=",_),_),_) -> true
  | _ -> false;;

let mk_eq =
  let eq = mk_const("=",[]) in
  fun (l,r) ->
    try let ty = type_of l in
        let eq_tm = inst [ty,aty] eq in
        mk_comb(mk_comb(eq_tm,l),r)
    with Failure _ -> failwith "mk_eq";;

(* ------------------------------------------------------------------------- *)
(* Tests for alpha-convertibility (equality ignoring names in abstractions). *)
(* ------------------------------------------------------------------------- *)

let aconv s t = alphaorder s t = 0;;

(* ------------------------------------------------------------------------- *)
(* Comparison function on theorems. Currently the same as equality, but      *)
(* it's useful to separate because in the proof-recording version it isn't.  *)
(*                                                                           *)
(* We use compare rather than = since it returns at once on physically       *)
(* equal subterms. Terms and types contain no floats and no closures, so     *)
(* compare x y = 0 holds exactly when x = y does.                            *)
(* ------------------------------------------------------------------------- *)

(* From here on theorems are made with the kernel's rules alone: Hol.thm is abstract. *)
let show_ty = let rec go t = if is_vartype t then dest_vartype t else match dest_type t with "fun", [a; b] -> "(" ^ go a ^ "->" ^ go b ^ ")" | s, _ -> s in go
let rec show t = if is_var t then fst (dest_var t) else if is_const t then fst (dest_const t)
  else if is_abs t then let v, b = dest_abs t in "(\\" ^ show v ^ ". " ^ show b ^ ")"
  else let f, x = dest_comb t in if is_comb f && is_const (rator f) && (match fst (dest_const (rator f)) with "=" -> true | "/\\" -> true | _ -> false)
    then "(" ^ show (rand f) ^ " " ^ show (rator f) ^ " " ^ show x ^ ")" else "(" ^ show f ^ " " ^ show x ^ ")"
let say n th = print_string n; print_string ": "; print_string (String.concat ", " (map show (hyp th))); print_string " |- "; print_string (show (concl th)); print_string "\n"
let bool = mk_type ("bool", [])
let v s ty = mk_var (s, ty)
let sym th = let l, _ = dest_eq (concl th) in let lth = r_REFL l in r_EQ_MP (r_MK_COMB (r_MK_COMB (r_REFL (rator (rator (concl th))), th), lth)) lth
let ap_term f th = r_MK_COMB (r_REFL f, th)
let ap_thm th x = r_MK_COMB (th, r_REFL x)
let beta_conv t = let f, a = dest_comb t in let x, _ = dest_abs f in r_INST [a, x] (r_BETA (mk_comb (f, x)))
let beta_rhs th = r_TRANS th (beta_conv (rand (concl th)))
let p = v "p" bool let q = v "q" bool let t = v "t" bool
let t_def = new_basic_definition (mk_eq (v "T" bool, mk_eq (mk_abs (p, p), mk_abs (p, p))))
let truth = r_EQ_MP (sym t_def) (r_REFL (mk_abs (p, p)))
let eqt_elim th = r_EQ_MP (sym th) truth
let eqt_pth = let th1 = r_DEDUCT_ANTISYM_RULE (r_ASSUME t) truth in let th2 = eqt_elim (r_ASSUME (concl th1)) in r_DEDUCT_ANTISYM_RULE th2 th1
let eqt_intro th = r_EQ_MP (r_INST [concl th, t] eqt_pth) th
let bbb = mk_fun_ty bool (mk_fun_ty bool bool)
let f = v "f" bbb
let tt = mk_const ("T", [])
let and_def = new_basic_definition (mk_eq (v "/\\" bbb, mk_abs (p, mk_abs (q, mk_eq (mk_abs (f, mk_comb (mk_comb (f, p), q)), mk_abs (f, mk_comb (mk_comb (f, tt), tt)))))))
let conj_eq = beta_rhs (ap_thm (beta_rhs (ap_thm and_def p)) q)
let conj_pth = let th1 = r_MK_COMB (ap_term f (eqt_intro (r_ASSUME p)), eqt_intro (r_ASSUME q)) in r_EQ_MP (sym conj_eq) (r_ABS f th1)
let conjunct1 = (* p /\ q |- p *)
  let sel = mk_abs (p, mk_abs (q, p)) in let th = ap_thm (r_EQ_MP conj_eq (r_ASSUME (fst (dest_eq (concl conj_eq))))) sel in
  let red t = let a = beta_conv t in let b = ap_thm (beta_conv (rator (rand (concl a)))) (rand (rand (concl a))) in r_TRANS (r_TRANS a b) (beta_conv (rand (concl b))) in
  eqt_elim (r_TRANS (r_TRANS (sym (red (fst (dest_eq (concl th))))) th) (red (snd (dest_eq (concl th)))))
let refused n g = print_string n; print_string (match (try let _ = g () in false with Failure _ -> true) with true -> ": refused\n" | false -> ": ACCEPTED!\n")
let () =
  say "TRUTH" truth; say "EQT_INTRO" eqt_pth; say "CONJ" conj_pth; say "CONJUNCT1" conjunct1;
  let x = v "x" aty in say "INST_TYPE" (r_INST_TYPE [bool, aty] (r_REFL (mk_abs (x, x))));
  (* capture: y for x in \y. x must rename the bound y *)
  let y = v "y" aty in say "INST" (r_INST [y, x] (r_REFL (mk_abs (y, x))));
  (* instantiating A to bool makes x:A and x:bool clash *)
  let xb = v "x" bool in say "INST_TYPE, clash" (r_INST_TYPE [bool, aty] (r_REFL (mk_abs (xb, x))));
  refused "EQ_MP on the wrong theorem" (fun () -> r_EQ_MP eqt_pth truth);
  refused "an ill-typed application" (fun () -> mk_comb (x, y));
  refused "defining T again" (fun () -> new_basic_definition (mk_eq (v "T" bool, tt)));
  let rec big n th = if n = 0 then th else big (n - 1) (let c = concl th in r_EQ_MP (sym (r_INST [c, p; c, q] conj_eq)) (r_ABS f (r_MK_COMB (ap_term f (eqt_intro th), eqt_intro th)))) in
  let rec size t = if is_comb t then size (rator t) + size (rand t) else if is_abs t then 1 + size (snd (dest_abs t)) else 1 in
  let th = big 9 truth in print_string "T /\\ T, doubled 9 times: "; print_int (size (concl th)); print_string " atoms, "; print_int (length (hyp th)); print_string " hypotheses\n"

external flush : out_channel -> unit = "caml_ml_flush" let () = flush stdout
