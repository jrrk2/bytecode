(* Why the repair is needed: the thesis's own reduce, unchanged, and what goes wrong.
   Nothing here is extracted. *)
From Stdlib Require Import ZArith.
From Kimmitt Require Import Stlc Evaluator.
Open Scope Z_scope.

Fixpoint reduce_orig (t : tm) : tm :=
  match t with
  | tm_app ((tm_abs x ty t12) as t1) v2 =>
      if redvalue v2 then subst x v2 t12 else tm_app (reduce_orig t1) (reduce_orig v2)
  | tm_app p q => tm_app (reduce_orig p) (reduce_orig q)
  | tm_pred (tm_nat n) => tm_nat (Z.pred n)
  | tm_pred v => tm_pred (reduce_orig v)
  | tm_mult (tm_nat n1) (tm_nat n2) => tm_nat (Z.mul n1 n2)
  | tm_mult p q => tm_mult (reduce_orig p) (reduce_orig q)
  | tm_if0 (tm_nat Z0) t2 t3 => t2
  | tm_if0 (tm_nat _) t2 t3 => t3
  | tm_if0 p q r => tm_if0 (reduce_orig p) q r
  | tm_fix (tm_abs x T1 t2) => subst x (tm_fix (tm_abs x T1 t2)) t2
  | tm_fix v => tm_fix (reduce_orig v)
  | tm_nat v => tm_nat v
  | tm_var v => tm_var v
  | tm_abs p q r => tm_abs p q (reduce_orig r)
  end.

Theorem reduce_orig_not_sound : exists t, ~ t ==>* reduce_orig t.
Proof.
  exists (tm_abs (Id 0) ty_Nat (tm_pred (tm_nat 1))). simpl. intros H.
  inversion H; subst. inversion H0.
Qed.

(* \y:Nat. (\x:Nat->Nat. \y:Nat->Nat. x) (\z:Nat. y) *)
Definition captured : tm :=
  let NN := ty_arrow ty_Nat ty_Nat in
  tm_abs (Id 1) ty_Nat
    (tm_app (tm_abs (Id 0) NN (tm_abs (Id 1) NN (tm_var (Id 0))))
            (tm_abs (Id 2) ty_Nat (tm_var (Id 1)))).

Theorem reduce_orig_breaks_typing : exists t T,
  has_type empty t T /\ ~ has_type empty (reduce_orig t) T.
Proof.
  exists captured. eexists. split.
  - unfold captured. repeat econstructor.
  - intros H. inversion H; subst.
    repeat match goal with
    | H : has_type _ (tm_abs _ _ _) _ |- _ => inversion H; subst; clear H
    | H : has_type _ (tm_var _) _ |- _ => inversion H; subst; clear H
    end.
    discriminate.
Qed.
