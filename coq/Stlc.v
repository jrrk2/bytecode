(* Language, semantics, typing and type safety from Appendix-B, with the thesis's
   names and statements.  Proof scripts are shortened and updated for Rocq 9.3.1
   (SfLib, Omega and the Case tactics are no longer needed). *)
From Stdlib Require Import Bool ZArith.
Open Scope Z_scope.

(* ---- What is still needed from Appendix-A ---- *)

Inductive refl_step_closure {X : Type} (R : X -> X -> Prop) : X -> X -> Prop :=
  | rsc_refl : forall x, refl_step_closure R x x
  | rsc_step : forall x y z,
      R x y -> refl_step_closure R y z -> refl_step_closure R x z.

Theorem rsc_R : forall (X : Type) (R : X -> X -> Prop) x y,
  R x y -> refl_step_closure R x y.
Proof. intros. eapply rsc_step; [eassumption | apply rsc_refl]. Qed.

Theorem rsc_trans : forall (X : Type) (R : X -> X -> Prop) x y z,
  refl_step_closure R x y -> refl_step_closure R y z -> refl_step_closure R x z.
Proof. induction 1; intros; [assumption | eapply rsc_step; eauto]. Qed.

Inductive id : Type := Id : nat -> id.

Definition beq_id (i j : id) : bool :=
  match i, j with Id m, Id n => Nat.eqb m n end.

Lemma beq_id_spec : forall i j, reflect (i = j) (beq_id i j).
Proof.
  intros [m] [n]. simpl. destruct (Nat.eqb_spec m n); constructor; congruence.
Qed.

Definition partial_map (A : Type) := id -> option A.
Definition empty {A : Type} : partial_map A := fun _ => None.
Definition extend {A : Type} (Gamma : partial_map A) (x : id) (T : A) : partial_map A :=
  fun x' => if beq_id x x' then Some T else Gamma x'.

(* ---- Syntax ---- *)

Inductive ty : Type :=
  | ty_arrow : ty -> ty -> ty
  | ty_Nat : ty.

Inductive tm : Type :=
  | tm_var : id -> tm
  | tm_app : tm -> tm -> tm
  | tm_abs : id -> ty -> tm -> tm
  | tm_nat : Z -> tm
  | tm_pred : tm -> tm
  | tm_mult : tm -> tm -> tm
  | tm_if0 : tm -> tm -> tm -> tm
  | tm_fix : tm -> tm.

(* Not capture-avoiding: safe only when s is closed. *)
Fixpoint subst (x : id) (s : tm) (t : tm) : tm :=
  match t with
  | tm_var y => if beq_id x y then s else t
  | tm_abs y T t1 => tm_abs y T (if beq_id x y then t1 else subst x s t1)
  | tm_app t1 t2 => tm_app (subst x s t1) (subst x s t2)
  | tm_nat n => tm_nat n
  | tm_pred t => tm_pred (subst x s t)
  | tm_mult t1 t2 => tm_mult (subst x s t1) (subst x s t2)
  | tm_if0 t1 t2 t3 => tm_if0 (subst x s t1) (subst x s t2) (subst x s t3)
  | tm_fix t => tm_fix (subst x s t)
  end.

(* ---- Small-step semantics ---- *)

Inductive value : tm -> Prop :=
  | v_abs : forall x T11 t12, value (tm_abs x T11 t12)
  | v_nat : forall n, value (tm_nat n).
#[global] Hint Constructors value : core.

Reserved Notation "t1 '==>' t2" (at level 40).
Inductive step : tm -> tm -> Prop :=
  | ST_AppAbs : forall x T11 t12 v2, value v2 ->
      tm_app (tm_abs x T11 t12) v2 ==> subst x v2 t12
  | ST_App1 : forall t1 t1' t2, t1 ==> t1' -> tm_app t1 t2 ==> tm_app t1' t2
  | ST_App2 : forall v1 t2 t2', value v1 -> t2 ==> t2' -> tm_app v1 t2 ==> tm_app v1 t2'
  | ST_Predn : forall n, tm_pred (tm_nat n) ==> tm_nat (Z.pred n)
  | ST_Pred : forall t t', t ==> t' -> tm_pred t ==> tm_pred t'
  | ST_Mult1 : forall t1 t1' t2, t1 ==> t1' -> tm_mult t1 t2 ==> tm_mult t1' t2
  | ST_Mult2 : forall v1 t2 t2', value v1 -> t2 ==> t2' -> tm_mult v1 t2 ==> tm_mult v1 t2'
  | ST_MultV : forall n1 n2, tm_mult (tm_nat n1) (tm_nat n2) ==> tm_nat (n1 * n2)
  | ST_IfZ : forall t2 t3, tm_if0 (tm_nat Z0) t2 t3 ==> t2
  | ST_IfS : forall n t2 t3, Z.eqb n 0 = false -> tm_if0 (tm_nat n) t2 t3 ==> t3
  | ST_If : forall t1 t1' t2 t3, t1 ==> t1' -> tm_if0 t1 t2 t3 ==> tm_if0 t1' t2 t3
  | ST_Fix1 : forall t1 t1', t1 ==> t1' -> tm_fix t1 ==> tm_fix t1'
  | ST_FixAbs : forall x T1 t2,
      tm_fix (tm_abs x T1 t2) ==> subst x (tm_fix (tm_abs x T1 t2)) t2
  where "t1 '==>' t2" := (step t1 t2).
#[global] Hint Constructors step : core.

Abbreviation stepmany := (refl_step_closure step).
Notation "t1 '==>*' t2" := (stepmany t1 t2) (at level 40).

(* ---- Typing ---- *)

Definition context := partial_map ty.

Inductive has_type : context -> tm -> ty -> Prop :=
  | T_Var : forall Gamma x T, Gamma x = Some T -> has_type Gamma (tm_var x) T
  | T_Abs : forall Gamma x T11 T12 t12,
      has_type (extend Gamma x T11) t12 T12 ->
      has_type Gamma (tm_abs x T11 t12) (ty_arrow T11 T12)
  | T_App : forall T1 T2 Gamma t1 t2,
      has_type Gamma t1 (ty_arrow T1 T2) -> has_type Gamma t2 T1 ->
      has_type Gamma (tm_app t1 t2) T2
  | T_Nat : forall n Gamma, has_type Gamma (tm_nat n) ty_Nat
  | T_Pred : forall t Gamma, has_type Gamma t ty_Nat -> has_type Gamma (tm_pred t) ty_Nat
  | T_Mult : forall t1 t2 Gamma,
      has_type Gamma t1 ty_Nat -> has_type Gamma t2 ty_Nat ->
      has_type Gamma (tm_mult t1 t2) ty_Nat
  | T_If0 : forall t1 t2 t3 T Gamma,
      has_type Gamma t1 ty_Nat -> has_type Gamma t2 T -> has_type Gamma t3 T ->
      has_type Gamma (tm_if0 t1 t2 t3) T
  | T_Fix : forall t1 T1 Gamma,
      has_type Gamma t1 (ty_arrow T1 T1) -> has_type Gamma (tm_fix t1) T1.
#[global] Hint Constructors has_type : core.

Lemma types_unique : forall Gamma t T1, has_type Gamma t T1 ->
  forall T2, has_type Gamma t T2 -> T1 = T2.
Proof.
  induction 1; intros T' H'; inversion H'; subst; auto.
  - congruence.
  - f_equal; auto.
  - match goal with H : has_type _ t1 _ |- _ => apply IHhas_type1 in H end. congruence.
  - match goal with H : has_type _ t1 _ |- _ => apply IHhas_type in H end. congruence.
Qed.

Theorem progress : forall t T, has_type empty t T -> value t \/ exists t', t ==> t'.
Proof.
  intros t T H. remember empty as Gamma eqn:E.
  induction H; subst; auto; right.
  - discriminate.
  - destruct IHhas_type1 as [V1 | [t1' S1]]; auto; [| eauto].
    destruct IHhas_type2 as [V2 | [t2' S2]]; auto; [| eauto].
    inversion V1; subst; [eauto | inversion H].
  - destruct IHhas_type as [V | [t' S]]; auto; [| eauto].
    inversion V; subst; [inversion H | eauto].
  - destruct IHhas_type1 as [V1 | [t1' S1]]; auto; [| eauto].
    destruct IHhas_type2 as [V2 | [t2' S2]]; auto; [| eauto].
    inversion V1; subst; [inversion H |].
    inversion V2; subst; [inversion H0 | eauto].
  - destruct IHhas_type1 as [V1 | [t1' S1]]; auto; [| eauto].
    inversion V1; subst; [inversion H |].
    destruct n; eauto.
  - destruct IHhas_type as [V | [t' S]]; auto; [| eauto].
    inversion V; subst; [eauto | inversion H].
Qed.

(* Replaces appears_free_in, free_in_context and context_invariance. *)
Lemma weakening : forall Gamma t T, has_type Gamma t T ->
  forall Delta, (forall x U, Gamma x = Some U -> Delta x = Some U) ->
  has_type Delta t T.
Proof.
  induction 1; intros Delta Sub; eauto.
  constructor. apply IHhas_type. intros y U. unfold extend.
  destruct (beq_id x y); auto.
Qed.

Lemma substitution_preserves_typing : forall Gamma x U v t S,
  has_type (extend Gamma x U) t S -> has_type empty v U ->
  has_type Gamma (subst x v t) S.
Proof.
  intros Gamma x U v t S Ht Hv. revert Gamma S Ht.
  induction t; intros Gamma S Ht; simpl; inversion Ht; subst; eauto.
  - match goal with H : extend _ _ _ _ = _ |- _ => unfold extend in H end.
    destruct (beq_id x i); [| auto].
    match goal with H : Some _ = Some _ |- _ => injection H as <- end.
    eapply weakening; [eassumption | discriminate].
  - constructor. destruct (beq_id_spec x i) as [-> | N].
    + eapply weakening; [eassumption |]. intros y W. unfold extend.
      destruct (beq_id i y); auto.
    + apply IHt. eapply weakening; [eassumption |]. intros y W. unfold extend.
      destruct (beq_id_spec i y), (beq_id_spec x y); subst; auto; congruence.
Qed.

Theorem preservation : forall t t' T,
  has_type empty t T -> t ==> t' -> has_type empty t' T.
Proof.
  intros t t' T H S. revert T H.
  induction S; intros T H'; inversion H'; subst; eauto.
  - match goal with H : has_type _ (tm_abs _ _ _) _ |- _ => inversion H; subst end.
    eapply substitution_preserves_typing; eauto.
  - match goal with H : has_type _ (tm_abs _ _ _) _ |- _ => inversion H; subst end.
    eapply substitution_preserves_typing; eauto.
Qed.

(* New: preservation over whole runs. *)
Theorem preservation_many : forall t t' T,
  t ==>* t' -> has_type empty t T -> has_type empty t' T.
Proof. induction 1; eauto using preservation. Qed.
