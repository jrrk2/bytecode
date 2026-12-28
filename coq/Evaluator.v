(* The repaired evaluator.  EXTRACT THIS FILE (see Extract.v).

   It uses only definitions and theorems that Appendix-B already has (step, value,
   has_type, progress, preservation) plus preservation_many from Stlc.v. *)
From Stdlib Require Import ZArith Lia.
From Kimmitt Require Import Stlc.
Open Scope Z_scope.

Definition redvalue (t : tm) : bool :=
  match t with
  | tm_abs x T11 t12 => true
  | tm_nat n => true
  | _ => false
  end.

(* Changes from the thesis:
   - nothing is reduced under tm_abs (this caused the variable capture);
   - tm_app and tm_mult finish the left side before touching the right. *)
Fixpoint reduce (t : tm) : tm :=
  match t with
  | tm_app a b =>
      if redvalue a then
        if redvalue b then
          match a with
          | tm_abs x T t12 => subst x b t12
          | _ => t
          end
        else tm_app a (reduce b)
      else tm_app (reduce a) b
  | tm_pred (tm_nat n) => tm_nat (Z.pred n)
  | tm_pred v => tm_pred (reduce v)
  | tm_mult a b =>
      if redvalue a then
        if redvalue b then
          match a, b with
          | tm_nat n1, tm_nat n2 => tm_nat (Z.mul n1 n2)
          | _, _ => t
          end
        else tm_mult a (reduce b)
      else tm_mult (reduce a) b
  | tm_if0 (tm_nat Z0) t2 t3 => t2
  | tm_if0 (tm_nat _) t2 t3 => t3
  | tm_if0 a b c => tm_if0 (reduce a) b c
  | tm_fix (tm_abs x T1 t2) => subst x (tm_fix (tm_abs x T1 t2)) t2
  | tm_fix v => tm_fix (reduce v)
  | tm_nat v => tm_nat v
  | tm_var v => tm_var v
  | tm_abs a b c => tm_abs a b c
  end.

(* Replaces the handwritten OCaml loop reduce_all.  None = budget used up. *)
Fixpoint eval (fuel : nat) (t : tm) : option tm :=
  if redvalue t then Some t
  else match fuel with
       | O => None
       | S n => eval n (reduce t)
       end.

(* ---- reduce implements step ---- *)

Lemma redvalue_iff : forall t, redvalue t = true <-> value t.
Proof. split; [destruct t; simpl; intros; try discriminate; auto | destruct 1; auto]. Qed.

Lemma value_no_step : forall t t', value t -> ~ t ==> t'.
Proof. intros t t' V S. destruct V; inversion S. Qed.

Lemma redvalue_step : forall t t', t ==> t' -> redvalue t = false.
Proof.
  intros t t' S. destruct (redvalue t) eqn:E; auto.
  apply redvalue_iff in E. exfalso. eapply value_no_step; eauto.
Qed.

(* A pass either does nothing or is exactly one step. *)
Lemma reduce_step_or_same : forall t, reduce t = t \/ t ==> reduce t.
Proof.
  induction t; simpl; auto.
  - destruct (redvalue t1) eqn:V1.
    + apply redvalue_iff in V1. destruct (redvalue t2) eqn:V2.
      * apply redvalue_iff in V2. destruct V1; auto.
      * destruct IHt2 as [-> | S]; auto.
    + destruct IHt1 as [-> | S]; auto.
  - destruct t; auto; destruct IHt as [-> | S]; auto.
  - destruct (redvalue t1) eqn:V1.
    + apply redvalue_iff in V1. destruct (redvalue t2) eqn:V2.
      * apply redvalue_iff in V2. destruct V1; auto. destruct V2; auto.
      * destruct IHt2 as [-> | S]; auto.
    + destruct IHt1 as [-> | S]; auto.
  - destruct t1; auto; try (destruct IHt1 as [-> | S]; auto).
    destruct z; auto.
  - destruct t; auto; destruct IHt as [-> | S]; auto.
Qed.

Theorem reduce_sound : forall t, t ==>* reduce t.
Proof.
  intros t. destruct (reduce_step_or_same t) as [-> | S].
  - apply rsc_refl.
  - apply rsc_R; assumption.
Qed.

Theorem reduce_complete : forall t t', t ==> t' -> reduce t = t'.
Proof.
  induction 1; simpl.
  - apply redvalue_iff in H. rewrite H. reflexivity.
  - rewrite (redvalue_step _ _ H), IHstep. reflexivity.
  - apply redvalue_iff in H. rewrite H, (redvalue_step _ _ H0), IHstep. reflexivity.
  - reflexivity.
  - rewrite IHstep. destruct t; auto; inversion H.
  - rewrite (redvalue_step _ _ H), IHstep. reflexivity.
  - apply redvalue_iff in H. rewrite H, (redvalue_step _ _ H0), IHstep. reflexivity.
  - reflexivity.
  - reflexivity.
  - destruct n; [discriminate | reflexivity | reflexivity].
  - rewrite IHstep. destruct t1; auto; inversion H.
  - rewrite IHstep. destruct t1; auto; inversion H.
  - reflexivity.
Qed.

Theorem step_deterministic : forall t t1 t2, t ==> t1 -> t ==> t2 -> t1 = t2.
Proof.
  intros t t1 t2 H1 H2. apply reduce_complete in H1. apply reduce_complete in H2.
  congruence.
Qed.

Theorem reduce_preserves_typing : forall t T,
  has_type empty t T -> has_type empty (reduce t) T.
Proof. eauto using preservation_many, reduce_sound. Qed.

(* ---- eval, the program to run ---- *)

(* Every answer is one the semantics allows. *)
Theorem eval_sound : forall n t v, eval n t = Some v -> t ==>* v /\ value v.
Proof.
  induction n; intros t v H; simpl in H; destruct (redvalue t) eqn:E;
    try discriminate;
    try (injection H as <-; split; [apply rsc_refl | apply redvalue_iff; auto]).
  apply IHn in H. destruct H. split; eauto using rsc_trans, reduce_sound.
Qed.

(* Every answer the semantics allows is found, given enough fuel. *)
Theorem eval_complete : forall t v, t ==>* v -> value v -> exists n, eval n t = Some v.
Proof.
  induction 1; intros V.
  - exists O. simpl. apply redvalue_iff in V. rewrite V. reflexivity.
  - destruct (IHrefl_step_closure V) as [n Hn]. exists (S n). simpl.
    rewrite (redvalue_step _ _ H), (reduce_complete _ _ H). exact Hn.
Qed.

Lemma eval_more : forall n t v, eval n t = Some v ->
  forall m, (n <= m)%nat -> eval m t = Some v.
Proof.
  induction n; intros t v H m L; simpl in H; destruct (redvalue t) eqn:E;
    try discriminate; destruct m; simpl; rewrite E; auto; try lia.
  apply IHn; auto; lia.
Qed.

(* A well-typed program of type Nat can only answer with a number. *)
Theorem eval_nat : forall n t v,
  has_type empty t ty_Nat -> eval n t = Some v -> exists z, v = tm_nat z.
Proof.
  intros n t v Ht H. apply eval_sound in H. destruct H as [S V].
  apply (preservation_many _ _ _ S) in Ht. destruct V; [inversion Ht | eauto].
Qed.

(* None really means "not finished": a well-typed term is never stuck, however
   far it has been run. *)
Theorem never_stuck : forall t t' T,
  has_type empty t T -> t ==>* t' -> value t' \/ exists t'', t' ==> t''.
Proof. eauto using progress, preservation_many. Qed.

(* ---- Factorial, for every argument ---- *)

Abbreviation a := (Id 0).
Abbreviation f := (Id 1).

Definition fact :=
  tm_fix
    (tm_abs f (ty_arrow ty_Nat ty_Nat)
      (tm_abs a ty_Nat
         (tm_if0
            (tm_var a)
            (tm_nat 1)
            (tm_mult
               (tm_var a)
               (tm_app (tm_var f) (tm_pred (tm_var a))))))).

Definition fact_calc n := tm_app fact (tm_nat n).

Theorem fact_typechecks : has_type empty fact (ty_arrow ty_Nat ty_Nat).
Proof.
  unfold fact. repeat econstructor.
Qed.

Fixpoint factorial (n : nat) : Z :=
  match n with
  | O => 1
  | S n' => Z.of_nat n * factorial n'
  end.

Definition fact_body :=
  tm_abs a ty_Nat
    (tm_if0 (tm_var a) (tm_nat 1)
      (tm_mult (tm_var a) (tm_app fact (tm_pred (tm_var a))))).

Lemma fact_unfold : fact ==> fact_body.
Proof. apply ST_FixAbs. Qed.

Lemma rsc_mult2 : forall n t t', t ==>* t' -> tm_mult (tm_nat n) t ==>* tm_mult (tm_nat n) t'.
Proof. induction 1; [apply rsc_refl | eapply rsc_step; eauto]. Qed.

Lemma fact_body_correct : forall n,
  tm_app fact_body (tm_nat (Z.of_nat n)) ==>* tm_nat (factorial n).
Proof.
  induction n.
  - eapply rsc_step; [apply ST_AppAbs; auto |]. apply rsc_R. apply ST_IfZ.
  - eapply rsc_step; [apply ST_AppAbs; auto |].
    eapply rsc_step; [apply ST_IfS; reflexivity |].
    eapply rsc_trans; [apply rsc_mult2 | apply rsc_R; apply ST_MultV].
    eapply rsc_step; [apply ST_App1; apply fact_unfold |].
    eapply rsc_step; [apply ST_App2; [constructor | apply ST_Predn] |].
    replace (Z.pred (Z.of_nat (S n))) with (Z.of_nat n) by lia. exact IHn.
Qed.

Theorem fact_correct : forall n, fact_calc (Z.of_nat n) ==>* tm_nat (factorial n).
Proof.
  intros. eapply rsc_step; [apply ST_App1; apply fact_unfold | apply fact_body_correct].
Qed.

(* The extracted program computes n! for every n >= 0. *)
Theorem eval_fact : forall n, exists k,
  eval k (fact_calc (Z.of_nat n)) = Some (tm_nat (factorial n)).
Proof. intros. apply eval_complete; [apply fact_correct | auto]. Qed.

(* ---- ty_Nat is really Z: fact of a negative number is well typed, runs forever ---- *)

Lemma eval_mult_inv : forall k m t v, eval k (tm_mult (tm_nat m) t) = Some v ->
  exists j w, (j < k)%nat /\ eval j t = Some w.
Proof.
  induction k; intros m t v H; simpl in H; [discriminate |].
  destruct (redvalue t) eqn:E.
  - exists O, t. split; [lia | simpl; rewrite E; reflexivity].
  - apply IHk in H. destruct H as [j [w [L H]]]. exists (S j), w.
    split; [lia | simpl; rewrite E; exact H].
Qed.

Lemma eval_fact_body_negative : forall k n, n < 0 ->
  eval k (tm_app fact_body (tm_nat n)) = None.
Proof.
  induction k as [k IH] using lt_wf_ind. intros n N.
  destruct (eval k (tm_app fact_body (tm_nat n))) eqn:H; auto. exfalso.
  destruct k as [| [| k]]; try discriminate.
  assert (H' : eval k (tm_mult (tm_nat n) (tm_app fact (tm_pred (tm_nat n)))) = Some t)
    by (destruct n; [lia | lia | exact H]).
  apply eval_mult_inv in H'. destruct H' as [j [w [L H']]].
  destruct j as [| [| j]]; try discriminate.
  change (eval j (tm_app fact_body (tm_nat (Z.pred n))) = Some w) in H'.
  rewrite IH in H'; [discriminate | lia | lia].
Qed.

Theorem eval_fact_negative : forall k n, n < 0 -> eval k (fact_calc n) = None.
Proof.
  intros [| k] n N; [reflexivity |].
  change (eval k (tm_app fact_body (tm_nat n)) = None).
  apply eval_fact_body_negative; assumption.
Qed.
