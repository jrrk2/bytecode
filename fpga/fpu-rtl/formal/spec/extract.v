(* The reference for the simulation: the executable IEEE model of the standard library, which Flocq proves equal to its own.
   Extracted with zarith integers.  Tested with Coq 8.18. *)
From Coq Require Import ZArith Floats.SpecFloat Extraction ExtrOcamlBasic ExtrOcamlZBigInt.
Definition prec := 53%Z. Definition emax := 1024%Z.
Definition add := SFadd prec emax. Definition sub := SFsub prec emax. Definition mul := SFmul prec emax.
Definition div := SFdiv prec emax. Definition sqrt := SFsqrt prec emax.
Definition eqb := SFeqb. Definition ltb := SFltb. Definition leb := SFleb.
Extraction Language OCaml.
Extraction "sf.ml" add sub mul div sqrt eqb ltb leb.
