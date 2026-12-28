(* Writes the evaluator as one OCaml file, extracted.ml, which is what ocamlc
   -nopervasives and the VM's tools (progimage.sh, regress.sh) take.

   Only bool and option are mapped to OCaml's own types, constructor for constructor.
   Z stays exact.  Do NOT map it to OCaml's int, as section 5.5 did: the VM's int is 31
   bits and wraps, and the theorems would no longer describe the program. *)
From Kimmitt Require Import Stlc Evaluator.
From Corelib Require Extraction.
Extraction Language OCaml.
Set Extraction Output Directory ".".
Extract Inductive bool => "bool" [ "true" "false" ].
Extract Inductive option => "option" [ "Some" "None" ].
Extraction "extracted.ml" reduce eval fact_calc.
