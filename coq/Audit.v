(* Every line below must print "Closed under the global context" (no axioms). *)
From Kimmitt Require Import Stlc Evaluator Original.
Print Assumptions reduce_sound.
Print Assumptions reduce_complete.
Print Assumptions reduce_preserves_typing.
Print Assumptions eval_sound.
Print Assumptions eval_complete.
Print Assumptions eval_nat.
Print Assumptions never_stuck.
Print Assumptions eval_fact.
Print Assumptions eval_fact_negative.
Print Assumptions reduce_orig_not_sound.
Print Assumptions reduce_orig_breaks_typing.
