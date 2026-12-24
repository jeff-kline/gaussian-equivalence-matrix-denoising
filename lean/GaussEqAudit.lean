import GaussEq

-- One #print axioms line per public theorem. CI fails on any axiom beyond
-- propext, Classical.choice and Quot.sound.
#print axioms GaussEq.setup_check
#print axioms GaussEq.IsLetter.structure
#print axioms GaussEq.IsWord.structure
#print axioms GaussEq.separating_iff_join
#print axioms GaussEq.risk_lt_variance
#print axioms GaussEq.corrected_output
#print axioms GaussEq.one_sub_dL
#print axioms GaussEq.dL_mem_Ioo
#print axioms GaussEq.D_eq_one_iff
