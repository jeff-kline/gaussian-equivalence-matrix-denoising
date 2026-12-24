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
#print axioms GaussEq.IsLetterR.toIsLetter
#print axioms GaussEq.IsWordR.toIsWord
#print axioms GaussEq.first_letter_recovered
#print axioms GaussEq.Overlap.exists_survivor
#print axioms GaussEq.Overlap.unique_survivor
#print axioms GaussEq.Overlap.concatenation_unique_survivor
#print axioms GaussEq.Overlap.cancellation_unique_survivor
#print axioms GaussEq.decomposition_unique
#print axioms GaussEq.OverlapE.creation_or_removal
#print axioms GaussEq.OverlapE.removal_disappears
#print axioms GaussEq.posteriorMean_regular
#print axioms GaussEq.commutator_bound
#print axioms GaussEq.commutator_second_moment
#print axioms GaussEq.sequential_recovery_iff
#print axioms GaussEq.iso_split_compatible
#print axioms GaussEq.OverlapE.empty_creation
