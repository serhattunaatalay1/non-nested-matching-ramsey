import NonNestedRamsey

/-!
# Zero-Sorry Axiom Audit

Prints the exact axioms used by every main theorem in the formalization.
Expected output: only standard Lean 4 axioms (`propext`, `Classical.choice`, `Quot.sound`)
— zero `sorryAx` and zero custom axioms.
-/

#print axioms NonNestedRamsey.superCrossing_bound
#print axioms NonNestedRamsey.global_superCrossing_gain
#print axioms NonNestedRamsey.delta0_eq_gap_identity
#print axioms NonNestedRamsey.W_bad_card_le
#print axioms NonNestedRamsey.base_ramsey_bound
#print axioms NonNestedRamsey.threeBlock_gen
#print axioms NonNestedRamsey.threeBlock_even
#print axioms NonNestedRamsey.window_stopping_engine
#print axioms NonNestedRamsey.theorem_diag
#print axioms NonNestedRamsey.theorem_offdiag
#print axioms NonNestedRamsey.R_nn_le
#print axioms NonNestedRamsey.R_star_le
#print axioms NonNestedRamsey.theorem_diag_fin
#print axioms NonNestedRamsey.theorem_offdiag_fin
#print axioms NonNestedRamsey.global_linearity
#print axioms NonNestedRamsey.mod4_bipartite_barrier
#print axioms NonNestedRamsey.antidiag_extremal_coloring
