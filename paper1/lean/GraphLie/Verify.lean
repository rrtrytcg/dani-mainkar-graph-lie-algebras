import GraphLie

/-!
# Formal Verification Audit: Axiom Check for All Main Theorems

Running `lake env lean GraphLie/Verify.lean` prints the exact axiom dependencies
of every main theorem in the `GraphLie` library. Every theorem must depend ONLY
on Lean's standard foundational axioms (`propext`, `Classical.choice`, `Quot.sound`)
with ZERO `sorryAx` and ZERO custom axioms.
-/

-- 1. Vicinal preorder & graph-theoretic characterizations
#print axioms GraphLie.SimpleGraph.vicinalLe_refl
#print axioms GraphLie.SimpleGraph.vicinalLe_trans
#print axioms GraphLie.SimpleGraph.isTwin_iff_true_or_false_twin
#print axioms GraphLie.SimpleGraph.isThreshold_iff_vicinalTotal
#print axioms GraphLie.SimpleGraph.girth_ge_five_vicinal_antichain

-- 2. Dani–Mainkar graph Lie algebra axioms & center
#print axioms GraphLie.GraphLieAlg.bracket_self
#print axioms GraphLie.GraphLieAlg.bracket_antisymm
#print axioms GraphLie.GraphLieAlg.bracket_two_step
#print axioms GraphLie.GraphLieAlg.bracket_jacobi
#print axioms GraphLie.GraphLieAlg.isCentral_iff

-- 3. Derivation algebra Der(n_G) & Vicinal Incidence Algebra
#print axioms GraphLie.vicinalInc_closed_mul
#print axioms GraphLie.vicinalInc_closed_comm
#print axioms GraphLie.isDerivation_iff
#print axioms GraphLie.mkDerivation_isDerivation
#print axioms GraphLie.eq_mkDerivation_of_isDerivation
#print axioms GraphLie.comm_isDerivation
#print axioms GraphLie.comm_matA_of_isDerivation
#print axioms GraphLie.isAntichain_iff_vicinalInc_diagonal
#print axioms GraphLie.isComplete_or_empty_iff_vicinalInc_all
#print axioms GraphLie.isThreshold_iff_parabolic_vicinalInc
#print axioms GraphLie.isThreshold_iff_contains_split_borel

-- 4. Biderivations Bider(n_G) & Skew-Symmetric Rigidity
#print axioms GraphLie.mkBiderivation_isBiderivation
#print axioms GraphLie.isBiderivation_tensorT_in_vicinalInc2
#print axioms GraphLie.isBiderivation_edge_edge
#print axioms GraphLie.eq_mkBiderivation_of_isBiderivation
#print axioms GraphLie.skewBider_derived_iff_antichain
#print axioms GraphLie.girth_ge_five_rigidity

-- 5. Leger–Luks Tower, Centroid, and Linear Commuting Maps
#print axioms GraphLie.isQuasiDerivation_iff
#print axioms GraphLie.isCommutingMap_iff_isQuasiCentroid
#print axioms GraphLie.isQuasiCentroid_iff
#print axioms GraphLie.isQuasiCentroid_implies_isQuasiDerivation
#print axioms GraphLie.isGeneralizedDerivation_iff_isQuasiDerivation
#print axioms GraphLie.isCentroid_iff
#print axioms GraphLie.isConnected_iff_small_centroid
#print axioms GraphLie.isConnected_iff_standard_commuting
