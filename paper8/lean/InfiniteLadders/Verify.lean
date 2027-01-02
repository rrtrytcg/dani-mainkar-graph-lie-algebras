import InfiniteLadders

/-!
# InfiniteLadders.Verify — Strict Axiom Audit (48 Headline Declarations)

Run from `infinite_ladders/lean/`:
```bash
lake clean && lake build
lake env leanchecker --fresh InfiniteLadders
lake env lean InfiniteLadders/Verify.lean 2>&1 | python3 ../../.github/scripts/audit_axioms.py 48
```
-/

-- Pillar 1: Nilpotent Geometry of Finite, Möbius, Prism, and Infinite Ladders (19)
#print axioms InfiniteLadders.cartesianLadder_triangleFree
#print axioms InfiniteLadders.cartesianLadder_vicinal_boundary_exact
#print axioms InfiniteLadders.cartesianLadder_hasInducedC4
#print axioms InfiniteLadders.halfInfiniteLadder_vicinal_boundary
#print axioms InfiniteLadders.infiniteLadder_vicinal_antichain
#print axioms InfiniteLadders.mobiusLadder_triangleFree
#print axioms InfiniteLadders.mobiusLadder_vicinal_antichain
#print axioms InfiniteLadders.mobiusLadder_six_not_antichain
#print axioms InfiniteLadders.mobiusLadder_hasInduced2K2
#print axioms InfiniteLadders.mobiusLadder_even_not_bipartite
#print axioms InfiniteLadders.mobiusLadder_odd_bipartite
#print axioms InfiniteLadders.prismGraph_triangleFree
#print axioms InfiniteLadders.prismGraph_vicinal_antichain
#print axioms InfiniteLadders.prismGraph_even_bipartite
#print axioms InfiniteLadders.prismGraph_odd_not_bipartite
#print axioms InfiniteLadders.grassmann_codim_cartesianLadder
#print axioms InfiniteLadders.grassmann_codim_mobiusLadder
#print axioms InfiniteLadders.pirashvili_k2k1_ladder
#print axioms InfiniteLadders.pirashvili_k2k1_mobius

-- Pillar 2: Infinite p-Ladder Bound Quiver & Rectangular Incidence Algebras (6)
#print axioms InfiniteLadders.rectRelCount_formula
#print axioms InfiniteLadders.rectRelCount_tilting_window
#print axioms InfiniteLadders.PLadderCornerAlg.mul_assoc
#print axioms InfiniteLadders.pLadderRel_iff_rectLe
#print axioms InfiniteLadders.pladder_window_iso_incidence
#print axioms InfiniteLadders.pladder_cutoff_sharp

-- Pillar 3: Spectral Geometry, P^1 Sign Cocycles, Hochschild-Serre & Uncountable 2-Torsion (12)
#print axioms InfiniteLadders.p1Omega_cocycle
#print axioms InfiniteLadders.p1Omega_sl2_invariant
#print axioms InfiniteLadders.p1Omega_negAct
#print axioms InfiniteLadders.hs_d2_preserves_weight
#print axioms InfiniteLadders.p1_cocycle_survives_E30
#print axioms InfiniteLadders.p1_cocycle_survives_wagnerM8
#print axioms InfiniteLadders.p1_cocycle_survives_ladder8
#print axioms InfiniteLadders.d2_31_comp_d2_12_zero
#print axioms InfiniteLadders.claw_two_torsion_exact
#print axioms InfiniteLadders.signedClaw_two_torsion
#print axioms InfiniteLadders.claw_kronecker_orthogonal
#print axioms InfiniteLadders.infiniteLadder_uncountable_two_torsion

-- Pillar 4: Milnor lim¹, Mittag-Leffler, Boardman RE_∞ & Symmetric Leibniz Tower (11)
#print axioms InfiniteLadders.InvTower.lim1Vanishes_iff_trivial
#print axioms InfiniteLadders.InvTower.surjective_tower_lim1_zero
#print axioms InfiniteLadders.InvTower.mittag_leffler_lim1_zero
#print axioms InfiniteLadders.InvTower.lag_one_ml_lim1_zero
#print axioms InfiniteLadders.CochainTower.milnor_exact_sequence
#print axioms InfiniteLadders.lim_mul_p_zero
#print axioms InfiniteLadders.lim1_mul_p_nonzero
#print axioms InfiniteLadders.boardman_strong_convergence_of_ml
#print axioms InfiniteLadders.boardman_p_adic_re_nonzero
#print axioms InfiniteLadders.symLeibniz2_split_retraction
#print axioms InfiniteLadders.ladderSymLeibnizTower_lim1_zero
