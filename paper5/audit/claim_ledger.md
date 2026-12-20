# Paper 5 Granular Claim Ledger (`MESHUGAH-1.2`)

Target: `paper5/paper/hypergraph_3lie_zforms.tex` & `paper5/lean/Paper5Tier3Cert.lean`

| ID | Location | Claim Summary & Verification Anchor |
|---|---|---|
| **CL-01** | Thm. 2.2 | Shifted Borel--Iwasawa Rigidity (`thm:shifted-rigidity`): every shifted $k$-uniform hypergraph ($k \ge 2$) is graded commutator-saturated $\mathbb{Z}$-form rigid (`test_shifted_borel_iwasawa_rigidity_vs_link_threshold_intersecting`). |
| **CL-02** | Rem. 2.3 | Shifted vs. link-threshold census (`rem:shifted-census`): $48/48$ shifted on $n \le 6$; $30$ non-intersecting shifted at $n=6, m \ge 11$. |
| **CL-03** | Prop. 2.4 | $1$-Shadow and $2$-Shadow Defect Criterion (`prop:shadow-defect`): mod-$p$ contraction rank characterization of $1\mid 3$ and $2\mid 2$ SNFs. |
| **CL-04** | Rem. 2.5 | Complete $n \le 6$ census hierarchy (`rem:census-hierarchy`): $2{,}177$ hypergraphs; $986$ Tier-1, $1{,}633$ Tier-2, $22$ Tier-3 ($14$ analytic-rank blind). |
| **CL-05** | Thm. 2.6 | Complete $2\mid 2$ SNF classification of $H_r$ ($r \ge 3$, `thm:hr-snf`): stabilizer $\mathrm{GL}(A) \times \mathrm{GL}(B)$ and 4-regime local SNF recovering $(d_{r-1}, d_r)$. |
| **CL-06** | Thm. 3.1 | Merged-leg invariance and restriction monotonicity (`thm:bond-monotone`), Lean core `singular_factor_blocks_left_inverse`. |
| **CL-07** | Thm. 3.2 | Tier-3 witness `W1` (`thm:w1-w3`(1)): $10$ vs. $9$ rank-$1$ slices in $9$-dim $\mathcal{M}_{12\mid 34}$, Lean-certified (`w1_merged_leg_rank1_separation`). |
| **CL-08** | Thm. 3.2 | Tier-3 witness `W3` (`thm:w1-w3`(2)): $b^{\max}_{12\mid 34}: 4 \to 3$, Lean-certified (`w3_std_product_bond_achieves_rank4`, `w3_tw_all_4096_product_bonds_rank_le_3`). |
| **CL-09** | Rem. 3.3 | Scope of `W1` blindness ($\mathrm{prank}_{\mathbb{F}_2} = 4$) and `W3` $N=1$ drop (`rem:w3-n1-scope`). |
| **CL-10** | Lemma 4.2 | Base-point independence and tensor-power closure (`lem:compression-basepoint`), Lean core `transitive_algebra_forbids_proper_invariant_subspace`. |
| **CL-11** | Thm. 4.3 | All-power ($N \ge 1$) equal-power border-restriction and $\mathbb{Z}$-restriction theorem (`thm:all-power-border`) via DVR saturation over $K[[\varepsilon]]$. |
| **CL-12** | Thm. 4.4 | Lean-certified all-power witness `W13` (`thm:w13-w21`(1)): $S_3$ symmetry + full $M_6(\mathbb{F}_2)$ vs. dim-$3$ compression pair (`w13_std_left_generates_full_M6`, `w13_tw_left_has_dim3_compression_pair`). |
| **CL-13** | Thm. 4.4 | Lean-certified all-6-oriented-cuts witness `W21` (`thm:w13-w21`(2)): full $M_6(\mathbb{F}_2)$ vs. dim-$3$ LEFT and dim-$5$ RIGHT compression pairs (`w21_std_right_generates_full_M6`, `w21_tw_right_has_dim5_compression_pair`). |
| **CL-14** | Rem. 4.5 | Exact sharpness boundary (`rem:unequal-counterexample`): $2\times 2$ upper-triangular $\mathcal{M}_2^{\otimes 2}$ counterexample for $M > N$ + Paper 4 $P_4/C_4/C_5$ audit. |
| **CL-15** | Prop. 5.1 | Simultaneous two-cut restriction monotonicity (`prop:two-cut-monotone`) for joint product-bond Pareto envelope and $\Phi_{C_1, C_2}(T)$. |
| **CL-16** | Table 1 | Complete 22-witness Tier-3 coverage (`tab:tier3-summary`): $22/22$ prod & merged-leg, $16/22$ radical, $2/22$ $b^{\max}$, $10/22$ all-power. |
| **CL-17** | Table 2 | All 17 machine-checked Lean 4.36.0 theorems (`tab:lean`), 5-kernel audited (`vault_5kernel_receipt.json`, axiom `propext` only). |
