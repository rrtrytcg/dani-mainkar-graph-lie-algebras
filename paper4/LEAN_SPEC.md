# Paper 4 — Zero-Dependency Lean 4.36.0 Formalization Blueprint (`GraphIntegralForms`)

This blueprint specifies the exact module structure, proof tricks, and ~26 audited declarations for porting Paper 4 to zero-dependency Lean 4.36.0 (matching `GraphLie`, `GraphLeibniz`, and `GraphDeformations`, with zero Mathlib dependencies and zero `sorry`).

## Key Zero-Dependency Design Choices

1. **No Smith Normal Form algorithm needed:**
   For every trivial-SNF certificate ($\mathrm{SNF}(M) = (1^r)$ for an $r \times c$ integer matrix $M$), prove the strictly stronger and 1-line-checkable predicate:
   ```lean
   def HasIntRightInverse {r c : Nat} (M : Fin r → Fin c → Int) : Prop :=
     ∃ R : Fin c → Fin r → Int, ∀ i j : Fin r, (∑ k : Fin c, M i k * R k j) = if i = j then 1 else 0
   ```
   A right inverse $R$ over $\mathbb{Z}$ immediately implies surjectivity $\mathbb{Z}^c \to \mathbb{Z}^r$, hence $\mathrm{SNF}(M) = (1^r)$ and full rank $r$ modulo every prime $p$.

2. **Symbolic `d : Int` polynomial identities for $L_G(d)$:**
   All rational-equivalence equations $P_d^\top S_i P_d = \sum_j Q_{ij} G_j$, $\det P_d = d^2$, $\det Q_d^{(G)} \in \{-d^3, d^4, d^5\}$, and $M_d^2 = d M_d$ hold universally for `d : Int` and discharge by `fin_cases` + `omega` / `ring`-free `Int` arithmetic lemmas.

3. **No Kronecker / Ja'Ja classification or Mathlib determinant theory needed:**
   - For $2K_2$ and $P_4$: work directly in the lower-triangular bases $(e_3, e_1, e_2, e_4)$ and $(e_2, e_4, e_1, e_3)$, where invertibility of a lower-triangular matrix over $\mathbb{F}_p$ is literally `∀ i, M i i ≠ 0` (completely elementary induction on `N : Nat`!).
   - For $C_4$: formalize the two-sided ideal proof directly using the 4 explicit $\mathrm{GL}_2(\mathbb{Z})$ span identities for $E_{11}, E_{12}, E_{21}, E_{22}$ and the Hamming-weight block lower-triangular grading on $(\mathbb{F}_p^4)^{\otimes N}$.

---

## Module Layout (`paper4/lean/GraphIntegralForms/`)

### 1. `Basic.lean` — Tensors, Flattenings, Restriction, Invertibility Radical
- `Tensor3 (R : Type) (d1 d2 d3 : Nat)` (`Fin d1 → Fin d2 → Fin d3 → R`)
- `Restrict3` ($T \le_R S$) and `Iso3` ($T \cong_R S$)
- `HasIntRightInverse` (right-inverse SNF-triviality certificate)
- `InvRadical (S : MatrixSpace F D)` ($\mathcal{N}(\mathcal{S})$)
- **Audited declarations:**
  1. `concise_dimension_rigidity` (Lemma 2.1, over any field `F`)
  2. `no_integral_twist_blindness_3` (Theorem 2.2, via Cauchy–Binet / minor divisibility)
  3. `invRadical_is_subspace` (Lemma 2.4(1))
  4. `invRadical_iso3_invariant` (Lemma 2.4(2): `T ≅_F T'` implies bijection on invertible slices and linear isomorphism on $\mathcal{N}$)

### 2. `Witness1.lean` — Warm-Up $2 \times 2 \times 2$ Symmetric Witness
- Explicit `T1`, `T2`, `A`, `C`
- **Audited declarations:**
  5. `witness1_rational_equiv` ($(A \otimes A \otimes (A/4))(T_1) = T_2$, cleared by factor $4$)
  6. `witness1_snf_trivial` (explicit right-inverse witnesses for all 3 flattenings of $T_1, T_2$)
  7. `witness1_mod2_W` ($T_2 \bmod 2 = W$)
  8. `witness1_equal_power_incomparable` ($T_1^{\otimes N} \not\le_{\mathbb{Z}} T_2^{\otimes N}$ and $T_2^{\otimes N} \not\le_{\mathbb{Z}} T_1^{\otimes N}$ for all $N \ge 1$)

### 3. `GraphLattices.lean` — Dani–Mainkar Lattices, Complement Duality, Threshold Rigidity
- `SimpleGraph (n : Nat)` (reusing Paper 1–3's exact definition!)
- `dmTensor (G : SimpleGraph n)` ($T_G$)
- `SaturatedSublattice` and unimodular pairing $\langle \cdot, \cdot \rangle$ on $\Lambda^2 \mathbb{Z}^n$
- `IsThreshold` (inductive construction via `addIsolated` and `complement`, equivalent to `{2K2, P4, C4}`-free)
- **Audited declarations:**
  9. `dm_F3_right_inverse` (Proposition 3.1: $\mathrm{SNF}(F_3(T_G)) = (1^m)$ for every graph $G$)
  10. `dm_F1_right_inverse` (Proposition 3.1: $\mathrm{SNF}(F_1(T_G)) = (1^{n_{\ge 1}})$ for every graph $G$)
  11. `integral_complement_duality` (Theorem 3.3: $U \mapsto U^\perp$ preserves saturation and $\mathrm{GL}_n(\mathbb{Z})$-orbits)
  12. `flattening_rigid_complement_iff` (Corollary of Theorem 3.3: rigid($G$) $\iff$ rigid($\overline{G}$))
  13. `flattening_rigid_add_isolated` (Lemma 3.4: rigid($H$) $\implies$ rigid($H \sqcup K_1$))
  14. `threshold_flattening_rigid` (Theorem 3.4: every threshold graph $G$ is flattening-SNF rigid)

### 4. `MinimalAntichains.lean` — Unified $L_G(d)$ for $G \in \{2K_2, P_4, C_4\}$
- Parametric definitions `P_d (d : Int)`, `A2`, `B2 (d : Int)`, `C2`, `D2`
- **Audited declarations:**
  15. `P_d_det` ($\det P_d = d^2$ for all `d : Int`)
  16. `L_bracket_compat_2K2`, `L_bracket_compat_P4`, `L_bracket_compat_C4` (Lemma 4.1(1) for all `d : Int`)
  17. `L_snf_trivial_all` (Lemma 4.1(2): explicit right-inverse witnesses for $F_1, F_2, F_3$ for all `d : Int`)
  18. `M_d_quadratic` (Lemma 4.1(3): $(-A_2 B_2(d))^2 = d (-A_2 B_2(d))$ over $\mathbb{Z}$ for all `d : Int`)
  19. `radical_sep_2K2` (Theorem 4.2(1): $\dim \mathcal{N} = 0$ vs $2^N - 1$ for all prime $p$ and $N \ge 1$)
  20. `radical_sep_P4` (Theorem 4.2(2): $\dim \mathcal{N} = 3^N - 2^N$ vs $3^N - 1$ for all prime $p$ and $N \ge 1$)
  21. `gl2_span_M2` (exact 4 integral identities $\mathrm{span}(\mathrm{GL}_2) = M_2$ over any field)
  22. `radical_sep_C4` (Theorem 4.2(3): $\dim \mathcal{N} = 0$ vs $\ge 4^N - 3^N$ for all prime $p$ and $N \ge 1$)
  23. `infinite_antichain_minimal` (Corollary 4.3(1): pairwise $\le_{\mathbb{Z}}$-incomparability on all $N \ge 1$ whenever $\operatorname{rad}(d_1) \neq \operatorname{rad}(d_2)$)

### 5. `DirectSumLift.lean` — $H \sqcup 2K_2$ Lift & Explicit $C_5$ Family
- **Audited declarations:**
  24. `direct_sum_lift_strict_ineq` (Theorem 4.4: $I_k^{2^{N-k}} < I_k (p^{m_H^k})^{2^{N-k}-1}$ for $0 < I_k < p^{m_H^k}$)
  25. `direct_sum_lift_incomparable` (Theorem 4.4: equal-power incomparability for $\mathfrak{n}_H(\mathbb{Z}) \oplus L_{2K_2}(d)$)
  26. `L_C5_compat_and_snf` (Section 5.1: exact $(P_d^{(5)}, Q_d^{(C_5)})$ compatibility and trivial SNFs for all `d : Int`)

### 6. `Verify.lean` — Axiom Audit
- Runs `#print axioms` on all 26 declarations above, verifying dependence solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorryAx` and zero custom axioms.
