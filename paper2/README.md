# Paper 2: Adjoint Leibniz Cohomology, Pirashvili Splitting, and Graded Deformations of Dani–Mainkar Graph Lie Algebras

*Julien Menet (December 2026)*

- **Read PDF:** [`paper/graph_leibniz_cohomology.pdf`](paper/graph_leibniz_cohomology.pdf)
- **LaTeX Source:** [`paper/graph_leibniz_cohomology.tex`](paper/graph_leibniz_cohomology.tex)
- **Lean 4.36.0 Library (`GraphLeibniz`):** [`lean/`](lean/) — zero external dependencies, 6,044 lines, 212 theorems/lemmas (including internal helpers), 31 `#print axioms`-audited top-level declarations ([Lean-to-LaTeX Audit](../definition_audit.md))
- **Python Cross-Check:** [`scripts/verify_cohomology.py`](scripts/verify_cohomology.py) — zero external dependencies

## Summary of Main Results
- **Invariant Symmetric Forms & Cartan–Koszul Map ($\mathrm{char}(k) \neq 2$):** $`(S^2 \mathfrak{n}_G^*)^{\mathfrak{n}_G} \cong S^2 V_k^* \oplus k^{T(G)}`$ of dimension $\binom{|V|+1}{2} + t(G)$; the cochain-level Cartan–Koszul map vanishes identically iff $G$ is triangle-free.
- **Universal Pirashvili Splitting & Triangle-Free Rigidity ($\mathrm{char}(k) \neq 2$):** An explicit alternating triangle coboundary lift (`triangleLift`) kills Pirashvili's connecting map $`\delta : H^0_{\mathrm{rel}} \to H^3_{\mathrm{CE}}`$ identically for *every* graph $G$ (both adjoint and trivial coefficients), splitting $`HL^2(\mathfrak{n}_G, \mathfrak{n}_G) \cong H^2_{\mathrm{CE}}(\mathfrak{n}_G, \mathfrak{n}_G) \oplus H^0_{\mathrm{rel}}(\mathfrak{n}_G, \mathfrak{n}_G)`$ and $`HL^2(\mathfrak{n}_G, k) \cong H^2_{\mathrm{CE}}(\mathfrak{n}_G, k) \oplus (S^2\mathfrak{n}_G^*)^{\mathfrak{n}_G}`$. Evaluating Fialowski–Magnin–Mandal (2013, Thm. 2) on $`\mathfrak{n}_G`$, the coupled-cocycle space vanishes iff $G$ is triangle-free.
- **Two-Step Equivariant Symmetric Tower ($\mathrm{char}(k) \neq 2$):** The nested chain $`ZL^2_0(\mathfrak{n}_G, \mathfrak{n}_G) \subseteq H^0_{\mathrm{rel}}(\mathfrak{n}_G, \mathfrak{n}_G) \subseteq \mathrm{Hom}_{\mathfrak{n}_G}(S^2\mathfrak{n}_G, \mathfrak{n}_G)`$ isolates triangles $`t(G)\dim\mathfrak{z}(\mathfrak{n}_G)`$ at the first quotient and nontrivial components $`|V| \cdot c_{\ge 2}(G)`$ at the second via $`\kappa_{\lambda, C}(x, y) = \lambda(x)\pi_C(y) + \lambda(y)\pi_C(x)`$, yielding a degree-2 connectivity equivalence theorem.
- **Characteristic-Free Graded Adjoint Lie Cohomology (arbitrary field $k$, including $\mathrm{char}(k) = 2$):**
  - $`\dim_k H^2_{\mathrm{CE}}(\mathfrak{n}_G, \mathfrak{n}_G)_0 = \binom{\lvert V\rvert}{2}\lvert E\rvert - \lvert V\rvert^2 - \lvert E\rvert^2 + \lvert\preceq_G\rvert`$
  - Complete weight-$-1$ split exact classification: $`0 \to Z^2_{\mathrm{CE}}(\mathfrak{n}_G, k)_{-3} \otimes E_k \to H^2_{\mathrm{CE}}(\mathfrak{n}_G, \mathfrak{n}_G)_{-1} \to \mathrm{Inc}_k^\cup(G) \to 0`$, giving $`\dim_k H^2_{\mathrm{CE}}(\mathfrak{n}_G, \mathfrak{n}_G)_{-1} = m\bigl(nm - \binom{n}{3} + i_3(G)\bigr) + \lvert\preceq^\cup_G\rvert`$ with $`\lvert\preceq^\cup_G\rvert \ge 2\bar{m}`$ and equality whenever $G$ has girth $\ge 5$ and $\delta(G) \ge 3$
  - Universal weight-$-3$ vanishing: $`H^2_{\mathrm{CE}}(\mathfrak{n}_G, \mathfrak{n}_G)_{-3} = 0`$
  - Weight-$-2$ rigidity: $`H^2_{\mathrm{CE}}(\mathfrak{n}_G, \mathfrak{n}_G)_{-2} = 0`$ whenever $`(V, \preceq_G)`$ is an antichain (which automatically forces $\delta(G) \ge 2$ for $|V| \ge 2$, and holds for all graphs of girth $\ge 5$ and $\delta \ge 2$). In particular, for the 25-dim Petersen algebra $`\mathfrak{n}_{\mathcal{P}}`$, $`\dim_k H^2_{\mathrm{CE}}(\mathfrak{n}_{\mathcal{P}}, \mathfrak{n}_{\mathcal{P}}) = 360 + 960 + 0 + 0 = 1320`$ over every field $k$, and $`\dim_k HL^2(\mathfrak{n}_{\mathcal{P}}, \mathfrak{n}_{\mathcal{P}}) = 1320 + 825 = 2145`$ for $\mathrm{char}(k) \neq 2$.

## Verify Locally

```bash
cd lean
lake clean && lake build && lake env lean GraphLeibniz/Verify.lean

cd ../scripts
python3 verify_cohomology.py
```
