# Paper 3: Complement Duality, Rigidity, Exact Integrability, and Modular Anomalies in Deformations of Graph Lie Algebras

*Julien Menet (December 2026)*

- **Read PDF:** [`paper/graph_adjoint_deformations.pdf`](paper/graph_adjoint_deformations.pdf)
- **LaTeX Source:** [`paper/graph_adjoint_deformations.tex`](paper/graph_adjoint_deformations.tex)
- **Lean 4.36.0 Library (`GraphDeformations`):** [`lean/`](lean/) — zero external dependencies, 4,834 lines, 139 theorems/lemmas (including internal helpers), 35 `#print axioms`-audited top-level theorems ([Lean-to-LaTeX Audit](../definition_audit.md))
- **Python Cross-Check:** [`scripts/verify_deformations.py`](scripts/verify_deformations.py) — zero external dependencies

## Summary of Main Results

- **Grassmannian Normal-Space Geometry & Universal Complement Self-Duality (arbitrary field $k$):**
  - The vicinal preorder reverses identically under graph complementation: $`(V, \preceq_{\overline{G}}) = (V, \preceq_G)^{\mathrm{op}}`$, giving an explicit Lie algebra isomorphism $`\mathrm{Der}_0(\mathfrak{n}_G) \xrightarrow{\sim} \mathrm{Der}_0(\mathfrak{n}_{\overline{G}})`$ via $`A \mapsto -A^\top`$.
  - Canonically identifying $`H^2_{\mathrm{CE}}(\mathfrak{n}_G, \mathfrak{n}_G)_0 \cong T_{K_G}\mathrm{Gr}(\bar{m}, \Lambda^2 V_k) / (\mathfrak{gl}(V_k) \cdot K_G)`$ upgrades this via matrix transposition $`\psi \mapsto \psi^\top`$ to a direct, characteristic-free, $`\mathrm{Aut}(G)`$-equivariant isomorphism $`H^2_{\mathrm{CE}}(\mathfrak{n}_G, \mathfrak{n}_G)_0 \xrightarrow{\sim} H^2_{\mathrm{CE}}(\mathfrak{n}_{\overline{G}}, \mathfrak{n}_{\overline{G}})_0`$. Complement invariance holds in weights $0$ and $-3$ and fails sharply in weights $-1$ and $-2$.
- **Complete Rigidity Classifications & Weight-$-1$ Extremality (arbitrary field $k$):**
  - **Graded $2$-step rigidity:** $`H^2_{\mathrm{CE}}(\mathfrak{n}_G, \mathfrak{n}_G)_0 = 0 \iff G \in \{K_n, \overline{K_n}\} \cup \{K_2 \sqcup K_1, P_3, 2K_2, C_4\}`$ (every rigid graph appearing in a complement pair; for $n \ge 5$, no nontrivial graph subspace has an infinitesimally open $`\mathrm{GL}_n`$-orbit).
  - **Disjunctive vicinal bounds:** $`2\bar{m} \le \lvert \preceq^\cup_G \rvert \le n\bar{m}`$. The pure-$\beta$ summand exhausts $`H^2_{\mathrm{CE}}(\mathfrak{n}_G, \mathfrak{n}_G)_{-1}`$ iff $`G \cong K_n`$; the lower bound $`2\bar{m}`$ holds on every graph of girth $\ge 5$ and $\delta(G) \ge 3$ (e.g., Petersen $`\mathcal{P}`$); the upper bound $`n\bar{m}`$ holds iff every independent triple consists solely of isolated vertices (e.g., $`L(K_5) = \overline{\mathcal{P}}`$).
  - **Full infinitesimal rigidity:** $`\dim_k H^2_{\mathrm{CE}}(\mathfrak{n}_G, \mathfrak{n}_G) \ge 2m^2 + 2\bar{m} \ge 2`$ for all $n \ge 2$, so $`H^2_{\mathrm{CE}}(\mathfrak{n}_G, \mathfrak{n}_G) = 0 \iff \lvert V\rvert \le 1`$.
- **Exact (Non-Formal) Linear Integrability & Non-Nilpotent Deformations (arbitrary field $k$):**
  - Every weight-$0$ cocycle and every commuting pure-$\beta$ weight-$-1$ cocycle integrates linearly via $`\mu_t = [\cdot, \cdot] + t\varphi`$ to an exact Lie bracket for every $t \in k$.
  - On every graph with $m \ge 1$, an explicit rank-$1$ pure-$\beta$ cocycle deforms $`\mathfrak{n}_G`$ linearly into a non-nilpotent $2$-step solvable Lie algebra satisfying $`\mathrm{ad}_{\mu_t}(v_{u_0})^r(e_0) = t^r e_0 \neq 0`$ for all $t \neq 0$ and $r \ge 1$.
- **Weight-$-2$ Decomposition & Modular Anomalies in $\mathrm{char}(k) \in \{2, 3\}$:**
  - Exact characteristic-free splitting: $`H^2_{\mathrm{CE}}(\mathfrak{n}_G, \mathfrak{n}_G)_{-2} \cong (Z^2_{\mathrm{triv}}(G) \otimes V^{\mathrm{iso}}_k) \oplus \bigoplus_i H^2_{\mathrm{CE}}(\mathfrak{n}_{C_i}, \mathfrak{n}_{C_i})_{-2}`$.
  - Universal $`\mathrm{Sym}^2(V_k^*)`$ family of dimension $\binom{n+1}{2}$ on $`K_n`$ over every field $k$.
  - Explicit **$\mathrm{char}(k) = 3$ triangle $3$-form anomalies** whenever $`N_G(w_0) \subseteq T`$ for a triangle $T$ (explaining $`K_3: 6 \to 9`$, $`K_4: 10 \to 20`$, and $`K_5: 15 \to 15`$ stability) and **$\mathrm{char}(k) = 2$ leaf-cherry anomalies** obstructed by $`2e_{uv} = 0`$ in $\mathrm{char}(k) \neq 2$ (explaining $`P_n`$ and $`S_r`$ jumps). Exhaustive verification across all 208 graphs on $\lvert V\rvert \le 6$ finds 79 anomalies in $\mathrm{char} = 2$ (including 3 leaf-free graphs with $\delta \ge 2$), 125 in $\mathrm{char} = 3$, and 0 in $\mathrm{char} = 5, 7$.

## Verify Locally

```bash
cd lean
lake clean && lake build && lake env lean GraphDeformations/Verify.lean

cd ../scripts
python3 verify_deformations.py
```
