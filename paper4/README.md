# Paper 4: Flattening-SNF Rigidity, Integral Complement Duality, and Equal-Power Tensor Incomparability for Dani–Mainkar Graph Lie Lattices

*Julien Menet (December 2026)*

- **Compiled PDF:** [`paper/graph_lie_integral_forms.pdf`](paper/graph_lie_integral_forms.pdf) (17 pages)
- **LaTeX Source:** [`paper/graph_lie_integral_forms.tex`](paper/graph_lie_integral_forms.tex)
- **Python Cross-Check:** [`scripts/verify_integral_forms.py`](scripts/verify_integral_forms.py) — zero external dependencies (runs in < 3s)
- **Lean 4.36.0 Verification:** [`lean/GraphIntegralForms/`](lean/GraphIntegralForms/) — **40 audited zero-dependency declarations** (`0` `sorry`, standard axioms only: `propext`, `Classical.choice`, `Quot.sound`)
- **Lean 4 Blueprint:** [`LEAN_SPEC.md`](LEAN_SPEC.md)

## Summary of Main Results

- **General Tensor Rigidity & Structural Pruning (Arbitrary Order $r$):**
  - **Concise-Dimension Rigidity:** Over any field $\mathbb{k}$, matching concise flattening ranks on all $r$ legs forces $T \le_{\mathbb{k}} S \implies T \cong_{\mathbb{k}} S$.
  - **No Concise Integral-Twist Blindness:** For concise integral tensors, any one-sided integral twist $T' = (A_1 \otimes \dots \otimes A_r)(T)$ ($A_i \in M_{d_i}(\mathbb{Z})$) preserving the flattening determinantal divisors $\Delta_i$ forces $A_i \in \mathrm{GL}_{d_i}(\mathbb{Z})$ ($T' \cong_{\mathbb{Z}} T$). Flattening-blind witnesses live strictly in rational $\mathbb{Z}$-forms with canceling denominators across legs.
  - **Invertibility Radical $\mathcal{N}(\mathcal{S})$:** The subspace $\{R \in \mathcal{S} : \forall S \in \mathcal{S},\; \det(S+R)\neq 0 \iff \det(S)\neq 0\}$ has dimension invariant under full unconstrained $3$-tensor isomorphism over any field.

- **Dani–Mainkar Graph Lie Lattices, Integral Complement Duality, and Threshold Rigidity:**
  - **Universal Flattening-SNF Triviality:** Every graph Lie lattice $\mathfrak{n}_G(\mathbb{Z})$ satisfies $\mathrm{SNF}(F_1) = \mathrm{SNF}(F_2) = (1^{n_{\ge 1}})$ and $\mathrm{SNF}(F_3) = (1^m)$.
  - **Integral Complement Duality:** Annihilator duality $U \mapsto U^\perp$ in $\Lambda^2 \mathbb{Z}^n$ gives a $\mathrm{GL}_n(\mathbb{Z})$-orbit-preserving bijection between saturated $\mathbb{Z}$-forms of $\mathfrak{n}_G(\mathbb{Q})$ and $\mathfrak{n}_{\overline{G}}(\mathbb{Q})$; mode-$3$ flattening-SNF rigidity is invariant under $G \leftrightarrow \overline{G}$.
  - **Universal Threshold Rigidity:** Every threshold graph $G$ (on any $n \ge 1$ vertices) is flattening-SNF rigid — every graded $2$-step nilpotent Lie lattice $L \cong_{\mathbb{Q}} \mathfrak{n}_G(\mathbb{Q})$ with $\mathrm{SNF}(F_3(T_L)) = (1^m)$ satisfies $L \cong_{\mathbb{Z}} \mathfrak{n}_G(\mathbb{Z})$ (the integral counterpart of Paper 1's parabolicity theorem).

- **Unified Infinite Equal-Power Antichains for $\{2K_2, P_4, C_4\}$ and Direct-Sum Lifts:**
  - A single explicit integer matrix $P_d$ ($\det P_d = d^2$) generates a unified parametric family $L_G(d)$ ($d \ge 1$) for all three forbidden induced subgraphs of threshold graphs $G \in \{2K_2, P_4, C_4\}$, each with trivial SNFs $(1^4, 1^4, 1^m)$ and exact bad-reduction locus $\{p \text{ prime} : p \mid d\}$.
  - For every prime $p$ and every equal tensor power $N \ge 1$:
    - $2K_2$: $\dim_{\mathbb{F}_p} \mathcal{N} = 0$ vs. $2^N - 1$ (invertible slices: $(p-1)^{2^N}$ vs. $(p-1)p^{2^N-1}$).
    - $P_4$: $\dim_{\mathbb{F}_p} \mathcal{N} = 3^N - 2^N$ vs. $3^N - 1$ (invertible slices: $(p-1)^{2^N} p^{3^N - 2^N}$ vs. $(p-1)p^{3^N-1}$).
    - $C_4$: $\dim_{\mathbb{F}_p} \mathcal{N} = 0$ (via two-sided ideals in $M_{2^N}(\mathbb{F}_p)$) vs. $\ge 4^N - 3^N$.
  - Thus $\{L_G(d) : d \ge 1 \text{ squarefree}\}$ is an infinite flattening-SNF-trivial antichain under $\le_{\mathbb{Z}}$ across all $N \ge 1$, giving a complete classification on $|V| \le 4$: $\mathfrak{n}_G(\mathbb{Z})$ is flattening-SNF rigid iff $G$ is threshold.
  - Direct-sum lift to $H \sqcup 2K_2$ for all $N \ge 1$ whenever $\mathfrak{n}_H(\mathbb{F}_p)$ has an invertible slice (e.g., any graph $H$ admitting a perfect matching).

- **Five-Vertex Family & Exhaustive $|V| \le 6$ Verification:**
  - Explicit family $L_{C_5}(d)$ for the $5$-cycle $C_5$, with closed-form rank-$2$ counts $(p-1)(3p+1) < 5p(p-1)$ separating $L_{C_5}(p)$ from $\mathfrak{n}_{C_5}(\mathbb{F}_p)$ for every prime $p \ge 2$ (yielding an infinite $N = 1$ antichain for all squarefree $d \ge 1$).
  - Exhaustive check across all $208$ graphs on $|V| \le 6$: all $31$ threshold graphs ($\delta \ge 1$) are rigid, and all $124/124$ non-threshold graphs ($\delta \ge 1$) admit primal concise, flattening-SNF-trivial $\mathbb{Z}$-forms strictly separated mod $2$.

## Verify Locally

```bash
# Exact Python cross-checks (zero external dependencies)
python3 scripts/verify_integral_forms.py

# Zero-dependency Lean 4.36.0 build, clean-room kernel replay, and strict 3-axiom audit (40 declarations)
cd lean
lake clean && lake build && lake env leanchecker --fresh GraphIntegralForms && lake env lean GraphIntegralForms/Verify.lean
```
