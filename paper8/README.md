# Nilpotent Spectral Geometry of Infinite Ladders

Self-contained **12-page** research note, **zero-dependency Lean 4.36.0** formalization (`InfiniteLadders`, 184 public theorems, 48 axiom-audited headline declarations), pure Python 3 exact-arithmetic verification suite, and SHA-256 timestamp receipt.

- **Manuscript (12 pages):** [`paper/nilpotent_spectral_geometry_infinite_ladders.pdf`](paper/nilpotent_spectral_geometry_infinite_ladders.pdf) · [`.tex` source](paper/nilpotent_spectral_geometry_infinite_ladders.tex)
- **Lean 4.36.0 Library:** [`lean/InfiniteLadders/`](lean/InfiniteLadders/) (`Basic`, `LadderGraphs`, `PLadderIncidence`, `SpectralGeometry`, `TowersAndBoardman`, `Verify`)
- **Exact Python Verification & Axiom Auditor:** [`scripts/verify_infinite_ladders.py`](scripts/verify_infinite_ladders.py) (4 suites, stdlib only, zero floats) · [`scripts/audit_axioms.py`](scripts/audit_axioms.py)
- **Cryptographic Provenance:** [`SHA256SUMS.txt`](SHA256SUMS.txt) · [`TIMESTAMP_RECEIPT.md`](TIMESTAMP_RECEIPT.md)
- **Research Statement & 3-Month Roadmap:** [`ROADMAP.md`](ROADMAP.md)

## Four Formalized Pillars

1. **Nilpotent Ladders (`LadderGraphs.lean`, Theorem 2.2):** Exact boundary-mode conservation ($4 \to 2 \to 0$) across $L_N \to L_\infty^+ \to L_\infty$; sharp toral-rigidity phase transition at Wagner's Möbius ladder $M_8$ for $M_{2k}$ and orientable prisms $\Pi_k$ ($k \ge 4$); non-thresholdness ($C_4$ / $2K_2$); bipartiteness parity switch; closed-form Grassmannian orbit codimensions $2N(3N-4)(N-2)$ and $2k(3k^2-8k+1)$; and $\mathbb{F}_2$ Pirashvili $\delta_1$-ranks $2(N-2)(3N-5)$ and $6k(k-3)$.
2. **Infinite $p$-Ladder Quiver (`PLadderIncidence.lean`, Theorem 3.1):** Canonical $R$-algebra isomorphism $e_{W_L}\Lambda_p e_{W_L} \cong \operatorname{Inc}_R([1,2]\times[1,L])$ for every $L \le p$ (rank $\frac{3}{2}L(L+1)$; tilting window rank $3\binom{p}{2}$ at $L = p-1$) with sharp $x^p = 0$ breakdown at $L = p+1$.
3. **Spectral Geometry (`SpectralGeometry.lean`, Theorem 4.1):** $\mathrm{GL}_2^+(F)$-invariant $\mathbb{P}^1(F)$ orientation $3$-cocycle surviving in $E_3^{3,0}(\mathfrak{n}_G;\mathbb{Z})$ whenever $\alpha(G) \ge 3$ (Wagner $M_8$, `ladder8` $= L_4$, $L_\infty$); Möbius vs. prism parity separation ($M_8$ vs. $Q_3$ at $E_3^{4,0}$ and $E_3^{2,1}$); exact integral claw $2$-torsion with Kronecker-orthogonal functional $\chi_C$; and split surjection $E_3^{3,1}(\mathfrak{n}_{L_\infty};\mathbb{Z})[2] \twoheadrightarrow \prod_{\mathbb{Z}\times\{0,1\}} \mathbb{Z}/2\mathbb{Z}$.
4. **Inverse Towers (`TowersAndBoardman.lean`, Theorem 5.1 & Proposition 5.2):** General Mittag-Leffler vanishing ($\varprojlim^1 = 0$) plus lag-$1$ and split-retract corollaries; full Milnor exact sequence for levelwise-surjective cochain towers; elementary alternating-sequence proof of $\varprojlim^1(\mathbb{Z},\times p) \neq 0$ for every $p \ge 2$ witnessing Boardman's $RE_\infty$ obstruction; symmetric Leibniz ladder split retraction; and exact $\mathbb{F}_{10007}$ adjoint weight-$-1$ ladder restriction tower ($L_2 \hookrightarrow L_3 \hookrightarrow L_4 \hookrightarrow L_5$) exhibiting cokernel $4N-6$ and lag-$1$ stabilization (Conjecture 6.1, *The Infinite Ladder Conjecture*).

## Reproduction Commands

```bash
# 1. Verify all 12 SHA-256 digests
sha256sum -c SHA256SUMS.txt

# 2. Clean-room Lean 4.36.0 build, fresh kernel replay, and 48-declaration axiom audit
(cd lean && lake clean && lake build \
  && lake env leanchecker --fresh InfiniteLadders \
  && lake env lean InfiniteLadders/Verify.lean 2>&1 | python3 ../scripts/audit_axioms.py 48)

# 3. Exact Python 3 verification suite
python3 scripts/verify_infinite_ladders.py
```

## License

- **Code** (Lean 4 formalizations and Python verification scripts): [MIT License](LICENSE)
- **Manuscript** (LaTeX source and compiled 12-page PDF): [CC BY 4.0](LICENSE-MANUSCRIPTS.md)
