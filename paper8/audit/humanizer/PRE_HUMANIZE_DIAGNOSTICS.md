# Proof-Preserving PDF Humanizer Audit Report (`HUMANIZER-1.1`)

- **Target Manuscript:** `c:/Games/LIE math/paper8/audit/humanizer/pre_humanize_baseline/nilpotent_spectral_geometry_infinite_ladders.pre.tex` (`sha256-lf:46c2b2829d7ec298`)
- **Elapsed:** `61 ms` (`Python 3.13.12`, `Windows-11-10.0.26300-SP0`)
- **Verdict:** **`ACTION REQUIRED`** (`14` expository findings)

---

## 1. The 6-Pillar Scorecard (`R-S-D-A-B-I`)

| Letter | Pillar | Status | Operational Summary |
|---|---|---|---|
| **R** | **Roadmaps** | **Fail (`3`)** | Plain-English lead-ins (10-18 lines) & signposted '\emph{Strategy.}' (>18-line / multi-claim proofs) (`3` findings) |
| **S** | **Symbols** | **Pass** | Zero cross-section / within-proof structural symbol collisions + clean Notation Table (`0` findings) |
| **D** | **Decompression** | **Fail (`3`)** | Hard paragraph density cap, explicit Claim/Case blocks, load-bearing formulas displayed (`3` findings) |
| **A** | **Anchors** | **Pass** | Low-dimensional concrete intuition bridges before abstract general theorems (`0` findings) |
| **B** | **Bouncer** | **Fail (`8`)** | Zero LLM hype adverbs, sweep triads, throat-clearing, or mid-sentence em-dashes (`8` findings) |
| **I** | **Invariance** | **N/A** | Diagnostic-only run (`--pre` baseline not supplied) |

---

## 2. Expository Findings (`R`, `S`, `D`, `A`, `B`)

- **`[B:ai-prose-em-dash-cadence]`** (L128, `abstract`): Prose em-dash ('---') parenthetical detected (6 total > cap 0): 'We develop a unified algebraic, spectral, and homological study of finite, M\"obius, prism'.
  - *Suggested fix:* Replace mid-sentence '---' parentheticals with parentheses (...), a colon, or a separate sentence.
- **`[B:ai-prose-hype-adverb]`** (L140, `section:1`): LLM telltale phrase 'remarkably' detected in prose.
  - *Suggested fix:* Delete the evaluative adverb and let the mathematical statement carry the weight (Serre / Archiv style).
- **`[B:ai-prose-em-dash-cadence]`** (L140, `section:1`): Prose em-dash ('---') parenthetical detected (6 total > cap 0): 'Ladder graphs sit at the exact crossroads of all three themes—and, remarkably, at a fourth'.
  - *Suggested fix:* Replace mid-sentence '---' parentheticals with parentheses (...), a colon, or a separate sentence.
- **`[D:mega-paragraph-density]`** (L319, `proof:thm:nilpotent-ladders`): Unbroken proof block in 'thm:nilpotent-ladders' spans ~8.6 rendered lines (823 glyphs, 36 inline math spans; cap is 10.5 lines / 30 spans).
  - *Suggested fix:* Decompress into explicit \textbf{Claim} / \textbf{Case} paragraphs and promote load-bearing equations or inequalities to centered \[ ... \] displays.
- **`[R:missing-proof-roadmap]`** (L319, `proof:thm:nilpotent-ladders`): Long/multi-part proof of 'thm:nilpotent-ladders' (~26.6 rendered lines, multi_block=False) requires an explicit '\emph{Strategy.}' roadmap paragraph.
  - *Suggested fix:* Prepend a 2-4 sentence '\emph{Strategy.}' paragraph explaining the proof's game plan before introducing local variables or ':= ' binders.
- **`[B:ai-prose-em-dash-cadence]`** (L321, `proof:thm:nilpotent-ladders`): Prose em-dash ('---') parenthetical detected (6 total > cap 0): 'For~(i), $L_N$, $L_\infty^+$, and $L_\infty$ admit the explicit $2$-coloring $(i, a) \maps'.
  - *Suggested fix:* Replace mid-sentence '---' parentheticals with parentheses (...), a colon, or a separate sentence.
- **`[D:mega-paragraph-density]`** (L326, `proof:thm:nilpotent-ladders`): Unbroken proof block in 'thm:nilpotent-ladders' spans ~7.6 rendered lines (728 glyphs, 35 inline math spans; cap is 10.5 lines / 30 spans).
  - *Suggested fix:* Decompress into explicit \textbf{Claim} / \textbf{Case} paragraphs and promote load-bearing equations or inequalities to centered \[ ... \] displays.
- **`[R:missing-proof-roadmap]`** (L502, `proof:thm:spectral-geometry`): Long/multi-part proof of 'thm:spectral-geometry' (~33.6 rendered lines, multi_block=False) requires an explicit '\emph{Strategy.}' roadmap paragraph.
  - *Suggested fix:* Prepend a 2-4 sentence '\emph{Strategy.}' paragraph explaining the proof's game plan before introducing local variables or ':= ' binders.
- **`[D:jammed-inline-formula]`** (L507, `proof:thm:spectral-geometry`): Load-bearing formula '$(d_2^{1,2}\alpha)(v, l_a, l_b; e_c) = \alpha(l_b, [v, l_a], e_c) - \alph...' (86 rendered glyphs, 122 TeX chars) is jammed inline in 'thm:spectral-geometry'.
  - *Suggested fix:* Promote this formula to a centered \[ ... \] display for visual breathing room.
- **`[R:missing-proof-roadmap]`** (L578, `proof:thm:towers`): Long/multi-part proof of 'thm:towers' (~25.1 rendered lines, multi_block=False) requires an explicit '\emph{Strategy.}' roadmap paragraph.
  - *Suggested fix:* Prepend a 2-4 sentence '\emph{Strategy.}' paragraph explaining the proof's game plan before introducing local variables or ':= ' binders.
- **`[B:ai-prose-hype-adverb]`** (L604, `section:5`): LLM telltale phrase 'Remarkably' detected in prose.
  - *Suggested fix:* Delete the evaluative adverb and let the mathematical statement carry the weight (Serre / Archiv style).
- **`[B:ai-prose-em-dash-cadence]`** (L628, `table:tab:adjoint-tower`): Prose em-dash ('---') parenthetical detected (6 total > cap 0): '$L_3$ & $244$ & $42$ & $202$ & $196$ & $196$ & --- & $6 \;(= 4\cdot 3 - 6)$ \\'.
  - *Suggested fix:* Replace mid-sentence '---' parentheticals with parentheses (...), a colon, or a separate sentence.
- **`[B:ai-prose-em-dash-cadence]`** (L629, `table:tab:adjoint-tower`): Prose em-dash ('---') parenthetical detected (6 total > cap 0): '$L_4$ & $512$ & $80$ & $432$ & $422$ & --- & --- & $10 \;(= 4\cdot 4 - 6)$ \\'.
  - *Suggested fix:* Replace mid-sentence '---' parentheticals with parentheses (...), a colon, or a separate sentence.
- **`[B:ai-prose-em-dash-cadence]`** (L630, `table:tab:adjoint-tower`): Prose em-dash ('---') parenthetical detected (6 total > cap 0): '$L_5$ & $872$ & $130$ & $742$ & --- & --- & --- & --- \\'.
  - *Suggested fix:* Replace mid-sentence '---' parentheticals with parentheses (...), a colon, or a separate sentence.

---

## 5. Extracted Structural Symbol Inventory (`7` Bindings)

Suggested / verified `booktabs` LaTeX Notation Summary:

```latex
\begin{center}
\footnotesize
\begin{tabular}{@{}lll@{}}
\toprule
Symbol & Mathematical role & Scope \\
\midrule
$F$ & field & Sec.~4 \\
$G$ & vector subspace & Sec.~2, Sec.~4 \\
$L_2$ & vector subspace & Sec.~2 \\
$R$ & ring & Sec.~3 \\
$T$ & vector subspace & Sec.~5 \\
$W_L$ & vector subspace & Sec.~3 \\
\bottomrule
\end{tabular}
\end{center}
```

---

## 6. `HUMANIZER-1.1` YAML Compliance Certificate

```yaml
protocol: HUMANIZER-1.1
target_post: "nilpotent_spectral_geometry_infinite_ladders.pre.tex (sha256_lf:46c2b2829d7ec298)"
target_pre: "none"
six_pillar_scorecard: "R:fail, S:pass, D:fail, A:pass, B:fail, I:na"
expository_findings_count: 14
structural_symbol_bindings_audited: 7
verdict: "ACTION REQUIRED"
```
