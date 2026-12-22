# Proof-Preserving PDF Humanizer Audit Report (`HUMANIZER-1.1`)

- **Target Manuscript:** `c:/Games/LIE math/paper7/audit/humanizer/pre_humanize_baseline/pirashvili_higher_splitting.pre.tex` (`sha256-lf:771d192ed2429dbc`)
- **Elapsed:** `138 ms` (`Python 3.13.12`, `Windows-11-10.0.26300-SP0`)
- **Verdict:** **`ACTION REQUIRED`** (`13` expository findings)

---

## 1. The 6-Pillar Scorecard (`R-S-D-A-B-I`)

| Letter | Pillar | Status | Operational Summary |
|---|---|---|---|
| **R** | **Roadmaps** | **Fail (`2`)** | Plain-English lead-ins (10-18 lines) & signposted '\emph{Strategy.}' (>18-line / multi-claim proofs) (`2` findings) |
| **S** | **Symbols** | **Pass** | Zero cross-section / within-proof structural symbol collisions + clean Notation Table (`0` findings) |
| **D** | **Decompression** | **Fail (`10`)** | Hard paragraph density cap, explicit Claim/Case blocks, load-bearing formulas displayed (`10` findings) |
| **A** | **Anchors** | **Pass** | Low-dimensional concrete intuition bridges before abstract general theorems (`0` findings) |
| **B** | **Bouncer** | **Fail (`1`)** | Zero LLM hype adverbs, sweep triads, throat-clearing, or mid-sentence em-dashes (`1` findings) |
| **I** | **Invariance** | **N/A** | Diagnostic-only run (`--pre` baseline not supplied) |

---

## 2. Expository Findings (`R`, `S`, `D`, `A`, `B`)

- **`[D:mega-paragraph-density]`** (L283, `proof:thm:deg1-split`): Unbroken proof block in 'thm:deg1-split' spans ~6.2 rendered lines (600 glyphs, 32 inline math spans; cap is 10.5 lines / 30 spans).
  - *Suggested fix:* Decompress into explicit \textbf{Claim} / \textbf{Case} paragraphs and promote load-bearing equations or inequalities to centered \[ ... \] displays.
- **`[D:mega-paragraph-density]`** (L318, `proof:thm:deg1-split`): Unbroken proof block in 'thm:deg1-split' spans ~8.5 rendered lines (813 glyphs, 32 inline math spans; cap is 10.5 lines / 30 spans).
  - *Suggested fix:* Decompress into explicit \textbf{Claim} / \textbf{Case} paragraphs and promote load-bearing equations or inequalities to centered \[ ... \] displays.
- **`[D:mega-paragraph-density]`** (L318, `proof:thm:deg1-split`): Unbroken proof block in 'thm:deg1-split' spans ~8.3 rendered lines (800 glyphs, 41 inline math spans; cap is 10.5 lines / 30 spans).
  - *Suggested fix:* Decompress into explicit \textbf{Claim} / \textbf{Case} paragraphs and promote load-bearing equations or inequalities to centered \[ ... \] displays.
- **`[D:mega-paragraph-density]`** (L318, `proof:thm:deg1-split`): Unbroken proof block in 'thm:deg1-split' spans ~6.9 rendered lines (662 glyphs, 41 inline math spans; cap is 10.5 lines / 30 spans).
  - *Suggested fix:* Decompress into explicit \textbf{Claim} / \textbf{Case} paragraphs and promote load-bearing equations or inequalities to centered \[ ... \] displays.
- **`[D:jammed-inline-formula]`** (L336, `proof:thm:deg1-split`): Load-bearing formula '$\sum_{\tau \in S_4} W_{120}(\tau \cdot \mathbf{d}) = 120...' (25 rendered glyphs, 56 TeX chars) is jammed inline in 'thm:deg1-split'.
  - *Suggested fix:* Promote this formula to a centered \[ ... \] display for visual breathing room.
- **`[D:jammed-inline-formula]`** (L385, `proof:prop:petersen`): Load-bearing formula '$T(w, [v_1, v_2], v_3) - T(w, [v_1, v_3], v_2) + T(w, [v_2, v_3], v_1) = ...' (65 rendered glyphs, 74 TeX chars) is jammed inline in 'prop:petersen'.
  - *Suggested fix:* Promote this formula to a centered \[ ... \] display for visual breathing room.
- **`[R:roadmap-density-or-length]`** (L416, `proof:thm:heisenberg-tail`): Signposted roadmap in 'thm:heisenberg-tail' has 1 sentence(s) and math-glyph ratio 17% (expected 2-5 plain-English sentences, <= 42% math).
  - *Suggested fix:* Keep the strategy paragraph concise (2-4 plain-English sentences) with minimal inline symbols.
- **`[B:ai-prose-throat-clearing]`** (L454, `section:4`): LLM telltale phrase 'Notice that' detected in prose.
  - *Suggested fix:* Delete throat-clearing filler ('Notice that ...' -> state the claim directly).
- **`[D:mega-paragraph-density]`** (L471, `proof:thm:heisenberg-tail`): Unbroken proof block in 'thm:heisenberg-tail' spans ~7.8 rendered lines (746 glyphs, 31 inline math spans; cap is 10.5 lines / 30 spans).
  - *Suggested fix:* Decompress into explicit \textbf{Claim} / \textbf{Case} paragraphs and promote load-bearing equations or inequalities to centered \[ ... \] displays.
- **`[R:missing-proof-roadmap]`** (L505, `proof:thm:heisenberg-tail`): Medium proof of 'thm:heisenberg-tail' (~22.6 rendered lines) lacks a clean plain-English opening lead-in: introduces local ':=' definitions inside the opening paragraph.
  - *Suggested fix:* Open medium proofs (10-18 lines) with an unmarked 1-2 sentence plain-English lead-in before binding local variables.
- **`[D:jammed-inline-formula]`** (L608, `proof:thm:comb-dict`): Load-bearing formula '$(\dCE^2 \eta)(v_x, v_y, v_z) = \eta([v_x, v_y], v_z) + \eta([v_x, v_z], ...' (72 rendered glyphs, 100 TeX chars) is jammed inline in 'thm:comb-dict'.
  - *Suggested fix:* Promote this formula to a centered \[ ... \] display for visual breathing room.
- **`[D:jammed-inline-formula]`** (L621, `proof:thm:comb-dict`): Load-bearing formula '$(\dL^2 \psi_e)(x, y, z) = [x, y]_e z_e + y_e [x, z]_e + x_e [y, z]_e...' (55 rendered glyphs, 68 TeX chars) is jammed inline in 'thm:comb-dict'.
  - *Suggested fix:* Promote this formula to a centered \[ ... \] display for visual breathing room.
- **`[D:jammed-inline-formula]`** (L639, `proof:thm:comb-dict`): Load-bearing formula '$\Delta(e, [v_x, v_y], v_z) = \Delta(e, [v_x, v_z], v_y) = \Delta(e, [v_y...' (60 rendered glyphs, 84 TeX chars) is jammed inline in 'thm:comb-dict'.
  - *Suggested fix:* Promote this formula to a centered \[ ... \] display for visual breathing room.

---

## 5. Extracted Structural Symbol Inventory (`13` Bindings)

Suggested / verified `booktabs` LaTeX Notation Summary:

```latex
\begin{center}
\footnotesize
\begin{tabular}{@{}lll@{}}
\toprule
Symbol & Mathematical role & Scope \\
\midrule
$G$ & vector subspace & Sec.~1, Sec.~5 \\
$R$ & ring & Sec.~1, Sec.~2, Sec.~4, Sec.~5 \\
$T$ & vector subspace & Sec.~3 \\
$V_k$ & algebra or quotient & Sec.~2 \\
$\mathcal{H}$ & vector subspace & Sec.~1, Sec.~5 \\
$q$ & bilinear or quadratic form & Sec.~2 \\
\bottomrule
\end{tabular}
\end{center}
```

---

## 6. `HUMANIZER-1.1` YAML Compliance Certificate

```yaml
protocol: HUMANIZER-1.1
target_post: "pirashvili_higher_splitting.pre.tex (sha256_lf:771d192ed2429dbc)"
target_pre: "none"
six_pillar_scorecard: "R:fail, S:pass, D:fail, A:pass, B:fail, I:na"
expository_findings_count: 13
structural_symbol_bindings_audited: 13
verdict: "ACTION REQUIRED"
```
