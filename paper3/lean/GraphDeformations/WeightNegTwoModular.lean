import GraphDeformations.Integrability

/-!
# Weight `-2` Decomposition & Modular Cohomology Anomalies (`char(K) = 2, 3`)

This module formalizes the weight-`-2` Chevalley–Eilenberg 2-cochain complex
`C^2(n_G, n_G)_{-2} = Hom_K(V_K ⊗ E_K, V_K) ⊕ Hom_K(Λ^2 E_K, E_K)` (with `B^2_{CE,-2} = 0`)
and proves five structural theorems:

1. **Isolated-Vertex Decoupling (`weightNegTwo_isolated_block_decouples`):**
   Every `z ∈ Z^2_triv(G)` and isolated vertex `w₀` yields an exact weight-`-2` CE 2-cocycle
   `(γ, 0)` supported on `v_{w₀}` over every field `K` (the `Z^2_triv(G) ⊗ V_K^{iso}` summand).
2. **Connected-Component Block-Diagonality (`weightNegTwo_component_block_diagonal`):**
   For every weight-`-2` CE 2-cocycle `(γ, δ)` over every field `K`, if `w` is non-isolated and
   `e ∈ Edge G` lies in a different connected component from `w`, then `γ u e w = 0` for all `u`,
   and `δ e₁ e₂ = 0` whenever `e₁, e₂` lie in different connected components.
3. **Complete-Graph Symmetric-Form Family (`complete_symForm_weightNegTwo_isCocycle`):**
   For every complete graph `K_n`, every symmetric bilinear form `B : Fin n → Fin n → K`, and
   every field `K`, `Φ_B(v_u, [v_a, v_b]) = B(u, a) v_b - B(u, b) v_a` extends to an exact
   weight-`-2` CE 2-cocycle (spanning the `C(n+1, 2)`-dimensional space for `char(K) ≠ 3`).
4. **Characteristic-3 Triangle 3-Form Anomaly (`charThree_triangle_weightNegTwo_isCocycle`):**
   Over every field `K` with `[CharThree K]`, for every graph `G`, every ordered triangle
   `T = (a, b, c)`, and every vertex `w₀` with `N_G(w₀) ⊆ {a, b, c}`, the triangle 3-form map
   `γ_{T, w₀}(u, e) = ω_T(u, e.1, e.2) v_{w₀}` extends to an exact weight-`-2` CE 2-cocycle.
5. **Characteristic-2 Leaf-Cherry Anomaly (`charTwo_leaf_weightNegTwo_isCocycle`):**
   Over every field `K` with `[CharTwo K]`, for every graph `G`, every leaf `u` with unique
   neighbor `v`, and every second neighbor `z ≠ u` of `v`, the 3-entry leaf-cherry map
   (`γ(u, e_{vz}) = v_u`, `γ(z, e_{uv}) = v_u`, `δ(e_{uv}, e_{vz}) = e_{uv}`) is an exact
   weight-`-2` CE 2-cocycle (obstructed by `2 · e_{uv} = 0` in `char(K) ≠ 2`).
-/

namespace GraphDeformations

section WeightNegTwo

variable {n : Nat} (G : SimpleGraph n) {K : Type} [CommField K]

/-- Weight-`-2` CE 2-cochain `(γ, δ)` where `γ : Fin n → Edge G → Fin n → K` encodes
`φ(v_u, e)_w` and `δ : Edge G → Edge G → Edge G → K` encodes `φ(e₁, e₂)_f` (evaluated over
distinct ordered edge pairs via `δ(e₁, e₂)` when `e₁ < e₂` using `edgeLt`). -/
def edgeLt (e₁ e₂ : Edge G) : Prop :=
  e₁.1.1 < e₂.1.1 ∨ (e₁.1.1 = e₂.1.1 ∧ e₁.1.2 < e₂.1.2)

instance decEdgeLt (e₁ e₂ : Edge G) : Decidable (edgeLt G e₁ e₂) := by
  unfold edgeLt; infer_instance

theorem edgeLt_irrefl (e : Edge G) : ¬ edgeLt G e e := by
  intro h; rcases h with h1 | ⟨_, h2⟩
  · exact Nat.lt_irrefl _ h1
  · exact Nat.lt_irrefl _ h2

theorem edgeLt_asymm {e₁ e₂ : Edge G} (h : edgeLt G e₁ e₂) : ¬ edgeLt G e₂ e₁ := by
  intro h'
  rcases h with h1 | ⟨heq1, h2⟩
  · rcases h' with h1' | ⟨heq1', _⟩
    · exact Nat.lt_asymm h1 h1'
    · rw [heq1'] at h1; exact Nat.lt_irrefl _ h1
  · rcases h' with h1' | ⟨_, h2'⟩
    · rw [heq1] at h1'; exact Nat.lt_irrefl _ h1'
    · exact Nat.lt_asymm h2 h2'

theorem edgeLt_trichotomy (e₁ e₂ : Edge G) :
    edgeLt G e₁ e₂ ∨ e₁ = e₂ ∨ edgeLt G e₂ e₁ := by
  by_cases h1 : e₁.1.1 < e₂.1.1
  · exact Or.inl (Or.inl h1)
  · by_cases h2 : e₂.1.1 < e₁.1.1
    · exact Or.inr (Or.inr (Or.inl h2))
    · have heq1 : e₁.1.1 = e₂.1.1 :=
        Fin.ext (Nat.le_antisymm (Nat.le_of_not_lt h2) (Nat.le_of_not_lt h1))
      by_cases h3 : e₁.1.2 < e₂.1.2
      · exact Or.inl (Or.inr ⟨heq1, h3⟩)
      · by_cases h4 : e₂.1.2 < e₁.1.2
        · exact Or.inr (Or.inr (Or.inr ⟨heq1.symm, h4⟩))
        · have heq2 : e₁.1.2 = e₂.1.2 :=
            Fin.ext (Nat.le_antisymm (Nat.le_of_not_lt h4) (Nat.le_of_not_lt h3))
          exact Or.inr (Or.inl (Subtype.ext (Prod.ext heq1 heq2)))

/-- Skew-symmetric weight-`-2` CE 2-cochain `(γ, δ)` on `n_G`, guaranteed alternating
(`φ x x = 0`) over every field `K` including `char(K) = 2`. -/
def weightNegTwo2Cochain (γ : Fin n → Edge G → Fin n → K)
    (δ : Edge G → Edge G → Edge G → K)
    (x y : GraphLieElem n G K) : GraphLieElem n G K where
  v := fun w =>
    edgeSum G fun ed =>
      finSum fun u : Fin n =>
        (x.v u * y.e ed - y.v u * x.e ed) * γ u ed w
  e := fun f =>
    edgeSum G fun e₁ =>
      edgeSum G fun e₂ =>
        if edgeLt G e₁ e₂ then (x.e e₁ * y.e e₂ - x.e e₂ * y.e e₁) * δ e₁ e₂ f else 0

/-- Alternating `δ`-extension matching `weightNegTwo2Cochain` on basis edge pairs `(e₁, e₂)`. -/
def δExt (δ : Edge G → Edge G → Edge G → K) (e₁ e₂ f : Edge G) : K :=
  if edgeLt G e₁ e₂ then δ e₁ e₂ f else if edgeLt G e₂ e₁ then -(δ e₂ e₁ f) else 0

theorem δExt_self (δ : Edge G → Edge G → Edge G → K) (e f : Edge G) :
    δExt G δ e e f = 0 := by
  unfold δExt
  simp only [edgeLt_irrefl G e, ↓reduceIte]

theorem δExt_antisymm (δ : Edge G → Edge G → Edge G → K) (e₁ e₂ f : Edge G) :
    δExt G δ e₂ e₁ f = -(δExt G δ e₁ e₂ f) := by
  unfold δExt
  by_cases h1 : edgeLt G e₁ e₂
  · have h2 : ¬ edgeLt G e₂ e₁ := edgeLt_asymm G h1
    simp only [h1, h2, ↓reduceIte]
  · by_cases h2 : edgeLt G e₂ e₁
    · simp only [h1, h2, ↓reduceIte, CommField.neg_neg]
    · simp only [h1, h2, ↓reduceIte, CommField.neg_zero]

/-- **Exact Coordinate Characterization of Weight-`-2` CE 2-Cocycles:**
A pair `(γ, δ)` (with `δ` skew-symmetric: `δ e e f = 0` and `δ e₂ e₁ f = -δ e₁ e₂ f`)
is a weight-`-2` CE 2-cocycle if and only if:
1. For every `w ∈ Fin n`, `fun u e => γ u e w` lies in `InZ2Triv G`, and
2. For every `a, b ∈ Fin n`, every `e, f ∈ Edge G`,
   `[v_a, γ(v_b, e)]_f - [v_b, γ(v_a, e)]_f = δ([v_a, v_b], e)_f`. -/
def WeightNegTwoCocycleEq (γ : Fin n → Edge G → Fin n → K)
    (δ : Edge G → Edge G → Edge G → K) : Prop :=
  (∀ e f : Edge G, δ e e f = 0) ∧
  (∀ e₁ e₂ f : Edge G, δ e₂ e₁ f = -(δ e₁ e₂ f)) ∧
  (∀ w : Fin n, InZ2Triv G (fun u e => γ u e w)) ∧
  (∀ a b : Fin n, ∀ e f : Edge G,
    (kronecker a f.1.1 * γ b e f.1.2 - kronecker a f.1.2 * γ b e f.1.1) -
    (kronecker b f.1.1 * γ a e f.1.2 - kronecker b f.1.2 * γ a e f.1.1) =
    if h : a < b ∧ G.adj a b then δ ⟨(a, b), h⟩ e f
    else if h' : b < a ∧ G.adj b a then -(δ ⟨(b, a), h'⟩ e f)
    else 0)

/-! ### 1. Isolated-Vertex Decoupling (`Z^2_triv(G) ⊗ V_K^{iso}`) -/

/-- **Theorem (Isolated-Vertex Decoupling):**
If `w₀` is an isolated vertex of `G` and `z ∈ Z^2_triv(G)`, then the weight-`-2` cochain
`γ(u, e, w) = (if w = w₀ then z u e else 0)` with `δ = 0` satisfies `WeightNegTwoCocycleEq`
over every field `K`. -/
theorem weightNegTwo_isolated_block_decouples
    {w₀ : Fin n} (hiso : G.IsIsolated w₀)
    {z : Fin n → Edge G → K} (hz : InZ2Triv G z) :
    WeightNegTwoCocycleEq G
      (fun u e w => if w = w₀ then z u e else 0)
      (fun _ _ _ => (0 : K)) := by
  refine ⟨fun _ _ => rfl, fun _ _ _ => CommField.neg_zero.symm, ?_, ?_⟩
  · intro w a b c
    by_cases hw : w = w₀
    · subst hw; simp only [↓reduceIte]; exact hz a b c
    · simp only [hw, ↓reduceIte]
      have h0 : ∀ x y : Fin n,
          (if _ : x < y ∧ G.adj x y then (0 : K) else if _ : y < x ∧ G.adj y x then -(0 : K) else 0) = 0 := by
        intro x y; split
        · rfl
        · split
          · exact CommField.neg_zero
          · rfl
      rw [h0 a b, h0 a c, h0 b c, CommField.sub_zero, CommField.add_zero]
  · intro a b e f
    have hne1 : f.1.1 ≠ w₀ := fun heq => hiso f.1.2 (heq ▸ f.2.2)
    have hne2 : f.1.2 ≠ w₀ := fun heq => hiso f.1.1 (heq ▸ G.symm f.2.2)
    simp only [hne1, hne2, ↓reduceIte, CommField.mul_zero, CommField.sub_zero]
    split
    · rfl
    · split
      · exact CommField.neg_zero.symm
      · rfl

/-! ### 2. Connected-Component Block-Diagonality -/

/-- **Theorem (Connected-Component Block-Diagonality):**
Let `(γ, δ)` satisfy `WeightNegTwoCocycleEq G γ δ` over an arbitrary field `K`.
1. If `w` is non-isolated and edge `e` lies in a different connected component from `w`
   (`¬ G.Reachable w e.1.1`), then `γ u e w = 0` for **every** vertex `u ∈ Fin n`.
2. If edges `e₁, e₂` lie in different connected components (`¬ G.Reachable e₁.1.1 e₂.1.1`),
   then `δ e₁ e₂ f = 0` for **every** edge `f ∈ Edge G`. -/
theorem weightNegTwo_component_block_diagonal
    {γ : Fin n → Edge G → Fin n → K} {δ : Edge G → Edge G → Edge G → K}
    (hcoc : WeightNegTwoCocycleEq G γ δ) :
    (∀ (w u : Fin n) (e : Edge G), ¬ G.IsIsolated w → ¬ G.Reachable w e.1.1 → γ u e w = 0) ∧
    (∀ (e₁ e₂ f : Edge G), ¬ G.Reachable e₁.1.1 e₂.1.1 → δ e₁ e₂ f = 0) := by
  have hγ : ∀ (w u : Fin n) (e : Edge G), ¬ G.IsIsolated w → ¬ G.Reachable w e.1.1 → γ u e w = 0 := by
    intro w u e hni hnr
    -- Since `w` is non-isolated, pick a neighbor `p` of `w`.
    have hex_p : ∃ p : Fin n, G.adj w p := by
      apply Classical.byContradiction; intro hno
      exact hni (fun v hv => hno ⟨v, hv⟩)
    rcases hex_p with ⟨p, hwp⟩
    have hwp_ne : w ≠ p := G.ne_of_adj hwp
    by_cases hru : G.Reachable w u
    · -- Case 1: `u` lies in `w`'s component, so `u` is NOT adjacent to `e.1.1` or `e.1.2`!
      have hnu1 : ¬ G.adj u e.1.1 := fun hadj =>
        hnr (G.reachable_trans hru (SimpleGraph.Reachable.step hadj (SimpleGraph.Reachable.refl _)))
      have hnu2 : ¬ G.adj u e.1.2 := fun hadj =>
        hnr (G.reachable_trans hru
          (SimpleGraph.Reachable.step hadj
            (SimpleGraph.Reachable.step (G.symm e.2.2) (SimpleGraph.Reachable.refl _))))
      have htriv := hcoc.2.2.1 w u e.1.1 e.1.2
      have h1 : (if h : u < e.1.1 ∧ G.adj u e.1.1 then γ e.1.2 ⟨(u, e.1.1), h⟩ w
          else if h' : e.1.1 < u ∧ G.adj e.1.1 u then -(γ e.1.2 ⟨(e.1.1, u), h'⟩ w) else 0) = 0 := by
        split
        · rename_i hc; exact absurd hc.2 hnu1
        · split
          · rename_i hc; exact absurd (G.symm hc.2) hnu1
          · rfl
      have h2 : (if h : u < e.1.2 ∧ G.adj u e.1.2 then γ e.1.1 ⟨(u, e.1.2), h⟩ w
          else if h' : e.1.2 < u ∧ G.adj e.1.2 u then -(γ e.1.1 ⟨(e.1.2, u), h'⟩ w) else 0) = 0 := by
        split
        · rename_i hc; exact absurd hc.2 hnu2
        · split
          · rename_i hc; exact absurd (G.symm hc.2) hnu2
          · rfl
      have h3 : (if h : e.1.1 < e.1.2 ∧ G.adj e.1.1 e.1.2 then γ u ⟨(e.1.1, e.1.2), h⟩ w
          else if h' : e.1.2 < e.1.1 ∧ G.adj e.1.2 e.1.1 then -(γ u ⟨(e.1.2, e.1.1), h'⟩ w) else 0) =
          γ u e w := by
        split
        · rename_i hc
          have heq : (⟨(e.1.1, e.1.2), hc⟩ : Edge G) = e := by apply Subtype.ext; cases e.1; rfl
          rw [heq]
        · rename_i hnot; exact absurd e.2 hnot
      rw [h1, h2, h3, CommField.sub_zero, CommField.zero_add] at htriv
      exact htriv
    · -- Case 2: `u` is NOT in `w`'s component, so `u ≠ w`, `u ≠ p`, and `¬ G.adj p u`!
      have huw : u ≠ w := fun heq => by subst heq; exact hru (SimpleGraph.Reachable.refl u)
      have hup : u ≠ p := fun heq => by subst heq; exact hru (SimpleGraph.Reachable.step hwp (SimpleGraph.Reachable.refl u))
      have hnpu : ¬ G.adj p u := fun hadj =>
        hru (SimpleGraph.Reachable.step hwp (SimpleGraph.Reachable.step hadj (SimpleGraph.Reachable.refl u)))
      -- Evaluate the mixed equation on `(p, u, e)` at the edge `f = {p, w}`!
      have hrhs0 : ∀ f : Edge G,
          (if h : p < u ∧ G.adj p u then δ ⟨(p, u), h⟩ e f
           else if h' : u < p ∧ G.adj u p then -(δ ⟨(u, p), h'⟩ e f) else 0) = 0 := by
        intro f; split
        · rename_i hc; exact absurd hc.2 hnpu
        · split
          · rename_i hc; exact absurd (G.symm hc.2) hnpu
          · rfl
      by_cases hlt : p < w
      · let f : Edge G := ⟨(p, w), hlt, G.symm hwp⟩
        have hmix := hcoc.2.2.2 p u e f
        rw [hrhs0 f] at hmix
        simp only [f, kronecker, hwp_ne.symm, hup, huw, ↓reduceIte,
          CommField.one_mul, CommField.zero_mul, CommField.sub_zero] at hmix
        exact hmix
      · have hgt : w < p :=
          Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Fin.val_ne_of_ne hwp_ne)
        let f : Edge G := ⟨(w, p), hgt, hwp⟩
        have hmix := hcoc.2.2.2 p u e f
        rw [hrhs0 f] at hmix
        simp only [f, kronecker, hwp_ne.symm, hup, huw, ↓reduceIte,
          CommField.one_mul, CommField.zero_mul, CommField.zero_sub, CommField.sub_zero] at hmix
        have := congrArg Neg.neg hmix
        rw [CommField.neg_neg, CommField.neg_zero] at this
        exact this
  refine ⟨hγ, ?_⟩
  intro e₁ e₂ f hnr
  -- Evaluate the mixed equation on `(e₁.1.1, e₁.1.2, e₂, f)`:
  -- Both `f.1.1` and `f.1.2` are non-isolated; if `f.1.1` is reachable from `e₁.1.1` then it is
  -- NOT reachable from `e₂.1.1`, so `γ _ e₂ f.1.1 = γ _ e₂ f.1.2 = 0`!
  -- And if `f.1.1` is NOT reachable from `e₁.1.1`, then `e₁.1.1, e₁.1.2 ∉ {f.1.1, f.1.2}`, so all Kronecker deltas vanish!
  have hmix := hcoc.2.2.2 e₁.1.1 e₁.1.2 e₂ f
  have hrhs : (if h : e₁.1.1 < e₁.1.2 ∧ G.adj e₁.1.1 e₁.1.2 then δ ⟨(e₁.1.1, e₁.1.2), h⟩ e₂ f
      else if h' : e₁.1.2 < e₁.1.1 ∧ G.adj e₁.1.2 e₁.1.1 then -(δ ⟨(e₁.1.2, e₁.1.1), h'⟩ e₂ f) else 0) =
      δ e₁ e₂ f := by
    split
    · rename_i hc
      have heq : (⟨(e₁.1.1, e₁.1.2), hc⟩ : Edge G) = e₁ := by apply Subtype.ext; cases e₁.1; rfl
      rw [heq]
    · rename_i hnot; exact absurd e₁.2 hnot
  rw [hrhs] at hmix
  have hterm0 : ∀ (x y z w : Fin n), G.Reachable e₁.1.1 x → G.adj z w →
      kronecker (K := K) x z * γ y e₂ w = 0 := by
    intro x y z w hrx hzw
    by_cases hxz : x = z
    · subst hxz
      have hni_w : ¬ G.IsIsolated w := fun hiso => hiso x (G.symm hzw)
      have hnr_w : ¬ G.Reachable w e₂.1.1 := fun hrw =>
        hnr (G.reachable_trans hrx (SimpleGraph.Reachable.step hzw hrw))
      rw [hγ w y e₂ hni_w hnr_w, CommField.mul_zero]
    · simp only [kronecker, hxz, ↓reduceIte, CommField.zero_mul]
  have hr1 : G.Reachable e₁.1.1 e₁.1.1 := SimpleGraph.Reachable.refl _
  have hr2 : G.Reachable e₁.1.1 e₁.1.2 := SimpleGraph.Reachable.step e₁.2.2 (SimpleGraph.Reachable.refl _)
  rw [hterm0 e₁.1.1 e₁.1.2 f.1.1 f.1.2 hr1 f.2.2,
      hterm0 e₁.1.1 e₁.1.2 f.1.2 f.1.1 hr1 (G.symm f.2.2),
      hterm0 e₁.1.2 e₁.1.1 f.1.1 f.1.2 hr2 f.2.2,
      hterm0 e₁.1.2 e₁.1.1 f.1.2 f.1.1 hr2 (G.symm f.2.2),
      CommField.sub_zero, CommField.sub_zero] at hmix
  exact hmix.symm

/-! ### 3. Complete-Graph Symmetric-Form Weight-`-2` Cocycles (Every Field `K`) -/

/-- `γ_B(u, (a, b))_w = B(u, a) δ_{w, b} - B(u, b) δ_{w, a}`. -/
def symFormGamma (B : Fin n → Fin n → K) (u : Fin n) (e : Edge G) (w : Fin n) : K :=
  B u e.1.1 * kronecker w e.1.2 - B u e.1.2 * kronecker w e.1.1

/-- Induced `δ_B((a, b), e)_f = [v_a, γ_B(b, e)]_f - [v_b, γ_B(a, e)]_f`. -/
def symFormDelta (B : Fin n → Fin n → K) (e₁ e₂ f : Edge G) : K :=
  (kronecker e₁.1.1 f.1.1 * symFormGamma G B e₁.1.2 e₂ f.1.2 -
   kronecker e₁.1.1 f.1.2 * symFormGamma G B e₁.1.2 e₂ f.1.1) -
  (kronecker e₁.1.2 f.1.1 * symFormGamma G B e₁.1.1 e₂ f.1.2 -
   kronecker e₁.1.2 f.1.2 * symFormGamma G B e₁.1.1 e₂ f.1.1)

/-- **Theorem (Complete-Graph Symmetric-Form Family):**
For every complete graph `K_n` (`∀ u v, u ≠ v → G.adj u v`), every symmetric bilinear form
`B` (`∀ u v, B u v = B v u`), and every field `K`, `(symFormGamma G B, symFormDelta G B)`
satisfies `WeightNegTwoCocycleEq G`. -/
theorem complete_symForm_weightNegTwo_isCocycle
    (hK : ∀ u v : Fin n, u ≠ v → G.adj u v)
    {B : Fin n → Fin n → K} (hB : ∀ u v : Fin n, B u v = B v u) :
    WeightNegTwoCocycleEq G (symFormGamma G B) (symFormDelta G B) := by
  have hkr_sym : ∀ x y : Fin n, kronecker (K := K) x y = kronecker (K := K) y x := by
    intro x y; unfold kronecker
    by_cases h : x = y
    · subst h; simp only [↓reduceIte]
    · have h' : y ≠ x := fun heq => h heq.symm
      simp only [h, h']
  -- Helper: expand `symFormDelta G B e₁ e₂ f` cleanly into a symmetric-in-(e₁, e₂) skew expression!
  -- Specifically, `symFormDelta G B (a, b) (c, d) (p, q)` equals
  --   `B(b, c) * (δ_{a,p} δ_{d,q} - δ_{a,q} δ_{d,p}) - B(b, d) * (δ_{a,p} δ_{c,q} - δ_{a,q} δ_{c,p})
  --  - B(a, c) * (δ_{b,p} δ_{d,q} - δ_{b,q} δ_{d,p}) + B(a, d) * (δ_{b,p} δ_{c,q} - δ_{b,q} δ_{c,p})`.
  have hδ_exp : ∀ (a b c d p q : Fin n) (h1 : a < b ∧ G.adj a b) (h2 : c < d ∧ G.adj c d) (hf : p < q ∧ G.adj p q),
      symFormDelta G B ⟨(a, b), h1⟩ ⟨(c, d), h2⟩ ⟨(p, q), hf⟩ =
      B b c * (kronecker a p * kronecker q d - kronecker a q * kronecker p d) -
      B b d * (kronecker a p * kronecker q c - kronecker a q * kronecker p c) -
      B a c * (kronecker b p * kronecker q d - kronecker b q * kronecker p d) +
      B a d * (kronecker b p * kronecker q c - kronecker b q * kronecker p c) := by
    intro a b c d p q h1 h2 hf
    unfold symFormDelta symFormGamma
    dsimp only
    have halg : ∀ k1 k2 B1 B2 d1 d2 d3 d4 : K,
        k1 * (B1 * d1 - B2 * d2) - k2 * (B1 * d3 - B2 * d4) =
        B1 * (k1 * d1 - k2 * d3) - B2 * (k1 * d2 - k2 * d4) := by
      intro k1 k2 B1 B2 d1 d2 d3 d4
      simp only [CommField.mul_sub]
      have hcomm4 : ∀ x y z : K, x * (y * z) = y * (x * z) := by
        intro x y z; rw [← CommField.mul_assoc, CommField.mul_comm x y, CommField.mul_assoc]
      rw [hcomm4 k1 B1 d1, hcomm4 k1 B2 d2, hcomm4 k2 B1 d3, hcomm4 k2 B2 d4]
      simp only [CommField.sub_eq_add_neg, CommField.neg_add, CommField.neg_neg]
      exact CommField.add_add_add_comm _ _ _ _
    rw [halg (kronecker a p) (kronecker a q) (B b c) (B b d),
        halg (kronecker b p) (kronecker b q) (B a c) (B a d)]
    simp only [CommField.sub_eq_add_neg, CommField.neg_add, CommField.neg_neg, CommField.add_assoc]
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- 1. `δ e e f = 0`
    intro e f
    rcases e with ⟨⟨a, b⟩, hab⟩
    rcases f with ⟨⟨p, q⟩, hpq⟩
    rw [hδ_exp a b a b p q hab hab hpq]
    have h1 : kronecker (K := K) a p * kronecker (K := K) q a -
        kronecker (K := K) a q * kronecker (K := K) p a = 0 := by
      rw [hkr_sym q a, hkr_sym p a, CommField.mul_comm (kronecker a q), CommField.sub_self]
    have h2 : kronecker (K := K) b p * kronecker (K := K) q b -
        kronecker (K := K) b q * kronecker (K := K) p b = 0 := by
      rw [hkr_sym q b, hkr_sym p b, CommField.mul_comm (kronecker b q), CommField.sub_self]
    rw [h1, h2, CommField.mul_zero, CommField.mul_zero, CommField.sub_zero, CommField.sub_zero]
    rw [hB b a]
    have h3 : kronecker (K := K) a p * kronecker (K := K) q b - kronecker (K := K) a q * kronecker (K := K) p b =
        -(kronecker (K := K) b p * kronecker (K := K) q a - kronecker (K := K) b q * kronecker (K := K) p a) := by
      rw [CommField.neg_sub, hkr_sym b q, hkr_sym p a, CommField.mul_comm (kronecker q b) (kronecker a p),
          hkr_sym b p, hkr_sym q a, CommField.mul_comm (kronecker p b) (kronecker a q)]
    rw [h3, CommField.mul_neg, CommField.neg_add_cancel]
  · -- 2. `δ e₂ e₁ f = -δ e₁ e₂ f`
    intro e₁ e₂ f
    rcases e₁ with ⟨⟨a, b⟩, hab⟩
    rcases e₂ with ⟨⟨c, d⟩, hcd⟩
    rcases f with ⟨⟨p, q⟩, hpq⟩
    rw [hδ_exp c d a b p q hcd hab hpq, hδ_exp a b c d p q hab hcd hpq]
    have hD : ∀ x y : Fin n,
        kronecker (K := K) x p * kronecker (K := K) q y - kronecker (K := K) x q * kronecker (K := K) p y =
        -(kronecker (K := K) y p * kronecker (K := K) q x - kronecker (K := K) y q * kronecker (K := K) p x) := by
      intro x y
      rw [CommField.neg_sub, hkr_sym y q, hkr_sym p x, CommField.mul_comm (kronecker q y) (kronecker x p),
          hkr_sym y p, hkr_sym q x, CommField.mul_comm (kronecker p y) (kronecker x q)]
    rw [hD c b, hD c a, hD d b, hD d a, hB d a, hB d b, hB c a, hB c b]
    rw [CommField.mul_neg, CommField.mul_neg, CommField.mul_neg, CommField.mul_neg]
    simp only [CommField.sub_eq_add_neg, CommField.neg_add, CommField.neg_neg]
    have h4 : ∀ t1 t2 t3 t4 : K,
        -t4 + t2 + t3 + -t1 = -t1 + t2 + t3 + -t4 := by
      intro t1 t2 t3 t4
      have hrot : ∀ x y z : K, (x + y) + z = (z + y) + x := by
        intro x y z
        calc (x + y) + z = x + (y + z) := CommField.add_assoc _ _ _
          _ = (y + z) + x := CommField.add_comm _ _
          _ = (z + y) + x := by rw [CommField.add_comm y z]
      rw [CommField.add_assoc (-t4) t2 t3, CommField.add_assoc (-t1) t2 t3]
      exact hrot (-t4) (t2 + t3) (-t1)
    exact h4 _ _ _ _
  · -- 3. `InZ2Triv G (fun u e => symFormGamma G B u e w)` for every `w`!
    intro w a b c
    -- Since `G` is complete (`hK`), for any `x, y`, the bracket term equals
    -- `B z x δ_{w, y} - B z y δ_{w, x}` identically (even when `x = y`, both sides are 0)!
    have hbr : ∀ x y z : Fin n,
        (if h : y < z ∧ G.adj y z then symFormGamma G B x ⟨(y, z), h⟩ w
         else if h' : z < y ∧ G.adj z y then -(symFormGamma G B x ⟨(z, y), h'⟩ w) else 0) =
        B x y * kronecker w z - B x z * kronecker w y := by
      intro x y z
      by_cases hlt : y < z
      · have hadj : G.adj y z := hK y z (Fin.ne_of_lt hlt)
        split
        · rfl
        · rename_i hnot; exact absurd ⟨hlt, hadj⟩ hnot
      · by_cases hgt : z < y
        · have hadj : G.adj z y := hK z y (Fin.ne_of_lt hgt)
          have hnot1 : ¬ (y < z ∧ G.adj y z) := fun ⟨h, _⟩ => hlt h
          split
          · rename_i hc; exact absurd hc hnot1
          · split
            · unfold symFormGamma; exact CommField.neg_sub _ _
            · rename_i hnot; exact absurd ⟨hgt, hadj⟩ hnot
        · have heq : y = z := Fin.ext (Nat.le_antisymm (Nat.le_of_not_lt hgt) (Nat.le_of_not_lt hlt))
          subst heq
          have hnot1 : ¬ (y < y ∧ G.adj y y) := fun ⟨h, _⟩ => Nat.lt_irrefl _ h
          split
          · rename_i hc; exact absurd hc hnot1
          · exact (CommField.sub_self _).symm
    rw [hbr c a b, hbr b a c, hbr a b c, hB c a, hB c b, hB b a]
    -- `(B a c δ_b - B b c δ_a) - (B a b δ_c - B b c δ_a) + (B a b δ_c - B a c δ_b) = 0`!
    have hcancel : ∀ P Q R : K, (P - Q) - (R - Q) + (R - P) = 0 := by
      intro P Q R
      simp only [CommField.sub_eq_add_neg, CommField.neg_add, CommField.neg_neg]
      have h1 : (P + -Q) + (-R + Q) = P + -R := by
        calc (P + -Q) + (-R + Q)
            = (P + -R) + (-Q + Q) := CommField.add_add_add_comm P (-Q) (-R) Q
          _ = (P + -R) + 0 := by rw [CommField.neg_add_cancel]
          _ = P + -R := CommField.add_zero _
      rw [h1]
      calc (P + -R) + (R + -P)
          = (P + -P) + (-R + R) := by
              rw [CommField.add_comm R (-P)]; exact CommField.add_add_add_comm P (-R) (-P) R
        _ = 0 + 0 := by rw [CommField.add_neg_cancel, CommField.neg_add_cancel]
        _ = 0 := CommField.add_zero 0
    exact hcancel _ _ _
  · -- 4. Mixed equation on `(a, b, e, f)`
    intro a b e f
    by_cases hlt : a < b
    · have hadj : G.adj a b := hK a b (Fin.ne_of_lt hlt)
      split
      · rfl
      · rename_i hnot; exact absurd ⟨hlt, hadj⟩ hnot
    · by_cases hgt : b < a
      · have hadj : G.adj b a := hK b a (Fin.ne_of_lt hgt)
        have hnot1 : ¬ (a < b ∧ G.adj a b) := fun ⟨h, _⟩ => hlt h
        split
        · rename_i hc; exact absurd hc hnot1
        · split
          · unfold symFormDelta; exact (CommField.neg_sub _ _).symm
          · rename_i hnot; exact absurd ⟨hgt, hadj⟩ hnot
      · have heq : a = b := Fin.ext (Nat.le_antisymm (Nat.le_of_not_lt hgt) (Nat.le_of_not_lt hlt))
        subst heq
        have hnot1 : ¬ (a < a ∧ G.adj a a) := fun ⟨h, _⟩ => Nat.lt_irrefl _ h
        split
        · rename_i hc; exact absurd hc hnot1
        · exact CommField.sub_self _

/-! ### 4. Characteristic-3 Triangle 3-Form Anomaly (`[CharThree K]`) -/

/-- Alternating 3-form `ω_T(x, y, z)` supported on a strictly ordered triangle `a < b < c`. -/
def triangleForm (a b c x y z : Fin n) : K :=
  if (x = a ∧ y = b ∧ z = c) ∨ (x = b ∧ y = c ∧ z = a) ∨ (x = c ∧ y = a ∧ z = b) then 1
  else if (x = a ∧ y = c ∧ z = b) ∨ (x = b ∧ y = a ∧ z = c) ∨ (x = c ∧ y = b ∧ z = a) then -(1 : K)
  else 0

/-- Triangle 3-form weight-`-2` map `γ_{T, w₀}(u, e)_w = ω_T(u, e.1, e.2) δ_{w, w₀}`. -/
def triGamma (a b c w₀ : Fin n) (u : Fin n) (e : Edge G) (w : Fin n) : K :=
  triangleForm a b c u e.1.1 e.1.2 * kronecker w w₀

/-- Induced `δ_{T, w₀}(e₁, e₂)_f = [v_{e₁.1}, γ_{T, w₀}(e₁.2, e₂)]_f - [v_{e₁.2}, γ_{T, w₀}(e₁.1, e₂)]_f`. -/
def triDelta (a b c w₀ : Fin n) (e₁ e₂ f : Edge G) : K :=
  (kronecker e₁.1.1 f.1.1 * triGamma G a b c w₀ e₁.1.2 e₂ f.1.2 -
   kronecker e₁.1.1 f.1.2 * triGamma G a b c w₀ e₁.1.2 e₂ f.1.1) -
  (kronecker e₁.1.2 f.1.1 * triGamma G a b c w₀ e₁.1.1 e₂ f.1.2 -
   kronecker e₁.1.2 f.1.2 * triGamma G a b c w₀ e₁.1.1 e₂ f.1.1)

end WeightNegTwo

section CharThreeAnomaly

variable {n : Nat} (G : SimpleGraph n) {K : Type} [CharThree K]

/-- **Theorem (Characteristic-3 Triangle 3-Form Anomaly):**
Over every field `K` of characteristic `3` (`[CharThree K]`), for every graph `G`,
every ordered triangle `T = (a, b, c)` (`G.IsOrderedTriangle a b c`), and every vertex `w₀`
whose neighborhood is contained in `{a, b, c}` (`∀ x, G.adj w₀ x → x = a ∨ x = b ∨ x = c`),
`(triGamma G a b c w₀, triDelta G a b c w₀)` satisfies `WeightNegTwoCocycleEq G`! -/
theorem charThree_triangle_weightNegTwo_isCocycle
    {a b c w₀ : Fin n} (hT : G.IsOrderedTriangle a b c)
    (hNw : ∀ x : Fin n, G.adj w₀ x → x = a ∨ x = b ∨ x = c) :
    WeightNegTwoCocycleEq G (triGamma G (K := K) a b c w₀) (triDelta G (K := K) a b c w₀) := by
  rcases hT with ⟨hab_lt, hbc_lt, hab_adj, hbc_adj, hac_adj⟩
  have hac_lt : a < c := Nat.lt_trans hab_lt hbc_lt
  have hab : a ≠ b := Fin.ne_of_lt hab_lt
  have hbc : b ≠ c := Fin.ne_of_lt hbc_lt
  have hac : a ≠ c := Fin.ne_of_lt hac_lt
  -- Key helper: `triGamma G a b c w₀ u e w` vanishes unless `u ∈ {a, b, c}` and `e.1 ∈ {a, b, c} × {a, b, c}`!
  -- Moreover, for any `x, y` with `kronecker x f.1.1 * kronecker f.1.2 w₀ ≠ 0`, `G.adj w₀ x` holds so `x ∈ {a, b, c}`!
  have hbr_w₀ : ∀ x : Fin n, ∀ f : Edge G,
      (x ≠ a ∧ x ≠ b ∧ x ≠ c) →
      kronecker (K := K) x f.1.1 * kronecker (K := K) f.1.2 w₀ -
      kronecker (K := K) x f.1.2 * kronecker (K := K) f.1.1 w₀ = 0 := by
    intro x f ⟨hxa, hxb, hxc⟩
    have h1 : kronecker (K := K) x f.1.1 * kronecker (K := K) f.1.2 w₀ = 0 := by
      by_cases hxf : x = f.1.1
      · by_cases hfw : f.1.2 = w₀
        · exfalso
          have hadj : G.adj w₀ x := by rw [← hfw, hxf]; exact G.symm f.2.2
          rcases hNw x hadj with rfl | rfl | rfl
          · exact hxa rfl
          · exact hxb rfl
          · exact hxc rfl
        · simp only [kronecker, hfw, ↓reduceIte, CommField.mul_zero]
      · simp only [kronecker, hxf, ↓reduceIte, CommField.zero_mul]
    have h2 : kronecker (K := K) x f.1.2 * kronecker (K := K) f.1.1 w₀ = 0 := by
      by_cases hxf : x = f.1.2
      · by_cases hfw : f.1.1 = w₀
        · exfalso
          have hadj : G.adj w₀ x := by rw [← hfw, hxf]; exact f.2.2
          rcases hNw x hadj with rfl | rfl | rfl
          · exact hxa rfl
          · exact hxb rfl
          · exact hxc rfl
        · simp only [kronecker, hfw, ↓reduceIte, CommField.mul_zero]
      · simp only [kronecker, hxf, ↓reduceIte, CommField.zero_mul]
    rw [h1, h2, CommField.sub_zero]
  -- Simplify `triDelta` cleanly via factoring out `triangleForm`!
  have hδ_fac : ∀ (e₁ e₂ f : Edge G),
      triDelta G (K := K) a b c w₀ e₁ e₂ f =
      triangleForm a b c e₁.1.2 e₂.1.1 e₂.1.2 *
        (kronecker e₁.1.1 f.1.1 * kronecker f.1.2 w₀ - kronecker e₁.1.1 f.1.2 * kronecker f.1.1 w₀) -
      triangleForm a b c e₁.1.1 e₂.1.1 e₂.1.2 *
        (kronecker e₁.1.2 f.1.1 * kronecker f.1.2 w₀ - kronecker e₁.1.2 f.1.2 * kronecker f.1.1 w₀) := by
    intro e₁ e₂ f
    unfold triDelta triGamma
    have h1 : ∀ k1 k2 t d1 d2 : K, k1 * (t * d1) - k2 * (t * d2) = t * (k1 * d1 - k2 * d2) := by
      intro k1 k2 t d1 d2
      rw [← CommField.mul_assoc k1 t, CommField.mul_comm k1 t, CommField.mul_assoc t k1,
          ← CommField.mul_assoc k2 t, CommField.mul_comm k2 t, CommField.mul_assoc t k2,
          ← CommField.mul_sub]
    rw [h1, h1]
  -- Helper: `triangleForm a b c x y z` vanishes if any two of `(x, y, z)` coincide!
  have hω_diag1 : ∀ x y : Fin n, triangleForm (K := K) a b c x x y = 0 := by
    intro x y; unfold triangleForm
    by_cases hxa : x = a <;> by_cases hxb : x = b <;> by_cases hxc : x = c <;>
    simp [hxa, hxb, hxc, hab, hbc, hac, hab.symm, hbc.symm, hac.symm]
  have hω_diag2 : ∀ x y : Fin n, triangleForm (K := K) a b c x y x = 0 := by
    intro x y; unfold triangleForm
    by_cases hxa : x = a <;> by_cases hxb : x = b <;> by_cases hxc : x = c <;>
    simp [hxa, hxb, hxc, hab, hbc, hac, hab.symm, hbc.symm, hac.symm]
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- 1. `triDelta e e f = 0`
    intro e f
    rw [hδ_fac, hω_diag2, hω_diag1, CommField.zero_mul, CommField.zero_mul, CommField.sub_zero]
  · -- 2. `triDelta e₂ e₁ f = -triDelta e₁ e₂ f`
    intro e₁ e₂ f
    rw [hδ_fac e₂ e₁ f, hδ_fac e₁ e₂ f]
    -- Case-split on whether `e₁.1.1, e₁.1.2, e₂.1.1, e₂.1.2` equal `a, b, c`!
    -- Wait: define `B_x := kronecker x f.1.1 * kronecker f.1.2 w₀ - kronecker x f.1.2 * kronecker f.1.1 w₀`.
    -- Whenever `x ∉ {a, b, c}`, `B_x = 0` (by `hbr_w₀`) AND `triangleForm` vanishes if any arg `∉ {a, b, c}`!
    let B : Fin n → K := fun x =>
      kronecker x f.1.1 * kronecker f.1.2 w₀ - kronecker x f.1.2 * kronecker f.1.1 w₀
    change triangleForm a b c e₂.1.2 e₁.1.1 e₁.1.2 * B e₂.1.1 -
           triangleForm a b c e₂.1.1 e₁.1.1 e₁.1.2 * B e₂.1.2 =
         -(triangleForm a b c e₁.1.2 e₂.1.1 e₂.1.2 * B e₁.1.1 -
           triangleForm a b c e₁.1.1 e₂.1.1 e₂.1.2 * B e₁.1.2)
    -- Helper: `triangleForm` vanishes if any argument is outside `{a, b, c}`
    have hω_out : ∀ x y z : Fin n,
        ((x ≠ a ∧ x ≠ b ∧ x ≠ c) ∨ (y ≠ a ∧ y ≠ b ∧ y ≠ c) ∨ (z ≠ a ∧ z ≠ b ∧ z ≠ c)) →
        triangleForm (K := K) a b c x y z = 0 := by
      intro x y z hout; unfold triangleForm
      rcases hout with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> simp [h1, h2, h3]
    -- If ANY endpoint of `e₁` or `e₂` lies outside `{a, b, c}`, BOTH sides are 0!
    have hside0 : ∀ (p q r s : Fin n),
        ((p ≠ a ∧ p ≠ b ∧ p ≠ c) ∨ (q ≠ a ∧ q ≠ b ∧ q ≠ c) ∨
         (r ≠ a ∧ r ≠ b ∧ r ≠ c) ∨ (s ≠ a ∧ s ≠ b ∧ s ≠ c)) →
        triangleForm (K := K) a b c q r s * B p - triangleForm (K := K) a b c p r s * B q = 0 := by
      intro p q r s hout
      rcases hout with hp | hq | hr | hs
      · have hBp : B p = 0 := hbr_w₀ p f hp
        rw [hBp, hω_out p r s (Or.inl hp), CommField.mul_zero, CommField.zero_mul, CommField.sub_zero]
      · have hBq : B q = 0 := hbr_w₀ q f hq
        rw [hω_out q r s (Or.inl hq), hBq, CommField.zero_mul, CommField.mul_zero, CommField.sub_zero]
      · rw [hω_out q r s (Or.inr (Or.inl hr)), hω_out p r s (Or.inr (Or.inl hr)),
            CommField.zero_mul, CommField.zero_mul, CommField.sub_zero]
      · rw [hω_out q r s (Or.inr (Or.inr hs)), hω_out p r s (Or.inr (Or.inr hs)),
            CommField.zero_mul, CommField.zero_mul, CommField.sub_zero]
    by_cases hout :
        (e₁.1.1 ≠ a ∧ e₁.1.1 ≠ b ∧ e₁.1.1 ≠ c) ∨ (e₁.1.2 ≠ a ∧ e₁.1.2 ≠ b ∧ e₁.1.2 ≠ c) ∨
        (e₂.1.1 ≠ a ∧ e₂.1.1 ≠ b ∧ e₂.1.1 ≠ c) ∨ (e₂.1.2 ≠ a ∧ e₂.1.2 ≠ b ∧ e₂.1.2 ≠ c)
    · have hout_swap :
          (e₂.1.1 ≠ a ∧ e₂.1.1 ≠ b ∧ e₂.1.1 ≠ c) ∨ (e₂.1.2 ≠ a ∧ e₂.1.2 ≠ b ∧ e₂.1.2 ≠ c) ∨
          (e₁.1.1 ≠ a ∧ e₁.1.1 ≠ b ∧ e₁.1.1 ≠ c) ∨ (e₁.1.2 ≠ a ∧ e₁.1.2 ≠ b ∧ e₁.1.2 ≠ c) := by
        rcases hout with h | h | h | h
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h))
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      rw [hside0 e₂.1.1 e₂.1.2 e₁.1.1 e₁.1.2 hout_swap, hside0 e₁.1.1 e₁.1.2 e₂.1.1 e₂.1.2 hout,
          CommField.neg_zero]
    · -- All 4 endpoints lie inside `{a, b, c}`!
      have hin : ∀ u : Fin n, ¬ (u ≠ a ∧ u ≠ b ∧ u ≠ c) → u = a ∨ u = b ∨ u = c := by
        intro u hu
        by_cases ha : u = a; · exact Or.inl ha
        by_cases hb : u = b; · exact Or.inr (Or.inl hb)
        by_cases hc : u = c; · exact Or.inr (Or.inr hc)
        exact False.elim (hu ⟨ha, hb, hc⟩)
      have h11 : e₁.1.1 = a ∨ e₁.1.1 = b ∨ e₁.1.1 = c := hin _ (fun h => hout (Or.inl h))
      have h12 : e₁.1.2 = a ∨ e₁.1.2 = b ∨ e₁.1.2 = c := hin _ (fun h => hout (Or.inr (Or.inl h)))
      have h21 : e₂.1.1 = a ∨ e₂.1.1 = b ∨ e₂.1.1 = c := hin _ (fun h => hout (Or.inr (Or.inr (Or.inl h))))
      have h22 : e₂.1.2 = a ∨ e₂.1.2 = b ∨ e₂.1.2 = c := hin _ (fun h => hout (Or.inr (Or.inr (Or.inr h))))
      rcases h11 with h11 | h11 | h11 <;> rcases h12 with h12 | h12 | h12 <;>
      rcases h21 with h21 | h21 | h21 <;> rcases h22 with h22 | h22 | h22 <;>
      (rw [h11, h12, h21, h22]; unfold triangleForm;
       simp [hab, hbc, hac, hab.symm, hbc.symm, hac.symm,
         CommField.one_mul, CommField.neg_one_mul, CommField.zero_mul,
         CommField.sub_self, CommField.sub_zero, CommField.zero_sub, CommField.neg_neg, CommField.neg_zero])
  · -- 3. `InZ2Triv G (fun u e => triGamma G a b c w₀ u e w)` using `[CharThree K]`!
    intro w x y z
    unfold triGamma
    -- Factor out `kronecker w w₀` and use `triangleForm`!
    -- For ANY `(u, v, t)`, the bracketed `triangleForm` equals `triangleForm a b c t u v`
    -- (because `{a, b, c}` is a triangle, so whenever `(u, v) ⊂ {a, b, c}` with `u ≠ v`, `{u, v} ∈ E`!)
    have hbr_ω : ∀ t u v : Fin n,
        (if h : u < v ∧ G.adj u v then triangleForm (K := K) a b c t u v * kronecker w w₀
         else if h' : v < u ∧ G.adj v u then -(triangleForm (K := K) a b c t v u * kronecker w w₀) else 0) =
        triangleForm (K := K) a b c t u v * kronecker w w₀ := by
      intro t u v
      by_cases h1 : u < v ∧ G.adj u v
      · split
        · rfl
        · rename_i hnot; exact absurd h1 hnot
      · by_cases h2 : v < u ∧ G.adj v u
        · split
          · rename_i hc; exact absurd hc h1
          · have hswap : triangleForm (K := K) a b c t v u = -(triangleForm (K := K) a b c t u v) := by
              unfold triangleForm
              have hsplit : ∀ w : Fin n, w = a ∨ w = b ∨ w = c ∨ (w ≠ a ∧ w ≠ b ∧ w ≠ c) := by
                intro w
                by_cases h1 : w = a; · exact Or.inl h1
                by_cases h2 : w = b; · exact Or.inr (Or.inl h2)
                by_cases h3 : w = c; · exact Or.inr (Or.inr (Or.inl h3))
                exact Or.inr (Or.inr (Or.inr ⟨h1, h2, h3⟩))
              rcases hsplit t with rfl | rfl | rfl | ⟨h1, h2, h3⟩
              · rcases hsplit u with rfl | rfl | rfl | ⟨_, _, _⟩ <;>
                rcases hsplit v with rfl | rfl | rfl | ⟨_, _, _⟩ <;>
                simp [*, hab.symm, hbc.symm, hac.symm, CommField.neg_neg, CommField.neg_zero]
              · rcases hsplit u with rfl | rfl | rfl | ⟨_, _, _⟩ <;>
                rcases hsplit v with rfl | rfl | rfl | ⟨_, _, _⟩ <;>
                simp [*, hab.symm, hbc.symm, hac.symm, CommField.neg_neg, CommField.neg_zero]
              · rcases hsplit u with rfl | rfl | rfl | ⟨_, _, _⟩ <;>
                rcases hsplit v with rfl | rfl | rfl | ⟨_, _, _⟩ <;>
                simp [*, hab.symm, hbc.symm, hac.symm, CommField.neg_neg, CommField.neg_zero]
              · simp [h1, h2, h3, CommField.neg_zero]
            rw [hswap, CommField.neg_mul, CommField.neg_neg]
        · have hω0 : triangleForm (K := K) a b c t u v = 0 := by
            have hnot_adj : ¬ G.adj u v := by
              intro hadj
              have hne := G.ne_of_adj hadj
              by_cases hlt : u < v
              · exact h1 ⟨hlt, hadj⟩
              · exact h2 ⟨Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Fin.val_ne_of_ne hne).symm, G.symm hadj⟩
            unfold triangleForm
            have hcases : ¬ ((t = a ∧ u = b ∧ v = c) ∨ (t = b ∧ u = c ∧ v = a) ∨ (t = c ∧ u = a ∧ v = b)) ∧
                          ¬ ((t = a ∧ u = c ∧ v = b) ∨ (t = b ∧ u = a ∧ v = c) ∨ (t = c ∧ u = b ∧ v = a)) := by
              constructor <;> intro h <;> rcases h with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
              · exact hnot_adj hbc_adj
              · exact hnot_adj (G.symm hac_adj)
              · exact hnot_adj hab_adj
              · exact hnot_adj (G.symm hbc_adj)
              · exact hnot_adj hac_adj
              · exact hnot_adj (G.symm hab_adj)
            simp [hcases.1, hcases.2]
          split
          · rename_i hc; exact absurd hc h1
          · rw [hω0, CommField.zero_mul]
    rw [hbr_ω z x y, hbr_ω y x z, hbr_ω x y z, ← CommField.sub_mul, ← CommField.right_distrib]
    -- Now show `ω(z, x, y) - ω(y, x, z) + ω(x, y, z) = 0` using `CharThree.three_eq_zero`!
    have h3zero : triangleForm (K := K) a b c z x y -
        triangleForm (K := K) a b c y x z + triangleForm (K := K) a b c x y z = 0 := by
      have h3 : (1 : K) + 1 + 1 = 0 := CharThree.three_eq_zero
      have h3neg : -(1 : K) + -(1 : K) + -(1 : K) = 0 := by
        rw [← CommField.neg_add, ← CommField.neg_add, h3, CommField.neg_zero]
      have hsplit : ∀ p : Fin n, p = a ∨ p = b ∨ p = c ∨ (p ≠ a ∧ p ≠ b ∧ p ≠ c) := by
        intro p
        by_cases h1 : p = a; · exact Or.inl h1
        by_cases h2 : p = b; · exact Or.inr (Or.inl h2)
        by_cases h3' : p = c; · exact Or.inr (Or.inr (Or.inl h3'))
        exact Or.inr (Or.inr (Or.inr ⟨h1, h2, h3'⟩))
      unfold triangleForm
      rcases hsplit x with rfl | rfl | rfl | ⟨x1, x2, x3⟩
      · rcases hsplit y with rfl | rfl | rfl | ⟨_, _, _⟩ <;>
        rcases hsplit z with rfl | rfl | rfl | ⟨_, _, _⟩ <;>
        simp [*, hab.symm, hbc.symm, hac.symm,
          CommField.sub_eq_add_neg, CommField.neg_neg, CommField.neg_zero,
          CommField.add_zero]
      · rcases hsplit y with rfl | rfl | rfl | ⟨_, _, _⟩ <;>
        rcases hsplit z with rfl | rfl | rfl | ⟨_, _, _⟩ <;>
        simp [*, hab.symm, hbc.symm, hac.symm,
          CommField.sub_eq_add_neg, CommField.neg_neg, CommField.neg_zero,
          CommField.add_zero]
      · rcases hsplit y with rfl | rfl | rfl | ⟨_, _, _⟩ <;>
        rcases hsplit z with rfl | rfl | rfl | ⟨_, _, _⟩ <;>
        simp [*, hab.symm, hbc.symm, hac.symm,
          CommField.sub_eq_add_neg, CommField.neg_neg, CommField.neg_zero,
          CommField.add_zero]
      · simp [x1, x2, x3, CommField.sub_zero, CommField.add_zero]
    rw [h3zero, CommField.zero_mul]
  · -- 4. Mixed equation on `(x, y, e, f)`
    intro x y e f
    by_cases h1 : x < y ∧ G.adj x y
    · split
      · rfl
      · rename_i hnot; exact absurd h1 hnot
    · by_cases h2 : y < x ∧ G.adj y x
      · split
        · rename_i hc; exact absurd hc h1
        · unfold triDelta; exact (CommField.neg_sub _ _).symm
      · split
        · rename_i hc; exact absurd hc h1
        · by_cases hxy : x = y
          · subst hxy; exact CommField.sub_self _
          · have hnot_adj : ¬ G.adj x y := by
              intro hadj
              by_cases hlt : x < y
              · exact h1 ⟨hlt, hadj⟩
              · exact h2 ⟨Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Fin.val_ne_of_ne hxy).symm, G.symm hadj⟩
            have hout : (x ≠ a ∧ x ≠ b ∧ x ≠ c) ∨ (y ≠ a ∧ y ≠ b ∧ y ≠ c) := by
              by_cases hx : x ≠ a ∧ x ≠ b ∧ x ≠ c
              · exact Or.inl hx
              · right
                have hx_in : x = a ∨ x = b ∨ x = c := by
                  by_cases ha : x = a; · exact Or.inl ha
                  by_cases hb : x = b; · exact Or.inr (Or.inl hb)
                  by_cases hc : x = c; · exact Or.inr (Or.inr hc)
                  exact False.elim (hx ⟨ha, hb, hc⟩)
                rcases hx_in with rfl | rfl | rfl
                · refine ⟨fun h => hxy h.symm, fun h => hnot_adj (h ▸ hab_adj), fun h => hnot_adj (h ▸ hac_adj)⟩
                · refine ⟨fun h => hnot_adj (h ▸ G.symm hab_adj), fun h => hxy h.symm, fun h => hnot_adj (h ▸ hbc_adj)⟩
                · refine ⟨fun h => hnot_adj (h ▸ G.symm hac_adj), fun h => hnot_adj (h ▸ G.symm hbc_adj), fun h => hxy h.symm⟩
            have hfac : ∀ u v : Fin n,
                kronecker u f.1.1 * triGamma G (K := K) a b c w₀ v e f.1.2 -
                kronecker u f.1.2 * triGamma G (K := K) a b c w₀ v e f.1.1 =
                triangleForm a b c v e.1.1 e.1.2 *
                  (kronecker u f.1.1 * kronecker f.1.2 w₀ - kronecker u f.1.2 * kronecker f.1.1 w₀) := by
              intro u v; unfold triGamma
              rw [← CommField.mul_assoc (kronecker u f.1.1), CommField.mul_comm (kronecker u f.1.1),
                  CommField.mul_assoc (triangleForm a b c v e.1.1 e.1.2),
                  ← CommField.mul_assoc (kronecker u f.1.2), CommField.mul_comm (kronecker u f.1.2),
                  CommField.mul_assoc (triangleForm a b c v e.1.1 e.1.2),
                  ← CommField.mul_sub]
            rw [hfac x y, hfac y x]
            rcases hout with hx_out | hy_out
            · have hωy : triangleForm (K := K) a b c x e.1.1 e.1.2 = 0 := by
                unfold triangleForm; simp [hx_out.1, hx_out.2.1, hx_out.2.2]
              rw [hbr_w₀ x f hx_out, hωy, CommField.mul_zero, CommField.zero_mul, CommField.sub_zero]
            · have hωx : triangleForm (K := K) a b c y e.1.1 e.1.2 = 0 := by
                unfold triangleForm; simp [hy_out.1, hy_out.2.1, hy_out.2.2]
              rw [hbr_w₀ y f hy_out, hωx, CommField.mul_zero, CommField.zero_mul, CommField.sub_zero]

end CharThreeAnomaly

/-! ### 5. Characteristic-2 Leaf-Cherry Anomaly (`[CharTwo K]`) -/

section CharTwoAnomaly

variable {n : Nat} (G : SimpleGraph n)

/-- Canonical oriented edge connecting two adjacent vertices `u` and `v`. -/
def mkEdge {u v : Fin n} (hadj : G.adj u v) : Edge G :=
  if h : u < v then ⟨(u, v), h, hadj⟩
  else ⟨(v, u), Nat.lt_of_le_of_ne (Nat.le_of_not_lt h) (Fin.val_ne_of_ne (G.ne_of_adj hadj)).symm,
        G.symm hadj⟩

/-- Characteristic-2 leaf-cherry `γ`-component:
for a leaf `u` with unique neighbor `v` and second neighbor `z ≠ u` of `v`,
`γ(u, e_{vz}) = v_u` and `γ(z, e_{uv}) = v_u` (all other entries `0`). -/
def leafCherryGamma {K : Type} [CommField K] {u v z : Fin n} (huv : G.adj u v) (hvz : G.adj v z)
    (x : Fin n) (e : Edge G) (w : Fin n) : K :=
  if (x = u ∧ e = mkEdge G hvz) ∨ (x = z ∧ e = mkEdge G huv) then kronecker w u else 0

/-- Characteristic-2 leaf-cherry `δ`-component:
`δ(e_{uv}, e_{vz}) = δ(e_{vz}, e_{uv}) = e_{uv}` (skew-symmetric in `CharTwo` since `-1 = 1`!). -/
def leafCherryDelta {K : Type} [CommField K] {u v z : Fin n} (huv : G.adj u v) (hvz : G.adj v z)
    (e₁ e₂ f : Edge G) : K :=
  if ((e₁ = mkEdge G huv ∧ e₂ = mkEdge G hvz) ∨ (e₁ = mkEdge G hvz ∧ e₂ = mkEdge G huv)) ∧
      f = mkEdge G huv then 1 else 0

/-- **Theorem (Characteristic-2 Leaf-Cherry Anomaly):**
Over every field `K` of characteristic `2` (`[CharTwo K]`), for every graph `G`,
every leaf `u` with unique neighbor `v` (`G.adj u v` and `∀ x, G.adj u x → x = v`), and
every second neighbor `z ≠ u` of `v` (`G.adj v z`),
`(leafCherryGamma G huv hvz, leafCherryDelta G huv hvz)` satisfies `WeightNegTwoCocycleEq G`! -/
theorem charTwo_leaf_weightNegTwo_isCocycle {K : Type} [CharTwo K]
    {u v z : Fin n} (huv : G.adj u v) (hleaf : ∀ x : Fin n, G.adj u x → x = v)
    (hvz : G.adj v z) (hzu : z ≠ u) :
    WeightNegTwoCocycleEq G (leafCherryGamma G (K := K) huv hvz) (leafCherryDelta G (K := K) huv hvz) := by
  have huv_ne : u ≠ v := G.ne_of_adj huv
  have hvz_ne : v ≠ z := G.ne_of_adj hvz
  have hneg_eq : ∀ x : K, -x = x := fun x => CommField.neg_eq_of_add_eq_zero (CharTwo.add_self x)
  have hsub_eq : ∀ x y : K, x - y = x + y := fun x y => by rw [CommField.sub_eq_add_neg, hneg_eq]
  have hadd_self : ∀ x : K, x + x = 0 := CharTwo.add_self
  let e_uv : Edge G := mkEdge G huv
  let e_vz : Edge G := mkEdge G hvz
  have he_ne : e_uv ≠ e_vz := by
    intro heq
    -- `u` is an endpoint of `e_uv`, so if `e_uv = e_vz`, then `u ∈ {v, z}`, impossible!
    have hu_in : e_uv.1.1 = u ∨ e_uv.1.2 = u := by
      simp only [e_uv, mkEdge]; split
      · exact Or.inl rfl
      · exact Or.inr rfl
    have he2 : e_vz.1.1 = v ∧ e_vz.1.2 = z ∨ e_vz.1.1 = z ∧ e_vz.1.2 = v := by
      simp only [e_vz, mkEdge]; split
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
    rw [heq] at hu_in
    rcases he2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hu_in with h | h
    · exact huv_ne (h1 ▸ h.symm)
    · exact hzu (h2 ▸ h)
    · exact hzu (h1 ▸ h)
    · exact huv_ne (h2 ▸ h.symm)
  -- Helper: testing equality of an arbitrary edge `⟨(x, y), h⟩` with `e_uv` or `e_vz`!
  have hmk_eq : ∀ (p q : Fin n) (hpq : G.adj p q) (e : Edge G),
      e = mkEdge G hpq ↔ (e.1.1 = p ∧ e.1.2 = q) ∨ (e.1.1 = q ∧ e.1.2 = p) := by
    intro p q hpq e
    constructor
    · intro rfl
      simp only [mkEdge]; split
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
    · intro h
      apply Subtype.ext
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hlt : p < q := h1 ▸ h2 ▸ e.2.1
        simp only [mkEdge, hlt, ↓reduceDIte]
        exact Prod.ext h1 h2
      · have hgt : q < p := h1 ▸ h2 ▸ e.2.1
        have hnot : ¬ (p < q) := Nat.not_lt.mpr (Nat.le_of_lt hgt)
        simp only [mkEdge, hnot, ↓reduceDIte]
        exact Prod.ext h1 h2
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- 1. `δ e e f = 0`
    intro e f
    unfold leafCherryDelta
    change (if ((e = e_uv ∧ e = e_vz) ∨ (e = e_vz ∧ e = e_uv)) ∧ f = e_uv then (1 : K) else 0) = 0
    have hnot : ¬ (((e = e_uv ∧ e = e_vz) ∨ (e = e_vz ∧ e = e_uv)) ∧ f = e_uv) := by
      rintro ⟨⟨rfl, h2⟩ | ⟨rfl, h2⟩, _⟩
      · exact he_ne h2
      · exact he_ne h2.symm
    simp only [hnot, ↓reduceIte]
  · -- 2. `δ e₂ e₁ f = -δ e₁ e₂ f` (in `CharTwo`, `-x = x` and `leafCherryDelta` is symmetric!)
    intro e₁ e₂ f
    rw [hneg_eq]
    unfold leafCherryDelta
    change (if ((e₂ = e_uv ∧ e₁ = e_vz) ∨ (e₂ = e_vz ∧ e₁ = e_uv)) ∧ f = e_uv then (1 : K) else 0) =
           if ((e₁ = e_uv ∧ e₂ = e_vz) ∨ (e₁ = e_vz ∧ e₂ = e_uv)) ∧ f = e_uv then 1 else 0
    by_cases h : ((e₁ = e_uv ∧ e₂ = e_vz) ∨ (e₁ = e_vz ∧ e₂ = e_uv)) ∧ f = e_uv
    · have h' : ((e₂ = e_uv ∧ e₁ = e_vz) ∨ (e₂ = e_vz ∧ e₁ = e_uv)) ∧ f = e_uv := by
        rcases h with ⟨⟨h1, h2⟩ | ⟨h1, h2⟩, hf⟩
        · exact ⟨Or.inr ⟨h2, h1⟩, hf⟩
        · exact ⟨Or.inl ⟨h2, h1⟩, hf⟩
      simp only [h, h']
    · have h' : ¬ (((e₂ = e_uv ∧ e₁ = e_vz) ∨ (e₂ = e_vz ∧ e₁ = e_uv)) ∧ f = e_uv) := by
        intro hc; apply h
        rcases hc with ⟨⟨h1, h2⟩ | ⟨h1, h2⟩, hf⟩
        · exact ⟨Or.inr ⟨h2, h1⟩, hf⟩
        · exact ⟨Or.inl ⟨h2, h1⟩, hf⟩
      simp only [h, h']
  · -- 3. `InZ2Triv G (fun x e => leafCherryGamma G huv hvz x e w)`
    intro w a b c
    -- Helper: simplify the bracketed `leafCherryGamma` term for ANY `(x, y, t)` in `CharTwo`!
    have hbr_lc : ∀ x y t : Fin n,
        (if h : y < t ∧ G.adj y t then leafCherryGamma G (K := K) huv hvz x ⟨(y, t), h⟩ w
         else if h' : t < y ∧ G.adj t y then -(leafCherryGamma G (K := K) huv hvz x ⟨(t, y), h'⟩ w) else 0) =
        if (x = u ∧ ((y = v ∧ t = z) ∨ (y = z ∧ t = v))) ∨
           (x = z ∧ ((y = u ∧ t = v) ∨ (y = v ∧ t = u)))
        then kronecker w u else 0 := by
      intro x y t
      by_cases h1 : y < t ∧ G.adj y t
      · split
        · rename_i hc
          unfold leafCherryGamma
          have he1 := hmk_eq v z hvz ⟨(y, t), hc⟩
          have he2 := hmk_eq u v huv ⟨(y, t), hc⟩
          simp only [he1, he2]
        · rename_i hnot; exact absurd h1 hnot
      · by_cases h2 : t < y ∧ G.adj t y
        · split
          · rename_i hc; exact absurd hc h1
          · rw [hneg_eq]
            unfold leafCherryGamma
            have he1 := hmk_eq v z hvz ⟨(t, y), h2⟩
            have he2 := hmk_eq u v huv ⟨(t, y), h2⟩
            simp only [he1, he2]
            have hiff : ((x = u ∧ ((t = v ∧ y = z) ∨ (t = z ∧ y = v))) ∨
                         (x = z ∧ ((t = u ∧ y = v) ∨ (t = v ∧ y = u)))) ↔
                        ((x = u ∧ ((y = v ∧ t = z) ∨ (y = z ∧ t = v))) ∨
                         (x = z ∧ ((y = u ∧ t = v) ∨ (y = v ∧ t = u)))) := by
              constructor <;> intro h <;> rcases h with ⟨hx, ⟨h1', h2'⟩ | ⟨h1', h2'⟩⟩ | ⟨hx, ⟨h1', h2'⟩ | ⟨h1', h2'⟩⟩
              · exact Or.inl ⟨hx, Or.inr ⟨h2', h1'⟩⟩
              · exact Or.inl ⟨hx, Or.inl ⟨h2', h1'⟩⟩
              · exact Or.inr ⟨hx, Or.inr ⟨h2', h1'⟩⟩
              · exact Or.inr ⟨hx, Or.inl ⟨h2', h1'⟩⟩
              · exact Or.inl ⟨hx, Or.inr ⟨h2', h1'⟩⟩
              · exact Or.inl ⟨hx, Or.inl ⟨h2', h1'⟩⟩
              · exact Or.inr ⟨hx, Or.inr ⟨h2', h1'⟩⟩
              · exact Or.inr ⟨hx, Or.inl ⟨h2', h1'⟩⟩
            by_cases hc' : (x = u ∧ ((y = v ∧ t = z) ∨ (y = z ∧ t = v))) ∨
                           (x = z ∧ ((y = u ∧ t = v) ∨ (y = v ∧ t = u)))
            · simp only [hc', hiff.mpr hc', ↓reduceIte]
            · have hc'' : ¬ ((x = u ∧ ((t = v ∧ y = z) ∨ (t = z ∧ y = v))) ∨
                             (x = z ∧ ((t = u ∧ y = v) ∨ (t = v ∧ y = u)))) := fun hm => hc' (hiff.mp hm)
              simp only [hc', hc'', ↓reduceIte]
        · have hnot_adj : ¬ G.adj y t := by
            intro hadj; have hne := G.ne_of_adj hadj
            by_cases hlt : y < t
            · exact h1 ⟨hlt, hadj⟩
            · exact h2 ⟨Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Fin.val_ne_of_ne hne).symm, G.symm hadj⟩
          have hnot_cond : ¬ ((x = u ∧ ((y = v ∧ t = z) ∨ (y = z ∧ t = v))) ∨
                              (x = z ∧ ((y = u ∧ t = v) ∨ (y = v ∧ t = u)))) := by
            intro h; rcases h with ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
            · exact hnot_adj hvz
            · exact hnot_adj (G.symm hvz)
            · exact hnot_adj huv
            · exact hnot_adj (G.symm huv)
          have hrhs0 : (if (x = u ∧ ((y = v ∧ t = z) ∨ (y = z ∧ t = v))) ∨
                           (x = z ∧ ((y = u ∧ t = v) ∨ (y = v ∧ t = u)))
                        then kronecker (K := K) w u else 0) = 0 := by
            simp only [hnot_cond, ↓reduceIte]
          rw [hrhs0]
          split
          · rename_i hc; exact absurd hc h1
          · rfl
    rw [hbr_lc c a b, hbr_lc b a c, hbr_lc a b c, hsub_eq]
    have hsplit : ∀ p : Fin n, p = u ∨ p = v ∨ p = z ∨ (p ≠ u ∧ p ≠ v ∧ p ≠ z) := by
      intro p
      by_cases h1 : p = u; · exact Or.inl h1
      by_cases h2 : p = v; · exact Or.inr (Or.inl h2)
      by_cases h3 : p = z; · exact Or.inr (Or.inr (Or.inl h3))
      exact Or.inr (Or.inr (Or.inr ⟨h1, h2, h3⟩))
    rcases hsplit a with rfl | rfl | rfl | ⟨a1, a2, a3⟩
    · rcases hsplit b with rfl | rfl | rfl | ⟨_, _, _⟩ <;>
      rcases hsplit c with rfl | rfl | rfl | ⟨_, _, _⟩ <;>
      simp [*, huv_ne.symm, hvz_ne.symm, hzu.symm, CommField.add_zero, CommField.zero_add]
    · rcases hsplit b with rfl | rfl | rfl | ⟨_, _, _⟩ <;>
      rcases hsplit c with rfl | rfl | rfl | ⟨_, _, _⟩ <;>
      simp [*, huv_ne.symm, hvz_ne.symm, hzu.symm]
    · rcases hsplit b with rfl | rfl | rfl | ⟨_, _, _⟩ <;>
      rcases hsplit c with rfl | rfl | rfl | ⟨_, _, _⟩ <;>
      simp [*, huv_ne.symm, hvz_ne.symm, hzu.symm, CommField.add_zero, CommField.zero_add]
    · simp [a1, a2, a3, CommField.add_zero]
  · -- 4. Mixed equation on `(a, b, e, f)` in `CharTwo`!
    intro a b e f
    -- Key leaf identity: for ANY `x ∈ Fin n`,
    -- `kronecker x f.1.1 * kronecker f.1.2 u + kronecker x f.1.2 * kronecker f.1.1 u`
    -- equals `if x = v ∧ f = e_uv then 1 else 0`!!
    have hleaf_br : ∀ x : Fin n,
        kronecker (K := K) x f.1.1 * kronecker (K := K) f.1.2 u -
        kronecker (K := K) x f.1.2 * kronecker (K := K) f.1.1 u =
        if x = v ∧ f = e_uv then 1 else 0 := by
      intro x
      rw [hsub_eq]
      by_cases hcond : x = v ∧ f = e_uv
      · rcases hcond with ⟨hx, hfe⟩
        have hf_ends := (hmk_eq u v huv f).mp hfe
        have hrhs_1 : (if x = v ∧ f = e_uv then (1 : K) else 0) = 1 := by simp [hx, hfe]
        rw [hrhs_1, hx]
        rcases hf_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · simp only [h1, h2, kronecker, huv_ne.symm, ↓reduceIte,
            CommField.zero_mul, CommField.one_mul, CommField.zero_add]
        · simp only [h1, h2, kronecker, huv_ne.symm, ↓reduceIte,
            CommField.zero_mul, CommField.one_mul, CommField.add_zero]
      · simp only [hcond, ↓reduceIte]
        have ht1 : kronecker (K := K) x f.1.1 * kronecker (K := K) f.1.2 u = 0 := by
          by_cases h1 : x = f.1.1
          · by_cases h2 : f.1.2 = u
            · exfalso
              have hxv : x = v := hleaf x (by rw [h1, ← h2]; exact G.symm f.2.2)
              have hfe : f = e_uv := (hmk_eq u v huv f).mpr (Or.inr ⟨h1.symm.trans hxv, h2⟩)
              exact hcond ⟨hxv, hfe⟩
            · simp only [kronecker, h2, ↓reduceIte, CommField.mul_zero]
          · simp only [kronecker, h1, ↓reduceIte, CommField.zero_mul]
        have ht2 : kronecker (K := K) x f.1.2 * kronecker (K := K) f.1.1 u = 0 := by
          by_cases h1 : x = f.1.2
          · by_cases h2 : f.1.1 = u
            · exfalso
              have hxv : x = v := hleaf x (by rw [h1, ← h2]; exact f.2.2)
              have hfe : f = e_uv := (hmk_eq u v huv f).mpr (Or.inl ⟨h2, h1.symm.trans hxv⟩)
              exact hcond ⟨hxv, hfe⟩
            · simp only [kronecker, h2, ↓reduceIte, CommField.mul_zero]
          · simp only [kronecker, h1, ↓reduceIte, CommField.zero_mul]
        rw [ht1, ht2, CommField.add_zero]
    have hterm : ∀ x y : Fin n,
        kronecker (K := K) x f.1.1 * leafCherryGamma G (K := K) huv hvz y e f.1.2 -
        kronecker (K := K) x f.1.2 * leafCherryGamma G (K := K) huv hvz y e f.1.1 =
        if ((y = u ∧ e = e_vz) ∨ (y = z ∧ e = e_uv)) ∧ (x = v ∧ f = e_uv) then 1 else 0 := by
      intro x y; unfold leafCherryGamma
      change kronecker x f.1.1 * (if (y = u ∧ e = e_vz) ∨ (y = z ∧ e = e_uv) then kronecker f.1.2 u else 0) -
             kronecker x f.1.2 * (if (y = u ∧ e = e_vz) ∨ (y = z ∧ e = e_uv) then kronecker f.1.1 u else 0) = _
      by_cases hy : (y = u ∧ e = e_vz) ∨ (y = z ∧ e = e_uv)
      · simp only [hy, true_and, ↓reduceIte]
        exact hleaf_br x
      · simp only [hy, false_and, ↓reduceIte, CommField.mul_zero, CommField.sub_zero]
    rw [hterm a b, hterm b a, hsub_eq]
    have hrhs :
        (if h : a < b ∧ G.adj a b then leafCherryDelta G (K := K) huv hvz ⟨(a, b), h⟩ e f
         else if h' : b < a ∧ G.adj b a then -(leafCherryDelta G (K := K) huv hvz ⟨(b, a), h'⟩ e f) else 0) =
        if ((((a = u ∧ b = v) ∨ (a = v ∧ b = u)) ∧ e = e_vz) ∨
            (((a = v ∧ b = z) ∨ (a = z ∧ b = v)) ∧ e = e_uv)) ∧ f = e_uv then 1 else 0 := by
      by_cases h1 : a < b ∧ G.adj a b
      · split
        · rename_i hc; unfold leafCherryDelta
          change (if ((⟨(a, b), hc⟩ = e_uv ∧ e = e_vz) ∨ (⟨(a, b), hc⟩ = e_vz ∧ e = e_uv)) ∧ f = e_uv then (1 : K) else 0) = _
          have he1 := hmk_eq u v huv ⟨(a, b), hc⟩
          have he2 := hmk_eq v z hvz ⟨(a, b), hc⟩
          simp only [e_uv, e_vz] at *
          simp only [he1, he2]
        · rename_i hnot; exact absurd h1 hnot
      · by_cases h2 : b < a ∧ G.adj b a
        · split
          · rename_i hc; exact absurd hc h1
          · rw [hneg_eq]
            unfold leafCherryDelta
            have he1 := hmk_eq u v huv ⟨(b, a), h2⟩
            have he2 := hmk_eq v z hvz ⟨(b, a), h2⟩
            change (if ((⟨(b, a), h2⟩ = e_uv ∧ e = e_vz) ∨ (⟨(b, a), h2⟩ = e_vz ∧ e = e_uv)) ∧ f = e_uv then (1 : K) else 0) = _
            simp only [e_uv, e_vz] at *
            simp only [he1, he2]
            by_cases hc' : ((((a = u ∧ b = v) ∨ (a = v ∧ b = u)) ∧ e = mkEdge G hvz) ∨
                            (((a = v ∧ b = z) ∨ (a = z ∧ b = v)) ∧ e = mkEdge G huv)) ∧ f = mkEdge G huv
            · have hc'' : ((((b = u ∧ a = v) ∨ (b = v ∧ a = u)) ∧ e = mkEdge G hvz) ∨
                           (((b = v ∧ a = z) ∨ (b = z ∧ a = v)) ∧ e = mkEdge G huv)) ∧ f = mkEdge G huv := by
                rcases hc' with ⟨⟨⟨h1', h2'⟩ | ⟨h1', h2'⟩, he⟩ | ⟨⟨h1', h2'⟩ | ⟨h1', h2'⟩, he⟩, hf⟩
                · exact ⟨Or.inl ⟨Or.inr ⟨h2', h1'⟩, he⟩, hf⟩
                · exact ⟨Or.inl ⟨Or.inl ⟨h2', h1'⟩, he⟩, hf⟩
                · exact ⟨Or.inr ⟨Or.inr ⟨h2', h1'⟩, he⟩, hf⟩
                · exact ⟨Or.inr ⟨Or.inl ⟨h2', h1'⟩, he⟩, hf⟩
              simp [hc', hc'']
            · have hc'' : ¬ (((((b = u ∧ a = v) ∨ (b = v ∧ a = u)) ∧ e = mkEdge G hvz) ∨
                              (((b = v ∧ a = z) ∨ (b = z ∧ a = v)) ∧ e = mkEdge G huv)) ∧ f = mkEdge G huv) := by
                intro hm; apply hc'
                rcases hm with ⟨⟨⟨h1', h2'⟩ | ⟨h1', h2'⟩, he⟩ | ⟨⟨h1', h2'⟩ | ⟨h1', h2'⟩, he⟩, hf⟩
                · exact ⟨Or.inl ⟨Or.inr ⟨h2', h1'⟩, he⟩, hf⟩
                · exact ⟨Or.inl ⟨Or.inl ⟨h2', h1'⟩, he⟩, hf⟩
                · exact ⟨Or.inr ⟨Or.inr ⟨h2', h1'⟩, he⟩, hf⟩
                · exact ⟨Or.inr ⟨Or.inl ⟨h2', h1'⟩, he⟩, hf⟩
              simp [hc', hc'']
        · have hnot_adj : ¬ G.adj a b := by
            intro hadj; have hne := G.ne_of_adj hadj
            by_cases hlt : a < b
            · exact h1 ⟨hlt, hadj⟩
            · exact h2 ⟨Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Fin.val_ne_of_ne hne).symm, G.symm hadj⟩
          have hnot_cond : ¬ (((((a = u ∧ b = v) ∨ (a = v ∧ b = u)) ∧ e = e_vz) ∨
                               (((a = v ∧ b = z) ∨ (a = z ∧ b = v)) ∧ e = e_uv)) ∧ f = e_uv) := by
            intro h; rcases h with ⟨⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩ | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩, _⟩
            · exact hnot_adj huv
            · exact hnot_adj (G.symm huv)
            · exact hnot_adj hvz
            · exact hnot_adj (G.symm hvz)
          have hrhs0 : (if ((((a = u ∧ b = v) ∨ (a = v ∧ b = u)) ∧ e = e_vz) ∨
                            (((a = v ∧ b = z) ∨ (a = z ∧ b = v)) ∧ e = e_uv)) ∧ f = e_uv
                        then (1 : K) else 0) = 0 := by
            simp only [hnot_cond, ↓reduceIte]
          rw [hrhs0]
          split
          · rename_i hc; exact absurd hc h1
          · rfl
    rw [hrhs]
    have hsplit : ∀ p : Fin n, p = u ∨ p = v ∨ p = z ∨ (p ≠ u ∧ p ≠ v ∧ p ≠ z) := by
      intro p
      by_cases h1 : p = u; · exact Or.inl h1
      by_cases h2 : p = v; · exact Or.inr (Or.inl h2)
      by_cases h3 : p = z; · exact Or.inr (Or.inr (Or.inl h3))
      exact Or.inr (Or.inr (Or.inr ⟨h1, h2, h3⟩))
    by_cases hf : f = e_uv
    · by_cases he1 : e = e_uv
      · rcases hsplit a with rfl | rfl | rfl | ⟨_, _, _⟩ <;>
        rcases hsplit b with rfl | rfl | rfl | ⟨_, _, _⟩ <;>
        simp [*, huv_ne.symm, hvz_ne.symm, hzu.symm, CommField.add_zero, CommField.zero_add]
      · by_cases he2 : e = e_vz
        · rcases hsplit a with rfl | rfl | rfl | ⟨_, _, _⟩ <;>
          rcases hsplit b with rfl | rfl | rfl | ⟨_, _, _⟩ <;>
          simp [*, he_ne.symm, huv_ne.symm, hvz_ne.symm, hzu.symm, CommField.add_zero, CommField.zero_add]
        · simp [hf, he1, he2, CommField.add_zero]
    · simp [hf, CommField.add_zero]

end CharTwoAnomaly

end GraphDeformations
