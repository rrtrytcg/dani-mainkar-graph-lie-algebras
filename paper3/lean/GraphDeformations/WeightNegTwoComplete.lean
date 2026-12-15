import GraphDeformations.WeightNegTwoModular

/-!
# Complete-Graph Weight `-2` Exhaustion & Generalized Modular Anomaly Families

This module proves four sharp structural and modular theorems for `H^2_{CE}(n_G, n_G)_{-2}`:

1. **Complete-Graph Exhaustion (`char(K) ≠ 3`, all `n ≥ 2`):**
   `complete_weightNegTwo_exhaustion_charNeThree` proves that for every `n ≥ 2`, every
   complete graph `K_n`, every field `K` with `1 + 1 + 1 ≠ 0`, and every weight-`-2` CE
   2-cocycle `(γ, δ)`, there exists a symmetric bilinear form `B : Fin n → Fin n → K`
   such that `γ = symFormGamma G B` and `δ = symFormDelta G B`.
2. **Complete-Graph Exhaustion (`n ≥ 5`, arbitrary characteristic including `char(K) = 2, 3`):**
   `complete_weightNegTwo_exhaustion_of_ge_five` proves that for every `n ≥ 5`, every
   complete graph `K_n`, and every field `K` (including `char(K) = 2` and `char(K) = 3`),
   every weight-`-2` CE 2-cocycle `(γ, δ)` arises from a symmetric bilinear form `B`,
   proving `dim_K H^2_{CE}(n_{K_n}, n_{K_n})_{-2} = C(n+1, 2)` unconditionally for all `n ≥ 5`.
3. **Full 10-Dimensional `char(K) = 3` Symmetric 4-Form Family on `K_4`:**
   `charThree_K4_sym4Form_weightNegTwo_isCocycle` proves that over `[CharThree K]` on `K_4`,
   every symmetric `4 × 4` matrix `S` produces an exact weight-`-2` CE 2-cocycle
   `γ_S(v_u, [v_x, v_y])_w = ∑_c ε(c, u, x, y) S(c, w)`, spanning the full 10-dimensional
   modular complement (4 diagonal entries from `charThree_triangle_weightNegTwo_isCocycle`
   plus 6 off-diagonal symmetric pairs, accounting for the full `10 → 20` jump on `K_4`).
4. **Generalized `char(K) = 2` Leaf-Cherry Anomaly (`[CharTwo K]`):**
   `charTwo_genLeafCherry_weightNegTwo_isCocycle` generalizes `charTwo_leaf_weightNegTwo_isCocycle`
   to any leaf `w₀` with unique neighbor `v` and any pair of distinct non-adjacent neighbors
   `a, b ∈ N_G(v)` (`w₀` need not lie in `{a, b}`), accounting for all `r · C(r, 2)`
   modular cocycles on the star `S_r = K_{1, r}` (`r(r+1) → r · C(r+1, 2)`).
-/

namespace GraphDeformations

/-! ### 1. Complete-Graph Exhaustion (`K_n`, `char ≠ 3` and `n ≥ 5` All Characteristics) -/

section CompleteExhaustion

variable {n : Nat} (G : SimpleGraph n) {K : Type} [CommField K]

/-- Signed edge evaluation `γSigned G γ u a b w = γ(v_u, [v_a, v_b])_w` on all pairs `(a, b)`. -/
def γSigned (γ : Fin n → Edge G → Fin n → K) (u a b w : Fin n) : K :=
  if h : a < b ∧ G.adj a b then γ u ⟨(a, b), h⟩ w
  else if h' : b < a ∧ G.adj b a then -(γ u ⟨(b, a), h'⟩ w)
  else 0

private theorem dite_pos_and {P Q : Prop} [Decidable (P ∧ Q)] {α : Sort _}
    (h : P ∧ Q) (t : (P ∧ Q) → α) (f : ¬ (P ∧ Q) → α) :
    (if hp : P ∧ Q then t hp else f hp) = t h := by
  split
  · rfl
  · rename_i hnot; exact absurd h hnot

private theorem dite_neg_and {P Q : Prop} [Decidable (P ∧ Q)] {α : Sort _}
    (h : ¬ (P ∧ Q)) (t : (P ∧ Q) → α) (f : ¬ (P ∧ Q) → α) :
    (if hp : P ∧ Q then t hp else f hp) = f h := by
  split
  · rename_i hc; exact absurd hc h
  · rfl

private theorem γSigned_pos (γ : Fin n → Edge G → Fin n → K) (u a b w : Fin n)
    (h : a < b ∧ G.adj a b) :
    γSigned G γ u a b w = γ u ⟨(a, b), h⟩ w := by
  unfold γSigned; exact dite_pos_and h _ _

private theorem γSigned_neg (γ : Fin n → Edge G → Fin n → K) (u a b w : Fin n)
    (h : b < a ∧ G.adj b a) :
    γSigned G γ u a b w = -(γ u ⟨(b, a), h⟩ w) := by
  unfold γSigned
  have h1 : ¬ (a < b ∧ G.adj a b) := fun ⟨hlt, _⟩ => Nat.lt_asymm h.1 hlt
  rw [dite_neg_and h1, dite_pos_and h]

private theorem γSigned_zero (γ : Fin n → Edge G → Fin n → K) (u a b w : Fin n)
    (h1 : ¬ (a < b ∧ G.adj a b)) (h2 : ¬ (b < a ∧ G.adj b a)) :
    γSigned G γ u a b w = 0 := by
  unfold γSigned; rw [dite_neg_and h1, dite_neg_and h2]

private theorem γSigned_antisymm (γ : Fin n → Edge G → Fin n → K) (u a b w : Fin n) :
    γSigned G γ u b a w = -(γSigned G γ u a b w) := by
  by_cases h1 : a < b ∧ G.adj a b
  · rw [γSigned_neg G γ u b a w h1, γSigned_pos G γ u a b w h1]
  · by_cases h2 : b < a ∧ G.adj b a
    · rw [γSigned_pos G γ u b a w h2, γSigned_neg G γ u a b w h2, CommField.neg_neg]
    · rw [γSigned_zero G γ u b a w h2 h1, γSigned_zero G γ u a b w h1 h2, CommField.neg_zero]

private theorem γSigned_of_edge (γ : Fin n → Edge G → Fin n → K) (u : Fin n)
    (e : Edge G) (w : Fin n) :
    γSigned G γ u e.1.1 e.1.2 w = γ u e w := by
  rcases e with ⟨⟨a, b⟩, h⟩
  exact γSigned_pos G γ u a b w h

/-- Signed `δ` bracket expression `δSigned G γ a b c d p q` matching
`[v_a, γ(v_b, [v_c, v_d])]_{(p,q)} - [v_b, γ(v_a, [v_c, v_d])]_{(p,q)}`. -/
private def δSigned (γ : Fin n → Edge G → Fin n → K) (a b c d p q : Fin n) : K :=
  (kronecker a p * γSigned G γ b c d q - kronecker a q * γSigned G γ b c d p) -
  (kronecker b p * γSigned G γ a c d q - kronecker b q * γSigned G γ a c d p)

private theorem sub_sub_flip (A B C D : K) :
    (A - B) - (C - D) = -((B - A) - (D - C)) := by
  have h1 : B - A = -(A - B) := (CommField.neg_sub A B).symm
  have h2 : D - C = -(C - D) := (CommField.neg_sub C D).symm
  rw [h1, h2, CommField.sub_eq_add_neg (-(A - B)), CommField.neg_neg,
      CommField.neg_add, CommField.neg_neg, ← CommField.sub_eq_add_neg]

private theorem δSigned_flip_pq (γ : Fin n → Edge G → Fin n → K) (a b c d p q : Fin n) :
    δSigned G γ a b c d p q = -(δSigned G γ a b c d q p) := by
  unfold δSigned
  exact sub_sub_flip _ _ _ _

private theorem mul_neg_sub_mul_neg (x y z w : K) :
    x * -y - z * -w = -(x * y - z * w) := by
  rw [CommField.mul_neg, CommField.mul_neg, CommField.sub_eq_add_neg,
      CommField.sub_eq_add_neg, CommField.neg_add, CommField.neg_neg]

private theorem δSigned_self_zero
    (hK : ∀ u v : Fin n, u ≠ v → G.adj u v)
    {γ : Fin n → Edge G → Fin n → K} {δ : Edge G → Edge G → Edge G → K}
    (hcoc : WeightNegTwoCocycleEq G γ δ)
    (a b p q : Fin n) (hpq : p ≠ q) :
    δSigned G γ a b a b p q = 0 := by
  rcases hcoc with ⟨hdself, _, _, hmix⟩
  have hstep : ∀ (f : Edge G), δSigned G γ a b a b f.1.1 f.1.2 = 0 := by
    intro f
    unfold δSigned
    by_cases h1 : a < b ∧ G.adj a b
    · rw [γSigned_pos G γ b a b f.1.2 h1, γSigned_pos G γ b a b f.1.1 h1,
          γSigned_pos G γ a a b f.1.2 h1, γSigned_pos G γ a a b f.1.1 h1]
      have hm := hmix a b ⟨(a, b), h1⟩ f
      rw [dite_pos_and h1] at hm
      rw [hm, hdself]
    · by_cases h2 : b < a ∧ G.adj b a
      · rw [γSigned_neg G γ b a b f.1.2 h2, γSigned_neg G γ b a b f.1.1 h2,
            γSigned_neg G γ a a b f.1.2 h2, γSigned_neg G γ a a b f.1.1 h2,
            mul_neg_sub_mul_neg, mul_neg_sub_mul_neg]
        have hswap : ∀ P Q : K, (-P - -Q) = (Q - P) := by
          intro P Q
          rw [CommField.sub_eq_add_neg, CommField.neg_neg, CommField.add_comm,
              ← CommField.sub_eq_add_neg]
        rw [hswap]
        have hm := hmix b a ⟨(b, a), h2⟩ f
        rw [dite_pos_and h2] at hm
        rw [hm, hdself]
      · rw [γSigned_zero G γ b a b f.1.2 h1 h2, γSigned_zero G γ b a b f.1.1 h1 h2,
            γSigned_zero G γ a a b f.1.2 h1 h2, γSigned_zero G γ a a b f.1.1 h1 h2]
        simp only [CommField.mul_zero, CommField.sub_zero]
  by_cases hlt : p < q
  · exact hstep ⟨(p, q), ⟨hlt, hK p q hpq⟩⟩
  · have hgt : q < p := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Fin.val_ne_of_ne hpq).symm
    have hs := hstep ⟨(q, p), ⟨hgt, hK q p hpq.symm⟩⟩
    rw [δSigned_flip_pq, hs, CommField.neg_zero]

private theorem δSigned_add_symm_zero
    (hK : ∀ u v : Fin n, u ≠ v → G.adj u v)
    {γ : Fin n → Edge G → Fin n → K} {δ : Edge G → Edge G → Edge G → K}
    (hcoc : WeightNegTwoCocycleEq G γ δ)
    (a b c d p q : Fin n) (hpq : p ≠ q) :
    δSigned G γ a b c d p q + δSigned G γ c d a b p q = 0 := by
  rcases hcoc with ⟨_, hdanti, _, hmix⟩
  have hstep : ∀ (f : Edge G),
      δSigned G γ a b c d f.1.1 f.1.2 + δSigned G γ c d a b f.1.1 f.1.2 = 0 := by
    intro f
    have heval : ∀ (x y r s : Fin n),
        δSigned G γ x y r s f.1.1 f.1.2 =
        if hxy : x < y ∧ G.adj x y then
          if hrs : r < s ∧ G.adj r s then δ ⟨(x, y), hxy⟩ ⟨(r, s), hrs⟩ f
          else if hsr : s < r ∧ G.adj s r then -(δ ⟨(x, y), hxy⟩ ⟨(s, r), hsr⟩ f)
          else 0
        else if hyx : y < x ∧ G.adj y x then
          if hrs : r < s ∧ G.adj r s then -(δ ⟨(y, x), hyx⟩ ⟨(r, s), hrs⟩ f)
          else if hsr : s < r ∧ G.adj s r then δ ⟨(y, x), hyx⟩ ⟨(s, r), hsr⟩ f
          else 0
        else 0 := by
      intro x y r s
      unfold δSigned
      by_cases hrs : r < s ∧ G.adj r s
      · rw [γSigned_pos G γ y r s f.1.2 hrs, γSigned_pos G γ y r s f.1.1 hrs,
            γSigned_pos G γ x r s f.1.2 hrs, γSigned_pos G γ x r s f.1.1 hrs,
            hmix x y ⟨(r, s), hrs⟩ f]
        by_cases hxy : x < y ∧ G.adj x y
        · rw [dite_pos_and hxy, dite_pos_and hxy, dite_pos_and hrs]
        · by_cases hyx : y < x ∧ G.adj y x
          · rw [dite_neg_and hxy, dite_pos_and hyx, dite_neg_and hxy, dite_pos_and hyx,
                dite_pos_and hrs]
          · rw [dite_neg_and hxy, dite_neg_and hyx, dite_neg_and hxy, dite_neg_and hyx]
      · by_cases hsr : s < r ∧ G.adj s r
        · rw [γSigned_neg G γ y r s f.1.2 hsr, γSigned_neg G γ y r s f.1.1 hsr,
              γSigned_neg G γ x r s f.1.2 hsr, γSigned_neg G γ x r s f.1.1 hsr,
              mul_neg_sub_mul_neg, mul_neg_sub_mul_neg]
          have hns : ∀ P Q : K, (-P - -Q) = -(P - Q) := by
            intro P Q
            rw [CommField.sub_eq_add_neg, CommField.sub_eq_add_neg, CommField.neg_add]
          rw [hns, hmix x y ⟨(s, r), hsr⟩ f]
          by_cases hxy : x < y ∧ G.adj x y
          · rw [dite_pos_and hxy, dite_pos_and hxy, dite_neg_and hrs, dite_pos_and hsr]
          · by_cases hyx : y < x ∧ G.adj y x
            · rw [dite_neg_and hxy, dite_pos_and hyx, CommField.neg_neg,
                  dite_neg_and hxy, dite_pos_and hyx, dite_neg_and hrs, dite_pos_and hsr]
            · rw [dite_neg_and hxy, dite_neg_and hyx, CommField.neg_zero,
                  dite_neg_and hxy, dite_neg_and hyx]
        · rw [γSigned_zero G γ y r s f.1.2 hrs hsr, γSigned_zero G γ y r s f.1.1 hrs hsr,
              γSigned_zero G γ x r s f.1.2 hrs hsr, γSigned_zero G γ x r s f.1.1 hrs hsr]
          simp only [CommField.mul_zero, CommField.sub_zero]
          by_cases hxy : x < y ∧ G.adj x y
          · rw [dite_pos_and hxy, dite_neg_and hrs, dite_neg_and hsr]
          · by_cases hyx : y < x ∧ G.adj y x
            · rw [dite_neg_and hxy, dite_pos_and hyx, dite_neg_and hrs, dite_neg_and hsr]
            · rw [dite_neg_and hxy, dite_neg_and hyx]
    rw [heval a b c d, heval c d a b]
    by_cases hab : a < b ∧ G.adj a b
    · by_cases hcd : c < d ∧ G.adj c d
      · rw [dite_pos_and hab, dite_pos_and hcd, dite_pos_and hcd, dite_pos_and hab,
            hdanti, CommField.neg_add_cancel]
      · by_cases hdc : d < c ∧ G.adj d c
        · rw [dite_pos_and hab, dite_neg_and hcd, dite_pos_and hdc,
              dite_neg_and hcd, dite_pos_and hdc, dite_pos_and hab,
              hdanti, CommField.neg_neg, CommField.add_neg_cancel]
        · rw [dite_pos_and hab, dite_neg_and hcd, dite_neg_and hdc,
              dite_neg_and hcd, dite_neg_and hdc, CommField.add_zero]
    · by_cases hba : b < a ∧ G.adj b a
      · by_cases hcd : c < d ∧ G.adj c d
        · rw [dite_neg_and hab, dite_pos_and hba, dite_pos_and hcd,
              dite_pos_and hcd, dite_neg_and hab, dite_pos_and hba,
              hdanti, CommField.neg_neg, CommField.add_neg_cancel]
        · by_cases hdc : d < c ∧ G.adj d c
          · rw [dite_neg_and hab, dite_pos_and hba, dite_neg_and hcd, dite_pos_and hdc,
                dite_neg_and hcd, dite_pos_and hdc, dite_neg_and hab, dite_pos_and hba,
                hdanti, CommField.neg_add_cancel]
          · rw [dite_neg_and hab, dite_pos_and hba, dite_neg_and hcd, dite_neg_and hdc,
                dite_neg_and hcd, dite_neg_and hdc, CommField.add_zero]
      · by_cases hcd : c < d ∧ G.adj c d
        · rw [dite_neg_and hab, dite_neg_and hba, dite_pos_and hcd,
              dite_neg_and hab, dite_neg_and hba, CommField.add_zero]
        · by_cases hdc : d < c ∧ G.adj d c
          · rw [dite_neg_and hab, dite_neg_and hba, dite_neg_and hcd, dite_pos_and hdc,
                dite_neg_and hab, dite_neg_and hba, CommField.add_zero]
          · rw [dite_neg_and hab, dite_neg_and hba, dite_neg_and hcd, dite_neg_and hdc,
                CommField.add_zero]
  by_cases hlt : p < q
  · exact hstep ⟨(p, q), ⟨hlt, hK p q hpq⟩⟩
  · have hgt : q < p := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Fin.val_ne_of_ne hpq).symm
    have hs := hstep ⟨(q, p), ⟨hgt, hK q p hpq.symm⟩⟩
    rw [δSigned_flip_pq G γ a b c d p q, δSigned_flip_pq G γ c d a b p q,
        ← CommField.neg_add, hs, CommField.neg_zero]

private theorem γSigned_w1
    {γ : Fin n → Edge G → Fin n → K} {δ : Edge G → Edge G → Edge G → K}
    (hcoc : WeightNegTwoCocycleEq G γ δ)
    (a b c w : Fin n) :
    γSigned G γ c a b w - γSigned G γ b a c w + γSigned G γ a b c w = 0 := by
  exact hcoc.2.2.1 w a b c

/-- Pick a canonical vertex distinct from `u` when `n ≥ 2`. -/
private def otherVert (hn : 2 ≤ n) (u : Fin n) : Fin n :=
  if u.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩

private theorem otherVert_ne (hn : 2 ≤ n) (u : Fin n) : otherVert hn u ≠ u := by
  unfold otherVert
  by_cases h : u.1 = 0
  · simp only [h, ↓reduceIte]; intro heq
    have := congrArg Fin.val heq; simp at this; omega
  · simp only [h, ↓reduceIte]; intro heq
    have := congrArg Fin.val heq; simp at this; exact h this.symm

/-- Extracted symmetric bilinear form `B` from a weight-`-2` cocycle `γ` on `K_n` (`n ≥ 2`). -/
private def extractSymForm (hn : 2 ≤ n) (γ : Fin n → Edge G → Fin n → K) (u v : Fin n) : K :=
  if u = v then γSigned G γ u u (otherVert hn u) (otherVert hn u)
  else -(γSigned G γ u u v u)

private theorem eq_neg_of_add_eq_zero {x y : K} (h : x + y = 0) : x = -y := by
  have h1 := congrArg (fun z => z + -y) h
  rw [CommField.zero_add, CommField.add_assoc, CommField.add_neg_cancel, CommField.add_zero] at h1
  exact h1

private theorem mul_cancel_left_zero {c x : K} (hc : c ≠ 0) (h : c * x = 0) : x = 0 := by
  have h1 := congrArg (fun z => CommField.inv c * z) h
  rw [CommField.mul_zero, ← CommField.mul_assoc, CommField.mul_comm (CommField.inv c) c,
      CommField.mul_inv_cancel c hc, CommField.one_mul] at h1
  exact h1

private theorem extractSymForm_symm
    (hn : 2 ≤ n) (hK : ∀ u v : Fin n, u ≠ v → G.adj u v)
    {γ : Fin n → Edge G → Fin n → K} {δ : Edge G → Edge G → Edge G → K}
    (hcoc : WeightNegTwoCocycleEq G γ δ)
    (u v : Fin n) :
    extractSymForm G hn γ u v = extractSymForm G hn γ v u := by
  unfold extractSymForm
  by_cases huv : u = v
  · subst huv; rfl
  · have hvu : v ≠ u := fun h => huv h.symm
    simp only [huv, hvu, ↓reduceIte]
    have h0 := δSigned_self_zero G hK hcoc u v u v huv
    unfold δSigned at h0
    simp only [kronecker, huv, hvu, ↓reduceIte, CommField.one_mul, CommField.zero_mul,
               CommField.sub_zero, CommField.zero_sub] at h0
    rw [CommField.sub_eq_add_neg, CommField.neg_neg] at h0
    rw [γSigned_antisymm G γ v u v v, CommField.neg_neg]
    exact (eq_neg_of_add_eq_zero h0).symm

/-- Core reduction lemma: given vanishing of 4-distinct and self-target components,
every weight-`-2` cocycle on `K_n` (`n ≥ 2`) equals `(symFormGamma G B, symFormDelta G B)`. -/
private theorem complete_residual_eq_zero
    (hn : 2 ≤ n) (hK : ∀ u v : Fin n, u ≠ v → G.adj u v)
    {γ : Fin n → Edge G → Fin n → K} {δ : Edge G → Edge G → Edge G → K}
    (hcoc : WeightNegTwoCocycleEq G γ δ)
    (hkill_four : ∀ a b c w : Fin n,
      a ≠ b → a ≠ c → b ≠ c → w ≠ a → w ≠ b → w ≠ c →
      γSigned G γ a b c w = 0)
    (hkill_self : ∀ a b c : Fin n,
      a ≠ b → a ≠ c → b ≠ c →
      γSigned G γ b a c b = 0) :
    ∃ B : Fin n → Fin n → K, (∀ u v, B u v = B v u) ∧
      γ = symFormGamma G B ∧ δ = symFormDelta G B := by
  let B := extractSymForm G hn γ
  have hBsym : ∀ u v, B u v = B v u := extractSymForm_symm G hn hK hcoc
  have hdiag_off : ∀ a b w : Fin n, a ≠ b → w ≠ a → w ≠ b → γSigned G γ b a b w = 0 := by
    intro a b w hab hwa hwb
    have h0 := δSigned_self_zero G hK hcoc a b a w hwa.symm
    unfold δSigned at h0
    simp only [kronecker, hab.symm, hwa.symm, hwb.symm, ↓reduceIte,
               CommField.one_mul, CommField.zero_mul, CommField.sub_zero] at h0
    exact h0
  have hdiag_indep : ∀ a b c : Fin n, a ≠ b → a ≠ c → b ≠ c →
      γSigned G γ a a b b = γSigned G γ a a c c := by
    intro a b c hab hac hbc
    have h0 := δSigned_add_symm_zero G hK hcoc a b a c b c hbc
    unfold δSigned at h0
    simp only [kronecker, hab, hac, hbc, hbc.symm, ↓reduceIte,
               CommField.one_mul, CommField.zero_mul, CommField.sub_zero,
               CommField.zero_sub] at h0
    rw [CommField.add_comm] at h0
    have h1 := eq_neg_of_add_eq_zero h0
    exact ((CommField.neg_neg _).symm.trans h1).trans (CommField.neg_neg _)
  have hγ_eq : γ = symFormGamma G B := by
    funext u e w
    rw [← γSigned_of_edge G γ u e w]
    rcases e with ⟨⟨a, b⟩, hab_edge⟩
    have hab : a ≠ b := Fin.ne_of_lt hab_edge.1
    change γSigned G γ u a b w = B u a * kronecker w b - B u b * kronecker w a
    by_cases hua : u = a
    · subst hua
      by_cases hwb : w = b
      · subst hwb
        simp only [kronecker, hab.symm, ↓reduceIte, CommField.mul_one,
                   CommField.mul_zero, CommField.sub_zero]
        change γSigned G γ u u w w = extractSymForm G hn γ u u
        unfold extractSymForm; simp only [↓reduceIte]
        by_cases hwo : w = otherVert hn u
        · rw [hwo]
        · exact hdiag_indep u w (otherVert hn u) hab (otherVert_ne hn u).symm hwo
      · by_cases hwu : w = u
        · subst hwu
          simp only [kronecker, hab, ↓reduceIte, CommField.mul_one,
                     CommField.mul_zero, CommField.zero_sub]
          change γSigned G γ w w b w = -(extractSymForm G hn γ w b)
          unfold extractSymForm
          simp only [hab, ↓reduceIte, CommField.neg_neg]
        · simp only [kronecker, hwb, hwu, ↓reduceIte, CommField.mul_zero, CommField.sub_zero]
          rw [γSigned_antisymm G γ u b u w, hdiag_off b u w hab.symm hwb hwu, CommField.neg_zero]
    · by_cases hub : u = b
      · subst hub
        by_cases hwu : w = u
        · subst hwu
          simp only [kronecker, hab.symm, ↓reduceIte, CommField.mul_one,
                     CommField.mul_zero, CommField.sub_zero]
          change γSigned G γ w a w w = extractSymForm G hn γ w a
          unfold extractSymForm
          simp only [hab.symm, ↓reduceIte]
          rw [γSigned_antisymm G γ w w a w]
        · by_cases hwa : w = a
          · subst hwa
            simp only [kronecker, hab, ↓reduceIte, CommField.mul_one,
                       CommField.mul_zero, CommField.zero_sub]
            change γSigned G γ u w u w = -(extractSymForm G hn γ u u)
            unfold extractSymForm; simp only [↓reduceIte]
            rw [γSigned_antisymm G γ u u w w]
            congr 1
            by_cases hwo : w = otherVert hn u
            · rw [hwo]
            · exact hdiag_indep u w (otherVert hn u) hab.symm (otherVert_ne hn u).symm hwo
          · simp only [kronecker, hwu, hwa, ↓reduceIte, CommField.mul_zero, CommField.sub_zero]
            exact hdiag_off a u w hab hwa hwu
      · have hua' : u ≠ a := hua
        have hub' : u ≠ b := hub
        by_cases hwb : w = b
        · subst hwb
          simp only [kronecker, hab.symm, ↓reduceIte, CommField.mul_one,
                     CommField.mul_zero, CommField.sub_zero]
          have h0' := δSigned_add_symm_zero G hK hcoc a w a u a w hab
          unfold δSigned at h0'
          simp only [kronecker, hab, hab.symm, hua', hub', ↓reduceIte,
                     CommField.one_mul, CommField.zero_mul, CommField.sub_zero,
                     CommField.zero_sub] at h0'
          rw [CommField.sub_eq_add_neg, CommField.neg_neg] at h0'
          have hw0 : γSigned G γ w a u w = 0 := hkill_self a w u hab hua'.symm hub'.symm
          rw [hw0, CommField.zero_add] at h0'
          have hBa : B u a = -(γSigned G γ a a u a) := by
            rw [hBsym u a]
            change extractSymForm G hn γ a u = _
            unfold extractSymForm
            simp only [hua'.symm, ↓reduceIte]
          rw [hBa]
          rw [CommField.add_comm] at h0'
          exact eq_neg_of_add_eq_zero h0'
        · by_cases hwa : w = a
          · subst hwa
            simp only [kronecker, hab, ↓reduceIte, CommField.mul_one,
                       CommField.mul_zero, CommField.zero_sub]
            have h0' := δSigned_add_symm_zero G hK hcoc b w b u b w hab.symm
            unfold δSigned at h0'
            simp only [kronecker, hab, hab.symm, hua', hub', ↓reduceIte,
                       CommField.one_mul, CommField.zero_mul, CommField.sub_zero,
                       CommField.zero_sub] at h0'
            rw [CommField.sub_eq_add_neg, CommField.neg_neg] at h0'
            have hw0 : γSigned G γ w b u w = 0 := hkill_self b w u hab.symm hub'.symm hua'.symm
            rw [hw0, CommField.zero_add] at h0'
            have hBb : B u b = -(γSigned G γ b b u b) := by
              rw [hBsym u b]
              change extractSymForm G hn γ b u = _
              unfold extractSymForm
              simp only [hub'.symm, ↓reduceIte]
            rw [hBb, CommField.neg_neg, γSigned_antisymm G γ u b w w]
            rw [CommField.add_comm] at h0'
            have h1 := eq_neg_of_add_eq_zero h0'
            rw [h1, CommField.neg_neg]
          · simp only [kronecker, hwb, hwa, ↓reduceIte, CommField.mul_zero, CommField.sub_zero]
            by_cases hwu : w = u
            · subst hwu
              exact hkill_self a w b hua'.symm hab hub'
            · exact hkill_four u a b w hua' hub' hab hwu hwa hwb
  have hδ_eq : δ = symFormDelta G B := by
    funext e₁ e₂ f
    have hm := hcoc.2.2.2 e₁.1.1 e₁.1.2 e₂ f
    rw [dite_pos_and e₁.2] at hm
    rw [← hm, hγ_eq]
    rfl
  exact ⟨B, hBsym, hγ_eq, hδ_eq⟩

/-- **Theorem (Complete-Graph Weight `-2` Exhaustion for `char(K) ≠ 3`, all `n ≥ 2`):**
Over any field `K` with `1 + 1 + 1 ≠ 0`, every weight-`-2` CE 2-cocycle on `n_{K_n}`
(`n ≥ 2`) arises from a symmetric bilinear form `B : Fin n → Fin n → K`. -/
theorem complete_weightNegTwo_exhaustion_charNeThree
    (hn : 2 ≤ n) (hK : ∀ u v : Fin n, u ≠ v → G.adj u v)
    (h3 : (1 : K) + 1 + 1 ≠ 0)
    {γ : Fin n → Edge G → Fin n → K} {δ : Edge G → Edge G → Edge G → K}
    (hcoc : WeightNegTwoCocycleEq G γ δ) :
    ∃ B : Fin n → Fin n → K, (∀ u v, B u v = B v u) ∧
      γ = symFormGamma G B ∧ δ = symFormDelta G B := by
  have h3_kill : ∀ x : K, x + x + x = 0 → x = 0 := by
    intro x hx
    apply mul_cancel_left_zero h3
    rw [CommField.right_distrib, CommField.right_distrib, CommField.one_mul]
    exact hx
  have hswap4 : ∀ a b c w : Fin n,
      a ≠ b → a ≠ c → b ≠ c → w ≠ a → w ≠ b → w ≠ c →
      γSigned G γ b a c w + γSigned G γ c a b w = 0 := by
    intro a b c w hab hac hbc hwa hwb hwc
    have h0 := δSigned_add_symm_zero G hK hcoc a b a c a w hwa.symm
    unfold δSigned at h0
    simp only [kronecker, hab.symm, hac.symm, hwa.symm, hwb.symm,
               hwc.symm, ↓reduceIte, CommField.one_mul, CommField.zero_mul,
               CommField.sub_zero] at h0
    exact h0
  have hkill_four : ∀ a b c w : Fin n,
      a ≠ b → a ≠ c → b ≠ c → w ≠ a → w ≠ b → w ≠ c →
      γSigned G γ a b c w = 0 := by
    intro a b c w hab hac hbc hwa hwb hwc
    have hw1 := γSigned_w1 G hcoc a b c w
    have hs1 := hswap4 b a c w hab.symm hbc hac hwb hwa hwc
    rw [γSigned_antisymm G γ c a b w] at hs1
    have hcab : γSigned G γ c a b w = γSigned G γ a b c w := by
      have h1 := eq_neg_of_add_eq_zero hs1
      rw [CommField.neg_neg] at h1
      exact h1.symm
    have hs2 := hswap4 a b c w hab hac hbc hwa hwb hwc
    rw [hcab, CommField.add_comm] at hs2
    have hnbac : -(γSigned G γ b a c w) = γSigned G γ a b c w :=
      (eq_neg_of_add_eq_zero hs2).symm
    rw [hcab, CommField.sub_eq_add_neg, hnbac] at hw1
    exact h3_kill _ hw1
  let B := extractSymForm G hn γ
  have hBsym : ∀ u v, B u v = B v u := extractSymForm_symm G hn hK hcoc
  have hBcoc := complete_symForm_weightNegTwo_isCocycle G hK hBsym
  let γ' : Fin n → Edge G → Fin n → K := fun u e w => γ u e w - symFormGamma G B u e w
  let δ' : Edge G → Edge G → Edge G → K := fun e₁ e₂ f => δ e₁ e₂ f - symFormDelta G B e₁ e₂ f
  have hcoc' : WeightNegTwoCocycleEq G γ' δ' := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro e f; change δ e e f - symFormDelta G B e e f = 0
      rw [hcoc.1 e f, hBcoc.1 e f, CommField.sub_zero]
    · intro e₁ e₂ f
      change δ e₂ e₁ f - symFormDelta G B e₂ e₁ f = -(δ e₁ e₂ f - symFormDelta G B e₁ e₂ f)
      rw [hcoc.2.1 e₁ e₂ f, hBcoc.2.1 e₁ e₂ f, CommField.sub_eq_add_neg,
          CommField.sub_eq_add_neg, CommField.neg_add, CommField.neg_neg]
    · intro w a b c
      have hsub_if : ∀ x y z : Fin n,
          (if h : y < z ∧ G.adj y z then γ' x ⟨(y, z), h⟩ w
           else if h' : z < y ∧ G.adj z y then -(γ' x ⟨(z, y), h'⟩ w) else 0) =
          (if h : y < z ∧ G.adj y z then γ x ⟨(y, z), h⟩ w
           else if h' : z < y ∧ G.adj z y then -(γ x ⟨(z, y), h'⟩ w) else 0) -
          (if h : y < z ∧ G.adj y z then symFormGamma G B x ⟨(y, z), h⟩ w
           else if h' : z < y ∧ G.adj z y then -(symFormGamma G B x ⟨(z, y), h'⟩ w) else 0) := by
        intro x y z
        by_cases h1 : y < z ∧ G.adj y z
        · rw [dite_pos_and h1, dite_pos_and h1, dite_pos_and h1]
        · by_cases h2 : z < y ∧ G.adj z y
          · rw [dite_neg_and h1, dite_pos_and h2, dite_neg_and h1, dite_pos_and h2,
                dite_neg_and h1, dite_pos_and h2]
            change -(γ x ⟨(z, y), h2⟩ w - symFormGamma G B x ⟨(z, y), h2⟩ w) = _
            rw [CommField.sub_eq_add_neg, CommField.neg_add, CommField.neg_neg,
                CommField.sub_eq_add_neg (-(γ x ⟨(z, y), h2⟩ w)), CommField.neg_neg]
          · rw [dite_neg_and h1, dite_neg_and h2, dite_neg_and h1, dite_neg_and h2,
                dite_neg_and h1, dite_neg_and h2, CommField.sub_zero]
      rw [hsub_if c a b, hsub_if b a c, hsub_if a b c]
      have h1 := hcoc.2.2.1 w a b c
      have h2 := hBcoc.2.2.1 w a b c
      have hlin : ∀ A1 A2 B1 B2 C1 C2 : K,
          A1 - B1 + C1 = 0 → A2 - B2 + C2 = 0 →
          (A1 - A2) - (B1 - B2) + (C1 - C2) = 0 := by
        intro A1 A2 B1 B2 C1 C2 h1' h2'
        have hr : (A1 - A2) - (B1 - B2) + (C1 - C2) = (A1 - B1 + C1) - (A2 - B2 + C2) := by
          simp only [CommField.sub_eq_add_neg, CommField.neg_add, CommField.neg_neg]
          calc (A1 + -A2) + (-B1 + B2) + (C1 + -C2)
              = (A1 + -B1) + (-A2 + B2) + (C1 + -C2) := by
                  rw [CommField.add_add_add_comm A1 (-A2) (-B1) B2]
            _ = ((A1 + -B1) + C1) + ((-A2 + B2) + -C2) := by
                  exact CommField.add_add_add_comm (A1 + -B1) (-A2 + B2) C1 (-C2)
        rw [hr, h1', h2', CommField.sub_zero]
      exact hlin _ _ _ _ _ _ h1 h2
    · intro a b e f
      have hm1 := hcoc.2.2.2 a b e f
      have hm2 := hBcoc.2.2.2 a b e f
      have hlhs :
          (kronecker a f.1.1 * γ' b e f.1.2 - kronecker a f.1.2 * γ' b e f.1.1) -
          (kronecker b f.1.1 * γ' a e f.1.2 - kronecker b f.1.2 * γ' a e f.1.1) =
          ((kronecker a f.1.1 * γ b e f.1.2 - kronecker a f.1.2 * γ b e f.1.1) -
           (kronecker b f.1.1 * γ a e f.1.2 - kronecker b f.1.2 * γ a e f.1.1)) -
          ((kronecker a f.1.1 * symFormGamma G B b e f.1.2 - kronecker a f.1.2 * symFormGamma G B b e f.1.1) -
           (kronecker b f.1.1 * symFormGamma G B a e f.1.2 - kronecker b f.1.2 * symFormGamma G B a e f.1.1)) := by
        change (kronecker a f.1.1 * (γ b e f.1.2 - symFormGamma G B b e f.1.2) -
                kronecker a f.1.2 * (γ b e f.1.1 - symFormGamma G B b e f.1.1)) -
               (kronecker b f.1.1 * (γ a e f.1.2 - symFormGamma G B a e f.1.2) -
                kronecker b f.1.2 * (γ a e f.1.1 - symFormGamma G B a e f.1.1)) = _
        have hd : ∀ k1 x1 y1 k2 x2 y2 : K,
            k1 * (x1 - y1) - k2 * (x2 - y2) = (k1 * x1 - k2 * x2) - (k1 * y1 - k2 * y2) := by
          intro k1 x1 y1 k2 x2 y2
          simp only [CommField.sub_eq_add_neg, CommField.left_distrib, CommField.mul_neg,
                     CommField.neg_add, CommField.neg_neg]
          exact CommField.add_add_add_comm _ _ _ _
        rw [hd, hd]
        have hs : ∀ P1 P2 Q1 Q2 : K, (P1 - P2) - (Q1 - Q2) = (P1 - Q1) - (P2 - Q2) := by
          intro P1 P2 Q1 Q2
          simp only [CommField.sub_eq_add_neg, CommField.neg_add, CommField.neg_neg]
          exact CommField.add_add_add_comm P1 (-P2) (-Q1) Q2
        exact hs _ _ _ _
      rw [hlhs, hm1, hm2]
      by_cases h1 : a < b ∧ G.adj a b
      · rw [dite_pos_and h1, dite_pos_and h1, dite_pos_and h1]
      · by_cases h2 : b < a ∧ G.adj b a
        · rw [dite_neg_and h1, dite_pos_and h2, dite_neg_and h1, dite_pos_and h2,
              dite_neg_and h1, dite_pos_and h2]
          change -(δ ⟨(b, a), h2⟩ e f) - -(symFormDelta G B ⟨(b, a), h2⟩ e f) =
                 -(δ ⟨(b, a), h2⟩ e f - symFormDelta G B ⟨(b, a), h2⟩ e f)
          rw [CommField.sub_eq_add_neg, CommField.sub_eq_add_neg, CommField.neg_add,
              CommField.neg_neg]
        · rw [dite_neg_and h1, dite_neg_and h2, dite_neg_and h1, dite_neg_and h2,
              dite_neg_and h1, dite_neg_and h2, CommField.sub_zero]
  have hγ'_sub : ∀ u x y w : Fin n,
      γSigned G γ' u x y w =
      γSigned G γ u x y w - (B u x * kronecker w y - B u y * kronecker w x) := by
    intro u x y w
    by_cases h1 : x < y ∧ G.adj x y
    · rw [γSigned_pos G γ' u x y w h1, γSigned_pos G γ u x y w h1]; rfl
    · by_cases h2 : y < x ∧ G.adj y x
      · rw [γSigned_neg G γ' u x y w h2, γSigned_neg G γ u x y w h2]
        change -(γ u ⟨(y, x), h2⟩ w - (B u y * kronecker w x - B u x * kronecker w y)) = _
        rw [CommField.sub_eq_add_neg, CommField.neg_add, CommField.neg_neg,
            CommField.sub_eq_add_neg (-(γ u ⟨(y, x), h2⟩ w)),
            CommField.sub_eq_add_neg (B u y * _), CommField.sub_eq_add_neg (B u x * _),
            CommField.neg_add, CommField.neg_neg, CommField.add_comm (-(B u x * _))]
      · have hxy : x = y := by
          by_cases hne : x = y
          · exact hne
          · exfalso
            have hne' : x ≠ y := hne
            by_cases hlt : x < y
            · exact h1 ⟨hlt, hK x y hne'⟩
            · exact h2 ⟨Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Fin.val_ne_of_ne hne').symm,
                        hK y x hne'.symm⟩
        subst hxy
        rw [γSigned_zero G γ' u x x w h1 h2, γSigned_zero G γ u x x w h1 h2,
            CommField.sub_self, CommField.sub_zero]
  have hγ'_diag0 : ∀ a c : Fin n, a ≠ c → γSigned G γ' a a c a = 0 := by
    intro a c hac
    rw [hγ'_sub a a c a]
    simp only [kronecker, hac, ↓reduceIte, CommField.mul_zero, CommField.mul_one,
               CommField.sub_eq_add_neg, CommField.zero_add,
               CommField.neg_neg]
    change γSigned G γ a a c a + extractSymForm G hn γ a c = 0
    unfold extractSymForm; simp only [hac, ↓reduceIte]
    exact CommField.add_neg_cancel _
  have hself_swap' : ∀ a b c : Fin n, a ≠ b → a ≠ c → b ≠ c →
      γSigned G γ' b a c b + γSigned G γ' c a b b = 0 := by
    intro a b c hab hac hbc
    have h0 := δSigned_add_symm_zero G hK hcoc' a b a c a b hab
    unfold δSigned at h0
    simp only [kronecker, hab, hab.symm, hac.symm, hbc.symm, ↓reduceIte,
               CommField.one_mul, CommField.zero_mul, CommField.sub_zero,
               CommField.zero_sub] at h0
    rw [CommField.sub_eq_add_neg, CommField.neg_neg, hγ'_diag0 a c hac, CommField.add_zero] at h0
    exact h0
  have hkill_self' : ∀ a b c : Fin n, a ≠ b → a ≠ c → b ≠ c →
      γSigned G γ' b a c b = 0 := by
    intro a b c hab hac hbc
    have hs1 := hself_swap' a b c hab hac hbc
    rw [CommField.add_comm] at hs1
    have hcab : γSigned G γ' c a b b = -(γSigned G γ' b a c b) := eq_neg_of_add_eq_zero hs1
    have hs2 := hself_swap' c b a hbc.symm hac.symm hab.symm
    rw [γSigned_antisymm G γ' b a c b, γSigned_antisymm G γ' a b c b] at hs2
    rw [CommField.add_comm] at hs2
    have habc : γSigned G γ' a b c b = -(γSigned G γ' b a c b) := by
      have h1 := eq_neg_of_add_eq_zero hs2
      rw [CommField.neg_neg] at h1
      have h2 := congrArg (fun z => -z) h1
      rw [CommField.neg_neg] at h2
      exact h2
    have hw1 := γSigned_w1 G hcoc' a b c b
    rw [hcab, habc, CommField.sub_eq_add_neg] at hw1
    have hneg0 := h3_kill (-(γSigned G γ' b a c b)) hw1
    have hpos := congrArg (fun x => -x) hneg0
    rw [CommField.neg_neg, CommField.neg_zero] at hpos
    exact hpos
  have hkill_self : ∀ a b c : Fin n, a ≠ b → a ≠ c → b ≠ c →
      γSigned G γ b a c b = 0 := by
    intro a b c hab hac hbc
    have h0 := hkill_self' a b c hab hac hbc
    rw [hγ'_sub b a c b] at h0
    simp only [kronecker, hab.symm, hbc, ↓reduceIte, CommField.mul_zero, CommField.sub_zero] at h0
    exact h0
  exact complete_residual_eq_zero G hn hK hcoc hkill_four hkill_self

/-- **Theorem (Complete-Graph Weight `-2` Exhaustion for `n ≥ 5`, Arbitrary Field `K`):**
For every `n ≥ 5` and every field `K` (including `char(K) = 2` and `char(K) = 3`),
every weight-`-2` CE 2-cocycle on `n_{K_n}` arises from a symmetric bilinear form `B`,
proving that `K_5, K_6, …` have no modular anomalies in `H^2_{CE, -2}` in any characteristic. -/
theorem complete_weightNegTwo_exhaustion_of_ge_five
    (hn : 5 ≤ n) (hK : ∀ u v : Fin n, u ≠ v → G.adj u v)
    {γ : Fin n → Edge G → Fin n → K} {δ : Edge G → Edge G → Edge G → K}
    (hcoc : WeightNegTwoCocycleEq G γ δ) :
    ∃ B : Fin n → Fin n → K, (∀ u v, B u v = B v u) ∧
      γ = symFormGamma G B ∧ δ = symFormDelta G B := by
  by_cases h3 : (1 : K) + 1 + 1 = 0
  · have h2 : (1 : K) + 1 ≠ 0 := by
      intro h20
      rw [h20, CommField.zero_add] at h3
      exact CommField.one_ne_zero h3
    have h2_kill : ∀ x : K, x + x = 0 → x = 0 := by
      intro x hx
      apply mul_cancel_left_zero h2
      rw [CommField.right_distrib, CommField.one_mul]; exact hx
    have hex5 : ∀ x₁ x₂ x₃ x₄ : Fin n,
        ∃ z : Fin n, z ≠ x₁ ∧ z ≠ x₂ ∧ z ≠ x₃ ∧ z ≠ x₄ := by
      intro x₁ x₂ x₃ x₄
      let p0 : Fin n := ⟨0, by omega⟩
      let p1 : Fin n := ⟨1, by omega⟩
      let p2 : Fin n := ⟨2, by omega⟩
      let p3 : Fin n := ⟨3, by omega⟩
      let p4 : Fin n := ⟨4, by omega⟩
      by_cases h0 : p0 ≠ x₁ ∧ p0 ≠ x₂ ∧ p0 ≠ x₃ ∧ p0 ≠ x₄; · exact ⟨p0, h0⟩
      by_cases h1 : p1 ≠ x₁ ∧ p1 ≠ x₂ ∧ p1 ≠ x₃ ∧ p1 ≠ x₄; · exact ⟨p1, h1⟩
      by_cases h2' : p2 ≠ x₁ ∧ p2 ≠ x₂ ∧ p2 ≠ x₃ ∧ p2 ≠ x₄; · exact ⟨p2, h2'⟩
      by_cases h3' : p3 ≠ x₁ ∧ p3 ≠ x₂ ∧ p3 ≠ x₃ ∧ p3 ≠ x₄; · exact ⟨p3, h3'⟩
      by_cases h4 : p4 ≠ x₁ ∧ p4 ≠ x₂ ∧ p4 ≠ x₃ ∧ p4 ≠ x₄; · exact ⟨p4, h4⟩
      exfalso
      have hmem : ∀ p : Fin n, ¬ (p ≠ x₁ ∧ p ≠ x₂ ∧ p ≠ x₃ ∧ p ≠ x₄) →
          p.1 = x₁.1 ∨ p.1 = x₂.1 ∨ p.1 = x₃.1 ∨ p.1 = x₄.1 := by
        intro p hp
        by_cases c1 : p = x₁; · exact Or.inl (congrArg Fin.val c1)
        by_cases c2 : p = x₂; · exact Or.inr (Or.inl (congrArg Fin.val c2))
        by_cases c3 : p = x₃; · exact Or.inr (Or.inr (Or.inl (congrArg Fin.val c3)))
        by_cases c4 : p = x₄; · exact Or.inr (Or.inr (Or.inr (congrArg Fin.val c4)))
        exact absurd ⟨c1, c2, c3, c4⟩ hp
      have m0 := hmem p0 h0; have m1 := hmem p1 h1; have m2 := hmem p2 h2'
      have m3 := hmem p3 h3'; have m4 := hmem p4 h4
      dsimp [p0, p1, p2, p3, p4] at m0 m1 m2 m3 m4
      omega
    have hkill_four : ∀ a b c w : Fin n,
        a ≠ b → a ≠ c → b ≠ c → w ≠ a → w ≠ b → w ≠ c →
        γSigned G γ a b c w = 0 := by
      intro a b c w hab hac hbc hwa hwb hwc
      rcases hex5 a b c w with ⟨z, hza, hzb, hzc, hzw⟩
      have h0 := δSigned_add_symm_zero G hK hcoc z a b c z w hzw
      unfold δSigned at h0
      simp only [kronecker, hza.symm, hzb.symm, hzc.symm,
                 hzw, hwa.symm, hwb.symm, hwc.symm,
                 ↓reduceIte, CommField.one_mul, CommField.zero_mul,
                 CommField.sub_zero, CommField.add_zero] at h0
      exact h0
    have hpair_neg : ∀ a b c d : Fin n,
        a ≠ b → a ≠ c → b ≠ c → d ≠ a → d ≠ b → d ≠ c →
        γSigned G γ d a c d + γSigned G γ b a c b = 0 := by
      intro a b c d hab hac hbc hda hdb hdc
      have h0 := δSigned_add_symm_zero G hK hcoc b d a c b d hdb.symm
      unfold δSigned at h0
      simp only [kronecker, hab, hbc.symm, hda.symm, hdb, hdb.symm, hdc.symm,
                 ↓reduceIte, CommField.one_mul, CommField.zero_mul,
                 CommField.sub_zero, CommField.zero_sub, CommField.add_zero] at h0
      rw [CommField.sub_eq_add_neg, CommField.neg_neg] at h0
      exact h0
    have hkill_self : ∀ a b c : Fin n, a ≠ b → a ≠ c → b ≠ c →
        γSigned G γ b a c b = 0 := by
      intro a b c hab hac hbc
      rcases hex5 a b c b with ⟨d, hda, hdb, hdc, _⟩
      rcases hex5 a b c d with ⟨z, hza, hzb, hzc, hzd⟩
      have hbd := hpair_neg a b c d hab hac hbc hda hdb hdc
      have hbz := hpair_neg a b c z hab hac hbc hza hzb hzc
      have hdz := hpair_neg a d c z hda.symm hac hdc hza hzd hzc
      have hd_eq : γSigned G γ d a c d = -(γSigned G γ b a c b) := eq_neg_of_add_eq_zero hbd
      have hz_eq : γSigned G γ z a c z = -(γSigned G γ b a c b) := eq_neg_of_add_eq_zero hbz
      rw [hd_eq, hz_eq] at hdz
      have hpos := congrArg (fun x => -x) hdz
      rw [CommField.neg_add, CommField.neg_neg, CommField.neg_zero] at hpos
      exact h2_kill _ hpos
    exact complete_residual_eq_zero G (by omega) hK hcoc hkill_four hkill_self
  · exact complete_weightNegTwo_exhaustion_charNeThree G (by omega) hK h3 hcoc

end CompleteExhaustion

/-! ### 2. Full 10-Dimensional `char(K) = 3` Symmetric 4-Form Anomaly on `K_4` -/

section CharThreeK4

variable {K : Type} [CharThree K]

/-- Computable Levi-Civita sign `ε(a, b, c, d) ∈ {-1, 0, 1}` on `Fin 4`. -/
def vol4Sign (a b c d : Fin 4) : Int :=
  if a = b ∨ a = c ∨ a = d ∨ b = c ∨ b = d ∨ c = d then 0
  else
    let inv :=
      (if a.1 > b.1 then 1 else 0) + (if a.1 > c.1 then 1 else 0) +
      (if a.1 > d.1 then 1 else 0) + (if b.1 > c.1 then 1 else 0) +
      (if b.1 > d.1 then 1 else 0) + (if c.1 > d.1 then 1 else 0)
    if inv % 2 = 0 then 1 else -1

/-- Cast `{-1, 0, 1}` into `K`. -/
def signToK (s : Int) : K :=
  if s = 1 then 1 else if s = -1 then -(1 : K) else 0

/-- Alternating 4-form `ε(a, b, c, d)` on `Fin 4` valued in `K`. -/
def vol4 (a b c d : Fin 4) : K := signToK (vol4Sign a b c d)

/-- `γ_S(v_u, e)_w = ∑_{c : Fin 4} ε(c, u, e.1, e.2) · S(c, w)` on `K_4`. -/
def sym4FormGamma (G : SimpleGraph 4) (S : Fin 4 → Fin 4 → K)
    (u : Fin 4) (e : Edge G) (w : Fin 4) : K :=
  finSum fun c : Fin 4 => vol4 (K := K) c u e.1.1 e.1.2 * S c w

/-- Associated `δ_S(e₁, e₂)_f = [v_{e₁.1}, γ_S(v_{e₁.2}, e₂)]_f - [v_{e₁.2}, γ_S(v_{e₁.1}, e₂)]_f`. -/
def sym4FormDelta (G : SimpleGraph 4) (S : Fin 4 → Fin 4 → K)
    (e₁ e₂ f : Edge G) : K :=
  (kronecker e₁.1.1 f.1.1 * sym4FormGamma G S e₁.1.2 e₂ f.1.2 -
   kronecker e₁.1.1 f.1.2 * sym4FormGamma G S e₁.1.2 e₂ f.1.1) -
  (kronecker e₁.1.2 f.1.1 * sym4FormGamma G S e₁.1.1 e₂ f.1.2 -
   kronecker e₁.1.2 f.1.2 * sym4FormGamma G S e₁.1.1 e₂ f.1.1)

private theorem vol4Sign_values : ∀ a b c d : Fin 4,
    vol4Sign a b c d = 0 ∨ vol4Sign a b c d = 1 ∨ vol4Sign a b c d = -1 := by
  decide

private theorem vol4Sign_swap34 : ∀ a b c d : Fin 4,
    vol4Sign a b d c = -(vol4Sign a b c d) := by
  decide

private theorem vol4Sign_cyclic : ∀ c x y z : Fin 4,
    vol4Sign c z x y = vol4Sign c x y z ∧
    vol4Sign c y x z = -(vol4Sign c x y z) := by
  decide

private theorem vol4_swap34 (a b c d : Fin 4) :
    vol4 (K := K) a b d c = -(vol4 (K := K) a b c d) := by
  unfold vol4 signToK
  rw [vol4Sign_swap34]
  rcases vol4Sign_values a b c d with h | h | h <;> rw [h]
  · simp [CommField.neg_zero]
  · simp
  · simp [CommField.neg_neg]

private theorem vol4_cyclic_sum_zero (c x y z : Fin 4) :
    vol4 (K := K) c z x y - vol4 (K := K) c y x z + vol4 (K := K) c x y z = 0 := by
  have ⟨h1, h2⟩ := vol4Sign_cyclic c x y z
  unfold vol4 signToK
  rw [h1, h2]
  rcases vol4Sign_values c x y z with h | h | h <;> rw [h]
  · simp [CommField.sub_zero, CommField.add_zero]
  · simp only [show (-1 : Int) ≠ 1 by decide, ↓reduceIte, CommField.sub_eq_add_neg]
    rw [CommField.neg_neg]
    exact CharThree.three_eq_zero (K := K)
  · simp only [show (-1 : Int) ≠ 1 by decide, show -(-1 : Int) = 1 by decide, ↓reduceIte,
               CommField.sub_eq_add_neg]
    rw [← CommField.neg_add, ← CommField.neg_add, CharThree.three_eq_zero (K := K), CommField.neg_zero]

private theorem finSum4_eq (f : Fin 4 → K) :
    finSum f = f 0 + f 1 + f 2 + f 3 := by
  change f 0 + (f 1 + (f 2 + (f 3 + 0))) = f 0 + f 1 + f 2 + f 3
  rw [CommField.add_zero, ← CommField.add_assoc, ← CommField.add_assoc]

private def k4Coeff (a b c d p q i j : Fin 4) : Int :=
  let δ (x y : Fin 4) : Int := if x = y then 1 else 0
  δ a p * vol4Sign i b c d * δ q j - δ a q * vol4Sign i b c d * δ p j -
  δ b p * vol4Sign i a c d * δ q j + δ b q * vol4Sign i a c d * δ p j

private theorem k4Coeff_self_symm : ∀ a b p q i j : Fin 4,
    a < b → p < q → i ≤ j →
    (if i = j then k4Coeff a b a b p q i i
     else k4Coeff a b a b p q i j + k4Coeff a b a b p q j i) = 0 := by
  decide

private theorem k4Coeff_anti_symm : ∀ a b c d p q i j : Fin 4,
    a < b → c < d → p < q → i ≤ j →
    (if i = j then k4Coeff a b c d p q i i + k4Coeff c d a b p q i i
     else (k4Coeff a b c d p q i j + k4Coeff c d a b p q i j) +
          (k4Coeff a b c d p q j i + k4Coeff c d a b p q j i)) = 0 := by
  decide

private theorem k4Coeff_values : ∀ a b c d p q i j : Fin 4,
    a < b → c < d → p < q →
    k4Coeff a b c d p q i j = 0 ∨ k4Coeff a b c d p q i j = 1 ∨ k4Coeff a b c d p q i j = -1 := by
  decide

private theorem fin4_cases (p : Fin 4) : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 := by
  rcases p with ⟨v, hv⟩
  match v with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr (Or.inl rfl)
  | 2 => exact Or.inr (Or.inr (Or.inl rfl))
  | 3 => exact Or.inr (Or.inr (Or.inr rfl))

private theorem finSum4_pair_support (p q : Fin 4) (hpq : p ≠ q)
    (g : Fin 4 → K) (hg : ∀ j : Fin 4, j ≠ p → j ≠ q → g j = 0) :
    finSum g = g p + g q := by
  rw [finSum4_eq]
  rcases fin4_cases p with rfl | rfl | rfl | rfl <;>
  rcases fin4_cases q with rfl | rfl | rfl | rfl
  all_goals first
    | exact absurd rfl hpq
    | (try rw [hg 0 (by decide) (by decide)];
       try rw [hg 1 (by decide) (by decide)];
       try rw [hg 2 (by decide) (by decide)];
       try rw [hg 3 (by decide) (by decide)];
       simp only [CommField.add_zero, CommField.zero_add];
       try exact CommField.add_comm _ _)

private theorem sym4FormDelta_expand (G : SimpleGraph 4) (S : Fin 4 → Fin 4 → K)
    (e₁ e₂ f : Edge G) :
    sym4FormDelta G S e₁ e₂ f =
    finSum fun i : Fin 4 =>
      finSum fun j : Fin 4 =>
        signToK (K := K) (k4Coeff e₁.1.1 e₁.1.2 e₂.1.1 e₂.1.2 f.1.1 f.1.2 i j) * S i j := by
  rcases e₁ with ⟨⟨a, b⟩, hab_e⟩
  rcases e₂ with ⟨⟨c, d⟩, hcd_e⟩
  rcases f with ⟨⟨p, q⟩, hpq_e⟩
  have hpq : p ≠ q := Fin.ne_of_lt hpq_e.1
  have hab : a ≠ b := Fin.ne_of_lt hab_e.1
  have hterm : ∀ i : Fin 4,
      (kronecker a p * (vol4 (K := K) i b c d * S i q) -
       kronecker a q * (vol4 (K := K) i b c d * S i p)) -
      (kronecker b p * (vol4 (K := K) i a c d * S i q) -
       kronecker b q * (vol4 (K := K) i a c d * S i p)) =
      finSum fun j : Fin 4 => signToK (K := K) (k4Coeff a b c d p q i j) * S i j := by
    intro i
    rw [finSum4_pair_support p q hpq]
    · have hjp : signToK (K := K) (k4Coeff a b c d p q i p) =
          -(kronecker a q * vol4 (K := K) i b c d) + kronecker b q * vol4 (K := K) i a c d := by
        unfold k4Coeff
        simp only [hpq.symm, ↓reduceIte, Int.mul_zero, Int.mul_one, Int.zero_sub, Int.sub_zero]
        by_cases haq : a = q
        · subst haq
          simp only [kronecker, hab.symm, ↓reduceIte, Int.one_mul, Int.zero_mul, Int.add_zero,
                     CommField.one_mul, CommField.zero_mul, CommField.add_zero]
          unfold vol4 signToK
          rcases vol4Sign_values i b c d with h | h | h <;> rw [h] <;> simp [CommField.neg_zero, CommField.neg_neg]
        · by_cases hbq : b = q
          · subst hbq
            simp only [kronecker, haq, ↓reduceIte, Int.one_mul, Int.zero_mul, Int.zero_add,
                       Int.neg_zero, CommField.one_mul, CommField.zero_mul, CommField.neg_zero,
                       CommField.zero_add]
            rfl
          · simp only [kronecker, haq, hbq, ↓reduceIte, Int.zero_mul, Int.neg_zero, Int.add_zero,
                       CommField.zero_mul, CommField.neg_zero, CommField.add_zero]
            rfl
      have hjq : signToK (K := K) (k4Coeff a b c d p q i q) =
          kronecker a p * vol4 (K := K) i b c d - kronecker b p * vol4 (K := K) i a c d := by
        unfold k4Coeff
        simp only [hpq, ↓reduceIte, Int.mul_zero, Int.mul_one, Int.sub_zero, Int.add_zero]
        by_cases hap : a = p
        · subst hap
          simp only [kronecker, hab.symm, ↓reduceIte, Int.one_mul, Int.zero_mul, Int.sub_zero,
                     CommField.one_mul, CommField.zero_mul, CommField.sub_zero]
          rfl
        · by_cases hbp : b = p
          · subst hbp
            simp only [kronecker, hap, ↓reduceIte, Int.one_mul, Int.zero_mul, Int.zero_sub,
                       CommField.one_mul, CommField.zero_mul, CommField.zero_sub]
            unfold vol4 signToK
            rcases vol4Sign_values i a c d with h | h | h <;> rw [h] <;> simp [CommField.neg_zero, CommField.neg_neg]
          · simp only [kronecker, hap, hbp, ↓reduceIte, Int.zero_mul, Int.sub_zero,
                       CommField.zero_mul, CommField.sub_zero]
            rfl
      rw [hjp, hjq]
      simp only [CommField.right_distrib, CommField.sub_eq_add_neg, CommField.neg_mul,
                 CommField.mul_assoc, CommField.neg_add, CommField.neg_neg]
      rw [CommField.add_comm (-(kronecker a q * (vol4 i b c d * S i p)) + _)]
      exact CommField.add_add_add_comm _ _ _ _
    · intro j hjp hjq
      unfold k4Coeff
      simp only [hjp.symm, hjq.symm, ↓reduceIte, Int.mul_zero, Int.sub_zero, Int.add_zero]
      change signToK (K := K) 0 * S i j = 0
      unfold signToK; simp [CommField.zero_mul]
  unfold sym4FormDelta sym4FormGamma
  rw [← finSum_mul_left, ← finSum_mul_left, ← finSum_mul_left, ← finSum_mul_left,
      ← finSum_sub, ← finSum_sub, ← finSum_sub]
  apply finSum_congr; intro i
  exact hterm i

private theorem signToK_pair_zero_of_sum_zero {s₁ s₂ : Int}
    (h1 : s₁ = 0 ∨ s₁ = 1 ∨ s₁ = -1) (h2 : s₂ = 0 ∨ s₂ = 1 ∨ s₂ = -1) (hsum : s₁ + s₂ = 0) :
    signToK (K := K) s₁ + signToK (K := K) s₂ = 0 := by
  rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;>
  try (exfalso; omega)
  · unfold signToK; simp [CommField.add_zero]
  · unfold signToK; simp [CommField.add_neg_cancel]
  · unfold signToK; simp [CommField.neg_add_cancel]

private theorem signToK_quad_zero_of_sum_zero {s₁ s₂ s₃ s₄ : Int}
    (h1 : s₁ = 0 ∨ s₁ = 1 ∨ s₁ = -1) (h2 : s₂ = 0 ∨ s₂ = 1 ∨ s₂ = -1)
    (h3 : s₃ = 0 ∨ s₃ = 1 ∨ s₃ = -1) (h4 : s₄ = 0 ∨ s₄ = 1 ∨ s₄ = -1)
    (hsum : (s₁ + s₂) + (s₃ + s₄) = 0) :
    (signToK (K := K) s₁ + signToK (K := K) s₂) +
    (signToK (K := K) s₃ + signToK (K := K) s₄) = 0 := by
  have h11 : (1 : K) + -(1 : K) = 0 := CommField.add_neg_cancel 1
  have hm11 : -(1 : K) + 1 = 0 := CommField.neg_add_cancel 1
  have h2m2 : ((1 : K) + 1) + (-(1 : K) + -(1 : K)) = 0 := by
    rw [CommField.add_add_add_comm, h11, CommField.add_zero]
  have hm22 : (-(1 : K) + -(1 : K)) + ((1 : K) + 1) = 0 := by
    rw [CommField.add_add_add_comm, hm11, CommField.add_zero]
  rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;>
  rcases h3 with rfl | rfl | rfl <;> rcases h4 with rfl | rfl | rfl <;>
  try (exfalso; omega)
  all_goals unfold signToK
  all_goals simp only [show (0 : Int) ≠ 1 by decide, show (0 : Int) ≠ -1 by decide,
                       show (-1 : Int) ≠ 1 by decide, ↓reduceIte,
                       CommField.add_zero, CommField.zero_add, h11, hm11, h2m2, hm22]

private theorem finSum4_symm_zero {S : Fin 4 → Fin 4 → K} (hS : ∀ i j, S i j = S j i)
    (c : Fin 4 → Fin 4 → K)
    (hdiag : ∀ i : Fin 4, c i i = 0)
    (hoff : ∀ i j : Fin 4, i < j → c i j + c j i = 0) :
    (finSum fun i : Fin 4 => finSum fun j : Fin 4 => c i j * S i j) = 0 := by
  have hpair : ∀ i j : Fin 4, i < j → c i j * S i j + c j i * S j i = 0 := by
    intro i j hij
    rw [hS j i, ← CommField.right_distrib, hoff i j hij, CommField.zero_mul]
  have hd : ∀ i : Fin 4, c i i * S i i = 0 := by
    intro i; rw [hdiag i, CommField.zero_mul]
  simp only [finSum4_eq, hd, CommField.add_zero, CommField.zero_add]
  have p01 := hpair 0 1 (by decide)
  have p02 := hpair 0 2 (by decide)
  have p03 := hpair 0 3 (by decide)
  have p12 := hpair 1 2 (by decide)
  have p13 := hpair 1 3 (by decide)
  have p23 := hpair 2 3 (by decide)
  have hgrp : ∀ a01 a02 a03 a10 a12 a13 a20 a21 a23 a30 a31 a32 : K,
      ((a01 + a02 + a03) + (a10 + a12 + a13) + (a20 + a21 + a23) + (a30 + a31 + a32)) =
      (a01 + a10) + (a02 + a20) + (a03 + a30) + (a12 + a21) + (a13 + a31) + (a23 + a32) := by
    intro a01 a02 a03 a10 a12 a13 a20 a21 a23 a30 a31 a32
    calc ((a01 + a02 + a03) + (a10 + a12 + a13) + (a20 + a21 + a23) + (a30 + a31 + a32))
        = (a01 + a10) + ((a02 + a03) + (a12 + a13)) + ((a20 + a21 + a23) + (a30 + a31 + a32)) := by
            rw [CommField.add_assoc (a01 + a02 + a03 + _)]
            congr 1
            rw [CommField.add_assoc a01 a02 a03, CommField.add_assoc a10 a12 a13]
            exact CommField.add_add_add_comm a01 (a02 + a03) a10 (a12 + a13)
      _ = (a01 + a10) + (((a02 + a20) + (a03 + a30)) + ((a12 + a21) + (a13 + a31)) + (a23 + a32)) := by
            rw [CommField.add_assoc (a01 + a10)]
            congr 1
            have hstep1 : ((a02 + a03) + (a12 + a13)) + ((a20 + a21 + a23) + (a30 + a31 + a32)) =
                ((a02 + a03) + (a20 + a30)) + ((a12 + a13) + (a21 + a31)) + (a23 + a32) := by
              have h23 : (a20 + a21 + a23) + (a30 + a31 + a32) =
                  ((a20 + a30) + (a21 + a31)) + (a23 + a32) := by
                rw [CommField.add_add_add_comm (a20 + a21) a23 (a30 + a31) a32]
                congr 1
                exact CommField.add_add_add_comm a20 a21 a30 a31
              rw [h23, ← CommField.add_assoc]
              congr 1
              exact CommField.add_add_add_comm (a02 + a03) (a12 + a13) (a20 + a30) (a21 + a31)
            rw [hstep1]
            congr 1; congr 1
            · exact CommField.add_add_add_comm a02 a03 a20 a30
            · exact CommField.add_add_add_comm a12 a13 a21 a31
      _ = (a01 + a10) + (a02 + a20) + (a03 + a30) + (a12 + a21) + (a13 + a31) + (a23 + a32) := by
            simp only [CommField.add_assoc]
  rw [hgrp, p01, p02, p03, p12, p13, p23]
  simp only [CommField.add_zero]

/-- **Theorem (Full 10-Dimensional `char(K) = 3` Symmetric 4-Form Anomaly on `K_4`):**
Over every field `K` with `[CharThree K]`, for `G = K_4` and every symmetric `4 × 4`
matrix `S : Fin 4 → Fin 4 → K`, `(sym4FormGamma G S, sym4FormDelta G S)` is an exact
weight-`-2` CE 2-cocycle. -/
theorem charThree_K4_sym4Form_weightNegTwo_isCocycle
    (G : SimpleGraph 4) (hK : ∀ u v : Fin 4, u ≠ v → G.adj u v)
    {S : Fin 4 → Fin 4 → K} (hS : ∀ i j : Fin 4, S i j = S j i) :
    WeightNegTwoCocycleEq G (sym4FormGamma G S) (sym4FormDelta G S) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e f
    rw [sym4FormDelta_expand]
    apply finSum4_symm_zero hS
    · intro i
      have h0 := k4Coeff_self_symm e.1.1 e.1.2 f.1.1 f.1.2 i i e.2.1 f.2.1 (Nat.le_refl _)
      simp only [↓reduceIte] at h0
      rw [h0]; unfold signToK; simp
    · intro i j hij
      have h0 := k4Coeff_self_symm e.1.1 e.1.2 f.1.1 f.1.2 i j e.2.1 f.2.1 (Nat.le_of_lt hij)
      have hne : i ≠ j := Fin.ne_of_lt hij
      simp only [hne, ↓reduceIte] at h0
      exact signToK_pair_zero_of_sum_zero
        (k4Coeff_values e.1.1 e.1.2 e.1.1 e.1.2 f.1.1 f.1.2 i j e.2.1 e.2.1 f.2.1)
        (k4Coeff_values e.1.1 e.1.2 e.1.1 e.1.2 f.1.1 f.1.2 j i e.2.1 e.2.1 f.2.1) h0
  · intro e₁ e₂ f
    have hsum : sym4FormDelta G S e₁ e₂ f + sym4FormDelta G S e₂ e₁ f = 0 := by
      rw [sym4FormDelta_expand, sym4FormDelta_expand, ← finSum_add]
      have hcomb : (finSum fun i : Fin 4 =>
          (finSum fun j : Fin 4 => signToK (K := K) (k4Coeff e₁.1.1 e₁.1.2 e₂.1.1 e₂.1.2 f.1.1 f.1.2 i j) * S i j) +
          (finSum fun j : Fin 4 => signToK (K := K) (k4Coeff e₂.1.1 e₂.1.2 e₁.1.1 e₁.1.2 f.1.1 f.1.2 i j) * S i j)) =
          finSum fun i : Fin 4 => finSum fun j : Fin 4 =>
            (signToK (K := K) (k4Coeff e₁.1.1 e₁.1.2 e₂.1.1 e₂.1.2 f.1.1 f.1.2 i j) +
             signToK (K := K) (k4Coeff e₂.1.1 e₂.1.2 e₁.1.1 e₁.1.2 f.1.1 f.1.2 i j)) * S i j := by
        apply finSum_congr; intro i
        rw [← finSum_add]
        apply finSum_congr; intro j
        exact (CommField.right_distrib _ _ _).symm
      rw [hcomb]
      apply finSum4_symm_zero hS
      · intro i
        have h0 := k4Coeff_anti_symm e₁.1.1 e₁.1.2 e₂.1.1 e₂.1.2 f.1.1 f.1.2 i i
          e₁.2.1 e₂.2.1 f.2.1 (Nat.le_refl _)
        simp only [↓reduceIte] at h0
        exact signToK_pair_zero_of_sum_zero
          (k4Coeff_values e₁.1.1 e₁.1.2 e₂.1.1 e₂.1.2 f.1.1 f.1.2 i i e₁.2.1 e₂.2.1 f.2.1)
          (k4Coeff_values e₂.1.1 e₂.1.2 e₁.1.1 e₁.1.2 f.1.1 f.1.2 i i e₂.2.1 e₁.2.1 f.2.1) h0
      · intro i j hij
        have h0 := k4Coeff_anti_symm e₁.1.1 e₁.1.2 e₂.1.1 e₂.1.2 f.1.1 f.1.2 i j
          e₁.2.1 e₂.2.1 f.2.1 (Nat.le_of_lt hij)
        have hne : i ≠ j := Fin.ne_of_lt hij
        simp only [hne, ↓reduceIte] at h0
        exact signToK_quad_zero_of_sum_zero
          (k4Coeff_values e₁.1.1 e₁.1.2 e₂.1.1 e₂.1.2 f.1.1 f.1.2 i j e₁.2.1 e₂.2.1 f.2.1)
          (k4Coeff_values e₂.1.1 e₂.1.2 e₁.1.1 e₁.1.2 f.1.1 f.1.2 i j e₂.2.1 e₁.2.1 f.2.1)
          (k4Coeff_values e₁.1.1 e₁.1.2 e₂.1.1 e₂.1.2 f.1.1 f.1.2 j i e₁.2.1 e₂.2.1 f.2.1)
          (k4Coeff_values e₂.1.1 e₂.1.2 e₁.1.1 e₁.1.2 f.1.1 f.1.2 j i e₂.2.1 e₁.2.1 f.2.1) h0
    rw [CommField.add_comm] at hsum
    exact eq_neg_of_add_eq_zero hsum
  · intro w x y z
    have hbr : ∀ u p q : Fin 4,
        (if h : p < q ∧ G.adj p q then sym4FormGamma G S u ⟨(p, q), h⟩ w
         else if h' : q < p ∧ G.adj q p then -(sym4FormGamma G S u ⟨(q, p), h'⟩ w) else 0) =
        finSum fun c : Fin 4 => vol4 (K := K) c u p q * S c w := by
      intro u p q
      by_cases hlt : p < q
      · have hadj := hK p q (Fin.ne_of_lt hlt)
        rw [dite_pos_and ⟨hlt, hadj⟩]; rfl
      · by_cases hgt : q < p
        · have hadj := hK q p (Fin.ne_of_lt hgt)
          have hnot1 : ¬ (p < q ∧ G.adj p q) := fun ⟨h, _⟩ => hlt h
          rw [dite_neg_and hnot1, dite_pos_and ⟨hgt, hadj⟩]
          unfold sym4FormGamma
          rw [← finSum_neg]
          apply finSum_congr; intro c
          change -(vol4 (K := K) c u q p * S c w) = vol4 (K := K) c u p q * S c w
          rw [vol4_swap34 c u p q, CommField.neg_mul, CommField.neg_neg]
        · have heq : p = q := Fin.ext (Nat.le_antisymm (Nat.le_of_not_lt hgt) (Nat.le_of_not_lt hlt))
          subst heq
          have hnot : ¬ (p < p ∧ G.adj p p) := fun ⟨h, _⟩ => Nat.lt_irrefl _ h
          rw [dite_neg_and hnot, dite_neg_and hnot]
          symm
          rw [← finSum_zero (n := 4)]
          apply finSum_congr; intro c
          have hv0 : vol4 (K := K) c u p p = 0 := by
            unfold vol4 vol4Sign signToK; simp
          rw [hv0, CommField.zero_mul]
    rw [hbr z x y, hbr y x z, hbr x y z, ← finSum_sub, ← finSum_add, ← finSum_zero (n := 4)]
    apply finSum_congr; intro c
    rw [← CommField.sub_mul, ← CommField.right_distrib, vol4_cyclic_sum_zero, CommField.zero_mul]
  · intro a b e f
    by_cases hlt : a < b
    · have hadj := hK a b (Fin.ne_of_lt hlt)
      rw [dite_pos_and ⟨hlt, hadj⟩]; rfl
    · by_cases hgt : b < a
      · have hadj := hK b a (Fin.ne_of_lt hgt)
        have hnot1 : ¬ (a < b ∧ G.adj a b) := fun ⟨h, _⟩ => hlt h
        rw [dite_neg_and hnot1, dite_pos_and ⟨hgt, hadj⟩]
        unfold sym4FormDelta
        exact (CommField.neg_sub _ _).symm
      · have heq : a = b := Fin.ext (Nat.le_antisymm (Nat.le_of_not_lt hgt) (Nat.le_of_not_lt hlt))
        subst heq
        have hnot : ¬ (a < a ∧ G.adj a a) := fun ⟨h, _⟩ => Nat.lt_irrefl _ h
        rw [dite_neg_and hnot, dite_neg_and hnot]
        exact CommField.sub_self _

end CharThreeK4

/-! ### 3. Generalized Characteristic-2 Leaf-Cherry Anomaly (`[CharTwo K]`) -/

section CharTwoGenLeafCherry

variable {n : Nat} (G : SimpleGraph n) {K : Type} [CharTwo K]

/-- Generalized leaf-cherry `γ` in `char(K) = 2`: for any leaf `w₀` with unique neighbor `v`
and any two distinct non-adjacent neighbors `a, b ∈ N_G(v)`,
`γ(v_a, e_{vb}) = v_{w₀}` and `γ(v_b, e_{va}) = v_{w₀}` (all other entries `0`). -/
def genLeafCherryGamma {w₀ v a b : Fin n} (hva : G.adj v a) (hvb : G.adj v b)
    (x : Fin n) (e : Edge G) (w : Fin n) : K :=
  if (x = a ∧ e = mkEdge G hvb) ∨ (x = b ∧ e = mkEdge G hva) then kronecker w w₀ else 0

/-- Generalized leaf-cherry `δ` in `char(K) = 2`:
`δ(e_{va}, e_{vb}) = δ(e_{vb}, e_{va}) = e_{vw₀}` (all other entries `0`). -/
def genLeafCherryDelta {w₀ v a b : Fin n} (hwv : G.adj w₀ v)
    (hva : G.adj v a) (hvb : G.adj v b)
    (e₁ e₂ f : Edge G) : K :=
  if ((e₁ = mkEdge G hva ∧ e₂ = mkEdge G hvb) ∨ (e₁ = mkEdge G hvb ∧ e₂ = mkEdge G hva)) ∧
     f = mkEdge G hwv then 1 else 0

/-- **Theorem (Generalized Characteristic-2 Leaf-Cherry Anomaly):**
Over every field `K` with `[CharTwo K]`, for any graph `G`, any leaf `w₀` with unique
neighbor `v` (`N_G(w₀) = {v}`), and any two distinct non-adjacent neighbors `a, b ∈ N_G(v)`,
`(genLeafCherryGamma, genLeafCherryDelta)` is an exact weight-`-2` CE 2-cocycle.
On the star `S_r = K_{1, r}`, varying the target leaf `w₀` (`r` choices) and unordered pair
`{a, b}` (`C(r, 2)` choices) produces all `r · C(r, 2)` modular cocycles. -/
theorem charTwo_genLeafCherry_weightNegTwo_isCocycle
    {w₀ v a b : Fin n}
    (hwv : G.adj w₀ v) (hleaf : ∀ x : Fin n, G.adj w₀ x → x = v)
    (hva : G.adj v a) (hvb : G.adj v b)
    (hab_ne : a ≠ b) (_hab_non : ¬ G.adj a b) :
    WeightNegTwoCocycleEq G
      (genLeafCherryGamma G (K := K) (w₀ := w₀) hva hvb)
      (genLeafCherryDelta G (K := K) hwv hva hvb) := by
  have hneg_eq : ∀ x : K, -x = x := by
    intro x
    have h1 : x + x = 0 := by
      have hm : ((1 : K) + 1) * x = 0 := by rw [CharTwo.two_eq_zero (K := K), CommField.zero_mul]
      rw [CommField.right_distrib, CommField.one_mul] at hm; exact hm
    exact (eq_neg_of_add_eq_zero h1).symm
  have hsub_eq : ∀ x y : K, x - y = x + y := by
    intro x y; rw [CommField.sub_eq_add_neg, hneg_eq]
  have hmk_eq : ∀ (p q : Fin n) (hpq : G.adj p q) (ed : Edge G),
      ed = mkEdge G hpq ↔ (ed.1.1 = p ∧ ed.1.2 = q) ∨ (ed.1.1 = q ∧ ed.1.2 = p) := by
    intro p q hpq ed
    unfold mkEdge
    by_cases hlt : p < q
    · simp only [hlt, ↓reduceDIte]
      constructor
      · intro h; subst h; exact Or.inl ⟨rfl, rfl⟩
      · intro h; rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Subtype.ext (Prod.ext h1 h2)
        · exfalso; have := ed.2.1; rw [h1, h2] at this; exact Nat.lt_asymm hlt this
    · simp only [hlt, ↓reduceDIte]
      have hgt : q < p := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Fin.val_ne_of_ne (G.ne_of_adj hpq)).symm
      constructor
      · intro h; subst h; exact Or.inr ⟨rfl, rfl⟩
      · intro h; rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exfalso; have := ed.2.1; rw [h1, h2] at this; exact Nat.lt_asymm hgt this
        · exact Subtype.ext (Prod.ext h1 h2)
  let e_wv := mkEdge G hwv
  let e_va := mkEdge G hva
  let e_vb := mkEdge G hvb
  have hwv_ne : w₀ ≠ v := G.ne_of_adj hwv
  have hva_ne : v ≠ a := G.ne_of_adj hva
  have hvb_ne : v ≠ b := G.ne_of_adj hvb
  have he_ne : e_va ≠ e_vb := by
    intro heq
    have hm := (hmk_eq v b hvb e_va).mp heq
    have h1 := (hmk_eq v a hva e_va).mp rfl
    rcases h1 with ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩ <;> rcases hm with ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩
    · exact hab_ne (ha2.symm.trans hb2)
    · exact hvb_ne (ha1.symm.trans hb1)
    · exact hva_ne (hb1.symm.trans ha1)
    · exact hab_ne (ha1.symm.trans hb1)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e f; unfold genLeafCherryDelta
    have hnot : ¬ (((e = e_va ∧ e = e_vb) ∨ (e = e_vb ∧ e = e_va)) ∧ f = e_wv) := by
      intro h; rcases h with ⟨⟨h1, h2⟩ | ⟨h1, h2⟩, _⟩
      · exact he_ne (h1.symm.trans h2)
      · exact he_ne (h2.symm.trans h1)
    simp only [e_va, e_vb, e_wv] at hnot
    simp only [hnot, ↓reduceIte]
  · intro e₁ e₂ f; rw [hneg_eq]; unfold genLeafCherryDelta
    by_cases h1 : ((e₁ = e_va ∧ e₂ = e_vb) ∨ (e₁ = e_vb ∧ e₂ = e_va)) ∧ f = e_wv
    · have h2 : ((e₂ = e_va ∧ e₁ = e_vb) ∨ (e₂ = e_vb ∧ e₁ = e_va)) ∧ f = e_wv := by
        rcases h1 with ⟨⟨p, q⟩ | ⟨p, q⟩, hf⟩
        · exact ⟨Or.inr ⟨q, p⟩, hf⟩
        · exact ⟨Or.inl ⟨q, p⟩, hf⟩
      simp only [e_va, e_vb, e_wv] at h1 h2; simp only [h1, h2]
    · have h2 : ¬ (((e₂ = e_va ∧ e₁ = e_vb) ∨ (e₂ = e_vb ∧ e₁ = e_va)) ∧ f = e_wv) := by
        intro hm; apply h1
        rcases hm with ⟨⟨p, q⟩ | ⟨p, q⟩, hf⟩
        · exact ⟨Or.inr ⟨q, p⟩, hf⟩
        · exact ⟨Or.inl ⟨q, p⟩, hf⟩
      simp only [e_va, e_vb, e_wv] at h1 h2; simp only [h1, h2]
  · intro w x y z
    by_cases hw : w = w₀
    · subst hw
      have hbr_lc : ∀ p q r : Fin n,
          (if h : q < r ∧ G.adj q r then genLeafCherryGamma G (K := K) (w₀ := w) hva hvb p ⟨(q, r), h⟩ w
           else if h' : r < q ∧ G.adj r q then -(genLeafCherryGamma G (K := K) (w₀ := w) hva hvb p ⟨(r, q), h'⟩ w) else 0) =
          if (p = a ∧ ((q = v ∧ r = b) ∨ (q = b ∧ r = v))) ∨
             (p = b ∧ ((q = v ∧ r = a) ∨ (q = a ∧ r = v))) then (1 : K) else 0 := by
        intro p q r
        by_cases h1 : q < r ∧ G.adj q r
        · rw [dite_pos_and h1]; unfold genLeafCherryGamma
          have hm1 := hmk_eq v b hvb ⟨(q, r), h1⟩
          have hm2 := hmk_eq v a hva ⟨(q, r), h1⟩
          simp only [kronecker, ↓reduceIte, hm1, hm2]
        · by_cases h2 : r < q ∧ G.adj r q
          · rw [dite_neg_and h1, dite_pos_and h2, hneg_eq]; unfold genLeafCherryGamma
            have hm1 := hmk_eq v b hvb ⟨(r, q), h2⟩
            have hm2 := hmk_eq v a hva ⟨(r, q), h2⟩
            simp only [kronecker, ↓reduceIte, hm1, hm2]
            by_cases hc' : (p = a ∧ ((q = v ∧ r = b) ∨ (q = b ∧ r = v))) ∨
                           (p = b ∧ ((q = v ∧ r = a) ∨ (q = a ∧ r = v)))
            · have hc'' : (p = a ∧ ((r = v ∧ q = b) ∨ (r = b ∧ q = v))) ∨
                          (p = b ∧ ((r = v ∧ q = a) ∨ (r = a ∧ q = v))) := by
                rcases hc' with ⟨hp, ⟨h1', h2'⟩ | ⟨h1', h2'⟩⟩ | ⟨hp, ⟨h1', h2'⟩ | ⟨h1', h2'⟩⟩
                · exact Or.inl ⟨hp, Or.inr ⟨h2', h1'⟩⟩
                · exact Or.inl ⟨hp, Or.inl ⟨h2', h1'⟩⟩
                · exact Or.inr ⟨hp, Or.inr ⟨h2', h1'⟩⟩
                · exact Or.inr ⟨hp, Or.inl ⟨h2', h1'⟩⟩
              simp [hc', hc'']
            · have hc'' : ¬ ((p = a ∧ ((r = v ∧ q = b) ∨ (r = b ∧ q = v))) ∨
                             (p = b ∧ ((r = v ∧ q = a) ∨ (r = a ∧ q = v)))) := by
                intro hm; apply hc'
                rcases hm with ⟨hp, ⟨h1', h2'⟩ | ⟨h1', h2'⟩⟩ | ⟨hp, ⟨h1', h2'⟩ | ⟨h1', h2'⟩⟩
                · exact Or.inl ⟨hp, Or.inr ⟨h2', h1'⟩⟩
                · exact Or.inl ⟨hp, Or.inl ⟨h2', h1'⟩⟩
                · exact Or.inr ⟨hp, Or.inr ⟨h2', h1'⟩⟩
                · exact Or.inr ⟨hp, Or.inl ⟨h2', h1'⟩⟩
              simp [hc', hc'']
          · have hnot_adj : ¬ G.adj q r := by
              intro hadj; have hne := G.ne_of_adj hadj
              by_cases hlt : q < r
              · exact h1 ⟨hlt, hadj⟩
              · exact h2 ⟨Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Fin.val_ne_of_ne hne).symm, G.symm hadj⟩
            have hnot_cond : ¬ ((p = a ∧ ((q = v ∧ r = b) ∨ (q = b ∧ r = v))) ∨
                                (p = b ∧ ((q = v ∧ r = a) ∨ (q = a ∧ r = v)))) := by
              intro h; rcases h with ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
              · exact hnot_adj hvb
              · exact hnot_adj (G.symm hvb)
              · exact hnot_adj hva
              · exact hnot_adj (G.symm hva)
            rw [dite_neg_and h1, dite_neg_and h2]
            simp only [hnot_cond, ↓reduceIte]
      rw [hbr_lc z x y, hbr_lc y x z, hbr_lc x y z, hsub_eq]
      have hsplit : ∀ p : Fin n, p = v ∨ p = a ∨ p = b ∨ (p ≠ v ∧ p ≠ a ∧ p ≠ b) := by
        intro p
        by_cases h1 : p = v; · exact Or.inl h1
        by_cases h2 : p = a; · exact Or.inr (Or.inl h2)
        by_cases h3 : p = b; · exact Or.inr (Or.inr (Or.inl h3))
        exact Or.inr (Or.inr (Or.inr ⟨h1, h2, h3⟩))
      rcases hsplit x with rfl | rfl | rfl | ⟨x1, x2, x3⟩
      · rcases hsplit y with rfl | rfl | rfl | ⟨_, _, _⟩ <;>
        rcases hsplit z with rfl | rfl | rfl | ⟨_, _, _⟩ <;>
        simp [*, hva_ne.symm, hvb_ne.symm, hab_ne.symm, CharTwo.two_eq_zero, CommField.add_zero]
      · rcases hsplit y with rfl | rfl | rfl | ⟨_, _, _⟩ <;>
        rcases hsplit z with rfl | rfl | rfl | ⟨_, _, _⟩ <;>
        simp [*, hva_ne.symm, hvb_ne.symm, hab_ne.symm, CharTwo.two_eq_zero, CommField.add_zero, CommField.zero_add]
      · rcases hsplit y with rfl | rfl | rfl | ⟨_, _, _⟩ <;>
        rcases hsplit z with rfl | rfl | rfl | ⟨_, _, _⟩ <;>
        simp [*, hva_ne.symm, hvb_ne.symm, hab_ne.symm, CharTwo.two_eq_zero, CommField.add_zero, CommField.zero_add]
      · simp [x1, x2, x3, CommField.add_zero]
    · have h0 : ∀ p q r : Fin n,
          (if h : q < r ∧ G.adj q r then genLeafCherryGamma G (K := K) (w₀ := w₀) hva hvb p ⟨(q, r), h⟩ w
           else if h' : r < q ∧ G.adj r q then -(genLeafCherryGamma G (K := K) (w₀ := w₀) hva hvb p ⟨(r, q), h'⟩ w) else 0) = 0 := by
        intro p q r
        have hg0 : ∀ ed : Edge G, genLeafCherryGamma G (K := K) (w₀ := w₀) hva hvb p ed w = 0 := by
          intro ed; unfold genLeafCherryGamma
          split
          · simp only [kronecker, hw, ↓reduceIte]
          · rfl
        split
        · exact hg0 _
        · split
          · rw [hg0 _, CommField.neg_zero]
          · rfl
      rw [h0 z x y, h0 y x z, h0 x y z, CommField.sub_zero, CommField.add_zero]
  · intro x y e f
    have hleaf_br : ∀ p : Fin n,
        kronecker (K := K) p f.1.1 * kronecker (K := K) f.1.2 w₀ -
        kronecker (K := K) p f.1.2 * kronecker (K := K) f.1.1 w₀ =
        if p = v ∧ f = e_wv then 1 else 0 := by
      intro p
      rw [hsub_eq]
      by_cases hcond : p = v ∧ f = e_wv
      · rcases hcond with ⟨hp, hfe⟩
        have hf_ends := (hmk_eq w₀ v hwv f).mp hfe
        have hrhs_1 : (if p = v ∧ f = e_wv then (1 : K) else 0) = 1 := by simp [hp, hfe]
        rw [hrhs_1, hp]
        rcases hf_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · simp only [h1, h2, kronecker, hwv_ne.symm, ↓reduceIte,
            CommField.zero_mul, CommField.one_mul, CommField.zero_add]
        · simp only [h1, h2, kronecker, hwv_ne.symm, ↓reduceIte,
            CommField.zero_mul, CommField.one_mul, CommField.add_zero]
      · simp only [hcond, ↓reduceIte]
        have ht1 : kronecker (K := K) p f.1.1 * kronecker (K := K) f.1.2 w₀ = 0 := by
          by_cases h1 : p = f.1.1
          · by_cases h2 : f.1.2 = w₀
            · exfalso
              have hpv : p = v := hleaf p (by rw [h1, ← h2]; exact G.symm f.2.2)
              have hfe : f = e_wv := (hmk_eq w₀ v hwv f).mpr (Or.inr ⟨h1.symm.trans hpv, h2⟩)
              exact hcond ⟨hpv, hfe⟩
            · simp only [kronecker, h2, ↓reduceIte, CommField.mul_zero]
          · simp only [kronecker, h1, ↓reduceIte, CommField.zero_mul]
        have ht2 : kronecker (K := K) p f.1.2 * kronecker (K := K) f.1.1 w₀ = 0 := by
          by_cases h1 : p = f.1.2
          · by_cases h2 : f.1.1 = w₀
            · exfalso
              have hpv : p = v := hleaf p (by rw [h1, ← h2]; exact f.2.2)
              have hfe : f = e_wv := (hmk_eq w₀ v hwv f).mpr (Or.inl ⟨h2, h1.symm.trans hpv⟩)
              exact hcond ⟨hpv, hfe⟩
            · simp only [kronecker, h2, ↓reduceIte, CommField.mul_zero]
          · simp only [kronecker, h1, ↓reduceIte, CommField.zero_mul]
        rw [ht1, ht2, CommField.add_zero]
    have hterm : ∀ p q : Fin n,
        kronecker (K := K) p f.1.1 * genLeafCherryGamma G (w₀ := w₀) hva hvb q e f.1.2 -
        kronecker (K := K) p f.1.2 * genLeafCherryGamma G (w₀ := w₀) hva hvb q e f.1.1 =
        if ((q = a ∧ e = e_vb) ∨ (q = b ∧ e = e_va)) ∧ (p = v ∧ f = e_wv) then 1 else 0 := by
      intro p q; unfold genLeafCherryGamma
      change kronecker p f.1.1 * (if (q = a ∧ e = e_vb) ∨ (q = b ∧ e = e_va) then kronecker f.1.2 w₀ else 0) -
             kronecker p f.1.2 * (if (q = a ∧ e = e_vb) ∨ (q = b ∧ e = e_va) then kronecker f.1.1 w₀ else 0) = _
      by_cases hq : (q = a ∧ e = e_vb) ∨ (q = b ∧ e = e_va)
      · simp only [hq, true_and, ↓reduceIte]; exact hleaf_br p
      · simp only [hq, false_and, ↓reduceIte, CommField.mul_zero, CommField.sub_zero]
    rw [hterm x y, hterm y x, hsub_eq]
    have hrhs :
        (if h : x < y ∧ G.adj x y then genLeafCherryDelta G (K := K) hwv hva hvb ⟨(x, y), h⟩ e f
         else if h' : y < x ∧ G.adj y x then -(genLeafCherryDelta G (K := K) hwv hva hvb ⟨(y, x), h'⟩ e f) else 0) =
        if ((((x = v ∧ y = a) ∨ (x = a ∧ y = v)) ∧ e = e_vb) ∨
            (((x = v ∧ y = b) ∨ (x = b ∧ y = v)) ∧ e = e_va)) ∧ f = e_wv then (1 : K) else 0 := by
      by_cases h1 : x < y ∧ G.adj x y
      · rw [dite_pos_and h1]; unfold genLeafCherryDelta
        change (if ((⟨(x, y), h1⟩ = e_va ∧ e = e_vb) ∨ (⟨(x, y), h1⟩ = e_vb ∧ e = e_va)) ∧ f = e_wv then (1 : K) else 0) = _
        have he1 := hmk_eq v a hva ⟨(x, y), h1⟩
        have he2 := hmk_eq v b hvb ⟨(x, y), h1⟩
        simp only [e_va, e_vb, e_wv] at *
        simp only [he1, he2]
      · by_cases h2 : y < x ∧ G.adj y x
        · rw [dite_neg_and h1, dite_pos_and h2, hneg_eq]; unfold genLeafCherryDelta
          have he1 := hmk_eq v a hva ⟨(y, x), h2⟩
          have he2 := hmk_eq v b hvb ⟨(y, x), h2⟩
          change (if ((⟨(y, x), h2⟩ = e_va ∧ e = e_vb) ∨ (⟨(y, x), h2⟩ = e_vb ∧ e = e_va)) ∧ f = e_wv then (1 : K) else 0) = _
          simp only [e_va, e_vb, e_wv] at *
          simp only [he1, he2]
          by_cases hc' : ((((x = v ∧ y = a) ∨ (x = a ∧ y = v)) ∧ e = mkEdge G hvb) ∨
                          (((x = v ∧ y = b) ∨ (x = b ∧ y = v)) ∧ e = mkEdge G hva)) ∧ f = mkEdge G hwv
          · have hc'' : ((((y = v ∧ x = a) ∨ (y = a ∧ x = v)) ∧ e = mkEdge G hvb) ∨
                         (((y = v ∧ x = b) ∨ (y = b ∧ x = v)) ∧ e = mkEdge G hva)) ∧ f = mkEdge G hwv := by
              rcases hc' with ⟨⟨⟨h1', h2'⟩ | ⟨h1', h2'⟩, he⟩ | ⟨⟨h1', h2'⟩ | ⟨h1', h2'⟩, he⟩, hf⟩
              · exact ⟨Or.inl ⟨Or.inr ⟨h2', h1'⟩, he⟩, hf⟩
              · exact ⟨Or.inl ⟨Or.inl ⟨h2', h1'⟩, he⟩, hf⟩
              · exact ⟨Or.inr ⟨Or.inr ⟨h2', h1'⟩, he⟩, hf⟩
              · exact ⟨Or.inr ⟨Or.inl ⟨h2', h1'⟩, he⟩, hf⟩
            simp [hc', hc'']
          · have hc'' : ¬ (((((y = v ∧ x = a) ∨ (y = a ∧ x = v)) ∧ e = mkEdge G hvb) ∨
                            (((y = v ∧ x = b) ∨ (y = b ∧ x = v)) ∧ e = mkEdge G hva)) ∧ f = mkEdge G hwv) := by
              intro hm; apply hc'
              rcases hm with ⟨⟨⟨h1', h2'⟩ | ⟨h1', h2'⟩, he⟩ | ⟨⟨h1', h2'⟩ | ⟨h1', h2'⟩, he⟩, hf⟩
              · exact ⟨Or.inl ⟨Or.inr ⟨h2', h1'⟩, he⟩, hf⟩
              · exact ⟨Or.inl ⟨Or.inl ⟨h2', h1'⟩, he⟩, hf⟩
              · exact ⟨Or.inr ⟨Or.inr ⟨h2', h1'⟩, he⟩, hf⟩
              · exact ⟨Or.inr ⟨Or.inl ⟨h2', h1'⟩, he⟩, hf⟩
            simp [hc', hc'']
        · have hnot_adj : ¬ G.adj x y := by
            intro hadj; have hne := G.ne_of_adj hadj
            by_cases hlt : x < y
            · exact h1 ⟨hlt, hadj⟩
            · exact h2 ⟨Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Fin.val_ne_of_ne hne).symm, G.symm hadj⟩
          have hnot_cond : ¬ (((((x = v ∧ y = a) ∨ (x = a ∧ y = v)) ∧ e = e_vb) ∨
                               (((x = v ∧ y = b) ∨ (x = b ∧ y = v)) ∧ e = e_va)) ∧ f = e_wv) := by
            intro h; rcases h with ⟨⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩ | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩, _⟩
            · exact hnot_adj hva
            · exact hnot_adj (G.symm hva)
            · exact hnot_adj hvb
            · exact hnot_adj (G.symm hvb)
          rw [dite_neg_and h1, dite_neg_and h2]
          simp only [hnot_cond, ↓reduceIte]
    rw [hrhs]
    have hsplit : ∀ p : Fin n, p = v ∨ p = a ∨ p = b ∨ (p ≠ v ∧ p ≠ a ∧ p ≠ b) := by
      intro p
      by_cases h1 : p = v; · exact Or.inl h1
      by_cases h2 : p = a; · exact Or.inr (Or.inl h2)
      by_cases h3 : p = b; · exact Or.inr (Or.inr (Or.inl h3))
      exact Or.inr (Or.inr (Or.inr ⟨h1, h2, h3⟩))
    by_cases hf : f = e_wv
    · by_cases he1 : e = e_va
      · rcases hsplit x with rfl | rfl | rfl | ⟨_, _, _⟩ <;>
        rcases hsplit y with rfl | rfl | rfl | ⟨_, _, _⟩ <;>
        simp [*, hva_ne.symm, hvb_ne.symm, hab_ne.symm, CommField.add_zero, CommField.zero_add]
      · by_cases he2 : e = e_vb
        · rcases hsplit x with rfl | rfl | rfl | ⟨_, _, _⟩ <;>
          rcases hsplit y with rfl | rfl | rfl | ⟨_, _, _⟩ <;>
          simp [*, he_ne.symm, hva_ne.symm, hvb_ne.symm, hab_ne.symm, CommField.add_zero, CommField.zero_add]
        · simp [hf, he1, he2, CommField.add_zero]
    · simp [hf, CommField.add_zero]

end CharTwoGenLeafCherry

end GraphDeformations
