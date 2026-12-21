import GraphDeform.TextbookBridge

/-!
# Theorem 1 Structural Backbone: Weight-(-2) Filtered Deformations (All `n`, Arbitrary Characteristic)

Zero-dependency Lean 4.36.0 proofs of the universal all-`n` structural theorems
behind Theorem 1:
1. Step 1 (`step1_vRep_reduction`): `Sq_VEE(ψ) = 0` implies `Sq_EEE(ψ) = 0`
   over every commutative field `K` (including char 2 and char 3).
2. Vicinal Preorder (`vicinal_support`): `γ(v_b, e)_w ≠ 0 → N_G(w) ⊆ N_G[b]`.
3. Support Localization (`S1`): for `δ(G) ≥ 2`, `γ(v_b, [v_x, v_y])_w = 0` for
   all `w ∉ {b, x, y}` whenever `char K ≠ 3` (`support_localization_charNeThree`)
   or `G` is triangle-free (`support_localization_triangleFree`).
4. Scalar Identities `(I1)`–`(I6)` (including closed-neighborhood vanishing of
   `σ(x, y)` in char 2, `3 · c(a; b, c) = 0` on triangles, and `ρ` constancy
   across local-hub components).
5. Disjoint Local-Hub Lemma (`disjoint_local_hubs`): when `|U| ≤ 1`, distinct
   local hubs `(x₁, Q₁)` and `(x₂, Q₂)` are completely disjoint (`x₂ ∉ Q₁`,
   `x₁ ∉ Q₂`, `Q₁ ∩ Q₂ = ∅`).
-/

namespace GraphDeform

universe u

section SignedBracketHelpers

variable {K : Type u} [CommField K] {n : Nat} {G : SimpleGraph n}

/-- Signed coordinate of `[v_a, v_b]_0` on canonical edge `e'`. -/
def brVVCoord (G : SimpleGraph n) (a b : Fin n) (e' : G.Edge) : K :=
  (if e'.val.1 = a ∧ e'.val.2 = b then 1 else 0) -
  (if e'.val.2 = a ∧ e'.val.1 = b then 1 else 0)

theorem brVVCoord_antisymm (a b : Fin n) (e' : G.Edge) :
    brVVCoord (K := K) G b a e' = -(brVVCoord (K := K) G a b e') := by
  unfold brVVCoord
  rw [CommField.neg_sub]
  congr 1
  · by_cases h : e'.val.2 = a ∧ e'.val.1 = b
    · rw [ite_true_eq ⟨h.2, h.1⟩, ite_true_eq h]
    · have h' : ¬ (e'.val.1 = b ∧ e'.val.2 = a) := fun hp => h ⟨hp.2, hp.1⟩
      rw [ite_false_eq h', ite_false_eq h]
  · by_cases h : e'.val.1 = a ∧ e'.val.2 = b
    · rw [ite_true_eq ⟨h.2, h.1⟩, ite_true_eq h]
    · have h' : ¬ (e'.val.2 = b ∧ e'.val.1 = a) := fun hp => h ⟨hp.2, hp.1⟩
      rw [ite_false_eq h', ite_false_eq h]

theorem brVGamma_eq_finSum (ψ : WeightNegTwoCochain K G) (a b : Fin n) (e e' : G.Edge) :
    brVGamma ψ a b e e' = finSum (fun w => ψ.gamma b e w * brVVCoord G a w e') := by
  unfold brVGamma brVVCoord
  have h1 : finSum (fun w => ψ.gamma b e w *
      ((if e'.val.1 = a ∧ e'.val.2 = w then (1 : K) else 0) -
       (if e'.val.2 = a ∧ e'.val.1 = w then 1 else 0))) =
      finSum (fun w => if e'.val.1 = a ∧ e'.val.2 = w then ψ.gamma b e w else 0) -
      finSum (fun w => if e'.val.2 = a ∧ e'.val.1 = w then ψ.gamma b e w else 0) := by
    rw [← finSum_sub]
    apply finSum_congr; intro w
    rw [CommField.mul_sub]
    congr 1
    · by_cases h : e'.val.1 = a ∧ e'.val.2 = w <;> simp [h, CommField.mul_one, CommField.mul_zero]
    · by_cases h : e'.val.2 = a ∧ e'.val.1 = w <;> simp [h, CommField.mul_one, CommField.mul_zero]
  rw [h1]
  congr 1
  · symm
    by_cases ha : e'.val.1 = a
    · rw [ite_true_eq ha]
      refine Eq.trans ?_ (finSum_ite_eq' e'.val.2 (ψ.gamma b e e'.val.2))
      apply finSum_congr; intro w
      by_cases hw : e'.val.2 = w
      · subst hw; rw [ite_true_eq ⟨ha, rfl⟩, ite_true_eq rfl]
      · have hne : ¬ (e'.val.1 = a ∧ e'.val.2 = w) := fun h => hw h.2
        rw [ite_false_eq hne, ite_false_eq hw]
    · rw [ite_false_eq ha]
      apply finSum_eq_zero; intro w
      have hne : ¬ (e'.val.1 = a ∧ e'.val.2 = w) := fun h => ha h.1
      rw [ite_false_eq hne]
  · symm
    by_cases ha : e'.val.2 = a
    · rw [ite_true_eq ha]
      refine Eq.trans ?_ (finSum_ite_eq' e'.val.1 (ψ.gamma b e e'.val.1))
      apply finSum_congr; intro w
      by_cases hw : e'.val.1 = w
      · subst hw; rw [ite_true_eq ⟨ha, rfl⟩, ite_true_eq rfl]
      · have hne : ¬ (e'.val.2 = a ∧ e'.val.1 = w) := fun h => hw h.2
        rw [ite_false_eq hne, ite_false_eq hw]
    · rw [ite_false_eq ha]
      apply finSum_eq_zero; intro w
      have hne : ¬ (e'.val.2 = a ∧ e'.val.1 = w) := fun h => ha h.1
      rw [ite_false_eq hne]

/-- Signed version of `brVGamma` using `[v_x, v_y]`. -/
def brVSignedGamma (ψ : WeightNegTwoCochain K G) (a b x y : Fin n) (e' : G.Edge) : K :=
  (if e'.val.1 = a then signedGamma ψ b x y e'.val.2 else 0) -
  (if e'.val.2 = a then signedGamma ψ b x y e'.val.1 else 0)

theorem eq_vve_signed (ψ : WeightNegTwoCochain K G) (hcoc : IsWeightNegTwoCocycle G ψ)
    (a b x y : Fin n) (e' : G.Edge) :
    (if h1 : x.val < y.val ∧ G.adj x y = true then signedEta ψ a b ⟨(x, y), h1⟩ e'
     else if h2 : y.val < x.val ∧ G.adj y x = true then -(signedEta ψ a b ⟨(y, x), h2⟩ e')
     else 0) =
    brVSignedGamma ψ a b x y e' - brVSignedGamma ψ b a x y e' := by
  by_cases h1 : x.val < y.val ∧ G.adj x y = true
  · rw [dite_true_eq h1, hcoc.eq_vve a b ⟨(x, y), h1⟩ e']
    simp [brVSignedGamma, brVGamma, signedGamma, h1]
  · rw [dite_false_eq h1]
    by_cases h2 : y.val < x.val ∧ G.adj y x = true
    · rw [dite_true_eq h2, hcoc.eq_vve a b ⟨(y, x), h2⟩ e']
      have hne1 : ¬ (x.val < y.val ∧ G.adj x y = true) := h1
      simp only [brVSignedGamma, brVGamma, signedGamma, dite_false_eq hne1, dite_true_eq h2]
      have hite : ∀ (p : Prop) [Decidable p] (v : K), (if p then -v else 0) = -(if p then v else 0) := by
        intro p _ v; by_cases hp : p <;> simp [hp, CommField.neg_zero]
      rw [hite, hite, hite, hite,
          CommField.sub_eq_add_neg, CommField.sub_eq_add_neg, CommField.sub_eq_add_neg,
          CommField.sub_eq_add_neg, CommField.sub_eq_add_neg, CommField.sub_eq_add_neg,
          CommField.neg_add, CommField.neg_add, CommField.neg_add, CommField.neg_neg]
    · rw [dite_false_eq h2]
      simp [brVSignedGamma, signedGamma, h1, h2, CommField.sub_self]

/-- For a non-edge `{a, b}` (`a ≠ b`, `G.adj a b = false`), `signedEta ψ a b e e' = 0`. -/
theorem signedEta_nonedge (ψ : WeightNegTwoCochain K G) {a b : Fin n}
    (hno : G.adj a b = false) (e e' : G.Edge) :
    signedEta ψ a b e e' = 0 := by
  unfold signedEta
  have h1 : ¬ (a.val < b.val ∧ G.adj a b = true) := fun h => by rw [hno] at h; cases h.2
  have h2 : ¬ (b.val < a.val ∧ G.adj b a = true) := fun h => by
    rw [G.symm b a, hno] at h; cases h.2
  rw [dite_false_eq h1, dite_false_eq h2]

/-- Edge-pair antisymmetry equation from `(b)`:
    `[v_a, γ(v_b, [v_x, v_y])] - [v_b, γ(v_a, [v_x, v_y])] + [v_x, γ(v_y, [v_a, v_b])] - [v_y, γ(v_x, [v_a, v_b])] = 0`. -/
theorem edge_pair_eq (ψ : WeightNegTwoCochain K G) (hcoc : IsWeightNegTwoCocycle G ψ)
    (a b x y : Fin n) (e' : G.Edge) :
    (brVSignedGamma ψ a b x y e' - brVSignedGamma ψ b a x y e') +
    (brVSignedGamma ψ x y a b e' - brVSignedGamma ψ y x a b e') = 0 := by
  rw [← eq_vve_signed ψ hcoc a b x y e', ← eq_vve_signed ψ hcoc x y a b e']
  unfold signedEta
  by_cases hab1 : a.val < b.val ∧ G.adj a b = true
  · have hab2 : ¬ (b.val < a.val ∧ G.adj b a = true) := fun h => Nat.lt_asymm hab1.1 h.1
    by_cases hxy1 : x.val < y.val ∧ G.adj x y = true
    · rw [dite_true_eq hxy1, dite_true_eq hab1, dite_true_eq hab1, dite_true_eq hxy1,
          ψ.eta_antisymm ⟨(a, b), hab1⟩ ⟨(x, y), hxy1⟩ e', CommField.add_neg_cancel]
    · by_cases hxy2 : y.val < x.val ∧ G.adj y x = true
      · rw [dite_false_eq hxy1, dite_true_eq hxy2, dite_true_eq hab1, dite_true_eq hab1,
            dite_false_eq hxy1, dite_true_eq hxy2,
            ψ.eta_antisymm ⟨(a, b), hab1⟩ ⟨(y, x), hxy2⟩ e',
            CommField.neg_neg, CommField.neg_add_cancel]
      · rw [dite_false_eq hxy1, dite_false_eq hxy2, dite_true_eq hab1,
            dite_false_eq hxy1, dite_false_eq hxy2, CommField.zero_add]
  · by_cases hab2 : b.val < a.val ∧ G.adj b a = true
    · by_cases hxy1 : x.val < y.val ∧ G.adj x y = true
      · rw [dite_true_eq hxy1, dite_false_eq hab1, dite_true_eq hab2,
            dite_false_eq hab1, dite_true_eq hab2, dite_true_eq hxy1,
            ψ.eta_antisymm ⟨(b, a), hab2⟩ ⟨(x, y), hxy1⟩ e',
            CommField.neg_neg, CommField.neg_add_cancel]
      · by_cases hxy2 : y.val < x.val ∧ G.adj y x = true
        · rw [dite_false_eq hxy1, dite_true_eq hxy2, dite_false_eq hab1, dite_true_eq hab2,
              dite_false_eq hab1, dite_true_eq hab2, dite_false_eq hxy1, dite_true_eq hxy2,
              CommField.neg_neg, CommField.neg_neg,
              ψ.eta_antisymm ⟨(b, a), hab2⟩ ⟨(y, x), hxy2⟩ e', CommField.add_neg_cancel]
        · rw [dite_false_eq hxy1, dite_false_eq hxy2, dite_false_eq hab1, dite_true_eq hab2,
              dite_false_eq hxy1, dite_false_eq hxy2, CommField.neg_zero, CommField.zero_add]
    · by_cases hxy1 : x.val < y.val ∧ G.adj x y = true
      · rw [dite_true_eq hxy1, dite_false_eq hab1, dite_false_eq hab2,
            dite_false_eq hab1, dite_false_eq hab2, CommField.zero_add]
      · by_cases hxy2 : y.val < x.val ∧ G.adj y x = true
        · rw [dite_false_eq hxy1, dite_true_eq hxy2, dite_false_eq hab1, dite_false_eq hab2,
              dite_false_eq hab1, dite_false_eq hab2, CommField.neg_zero, CommField.zero_add]
        · rw [dite_false_eq hxy1, dite_false_eq hxy2, dite_false_eq hab1, dite_false_eq hab2,
              CommField.zero_add]

/-- Extract the `[v_u, v_w]`-coefficient (up to orientation sign) of `brVSignedGamma`. -/
def edgeOf {u w : Fin n} (hadj : G.adj u w = true) : G.Edge :=
  if h : u.val < w.val then ⟨(u, w), h, hadj⟩
  else ⟨(w, u), Nat.lt_of_le_of_ne (Nat.le_of_not_lt h) (fun heq => by
    have : w = u := Fin.ext heq; subst this; rw [G.loopless] at hadj; cases hadj),
    G.symm u w ▸ hadj⟩

theorem edgeOf_mem {u w : Fin n} (hadj : G.adj u w = true) :
    ((edgeOf (G := G) hadj).val.1 = u ∧ (edgeOf (G := G) hadj).val.2 = w) ∨
    ((edgeOf (G := G) hadj).val.1 = w ∧ (edgeOf (G := G) hadj).val.2 = u) := by
  unfold edgeOf
  split
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

theorem brVSignedGamma_zero_of_ne {ψ : WeightNegTwoCochain K G} {a b x y u w : Fin n}
    (hadj : G.adj u w = true) (ha1 : a ≠ u) (ha2 : a ≠ w) :
    brVSignedGamma ψ a b x y (edgeOf (G := G) hadj) = 0 := by
  unfold brVSignedGamma
  rcases edgeOf_mem (G := G) hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2, ite_false_eq (Ne.symm ha1), ite_false_eq (Ne.symm ha2), CommField.sub_self]
  · rw [h1, h2, ite_false_eq (Ne.symm ha2), ite_false_eq (Ne.symm ha1), CommField.sub_self]

/-- Orientation sign of `u, w` relative to `edgeOf hadj`: `+1` if `u < w`, `-1` if `w < u`. -/
def orientSign {u w : Fin n} (_hadj : G.adj u w = true) : K :=
  if u.val < w.val then 1 else -1

theorem orientSign_ne_zero {u w : Fin n} (hadj : G.adj u w = true) :
    orientSign (K := K) (G := G) hadj ≠ 0 := by
  unfold orientSign
  split
  · exact CommField.one_ne_zero
  · intro h; exact CommField.one_ne_zero ((CommField.neg_eq_zero_iff 1).mp h)

theorem brVSignedGamma_eq_orient {ψ : WeightNegTwoCochain K G} {b x y u w : Fin n}
    (hadj : G.adj u w = true) :
    brVSignedGamma ψ u b x y (edgeOf (G := G) hadj) =
    orientSign (K := K) (G := G) hadj * signedGamma ψ b x y w := by
  have hne : u ≠ w := G.ne_of_adj hadj
  unfold brVSignedGamma edgeOf orientSign
  split
  · simp [Ne.symm hne, CommField.sub_zero, CommField.one_mul]
  · simp [Ne.symm hne, CommField.zero_sub, CommField.neg_one_mul]

theorem brVSignedGamma_eq_orient_rev {ψ : WeightNegTwoCochain K G} {b x y u w : Fin n}
    (hadj : G.adj u w = true) :
    brVSignedGamma ψ w b x y (edgeOf (G := G) hadj) =
    -(orientSign (K := K) (G := G) hadj * signedGamma ψ b x y u) := by
  have hne : u ≠ w := G.ne_of_adj hadj
  unfold brVSignedGamma edgeOf orientSign
  split
  · dsimp only; rw [ite_true_eq rfl, CommField.zero_sub, CommField.one_mul]
  · dsimp only; rw [ite_true_eq rfl, CommField.sub_zero, CommField.neg_one_mul, CommField.neg_neg]

end SignedBracketHelpers

/-! ### Step 1: `V`-Representation Reduction (`Sq_VEE = 0 → Sq_EEE = 0`) -/

section Step1

variable {K : Type u} [CommField K] {n : Nat} {G : SimpleGraph n}

/-- Helper: `edgeSum G (fun e => brVVCoord G a b e * ψ.eta e e₂ e') = signedEta ψ a b e₂ e'`. -/
theorem edgeSum_brVVCoord_eta (ψ : WeightNegTwoCochain K G) (a b : Fin n) (e₂ e' : G.Edge) :
    edgeSum G (fun e => brVVCoord G a b e * ψ.eta e e₂ e') = signedEta ψ a b e₂ e' := by
  have h := edgeSum_vv_bracket ψ a b (fun e => ψ.eta e e₂ e')
  have heq : ∀ e, (deformedBracket ψ (GraphLieElem.vBasis a) (GraphLieElem.vBasis b)).ePart e =
      brVVCoord G a b e := deformedBracket_vv_ePart ψ a b
  rw [edgeSum_congr (fun e => by rw [← heq e])]
  exact h

/-- Helper: `(b)` rewritten as a derivation of the graph bracket on `V_K`:
    `edgeSum e (brVVCoord a b e * η(e, e₂, e')) = ∑_w γ(b, e₂, w) [v_a, v_w] - ∑_w γ(a, e₂, w) [v_b, v_w]`. -/
theorem eta_on_brVV (ψ : WeightNegTwoCochain K G) (hcoc : IsWeightNegTwoCocycle G ψ)
    (a b : Fin n) (e₂ e' : G.Edge) :
    edgeSum G (fun e => brVVCoord G a b e * ψ.eta e e₂ e') =
    finSum (fun w => ψ.gamma b e₂ w * brVVCoord G a w e') -
    finSum (fun w => ψ.gamma a e₂ w * brVVCoord G b w e') := by
  rw [edgeSum_brVVCoord_eta, hcoc.eq_vve a b e₂ e', brVGamma_eq_finSum, brVGamma_eq_finSum]

/-- Step 1 (`V`-Representation Reduction):
    For ANY finite simple graph `G` and ANY commutative field `K` (arbitrary characteristic),
    if `ψ = (γ, η)` is a weight-(-2) cocycle whose `V`-action satisfies `[D_{e₁}, D_{e₂}] = D_{η(e₁, e₂)}`
    (`Sq_VEE = 0`), then `η` automatically satisfies the Jacobi identity on `E` (`Sq_EEE = 0`). -/
theorem step1_vRep_reduction (ψ : WeightNegTwoCochain K G) (hcoc : IsWeightNegTwoCocycle G ψ)
    (hvee : ∀ a w : Fin n, ∀ e₁ e₂ : G.Edge,
      finSum (fun u => ψ.gamma a e₁ u * ψ.gamma u e₂ w) -
      finSum (fun u => ψ.gamma a e₂ u * ψ.gamma u e₁ w) -
      edgeSum G (fun em => ψ.eta e₁ e₂ em * ψ.gamma a em w) = 0) :
    SqNegTwoZero G ψ := by
  refine ⟨hvee, ?_⟩
  intro e₁ e₂ e₃ e'
  -- Write e₃ = (a, b) with a < b and adj a b = true
  rcases e₃ with ⟨⟨a, b⟩, hab, hadj⟩
  let e₃ : G.Edge := ⟨(a, b), hab, hadj⟩
  -- For any edge e, η(e₃, e, e') = signedEta a b e e'
  have he₃ : ∀ e e_out, ψ.eta e₃ e e_out = signedEta ψ a b e e_out := by
    intro e e_out; simp [signedEta, e₃, hab, hadj]
  -- Compute ∑_em η(e₃, e₁, em) * η(em, e₂, e')
  have hiter : ∀ ea eb : G.Edge,
      edgeSum G (fun em => ψ.eta e₃ ea em * ψ.eta em eb e') =
      finSum (fun w => finSum (fun u => ψ.gamma b ea u * ψ.gamma u eb w) * brVVCoord G a w e') -
      finSum (fun w => finSum (fun u => ψ.gamma a ea u * ψ.gamma u eb w) * brVVCoord G b w e') -
      finSum (fun u => finSum (fun w => ψ.gamma b ea u * ψ.gamma a eb w * brVVCoord G u w e')) +
      finSum (fun u => finSum (fun w => ψ.gamma a ea u * ψ.gamma b eb w * brVVCoord G u w e')) := by
    intro ea eb
    rw [edgeSum_congr (fun em => by
      rw [he₃ ea em, hcoc.eq_vve a b ea em, brVGamma_eq_finSum, brVGamma_eq_finSum,
          CommField.sub_mul])]
    rw [edgeSum_sub]
    have half : ∀ x y : Fin n,
        edgeSum G (fun em => finSum (fun u => ψ.gamma y ea u * brVVCoord G x u em) * ψ.eta em eb e') =
        finSum (fun w => finSum (fun u => ψ.gamma y ea u * ψ.gamma u eb w) * brVVCoord G x w e') -
        finSum (fun u => finSum (fun w => ψ.gamma y ea u * ψ.gamma x eb w * brVVCoord G u w e')) := by
      intro x y
      rw [edgeSum_congr (fun em => by rw [← finSum_mul_right])]
      rw [edgeSum_finSum]
      rw [finSum_congr (fun u => by
        rw [edgeSum_congr (fun em => CommField.mul_assoc _ _ _),
            edgeSum_mul_left, eta_on_brVV ψ hcoc x u eb e', CommField.mul_sub,
            ← finSum_mul_left, ← finSum_mul_left])]
      rw [finSum_sub]
      congr 1
      · rw [finSum_swap]
        apply finSum_congr; intro w
        rw [← finSum_mul_right]
        apply finSum_congr; intro u
        exact (CommField.mul_assoc _ _ _).symm
      · apply finSum_congr; intro u
        apply finSum_congr; intro w
        exact (CommField.mul_assoc _ _ _).symm
    rw [half a b, half b a]
    -- Rearrange (A - B) - (C - D) = A - C - B + D
    simp only [CommField.sub_eq_add_neg, CommField.neg_add, CommField.neg_neg]
    calc (finSum (fun w => finSum (fun u => ψ.gamma b ea u * ψ.gamma u eb w) * brVVCoord G a w e') +
          -(finSum (fun u => finSum (fun w => ψ.gamma b ea u * ψ.gamma a eb w * brVVCoord G u w e')))) +
         (-(finSum (fun w => finSum (fun u => ψ.gamma a ea u * ψ.gamma u eb w) * brVVCoord G b w e')) +
          finSum (fun u => finSum (fun w => ψ.gamma a ea u * ψ.gamma b eb w * brVVCoord G u w e')))
        = (finSum (fun w => finSum (fun u => ψ.gamma b ea u * ψ.gamma u eb w) * brVVCoord G a w e') +
           -(finSum (fun w => finSum (fun u => ψ.gamma a ea u * ψ.gamma u eb w) * brVVCoord G b w e'))) +
          (-(finSum (fun u => finSum (fun w => ψ.gamma b ea u * ψ.gamma a eb w * brVVCoord G u w e'))) +
           finSum (fun u => finSum (fun w => ψ.gamma a ea u * ψ.gamma b eb w * brVVCoord G u w e'))) :=
          CommField.add_add_add_comm _ _ _ _
      _ = _ := by rw [← CommField.add_assoc]
  -- Cross-term cancellation: swap (u, w) in the cross term using brVVCoord_antisymm
  have hcross : ∀ x y : Fin n,
      finSum (fun u => finSum (fun w => ψ.gamma y e₁ u * ψ.gamma x e₂ w * brVVCoord G u w e')) =
      -(finSum (fun u => finSum (fun w => ψ.gamma x e₂ u * ψ.gamma y e₁ w * brVVCoord G u w e'))) := by
    intro x y
    rw [finSum_swap, ← finSum_neg]
    apply finSum_congr; intro w
    rw [← finSum_neg]
    apply finSum_congr; intro u
    rw [brVVCoord_antisymm w u e', CommField.mul_neg,
        CommField.mul_comm (ψ.gamma y e₁ u) (ψ.gamma x e₂ w)]
  -- Also compute ∑_em η(e₁, e₂, em) * η(em, e₃, e') = - ∑_em η(e₁, e₂, em) * η(e₃, em, e')
  have h12 : edgeSum G (fun em => ψ.eta e₁ e₂ em * ψ.eta em e₃ e') =
      -(finSum (fun w => edgeSum G (fun em => ψ.eta e₁ e₂ em * ψ.gamma b em w) * brVVCoord G a w e') -
        finSum (fun w => edgeSum G (fun em => ψ.eta e₁ e₂ em * ψ.gamma a em w) * brVVCoord G b w e')) := by
    refine Eq.trans ?_ (congrArg (- ·) (by
      have hm : edgeSum G (fun em => ψ.eta e₁ e₂ em *
          (finSum (fun w => ψ.gamma b em w * brVVCoord G a w e') -
           finSum (fun w => ψ.gamma a em w * brVVCoord G b w e'))) =
          finSum (fun w => edgeSum G (fun em => ψ.eta e₁ e₂ em * ψ.gamma b em w) * brVVCoord G a w e') -
          finSum (fun w => edgeSum G (fun em => ψ.eta e₁ e₂ em * ψ.gamma a em w) * brVVCoord G b w e') := by
        rw [edgeSum_congr (fun em => CommField.mul_sub _ _ _), edgeSum_sub]
        congr 1
        · rw [edgeSum_congr (fun em => (finSum_mul_left _ _).symm), edgeSum_finSum]
          apply finSum_congr; intro w
          rw [← edgeSum_mul_right]
          apply edgeSum_congr; intro em
          exact (CommField.mul_assoc _ _ _).symm
        · rw [edgeSum_congr (fun em => (finSum_mul_left _ _).symm), edgeSum_finSum]
          apply finSum_congr; intro w
          rw [← edgeSum_mul_right]
          apply edgeSum_congr; intro em
          exact (CommField.mul_assoc _ _ _).symm
      exact hm))
    rw [← edgeSum_neg]
    apply edgeSum_congr; intro em
    rw [ψ.eta_antisymm e₃ em e', CommField.mul_neg, he₃ em e',
        hcoc.eq_vve a b em e', brVGamma_eq_finSum, brVGamma_eq_finSum]
  -- Rewrite the 2nd and 3rd terms of sq_eee in terms of `hiter`:
  -- Term 2: ∑ η(e₂, e₃, em) η(em, e₁, e') = - ∑ η(e₃, e₂, em) η(em, e₁, e')
  -- Term 3: ∑ η(e₃, e₁, em) η(em, e₂, e')
  have ht2 : edgeSum G (fun em => ψ.eta e₂ e₃ em * ψ.eta em e₁ e') =
      -(edgeSum G (fun em => ψ.eta e₃ e₂ em * ψ.eta em e₁ e')) := by
    rw [← edgeSum_neg]
    apply edgeSum_congr; intro em
    rw [ψ.eta_antisymm e₂ e₃ em, CommField.neg_mul, CommField.neg_neg]
  rw [ht2, h12, hiter e₁ e₂, hiter e₂ e₁]
  -- Now cancel the cross-terms and apply `hvee`!
  have hvee_b : ∀ w,
      finSum (fun u => ψ.gamma b e₁ u * ψ.gamma u e₂ w) -
      finSum (fun u => ψ.gamma b e₂ u * ψ.gamma u e₁ w) -
      edgeSum G (fun em => ψ.eta e₁ e₂ em * ψ.gamma b em w) = 0 :=
    fun w => hvee b w e₁ e₂
  have hvee_a : ∀ w,
      finSum (fun u => ψ.gamma a e₁ u * ψ.gamma u e₂ w) -
      finSum (fun u => ψ.gamma a e₂ u * ψ.gamma u e₁ w) -
      edgeSum G (fun em => ψ.eta e₁ e₂ em * ψ.gamma a em w) = 0 :=
    fun w => hvee a w e₁ e₂
  let A1 := finSum (fun w => finSum (fun u => ψ.gamma b e₁ u * ψ.gamma u e₂ w) * brVVCoord G a w e')
  let A2 := finSum (fun w => finSum (fun u => ψ.gamma b e₂ u * ψ.gamma u e₁ w) * brVVCoord G a w e')
  let A3 := finSum (fun w => edgeSum G (fun em => ψ.eta e₁ e₂ em * ψ.gamma b em w) * brVVCoord G a w e')
  let B1 := finSum (fun w => finSum (fun u => ψ.gamma a e₁ u * ψ.gamma u e₂ w) * brVVCoord G b w e')
  let B2 := finSum (fun w => finSum (fun u => ψ.gamma a e₂ u * ψ.gamma u e₁ w) * brVVCoord G b w e')
  let B3 := finSum (fun w => edgeSum G (fun em => ψ.eta e₁ e₂ em * ψ.gamma a em w) * brVVCoord G b w e')
  let X1 := finSum (fun u => finSum (fun w => ψ.gamma b e₁ u * ψ.gamma a e₂ w * brVVCoord G u w e'))
  let X2 := finSum (fun u => finSum (fun w => ψ.gamma a e₁ u * ψ.gamma b e₂ w * brVVCoord G u w e'))
  let Y1 := finSum (fun u => finSum (fun w => ψ.gamma b e₂ u * ψ.gamma a e₁ w * brVVCoord G u w e'))
  let Y2 := finSum (fun u => finSum (fun w => ψ.gamma a e₂ u * ψ.gamma b e₁ w * brVVCoord G u w e'))
  have hX1 : X1 = -Y2 := hcross a b
  have hX2 : X2 = -Y1 := hcross b a
  have hA : A1 - A2 - A3 = 0 := by
    have : A1 - A2 - A3 = finSum (fun w =>
        (finSum (fun u => ψ.gamma b e₁ u * ψ.gamma u e₂ w) -
         finSum (fun u => ψ.gamma b e₂ u * ψ.gamma u e₁ w) -
         edgeSum G (fun em => ψ.eta e₁ e₂ em * ψ.gamma b em w)) * brVVCoord G a w e') := by
      dsimp only [A1, A2, A3]
      rw [← finSum_sub, ← finSum_sub]
      apply finSum_congr; intro w
      rw [CommField.sub_mul, CommField.sub_mul]
    rw [this]
    apply finSum_eq_zero; intro w
    rw [hvee_b w, CommField.zero_mul]
  have hB : B1 - B2 - B3 = 0 := by
    have : B1 - B2 - B3 = finSum (fun w =>
        (finSum (fun u => ψ.gamma a e₁ u * ψ.gamma u e₂ w) -
         finSum (fun u => ψ.gamma a e₂ u * ψ.gamma u e₁ w) -
         edgeSum G (fun em => ψ.eta e₁ e₂ em * ψ.gamma a em w)) * brVVCoord G b w e') := by
      dsimp only [B1, B2, B3]
      rw [← finSum_sub, ← finSum_sub]
      apply finSum_congr; intro w
      rw [CommField.sub_mul, CommField.sub_mul]
    rw [this]
    apply finSum_eq_zero; intro w
    rw [hvee_a w, CommField.zero_mul]
  change -(A3 - B3) + -(A2 - B2 - Y1 + Y2) + (A1 - B1 - X1 + X2) = 0
  -- Now algebraically combine `-(A3 - B3) + -(A2 - B2 - Y1 + Y2) + (A1 - B1 - X1 + X2) = 0`!
  rw [hX1, hX2]
  have hA' : A1 + (-A2) + (-A3) = 0 := by
    simpa only [CommField.sub_eq_add_neg] using hA
  have hB' : B1 + (-B2) + (-B3) = 0 := by
    simpa only [CommField.sub_eq_add_neg] using hB
  simp only [CommField.sub_eq_add_neg, CommField.neg_add, CommField.neg_neg]
  -- Rearrange into (A1 + -A2 + -A3) + -(B1 + -B2 + -B3) + (Y1 + -Y1) + (Y2 + -Y2)
  have hring :
      (-A3 + B3) + (-A2 + B2 + Y1 + -Y2) + (A1 + -B1 + Y2 + -Y1) =
      (A1 + -A2 + -A3) + (-(B1 + -B2 + -B3)) + ((Y1 + -Y1) + (Y2 + -Y2)) := by
    rw [CommField.neg_add, CommField.neg_add, CommField.neg_neg, CommField.neg_neg]
    -- Group step by step using add_assoc and add_comm
    have p1 : (-A3 + B3) + (-A2 + B2 + Y1 + -Y2) = (-A2 + -A3) + (B2 + B3) + (Y1 + -Y2) := by
      calc (-A3 + B3) + (-A2 + B2 + Y1 + -Y2)
          = (-A3 + B3) + ((-A2 + B2) + (Y1 + -Y2)) := by rw [CommField.add_assoc (-A2 + B2)]
        _ = ((-A3 + B3) + (-A2 + B2)) + (Y1 + -Y2) := by rw [← CommField.add_assoc]
        _ = ((-A3 + -A2) + (B3 + B2)) + (Y1 + -Y2) := by
            congr 1; exact CommField.add_add_add_comm (-A3) B3 (-A2) B2
        _ = ((-A2 + -A3) + (B2 + B3)) + (Y1 + -Y2) := by rw [CommField.add_comm (-A3), CommField.add_comm B3]
    have p2 : A1 + -B1 + Y2 + -Y1 = (A1 + -B1) + (Y2 + -Y1) := by
      rw [CommField.add_assoc (A1 + -B1)]
    rw [p1, p2]
    calc ((-A2 + -A3) + (B2 + B3) + (Y1 + -Y2)) + ((A1 + -B1) + (Y2 + -Y1))
        = (((-A2 + -A3) + (B2 + B3)) + (A1 + -B1)) + ((Y1 + -Y2) + (Y2 + -Y1)) :=
          CommField.add_add_add_comm _ _ _ _
      _ = (((-A2 + -A3) + A1) + ((B2 + B3) + -B1)) + ((Y1 + -Y1) + (Y2 + -Y2)) := by
          rw [CommField.add_add_add_comm (-A2 + -A3) (B2 + B3) A1 (-B1)]
          congr 1
          rw [CommField.add_comm Y2 (-Y1), CommField.add_add_add_comm Y1 (-Y2) (-Y1) Y2,
              CommField.add_comm (-Y2) Y2]
      _ = (A1 + -A2 + -A3) + (-B1 + B2 + B3) + ((Y1 + -Y1) + (Y2 + -Y2)) := by
          congr 1; congr 1
          · rw [CommField.add_comm (-A2 + -A3) A1, ← CommField.add_assoc]
          · rw [CommField.add_comm (B2 + B3) (-B1), ← CommField.add_assoc]
  rw [hring, hA', hB', CommField.neg_zero, CommField.add_neg_cancel, CommField.add_neg_cancel,
      CommField.zero_add, CommField.zero_add]

end Step1

/-! ### Step 2: Vicinal Preorder and Support Localization (`S1`) -/

section SupportLocalization

variable {K : Type u} [CommField K] {n : Nat} {G : SimpleGraph n}

/-- Vicinal Preorder Support Lemma:
    If `signedGamma ψ b x y w ≠ 0`, then `N_G(w) ⊆ N_G[b]`. -/
theorem vicinal_support (ψ : WeightNegTwoCochain K G) (hcoc : IsWeightNegTwoCocycle G ψ)
    {b x y w u : Fin n} (hnz : signedGamma ψ b x y w ≠ 0)
    (hwu : G.adj w u = true) (hub : u ≠ b) :
    G.adj b u = true := by
  by_cases hbu : G.adj b u = true
  · exact hbu
  · exfalso
    have hbu_f : G.adj b u = false := by cases hb : G.adj b u <;> simp_all
    have hwb : w ≠ b := by
      intro h; subst h; rw [hbu_f] at hwu; cases hwu
    -- Non-edge equation on (b, u) and (x, y) at edge {u, w}:
    have heq := eq_vve_signed ψ hcoc b u x y (edgeOf (G := G) (G.symm w u ▸ hwu))
    have hlhs : (if h1 : x.val < y.val ∧ G.adj x y = true then signedEta ψ b u ⟨(x, y), h1⟩ (edgeOf (G := G) (G.symm w u ▸ hwu))
        else if h2 : y.val < x.val ∧ G.adj y x = true then -(signedEta ψ b u ⟨(y, x), h2⟩ (edgeOf (G := G) (G.symm w u ▸ hwu)))
        else 0) = 0 := by
      split
      · exact signedEta_nonedge ψ hbu_f _ _
      · split
        · rw [signedEta_nonedge ψ hbu_f _ _, CommField.neg_zero]
        · rfl
    rw [hlhs] at heq
    have h1 : brVSignedGamma ψ b u x y (edgeOf (G := G) (G.symm w u ▸ hwu)) = 0 :=
      brVSignedGamma_zero_of_ne (G.symm w u ▸ hwu) (Ne.symm hub) (Ne.symm hwb)
    have h2 : brVSignedGamma ψ u b x y (edgeOf (G := G) (G.symm w u ▸ hwu)) =
        orientSign (K := K) (G := G) (G.symm w u ▸ hwu) * signedGamma ψ b x y w :=
      brVSignedGamma_eq_orient (G.symm w u ▸ hwu)
    rw [h1, h2, CommField.zero_sub] at heq
    have hzero : orientSign (K := K) (G := G) (G.symm w u ▸ hwu) * signedGamma ψ b x y w = 0 :=
      (CommField.neg_eq_zero_iff _).mp heq.symm
    exact hnz (CommField.eq_zero_of_mul_left_eq_zero (orientSign_ne_zero _) hzero)

/-- Helper: if `w ∉ {b, x, y}` has a neighbor `u ∉ {b, x, y}`, then `signedGamma ψ b x y w = 0`
    over EVERY field `K` (no characteristic or triangle-free restriction). -/
theorem gamma_zero_of_external_nb (ψ : WeightNegTwoCochain K G) (hcoc : IsWeightNegTwoCocycle G ψ)
    {b x y w u : Fin n} (hwb : w ≠ b) (hwx : w ≠ x) (hwy : w ≠ y)
    (hwu : G.adj w u = true) (hub : u ≠ b) (hux : u ≠ x) (huy : u ≠ y) :
    signedGamma ψ b x y w = 0 := by
  by_cases hnz : signedGamma ψ b x y w = 0
  · exact hnz
  · exfalso
    have hbu : G.adj b u = true := vicinal_support ψ hcoc hnz hwu hub
    have huw : G.adj u w = true := G.symm w u ▸ hwu
    have heq := edge_pair_eq ψ hcoc b u x y (edgeOf (G := G) huw)
    rw [brVSignedGamma_zero_of_ne huw (Ne.symm hub) (Ne.symm hwb),
        brVSignedGamma_zero_of_ne huw (Ne.symm hux) (Ne.symm hwx),
        brVSignedGamma_zero_of_ne huw (Ne.symm huy) (Ne.symm hwy),
        brVSignedGamma_eq_orient huw,
        CommField.zero_sub, CommField.sub_self, CommField.add_zero] at heq
    have h0 := (CommField.neg_eq_zero_iff _).mp heq
    exact hnz (CommField.eq_zero_of_mul_left_eq_zero (orientSign_ne_zero _) h0)

/-- Helper: if `b ∈ {x, y}`, `w ∉ {x, y}`, and `w` is adjacent to the OTHER endpoint of `{x, y}`,
    then `signedGamma ψ b x y w = 0` over EVERY field `K`. -/
theorem gamma_zero_endpoint_other_nb (ψ : WeightNegTwoCochain K G) (hcoc : IsWeightNegTwoCocycle G ψ)
    {x y w : Fin n} (hxy : x ≠ y) (hwx : w ≠ x) (_hwy : w ≠ y) (hwy_adj : G.adj w y = true) :
    signedGamma ψ x x y w = 0 := by
  have hyw : G.adj y w = true := G.symm w y ▸ hwy_adj
  -- Same-edge equation (b2): η([v_x, v_y], [v_x, v_y]) = 0
  have heq := eq_vve_signed ψ hcoc x y x y (edgeOf (G := G) hyw)
  have hlhs : (if h1 : x.val < y.val ∧ G.adj x y = true then signedEta ψ x y ⟨(x, y), h1⟩ (edgeOf (G := G) hyw)
      else if h2 : y.val < x.val ∧ G.adj y x = true then -(signedEta ψ x y ⟨(y, x), h2⟩ (edgeOf (G := G) hyw))
      else 0) = 0 := by
    split
    · rename_i h1; simp [signedEta, h1, ψ.eta_self]
    · split
      · rename_i h1 h2; simp [signedEta, h1, h2, ψ.eta_self, CommField.neg_zero]
      · rfl
  rw [hlhs,
      brVSignedGamma_zero_of_ne hyw hxy (Ne.symm hwx),
      brVSignedGamma_eq_orient hyw,
      CommField.zero_sub] at heq
  have h0 := (CommField.neg_eq_zero_iff _).mp heq.symm
  exact CommField.eq_zero_of_mul_left_eq_zero (orientSign_ne_zero _) h0

/-- Support Localization `S1` (Triangle-Free Case, ALL characteristics including char 2 and char 3):
    If `δ(G) ≥ 2` and `G` is triangle-free, then `γ(v_b, [v_x, v_y])_w = 0` whenever `w ∉ {b, x, y}`. -/
theorem support_localization_triangleFree (ψ : WeightNegTwoCochain K G)
    (hcoc : IsWeightNegTwoCocycle G ψ) (hδ : G.minDegGeTwo) (htf : G.IsTriangleFree)
    {b x y w : Fin n} (hwb : w ≠ b) (hwx : w ≠ x) (hwy : w ≠ y) :
    signedGamma ψ b x y w = 0 := by
  by_cases hnz : signedGamma ψ b x y w = 0
  · exact hnz
  · exfalso
    -- Ensure {x, y} is an edge (else signedGamma = 0 trivially)
    have hxy_adj : G.adj x y = true := by
      by_cases h : G.adj x y = true
      · exact h
      · exfalso; apply hnz; unfold signedGamma
        have hf : G.adj x y = false := by cases ha : G.adj x y <;> simp_all
        have hf' : G.adj y x = false := G.symm x y ▸ hf
        simp [hf, hf']
    rcases hδ w with ⟨u₁, u₂, hne, hu1, hu2⟩
    by_cases h1 : u₁ ≠ b ∧ u₁ ≠ x ∧ u₁ ≠ y
    · exact hnz (gamma_zero_of_external_nb ψ hcoc hwb hwx hwy hu1 h1.1 h1.2.1 h1.2.2)
    by_cases h2 : u₂ ≠ b ∧ u₂ ≠ x ∧ u₂ ≠ y
    · exact hnz (gamma_zero_of_external_nb ψ hcoc hwb hwx hwy hu2 h2.1 h2.2.1 h2.2.2)
    -- Now both u₁, u₂ ∈ {b, x, y} and u₁ ≠ u₂!
    have h1' : u₁ = b ∨ u₁ = x ∨ u₁ = y := by
      by_cases hb : u₁ = b
      · exact Or.inl hb
      · by_cases hx : u₁ = x
        · exact Or.inr (Or.inl hx)
        · by_cases hy : u₁ = y
          · exact Or.inr (Or.inr hy)
          · exact absurd ⟨hb, hx, hy⟩ h1
    have h2' : u₂ = b ∨ u₂ = x ∨ u₂ = y := by
      by_cases hb : u₂ = b
      · exact Or.inl hb
      · by_cases hx : u₂ = x
        · exact Or.inr (Or.inl hx)
        · by_cases hy : u₂ = y
          · exact Or.inr (Or.inr hy)
          · exact absurd ⟨hb, hx, hy⟩ h2
    -- Any two distinct vertices in {b, x, y} adjacent to w yield a triangle!
    rcases h1' with rfl | rfl | rfl <;> rcases h2' with rfl | rfl | rfl
    · exact hne rfl
    · have hbx := vicinal_support ψ hcoc hnz hu2 (Ne.symm hne)
      have hcontra := htf u₁ u₂ w hbx (G.symm w u₂ ▸ hu2)
      rw [G.symm u₁ w, hu1] at hcontra; cases hcontra
    · have hby := vicinal_support ψ hcoc hnz hu2 (Ne.symm hne)
      have hcontra := htf u₁ u₂ w hby (G.symm w u₂ ▸ hu2)
      rw [G.symm u₁ w, hu1] at hcontra; cases hcontra
    · have hbx := vicinal_support ψ hcoc hnz hu1 hne
      have hcontra := htf u₂ u₁ w hbx (G.symm w u₁ ▸ hu1)
      rw [G.symm u₂ w, hu2] at hcontra; cases hcontra
    · exact hne rfl
    · have hcontra := htf u₁ u₂ w hxy_adj (G.symm w u₂ ▸ hu2)
      rw [G.symm u₁ w, hu1] at hcontra; cases hcontra
    · have hby := vicinal_support ψ hcoc hnz hu1 hne
      have hcontra := htf u₂ u₁ w hby (G.symm w u₁ ▸ hu1)
      rw [G.symm u₂ w, hu2] at hcontra; cases hcontra
    · have hcontra := htf u₂ u₁ w hxy_adj (G.symm w u₁ ▸ hu1)
      rw [G.symm u₂ w, hu2] at hcontra; cases hcontra
    · exact hne rfl

end SupportLocalization

/-- Support Localization `S1` (Characteristic ≠ 3, ALL graphs with `δ(G) ≥ 2`):
    If `δ(G) ≥ 2` and `char K ≠ 3`, then `γ(v_b, [v_x, v_y])_w = 0` whenever `w ∉ {b, x, y}`. -/
theorem support_localization_charNeThree {K : Type u} [FieldNotThree K] {n : Nat} {G : SimpleGraph n}
    (ψ : WeightNegTwoCochain K G) (hcoc : IsWeightNegTwoCocycle G ψ) (hδ : G.minDegGeTwo)
    {b x y w : Fin n} (hwb : w ≠ b) (hwx : w ≠ x) (hwy : w ≠ y) :
    signedGamma ψ b x y w = 0 := by
  by_cases hnz : signedGamma ψ b x y w = 0
  · exact hnz
  · exfalso
    have hxy_adj : G.adj x y = true := by
      by_cases h : G.adj x y = true
      · exact h
      · exfalso; apply hnz; unfold signedGamma
        have hf : G.adj x y = false := by cases ha : G.adj x y <;> simp_all
        have hf' : G.adj y x = false := G.symm x y ▸ hf
        simp [hf, hf']
    have hxy : x ≠ y := G.ne_of_adj hxy_adj
    rcases hδ w with ⟨u₁, u₂, hne, hu1, hu2⟩
    by_cases h1 : u₁ ≠ b ∧ u₁ ≠ x ∧ u₁ ≠ y
    · exact hnz (gamma_zero_of_external_nb ψ hcoc hwb hwx hwy hu1 h1.1 h1.2.1 h1.2.2)
    by_cases h2 : u₂ ≠ b ∧ u₂ ≠ x ∧ u₂ ≠ y
    · exact hnz (gamma_zero_of_external_nb ψ hcoc hwb hwx hwy hu2 h2.1 h2.2.1 h2.2.2)
    have h1' : u₁ = b ∨ u₁ = x ∨ u₁ = y := by
      by_cases hb : u₁ = b
      · exact Or.inl hb
      · by_cases hx : u₁ = x
        · exact Or.inr (Or.inl hx)
        · by_cases hy : u₁ = y
          · exact Or.inr (Or.inr hy)
          · exact absurd ⟨hb, hx, hy⟩ h1
    have h2' : u₂ = b ∨ u₂ = x ∨ u₂ = y := by
      by_cases hb : u₂ = b
      · exact Or.inl hb
      · by_cases hx : u₂ = x
        · exact Or.inr (Or.inl hx)
        · by_cases hy : u₂ = y
          · exact Or.inr (Or.inr hy)
          · exact absurd ⟨hb, hx, hy⟩ h2
    by_cases hbx_eq : b = x
    · subst hbx_eq
      have hwy_adj : G.adj w y = true := by
        rcases h1' with rfl | rfl | rfl <;> rcases h2' with rfl | rfl | rfl <;>
          first | exact absurd rfl hne | exact hu1 | exact hu2
      exact hnz (gamma_zero_endpoint_other_nb ψ hcoc hxy hwx hwy hwy_adj)
    by_cases hby_eq : b = y
    · subst hby_eq
      have hwx_adj : G.adj w x = true := by
        rcases h1' with rfl | rfl | rfl <;> rcases h2' with rfl | rfl | rfl <;>
          first | exact absurd rfl hne | exact hu1 | exact hu2
      have h0 := gamma_zero_endpoint_other_nb ψ hcoc (Ne.symm hxy) hwy hwx hwx_adj
      rw [signedGamma_antisymm] at h0
      exact hnz ((CommField.neg_eq_zero_iff _).mp h0)
    have htri_step : ∀ {p q r : Fin n},
        p ≠ q → q ≠ r → w ≠ p → w ≠ r → G.adj w q = true →
        signedGamma ψ r p q w = signedGamma ψ p q r w := by
      intro p q r hpq hqr hwp hwr hwq_adj
      have hqw : G.adj q w = true := G.symm w q ▸ hwq_adj
      have heq := edge_pair_eq ψ hcoc p q q r (edgeOf (G := G) hqw)
      rw [brVSignedGamma_zero_of_ne hqw hpq (Ne.symm hwp),
          brVSignedGamma_zero_of_ne hqw (Ne.symm hqr) (Ne.symm hwr),
          brVSignedGamma_eq_orient hqw,
          brVSignedGamma_eq_orient hqw,
          CommField.zero_sub, CommField.sub_zero] at heq
      have hdiff : orientSign (K := K) (G := G) hqw *
          (signedGamma ψ r p q w - signedGamma ψ p q r w) = 0 := by
        rw [CommField.mul_sub, CommField.sub_eq_add_neg, CommField.add_comm]
        exact heq
      have hsub := CommField.eq_zero_of_mul_left_eq_zero (orientSign_ne_zero _) hdiff
      exact (CommField.sub_eq_zero_iff _ _).mp hsub
    have hcase_xy : G.adj w x = true → G.adj w y = true → False := by
      intro hwx_a hwy_a
      have he1 : signedGamma ψ y b x w = signedGamma ψ b x y w :=
        htri_step hbx_eq hxy hwb hwy hwx_a
      have he2 : signedGamma ψ x b y w = signedGamma ψ b y x w :=
        htri_step hby_eq (Ne.symm hxy) hwb hwx hwy_a
      have he2' : signedGamma ψ x y b w = signedGamma ψ b x y w := by
        rw [signedGamma_antisymm ψ x b y w, he2, signedGamma_antisymm ψ b x y w,
            CommField.neg_neg]
      have htriple := hcoc.eq_vvv b x y w
      rw [he1, he2'] at htriple
      exact hnz (FieldNotThree.eq_zero_of_add_three_eq_zero htriple)
    have hcase_bx : G.adj w b = true → G.adj w x = true → False := by
      intro hwb_a hwx_a
      have he1 : signedGamma ψ y b x w = signedGamma ψ b x y w :=
        htri_step hbx_eq hxy hwb hwy hwx_a
      have he2 : signedGamma ψ x y b w = signedGamma ψ y b x w :=
        htri_step (Ne.symm hby_eq) hbx_eq hwy hwx hwb_a
      have htriple := hcoc.eq_vvv b x y w
      rw [he2, he1] at htriple
      exact hnz (FieldNotThree.eq_zero_of_add_three_eq_zero htriple)
    have hcase_by : G.adj w b = true → G.adj w y = true → False := by
      intro hwb_a hwy_a
      have he1 : signedGamma ψ x b y w = signedGamma ψ b y x w :=
        htri_step hby_eq (Ne.symm hxy) hwb hwx hwy_a
      have he2 : signedGamma ψ y x b w = signedGamma ψ x b y w :=
        htri_step (Ne.symm hbx_eq) hby_eq hwx hwy hwb_a
      have htriple := hcoc.eq_vvv b y x w
      rw [he2, he1] at htriple
      have hbyx := FieldNotThree.eq_zero_of_add_three_eq_zero htriple
      rw [signedGamma_antisymm ψ b x y w] at hbyx
      exact hnz ((CommField.neg_eq_zero_iff _).mp hbyx)
    rcases h1' with rfl | rfl | rfl <;> rcases h2' with rfl | rfl | rfl
    · exact hne rfl
    · exact hcase_bx hu1 hu2
    · exact hcase_by hu1 hu2
    · exact hcase_bx hu2 hu1
    · exact hne rfl
    · exact hcase_xy hu1 hu2
    · exact hcase_by hu2 hu1
    · exact hcase_xy hu2 hu1
    · exact hne rfl

/-! ### Step 3: Scalar Identities `(I1)`–`(I6)` -/

section ScalarIdentities

variable {K : Type u} [CommField K] {n : Nat} {G : SimpleGraph n}

/-- Off-edge / vertex diagonal scalar `c(u; x, y) := γ(v_u, [v_x, v_y])_u`. -/
def diagC (ψ : WeightNegTwoCochain K G) (u x y : Fin n) : K :=
  signedGamma ψ u x y u

/-- Endpoint diagonal scalar `σ(x, y) := γ(v_x, [v_x, v_y])_x`. -/
def sigma (ψ : WeightNegTwoCochain K G) (x y : Fin n) : K :=
  signedGamma ψ x x y x

/-- Endpoint flip scalar `ρ(x, y) := γ(v_x, [v_x, v_y])_y`. -/
def rho (ψ : WeightNegTwoCochain K G) (x y : Fin n) : K :=
  signedGamma ψ x x y y

/-- Identity `(I1)`: `c(x; x, y) + c(y; x, y) = 0` for every edge `{x, y}` (all characteristics). -/
theorem identity_I1_endpoint_diag (ψ : WeightNegTwoCochain K G) (hcoc : IsWeightNegTwoCocycle G ψ)
    {x y : Fin n} (hadj : G.adj x y = true) :
    diagC ψ x x y + diagC ψ y x y = 0 := by
  have heq := eq_vve_signed ψ hcoc x y x y (edgeOf (G := G) hadj)
  have hlhs : (if h1 : x.val < y.val ∧ G.adj x y = true then signedEta ψ x y ⟨(x, y), h1⟩ (edgeOf (G := G) hadj)
      else if h2 : y.val < x.val ∧ G.adj y x = true then -(signedEta ψ x y ⟨(y, x), h2⟩ (edgeOf (G := G) hadj))
      else 0) = 0 := by
    split
    · rename_i h1; simp [signedEta, h1, ψ.eta_self]
    · split
      · rename_i h1 h2; simp [signedEta, h1, h2, ψ.eta_self, CommField.neg_zero]
      · rfl
  rw [hlhs, brVSignedGamma_eq_orient hadj, brVSignedGamma_eq_orient_rev hadj,
      CommField.sub_eq_add_neg, CommField.neg_neg, ← CommField.left_distrib,
      CommField.add_comm] at heq
  exact CommField.eq_zero_of_mul_left_eq_zero (orientSign_ne_zero _) heq.symm

/-- Symmetry of `σ(x, y)` on every edge: `σ(y, x) = σ(x, y)`. -/
theorem sigma_symm (ψ : WeightNegTwoCochain K G) (hcoc : IsWeightNegTwoCocycle G ψ)
    {x y : Fin n} (hadj : G.adj x y = true) :
    sigma ψ y x = sigma ψ x y := by
  unfold sigma
  rw [signedGamma_antisymm ψ y x y y]
  have h := identity_I1_endpoint_diag ψ hcoc hadj
  unfold diagC at h
  rw [CommField.add_comm] at h
  exact CommField.neg_eq_of_add_eq_zero h

/-- Identity `(I2)`: if `b ∉ {x, y}` and `{b, x} ∉ E`, then `γ(v_b, [v_x, v_y])_y = 0`. -/
theorem identity_I2_nonadj_off_edge (ψ : WeightNegTwoCochain K G) (hcoc : IsWeightNegTwoCocycle G ψ)
    {b x y : Fin n} (hadj : G.adj x y = true) (hbx : b ≠ x) (hby : b ≠ y)
    (hno : G.adj b x = false) :
    signedGamma ψ b x y y = 0 := by
  have heq := eq_vve_signed ψ hcoc b x x y (edgeOf (G := G) hadj)
  have hlhs : (if h1 : x.val < y.val ∧ G.adj x y = true then signedEta ψ b x ⟨(x, y), h1⟩ (edgeOf (G := G) hadj)
      else if h2 : y.val < x.val ∧ G.adj y x = true then -(signedEta ψ b x ⟨(y, x), h2⟩ (edgeOf (G := G) hadj))
      else 0) = 0 := by
    split
    · exact signedEta_nonedge ψ hno _ _
    · split
      · rw [signedEta_nonedge ψ hno _ _, CommField.neg_zero]
      · rfl
  rw [hlhs, brVSignedGamma_zero_of_ne hadj hbx hby, brVSignedGamma_eq_orient hadj,
      CommField.zero_sub] at heq
  exact CommField.eq_zero_of_mul_left_eq_zero (orientSign_ne_zero _) ((CommField.neg_eq_zero_iff _).mp heq.symm)

/-- Identity `(I3)`: if `b ∉ {x, y}` and `{b, x} ∈ E`, then `γ(v_b, [v_x, v_y])_y = c(y; b, x) - σ(b, x)`. -/
theorem identity_I3_adj_off_edge (ψ : WeightNegTwoCochain K G) (hcoc : IsWeightNegTwoCocycle G ψ)
    {b x y : Fin n} (hadj : G.adj x y = true) (hbx : b ≠ x) (hby : b ≠ y)
    (hbx_adj : G.adj b x = true) :
    signedGamma ψ b x y y = diagC ψ y b x - sigma ψ b x := by
  have heq := edge_pair_eq ψ hcoc b x x y (edgeOf (G := G) hadj)
  rw [brVSignedGamma_zero_of_ne hadj hbx hby,
      brVSignedGamma_eq_orient hadj,
      brVSignedGamma_eq_orient hadj,
      brVSignedGamma_eq_orient_rev hadj,
      CommField.zero_sub, CommField.sub_eq_add_neg, CommField.neg_neg] at heq
  -- heq : -(s * γ(b,x,y,y)) + (s * γ(y,b,x,y) + s * γ(x,b,x,x)) = 0
  have hi1 := identity_I1_endpoint_diag ψ hcoc hbx_adj
  have hcx : signedGamma ψ x b x x = -(sigma ψ b x) := by
    have h := CommField.neg_eq_of_add_eq_zero hi1
    exact h.symm
  rw [hcx, CommField.mul_neg] at heq
  have hfac : orientSign (K := K) (G := G) hadj *
      ((diagC ψ y b x - sigma ψ b x) - signedGamma ψ b x y y) = 0 := by
    unfold diagC
    rw [CommField.mul_sub, CommField.mul_sub,
        CommField.sub_eq_add_neg, CommField.sub_eq_add_neg, CommField.add_comm]
    exact heq
  have h0 := CommField.eq_zero_of_mul_left_eq_zero (orientSign_ne_zero _) hfac
  exact ((CommField.sub_eq_zero_iff _ _).mp h0).symm

/-- Identity `(I4)`: for vertex-disjoint edges `{a, b}` and `{x, y}`, `c(a; x, y) + c(b; x, y) = 0`. -/
theorem identity_I4_disjoint_edge (ψ : WeightNegTwoCochain K G) (hcoc : IsWeightNegTwoCocycle G ψ)
    {a b x y : Fin n} (hab_adj : G.adj a b = true)
    (hax : a ≠ x) (hay : a ≠ y) (hbx : b ≠ x) (hby : b ≠ y) :
    diagC ψ a x y + diagC ψ b x y = 0 := by
  have heq := edge_pair_eq ψ hcoc a b x y (edgeOf (G := G) hab_adj)
  rw [brVSignedGamma_eq_orient hab_adj,
      brVSignedGamma_eq_orient_rev hab_adj,
      brVSignedGamma_zero_of_ne hab_adj (Ne.symm hax) (Ne.symm hbx),
      brVSignedGamma_zero_of_ne hab_adj (Ne.symm hay) (Ne.symm hby),
      CommField.sub_self, CommField.add_zero,
      CommField.sub_eq_add_neg, CommField.neg_neg, ← CommField.left_distrib,
      CommField.add_comm] at heq
  exact CommField.eq_zero_of_mul_left_eq_zero (orientSign_ne_zero _) heq

/-- Identity `(I5)`: if `b ∈ N_G(y) \ N_G[x]` for an edge `{x, y}`, then `2 · c(b; x, y) = σ(x, y)`. -/
theorem identity_I5_asym_nbhd (ψ : WeightNegTwoCochain K G) (hcoc : IsWeightNegTwoCocycle G ψ)
    {b x y : Fin n} (hadj : G.adj x y = true) (hbx : b ≠ x) (_hby : b ≠ y)
    (hby_adj : G.adj b y = true) (hbx_no : G.adj b x = false) :
    diagC ψ b x y + diagC ψ b x y = sigma ψ x y := by
  -- From triple (b, x, y) at b: γ(b, x, y, b) + γ(x, y, b, b) + γ(y, b, x, b) = 0
  have htrip := hcoc.eq_vvv b x y b
  have hno_g : signedGamma ψ y b x b = 0 := by
    unfold signedGamma
    have hf1 : ¬ (b.val < x.val ∧ G.adj b x = true) := fun h => by rw [hbx_no] at h; cases h.2
    have hf2 : ¬ (x.val < b.val ∧ G.adj x b = true) := fun h => by
      rw [G.symm x b, hbx_no] at h; cases h.2
    rw [dite_false_eq hf1, dite_false_eq hf2]
  rw [hno_g, CommField.zero_add] at htrip
  -- htrip : γ(b, x, y, b) + γ(x, y, b, b) = 0, so γ(x, b, y, b) = -γ(x, y, b, b) = γ(b, x, y, b)!
  have hxg : signedGamma ψ x b y b = diagC ψ b x y := by
    rw [signedGamma_antisymm ψ x y b b]
    have h := CommField.neg_eq_of_add_eq_zero htrip
    rw [← h, CommField.neg_neg]
    rfl
  -- Now edge_pair on {b, y} and {x, y} at edge {b, y}:
  have heq := edge_pair_eq ψ hcoc b y x y (edgeOf (G := G) hby_adj)
  have hxy_ne : x ≠ y := G.ne_of_adj hadj
  rw [brVSignedGamma_eq_orient hby_adj,
      brVSignedGamma_eq_orient_rev hby_adj,
      brVSignedGamma_zero_of_ne hby_adj (Ne.symm hbx) hxy_ne,
      brVSignedGamma_eq_orient_rev hby_adj,
      CommField.zero_sub, CommField.sub_eq_add_neg, CommField.neg_neg, CommField.neg_neg] at heq
  -- heq : (s * γ(y, x, y, y) + s * γ(b, x, y, b)) + s * γ(x, b, y, b) = 0
  have hi1 := identity_I1_endpoint_diag ψ hcoc hadj
  have hcy : signedGamma ψ y x y y = -(sigma ψ x y) := by
    exact (CommField.neg_eq_of_add_eq_zero hi1).symm
  rw [hcy, hxg, ← CommField.left_distrib, ← CommField.left_distrib] at heq
  have hsum := CommField.eq_zero_of_mul_left_eq_zero (orientSign_ne_zero _) heq
  -- -(sigma x y) + diagC b x y + diagC b x y = 0
  rw [CommField.add_assoc] at hsum
  have hneg := CommField.neg_eq_of_add_eq_zero hsum
  rw [CommField.neg_neg] at hneg
  exact hneg.symm

/-- Identity `(I6a)`: if `b ∈ N_G(y) \ N_G[x]` for an edge `{x, y}`, then `ρ(x, y) = 0`. -/
theorem identity_I6a_rho_vanish (ψ : WeightNegTwoCochain K G) (hcoc : IsWeightNegTwoCocycle G ψ)
    {b x y : Fin n} (hadj : G.adj x y = true) (hbx : b ≠ x)
    (hby_adj : G.adj b y = true) (hbx_no : G.adj b x = false) :
    rho ψ x y = 0 := by
  have hxy_ne : x ≠ y := G.ne_of_adj hadj
  have heq := eq_vve_signed ψ hcoc b x x y (edgeOf (G := G) hby_adj)
  have hlhs : (if h1 : x.val < y.val ∧ G.adj x y = true then signedEta ψ b x ⟨(x, y), h1⟩ (edgeOf (G := G) hby_adj)
      else if h2 : y.val < x.val ∧ G.adj y x = true then -(signedEta ψ b x ⟨(y, x), h2⟩ (edgeOf (G := G) hby_adj))
      else 0) = 0 := by
    split
    · exact signedEta_nonedge ψ hbx_no _ _
    · split
      · rw [signedEta_nonedge ψ hbx_no _ _, CommField.neg_zero]
      · rfl
  rw [hlhs, brVSignedGamma_eq_orient hby_adj,
      brVSignedGamma_zero_of_ne hby_adj (Ne.symm hbx) hxy_ne,
      CommField.sub_zero] at heq
  exact CommField.eq_zero_of_mul_left_eq_zero (orientSign_ne_zero _) heq.symm

/-- Identity `(I6b)`: on any triangle `{a, b, c}`, `3 · c(a; b, c) = 0` (exact in all characteristics). -/
theorem identity_I6b_triangle_diag (ψ : WeightNegTwoCochain K G) (hcoc : IsWeightNegTwoCocycle G ψ)
    {a b c : Fin n} (hab : G.adj a b = true) (hbc : G.adj b c = true) (hac : G.adj a c = true) :
    diagC ψ a b c + diagC ψ a b c + diagC ψ a b c = 0 := by
  have hab_ne : a ≠ b := G.ne_of_adj hab
  have hbc_ne : b ≠ c := G.ne_of_adj hbc
  have hac_ne : a ≠ c := G.ne_of_adj hac
  have htrip := hcoc.eq_vvv a b c a
  have h1 : signedGamma ψ b c a a = diagC ψ a b c - sigma ψ b c :=
    identity_I3_adj_off_edge ψ hcoc (G.symm a c ▸ hac) hbc_ne (Ne.symm hab_ne) hbc
  have h2 : signedGamma ψ c a b a = diagC ψ a b c + sigma ψ b c := by
    rw [signedGamma_antisymm ψ c b a a]
    have h2' := identity_I3_adj_off_edge ψ hcoc (G.symm a b ▸ hab) (Ne.symm hbc_ne) (Ne.symm hac_ne) (G.symm b c ▸ hbc)
    rw [h2', CommField.neg_sub, sigma_symm ψ hcoc hbc]
    unfold diagC
    rw [signedGamma_antisymm ψ a b c a, CommField.sub_eq_add_neg, CommField.neg_neg, CommField.add_comm]
  rw [h1, h2] at htrip
  have hcancel : (diagC ψ a b c + sigma ψ b c) + diagC ψ a b c + (diagC ψ a b c - sigma ψ b c) =
      diagC ψ a b c + diagC ψ a b c + diagC ψ a b c := by
    rw [CommField.sub_eq_add_neg]
    calc (diagC ψ a b c + sigma ψ b c) + diagC ψ a b c + (diagC ψ a b c + -(sigma ψ b c))
        = ((diagC ψ a b c + diagC ψ a b c) + sigma ψ b c) + (diagC ψ a b c + -(sigma ψ b c)) := by
          congr 1
          rw [CommField.add_assoc (diagC ψ a b c), CommField.add_comm (sigma ψ b c), ← CommField.add_assoc]
      _ = ((diagC ψ a b c + diagC ψ a b c) + diagC ψ a b c) + (sigma ψ b c + -(sigma ψ b c)) :=
          CommField.add_add_add_comm _ _ _ _
      _ = diagC ψ a b c + diagC ψ a b c + diagC ψ a b c := by
          rw [CommField.add_neg_cancel, CommField.add_zero]
  exact hcancel.symm.trans htrip

/-- Identity `(I6c)`: `ρ(x, y) = ρ(x, z)` whenever `{x, y, z}` is a triangle (all characteristics). -/
theorem identity_I6c_rho_triangle_eq (ψ : WeightNegTwoCochain K G) (hcoc : IsWeightNegTwoCocycle G ψ)
    {x y z : Fin n} (hxy : G.adj x y = true) (hyz : G.adj y z = true) (hxz : G.adj x z = true) :
    rho ψ x y = rho ψ x z := by
  have hxy_ne : x ≠ y := G.ne_of_adj hxy
  have hxz_ne : x ≠ z := G.ne_of_adj hxz
  have heq := edge_pair_eq ψ hcoc x y x z (edgeOf (G := G) hyz)
  rw [brVSignedGamma_zero_of_ne hyz hxy_ne hxz_ne,
      brVSignedGamma_eq_orient hyz,
      brVSignedGamma_zero_of_ne hyz hxy_ne hxz_ne,
      brVSignedGamma_eq_orient_rev hyz,
      CommField.zero_sub, CommField.zero_sub, CommField.neg_neg] at heq
  have hfac : orientSign (K := K) (G := G) hyz * (rho ψ x y - rho ψ x z) = 0 := by
    unfold rho
    rw [CommField.mul_sub, CommField.sub_eq_add_neg, CommField.add_comm]
    exact heq
  exact (CommField.sub_eq_zero_iff _ _).mp (CommField.eq_zero_of_mul_left_eq_zero (orientSign_ne_zero _) hfac)

end ScalarIdentities

/-- Closed-neighborhood consequence of `(I5)` in characteristic 2:
    if `N_G[x] ≠ N_G[y]` (witnessed by `b ∈ N_G[y] \ N_G[x]`), then `σ(x, y) = 0`. -/
theorem identity_I5_charTwo_closed_twins {K : Type u} [CharTwo K] {n : Nat} {G : SimpleGraph n}
    (ψ : WeightNegTwoCochain K G) (hcoc : IsWeightNegTwoCocycle G ψ)
    {b x y : Fin n} (hadj : G.adj x y = true) (hbx : b ≠ x) (hby : b ≠ y)
    (hby_adj : G.adj b y = true) (hbx_no : G.adj b x = false) :
    sigma ψ x y = 0 := by
  have h := identity_I5_asym_nbhd ψ hcoc hadj hbx hby hby_adj hbx_no
  have h2 : diagC ψ b x y + diagC ψ b x y = 0 := by
    calc diagC ψ b x y + diagC ψ b x y
        = (1 : K) * diagC ψ b x y + 1 * diagC ψ b x y := by rw [CommField.one_mul]
      _ = ((1 : K) + 1) * diagC ψ b x y := (CommField.right_distrib 1 1 _).symm
      _ = 0 * diagC ψ b x y := by rw [CharTwo.two_eq_zero]
      _ = 0 := CommField.zero_mul _
  exact h.symm.trans h2

/-- In characteristic ≠ 3, `c(a; b, c) = 0` on every triangle `{a, b, c}`. -/
theorem identity_I6b_triangle_diag_zero {K : Type u} [FieldNotThree K] {n : Nat} {G : SimpleGraph n}
    (ψ : WeightNegTwoCochain K G) (hcoc : IsWeightNegTwoCocycle G ψ)
    {a b c : Fin n} (hab : G.adj a b = true) (hbc : G.adj b c = true) (hac : G.adj a c = true) :
    diagC ψ a b c = 0 :=
  FieldNotThree.eq_zero_of_add_three_eq_zero (identity_I6b_triangle_diag ψ hcoc hab hbc hac)

/-! ### Disjoint Local-Hub Lemma (`|U| ≤ 1`) -/

section DisjointLocalHubs

variable {n : Nat} {G : SimpleGraph n}

/-- Helper: if `Q` is a local hub at `x`, then any vertex `v ≠ x` reachable from `Q`
    without passing through `x` belongs to `Q`. -/
theorem IsLocalHub.mem_of_reachableAvoid {x : Fin n} {Q : Fin n → Prop}
    (hQ : G.IsLocalHub x Q) {u v : Fin n} (hu : Q u) (hreach : G.ReachableAvoid (· = x) u v) :
    Q v := by
  induction hreach with
  | refl _ => exact hu
  | step _ hadj hne ih => exact hQ.closed _ _ ih hne hadj

/-- Helper: if `x₂ ∈ Q₁` where `(x₁, Q₁)` and `(x₂, Q₂)` are local hubs in a connected graph,
    then BOTH `x₁` and `x₂` are universal vertices! -/
theorem universal_of_nested_local_hubs (hconn : G.IsConnected)
    {x₁ x₂ : Fin n} {Q₁ Q₂ : Fin n → Prop}
    (hQ₁ : G.IsLocalHub x₁ Q₁) (hQ₂ : G.IsLocalHub x₂ Q₂)
    (hne : x₁ ≠ x₂) (hmem : Q₁ x₂) :
    G.IsUniversal x₁ ∧ G.IsUniversal x₂ := by
  -- Step 1: prove x₁ ∈ Q₂
  have hx1_in_Q2 : Q₂ x₁ := by
    rcases hQ₂.nonempty with ⟨u, hu⟩
    by_cases hux1 : u = x₁
    · exact hux1 ▸ hu
    · have hx2u : G.adj x₂ u = true := hQ₂.in_nbhd u hu
      have hu_in_Q1 : Q₁ u := hQ₁.closed x₂ u hmem hux1 hx2u
      have hx1u : G.adj x₁ u = true := hQ₁.in_nbhd u hu_in_Q1
      exact hQ₂.closed u x₁ hu hne (G.symm x₁ u ▸ hx1u)
  -- Step 2: prove any vertex v ≠ x₂ lies in Q₂ (hence x₂ is universal)
  have hQ2_all : ∀ v, v ≠ x₂ → Q₂ v := by
    intro v hvx2
    by_cases hv1 : Q₁ v
    · have hx1v : G.adj x₁ v = true := hQ₁.in_nbhd v hv1
      exact hQ₂.closed x₁ v hx1_in_Q2 hvx2 hx1v
    · -- v ∉ Q₁: walk from v to x₁ in G; the first vertex in Q₁ ∪ {x₁} must be x₁!
      have hreach : G.ReachableAvoid (fun _ => False) x₁ v := hconn x₁ v
      -- Prove by induction on path from x₁ to v that every vertex on the path outside Q₁ is in Q₂!
      suffices h : ∀ w, G.ReachableAvoid (fun _ => False) x₁ w → (¬ Q₁ w → Q₂ w) by
        exact h v hreach hv1
      intro w hw
      induction hw with
      | refl _ => intro _; exact hx1_in_Q2
      | @step y z _ hadj _ ih =>
        intro hz_not_Q1
        by_cases hy_Q1 : Q₁ y
        · by_cases hzx1 : z = x₁
          · exact hzx1 ▸ hx1_in_Q2
          · exact absurd (hQ₁.closed y z hy_Q1 hzx1 hadj) hz_not_Q1
        · have hy_Q2 : Q₂ y := ih hy_Q1
          have hzx2 : z ≠ x₂ := fun heq => hz_not_Q1 (heq ▸ hmem)
          exact hQ₂.closed y z hy_Q2 hzx2 hadj
  have hu2 : G.IsUniversal x₂ := fun v hv => hQ₂.in_nbhd v (hQ2_all v hv)
  -- Step 3: symmetric argument gives x₁ universal!
  have hQ1_all : ∀ v, v ≠ x₁ → Q₁ v := by
    intro v hvx1
    by_cases hv2 : Q₂ v
    · have hx2v : G.adj x₂ v = true := hQ₂.in_nbhd v hv2
      exact hQ₁.closed x₂ v hmem hvx1 hx2v
    · -- Since every v ≠ x₂ is in Q₂, ¬ Q₂ v forces v = x₂ ∈ Q₁!
      have hvx2 : v = x₂ := by
        by_cases h : v = x₂
        · exact h
        · exact absurd (hQ2_all v h) hv2
      exact hvx2 ▸ hmem
  have hu1 : G.IsUniversal x₁ := fun v hv => hQ₁.in_nbhd v (hQ1_all v hv)
  exact ⟨hu1, hu2⟩

/-- Disjoint Local-Hub Lemma (`|U| ≤ 1`):
    In any connected graph `G` with at most one universal vertex, any two local-hub pairs
    `(x₁, Q₁)` and `(x₂, Q₂)` with `x₁ ≠ x₂` are completely disjoint:
    `x₂ ∉ Q₁`, `x₁ ∉ Q₂`, and `Q₁ ∩ Q₂ = ∅`. -/
theorem disjoint_local_hubs (hconn : G.IsConnected)
    (hU : ∀ u v : Fin n, G.IsUniversal u → G.IsUniversal v → u = v)
    {x₁ x₂ : Fin n} {Q₁ Q₂ : Fin n → Prop}
    (hQ₁ : G.IsLocalHub x₁ Q₁) (hQ₂ : G.IsLocalHub x₂ Q₂)
    (hne : x₁ ≠ x₂) :
    ¬ Q₁ x₂ ∧ ¬ Q₂ x₁ ∧ ∀ u, ¬ (Q₁ u ∧ Q₂ u) := by
  have h1 : ¬ Q₁ x₂ := by
    intro hmem
    have ⟨hu1, hu2⟩ := universal_of_nested_local_hubs hconn hQ₁ hQ₂ hne hmem
    exact hne (hU x₁ x₂ hu1 hu2)
  have h2 : ¬ Q₂ x₁ := by
    intro hmem
    have ⟨hu2, hu1⟩ := universal_of_nested_local_hubs hconn hQ₂ hQ₁ (Ne.symm hne) hmem
    exact hne (hU x₁ x₂ hu1 hu2)
  refine ⟨h1, h2, ?_⟩
  intro u ⟨hu1, hu2⟩
  have hx2u : G.adj x₂ u = true := hQ₂.in_nbhd u hu2
  exact h1 (hQ₁.closed u x₂ hu1 (Ne.symm hne) (G.symm x₂ u ▸ hx2u))

end DisjointLocalHubs

end GraphDeform
