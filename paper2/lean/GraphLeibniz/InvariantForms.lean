import GraphLeibniz.LieAlgebra

/-!
# Invariant Symmetric Bilinear Forms `(S^2 n_G^*)^{n_G}` and Triangles

Over an arbitrary field `K` (`CommField K`, including `char(K) = 2`), we prove:
1. `mkInvariantSymForm_isInvariant` and `eq_mkInvariantSymForm`: Exact classification of
   `(S^2 n_G^*)^{n_G} ≅ S^2 V_K^* ⊕ K^{T(G)}` in terms of arbitrary symmetric forms on `V_K`
   and one free scalar per triangle of `G`.
2. `isTriangleFree_iff_cartanKoszul_zero`: The cochain-level Cartan–Koszul map
   `Θ(B)(x, y, z) = B([x, y], z)` vanishes identically on `(S^2 n_G^*)^{n_G}` if and
   only if `G` is triangle-free.
-/

namespace GraphLeibniz

section InvariantForms

variable {n : Nat} {K : Type u} [CommField K] {G : SimpleGraph n}

/-- A bilinear form `B : n_G × n_G → K` is symmetric iff `B(x, y) = B(y, x)`. -/
def IsSymForm (B : BilinForm G K) : Prop :=
  ∀ x y : GraphLieAlg G K, B.toFun x y = B.toFun y x

/-- `B ∈ (S^2 n_G^*)^{n_G}` iff `B` is symmetric and `n_G`-invariant:
`B([x, z], y) + B(x, [y, z]) = 0`. -/
def IsInvariantSymForm (G : SimpleGraph n) (B : BilinForm G K) : Prop :=
  IsSymForm B ∧ ∀ x y z : GraphLieAlg G K,
    B.toFun (GraphLieAlg.bracket x z) y + B.toFun x (GraphLieAlg.bracket y z) = 0

/-- Signed edge-vertex coefficient for triangle weights `τ : Fin n → Fin n → Fin n → K`:
`+τ(u, v, w)` when `u < v < w` or `w < u < v`, `-τ(u, w, v)` when `u < w < v`, and `0`
if `{u, v, w}` is not a triangle. -/
def triCoeff (G : SimpleGraph n) (τ : Fin n → Fin n → Fin n → K) (e : Edge G) (w : Fin n) : K :=
  if G.adj e.u w ∧ G.adj e.v w then
    if e.v < w then τ e.u e.v w
    else if e.u < w then -(τ e.u w e.v)
    else τ w e.u e.v
  else 0

theorem triCoeff_of_not_adj {τ : Fin n → Fin n → Fin n → K} {e : Edge G} {w : Fin n}
    (h : ¬ G.adj e.u w ∨ ¬ G.adj e.v w) : triCoeff G τ e w = 0 := by
  unfold triCoeff
  have hnot : ¬ (G.adj e.u w ∧ G.adj e.v w) := by
    rintro ⟨h1, h2⟩; rcases h with h | h; exact h h1; exact h h2
  simp [hnot]

/-- Signed triangle evaluation on `[vertBasis a, vertBasis b]` paired with `c`. -/
def signedEdgeTri (G : SimpleGraph n) (τ : Fin n → Fin n → Fin n → K) (a b c : Fin n) : K :=
  if h : G.adj a b then
    if hlt : a < b then triCoeff G τ ⟨(a, b), ⟨hlt, h⟩⟩ c
    else -(triCoeff G τ ⟨(b, a), ⟨Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt)
      (Fin.val_ne_of_ne (G.ne_of_adj h).symm), G.symm h⟩⟩ c)
  else 0

theorem signedEdgeTri_eq_eval (τ : Fin n → Fin n → Fin n → K) (a b c : Fin n) :
    (edgeSum fun e => (GraphLieAlg.bracket (GraphLieAlg.vertBasis a) (GraphLieAlg.vertBasis b)).edge e *
      triCoeff G τ e c) = signedEdgeTri G τ a b c := by
  unfold signedEdgeTri
  by_cases h : G.adj a b
  · simp only [h, ↓reduceDIte]
    by_cases hlt : a < b
    · simp only [hlt, ↓reduceDIte]
      let e0 : Edge G := ⟨(a, b), ⟨hlt, h⟩⟩
      have hbr : GraphLieAlg.bracket (GraphLieAlg.vertBasis a : GraphLieAlg G K) (GraphLieAlg.vertBasis b) =
          GraphLieAlg.edgeBasis e0 := GraphLieAlg.bracket_vertBasis_edge e0
      rw [hbr]
      have hcongr : ∀ e : Edge G,
          (GraphLieAlg.edgeBasis e0 : GraphLieAlg G K).edge e * triCoeff G τ e c =
          if e = e0 then triCoeff G τ e c else 0 := by
        intro e
        simp only [GraphLieAlg.edgeBasis]
        by_cases he : e = e0
        · subst he; simp [CommField.one_mul]
        · have he' : e0 ≠ e := fun hh => he hh.symm
          simp [he, he', CommField.zero_mul]
      rw [edgeSum_congr hcongr]
      exact edgeSum_ite_eq e0 (fun e => triCoeff G τ e c)
    · simp only [hlt, ↓reduceDIte]
      have hlt' : b < a := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt)
        (Fin.val_ne_of_ne (G.ne_of_adj h).symm)
      let e0 : Edge G := ⟨(b, a), ⟨hlt', G.symm h⟩⟩
      have hbr : GraphLieAlg.bracket (GraphLieAlg.vertBasis a : GraphLieAlg G K) (GraphLieAlg.vertBasis b) =
          -(GraphLieAlg.edgeBasis e0) := GraphLieAlg.bracket_vertBasis_edge_rev e0
      rw [hbr]
      have hcongr : ∀ e : Edge G,
          (-(GraphLieAlg.edgeBasis e0 : GraphLieAlg G K)).edge e * triCoeff G τ e c =
          if e = e0 then -(triCoeff G τ e c) else 0 := by
        intro e
        simp only [GraphLieAlg.neg_edge, GraphLieAlg.edgeBasis]
        by_cases he : e = e0
        · subst he; simp [CommField.neg_one_mul]
        · have he' : e0 ≠ e := fun hh => he hh.symm
          simp [he, he', CommField.neg_zero, CommField.zero_mul]
      rw [edgeSum_congr hcongr]
      exact edgeSum_ite_eq e0 (fun e => -(triCoeff G τ e c))
  · simp only [h, ↓reduceDIte]
    rw [GraphLieAlg.bracket_vertBasis_of_not_adj h]
    rw [edgeSum_congr (g := fun _ => 0) fun e => by simp [CommField.zero_mul]]
    exact edgeSum_zero

theorem signedEdgeTri_anticomm_last (τ : Fin n → Fin n → Fin n → K) (a b c : Fin n) :
    signedEdgeTri G τ a c b + signedEdgeTri G τ b c a = 0 := by
  unfold signedEdgeTri triCoeff
  by_cases hac : G.adj a c
  · by_cases hbc : G.adj b c
    · by_cases hab : G.adj a b
      · have hne_ab : a ≠ b := G.ne_of_adj hab
        have hne_ac : a ≠ c := G.ne_of_adj hac
        have hne_bc : b ≠ c := G.ne_of_adj hbc
        have hba : G.adj b a := G.symm hab
        have hca : G.adj c a := G.symm hac
        have hcb : G.adj c b := G.symm hbc
        rcases SimpleGraph.fin_lt_or_gt hne_ac with h_ac | h_ca
        · rcases SimpleGraph.fin_lt_or_gt hne_bc with h_bc | h_cb
          · rcases SimpleGraph.fin_lt_or_gt hne_ab with h_ab | h_ba
            · have h1 : ¬ (c < b) := Nat.not_lt.mpr (Nat.le_of_lt h_bc)
              have h2 : ¬ (c < a) := Nat.not_lt.mpr (Nat.le_of_lt h_ac)
              have h3 : ¬ (b < a) := Nat.not_lt.mpr (Nat.le_of_lt h_ab)
              simp only [hac, hbc, hab, hba, hcb, hca, h_ac, h_bc, h_ab, h1, h2, h3,
                Edge.u, Edge.v, ↓reduceDIte, ↓reduceIte, and_self]
              exact CommField.neg_add_cancel (τ a b c)
            · have h1 : ¬ (c < b) := Nat.not_lt.mpr (Nat.le_of_lt h_bc)
              have h2 : ¬ (c < a) := Nat.not_lt.mpr (Nat.le_of_lt h_ac)
              have h3 : ¬ (a < b) := Nat.not_lt.mpr (Nat.le_of_lt h_ba)
              simp only [hac, hbc, hab, hba, hcb, hca, h_ac, h_bc, h_ba, h1, h2, h3,
                Edge.u, Edge.v, ↓reduceDIte, ↓reduceIte, and_self]
              exact CommField.add_neg_cancel (τ b a c)
          · have h_ab : a < b := Nat.lt_trans h_ac h_cb
            have h1 : ¬ (b < c) := Nat.not_lt.mpr (Nat.le_of_lt h_cb)
            have h2 : ¬ (b < a) := Nat.not_lt.mpr (Nat.le_of_lt h_ab)
            have h3 : ¬ (c < a) := Nat.not_lt.mpr (Nat.le_of_lt h_ac)
            simp only [hac, hbc, hab, hba, hcb, hca, h_ac, h_cb, h1, h2, h3,
              Edge.u, Edge.v, ↓reduceDIte, ↓reduceIte, and_self]
            exact CommField.add_neg_cancel (τ a c b)
        · rcases SimpleGraph.fin_lt_or_gt hne_bc with h_bc | h_cb
          · have h_ba : b < a := Nat.lt_trans h_bc h_ca
            have h1 : ¬ (a < c) := Nat.not_lt.mpr (Nat.le_of_lt h_ca)
            have h2 : ¬ (a < b) := Nat.not_lt.mpr (Nat.le_of_lt h_ba)
            have h3 : ¬ (c < b) := Nat.not_lt.mpr (Nat.le_of_lt h_bc)
            simp only [hac, hbc, hab, hba, hcb, hca, h_ca, h_bc, h1, h2, h3,
              Edge.u, Edge.v, ↓reduceDIte, ↓reduceIte, and_self]
            exact CommField.neg_add_cancel (τ b c a)
          · rcases SimpleGraph.fin_lt_or_gt hne_ab with h_ab | h_ba
            · have h1 : ¬ (a < c) := Nat.not_lt.mpr (Nat.le_of_lt h_ca)
              have h2 : ¬ (b < c) := Nat.not_lt.mpr (Nat.le_of_lt h_cb)
              have h3 : ¬ (b < a) := Nat.not_lt.mpr (Nat.le_of_lt h_ab)
              simp only [hac, hbc, hab, hba, hcb, hca, h_ca, h_ab, h1, h2, h3,
                Edge.u, Edge.v, ↓reduceDIte, ↓reduceIte, and_self, CommField.neg_neg]
              exact CommField.neg_add_cancel (τ c a b)
            · have h1 : ¬ (a < c) := Nat.not_lt.mpr (Nat.le_of_lt h_ca)
              have h2 : ¬ (b < c) := Nat.not_lt.mpr (Nat.le_of_lt h_cb)
              have h3 : ¬ (a < b) := Nat.not_lt.mpr (Nat.le_of_lt h_ba)
              simp only [hac, hbc, hab, hba, hcb, hca, h_cb, h_ba, h1, h2, h3,
                Edge.u, Edge.v, ↓reduceDIte, ↓reduceIte, and_self, CommField.neg_neg]
              exact CommField.add_neg_cancel (τ c b a)
      · have hba : ¬ G.adj b a := fun h => hab (G.symm h)
        by_cases h_ac : a < c <;> by_cases h_bc : b < c <;>
          simp [hac, hbc, h_ac, h_bc, hab, hba, Edge.u, Edge.v, CommField.neg_zero, CommField.add_zero]
    · have hcb : ¬ G.adj c b := fun h => hbc (G.symm h)
      by_cases h_ac : a < c <;>
        simp [hac, hbc, hcb, h_ac, Edge.u, Edge.v, CommField.neg_zero, CommField.add_zero]
  · have hca : ¬ G.adj c a := fun h => hac (G.symm h)
    by_cases hbc : G.adj b c
    · by_cases h_bc : b < c <;>
        simp [hac, hca, hbc, h_bc, Edge.u, Edge.v, CommField.neg_zero, CommField.add_zero]
    · simp [hac, hbc, CommField.add_zero]

/-- Construct an invariant symmetric bilinear form on `n_G` from a symmetric vertex form
`S : Fin n → Fin n → K` and triangle weights `τ : Fin n → Fin n → Fin n → K`. -/
def mkInvariantSymForm
    (S : Fin n → Fin n → K)
    (τ : Fin n → Fin n → Fin n → K) : BilinForm G K where
  toFun x y :=
    (finSum fun u => finSum fun v => x.vert u * (y.vert v * S u v)) +
    ((edgeSum fun e => finSum fun w => x.edge e * (y.vert w * triCoeff G τ e w)) +
     (finSum fun w => edgeSum fun e => x.vert w * (y.edge e * triCoeff G τ e w)))
  map_add_left x₁ x₂ y := by
    simp only [GraphLieAlg.add_vert, GraphLieAlg.add_edge]
    have h1 : (finSum fun u => finSum fun v => (x₁.vert u + x₂.vert u) * (y.vert v * S u v)) =
        (finSum fun u => finSum fun v => x₁.vert u * (y.vert v * S u v)) +
        (finSum fun u => finSum fun v => x₂.vert u * (y.vert v * S u v)) := by
      rw [← finSum_add]; apply finSum_congr; intro u
      rw [← finSum_add]; apply finSum_congr; intro v
      exact CommField.right_distrib _ _ _
    have h2 : (edgeSum fun e => finSum fun w => (x₁.edge e + x₂.edge e) * (y.vert w * triCoeff G τ e w)) =
        (edgeSum fun e => finSum fun w => x₁.edge e * (y.vert w * triCoeff G τ e w)) +
        (edgeSum fun e => finSum fun w => x₂.edge e * (y.vert w * triCoeff G τ e w)) := by
      rw [← edgeSum_add]; apply edgeSum_congr; intro e
      rw [← finSum_add]; apply finSum_congr; intro w
      exact CommField.right_distrib _ _ _
    have h3 : (finSum fun w => edgeSum fun e => (x₁.vert w + x₂.vert w) * (y.edge e * triCoeff G τ e w)) =
        (finSum fun w => edgeSum fun e => x₁.vert w * (y.edge e * triCoeff G τ e w)) +
        (finSum fun w => edgeSum fun e => x₂.vert w * (y.edge e * triCoeff G τ e w)) := by
      rw [← finSum_add]; apply finSum_congr; intro w
      rw [← edgeSum_add]; apply edgeSum_congr; intro e
      exact CommField.right_distrib _ _ _
    rw [h1, h2, h3]
    rw [CommField.add_add_add_comm (edgeSum _)]
    exact CommField.add_add_add_comm _ _ _ _
  map_add_right x y₁ y₂ := by
    simp only [GraphLieAlg.add_vert, GraphLieAlg.add_edge]
    have h1 : (finSum fun u => finSum fun v => x.vert u * ((y₁.vert v + y₂.vert v) * S u v)) =
        (finSum fun u => finSum fun v => x.vert u * (y₁.vert v * S u v)) +
        (finSum fun u => finSum fun v => x.vert u * (y₂.vert v * S u v)) := by
      rw [← finSum_add]; apply finSum_congr; intro u
      rw [← finSum_add]; apply finSum_congr; intro v
      rw [CommField.right_distrib, CommField.left_distrib]
    have h2 : (edgeSum fun e => finSum fun w => x.edge e * ((y₁.vert w + y₂.vert w) * triCoeff G τ e w)) =
        (edgeSum fun e => finSum fun w => x.edge e * (y₁.vert w * triCoeff G τ e w)) +
        (edgeSum fun e => finSum fun w => x.edge e * (y₂.vert w * triCoeff G τ e w)) := by
      rw [← edgeSum_add]; apply edgeSum_congr; intro e
      rw [← finSum_add]; apply finSum_congr; intro w
      rw [CommField.right_distrib, CommField.left_distrib]
    have h3 : (finSum fun w => edgeSum fun e => x.vert w * ((y₁.edge e + y₂.edge e) * triCoeff G τ e w)) =
        (finSum fun w => edgeSum fun e => x.vert w * (y₁.edge e * triCoeff G τ e w)) +
        (finSum fun w => edgeSum fun e => x.vert w * (y₂.edge e * triCoeff G τ e w)) := by
      rw [← finSum_add]; apply finSum_congr; intro w
      rw [← edgeSum_add]; apply edgeSum_congr; intro e
      rw [CommField.right_distrib, CommField.left_distrib]
    rw [h1, h2, h3]
    rw [CommField.add_add_add_comm (edgeSum _)]
    exact CommField.add_add_add_comm _ _ _ _
  map_smul_left c x y := by
    simp only [GraphLieAlg.smul_vert, GraphLieAlg.smul_edge]
    rw [CommField.left_distrib, CommField.left_distrib]
    congr 1
    · rw [← finSum_mul_left]; apply finSum_congr; intro u
      rw [← finSum_mul_left]; apply finSum_congr; intro v
      exact CommField.mul_assoc _ _ _
    · congr 1
      · rw [← edgeSum_mul_left]; apply edgeSum_congr; intro e
        rw [← finSum_mul_left]; apply finSum_congr; intro w
        exact CommField.mul_assoc _ _ _
      · rw [← finSum_mul_left]; apply finSum_congr; intro w
        rw [← edgeSum_mul_left]; apply edgeSum_congr; intro e
        exact CommField.mul_assoc _ _ _
  map_smul_right c x y := by
    have hmul : ∀ a b d : K, a * ((c * b) * d) = c * (a * (b * d)) := by
      intro a b d
      rw [CommField.mul_assoc c b d, ← CommField.mul_assoc a c,
          CommField.mul_comm a c, CommField.mul_assoc c a]
    simp only [GraphLieAlg.smul_vert, GraphLieAlg.smul_edge]
    rw [CommField.left_distrib, CommField.left_distrib]
    congr 1
    · rw [← finSum_mul_left]; apply finSum_congr; intro u
      rw [← finSum_mul_left]; apply finSum_congr; intro v
      exact hmul _ _ _
    · congr 1
      · rw [← edgeSum_mul_left]; apply edgeSum_congr; intro e
        rw [← finSum_mul_left]; apply finSum_congr; intro w
        exact hmul _ _ _
      · rw [← finSum_mul_left]; apply finSum_congr; intro w
        rw [← edgeSum_mul_left]; apply edgeSum_congr; intro e
        exact hmul _ _ _

theorem mkInvariantSymForm_isSym {S : Fin n → Fin n → K} (hS : ∀ u v, S u v = S v u)
    (τ : Fin n → Fin n → Fin n → K) :
    IsSymForm (mkInvariantSymForm (G := G) S τ) := by
  intro x y
  simp only [mkInvariantSymForm]
  congr 1
  · rw [finSum_swap]
    apply finSum_congr; intro v
    apply finSum_congr; intro u
    rw [hS u v, ← CommField.mul_assoc, CommField.mul_comm (x.vert u) (y.vert v), CommField.mul_assoc]
  · rw [CommField.add_comm]
    congr 1
    · rw [← edgeSum_finSum_swap]
      apply edgeSum_congr; intro e
      apply finSum_congr; intro w
      rw [← CommField.mul_assoc, CommField.mul_comm (x.vert w) (y.edge e), CommField.mul_assoc]
    · rw [edgeSum_finSum_swap]
      apply finSum_congr; intro w
      apply edgeSum_congr; intro e
      rw [← CommField.mul_assoc, CommField.mul_comm (x.edge e) (y.vert w), CommField.mul_assoc]

theorem mkInvariantSymForm_edge_vert (S : Fin n → Fin n → K) (τ : Fin n → Fin n → Fin n → K)
    (e : Edge G) (w : Fin n) :
    (mkInvariantSymForm (G := G) S τ).toFun (GraphLieAlg.edgeBasis e) (GraphLieAlg.vertBasis w) =
      triCoeff G τ e w := by
  simp only [mkInvariantSymForm, GraphLieAlg.vertBasis, GraphLieAlg.edgeBasis]
  have h1 : (finSum fun a => finSum fun b => (0 : K) * (kronecker w b * S a b)) = 0 := by
    rw [finSum_congr (g := fun _ => 0) fun a => by
      rw [finSum_congr (g := fun _ => 0) fun b => CommField.zero_mul _]; exact finSum_zero]
    exact finSum_zero
  have h2 : (edgeSum fun e' => finSum fun b => (if e = e' then (1 : K) else 0) * (kronecker w b * triCoeff G τ e' b)) =
      triCoeff G τ e w := by
    have hinner : ∀ e' : Edge G,
        finSum (fun b => (if e = e' then (1 : K) else 0) * (kronecker w b * triCoeff G τ e' b)) =
        if e' = e then triCoeff G τ e' w else 0 := by
      intro e'
      rw [finSum_mul_left]
      have hw : finSum (fun b => kronecker w b * triCoeff G τ e' b) = triCoeff G τ e' w := by
        rw [finSum_congr fun b => CommField.mul_comm _ _]
        exact finSum_mul_kronecker w (fun b => triCoeff G τ e' b)
      rw [hw]
      by_cases he : e' = e
      · subst he; simp [CommField.one_mul]
      · have he' : e ≠ e' := fun h => he h.symm
        simp [he, he', CommField.zero_mul]
    rw [edgeSum_congr hinner]
    exact edgeSum_ite_eq e (fun e' => triCoeff G τ e' w)
  have h3 : (finSum fun a => edgeSum fun e' => (0 : K) * ((0 : K) * triCoeff G τ e' a)) = 0 := by
    rw [finSum_congr (g := fun _ => 0) fun a => by
      rw [edgeSum_congr (g := fun _ => 0) fun e' => CommField.zero_mul _]; exact edgeSum_zero]
    exact finSum_zero
  rw [h1, h2, h3, CommField.zero_add, CommField.add_zero]

/-- **Theorem 1a (Sufficiency)**: Every `mkInvariantSymForm S τ` (with `S` symmetric) is an
invariant symmetric bilinear form on `n_G`. -/
theorem mkInvariantSymForm_isInvariant {S : Fin n → Fin n → K} (hS : ∀ u v, S u v = S v u)
    (τ : Fin n → Fin n → Fin n → K) :
    IsInvariantSymForm G (mkInvariantSymForm (G := G) S τ) := by
  let B := mkInvariantSymForm (G := G) S τ
  have hsym : IsSymForm B := mkInvariantSymForm_isSym hS τ
  refine ⟨hsym, ?_⟩
  intro x y z
  have hBbr : ∀ a b : GraphLieAlg G K,
      B.toFun (GraphLieAlg.bracket a z) b =
        finSum fun u => finSum fun v => finSum fun w =>
          a.vert u * (b.vert v * (z.vert w * signedEdgeTri G τ u w v)) := by
    intro a b
    have h1 : B.toFun (GraphLieAlg.bracket a z) b =
        edgeSum fun e => finSum fun v =>
          (GraphLieAlg.bracket a z).edge e * (b.vert v * triCoeff G τ e v) := by
      simp only [B, mkInvariantSymForm, GraphLieAlg.bracket_vert]
      have hz1 : (finSum fun u => finSum fun v => (0 : K) * (b.vert v * S u v)) = 0 := by
        rw [finSum_congr (g := fun _ => 0) fun u => by
          rw [finSum_congr (g := fun _ => 0) fun v => CommField.zero_mul _]; exact finSum_zero]
        exact finSum_zero
      have hz2 : (finSum fun w => edgeSum fun e => (0 : K) * (b.edge e * triCoeff G τ e w)) = 0 := by
        rw [finSum_congr (g := fun _ => 0) fun w => by
          rw [edgeSum_congr (g := fun _ => 0) fun e => CommField.zero_mul _]; exact edgeSum_zero]
        exact finSum_zero
      rw [hz1, hz2, CommField.zero_add, CommField.add_zero]
    rw [h1, GraphLieAlg.bracket_decomp a z]
    have hstep1 : ∀ e : Edge G,
        (finSum fun v => (finSumVec fun u => finSumVec fun w =>
          GraphLieAlg.smul (a.vert u * z.vert w)
            (GraphLieAlg.bracket (GraphLieAlg.vertBasis u) (GraphLieAlg.vertBasis w))).edge e *
          (b.vert v * triCoeff G τ e v)) =
        (finSum fun v => finSum fun u => finSum fun w =>
          (a.vert u * z.vert w * (GraphLieAlg.bracket (GraphLieAlg.vertBasis u) (GraphLieAlg.vertBasis w)).edge e) *
            (b.vert v * triCoeff G τ e v)) := by
      intro e
      apply finSum_congr; intro v
      rw [finSumVec_edge, ← finSum_mul_right]
      apply finSum_congr; intro u
      rw [finSumVec_edge, ← finSum_mul_right]
      apply finSum_congr; intro w
      rfl
    rw [edgeSum_congr hstep1, edgeSum_finSum_swap]
    have hpull : ∀ v : Fin n,
        edgeSum (fun e => finSum fun u => finSum fun w =>
          (a.vert u * z.vert w * (GraphLieAlg.bracket (GraphLieAlg.vertBasis u) (GraphLieAlg.vertBasis w)).edge e) *
            (b.vert v * triCoeff G τ e v)) =
        finSum fun u => finSum fun w =>
          a.vert u * (b.vert v * (z.vert w * signedEdgeTri G τ u w v)) := by
      intro v
      rw [edgeSum_finSum_swap]
      apply finSum_congr; intro u
      rw [edgeSum_finSum_swap]
      apply finSum_congr; intro w
      have hfac : ∀ e : Edge G,
          (a.vert u * z.vert w * (GraphLieAlg.bracket (GraphLieAlg.vertBasis u) (GraphLieAlg.vertBasis w)).edge e) *
            (b.vert v * triCoeff G τ e v) =
          (a.vert u * (b.vert v * z.vert w)) *
            ((GraphLieAlg.bracket (GraphLieAlg.vertBasis u) (GraphLieAlg.vertBasis w)).edge e * triCoeff G τ e v) := by
        intro e
        have h4 : ∀ p q r s t : K, (p * q * r) * (s * t) = (p * (s * q)) * (r * t) := by
          intro p q r s t
          calc (p * q * r) * (s * t)
              = (p * q) * (r * (s * t)) := CommField.mul_assoc _ _ _
            _ = (p * q) * ((r * s) * t) := by rw [← CommField.mul_assoc r s t]
            _ = (p * q) * ((s * r) * t) := by rw [CommField.mul_comm r s]
            _ = (p * q) * (s * (r * t)) := by rw [CommField.mul_assoc s r t]
            _ = ((p * q) * s) * (r * t) := (CommField.mul_assoc _ _ _).symm
            _ = (p * (q * s)) * (r * t) := by rw [CommField.mul_assoc p q s]
            _ = (p * (s * q)) * (r * t) := by rw [CommField.mul_comm q s]
        exact h4 _ _ _ _ _
      rw [edgeSum_congr hfac, edgeSum_mul_left, signedEdgeTri_eq_eval,
          CommField.mul_assoc, CommField.mul_assoc]
    rw [finSum_congr hpull, finSum_swap]
  change B.toFun (GraphLieAlg.bracket x z) y + B.toFun x (GraphLieAlg.bracket y z) = 0
  rw [hsym x (GraphLieAlg.bracket y z), hBbr x y, hBbr y x]
  have hswap2 : (finSum fun u => finSum fun v => finSum fun w =>
        y.vert u * (x.vert v * (z.vert w * signedEdgeTri G τ u w v))) =
      (finSum fun u => finSum fun v => finSum fun w =>
        x.vert u * (y.vert v * (z.vert w * signedEdgeTri G τ v w u))) := by
    rw [finSum_swap]
    apply finSum_congr; intro u
    apply finSum_congr; intro v
    apply finSum_congr; intro w
    rw [← CommField.mul_assoc (y.vert v), CommField.mul_comm (y.vert v) (x.vert u), CommField.mul_assoc]
  rw [hswap2, ← finSum_add]
  have hz : ∀ u : Fin n,
      (finSum fun v => finSum fun w => x.vert u * (y.vert v * (z.vert w * signedEdgeTri G τ u w v))) +
      (finSum fun v => finSum fun w => x.vert u * (y.vert v * (z.vert w * signedEdgeTri G τ v w u))) = 0 := by
    intro u
    rw [← finSum_add]
    have hv : ∀ v : Fin n,
        (finSum fun w => x.vert u * (y.vert v * (z.vert w * signedEdgeTri G τ u w v))) +
        (finSum fun w => x.vert u * (y.vert v * (z.vert w * signedEdgeTri G τ v w u))) = 0 := by
      intro v
      rw [← finSum_add]
      rw [finSum_congr (g := fun _ => 0) fun w => by
        rw [← CommField.left_distrib, ← CommField.left_distrib, ← CommField.left_distrib,
            signedEdgeTri_anticomm_last, CommField.mul_zero, CommField.mul_zero, CommField.mul_zero]]
      exact finSum_zero
    rw [finSum_congr hv]
    exact finSum_zero
  rw [finSum_congr hz]
  exact finSum_zero

/-- **Theorem 1b (Necessity / Block Characterization)**: An invariant symmetric bilinear form `B`
on `n_G` vanishes on `E_K × E_K`, vanishes on `(e, w)` whenever `{e.u, e.v, w}` is not a triangle,
and is completely determined on each triangle by a single scalar `B(e_{uv}, w)`. -/
theorem isInvariantSymForm_edge_edge {B : BilinForm G K} (hB : IsInvariantSymForm G B)
    (e₁ e₂ : Edge G) :
    B.toFun (GraphLieAlg.edgeBasis e₁) (GraphLieAlg.edgeBasis e₂) = 0 := by
  have h := hB.2 (GraphLieAlg.vertBasis e₁.u) (GraphLieAlg.edgeBasis e₂) (GraphLieAlg.vertBasis e₁.v)
  rw [GraphLieAlg.bracket_vertBasis_edge, GraphLieAlg.bracket_edgeBasis_left, B.map_zero_right,
      CommField.add_zero] at h
  exact h

theorem isInvariantSymForm_edge_vert_of_not_adj {B : BilinForm G K} (hB : IsInvariantSymForm G B)
    (e : Edge G) (w : Fin n) (h : ¬ G.adj e.u w ∨ ¬ G.adj e.v w) :
    B.toFun (GraphLieAlg.edgeBasis e) (GraphLieAlg.vertBasis w) = 0 := by
  rcases h with hnu | hnv
  · have h1 := hB.2 (GraphLieAlg.vertBasis e.v) (GraphLieAlg.vertBasis w) (GraphLieAlg.vertBasis e.u)
    rw [GraphLieAlg.bracket_vertBasis_edge_rev, B.map_neg_left,
        GraphLieAlg.bracket_vertBasis_of_not_adj (fun h => hnu (G.symm h)),
        B.map_zero_right, CommField.add_zero] at h1
    exact (CommField.neg_eq_zero_iff _).mp h1
  · have h1 := hB.2 (GraphLieAlg.vertBasis e.u) (GraphLieAlg.vertBasis w) (GraphLieAlg.vertBasis e.v)
    rw [GraphLieAlg.bracket_vertBasis_edge,
        GraphLieAlg.bracket_vertBasis_of_not_adj (fun h => hnv (G.symm h)),
        B.map_zero_right, CommField.add_zero] at h1
    exact h1

/-- Extract the canonical triangle tensor `τ_B` from any bilinear form `B`. -/
def formTriWeight (B : BilinForm G K) (u v w : Fin n) : K :=
  if h : u < v ∧ G.adj u v then
    B.toFun (GraphLieAlg.edgeBasis ⟨(u, v), h⟩) (GraphLieAlg.vertBasis w)
  else 0

theorem isInvariantSymForm_edge_vert_eq_triCoeff {B : BilinForm G K} (hB : IsInvariantSymForm G B)
    (e : Edge G) (w : Fin n) :
    B.toFun (GraphLieAlg.edgeBasis e) (GraphLieAlg.vertBasis w) =
      triCoeff G (formTriWeight B) e w := by
  unfold triCoeff
  by_cases hadj : G.adj e.u w ∧ G.adj e.v w
  · simp only [hadj.1, hadj.2, and_self, ↓reduceIte]
    have hne_uw : e.u ≠ w := G.ne_of_adj hadj.1
    by_cases h1 : e.v < w
    · simp only [h1, ↓reduceIte]
      unfold formTriWeight
      have he : e.u < e.v ∧ G.adj e.u e.v := ⟨e.lt, e.adj⟩
      simp only [e.lt, e.adj, and_self, ↓reduceDIte]
      have hsub : (⟨(e.u, e.v), he⟩ : Edge G) = e := Subtype.ext rfl
      rw [hsub]
    · simp only [h1, ↓reduceIte]
      by_cases h2 : e.u < w
      · simp only [h2, ↓reduceIte]
        unfold formTriWeight
        have he_uw : e.u < w ∧ G.adj e.u w := ⟨h2, hadj.1⟩
        simp only [h2, hadj.1, and_self, ↓reduceDIte]
        let e_uw : Edge G := ⟨(e.u, w), he_uw⟩
        have hinv := hB.2 (GraphLieAlg.vertBasis e.v) (GraphLieAlg.vertBasis w) (GraphLieAlg.vertBasis e.u)
        rw [GraphLieAlg.bracket_vertBasis_edge_rev, B.map_neg_left,
            GraphLieAlg.bracket_antisymm (GraphLieAlg.vertBasis w) (GraphLieAlg.vertBasis e.u),
            GraphLieAlg.bracket_vertBasis_of_lt_adj h2 hadj.1, B.map_neg_right,
            hB.1 (GraphLieAlg.vertBasis e.v) (GraphLieAlg.edgeBasis e_uw)] at hinv
        have hpos : B.toFun (GraphLieAlg.edgeBasis e) (GraphLieAlg.vertBasis w) +
            B.toFun (GraphLieAlg.edgeBasis e_uw) (GraphLieAlg.vertBasis e.v) = 0 := by
          rw [← CommField.neg_eq_zero_iff, CommField.neg_add]
          exact hinv
        exact CommField.eq_neg_of_add_eq_zero hpos
      · simp only [h2, ↓reduceIte]
        unfold formTriWeight
        have hwu : w < e.u := Nat.lt_of_le_of_ne (Nat.le_of_not_lt h2) (Fin.val_ne_of_ne hne_uw.symm)
        have he_wu : w < e.u ∧ G.adj w e.u := ⟨hwu, G.symm hadj.1⟩
        simp only [hwu, G.symm hadj.1, and_self, ↓reduceDIte]
        let e_wu : Edge G := ⟨(w, e.u), he_wu⟩
        have hinv := hB.2 (GraphLieAlg.vertBasis e.v) (GraphLieAlg.vertBasis w) (GraphLieAlg.vertBasis e.u)
        rw [GraphLieAlg.bracket_vertBasis_edge_rev, B.map_neg_left,
            GraphLieAlg.bracket_vertBasis_of_lt_adj hwu (G.symm hadj.1),
            hB.1 (GraphLieAlg.vertBasis e.v) (GraphLieAlg.edgeBasis e_wu)] at hinv
        have hneg := CommField.neg_eq_of_add_eq_zero hinv
        rw [CommField.neg_neg] at hneg
        exact hneg
  · simp only [hadj, ↓reduceIte]
    have hnot : ¬ G.adj e.u w ∨ ¬ G.adj e.v w := by
      by_cases hu : G.adj e.u w
      · exact Or.inr fun hv => hadj ⟨hu, hv⟩
      · exact Or.inl hu
    exact isInvariantSymForm_edge_vert_of_not_adj hB e w hnot

/-- **Theorem 1c (Round-Trip Classification)**: Every invariant symmetric bilinear form `B` on `n_G`
is canonically reconstructed from its vertex restriction and triangle weights. -/
theorem eq_mkInvariantSymForm {B : BilinForm G K} (hB : IsInvariantSymForm G B) :
    B = mkInvariantSymForm (G := G)
      (fun u v => B.toFun (GraphLieAlg.vertBasis u) (GraphLieAlg.vertBasis v))
      (formTriWeight B) := by
  ext x y
  rw [B.apply_decomp x y]
  simp only [mkInvariantSymForm]
  have hee : (edgeSum fun e₁ => edgeSum fun e₂ =>
      x.edge e₁ * (y.edge e₂ * B.toFun (GraphLieAlg.edgeBasis e₁) (GraphLieAlg.edgeBasis e₂))) = 0 := by
    rw [edgeSum_congr (g := fun _ => 0) fun e₁ => by
      rw [edgeSum_congr (g := fun _ => 0) fun e₂ => by
        rw [isInvariantSymForm_edge_edge hB e₁ e₂, CommField.mul_zero, CommField.mul_zero]]
      exact edgeSum_zero]
    exact edgeSum_zero
  rw [hee, CommField.add_zero]
  have hev : ∀ e w, B.toFun (GraphLieAlg.edgeBasis e) (GraphLieAlg.vertBasis w) =
      triCoeff G (formTriWeight B) e w := isInvariantSymForm_edge_vert_eq_triCoeff hB
  have hve : ∀ w e, B.toFun (GraphLieAlg.vertBasis w) (GraphLieAlg.edgeBasis e) =
      triCoeff G (formTriWeight B) e w := by
    intro w e
    rw [hB.1, hev e w]
  rw [CommField.add_assoc]
  congr 1
  rw [CommField.add_comm]
  congr 1
  · apply edgeSum_congr; intro e
    apply finSum_congr; intro v
    rw [hev e v]
  · apply finSum_congr; intro u
    apply edgeSum_congr; intro e
    rw [hve u e]

/-- **Theorem 1d (Triangle-Free Criterion for the Cochain-Level Cartan–Koszul Map)**:
The Cartan–Koszul 3-cochain `Θ(B)(x, y, z) = B([x, y], z)` vanishes identically for every
invariant symmetric form `B ∈ (S^2 n_G^*)^{n_G}` if and only if `G` is triangle-free. -/
theorem isTriangleFree_iff_cartanKoszul_zero :
    G.IsTriangleFree ↔
      ∀ B : BilinForm G K, IsInvariantSymForm G B →
        ∀ x y z : GraphLieAlg G K, B.toFun (GraphLieAlg.bracket x y) z = 0 := by
  constructor
  · intro htf B hB x y z
    rw [eq_mkInvariantSymForm hB]
    have htri0 : ∀ e : Edge G, ∀ w : Fin n, triCoeff G (formTriWeight B) e w = 0 := by
      intro e w
      apply triCoeff_of_not_adj
      by_cases hu : G.adj e.u w
      · exact Or.inr fun hv => htf e.u e.v w e.adj hv hu
      · exact Or.inl hu
    simp only [mkInvariantSymForm, GraphLieAlg.bracket_vert]
    have h1 : (finSum fun u => finSum fun v => (0 : K) * (z.vert v *
        B.toFun (GraphLieAlg.vertBasis u) (GraphLieAlg.vertBasis v))) = 0 := by
      rw [finSum_congr (g := fun _ => 0) fun u => by
        rw [finSum_congr (g := fun _ => 0) fun v => CommField.zero_mul _]; exact finSum_zero]
      exact finSum_zero
    have h2 : (edgeSum fun e => finSum fun w => (GraphLieAlg.bracket x y).edge e *
        (z.vert w * triCoeff G (formTriWeight B) e w)) = 0 := by
      rw [edgeSum_congr (g := fun _ => 0) fun e => by
        rw [finSum_congr (g := fun _ => 0) fun w => by rw [htri0 e w, CommField.mul_zero, CommField.mul_zero]]
        exact finSum_zero]
      exact edgeSum_zero
    have h3 : (finSum fun w => edgeSum fun e => (0 : K) * (z.edge e * triCoeff G (formTriWeight B) e w)) = 0 := by
      rw [finSum_congr (g := fun _ => 0) fun w => by
        rw [edgeSum_congr (g := fun _ => 0) fun e => CommField.zero_mul _]; exact edgeSum_zero]
      exact finSum_zero
    rw [h1, h2, h3, CommField.add_zero, CommField.add_zero]
  · intro hzero
    rw [G.isTriangleFree_iff_no_orderedTriangle]
    rintro u v w ⟨huv_lt, hvw_lt, huv, hvw, huw⟩
    let B := mkInvariantSymForm (G := G) (fun _ _ => (0 : K)) (fun _ _ _ => (1 : K))
    have hB : IsInvariantSymForm G B := mkInvariantSymForm_isInvariant (fun _ _ => rfl) _
    let e_uv : Edge G := ⟨(u, v), ⟨huv_lt, huv⟩⟩
    have hval := hzero B hB (GraphLieAlg.vertBasis u) (GraphLieAlg.vertBasis v) (GraphLieAlg.vertBasis w)
    rw [GraphLieAlg.bracket_vertBasis_of_lt_adj huv_lt huv] at hval
    have hev := mkInvariantSymForm_edge_vert (G := G) (fun _ _ => (0 : K)) (fun _ _ _ => (1 : K)) e_uv w
    rw [hev] at hval
    unfold triCoeff at hval
    simp [e_uv, Edge.u, Edge.v, huw, hvw, hvw_lt] at hval
    exact CommField.one_ne_zero hval

end InvariantForms

end GraphLeibniz
