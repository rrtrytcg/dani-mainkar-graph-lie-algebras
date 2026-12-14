import GraphLie.Derivations

/-!
# Biderivations `Bider(n_G)` and Skew-Symmetric Biderivation Rigidity

This file proves:
1. **Theorem 3a (`isBiderivation_iff`, `mkBiderivation_isBiderivation`,
   `eq_mkBiderivation_of_isBiderivation`)**: Complete characterization of all biderivations
   of `n_G`, establishing the canonical isomorphism
   `Bider(n_G) ≅ Inc_K^(2)(V, ≼_G) ⊕ Bil_K(V_K, V_K; E_K)`,
   including `δ(E_K, E_K) = 0` and unique determination of `δ(E_K, V_K)` and `δ(V_K, E_K)`.
2. **Theorem 3b (`skewBider_derived_iff_antichain`)**: Every skew-symmetric biderivation
   of `n_G` takes values in the derived subalgebra `E_K = [n_G, n_G]` (equivalently, is
   central when `G` has no isolated vertices) if and only if `(V, ≼_G)` is an antichain.
-/

namespace GraphLie

section Biderivations

variable {n : Nat} {K : Type u} [CommField K] {G : SimpleGraph n}

/-- A general `K`-bilinear map `δ : n_G × n_G → n_G`. -/
@[ext]
structure BilinMap (G : SimpleGraph n) (K : Type u) [CommField K] where
  toFun : GraphLieAlg G K → GraphLieAlg G K → GraphLieAlg G K
  map_add_left : ∀ x₁ x₂ y, toFun (x₁ + x₂) y = toFun x₁ y + toFun x₂ y
  map_add_right : ∀ x y₁ y₂, toFun x (y₁ + y₂) = toFun x y₁ + toFun x y₂
  map_smul_left : ∀ c x y, toFun (GraphLieAlg.smul c x) y = GraphLieAlg.smul c (toFun x y)
  map_smul_right : ∀ c x y, toFun x (GraphLieAlg.smul c y) = GraphLieAlg.smul c (toFun x y)

namespace BilinMap

def fixRight (δ : BilinMap G K) (y : GraphLieAlg G K) : LinMap G K where
  toFun x := δ.toFun x y
  map_add x₁ x₂ := δ.map_add_left x₁ x₂ y
  map_smul c x := δ.map_smul_left c x y

def fixLeft (δ : BilinMap G K) (x : GraphLieAlg G K) : LinMap G K where
  toFun y := δ.toFun x y
  map_add y₁ y₂ := δ.map_add_right x y₁ y₂
  map_smul c y := δ.map_smul_right c x y

/-- The vertex 3-tensor `T_{w; u, v} = δ(v_u, v_v)_w` of a bilinear map `δ`. -/
def tensorT (δ : BilinMap G K) (w u v : Fin n) : K :=
  (δ.toFun (GraphLieAlg.vertBasis u) (GraphLieAlg.vertBasis v)).vert w

/-- The edge 3-tensor `β_{e; u, v} = δ(v_u, v_v)_e` of a bilinear map `δ`. -/
def tensorBeta (δ : BilinMap G K) (e : Edge G) (u v : Fin n) : K :=
  (δ.toFun (GraphLieAlg.vertBasis u) (GraphLieAlg.vertBasis v)).edge e

end BilinMap

/-- `δ` is a biderivation of `n_G` iff it is a derivation in each argument separately. -/
def IsBiderivation (G : SimpleGraph n) (δ : BilinMap G K) : Prop :=
  (∀ y : GraphLieAlg G K, IsDerivation G (δ.fixRight y)) ∧
  (∀ x : GraphLieAlg G K, IsDerivation G (δ.fixLeft x))

/-- `δ` is skew-symmetric iff `δ(x, y) = -δ(y, x)` for all `x, y`. -/
def IsSkewSymm (δ : BilinMap G K) : Prop :=
  ∀ x y : GraphLieAlg G K, δ.toFun x y = -(δ.toFun y x)

/-- The space `Inc_K^(2)(V, ≼_G)` of 3-tensors supported on common lower bounds
`w ≼_G u` and `w ≼_G v`. -/
def InVicinalInc2 (G : SimpleGraph n) (T : Fin n → Fin n → Fin n → K) : Prop :=
  ∀ w u v : Fin n, (¬ G.VicinalLe w u ∨ ¬ G.VicinalLe w v) → T w u v = 0

/-- Construct a `BilinMap` from `(T, β)` via the canonical biderivation formula:
- `δ(x, y)_w = ∑_{u, v} T_{w; u, v} x_u y_v`
- `δ(x, y)_{e'} = ∑_{u, v} β_{e'; u, v} x_u y_v + ∑_{e, v} Â_{e', e}(T(·, ·, v)) x_e y_v
                 + ∑_{u, e} Â_{e', e}(T(·, u, ·)) x_u y_e`. -/
def mkBiderivation
    (T : Fin n → Fin n → Fin n → K)
    (β : Edge G → Fin n → Fin n → K) : BilinMap G K where
  toFun x y :=
    ⟨fun w => finSum fun u => finSum fun v => T w u v * (x.vert u * y.vert v),
     fun e' =>
       (finSum fun u => finSum fun v => β e' u v * (x.vert u * y.vert v)) +
       ((edgeSum fun e => finSum fun v =>
           inducedEdgeMat G (fun w u => T w u v) e' e * (x.edge e * y.vert v)) +
        (finSum fun u => edgeSum fun e =>
           inducedEdgeMat G (fun w v => T w u v) e' e * (x.vert u * y.edge e)))⟩
  map_add_left x₁ x₂ y := by
    ext w
    · simp only [GraphLieAlg.add_vert]
      rw [← finSum_add]
      apply finSum_congr; intro u
      rw [← finSum_add]
      apply finSum_congr; intro v
      rw [CommField.right_distrib, CommField.left_distrib]
    · simp only [GraphLieAlg.add_vert, GraphLieAlg.add_edge]
      have h1 : (finSum fun u => finSum fun v => β w u v * ((x₁.vert u + x₂.vert u) * y.vert v)) =
          (finSum fun u => finSum fun v => β w u v * (x₁.vert u * y.vert v)) +
          (finSum fun u => finSum fun v => β w u v * (x₂.vert u * y.vert v)) := by
        rw [← finSum_add]; apply finSum_congr; intro u
        rw [← finSum_add]; apply finSum_congr; intro v
        rw [CommField.right_distrib, CommField.left_distrib]
      have h2 : (edgeSum fun e => finSum fun v =>
            inducedEdgeMat G (fun a u => T a u v) w e * ((x₁.edge e + x₂.edge e) * y.vert v)) =
          (edgeSum fun e => finSum fun v =>
            inducedEdgeMat G (fun a u => T a u v) w e * (x₁.edge e * y.vert v)) +
          (edgeSum fun e => finSum fun v =>
            inducedEdgeMat G (fun a u => T a u v) w e * (x₂.edge e * y.vert v)) := by
        rw [← edgeSum_add]; apply edgeSum_congr; intro e
        rw [← finSum_add]; apply finSum_congr; intro v
        rw [CommField.right_distrib, CommField.left_distrib]
      have h3 : (finSum fun u => edgeSum fun e =>
            inducedEdgeMat G (fun a v => T a u v) w e * ((x₁.vert u + x₂.vert u) * y.edge e)) =
          (finSum fun u => edgeSum fun e =>
            inducedEdgeMat G (fun a v => T a u v) w e * (x₁.vert u * y.edge e)) +
          (finSum fun u => edgeSum fun e =>
            inducedEdgeMat G (fun a v => T a u v) w e * (x₂.vert u * y.edge e)) := by
        rw [← finSum_add]; apply finSum_congr; intro u
        rw [← edgeSum_add]; apply edgeSum_congr; intro e
        rw [CommField.right_distrib, CommField.left_distrib]
      rw [h1, h2, h3]
      have hrearr : ∀ a1 a2 b1 b2 c1 c2 : K,
          (a1 + a2) + ((b1 + b2) + (c1 + c2)) = (a1 + (b1 + c1)) + (a2 + (b2 + c2)) := by
        intro a1 a2 b1 b2 c1 c2
        have hbc : (b1 + b2) + (c1 + c2) = (b1 + c1) + (b2 + c2) := by
          calc (b1 + b2) + (c1 + c2)
              = b1 + (b2 + (c1 + c2)) := CommField.add_assoc _ _ _
            _ = b1 + ((b2 + c1) + c2) := by rw [← CommField.add_assoc b2]
            _ = b1 + ((c1 + b2) + c2) := by rw [CommField.add_comm b2 c1]
            _ = b1 + (c1 + (b2 + c2)) := by rw [CommField.add_assoc]
            _ = (b1 + c1) + (b2 + c2) := by rw [← CommField.add_assoc]
        rw [hbc]
        calc (a1 + a2) + ((b1 + c1) + (b2 + c2))
            = a1 + (a2 + ((b1 + c1) + (b2 + c2))) := CommField.add_assoc _ _ _
          _ = a1 + ((a2 + (b1 + c1)) + (b2 + c2)) := by rw [← CommField.add_assoc a2]
          _ = a1 + (((b1 + c1) + a2) + (b2 + c2)) := by rw [CommField.add_comm a2 (b1 + c1)]
          _ = a1 + ((b1 + c1) + (a2 + (b2 + c2))) := by rw [CommField.add_assoc]
          _ = (a1 + (b1 + c1)) + (a2 + (b2 + c2)) := by rw [← CommField.add_assoc]
      exact hrearr _ _ _ _ _ _
  map_add_right x y₁ y₂ := by
    ext w
    · simp only [GraphLieAlg.add_vert]
      rw [← finSum_add]
      apply finSum_congr; intro u
      rw [← finSum_add]
      apply finSum_congr; intro v
      rw [CommField.left_distrib, CommField.left_distrib]
    · simp only [GraphLieAlg.add_vert, GraphLieAlg.add_edge]
      have h1 : (finSum fun u => finSum fun v => β w u v * (x.vert u * (y₁.vert v + y₂.vert v))) =
          (finSum fun u => finSum fun v => β w u v * (x.vert u * y₁.vert v)) +
          (finSum fun u => finSum fun v => β w u v * (x.vert u * y₂.vert v)) := by
        rw [← finSum_add]; apply finSum_congr; intro u
        rw [← finSum_add]; apply finSum_congr; intro v
        rw [CommField.left_distrib, CommField.left_distrib]
      have h2 : (edgeSum fun e => finSum fun v =>
            inducedEdgeMat G (fun a u => T a u v) w e * (x.edge e * (y₁.vert v + y₂.vert v))) =
          (edgeSum fun e => finSum fun v =>
            inducedEdgeMat G (fun a u => T a u v) w e * (x.edge e * y₁.vert v)) +
          (edgeSum fun e => finSum fun v =>
            inducedEdgeMat G (fun a u => T a u v) w e * (x.edge e * y₂.vert v)) := by
        rw [← edgeSum_add]; apply edgeSum_congr; intro e
        rw [← finSum_add]; apply finSum_congr; intro v
        rw [CommField.left_distrib, CommField.left_distrib]
      have h3 : (finSum fun u => edgeSum fun e =>
            inducedEdgeMat G (fun a v => T a u v) w e * (x.vert u * (y₁.edge e + y₂.edge e))) =
          (finSum fun u => edgeSum fun e =>
            inducedEdgeMat G (fun a v => T a u v) w e * (x.vert u * y₁.edge e)) +
          (finSum fun u => edgeSum fun e =>
            inducedEdgeMat G (fun a v => T a u v) w e * (x.vert u * y₂.edge e)) := by
        rw [← finSum_add]; apply finSum_congr; intro u
        rw [← edgeSum_add]; apply edgeSum_congr; intro e
        rw [CommField.left_distrib, CommField.left_distrib]
      rw [h1, h2, h3]
      have hrearr : ∀ a1 a2 b1 b2 c1 c2 : K,
          (a1 + a2) + ((b1 + b2) + (c1 + c2)) = (a1 + (b1 + c1)) + (a2 + (b2 + c2)) := by
        intro a1 a2 b1 b2 c1 c2
        have hbc : (b1 + b2) + (c1 + c2) = (b1 + c1) + (b2 + c2) := by
          calc (b1 + b2) + (c1 + c2)
              = b1 + (b2 + (c1 + c2)) := CommField.add_assoc _ _ _
            _ = b1 + ((b2 + c1) + c2) := by rw [← CommField.add_assoc b2]
            _ = b1 + ((c1 + b2) + c2) := by rw [CommField.add_comm b2 c1]
            _ = b1 + (c1 + (b2 + c2)) := by rw [CommField.add_assoc]
            _ = (b1 + c1) + (b2 + c2) := by rw [← CommField.add_assoc]
        rw [hbc]
        calc (a1 + a2) + ((b1 + c1) + (b2 + c2))
            = a1 + (a2 + ((b1 + c1) + (b2 + c2))) := CommField.add_assoc _ _ _
          _ = a1 + ((a2 + (b1 + c1)) + (b2 + c2)) := by rw [← CommField.add_assoc a2]
          _ = a1 + (((b1 + c1) + a2) + (b2 + c2)) := by rw [CommField.add_comm a2 (b1 + c1)]
          _ = a1 + ((b1 + c1) + (a2 + (b2 + c2))) := by rw [CommField.add_assoc]
          _ = (a1 + (b1 + c1)) + (a2 + (b2 + c2)) := by rw [← CommField.add_assoc]
      exact hrearr _ _ _ _ _ _
  map_smul_left c x y := by
    ext w
    · simp only [GraphLieAlg.smul_vert]
      rw [← finSum_mul_left]
      apply finSum_congr; intro u
      rw [← finSum_mul_left]
      apply finSum_congr; intro v
      rw [CommField.mul_assoc c, ← CommField.mul_assoc (T w u v),
          CommField.mul_comm (T w u v) c, CommField.mul_assoc]
    · simp only [GraphLieAlg.smul_vert, GraphLieAlg.smul_edge, CommField.left_distrib]
      congr 1
      · rw [← finSum_mul_left]; apply finSum_congr; intro u
        rw [← finSum_mul_left]; apply finSum_congr; intro v
        rw [CommField.mul_assoc c, ← CommField.mul_assoc (β w u v),
            CommField.mul_comm (β w u v) c, CommField.mul_assoc]
      · congr 1
        · rw [← edgeSum_mul_left]; apply edgeSum_congr; intro e
          rw [← finSum_mul_left]; apply finSum_congr; intro v
          rw [CommField.mul_assoc c, ← CommField.mul_assoc _ c,
              CommField.mul_comm _ c, CommField.mul_assoc]
        · rw [← finSum_mul_left]; apply finSum_congr; intro u
          rw [← edgeSum_mul_left]; apply edgeSum_congr; intro e
          rw [CommField.mul_assoc c, ← CommField.mul_assoc _ c,
              CommField.mul_comm _ c, CommField.mul_assoc]
  map_smul_right c x y := by
    ext w
    · simp only [GraphLieAlg.smul_vert]
      rw [← finSum_mul_left]
      apply finSum_congr; intro u
      rw [← finSum_mul_left]
      apply finSum_congr; intro v
      rw [← CommField.mul_assoc (x.vert u), CommField.mul_comm (x.vert u) c,
          CommField.mul_assoc c, ← CommField.mul_assoc (T w u v),
          CommField.mul_comm (T w u v) c, CommField.mul_assoc]
    · simp only [GraphLieAlg.smul_vert, GraphLieAlg.smul_edge, CommField.left_distrib]
      congr 1
      · rw [← finSum_mul_left]; apply finSum_congr; intro u
        rw [← finSum_mul_left]; apply finSum_congr; intro v
        rw [← CommField.mul_assoc (x.vert u), CommField.mul_comm (x.vert u) c,
            CommField.mul_assoc c, ← CommField.mul_assoc (β w u v),
            CommField.mul_comm (β w u v) c, CommField.mul_assoc]
      · congr 1
        · rw [← edgeSum_mul_left]; apply edgeSum_congr; intro e
          rw [← finSum_mul_left]; apply finSum_congr; intro v
          rw [← CommField.mul_assoc (x.edge e), CommField.mul_comm (x.edge e) c,
              CommField.mul_assoc c, ← CommField.mul_assoc _ c,
              CommField.mul_comm _ c, CommField.mul_assoc]
        · rw [← finSum_mul_left]; apply finSum_congr; intro u
          rw [← edgeSum_mul_left]; apply edgeSum_congr; intro e
          rw [← CommField.mul_assoc (x.vert u), CommField.mul_comm (x.vert u) c,
              CommField.mul_assoc c, ← CommField.mul_assoc _ c,
              CommField.mul_comm _ c, CommField.mul_assoc]

/-- Helper: `inducedEdgeMat` is linear in `A` (finite sum version). -/
theorem inducedEdgeMat_finSum {m : Nat} (A : Fin m → Fin n → Fin n → K) (c : Fin m → K)
    (e' e : Edge G) :
    inducedEdgeMat G (fun w u => finSum fun i => A i w u * c i) e' e =
    finSum fun i => inducedEdgeMat G (A i) e' e * c i := by
  unfold inducedEdgeMat
  simp only [CommField.sub_eq_add_neg, CommField.right_distrib, CommField.neg_mul,
    finSum_add, finSum_neg]
  congr 1
  · congr 1
    · rw [← finSum_mul_right]
      exact finSum_congr fun i => by
        rw [CommField.mul_assoc, CommField.mul_comm (c i), ← CommField.mul_assoc]
    · congr 1
      rw [← finSum_mul_right]
      exact finSum_congr fun i => by
        rw [CommField.mul_assoc, CommField.mul_comm (c i), ← CommField.mul_assoc]
  · congr 1
    · rw [← finSum_mul_left]
      exact finSum_congr fun i => by rw [CommField.mul_assoc]
    · congr 1
      rw [← finSum_mul_left]
      exact finSum_congr fun i => by rw [CommField.mul_assoc]

/-- **Forward direction of Theorem 3a**: Every `(T, β)` with `T ∈ Inc_K^(2)(V, ≼_G)`
defines a valid biderivation `mkBiderivation T β` of `n_G`. -/
theorem mkBiderivation_isBiderivation
    {T : Fin n → Fin n → Fin n → K} (hT : InVicinalInc2 G T)
    (β : Edge G → Fin n → Fin n → K) :
    IsBiderivation G (mkBiderivation T β) := by
  constructor
  · -- Fix right argument `y`: `x ↦ (mkBiderivation T β).toFun x y` is a derivation!
    intro y
    rw [isDerivation_iff]
    have hA_eq : ∀ w u, ((mkBiderivation T β).fixRight y).matA w u =
        finSum fun v => T w u v * y.vert v := by
      intro w u
      simp only [LinMap.matA, BilinMap.fixRight, mkBiderivation, GraphLieAlg.vertBasis]
      have hinner : ∀ i : Fin n,
          (finSum fun v => T w i v * (kronecker u i * y.vert v)) =
          kronecker u i * (finSum fun v => T w i v * y.vert v) := by
        intro i
        rw [← finSum_mul_left]
        apply finSum_congr; intro v
        rw [← CommField.mul_assoc (T w i v), CommField.mul_comm (T w i v) (kronecker u i),
            CommField.mul_assoc]
      rw [finSum_congr hinner]
      have hcomm : (finSum fun i => kronecker u i * finSum fun v => T w i v * y.vert v) =
          (finSum fun i => (finSum fun v => T w i v * y.vert v) * kronecker u i) :=
        finSum_congr fun i => CommField.mul_comm _ _
      rw [hcomm]
      exact finSum_mul_kronecker u (fun i => finSum fun v => T w i v * y.vert v)
    refine ⟨?_, ?_, ?_⟩
    · -- C = 0
      intro w e
      simp only [LinMap.matC, BilinMap.fixRight, mkBiderivation, GraphLieAlg.edgeBasis]
      rw [finSum_congr (g := fun _ => 0) (fun u => by
        rw [finSum_congr (g := fun _ => 0) (fun v => by
          rw [CommField.zero_mul, CommField.mul_zero])]
        exact finSum_zero)]
      exact finSum_zero
    · -- A ∈ Inc_K(V, ≼_G)
      intro w u hnot
      rw [hA_eq w u]
      rw [finSum_congr (g := fun _ => 0) (fun v => by
        rw [hT w u v (Or.inl hnot), CommField.zero_mul])]
      exact finSum_zero
    · -- F = inducedEdgeMat G A
      intro e' e
      have hA_fun : ((mkBiderivation T β).fixRight y).matA =
          fun w u => finSum fun v => T w u v * y.vert v := by
        funext w u; exact hA_eq w u
      rw [hA_fun]
      simp only [LinMap.matF, BilinMap.fixRight, mkBiderivation, GraphLieAlg.edgeBasis]
      have hzero1 : (finSum fun u => finSum fun v => β e' u v * ((0 : K) * y.vert v)) = 0 := by
        rw [finSum_congr (g := fun _ => 0) (fun u => by
          rw [finSum_congr (g := fun _ => 0) (fun v => by
            rw [CommField.zero_mul, CommField.mul_zero])]
          exact finSum_zero)]
        exact finSum_zero
      have hzero3 : (finSum fun u => edgeSum fun e1 =>
            inducedEdgeMat G (fun w v => T w u v) e' e1 * ((0 : K) * y.edge e1)) = 0 := by
        rw [finSum_congr (g := fun _ => 0) (fun u => by
          rw [edgeSum_congr (g := fun _ => 0) (fun e1 => by
            rw [CommField.zero_mul, CommField.mul_zero])]
          exact edgeSum_zero)]
        exact finSum_zero
      rw [hzero1, hzero3, CommField.zero_add, CommField.add_zero]
      have hmid : (edgeSum fun e1 => finSum fun v =>
            inducedEdgeMat G (fun w u => T w u v) e' e1 * ((if e = e1 then (1 : K) else 0) * y.vert v)) =
          finSum fun v => inducedEdgeMat G (fun w u => T w u v) e' e * y.vert v := by
        have hcongr : ∀ e1 : Edge G,
            (finSum fun v => inducedEdgeMat G (fun w u => T w u v) e' e1 *
              ((if e = e1 then (1 : K) else 0) * y.vert v)) =
            if e1 = e then finSum fun v => inducedEdgeMat G (fun w u => T w u v) e' e1 * y.vert v else 0 := by
          intro e1
          by_cases he : e1 = e
          · subst he
            simp only [↓reduceIte, CommField.one_mul]
          · have he' : e ≠ e1 := fun h => he h.symm
            simp only [he, he', ↓reduceIte, CommField.zero_mul, CommField.mul_zero]
            exact finSum_zero
        rw [edgeSum_congr hcongr]
        exact edgeSum_ite_eq e _
      rw [hmid]
      exact (inducedEdgeMat_finSum (fun v w u => T w u v) y.vert e' e).symm
  · -- Fix left argument `x`: `y ↦ (mkBiderivation T β).toFun x y` is a derivation!
    intro x
    rw [isDerivation_iff]
    have hA_eq : ∀ w v, ((mkBiderivation T β).fixLeft x).matA w v =
        finSum fun u => T w u v * x.vert u := by
      intro w v
      simp only [LinMap.matA, BilinMap.fixLeft, mkBiderivation, GraphLieAlg.vertBasis]
      apply finSum_congr; intro u
      have hinner : (finSum fun j => T w u j * (x.vert u * kronecker v j)) =
          finSum fun j => (T w u j * x.vert u) * kronecker v j :=
        finSum_congr fun j => (CommField.mul_assoc _ _ _).symm
      rw [hinner]
      exact finSum_mul_kronecker v (fun j => T w u j * x.vert u)
    refine ⟨?_, ?_, ?_⟩
    · -- C = 0
      intro w e
      simp only [LinMap.matC, BilinMap.fixLeft, mkBiderivation, GraphLieAlg.edgeBasis]
      rw [finSum_congr (g := fun _ => 0) (fun u => by
        rw [finSum_congr (g := fun _ => 0) (fun v => by
          rw [CommField.mul_zero, CommField.mul_zero])]
        exact finSum_zero)]
      exact finSum_zero
    · -- A ∈ Inc_K(V, ≼_G)
      intro w v hnot
      rw [hA_eq w v]
      rw [finSum_congr (g := fun _ => 0) (fun u => by
        rw [hT w u v (Or.inr hnot), CommField.zero_mul])]
      exact finSum_zero
    · -- F = inducedEdgeMat G A
      intro e' e
      have hA_fun : ((mkBiderivation T β).fixLeft x).matA =
          fun w v => finSum fun u => T w u v * x.vert u := by
        funext w v; exact hA_eq w v
      rw [hA_fun]
      simp only [LinMap.matF, BilinMap.fixLeft, mkBiderivation, GraphLieAlg.edgeBasis]
      have hzero1 : (finSum fun u => finSum fun v => β e' u v * (x.vert u * (0 : K))) = 0 := by
        rw [finSum_congr (g := fun _ => 0) (fun u => by
          rw [finSum_congr (g := fun _ => 0) (fun v => by
            rw [CommField.mul_zero, CommField.mul_zero])]
          exact finSum_zero)]
        exact finSum_zero
      have hzero2 : (edgeSum fun e1 => finSum fun v =>
            inducedEdgeMat G (fun w u => T w u v) e' e1 * (x.edge e1 * (0 : K))) = 0 := by
        rw [edgeSum_congr (g := fun _ => 0) (fun e1 => by
          rw [finSum_congr (g := fun _ => 0) (fun v => by
            rw [CommField.mul_zero, CommField.mul_zero])]
          exact finSum_zero)]
        exact edgeSum_zero
      rw [hzero1, hzero2, CommField.zero_add, CommField.zero_add]
      have hmid : (finSum fun u => edgeSum fun e1 =>
            inducedEdgeMat G (fun w v => T w u v) e' e1 * (x.vert u * (if e = e1 then (1 : K) else 0))) =
          finSum fun u => inducedEdgeMat G (fun w v => T w u v) e' e * x.vert u := by
        apply finSum_congr; intro u
        have hcongr : ∀ e1 : Edge G,
            inducedEdgeMat G (fun w v => T w u v) e' e1 * (x.vert u * (if e = e1 then (1 : K) else 0)) =
            if e1 = e then inducedEdgeMat G (fun w v => T w u v) e' e1 * x.vert u else 0 := by
          intro e1
          by_cases he : e1 = e
          · subst he; simp only [↓reduceIte, CommField.mul_one]
          · have he' : e ≠ e1 := fun h => he h.symm
            simp only [he, he', ↓reduceIte, CommField.mul_zero]
        rw [edgeSum_congr hcongr]
        exact edgeSum_ite_eq e _
      rw [hmid]
      exact (inducedEdgeMat_finSum (fun u w v => T w u v) x.vert e' e).symm

/-- **Theorem 3a (Reverse direction / Complete Characterization of `Bider(n_G)`)**:
Every biderivation `δ` of `n_G` has `tensorT δ ∈ Inc_K^(2)(V, ≼_G)`, vanishes on `E_K × E_K`,
and equals `mkBiderivation δ.tensorT δ.tensorBeta`. -/
theorem isBiderivation_tensorT_in_vicinalInc2 {δ : BilinMap G K} (hδ : IsBiderivation G δ) :
    InVicinalInc2 G δ.tensorT := by
  intro w u v hnot
  rcases hnot with hnu | hnv
  · exact ((isDerivation_iff (δ.fixRight (GraphLieAlg.vertBasis v))).mp (hδ.1 _)).2.1 w u hnu
  · exact ((isDerivation_iff (δ.fixLeft (GraphLieAlg.vertBasis u))).mp (hδ.2 _)).2.1 w v hnv

theorem isBiderivation_edge_edge {δ : BilinMap G K} (hδ : IsBiderivation G δ)
    (e₁ e₂ : Edge G) :
    δ.toFun (GraphLieAlg.edgeBasis e₁) (GraphLieAlg.edgeBasis e₂) = 0 := by
  have h1 := hδ.1 (GraphLieAlg.edgeBasis e₂) (GraphLieAlg.vertBasis e₁.u) (GraphLieAlg.vertBasis e₁.v)
  rw [GraphLieAlg.bracket_vertBasis_edge e₁] at h1
  -- Both `δ(v_{e₁.u}, e₂)` and `δ(v_{e₁.v}, e₂)` lie in `E_K` (zero vertex component), hence are central!
  have hcent1 : ∀ w, (δ.toFun (GraphLieAlg.vertBasis e₁.u) (GraphLieAlg.edgeBasis e₂)).vert w = 0 :=
    fun w => ((isDerivation_iff (δ.fixLeft (GraphLieAlg.vertBasis e₁.u))).mp (hδ.2 _)).1 w e₂
  have hcent2 : ∀ w, (δ.toFun (GraphLieAlg.vertBasis e₁.v) (GraphLieAlg.edgeBasis e₂)).vert w = 0 :=
    fun w => ((isDerivation_iff (δ.fixLeft (GraphLieAlg.vertBasis e₁.v))).mp (hδ.2 _)).1 w e₂
  simp only [BilinMap.fixRight] at h1
  rw [h1]
  ext i
  · simp [CommField.zero_add]
  · simp only [GraphLieAlg.add_edge, GraphLieAlg.bracket_edge, GraphLieAlg.zero_edge,
      hcent1, hcent2, CommField.zero_mul, CommField.mul_zero, CommField.sub_self,
      CommField.zero_add]

theorem eq_mkBiderivation_of_isBiderivation {δ : BilinMap G K} (hδ : IsBiderivation G δ) :
    δ = mkBiderivation δ.tensorT δ.tensorBeta := by
  have hT := isBiderivation_tensorT_in_vicinalInc2 hδ
  have hmk := mkBiderivation_isBiderivation hT δ.tensorBeta
  -- Show `δ.toFun x y = (mkBiderivation δ.tensorT δ.tensorBeta).toFun x y` for all `x, y`
  -- by checking equality on the basis `(vertBasis, edgeBasis) × (vertBasis, edgeBasis)`!
  have hvv : ∀ u v : Fin n,
      δ.toFun (GraphLieAlg.vertBasis u) (GraphLieAlg.vertBasis v) =
      (mkBiderivation δ.tensorT δ.tensorBeta).toFun (GraphLieAlg.vertBasis u) (GraphLieAlg.vertBasis v) := by
    intro u v
    ext w
    · dsimp only [mkBiderivation]
      have h1 : ∀ i : Fin n,
          (finSum fun j => δ.tensorT w i j *
            ((GraphLieAlg.vertBasis (G := G) u).vert i * (GraphLieAlg.vertBasis (G := G) v).vert j)) =
          δ.tensorT w i v * kronecker u i := by
        intro i
        have hcongr : ∀ j : Fin n,
            δ.tensorT w i j * ((GraphLieAlg.vertBasis (G := G) u).vert i * (GraphLieAlg.vertBasis (G := G) v).vert j) =
            (δ.tensorT w i j * kronecker u i) * kronecker v j :=
          fun j => (CommField.mul_assoc _ _ _).symm
        rw [finSum_congr hcongr]
        exact finSum_mul_kronecker v (fun j => δ.tensorT w i j * kronecker u i)
      rw [finSum_congr h1]
      exact (finSum_mul_kronecker u (fun i => δ.tensorT w i v)).symm
    · dsimp only [mkBiderivation]
      have hzero2 : (edgeSum fun e => finSum fun j =>
            inducedEdgeMat G (fun a i => δ.tensorT a i j) w e *
              ((GraphLieAlg.vertBasis (G := G) u).edge e * (GraphLieAlg.vertBasis (G := G) v).vert j)) = 0 := by
        rw [edgeSum_congr (g := fun _ => 0) (fun e => by
          rw [finSum_congr (g := fun _ => 0) (fun j => by
            simp only [GraphLieAlg.vertBasis, CommField.zero_mul, CommField.mul_zero])]
          exact finSum_zero)]
        exact edgeSum_zero
      have hzero3 : (finSum fun i => edgeSum fun e =>
            inducedEdgeMat G (fun a j => δ.tensorT a i j) w e *
              ((GraphLieAlg.vertBasis (G := G) u).vert i * (GraphLieAlg.vertBasis (G := G) v).edge e)) = 0 := by
        rw [finSum_congr (g := fun _ => 0) (fun i => by
          rw [edgeSum_congr (g := fun _ => 0) (fun e => by
            simp only [GraphLieAlg.vertBasis, CommField.mul_zero])]
          exact edgeSum_zero)]
        exact finSum_zero
      rw [hzero2, hzero3, CommField.zero_add, CommField.add_zero]
      have h1 : ∀ i : Fin n,
          (finSum fun j => δ.tensorBeta w i j *
            ((GraphLieAlg.vertBasis (G := G) u).vert i * (GraphLieAlg.vertBasis (G := G) v).vert j)) =
          δ.tensorBeta w i v * kronecker u i := by
        intro i
        have hcongr : ∀ j : Fin n,
            δ.tensorBeta w i j * ((GraphLieAlg.vertBasis (G := G) u).vert i * (GraphLieAlg.vertBasis (G := G) v).vert j) =
            (δ.tensorBeta w i j * kronecker u i) * kronecker v j :=
          fun j => (CommField.mul_assoc _ _ _).symm
        rw [finSum_congr hcongr]
        exact finSum_mul_kronecker v (fun j => δ.tensorBeta w i j * kronecker u i)
      rw [finSum_congr h1]
      exact (finSum_mul_kronecker u (fun i => δ.tensorBeta w i v)).symm
  have hev : ∀ (e : Edge G) (v : Fin n),
      δ.toFun (GraphLieAlg.edgeBasis e) (GraphLieAlg.vertBasis v) =
      (mkBiderivation δ.tensorT δ.tensorBeta).toFun (GraphLieAlg.edgeBasis e) (GraphLieAlg.vertBasis v) := by
    intro e v
    rw [← GraphLieAlg.bracket_vertBasis_edge e]
    change (δ.fixRight (GraphLieAlg.vertBasis v)).toFun _ =
           ((mkBiderivation δ.tensorT δ.tensorBeta).fixRight (GraphLieAlg.vertBasis v)).toFun _
    rw [hδ.1 (GraphLieAlg.vertBasis v) (GraphLieAlg.vertBasis e.u) (GraphLieAlg.vertBasis e.v)]
    rw [hmk.1 (GraphLieAlg.vertBasis v) (GraphLieAlg.vertBasis e.u) (GraphLieAlg.vertBasis e.v)]
    simp only [BilinMap.fixRight]
    rw [hvv e.u v, hvv e.v v]
  have hve : ∀ (u : Fin n) (e : Edge G),
      δ.toFun (GraphLieAlg.vertBasis u) (GraphLieAlg.edgeBasis e) =
      (mkBiderivation δ.tensorT δ.tensorBeta).toFun (GraphLieAlg.vertBasis u) (GraphLieAlg.edgeBasis e) := by
    intro u e
    rw [← GraphLieAlg.bracket_vertBasis_edge e]
    change (δ.fixLeft (GraphLieAlg.vertBasis u)).toFun _ =
           ((mkBiderivation δ.tensorT δ.tensorBeta).fixLeft (GraphLieAlg.vertBasis u)).toFun _
    rw [hδ.2 (GraphLieAlg.vertBasis u) (GraphLieAlg.vertBasis e.u) (GraphLieAlg.vertBasis e.v)]
    rw [hmk.2 (GraphLieAlg.vertBasis u) (GraphLieAlg.vertBasis e.u) (GraphLieAlg.vertBasis e.v)]
    simp only [BilinMap.fixLeft]
    rw [hvv u e.u, hvv u e.v]
  have hee : ∀ e₁ e₂ : Edge G,
      δ.toFun (GraphLieAlg.edgeBasis e₁) (GraphLieAlg.edgeBasis e₂) =
      (mkBiderivation δ.tensorT δ.tensorBeta).toFun (GraphLieAlg.edgeBasis e₁) (GraphLieAlg.edgeBasis e₂) := by
    intro e₁ e₂
    rw [isBiderivation_edge_edge hδ e₁ e₂, isBiderivation_edge_edge hmk e₁ e₂]
  -- Now lift from basis to arbitrary `x, y : GraphLieAlg G K` via `basis_decomp`!
  ext x y w
  · have heq : δ.toFun x y = (mkBiderivation δ.tensorT δ.tensorBeta).toFun x y := by
      have hfix : ∀ b : GraphLieAlg G K,
          (∀ u, δ.toFun (GraphLieAlg.vertBasis u) b =
                (mkBiderivation δ.tensorT δ.tensorBeta).toFun (GraphLieAlg.vertBasis u) b) →
          (∀ e, δ.toFun (GraphLieAlg.edgeBasis e) b =
                (mkBiderivation δ.tensorT δ.tensorBeta).toFun (GraphLieAlg.edgeBasis e) b) →
          δ.toFun x b = (mkBiderivation δ.tensorT δ.tensorBeta).toFun x b := by
        intro b h1 h2
        have hl : δ.fixRight b = (mkBiderivation δ.tensorT δ.tensorBeta).fixRight b := by
          rw [← LinMap.ofBlocks_mat (δ.fixRight b),
              ← LinMap.ofBlocks_mat ((mkBiderivation δ.tensorT δ.tensorBeta).fixRight b)]
          congr 1
          · funext a u; exact congrArg (fun z => z.vert a) (h1 u)
          · funext e u; exact congrArg (fun z => z.edge e) (h1 u)
          · funext a e; exact congrArg (fun z => z.vert a) (h2 e)
          · funext e' e; exact congrArg (fun z => z.edge e') (h2 e)
        exact congrArg (fun f => f.toFun x) hl
      have hr : δ.fixLeft x = (mkBiderivation δ.tensorT δ.tensorBeta).fixLeft x := by
        rw [← LinMap.ofBlocks_mat (δ.fixLeft x),
            ← LinMap.ofBlocks_mat ((mkBiderivation δ.tensorT δ.tensorBeta).fixLeft x)]
        congr 1
        · funext a v; exact congrArg (fun z => z.vert a) (hfix _ (fun u => hvv u v) (fun e => hev e v))
        · funext e v; exact congrArg (fun z => z.edge e) (hfix _ (fun u => hvv u v) (fun e => hev e v))
        · funext a e; exact congrArg (fun z => z.vert a) (hfix _ (fun u => hve u e) (fun e₁ => hee e₁ e))
        · funext e' e; exact congrArg (fun z => z.edge e') (hfix _ (fun u => hve u e) (fun e₁ => hee e₁ e))
      exact congrArg (fun f => f.toFun y) hr
    exact congrArg (fun z => z.vert w) heq
  · have heq : δ.toFun x y = (mkBiderivation δ.tensorT δ.tensorBeta).toFun x y := by
      have hfix : ∀ b : GraphLieAlg G K,
          (∀ u, δ.toFun (GraphLieAlg.vertBasis u) b =
                (mkBiderivation δ.tensorT δ.tensorBeta).toFun (GraphLieAlg.vertBasis u) b) →
          (∀ e, δ.toFun (GraphLieAlg.edgeBasis e) b =
                (mkBiderivation δ.tensorT δ.tensorBeta).toFun (GraphLieAlg.edgeBasis e) b) →
          δ.toFun x b = (mkBiderivation δ.tensorT δ.tensorBeta).toFun x b := by
        intro b h1 h2
        have hl : δ.fixRight b = (mkBiderivation δ.tensorT δ.tensorBeta).fixRight b := by
          rw [← LinMap.ofBlocks_mat (δ.fixRight b),
              ← LinMap.ofBlocks_mat ((mkBiderivation δ.tensorT δ.tensorBeta).fixRight b)]
          congr 1
          · funext a u; exact congrArg (fun z => z.vert a) (h1 u)
          · funext e u; exact congrArg (fun z => z.edge e) (h1 u)
          · funext a e; exact congrArg (fun z => z.vert a) (h2 e)
          · funext e' e; exact congrArg (fun z => z.edge e') (h2 e)
        exact congrArg (fun f => f.toFun x) hl
      have hr : δ.fixLeft x = (mkBiderivation δ.tensorT δ.tensorBeta).fixLeft x := by
        rw [← LinMap.ofBlocks_mat (δ.fixLeft x),
            ← LinMap.ofBlocks_mat ((mkBiderivation δ.tensorT δ.tensorBeta).fixLeft x)]
        congr 1
        · funext a v; exact congrArg (fun z => z.vert a) (hfix _ (fun u => hvv u v) (fun e => hev e v))
        · funext e v; exact congrArg (fun z => z.edge e) (hfix _ (fun u => hvv u v) (fun e => hev e v))
        · funext a e; exact congrArg (fun z => z.vert a) (hfix _ (fun u => hve u e) (fun e₁ => hee e₁ e))
        · funext e' e; exact congrArg (fun z => z.edge e') (hfix _ (fun u => hve u e) (fun e₁ => hee e₁ e))
      exact congrArg (fun f => f.toFun y) hr
    exact congrArg (fun z => z.edge w) heq

end Biderivations

section SkewBiderivations

variable {n : Nat} {K : Type u} [FieldNotTwo K] {G : SimpleGraph n}

/-- **THEOREM 3b (Skew-Symmetric Biderivation Rigidity Theorem)**:
Every skew-symmetric biderivation of `n_G` takes values in the derived subalgebra
`E_K = [n_G, n_G]` (i.e., has vanishing vertex component) if and only if the vicinal
preorder `(V, ≼_G)` is an antichain. -/
theorem skewBider_derived_iff_antichain :
    (∀ δ : BilinMap G K, IsBiderivation G δ → IsSkewSymm δ →
      ∀ x y : GraphLieAlg G K, ∀ w : Fin n, (δ.toFun x y).vert w = 0) ↔
    G.IsVicinalAntichain := by
  constructor
  · intro hrigid w u hwu
    refine Classical.byContradiction fun hne => ?_
    -- Construct a non-trivial skew-symmetric biderivation supported at `(w; w, u)` and `(w; u, w)`!
    let T : Fin n → Fin n → Fin n → K := fun w' a b =>
      (if w' = w ∧ a = w ∧ b = u then (1 : K) else 0) -
      (if w' = w ∧ a = u ∧ b = w then (1 : K) else 0)
    have hT : InVicinalInc2 G T := by
      intro w' a b hnot
      unfold T
      have h1 : ¬ (w' = w ∧ a = w ∧ b = u) := by
        rintro ⟨rfl, rfl, rfl⟩
        rcases hnot with h1 | h2
        · exact h1 (G.vicinalLe_refl _)
        · exact h2 hwu
      have h2 : ¬ (w' = w ∧ a = u ∧ b = w) := by
        rintro ⟨rfl, rfl, rfl⟩
        rcases hnot with h1 | h2
        · exact h1 hwu
        · exact h2 (G.vicinalLe_refl _)
      simp [h1, h2, CommField.sub_self]
    have hT_skew : ∀ w' a b, T w' a b = -(T w' b a) := by
      intro w' a b
      unfold T
      have hc1 : (w' = w ∧ b = w ∧ a = u) ↔ (w' = w ∧ a = u ∧ b = w) :=
        ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h3, h2⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h3, h2⟩⟩
      have hc2 : (w' = w ∧ b = u ∧ a = w) ↔ (w' = w ∧ a = w ∧ b = u) :=
        ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h3, h2⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h3, h2⟩⟩
      simp only [hc1, hc2, CommField.sub_eq_add_neg, CommField.neg_add, CommField.neg_neg]
      rw [CommField.add_comm]
    let δ : BilinMap G K := mkBiderivation T (fun _ _ _ => 0)
    have hδ_bider : IsBiderivation G δ := mkBiderivation_isBiderivation hT _
    have hδ_skew : IsSkewSymm δ := by
      intro x y
      ext w'
      · simp only [δ, mkBiderivation, GraphLieAlg.neg_vert]
        rw [← finSum_neg, finSum_swap]
        apply finSum_congr; intro a
        rw [← finSum_neg]
        apply finSum_congr; intro b
        rw [hT_skew w' b a, CommField.neg_mul,
            CommField.mul_comm (x.vert b) (y.vert a)]
      · simp only [δ, mkBiderivation, GraphLieAlg.neg_edge]
        have hz1 : (finSum fun u => finSum fun v => (0 : K) * (x.vert u * y.vert v)) = 0 := by
          rw [finSum_congr (g := fun _ => 0) (fun _ => by
            rw [finSum_congr (g := fun _ => 0) (fun _ => CommField.zero_mul _)]
            exact finSum_zero)]
          exact finSum_zero
        have hz2 : (finSum fun u => finSum fun v => (0 : K) * (y.vert u * x.vert v)) = 0 := by
          rw [finSum_congr (g := fun _ => 0) (fun _ => by
            rw [finSum_congr (g := fun _ => 0) (fun _ => CommField.zero_mul _)]
            exact finSum_zero)]
          exact finSum_zero
        rw [hz1, hz2, CommField.zero_add, CommField.zero_add, CommField.neg_add, CommField.add_comm]
        have hind_skew : ∀ (v : Fin n) (e : Edge G),
            inducedEdgeMat G (fun a u => T a u v) w' e =
            -(inducedEdgeMat G (fun a u => T a v u) w' e) := by
          intro v e
          unfold inducedEdgeMat
          simp only [hT_skew _ _ v, CommField.neg_mul, CommField.mul_neg,
            CommField.sub_eq_add_neg, CommField.neg_add, CommField.neg_neg]
        have hedge_swap : ∀ (f : Edge G → Fin n → K),
            (edgeSum fun e => finSum fun v => f e v) =
            (finSum fun v => edgeSum fun e => f e v) := by
          intro f
          unfold edgeSum
          have hpush : ∀ i j : Fin n,
              (if h : i < j ∧ G.adj i j then finSum fun v => f ⟨(i, j), h⟩ v else 0) =
              finSum fun v => if h : i < j ∧ G.adj i j then f ⟨(i, j), h⟩ v else 0 := by
            intro i j; split
            · rfl
            · exact finSum_zero.symm
          rw [finSum_congr fun i => finSum_congr fun j => hpush i j]
          calc (finSum fun i => finSum fun j => finSum fun v => if h : i < j ∧ G.adj i j then f ⟨(i, j), h⟩ v else 0)
              = finSum fun i => finSum fun v => finSum fun j => if h : i < j ∧ G.adj i j then f ⟨(i, j), h⟩ v else 0 :=
                  finSum_congr fun i => finSum_swap _
            _ = finSum fun v => finSum fun i => finSum fun j => if h : i < j ∧ G.adj i j then f ⟨(i, j), h⟩ v else 0 :=
                  finSum_swap _
        have hswap_neg : ∀ (a b : GraphLieAlg G K),
            (edgeSum fun e => finSum fun v =>
              inducedEdgeMat G (fun c u => T c u v) w' e * (a.edge e * b.vert v)) =
            -(finSum fun v => edgeSum fun e =>
              inducedEdgeMat G (fun c u => T c v u) w' e * (b.vert v * a.edge e)) := by
          intro a b
          rw [hedge_swap, ← finSum_neg]
          apply finSum_congr; intro v
          unfold edgeSum
          rw [← finSum_neg]; apply finSum_congr; intro i
          rw [← finSum_neg]; apply finSum_congr; intro j
          split
          · rename_i h
            dsimp only
            rw [hind_skew v ⟨(i, j), h⟩, CommField.neg_mul, CommField.mul_comm (a.edge _) (b.vert v)]
          · exact CommField.neg_zero.symm
        rw [hswap_neg x y, hswap_neg y x, CommField.neg_neg, CommField.add_comm]
    -- Now evaluate `(δ.toFun (vertBasis w) (vertBasis u)).vert w = 1 ≠ 0`!
    have hzero := hrigid δ hδ_bider hδ_skew (GraphLieAlg.vertBasis w) (GraphLieAlg.vertBasis u) w
    have heval : (δ.toFun (GraphLieAlg.vertBasis w) (GraphLieAlg.vertBasis u)).vert w = 1 := by
      simp only [δ, mkBiderivation, GraphLieAlg.vertBasis]
      have h1 : ∀ a : Fin n,
          (finSum fun b => T w a b * (kronecker w a * kronecker u b)) =
          T w a u * kronecker w a := by
        intro a
        have hc : ∀ b : Fin n, T w a b * (kronecker w a * kronecker u b) =
            (T w a b * kronecker w a) * kronecker u b := fun b => (CommField.mul_assoc _ _ _).symm
        rw [finSum_congr hc]
        exact finSum_mul_kronecker u (fun b => T w a b * kronecker w a)
      rw [finSum_congr h1, finSum_mul_kronecker w (fun a => T w a u)]
      unfold T
      have hne' : u ≠ w := fun h => hne h.symm
      simp [hne', CommField.sub_eq_add_neg, CommField.neg_zero, CommField.add_zero]
    rw [heval] at hzero
    exact CommField.one_ne_zero hzero
  · intro hant δ hδ hskew x y w
    rw [eq_mkBiderivation_of_isBiderivation hδ]
    simp only [mkBiderivation]
    have hT := isBiderivation_tensorT_in_vicinalInc2 hδ
    have hTz : ∀ u v : Fin n, δ.tensorT w u v = 0 := by
      intro u v
      by_cases hwu : G.VicinalLe w u
      · by_cases hwv : G.VicinalLe w v
        · have hu : w = u := hant w u hwu
          have hv : w = v := hant w v hwv
          subst hu; subst hv
          -- `δ(v_w, v_w) = -δ(v_w, v_w)` ⇒ `δ.tensorT w w w = 0`!
          have hself := congrArg (fun z => z.vert w) (hskew (GraphLieAlg.vertBasis w) (GraphLieAlg.vertBasis w))
          exact FieldNotTwo.eq_zero_of_eq_neg hself
        · exact hT w u v (Or.inr hwv)
      · exact hT w u v (Or.inl hwu)
    rw [finSum_congr (g := fun _ => 0) (fun u => by
      rw [finSum_congr (g := fun _ => 0) (fun v => by
        rw [hTz u v, CommField.zero_mul])]
      exact finSum_zero)]
    exact finSum_zero

/-- **Corollary 4.4 (Girth ≥ 5 Rigidity)**:
For every finite simple graph `G` of girth ≥ 5 (triangle-free and `C_4`-free) with
minimum degree ≥ 2, `Inc_K(V, ≼_G)` is purely diagonal (abelian) AND every skew-symmetric
biderivation of `n_G` takes values in the derived subalgebra `E_K = [n_G, n_G]`. -/
theorem girth_ge_five_rigidity
    (hC3 : G.IsTriangleFree) (hC4 : G.IsC4Free) (hdeg : G.MinDegAtLeastTwo) :
    (∀ A : Fin n → Fin n → K, InVicinalInc G A → ∀ w u : Fin n, w ≠ u → A w u = 0) ∧
    (∀ δ : BilinMap G K, IsBiderivation G δ → IsSkewSymm δ →
      ∀ x y : GraphLieAlg G K, ∀ w : Fin n, (δ.toFun x y).vert w = 0) := by
  have hant := G.girth_ge_five_vicinal_antichain hC3 hC4 hdeg
  exact ⟨(isAntichain_iff_vicinalInc_diagonal (K := K)).mp hant,
         (skewBider_derived_iff_antichain (K := K)).mpr hant⟩

end SkewBiderivations

end GraphLie
