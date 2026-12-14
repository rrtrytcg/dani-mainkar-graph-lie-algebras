import GraphLie.LieAlgebra

/-!
# Derivation Algebra `Der(n_G)` and the Vicinal Incidence Algebra

This file proves:
1. Every `K`-linear endomorphism `D` of `n_G = V_K ⊕ E_K` is uniquely determined by its
   four matrix blocks `(A, B, C, F)`.
2. **Theorem 1 (`isDerivation_iff`)**: `D ∈ Der(n_G)` if and only if
   `C = 0`, `A ∈ Inc_K(V, ≼_G)`, and `F = inducedEdgeMat G A`, with `B` arbitrary.
3. **Lie Algebra Isomorphism**: `Inc_K(V, ≼_G)` is an associative (hence Lie) subalgebra
   of `M_n(K)`, and `(A, B) ↦ ofBlocks A B 0 (inducedEdgeMat G A)` is a Lie algebra
   isomorphism `Inc_K(V, ≼_G)_Lie ⋉ Hom_K(V_K, E_K) ≅ Der(n_G)`.
4. **Theorem 2 (`isThreshold_iff_parabolic_vicinalInc`)**: `G` is a threshold graph
   (no induced `P_4, C_4, 2K_2`) iff `Inc_K(V, ≼_G)` contains a vertex-ordered Borel
   subalgebra of `gl(V_K)` (i.e., is parabolic).
5. **Antichain & Maximal Characterization**:
   - `Inc_K(V, ≼_G)` consists solely of diagonal matrices iff `(V, ≼_G)` is an antichain.
   - `Inc_K(V, ≼_G) = M_n(K)` iff `G` is complete or empty.
-/

namespace GraphLie

section EdgeSum

variable {n : Nat} {K : Type u} [CommField K] {G : SimpleGraph n}

/-- Finite sum over all oriented edges `e : Edge G`. -/
def edgeSum (f : Edge G → K) : K :=
  finSum fun i => finSum fun j =>
    if h : i < j ∧ G.adj i j then f ⟨(i, j), h⟩ else 0

theorem edgeSum_zero : edgeSum (G := G) (fun _ => (0 : K)) = 0 := by
  unfold edgeSum
  have h1 : ∀ i : Fin n, finSum (fun j : Fin n => if _ : i < j ∧ G.adj i j then (0 : K) else 0) = 0 := by
    intro i
    rw [finSum_congr (g := fun _ => 0) (fun j => by split <;> rfl)]
    exact finSum_zero
  rw [finSum_congr h1]
  exact finSum_zero

theorem edgeSum_congr {f g : Edge G → K} (h : ∀ e, f e = g e) :
    edgeSum f = edgeSum g := by
  unfold edgeSum
  apply finSum_congr; intro i
  apply finSum_congr; intro j
  split
  · exact h _
  · rfl

theorem edgeSum_add (f g : Edge G → K) :
    edgeSum (fun e => f e + g e) = edgeSum f + edgeSum g := by
  unfold edgeSum
  rw [← finSum_add]
  apply finSum_congr; intro i
  rw [← finSum_add]
  apply finSum_congr; intro j
  split
  · rfl
  · exact (CommField.zero_add 0).symm

theorem edgeSum_mul_left (c : K) (f : Edge G → K) :
    edgeSum (fun e => c * f e) = c * edgeSum f := by
  unfold edgeSum
  rw [← finSum_mul_left]
  apply finSum_congr; intro i
  rw [← finSum_mul_left]
  apply finSum_congr; intro j
  split
  · rfl
  · exact (CommField.mul_zero c).symm

theorem edgeSum_ite_eq (e0 : Edge G) (f : Edge G → K) :
    edgeSum (fun e => if e = e0 then f e else 0) = f e0 := by
  unfold edgeSum
  have h1 : ∀ i : Fin n,
      finSum (fun j : Fin n =>
        if h : i < j ∧ G.adj i j then
          if (⟨(i, j), h⟩ : Edge G) = e0 then f ⟨(i, j), h⟩ else (0 : K)
        else 0) =
      if i = e0.u then f e0 else 0 := by
    intro i
    by_cases hi : i = e0.u
    · subst hi
      simp only [↓reduceIte]
      have h2 : ∀ j : Fin n,
          (if h : e0.u < j ∧ G.adj e0.u j then
            if (⟨(e0.u, j), h⟩ : Edge G) = e0 then f ⟨(e0.u, j), h⟩ else (0 : K)
          else 0) =
          if j = e0.v then f e0 else 0 := by
        intro j
        by_cases hj : j = e0.v
        · subst hj
          have hprop : e0.u < e0.v ∧ G.adj e0.u e0.v := ⟨e0.lt, e0.adj⟩
          have heq : (⟨(e0.u, e0.v), hprop⟩ : Edge G) = e0 := Subtype.ext rfl
          simp [hprop, heq]
        · simp only [hj, ↓reduceIte]
          split
          · rename_i hprop
            have hne : (⟨(e0.u, j), hprop⟩ : Edge G) ≠ e0 := by
              intro heq
              apply hj
              exact congrArg Edge.v heq
            simp [hne]
          · rfl
      rw [finSum_congr h2]
      exact finSum_ite_eq e0.v (fun _ => f e0)
    · simp only [hi, ↓reduceIte]
      have h2 : ∀ j : Fin n,
          (if h : i < j ∧ G.adj i j then
            if (⟨(i, j), h⟩ : Edge G) = e0 then f ⟨(i, j), h⟩ else (0 : K)
          else 0) = 0 := by
        intro j
        split
        · rename_i hprop
          have hne : (⟨(i, j), hprop⟩ : Edge G) ≠ e0 := by
            intro heq
            apply hi
            exact congrArg Edge.u heq
          simp [hne]
        · rfl
      rw [finSum_congr h2]
      exact finSum_zero
  rw [finSum_congr h1]
  exact finSum_ite_eq e0.u (fun _ => f e0)

end EdgeSum

/-! ## 1. General `K`-Linear Endomorphisms of `n_G` and Block Decomposition -/

section LinearMaps

variable {n : Nat} {K : Type u} [CommField K] {G : SimpleGraph n}

/-- Finite sum of vectors in `GraphLieAlg G K` indexed by `Fin m`. -/
def finSumVec : {m : Nat} → (Fin m → GraphLieAlg G K) → GraphLieAlg G K
  | 0, _ => 0
  | _ + 1, f => f 0 + finSumVec (fun i => f i.succ)

theorem finSumVec_vert : {m : Nat} → (f : Fin m → GraphLieAlg G K) → (w : Fin n) →
    (finSumVec f).vert w = finSum (fun i => (f i).vert w)
  | 0, _, _ => rfl
  | _ + 1, f, w => by
    simp only [finSumVec, finSum, GraphLieAlg.add_vert]
    rw [finSumVec_vert (fun i => f i.succ) w]

theorem finSumVec_edge : {m : Nat} → (f : Fin m → GraphLieAlg G K) → (e : Edge G) →
    (finSumVec f).edge e = finSum (fun i => (f i).edge e)
  | 0, _, _ => rfl
  | _ + 1, f, e => by
    simp only [finSumVec, finSum, GraphLieAlg.add_edge]
    rw [finSumVec_edge (fun i => f i.succ) e]

/-- Finite sum of vectors in `GraphLieAlg G K` indexed by `Edge G`. -/
def edgeSumVec (f : Edge G → GraphLieAlg G K) : GraphLieAlg G K :=
  finSumVec fun i => finSumVec fun j =>
    if h : i < j ∧ G.adj i j then f ⟨(i, j), h⟩ else 0

theorem edgeSumVec_vert (f : Edge G → GraphLieAlg G K) (w : Fin n) :
    (edgeSumVec f).vert w = edgeSum (fun e => (f e).vert w) := by
  unfold edgeSumVec edgeSum
  rw [finSumVec_vert]
  apply finSum_congr; intro i
  rw [finSumVec_vert]
  apply finSum_congr; intro j
  split <;> rfl

theorem edgeSumVec_edge (f : Edge G → GraphLieAlg G K) (e0 : Edge G) :
    (edgeSumVec f).edge e0 = edgeSum (fun e => (f e).edge e0) := by
  unfold edgeSumVec edgeSum
  rw [finSumVec_edge]
  apply finSum_congr; intro i
  rw [finSumVec_edge]
  apply finSum_congr; intro j
  split <;> rfl

/-- Every element of `n_G` decomposes uniquely in the vertex-edge basis. -/
theorem GraphLieAlg.basis_decomp (x : GraphLieAlg G K) :
    x = finSumVec (fun u => GraphLieAlg.smul (x.vert u) (GraphLieAlg.vertBasis u)) +
        edgeSumVec (fun e => GraphLieAlg.smul (x.edge e) (GraphLieAlg.edgeBasis e)) := by
  ext w
  · simp only [GraphLieAlg.add_vert, finSumVec_vert, edgeSumVec_vert,
      GraphLieAlg.smul_vert, GraphLieAlg.vertBasis, GraphLieAlg.edgeBasis]
    have h1 : finSum (fun u => x.vert u * kronecker u w) = x.vert w := by
      have hcomm : finSum (fun u => x.vert u * kronecker u w) =
                   finSum (fun u => kronecker u w * x.vert u) :=
        finSum_congr fun u => CommField.mul_comm _ _
      rw [hcomm]
      exact finSum_kronecker_mul w x.vert
    have h2 : edgeSum (fun e : Edge G => x.edge e * (0 : K)) = 0 := by
      rw [edgeSum_congr (g := fun _ => 0) (fun e => CommField.mul_zero _)]
      exact edgeSum_zero
    rw [h1, h2, CommField.add_zero]
  · simp only [GraphLieAlg.add_edge, finSumVec_edge, edgeSumVec_edge,
      GraphLieAlg.smul_edge, GraphLieAlg.vertBasis, GraphLieAlg.edgeBasis]
    have h1 : finSum (fun u : Fin n => x.vert u * (0 : K)) = 0 := by
      rw [finSum_congr (g := fun _ => 0) (fun u => CommField.mul_zero _)]
      exact finSum_zero
    have h2 : edgeSum (fun e : Edge G => x.edge e * (if e = w then (1 : K) else 0)) = x.edge w := by
      rw [edgeSum_congr (g := fun e => if e = w then x.edge e else 0) (fun e => by
        by_cases he : e = w
        · simp [he, CommField.mul_one]
        · simp [he, CommField.mul_zero])]
      exact edgeSum_ite_eq w x.edge
    rw [h1, h2, CommField.zero_add]

/-- A general `K`-linear endomorphism of `n_G`. -/
@[ext]
structure LinMap (G : SimpleGraph n) (K : Type u) [CommField K] where
  toFun : GraphLieAlg G K → GraphLieAlg G K
  map_add : ∀ x y, toFun (x + y) = toFun x + toFun y
  map_smul : ∀ c x, toFun (GraphLieAlg.smul c x) = GraphLieAlg.smul c (toFun x)

namespace LinMap

theorem map_zero (D : LinMap G K) : D.toFun 0 = 0 := by
  have h0 : GraphLieAlg.smul (0 : K) (0 : GraphLieAlg G K) = 0 := by
    ext i <;> simp [CommField.zero_mul]
  have h1 := D.map_smul 0 0
  rw [h0] at h1
  rw [h1]
  ext i <;> simp [CommField.zero_mul]

theorem map_finSumVec (D : LinMap G K) : {m : Nat} → (f : Fin m → GraphLieAlg G K) →
    D.toFun (finSumVec f) = finSumVec (fun i => D.toFun (f i))
  | 0, _ => D.map_zero
  | _ + 1, f => by
    simp only [finSumVec]
    rw [D.map_add, D.map_finSumVec (fun i => f i.succ)]

theorem map_edgeSumVec (D : LinMap G K) (f : Edge G → GraphLieAlg G K) :
    D.toFun (edgeSumVec f) = edgeSumVec (fun e => D.toFun (f e)) := by
  unfold edgeSumVec
  rw [D.map_finSumVec]
  congr 1; funext i
  rw [D.map_finSumVec]
  congr 1; funext j
  split
  · rfl
  · exact D.map_zero

/-- The four matrix blocks `(A, B, C, F)` of a `K`-linear endomorphism `D : n_G → n_G`. -/
def matA (D : LinMap G K) (w u : Fin n) : K := (D.toFun (GraphLieAlg.vertBasis u)).vert w
def matB (D : LinMap G K) (e : Edge G) (u : Fin n) : K := (D.toFun (GraphLieAlg.vertBasis u)).edge e
def matC (D : LinMap G K) (w : Fin n) (e : Edge G) : K := (D.toFun (GraphLieAlg.edgeBasis e)).vert w
def matF (D : LinMap G K) (e' e : Edge G) : K := (D.toFun (GraphLieAlg.edgeBasis e)).edge e'

/-- Every `K`-linear map acts via its four matrix blocks `(A, B, C, F)`. -/
theorem apply_vert (D : LinMap G K) (x : GraphLieAlg G K) (w : Fin n) :
    (D.toFun x).vert w =
      finSum (fun u => D.matA w u * x.vert u) +
      edgeSum (fun e => D.matC w e * x.edge e) := by
  conv => lhs; rw [GraphLieAlg.basis_decomp x]
  rw [D.map_add, D.map_finSumVec, D.map_edgeSumVec]
  simp only [GraphLieAlg.add_vert, finSumVec_vert, edgeSumVec_vert, D.map_smul,
    GraphLieAlg.smul_vert, matA, matC]
  congr 1
  · exact finSum_congr fun u => CommField.mul_comm _ _
  · exact edgeSum_congr fun e => CommField.mul_comm _ _

theorem apply_edge (D : LinMap G K) (x : GraphLieAlg G K) (e' : Edge G) :
    (D.toFun x).edge e' =
      finSum (fun u => D.matB e' u * x.vert u) +
      edgeSum (fun e => D.matF e' e * x.edge e) := by
  conv => lhs; rw [GraphLieAlg.basis_decomp x]
  rw [D.map_add, D.map_finSumVec, D.map_edgeSumVec]
  simp only [GraphLieAlg.add_edge, finSumVec_edge, edgeSumVec_edge, D.map_smul,
    GraphLieAlg.smul_edge, matB, matF]
  congr 1
  · exact finSum_congr fun u => CommField.mul_comm _ _
  · exact edgeSum_congr fun e => CommField.mul_comm _ _

/-- Construct a `LinMap` from four arbitrary matrix blocks `(A, B, C, F)`. -/
def ofBlocks
    (A : Fin n → Fin n → K)
    (B : Edge G → Fin n → K)
    (C : Fin n → Edge G → K)
    (F : Edge G → Edge G → K) : LinMap G K where
  toFun x :=
    ⟨fun w => finSum (fun u => A w u * x.vert u) + edgeSum (fun e => C w e * x.edge e),
     fun e' => finSum (fun u => B e' u * x.vert u) + edgeSum (fun e => F e' e * x.edge e)⟩
  map_add x y := by
    ext w
    · simp only [GraphLieAlg.add_vert, GraphLieAlg.add_edge, CommField.left_distrib, finSum_add, edgeSum_add]
      calc (finSum (fun u => A w u * x.vert u) + finSum (fun u => A w u * y.vert u)) +
           (edgeSum (fun e => C w e * x.edge e) + edgeSum (fun e => C w e * y.edge e))
          = finSum (fun u => A w u * x.vert u) +
            (finSum (fun u => A w u * y.vert u) +
              (edgeSum (fun e => C w e * x.edge e) + edgeSum (fun e => C w e * y.edge e))) :=
              CommField.add_assoc _ _ _
        _ = finSum (fun u => A w u * x.vert u) +
            ((finSum (fun u => A w u * y.vert u) + edgeSum (fun e => C w e * x.edge e)) +
              edgeSum (fun e => C w e * y.edge e)) := by
              rw [← CommField.add_assoc (finSum (fun u => A w u * y.vert u))]
        _ = finSum (fun u => A w u * x.vert u) +
            ((edgeSum (fun e => C w e * x.edge e) + finSum (fun u => A w u * y.vert u)) +
              edgeSum (fun e => C w e * y.edge e)) := by
              rw [CommField.add_comm (finSum (fun u => A w u * y.vert u))]
        _ = finSum (fun u => A w u * x.vert u) +
            (edgeSum (fun e => C w e * x.edge e) +
              (finSum (fun u => A w u * y.vert u) + edgeSum (fun e => C w e * y.edge e))) := by
              rw [CommField.add_assoc]
        _ = (finSum (fun u => A w u * x.vert u) + edgeSum (fun e => C w e * x.edge e)) +
            (finSum (fun u => A w u * y.vert u) + edgeSum (fun e => C w e * y.edge e)) := by
              rw [← CommField.add_assoc]
    · simp only [GraphLieAlg.add_vert, GraphLieAlg.add_edge, CommField.left_distrib, finSum_add, edgeSum_add]
      calc (finSum (fun u => B w u * x.vert u) + finSum (fun u => B w u * y.vert u)) +
           (edgeSum (fun e => F w e * x.edge e) + edgeSum (fun e => F w e * y.edge e))
          = finSum (fun u => B w u * x.vert u) +
            (finSum (fun u => B w u * y.vert u) +
              (edgeSum (fun e => F w e * x.edge e) + edgeSum (fun e => F w e * y.edge e))) :=
              CommField.add_assoc _ _ _
        _ = finSum (fun u => B w u * x.vert u) +
            ((finSum (fun u => B w u * y.vert u) + edgeSum (fun e => F w e * x.edge e)) +
              edgeSum (fun e => F w e * y.edge e)) := by
              rw [← CommField.add_assoc (finSum (fun u => B w u * y.vert u))]
        _ = finSum (fun u => B w u * x.vert u) +
            ((edgeSum (fun e => F w e * x.edge e) + finSum (fun u => B w u * y.vert u)) +
              edgeSum (fun e => F w e * y.edge e)) := by
              rw [CommField.add_comm (finSum (fun u => B w u * y.vert u))]
        _ = finSum (fun u => B w u * x.vert u) +
            (edgeSum (fun e => F w e * x.edge e) +
              (finSum (fun u => B w u * y.vert u) + edgeSum (fun e => F w e * y.edge e))) := by
              rw [CommField.add_assoc]
        _ = (finSum (fun u => B w u * x.vert u) + edgeSum (fun e => F w e * x.edge e)) +
            (finSum (fun u => B w u * y.vert u) + edgeSum (fun e => F w e * y.edge e)) := by
              rw [← CommField.add_assoc]
  map_smul c x := by
    ext w
    · simp only [GraphLieAlg.smul_vert, GraphLieAlg.smul_edge, CommField.left_distrib]
      congr 1
      · rw [← finSum_mul_left]
        exact finSum_congr fun u => by
          rw [← CommField.mul_assoc, CommField.mul_comm (A w u) c, CommField.mul_assoc]
      · rw [← edgeSum_mul_left]
        exact edgeSum_congr fun e => by
          rw [← CommField.mul_assoc, CommField.mul_comm (C w e) c, CommField.mul_assoc]
    · simp only [GraphLieAlg.smul_vert, GraphLieAlg.smul_edge, CommField.left_distrib]
      congr 1
      · rw [← finSum_mul_left]
        exact finSum_congr fun u => by
          rw [← CommField.mul_assoc, CommField.mul_comm (B w u) c, CommField.mul_assoc]
      · rw [← edgeSum_mul_left]
        exact edgeSum_congr fun e => by
          rw [← CommField.mul_assoc, CommField.mul_comm (F w e) c, CommField.mul_assoc]

theorem ofBlocks_mat (D : LinMap G K) :
    ofBlocks D.matA D.matB D.matC D.matF = D := by
  ext x w
  · exact (D.apply_vert x w).symm
  · exact (D.apply_edge x w).symm

theorem matA_ofBlocks (A : Fin n → Fin n → K) (B : Edge G → Fin n → K)
    (C : Fin n → Edge G → K) (F : Edge G → Edge G → K) (w u : Fin n) :
    (ofBlocks (G := G) A B C F).matA w u = A w u := by
  simp only [matA, ofBlocks, GraphLieAlg.vertBasis]
  have h1 : finSum (fun i => A w i * kronecker u i) = A w u := finSum_mul_kronecker u (A w)
  have h2 : edgeSum (fun e : Edge G => C w e * (0 : K)) = 0 := by
    rw [edgeSum_congr (g := fun _ => 0) (fun _ => CommField.mul_zero _)]
    exact edgeSum_zero
  rw [h1, h2, CommField.add_zero]

theorem matB_ofBlocks (A : Fin n → Fin n → K) (B : Edge G → Fin n → K)
    (C : Fin n → Edge G → K) (F : Edge G → Edge G → K) (e : Edge G) (u : Fin n) :
    (ofBlocks (G := G) A B C F).matB e u = B e u := by
  simp only [matB, ofBlocks, GraphLieAlg.vertBasis]
  have h1 : finSum (fun i => B e i * kronecker u i) = B e u := finSum_mul_kronecker u (B e)
  have h2 : edgeSum (fun e' : Edge G => F e e' * (0 : K)) = 0 := by
    rw [edgeSum_congr (g := fun _ => 0) (fun _ => CommField.mul_zero _)]
    exact edgeSum_zero
  rw [h1, h2, CommField.add_zero]

theorem matC_ofBlocks (A : Fin n → Fin n → K) (B : Edge G → Fin n → K)
    (C : Fin n → Edge G → K) (F : Edge G → Edge G → K) (w : Fin n) (e : Edge G) :
    (ofBlocks (G := G) A B C F).matC w e = C w e := by
  simp only [matC, ofBlocks, GraphLieAlg.edgeBasis]
  have h1 : finSum (fun i : Fin n => A w i * (0 : K)) = 0 := by
    rw [finSum_congr (g := fun _ => 0) (fun _ => CommField.mul_zero _)]
    exact finSum_zero
  have h2 : edgeSum (fun e' : Edge G => C w e' * (if e = e' then (1 : K) else 0)) = C w e := by
    rw [edgeSum_congr (g := fun e' => if e' = e then C w e' else 0) (fun e' => by
      by_cases he : e' = e
      · subst he; simp [CommField.mul_one]
      · have he' : e ≠ e' := fun h => he h.symm
        simp [he, he', CommField.mul_zero])]
    exact edgeSum_ite_eq e (C w)
  rw [h1, h2, CommField.zero_add]

theorem matF_ofBlocks (A : Fin n → Fin n → K) (B : Edge G → Fin n → K)
    (C : Fin n → Edge G → K) (F : Edge G → Edge G → K) (e' e : Edge G) :
    (ofBlocks (G := G) A B C F).matF e' e = F e' e := by
  simp only [matF, ofBlocks, GraphLieAlg.edgeBasis]
  have h1 : finSum (fun i : Fin n => B e' i * (0 : K)) = 0 := by
    rw [finSum_congr (g := fun _ => 0) (fun _ => CommField.mul_zero _)]
    exact finSum_zero
  have h2 : edgeSum (fun e1 : Edge G => F e' e1 * (if e = e1 then (1 : K) else 0)) = F e' e := by
    rw [edgeSum_congr (g := fun e1 => if e1 = e then F e' e1 else 0) (fun e1 => by
      by_cases he : e1 = e
      · subst he; simp [CommField.mul_one]
      · have he' : e ≠ e1 := fun h => he h.symm
        simp [he, he', CommField.mul_zero])]
    exact edgeSum_ite_eq e (F e')
  rw [h1, h2, CommField.zero_add]

/-- Composition and Lie commutator of linear endomorphisms. -/
def comp (D₁ D₂ : LinMap G K) : LinMap G K where
  toFun x := D₁.toFun (D₂.toFun x)
  map_add x y := by rw [D₂.map_add, D₁.map_add]
  map_smul c x := by rw [D₂.map_smul, D₁.map_smul]

def subMap (D₁ D₂ : LinMap G K) : LinMap G K where
  toFun x := D₁.toFun x + -(D₂.toFun x)
  map_add x y := by
    rw [D₁.map_add, D₂.map_add]
    ext w
    · simp only [GraphLieAlg.add_vert, GraphLieAlg.neg_vert, CommField.neg_add]
      calc ((D₁.toFun x).vert w + (D₁.toFun y).vert w) +
           (-((D₂.toFun x).vert w) + -((D₂.toFun y).vert w))
          = (D₁.toFun x).vert w + ((D₁.toFun y).vert w +
            (-((D₂.toFun x).vert w) + -((D₂.toFun y).vert w))) := CommField.add_assoc _ _ _
        _ = (D₁.toFun x).vert w + (((D₁.toFun y).vert w + -((D₂.toFun x).vert w)) +
            -((D₂.toFun y).vert w)) := by rw [← CommField.add_assoc ((D₁.toFun y).vert w)]
        _ = (D₁.toFun x).vert w + ((-((D₂.toFun x).vert w) + (D₁.toFun y).vert w) +
            -((D₂.toFun y).vert w)) := by rw [CommField.add_comm ((D₁.toFun y).vert w)]
        _ = (D₁.toFun x).vert w + (-((D₂.toFun x).vert w) +
            ((D₁.toFun y).vert w + -((D₂.toFun y).vert w))) := by rw [CommField.add_assoc]
        _ = ((D₁.toFun x).vert w + -((D₂.toFun x).vert w)) +
            ((D₁.toFun y).vert w + -((D₂.toFun y).vert w)) := by rw [← CommField.add_assoc]
    · simp only [GraphLieAlg.add_edge, GraphLieAlg.neg_edge, CommField.neg_add]
      calc ((D₁.toFun x).edge w + (D₁.toFun y).edge w) +
           (-((D₂.toFun x).edge w) + -((D₂.toFun y).edge w))
          = (D₁.toFun x).edge w + ((D₁.toFun y).edge w +
            (-((D₂.toFun x).edge w) + -((D₂.toFun y).edge w))) := CommField.add_assoc _ _ _
        _ = (D₁.toFun x).edge w + (((D₁.toFun y).edge w + -((D₂.toFun x).edge w)) +
            -((D₂.toFun y).edge w)) := by rw [← CommField.add_assoc ((D₁.toFun y).edge w)]
        _ = (D₁.toFun x).edge w + ((-((D₂.toFun x).edge w) + (D₁.toFun y).edge w) +
            -((D₂.toFun y).edge w)) := by rw [CommField.add_comm ((D₁.toFun y).edge w)]
        _ = (D₁.toFun x).edge w + (-((D₂.toFun x).edge w) +
            ((D₁.toFun y).edge w + -((D₂.toFun y).edge w))) := by rw [CommField.add_assoc]
        _ = ((D₁.toFun x).edge w + -((D₂.toFun x).edge w)) +
            ((D₁.toFun y).edge w + -((D₂.toFun y).edge w)) := by rw [← CommField.add_assoc]
  map_smul c x := by
    rw [D₁.map_smul, D₂.map_smul]
    ext w
    · simp [CommField.left_distrib, CommField.mul_neg]
    · simp [CommField.left_distrib, CommField.mul_neg]

def comm (D₁ D₂ : LinMap G K) : LinMap G K := subMap (comp D₁ D₂) (comp D₂ D₁)

end LinMap

end LinearMaps

/-! ## 2. Derivations and the Vicinal Incidence Algebra -/

section Derivations

variable {n : Nat} {K : Type u} [CommField K] {G : SimpleGraph n}

/-- `D` is a derivation of `n_G` iff `D([x, y]) = [Dx, y] + [x, Dy]` for all `x, y ∈ n_G`. -/
def IsDerivation (G : SimpleGraph n) (D : LinMap G K) : Prop :=
  ∀ x y : GraphLieAlg G K,
    D.toFun (GraphLieAlg.bracket x y) =
    GraphLieAlg.bracket (D.toFun x) y + GraphLieAlg.bracket x (D.toFun y)

/-- The vicinal incidence algebra `Inc_K(V, ≼_G)`: matrices supported on `w ≼_G u`. -/
def InVicinalInc (G : SimpleGraph n) (A : Fin n → Fin n → K) : Prop :=
  ∀ w u : Fin n, ¬ G.VicinalLe w u → A w u = 0

/-- Matrix multiplication on `M_n(K)`. -/
def matMul (A B : Fin n → Fin n → K) (w u : Fin n) : K :=
  finSum fun k => A w k * B k u

/-- Matrix Lie commutator `[A, B] = AB - BA`. -/
def matComm (A B : Fin n → Fin n → K) (w u : Fin n) : K :=
  matMul A B w u - matMul B A w u

/-- **Associative Closure**: `Inc_K(V, ≼_G)` is closed under matrix multiplication
because `≼_G` is transitive (`vicinalLe_trans`). -/
theorem vicinalInc_closed_mul {A B : Fin n → Fin n → K}
    (hA : InVicinalInc G A) (hB : InVicinalInc G B) :
    InVicinalInc G (matMul A B) := by
  intro w u hnot
  unfold matMul
  have hzero : ∀ k : Fin n, A w k * B k u = 0 := by
    intro k
    by_cases hwk : G.VicinalLe w k
    · have hku : ¬ G.VicinalLe k u := fun h => hnot (G.vicinalLe_trans hwk h)
      rw [hB k u hku, CommField.mul_zero]
    · rw [hA w k hwk, CommField.zero_mul]
  rw [finSum_congr hzero]
  exact finSum_zero

/-- **Lie Closure**: `Inc_K(V, ≼_G)` is a Lie subalgebra of `gl(V_K)`. -/
theorem vicinalInc_closed_comm {A B : Fin n → Fin n → K}
    (hA : InVicinalInc G A) (hB : InVicinalInc G B) :
    InVicinalInc G (matComm A B) := by
  intro w u hnot
  unfold matComm
  rw [vicinalInc_closed_mul hA hB w u hnot,
      vicinalInc_closed_mul hB hA w u hnot, CommField.sub_self]

/-- The induced edge-space matrix `Â` determined by a vertex-space matrix `A`:
`Â(e) = [A(e.u), e.v] + [e.u, A(e.v)]`. -/
def inducedEdgeMat (G : SimpleGraph n) (A : Fin n → Fin n → K) (e' e : Edge G) : K :=
  (A e'.u e.u * kronecker e.v e'.v - A e'.v e.u * kronecker e.v e'.u) +
  (kronecker e.u e'.u * A e'.v e.v - kronecker e.u e'.v * A e'.u e.v)

/-- Helper: key edge-coordinate identity for `A ∈ Inc_K(V, ≼_G)`.
For any `A ∈ Inc_K(V, ≼_G)`, any `x, y ∈ n_G`, and any edge `e'`,
`([A x, y] + [x, A y])_{e'} = ∑_{e ∈ E} Â_{e', e} · [x, y]_e`. -/
theorem inducedEdgeMat_action {A : Fin n → Fin n → K} (hA : InVicinalInc G A)
    (x y : GraphLieAlg G K) (e' : Edge G) :
    edgeSum (fun e => inducedEdgeMat G A e' e * (GraphLieAlg.bracket x y).edge e) =
      (finSum (fun u => A e'.u u * x.vert u) * y.vert e'.v -
       finSum (fun u => A e'.v u * x.vert u) * y.vert e'.u) +
      (x.vert e'.u * finSum (fun u => A e'.v u * y.vert u) -
       x.vert e'.v * finSum (fun u => A e'.u u * y.vert u)) := by
  -- First rewrite RHS by pulling factors inside `finSum`
  have hterm1 : ∀ w : Fin n, A e'.u w = 0 → A e'.u w * (x.vert w * y.vert e'.v - x.vert e'.v * y.vert w) = 0 := by
    intro w hw; rw [hw, CommField.zero_mul]
  -- Key observation: for any `u : Fin n`, if `u ≠ e'.u` and `¬ G.adj u e'.v`,
  -- then `¬ G.VicinalLe e'.u u` (since `e'.v ∈ N(e'.u) \ N[u]`), so `A e'.u u = 0`!
  have hvan1 : ∀ u : Fin n, u ≠ e'.v → ¬ G.adj u e'.v → A e'.u u = 0 := by
    intro u hne hnadj
    apply hA e'.u u
    intro hle
    rcases hle e'.v e'.adj with hadj | heq
    · exact hnadj hadj
    · exact hne heq.symm
  have hvan2 : ∀ u : Fin n, u ≠ e'.u → ¬ G.adj u e'.u → A e'.v u = 0 := by
    intro u hne hnadj
    apply hA e'.v u
    intro hle
    rcases hle e'.u (G.symm e'.adj) with hadj | heq
    · exact hnadj hadj
    · exact hne heq.symm
  -- Rewrite LHS `edgeSum` by splitting `inducedEdgeMat` into 4 sums, each collapsing to a single `finSum`!
  -- Actually, even simpler: evaluate `edgeSum` on the 4 terms directly via `finSum_swap` / `finSum_ite_eq`!
  let f1 (e : Edge G) : K := (A e'.u e.u * kronecker e.v e'.v) * (GraphLieAlg.bracket x y).edge e
  let f2 (e : Edge G) : K := (-(A e'.v e.u * kronecker e.v e'.u)) * (GraphLieAlg.bracket x y).edge e
  let f3 (e : Edge G) : K := (kronecker e.u e'.u * A e'.v e.v) * (GraphLieAlg.bracket x y).edge e
  let f4 (e : Edge G) : K := (-(kronecker e.u e'.v * A e'.u e.v)) * (GraphLieAlg.bracket x y).edge e
  have hsplit : edgeSum (fun e => inducedEdgeMat G A e' e * (GraphLieAlg.bracket x y).edge e) =
      (edgeSum f1 + edgeSum f2) + (edgeSum f3 + edgeSum f4) := by
    rw [← edgeSum_add, ← edgeSum_add, ← edgeSum_add]
    apply edgeSum_congr; intro e
    simp only [inducedEdgeMat, f1, f2, f3, f4, CommField.sub_eq_add_neg,
      CommField.right_distrib]
  rw [hsplit]
  -- Evaluate `edgeSum f1 + edgeSum f4` = `finSum (fun u => A e'.u u * (x.vert u * y.vert e'.v - x.vert e'.v * y.vert u))`
  -- Wait: notice that for `u : Fin n`:
  -- - If `u < e'.v` and `G.adj u e'.v`: `e = (u, e'.v)` contributes `A e'.u u * (x_u y_{e'.v} - x_{e'.v} y_u)` to `f1`, and `0` to `f4`!
  -- - If `e'.v < u` and `G.adj e'.v u`: `e = (e'.v, u)` contributes `-(A e'.u u * (x_{e'.v} y_u - x_u y_{e'.v})) = A e'.u u * (x_u y_{e'.v} - x_{e'.v} y_u)` to `f4`, and `0` to `f1`!
  -- - If `u = e'.v`: `x_{e'.v} y_{e'.v} - x_{e'.v} y_{e'.v} = 0`!
  -- - If `u ≠ e'.v` and `¬ G.adj u e'.v`: `A e'.u u = 0` by `hvan1`!
  have hf1_eq : edgeSum f1 =
      finSum (fun u => if u < e'.v ∧ G.adj u e'.v then
        A e'.u u * (x.vert u * y.vert e'.v - x.vert e'.v * y.vert u) else 0) := by
    unfold edgeSum f1
    apply finSum_congr; intro u
    refine (finSum_congr fun v => ?_).trans
      (finSum_ite_eq e'.v (fun _ => if u < e'.v ∧ G.adj u e'.v then
        A e'.u u * (x.vert u * y.vert e'.v - x.vert e'.v * y.vert u) else 0))
    by_cases hv : v = e'.v
    · subst hv
      simp only [kronecker, ↓reduceIte, GraphLieAlg.bracket_edge, Edge.u, Edge.v]
      split
      · rename_i h; simp only [h, and_self, ↓reduceIte, CommField.mul_one]
      · rename_i h; simp only [h, ↓reduceIte]
    · simp only [hv, ↓reduceIte]
      split
      · simp only [Edge.u, Edge.v, kronecker, GraphLieAlg.bracket_edge]
        have hv' : v ≠ e'.val.snd := hv
        simp only [hv', ↓reduceIte, CommField.mul_zero, CommField.zero_mul]
      · rfl
  have hf4_eq : edgeSum f4 =
      finSum (fun u => if e'.v < u ∧ G.adj e'.v u then
        A e'.u u * (x.vert u * y.vert e'.v - x.vert e'.v * y.vert u) else 0) := by
    unfold edgeSum f4
    rw [finSum_swap]
    apply finSum_congr; intro u
    refine (finSum_congr fun v => ?_).trans
      (finSum_ite_eq e'.v (fun _ => if e'.v < u ∧ G.adj e'.v u then
        A e'.u u * (x.vert u * y.vert e'.v - x.vert e'.v * y.vert u) else 0))
    by_cases hv : v = e'.v
    · subst hv
      simp only [kronecker, ↓reduceIte, GraphLieAlg.bracket_edge, Edge.u, Edge.v]
      split
      · rename_i h
        simp only [h, and_self, ↓reduceIte, CommField.one_mul]
        rw [CommField.neg_mul, ← CommField.mul_neg]
        congr 1
        rw [CommField.sub_eq_add_neg, CommField.sub_eq_add_neg,
            CommField.neg_add, CommField.neg_neg, CommField.add_comm]
      · rename_i h; simp only [h, ↓reduceIte]
    · simp only [hv, ↓reduceIte]
      split
      · simp only [Edge.u, Edge.v, kronecker, GraphLieAlg.bracket_edge]
        have hv' : v ≠ e'.val.snd := hv
        simp only [hv', ↓reduceIte, CommField.zero_mul, CommField.neg_zero]
      · rfl
  have hf14 : edgeSum f1 + edgeSum f4 =
      finSum (fun u => A e'.u u * (x.vert u * y.vert e'.v - x.vert e'.v * y.vert u)) := by
    rw [hf1_eq, hf4_eq, ← finSum_add]
    apply finSum_congr; intro u
    by_cases heq : u = e'.v
    · subst heq
      have h1 : ¬ (e'.v < e'.v ∧ G.adj e'.v e'.v) := fun h => G.loopless _ h.2
      simp only [h1, ↓reduceIte, CommField.zero_add]
      rw [CommField.mul_comm (x.vert e'.v) (y.vert e'.v), CommField.sub_self,
          CommField.mul_zero]
    · by_cases hadj : G.adj u e'.v
      · by_cases hlt : u < e'.v
        · have hnot : ¬ (e'.v < u ∧ G.adj e'.v u) := fun h => Nat.lt_asymm hlt h.1
          simp [hlt, hadj, hnot, CommField.add_zero]
        · have hgt : e'.v < u := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Fin.val_ne_of_ne heq).symm
          have hnot : ¬ (u < e'.v ∧ G.adj u e'.v) := fun h => hlt h.1
          simp [hnot, hgt, G.symm hadj, CommField.zero_add]
      · have h1 : ¬ (u < e'.v ∧ G.adj u e'.v) := fun h => hadj h.2
        have h2 : ¬ (e'.v < u ∧ G.adj e'.v u) := fun h => hadj (G.symm h.2)
        simp only [h1, h2, ↓reduceIte, CommField.zero_add]
        rw [hvan1 u heq hadj, CommField.zero_mul]
  -- Similarly, evaluate `edgeSum f3 + edgeSum f2` = `finSum (fun u => A e'.v u * (x.vert e'.u * y.vert u - x.vert u * y.vert e'.u))`!
  have hf3_eq : edgeSum f3 =
      finSum (fun u => if e'.u < u ∧ G.adj e'.u u then
        A e'.v u * (x.vert e'.u * y.vert u - x.vert u * y.vert e'.u) else 0) := by
    unfold edgeSum f3
    rw [finSum_swap]
    apply finSum_congr; intro u
    refine (finSum_congr fun v => ?_).trans
      (finSum_ite_eq e'.u (fun _ => if e'.u < u ∧ G.adj e'.u u then
        A e'.v u * (x.vert e'.u * y.vert u - x.vert u * y.vert e'.u) else 0))
    by_cases hv : v = e'.u
    · subst hv
      simp only [kronecker, ↓reduceIte, GraphLieAlg.bracket_edge, Edge.u, Edge.v]
      split
      · rename_i h; simp only [h, and_self, ↓reduceIte, CommField.one_mul]
      · rename_i h; simp only [h, ↓reduceIte]
    · simp only [hv, ↓reduceIte]
      split
      · simp only [Edge.u, Edge.v, kronecker, GraphLieAlg.bracket_edge]
        have hv' : v ≠ e'.val.fst := hv
        simp only [hv', ↓reduceIte, CommField.zero_mul]
      · rfl
  have hf2_eq : edgeSum f2 =
      finSum (fun u => if u < e'.u ∧ G.adj u e'.u then
        A e'.v u * (x.vert e'.u * y.vert u - x.vert u * y.vert e'.u) else 0) := by
    unfold edgeSum f2
    apply finSum_congr; intro u
    refine (finSum_congr fun v => ?_).trans
      (finSum_ite_eq e'.u (fun _ => if u < e'.u ∧ G.adj u e'.u then
        A e'.v u * (x.vert e'.u * y.vert u - x.vert u * y.vert e'.u) else 0))
    by_cases hv : v = e'.u
    · subst hv
      simp only [kronecker, ↓reduceIte, GraphLieAlg.bracket_edge, Edge.u, Edge.v]
      split
      · rename_i h
        simp only [h, and_self, ↓reduceIte, CommField.mul_one]
        rw [CommField.neg_mul, ← CommField.mul_neg]
        congr 1
        rw [CommField.sub_eq_add_neg, CommField.sub_eq_add_neg,
            CommField.neg_add, CommField.neg_neg, CommField.add_comm]
      · rename_i h; simp only [h, ↓reduceIte]
    · simp only [hv, ↓reduceIte]
      split
      · simp only [Edge.u, Edge.v, kronecker, GraphLieAlg.bracket_edge]
        have hv' : v ≠ e'.val.fst := hv
        simp only [hv', ↓reduceIte, CommField.mul_zero, CommField.neg_zero, CommField.zero_mul]
      · rfl
  have hf32 : edgeSum f3 + edgeSum f2 =
      finSum (fun u => A e'.v u * (x.vert e'.u * y.vert u - x.vert u * y.vert e'.u)) := by
    rw [hf3_eq, hf2_eq, ← finSum_add]
    apply finSum_congr; intro u
    by_cases heq : u = e'.u
    · subst heq
      have h1 : ¬ (e'.u < e'.u ∧ G.adj e'.u e'.u) := fun h => G.loopless _ h.2
      simp only [h1, ↓reduceIte, CommField.zero_add]
      rw [CommField.mul_comm (x.vert e'.u) (y.vert e'.u), CommField.sub_self,
          CommField.mul_zero]
    · by_cases hadj : G.adj u e'.u
      · by_cases hlt : u < e'.u
        · have hnot : ¬ (e'.u < u ∧ G.adj e'.u u) := fun h => Nat.lt_asymm hlt h.1
          simp [hlt, hadj, hnot, CommField.zero_add]
        · have hgt : e'.u < u := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Fin.val_ne_of_ne heq).symm
          have hnot : ¬ (u < e'.u ∧ G.adj u e'.u) := fun h => hlt h.1
          simp [hnot, hgt, G.symm hadj, CommField.add_zero]
      · have h1 : ¬ (u < e'.u ∧ G.adj u e'.u) := fun h => hadj h.2
        have h2 : ¬ (e'.u < u ∧ G.adj e'.u u) := fun h => hadj (G.symm h.2)
        simp only [h1, h2, ↓reduceIte, CommField.zero_add]
        rw [hvan2 u heq hadj, CommField.zero_mul]
  -- Rearrange `(f1 + f2) + (f3 + f4) = (f1 + f4) + (f3 + f2)` and match RHS!
  have hrearr : (edgeSum f1 + edgeSum f2) + (edgeSum f3 + edgeSum f4) =
      (edgeSum f1 + edgeSum f4) + (edgeSum f3 + edgeSum f2) := by
    calc (edgeSum f1 + edgeSum f2) + (edgeSum f3 + edgeSum f4)
        = edgeSum f1 + (edgeSum f2 + (edgeSum f3 + edgeSum f4)) := CommField.add_assoc _ _ _
      _ = edgeSum f1 + ((edgeSum f3 + edgeSum f4) + edgeSum f2) := by rw [CommField.add_comm (edgeSum f2)]
      _ = edgeSum f1 + ((edgeSum f4 + edgeSum f3) + edgeSum f2) := by rw [CommField.add_comm (edgeSum f3)]
      _ = edgeSum f1 + (edgeSum f4 + (edgeSum f3 + edgeSum f2)) := by rw [CommField.add_assoc]
      _ = (edgeSum f1 + edgeSum f4) + (edgeSum f3 + edgeSum f2) := by rw [← CommField.add_assoc]
  rw [hrearr, hf14, hf32]
  -- Expand both `finSum`s on LHS and match RHS
  have hL1 : finSum (fun u => A e'.u u * (x.vert u * y.vert e'.v - x.vert e'.v * y.vert u)) =
      finSum (fun u => A e'.u u * x.vert u) * y.vert e'.v -
      x.vert e'.v * finSum (fun u => A e'.u u * y.vert u) := by
    rw [CommField.sub_eq_add_neg, ← finSum_mul_right, ← finSum_mul_left, ← finSum_neg, ← finSum_add]
    apply finSum_congr; intro u
    rw [CommField.sub_eq_add_neg, CommField.left_distrib, CommField.mul_neg,
        CommField.mul_assoc]
    congr 1; congr 1
    rw [← CommField.mul_assoc, CommField.mul_comm (A e'.u u) (x.vert e'.v), CommField.mul_assoc]
  have hL2 : finSum (fun u => A e'.v u * (x.vert e'.u * y.vert u - x.vert u * y.vert e'.u)) =
      x.vert e'.u * finSum (fun u => A e'.v u * y.vert u) -
      finSum (fun u => A e'.v u * x.vert u) * y.vert e'.u := by
    rw [CommField.sub_eq_add_neg, ← finSum_mul_left, ← finSum_mul_right, ← finSum_neg, ← finSum_add]
    apply finSum_congr; intro u
    rw [CommField.sub_eq_add_neg, CommField.left_distrib, CommField.mul_neg,
        CommField.mul_assoc]
    congr 1
    rw [← CommField.mul_assoc, CommField.mul_comm (A e'.v u) (x.vert e'.u), CommField.mul_assoc]
  rw [hL1, hL2]
  simp only [CommField.sub_eq_add_neg]
  calc (finSum (fun u => A e'.u u * x.vert u) * y.vert e'.v +
        -(x.vert e'.v * finSum (fun u => A e'.u u * y.vert u))) +
       (x.vert e'.u * finSum (fun u => A e'.v u * y.vert u) +
        -(finSum (fun u => A e'.v u * x.vert u) * y.vert e'.u))
      = finSum (fun u => A e'.u u * x.vert u) * y.vert e'.v +
        (-(x.vert e'.v * finSum (fun u => A e'.u u * y.vert u)) +
         (x.vert e'.u * finSum (fun u => A e'.v u * y.vert u) +
          -(finSum (fun u => A e'.v u * x.vert u) * y.vert e'.u))) := CommField.add_assoc _ _ _
    _ = finSum (fun u => A e'.u u * x.vert u) * y.vert e'.v +
        ((-(finSum (fun u => A e'.v u * x.vert u) * y.vert e'.u) +
          x.vert e'.u * finSum (fun u => A e'.v u * y.vert u)) +
         -(x.vert e'.v * finSum (fun u => A e'.u u * y.vert u))) := by
          rw [CommField.add_comm (-(x.vert e'.v * _)),
              CommField.add_comm (x.vert e'.u * _)]
    _ = finSum (fun u => A e'.u u * x.vert u) * y.vert e'.v +
        (-(finSum (fun u => A e'.v u * x.vert u) * y.vert e'.u) +
         (x.vert e'.u * finSum (fun u => A e'.v u * y.vert u) +
          -(x.vert e'.v * finSum (fun u => A e'.u u * y.vert u)))) := by
          rw [CommField.add_assoc]
    _ = (finSum (fun u => A e'.u u * x.vert u) * y.vert e'.v +
         -(finSum (fun u => A e'.v u * x.vert u) * y.vert e'.u)) +
        (x.vert e'.u * finSum (fun u => A e'.v u * y.vert u) +
         -(x.vert e'.v * finSum (fun u => A e'.u u * y.vert u))) := by
          rw [← CommField.add_assoc]

/-- **THEOREM 1 (Complete Characterization of `Der(n_G)`)**:
A `K`-linear endomorphism `D` of `n_G` is a derivation if and only if:
1. `C = 0` (i.e., `D` preserves the derived subalgebra `E_K`),
2. `A ∈ Inc_K(V, ≼_G)` (i.e., `A_{w,u} = 0` whenever `N_G(w) ⊈ N_G[u]`), and
3. `F = Â` (uniquely determined by `A`),
with `B ∈ Hom_K(V_K, E_K)` completely arbitrary. -/
theorem isDerivation_iff (D : LinMap G K) :
    IsDerivation G D ↔
      (∀ w e, D.matC w e = 0) ∧
      InVicinalInc G D.matA ∧
      (∀ e' e, D.matF e' e = inducedEdgeMat G D.matA e' e) := by
  constructor
  · intro hD
    -- (1) C = 0: apply `hD` to `vertBasis e.u` and `vertBasis e.v`
    have hC : ∀ w e, D.matC w e = 0 := by
      intro w e
      have h1 := congrArg (fun z => z.vert w) (hD (GraphLieAlg.vertBasis e.u) (GraphLieAlg.vertBasis e.v))
      rw [GraphLieAlg.bracket_vertBasis_edge e] at h1
      simp only [GraphLieAlg.add_vert, GraphLieAlg.bracket_vert, CommField.zero_add] at h1
      exact h1
    -- (2) A ∈ Inc_K(V, ≼_G)
    have hA : InVicinalInc G D.matA := by
      intro w u hnot
      have hv_ex : ∃ v, G.adj w v ∧ ¬ G.adj u v ∧ v ≠ u :=
        Classical.byContradiction fun hno => hnot fun v hwv =>
          Classical.byContradiction fun hnt =>
            hno ⟨v, hwv, fun h => hnt (Or.inl h), fun h => hnt (Or.inr h)⟩
      rcases hv_ex with ⟨v, hwv, hnuv, hvu⟩
      let e := Edge.mkOfAdj hwv
      have h1 := congrArg (fun z => z.edge e) (hD (GraphLieAlg.vertBasis u) (GraphLieAlg.vertBasis v))
      rw [GraphLieAlg.bracket_vertBasis_of_not_adj hnuv, D.map_zero] at h1
      simp only [GraphLieAlg.zero_edge, GraphLieAlg.add_edge, GraphLieAlg.bracket_edge] at h1
      -- Show `[vertBasis u, D(vertBasis v)].edge e = 0` because `u ≠ e.u` and `u ≠ e.v`!
      have hu_ne_w : u ≠ w := fun h => hnuv (h ▸ hwv)
      have hu_ne_v : u ≠ v := hvu.symm
      have hu_ne_eu : u ≠ e.u := by
        unfold e Edge.mkOfAdj; by_cases hlt : w < v <;> simp [hlt, Edge.u, hu_ne_w, hu_ne_v]
      have hu_ne_ev : u ≠ e.v := by
        unfold e Edge.mkOfAdj; by_cases hlt : w < v <;> simp [hlt, Edge.v, hu_ne_w, hu_ne_v]
      simp only [GraphLieAlg.vertBasis, kronecker, hu_ne_eu, hu_ne_ev, ↓reduceIte,
        CommField.zero_mul, CommField.sub_self, CommField.add_zero] at h1
      -- Now evaluate `[D(vertBasis u), vertBasis v].edge e = 0`
      unfold e Edge.mkOfAdj at h1
      by_cases hlt : w < v
      · simp only [hlt, ↓reduceDIte, Edge.u, Edge.v] at h1
        have hvw : v ≠ w := (G.ne_of_adj hwv).symm
        simp only [hvw, ↓reduceIte, CommField.mul_one, CommField.mul_zero,
          CommField.sub_eq_add_neg, CommField.neg_zero, CommField.add_zero] at h1
        exact h1.symm
      · simp only [hlt, ↓reduceDIte, Edge.u, Edge.v] at h1
        have hvw : v ≠ w := (G.ne_of_adj hwv).symm
        simp only [hvw, ↓reduceIte, CommField.mul_one, CommField.mul_zero,
          CommField.sub_eq_add_neg, CommField.zero_add] at h1
        exact (CommField.neg_eq_zero_iff _).mp h1.symm
    -- (3) F = inducedEdgeMat G D.matA
    have hF : ∀ e' e, D.matF e' e = inducedEdgeMat G D.matA e' e := by
      intro e' e
      have h1 := congrArg (fun z => z.edge e') (hD (GraphLieAlg.vertBasis e.u) (GraphLieAlg.vertBasis e.v))
      rw [GraphLieAlg.bracket_vertBasis_edge e] at h1
      exact h1
    exact ⟨hC, hA, hF⟩
  · rintro ⟨hC, hA, hF⟩ x y
    ext w
    · -- Vertex component: both sides are 0!
      rw [D.apply_vert]
      simp only [GraphLieAlg.bracket_vert, GraphLieAlg.add_vert, CommField.zero_add]
      have h1 : finSum (fun u : Fin n => D.matA w u * (0 : K)) = 0 := by
        rw [finSum_congr (g := fun _ => 0) (fun _ => CommField.mul_zero _)]
        exact finSum_zero
      have h2 : edgeSum (fun e : Edge G => D.matC w e * (GraphLieAlg.bracket x y).edge e) = 0 := by
        rw [edgeSum_congr (g := fun _ => 0) (fun e => by rw [hC w e, CommField.zero_mul])]
        exact edgeSum_zero
      rw [h1, h2, CommField.zero_add]
    · -- Edge component: use `inducedEdgeMat_action`!
      rw [D.apply_edge]
      have h1 : finSum (fun u : Fin n => D.matB w u * (0 : K)) = 0 := by
        rw [finSum_congr (g := fun _ => 0) (fun _ => CommField.mul_zero _)]
        exact finSum_zero
      simp only [GraphLieAlg.bracket_vert]
      rw [h1, CommField.zero_add]
      rw [edgeSum_congr (fun e => by rw [hF w e])]
      rw [inducedEdgeMat_action hA x y w]
      simp only [GraphLieAlg.add_edge, GraphLieAlg.bracket_edge]
      have hDx : ∀ u, (D.toFun x).vert u = finSum (fun i => D.matA u i * x.vert i) := by
        intro u
        rw [D.apply_vert]
        have hc : edgeSum (fun e => D.matC u e * x.edge e) = 0 := by
          rw [edgeSum_congr (g := fun _ => 0) (fun e => by rw [hC u e, CommField.zero_mul])]
          exact edgeSum_zero
        rw [hc, CommField.add_zero]
      have hDy : ∀ u, (D.toFun y).vert u = finSum (fun i => D.matA u i * y.vert i) := by
        intro u
        rw [D.apply_vert]
        have hc : edgeSum (fun e => D.matC u e * y.edge e) = 0 := by
          rw [edgeSum_congr (g := fun _ => 0) (fun e => by rw [hC u e, CommField.zero_mul])]
          exact edgeSum_zero
        rw [hc, CommField.add_zero]
      rw [hDx w.u, hDx w.v, hDy w.u, hDy w.v]

/-- Canonical construction of a derivation from `(A, B)` with `A ∈ Inc_K(V, ≼_G)`. -/
def mkDerivation (A : Fin n → Fin n → K) (B : Edge G → Fin n → K) : LinMap G K :=
  LinMap.ofBlocks A B (fun _ _ => 0) (inducedEdgeMat G A)

theorem mkDerivation_isDerivation {A : Fin n → Fin n → K} (hA : InVicinalInc G A)
    (B : Edge G → Fin n → K) :
    IsDerivation G (mkDerivation A B) := by
  rw [isDerivation_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro w e; exact LinMap.matC_ofBlocks _ _ _ _ w e
  · intro w u hnot
    unfold mkDerivation
    rw [LinMap.matA_ofBlocks]
    exact hA w u hnot
  · intro e' e
    unfold mkDerivation
    rw [LinMap.matF_ofBlocks]
    unfold inducedEdgeMat
    simp only [LinMap.matA_ofBlocks]

/-- Every derivation is of the form `mkDerivation D.matA D.matB`. -/
theorem eq_mkDerivation_of_isDerivation {D : LinMap G K} (hD : IsDerivation G D) :
    D = mkDerivation D.matA D.matB := by
  rcases (isDerivation_iff D).mp hD with ⟨hC, _, hF⟩
  unfold mkDerivation
  conv => lhs; rw [← LinMap.ofBlocks_mat D]
  congr 1
  · funext w e; exact hC w e
  · funext e' e; exact hF e' e

/-- The commutator `[D₁, D₂]` of two derivations is a derivation, with `A`-block `[A₁, A₂]`. -/
theorem comm_isDerivation {D₁ D₂ : LinMap G K}
    (h1 : IsDerivation G D₁) (h2 : IsDerivation G D₂) :
    IsDerivation G (LinMap.comm D₁ D₂) := by
  intro x y
  -- Standard Leibniz computation: `[D₁, D₂]([x, y]) = [[D₁, D₂]x, y] + [x, [D₁, D₂]y]`
  have h12 : D₁.toFun (D₂.toFun (GraphLieAlg.bracket x y)) =
      GraphLieAlg.bracket (D₁.toFun (D₂.toFun x)) y +
      GraphLieAlg.bracket (D₂.toFun x) (D₁.toFun y) +
      (GraphLieAlg.bracket (D₁.toFun x) (D₂.toFun y) +
       GraphLieAlg.bracket x (D₁.toFun (D₂.toFun y))) := by
    rw [h2 x y, D₁.map_add, h1 (D₂.toFun x) y, h1 x (D₂.toFun y)]
  have h21 : D₂.toFun (D₁.toFun (GraphLieAlg.bracket x y)) =
      GraphLieAlg.bracket (D₂.toFun (D₁.toFun x)) y +
      GraphLieAlg.bracket (D₁.toFun x) (D₂.toFun y) +
      (GraphLieAlg.bracket (D₂.toFun x) (D₁.toFun y) +
       GraphLieAlg.bracket x (D₂.toFun (D₁.toFun y))) := by
    rw [h1 x y, D₂.map_add, h2 (D₁.toFun x) y, h2 x (D₁.toFun y)]
  simp only [LinMap.comm, LinMap.subMap, LinMap.comp]
  rw [h12, h21]
  ext i
  · simp [CommField.zero_add, CommField.neg_zero]
  · -- Coordinate-wise cancellation of the two cross terms!
    simp only [GraphLieAlg.add_edge, GraphLieAlg.neg_edge, GraphLieAlg.bracket_edge,
      GraphLieAlg.add_vert, GraphLieAlg.neg_vert]
    -- Let `a1 = [D1(D2 x), y]`, `b = [D2 x, D1 y]`, `c = [D1 x, D2 y]`, `d1 = [x, D1(D2 y)]`
    -- `a2 = [D2(D1 x), y]`, `d2 = [x, D2(D1 y)]`.
    -- LHS = ((a1 + b) + (c + d1)) + -((a2 + c) + (b + d2))
    -- RHS = (a1 + -a2) + (d1 + -d2)
    have hRHS1 :
        ((D₁.toFun (D₂.toFun x)).vert i.u + -(D₂.toFun (D₁.toFun x)).vert i.u) * y.vert i.v -
        ((D₁.toFun (D₂.toFun x)).vert i.v + -(D₂.toFun (D₁.toFun x)).vert i.v) * y.vert i.u =
        ((D₁.toFun (D₂.toFun x)).vert i.u * y.vert i.v - (D₁.toFun (D₂.toFun x)).vert i.v * y.vert i.u) +
        -((D₂.toFun (D₁.toFun x)).vert i.u * y.vert i.v - (D₂.toFun (D₁.toFun x)).vert i.v * y.vert i.u) := by
      simp only [CommField.right_distrib, CommField.neg_mul, CommField.sub_eq_add_neg,
        CommField.neg_add, CommField.neg_neg]
      calc ((D₁.toFun (D₂.toFun x)).vert i.u * y.vert i.v + -((D₂.toFun (D₁.toFun x)).vert i.u * y.vert i.v)) +
           (-((D₁.toFun (D₂.toFun x)).vert i.v * y.vert i.u) + (D₂.toFun (D₁.toFun x)).vert i.v * y.vert i.u)
          = (D₁.toFun (D₂.toFun x)).vert i.u * y.vert i.v +
            (-((D₂.toFun (D₁.toFun x)).vert i.u * y.vert i.v) +
             (-((D₁.toFun (D₂.toFun x)).vert i.v * y.vert i.u) + (D₂.toFun (D₁.toFun x)).vert i.v * y.vert i.u)) :=
              CommField.add_assoc _ _ _
        _ = (D₁.toFun (D₂.toFun x)).vert i.u * y.vert i.v +
            ((-((D₂.toFun (D₁.toFun x)).vert i.u * y.vert i.v) + -((D₁.toFun (D₂.toFun x)).vert i.v * y.vert i.u)) +
             (D₂.toFun (D₁.toFun x)).vert i.v * y.vert i.u) := by
              rw [← CommField.add_assoc (-((D₂.toFun (D₁.toFun x)).vert i.u * y.vert i.v))]
        _ = (D₁.toFun (D₂.toFun x)).vert i.u * y.vert i.v +
            ((-((D₁.toFun (D₂.toFun x)).vert i.v * y.vert i.u) + -((D₂.toFun (D₁.toFun x)).vert i.u * y.vert i.v)) +
             (D₂.toFun (D₁.toFun x)).vert i.v * y.vert i.u) := by
              rw [CommField.add_comm (-((D₂.toFun (D₁.toFun x)).vert i.u * y.vert i.v))]
        _ = (D₁.toFun (D₂.toFun x)).vert i.u * y.vert i.v +
            (-((D₁.toFun (D₂.toFun x)).vert i.v * y.vert i.u) +
             (-((D₂.toFun (D₁.toFun x)).vert i.u * y.vert i.v) + (D₂.toFun (D₁.toFun x)).vert i.v * y.vert i.u)) := by
              rw [CommField.add_assoc]
        _ = ((D₁.toFun (D₂.toFun x)).vert i.u * y.vert i.v + -((D₁.toFun (D₂.toFun x)).vert i.v * y.vert i.u)) +
            (-((D₂.toFun (D₁.toFun x)).vert i.u * y.vert i.v) + (D₂.toFun (D₁.toFun x)).vert i.v * y.vert i.u) := by
              rw [← CommField.add_assoc]
    have hRHS2 :
        x.vert i.u * ((D₁.toFun (D₂.toFun y)).vert i.v + -(D₂.toFun (D₁.toFun y)).vert i.v) -
        x.vert i.v * ((D₁.toFun (D₂.toFun y)).vert i.u + -(D₂.toFun (D₁.toFun y)).vert i.u) =
        (x.vert i.u * (D₁.toFun (D₂.toFun y)).vert i.v - x.vert i.v * (D₁.toFun (D₂.toFun y)).vert i.u) +
        -(x.vert i.u * (D₂.toFun (D₁.toFun y)).vert i.v - x.vert i.v * (D₂.toFun (D₁.toFun y)).vert i.u) := by
      simp only [CommField.left_distrib, CommField.mul_neg, CommField.sub_eq_add_neg,
        CommField.neg_add, CommField.neg_neg]
      calc (x.vert i.u * (D₁.toFun (D₂.toFun y)).vert i.v + -(x.vert i.u * (D₂.toFun (D₁.toFun y)).vert i.v)) +
           (-(x.vert i.v * (D₁.toFun (D₂.toFun y)).vert i.u) + x.vert i.v * (D₂.toFun (D₁.toFun y)).vert i.u)
          = x.vert i.u * (D₁.toFun (D₂.toFun y)).vert i.v +
            (-(x.vert i.u * (D₂.toFun (D₁.toFun y)).vert i.v) +
             (-(x.vert i.v * (D₁.toFun (D₂.toFun y)).vert i.u) + x.vert i.v * (D₂.toFun (D₁.toFun y)).vert i.u)) :=
              CommField.add_assoc _ _ _
        _ = x.vert i.u * (D₁.toFun (D₂.toFun y)).vert i.v +
            ((-(x.vert i.u * (D₂.toFun (D₁.toFun y)).vert i.v) + -(x.vert i.v * (D₁.toFun (D₂.toFun y)).vert i.u)) +
             x.vert i.v * (D₂.toFun (D₁.toFun y)).vert i.u) := by
              rw [← CommField.add_assoc (-(x.vert i.u * (D₂.toFun (D₁.toFun y)).vert i.v))]
        _ = x.vert i.u * (D₁.toFun (D₂.toFun y)).vert i.v +
            ((-(x.vert i.v * (D₁.toFun (D₂.toFun y)).vert i.u) + -(x.vert i.u * (D₂.toFun (D₁.toFun y)).vert i.v)) +
             x.vert i.v * (D₂.toFun (D₁.toFun y)).vert i.u) := by
              rw [CommField.add_comm (-(x.vert i.u * (D₂.toFun (D₁.toFun y)).vert i.v))]
        _ = x.vert i.u * (D₁.toFun (D₂.toFun y)).vert i.v +
            (-(x.vert i.v * (D₁.toFun (D₂.toFun y)).vert i.u) +
             (-(x.vert i.u * (D₂.toFun (D₁.toFun y)).vert i.v) + x.vert i.v * (D₂.toFun (D₁.toFun y)).vert i.u)) := by
              rw [CommField.add_assoc]
        _ = (x.vert i.u * (D₁.toFun (D₂.toFun y)).vert i.v + -(x.vert i.v * (D₁.toFun (D₂.toFun y)).vert i.u)) +
            (-(x.vert i.u * (D₂.toFun (D₁.toFun y)).vert i.v) + x.vert i.v * (D₂.toFun (D₁.toFun y)).vert i.u) := by
              rw [← CommField.add_assoc]
    rw [hRHS1, hRHS2]
    -- General abelian group cancellation: `((a1 + b) + (c + d1)) + -((a2 + c) + (b + d2)) = (a1 + -a2) + (d1 + -d2)`
    have hcancel : ∀ a1 a2 b c d1 d2 : K,
        ((a1 + b) + (c + d1)) + -((a2 + c) + (b + d2)) = (a1 + -a2) + (d1 + -d2) := by
      intro a1 a2 b c d1 d2
      have hsub1 : (a1 + b) + (c + d1) = (a1 + d1) + (b + c) := by
        calc (a1 + b) + (c + d1)
            = a1 + (b + (c + d1)) := CommField.add_assoc _ _ _
          _ = a1 + ((b + c) + d1) := by rw [← CommField.add_assoc b]
          _ = a1 + (d1 + (b + c)) := by rw [CommField.add_comm (b + c)]
          _ = (a1 + d1) + (b + c) := by rw [← CommField.add_assoc]
      have hsub2 : (a2 + c) + (b + d2) = (a2 + d2) + (b + c) := by
        calc (a2 + c) + (b + d2)
            = a2 + (c + (b + d2)) := CommField.add_assoc _ _ _
          _ = a2 + ((c + b) + d2) := by rw [← CommField.add_assoc c]
          _ = a2 + ((b + c) + d2) := by rw [CommField.add_comm c b]
          _ = a2 + (d2 + (b + c)) := by rw [CommField.add_comm (b + c)]
          _ = (a2 + d2) + (b + c) := by rw [← CommField.add_assoc]
      rw [hsub1, hsub2, CommField.neg_add]
      calc ((a1 + d1) + (b + c)) + (-(a2 + d2) + -(b + c))
          = (a1 + d1) + ((b + c) + (-(a2 + d2) + -(b + c))) := CommField.add_assoc _ _ _
        _ = (a1 + d1) + ((b + c) + (-(b + c) + -(a2 + d2))) := by rw [CommField.add_comm (-(a2 + d2))]
        _ = (a1 + d1) + (((b + c) + -(b + c)) + -(a2 + d2)) := by rw [← CommField.add_assoc (b + c)]
        _ = (a1 + d1) + (0 + -(a2 + d2)) := by rw [CommField.add_neg_cancel]
        _ = (a1 + d1) + -(a2 + d2) := by rw [CommField.zero_add]
        _ = (a1 + d1) + (-a2 + -d2) := by rw [CommField.neg_add]
        _ = a1 + (d1 + (-a2 + -d2)) := CommField.add_assoc _ _ _
        _ = a1 + ((d1 + -a2) + -d2) := by rw [← CommField.add_assoc d1]
        _ = a1 + ((-a2 + d1) + -d2) := by rw [CommField.add_comm d1]
        _ = a1 + (-a2 + (d1 + -d2)) := by rw [CommField.add_assoc]
        _ = (a1 + -a2) + (d1 + -d2) := by rw [← CommField.add_assoc]
    exact hcancel _ _ _ _ _ _

/-- The `A`-block of `[D₁, D₂]` is `[A₁, A₂]` for any two derivations. -/
theorem comm_matA_of_isDerivation {D₁ D₂ : LinMap G K}
    (h1 : IsDerivation G D₁) (h2 : IsDerivation G D₂) (w u : Fin n) :
    (LinMap.comm D₁ D₂).matA w u = matComm D₁.matA D₂.matA w u := by
  have hC1 : ∀ x e, D₁.matC x e = 0 := ((isDerivation_iff D₁).mp h1).1
  have hC2 : ∀ x e, D₂.matC x e = 0 := ((isDerivation_iff D₂).mp h2).1
  simp only [LinMap.matA, LinMap.comm, LinMap.subMap, LinMap.comp, GraphLieAlg.add_vert,
    GraphLieAlg.neg_vert, matComm, matMul, CommField.sub_eq_add_neg]
  rw [D₁.apply_vert, D₂.apply_vert]
  have hc1 : edgeSum (fun e => D₁.matC w e * (D₂.toFun (GraphLieAlg.vertBasis u)).edge e) = 0 := by
    rw [edgeSum_congr (g := fun _ => 0) (fun e => by rw [hC1 w e, CommField.zero_mul])]
    exact edgeSum_zero
  have hc2 : edgeSum (fun e => D₂.matC w e * (D₁.toFun (GraphLieAlg.vertBasis u)).edge e) = 0 := by
    rw [edgeSum_congr (g := fun _ => 0) (fun e => by rw [hC2 w e, CommField.zero_mul])]
    exact edgeSum_zero
  rw [hc1, hc2, CommField.add_zero, CommField.add_zero]
  rfl

/-! ## 3. Combinatorial-Algebraic Dictionary for `Der(n_G)` -/

/-- Elementary matrix unit `E_{w, u}` on `Fin n`. -/
def elemMat (w u : Fin n) (i j : Fin n) : K :=
  if i = w ∧ j = u then 1 else 0

theorem elemMat_in_vicinalInc_iff (w u : Fin n) :
    InVicinalInc G (elemMat (K := K) w u) ↔ G.VicinalLe w u := by
  constructor
  · intro h
    refine Classical.byContradiction fun hnot => ?_
    have h1 := h w u hnot
    simp only [elemMat, and_self, ↓reduceIte] at h1
    exact CommField.one_ne_zero h1
  · intro hle i j hnot
    unfold elemMat
    split
    · rename_i hij; rcases hij with ⟨rfl, rfl⟩; exact False.elim (hnot hle)
    · rfl

/-- **Antichain–Abelianity Theorem**: `Inc_K(V, ≼_G)` consists solely of diagonal matrices
if and only if `(V, ≼_G)` is an antichain. -/
theorem isAntichain_iff_vicinalInc_diagonal :
    G.IsVicinalAntichain ↔
      ∀ A : Fin n → Fin n → K, InVicinalInc G A → ∀ w u : Fin n, w ≠ u → A w u = 0 := by
  constructor
  · intro hant A hA w u hne
    apply hA w u
    intro hle
    exact hne (hant w u hle)
  · intro hdiag w u hwu
    refine Classical.byContradiction fun hne => ?_
    have h1 := hdiag (elemMat w u) ((elemMat_in_vicinalInc_iff w u).mpr hwu) w u hne
    simp only [elemMat, and_self, ↓reduceIte] at h1
    exact CommField.one_ne_zero h1

/-- **Maximal Graded Derivations Theorem**: `Inc_K(V, ≼_G) = M_n(K)` if and only if
`G` is either complete or empty. -/
theorem isComplete_or_empty_iff_vicinalInc_all :
    ((∀ u v : Fin n, u ≠ v → G.adj u v) ∨ (∀ u v : Fin n, ¬ G.adj u v)) ↔
      (∀ A : Fin n → Fin n → K, InVicinalInc G A) := by
  constructor
  · rintro (hcomp | hempty) A w u hnot
    · exfalso; apply hnot
      intro x hwx
      by_cases hxu : x = u
      · exact Or.inr hxu
      · exact Or.inl (hcomp u x (fun h => hxu h.symm))
    · exfalso; apply hnot
      intro x hwx
      exact False.elim (hempty w x hwx)
  · intro hall
    by_cases hcomp : ∀ u v : Fin n, u ≠ v → G.adj u v
    · exact Or.inl hcomp
    · right
      -- If there is a non-edge `{a, b}` (`a ≠ b`), then `G` must have NO edges at all!
      have hne_ex : ∃ a b : Fin n, a ≠ b ∧ ¬ G.adj a b :=
        Classical.byContradiction fun hno => hcomp fun a b hab =>
          Classical.byContradiction fun hnadj => hno ⟨a, b, hab, hnadj⟩
      rcases hne_ex with ⟨a, b, hab, hnab⟩
      have hvic : ∀ w u : Fin n, G.VicinalLe w u :=
        fun w u => (elemMat_in_vicinalInc_iff (K := K) w u).mp (hall (elemMat w u))
      intro x y hxy
      -- From `x ≼_G a` and `y ∈ N(x)`, we get `y ∈ N[a]`; from `x ≼_G b`, `y ∈ N[b]`.
      -- Better: if `x` has neighbor `y`, then `a ≼_G ...` wait: `x ≼_G a` and `y ≼_G a`!
      -- Wait: `x ≼_G a` gives `G.adj a y ∨ y = a`.
      -- If `y = a`, then `G.adj x a`, so `x ∈ N(a)`. Since `a ≼_G b`, `x ∈ N[b]`, so `G.adj b x ∨ x = b`.
      -- Wait: `x ≼_G b` with `a ∈ N(x)` gives `G.adj b a ∨ a = b`, CONTRADICTION!!
      -- If `G.adj a y`, then `a ∈ N(y)`. Since `y ≼_G b`, `G.adj b a ∨ a = b`, CONTRADICTION!!
      rcases hvic x a y hxy with hay | hya
      · rcases hvic y b a (G.symm hay) with hba | hba_eq
        · exact hnab (G.symm hba)
        · exact hab hba_eq
      · subst hya
        rcases hvic x b y hxy with hby | hby_eq
        · exact hnab (G.symm hby)
        · exact hab hby_eq

/-! ### Helper: Linear Extension of a Total Preorder on `Fin n` -/

/-- Sort a list of elements with respect to a decidable total preorder. -/
private def insertBy {α : Type} (le : α → α → Bool) (a : α) : List α → List α
  | [] => [a]
  | b :: bs => if le a b then a :: b :: bs else b :: insertBy le a bs

private def sortBy {α : Type} (le : α → α → Bool) : List α → List α
  | [] => []
  | a :: as => insertBy le a (sortBy le as)

private theorem mem_insertBy {α : Type} (le : α → α → Bool) (a x : α) :
    ∀ l : List α, x ∈ insertBy le a l ↔ x = a ∨ x ∈ l
  | [] => by simp [insertBy]
  | b :: bs => by
    unfold insertBy
    split
    · simp [List.mem_cons]
    · simp only [List.mem_cons, mem_insertBy le a x bs]
      exact ⟨fun h => match h with
        | Or.inl h1 => Or.inr (Or.inl h1)
        | Or.inr (Or.inl h2) => Or.inl h2
        | Or.inr (Or.inr h3) => Or.inr (Or.inr h3),
        fun h => match h with
        | Or.inl h1 => Or.inr (Or.inl h1)
        | Or.inr (Or.inl h2) => Or.inl h2
        | Or.inr (Or.inr h3) => Or.inr (Or.inr h3)⟩

private theorem length_insertBy {α : Type} (le : α → α → Bool) (a : α) :
    ∀ l : List α, (insertBy le a l).length = l.length + 1
  | [] => rfl
  | b :: bs => by
    unfold insertBy
    split
    · rfl
    · simp [length_insertBy le a bs]

private theorem nodup_insertBy {α : Type} (le : α → α → Bool) {a : α} {l : List α}
    (ha : a ∉ l) (hl : l.Nodup) : (insertBy le a l).Nodup := by
  induction l with
  | nil => simp [insertBy]
  | cons b bs ih =>
    unfold insertBy
    have hab : a ≠ b := fun h => ha (h ▸ List.mem_cons_self)
    have habs : a ∉ bs := fun h => ha (List.mem_cons_of_mem b h)
    have ⟨hb_not, hbs_nodup⟩ := List.nodup_cons.mp hl
    split
    · exact List.nodup_cons.mpr ⟨ha, hl⟩
    · apply List.nodup_cons.mpr
      refine ⟨?_, ih habs hbs_nodup⟩
      rw [mem_insertBy]
      rintro (rfl | h)
      · exact hab rfl
      · exact hb_not h

private theorem pairwise_insertBy {α : Type} (le : α → α → Bool)
    (htot : ∀ x y, le x y = true ∨ le y x = true)
    (htrans : ∀ {x y z}, le x y = true → le y z = true → le x z = true)
    (a : α) :
    ∀ {l : List α}, List.Pairwise (fun x y => le x y = true) l →
      List.Pairwise (fun x y => le x y = true) (insertBy le a l)
  | [], _ => List.pairwise_singleton _ _
  | b :: bs, h => by
    unfold insertBy
    have ⟨hb_all, hbs_pw⟩ := List.pairwise_cons.mp h
    cases hle : le a b with
    | true =>
      simp only [↓reduceIte]
      apply List.pairwise_cons.mpr
      refine ⟨?_, h⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hle
      · exact htrans hle (hb_all x hx')
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hba : le b a = true := by
        rcases htot a b with h1 | h2
        · rw [hle] at h1; exact False.elim (Bool.false_ne_true h1)
        · exact h2
      apply List.pairwise_cons.mpr
      refine ⟨?_, pairwise_insertBy le htot htrans a hbs_pw⟩
      intro x hx
      rw [mem_insertBy] at hx
      rcases hx with rfl | hx'
      · exact hba
      · exact hb_all x hx'

private theorem mem_sortBy {α : Type} (le : α → α → Bool) (x : α) :
    ∀ l : List α, x ∈ sortBy le l ↔ x ∈ l
  | [] => by simp [sortBy]
  | a :: as => by
    simp only [sortBy, mem_insertBy, mem_sortBy le x as, List.mem_cons]

private theorem length_sortBy {α : Type} (le : α → α → Bool) :
    ∀ l : List α, (sortBy le l).length = l.length
  | [] => rfl
  | a :: as => by simp [sortBy, length_insertBy, length_sortBy le as]

private theorem nodup_sortBy {α : Type} (le : α → α → Bool) :
    ∀ {l : List α}, l.Nodup → (sortBy le l).Nodup
  | [], _ => List.nodup_nil
  | a :: as, h => by
    have ⟨ha, has⟩ := List.nodup_cons.mp h
    apply nodup_insertBy
    · rw [mem_sortBy]; exact ha
    · exact nodup_sortBy le has

private theorem pairwise_sortBy {α : Type} (le : α → α → Bool)
    (htot : ∀ x y, le x y = true ∨ le y x = true)
    (htrans : ∀ {x y z}, le x y = true → le y z = true → le x z = true) :
    ∀ l : List α, List.Pairwise (fun x y => le x y = true) (sortBy le l)
  | [] => List.Pairwise.nil
  | a :: as => pairwise_insertBy le htot htrans a (pairwise_sortBy le htot htrans as)

private theorem pairwise_getElem {α : Type} {R : α → α → Prop} :
    ∀ {l : List α}, List.Pairwise R l →
      ∀ (i j : Nat) (hi : i < l.length) (hj : j < l.length), i < j → R l[i] l[j]
  | [], _, i, _, hi, _, _ => False.elim (Nat.not_lt_zero i hi)
  | a :: as, h, 0, j + 1, _, hj, _ => by
    have ⟨ha, _⟩ := List.pairwise_cons.mp h
    have hj' : j < as.length := Nat.lt_of_succ_lt_succ hj
    exact ha as[j] (List.getElem_mem hj')
  | a :: as, h, i + 1, j + 1, hi, hj, hij => by
    have ⟨_, has⟩ := List.pairwise_cons.mp h
    exact pairwise_getElem has i j (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj)
      (Nat.lt_of_succ_lt_succ hij)
  | a :: as, _, _, 0, _, _, hij => False.elim (Nat.not_lt_zero _ hij)

private theorem nodup_getElem_inj {α : Type} :
    ∀ {l : List α}, l.Nodup →
      ∀ (i j : Nat) (hi : i < l.length) (hj : j < l.length), l[i] = l[j] → i = j
  | [], _, i, _, hi, _, _ => False.elim (Nat.not_lt_zero i hi)
  | a :: as, h, 0, 0, _, _, _ => rfl
  | a :: as, h, 0, j + 1, _, hj, heq => by
    have ⟨ha, _⟩ := List.pairwise_cons.mp h
    have hj' : j < as.length := Nat.lt_of_succ_lt_succ hj
    have hmem : as[j] ∈ as := List.getElem_mem hj'
    exact False.elim (ha as[j] hmem heq)
  | a :: as, h, i + 1, 0, hi, _, heq => by
    have ⟨ha, _⟩ := List.pairwise_cons.mp h
    have hi' : i < as.length := Nat.lt_of_succ_lt_succ hi
    have hmem : as[i] ∈ as := List.getElem_mem hi'
    exact False.elim (ha as[i] hmem heq.symm)
  | a :: as, h, i + 1, j + 1, hi, hj, heq => by
    have ⟨_, has⟩ := List.pairwise_cons.mp h
    exact congrArg Nat.succ (nodup_getElem_inj has i j
      (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) heq)

/-- Decidability of `G.VicinalLe w u`. -/
instance decidableVicinalLe (G : SimpleGraph n) (w u : Fin n) :
    Decidable (G.VicinalLe w u) := by
  unfold SimpleGraph.VicinalLe
  infer_instance

/-- **THEOREM 2 (Threshold Graph–Parabolic Derivation Theorem)**:
A finite simple graph `G` is a threshold graph (contains no induced `P_4`, `C_4`, or `2K_2`)
if and only if `Inc_K(V, ≼_G)` contains a vertex-ordered Borel subalgebra of `gl(V_K)`, i.e.,
there exists a vertex ordering `π : Fin n → Fin n` (bijection) such that every matrix
upper-triangular with respect to `π` belongs to `Inc_K(V, ≼_G)`. -/
theorem isThreshold_iff_parabolic_vicinalInc :
    G.IsThreshold ↔
      ∃ (π : Fin n → Fin n),
        (Function.Injective π ∧ Function.Surjective π) ∧
        ∀ A : Fin n → Fin n → K,
          (∀ i j : Fin n, i.val > j.val → A (π i) (π j) = 0) →
          InVicinalInc G A := by
  rw [G.isThreshold_iff_vicinalTotal]
  constructor
  · intro htot
    let leB : Fin n → Fin n → Bool := fun u v => decide (G.VicinalLe u v)
    have hleB_iff : ∀ u v, leB u v = true ↔ G.VicinalLe u v :=
      fun u v => decide_eq_true_iff
    have htotB : ∀ u v, leB u v = true ∨ leB v u = true := by
      intro u v
      rcases htot u v with h | h
      · exact Or.inl ((hleB_iff u v).mpr h)
      · exact Or.inr ((hleB_iff v u).mpr h)
    have htransB : ∀ {x y z}, leB x y = true → leB y z = true → leB x z = true := by
      intro x y z h1 h2
      exact (hleB_iff x z).mpr (G.vicinalLe_trans ((hleB_iff x y).mp h1) ((hleB_iff y z).mp h2))
    let sorted := sortBy leB (List.finRange n)
    have hlen : sorted.length = n := by
      rw [length_sortBy, List.length_finRange]
    have hnodup : sorted.Nodup := nodup_sortBy leB (List.nodup_finRange n)
    have hpw : List.Pairwise (fun x y => leB x y = true) sorted :=
      pairwise_sortBy leB htotB htransB (List.finRange n)
    let π : Fin n → Fin n := fun i => sorted[i.val]'(by rw [hlen]; exact i.isLt)
    have hπ_inj : Function.Injective π := by
      intro i j hij
      have hidx := nodup_getElem_inj hnodup i.val j.val (by rw [hlen]; exact i.isLt)
        (by rw [hlen]; exact j.isLt) hij
      exact Fin.ext hidx
    have hπ_surj : Function.Surjective π := by
      intro v
      have hv_mem : v ∈ sorted := (mem_sortBy leB v (List.finRange n)).mpr (List.mem_finRange v)
      rcases List.mem_iff_getElem.mp hv_mem with ⟨idx, hidx, hval⟩
      refine ⟨⟨idx, hlen ▸ hidx⟩, hval⟩
    refine ⟨π, ⟨hπ_inj, hπ_surj⟩, ?_⟩
    intro A hupper w u hnot
    rcases hπ_surj w with ⟨i, rfl⟩
    rcases hπ_surj u with ⟨j, rfl⟩
    have hgt : i.val > j.val := by
      refine Classical.byContradiction fun hle => ?_
      have hle' : i.val ≤ j.val := Nat.le_of_not_lt hle
      by_cases heq : i.val = j.val
      · have hij : i = j := Fin.ext heq
        subst hij
        exact hnot (G.vicinalLe_refl (π i))
      · have hlt : i.val < j.val := Nat.lt_of_le_of_ne hle' heq
        have hrel := pairwise_getElem hpw i.val j.val (by rw [hlen]; exact i.isLt)
          (by rw [hlen]; exact j.isLt) hlt
        exact hnot ((hleB_iff (π i) (π j)).mp hrel)
    exact hupper i j hgt
  · rintro ⟨π, ⟨hπ_inj, hπ_surj⟩, hparab⟩ u v
    rcases hπ_surj u with ⟨i, rfl⟩
    rcases hπ_surj v with ⟨j, rfl⟩
    by_cases hle : i.val ≤ j.val
    · left
      -- `elemMat (π i) (π j)` is upper-triangular in `π`, hence in `Inc_K(V, ≼_G)`!
      have hupper : ∀ a b : Fin n, a.val > b.val →
          elemMat (K := K) (π i) (π j) (π a) (π b) = 0 := by
        intro a b hab
        unfold elemMat
        split
        · rename_i h; rcases h with ⟨ha, hb⟩
          have hai : a = i := hπ_inj ha
          have hbj : b = j := hπ_inj hb
          subst hai; subst hbj
          exact False.elim (Nat.not_lt_of_ge hle hab)
        · rfl
      exact (elemMat_in_vicinalInc_iff (K := K) (π i) (π j)).mp (hparab _ hupper)
    · right
      have hge : j.val ≤ i.val := Nat.le_of_lt (Nat.lt_of_not_ge hle)
      have hupper : ∀ a b : Fin n, a.val > b.val →
          elemMat (K := K) (π j) (π i) (π a) (π b) = 0 := by
        intro a b hab
        unfold elemMat
        split
        · rename_i h; rcases h with ⟨ha, hb⟩
          have haj : a = j := hπ_inj ha
          have hbi : b = i := hπ_inj hb
          subst haj; subst hbi
          exact False.elim (Nat.not_lt_of_ge hge hab)
        · rfl
      exact (elemMat_in_vicinalInc_iff (K := K) (π j) (π i)).mp (hparab _ hupper)

/-! ### Basis-Free Parabolicity Characterization (Arbitrary Complete Flag) -/

/-- A pair `(P, Pinv)` of `n × n` matrices is mutually inverse. -/
def IsInvertibleMat (P Pinv : Fin n → Fin n → K) : Prop :=
  (∀ i j : Fin n, matMul P Pinv i j = kronecker i j) ∧
  (∀ i j : Fin n, matMul Pinv P i j = kronecker i j)

/-- Upper-triangular matrices in the standard basis (`U i j = 0` for `i > j`). -/
def IsUpperTri (U : Fin n → Fin n → K) : Prop :=
  ∀ i j : Fin n, i.val > j.val → U i j = 0

/-- `Inc_K(V, ≼_G)` contains a split Borel subalgebra of `gl(V_K)` in *some* (arbitrary) basis:
there exists an invertible change-of-basis matrix `P` such that `P · U · P⁻¹ ∈ Inc_K(V, ≼_G)`
for every upper-triangular matrix `U`. -/
def ContainsSplitBorel (G : SimpleGraph n) (K : Type u) [CommField K] : Prop :=
  ∃ P Pinv : Fin n → Fin n → K,
    IsInvertibleMat P Pinv ∧
    ∀ U : Fin n → Fin n → K, IsUpperTri U → InVicinalInc G (matMul (matMul P U) Pinv)

/-- Helper: `(P · E_{a,b} · Pinv)_{w, u} = P_{w, a} * Pinv_{b, u}`. -/
private theorem matMul_elemMat (P Pinv : Fin n → Fin n → K) (a b w u : Fin n) :
    matMul (matMul P (elemMat a b)) Pinv w u = P w a * Pinv b u := by
  unfold matMul
  have h1 : ∀ k : Fin n,
      (finSum fun j => P w j * elemMat a b j k) = if k = b then P w a else 0 := by
    intro k
    by_cases hk : k = b
    · subst hk
      have hc : ∀ j : Fin n, P w j * elemMat a k j k = if j = a then P w j else 0 := by
        intro j
        unfold elemMat
        by_cases hj : j = a
        · subst hj; simp [CommField.mul_one]
        · simp [hj, CommField.mul_zero]
      rw [finSum_congr hc]
      simp only [↓reduceIte]
      exact finSum_ite_eq a (fun j => P w j)
    · have hc : ∀ j : Fin n, P w j * elemMat a b j k = 0 := by
        intro j
        unfold elemMat
        have hne : ¬ (j = a ∧ k = b) := fun h => hk h.2
        simp [hne, CommField.mul_zero]
      rw [finSum_congr hc]
      simp only [hk, ↓reduceIte]
      exact finSum_zero
  rw [finSum_congr fun k => by rw [h1 k]]
  have h2 : ∀ k : Fin n, (if k = b then P w a else (0 : K)) * Pinv k u =
      if k = b then P w a * Pinv k u else 0 := by
    intro k
    by_cases hk : k = b
    · simp [hk]
    · simp [hk, CommField.zero_mul]
  rw [finSum_congr h2]
  exact finSum_ite_eq b (fun k => P w a * Pinv k u)

/-- Helper: every nonempty subset of `Fin n` has a maximum element (by induction on a bound `m`). -/
private theorem exists_max_fin (P : Fin n → Prop) :
    (∃ k : Fin n, P k) → ∃ r : Fin n, P r ∧ ∀ k : Fin n, k.val > r.val → ¬ P k := by
  intro hex
  -- Prove by induction on `m` that if `∃ k, k.val < m ∧ P k`, then there is a max `r` with `r.val < m`.
  suffices h : ∀ m : Nat, (∃ k : Fin n, k.val < m ∧ P k) →
      ∃ r : Fin n, r.val < m ∧ P r ∧ ∀ k : Fin n, k.val < m → k.val > r.val → ¬ P k by
    rcases hex with ⟨k, hk⟩
    rcases h n ⟨k, k.isLt, hk⟩ with ⟨r, _, hr, hmax⟩
    exact ⟨r, hr, fun k hgt => hmax k k.isLt hgt⟩
  intro m
  induction m with
  | zero =>
    rintro ⟨k, hlt, _⟩
    exact False.elim (Nat.not_lt_zero _ hlt)
  | succ m ih =>
    rintro ⟨k, hlt, hk⟩
    by_cases htop : ∃ t : Fin n, t.val = m ∧ P t
    · rcases htop with ⟨t, htm, hPt⟩
      refine ⟨t, by rw [htm]; exact Nat.lt_succ_self m, hPt, fun j hj hgt => ?_⟩
      rw [htm] at hgt
      exact False.elim (Nat.not_lt_of_ge (Nat.le_of_lt_succ hj) hgt)
    · have hex_prev : ∃ j : Fin n, j.val < m ∧ P j := by
        have hne : k.val ≠ m := fun heq => htop ⟨k, heq, hk⟩
        exact ⟨k, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hlt) hne, hk⟩
      rcases ih hex_prev with ⟨r, hrm, hPr, hmax⟩
      refine ⟨r, Nat.lt_succ_of_lt hrm, hPr, fun j hj hgt hPj => ?_⟩
      by_cases hjm : j.val = m
      · exact htop ⟨j, hjm, hPj⟩
      · exact hmax j (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hj) hjm) hgt hPj

/-- Helper: a permutation `π : Fin n → Fin n` (bijection) has a two-sided inverse `π⁻¹`. -/
private theorem exists_inv_of_bijective {π : Fin n → Fin n}
    (hinj : Function.Injective π) (hsurj : Function.Surjective π) :
    ∃ πinv : Fin n → Fin n, (∀ i, π (πinv i) = i) ∧ (∀ i, πinv (π i) = i) := by
  let πinv : Fin n → Fin n := fun y => Classical.choose (hsurj y)
  have hright : ∀ y, π (πinv y) = y := fun y => Classical.choose_spec (hsurj y)
  have hleft : ∀ x, πinv (π x) = x := fun x => hinj (hright (π x))
  exact ⟨πinv, hright, hleft⟩

/-- **THEOREM 2' (Basis-Free Threshold Graph–Parabolic Derivation Theorem)**:
A finite simple graph `G` is a threshold graph (no induced `P_4`, `C_4`, `2K_2`)
if and only if `Inc_K(V, ≼_G)` contains a split Borel subalgebra of `gl(V_K)`
in *any* basis (i.e., is a parabolic subalgebra of `gl(V_K)`). -/
theorem isThreshold_iff_contains_split_borel :
    G.IsThreshold ↔ ContainsSplitBorel G K := by
  constructor
  · intro hthresh
    rcases (isThreshold_iff_parabolic_vicinalInc (K := K)).mp hthresh with ⟨π, ⟨hinj, hsurj⟩, hparab⟩
    rcases exists_inv_of_bijective hinj hsurj with ⟨πinv, hright, hleft⟩
    -- Permutation matrix `P w i = kronecker w (π i)` and `Pinv i u = kronecker (π i) u`
    let P : Fin n → Fin n → K := fun w i => kronecker w (π i)
    let Pinv : Fin n → Fin n → K := fun i u => kronecker (π i) u
    have hinv : IsInvertibleMat P Pinv := by
      constructor
      · intro w u
        unfold matMul P Pinv
        have hc : ∀ k : Fin n, kronecker (K := K) w (π k) * kronecker (π k) u =
            if k = πinv w then kronecker w u else 0 := by
          intro k
          by_cases hk : k = πinv w
          · subst hk
            simp only [↓reduceIte, hright w]
            unfold kronecker; simp [CommField.one_mul]
          · simp only [hk, ↓reduceIte]
            have hne : w ≠ π k := fun h => hk (by rw [h, hleft k])
            unfold kronecker; simp [hne, CommField.zero_mul]
        rw [finSum_congr hc]
        exact finSum_ite_eq (πinv w) (fun _ => kronecker w u)
      · intro i j
        unfold matMul P Pinv
        have hc : ∀ k : Fin n, kronecker (K := K) (π i) k * kronecker k (π j) =
            if k = π i then kronecker i j else 0 := by
          intro k
          by_cases hk : k = π i
          · subst hk
            simp only [↓reduceIte]
            unfold kronecker
            by_cases hij : i = j
            · subst hij; simp [CommField.one_mul]
            · have hπne : π i ≠ π j := fun h => hij (hinj h)
              simp [hij, hπne, CommField.one_mul]
          · simp only [hk, ↓reduceIte]
            have hne : π i ≠ k := fun h => hk h.symm
            unfold kronecker; simp [hne, CommField.zero_mul]
        rw [finSum_congr hc]
        exact finSum_ite_eq (π i) (fun _ => kronecker i j)
    refine ⟨P, Pinv, hinv, fun U hU => ?_⟩
    -- `(P · U · Pinv)_{π i, π j} = U i j`, which vanishes for `i > j`!
    apply hparab
    intro i j hij
    have heval : matMul (matMul P U) Pinv (π i) (π j) = U i j := by
      unfold matMul P Pinv
      have h1 : ∀ k : Fin n, (finSum fun a => kronecker (K := K) (π i) (π a) * U a k) = U i k := by
        intro k
        have hc : ∀ a : Fin n, kronecker (K := K) (π i) (π a) * U a k =
            if a = i then U a k else 0 := by
          intro a
          by_cases ha : a = i
          · subst ha; unfold kronecker; simp [CommField.one_mul]
          · have hne : π i ≠ π a := fun h => ha (hinj h).symm
            unfold kronecker; simp [ha, hne, CommField.zero_mul]
        rw [finSum_congr hc]
        exact finSum_ite_eq i (fun a => U a k)
      rw [finSum_congr fun k => by rw [h1 k]]
      have h2 : ∀ k : Fin n, U i k * kronecker (K := K) (π k) (π j) =
          if k = j then U i k else 0 := by
        intro k
        by_cases hk : k = j
        · subst hk; unfold kronecker; simp [CommField.mul_one]
        · have hne : π k ≠ π j := fun h => hk (hinj h)
          unfold kronecker; simp [hk, hne, CommField.mul_zero]
      rw [finSum_congr h2]
      exact finSum_ite_eq j (fun k => U i k)
    rw [heval]
    exact hU i j hij
  · rintro ⟨P, Pinv, ⟨hPPinv, _⟩, hborel⟩
    rw [G.isThreshold_iff_vicinalTotal]
    -- Key property: for all `a ≤ b` and `w ⋠_G u`, `P w a * Pinv b u = 0`.
    have hkey : ∀ (a b w u : Fin n), a.val ≤ b.val → ¬ G.VicinalLe w u →
        P w a * Pinv b u = 0 := by
      intro a b w u hab hnot
      have hU : IsUpperTri (elemMat (K := K) a b) := by
        intro i j hij
        unfold elemMat
        have hne : ¬ (i = a ∧ j = b) := by
          rintro ⟨rfl, rfl⟩
          exact Nat.not_lt_of_ge hab hij
        simp [hne]
      have hinc := hborel (elemMat a b) hU w u hnot
      rw [matMul_elemMat] at hinc
      exact hinc
    -- For every `u : Fin n`, there exists a maximum index `r(u)` with `Pinv (r u) u ≠ 0`.
    have hex_max : ∀ u : Fin n, ∃ r : Fin n, Pinv r u ≠ 0 ∧ ∀ k : Fin n, k.val > r.val → Pinv k u = 0 := by
      intro u
      have hnonempty : ∃ k : Fin n, Pinv k u ≠ 0 := by
        refine Classical.byContradiction fun hno => ?_
        have hall0 : ∀ k : Fin n, Pinv k u = 0 := fun k =>
          Classical.byContradiction fun hne => hno ⟨k, hne⟩
        have h1 := hPPinv u u
        unfold matMul at h1
        rw [finSum_congr (g := fun _ => 0) (fun k => by rw [hall0 k, CommField.mul_zero]),
            finSum_zero] at h1
        unfold kronecker at h1
        simp only [↓reduceIte] at h1
        exact CommField.one_ne_zero h1.symm
      rcases exists_max_fin (fun k => Pinv k u ≠ 0) hnonempty with ⟨r, hr, hmax⟩
      exact ⟨r, hr, fun k hgt => Classical.byContradiction fun hne => hmax k hgt hne⟩
    -- Helper: if `r_u ≤ r_v` then `u ≼_G v`!
    have hcomp : ∀ u v ru rv : Fin n,
        (∀ k : Fin n, k.val > ru.val → Pinv k u = 0) →
        Pinv rv v ≠ 0 → ru.val ≤ rv.val → G.VicinalLe u v := by
      intro u v ru rv hmaxu hrv hle
      refine Classical.byContradiction fun hnot => ?_
      -- For every `a : Fin n`, `P u a * Pinv a u = 0`:
      -- if `a ≤ ru ≤ rv`, `P u a = 0` by `hkey a rv u v`; if `a > ru`, `Pinv a u = 0` by `hmaxu`!
      have hterm0 : ∀ a : Fin n, P u a * Pinv a u = 0 := by
        intro a
        by_cases ha : a.val ≤ ru.val
        · have harv : a.val ≤ rv.val := Nat.le_trans ha hle
          have hP0 : P u a = 0 :=
            CommField.eq_zero_of_mul_eq_zero_right (hkey a rv u v harv hnot) hrv
          rw [hP0, CommField.zero_mul]
        · have hgt : a.val > ru.val := Nat.lt_of_not_ge ha
          rw [hmaxu a hgt, CommField.mul_zero]
      have h1 := hPPinv u u
      unfold matMul at h1
      rw [finSum_congr hterm0, finSum_zero] at h1
      unfold kronecker at h1
      simp only [↓reduceIte] at h1
      exact CommField.one_ne_zero h1.symm
    intro u v
    rcases hex_max u with ⟨ru, hru, hmaxu⟩
    rcases hex_max v with ⟨rv, hrv, hmaxv⟩
    by_cases hle : ru.val ≤ rv.val
    · exact Or.inl (hcomp u v ru rv hmaxu hrv hle)
    · exact Or.inr (hcomp v u rv ru hmaxv hru (Nat.le_of_lt (Nat.lt_of_not_ge hle)))

end Derivations

end GraphLie
