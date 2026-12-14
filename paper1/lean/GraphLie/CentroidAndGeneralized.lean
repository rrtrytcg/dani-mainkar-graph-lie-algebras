import GraphLie.Derivations

/-!
# The Leger–Luks Tower, Centroid, and Linear Commuting Maps of `n_G`

This file proves the complete structural characterization of:
1. **Quasiderivations** `QDer(n_G)` (`isQuasiDerivation_iff`),
2. **Quasicentroid and Linear Commuting Maps** `QCent(n_G) = Comm(n_G)`
   (`isCommutingMap_iff_isQuasiCentroid`, `isQuasiCentroid_iff`),
3. **Collapse of Generalized Derivations**: `GDer(n_G) = QDer(n_G)`
   (`isGeneralizedDerivation_iff_isQuasiDerivation`),
4. **Centroid** `Cent(n_G)` (`isCentroid_iff`),
5. **Connectivity–Small Centroid–Standard Commuting Map Theorem**
   (`isConnected_iff_small_centroid`, `isConnected_iff_standard_commuting`):
   For any graph `G` with no isolated vertices, `G` is connected if and only if
   `n_G` has small centroid, if and only if every linear commuting map on `n_G` is standard.
-/

namespace GraphLie

section QuasiDerivations

variable {n : Nat} {K : Type u} [CommField K] {G : SimpleGraph n}

/-- `D` is a quasiderivation of `n_G` iff `∃ D'`, `D'([x, y]) = [Dx, y] + [x, Dy]`. -/
def IsQuasiDerivation (G : SimpleGraph n) (D : LinMap G K) : Prop :=
  ∃ D' : LinMap G K, ∀ x y : GraphLieAlg G K,
    D'.toFun (GraphLieAlg.bracket x y) =
    GraphLieAlg.bracket (D.toFun x) y + GraphLieAlg.bracket x (D.toFun y)

/-- `D` is a generalized derivation of `n_G` iff `∃ D' D''`, `D''([x, y]) = [Dx, y] + [x, D'y]`. -/
def IsGeneralizedDerivation (G : SimpleGraph n) (D : LinMap G K) : Prop :=
  ∃ D' D'' : LinMap G K, ∀ x y : GraphLieAlg G K,
    D''.toFun (GraphLieAlg.bracket x y) =
    GraphLieAlg.bracket (D.toFun x) y + GraphLieAlg.bracket x (D'.toFun y)

/-- `φ` belongs to the quasicentroid `QCent(n_G)` iff `[φ(x), y] = [x, φ(y)]`. -/
def IsQuasiCentroid (G : SimpleGraph n) (φ : LinMap G K) : Prop :=
  ∀ x y : GraphLieAlg G K,
    GraphLieAlg.bracket (φ.toFun x) y = GraphLieAlg.bracket x (φ.toFun y)

/-- `ψ` is a linear commuting map on `n_G` iff `[ψ(x), x] = 0` for all `x`. -/
def IsCommutingMap (G : SimpleGraph n) (ψ : LinMap G K) : Prop :=
  ∀ x : GraphLieAlg G K, GraphLieAlg.bracket (ψ.toFun x) x = 0

/-- `φ` belongs to the centroid `Cent(n_G)` iff `φ([x, y]) = [φ(x), y] = [x, φ(y)]`. -/
def IsCentroid (G : SimpleGraph n) (φ : LinMap G K) : Prop :=
  ∀ x y : GraphLieAlg G K,
    φ.toFun (GraphLieAlg.bracket x y) = GraphLieAlg.bracket (φ.toFun x) y ∧
    φ.toFun (GraphLieAlg.bracket x y) = GraphLieAlg.bracket x (φ.toFun y)

/-- Helper: scalar multiple and sum of `LinMap`s. -/
def LinMap.addMap (D₁ D₂ : LinMap G K) : LinMap G K where
  toFun x := D₁.toFun x + D₂.toFun x
  map_add x y := by
    rw [D₁.map_add, D₂.map_add]
    ext w
    · simp only [GraphLieAlg.add_vert]
      calc ((D₁.toFun x).vert w + (D₁.toFun y).vert w) + ((D₂.toFun x).vert w + (D₂.toFun y).vert w)
          = (D₁.toFun x).vert w + ((D₁.toFun y).vert w + ((D₂.toFun x).vert w + (D₂.toFun y).vert w)) :=
              CommField.add_assoc _ _ _
        _ = (D₁.toFun x).vert w + (((D₁.toFun y).vert w + (D₂.toFun x).vert w) + (D₂.toFun y).vert w) := by
              rw [← CommField.add_assoc ((D₁.toFun y).vert w)]
        _ = (D₁.toFun x).vert w + (((D₂.toFun x).vert w + (D₁.toFun y).vert w) + (D₂.toFun y).vert w) := by
              rw [CommField.add_comm ((D₁.toFun y).vert w)]
        _ = (D₁.toFun x).vert w + ((D₂.toFun x).vert w + ((D₁.toFun y).vert w + (D₂.toFun y).vert w)) := by
              rw [CommField.add_assoc]
        _ = ((D₁.toFun x).vert w + (D₂.toFun x).vert w) + ((D₁.toFun y).vert w + (D₂.toFun y).vert w) := by
              rw [← CommField.add_assoc]
    · simp only [GraphLieAlg.add_edge]
      calc ((D₁.toFun x).edge w + (D₁.toFun y).edge w) + ((D₂.toFun x).edge w + (D₂.toFun y).edge w)
          = (D₁.toFun x).edge w + ((D₁.toFun y).edge w + ((D₂.toFun x).edge w + (D₂.toFun y).edge w)) :=
              CommField.add_assoc _ _ _
        _ = (D₁.toFun x).edge w + (((D₁.toFun y).edge w + (D₂.toFun x).edge w) + (D₂.toFun y).edge w) := by
              rw [← CommField.add_assoc ((D₁.toFun y).edge w)]
        _ = (D₁.toFun x).edge w + (((D₂.toFun x).edge w + (D₁.toFun y).edge w) + (D₂.toFun y).edge w) := by
              rw [CommField.add_comm ((D₁.toFun y).edge w)]
        _ = (D₁.toFun x).edge w + ((D₂.toFun x).edge w + ((D₁.toFun y).edge w + (D₂.toFun y).edge w)) := by
              rw [CommField.add_assoc]
        _ = ((D₁.toFun x).edge w + (D₂.toFun x).edge w) + ((D₁.toFun y).edge w + (D₂.toFun y).edge w) := by
              rw [← CommField.add_assoc]
  map_smul c x := by
    rw [D₁.map_smul, D₂.map_smul]
    ext w
    · simp [CommField.left_distrib]
    · simp [CommField.left_distrib]

def LinMap.smulMap (c : K) (D : LinMap G K) : LinMap G K where
  toFun x := GraphLieAlg.smul c (D.toFun x)
  map_add x y := by
    rw [D.map_add]
    ext w
    · simp [CommField.left_distrib]
    · simp [CommField.left_distrib]
  map_smul a x := by
    rw [D.map_smul]
    ext w
    · simp only [GraphLieAlg.smul_vert]
      rw [← CommField.mul_assoc, CommField.mul_comm c a, CommField.mul_assoc]
    · simp only [GraphLieAlg.smul_edge]
      rw [← CommField.mul_assoc, CommField.mul_comm c a, CommField.mul_assoc]

/-! ## 1. Quasiderivations `QDer(n_G)` -/

/-- **Theorem 4a (Complete Characterization of `QDer(n_G)`)**:
`D ∈ QDer(n_G)` iff `C(E_K) ⊆ V_K^iso` and `A ∈ Inc_K(V, ≼_G)`, with `B` and `F` arbitrary. -/
theorem isQuasiDerivation_iff (D : LinMap G K) :
    IsQuasiDerivation G D ↔
      (∀ w : Fin n, ∀ e : Edge G, ¬ G.IsIsolated w → D.matC w e = 0) ∧
      InVicinalInc G D.matA := by
  constructor
  · rintro ⟨D', hD'⟩
    have hC : ∀ w : Fin n, ∀ e : Edge G, ¬ G.IsIsolated w → D.matC w e = 0 := by
      intro w e hnotiso
      have hv_ex : ∃ v, G.adj w v :=
        Classical.byContradiction fun hno => hnotiso fun v hwv => hno ⟨v, hwv⟩
      rcases hv_ex with ⟨v, hwv⟩
      let e0 := Edge.mkOfAdj hwv
      have h1 := congrArg (fun z => z.edge e0)
        (hD' (GraphLieAlg.edgeBasis e) (GraphLieAlg.vertBasis v))
      rw [GraphLieAlg.bracket_edgeBasis_left, D'.map_zero,
          GraphLieAlg.bracket_edgeBasis_left] at h1
      simp only [GraphLieAlg.zero_edge, GraphLieAlg.add_edge, CommField.add_zero,
        GraphLieAlg.bracket_edge, GraphLieAlg.vertBasis, kronecker] at h1
      unfold e0 Edge.mkOfAdj at h1
      have hvw : v ≠ w := (G.ne_of_adj hwv).symm
      by_cases hlt : w < v
      · simp only [hlt, ↓reduceDIte, Edge.u, Edge.v, hvw, ↓reduceIte,
          CommField.mul_one, CommField.mul_zero, CommField.sub_eq_add_neg,
          CommField.neg_zero, CommField.add_zero] at h1
        exact h1.symm
      · simp only [hlt, ↓reduceDIte, Edge.u, Edge.v, hvw, ↓reduceIte,
          CommField.mul_one, CommField.mul_zero, CommField.sub_eq_add_neg,
          CommField.zero_add] at h1
        exact (CommField.neg_eq_zero_iff _).mp h1.symm
    have hA : InVicinalInc G D.matA := by
      intro w u hnot
      have hv_ex : ∃ v, G.adj w v ∧ ¬ G.adj u v ∧ v ≠ u :=
        Classical.byContradiction fun hno => hnot fun v hwv =>
          Classical.byContradiction fun hnt =>
            hno ⟨v, hwv, fun h => hnt (Or.inl h), fun h => hnt (Or.inr h)⟩
      rcases hv_ex with ⟨v, hwv, hnuv, hvu⟩
      let e := Edge.mkOfAdj hwv
      have h1 := congrArg (fun z => z.edge e) (hD' (GraphLieAlg.vertBasis u) (GraphLieAlg.vertBasis v))
      rw [GraphLieAlg.bracket_vertBasis_of_not_adj hnuv, D'.map_zero] at h1
      simp only [GraphLieAlg.zero_edge, GraphLieAlg.add_edge, GraphLieAlg.bracket_edge] at h1
      have hu_ne_w : u ≠ w := fun h => hnuv (h ▸ hwv)
      have hu_ne_v : u ≠ v := hvu.symm
      have hu_ne_eu : u ≠ e.u := by
        unfold e Edge.mkOfAdj; by_cases hlt : w < v <;> simp [hlt, Edge.u, hu_ne_w, hu_ne_v]
      have hu_ne_ev : u ≠ e.v := by
        unfold e Edge.mkOfAdj; by_cases hlt : w < v <;> simp [hlt, Edge.v, hu_ne_w, hu_ne_v]
      simp only [GraphLieAlg.vertBasis, kronecker, hu_ne_eu, hu_ne_ev, ↓reduceIte,
        CommField.zero_mul, CommField.sub_self, CommField.add_zero] at h1
      unfold e Edge.mkOfAdj at h1
      have hvw : v ≠ w := (G.ne_of_adj hwv).symm
      by_cases hlt : w < v
      · simp only [hlt, ↓reduceDIte, Edge.u, Edge.v, hvw, ↓reduceIte,
          CommField.mul_one, CommField.mul_zero, CommField.sub_eq_add_neg,
          CommField.neg_zero, CommField.add_zero] at h1
        exact h1.symm
      · simp only [hlt, ↓reduceDIte, Edge.u, Edge.v, hvw, ↓reduceIte,
          CommField.mul_one, CommField.mul_zero, CommField.sub_eq_add_neg,
          CommField.zero_add] at h1
        exact (CommField.neg_eq_zero_iff _).mp h1.symm
    exact ⟨hC, hA⟩
  · rintro ⟨hC, hA⟩
    -- Take `D' = mkDerivation D.matA 0`!
    refine ⟨mkDerivation D.matA (fun _ _ => 0), fun x y => ?_⟩
    have hD'_der := mkDerivation_isDerivation hA (fun _ _ => 0)
    rw [hD'_der x y]
    -- Show `bracket (D' x) y = bracket (D x) y` and `bracket x (D' y) = bracket x (D y)`
    -- because `(D x).vert u = (D' x).vert u` on every non-isolated vertex `u`!
    have hvert_eq : ∀ (z : GraphLieAlg G K) (u : Fin n), ¬ G.IsIsolated u →
        (D.toFun z).vert u = ((mkDerivation D.matA (fun _ _ => 0)).toFun z).vert u := by
      intro z u hnotiso
      rw [D.apply_vert, (mkDerivation D.matA (fun _ _ => 0)).apply_vert]
      unfold mkDerivation
      simp only [LinMap.matA_ofBlocks, LinMap.matC_ofBlocks]
      have h1 : edgeSum (fun e => D.matC u e * z.edge e) = 0 := by
        rw [edgeSum_congr (g := fun _ => 0) (fun e => by rw [hC u e hnotiso, CommField.zero_mul])]
        exact edgeSum_zero
      have h2 : edgeSum (fun e : Edge G => (0 : K) * z.edge e) = 0 := by
        rw [edgeSum_congr (g := fun _ => 0) (fun _ => CommField.zero_mul _)]
        exact edgeSum_zero
      rw [h1, h2]
    ext i
    · simp [CommField.zero_add]
    · simp only [GraphLieAlg.add_edge, GraphLieAlg.bracket_edge]
      have hu_ni : ¬ G.IsIsolated i.u := fun h => h i.v i.adj
      have hv_ni : ¬ G.IsIsolated i.v := fun h => h i.u (G.symm i.adj)
      rw [hvert_eq x i.u hu_ni, hvert_eq x i.v hv_ni,
          hvert_eq y i.u hu_ni, hvert_eq y i.v hv_ni]

end QuasiDerivations

/-! ## 2. Quasicentroid `QCent(n_G)` and Linear Commuting Maps `Comm(n_G)` -/

section CentroidAndGeneralized

variable {n : Nat} {K : Type u} [FieldNotTwo K] {G : SimpleGraph n}

/-- **Linearization Theorem**: Over any field of characteristic `≠ 2`,
`Comm(n_G) = QCent(n_G)`. -/
theorem isCommutingMap_iff_isQuasiCentroid (ψ : LinMap G K) :
    IsCommutingMap G ψ ↔ IsQuasiCentroid G ψ := by
  constructor
  · intro hcomm x y
    -- Expand `[ψ(x + y), x + y] = 0`
    have h := hcomm (x + y)
    rw [ψ.map_add, GraphLieAlg.bracket_add_left, GraphLieAlg.bracket_add_right,
        GraphLieAlg.bracket_add_right, hcomm x, hcomm y] at h
    ext e
    · rfl
    · have he := congrArg (fun z => z.edge e) h
      simp only [GraphLieAlg.add_edge, GraphLieAlg.zero_edge, CommField.zero_add,
        CommField.add_zero] at he
      -- `he : [ψ x, y]_e + [ψ y, x]_e = 0`, and `[ψ y, x] = -[x, ψ y]`
      have hanti := congrArg (fun z => z.edge e) (GraphLieAlg.bracket_antisymm (ψ.toFun y) x)
      simp only [GraphLieAlg.neg_edge] at hanti
      rw [hanti] at he
      exact CommField.eq_of_sub_eq_zero (by rw [CommField.sub_eq_add_neg]; exact he)
  · intro hq x
    have h := hq x x
    rw [GraphLieAlg.bracket_antisymm x (ψ.toFun x)] at h
    ext e
    · rfl
    · exact FieldNotTwo.eq_zero_of_eq_neg (congrArg (fun z => z.edge e) h)

/-- **Theorem 4c (Complete Characterization of `QCent(n_G) = Comm(n_G)`)**:
`φ ∈ QCent(n_G)` iff:
1. `C(E_K) ⊆ V_K^iso`,
2. `A_{w, u} = 0` for all non-isolated `w` and `u ≠ w`,
3. `A_{u, u} = A_{v, v}` for every edge `{u, v} ∈ E`,
with `B` and `F` completely arbitrary. -/
theorem isQuasiCentroid_iff (φ : LinMap G K) :
    IsQuasiCentroid G φ ↔
      (∀ w : Fin n, ∀ e : Edge G, ¬ G.IsIsolated w → φ.matC w e = 0) ∧
      (∀ w u : Fin n, ¬ G.IsIsolated w → w ≠ u → φ.matA w u = 0) ∧
      (∀ u v : Fin n, G.adj u v → φ.matA u u = φ.matA v v) := by
  constructor
  · intro hq
    -- (1) C(E_K) ⊆ V_K^iso
    have hC : ∀ w : Fin n, ∀ e : Edge G, ¬ G.IsIsolated w → φ.matC w e = 0 := by
      intro w e hnotiso
      have hv_ex : ∃ v, G.adj w v :=
        Classical.byContradiction fun hno => hnotiso fun v hwv => hno ⟨v, hwv⟩
      rcases hv_ex with ⟨v, hwv⟩
      let e0 := Edge.mkOfAdj hwv
      have h1 := congrArg (fun z => z.edge e0)
        (hq (GraphLieAlg.edgeBasis e) (GraphLieAlg.vertBasis v))
      rw [GraphLieAlg.bracket_edgeBasis_left] at h1
      simp only [GraphLieAlg.zero_edge, GraphLieAlg.bracket_edge, GraphLieAlg.vertBasis, kronecker] at h1
      unfold e0 Edge.mkOfAdj at h1
      have hvw : v ≠ w := (G.ne_of_adj hwv).symm
      by_cases hlt : w < v
      · simp only [hlt, ↓reduceDIte, Edge.u, Edge.v, hvw, ↓reduceIte,
          CommField.mul_one, CommField.mul_zero, CommField.sub_eq_add_neg,
          CommField.neg_zero, CommField.add_zero] at h1
        exact h1
      · simp only [hlt, ↓reduceDIte, Edge.u, Edge.v, hvw, ↓reduceIte,
          CommField.mul_one, CommField.mul_zero, CommField.sub_eq_add_neg,
          CommField.zero_add] at h1
        exact (CommField.neg_eq_zero_iff _).mp h1
    -- (2) A_{w, u} = 0 for non-isolated `w` and `w ≠ u`
    have hA_off : ∀ w u : Fin n, ¬ G.IsIsolated w → w ≠ u → φ.matA w u = 0 := by
      intro w u hnotiso hwu
      have hv_ex : ∃ v, G.adj w v :=
        Classical.byContradiction fun hno => hnotiso fun v hwv => hno ⟨v, hwv⟩
      rcases hv_ex with ⟨v, hwv⟩
      let e := Edge.mkOfAdj hwv
      by_cases huv : u = v
      · -- `u = v`, so `G.adj w u`; use `[φ(v_u), v_u] = 0`!
        subst huv
        have hcomm := (isCommutingMap_iff_isQuasiCentroid φ).mpr hq (GraphLieAlg.vertBasis u)
        have h1 := congrArg (fun z => z.edge e) hcomm
        simp only [GraphLieAlg.zero_edge, GraphLieAlg.bracket_edge, GraphLieAlg.vertBasis, kronecker] at h1
        unfold e Edge.mkOfAdj at h1
        have huw : u ≠ w := hwu.symm
        by_cases hlt : w < u
        · simp only [hlt, ↓reduceDIte, Edge.u, Edge.v, huw, ↓reduceIte,
            CommField.mul_one, CommField.mul_zero, CommField.sub_eq_add_neg,
            CommField.neg_zero, CommField.add_zero] at h1
          exact h1
        · simp only [hlt, ↓reduceDIte, Edge.u, Edge.v, huw, ↓reduceIte,
            CommField.mul_one, CommField.mul_zero, CommField.sub_eq_add_neg,
            CommField.zero_add] at h1
          exact (CommField.neg_eq_zero_iff _).mp h1
      · -- `u ≠ v` and `u ≠ w`: evaluate `[φ(v_u), v_v]_e = [v_u, φ(v_v)]_e`!
        have h1 := congrArg (fun z => z.edge e)
          (hq (GraphLieAlg.vertBasis u) (GraphLieAlg.vertBasis v))
        simp only [GraphLieAlg.bracket_edge, GraphLieAlg.vertBasis, kronecker] at h1
        have hu_ne_eu : u ≠ e.u := by
          unfold e Edge.mkOfAdj; by_cases hlt : w < v <;> simp [hlt, Edge.u, hwu.symm, huv]
        have hu_ne_ev : u ≠ e.v := by
          unfold e Edge.mkOfAdj; by_cases hlt : w < v <;> simp [hlt, Edge.v, hwu.symm, huv]
        simp only [hu_ne_eu, hu_ne_ev, ↓reduceIte, CommField.zero_mul, CommField.sub_self] at h1
        unfold e Edge.mkOfAdj at h1
        have hvw : v ≠ w := (G.ne_of_adj hwv).symm
        by_cases hlt : w < v
        · simp only [hlt, ↓reduceDIte, Edge.u, Edge.v, hvw, ↓reduceIte,
            CommField.mul_one, CommField.mul_zero, CommField.sub_eq_add_neg,
            CommField.neg_zero, CommField.add_zero] at h1
          exact h1
        · simp only [hlt, ↓reduceDIte, Edge.u, Edge.v, hvw, ↓reduceIte,
            CommField.mul_one, CommField.mul_zero, CommField.sub_eq_add_neg,
            CommField.zero_add] at h1
          exact (CommField.neg_eq_zero_iff _).mp h1
    -- (3) A_{u, u} = A_{v, v} for every edge `{u, v}`
    have hA_diag : ∀ u v : Fin n, G.adj u v → φ.matA u u = φ.matA v v := by
      intro u v huv
      let e := Edge.mkOfAdj huv
      have h1 := congrArg (fun z => z.edge e)
        (hq (GraphLieAlg.vertBasis u) (GraphLieAlg.vertBasis v))
      simp only [GraphLieAlg.bracket_edge, GraphLieAlg.vertBasis, kronecker] at h1
      unfold e Edge.mkOfAdj at h1
      have huv_ne : u ≠ v := G.ne_of_adj huv
      have hvu_ne : v ≠ u := huv_ne.symm
      by_cases hlt : u < v
      · simp only [hlt, ↓reduceDIte, Edge.u, Edge.v, huv_ne, hvu_ne, ↓reduceIte,
          CommField.mul_one, CommField.mul_zero, CommField.one_mul, CommField.zero_mul,
          CommField.sub_eq_add_neg, CommField.neg_zero, CommField.add_zero] at h1
        exact h1
      · simp only [hlt, ↓reduceDIte, Edge.u, Edge.v, huv_ne, hvu_ne, ↓reduceIte,
          CommField.mul_one, CommField.mul_zero, CommField.one_mul, CommField.zero_mul,
          CommField.sub_eq_add_neg, CommField.zero_add] at h1
        have := congrArg (- ·) h1
        rw [CommField.neg_neg, CommField.neg_neg] at this
        exact this
    exact ⟨hC, hA_off, hA_diag⟩
  · rintro ⟨hC, hA_off, hA_diag⟩ x y
    have hvert : ∀ (z : GraphLieAlg G K) (w : Fin n), ¬ G.IsIsolated w →
        (φ.toFun z).vert w = φ.matA w w * z.vert w := by
      intro z w hnotiso
      rw [φ.apply_vert]
      have hc : edgeSum (fun e => φ.matC w e * z.edge e) = 0 := by
        rw [edgeSum_congr (g := fun _ => 0) (fun e => by rw [hC w e hnotiso, CommField.zero_mul])]
        exact edgeSum_zero
      rw [hc, CommField.add_zero]
      have ha : finSum (fun u => φ.matA w u * z.vert u) =
          finSum (fun u => if u = w then φ.matA w u * z.vert u else 0) := by
        apply finSum_congr; intro u
        by_cases hu : u = w
        · simp [hu]
        · simp only [hu, ↓reduceIte]
          rw [hA_off w u hnotiso (fun h => hu h.symm), CommField.zero_mul]
      rw [ha]
      exact finSum_ite_eq w (fun u => φ.matA w u * z.vert u)
    ext e
    · rfl
    · simp only [GraphLieAlg.bracket_edge]
      have hu_ni : ¬ G.IsIsolated e.u := fun h => h e.v e.adj
      have hv_ni : ¬ G.IsIsolated e.v := fun h => h e.u (G.symm e.adj)
      rw [hvert x e.u hu_ni, hvert x e.v hv_ni, hvert y e.u hu_ni, hvert y e.v hv_ni]
      rw [hA_diag e.u e.v e.adj]
      congr 1
      · rw [← CommField.mul_assoc, CommField.mul_comm (φ.matA e.v e.v) (x.vert e.u),
            CommField.mul_assoc]
      · rw [CommField.mul_assoc, ← CommField.mul_assoc (x.vert e.v),
            CommField.mul_comm (x.vert e.v) (φ.matA e.v e.v), CommField.mul_assoc]

/-- Every element of `QCent(n_G)` is a quasiderivation of `n_G`. -/
theorem isQuasiCentroid_implies_isQuasiDerivation {φ : LinMap G K}
    (hφ : IsQuasiCentroid G φ) : IsQuasiDerivation G φ := by
  rcases (isQuasiCentroid_iff φ).mp hφ with ⟨hC, hA_off, _⟩
  rw [isQuasiDerivation_iff]
  refine ⟨hC, fun w u hnot => ?_⟩
  have hwu : w ≠ u := fun h => hnot (h ▸ G.vicinalLe_refl w)
  have hni : ¬ G.IsIsolated w := fun hiso => hnot (G.vicinalLe_of_isolated hiso)
  exact hA_off w u hni hwu

/-- **Theorem 4b (Collapse of the Leger–Luks Tower)**:
`GDer(n_G) = QDer(n_G)` for every finite simple graph `G` over any field of char `≠ 2`. -/
theorem isGeneralizedDerivation_iff_isQuasiDerivation (D : LinMap G K) :
    IsGeneralizedDerivation G D ↔ IsQuasiDerivation G D := by
  constructor
  · rintro ⟨D', D'', hD''⟩
    -- Leger–Luks decomposition: `D + D' ∈ QDer`, `D - D' ∈ QCent ⊆ QDer`,
    -- hence `D = ½(D + D') + ½(D - D') ∈ QDer`!
    have hsum : IsQuasiDerivation G (LinMap.addMap D D') := by
      refine ⟨LinMap.addMap D'' D'', fun x y => ?_⟩
      have h1 := hD'' x y
      have h2 := hD'' y x
      -- From `h2`: `D''([y, x]) = [D y, x] + [y, D' x]`, negate both sides:
      -- `D''([x, y]) = [D' x, y] + [x, D y]`!
      have h2' : D''.toFun (GraphLieAlg.bracket x y) =
          GraphLieAlg.bracket (D'.toFun x) y + GraphLieAlg.bracket x (D.toFun y) := by
        have hneg : ∀ z : GraphLieAlg G K, D''.toFun (-z) = -(D''.toFun z) := by
          intro z
          have hz : -z = GraphLieAlg.smul (-1 : K) z := by
            ext i <;> simp [CommField.neg_one_mul]
          rw [hz, D''.map_smul]
          ext i <;> simp [CommField.neg_one_mul]
        rw [GraphLieAlg.bracket_antisymm x y, hneg, h2]
        ext i
        · simp [CommField.neg_zero, CommField.zero_add]
        · simp only [GraphLieAlg.neg_edge, GraphLieAlg.add_edge, CommField.neg_add]
          rw [CommField.add_comm]
          congr 1
          · exact congrArg (fun z => z.edge i) (GraphLieAlg.bracket_antisymm (D'.toFun x) y).symm
          · exact congrArg (fun z => z.edge i) (GraphLieAlg.bracket_antisymm x (D.toFun y)).symm
      simp only [LinMap.addMap]
      have h12 : D''.toFun (GraphLieAlg.bracket x y) + D''.toFun (GraphLieAlg.bracket x y) =
          (GraphLieAlg.bracket (D.toFun x) y + GraphLieAlg.bracket x (D'.toFun y)) +
          (GraphLieAlg.bracket (D'.toFun x) y + GraphLieAlg.bracket x (D.toFun y)) := by
        exact (congrArg (· + D''.toFun (GraphLieAlg.bracket x y)) h1).trans
          (congrArg ((GraphLieAlg.bracket (D.toFun x) y + GraphLieAlg.bracket x (D'.toFun y)) + ·) h2')
      rw [h12, GraphLieAlg.bracket_add_left, GraphLieAlg.bracket_add_right]
      ext i
      · simp [CommField.zero_add]
      · simp only [GraphLieAlg.add_edge]
        calc ((D.toFun x).bracket y).edge i + (x.bracket (D'.toFun y)).edge i +
             (((D'.toFun x).bracket y).edge i + (x.bracket (D.toFun y)).edge i)
            = ((D.toFun x).bracket y).edge i + ((x.bracket (D'.toFun y)).edge i +
              (((D'.toFun x).bracket y).edge i + (x.bracket (D.toFun y)).edge i)) :=
                CommField.add_assoc _ _ _
          _ = ((D.toFun x).bracket y).edge i + (((x.bracket (D'.toFun y)).edge i +
              ((D'.toFun x).bracket y).edge i) + (x.bracket (D.toFun y)).edge i) := by
                rw [← CommField.add_assoc ((x.bracket (D'.toFun y)).edge i)]
          _ = ((D.toFun x).bracket y).edge i + ((((D'.toFun x).bracket y).edge i +
              (x.bracket (D'.toFun y)).edge i) + (x.bracket (D.toFun y)).edge i) := by
                rw [CommField.add_comm ((x.bracket (D'.toFun y)).edge i)]
          _ = ((D.toFun x).bracket y).edge i + (((D'.toFun x).bracket y).edge i +
              ((x.bracket (D'.toFun y)).edge i + (x.bracket (D.toFun y)).edge i)) := by
                rw [CommField.add_assoc]
          _ = (((D.toFun x).bracket y).edge i + ((D'.toFun x).bracket y).edge i) +
              ((x.bracket (D.toFun y)).edge i + (x.bracket (D'.toFun y)).edge i) := by
                rw [← CommField.add_assoc, CommField.add_comm ((x.bracket (D'.toFun y)).edge i)]
    have hdiff : IsQuasiCentroid G (LinMap.subMap D D') := by
      intro x y
      have h1 := hD'' x y
      have h2 := hD'' y x
      have h2' : D''.toFun (GraphLieAlg.bracket x y) =
          GraphLieAlg.bracket (D'.toFun x) y + GraphLieAlg.bracket x (D.toFun y) := by
        have hneg : ∀ z : GraphLieAlg G K, D''.toFun (-z) = -(D''.toFun z) := by
          intro z
          have hz : -z = GraphLieAlg.smul (-1 : K) z := by
            ext i <;> simp [CommField.neg_one_mul]
          rw [hz, D''.map_smul]
          ext i <;> simp [CommField.neg_one_mul]
        rw [GraphLieAlg.bracket_antisymm x y, hneg, h2]
        ext i
        · simp [CommField.neg_zero, CommField.zero_add]
        · simp only [GraphLieAlg.neg_edge, GraphLieAlg.add_edge, CommField.neg_add]
          rw [CommField.add_comm]
          congr 1
          · exact congrArg (fun z => z.edge i) (GraphLieAlg.bracket_antisymm (D'.toFun x) y).symm
          · exact congrArg (fun z => z.edge i) (GraphLieAlg.bracket_antisymm x (D.toFun y)).symm
      have heq : GraphLieAlg.bracket (D.toFun x) y + GraphLieAlg.bracket x (D'.toFun y) =
          GraphLieAlg.bracket (D'.toFun x) y + GraphLieAlg.bracket x (D.toFun y) :=
        h1.symm.trans h2'
      ext i
      · rfl
      · have hei := congrArg (fun z => z.edge i) heq
        simp only [LinMap.subMap, GraphLieAlg.add_edge, GraphLieAlg.bracket_edge,
          GraphLieAlg.add_vert, GraphLieAlg.neg_vert] at hei ⊢
        -- Rewrite LHS and RHS as `[D x, y]_i - [D' x, y]_i` and `[x, D y]_i - [x, D' y]_i`
        have hL :
            ((D.toFun x).vert i.u + -(D'.toFun x).vert i.u) * y.vert i.v -
            ((D.toFun x).vert i.v + -(D'.toFun x).vert i.v) * y.vert i.u =
            ((D.toFun x).vert i.u * y.vert i.v - (D.toFun x).vert i.v * y.vert i.u) +
            -((D'.toFun x).vert i.u * y.vert i.v - (D'.toFun x).vert i.v * y.vert i.u) := by
          simp only [CommField.right_distrib, CommField.neg_mul, CommField.sub_eq_add_neg,
            CommField.neg_add, CommField.neg_neg]
          calc ((D.toFun x).vert i.u * y.vert i.v + -((D'.toFun x).vert i.u * y.vert i.v)) +
               (-((D.toFun x).vert i.v * y.vert i.u) + (D'.toFun x).vert i.v * y.vert i.u)
              = (D.toFun x).vert i.u * y.vert i.v + (-((D'.toFun x).vert i.u * y.vert i.v) +
                (-((D.toFun x).vert i.v * y.vert i.u) + (D'.toFun x).vert i.v * y.vert i.u)) :=
                  CommField.add_assoc _ _ _
            _ = (D.toFun x).vert i.u * y.vert i.v + ((-((D'.toFun x).vert i.u * y.vert i.v) +
                -((D.toFun x).vert i.v * y.vert i.u)) + (D'.toFun x).vert i.v * y.vert i.u) := by
                  rw [← CommField.add_assoc (-((D'.toFun x).vert i.u * y.vert i.v))]
            _ = (D.toFun x).vert i.u * y.vert i.v + ((-((D.toFun x).vert i.v * y.vert i.u) +
                -((D'.toFun x).vert i.u * y.vert i.v)) + (D'.toFun x).vert i.v * y.vert i.u) := by
                  rw [CommField.add_comm (-((D'.toFun x).vert i.u * y.vert i.v))]
            _ = (D.toFun x).vert i.u * y.vert i.v + (-((D.toFun x).vert i.v * y.vert i.u) +
                (-((D'.toFun x).vert i.u * y.vert i.v) + (D'.toFun x).vert i.v * y.vert i.u)) := by
                  rw [CommField.add_assoc]
            _ = ((D.toFun x).vert i.u * y.vert i.v + -((D.toFun x).vert i.v * y.vert i.u)) +
                (-((D'.toFun x).vert i.u * y.vert i.v) + (D'.toFun x).vert i.v * y.vert i.u) := by
                  rw [← CommField.add_assoc]
        have hR :
            x.vert i.u * ((D.toFun y).vert i.v + -(D'.toFun y).vert i.v) -
            x.vert i.v * ((D.toFun y).vert i.u + -(D'.toFun y).vert i.u) =
            (x.vert i.u * (D.toFun y).vert i.v - x.vert i.v * (D.toFun y).vert i.u) +
            -(x.vert i.u * (D'.toFun y).vert i.v - x.vert i.v * (D'.toFun y).vert i.u) := by
          simp only [CommField.left_distrib, CommField.mul_neg, CommField.sub_eq_add_neg,
            CommField.neg_add, CommField.neg_neg]
          calc (x.vert i.u * (D.toFun y).vert i.v + -(x.vert i.u * (D'.toFun y).vert i.v)) +
               (-(x.vert i.v * (D.toFun y).vert i.u) + x.vert i.v * (D'.toFun y).vert i.u)
              = x.vert i.u * (D.toFun y).vert i.v + (-(x.vert i.u * (D'.toFun y).vert i.v) +
                (-(x.vert i.v * (D.toFun y).vert i.u) + x.vert i.v * (D'.toFun y).vert i.u)) :=
                  CommField.add_assoc _ _ _
            _ = x.vert i.u * (D.toFun y).vert i.v + ((-(x.vert i.u * (D'.toFun y).vert i.v) +
                -(x.vert i.v * (D.toFun y).vert i.u)) + x.vert i.v * (D'.toFun y).vert i.u) := by
                  rw [← CommField.add_assoc (-(x.vert i.u * (D'.toFun y).vert i.v))]
            _ = x.vert i.u * (D.toFun y).vert i.v + ((-(x.vert i.v * (D.toFun y).vert i.u) +
                -(x.vert i.u * (D'.toFun y).vert i.v)) + x.vert i.v * (D'.toFun y).vert i.u) := by
                  rw [CommField.add_comm (-(x.vert i.u * (D'.toFun y).vert i.v))]
            _ = x.vert i.u * (D.toFun y).vert i.v + (-(x.vert i.v * (D.toFun y).vert i.u) +
                (-(x.vert i.u * (D'.toFun y).vert i.v) + x.vert i.v * (D'.toFun y).vert i.u)) := by
                  rw [CommField.add_assoc]
            _ = (x.vert i.u * (D.toFun y).vert i.v + -(x.vert i.v * (D.toFun y).vert i.u)) +
                (-(x.vert i.u * (D'.toFun y).vert i.v) + x.vert i.v * (D'.toFun y).vert i.u) := by
                  rw [← CommField.add_assoc]
        rw [hL, hR]
        -- From `a + b = c + d` deduce `a + (-c) = d + (-b)`!
        have habcd : ∀ a b c d : K, a + b = c + d → a + (-c) = d + (-b) := by
          intro a b c d h
          apply CommField.add_right_cancel (c := b + c)
          calc (a + -c) + (b + c)
              = a + (-c + (b + c)) := CommField.add_assoc _ _ _
            _ = a + (-c + (c + b)) := by rw [CommField.add_comm b c]
            _ = a + ((-c + c) + b) := by rw [← CommField.add_assoc (-c)]
            _ = a + (0 + b) := by rw [CommField.neg_add_cancel]
            _ = a + b := by rw [CommField.zero_add]
            _ = c + d := h
            _ = d + c := CommField.add_comm c d
            _ = d + (0 + c) := by rw [CommField.zero_add]
            _ = d + ((-b + b) + c) := by rw [CommField.neg_add_cancel]
            _ = d + (-b + (b + c)) := by rw [CommField.add_assoc]
            _ = (d + -b) + (b + c) := by rw [← CommField.add_assoc]
        exact habcd _ _ _ _ hei
    have hdiff_q := isQuasiCentroid_implies_isQuasiDerivation hdiff
    rcases (isQuasiDerivation_iff _).mp hsum with ⟨hCs, hAs⟩
    rcases (isQuasiDerivation_iff _).mp hdiff_q with ⟨hCd, hAd⟩
    rw [isQuasiDerivation_iff]
    refine ⟨fun w e hni => ?_, fun w u hnot => ?_⟩
    · have h1 : D.matC w e + D'.matC w e = 0 := hCs w e hni
      have h2 : D.matC w e + -(D'.matC w e) = 0 := hCd w e hni
      have h3 : D.matC w e = FieldNotTwo.half * (D.matC w e + D'.matC w e) +
          FieldNotTwo.half * (D.matC w e - D'.matC w e) :=
        (FieldNotTwo.half_mul_add_sub _ _).symm
      rw [h3, CommField.sub_eq_add_neg, h1, h2, CommField.mul_zero, CommField.zero_add]
    · have h1 : D.matA w u + D'.matA w u = 0 := hAs w u hnot
      have h2 : D.matA w u + -(D'.matA w u) = 0 := hAd w u hnot
      have h3 : D.matA w u = FieldNotTwo.half * (D.matA w u + D'.matA w u) +
          FieldNotTwo.half * (D.matA w u - D'.matA w u) :=
        (FieldNotTwo.half_mul_add_sub _ _).symm
      rw [h3, CommField.sub_eq_add_neg, h1, h2, CommField.mul_zero, CommField.zero_add]
  · rintro ⟨D', hD'⟩
    exact ⟨D, D', hD'⟩

/-! ## 3. Centroid `Cent(n_G)` and Connectivity Characterization -/

/-- **Theorem 4d (Complete Characterization of `Cent(n_G)`)**:
`φ ∈ Cent(n_G)` iff:
1. `C = 0`,
2. `A_{w, u} = 0` for all non-isolated `w` and `w ≠ u`,
3. `A_{u, u} = A_{v, v}` for every edge `{u, v} ∈ E`,
4. `F_{e', e} = A_{e.u, e.u}` if `e' = e` and `0` otherwise,
with `B` completely arbitrary. -/
theorem isCentroid_iff (φ : LinMap G K) :
    IsCentroid G φ ↔
      (∀ w : Fin n, ∀ e : Edge G, φ.matC w e = 0) ∧
      (∀ w u : Fin n, ¬ G.IsIsolated w → w ≠ u → φ.matA w u = 0) ∧
      (∀ u v : Fin n, G.adj u v → φ.matA u u = φ.matA v v) ∧
      (∀ e' e : Edge G, φ.matF e' e = if e' = e then φ.matA e.u e.u else 0) := by
  constructor
  · intro hcent
    have hq : IsQuasiCentroid G φ := fun x y => (hcent x y).1.symm.trans (hcent x y).2
    rcases (isQuasiCentroid_iff φ).mp hq with ⟨_, hA_off, hA_diag⟩
    have hC : ∀ w : Fin n, ∀ e : Edge G, φ.matC w e = 0 := by
      intro w e
      have h1 := congrArg (fun z => z.vert w)
        (hcent (GraphLieAlg.vertBasis e.u) (GraphLieAlg.vertBasis e.v)).1
      rw [GraphLieAlg.bracket_vertBasis_edge e] at h1
      exact h1
    have hF : ∀ e' e : Edge G, φ.matF e' e = if e' = e then φ.matA e.u e.u else 0 := by
      intro e' e
      have h1 := congrArg (fun z => z.edge e')
        (hcent (GraphLieAlg.vertBasis e.u) (GraphLieAlg.vertBasis e.v)).1
      rw [GraphLieAlg.bracket_vertBasis_edge e] at h1
      simp only [GraphLieAlg.bracket_edge] at h1
      change (φ.toFun (GraphLieAlg.edgeBasis e)).edge e' = _
      rw [h1]
      change φ.matA e'.u e.u * kronecker e.v e'.v - φ.matA e'.v e.u * kronecker e.v e'.u = _
      by_cases he : e' = e
      · subst he
        have hne : e'.v ≠ e'.u := e'.ne.symm
        simp only [kronecker, hne, ↓reduceIte, CommField.mul_one, CommField.mul_zero,
          CommField.sub_eq_add_neg, CommField.neg_zero, CommField.add_zero]
      · simp only [he, ↓reduceIte]
        have hu_ni : ¬ G.IsIsolated e'.u := fun h => h e'.v e'.adj
        have hv_ni : ¬ G.IsIsolated e'.v := fun h => h e'.u (G.symm e'.adj)
        have t1 : φ.matA e'.u e.u * kronecker e.v e'.v = 0 := by
          by_cases hv : e.v = e'.v
          · have hu : e'.u ≠ e.u := fun h => he (Subtype.ext (Prod.ext h hv.symm))
            rw [hA_off e'.u e.u hu_ni hu, CommField.zero_mul]
          · simp [kronecker, hv, CommField.mul_zero]
        have t2 : φ.matA e'.v e.u * kronecker e.v e'.u = 0 := by
          by_cases hv : e.v = e'.u
          · have hu : e'.v ≠ e.u := by
              intro h
              have hlt1 : e.u < e.v := e.lt
              have hlt2 : e'.u < e'.v := e'.lt
              rw [hv, ← h] at hlt1
              exact Nat.lt_asymm hlt1 hlt2
            rw [hA_off e'.v e.u hv_ni hu, CommField.zero_mul]
          · simp [kronecker, hv, CommField.mul_zero]
        rw [t1, t2, CommField.sub_self]
    exact ⟨hC, hA_off, hA_diag, hF⟩
  · rintro ⟨hC, hA_off, hA_diag, hF⟩
    have hq : IsQuasiCentroid G φ := (isQuasiCentroid_iff φ).mpr ⟨fun w e _ => hC w e, hA_off, hA_diag⟩
    intro x y
    have hfirst : φ.toFun (GraphLieAlg.bracket x y) = GraphLieAlg.bracket (φ.toFun x) y := by
      ext w
      · rw [φ.apply_vert]
        simp only [GraphLieAlg.bracket_vert]
        have h1 : finSum (fun u : Fin n => φ.matA w u * (0 : K)) = 0 := by
          rw [finSum_congr (g := fun _ => 0) (fun _ => CommField.mul_zero _)]
          exact finSum_zero
        have h2 : edgeSum (fun e => φ.matC w e * (GraphLieAlg.bracket x y).edge e) = 0 := by
          rw [edgeSum_congr (g := fun _ => 0) (fun e => by rw [hC w e, CommField.zero_mul])]
          exact edgeSum_zero
        rw [h1, h2, CommField.zero_add]
      · rw [φ.apply_edge]
        simp only [GraphLieAlg.bracket_vert]
        have h1 : finSum (fun u : Fin n => φ.matB w u * (0 : K)) = 0 := by
          rw [finSum_congr (g := fun _ => 0) (fun _ => CommField.mul_zero _)]
          exact finSum_zero
        rw [h1, CommField.zero_add]
        have h2 : edgeSum (fun e => φ.matF w e * (GraphLieAlg.bracket x y).edge e) =
            φ.matA w.u w.u * (GraphLieAlg.bracket x y).edge w := by
          have hc : ∀ e : Edge G, φ.matF w e * (GraphLieAlg.bracket x y).edge e =
              if e = w then φ.matA w.u w.u * (GraphLieAlg.bracket x y).edge e else 0 := by
            intro e
            rw [hF w e]
            by_cases he : e = w
            · subst he; simp
            · have he' : w ≠ e := fun h => he h.symm
              simp [he, he', CommField.zero_mul]
          rw [edgeSum_congr hc]
          exact edgeSum_ite_eq w _
        rw [h2]
        simp only [GraphLieAlg.bracket_edge]
        -- Compare with `(φ x).vert w.u * y.vert w.v - (φ x).vert w.v * y.vert w.u`
        have hvert : ∀ (u : Fin n), ¬ G.IsIsolated u →
            (φ.toFun x).vert u = φ.matA u u * x.vert u := by
          intro u hni
          rw [φ.apply_vert]
          have hc : edgeSum (fun e => φ.matC u e * x.edge e) = 0 := by
            rw [edgeSum_congr (g := fun _ => 0) (fun e => by rw [hC u e, CommField.zero_mul])]
            exact edgeSum_zero
          rw [hc, CommField.add_zero]
          have ha : finSum (fun i => φ.matA u i * x.vert i) =
              finSum (fun i => if i = u then φ.matA u i * x.vert i else 0) := by
            apply finSum_congr; intro i
            by_cases hi : i = u
            · simp [hi]
            · simp only [hi, ↓reduceIte]
              rw [hA_off u i hni (fun h => hi h.symm), CommField.zero_mul]
          rw [ha]
          exact finSum_ite_eq u (fun i => φ.matA u i * x.vert i)
        have hu_ni : ¬ G.IsIsolated w.u := fun h => h w.v w.adj
        have hv_ni : ¬ G.IsIsolated w.v := fun h => h w.u (G.symm w.adj)
        rw [hvert w.u hu_ni, hvert w.v hv_ni, ← hA_diag w.u w.v w.adj]
        rw [CommField.sub_eq_add_neg, CommField.sub_eq_add_neg,
            CommField.left_distrib, CommField.mul_neg, CommField.mul_assoc,
            CommField.mul_assoc]
    exact ⟨hfirst, hfirst.trans (hq x y)⟩

omit [FieldNotTwo K] in
/-- Helper: if `f : Fin n → K` is constant across edges, it is constant across reachable vertices. -/
theorem eq_of_reachable {f : Fin n → K} (h : ∀ u v, G.adj u v → f u = f v)
    {u v : Fin n} (hr : G.Reachable u v) : f u = f v := by
  induction hr with
  | refl _ => rfl
  | step hadj _ ih => exact (h _ _ hadj).trans ih

/-- **Theorem 4e (Connectivity–Small Centroid Theorem)**:
For any finite simple graph `G` with at least one vertex (`u0 : Fin n`) and no isolated vertices,
`G` is connected if and only if `n_G` has a small centroid
(i.e. every `φ ∈ Cent(n_G)` acts as a scalar `c · id` modulo `Hom_K(V_K, E_K)`). -/
theorem isConnected_iff_small_centroid (u0 : Fin n) (hnoiso : ∀ u : Fin n, ¬ G.IsIsolated u) :
    G.IsConnected ↔
      ∀ φ : LinMap G K, IsCentroid G φ →
        ∃ c : K,
          (∀ w u : Fin n, φ.matA w u = c * kronecker w u) ∧
          (∀ e' e : Edge G, φ.matF e' e = if e' = e then c else 0) := by
  constructor
  · intro hconn φ hcent
    rcases (isCentroid_iff φ).mp hcent with ⟨_, hA_off, hA_diag, hF⟩
    refine ⟨φ.matA u0 u0, ?_, ?_⟩
    · intro w u
      by_cases hwu : w = u
      · subst hwu
        simp only [kronecker, ↓reduceIte, CommField.mul_one]
        exact (eq_of_reachable hA_diag (hconn u0 w)).symm
      · simp only [kronecker, hwu, ↓reduceIte, CommField.mul_zero]
        exact hA_off w u (hnoiso w) hwu
    · intro e' e
      rw [hF e' e]
      by_cases he : e' = e
      · subst he
        simp only [↓reduceIte]
        exact (eq_of_reachable hA_diag (hconn u0 e'.u)).symm
      · simp [he]
  · intro hsmall u v
    refine Classical.byContradiction fun hnotreach => ?_
    -- Construct a non-scalar centroid `φ` that is `1` on the connected component of `u` and `0` outside!
    let comp_u (w : Fin n) : K :=
      @ite K (G.Reachable u w) (Classical.propDecidable _) 1 0
    let A : Fin n → Fin n → K := fun w x => comp_u w * kronecker w x
    let F : Edge G → Edge G → K := fun e' e => if e' = e then comp_u e.u else 0
    let φ : LinMap G K := LinMap.ofBlocks A (fun _ _ => 0) (fun _ _ => 0) F
    have hφ_cent : IsCentroid G φ := by
      rw [isCentroid_iff]
      refine ⟨fun w e => LinMap.matC_ofBlocks _ _ _ _ w e, ?_, ?_, ?_⟩
      · intro w x _ hwx
        rw [LinMap.matA_ofBlocks]
        simp [A, kronecker, hwx, CommField.mul_zero]
      · intro a b hab
        rw [LinMap.matA_ofBlocks, LinMap.matA_ofBlocks]
        simp only [A, kronecker, ↓reduceIte, CommField.mul_one, comp_u]
        have hiff : G.Reachable u a ↔ G.Reachable u b :=
          ⟨fun h => G.reachable_trans h (SimpleGraph.Reachable.step hab (SimpleGraph.Reachable.refl b)),
           fun h => G.reachable_trans h (SimpleGraph.Reachable.step (G.symm hab) (SimpleGraph.Reachable.refl a))⟩
        by_cases ha : G.Reachable u a
        · have hb : G.Reachable u b := hiff.mp ha
          simp [ha, hb]
        · have hb : ¬ G.Reachable u b := fun h => ha (hiff.mpr h)
          simp [ha, hb]
      · intro e' e
        rw [LinMap.matF_ofBlocks, LinMap.matA_ofBlocks]
        simp [A, F, kronecker, CommField.mul_one]
    rcases hsmall φ hφ_cent with ⟨c, hcA, _⟩
    have hu_eq := hcA u u
    have hv_eq := hcA v v
    rw [LinMap.matA_ofBlocks] at hu_eq hv_eq
    simp only [A, kronecker, ↓reduceIte, CommField.mul_one, comp_u] at hu_eq hv_eq
    have hu1 : (1 : K) = c := by
      have hr : G.Reachable u u := SimpleGraph.Reachable.refl u
      simp only [hr, ↓reduceIte] at hu_eq
      exact hu_eq
    have hv0 : (0 : K) = c := by
      simp only [hnotreach, ↓reduceIte] at hv_eq
      exact hv_eq
    exact CommField.one_ne_zero (hu1.trans hv0.symm)

/-- **Theorem 4f (Connectivity–Standard Linear Commuting Maps Theorem)**:
For any finite simple graph `G` with at least one vertex (`u0 : Fin n`) and no isolated vertices,
`G` is connected if and only if every linear commuting map `ψ` on `n_G` is standard
(i.e. `∃ c ∈ K` such that `ψ(x) - c · x ∈ z(n_G)` for all `x ∈ n_G`). -/
theorem isConnected_iff_standard_commuting (u0 : Fin n) (hnoiso : ∀ u : Fin n, ¬ G.IsIsolated u) :
    G.IsConnected ↔
      ∀ ψ : LinMap G K, IsCommutingMap G ψ →
        ∃ c : K, ∀ x : GraphLieAlg G K,
          GraphLieAlg.IsCentral (ψ.toFun x + -(GraphLieAlg.smul c x)) := by
  constructor
  · intro hconn ψ hcomm
    have hq := (isCommutingMap_iff_isQuasiCentroid ψ).mp hcomm
    rcases (isQuasiCentroid_iff ψ).mp hq with ⟨hC, hA_off, hA_diag⟩
    refine ⟨ψ.matA u0 u0, fun x => ?_⟩
    rw [GraphLieAlg.isCentral_iff]
    intro w _
    simp only [GraphLieAlg.add_vert, GraphLieAlg.neg_vert, GraphLieAlg.smul_vert]
    rw [ψ.apply_vert]
    have hc : edgeSum (fun e => ψ.matC w e * x.edge e) = 0 := by
      rw [edgeSum_congr (g := fun _ => 0) (fun e => by rw [hC w e (hnoiso w), CommField.zero_mul])]
      exact edgeSum_zero
    rw [hc, CommField.add_zero]
    have ha : finSum (fun u => ψ.matA w u * x.vert u) = ψ.matA w w * x.vert w := by
      have hcongr : ∀ u : Fin n, ψ.matA w u * x.vert u =
          if u = w then ψ.matA w u * x.vert u else 0 := by
        intro u
        by_cases hu : u = w
        · simp [hu]
        · simp only [hu, ↓reduceIte]
          rw [hA_off w u (hnoiso w) (fun h => hu h.symm), CommField.zero_mul]
      rw [finSum_congr hcongr]
      exact finSum_ite_eq w (fun u => ψ.matA w u * x.vert u)
    rw [ha, ← eq_of_reachable hA_diag (hconn u0 w), CommField.add_neg_cancel]
  · intro hstd
    rw [isConnected_iff_small_centroid (K := K) u0 hnoiso]
    intro φ hcent
    have hcomm : IsCommutingMap G φ :=
      (isCommutingMap_iff_isQuasiCentroid φ).mpr
        (fun x y => (hcent x y).1.symm.trans (hcent x y).2)
    rcases hstd φ hcomm with ⟨c, hc⟩
    rcases (isCentroid_iff φ).mp hcent with ⟨_, _, _, hF⟩
    refine ⟨c, ?_, ?_⟩
    · intro w u
      have hcw := (GraphLieAlg.isCentral_iff _).mp (hc (GraphLieAlg.vertBasis u)) w (hnoiso w)
      simp only [GraphLieAlg.add_vert, GraphLieAlg.neg_vert, GraphLieAlg.smul_vert,
        GraphLieAlg.vertBasis] at hcw
      have heq : φ.matA w u = c * kronecker u w :=
        CommField.eq_of_sub_eq_zero (by rw [CommField.sub_eq_add_neg]; exact hcw)
      have hsymm : kronecker (K := K) u w = kronecker (K := K) w u := by
        unfold kronecker
        by_cases h : u = w
        · subst h; simp
        · have h' : w ≠ u := fun he => h he.symm
          simp [h, h']
      rw [hsymm] at heq
      exact heq
    · intro e' e
      rw [hF e' e]
      have hce := (GraphLieAlg.isCentral_iff (K := K) _).mp
        (hc (GraphLieAlg.vertBasis (G := G) (K := K) e.u)) e.u (hnoiso e.u)
      simp only [GraphLieAlg.add_vert, GraphLieAlg.neg_vert, GraphLieAlg.smul_vert,
        GraphLieAlg.vertBasis, kronecker, ↓reduceIte, CommField.mul_one] at hce
      have heq : φ.matA e.u e.u = c :=
        CommField.eq_of_sub_eq_zero (by rw [CommField.sub_eq_add_neg]; exact hce)
      rw [heq]

end CentroidAndGeneralized

end GraphLie
