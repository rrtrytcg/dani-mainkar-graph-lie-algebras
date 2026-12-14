import GraphLeibniz.LieAlgebra

/-!
# Characteristic-Free Graded Adjoint Lie Cohomology `H^2_{CE, w}(n_G, n_G)`

Every result in this file is proved over an **arbitrary field `K`** (`CommField K`,
including `char(K) = 2`) with zero characteristic assumptions:
1. **Weight `0` (`weightZero_every_cochain_is_cocycle`, `weightZero_coboundary_ker_iff_der0`)**:
   Every weight-`0` 2-cochain (`V_K × V_K → E_K`) is automatically a 2-cocycle, and the
   coboundary differential `d^1` on weight-`0` endomorphisms has kernel precisely
   `Der_0(n_G) ≅ Inc_K(V, ≼_G)`.
2. **Weight `-3` (`weightNegThree_vanishing`)**: Every alternating weight-`-3` Lie 2-cocycle
   (`E_K × E_K → V_K`) vanishes identically (`H^2_{CE, -3}(n_G, n_G) = 0` for every graph `G`).
3. **Weight `-2` (`weightNegTwo_inVicinalInc`, `weightNegTwo_edge_edge_eq`,
   `weightNegTwo_vanishing_of_antichain`, `girth_ge_five_weightNegTwo_vanishing`)**:
   Every alternating weight-`-2` Lie 2-cocycle is governed by an alternating family of
   vicinal incidence matrices `(A_e)_{e ∈ E} ⊆ Inc_K(V, ≼_G)`. Consequently, whenever
   `(V, ≼_G)` is an antichain—which automatically excludes isolated edges, and holds in
   particular for every graph of girth `≥ 5` and minimum degree `≥ 2`—we have
   `H^2_{CE, -2}(n_G, n_G) = 0` over every field `K` (including `char(K) = 2`).
-/

namespace GraphLeibniz

section GradedDeformations

variable {n : Nat} {K : Type u} [CommField K] {G : SimpleGraph n}

/-- Characteristic-free adjoint Chevalley–Eilenberg coboundary `d^1 f(x, y) = [f x, y] + [x, f y] - f [x, y]`. -/
def d1CE (f : LinMap G K) (x y : GraphLieAlg G K) : GraphLieAlg G K :=
  GraphLieAlg.bracket (f.toFun x) y + GraphLieAlg.bracket x (f.toFun y) - f.toFun (GraphLieAlg.bracket x y)

/-- Characteristic-free adjoint 2-cocycle differential `d^2 φ(x, y, z)`. -/
def d2CE (φ : BilinMap G K) (x y z : GraphLieAlg G K) : GraphLieAlg G K :=
  (GraphLieAlg.bracket x (φ.toFun y z) +
   GraphLieAlg.bracket (φ.toFun x z) y -
   GraphLieAlg.bracket (φ.toFun x y) z) +
  (φ.toFun x (GraphLieAlg.bracket y z) +
   φ.toFun (GraphLieAlg.bracket x z) y -
   φ.toFun (GraphLieAlg.bracket x y) z)

/-- Alternating bilinear map (`φ(x, x) = 0`, hence skew-symmetric in every characteristic). -/
def IsAltBilinCF (φ : BilinMap G K) : Prop :=
  ∀ x : GraphLieAlg G K, φ.toFun x x = 0

theorem isAltBilinCF_skew {φ : BilinMap G K} (h : IsAltBilinCF φ) (x y : GraphLieAlg G K) :
    φ.toFun x y = -(φ.toFun y x) := by
  have h0 := h (x + y)
  rw [φ.map_add_left, φ.map_add_right, φ.map_add_right, h x, h y,
      GraphLieAlg.zero_add, GraphLieAlg.add_zero] at h0
  ext i
  · exact CommField.eq_neg_of_add_eq_zero (congrArg (fun v => v.vert i) h0)
  · exact CommField.eq_neg_of_add_eq_zero (congrArg (fun v => v.edge i) h0)

/-- Characteristic-free Lie 2-cocycle (`φ` alternating with `d^2 φ = 0`). -/
def IsLie2CocycleCF (G : SimpleGraph n) (φ : BilinMap G K) : Prop :=
  IsAltBilinCF φ ∧ ∀ x y z : GraphLieAlg G K, d2CE φ x y z = 0

/-! ### 1. Weight-0 Adjoint Cohomology `H^2_{CE, 0}(n_G, n_G)` -/

/-- A weight-`0` bilinear map maps `V_K × V_K → E_K` and vanishes when either argument is in `E_K`. -/
def IsWeightZeroBilin (φ : BilinMap G K) : Prop :=
  (∀ x y : GraphLieAlg G K, ∀ w : Fin n, (φ.toFun x y).vert w = 0) ∧
  (∀ e : Edge G, ∀ y : GraphLieAlg G K, φ.toFun (GraphLieAlg.edgeBasis e) y = 0) ∧
  (∀ x : GraphLieAlg G K, ∀ e : Edge G, φ.toFun x (GraphLieAlg.edgeBasis e) = 0)

theorem isWeightZeroBilin_bracket_left {φ : BilinMap G K} (h : IsWeightZeroBilin φ)
    (a b y : GraphLieAlg G K) : φ.toFun (GraphLieAlg.bracket a b) y = 0 := by
  rw [GraphLieAlg.bracket_decomp a b, φ.map_finSumVec_left]
  have h0 : ∀ u v : Fin n, φ.toFun (GraphLieAlg.bracket (GraphLieAlg.vertBasis u) (GraphLieAlg.vertBasis v)) y = 0 := by
    intro u v
    by_cases hadj : G.adj u v
    · rcases SimpleGraph.fin_lt_or_gt (G.ne_of_adj hadj) with hlt | hgt
      · rw [GraphLieAlg.bracket_vertBasis_of_lt_adj hlt hadj]; exact h.2.1 _ y
      · rw [GraphLieAlg.bracket_antisymm (GraphLieAlg.vertBasis u) (GraphLieAlg.vertBasis v),
            GraphLieAlg.bracket_vertBasis_of_lt_adj hgt (G.symm hadj), φ.map_neg_left,
            h.2.1 _ y, GraphLieAlg.neg_zero]
    · rw [GraphLieAlg.bracket_vertBasis_of_not_adj hadj, φ.map_zero_left]
  ext i <;>
  · simp only [finSumVec_vert, finSumVec_edge, GraphLieAlg.zero_vert, GraphLieAlg.zero_edge]
    rw [finSum_congr (g := fun _ => 0) fun u => by
      rw [φ.map_finSumVec_left]
      simp only [finSumVec_vert, finSumVec_edge]
      rw [finSum_congr (g := fun _ => 0) fun v => by
        rw [φ.map_smul_left, h0 u v, GraphLieAlg.smul_zero]; rfl]
      exact finSum_zero]
    exact finSum_zero

theorem isWeightZeroBilin_bracket_right {φ : BilinMap G K} (h : IsWeightZeroBilin φ)
    (x a b : GraphLieAlg G K) : φ.toFun x (GraphLieAlg.bracket a b) = 0 := by
  rw [GraphLieAlg.bracket_decomp a b, φ.map_finSumVec_right]
  have h0 : ∀ u v : Fin n, φ.toFun x (GraphLieAlg.bracket (GraphLieAlg.vertBasis u) (GraphLieAlg.vertBasis v)) = 0 := by
    intro u v
    by_cases hadj : G.adj u v
    · rcases SimpleGraph.fin_lt_or_gt (G.ne_of_adj hadj) with hlt | hgt
      · rw [GraphLieAlg.bracket_vertBasis_of_lt_adj hlt hadj]; exact h.2.2 x _
      · rw [GraphLieAlg.bracket_antisymm (GraphLieAlg.vertBasis u) (GraphLieAlg.vertBasis v),
            GraphLieAlg.bracket_vertBasis_of_lt_adj hgt (G.symm hadj), φ.map_neg_right,
            h.2.2 x _, GraphLieAlg.neg_zero]
    · rw [GraphLieAlg.bracket_vertBasis_of_not_adj hadj, φ.map_zero_right]
  ext i <;>
  · simp only [finSumVec_vert, finSumVec_edge, GraphLieAlg.zero_vert, GraphLieAlg.zero_edge]
    rw [finSum_congr (g := fun _ => 0) fun u => by
      rw [φ.map_finSumVec_right]
      simp only [finSumVec_vert, finSumVec_edge]
      rw [finSum_congr (g := fun _ => 0) fun v => by
        rw [φ.map_smul_right, h0 u v, GraphLieAlg.smul_zero]; rfl]
      exact finSum_zero]
    exact finSum_zero

/-- **Theorem 4a(i) (Weight-0 Automatic Cocycle Property)**:
Over an arbitrary field `K`, every weight-`0` 2-cochain `φ : V_K × V_K → E_K` satisfies `d^2 φ = 0`. -/
theorem weightZero_every_cochain_is_cocycle {φ : BilinMap G K} (h : IsWeightZeroBilin φ)
    (x y z : GraphLieAlg G K) : d2CE φ x y z = 0 := by
  unfold d2CE
  have hcent : ∀ a b : GraphLieAlg G K, GraphLieAlg.IsCentral (φ.toFun a b) := fun a b =>
    (GraphLieAlg.isCentral_iff _).mpr fun w _ => h.1 a b w
  have hb1 : GraphLieAlg.bracket x (φ.toFun y z) = 0 := by
    rw [GraphLieAlg.bracket_antisymm, hcent y z x, GraphLieAlg.neg_zero]
  rw [hb1, hcent x z y, hcent x y z,
      isWeightZeroBilin_bracket_right h x y z,
      isWeightZeroBilin_bracket_left h x z y,
      isWeightZeroBilin_bracket_left h x y z]
  ext i <;> simp [CommField.add_zero, CommField.sub_self]

/-- A weight-`0` (graded) linear endomorphism preserves `V_K` and `E_K`. -/
def IsWeightZeroLin (f : LinMap G K) : Prop :=
  (∀ u : Fin n, ∀ e : Edge G, (f.toFun (GraphLieAlg.vertBasis u)).edge e = 0) ∧
  (∀ e : Edge G, ∀ w : Fin n, (f.toFun (GraphLieAlg.edgeBasis e)).vert w = 0)

/-- **Theorem 4a(ii) (Kernel of `d^1_0` = Graded Derivations `Der_0(n_G) ≅ Inc_K(V, ≼_G)`)**:
Over an arbitrary field `K`, a weight-`0` endomorphism `f` lies in `ker(d^1)` iff `f ∈ Der_0(n_G)`
iff `f.matA ∈ Inc_K(V, ≼_G)` and `f.matF = inducedEdgeMat G f.matA`. -/
theorem weightZero_coboundary_ker_iff_der0 {f : LinMap G K} (hf : IsWeightZeroLin f) :
    (∀ x y : GraphLieAlg G K, d1CE f x y = 0) ↔
      InVicinalInc G f.matA ∧ ∀ e' e : Edge G, f.matF e' e = inducedEdgeMat G f.matA e' e := by
  have hd1_iff : (∀ x y : GraphLieAlg G K, d1CE f x y = 0) ↔ IsDerivation G f := by
    constructor
    · intro h x y
      have h0 := h x y
      unfold d1CE at h0
      ext i
      · exact (CommField.eq_of_sub_eq_zero (congrArg (fun v => v.vert i) h0)).symm
      · exact (CommField.eq_of_sub_eq_zero (congrArg (fun v => v.edge i) h0)).symm
    · intro hder x y
      unfold d1CE
      rw [hder x y, GraphLieAlg.sub_self]
  rw [hd1_iff]
  constructor
  · intro hder
    constructor
    · -- A ∈ Inc_K(V, ≼_G)
      intro w u hnotle
      have hv_ex : ∃ v : Fin n, G.adj w v ∧ ¬ G.adj u v ∧ v ≠ u :=
        Classical.byContradiction fun hno => hnotle fun v hwv =>
          Classical.byContradiction fun hnot =>
            hno ⟨v, hwv, fun h => hnot (Or.inl h), fun h => hnot (Or.inr h)⟩
      rcases hv_ex with ⟨v, hwv, hnuv, hvu⟩
      have h0 := hder (GraphLieAlg.vertBasis u) (GraphLieAlg.vertBasis v)
      rw [GraphLieAlg.bracket_vertBasis_of_not_adj hnuv, f.map_zero] at h0
      let e := Edge.mkOfAdj hwv
      have he := congrArg (fun val => val.edge e) h0.symm
      simp only [GraphLieAlg.add_edge, GraphLieAlg.zero_edge] at he
      have hu_ne_w : u ≠ w := fun h => hnuv (h ▸ hwv)
      have h2zero : (GraphLieAlg.bracket (GraphLieAlg.vertBasis u) (f.toFun (GraphLieAlg.vertBasis v))).edge e = 0 := by
        rw [GraphLieAlg.bracket_antisymm, GraphLieAlg.neg_edge]
        unfold e Edge.mkOfAdj
        by_cases hlt : w < v
        · simp only [hlt, ↓reduceDIte]
          rw [GraphLieAlg.bracket_vertBasis_edge_other _ ⟨(w, v), ⟨hlt, hwv⟩⟩ u hu_ne_w hvu.symm, CommField.neg_zero]
        · simp only [hlt, ↓reduceDIte]
          have hlt' : v < w := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt)
            (Fin.val_ne_of_ne (G.ne_of_adj hwv).symm)
          rw [GraphLieAlg.bracket_vertBasis_edge_other _ ⟨(v, w), ⟨hlt', G.symm hwv⟩⟩ u hvu.symm hu_ne_w, CommField.neg_zero]
      rw [h2zero, CommField.add_zero] at he
      unfold e Edge.mkOfAdj at he
      by_cases hlt : w < v
      · simp only [hlt, ↓reduceDIte] at he
        have hb := GraphLieAlg.bracket_vertBasis_edge_u (f.toFun (GraphLieAlg.vertBasis u)) ⟨(w, v), ⟨hlt, hwv⟩⟩
        exact hb.symm.trans he
      · simp only [hlt, ↓reduceDIte] at he
        have hlt' : v < w := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt)
          (Fin.val_ne_of_ne (G.ne_of_adj hwv).symm)
        have hb := GraphLieAlg.bracket_vertBasis_edge_v (f.toFun (GraphLieAlg.vertBasis u)) ⟨(v, w), ⟨hlt', G.symm hwv⟩⟩
        exact (CommField.neg_eq_zero_iff _).mp (hb.symm.trans he)
    · -- F = inducedEdgeMat G f.matA
      intro e' e
      have h0 := congrArg (fun val => val.edge e') (hder (GraphLieAlg.vertBasis e.u) (GraphLieAlg.vertBasis e.v))
      rw [GraphLieAlg.bracket_vertBasis_edge e] at h0
      simpa [LinMap.matF, LinMap.matA, inducedEdgeMat, GraphLieAlg.add_edge,
        GraphLieAlg.bracket_edge, GraphLieAlg.vertBasis] using h0
  · rintro ⟨hinc, hF⟩ x y
    -- First show f.toFun x has vert w = ∑ A w u x_u and edge e' = ∑ F e' e x_e
    have hf_vert : ∀ a : GraphLieAlg G K, ∀ w : Fin n,
        (f.toFun a).vert w = finSum (fun u => f.matA w u * a.vert u) := by
      intro a w
      conv => lhs; rw [GraphLieAlg.basis_decomp a]
      rw [f.map_add, f.map_finSumVec, f.map_edgeSumVec]
      simp only [GraphLieAlg.add_vert, finSumVec_vert, edgeSumVec_vert, f.map_smul, GraphLieAlg.smul_vert]
      have he0 : edgeSum (fun e => a.edge e * (f.toFun (GraphLieAlg.edgeBasis e)).vert w) = 0 := by
        rw [edgeSum_congr (g := fun _ => 0) fun e => by rw [hf.2 e w, CommField.mul_zero]]
        exact edgeSum_zero
      rw [he0, CommField.add_zero]
      exact finSum_congr fun u => CommField.mul_comm _ _
    have hf_edge : ∀ a : GraphLieAlg G K, ∀ e' : Edge G,
        (f.toFun a).edge e' = edgeSum (fun e => f.matF e' e * a.edge e) := by
      intro a e'
      conv => lhs; rw [GraphLieAlg.basis_decomp a]
      rw [f.map_add, f.map_finSumVec, f.map_edgeSumVec]
      simp only [GraphLieAlg.add_edge, finSumVec_edge, edgeSumVec_edge, f.map_smul, GraphLieAlg.smul_edge]
      have hv0 : finSum (fun u => a.vert u * (f.toFun (GraphLieAlg.vertBasis u)).edge e') = 0 := by
        rw [finSum_congr (g := fun _ => 0) fun u => by rw [hf.1 u e', CommField.mul_zero]]
        exact finSum_zero
      rw [hv0, CommField.zero_add]
      exact edgeSum_congr fun e => CommField.mul_comm _ _
    -- Check f([v_u, v_v]) = [f(v_u), v_v] + [v_u, f(v_v)] on all vertex pairs u, v!
    have hVV : ∀ u v : Fin n,
        f.toFun (GraphLieAlg.bracket (GraphLieAlg.vertBasis u) (GraphLieAlg.vertBasis v)) =
        GraphLieAlg.bracket (f.toFun (GraphLieAlg.vertBasis u)) (GraphLieAlg.vertBasis v) +
        GraphLieAlg.bracket (GraphLieAlg.vertBasis u) (f.toFun (GraphLieAlg.vertBasis v)) := by
      intro u v
      by_cases hadj : G.adj u v
      · rcases SimpleGraph.fin_lt_or_gt (G.ne_of_adj hadj) with hlt | hgt
        · let e : Edge G := ⟨(u, v), ⟨hlt, hadj⟩⟩
          rw [GraphLieAlg.bracket_vertBasis_of_lt_adj hlt hadj]
          ext e'
          · simp only [GraphLieAlg.add_vert, GraphLieAlg.bracket_vert, CommField.add_zero]
            exact hf.2 ⟨(u, v), ⟨hlt, hadj⟩⟩ e'
          · change f.matF e' e = _
            rw [hF e' e]
            simp [inducedEdgeMat, LinMap.matA, GraphLieAlg.add_edge, GraphLieAlg.bracket_edge,
              GraphLieAlg.vertBasis, e, Edge.u, Edge.v]
        · let e : Edge G := ⟨(v, u), ⟨hgt, G.symm hadj⟩⟩
          rw [GraphLieAlg.bracket_antisymm (GraphLieAlg.vertBasis u) (GraphLieAlg.vertBasis v),
              GraphLieAlg.bracket_vertBasis_of_lt_adj hgt (G.symm hadj), f.map_neg]
          ext e'
          · simp only [GraphLieAlg.neg_vert, GraphLieAlg.add_vert, GraphLieAlg.bracket_vert, CommField.add_zero]
            rw [hf.2 ⟨(v, u), ⟨hgt, G.symm hadj⟩⟩ e', CommField.neg_zero]
          · simp only [GraphLieAlg.neg_edge, GraphLieAlg.add_edge, GraphLieAlg.bracket_edge]
            change -(f.matF e' e) =
              ((f.toFun (GraphLieAlg.vertBasis u)).vert e'.u * kronecker v e'.v -
               (f.toFun (GraphLieAlg.vertBasis u)).vert e'.v * kronecker v e'.u) +
              (kronecker u e'.u * (f.toFun (GraphLieAlg.vertBasis v)).vert e'.v -
               kronecker u e'.v * (f.toFun (GraphLieAlg.vertBasis v)).vert e'.u)
            rw [hF e' e]
            unfold inducedEdgeMat
            have hneg4 : ∀ a b c d : K, -((a - b) + (c - d)) = (d - c) + (b - a) := by
              intro a b c d
              rw [CommField.sub_eq_add_neg a b, CommField.sub_eq_add_neg c d,
                  CommField.sub_eq_add_neg d c, CommField.sub_eq_add_neg b a,
                  CommField.neg_add, CommField.neg_add, CommField.neg_add,
                  CommField.neg_neg, CommField.neg_neg,
                  CommField.add_comm (-a + b) (-c + d),
                  CommField.add_comm (-c) d, CommField.add_comm (-a) b]
            dsimp only [e, Edge.u, Edge.v, LinMap.matA]
            rw [hneg4,
                CommField.mul_comm (kronecker v e'.val.snd),
                CommField.mul_comm (kronecker v e'.val.fst),
                CommField.mul_comm ((f.toFun (GraphLieAlg.vertBasis v)).vert e'.val.snd),
                CommField.mul_comm ((f.toFun (GraphLieAlg.vertBasis v)).vert e'.val.fst)]
      · by_cases huv : u = v
        · subst huv
          rw [GraphLieAlg.bracket_self, f.map_zero,
              GraphLieAlg.bracket_antisymm (GraphLieAlg.vertBasis u)]
          ext i <;> simp [GraphLieAlg.add_vert, GraphLieAlg.add_edge, GraphLieAlg.neg_vert,
            GraphLieAlg.neg_edge, GraphLieAlg.zero_vert, GraphLieAlg.zero_edge, CommField.add_neg_cancel]
        · rw [GraphLieAlg.bracket_vertBasis_of_not_adj hadj, f.map_zero]
          ext e'
          · simp [GraphLieAlg.add_vert, GraphLieAlg.bracket_vert, CommField.add_zero]
          · simp only [GraphLieAlg.zero_edge, GraphLieAlg.add_edge, GraphLieAlg.bracket_edge]
            change 0 =
              ((f.toFun (GraphLieAlg.vertBasis u)).vert e'.u * kronecker v e'.v -
               (f.toFun (GraphLieAlg.vertBasis u)).vert e'.v * kronecker v e'.u) +
              (kronecker u e'.u * (f.toFun (GraphLieAlg.vertBasis v)).vert e'.v -
               kronecker u e'.v * (f.toFun (GraphLieAlg.vertBasis v)).vert e'.u)
            -- Each of the 4 terms vanishes because A ∈ Inc_K(V, ≼_G), u ≠ v, and ¬ G.adj u v!
            have t1 : (f.toFun (GraphLieAlg.vertBasis u)).vert e'.u * kronecker v e'.v = 0 := by
              by_cases h : v = e'.v
              · subst h
                have hnot : ¬ G.VicinalLe e'.u u := fun hle => by
                  rcases hle e'.v e'.adj with huv' | heq
                  · exact hadj huv'
                  · exact huv heq.symm
                change f.matA e'.u u * kronecker e'.v e'.v = 0
                rw [hinc e'.u u hnot, CommField.zero_mul]
              · simp [kronecker, h, CommField.mul_zero]
            have t2 : (f.toFun (GraphLieAlg.vertBasis u)).vert e'.v * kronecker v e'.u = 0 := by
              by_cases h : v = e'.u
              · subst h
                have hnot : ¬ G.VicinalLe e'.v u := fun hle => by
                  rcases hle e'.u (G.symm e'.adj) with huv' | heq
                  · exact hadj huv'
                  · exact huv heq.symm
                change f.matA e'.v u * kronecker e'.u e'.u = 0
                rw [hinc e'.v u hnot, CommField.zero_mul]
              · simp [kronecker, h, CommField.mul_zero]
            have t3 : kronecker u e'.u * (f.toFun (GraphLieAlg.vertBasis v)).vert e'.v = 0 := by
              by_cases h : u = e'.u
              · subst h
                have hnot : ¬ G.VicinalLe e'.v v := fun hle => by
                  rcases hle e'.u (G.symm e'.adj) with hvu | heq
                  · exact hadj (G.symm hvu)
                  · exact huv heq
                change kronecker e'.u e'.u * f.matA e'.v v = 0
                rw [hinc e'.v v hnot, CommField.mul_zero]
              · simp [kronecker, h, CommField.zero_mul]
            have t4 : kronecker u e'.v * (f.toFun (GraphLieAlg.vertBasis v)).vert e'.u = 0 := by
              by_cases h : u = e'.v
              · subst h
                have hnot : ¬ G.VicinalLe e'.u v := fun hle => by
                  rcases hle e'.v e'.adj with hvu | heq
                  · exact hadj (G.symm hvu)
                  · exact huv heq
                change kronecker e'.v e'.v * f.matA e'.u v = 0
                rw [hinc e'.u v hnot, CommField.mul_zero]
              · simp [kronecker, h, CommField.zero_mul]
            rw [t1, t2, t3, t4, CommField.sub_self, CommField.add_zero]
    -- Lift from vertex basis pairs (u, v) to arbitrary x, y via bracket_decomp!
    have hbr_f_left : GraphLieAlg.bracket (f.toFun x) y =
        finSumVec fun u => finSumVec fun v => GraphLieAlg.smul (x.vert u * y.vert v)
          (GraphLieAlg.bracket (f.toFun (GraphLieAlg.vertBasis u)) (GraphLieAlg.vertBasis v)) := by
      ext i
      · simp [GraphLieAlg.bracket_vert, finSumVec_vert, CommField.mul_zero, finSum_zero]
      · simp only [GraphLieAlg.bracket_edge, finSumVec_edge, GraphLieAlg.smul_edge, hf_vert x,
          GraphLieAlg.vertBasis]
        -- Expand both sides cleanly!
        have hinner : ∀ u : Fin n,
            finSum (fun v => x.vert u * y.vert v *
              (f.matA i.u u * kronecker v i.v - f.matA i.v u * kronecker v i.u)) =
            (f.matA i.u u * x.vert u) * y.vert i.v - (f.matA i.v u * x.vert u) * y.vert i.u := by
          intro u
          have hsub : ∀ v : Fin n,
              x.vert u * y.vert v * (f.matA i.u u * kronecker v i.v - f.matA i.v u * kronecker v i.u) =
              (f.matA i.u u * x.vert u) * (y.vert v * kronecker v i.v) +
              -((f.matA i.v u * x.vert u) * (y.vert v * kronecker v i.u)) := by
            intro v
            rw [CommField.sub_eq_add_neg, CommField.left_distrib, CommField.mul_neg]
            have hm4 : ∀ a b c d : K, a * b * (c * d) = (c * a) * (b * d) := by
              intro a b c d
              calc a * b * (c * d) = a * (b * (c * d)) := CommField.mul_assoc _ _ _
                _ = a * ((b * c) * d) := by rw [← CommField.mul_assoc b c d]
                _ = a * ((c * b) * d) := by rw [CommField.mul_comm b c]
                _ = a * (c * (b * d)) := by rw [CommField.mul_assoc c b d]
                _ = (a * c) * (b * d) := (CommField.mul_assoc _ _ _).symm
                _ = (c * a) * (b * d) := by rw [CommField.mul_comm a c]
            rw [hm4 (x.vert u) (y.vert v) (f.matA i.u u) (kronecker v i.v),
                hm4 (x.vert u) (y.vert v) (f.matA i.v u) (kronecker v i.u)]
          rw [finSum_congr hsub, finSum_add, finSum_neg, finSum_mul_left, finSum_mul_left,
              ← CommField.sub_eq_add_neg]
          have hv1 : finSum (fun v => y.vert v * kronecker v i.v) = y.vert i.v := by
            rw [finSum_congr fun v => CommField.mul_comm _ _]; exact finSum_kronecker_mul i.v y.vert
          have hv2 : finSum (fun v => y.vert v * kronecker v i.u) = y.vert i.u := by
            rw [finSum_congr fun v => CommField.mul_comm _ _]; exact finSum_kronecker_mul i.u y.vert
          rw [hv1, hv2]
        change _ = finSum fun u => finSum fun v => x.vert u * y.vert v *
          (f.matA i.u u * kronecker v i.v - f.matA i.v u * kronecker v i.u)
        rw [finSum_congr hinner]
        have hsplit : finSum (fun u => f.matA i.u u * x.vert u * y.vert i.v -
                                        f.matA i.v u * x.vert u * y.vert i.u) =
            finSum (fun u => f.matA i.u u * x.vert u * y.vert i.v) +
            -(finSum (fun u => f.matA i.v u * x.vert u * y.vert i.u)) := by
          rw [← finSum_neg, ← finSum_add]; exact finSum_congr fun u => CommField.sub_eq_add_neg _ _
        rw [hsplit, finSum_mul_right, finSum_mul_right, ← CommField.sub_eq_add_neg]
    have hbr_f_right : GraphLieAlg.bracket x (f.toFun y) =
        finSumVec fun u => finSumVec fun v => GraphLieAlg.smul (x.vert u * y.vert v)
          (GraphLieAlg.bracket (GraphLieAlg.vertBasis u) (f.toFun (GraphLieAlg.vertBasis v))) := by
      rw [GraphLieAlg.bracket_antisymm x (f.toFun y)]
      have hsym_use : GraphLieAlg.bracket (f.toFun y) x =
          finSumVec fun v => finSumVec fun u => GraphLieAlg.smul (y.vert v * x.vert u)
            (GraphLieAlg.bracket (f.toFun (GraphLieAlg.vertBasis v)) (GraphLieAlg.vertBasis u)) := by
        -- Same identity as hbr_f_left with x, y swapped
        ext i
        · simp [GraphLieAlg.bracket_vert, finSumVec_vert, CommField.mul_zero, finSum_zero]
        · simp only [GraphLieAlg.bracket_edge, finSumVec_edge, GraphLieAlg.smul_edge, hf_vert y,
            GraphLieAlg.vertBasis]
          have hinner : ∀ v : Fin n,
              finSum (fun u => y.vert v * x.vert u *
                (f.matA i.u v * kronecker u i.v - f.matA i.v v * kronecker u i.u)) =
              (f.matA i.u v * y.vert v) * x.vert i.v - (f.matA i.v v * y.vert v) * x.vert i.u := by
            intro v
            have hsub : ∀ u : Fin n,
                y.vert v * x.vert u * (f.matA i.u v * kronecker u i.v - f.matA i.v v * kronecker u i.u) =
                (f.matA i.u v * y.vert v) * (x.vert u * kronecker u i.v) +
                -((f.matA i.v v * y.vert v) * (x.vert u * kronecker u i.u)) := by
              intro u
              rw [CommField.sub_eq_add_neg, CommField.left_distrib, CommField.mul_neg]
              have hm4 : ∀ a b c d : K, a * b * (c * d) = (c * a) * (b * d) := by
                intro a b c d
                calc a * b * (c * d) = a * (b * (c * d)) := CommField.mul_assoc _ _ _
                  _ = a * ((b * c) * d) := by rw [← CommField.mul_assoc b c d]
                  _ = a * ((c * b) * d) := by rw [CommField.mul_comm b c]
                  _ = a * (c * (b * d)) := by rw [CommField.mul_assoc c b d]
                  _ = (a * c) * (b * d) := (CommField.mul_assoc _ _ _).symm
                  _ = (c * a) * (b * d) := by rw [CommField.mul_comm a c]
              rw [hm4 (y.vert v) (x.vert u) (f.matA i.u v) (kronecker u i.v),
                  hm4 (y.vert v) (x.vert u) (f.matA i.v v) (kronecker u i.u)]
            rw [finSum_congr hsub, finSum_add, finSum_neg, finSum_mul_left, finSum_mul_left,
                ← CommField.sub_eq_add_neg]
            have hv1 : finSum (fun u => x.vert u * kronecker u i.v) = x.vert i.v := by
              rw [finSum_congr fun u => CommField.mul_comm _ _]; exact finSum_kronecker_mul i.v x.vert
            have hv2 : finSum (fun u => x.vert u * kronecker u i.u) = x.vert i.u := by
              rw [finSum_congr fun u => CommField.mul_comm _ _]; exact finSum_kronecker_mul i.u x.vert
            rw [hv1, hv2]
          change _ = finSum fun v => finSum fun u => y.vert v * x.vert u *
            (f.matA i.u v * kronecker u i.v - f.matA i.v v * kronecker u i.u)
          rw [finSum_congr hinner]
          have hsplit : finSum (fun v => f.matA i.u v * y.vert v * x.vert i.v -
                                          f.matA i.v v * y.vert v * x.vert i.u) =
              finSum (fun v => f.matA i.u v * y.vert v * x.vert i.v) +
              -(finSum (fun v => f.matA i.v v * y.vert v * x.vert i.u)) := by
            rw [← finSum_neg, ← finSum_add]; exact finSum_congr fun v => CommField.sub_eq_add_neg _ _
          rw [hsplit, finSum_mul_right, finSum_mul_right, ← CommField.sub_eq_add_neg]
      rw [hsym_use]
      ext i
      · simp [GraphLieAlg.neg_vert, finSumVec_vert, GraphLieAlg.bracket_vert, CommField.mul_zero,
          finSum_zero, CommField.neg_zero]
      · simp only [GraphLieAlg.neg_edge, finSumVec_edge, GraphLieAlg.smul_edge]
        rw [← finSum_neg]
        rw [finSum_congr fun v => (finSum_neg _).symm]
        rw [finSum_swap]
        apply finSum_congr; intro u
        apply finSum_congr; intro v
        rw [CommField.mul_comm (y.vert v) (x.vert u), ← CommField.mul_neg,
            GraphLieAlg.bracket_antisymm (GraphLieAlg.vertBasis u) (f.toFun (GraphLieAlg.vertBasis v)),
            GraphLieAlg.neg_edge]
    rw [GraphLieAlg.bracket_decomp x y, f.map_finSumVec, hbr_f_left, hbr_f_right]
    ext i <;>
    · simp only [GraphLieAlg.add_vert, GraphLieAlg.add_edge, finSumVec_vert, finSumVec_edge]
      rw [← finSum_add]
      apply finSum_congr; intro u
      rw [f.map_finSumVec]
      simp only [finSumVec_vert, finSumVec_edge]
      rw [← finSum_add]
      apply finSum_congr; intro v
      rw [f.map_smul, hVV u v]
      simp [GraphLieAlg.smul_vert, GraphLieAlg.smul_edge, GraphLieAlg.add_vert,
        GraphLieAlg.add_edge, CommField.left_distrib]

/-! ### 2. Universal Weight-(-3) Vanishing `H^2_{CE, -3}(n_G, n_G) = 0` -/

/-- A weight-`-3` bilinear map maps `E_K × E_K → V_K` and vanishes on `V_K × n_G` and `n_G × V_K`. -/
def IsWeightNegThreeBilin (φ : BilinMap G K) : Prop :=
  (∀ x y : GraphLieAlg G K, ∀ e : Edge G, (φ.toFun x y).edge e = 0) ∧
  (∀ u : Fin n, ∀ y : GraphLieAlg G K, φ.toFun (GraphLieAlg.vertBasis u) y = 0) ∧
  (∀ x : GraphLieAlg G K, ∀ v : Fin n, φ.toFun x (GraphLieAlg.vertBasis v) = 0)

/-- **Theorem 4b (Universal Weight-`-3` Vanishing)**:
Over an arbitrary field `K` (including `char(K) = 2`), every alternating weight-`-3`
Lie 2-cocycle of `n_G` is identically zero (`H^2_{CE, -3}(n_G, n_G) = 0`). -/
theorem weightNegThree_vanishing {φ : BilinMap G K}
    (hw : IsWeightNegThreeBilin φ) (hcoc : IsLie2CocycleCF G φ) :
    φ = BilinMap.zero := by
  apply BilinMap.ext_basis
  · intro u v; exact hw.2.1 u _
  · intro u e; exact hw.2.1 u _
  · intro e v; exact hw.2.2 _ v
  · intro e₁ e₂
    have h0 := hcoc.2 (GraphLieAlg.vertBasis e₁.u) (GraphLieAlg.vertBasis e₁.v) (GraphLieAlg.edgeBasis e₂)
    unfold d2CE at h0
    rw [hw.2.1 e₁.v, hw.2.1 e₁.u, hw.2.1 e₁.u, hw.2.1 e₁.u,
        GraphLieAlg.bracket_edgeBasis_right, GraphLieAlg.bracket_edgeBasis_right,
        GraphLieAlg.bracket_zero_right, GraphLieAlg.bracket_zero_left,
        φ.map_zero_left, GraphLieAlg.bracket_vertBasis_edge e₁] at h0
    ext i
    · have hi := congrArg (fun v => v.vert i) h0
      simp only [GraphLieAlg.add_vert, GraphLieAlg.sub_vert, GraphLieAlg.zero_vert,
        CommField.add_zero, CommField.zero_add, CommField.sub_self, CommField.zero_sub] at hi
      exact (CommField.neg_eq_zero_iff _).mp hi
    · exact hw.1 _ _ i

/-! ### 3. Weight-(-2) Characterization and Characteristic-Free Antichain / Girth ≥ 5 Rigidity -/

/-- A weight-`-2` bilinear map satisfies `φ(V_K, V_K) = 0`, `φ(V_K, E_K) ⊆ V_K`,
`φ(E_K, V_K) ⊆ V_K`, and `φ(E_K, E_K) ⊆ E_K`. -/
def IsWeightNegTwoBilin (φ : BilinMap G K) : Prop :=
  (∀ u v : Fin n, φ.toFun (GraphLieAlg.vertBasis u) (GraphLieAlg.vertBasis v) = 0) ∧
  (∀ u : Fin n, ∀ e e' : Edge G, (φ.toFun (GraphLieAlg.vertBasis u) (GraphLieAlg.edgeBasis e)).edge e' = 0) ∧
  (∀ e : Edge G, ∀ v : Fin n, ∀ e' : Edge G, (φ.toFun (GraphLieAlg.edgeBasis e) (GraphLieAlg.vertBasis v)).edge e' = 0) ∧
  (∀ e₁ e₂ : Edge G, ∀ w : Fin n, (φ.toFun (GraphLieAlg.edgeBasis e₁) (GraphLieAlg.edgeBasis e₂)).vert w = 0)

/-- The `V_K → V_K` matrix `A_e` associated to edge `e` by a weight-`-2` cocycle `φ`:
`(A_e)_{w, u} = φ(v_u, e)_w`. -/
def negTwoMatA (φ : BilinMap G K) (e : Edge G) (w u : Fin n) : K :=
  (φ.toFun (GraphLieAlg.vertBasis u) (GraphLieAlg.edgeBasis e)).vert w

/-- **Theorem 4c(i)**: For every alternating weight-`-2` Lie 2-cocycle `φ` and every edge `e`,
the matrix `A_e = negTwoMatA φ e` lies in the vicinal incidence algebra `Inc_K(V, ≼_G)`. -/
theorem weightNegTwo_inVicinalInc {φ : BilinMap G K}
    (hw : IsWeightNegTwoBilin φ) (hcoc : IsLie2CocycleCF G φ) (e : Edge G) :
    InVicinalInc G (negTwoMatA φ e) := by
  intro w u hnotle
  have hv_ex : ∃ v : Fin n, G.adj w v ∧ ¬ G.adj u v ∧ v ≠ u :=
    Classical.byContradiction fun hno => hnotle fun v hwv =>
      Classical.byContradiction fun hnot =>
        hno ⟨v, hwv, fun h => hnot (Or.inl h), fun h => hnot (Or.inr h)⟩
  rcases hv_ex with ⟨v, hwv, hnuv, hvu⟩
  -- Evaluate d2CE φ (vertBasis u) (vertBasis v) (edgeBasis e) = 0!
  have h0 := hcoc.2 (GraphLieAlg.vertBasis u) (GraphLieAlg.vertBasis v) (GraphLieAlg.edgeBasis e)
  unfold d2CE at h0
  rw [hw.1 u v, GraphLieAlg.bracket_zero_left, GraphLieAlg.bracket_edgeBasis_right,
      GraphLieAlg.bracket_edgeBasis_right, φ.map_zero_right, φ.map_zero_left,
      GraphLieAlg.bracket_vertBasis_of_not_adj hnuv, φ.map_zero_left] at h0
  let e' := Edge.mkOfAdj hwv
  have he := congrArg (fun val => val.edge e') h0
  simp only [GraphLieAlg.add_edge, GraphLieAlg.sub_edge, GraphLieAlg.zero_edge,
    CommField.sub_zero, CommField.add_zero] at he
  have hu_ne_w : u ≠ w := fun h => hnuv (h ▸ hwv)
  have h1zero : (GraphLieAlg.bracket (GraphLieAlg.vertBasis u) (φ.toFun (GraphLieAlg.vertBasis v) (GraphLieAlg.edgeBasis e))).edge e' = 0 := by
    rw [GraphLieAlg.bracket_antisymm, GraphLieAlg.neg_edge]
    unfold e' Edge.mkOfAdj
    by_cases hlt : w < v
    · simp only [hlt, ↓reduceDIte]
      rw [GraphLieAlg.bracket_vertBasis_edge_other _ ⟨(w, v), ⟨hlt, hwv⟩⟩ u hu_ne_w hvu.symm, CommField.neg_zero]
    · simp only [hlt, ↓reduceDIte]
      have hlt' : v < w := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt)
        (Fin.val_ne_of_ne (G.ne_of_adj hwv).symm)
      rw [GraphLieAlg.bracket_vertBasis_edge_other _ ⟨(v, w), ⟨hlt', G.symm hwv⟩⟩ u hvu.symm hu_ne_w, CommField.neg_zero]
  rw [h1zero, CommField.zero_add] at he
  unfold e' Edge.mkOfAdj at he
  by_cases hlt : w < v
  · simp only [hlt, ↓reduceDIte] at he
    have hb := GraphLieAlg.bracket_vertBasis_edge_u (φ.toFun (GraphLieAlg.vertBasis u) (GraphLieAlg.edgeBasis e)) ⟨(w, v), ⟨hlt, hwv⟩⟩
    exact hb.symm.trans he
  · simp only [hlt, ↓reduceDIte] at he
    have hlt' : v < w := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt)
      (Fin.val_ne_of_ne (G.ne_of_adj hwv).symm)
    have hb := GraphLieAlg.bracket_vertBasis_edge_v (φ.toFun (GraphLieAlg.vertBasis u) (GraphLieAlg.edgeBasis e)) ⟨(v, w), ⟨hlt', G.symm hwv⟩⟩
    exact (CommField.neg_eq_zero_iff _).mp (hb.symm.trans he)

/-- **Theorem 4c(ii)**: For every alternating weight-`-2` Lie 2-cocycle `φ` and all edges `e₁, e₂`,
`φ(e₁, e₂) = [v_{e₁.u}, φ(v_{e₁.v}, e₂)] + [φ(v_{e₁.u}, e₂), v_{e₁.v}]`. -/
theorem weightNegTwo_edge_edge_eq {φ : BilinMap G K}
    (hw : IsWeightNegTwoBilin φ) (hcoc : IsLie2CocycleCF G φ) (e₁ e₂ : Edge G) :
    φ.toFun (GraphLieAlg.edgeBasis e₁) (GraphLieAlg.edgeBasis e₂) =
      GraphLieAlg.bracket (GraphLieAlg.vertBasis e₁.u) (φ.toFun (GraphLieAlg.vertBasis e₁.v) (GraphLieAlg.edgeBasis e₂)) +
      GraphLieAlg.bracket (φ.toFun (GraphLieAlg.vertBasis e₁.u) (GraphLieAlg.edgeBasis e₂)) (GraphLieAlg.vertBasis e₁.v) := by
  have h0 := hcoc.2 (GraphLieAlg.vertBasis e₁.u) (GraphLieAlg.vertBasis e₁.v) (GraphLieAlg.edgeBasis e₂)
  unfold d2CE at h0
  rw [hw.1 e₁.u e₁.v, GraphLieAlg.bracket_zero_left, GraphLieAlg.bracket_edgeBasis_right,
      GraphLieAlg.bracket_edgeBasis_right, φ.map_zero_right, φ.map_zero_left,
      GraphLieAlg.bracket_vertBasis_edge e₁] at h0
  ext i
  · rw [hw.2.2.2 e₁ e₂ i]
    simp [GraphLieAlg.add_vert, GraphLieAlg.bracket_vert, CommField.add_zero]
  · have hi := congrArg (fun v => v.edge i) h0
    simp only [GraphLieAlg.add_edge, GraphLieAlg.sub_edge, GraphLieAlg.zero_edge,
      CommField.sub_zero, CommField.zero_add, CommField.zero_sub] at hi
    exact (CommField.eq_of_sub_eq_zero (by rw [CommField.sub_eq_add_neg]; exact hi)).symm

/-- **Theorem 4c(iii)**: Vertex-triple identity for alternating weight-`-2` Lie 2-cocycles:
`φ(v_u, [v_v, v_w]) + φ([v_u, v_w], v_v) - φ([v_u, v_v], v_w) = 0`. -/
theorem weightNegTwo_triple_vertex {φ : BilinMap G K}
    (hw : IsWeightNegTwoBilin φ) (hcoc : IsLie2CocycleCF G φ) (u v w : Fin n) :
    φ.toFun (GraphLieAlg.vertBasis u) (GraphLieAlg.bracket (GraphLieAlg.vertBasis v) (GraphLieAlg.vertBasis w)) +
    φ.toFun (GraphLieAlg.bracket (GraphLieAlg.vertBasis u) (GraphLieAlg.vertBasis w)) (GraphLieAlg.vertBasis v) -
    φ.toFun (GraphLieAlg.bracket (GraphLieAlg.vertBasis u) (GraphLieAlg.vertBasis v)) (GraphLieAlg.vertBasis w) = 0 := by
  have h0 := hcoc.2 (GraphLieAlg.vertBasis u) (GraphLieAlg.vertBasis v) (GraphLieAlg.vertBasis w)
  unfold d2CE at h0
  rw [hw.1 v w, hw.1 u w, hw.1 u v,
      GraphLieAlg.bracket_zero_right, GraphLieAlg.bracket_zero_left, GraphLieAlg.bracket_zero_left] at h0
  ext i
  · have hi := congrArg (fun val => val.vert i) h0
    simp only [GraphLieAlg.add_vert, GraphLieAlg.sub_vert, GraphLieAlg.zero_vert,
      CommField.add_zero, CommField.sub_self, CommField.zero_add] at hi
    exact hi
  · have he := congrArg (fun val => val.edge i) h0
    simp only [GraphLieAlg.add_edge, GraphLieAlg.sub_edge, GraphLieAlg.zero_edge,
      CommField.add_zero, CommField.sub_self, CommField.zero_add] at he
    exact he

/-- **Theorem 4d (Characteristic-Free Weight-`-2` Rigidity for Antichain Graphs)**:
Over **any field `K`** (including `char(K) = 2`), if `(V, ≼_G)` is an antichain, then
every alternating weight-`-2` Lie 2-cocycle of `n_G` is identically zero
(`H^2_{CE, -2}(n_G, n_G) = 0`). The no-isolated-edge property follows automatically from
the antichain hypothesis (`SimpleGraph.hasNoIsolatedEdge_of_vicinalAntichain`). -/
theorem weightNegTwo_vanishing_of_antichain {φ : BilinMap G K}
    (hant : G.IsVicinalAntichain)
    (hw : IsWeightNegTwoBilin φ) (hcoc : IsLie2CocycleCF G φ) :
    φ = BilinMap.zero := by
  have hnoisoE : G.HasNoIsolatedEdge := G.hasNoIsolatedEdge_of_vicinalAntichain hant
  have hinc : ∀ e : Edge G, InVicinalInc G (negTwoMatA φ e) := weightNegTwo_inVicinalInc hw hcoc
  -- Step 1: Every A_e is diagonal: negTwoMatA φ e w u = 0 for w ≠ u.
  have hdiag : ∀ e : Edge G, ∀ w u : Fin n, w ≠ u → negTwoMatA φ e w u = 0 := by
    intro e w u hne
    exact hinc e w u (fun hle => hne (hant w u hle))
  -- Step 2: For any edge e and any vertex w ∉ {e.u, e.v}, negTwoMatA φ e w w = 0!
  have hother : ∀ e : Edge G, ∀ w : Fin n, w ≠ e.u → w ≠ e.v → negTwoMatA φ e w w = 0 := by
    intro e w hwu hwv
    have htri := congrArg (fun val => val.vert w) (weightNegTwo_triple_vertex hw hcoc e.u e.v w)
    simp only [GraphLieAlg.add_vert, GraphLieAlg.sub_vert, GraphLieAlg.zero_vert,
      GraphLieAlg.bracket_vertBasis_edge e] at htri
    -- Term 1: φ(v_{e.u}, [v_{e.v}, v_w])_w = 0 because w ≠ e.u and every A_{e'} is diagonal!
    have ht1 : (φ.toFun (GraphLieAlg.vertBasis e.u)
        (GraphLieAlg.bracket (GraphLieAlg.vertBasis e.v) (GraphLieAlg.vertBasis w))).vert w = 0 := by
      by_cases hadj : G.adj e.v w
      · rcases SimpleGraph.fin_lt_or_gt (G.ne_of_adj hadj) with hlt | hgt
        · rw [GraphLieAlg.bracket_vertBasis_of_lt_adj hlt hadj]
          exact hdiag ⟨(e.v, w), ⟨hlt, hadj⟩⟩ w e.u hwu
        · rw [GraphLieAlg.bracket_antisymm (GraphLieAlg.vertBasis e.v) (GraphLieAlg.vertBasis w),
              GraphLieAlg.bracket_vertBasis_of_lt_adj hgt (G.symm hadj), φ.map_neg_right,
              GraphLieAlg.neg_vert]
          change -(negTwoMatA φ ⟨(w, e.v), ⟨hgt, G.symm hadj⟩⟩ w e.u) = 0
          rw [hdiag ⟨(w, e.v), ⟨hgt, G.symm hadj⟩⟩ w e.u hwu, CommField.neg_zero]
      · rw [GraphLieAlg.bracket_vertBasis_of_not_adj hadj, φ.map_zero_right]; rfl
    -- Term 2: φ([v_{e.u}, v_w], v_{e.v})_w = 0 because w ≠ e.v and every A_{e'} is diagonal!
    have ht2 : (φ.toFun (GraphLieAlg.bracket (GraphLieAlg.vertBasis e.u) (GraphLieAlg.vertBasis w))
        (GraphLieAlg.vertBasis e.v)).vert w = 0 := by
      by_cases hadj : G.adj e.u w
      · rcases SimpleGraph.fin_lt_or_gt (G.ne_of_adj hadj) with hlt | hgt
        · rw [GraphLieAlg.bracket_vertBasis_of_lt_adj hlt hadj, isAltBilinCF_skew hcoc.1,
              GraphLieAlg.neg_vert]
          change -(negTwoMatA φ ⟨(e.u, w), ⟨hlt, hadj⟩⟩ w e.v) = 0
          rw [hdiag ⟨(e.u, w), ⟨hlt, hadj⟩⟩ w e.v hwv, CommField.neg_zero]
        · rw [GraphLieAlg.bracket_antisymm (GraphLieAlg.vertBasis e.u) (GraphLieAlg.vertBasis w),
              GraphLieAlg.bracket_vertBasis_of_lt_adj hgt (G.symm hadj), φ.map_neg_left,
              isAltBilinCF_skew hcoc.1, GraphLieAlg.neg_neg]
          exact hdiag ⟨(w, e.u), ⟨hgt, G.symm hadj⟩⟩ w e.v hwv
      · rw [GraphLieAlg.bracket_vertBasis_of_not_adj hadj, φ.map_zero_left]; rfl
    rw [ht1, ht2, CommField.add_zero, CommField.zero_sub,
        isAltBilinCF_skew hcoc.1, GraphLieAlg.neg_vert, CommField.neg_neg] at htri
    exact htri
  -- Step 3: For every edge e, φ(e, e) = 0 forces negTwoMatA φ e e.u e.u + negTwoMatA φ e e.v e.v = 0!
  have hsum_end : ∀ e : Edge G, negTwoMatA φ e e.u e.u + negTwoMatA φ e e.v e.v = 0 := by
    intro e
    have h0 := weightNegTwo_edge_edge_eq hw hcoc e e
    rw [hcoc.1 (GraphLieAlg.edgeBasis e)] at h0
    have he := congrArg (fun val => val.edge e) h0.symm
    simp only [GraphLieAlg.add_edge, GraphLieAlg.zero_edge] at he
    rw [GraphLieAlg.bracket_antisymm (GraphLieAlg.vertBasis e.u), GraphLieAlg.neg_edge,
        GraphLieAlg.bracket_vertBasis_edge_v _ e, CommField.neg_neg,
        GraphLieAlg.bracket_vertBasis_edge_u _ e, CommField.add_comm] at he
    exact he
  -- Step 4: Since G has no isolated edges, pick an adjacent edge e' ≠ e sharing an endpoint with e!
  -- First prove negTwoMatA φ e e.u e.u = 0 for every edge e:
  have hdiag_u : ∀ e : Edge G, negTwoMatA φ e e.u e.u = 0 := by
    intro e
    have hkill_edge : ∀ e' : Edge G, e' ≠ e → negTwoMatA φ e e'.u e'.u + negTwoMatA φ e e'.v e'.v = 0 := by
      intro e' hne_e
      have hskew : φ.toFun (GraphLieAlg.edgeBasis e') (GraphLieAlg.edgeBasis e) +
          φ.toFun (GraphLieAlg.edgeBasis e) (GraphLieAlg.edgeBasis e') = 0 := by
        rw [isAltBilinCF_skew hcoc.1 (GraphLieAlg.edgeBasis e) (GraphLieAlg.edgeBasis e')]
        ext i <;> exact CommField.add_neg_cancel _
      have h1 := weightNegTwo_edge_edge_eq hw hcoc e' e
      have h2 := weightNegTwo_edge_edge_eq hw hcoc e e'
      have h2_e' : (φ.toFun (GraphLieAlg.edgeBasis e) (GraphLieAlg.edgeBasis e')).edge e' = 0 := by
        rw [h2]
        simp only [GraphLieAlg.add_edge, GraphLieAlg.bracket_edge, GraphLieAlg.vertBasis]
        have ha : kronecker e.u e'.u * negTwoMatA φ e' e'.v e.v = 0 := by
          by_cases h : e'.v = e.v
          · have hne2 : e.u ≠ e'.u := fun hu => hne_e (Subtype.ext (Prod.ext hu.symm h))
            simp [kronecker, hne2, CommField.zero_mul]
          · rw [hdiag e' e'.v e.v h, CommField.mul_zero]
        have hb : kronecker e.u e'.v * negTwoMatA φ e' e'.u e.v = 0 := by
          by_cases h : e'.u = e.v
          · have hlt1 : e.u < e.v := e.lt
            have hlt2 : e'.u < e'.v := e'.lt
            have hne2 : e.u ≠ e'.v := fun hu => Nat.lt_asymm hlt1 (h ▸ hu ▸ hlt2)
            simp [kronecker, hne2, CommField.zero_mul]
          · rw [hdiag e' e'.u e.v h, CommField.mul_zero]
        have hc : negTwoMatA φ e' e'.u e.u * kronecker e.v e'.v = 0 := by
          by_cases h : e'.u = e.u
          · have hne2 : e.v ≠ e'.v := fun hv => hne_e (Subtype.ext (Prod.ext h hv.symm))
            simp [kronecker, hne2, CommField.mul_zero]
          · rw [hdiag e' e'.u e.u h, CommField.zero_mul]
        have hd : negTwoMatA φ e' e'.v e.u * kronecker e.v e'.u = 0 := by
          by_cases h : e'.v = e.u
          · have hlt1 : e.u < e.v := e.lt
            have hlt2 : e'.u < e'.v := e'.lt
            have hne2 : e.v ≠ e'.u := fun hv => Nat.lt_asymm hlt2 (h ▸ hv ▸ hlt1)
            simp [kronecker, hne2, CommField.mul_zero]
          · rw [hdiag e' e'.v e.u h, CommField.zero_mul]
        change (kronecker e.u e'.u * negTwoMatA φ e' e'.v e.v - kronecker e.u e'.v * negTwoMatA φ e' e'.u e.v) +
               (negTwoMatA φ e' e'.u e.u * kronecker e.v e'.v - negTwoMatA φ e' e'.v e.u * kronecker e.v e'.u) = 0
        rw [ha, hb, hc, hd, CommField.sub_self, CommField.add_zero]
      have h1_e' : (φ.toFun (GraphLieAlg.edgeBasis e') (GraphLieAlg.edgeBasis e)).edge e' =
          negTwoMatA φ e e'.u e'.u + negTwoMatA φ e e'.v e'.v := by
        rw [h1]
        simp only [GraphLieAlg.add_edge]
        rw [GraphLieAlg.bracket_antisymm (GraphLieAlg.vertBasis e'.u), GraphLieAlg.neg_edge,
            GraphLieAlg.bracket_vertBasis_edge_v _ e', CommField.neg_neg,
            GraphLieAlg.bracket_vertBasis_edge_u _ e', CommField.add_comm]
        rfl
      have hsum0 := congrArg (fun val => val.edge e') hskew
      simp only [GraphLieAlg.add_edge, GraphLieAlg.zero_edge] at hsum0
      rw [h1_e', h2_e', CommField.add_zero] at hsum0
      exact hsum0
    rcases hnoisoE e.u e.v e.adj with ⟨x, hxv, hux⟩ | ⟨y, hyu, hvy⟩
    · have hx0 : negTwoMatA φ e x x = 0 := hother e x (G.ne_of_adj hux).symm hxv
      rcases SimpleGraph.fin_lt_or_gt (G.ne_of_adj hux) with hlt | hgt
      · let e' : Edge G := ⟨(e.u, x), ⟨hlt, hux⟩⟩
        have hne_e : e' ≠ e := fun heq => hxv (congrArg Edge.v heq)
        have hsum0 := hkill_edge e' hne_e
        dsimp only [e', Edge.u, Edge.v] at hsum0
        rw [hx0, CommField.add_zero] at hsum0; exact hsum0
      · let e' : Edge G := ⟨(x, e.u), ⟨hgt, G.symm hux⟩⟩
        have hne_e : e' ≠ e := fun heq => e.ne (congrArg Edge.v heq)
        have hsum0 := hkill_edge e' hne_e
        dsimp only [e', Edge.u, Edge.v] at hsum0
        rw [hx0, CommField.zero_add] at hsum0; exact hsum0
    · have hy0 : negTwoMatA φ e y y = 0 := hother e y hyu (G.ne_of_adj hvy).symm
      have hv0 : negTwoMatA φ e e.v e.v = 0 := by
        rcases SimpleGraph.fin_lt_or_gt (G.ne_of_adj hvy) with hlt | hgt
        · let e' : Edge G := ⟨(e.v, y), ⟨hlt, hvy⟩⟩
          have hne_e : e' ≠ e := fun heq => e.ne (congrArg Edge.u heq).symm
          have hsum0 := hkill_edge e' hne_e
          dsimp only [e', Edge.u, Edge.v] at hsum0
          rw [hy0, CommField.add_zero] at hsum0; exact hsum0
        · let e' : Edge G := ⟨(y, e.v), ⟨hgt, G.symm hvy⟩⟩
          have hne_e : e' ≠ e := fun heq => hyu (congrArg Edge.u heq)
          have hsum0 := hkill_edge e' hne_e
          dsimp only [e', Edge.u, Edge.v] at hsum0
          rw [hy0, CommField.zero_add] at hsum0; exact hsum0
      have hs := hsum_end e
      rw [hv0, CommField.add_zero] at hs
      exact hs
  have hdiag_all : ∀ e : Edge G, ∀ u : Fin n, negTwoMatA φ e u u = 0 := by
    intro e u
    by_cases huu : u = e.u
    · subst huu; exact hdiag_u e
    · by_cases huv : u = e.v
      · subst huv
        have hs := hsum_end e
        rw [hdiag_u e, CommField.zero_add] at hs
        exact hs
      · exact hother e u huu huv
  -- Step 5: All A_e = 0, so φ(V, E) = φ(E, V) = φ(E, E) = 0, hence φ = 0!
  have hVE : ∀ u : Fin n, ∀ e : Edge G, φ.toFun (GraphLieAlg.vertBasis u) (GraphLieAlg.edgeBasis e) = 0 := by
    intro u e
    ext w
    · by_cases hwu : w = u
      · subst hwu; exact hdiag_all e w
      · exact hdiag e w u hwu
    · exact hw.2.1 u e w
  apply BilinMap.ext_basis
  · intro u v; exact hw.1 u v
  · intro u e; exact hVE u e
  · intro e v; rw [isAltBilinCF_skew hcoc.1, hVE v e, GraphLieAlg.neg_zero]; rfl
  · intro e₁ e₂
    rw [weightNegTwo_edge_edge_eq hw hcoc e₁ e₂, hVE e₁.v e₂, hVE e₁.u e₂,
        GraphLieAlg.bracket_zero_right, GraphLieAlg.bracket_zero_left, GraphLieAlg.add_zero]
    rfl

/-- **Corollary 4e (Girth ≥ 5 Weight-`-2` and Weight-`-3` Rigidity, Characteristic-Free)**:
Over **any field `K`** (including `char(K) = 2`), for every graph `G` of girth `≥ 5` and
minimum degree `δ(G) ≥ 2`, every alternating weight-`-2` or weight-`-3` Lie 2-cocycle of
`n_G` is identically zero (`H^2_{CE, -2}(n_G, n_G) = H^2_{CE, -3}(n_G, n_G) = 0`). -/
theorem girth_ge_five_weightNegTwo_vanishing {φ : BilinMap G K}
    (hC3 : G.IsTriangleFree) (hC4 : G.IsC4Free) (hdeg : G.MinDegAtLeastTwo)
    (hw : IsWeightNegTwoBilin φ) (hcoc : IsLie2CocycleCF G φ) :
    φ = BilinMap.zero :=
  weightNegTwo_vanishing_of_antichain
    (G.girth_ge_five_vicinal_antichain hC3 hC4 hdeg)
    hw hcoc

end GradedDeformations

end GraphLeibniz
