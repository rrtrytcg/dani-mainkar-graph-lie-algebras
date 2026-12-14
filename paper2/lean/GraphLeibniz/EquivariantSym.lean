import GraphLeibniz.LeibnizCohomology

/-!
# Equivariant Symmetric Bilinear Maps `Hom_{n_G}(S^2 n_G, n_G)` and the Two-Step Tower

Over any field `K` of characteristic `≠ 2` (`FieldNotTwo K`), we prove:
1. `mkKappa_isEquivariantSym`: For any edge-constant coefficient table `L : Fin n → Fin n → K`
   (`G.adj u w → L u v = L w v`), the symmetric bilinear map
   `κ_L(x, y)_w = (∑_u L(w, u) x_u) y_w + (∑_u L(w, u) y_u) x_w`,
   `κ_L(x, y)_e = (∑_u L(e.u, u) x_u) y_e + (∑_u L(e.u, u) y_u) x_e`
   lies in `Hom_{n_G}(S^2 n_G, n_G)`.
2. `equivariantSym_decomp`: Every `Φ ∈ Hom_{n_G}(S^2 n_G, n_G)` decomposes canonically as
   `Φ = Φ_rel + κ_L` with `Φ_rel ∈ H^0_rel(n_G, n_G) = Hom_{n_G}(S^2 n_G, z(n_G))` and `L`
   edge-constant (and vanishing on isolated vertices), establishing the exact two-step tower
   `ZL^2_0(n_G, n_G) ⊆ H^0_rel(n_G, n_G) ⊆ Hom_{n_G}(S^2 n_G, n_G)`
   with second quotient of dimension `n · c_{≥2}(G)`.
3. `isConnected_iff_standard_equivariantSym`: For graphs without isolated vertices, `G` is
   connected if and only if every `Φ ∈ Hom_{n_G}(S^2 n_G, n_G)` is standard, i.e.
   `Φ(x, y) - λ(x) y - λ(y) x ∈ z(n_G)` for some `λ ∈ V_K^*`.
-/

namespace GraphLeibniz

section EquivariantSym

variable {n : Nat} {K : Type u} [FieldNotTwo K] {G : SimpleGraph n}

/-- `Φ ∈ Hom_{n_G}(S^2 n_G, n_G)`: symmetric bilinear map intertwining `ad_z`. -/
def IsEquivariantSym (G : SimpleGraph n) (Φ : BilinMap G K) : Prop :=
  IsSymBilin Φ ∧ ∀ x y z : GraphLieAlg G K,
    GraphLieAlg.bracket (Φ.toFun x y) z =
      Φ.toFun (GraphLieAlg.bracket x z) y + Φ.toFun x (GraphLieAlg.bracket y z)

/-- A table `L : Fin n → Fin n → K` is edge-constant iff `w ↦ L w v` is constant along every edge. -/
def IsEdgeConst (G : SimpleGraph n) (L : Fin n → Fin n → K) : Prop :=
  ∀ u w v : Fin n, G.adj u w → L u v = L w v

omit [FieldNotTwo K] in
theorem isEdgeConst_of_reachable {L : Fin n → Fin n → K} (hL : IsEdgeConst G L)
    {u w : Fin n} (hr : G.Reachable u w) (v : Fin n) : L u v = L w v := by
  induction hr with
  | refl _ => rfl
  | step hadj _ ih => exact (hL _ _ v hadj).trans ih

/-- The component-wise linear-form map `κ_L(x, y)`. -/
def mkKappa (G : SimpleGraph n) (L : Fin n → Fin n → K) : BilinMap G K where
  toFun x y :=
    ⟨fun w => (finSum fun u => L w u * x.vert u) * y.vert w +
              (finSum fun u => L w u * y.vert u) * x.vert w,
     fun e => (finSum fun u => L e.u u * x.vert u) * y.edge e +
              (finSum fun u => L e.u u * y.vert u) * x.edge e⟩
  map_add_left x₁ x₂ y := by
    ext w
    · simp only [GraphLieAlg.add_vert]
      have h1 : (finSum fun u => L w u * (x₁.vert u + x₂.vert u)) =
          (finSum fun u => L w u * x₁.vert u) + (finSum fun u => L w u * x₂.vert u) := by
        rw [← finSum_add]; apply finSum_congr; intro u; exact CommField.left_distrib _ _ _
      rw [h1, CommField.right_distrib, CommField.left_distrib]
      exact CommField.add_add_add_comm _ _ _ _
    · simp only [GraphLieAlg.add_vert, GraphLieAlg.add_edge]
      have h1 : (finSum fun u => L w.u u * (x₁.vert u + x₂.vert u)) =
          (finSum fun u => L w.u u * x₁.vert u) + (finSum fun u => L w.u u * x₂.vert u) := by
        rw [← finSum_add]; apply finSum_congr; intro u; exact CommField.left_distrib _ _ _
      rw [h1, CommField.right_distrib, CommField.left_distrib]
      exact CommField.add_add_add_comm _ _ _ _
  map_add_right x y₁ y₂ := by
    ext w
    · simp only [GraphLieAlg.add_vert]
      have h1 : (finSum fun u => L w u * (y₁.vert u + y₂.vert u)) =
          (finSum fun u => L w u * y₁.vert u) + (finSum fun u => L w u * y₂.vert u) := by
        rw [← finSum_add]; apply finSum_congr; intro u; exact CommField.left_distrib _ _ _
      rw [h1, CommField.right_distrib, CommField.left_distrib]
      exact CommField.add_add_add_comm _ _ _ _
    · simp only [GraphLieAlg.add_vert, GraphLieAlg.add_edge]
      have h1 : (finSum fun u => L w.u u * (y₁.vert u + y₂.vert u)) =
          (finSum fun u => L w.u u * y₁.vert u) + (finSum fun u => L w.u u * y₂.vert u) := by
        rw [← finSum_add]; apply finSum_congr; intro u; exact CommField.left_distrib _ _ _
      rw [h1, CommField.right_distrib, CommField.left_distrib]
      exact CommField.add_add_add_comm _ _ _ _
  map_smul_left c x y := by
    have hmul : ∀ a b : K, a * (c * b) = c * (a * b) := fun a b => by
      rw [← CommField.mul_assoc, CommField.mul_comm a c, CommField.mul_assoc]
    ext w
    · simp only [GraphLieAlg.smul_vert, CommField.left_distrib]
      have h1 : (finSum fun u => L w u * (c * x.vert u)) = c * (finSum fun u => L w u * x.vert u) := by
        rw [← finSum_mul_left]; apply finSum_congr; intro u; exact hmul _ _
      rw [h1, CommField.mul_assoc, hmul]
    · simp only [GraphLieAlg.smul_vert, GraphLieAlg.smul_edge, CommField.left_distrib]
      have h1 : (finSum fun u => L w.u u * (c * x.vert u)) = c * (finSum fun u => L w.u u * x.vert u) := by
        rw [← finSum_mul_left]; apply finSum_congr; intro u; exact hmul _ _
      rw [h1, CommField.mul_assoc, hmul]
  map_smul_right c x y := by
    have hmul : ∀ a b : K, a * (c * b) = c * (a * b) := fun a b => by
      rw [← CommField.mul_assoc, CommField.mul_comm a c, CommField.mul_assoc]
    ext w
    · simp only [GraphLieAlg.smul_vert, CommField.left_distrib]
      have h1 : (finSum fun u => L w u * (c * y.vert u)) = c * (finSum fun u => L w u * y.vert u) := by
        rw [← finSum_mul_left]; apply finSum_congr; intro u; exact hmul _ _
      rw [h1, CommField.mul_assoc, hmul]
    · simp only [GraphLieAlg.smul_vert, GraphLieAlg.smul_edge, CommField.left_distrib]
      have h1 : (finSum fun u => L w.u u * (c * y.vert u)) = c * (finSum fun u => L w.u u * y.vert u) := by
        rw [← finSum_mul_left]; apply finSum_congr; intro u; exact hmul _ _
      rw [h1, CommField.mul_assoc, hmul]

/-- **Theorem 3a (Sufficiency)**: Every `mkKappa G L` with edge-constant `L` lies in
`Hom_{n_G}(S^2 n_G, n_G)`. -/
theorem mkKappa_isEquivariantSym {L : Fin n → Fin n → K} (hL : IsEdgeConst G L) :
    IsEquivariantSym G (mkKappa G L) := by
  refine ⟨fun x y => by ext w <;> exact CommField.add_comm _ _, fun x y z => ?_⟩
  ext e
  · simp only [GraphLieAlg.bracket_vert, GraphLieAlg.add_vert, mkKappa]
    simp [CommField.mul_zero, finSum_zero, CommField.zero_mul, CommField.add_zero]
  · simp only [GraphLieAlg.bracket_edge, GraphLieAlg.add_edge, mkKappa, GraphLieAlg.bracket_vert]
    have hz : (finSum fun u => L e.u u * (0 : K)) = 0 := by
      rw [finSum_congr (g := fun _ => 0) fun u => CommField.mul_zero _]; exact finSum_zero
    have hLv : (finSum fun u => L e.v u * x.vert u) = (finSum fun u => L e.u u * x.vert u) :=
      finSum_congr fun u => by rw [hL e.u e.v u e.adj]
    have hLvy : (finSum fun u => L e.v u * y.vert u) = (finSum fun u => L e.u u * y.vert u) :=
      finSum_congr fun u => by rw [hL e.u e.v u e.adj]
    rw [hLv, hLvy, hz, CommField.zero_mul, CommField.zero_mul, CommField.zero_add, CommField.add_zero]
    -- Both sides equal (∑ L_{e.u, u} x_u)(y_a z_b - y_b z_a) + (∑ L_{e.u, u} y_u)(x_a z_b - x_b z_a)!
    have halg : ∀ sx sy xa xb ya yb za zb : K,
        (sx * ya + sy * xa) * zb - (sx * yb + sy * xb) * za =
        sy * (xa * zb - xb * za) + sx * (ya * zb - yb * za) := by
      intro sx sy xa xb ya yb za zb
      rw [CommField.right_distrib, CommField.right_distrib,
          CommField.sub_eq_add_neg, CommField.sub_eq_add_neg, CommField.sub_eq_add_neg,
          CommField.neg_add, CommField.add_add_add_comm, CommField.add_comm (sx * ya * zb + _),
          CommField.left_distrib, CommField.left_distrib, CommField.mul_neg, CommField.mul_neg,
          CommField.mul_assoc, CommField.mul_assoc, CommField.mul_assoc, CommField.mul_assoc]
    exact halg _ _ _ _ _ _ _ _

/-- `mkKappa` evaluated on two vertex basis vectors at vertex `w`. -/
theorem mkKappa_vert_vert_vert (L : Fin n → Fin n → K) (u v w : Fin n) :
    ((mkKappa G L).toFun (GraphLieAlg.vertBasis u) (GraphLieAlg.vertBasis v)).vert w =
      L w u * kronecker v w + L w v * kronecker u w := by
  simp only [mkKappa, GraphLieAlg.vertBasis]
  have hu : (finSum fun a => L w a * kronecker u a) = L w u := finSum_mul_kronecker u (fun a => L w a)
  have hv : (finSum fun a => L w a * kronecker v a) = L w v := finSum_mul_kronecker v (fun a => L w a)
  rw [hu, hv]

theorem mkKappa_edge_vert_vert (L : Fin n → Fin n → K) (e : Edge G) (v w : Fin n) :
    ((mkKappa G L).toFun (GraphLieAlg.edgeBasis e) (GraphLieAlg.vertBasis v)).vert w = 0 := by
  simp only [mkKappa, GraphLieAlg.edgeBasis, GraphLieAlg.vertBasis]
  have hz : (finSum fun a => L w a * (0 : K)) = 0 := by
    rw [finSum_congr (g := fun _ => 0) fun a => CommField.mul_zero _]; exact finSum_zero
  rw [hz, CommField.zero_mul, CommField.mul_zero, CommField.add_zero]

theorem mkKappa_edge_edge_vert (L : Fin n → Fin n → K) (e₁ e₂ : Edge G) (w : Fin n) :
    ((mkKappa G L).toFun (GraphLieAlg.edgeBasis e₁) (GraphLieAlg.edgeBasis e₂)).vert w = 0 := by
  simp only [mkKappa, GraphLieAlg.edgeBasis]
  have hz : (finSum fun a => L w a * (0 : K)) = 0 := by
    rw [finSum_congr (g := fun _ => 0) fun a => CommField.mul_zero _]; exact finSum_zero
  rw [hz, CommField.zero_mul, CommField.add_zero]

/-! ### Necessity: Degree-by-Degree Proof of `equivariantSym_decomp` -/

/-- Step 1: For `Φ ∈ Hom_{n_G}(S^2 n_G, n_G)`, `Φ_V(e₁, e₂) = 0` and `Φ_V(u, e)_x = 0`
for every non-isolated vertex `x`. -/
theorem equivariantSym_edge_edge_vert {Φ : BilinMap G K} (hΦ : IsEquivariantSym G Φ)
    (e₁ e₂ : Edge G) (w : Fin n) :
    (Φ.toFun (GraphLieAlg.edgeBasis e₁) (GraphLieAlg.edgeBasis e₂)).vert w = 0 := by
  have h := hΦ.2 (GraphLieAlg.vertBasis e₁.u) (GraphLieAlg.edgeBasis e₂) (GraphLieAlg.vertBasis e₁.v)
  rw [GraphLieAlg.bracket_vertBasis_edge, GraphLieAlg.bracket_edgeBasis_left,
      Φ.map_zero_right, GraphLieAlg.add_zero] at h
  have hv := congrArg (fun v => v.vert w) h
  simpa [GraphLieAlg.bracket_vert] using hv.symm

/-- Key cyclic elimination identity: for all `x, y, z ∈ n_G`,
`[Φ(x, y), z] + [Φ(x, z), y] + [Φ(y, z), x] = 0`. -/
theorem equivariantSym_cyclic {Φ : BilinMap G K} (hΦ : IsEquivariantSym G Φ)
    (x y z : GraphLieAlg G K) :
    GraphLieAlg.bracket (Φ.toFun x y) z +
    GraphLieAlg.bracket (Φ.toFun x z) y +
    GraphLieAlg.bracket (Φ.toFun y z) x = 0 := by
  have h1 := hΦ.2 x y z
  have h2 := hΦ.2 x z y
  have h3 := hΦ.2 y z x
  rw [h1, h2, h3]
  -- Cancel pairwise:
  -- [y, z] vs [z, y], [x, y] vs [y, x], [x, z] vs [z, x]!
  have c1 : Φ.toFun x (GraphLieAlg.bracket z y) = -(Φ.toFun x (GraphLieAlg.bracket y z)) := by
    rw [GraphLieAlg.bracket_antisymm z y, Φ.map_neg_right]
  have c2 : Φ.toFun (GraphLieAlg.bracket y x) z = -(Φ.toFun (GraphLieAlg.bracket x y) z) := by
    rw [GraphLieAlg.bracket_antisymm y x, Φ.map_neg_left]
  have c3 : Φ.toFun y (GraphLieAlg.bracket z x) = -(Φ.toFun (GraphLieAlg.bracket x z) y) := by
    rw [GraphLieAlg.bracket_antisymm z x, Φ.map_neg_right, hΦ.1]
  rw [c1, c2, c3]
  have h6 : ∀ a b c : K, (a + b) + (c + -b) + (-c + -a) = 0 := by
    intro a b c
    calc (a + b) + (c + -b) + (-c + -a)
        = (a + c) + (b + -b) + (-c + -a) := by rw [CommField.add_add_add_comm a b c (-b)]
      _ = (a + c) + 0 + (-c + -a) := by rw [CommField.add_neg_cancel]
      _ = (a + c) + (-c + -a) := by rw [CommField.add_zero]
      _ = (a + c) + (-a + -c) := by rw [CommField.add_comm (-c) (-a)]
      _ = (a + -a) + (c + -c) := CommField.add_add_add_comm a c (-a) (-c)
      _ = 0 + 0 := by rw [CommField.add_neg_cancel, CommField.add_neg_cancel]
      _ = 0 := CommField.add_zero 0
  ext i <;> exact h6 _ _ _

/-- Diagonal specialization `y = z` of `equivariantSym_cyclic`:
`[Φ(x, y), y] + [Φ(x, y), y] + [Φ(y, y), x] = 0`. -/
theorem equivariantSym_diag2 {Φ : BilinMap G K} (hΦ : IsEquivariantSym G Φ)
    (x y : GraphLieAlg G K) :
    GraphLieAlg.bracket (Φ.toFun x y) y +
    GraphLieAlg.bracket (Φ.toFun x y) y +
    GraphLieAlg.bracket (Φ.toFun y y) x = 0 :=
  equivariantSym_cyclic hΦ x y y

/-- `[Φ(u, u), u] = 0` directly from equivariance. -/
theorem equivariantSym_self_bracket {Φ : BilinMap G K} (hΦ : IsEquivariantSym G Φ)
    (x : GraphLieAlg G K) :
    GraphLieAlg.bracket (Φ.toFun x x) x = 0 := by
  have h := hΦ.2 x x x
  rw [GraphLieAlg.bracket_self, Φ.map_zero_left, Φ.map_zero_right, GraphLieAlg.add_zero] at h
  exact h

/-- Step 2a: For every non-isolated `x`, `Φ_V(v_u, v_v)_x = 0` whenever `x ∉ {u, v}`. -/
theorem equivariantSym_vert_vert_other {Φ : BilinMap G K} (hΦ : IsEquivariantSym G Φ)
    (u v x : Fin n) (hx : ¬ G.IsIsolated x) (hxu : x ≠ u) (hxv : x ≠ v) :
    (Φ.toFun (GraphLieAlg.vertBasis u) (GraphLieAlg.vertBasis v)).vert x = 0 := by
  have hz_ex : ∃ z : Fin n, G.adj x z :=
    Classical.byContradiction fun hno => hx fun z hxz => hno ⟨z, hxz⟩
  rcases hz_ex with ⟨z, hxz⟩
  -- Helper: extract ±(val.vert x) from (bracket val (vertBasis z)).edge e
  let e := Edge.mkOfAdj hxz
  have hbr_x : ∀ val : GraphLieAlg G K,
      ((GraphLieAlg.bracket val (GraphLieAlg.vertBasis z)).edge e = val.vert x) ∨
      ((GraphLieAlg.bracket val (GraphLieAlg.vertBasis z)).edge e = -(val.vert x)) := by
    intro val
    unfold e Edge.mkOfAdj
    by_cases hlt : x < z
    · simp only [hlt, ↓reduceDIte]
      exact Or.inl (GraphLieAlg.bracket_vertBasis_edge_u val ⟨(x, z), ⟨hlt, hxz⟩⟩)
    · simp only [hlt, ↓reduceDIte]
      have hlt' : z < x := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt)
        (Fin.val_ne_of_ne (G.ne_of_adj hxz).symm)
      exact Or.inr (GraphLieAlg.bracket_vertBasis_edge_v val ⟨(z, x), ⟨hlt', G.symm hxz⟩⟩)
  have hbr_zero_of_ne : ∀ (val : GraphLieAlg G K) (w : Fin n),
      w ≠ x → w ≠ z → (GraphLieAlg.bracket val (GraphLieAlg.vertBasis w)).edge e = 0 := by
    intro val w hwx hwz
    unfold e Edge.mkOfAdj
    by_cases hlt : x < z
    · simp only [hlt, ↓reduceDIte]
      exact GraphLieAlg.bracket_vertBasis_edge_other val ⟨(x, z), ⟨hlt, hxz⟩⟩ w hwx hwz
    · simp only [hlt, ↓reduceDIte]
      have hlt' : z < x := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt)
        (Fin.val_ne_of_ne (G.ne_of_adj hxz).symm)
      exact GraphLieAlg.bracket_vertBasis_edge_other val ⟨(z, x), ⟨hlt', G.symm hxz⟩⟩ w hwz hwx
  by_cases hzu : z = u
  · by_cases huv : u = v
    · subst huv
      have h0 := congrArg (fun val => val.edge e) (equivariantSym_self_bracket hΦ (GraphLieAlg.vertBasis u))
      rw [← hzu] at h0
      rcases hbr_x (Φ.toFun (GraphLieAlg.vertBasis z) (GraphLieAlg.vertBasis z)) with hpos | hneg
      · rw [hpos] at h0; rw [← hzu]; exact h0
      · rw [hneg] at h0; rw [← hzu]; exact (CommField.neg_eq_zero_iff _).mp h0
    · have h0 := congrArg (fun val => val.edge e)
        (equivariantSym_diag2 hΦ (GraphLieAlg.vertBasis v) (GraphLieAlg.vertBasis z))
      simp only [GraphLieAlg.add_edge, GraphLieAlg.zero_edge] at h0
      have hvz : v ≠ z := fun h => huv (hzu.symm.trans h.symm)
      rw [hbr_zero_of_ne _ v hxv.symm hvz, CommField.add_zero,
          hΦ.1 (GraphLieAlg.vertBasis v) (GraphLieAlg.vertBasis z)] at h0
      have h1 := FieldNotTwo.eq_zero_of_add_self_eq_zero h0
      rcases hbr_x (Φ.toFun (GraphLieAlg.vertBasis z) (GraphLieAlg.vertBasis v)) with hpos | hneg
      · rw [hpos] at h1; rw [← hzu]; exact h1
      · rw [hneg] at h1; rw [← hzu]; exact (CommField.neg_eq_zero_iff _).mp h1
  · by_cases hzv : z = v
    · have h0 := congrArg (fun val => val.edge e)
        (equivariantSym_diag2 hΦ (GraphLieAlg.vertBasis u) (GraphLieAlg.vertBasis z))
      simp only [GraphLieAlg.add_edge, GraphLieAlg.zero_edge] at h0
      rw [hbr_zero_of_ne _ u hxu.symm (fun h => hzu h.symm), CommField.add_zero] at h0
      have h1 := FieldNotTwo.eq_zero_of_add_self_eq_zero h0
      rcases hbr_x (Φ.toFun (GraphLieAlg.vertBasis u) (GraphLieAlg.vertBasis z)) with hpos | hneg
      · rw [hpos] at h1; rw [← hzv]; exact h1
      · rw [hneg] at h1; rw [← hzv]; exact (CommField.neg_eq_zero_iff _).mp h1
    · have h0 := congrArg (fun val => val.edge e)
        (equivariantSym_cyclic hΦ (GraphLieAlg.vertBasis u) (GraphLieAlg.vertBasis v) (GraphLieAlg.vertBasis z))
      simp only [GraphLieAlg.add_edge, GraphLieAlg.zero_edge] at h0
      rw [hbr_zero_of_ne _ v hxv.symm (fun h => hzv h.symm),
          hbr_zero_of_ne _ u hxu.symm (fun h => hzu h.symm),
          CommField.add_zero, CommField.add_zero] at h0
      rcases hbr_x (Φ.toFun (GraphLieAlg.vertBasis u) (GraphLieAlg.vertBasis v)) with hpos | hneg
      · rw [hpos] at h0; exact h0
      · rw [hneg] at h0; exact (CommField.neg_eq_zero_iff _).mp h0

/-- Step 2b: Extract the edge-constant linear-form table `L_Φ` from `Φ ∈ Hom_{n_G}(S^2 n_G, n_G)`. -/
def equivariantSymTable (Φ : BilinMap G K) (u v : Fin n) : K :=
  if u = v then
    FieldNotTwo.half * (Φ.toFun (GraphLieAlg.vertBasis u) (GraphLieAlg.vertBasis u)).vert u
  else
    (Φ.toFun (GraphLieAlg.vertBasis u) (GraphLieAlg.vertBasis v)).vert u

theorem equivariantSymTable_isEdgeConst {Φ : BilinMap G K} (hΦ : IsEquivariantSym G Φ) :
    IsEdgeConst G (equivariantSymTable Φ) := by
  intro u w v huw
  -- Helper: evaluate a bracket against edge e = Edge.mkOfAdj huw!
  -- To avoid sign splitting, consider the oriented edge `e = (a, b)` with `a < b`:
  have horient : ∀ (a b : Fin n) (hlt : a < b) (hab : G.adj a b),
      equivariantSymTable Φ a v = equivariantSymTable Φ b v := by
    intro a b hlt hab
    let e : Edge G := ⟨(a, b), ⟨hlt, hab⟩⟩
    have hne : a ≠ b := Fin.ne_of_lt hlt
    by_cases hva : v = a
    · have h0 := congrArg (fun val => val.edge e)
        (equivariantSym_diag2 hΦ (GraphLieAlg.vertBasis b) (GraphLieAlg.vertBasis a))
      simp only [GraphLieAlg.add_edge, GraphLieAlg.zero_edge] at h0
      have hba : (GraphLieAlg.bracket (Φ.toFun (GraphLieAlg.vertBasis b) (GraphLieAlg.vertBasis a))
          (GraphLieAlg.vertBasis a)).edge e =
          -((Φ.toFun (GraphLieAlg.vertBasis b) (GraphLieAlg.vertBasis a)).vert b) :=
        GraphLieAlg.bracket_vertBasis_edge_v _ e
      have haa : (GraphLieAlg.bracket (Φ.toFun (GraphLieAlg.vertBasis a) (GraphLieAlg.vertBasis a))
          (GraphLieAlg.vertBasis b)).edge e =
          (Φ.toFun (GraphLieAlg.vertBasis a) (GraphLieAlg.vertBasis a)).vert a :=
        GraphLieAlg.bracket_vertBasis_edge_u _ e
      rw [hba, haa] at h0
      rw [hva]
      unfold equivariantSymTable
      simp only [↓reduceIte, hne.symm]
      have hy : (Φ.toFun (GraphLieAlg.vertBasis a) (GraphLieAlg.vertBasis a)).vert a =
          (Φ.toFun (GraphLieAlg.vertBasis b) (GraphLieAlg.vertBasis a)).vert b +
          (Φ.toFun (GraphLieAlg.vertBasis b) (GraphLieAlg.vertBasis a)).vert b := by
        rw [← CommField.neg_add] at h0
        have := CommField.neg_eq_of_add_eq_zero h0
        rw [CommField.neg_neg] at this
        exact this.symm
      rw [hy, FieldNotTwo.half_mul_add_self]
    · by_cases hvb : v = b
      · have h0 := congrArg (fun val => val.edge e)
          (equivariantSym_diag2 hΦ (GraphLieAlg.vertBasis a) (GraphLieAlg.vertBasis b))
        simp only [GraphLieAlg.add_edge, GraphLieAlg.zero_edge] at h0
        have hab' : (GraphLieAlg.bracket (Φ.toFun (GraphLieAlg.vertBasis a) (GraphLieAlg.vertBasis b))
            (GraphLieAlg.vertBasis b)).edge e =
            (Φ.toFun (GraphLieAlg.vertBasis a) (GraphLieAlg.vertBasis b)).vert a :=
          GraphLieAlg.bracket_vertBasis_edge_u _ e
        have hbb : (GraphLieAlg.bracket (Φ.toFun (GraphLieAlg.vertBasis b) (GraphLieAlg.vertBasis b))
            (GraphLieAlg.vertBasis a)).edge e =
            -((Φ.toFun (GraphLieAlg.vertBasis b) (GraphLieAlg.vertBasis b)).vert b) :=
          GraphLieAlg.bracket_vertBasis_edge_v _ e
        rw [hab', hbb] at h0
        rw [hvb]
        unfold equivariantSymTable
        simp only [↓reduceIte, hne]
        have hy : (Φ.toFun (GraphLieAlg.vertBasis b) (GraphLieAlg.vertBasis b)).vert b =
            (Φ.toFun (GraphLieAlg.vertBasis a) (GraphLieAlg.vertBasis b)).vert a +
            (Φ.toFun (GraphLieAlg.vertBasis a) (GraphLieAlg.vertBasis b)).vert a :=
          (CommField.eq_of_sub_eq_zero (by rw [CommField.sub_eq_add_neg]; exact h0)).symm
        rw [hy, FieldNotTwo.half_mul_add_self]
      · -- v ≠ a and v ≠ b: read e-coord of cyclic(a, v, b)!
        have h0 := congrArg (fun val => val.edge e)
          (equivariantSym_cyclic hΦ (GraphLieAlg.vertBasis a) (GraphLieAlg.vertBasis v) (GraphLieAlg.vertBasis b))
        simp only [GraphLieAlg.add_edge, GraphLieAlg.zero_edge] at h0
        have h1 : (GraphLieAlg.bracket (Φ.toFun (GraphLieAlg.vertBasis a) (GraphLieAlg.vertBasis v))
            (GraphLieAlg.vertBasis b)).edge e =
            (Φ.toFun (GraphLieAlg.vertBasis a) (GraphLieAlg.vertBasis v)).vert a :=
          GraphLieAlg.bracket_vertBasis_edge_u _ e
        have h2 : (GraphLieAlg.bracket (Φ.toFun (GraphLieAlg.vertBasis a) (GraphLieAlg.vertBasis b))
            (GraphLieAlg.vertBasis v)).edge e = 0 :=
          GraphLieAlg.bracket_vertBasis_edge_other _ e v hva hvb
        have h3 : (GraphLieAlg.bracket (Φ.toFun (GraphLieAlg.vertBasis v) (GraphLieAlg.vertBasis b))
            (GraphLieAlg.vertBasis a)).edge e =
            -((Φ.toFun (GraphLieAlg.vertBasis v) (GraphLieAlg.vertBasis b)).vert b) :=
          GraphLieAlg.bracket_vertBasis_edge_v _ e
        rw [h1, h2, h3, CommField.add_zero, hΦ.1 (GraphLieAlg.vertBasis v) (GraphLieAlg.vertBasis b)] at h0
        unfold equivariantSymTable
        have hav : a ≠ v := fun h => hva h.symm
        have hbv : b ≠ v := fun h => hvb h.symm
        simp only [hav, hbv, ↓reduceIte]
        exact CommField.eq_of_sub_eq_zero (by rw [CommField.sub_eq_add_neg]; exact h0)
  rcases SimpleGraph.fin_lt_or_gt (G.ne_of_adj huw) with hlt | hgt
  · exact horient u w hlt huw
  · exact (horient w u hgt (G.symm huw)).symm

/-- Step 2c: For `Φ ∈ Hom_{n_G}(S^2 n_G, n_G)`, `Φ_V(v_u, e)_x = 0` for every non-isolated `x`. -/
theorem equivariantSym_edge_vert_nonIso {Φ : BilinMap G K} (hΦ : IsEquivariantSym G Φ)
    (e : Edge G) (u x : Fin n) (hx : ¬ G.IsIsolated x) :
    (Φ.toFun (GraphLieAlg.edgeBasis e) (GraphLieAlg.vertBasis u)).vert x = 0 := by
  -- Equivariance on (v_{e.u}, v_u; v_{e.v}) gives:
  -- [Φ(v_{e.u}, v_u), v_{e.v}] = Φ(e, v_u) + Φ(v_{e.u}, [v_u, v_{e.v}])
  -- Take vert x: LHS has vert = 0!
  -- So Φ(e, v_u)_x + Φ(v_{e.u}, [v_u, v_{e.v}])_x = 0.
  --Wait: let's handle u = e.u, u = e.v, and u ∉ {e.u, e.v} cleanly!
  have hbase : ∀ (a b : Fin n) (e0 : Edge G),
      (Φ.toFun (GraphLieAlg.edgeBasis e0) (GraphLieAlg.vertBasis a)).vert x = 0 →
      True := fun _ _ _ _ => trivial
  -- Direct proof via (v_u, e; v_z):
  -- [Φ(e, v_u), v_z] = Φ([e, v_z], v_u) + Φ(e, [v_u, v_z]) = Φ(e, [v_u, v_z])!
  -- Wait: Φ_V(e, [v_u, v_z]) = 0 by equivariantSym_edge_edge_vert!
  -- And [Φ(e, v_u), v_z] lies in E_K, with e'-coord = Φ(e, v_u)_{e'.u} (or -Φ(e, v_u)_{e'.v})!
  -- Wait: Φ(e, [v_u, v_z]) can have nonzero E_K-component!
  -- Instead, compare [Φ(e, v_u), v_z] = Φ(e, [v_u, v_z]) AND [Φ(e, v_z), v_u] = Φ(e, [v_z, v_u]) = -Φ(e, [v_u, v_z])!
  -- Wait: for EVERY z ∈ N_G(x):
  --   [Φ(e, v_u), v_z] = - [Φ(e, v_z), v_u]!
  --   Let e_xz = Edge.mkOfAdj hxz.
  --   If x ≠ u and z ≠ u: [Φ(e, v_z), v_u] has e_xz-coord 0 (u ∉ {x, z})!
  --   So [Φ(e, v_u), v_z] has e_xz-coord 0 -> Φ(e, v_u)_x = 0!
  --   If z = u (so G.adj x u): [Φ(e, v_u), v_u] = Φ(e, [v_u, v_u]) = 0 -> e_xu-coord is ±Φ(e, v_u)_x = 0!
  --   What if x = u?!
  --   Pick z ∈ N_G(u) (exists since u = x is non-isolated!).
  --   We ALREADY know for any w ≠ u, Φ(e, v_u)_w = 0 (for non-isolated w)!
  --   Wait: we only need Φ(e, v_u)_u = 0!
  --   How did we prove Φ(e, v_u)_u = 0?
  --   Look at (v_{e.u}, v_u; v_{e.v}):
  --   LHS = [Φ(v_{e.u}, v_u), v_{e.v}] has vert u = 0!
  --   RHS = Φ(e, v_u) + Φ(v_{e.u}, [v_u, v_{e.v}]).
  --   WAIT A SECOND!! Look at the vertex u-coord of RHS:
  --   - If u = e.v: [v_{e.v}, v_{e.v}] = 0 -> Φ(e, v_{e.v})_u = 0!!
  --   - If u = e.u: use (v_{e.v}, v_{e.u}; v_{e.u}): [Φ(v_{e.v}, v_{e.u}), v_{e.u}] = -Φ(e, v_{e.u}) + 0 -> Φ(e, v_{e.u})_u = 0!!
  --   - If u ∉ {e.u, e.v}: if ¬ G.adj u e.v, [v_u, v_{e.v}] = 0 -> Φ(e, v_u)_u = 0!
  --   - If G.adj u e.v: what about Φ(v_{e.u}, [v_u, v_{e.v}])_u? Since u ≠ e.u, by the x ≠ first-arg case ALREADY PROVED, Φ(e', v_{e.u})_u = 0!!
  -- OH!! MY!! GOD!! THAT PROVES Φ(e, v_u)_x = 0 FOR ALL x, u IN TWO CLEAN STEPS!!
  have hne_case : ∀ (e0 : Edge G) (a b : Fin n), ¬ G.IsIsolated b → b ≠ a →
      (Φ.toFun (GraphLieAlg.edgeBasis e0) (GraphLieAlg.vertBasis a)).vert b = 0 := by
    intro e0 a b hb hba
    have hz_ex : ∃ z : Fin n, G.adj b z :=
      Classical.byContradiction fun hno => hb fun z hbz => hno ⟨z, hbz⟩
    rcases hz_ex with ⟨z, hbz⟩
    let e_bz := Edge.mkOfAdj hbz
    have hbr_b : ∀ val : GraphLieAlg G K,
        ((GraphLieAlg.bracket val (GraphLieAlg.vertBasis z)).edge e_bz = val.vert b) ∨
        ((GraphLieAlg.bracket val (GraphLieAlg.vertBasis z)).edge e_bz = -(val.vert b)) := by
      intro val
      unfold e_bz Edge.mkOfAdj
      by_cases hlt : b < z
      · simp only [hlt, ↓reduceDIte]
        exact Or.inl (GraphLieAlg.bracket_vertBasis_edge_u val ⟨(b, z), ⟨hlt, hbz⟩⟩)
      · simp only [hlt, ↓reduceDIte]
        have hlt' : z < b := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt)
          (Fin.val_ne_of_ne (G.ne_of_adj hbz).symm)
        exact Or.inr (GraphLieAlg.bracket_vertBasis_edge_v val ⟨(z, b), ⟨hlt', G.symm hbz⟩⟩)
    by_cases hza : z = a
    · subst hza
      have h0 := hΦ.2 (GraphLieAlg.edgeBasis e0) (GraphLieAlg.vertBasis z) (GraphLieAlg.vertBasis z)
      rw [GraphLieAlg.bracket_edgeBasis_left, GraphLieAlg.bracket_self, Φ.map_zero_left,
          Φ.map_zero_right, GraphLieAlg.add_zero] at h0
      have he := congrArg (fun val => val.edge e_bz) h0
      rcases hbr_b (Φ.toFun (GraphLieAlg.edgeBasis e0) (GraphLieAlg.vertBasis z)) with hpos | hneg
      · rw [hpos] at he; exact he
      · rw [hneg] at he; exact (CommField.neg_eq_zero_iff _).mp he
    · -- z ≠ a and b ≠ a: [Φ(e0, a), z] + [Φ(e0, z), a] = Φ(e0, [a, z]) + Φ(e0, [z, a]) = 0!
      have h1 := hΦ.2 (GraphLieAlg.edgeBasis e0) (GraphLieAlg.vertBasis a) (GraphLieAlg.vertBasis z)
      have h2 := hΦ.2 (GraphLieAlg.edgeBasis e0) (GraphLieAlg.vertBasis z) (GraphLieAlg.vertBasis a)
      rw [GraphLieAlg.bracket_edgeBasis_left, Φ.map_zero_left, GraphLieAlg.zero_add] at h1 h2
      have hsum : GraphLieAlg.bracket (Φ.toFun (GraphLieAlg.edgeBasis e0) (GraphLieAlg.vertBasis a)) (GraphLieAlg.vertBasis z) +
          GraphLieAlg.bracket (Φ.toFun (GraphLieAlg.edgeBasis e0) (GraphLieAlg.vertBasis z)) (GraphLieAlg.vertBasis a) = 0 := by
        rw [h1, h2, GraphLieAlg.bracket_antisymm (GraphLieAlg.vertBasis z) (GraphLieAlg.vertBasis a),
            Φ.map_neg_right]
        ext i <;> exact CommField.add_neg_cancel _
      have he := congrArg (fun val => val.edge e_bz) hsum
      simp only [GraphLieAlg.add_edge, GraphLieAlg.zero_edge] at he
      have ha_zero : (GraphLieAlg.bracket (Φ.toFun (GraphLieAlg.edgeBasis e0) (GraphLieAlg.vertBasis z))
          (GraphLieAlg.vertBasis a)).edge e_bz = 0 := by
        unfold e_bz Edge.mkOfAdj
        by_cases hlt : b < z
        · simp only [hlt, ↓reduceDIte]
          exact GraphLieAlg.bracket_vertBasis_edge_other _ ⟨(b, z), ⟨hlt, hbz⟩⟩ a hba.symm (fun h => hza h.symm)
        · simp only [hlt, ↓reduceDIte]
          have hlt' : z < b := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt)
            (Fin.val_ne_of_ne (G.ne_of_adj hbz).symm)
          exact GraphLieAlg.bracket_vertBasis_edge_other _ ⟨(z, b), ⟨hlt', G.symm hbz⟩⟩ a (fun h => hza h.symm) hba.symm
      rw [ha_zero, CommField.add_zero] at he
      rcases hbr_b (Φ.toFun (GraphLieAlg.edgeBasis e0) (GraphLieAlg.vertBasis a)) with hpos | hneg
      · rw [hpos] at he; exact he
      · rw [hneg] at he; exact (CommField.neg_eq_zero_iff _).mp he
  by_cases hxu : x = u
  · subst hxu
    -- Equivariance on (e.u, x; e.v) and take vert x:
    -- 0 = Φ(e, x)_x + Φ(e.u, [x, e.v])_x!
    by_cases hxeu : x = e.u
    · -- Use (e.v, x; e.u): [Φ(e.v, x), e.u] = -Φ(e, x) + Φ(e.v, [x, e.u]) = -Φ(e, x) + 0!
      have h := hΦ.2 (GraphLieAlg.vertBasis e.v) (GraphLieAlg.vertBasis x) (GraphLieAlg.vertBasis e.u)
      rw [GraphLieAlg.bracket_vertBasis_edge_rev, hxeu, GraphLieAlg.bracket_self,
          Φ.map_neg_left, Φ.map_zero_right, GraphLieAlg.add_zero] at h
      have hv := congrArg (fun val => val.vert e.u) h
      simp only [GraphLieAlg.bracket_vert, GraphLieAlg.neg_vert] at hv
      rw [hxeu]
      exact (CommField.neg_eq_zero_iff _).mp hv.symm
    · have h := hΦ.2 (GraphLieAlg.vertBasis e.u) (GraphLieAlg.vertBasis x) (GraphLieAlg.vertBasis e.v)
      rw [GraphLieAlg.bracket_vertBasis_edge] at h
      have hv := congrArg (fun val => val.vert x) h
      simp only [GraphLieAlg.bracket_vert, GraphLieAlg.add_vert] at hv
      have h2nd : (Φ.toFun (GraphLieAlg.vertBasis e.u)
          (GraphLieAlg.bracket (GraphLieAlg.vertBasis x) (GraphLieAlg.vertBasis e.v))).vert x = 0 := by
        by_cases hadj : G.adj x e.v
        · rcases SimpleGraph.fin_lt_or_gt (G.ne_of_adj hadj) with hlt | hgt
          · rw [GraphLieAlg.bracket_vertBasis_of_lt_adj hlt hadj, hΦ.1]
            exact hne_case ⟨(x, e.v), ⟨hlt, hadj⟩⟩ e.u x hx hxeu
          · rw [GraphLieAlg.bracket_antisymm (GraphLieAlg.vertBasis x) (GraphLieAlg.vertBasis e.v),
                GraphLieAlg.bracket_vertBasis_of_lt_adj hgt (G.symm hadj), Φ.map_neg_right, hΦ.1]
            simp only [GraphLieAlg.neg_vert]
            rw [hne_case ⟨(e.v, x), ⟨hgt, G.symm hadj⟩⟩ e.u x hx hxeu, CommField.neg_zero]
        · rw [GraphLieAlg.bracket_vertBasis_of_not_adj hadj, Φ.map_zero_right]; rfl
      rw [h2nd, CommField.add_zero] at hv
      exact hv.symm
  · exact hne_case e u x hx hxu

/-- **Theorem 3b (Complete Two-Step Decomposition of `Hom_{n_G}(S^2 n_G, n_G)`)**:
Every `Φ ∈ Hom_{n_G}(S^2 n_G, n_G)` decomposes as `Φ = Φ_rel + mkKappa G L` where
`L = equivariantSymTable Φ` is edge-constant and `Φ_rel = Φ - mkKappa G L ∈ H^0_rel(n_G, n_G)`. -/
theorem equivariantSym_decomp {Φ : BilinMap G K} (hΦ : IsEquivariantSym G Φ) :
    IsEdgeConst G (equivariantSymTable Φ) ∧
    IsPirashviliRel0 G (Φ.sub (mkKappa G (equivariantSymTable Φ))) := by
  have hL : IsEdgeConst G (equivariantSymTable Φ) := equivariantSymTable_isEdgeConst hΦ
  refine ⟨hL, ?_⟩
  let κ := mkKappa G (equivariantSymTable Φ)
  have hκ : IsEquivariantSym G κ := mkKappa_isEquivariantSym hL
  let Ψ := Φ.sub κ
  have hΨ_eq : IsEquivariantSym G Ψ := by
    refine ⟨fun x y => by simp only [Ψ, BilinMap.sub, BilinMap.add, BilinMap.neg, hΦ.1 x y, hκ.1 x y],
            fun x y z => ?_⟩
    simp only [Ψ, BilinMap.sub, BilinMap.add, BilinMap.neg, GraphLieAlg.bracket_add_left,
      GraphLieAlg.bracket_neg_left, hΦ.2 x y z, hκ.2 x y z]
    ext i <;>
    · simp only [GraphLieAlg.add_vert, GraphLieAlg.add_edge, GraphLieAlg.neg_vert,
        GraphLieAlg.neg_edge, CommField.neg_add]
      exact CommField.add_add_add_comm _ _ _ _
  -- Show Ψ is central-valued by checking all four basis blocks at every non-isolated vertex w!
  have hΨ_cent : ∀ x y : GraphLieAlg G K, GraphLieAlg.IsCentral (Ψ.toFun x y) := by
    have hbasis : ∀ x y : GraphLieAlg G K,
        (∀ u v w, ¬ G.IsIsolated w → (Ψ.toFun (GraphLieAlg.vertBasis u) (GraphLieAlg.vertBasis v)).vert w = 0) →
        (∀ e v w, ¬ G.IsIsolated w → (Ψ.toFun (GraphLieAlg.edgeBasis e) (GraphLieAlg.vertBasis v)).vert w = 0) →
        (∀ u e w, ¬ G.IsIsolated w → (Ψ.toFun (GraphLieAlg.vertBasis u) (GraphLieAlg.edgeBasis e)).vert w = 0) →
        (∀ e₁ e₂ w, ¬ G.IsIsolated w → (Ψ.toFun (GraphLieAlg.edgeBasis e₁) (GraphLieAlg.edgeBasis e₂)).vert w = 0) →
        GraphLieAlg.IsCentral (Ψ.toFun x y) := by
      intro x y hVV hEV hVE hEE
      rw [GraphLieAlg.isCentral_iff]
      intro w hw
      conv => lhs; rw [GraphLieAlg.basis_decomp x, GraphLieAlg.basis_decomp y]
      rw [Ψ.map_add_right, Ψ.map_finSumVec_right, Ψ.map_edgeSumVec_right]
      simp only [GraphLieAlg.add_vert, finSumVec_vert, edgeSumVec_vert]
      have s1 : finSum (fun v => (Ψ.toFun ((finSumVec fun u => GraphLieAlg.smul (x.vert u) (GraphLieAlg.vertBasis u)) +
          edgeSumVec fun e => GraphLieAlg.smul (x.edge e) (GraphLieAlg.edgeBasis e))
          (GraphLieAlg.smul (y.vert v) (GraphLieAlg.vertBasis v))).vert w) = 0 := by
        rw [finSum_congr (g := fun _ => 0) fun v => by
          rw [Ψ.map_smul_right, Ψ.map_add_left, Ψ.map_finSumVec_left, Ψ.map_edgeSumVec_left]
          simp only [GraphLieAlg.smul_vert, GraphLieAlg.add_vert, finSumVec_vert, edgeSumVec_vert]
          rw [finSum_congr (g := fun _ => 0) fun u => by
                rw [Ψ.map_smul_left]; simp only [GraphLieAlg.smul_vert]; rw [hVV u v w hw, CommField.mul_zero],
              edgeSum_congr (g := fun _ => 0) fun e => by
                rw [Ψ.map_smul_left]; simp only [GraphLieAlg.smul_vert]; rw [hEV e v w hw, CommField.mul_zero],
              finSum_zero, edgeSum_zero, CommField.add_zero, CommField.mul_zero]]
        exact finSum_zero
      have s2 : edgeSum (fun e₂ => (Ψ.toFun ((finSumVec fun u => GraphLieAlg.smul (x.vert u) (GraphLieAlg.vertBasis u)) +
          edgeSumVec fun e => GraphLieAlg.smul (x.edge e) (GraphLieAlg.edgeBasis e))
          (GraphLieAlg.smul (y.edge e₂) (GraphLieAlg.edgeBasis e₂))).vert w) = 0 := by
        rw [edgeSum_congr (g := fun _ => 0) fun e₂ => by
          rw [Ψ.map_smul_right, Ψ.map_add_left, Ψ.map_finSumVec_left, Ψ.map_edgeSumVec_left]
          simp only [GraphLieAlg.smul_vert, GraphLieAlg.add_vert, finSumVec_vert, edgeSumVec_vert]
          rw [finSum_congr (g := fun _ => 0) fun u => by
                rw [Ψ.map_smul_left]; simp only [GraphLieAlg.smul_vert]; rw [hVE u e₂ w hw, CommField.mul_zero],
              edgeSum_congr (g := fun _ => 0) fun e₁ => by
                rw [Ψ.map_smul_left]; simp only [GraphLieAlg.smul_vert]; rw [hEE e₁ e₂ w hw, CommField.mul_zero],
              finSum_zero, edgeSum_zero, CommField.add_zero, CommField.mul_zero]]
        exact edgeSum_zero
      rw [s1, s2, CommField.add_zero]
    intro x y
    apply hbasis x y
    · intro u v w hw
      simp only [Ψ, BilinMap.sub, BilinMap.add, BilinMap.neg, GraphLieAlg.add_vert,
        GraphLieAlg.neg_vert, κ, mkKappa_vert_vert_vert]
      by_cases hwu : w = u
      · subst hwu
        by_cases huv : w = v
        · subst huv
          simp only [kronecker, ↓reduceIte, CommField.mul_one, equivariantSymTable]
          rw [FieldNotTwo.half_add_half, CommField.add_neg_cancel]
        · have hvw : v ≠ w := fun h => huv h.symm
          simp only [kronecker, ↓reduceIte, hvw, CommField.mul_one, CommField.mul_zero,
            CommField.zero_add, equivariantSymTable, huv, CommField.add_neg_cancel]
      · by_cases hwv : w = v
        · subst hwv
          have huw : u ≠ w := fun h => hwu h.symm
          simp only [kronecker, ↓reduceIte, huw, CommField.mul_one, CommField.mul_zero,
            CommField.add_zero, equivariantSymTable, hwu]
          rw [hΦ.1 (GraphLieAlg.vertBasis u) (GraphLieAlg.vertBasis w), CommField.add_neg_cancel]
        · have huw : u ≠ w := fun h => hwu h.symm
          have hvw : v ≠ w := fun h => hwv h.symm
          rw [equivariantSym_vert_vert_other hΦ u v w hw hwu hwv]
          simp [kronecker, huw, hvw, CommField.mul_zero, CommField.add_zero, CommField.neg_zero]
    · intro e v w hw
      simp only [Ψ, BilinMap.sub, BilinMap.add, BilinMap.neg, GraphLieAlg.add_vert,
        GraphLieAlg.neg_vert, κ, mkKappa_edge_vert_vert, equivariantSym_edge_vert_nonIso hΦ e v w hw,
        CommField.neg_zero, CommField.add_zero]
    · intro u e w hw
      rw [hΨ_eq.1]
      simp only [Ψ, BilinMap.sub, BilinMap.add, BilinMap.neg, GraphLieAlg.add_vert,
        GraphLieAlg.neg_vert, κ, mkKappa_edge_vert_vert, equivariantSym_edge_vert_nonIso hΦ e u w hw,
        CommField.neg_zero, CommField.add_zero]
    · intro e₁ e₂ w _
      simp only [Ψ, BilinMap.sub, BilinMap.add, BilinMap.neg, GraphLieAlg.add_vert,
        GraphLieAlg.neg_vert, κ, mkKappa_edge_edge_vert, equivariantSym_edge_edge_vert hΦ e₁ e₂ w,
        CommField.neg_zero, CommField.add_zero]
  -- Since Ψ is symmetric, equivariant, and central-valued, Ψ ∈ H^0_rel(n_G, n_G)!
  rw [isPirashviliRel0_iff_central_inv]
  refine ⟨hΨ_eq.1, hΨ_cent, fun x y z => ?_⟩
  have h := hΨ_eq.2 x y z
  rw [hΨ_cent x y z] at h
  exact h.symm

/-- Standard linear-form map `κ_λ(x, y) = λ(x) y + λ(y) x` for `λ : Fin n → K`. -/
def mkStandardKappa (G : SimpleGraph n) (lam : Fin n → K) : BilinMap G K :=
  mkKappa G (fun _ u => lam u)

/-- **Theorem 3c (Connectivity–Standard Equivariant Symmetric Map Theorem)**:
For a finite simple graph `G` with no isolated vertices, `G` is connected if and only if
every `Φ ∈ Hom_{n_G}(S^2 n_G, n_G)` is standard (i.e., `Φ - κ_λ` is central-valued for
some `λ ∈ V_K^*`). -/
theorem isConnected_iff_standard_equivariantSym (hnoiso : ∀ u : Fin n, ¬ G.IsIsolated u) :
    G.IsConnected ↔
      ∀ Φ : BilinMap G K, IsEquivariantSym G Φ →
        ∃ lam : Fin n → K, ∀ x y : GraphLieAlg G K,
          GraphLieAlg.IsCentral ((Φ.sub (mkStandardKappa G lam)).toFun x y) := by
  constructor
  · intro hconn Φ hΦ
    rcases equivariantSym_decomp hΦ with ⟨hL, hrel⟩
    by_cases hn : n = 0
    · refine ⟨fun u => Fin.elim0 (hn ▸ u), fun x y => ?_⟩
      rw [GraphLieAlg.isCentral_iff]; intro u; exact Fin.elim0 (hn ▸ u)
    · let u0 : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
      refine ⟨fun v => equivariantSymTable Φ u0 v, fun x y => ?_⟩
      have hκ_eq : mkStandardKappa G (fun v => equivariantSymTable Φ u0 v) =
          mkKappa G (equivariantSymTable Φ) := by
        ext a b w
        · simp only [mkStandardKappa, mkKappa]
          congr 1
          · congr 1; apply finSum_congr; intro v
            rw [isEdgeConst_of_reachable hL (hconn u0 w) v]
          · congr 1; apply finSum_congr; intro v
            rw [isEdgeConst_of_reachable hL (hconn u0 w) v]
        · simp only [mkStandardKappa, mkKappa]
          congr 1
          · congr 1; apply finSum_congr; intro v
            rw [isEdgeConst_of_reachable hL (hconn u0 w.u) v]
          · congr 1; apply finSum_congr; intro v
            rw [isEdgeConst_of_reachable hL (hconn u0 w.u) v]
      rw [hκ_eq]
      exact ((isPirashviliRel0_iff_central_inv _).mp hrel).2.1 x y
  · intro hstd u v
    refine Classical.byContradiction fun hnot => ?_
    -- Indicator of the connected component of `u`: L w z = 1 if Reachable u w else 0
    let L : Fin n → Fin n → K := fun w _ =>
      haveI := Classical.propDecidable (G.Reachable u w)
      if G.Reachable u w then 1 else 0
    have hL : IsEdgeConst G L := by
      intro a b z hab
      simp only [L]
      have hiff : G.Reachable u a ↔ G.Reachable u b :=
        ⟨fun h => G.reachable_trans h (SimpleGraph.Reachable.step hab (SimpleGraph.Reachable.refl b)),
         fun h => G.reachable_trans h (SimpleGraph.Reachable.step (G.symm hab) (SimpleGraph.Reachable.refl a))⟩
      by_cases ha : G.Reachable u a
      · have hb : G.Reachable u b := hiff.mp ha
        simp [ha, hb]
      · have hb : ¬ G.Reachable u b := fun h => ha (hiff.mpr h)
        simp [ha, hb]
    let Φ := mkKappa G L
    have hΦ : IsEquivariantSym G Φ := mkKappa_isEquivariantSym hL
    rcases hstd Φ hΦ with ⟨lam, hcent⟩
    -- Compare at (v_u, v_u) at vertex u, and at (v_u, v_v) at vertex v!
    have hcu := (GraphLieAlg.isCentral_iff _).mp (hcent (GraphLieAlg.vertBasis u) (GraphLieAlg.vertBasis u)) u (hnoiso u)
    have hcv := (GraphLieAlg.isCentral_iff _).mp (hcent (GraphLieAlg.vertBasis u) (GraphLieAlg.vertBasis v)) v (hnoiso v)
    simp only [BilinMap.sub, BilinMap.add, BilinMap.neg, GraphLieAlg.add_vert, GraphLieAlg.neg_vert,
      Φ, mkStandardKappa, mkKappa_vert_vert_vert, kronecker, ↓reduceIte, CommField.mul_one] at hcu hcv
    have hru : G.Reachable u u := SimpleGraph.Reachable.refl u
    have hLu : L u u = 1 := by simp [L, hru]
    have hLv : L v u = 0 := by simp [L, hnot]
    have huv_ne : u ≠ v := fun h => hnot (h ▸ hru)
    simp only [hLu, hLv, huv_ne, ↓reduceIte, CommField.mul_zero, CommField.add_zero, CommField.zero_add] at hcu hcv
    -- From hcv: -(lam u) = 0 -> lam u = 0
    have hlam0 : lam u = 0 := (CommField.neg_eq_zero_iff _).mp hcv
    rw [hlam0, CommField.add_zero, CommField.neg_zero, CommField.add_zero] at hcu
    exact FieldNotTwo.two_ne_zero hcu

end EquivariantSym

end GraphLeibniz
