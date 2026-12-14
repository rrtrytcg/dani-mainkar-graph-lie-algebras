import GraphLeibniz.InvariantForms

/-!
# Adjoint and Trivial Leibniz Cohomology, Universal Pirashvili Splitting, and Triangle-Free Rigidity

Over any field `K` of characteristic `≠ 2` (`FieldNotTwo K`), we formalize:
1. The right Leibniz 2-cocycle differential `d2Leibniz` (adjoint) and `d2LeibnizTriv` (trivial).
2. `isPirashviliRel0_iff_central_inv`: For any graph Lie algebra `n_G`, Pirashvili's relative
   0-cocycle space `H^0_rel(n_G, n_G) = ker(d^2 : CR^2 → CR^3)` equals
   `Hom_{n_G}(S^2 n_G, z(n_G))` (symmetric, central-valued, and `n_G`-invariant).
3. `isSymLeibniz2Cocycle_iff`: Exact characterization of `ZL^2_0(n_G, n_G)`.
4. `universal_pirashvili_splitting` and `universal_pirashvili_splitting_trivial`:
   Every `ψ ∈ H^0_rel(n_G, n_G)` (resp. `H^0_rel(n_G, K)`) admits an explicit alternating
   lift `η = triangleLift G ψ` with `d^2(ψ - η) = 0`, proving that the Pirashvili
   connecting homomorphism `δ : H^0_rel → H^3_CE` vanishes identically for every graph `G`.
5. `triangleFree_iff_no_coupled_leibniz` and `triangleFree_iff_no_coupled_trivial`:
   Every Leibniz 2-cocycle splits as a Lie 2-cocycle plus a symmetric Leibniz 2-cocycle
   (vanishing of the Fialowski–Magnin–Mandal coupled space `C`) if and only if `G` is
   triangle-free.
-/

namespace GraphLeibniz

section LeibnizCohomology

variable {n : Nat} {K : Type u} [FieldNotTwo K] {G : SimpleGraph n}

/-- Adjoint right Leibniz 2-cocycle differential:
`(d^2 ψ)(x, y, z) = [x, ψ(y, z)] + [ψ(x, z), y] - [ψ(x, y), z]
                   + ψ(x, [y, z]) + ψ([x, z], y) - ψ([x, y], z)`. -/
def d2Leibniz (ψ : BilinMap G K) (x y z : GraphLieAlg G K) : GraphLieAlg G K :=
  (GraphLieAlg.bracket x (ψ.toFun y z) +
   GraphLieAlg.bracket (ψ.toFun x z) y -
   GraphLieAlg.bracket (ψ.toFun x y) z) +
  (ψ.toFun x (GraphLieAlg.bracket y z) +
   ψ.toFun (GraphLieAlg.bracket x z) y -
   ψ.toFun (GraphLieAlg.bracket x y) z)

def IsAlternatingBilin (ψ : BilinMap G K) : Prop :=
  ∀ x : GraphLieAlg G K, ψ.toFun x x = 0

def IsSymBilin (ψ : BilinMap G K) : Prop :=
  ∀ x y : GraphLieAlg G K, ψ.toFun x y = ψ.toFun y x

def IsLeibniz2Cocycle (G : SimpleGraph n) (ψ : BilinMap G K) : Prop :=
  ∀ x y z : GraphLieAlg G K, d2Leibniz ψ x y z = 0

def IsLie2Cocycle (G : SimpleGraph n) (ψ : BilinMap G K) : Prop :=
  IsAlternatingBilin ψ ∧ IsLeibniz2Cocycle G ψ

def IsSymLeibniz2Cocycle (G : SimpleGraph n) (ψ : BilinMap G K) : Prop :=
  IsSymBilin ψ ∧ IsLeibniz2Cocycle G ψ

/-- `ψ ∈ H^0_rel(n_G, n_G) = ker(d^2 : CR^2(n_G, n_G) → CR^3(n_G, n_G))`:
a symmetric bilinear map whose Leibniz coboundary `d^2 ψ` lies in `C^3_CE` (completely alternating). -/
def IsPirashviliRel0 (G : SimpleGraph n) (ψ : BilinMap G K) : Prop :=
  IsSymBilin ψ ∧
  (∀ x y z : GraphLieAlg G K, d2Leibniz ψ x y z = -(d2Leibniz ψ y x z)) ∧
  (∀ x y z : GraphLieAlg G K, d2Leibniz ψ x y z = -(d2Leibniz ψ x z y))

theorem d2Leibniz_add (ψ₁ ψ₂ : BilinMap G K) (x y z : GraphLieAlg G K) :
    d2Leibniz (ψ₁.add ψ₂) x y z = d2Leibniz ψ₁ x y z + d2Leibniz ψ₂ x y z := by
  ext i <;>
  · simp only [d2Leibniz, BilinMap.add, GraphLieAlg.bracket_add_right, GraphLieAlg.bracket_add_left,
      GraphLieAlg.add_vert, GraphLieAlg.add_edge, GraphLieAlg.sub_vert, GraphLieAlg.sub_edge,
      CommField.sub_eq_add_neg, CommField.neg_add]
    have h6 : ∀ a1 a2 b1 b2 c1 c2 : K,
        ((a1 + a2) + (b1 + b2) + (-c1 + -c2)) = (a1 + b1 + -c1) + (a2 + b2 + -c2) := by
      intro a1 a2 b1 b2 c1 c2
      rw [CommField.add_add_add_comm a1 a2 b1 b2, CommField.add_add_add_comm (a1 + b1) (a2 + b2) (-c1) (-c2)]
    rw [h6, h6, CommField.add_add_add_comm]

theorem d2Leibniz_neg (ψ : BilinMap G K) (x y z : GraphLieAlg G K) :
    d2Leibniz ψ.neg x y z = -(d2Leibniz ψ x y z) := by
  ext i <;>
  · simp only [d2Leibniz, BilinMap.neg, GraphLieAlg.bracket_neg_right, GraphLieAlg.bracket_neg_left,
      GraphLieAlg.add_vert, GraphLieAlg.add_edge, GraphLieAlg.sub_vert, GraphLieAlg.sub_edge,
      GraphLieAlg.neg_vert, GraphLieAlg.neg_edge, CommField.sub_eq_add_neg, CommField.neg_add]

theorem d2Leibniz_sub (ψ₁ ψ₂ : BilinMap G K) (x y z : GraphLieAlg G K) :
    d2Leibniz (ψ₁.sub ψ₂) x y z = d2Leibniz ψ₁ x y z - d2Leibniz ψ₂ x y z := by
  rw [BilinMap.sub, d2Leibniz_add, d2Leibniz_neg, ← GraphLieAlg.sub_eq_add_neg]

theorem d2Leibniz_smul (c : K) (ψ : BilinMap G K) (x y z : GraphLieAlg G K) :
    d2Leibniz (ψ.smul c) x y z = GraphLieAlg.smul c (d2Leibniz ψ x y z) := by
  ext i <;>
  · simp only [d2Leibniz, BilinMap.smul, GraphLieAlg.bracket_smul_right, GraphLieAlg.bracket_smul_left,
      GraphLieAlg.add_vert, GraphLieAlg.add_edge, GraphLieAlg.sub_vert, GraphLieAlg.sub_edge,
      GraphLieAlg.smul_vert, GraphLieAlg.smul_edge, CommField.sub_eq_add_neg,
      CommField.left_distrib, CommField.mul_neg]

theorem d2Leibniz_add_x (ψ : BilinMap G K) (x₁ x₂ y z : GraphLieAlg G K) :
    d2Leibniz ψ (x₁ + x₂) y z = d2Leibniz ψ x₁ y z + d2Leibniz ψ x₂ y z := by
  ext i <;>
  · simp only [d2Leibniz, ψ.map_add_left, GraphLieAlg.bracket_add_left,
      GraphLieAlg.add_vert, GraphLieAlg.add_edge, GraphLieAlg.sub_vert, GraphLieAlg.sub_edge,
      CommField.sub_eq_add_neg, CommField.neg_add]
    have h6 : ∀ a1 a2 b1 b2 c1 c2 : K,
        ((a1 + a2) + (b1 + b2) + (-c1 + -c2)) = (a1 + b1 + -c1) + (a2 + b2 + -c2) := by
      intro a1 a2 b1 b2 c1 c2
      rw [CommField.add_add_add_comm a1 a2 b1 b2, CommField.add_add_add_comm (a1 + b1) (a2 + b2) (-c1) (-c2)]
    rw [h6, h6, CommField.add_add_add_comm]

theorem d2Leibniz_add_y (ψ : BilinMap G K) (x y₁ y₂ z : GraphLieAlg G K) :
    d2Leibniz ψ x (y₁ + y₂) z = d2Leibniz ψ x y₁ z + d2Leibniz ψ x y₂ z := by
  ext i <;>
  · simp only [d2Leibniz, ψ.map_add_left, ψ.map_add_right,
      GraphLieAlg.bracket_add_left, GraphLieAlg.bracket_add_right,
      GraphLieAlg.add_vert, GraphLieAlg.add_edge, GraphLieAlg.sub_vert, GraphLieAlg.sub_edge,
      CommField.sub_eq_add_neg, CommField.neg_add]
    have h6 : ∀ a1 a2 b1 b2 c1 c2 : K,
        ((a1 + a2) + (b1 + b2) + (-c1 + -c2)) = (a1 + b1 + -c1) + (a2 + b2 + -c2) := by
      intro a1 a2 b1 b2 c1 c2
      rw [CommField.add_add_add_comm a1 a2 b1 b2, CommField.add_add_add_comm (a1 + b1) (a2 + b2) (-c1) (-c2)]
    rw [h6, h6, CommField.add_add_add_comm]

theorem d2Leibniz_add_z (ψ : BilinMap G K) (x y z₁ z₂ : GraphLieAlg G K) :
    d2Leibniz ψ x y (z₁ + z₂) = d2Leibniz ψ x y z₁ + d2Leibniz ψ x y z₂ := by
  ext i <;>
  · simp only [d2Leibniz, ψ.map_add_left, ψ.map_add_right,
      GraphLieAlg.bracket_add_left, GraphLieAlg.bracket_add_right,
      GraphLieAlg.add_vert, GraphLieAlg.add_edge, GraphLieAlg.sub_vert, GraphLieAlg.sub_edge,
      CommField.sub_eq_add_neg, CommField.neg_add]
    have h6 : ∀ a1 a2 b1 b2 c1 c2 : K,
        ((a1 + a2) + (b1 + b2) + (-c1 + -c2)) = (a1 + b1 + -c1) + (a2 + b2 + -c2) := by
      intro a1 a2 b1 b2 c1 c2
      rw [CommField.add_add_add_comm a1 a2 b1 b2, CommField.add_add_add_comm (a1 + b1) (a2 + b2) (-c1) (-c2)]
    rw [h6, h6, CommField.add_add_add_comm]

theorem d2Leibniz_smul_x (ψ : BilinMap G K) (c : K) (x y z : GraphLieAlg G K) :
    d2Leibniz ψ (GraphLieAlg.smul c x) y z = GraphLieAlg.smul c (d2Leibniz ψ x y z) := by
  ext i <;>
  · simp only [d2Leibniz, ψ.map_smul_left, GraphLieAlg.bracket_smul_left,
      GraphLieAlg.add_vert, GraphLieAlg.add_edge, GraphLieAlg.sub_vert, GraphLieAlg.sub_edge,
      GraphLieAlg.smul_vert, GraphLieAlg.smul_edge, CommField.sub_eq_add_neg,
      CommField.left_distrib, CommField.mul_neg]

theorem d2Leibniz_smul_y (ψ : BilinMap G K) (c : K) (x y z : GraphLieAlg G K) :
    d2Leibniz ψ x (GraphLieAlg.smul c y) z = GraphLieAlg.smul c (d2Leibniz ψ x y z) := by
  ext i <;>
  · simp only [d2Leibniz, ψ.map_smul_left, ψ.map_smul_right,
      GraphLieAlg.bracket_smul_left, GraphLieAlg.bracket_smul_right,
      GraphLieAlg.add_vert, GraphLieAlg.add_edge, GraphLieAlg.sub_vert, GraphLieAlg.sub_edge,
      GraphLieAlg.smul_vert, GraphLieAlg.smul_edge, CommField.sub_eq_add_neg,
      CommField.left_distrib, CommField.mul_neg]

theorem d2Leibniz_smul_z (ψ : BilinMap G K) (c : K) (x y z : GraphLieAlg G K) :
    d2Leibniz ψ x y (GraphLieAlg.smul c z) = GraphLieAlg.smul c (d2Leibniz ψ x y z) := by
  ext i <;>
  · simp only [d2Leibniz, ψ.map_smul_left, ψ.map_smul_right,
      GraphLieAlg.bracket_smul_left, GraphLieAlg.bracket_smul_right,
      GraphLieAlg.add_vert, GraphLieAlg.add_edge, GraphLieAlg.sub_vert, GraphLieAlg.sub_edge,
      GraphLieAlg.smul_vert, GraphLieAlg.smul_edge, CommField.sub_eq_add_neg,
      CommField.left_distrib, CommField.mul_neg]

/-- Vector helper: in characteristic `≠ 2`, `x = -x → x = 0`. -/
theorem vec_eq_zero_of_eq_neg {x : GraphLieAlg G K} (h : x = -x) : x = 0 := by
  ext i
  · exact FieldNotTwo.eq_zero_of_eq_neg (congrArg (fun v => v.vert i) h)
  · exact FieldNotTwo.eq_zero_of_eq_neg (congrArg (fun v => v.edge i) h)

theorem vec_eq_zero_of_add_self {x : GraphLieAlg G K} (h : x + x = 0) : x = 0 := by
  ext i
  · exact FieldNotTwo.eq_zero_of_add_self_eq_zero (congrArg (fun v => v.vert i) h)
  · exact FieldNotTwo.eq_zero_of_add_self_eq_zero (congrArg (fun v => v.edge i) h)

/-- **Theorem 2a (Pirashvili `H^0_rel` for Adjoint Coefficients)**:
`ψ ∈ H^0_rel(n_G, n_G)` if and only if `ψ` is symmetric, central-valued (`im ψ ⊆ z(n_G)`),
and `n_G`-invariant (`ψ([x, z], y) + ψ(x, [y, z]) = 0`). Moreover, for every such `ψ`,
`(d^2 ψ)(x, y, z) = -ψ(x, [y, z])`. -/
theorem isPirashviliRel0_iff_central_inv (ψ : BilinMap G K) :
    IsPirashviliRel0 G ψ ↔
      IsSymBilin ψ ∧
      (∀ x y : GraphLieAlg G K, GraphLieAlg.IsCentral (ψ.toFun x y)) ∧
      (∀ x y z : GraphLieAlg G K,
        ψ.toFun (GraphLieAlg.bracket x z) y + ψ.toFun x (GraphLieAlg.bracket y z) = 0) := by
  constructor
  · rintro ⟨hsym, hskew12, hskew23⟩
    have hcent : ∀ y z : GraphLieAlg G K, GraphLieAlg.IsCentral (ψ.toFun y z) := by
      have hdiag : ∀ x y : GraphLieAlg G K, GraphLieAlg.bracket x (ψ.toFun y y) = 0 := by
        intro x y
        have h0 : d2Leibniz ψ x y y = 0 := vec_eq_zero_of_eq_neg (hskew23 x y y)
        unfold d2Leibniz at h0
        rw [GraphLieAlg.bracket_self, ψ.map_zero_right] at h0
        have hsimp : (GraphLieAlg.bracket x (ψ.toFun y y) +
            GraphLieAlg.bracket (ψ.toFun x y) y - GraphLieAlg.bracket (ψ.toFun x y) y) +
            ((0 : GraphLieAlg G K) + ψ.toFun (GraphLieAlg.bracket x y) y -
              ψ.toFun (GraphLieAlg.bracket x y) y) = GraphLieAlg.bracket x (ψ.toFun y y) := by
          ext i <;>
          · simp only [GraphLieAlg.add_vert, GraphLieAlg.add_edge, GraphLieAlg.sub_vert,
              GraphLieAlg.sub_edge, GraphLieAlg.zero_vert, GraphLieAlg.zero_edge,
              CommField.zero_add, CommField.sub_eq_add_neg, CommField.add_assoc,
              CommField.add_neg_cancel, CommField.add_zero]
        rw [hsimp] at h0
        exact h0
      intro y z x
      have hpol := hdiag x (y + z)
      rw [ψ.map_add_left, ψ.map_add_right, ψ.map_add_right, hsym z y,
          GraphLieAlg.bracket_add_right, GraphLieAlg.bracket_add_right,
          GraphLieAlg.bracket_add_right, hdiag x y, hdiag x z,
          GraphLieAlg.zero_add, GraphLieAlg.add_zero] at hpol
      have hbr0 : GraphLieAlg.bracket x (ψ.toFun y z) = 0 := vec_eq_zero_of_add_self hpol
      rw [GraphLieAlg.bracket_antisymm, hbr0, GraphLieAlg.neg_zero]
    refine ⟨hsym, hcent, ?_⟩
    have hdiag_inv : ∀ x z : GraphLieAlg G K, ψ.toFun (GraphLieAlg.bracket x z) x = 0 := by
      intro x z
      have h0 : d2Leibniz ψ x x z = 0 := vec_eq_zero_of_eq_neg (hskew12 x x z)
      unfold d2Leibniz at h0
      have hc1 : GraphLieAlg.bracket x (ψ.toFun x z) = 0 := by
        rw [GraphLieAlg.bracket_antisymm, hcent x z x, GraphLieAlg.neg_zero]
      have hc2 : GraphLieAlg.bracket (ψ.toFun x z) x = 0 := hcent x z x
      have hc3 : GraphLieAlg.bracket (ψ.toFun x x) z = 0 := hcent x x z
      rw [hc1, hc2, hc3, GraphLieAlg.bracket_self, ψ.map_zero_left,
          hsym x (GraphLieAlg.bracket x z)] at h0
      have hsimp : ((0 : GraphLieAlg G K) + 0 - 0) +
          (ψ.toFun (GraphLieAlg.bracket x z) x + ψ.toFun (GraphLieAlg.bracket x z) x - 0) =
          ψ.toFun (GraphLieAlg.bracket x z) x + ψ.toFun (GraphLieAlg.bracket x z) x := by
        ext i <;> simp [CommField.add_zero, CommField.zero_add, CommField.sub_zero]
      rw [hsimp] at h0
      exact vec_eq_zero_of_add_self h0
    intro x y z
    have hpol := hdiag_inv (x + y) z
    rw [GraphLieAlg.bracket_add_left, ψ.map_add_left, ψ.map_add_right, ψ.map_add_right,
        hdiag_inv x z, hdiag_inv y z, GraphLieAlg.zero_add, GraphLieAlg.add_zero,
        hsym (GraphLieAlg.bracket y z) x] at hpol
    exact hpol
  · rintro ⟨hsym, hcent, hinv⟩
    have hd2_eq : ∀ x y z : GraphLieAlg G K, d2Leibniz ψ x y z = -(ψ.toFun x (GraphLieAlg.bracket y z)) := by
      intro x y z
      unfold d2Leibniz
      have hc1 : GraphLieAlg.bracket x (ψ.toFun y z) = 0 := by
        rw [GraphLieAlg.bracket_antisymm, hcent y z x, GraphLieAlg.neg_zero]
      have hc2 : GraphLieAlg.bracket (ψ.toFun x z) y = 0 := hcent x z y
      have hc3 : GraphLieAlg.bracket (ψ.toFun x y) z = 0 := hcent x y z
      rw [hc1, hc2, hc3]
      -- ψ([x, z], y) = -ψ(x, [y, z])
      have h1 : ψ.toFun (GraphLieAlg.bracket x z) y = -(ψ.toFun x (GraphLieAlg.bracket y z)) := by
        ext i
        · exact CommField.eq_neg_of_add_eq_zero (congrArg (fun v => v.vert i) (hinv x y z))
        · exact CommField.eq_neg_of_add_eq_zero (congrArg (fun v => v.edge i) (hinv x y z))
      -- ψ([x, y], z) = ψ(x, [y, z])
      have h2 : ψ.toFun (GraphLieAlg.bracket x y) z = ψ.toFun x (GraphLieAlg.bracket y z) := by
        have hi := hinv x z y
        rw [GraphLieAlg.bracket_antisymm z y, ψ.map_neg_right] at hi
        ext i
        · exact CommField.eq_of_sub_eq_zero (by rw [CommField.sub_eq_add_neg]; exact congrArg (fun v => v.vert i) hi)
        · exact CommField.eq_of_sub_eq_zero (by rw [CommField.sub_eq_add_neg]; exact congrArg (fun v => v.edge i) hi)
      rw [h1, h2]
      ext i <;> simp [CommField.add_zero, CommField.sub_zero, CommField.zero_add,
        CommField.add_neg_cancel, CommField.zero_sub]
    refine ⟨hsym, ?_, ?_⟩
    · intro x y z
      rw [hd2_eq x y z, hd2_eq y x z, GraphLieAlg.neg_neg]
      have hi := hinv x y z
      rw [hsym (GraphLieAlg.bracket x z) y] at hi
      -- Wait: ψ(y, [x, z]) + ψ(x, [y, z]) = 0 -> -ψ(x, [y, z]) = ψ(y, [x, z])
      ext i
      · exact CommField.neg_eq_of_add_eq_zero (by rw [CommField.add_comm]; exact congrArg (fun v => v.vert i) hi)
      · exact CommField.neg_eq_of_add_eq_zero (by rw [CommField.add_comm]; exact congrArg (fun v => v.edge i) hi)
    · intro x y z
      rw [hd2_eq x y z, hd2_eq x z y, GraphLieAlg.bracket_antisymm z y, ψ.map_neg_right,
          GraphLieAlg.neg_neg]

theorem d2Leibniz_of_isPirashviliRel0 {ψ : BilinMap G K} (hψ : IsPirashviliRel0 G ψ)
    (x y z : GraphLieAlg G K) :
    d2Leibniz ψ x y z = -(ψ.toFun x (GraphLieAlg.bracket y z)) := by
  rcases (isPirashviliRel0_iff_central_inv ψ).mp hψ with ⟨hsym, hcent, hinv⟩
  unfold d2Leibniz
  have hc1 : GraphLieAlg.bracket x (ψ.toFun y z) = 0 := by
    rw [GraphLieAlg.bracket_antisymm, hcent y z x, GraphLieAlg.neg_zero]
  have hc2 : GraphLieAlg.bracket (ψ.toFun x z) y = 0 := hcent x z y
  have hc3 : GraphLieAlg.bracket (ψ.toFun x y) z = 0 := hcent x y z
  rw [hc1, hc2, hc3]
  have h1 : ψ.toFun (GraphLieAlg.bracket x z) y = -(ψ.toFun x (GraphLieAlg.bracket y z)) := by
    ext i
    · exact CommField.eq_neg_of_add_eq_zero (congrArg (fun v => v.vert i) (hinv x y z))
    · exact CommField.eq_neg_of_add_eq_zero (congrArg (fun v => v.edge i) (hinv x y z))
  have h2 : ψ.toFun (GraphLieAlg.bracket x y) z = ψ.toFun x (GraphLieAlg.bracket y z) := by
    have hi := hinv x z y
    rw [GraphLieAlg.bracket_antisymm z y, ψ.map_neg_right] at hi
    ext i
    · exact CommField.eq_of_sub_eq_zero (by rw [CommField.sub_eq_add_neg]; exact congrArg (fun v => v.vert i) hi)
    · exact CommField.eq_of_sub_eq_zero (by rw [CommField.sub_eq_add_neg]; exact congrArg (fun v => v.edge i) hi)
  rw [h1, h2]
  ext i <;> simp [CommField.add_zero, CommField.sub_zero, CommField.zero_add,
    CommField.add_neg_cancel, CommField.zero_sub]

/-- **Theorem 2b (Symmetric Adjoint Leibniz 2-Cocycles `ZL^2_0(n_G, n_G)`)**:
`ψ ∈ ZL^2_0(n_G, n_G)` iff `ψ` is symmetric, central-valued, and vanishes whenever
one argument lies in the derived subalgebra `[n_G, n_G] = E_K`. -/
theorem isSymLeibniz2Cocycle_iff (ψ : BilinMap G K) :
    IsSymLeibniz2Cocycle G ψ ↔
      IsSymBilin ψ ∧
      (∀ x y : GraphLieAlg G K, GraphLieAlg.IsCentral (ψ.toFun x y)) ∧
      (∀ x y z : GraphLieAlg G K, ψ.toFun (GraphLieAlg.bracket x y) z = 0) := by
  constructor
  · rintro ⟨hsym, hcoc⟩
    have hrel : IsPirashviliRel0 G ψ :=
      ⟨hsym, fun x y z => by rw [hcoc, hcoc, GraphLieAlg.neg_zero],
             fun x y z => by rw [hcoc, hcoc, GraphLieAlg.neg_zero]⟩
    have hci := (isPirashviliRel0_iff_central_inv ψ).mp hrel
    refine ⟨hsym, hci.2.1, fun x y z => ?_⟩
    have hd := d2Leibniz_of_isPirashviliRel0 hrel z x y
    rw [hcoc z x y, hsym z (GraphLieAlg.bracket x y)] at hd
    ext i
    · exact (CommField.neg_eq_zero_iff _).mp (congrArg (fun v => v.vert i) hd.symm)
    · exact (CommField.neg_eq_zero_iff _).mp (congrArg (fun v => v.edge i) hd.symm)
  · rintro ⟨hsym, hcent, hbr0⟩
    refine ⟨hsym, fun x y z => ?_⟩
    have hrel : IsPirashviliRel0 G ψ :=
      (isPirashviliRel0_iff_central_inv ψ).mpr ⟨hsym, hcent, fun a b c => by
        rw [hbr0 a c b, hsym a (GraphLieAlg.bracket b c), hbr0 b c a, GraphLieAlg.zero_add]⟩
    rw [d2Leibniz_of_isPirashviliRel0 hrel, hsym x (GraphLieAlg.bracket y z), hbr0 y z x,
        GraphLieAlg.neg_zero]

/-! ### Universal Pirashvili Splitting via Explicit Triangle Coboundary Lift -/

/-- For any `ψ : BilinMap G K`, define the alternating 2-cochain `η = triangleLift G ψ`
supported on pairs `(e, w)` with `e.v < w` and `{e.u, e.v, w}` a triangle in `G`. -/
def triangleLift (G : SimpleGraph n) (ψ : BilinMap G K) : BilinMap G K where
  toFun x y :=
    edgeSumVec fun e => finSumVec fun w =>
      if e.v < w ∧ G.adj e.u w ∧ G.adj e.v w then
        GraphLieAlg.smul (x.edge e * y.vert w - x.vert w * y.edge e)
          (ψ.toFun (GraphLieAlg.edgeBasis e) (GraphLieAlg.vertBasis w))
      else 0
  map_add_left x₁ x₂ y := by
    ext i
    · simp only [GraphLieAlg.add_vert, GraphLieAlg.add_edge, edgeSumVec_vert, finSumVec_vert]
      rw [← edgeSum_add]; apply edgeSum_congr; intro e
      rw [← finSum_add]; apply finSum_congr; intro w
      split
      · simp only [GraphLieAlg.smul_vert]
        rw [← CommField.right_distrib, CommField.right_distrib, CommField.right_distrib,
            CommField.sub_eq_add_neg, CommField.sub_eq_add_neg, CommField.sub_eq_add_neg,
            CommField.neg_add, CommField.add_add_add_comm]
      · simp [CommField.add_zero]
    · simp only [GraphLieAlg.add_vert, GraphLieAlg.add_edge, edgeSumVec_edge, finSumVec_edge]
      rw [← edgeSum_add]; apply edgeSum_congr; intro e
      rw [← finSum_add]; apply finSum_congr; intro w
      split
      · simp only [GraphLieAlg.smul_edge]
        rw [← CommField.right_distrib, CommField.right_distrib, CommField.right_distrib,
            CommField.sub_eq_add_neg, CommField.sub_eq_add_neg, CommField.sub_eq_add_neg,
            CommField.neg_add, CommField.add_add_add_comm]
      · simp [CommField.add_zero]
  map_add_right x y₁ y₂ := by
    ext i
    · simp only [GraphLieAlg.add_vert, GraphLieAlg.add_edge, edgeSumVec_vert, finSumVec_vert]
      rw [← edgeSum_add]; apply edgeSum_congr; intro e
      rw [← finSum_add]; apply finSum_congr; intro w
      split
      · simp only [GraphLieAlg.smul_vert]
        rw [← CommField.right_distrib, CommField.left_distrib, CommField.left_distrib,
            CommField.sub_eq_add_neg, CommField.sub_eq_add_neg, CommField.sub_eq_add_neg,
            CommField.neg_add, CommField.add_add_add_comm]
      · simp [CommField.add_zero]
    · simp only [GraphLieAlg.add_vert, GraphLieAlg.add_edge, edgeSumVec_edge, finSumVec_edge]
      rw [← edgeSum_add]; apply edgeSum_congr; intro e
      rw [← finSum_add]; apply finSum_congr; intro w
      split
      · simp only [GraphLieAlg.smul_edge]
        rw [← CommField.right_distrib, CommField.left_distrib, CommField.left_distrib,
            CommField.sub_eq_add_neg, CommField.sub_eq_add_neg, CommField.sub_eq_add_neg,
            CommField.neg_add, CommField.add_add_add_comm]
      · simp [CommField.add_zero]
  map_smul_left c x y := by
    ext i
    · simp only [GraphLieAlg.smul_vert, GraphLieAlg.smul_edge, edgeSumVec_vert, finSumVec_vert]
      rw [← edgeSum_mul_left]; apply edgeSum_congr; intro e
      rw [← finSum_mul_left]; apply finSum_congr; intro w
      split
      · simp only [GraphLieAlg.smul_vert]
        rw [← CommField.mul_assoc, CommField.sub_eq_add_neg, CommField.sub_eq_add_neg,
            CommField.left_distrib, CommField.mul_neg, CommField.mul_assoc, CommField.mul_assoc]
      · simp [CommField.mul_zero]
    · simp only [GraphLieAlg.smul_vert, GraphLieAlg.smul_edge, edgeSumVec_edge, finSumVec_edge]
      rw [← edgeSum_mul_left]; apply edgeSum_congr; intro e
      rw [← finSum_mul_left]; apply finSum_congr; intro w
      split
      · simp only [GraphLieAlg.smul_edge]
        rw [← CommField.mul_assoc, CommField.sub_eq_add_neg, CommField.sub_eq_add_neg,
            CommField.left_distrib, CommField.mul_neg, CommField.mul_assoc, CommField.mul_assoc]
      · simp [CommField.mul_zero]
  map_smul_right c x y := by
    have hmul : ∀ a b d f p : K, (a * (c * b) - d * (c * f)) * p = c * ((a * b - d * f) * p) := by
      intro a b d f p
      rw [← CommField.mul_assoc a c b, CommField.mul_comm a c, CommField.mul_assoc c a b,
          ← CommField.mul_assoc d c f, CommField.mul_comm d c, CommField.mul_assoc c d f,
          CommField.sub_eq_add_neg, CommField.sub_eq_add_neg, ← CommField.mul_neg,
          ← CommField.left_distrib, CommField.mul_assoc]
    ext i
    · simp only [GraphLieAlg.smul_vert, GraphLieAlg.smul_edge, edgeSumVec_vert, finSumVec_vert]
      rw [← edgeSum_mul_left]; apply edgeSum_congr; intro e
      rw [← finSum_mul_left]; apply finSum_congr; intro w
      split
      · simp only [GraphLieAlg.smul_vert]; exact hmul _ _ _ _ _
      · simp [CommField.mul_zero]
    · simp only [GraphLieAlg.smul_vert, GraphLieAlg.smul_edge, edgeSumVec_edge, finSumVec_edge]
      rw [← edgeSum_mul_left]; apply edgeSum_congr; intro e
      rw [← finSum_mul_left]; apply finSum_congr; intro w
      split
      · simp only [GraphLieAlg.smul_edge]; exact hmul _ _ _ _ _
      · simp [CommField.mul_zero]

theorem triangleLift_isAlternating (ψ : BilinMap G K) :
    IsAlternatingBilin (triangleLift G ψ) := by
  intro x
  ext i
  · simp only [triangleLift, edgeSumVec_vert, finSumVec_vert, GraphLieAlg.zero_vert]
    rw [edgeSum_congr (g := fun _ => 0) fun e => by
      rw [finSum_congr (g := fun _ => 0) fun w => by
        split
        · simp only [GraphLieAlg.smul_vert]
          rw [CommField.mul_comm (x.vert w) (x.edge e), CommField.sub_self, CommField.zero_mul]
        · rfl]
      exact finSum_zero]
    exact edgeSum_zero
  · simp only [triangleLift, edgeSumVec_edge, finSumVec_edge, GraphLieAlg.zero_edge]
    rw [edgeSum_congr (g := fun _ => 0) fun e => by
      rw [finSum_congr (g := fun _ => 0) fun w => by
        split
        · simp only [GraphLieAlg.smul_edge]
          rw [CommField.mul_comm (x.vert w) (x.edge e), CommField.sub_self, CommField.zero_mul]
        · rfl]
      exact finSum_zero]
    exact edgeSum_zero

theorem triangleLift_isCentral {ψ : BilinMap G K}
    (hcent : ∀ x y : GraphLieAlg G K, GraphLieAlg.IsCentral (ψ.toFun x y))
    (x y : GraphLieAlg G K) :
    GraphLieAlg.IsCentral ((triangleLift G ψ).toFun x y) := by
  rw [GraphLieAlg.isCentral_iff]
  intro u hnotiso
  simp only [triangleLift, edgeSumVec_vert, finSumVec_vert]
  rw [edgeSum_congr (g := fun _ => 0) fun e => by
    rw [finSum_congr (g := fun _ => 0) fun w => by
      split
      · simp only [GraphLieAlg.smul_vert]
        have h0 := (GraphLieAlg.isCentral_iff _).mp (hcent (GraphLieAlg.edgeBasis e) (GraphLieAlg.vertBasis w)) u hnotiso
        rw [h0, CommField.mul_zero]
      · rfl]
    exact finSum_zero]
  exact edgeSum_zero

theorem triangleLift_edge_vert (ψ : BilinMap G K) (e0 : Edge G) (w0 : Fin n) :
    (triangleLift G ψ).toFun (GraphLieAlg.edgeBasis e0) (GraphLieAlg.vertBasis w0) =
      if e0.v < w0 ∧ G.adj e0.u w0 ∧ G.adj e0.v w0 then
        ψ.toFun (GraphLieAlg.edgeBasis e0) (GraphLieAlg.vertBasis w0)
      else 0 := by
  have hev0 : ∀ w : Fin n, (GraphLieAlg.edgeBasis e0 : GraphLieAlg G K).vert w = 0 := fun _ => rfl
  have hve0 : ∀ e : Edge G, (GraphLieAlg.vertBasis w0 : GraphLieAlg G K).edge e = 0 := fun _ => rfl
  have hee0 : ∀ e : Edge G, (GraphLieAlg.edgeBasis e0 : GraphLieAlg G K).edge e = if e0 = e then 1 else 0 := fun _ => rfl
  have hvv0 : ∀ w : Fin n, (GraphLieAlg.vertBasis w0 : GraphLieAlg G K).vert w = kronecker w0 w := fun _ => rfl
  ext i
  · simp only [triangleLift, edgeSumVec_vert, finSumVec_vert, hev0, hve0, hee0, hvv0]
    have hinner : ∀ e : Edge G,
        finSum (fun w => (if e.v < w ∧ G.adj e.u w ∧ G.adj e.v w then
          GraphLieAlg.smul ((if e0 = e then (1 : K) else 0) * kronecker w0 w - (0 : K) * 0)
            (ψ.toFun (GraphLieAlg.edgeBasis e) (GraphLieAlg.vertBasis w))
        else 0).vert i) =
        if e = e0 then
          (if e0.v < w0 ∧ G.adj e0.u w0 ∧ G.adj e0.v w0 then
            (ψ.toFun (GraphLieAlg.edgeBasis e0) (GraphLieAlg.vertBasis w0)).vert i
          else 0)
        else 0 := by
      intro e
      by_cases he : e = e0
      · subst he
        simp only [↓reduceIte, CommField.mul_zero, CommField.sub_zero, CommField.one_mul]
        have hw : ∀ w : Fin n,
            (if e.v < w ∧ G.adj e.u w ∧ G.adj e.v w then
              GraphLieAlg.smul (kronecker w0 w) (ψ.toFun (GraphLieAlg.edgeBasis e) (GraphLieAlg.vertBasis w))
            else 0).vert i =
            if w = w0 then
              (if e.v < w ∧ G.adj e.u w ∧ G.adj e.v w then
                (ψ.toFun (GraphLieAlg.edgeBasis e) (GraphLieAlg.vertBasis w)).vert i
              else 0)
            else 0 := by
          intro w
          by_cases hww : w = w0
          · subst hww; split <;> simp [kronecker, CommField.one_mul]
          · have hne : w0 ≠ w := fun h => hww h.symm
            split <;> simp [kronecker, hne, CommField.zero_mul]
        rw [finSum_congr hw]
        exact finSum_ite_eq w0 _
      · have he' : e0 ≠ e := fun h => he h.symm
        simp only [he, he', ↓reduceIte, CommField.zero_mul, CommField.mul_zero, CommField.sub_self]
        rw [finSum_congr (g := fun _ => 0) fun w => by split <;> simp [CommField.zero_mul]]
        exact finSum_zero
    rw [edgeSum_congr hinner, edgeSum_ite_eq e0]
    split <;> rfl
  · simp only [triangleLift, edgeSumVec_edge, finSumVec_edge, hev0, hve0, hee0, hvv0]
    have hinner : ∀ e : Edge G,
        finSum (fun w => (if e.v < w ∧ G.adj e.u w ∧ G.adj e.v w then
          GraphLieAlg.smul ((if e0 = e then (1 : K) else 0) * kronecker w0 w - (0 : K) * 0)
            (ψ.toFun (GraphLieAlg.edgeBasis e) (GraphLieAlg.vertBasis w))
        else 0).edge i) =
        if e = e0 then
          (if e0.v < w0 ∧ G.adj e0.u w0 ∧ G.adj e0.v w0 then
            (ψ.toFun (GraphLieAlg.edgeBasis e0) (GraphLieAlg.vertBasis w0)).edge i
          else 0)
        else 0 := by
      intro e
      by_cases he : e = e0
      · subst he
        simp only [↓reduceIte, CommField.mul_zero, CommField.sub_zero, CommField.one_mul]
        have hw : ∀ w : Fin n,
            (if e.v < w ∧ G.adj e.u w ∧ G.adj e.v w then
              GraphLieAlg.smul (kronecker w0 w) (ψ.toFun (GraphLieAlg.edgeBasis e) (GraphLieAlg.vertBasis w))
            else 0).edge i =
            if w = w0 then
              (if e.v < w ∧ G.adj e.u w ∧ G.adj e.v w then
                (ψ.toFun (GraphLieAlg.edgeBasis e) (GraphLieAlg.vertBasis w)).edge i
              else 0)
            else 0 := by
          intro w
          by_cases hww : w = w0
          · subst hww; split <;> simp [kronecker, CommField.one_mul]
          · have hne : w0 ≠ w := fun h => hww h.symm
            split <;> simp [kronecker, hne, CommField.zero_mul]
        rw [finSum_congr hw]
        exact finSum_ite_eq w0 _
      · have he' : e0 ≠ e := fun h => he h.symm
        simp only [he, he', ↓reduceIte, CommField.zero_mul, CommField.mul_zero, CommField.sub_self]
        rw [finSum_congr (g := fun _ => 0) fun w => by split <;> simp [CommField.zero_mul]]
        exact finSum_zero
    rw [edgeSum_congr hinner, edgeSum_ite_eq e0]
    split <;> rfl

theorem triangleLift_edge_edge (ψ : BilinMap G K) (e₁ e₂ : Edge G) :
    (triangleLift G ψ).toFun (GraphLieAlg.edgeBasis e₁) (GraphLieAlg.edgeBasis e₂) = 0 := by
  ext i <;>
  · simp only [triangleLift, GraphLieAlg.edgeBasis, edgeSumVec_vert, edgeSumVec_edge,
      finSumVec_vert, finSumVec_edge, GraphLieAlg.zero_vert, GraphLieAlg.zero_edge]
    rw [edgeSum_congr (g := fun _ => 0) fun e => by
      rw [finSum_congr (g := fun _ => 0) fun w => by
        split <;> simp [CommField.mul_zero, CommField.zero_mul, CommField.sub_self]]
      exact finSum_zero]
    exact edgeSum_zero

/-- Helper: trilinear equality on `n_G^3` follows from equality on basis triples. -/
theorem d2Leibniz_eq_of_basis {ψ₁ ψ₂ : BilinMap G K}
    (hVVV : ∀ a b c : Fin n,
      d2Leibniz ψ₁ (GraphLieAlg.vertBasis a) (GraphLieAlg.vertBasis b) (GraphLieAlg.vertBasis c) =
      d2Leibniz ψ₂ (GraphLieAlg.vertBasis a) (GraphLieAlg.vertBasis b) (GraphLieAlg.vertBasis c))
    (hE1 : ∀ e : Edge G, ∀ y z : GraphLieAlg G K,
      d2Leibniz ψ₁ (GraphLieAlg.edgeBasis e) y z = d2Leibniz ψ₂ (GraphLieAlg.edgeBasis e) y z)
    (hE2 : ∀ x : GraphLieAlg G K, ∀ e : Edge G, ∀ z : GraphLieAlg G K,
      d2Leibniz ψ₁ x (GraphLieAlg.edgeBasis e) z = d2Leibniz ψ₂ x (GraphLieAlg.edgeBasis e) z)
    (hE3 : ∀ x y : GraphLieAlg G K, ∀ e : Edge G,
      d2Leibniz ψ₁ x y (GraphLieAlg.edgeBasis e) = d2Leibniz ψ₂ x y (GraphLieAlg.edgeBasis e)) :
    ∀ x y z : GraphLieAlg G K, d2Leibniz ψ₁ x y z = d2Leibniz ψ₂ x y z := by
  have map_finSum_x : ∀ (ψ : BilinMap G K) {m : Nat} (f : Fin m → GraphLieAlg G K) y z,
      d2Leibniz ψ (finSumVec f) y z = finSumVec fun i => d2Leibniz ψ (f i) y z := by
    intro ψ m; induction m with
    | zero => intro _ y z; unfold finSumVec d2Leibniz; simp [ψ.map_zero_left, GraphLieAlg.bracket_zero_left, GraphLieAlg.zero_add, GraphLieAlg.sub_self]
    | succ k ih => intro f y z; simp only [finSumVec]; rw [d2Leibniz_add_x, ih]
  have map_finSum_y : ∀ (ψ : BilinMap G K) x {m : Nat} (f : Fin m → GraphLieAlg G K) z,
      d2Leibniz ψ x (finSumVec f) z = finSumVec fun i => d2Leibniz ψ x (f i) z := by
    intro ψ x m; induction m with
    | zero => intro _ z; unfold finSumVec d2Leibniz; simp [ψ.map_zero_left, ψ.map_zero_right, GraphLieAlg.bracket_zero_left, GraphLieAlg.bracket_zero_right, GraphLieAlg.zero_add, GraphLieAlg.sub_self]
    | succ k ih => intro f z; simp only [finSumVec]; rw [d2Leibniz_add_y, ih]
  have map_finSum_z : ∀ (ψ : BilinMap G K) x y {m : Nat} (f : Fin m → GraphLieAlg G K),
      d2Leibniz ψ x y (finSumVec f) = finSumVec fun i => d2Leibniz ψ x y (f i) := by
    intro ψ x y m; induction m with
    | zero => intro _; unfold finSumVec d2Leibniz; simp [ψ.map_zero_left, ψ.map_zero_right, GraphLieAlg.bracket_zero_left, GraphLieAlg.bracket_zero_right, GraphLieAlg.zero_add, GraphLieAlg.sub_self]
    | succ k ih => intro f; simp only [finSumVec]; rw [d2Leibniz_add_z, ih]
  have map_edgeSum_x : ∀ (ψ : BilinMap G K) (f : Edge G → GraphLieAlg G K) y z,
      d2Leibniz ψ (edgeSumVec f) y z = edgeSumVec fun e => d2Leibniz ψ (f e) y z := by
    intro ψ f y z; unfold edgeSumVec; rw [map_finSum_x]; congr 1; funext i
    rw [map_finSum_x]; congr 1; funext j; split
    · rfl
    · unfold d2Leibniz; simp [ψ.map_zero_left, GraphLieAlg.bracket_zero_left, GraphLieAlg.zero_add, GraphLieAlg.sub_self]
  have map_edgeSum_y : ∀ (ψ : BilinMap G K) x (f : Edge G → GraphLieAlg G K) z,
      d2Leibniz ψ x (edgeSumVec f) z = edgeSumVec fun e => d2Leibniz ψ x (f e) z := by
    intro ψ x f z; unfold edgeSumVec; rw [map_finSum_y]; congr 1; funext i
    rw [map_finSum_y]; congr 1; funext j; split
    · rfl
    · unfold d2Leibniz; simp [ψ.map_zero_left, ψ.map_zero_right, GraphLieAlg.bracket_zero_left, GraphLieAlg.bracket_zero_right, GraphLieAlg.zero_add, GraphLieAlg.sub_self]
  have map_edgeSum_z : ∀ (ψ : BilinMap G K) x y (f : Edge G → GraphLieAlg G K),
      d2Leibniz ψ x y (edgeSumVec f) = edgeSumVec fun e => d2Leibniz ψ x y (f e) := by
    intro ψ x y f; unfold edgeSumVec; rw [map_finSum_z]; congr 1; funext i
    rw [map_finSum_z]; congr 1; funext j; split
    · rfl
    · unfold d2Leibniz; simp [ψ.map_zero_left, ψ.map_zero_right, GraphLieAlg.bracket_zero_left, GraphLieAlg.bracket_zero_right, GraphLieAlg.zero_add, GraphLieAlg.sub_self]
  intro x y z
  conv => lhs; rw [GraphLieAlg.basis_decomp x]
  conv => rhs; rw [GraphLieAlg.basis_decomp x]
  rw [d2Leibniz_add_x, d2Leibniz_add_x, map_finSum_x, map_finSum_x, map_edgeSum_x, map_edgeSum_x]
  congr 1
  · congr 1; funext a
    rw [d2Leibniz_smul_x, d2Leibniz_smul_x]
    congr 1
    conv => lhs; rw [GraphLieAlg.basis_decomp y]
    conv => rhs; rw [GraphLieAlg.basis_decomp y]
    rw [d2Leibniz_add_y, d2Leibniz_add_y, map_finSum_y, map_finSum_y, map_edgeSum_y, map_edgeSum_y]
    congr 1
    · congr 1; funext b
      rw [d2Leibniz_smul_y, d2Leibniz_smul_y]
      congr 1
      conv => lhs; rw [GraphLieAlg.basis_decomp z]
      conv => rhs; rw [GraphLieAlg.basis_decomp z]
      rw [d2Leibniz_add_z, d2Leibniz_add_z, map_finSum_z, map_finSum_z, map_edgeSum_z, map_edgeSum_z]
      congr 1
      · congr 1; funext c
        rw [d2Leibniz_smul_z, d2Leibniz_smul_z, hVVV a b c]
      · congr 1; funext e
        rw [d2Leibniz_smul_z, d2Leibniz_smul_z, hE3 _ _ e]
    · congr 1; funext e
      rw [d2Leibniz_smul_y, d2Leibniz_smul_y, hE2 _ e _]
  · congr 1; funext e
    rw [d2Leibniz_smul_x, d2Leibniz_smul_x, hE1 e _ _]

/-- **Theorem 2c (Universal Pirashvili Splitting for Adjoint Coefficients)**:
For every finite simple graph `G` and every `ψ ∈ H^0_rel(n_G, n_G)`, the explicit
alternating 2-cochain `η = triangleLift G ψ` satisfies `d^2(η) = d^2(ψ)`, hence
`ψ - η ∈ ZL^2(n_G, n_G)`. Thus Pirashvili's connecting homomorphism
`δ : H^0_rel(n_G, n_G) → H^3_CE(n_G, n_G)` vanishes identically for all graphs `G`. -/
theorem universal_pirashvili_splitting {ψ : BilinMap G K} (hψ : IsPirashviliRel0 G ψ) :
    IsAlternatingBilin (triangleLift G ψ) ∧
    IsLeibniz2Cocycle G (ψ.sub (triangleLift G ψ)) := by
  refine ⟨triangleLift_isAlternating ψ, fun x y z => ?_⟩
  rw [d2Leibniz_sub]
  suffices heq : d2Leibniz ψ x y z = d2Leibniz (triangleLift G ψ) x y z by
    rw [heq, GraphLieAlg.sub_self]
  rcases (isPirashviliRel0_iff_central_inv ψ).mp hψ with ⟨hsym, hcent, hinv⟩
  let η := triangleLift G ψ
  have hη_alt : IsAlternatingBilin η := triangleLift_isAlternating ψ
  have hη_skew : ∀ a b, η.toFun a b = -(η.toFun b a) := by
    intro a b
    have h0 := hη_alt (a + b)
    rw [η.map_add_left, η.map_add_right, η.map_add_right, hη_alt a, hη_alt b,
        GraphLieAlg.zero_add, GraphLieAlg.add_zero] at h0
    ext i
    · exact CommField.eq_neg_of_add_eq_zero (congrArg (fun v => v.vert i) h0)
    · exact CommField.eq_neg_of_add_eq_zero (congrArg (fun v => v.edge i) h0)
  have hη_cent : ∀ a b, GraphLieAlg.IsCentral (η.toFun a b) := triangleLift_isCentral hcent
  have hη_br_e : ∀ a b : GraphLieAlg G K, ∀ e : Edge G,
      η.toFun (GraphLieAlg.bracket a b) (GraphLieAlg.edgeBasis e) = 0 := by
    intro a b e
    rw [GraphLieAlg.bracket_decomp a b]
    -- Each [vertBasis u, vertBasis v] is 0 or ± edgeBasis e', and η(e', e) = 0!
    have h0 : ∀ u v : Fin n, η.toFun (GraphLieAlg.bracket (GraphLieAlg.vertBasis u) (GraphLieAlg.vertBasis v))
        (GraphLieAlg.edgeBasis e) = 0 := by
      intro u v
      by_cases hadj : G.adj u v
      · by_cases hlt : u < v
        · let e' : Edge G := ⟨(u, v), ⟨hlt, hadj⟩⟩
          rw [GraphLieAlg.bracket_vertBasis_of_lt_adj hlt hadj]; exact triangleLift_edge_edge ψ e' e
        · have hlt' : v < u := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt)
            (Fin.val_ne_of_ne (G.ne_of_adj hadj).symm)
          let e' : Edge G := ⟨(v, u), ⟨hlt', G.symm hadj⟩⟩
          rw [GraphLieAlg.bracket_antisymm (GraphLieAlg.vertBasis u) (GraphLieAlg.vertBasis v),
              GraphLieAlg.bracket_vertBasis_of_lt_adj hlt' (G.symm hadj), η.map_neg_left,
              triangleLift_edge_edge ψ e' e, GraphLieAlg.neg_zero]
      · rw [GraphLieAlg.bracket_vertBasis_of_not_adj hadj, η.map_zero_left]
    rw [η.map_finSumVec_left]
    ext i <;>
    · simp only [finSumVec_vert, finSumVec_edge, GraphLieAlg.zero_vert, GraphLieAlg.zero_edge]
      rw [finSum_congr (g := fun _ => 0) fun u => by
        rw [η.map_finSumVec_left]
        simp only [finSumVec_vert, finSumVec_edge]
        rw [finSum_congr (g := fun _ => 0) fun v => by
          rw [η.map_smul_left, h0 u v, GraphLieAlg.smul_zero]; rfl]
        exact finSum_zero]
      exact finSum_zero
  -- Both d2Leibniz ψ and d2Leibniz η vanish whenever any argument is an edgeBasis e!
  have hψ_e_all : ∀ a b : GraphLieAlg G K, ∀ e : Edge G,
      ψ.toFun (GraphLieAlg.edgeBasis e) (GraphLieAlg.bracket a b) = 0 := by
    intro a b e
    have hi := hinv (GraphLieAlg.vertBasis e.u) (GraphLieAlg.bracket a b) (GraphLieAlg.vertBasis e.v)
    rw [GraphLieAlg.bracket_vertBasis_edge, GraphLieAlg.bracket_two_step, ψ.map_zero_right,
        GraphLieAlg.add_zero] at hi
    exact hi
  have hη_d2_simp : ∀ a b c : GraphLieAlg G K,
      d2Leibniz η a b c =
        η.toFun a (GraphLieAlg.bracket b c) +
        η.toFun (GraphLieAlg.bracket a c) b -
        η.toFun (GraphLieAlg.bracket a b) c := by
    intro a b c
    unfold d2Leibniz
    have hc1 : GraphLieAlg.bracket a (η.toFun b c) = 0 := by
      rw [GraphLieAlg.bracket_antisymm, hη_cent b c a, GraphLieAlg.neg_zero]
    rw [hc1, hη_cent a c b, hη_cent a b c]
    ext i <;> simp [CommField.add_zero, CommField.sub_zero, CommField.zero_add]
  have hE1 : ∀ e : Edge G, ∀ a b : GraphLieAlg G K,
      d2Leibniz ψ (GraphLieAlg.edgeBasis e) a b = d2Leibniz η (GraphLieAlg.edgeBasis e) a b := by
    intro e a b
    rw [d2Leibniz_of_isPirashviliRel0 hψ, hψ_e_all a b e, GraphLieAlg.neg_zero,
        hη_d2_simp, GraphLieAlg.bracket_edgeBasis_left, GraphLieAlg.bracket_edgeBasis_left,
        η.map_zero_left, η.map_zero_left, hη_skew, hη_br_e a b e, GraphLieAlg.neg_zero]
    ext i <;> simp [CommField.add_zero, CommField.sub_zero]
  have hE2 : ∀ a : GraphLieAlg G K, ∀ e : Edge G, ∀ b : GraphLieAlg G K,
      d2Leibniz ψ a (GraphLieAlg.edgeBasis e) b = d2Leibniz η a (GraphLieAlg.edgeBasis e) b := by
    intro a e b
    rw [d2Leibniz_of_isPirashviliRel0 hψ, GraphLieAlg.bracket_edgeBasis_left, ψ.map_zero_right,
        GraphLieAlg.neg_zero, hη_d2_simp, GraphLieAlg.bracket_edgeBasis_left,
        GraphLieAlg.bracket_edgeBasis_right, η.map_zero_right, η.map_zero_left, hη_br_e a b e]
    ext i <;> simp [CommField.add_zero, CommField.sub_zero]
  have hE3 : ∀ a b : GraphLieAlg G K, ∀ e : Edge G,
      d2Leibniz ψ a b (GraphLieAlg.edgeBasis e) = d2Leibniz η a b (GraphLieAlg.edgeBasis e) := by
    intro a b e
    rw [d2Leibniz_of_isPirashviliRel0 hψ, GraphLieAlg.bracket_edgeBasis_right, ψ.map_zero_right,
        GraphLieAlg.neg_zero, hη_d2_simp, GraphLieAlg.bracket_edgeBasis_right,
        GraphLieAlg.bracket_edgeBasis_right, η.map_zero_right, η.map_zero_left, hη_br_e a b e]
    ext i <;> simp [CommField.add_zero, CommField.sub_zero]
  -- Both d2Leibniz ψ and d2Leibniz η are completely skew-symmetric on V × V × V!
  have hη_d2_skew12 : ∀ a b c : GraphLieAlg G K, d2Leibniz η a b c = -(d2Leibniz η b a c) := by
    intro a b c
    rw [hη_d2_simp, hη_d2_simp, GraphLieAlg.bracket_antisymm b a, η.map_neg_left,
        hη_skew b (GraphLieAlg.bracket a c), hη_skew (GraphLieAlg.bracket b c) a]
    ext i <;>
    · simp only [GraphLieAlg.add_vert, GraphLieAlg.add_edge, GraphLieAlg.sub_vert,
        GraphLieAlg.sub_edge, GraphLieAlg.neg_vert, GraphLieAlg.neg_edge,
        CommField.sub_eq_add_neg, CommField.neg_add, CommField.neg_neg]
      congr 1
      rw [CommField.add_comm]
  have hη_d2_skew23 : ∀ a b c : GraphLieAlg G K, d2Leibniz η a b c = -(d2Leibniz η a c b) := by
    intro a b c
    rw [hη_d2_simp, hη_d2_simp, GraphLieAlg.bracket_antisymm c b, η.map_neg_right]
    have h3 : ∀ p q r : K, p + q + -r = p + -r + q := by
      intro p q r; rw [CommField.add_assoc, CommField.add_comm q (-r), ← CommField.add_assoc]
    ext i <;>
    · simp only [GraphLieAlg.add_vert, GraphLieAlg.add_edge, GraphLieAlg.sub_vert,
        GraphLieAlg.sub_edge, GraphLieAlg.neg_vert, GraphLieAlg.neg_edge,
        CommField.sub_eq_add_neg, CommField.neg_add, CommField.neg_neg]
      exact h3 _ _ _
  have hordered : ∀ a b c : Fin n, a < b → b < c →
      d2Leibniz ψ (GraphLieAlg.vertBasis a) (GraphLieAlg.vertBasis b) (GraphLieAlg.vertBasis c) =
      d2Leibniz η (GraphLieAlg.vertBasis a) (GraphLieAlg.vertBasis b) (GraphLieAlg.vertBasis c) := by
    intro a b c hab hbc
    have hac : a < c := Nat.lt_trans hab hbc
    rw [d2Leibniz_of_isPirashviliRel0 hψ, hη_d2_simp]
    have hterm1 : η.toFun (GraphLieAlg.vertBasis a)
        (GraphLieAlg.bracket (GraphLieAlg.vertBasis b) (GraphLieAlg.vertBasis c)) = 0 := by
      by_cases h_bc : G.adj b c
      · let e_bc : Edge G := ⟨(b, c), ⟨hbc, h_bc⟩⟩
        rw [GraphLieAlg.bracket_vertBasis_of_lt_adj hbc h_bc, hη_skew, triangleLift_edge_vert]
        have hnot : ¬ (c < a) := Nat.not_lt.mpr (Nat.le_of_lt hac)
        simp [Edge.v, hnot, GraphLieAlg.neg_zero]
      · rw [GraphLieAlg.bracket_vertBasis_of_not_adj h_bc, η.map_zero_right]
    have hterm2 : η.toFun (GraphLieAlg.bracket (GraphLieAlg.vertBasis a) (GraphLieAlg.vertBasis c))
        (GraphLieAlg.vertBasis b) = 0 := by
      by_cases h_ac : G.adj a c
      · rw [GraphLieAlg.bracket_vertBasis_of_lt_adj hac h_ac, triangleLift_edge_vert]
        have hnot : ¬ (c < b) := Nat.not_lt.mpr (Nat.le_of_lt hbc)
        simp [Edge.v, hnot]
      · rw [GraphLieAlg.bracket_vertBasis_of_not_adj h_ac, η.map_zero_left]
    rw [hterm1, hterm2]
    have hsimp_rhs : (0 : GraphLieAlg G K) + 0 -
        η.toFun (GraphLieAlg.bracket (GraphLieAlg.vertBasis a) (GraphLieAlg.vertBasis b)) (GraphLieAlg.vertBasis c) =
        -(η.toFun (GraphLieAlg.bracket (GraphLieAlg.vertBasis a) (GraphLieAlg.vertBasis b)) (GraphLieAlg.vertBasis c)) := by
      ext i <;> simp [CommField.zero_add, CommField.zero_sub]
    rw [hsimp_rhs]
    congr 1
    by_cases h_ab : G.adj a b
    · rw [GraphLieAlg.bracket_vertBasis_of_lt_adj hab h_ab, triangleLift_edge_vert]
      by_cases htri : G.adj a c ∧ G.adj b c
      · simp only [Edge.u, Edge.v, hbc, htri.1, htri.2, ↓reduceIte, and_self]
        have hi := hinv (GraphLieAlg.vertBasis a) (GraphLieAlg.vertBasis c) (GraphLieAlg.vertBasis b)
        rw [GraphLieAlg.bracket_vertBasis_of_lt_adj hab h_ab,
            GraphLieAlg.bracket_antisymm (GraphLieAlg.vertBasis c) (GraphLieAlg.vertBasis b),
            ψ.map_neg_right] at hi
        ext i
        · exact (CommField.eq_of_sub_eq_zero (by rw [CommField.sub_eq_add_neg]; exact congrArg (fun v => v.vert i) hi)).symm
        · exact (CommField.eq_of_sub_eq_zero (by rw [CommField.sub_eq_add_neg]; exact congrArg (fun v => v.edge i) hi)).symm
      · simp only [Edge.u, Edge.v, hbc, htri, ↓reduceIte, and_false]
        by_cases h_bc : G.adj b c
        · have h_nac : ¬ G.adj a c := fun h => htri ⟨h, h_bc⟩
          have hi := hinv (GraphLieAlg.vertBasis a) (GraphLieAlg.vertBasis b) (GraphLieAlg.vertBasis c)
          rw [GraphLieAlg.bracket_vertBasis_of_not_adj h_nac, ψ.map_zero_left,
              GraphLieAlg.zero_add] at hi
          exact hi
        · rw [GraphLieAlg.bracket_vertBasis_of_not_adj h_bc, ψ.map_zero_right]
    · rw [GraphLieAlg.bracket_vertBasis_of_not_adj h_ab, η.map_zero_left]
      have hi := hinv (GraphLieAlg.vertBasis a) (GraphLieAlg.vertBasis c) (GraphLieAlg.vertBasis b)
      rw [GraphLieAlg.bracket_vertBasis_of_not_adj h_ab, ψ.map_zero_left, GraphLieAlg.zero_add,
          GraphLieAlg.bracket_antisymm (GraphLieAlg.vertBasis c) (GraphLieAlg.vertBasis b),
          ψ.map_neg_right] at hi
      ext i
      · exact (CommField.neg_eq_zero_iff _).mp (congrArg (fun v => v.vert i) hi)
      · exact (CommField.neg_eq_zero_iff _).mp (congrArg (fun v => v.edge i) hi)
  -- Reduce arbitrary (a, b, c) to ordered a < b < c by skew-symmetry!
  have hVVV : ∀ a b c : Fin n,
      d2Leibniz ψ (GraphLieAlg.vertBasis a) (GraphLieAlg.vertBasis b) (GraphLieAlg.vertBasis c) =
      d2Leibniz η (GraphLieAlg.vertBasis a) (GraphLieAlg.vertBasis b) (GraphLieAlg.vertBasis c) := by
    intro a b c
    by_cases hab : a = b
    · subst hab
      rw [vec_eq_zero_of_eq_neg (hψ.2.1 _ _ _), vec_eq_zero_of_eq_neg (hη_d2_skew12 _ _ _)]
    · by_cases hbc : b = c
      · subst hbc
        rw [vec_eq_zero_of_eq_neg (hψ.2.2 _ _ _), vec_eq_zero_of_eq_neg (hη_d2_skew23 _ _ _)]
      · by_cases hac : a = c
        · subst hac
          have h1 : d2Leibniz ψ (GraphLieAlg.vertBasis a) (GraphLieAlg.vertBasis b) (GraphLieAlg.vertBasis a) = 0 := by
            rw [hψ.2.1]
            exact by rw [vec_eq_zero_of_eq_neg (hψ.2.2 _ _ _), GraphLieAlg.neg_zero]
          have h2 : d2Leibniz η (GraphLieAlg.vertBasis a) (GraphLieAlg.vertBasis b) (GraphLieAlg.vertBasis a) = 0 := by
            rw [hη_d2_skew12]
            exact by rw [vec_eq_zero_of_eq_neg (hη_d2_skew23 _ _ _), GraphLieAlg.neg_zero]
          rw [h1, h2]
        · rcases SimpleGraph.fin_lt_or_gt hab with h_ab | h_ba
          · rcases SimpleGraph.fin_lt_or_gt hbc with h_bc | h_cb
            · exact hordered a b c h_ab h_bc
            · rcases SimpleGraph.fin_lt_or_gt hac with h_ac | h_ca
              · rw [hψ.2.2, hη_d2_skew23, hordered a c b h_ac h_cb]
              · rw [hψ.2.2, hη_d2_skew23, hψ.2.1, hη_d2_skew12, hordered c a b h_ca h_ab]
          · rcases SimpleGraph.fin_lt_or_gt hac with h_ac | h_ca
            · rw [hψ.2.1, hη_d2_skew12, hordered b a c h_ba h_ac]
            · rcases SimpleGraph.fin_lt_or_gt hbc with h_bc | h_cb
              · rw [hψ.2.1, hη_d2_skew12, hψ.2.2, hη_d2_skew23, hordered b c a h_bc h_ca]
              · rw [hψ.2.1, hη_d2_skew12, hψ.2.2, hη_d2_skew23, hψ.2.1, hη_d2_skew12,
                    hordered c b a h_cb h_ba]
  exact d2Leibniz_eq_of_basis hVVV hE1 hE2 hE3 x y z

/-- **Theorem 2d (Fialowski–Magnin–Mandal Coupled-Cocycle Rigidity / Triangle-Free Criterion)**:
For every finite simple graph `G`, every adjoint Leibniz 2-cocycle `φ ∈ ZL^2(n_G, n_G)` splits
as a sum `φ_Lie + φ_sym` of a Lie 2-cocycle and a symmetric Leibniz 2-cocycle (i.e. the coupled
cocycle space vanishes: `C(n_G) = 0`) if and only if `G` is triangle-free. -/
theorem triangleFree_iff_no_coupled_leibniz :
    G.IsTriangleFree ↔
      ∀ φ : BilinMap G K, IsLeibniz2Cocycle G φ →
        ∃ (φ_lie φ_sym : BilinMap G K),
          IsLie2Cocycle G φ_lie ∧ IsSymLeibniz2Cocycle G φ_sym ∧ φ = φ_lie.add φ_sym := by
  constructor
  · intro htf φ hφ
    -- Split φ = φ_alt + φ_sym where φ_alt(x, y) = 1/2 (φ(x, y) - φ(y, x)), φ_sym(x, y) = 1/2 (φ(x, y) + φ(y, x))
    let φ_alt : BilinMap G K :=
      { toFun := fun x y => GraphLieAlg.smul FieldNotTwo.half (φ.toFun x y - φ.toFun y x)
        map_add_left := fun x₁ x₂ y => by
          rw [φ.map_add_left, φ.map_add_right]
          ext i <;>
          · simp only [GraphLieAlg.smul_vert, GraphLieAlg.smul_edge, GraphLieAlg.add_vert,
              GraphLieAlg.add_edge, GraphLieAlg.sub_vert, GraphLieAlg.sub_edge,
              CommField.sub_eq_add_neg, CommField.neg_add, CommField.left_distrib]
            exact CommField.add_add_add_comm _ _ _ _
        map_add_right := fun x y₁ y₂ => by
          rw [φ.map_add_right, φ.map_add_left]
          ext i <;>
          · simp only [GraphLieAlg.smul_vert, GraphLieAlg.smul_edge, GraphLieAlg.add_vert,
              GraphLieAlg.add_edge, GraphLieAlg.sub_vert, GraphLieAlg.sub_edge,
              CommField.sub_eq_add_neg, CommField.neg_add, CommField.left_distrib]
            exact CommField.add_add_add_comm _ _ _ _
        map_smul_left := fun c x y => by
          rw [φ.map_smul_left, φ.map_smul_right]
          have hm : ∀ a b : K, FieldNotTwo.half * (c * a - c * b) = c * (FieldNotTwo.half * (a - b)) := by
            intro a b; rw [CommField.sub_eq_add_neg, CommField.sub_eq_add_neg, ← CommField.mul_neg,
              ← CommField.left_distrib, ← CommField.mul_assoc, CommField.mul_comm FieldNotTwo.half c,
              CommField.mul_assoc]
          ext i <;> simp only [GraphLieAlg.smul_vert, GraphLieAlg.smul_edge, GraphLieAlg.sub_vert,
            GraphLieAlg.sub_edge] <;> exact hm _ _
        map_smul_right := fun c x y => by
          rw [φ.map_smul_right, φ.map_smul_left]
          have hm : ∀ a b : K, FieldNotTwo.half * (c * a - c * b) = c * (FieldNotTwo.half * (a - b)) := by
            intro a b; rw [CommField.sub_eq_add_neg, CommField.sub_eq_add_neg, ← CommField.mul_neg,
              ← CommField.left_distrib, ← CommField.mul_assoc, CommField.mul_comm FieldNotTwo.half c,
              CommField.mul_assoc]
          ext i <;> simp only [GraphLieAlg.smul_vert, GraphLieAlg.smul_edge, GraphLieAlg.sub_vert,
            GraphLieAlg.sub_edge] <;> exact hm _ _ }
    let φ_sym : BilinMap G K :=
      { toFun := fun x y => GraphLieAlg.smul FieldNotTwo.half (φ.toFun x y + φ.toFun y x)
        map_add_left := fun x₁ x₂ y => by
          rw [φ.map_add_left, φ.map_add_right]
          ext i <;>
          · simp only [GraphLieAlg.smul_vert, GraphLieAlg.smul_edge, GraphLieAlg.add_vert,
              GraphLieAlg.add_edge, CommField.left_distrib]
            exact CommField.add_add_add_comm _ _ _ _
        map_add_right := fun x y₁ y₂ => by
          rw [φ.map_add_right, φ.map_add_left]
          ext i <;>
          · simp only [GraphLieAlg.smul_vert, GraphLieAlg.smul_edge, GraphLieAlg.add_vert,
              GraphLieAlg.add_edge, CommField.left_distrib]
            exact CommField.add_add_add_comm _ _ _ _
        map_smul_left := fun c x y => by
          rw [φ.map_smul_left, φ.map_smul_right]
          have hm : ∀ a b : K, FieldNotTwo.half * (c * a + c * b) = c * (FieldNotTwo.half * (a + b)) := by
            intro a b; rw [← CommField.left_distrib, ← CommField.mul_assoc,
              CommField.mul_comm FieldNotTwo.half c, CommField.mul_assoc]
          ext i <;> simp only [GraphLieAlg.smul_vert, GraphLieAlg.smul_edge, GraphLieAlg.add_vert,
            GraphLieAlg.add_edge] <;> exact hm _ _
        map_smul_right := fun c x y => by
          rw [φ.map_smul_right, φ.map_smul_left]
          have hm : ∀ a b : K, FieldNotTwo.half * (c * a + c * b) = c * (FieldNotTwo.half * (a + b)) := by
            intro a b; rw [← CommField.left_distrib, ← CommField.mul_assoc,
              CommField.mul_comm FieldNotTwo.half c, CommField.mul_assoc]
          ext i <;> simp only [GraphLieAlg.smul_vert, GraphLieAlg.smul_edge, GraphLieAlg.add_vert,
            GraphLieAlg.add_edge] <;> exact hm _ _ }
    have hsplit : φ = φ_alt.add φ_sym := by
      ext x y i
      · simp only [BilinMap.add, φ_alt, φ_sym, GraphLieAlg.add_vert, GraphLieAlg.smul_vert,
          GraphLieAlg.sub_vert]
        rw [CommField.add_comm]
        exact (FieldNotTwo.half_mul_add_sub _ _).symm
      · simp only [BilinMap.add, φ_alt, φ_sym, GraphLieAlg.add_edge, GraphLieAlg.smul_edge,
          GraphLieAlg.sub_edge]
        rw [CommField.add_comm]
        exact (FieldNotTwo.half_mul_add_sub _ _).symm
    have halt : IsAlternatingBilin φ_alt := fun x => by
      simp only [φ_alt, GraphLieAlg.sub_self, GraphLieAlg.smul_zero]
    have hsym : IsSymBilin φ_sym := fun x y => by
      simp only [φ_sym, GraphLieAlg.add_comm]
    -- Since φ = φ_alt + φ_sym has d^2 φ = 0 and d^2(φ_alt) is completely alternating,
    -- d^2(φ_sym) = -d^2(φ_alt) is completely alternating, so φ_sym ∈ H^0_rel!
    have hd_sum : ∀ x y z, d2Leibniz φ_sym x y z = -(d2Leibniz φ_alt x y z) := by
      intro x y z
      have h0 := hφ x y z
      rw [hsplit, d2Leibniz_add] at h0
      ext i
      · exact (CommField.neg_eq_of_add_eq_zero (congrArg (fun v => v.vert i) h0)).symm
      · exact (CommField.neg_eq_of_add_eq_zero (congrArg (fun v => v.edge i) h0)).symm
    have halt_skew : ∀ a b, φ_alt.toFun a b = -(φ_alt.toFun b a) := fun a b => by
      ext i <;> simp only [φ_alt, GraphLieAlg.smul_vert, GraphLieAlg.smul_edge, GraphLieAlg.sub_vert,
        GraphLieAlg.sub_edge, GraphLieAlg.neg_vert, GraphLieAlg.neg_edge,
        ← CommField.mul_neg, CommField.neg_sub]
    have hd_alt_skew12 : ∀ x y z, d2Leibniz φ_alt x y z = -(d2Leibniz φ_alt y x z) := by
      intro x y z
      have hb1 : GraphLieAlg.bracket y (φ_alt.toFun x z) = -(GraphLieAlg.bracket (φ_alt.toFun x z) y) :=
        GraphLieAlg.bracket_antisymm _ _
      have hb2 : GraphLieAlg.bracket (φ_alt.toFun y z) x = -(GraphLieAlg.bracket x (φ_alt.toFun y z)) :=
        GraphLieAlg.bracket_antisymm _ _
      have hb3 : GraphLieAlg.bracket (φ_alt.toFun y x) z = -(GraphLieAlg.bracket (φ_alt.toFun x y) z) := by
        rw [halt_skew y x, GraphLieAlg.bracket_neg_left]
      have hf1 : φ_alt.toFun y (GraphLieAlg.bracket x z) = -(φ_alt.toFun (GraphLieAlg.bracket x z) y) :=
        halt_skew _ _
      have hf2 : φ_alt.toFun (GraphLieAlg.bracket y z) x = -(φ_alt.toFun x (GraphLieAlg.bracket y z)) :=
        halt_skew _ _
      have hf3 : φ_alt.toFun (GraphLieAlg.bracket y x) z = -(φ_alt.toFun (GraphLieAlg.bracket x y) z) := by
        rw [GraphLieAlg.bracket_antisymm y x, φ_alt.map_neg_left]
      unfold d2Leibniz
      rw [hb1, hb2, hb3, hf1, hf2, hf3]
      have hcomm3 : ∀ a b c : K, a + b + -c = b + a + -c := by
        intro a b c; rw [CommField.add_comm a b]
      ext i <;>
      · simp only [GraphLieAlg.add_vert, GraphLieAlg.add_edge, GraphLieAlg.sub_vert,
          GraphLieAlg.sub_edge, GraphLieAlg.neg_vert, GraphLieAlg.neg_edge,
          CommField.sub_eq_add_neg, CommField.neg_add, CommField.neg_neg]
        congr 1 <;> exact hcomm3 _ _ _
    have hd_alt_skew23 : ∀ x y z, d2Leibniz φ_alt x y z = -(d2Leibniz φ_alt x z y) := by
      intro x y z
      have hb1 : GraphLieAlg.bracket x (φ_alt.toFun z y) = -(GraphLieAlg.bracket x (φ_alt.toFun y z)) := by
        rw [halt_skew z y, GraphLieAlg.bracket_neg_right]
      have hf1 : φ_alt.toFun x (GraphLieAlg.bracket z y) = -(φ_alt.toFun x (GraphLieAlg.bracket y z)) := by
        rw [GraphLieAlg.bracket_antisymm z y, φ_alt.map_neg_right]
      unfold d2Leibniz
      rw [hb1, hf1]
      have h3 : ∀ a b c : K, a + b + -c = a + -c + b := by
        intro a b c; rw [CommField.add_assoc, CommField.add_comm b (-c), ← CommField.add_assoc]
      ext i <;>
      · simp only [GraphLieAlg.add_vert, GraphLieAlg.add_edge, GraphLieAlg.sub_vert,
          GraphLieAlg.sub_edge, GraphLieAlg.neg_vert, GraphLieAlg.neg_edge,
          CommField.sub_eq_add_neg, CommField.neg_add, CommField.neg_neg]
        congr 1 <;> exact h3 _ _ _
    have hsym_rel : IsPirashviliRel0 G φ_sym :=
      ⟨hsym,
       fun x y z => by rw [hd_sum x y z, hd_sum y x z, hd_alt_skew12 x y z, GraphLieAlg.neg_neg],
       fun x y z => by rw [hd_sum x y z, hd_sum x z y, hd_alt_skew23 x y z, GraphLieAlg.neg_neg]⟩
    -- Since G is triangle-free, every coordinate of φ_sym is an invariant symmetric form, so d^2(φ_sym) = 0!
    have hsym_d2_zero : IsLeibniz2Cocycle G φ_sym := by
      intro x y z
      rw [d2Leibniz_of_isPirashviliRel0 hsym_rel]
      rcases (isPirashviliRel0_iff_central_inv φ_sym).mp hsym_rel with ⟨_, _, hinv⟩
      have hbr0 : φ_sym.toFun x (GraphLieAlg.bracket y z) = 0 := by
        ext i
        · let B : BilinForm G K :=
            { toFun := fun a b => (φ_sym.toFun a b).vert i
              map_add_left := fun a₁ a₂ b => congrArg (fun v => v.vert i) (φ_sym.map_add_left a₁ a₂ b)
              map_add_right := fun a b₁ b₂ => congrArg (fun v => v.vert i) (φ_sym.map_add_right a b₁ b₂)
              map_smul_left := fun c a b => congrArg (fun v => v.vert i) (φ_sym.map_smul_left c a b)
              map_smul_right := fun c a b => congrArg (fun v => v.vert i) (φ_sym.map_smul_right c a b) }
          have hB : IsInvariantSymForm G B :=
            ⟨fun a b => congrArg (fun v => v.vert i) (hsym a b),
             fun a b c => congrArg (fun v => v.vert i) (hinv a b c)⟩
          have h0 := (isTriangleFree_iff_cartanKoszul_zero.mp htf) B hB y z x
          simpa [B, hsym x (GraphLieAlg.bracket y z)] using h0
        · let B : BilinForm G K :=
            { toFun := fun a b => (φ_sym.toFun a b).edge i
              map_add_left := fun a₁ a₂ b => congrArg (fun v => v.edge i) (φ_sym.map_add_left a₁ a₂ b)
              map_add_right := fun a b₁ b₂ => congrArg (fun v => v.edge i) (φ_sym.map_add_right a b₁ b₂)
              map_smul_left := fun c a b => congrArg (fun v => v.edge i) (φ_sym.map_smul_left c a b)
              map_smul_right := fun c a b => congrArg (fun v => v.edge i) (φ_sym.map_smul_right c a b) }
          have hB : IsInvariantSymForm G B :=
            ⟨fun a b => congrArg (fun v => v.edge i) (hsym a b),
             fun a b c => congrArg (fun v => v.edge i) (hinv a b c)⟩
          have h0 := (isTriangleFree_iff_cartanKoszul_zero.mp htf) B hB y z x
          simpa [B, hsym x (GraphLieAlg.bracket y z)] using h0
      rw [hbr0, GraphLieAlg.neg_zero]
    have halt_d2_zero : IsLeibniz2Cocycle G φ_alt := by
      intro x y z
      have h0 := hd_sum x y z
      rw [hsym_d2_zero x y z] at h0
      ext i
      · exact (CommField.neg_eq_zero_iff _).mp (congrArg (fun v => v.vert i) h0.symm)
      · exact (CommField.neg_eq_zero_iff _).mp (congrArg (fun v => v.edge i) h0.symm)
    exact ⟨φ_alt, φ_sym, ⟨halt, halt_d2_zero⟩, ⟨hsym, hsym_d2_zero⟩, hsplit⟩
  · intro hdecomp
    rw [G.isTriangleFree_iff_no_orderedTriangle]
    rintro u v w ⟨huv_lt, hvw_lt, huv, hvw, huw⟩
    -- Pick a nonzero central element c = edgeBasis e_uv ∈ z(n_G)
    let e_uv : Edge G := ⟨(u, v), ⟨huv_lt, huv⟩⟩
    let c : GraphLieAlg G K := GraphLieAlg.edgeBasis e_uv
    let B := mkInvariantSymForm (G := G) (fun _ _ => (0 : K)) (fun _ _ _ => (1 : K))
    have hB : IsInvariantSymForm G B := mkInvariantSymForm_isInvariant (fun _ _ => rfl) _
    let ψ : BilinMap G K := B.tensor c
    have hψ_rel : IsPirashviliRel0 G ψ := by
      rw [isPirashviliRel0_iff_central_inv]
      refine ⟨fun x y => by simp only [ψ, BilinForm.tensor, hB.1 x y],
              fun x y => GraphLieAlg.isCentral_smul (GraphLieAlg.isCentral_edgeBasis e_uv),
              fun x y z => ?_⟩
      simp only [ψ, BilinForm.tensor]
      ext i <;> simp only [GraphLieAlg.add_vert, GraphLieAlg.add_edge, GraphLieAlg.smul_vert,
        GraphLieAlg.smul_edge, GraphLieAlg.zero_vert, GraphLieAlg.zero_edge,
        ← CommField.right_distrib, hB.2 x y z, CommField.zero_mul]
    have hlift := universal_pirashvili_splitting hψ_rel
    let φ := ψ.sub (triangleLift G ψ)
    rcases hdecomp φ hlift.2 with ⟨φ_lie, φ_sym, hlie, hsym_coc, hfeq⟩
    -- Comparing symmetric parts of φ = ψ - η = φ_lie + φ_sym forces ψ = φ_sym!
    have hψ_eq : ψ = φ_sym := by
      ext x y i
      · have h1 := congrArg (fun m : BilinMap G K => (m.toFun x y + m.toFun y x).vert i) hfeq
        have hη_sk : (triangleLift G ψ).toFun x y + (triangleLift G ψ).toFun y x = 0 := by
          have ha := hlift.1 (x + y)
          rw [(triangleLift G ψ).map_add_left, (triangleLift G ψ).map_add_right,
              (triangleLift G ψ).map_add_right, hlift.1 x, hlift.1 y,
              GraphLieAlg.zero_add, GraphLieAlg.add_zero] at ha
          exact ha
        have hlie_sk : φ_lie.toFun x y + φ_lie.toFun y x = 0 := by
          have ha := hlie.1 (x + y)
          rw [φ_lie.map_add_left, φ_lie.map_add_right, φ_lie.map_add_right,
              hlie.1 x, hlie.1 y, GraphLieAlg.zero_add, GraphLieAlg.add_zero] at ha
          exact ha
        have hlhs : (φ.toFun x y + φ.toFun y x).vert i = (ψ.toFun x y).vert i + (ψ.toFun x y).vert i := by
          simp only [φ, BilinMap.sub, BilinMap.add, BilinMap.neg, GraphLieAlg.add_vert,
            GraphLieAlg.neg_vert]
          rw [CommField.add_add_add_comm, ← CommField.neg_add,
              ← GraphLieAlg.add_vert ((triangleLift G ψ).toFun x y) ((triangleLift G ψ).toFun y x),
              hη_sk, GraphLieAlg.zero_vert, CommField.neg_zero,
              CommField.add_zero, congrArg (fun v => v.vert i) (hψ_rel.1 y x)]
        have hrhs : ((φ_lie.add φ_sym).toFun x y + (φ_lie.add φ_sym).toFun y x).vert i =
            (φ_sym.toFun x y).vert i + (φ_sym.toFun x y).vert i := by
          simp only [BilinMap.add, GraphLieAlg.add_vert]
          rw [CommField.add_add_add_comm, ← GraphLieAlg.add_vert, hlie_sk,
              GraphLieAlg.zero_vert, CommField.zero_add,
              congrArg (fun v => v.vert i) (hsym_coc.1 y x)]
        rw [hlhs, hrhs] at h1
        have hdiff : ((ψ.toFun x y).vert i - (φ_sym.toFun x y).vert i) +
            ((ψ.toFun x y).vert i - (φ_sym.toFun x y).vert i) = 0 := by
          rw [CommField.sub_eq_add_neg, CommField.add_add_add_comm, ← CommField.neg_add, h1,
              CommField.add_neg_cancel]
        exact CommField.eq_of_sub_eq_zero (FieldNotTwo.eq_zero_of_add_self_eq_zero hdiff)
      · have h1 := congrArg (fun m : BilinMap G K => (m.toFun x y + m.toFun y x).edge i) hfeq
        have hη_sk : (triangleLift G ψ).toFun x y + (triangleLift G ψ).toFun y x = 0 := by
          have ha := hlift.1 (x + y)
          rw [(triangleLift G ψ).map_add_left, (triangleLift G ψ).map_add_right,
              (triangleLift G ψ).map_add_right, hlift.1 x, hlift.1 y,
              GraphLieAlg.zero_add, GraphLieAlg.add_zero] at ha
          exact ha
        have hlie_sk : φ_lie.toFun x y + φ_lie.toFun y x = 0 := by
          have ha := hlie.1 (x + y)
          rw [φ_lie.map_add_left, φ_lie.map_add_right, φ_lie.map_add_right,
              hlie.1 x, hlie.1 y, GraphLieAlg.zero_add, GraphLieAlg.add_zero] at ha
          exact ha
        have hlhs : (φ.toFun x y + φ.toFun y x).edge i = (ψ.toFun x y).edge i + (ψ.toFun x y).edge i := by
          simp only [φ, BilinMap.sub, BilinMap.add, BilinMap.neg, GraphLieAlg.add_edge,
            GraphLieAlg.neg_edge]
          rw [CommField.add_add_add_comm, ← CommField.neg_add,
              ← GraphLieAlg.add_edge ((triangleLift G ψ).toFun x y) ((triangleLift G ψ).toFun y x),
              hη_sk, GraphLieAlg.zero_edge, CommField.neg_zero,
              CommField.add_zero, congrArg (fun v => v.edge i) (hψ_rel.1 y x)]
        have hrhs : ((φ_lie.add φ_sym).toFun x y + (φ_lie.add φ_sym).toFun y x).edge i =
            (φ_sym.toFun x y).edge i + (φ_sym.toFun x y).edge i := by
          simp only [BilinMap.add, GraphLieAlg.add_edge]
          rw [CommField.add_add_add_comm, ← GraphLieAlg.add_edge, hlie_sk,
              GraphLieAlg.zero_edge, CommField.zero_add,
              congrArg (fun v => v.edge i) (hsym_coc.1 y x)]
        rw [hlhs, hrhs] at h1
        have hdiff : ((ψ.toFun x y).edge i - (φ_sym.toFun x y).edge i) +
            ((ψ.toFun x y).edge i - (φ_sym.toFun x y).edge i) = 0 := by
          rw [CommField.sub_eq_add_neg, CommField.add_add_add_comm, ← CommField.neg_add, h1,
              CommField.add_neg_cancel]
        exact CommField.eq_of_sub_eq_zero (FieldNotTwo.eq_zero_of_add_self_eq_zero hdiff)
    rw [← hψ_eq] at hsym_coc
    have hbr0 := ((isSymLeibniz2Cocycle_iff ψ).mp hsym_coc).2.2
      (GraphLieAlg.vertBasis u) (GraphLieAlg.vertBasis v) (GraphLieAlg.vertBasis w)
    have heval := congrArg (fun z : GraphLieAlg G K => z.edge e_uv) hbr0
    simp only [ψ, BilinForm.tensor, GraphLieAlg.smul_edge, GraphLieAlg.zero_edge,
      c, GraphLieAlg.edgeBasis, ↓reduceIte, CommField.mul_one] at heval
    rw [GraphLieAlg.bracket_vertBasis_of_lt_adj huv_lt huv] at heval
    change (mkInvariantSymForm (G := G) (fun _ _ => (0 : K)) (fun _ _ _ => (1 : K))).toFun
      (GraphLieAlg.edgeBasis e_uv) (GraphLieAlg.vertBasis w) = 0 at heval
    rw [mkInvariantSymForm_edge_vert] at heval
    unfold triCoeff at heval
    simp [e_uv, Edge.u, Edge.v, huw, hvw, hvw_lt] at heval
    exact CommField.one_ne_zero heval

/-! ### Universal Pirashvili Splitting for Trivial Coefficients `HL^2(n_G, K)` -/

/-- Trivial-coefficient Leibniz 2-coboundary differential
`d^2 B(x, y, z) = B(x, [y, z]) + B([x, z], y) - B([x, y], z)`. -/
def d2LeibnizTriv (B : BilinForm G K) (x y z : GraphLieAlg G K) : K :=
  B.toFun x (GraphLieAlg.bracket y z) +
  B.toFun (GraphLieAlg.bracket x z) y -
  B.toFun (GraphLieAlg.bracket x y) z

/-- Alternating scalar bilinear form (`B(x, x) = 0`). -/
def IsAltForm (B : BilinForm G K) : Prop :=
  ∀ x : GraphLieAlg G K, B.toFun x x = 0

/-- Trivial-coefficient Leibniz 2-cocycle (`d^2 B = 0`). -/
def IsTrivLeibniz2Cocycle (G : SimpleGraph n) (B : BilinForm G K) : Prop :=
  ∀ x y z : GraphLieAlg G K, d2LeibnizTriv B x y z = 0

/-- Explicit alternating triangle lift for trivial-coefficient invariant symmetric forms `B`. -/
def triangleLiftTriv (G : SimpleGraph n) (B : BilinForm G K) : BilinForm G K where
  toFun x y :=
    edgeSum fun e => finSum fun w =>
      if e.v < w ∧ G.adj e.u w ∧ G.adj e.v w then
        (x.edge e * y.vert w - x.vert w * y.edge e) *
          B.toFun (GraphLieAlg.edgeBasis e) (GraphLieAlg.vertBasis w)
      else 0
  map_add_left x₁ x₂ y := by
    rw [← edgeSum_add]; apply edgeSum_congr; intro e
    rw [← finSum_add]; apply finSum_congr; intro w
    split
    · simp only [GraphLieAlg.add_vert, GraphLieAlg.add_edge]
      rw [← CommField.right_distrib, CommField.right_distrib, CommField.right_distrib,
          CommField.sub_eq_add_neg, CommField.sub_eq_add_neg, CommField.sub_eq_add_neg,
          CommField.neg_add, CommField.add_add_add_comm]
    · simp [CommField.add_zero]
  map_add_right x y₁ y₂ := by
    rw [← edgeSum_add]; apply edgeSum_congr; intro e
    rw [← finSum_add]; apply finSum_congr; intro w
    split
    · simp only [GraphLieAlg.add_vert, GraphLieAlg.add_edge]
      rw [← CommField.right_distrib, CommField.left_distrib, CommField.left_distrib,
          CommField.sub_eq_add_neg, CommField.sub_eq_add_neg, CommField.sub_eq_add_neg,
          CommField.neg_add, CommField.add_add_add_comm]
    · simp [CommField.add_zero]
  map_smul_left c x y := by
    rw [← edgeSum_mul_left]; apply edgeSum_congr; intro e
    rw [← finSum_mul_left]; apply finSum_congr; intro w
    split
    · simp only [GraphLieAlg.smul_vert, GraphLieAlg.smul_edge]
      rw [← CommField.mul_assoc, CommField.sub_eq_add_neg, CommField.sub_eq_add_neg,
          CommField.left_distrib, CommField.mul_neg, CommField.mul_assoc, CommField.mul_assoc]
    · simp [CommField.mul_zero]
  map_smul_right c x y := by
    have hmul : ∀ a b d f p : K, (a * (c * b) - d * (c * f)) * p = c * ((a * b - d * f) * p) := by
      intro a b d f p
      rw [← CommField.mul_assoc a c b, CommField.mul_comm a c, CommField.mul_assoc c a b,
          ← CommField.mul_assoc d c f, CommField.mul_comm d c, CommField.mul_assoc c d f,
          CommField.sub_eq_add_neg, CommField.sub_eq_add_neg, ← CommField.mul_neg,
          ← CommField.left_distrib, CommField.mul_assoc]
    rw [← edgeSum_mul_left]; apply edgeSum_congr; intro e
    rw [← finSum_mul_left]; apply finSum_congr; intro w
    split
    · simp only [GraphLieAlg.smul_vert, GraphLieAlg.smul_edge]; exact hmul _ _ _ _ _
    · simp [CommField.mul_zero]

theorem triangleLiftTriv_isAlt (B : BilinForm G K) :
    IsAltForm (triangleLiftTriv G B) := by
  intro x
  simp only [triangleLiftTriv]
  rw [edgeSum_congr (g := fun _ => 0) fun e => by
    rw [finSum_congr (g := fun _ => 0) fun w => by
      split
      · rw [CommField.mul_comm (x.vert w) (x.edge e), CommField.sub_self, CommField.zero_mul]
      · rfl]
    exact finSum_zero]
  exact edgeSum_zero

/-- **Theorem 2e (Universal Pirashvili Splitting for Trivial Coefficients)**:
Over any field `K` of characteristic `≠ 2`, for every finite simple graph `G` and every
invariant symmetric bilinear form `B ∈ (S^2 n_G^*)^{n_G} = H^0_rel(n_G, K)`, the explicit
alternating 2-form `η = triangleLiftTriv G B` satisfies `B - η ∈ ZL^2(n_G, K)`.
Hence Pirashvili's connecting map `δ : H^0_rel(n_G, K) → H^3_CE(n_G, K)` vanishes identically
and `HL^2(n_G, K) ≅ H^2_CE(n_G, K) ⊕ (S^2 n_G^*)^{n_G}`. -/
theorem universal_pirashvili_splitting_trivial {B : BilinForm G K} (hB : IsInvariantSymForm G B) :
    IsAltForm (triangleLiftTriv G B) ∧
    IsTrivLeibniz2Cocycle G (B.sub (triangleLiftTriv G B)) := by
  refine ⟨triangleLiftTriv_isAlt B, fun x y z => ?_⟩
  by_cases hE : Nonempty (Edge G)
  · rcases hE with ⟨e₀⟩
    let c : GraphLieAlg G K := GraphLieAlg.edgeBasis e₀
    let ψ : BilinMap G K := B.tensor c
    have hψ_rel : IsPirashviliRel0 G ψ := by
      rw [isPirashviliRel0_iff_central_inv]
      refine ⟨fun a b => ?_, fun a b d => ?_, fun a b d => ?_⟩
      · simp only [ψ, BilinForm.tensor, hB.1 a b]
      · simp only [ψ, c, BilinForm.tensor, GraphLieAlg.bracket_smul_left,
          GraphLieAlg.bracket_edgeBasis_left, GraphLieAlg.smul_zero]
      · simp only [ψ, BilinForm.tensor]
        ext i <;>
        · simp only [GraphLieAlg.add_vert, GraphLieAlg.add_edge, GraphLieAlg.smul_vert,
            GraphLieAlg.smul_edge, GraphLieAlg.zero_vert, GraphLieAlg.zero_edge]
          rw [← CommField.right_distrib, hB.2 a b d, CommField.zero_mul]
    have hsplit := (universal_pirashvili_splitting hψ_rel).2 x y z
    have he₀ := congrArg (fun v => v.edge e₀) hsplit
    have hcoord : ∀ a b : GraphLieAlg G K,
        ((ψ.sub (triangleLift G ψ)).toFun a b).edge e₀ =
        (B.sub (triangleLiftTriv G B)).toFun a b := by
      intro a b
      simp only [BilinMap.sub, BilinMap.add, BilinMap.neg, BilinForm.sub, BilinForm.add,
        BilinForm.neg, GraphLieAlg.add_edge, GraphLieAlg.neg_edge, ψ, BilinForm.tensor,
        GraphLieAlg.smul_edge, c, GraphLieAlg.edgeBasis, ↓reduceIte, CommField.mul_one,
        triangleLift, triangleLiftTriv, edgeSumVec_edge, finSumVec_edge]
      congr 1; congr 1
      apply edgeSum_congr; intro e
      apply finSum_congr; intro w
      split
      · simp [GraphLieAlg.smul_edge, CommField.mul_one]
      · rfl
    have hcent_diff : ∀ a b : GraphLieAlg G K,
        GraphLieAlg.IsCentral ((ψ.sub (triangleLift G ψ)).toFun a b) := by
      intro a b d
      have hψc : GraphLieAlg.IsCentral (ψ.toFun a b) :=
        ((isPirashviliRel0_iff_central_inv ψ).mp hψ_rel).2.1 a b
      have hηc : GraphLieAlg.IsCentral ((triangleLift G ψ).toFun a b) :=
        triangleLift_isCentral ((isPirashviliRel0_iff_central_inv ψ).mp hψ_rel).2.1 a b
      simp only [BilinMap.sub, BilinMap.add, BilinMap.neg, GraphLieAlg.bracket_add_left,
        GraphLieAlg.bracket_neg_left, hψc d, hηc d, GraphLieAlg.neg_zero, GraphLieAlg.add_zero]
    unfold d2Leibniz at he₀
    have hc1 : GraphLieAlg.bracket x ((ψ.sub (triangleLift G ψ)).toFun y z) = 0 := by
      rw [GraphLieAlg.bracket_antisymm, hcent_diff y z x, GraphLieAlg.neg_zero]
    rw [hc1, hcent_diff x z y, hcent_diff x y z] at he₀
    simp only [GraphLieAlg.add_edge, GraphLieAlg.sub_edge, GraphLieAlg.zero_edge,
      CommField.add_zero, CommField.sub_self, CommField.zero_add, hcoord] at he₀
    exact he₀
  · have hbr0 : ∀ a b : GraphLieAlg G K, GraphLieAlg.bracket a b = 0 := fun a b => by
      ext i
      · rfl
      · exact False.elim (hE ⟨i⟩)
    unfold d2LeibnizTriv
    rw [hbr0 y z, hbr0 x z, hbr0 x y,
        (B.sub (triangleLiftTriv G B)).map_zero_right,
        (B.sub (triangleLiftTriv G B)).map_zero_left,
        (B.sub (triangleLiftTriv G B)).map_zero_left,
        CommField.add_zero, CommField.sub_self]

end LeibnizCohomology

end GraphLeibniz
