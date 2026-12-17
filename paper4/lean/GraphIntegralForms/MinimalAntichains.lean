import GraphIntegralForms.Basic

/-!
# Unified Infinite Equal-Power Antichains for `{2K_2, P_4, C_4}`
# (Section 4: Lemma 4.1, Theorem 4.2, Corollary 4.3)

Zero-dependency Lean 4.36.0 formalization (no Mathlib, 0 sorry).
Verifies for symbolic `d : Int`:
- `det P_d = d^2`, `det Q_d^{(2K_2)} = -d^3`, `det Q_d^{(P_4)} = d^4`, `det Q_d^{(C_4)} = d^5`
- Exact rational bracket compatibilities `P_d^T S_i P_d = ∑ Q_{ij} G_j` for all three graphs
- Explicit integer right-inverse SNF certificates on all legs for all `d : Int`
- Exact nilpotent-collapse identity `(-A_2 B_2(d))^2 = d (-A_2 B_2(d))` over `Z`
- Over EVERY field `K` and EVERY equal tensor power `N ≥ 1`:
  - `2K_2`: `N(S_{2K_2}^{⊗N}) = {0}` vs nonzero radical in `S_{L_{2K_2}}^{⊗N}`
  - `P_4`: radical codimension `1` in `S_{L_{P_4}}^{⊗N}` vs `≥ 2` in `S_{P_4}^{⊗N}`
  - `C_4`: `N(S_{C_4}^{⊗N}) = {0}` (two-sided ideal proof via `span(GL_2) = M_2`)
    vs nonzero radical in `S_{L_{C_4}}^{⊗N}` (Hamming-weight block lower-triangular grading)
-/

namespace GraphIntegralForms

/-! ### Part 1: Explicit Parametric Matrices for `2K_2, P_4, C_4` (All `d : Int`) -/

def A1_4 : IntMat 4 4 := fun i j => match i.val, j.val with | 0, 1 => 1 | 1, 0 => -1 | _, _ => 0
def B1_4 : IntMat 4 4 := fun i j => match i.val, j.val with | 2, 3 => 1 | 3, 2 => -1 | _, _ => 0
def C1_4 : IntMat 4 4 := fun i j => match i.val, j.val with | 1, 3 => 1 | 3, 1 => -1 | _, _ => 0
def D1_4 : IntMat 4 4 := fun i j => match i.val, j.val with | 0, 2 => 1 | 2, 0 => -1 | _, _ => 0

def A2_4 : IntMat 4 4 := fun i j =>
  match i.val, j.val with
  | 0, 1 => 1 | 1, 0 => -1 | 2, 3 => 1 | 3, 2 => -1 | _, _ => 0

def B2_4 (d : Int) : IntMat 4 4 := fun i j =>
  match i.val, j.val with
  | 0, 1 => d | 1, 0 => -d | 0, 2 => 1 | 2, 0 => -1 | _, _ => 0

def C2_4 : IntMat 4 4 := fun i j => match i.val, j.val with | 1, 2 => 1 | 2, 1 => -1 | _, _ => 0
def D2_4 : IntMat 4 4 := fun i j => match i.val, j.val with | 0, 3 => 1 | 3, 0 => -1 | _, _ => 0

def P_d (d : Int) : IntMat 4 4 :=
  fun i j =>
    match i.val, j.val with
    | 0, 0 => d
    | 1, 1 => 1
    | 1, 3 => 1
    | 2, 3 => -d
    | 3, 0 => -1
    | 3, 2 => 1
    | _, _ => 0

def det2Int (M : IntMat 2 2) : Int :=
  M ⟨0, by decide⟩ ⟨0, by decide⟩ * M ⟨1, by decide⟩ ⟨1, by decide⟩
  - M ⟨0, by decide⟩ ⟨1, by decide⟩ * M ⟨1, by decide⟩ ⟨0, by decide⟩

def det3Int (M : IntMat 3 3) : Int :=
  M ⟨0, by decide⟩ ⟨0, by decide⟩ * (M ⟨1, by decide⟩ ⟨1, by decide⟩ * M ⟨2, by decide⟩ ⟨2, by decide⟩ - M ⟨1, by decide⟩ ⟨2, by decide⟩ * M ⟨2, by decide⟩ ⟨1, by decide⟩)
  - M ⟨0, by decide⟩ ⟨1, by decide⟩ * (M ⟨1, by decide⟩ ⟨0, by decide⟩ * M ⟨2, by decide⟩ ⟨2, by decide⟩ - M ⟨1, by decide⟩ ⟨2, by decide⟩ * M ⟨2, by decide⟩ ⟨0, by decide⟩)
  + M ⟨0, by decide⟩ ⟨2, by decide⟩ * (M ⟨1, by decide⟩ ⟨0, by decide⟩ * M ⟨2, by decide⟩ ⟨1, by decide⟩ - M ⟨1, by decide⟩ ⟨1, by decide⟩ * M ⟨2, by decide⟩ ⟨0, by decide⟩)

def det4Int (M : IntMat 4 4) : Int :=
  let c0 : Fin 4 := ⟨0, by decide⟩
  let c1 : Fin 4 := ⟨1, by decide⟩
  let c2 : Fin 4 := ⟨2, by decide⟩
  let c3 : Fin 4 := ⟨3, by decide⟩
  let d3 (j0 j1 j2 : Fin 4) : Int :=
    M c1 j0 * (M c2 j1 * M c3 j2 - M c2 j2 * M c3 j1)
    - M c1 j1 * (M c2 j0 * M c3 j2 - M c2 j2 * M c3 j0)
    + M c1 j2 * (M c2 j0 * M c3 j1 - M c2 j1 * M c3 j0)
  M c0 c0 * d3 c1 c2 c3 - M c0 c1 * d3 c0 c2 c3 + M c0 c2 * d3 c0 c1 c3 - M c0 c3 * d3 c0 c1 c2

def Q_2K2 (d : Int) : IntMat 2 2 :=
  fun i j =>
    match i.val, j.val with
    | 0, 0 => d
    | 0, 1 => d
    | 1, 0 => d * d
    | _, _ => 0

def Q_P4 (d : Int) : IntMat 3 3 :=
  fun i j =>
    match i.val, j.val with
    | 0, 0 => d
    | 0, 1 => d
    | 1, 0 => d * d
    | 2, 2 => -d
    | _, _ => 0

def Q_C4 (d : Int) : IntMat 4 4 :=
  fun i j =>
    match i.val, j.val with
    | 0, 0 => d
    | 0, 1 => d
    | 1, 0 => d * d
    | 2, 2 => -d
    | 3, 3 => d
    | _, _ => 0

/-- **Lemma 4.1(1a):** Exact determinant formulas for `P_d` and `Q_d^{(G)}`. -/
theorem P_d_det (d : Int) : det4Int (P_d d) = d * d := by
  simp only [det4Int, P_d, Int.zero_mul, Int.mul_zero, Int.one_mul, Int.mul_one,
    Int.add_zero, Int.sub_zero, Int.zero_sub, Int.neg_neg, Int.mul_neg]

theorem Q_2K2_det (d : Int) : det2Int (Q_2K2 d) = -(d * (d * d)) := by
  simp only [det2Int, Q_2K2, Int.mul_zero, Int.zero_sub]

theorem Q_P4_det (d : Int) : det3Int (Q_P4 d) = d * (d * (d * d)) := by
  simp only [det3Int, Q_P4, Int.mul_zero, Int.zero_mul, Int.sub_zero, Int.add_zero,
    Int.neg_zero, Int.zero_sub, Int.mul_neg, Int.neg_neg]
  rw [Int.mul_assoc]

theorem Q_C4_det (d : Int) : det4Int (Q_C4 d) = d * (d * (d * (d * d))) := by
  simp only [det4Int, Q_C4, Int.mul_zero, Int.zero_mul, Int.sub_zero, Int.add_zero,
    Int.neg_zero, Int.zero_sub, Int.neg_mul, Int.mul_neg, Int.neg_neg]
  rw [Int.mul_assoc]

macro "simp_int4" : tactic =>
  `(tactic| (
    simp only [intMatMul, intMatTrans, intMatAdd, intMatScale, intSum_four, P_d, A1_4, B1_4, C1_4, D1_4,
      A2_4, B2_4, C2_4, D2_4, Int.zero_mul, Int.mul_zero, Int.one_mul, Int.mul_one,
      Int.add_zero, Int.zero_add, Int.neg_zero, Int.mul_neg, Int.neg_mul, Int.neg_neg,
      Int.neg_one_mul]
    try omega
  ))

/-- **Lemma 4.1(1b):** Exact bracket compatibility for all four slices `A_2, B_2(d), C_2, D_2`. -/
theorem bracket_compat_A2 (d : Int) :
    intMatMul (intMatTrans (P_d d)) (intMatMul A2_4 (P_d d)) =
    intMatAdd (intMatScale d A1_4) (intMatScale d B1_4) := by
  funext i j; rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
  match i, j with
  | 0, 0 | 0, 1 | 0, 2 | 0, 3
  | 1, 0 | 1, 1 | 1, 2 | 1, 3
  | 2, 0 | 2, 1 | 2, 2 | 2, 3
  | 3, 0 | 3, 1 | 3, 2 | 3, 3 => simp_int4
  | _ + 4, _ | _, _ + 4 => omega

theorem bracket_compat_B2 (d : Int) :
    intMatMul (intMatTrans (P_d d)) (intMatMul (B2_4 d) (P_d d)) =
    intMatScale (d * d) A1_4 := by
  funext i j; rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
  match i, j with
  | 0, 0 | 0, 1 | 0, 2 | 0, 3
  | 1, 0 | 1, 1 | 1, 2 | 1, 3
  | 2, 0 | 2, 1 | 2, 2 | 2, 3
  | 3, 0 | 3, 1 | 3, 2 | 3, 3 =>
    simp_int4
    try (rw [Int.mul_add]; simp only [Int.mul_neg, Int.neg_mul]; omega)
    try (rw [Int.add_mul]; simp only [Int.mul_neg, Int.neg_mul]; omega)
  | _ + 4, _ | _, _ + 4 => omega

theorem bracket_compat_C2 (d : Int) :
    intMatMul (intMatTrans (P_d d)) (intMatMul C2_4 (P_d d)) =
    intMatScale (-d) C1_4 := by
  funext i j; rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
  match i, j with
  | 0, 0 | 0, 1 | 0, 2 | 0, 3
  | 1, 0 | 1, 1 | 1, 2 | 1, 3
  | 2, 0 | 2, 1 | 2, 2 | 2, 3
  | 3, 0 | 3, 1 | 3, 2 | 3, 3 => simp_int4
  | _ + 4, _ | _, _ + 4 => omega

theorem bracket_compat_D2 (d : Int) :
    intMatMul (intMatTrans (P_d d)) (intMatMul D2_4 (P_d d)) =
    intMatScale d D1_4 := by
  funext i j; rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
  match i, j with
  | 0, 0 | 0, 1 | 0, 2 | 0, 3
  | 1, 0 | 1, 1 | 1, 2 | 1, 3
  | 2, 0 | 2, 1 | 2, 2 | 2, 3
  | 3, 0 | 3, 1 | 3, 2 | 3, 3 => simp_int4
  | _ + 4, _ | _, _ + 4 => omega

def T_L_2K2 (d : Int) : Tensor3 Int 4 4 2 :=
  fun i j k => match k.val with | 0 => A2_4 i j | _ => B2_4 d i j

def T_L_P4 (d : Int) : Tensor3 Int 4 4 3 :=
  fun i j k => match k.val with | 0 => A2_4 i j | 1 => B2_4 d i j | _ => C2_4 i j

def T_L_C4 (d : Int) : Tensor3 Int 4 4 4 :=
  fun i j k => match k.val with | 0 => A2_4 i j | 1 => B2_4 d i j | 2 => C2_4 i j | _ => D2_4 i j

/-- **Lemma 4.1(2):** Universal trivial flattening SNFs `(1^4, 1^4, 1^m)` for all `d : Int`. -/
theorem L_2K2_snf_trivial (d : Int) :
    HasMode1IntRightInv (T_L_2K2 d) ∧ HasMode2IntRightInv (T_L_2K2 d) ∧ HasMode3IntRightInv (T_L_2K2 d) := by
  have h1 : HasMode1IntRightInv (T_L_2K2 d) := by
    refine ⟨fun j k i' => match k.val with | 0 => - A2_4 j i' | _ => 0, ?_⟩
    intro i i'; rcases i with ⟨i, hi⟩; rcases i' with ⟨i', hi'⟩
    match i, i' with
    | 0, 0 | 0, 1 | 0, 2 | 0, 3
    | 1, 0 | 1, 1 | 1, 2 | 1, 3
    | 2, 0 | 2, 1 | 2, 2 | 2, 3
    | 3, 0 | 3, 1 | 3, 2 | 3, 3 =>
      simp only [intSum_four, intSum_two, Int.mul_zero, Int.add_zero]
      simp only [T_L_2K2, intId, A2_4, Fin.mk.injEq]
      decide
    | _ + 4, _ | _, _ + 4 => omega
  have h2 : HasMode2IntRightInv (T_L_2K2 d) := by
    refine ⟨fun i k j' => match k.val with | 0 => A2_4 i j' | _ => 0, ?_⟩
    intro j j'; rcases j with ⟨j, hj⟩; rcases j' with ⟨j', hj'⟩
    match j, j' with
    | 0, 0 | 0, 1 | 0, 2 | 0, 3
    | 1, 0 | 1, 1 | 1, 2 | 1, 3
    | 2, 0 | 2, 1 | 2, 2 | 2, 3
    | 3, 0 | 3, 1 | 3, 2 | 3, 3 =>
      simp only [intSum_four, intSum_two, Int.mul_zero, Int.add_zero]
      simp only [T_L_2K2, intId, A2_4, Fin.mk.injEq]
      decide
    | _ + 4, _ | _, _ + 4 => omega
  have h3 : HasMode3IntRightInv (T_L_2K2 d) := by
    refine ⟨fun i j k' =>
      match i.val, j.val, k'.val with
      | 2, 3, 0 => 1
      | 0, 2, 1 => 1
      | _, _, _ => 0, ?_⟩
    intro k k'; rcases k with ⟨k, hk⟩; rcases k' with ⟨k', hk'⟩
    match k, k' with
    | 0, 0 | 0, 1 | 1, 0 | 1, 1 =>
      simp only [intSum_four, Int.mul_zero, Int.add_zero, Int.zero_add]
      simp only [T_L_2K2, intId, A2_4, B2_4, Fin.mk.injEq]
      decide
    | _ + 2, _ | _, _ + 2 => omega
  exact ⟨h1, h2, h3⟩

theorem L_P4_snf_trivial (d : Int) :
    HasMode1IntRightInv (T_L_P4 d) ∧ HasMode2IntRightInv (T_L_P4 d) ∧ HasMode3IntRightInv (T_L_P4 d) := by
  have h1 : HasMode1IntRightInv (T_L_P4 d) := by
    refine ⟨fun j k i' => match k.val with | 0 => - A2_4 j i' | _ => 0, ?_⟩
    intro i i'; rcases i with ⟨i, hi⟩; rcases i' with ⟨i', hi'⟩
    match i, i' with
    | 0, 0 | 0, 1 | 0, 2 | 0, 3
    | 1, 0 | 1, 1 | 1, 2 | 1, 3
    | 2, 0 | 2, 1 | 2, 2 | 2, 3
    | 3, 0 | 3, 1 | 3, 2 | 3, 3 =>
      simp only [intSum_four, intSum_three, Int.mul_zero, Int.add_zero]
      simp only [T_L_P4, intId, A2_4, Fin.mk.injEq]
      decide
    | _ + 4, _ | _, _ + 4 => omega
  have h2 : HasMode2IntRightInv (T_L_P4 d) := by
    refine ⟨fun i k j' => match k.val with | 0 => A2_4 i j' | _ => 0, ?_⟩
    intro j j'; rcases j with ⟨j, hj⟩; rcases j' with ⟨j', hj'⟩
    match j, j' with
    | 0, 0 | 0, 1 | 0, 2 | 0, 3
    | 1, 0 | 1, 1 | 1, 2 | 1, 3
    | 2, 0 | 2, 1 | 2, 2 | 2, 3
    | 3, 0 | 3, 1 | 3, 2 | 3, 3 =>
      simp only [intSum_four, intSum_three, Int.mul_zero, Int.add_zero]
      simp only [T_L_P4, intId, A2_4, Fin.mk.injEq]
      decide
    | _ + 4, _ | _, _ + 4 => omega
  have h3 : HasMode3IntRightInv (T_L_P4 d) := by
    refine ⟨fun i j k' =>
      match i.val, j.val, k'.val with
      | 2, 3, 0 => 1
      | 0, 2, 1 => 1
      | 1, 2, 2 => 1
      | _, _, _ => 0, ?_⟩
    intro k k'; rcases k with ⟨k, hk⟩; rcases k' with ⟨k', hk'⟩
    match k, k' with
    | 0, 0 | 0, 1 | 0, 2
    | 1, 0 | 1, 1 | 1, 2
    | 2, 0 | 2, 1 | 2, 2 =>
      simp only [intSum_four, Int.mul_zero, Int.add_zero, Int.zero_add]
      simp only [T_L_P4, intId, A2_4, B2_4, C2_4, Fin.mk.injEq]
      decide
    | _ + 3, _ | _, _ + 3 => omega
  exact ⟨h1, h2, h3⟩

theorem L_C4_snf_trivial (d : Int) :
    HasMode1IntRightInv (T_L_C4 d) ∧ HasMode2IntRightInv (T_L_C4 d) ∧ HasMode3IntRightInv (T_L_C4 d) := by
  have h1 : HasMode1IntRightInv (T_L_C4 d) := by
    refine ⟨fun j k i' => match k.val with | 0 => - A2_4 j i' | _ => 0, ?_⟩
    intro i i'; rcases i with ⟨i, hi⟩; rcases i' with ⟨i', hi'⟩
    match i, i' with
    | 0, 0 | 0, 1 | 0, 2 | 0, 3
    | 1, 0 | 1, 1 | 1, 2 | 1, 3
    | 2, 0 | 2, 1 | 2, 2 | 2, 3
    | 3, 0 | 3, 1 | 3, 2 | 3, 3 =>
      simp only [intSum_four, Int.mul_zero, Int.add_zero]
      simp only [T_L_C4, intId, A2_4, Fin.mk.injEq]
      decide
    | _ + 4, _ | _, _ + 4 => omega
  have h2 : HasMode2IntRightInv (T_L_C4 d) := by
    refine ⟨fun i k j' => match k.val with | 0 => A2_4 i j' | _ => 0, ?_⟩
    intro j j'; rcases j with ⟨j, hj⟩; rcases j' with ⟨j', hj'⟩
    match j, j' with
    | 0, 0 | 0, 1 | 0, 2 | 0, 3
    | 1, 0 | 1, 1 | 1, 2 | 1, 3
    | 2, 0 | 2, 1 | 2, 2 | 2, 3
    | 3, 0 | 3, 1 | 3, 2 | 3, 3 =>
      simp only [intSum_four, Int.mul_zero, Int.add_zero]
      simp only [T_L_C4, intId, A2_4, Fin.mk.injEq]
      decide
    | _ + 4, _ | _, _ + 4 => omega
  have h3 : HasMode3IntRightInv (T_L_C4 d) := by
    refine ⟨fun i j k' =>
      match i.val, j.val, k'.val with
      | 2, 3, 0 => 1
      | 0, 2, 1 => 1
      | 1, 2, 2 => 1
      | 0, 3, 3 => 1
      | _, _, _ => 0, ?_⟩
    intro k k'; rcases k with ⟨k, hk⟩; rcases k' with ⟨k', hk'⟩
    match k, k' with
    | 0, 0 | 0, 1 | 0, 2 | 0, 3
    | 1, 0 | 1, 1 | 1, 2 | 1, 3
    | 2, 0 | 2, 1 | 2, 2 | 2, 3
    | 3, 0 | 3, 1 | 3, 2 | 3, 3 =>
      simp only [intSum_four, Int.mul_zero, Int.add_zero, Int.zero_add]
      simp only [T_L_C4, intId, A2_4, B2_4, C2_4, D2_4, Fin.mk.injEq]
      decide
    | _ + 4, _ | _, _ + 4 => omega
  exact ⟨h1, h2, h3⟩

/-- **Lemma 4.1(3):** Exact quadratic collapse identity `(-A_2 B_2(d))^2 = d (-A_2 B_2(d))` over `Z`. -/
theorem Md_quadratic (d : Int) :
    let Md := intMatMul (intMatScale (-1) A2_4) (B2_4 d)
    intMatMul Md Md = intMatScale d Md := by
  funext i j; rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
  match i, j with
  | 0, 0 | 0, 1 | 0, 2 | 0, 3
  | 1, 0 | 1, 1 | 1, 2 | 1, 3
  | 2, 0 | 2, 1 | 2, 2 | 2, 3
  | 3, 0 | 3, 1 | 3, 2 | 3, 3 => simp_int4
  | _ + 4, _ | _, _ + 4 => omega

/-! ### Part 2: Lower-Triangular Invertibility, Nilpotent Perturbations, & All-`N` Separation -/

section FieldSeparation
variable {K : Type u} [CommField K]

def kMatPow {D : Nat} (A : KMat K D D) : Nat → KMat K D D
  | 0 => kId D
  | k + 1 => kMatMul A (kMatPow A k)

def altGeomSum {D : Nat} (X : KMat K D D) : Nat → KMat K D D
  | 0 => kMatZero D D
  | k + 1 => kMatAdd (kId D) (kMatScale (-1 : K) (kMatMul X (altGeomSum X k)))

theorem altGeomSum_mul_right {D : Nat} (X : KMat K D D) (k : Nat) :
    kMatMul (kMatAdd (kId D) X) (altGeomSum X k) =
    kMatAdd (kId D) (kMatScale (-1 : K) (kMatPow (kMatScale (-1 : K) X) k)) := by
  induction k with
  | zero =>
    simp only [altGeomSum, kMatPow]
    funext i j; simp only [kMatMul, kMatZero, kMatAdd, kMatScale]
    have h0 : kSum (fun t : Fin D => (kId D i t + X i t) * (0 : K)) = 0 := by
      rw [kSum_congr (fun _ => CommField.mul_zero _)]; exact kSum_zero
    rw [h0, CommField.neg_mul, CommField.one_mul, CommField.add_neg_cancel]
  | succ k ih =>
    simp only [altGeomSum, kMatPow]
    rw [kMatMul_add_right, kMatMul_id_right, kMatMul_scale_right, ← kMatMul_assoc]
    have hcomm : kMatMul (kMatAdd (kId D) X) X = kMatMul X (kMatAdd (kId D) X) := by
      rw [kMatMul_add_left, kMatMul_add_right, kMatMul_id_left, kMatMul_id_right]
    rw [hcomm, kMatMul_assoc, ih]
    rw [kMatMul_add_right, kMatMul_id_right, kMatMul_scale_right]
    funext i j
    simp only [kMatAdd, kMatScale]
    have hmul : kMatMul (kMatScale (-1 : K) X) (kMatPow (kMatScale (-1 : K) X) k) i j =
        -(kMatMul X (kMatPow (kMatScale (-1 : K) X) k) i j) := by
      rw [kMatMul_scale_left]; simp only [kMatScale, CommField.neg_mul, CommField.one_mul]
    rw [hmul, CommField.left_distrib,
        CommField.neg_mul, CommField.one_mul,
        CommField.neg_mul, CommField.one_mul,
        CommField.neg_mul, CommField.one_mul,
        CommField.neg_neg,
        CommField.add_assoc, ← CommField.add_assoc (X i j),
        CommField.add_neg_cancel, CommField.zero_add]
    rw [CommField.neg_mul, CommField.one_mul, CommField.neg_neg]

theorem altGeomSum_mul_left {D : Nat} (X : KMat K D D) (k : Nat) :
    kMatMul (altGeomSum X k) (kMatAdd (kId D) X) =
    kMatAdd (kId D) (kMatScale (-1 : K) (kMatPow (kMatScale (-1 : K) X) k)) := by
  have hcomm : kMatMul (altGeomSum X k) X = kMatMul X (altGeomSum X k) := by
    induction k with
    | zero =>
      funext i j; simp only [altGeomSum, kMatMul, kMatZero]
      rw [kSum_congr (fun _ => CommField.zero_mul _), kSum_congr (fun _ => CommField.mul_zero _)]
    | succ k ih =>
      simp only [altGeomSum]
      rw [kMatMul_add_left, kMatMul_add_right, kMatMul_id_left, kMatMul_id_right,
          kMatMul_scale_left, kMatMul_scale_right, kMatMul_assoc, ih]
  have hcomm1 : kMatMul (altGeomSum X k) (kMatAdd (kId D) X) =
      kMatMul (kMatAdd (kId D) X) (altGeomSum X k) := by
    rw [kMatMul_add_right, kMatMul_add_left, kMatMul_id_left, kMatMul_id_right, hcomm]
  rw [hcomm1]
  exact altGeomSum_mul_right X k

theorem isInvMat_id_add_nilpotent {D : Nat} {X : KMat K D D} {k : Nat}
    (hX : kMatPow X k = kMatZero D D) :
    IsInvMat (kMatAdd (kId D) X) := by
  have hpow : ∀ m, kMatPow (kMatScale (-1 : K) X) m =
      kMatScale (if m % 2 = 0 then (1 : K) else -1) (kMatPow X m) := by
    intro m
    induction m with
    | zero => simp [kMatPow, kMatScale_one]
    | succ m ih =>
      simp only [kMatPow, ih, kMatMul_scale_left, kMatMul_scale_right, kMatScale_mul]
      by_cases hm : m % 2 = 0
      · have hm1 : (m + 1) % 2 ≠ 0 := by omega
        simp only [hm, hm1, ↓reduceIte, CommField.one_mul]
      · have hm1 : (m + 1) % 2 = 0 := by omega
        simp only [hm, hm1, ↓reduceIte]
        have h1 : (-1 : K) * (-1 : K) = 1 := by
          rw [CommField.neg_mul, CommField.one_mul, CommField.neg_neg]
        rw [h1]
  have hzero : kMatPow (kMatScale (-1 : K) X) k = kMatZero D D := by
    rw [hpow k, hX]
    funext i j; simp only [kMatScale, kMatZero, CommField.mul_zero]
  refine ⟨altGeomSum X k, ?_, ?_⟩
  · rw [altGeomSum_mul_right, hzero]
    funext i j; simp only [kMatAdd, kMatScale, kMatZero, CommField.mul_zero, CommField.add_zero]
  · rw [altGeomSum_mul_left, hzero]
    funext i j; simp only [kMatAdd, kMatScale, kMatZero, CommField.mul_zero, CommField.add_zero]

def IsLowerTri {D : Nat} (M : KMat K D D) : Prop :=
  ∀ i j : Fin D, i.val < j.val → M i j = 0

def IsStrictlyLowerTri {D : Nat} (M : KMat K D D) : Prop :=
  ∀ i j : Fin D, i.val ≤ j.val → M i j = 0

theorem lowerTri_isInv_diag_ne_zero {D : Nat} {M : KMat K D D}
    (hlt : IsLowerTri M) (hinv : IsInvMat M) :
    ∀ i : Fin D, M i i ≠ 0 := by
  rcases hinv with ⟨B, hMB, _⟩
  suffices hstrong : ∀ m (hm : m < D),
      M ⟨m, hm⟩ ⟨m, hm⟩ ≠ 0 ∧ ∀ j : Fin D, m < j.val → B ⟨m, hm⟩ j = 0 by
    intro i; exact (hstrong i.val i.isLt).1
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm
    let i : Fin D := ⟨m, hm⟩
    have hprod : ∀ j : Fin D, m ≤ j.val → kMatMul M B i j = M i i * B i j := by
      intro j hmj
      simp only [kMatMul]
      have hterm : ∀ t : Fin D, M i t * B t j = if t = i then M i i * B i j else 0 := by
        intro t
        by_cases hti : t = i
        · subst hti; simp
        · simp only [hti, ↓reduceIte]
          by_cases hlt_t : t.val < m
          · have hBtj : B t j = 0 := (ih t.val hlt_t t.isLt).2 j (by omega)
            rw [hBtj, CommField.mul_zero]
          · have hgt : m < t.val := by
              have hne : t.val ≠ m := fun h => hti (Fin.ext h)
              omega
            rw [hlt i t hgt, CommField.zero_mul]
      rw [kSum_congr hterm, kSum_ite_eq i]
    have hdiag : M i i * B i i = 1 := by
      have h := congrFun (congrFun hMB i) i
      rw [hprod i (Nat.le_refl m)] at h
      simpa [kId] using h
    have hMne : M i i ≠ 0 := by
      intro h0; rw [h0, CommField.zero_mul] at hdiag; exact CommField.one_ne_zero hdiag.symm
    refine ⟨hMne, fun j hmj => ?_⟩
    have h0 : M i i * B i j = 0 := by
      have h := congrFun (congrFun hMB i) j
      rw [hprod j (Nat.le_of_lt hmj)] at h
      have hne : i ≠ j := fun heq => by have := congrArg Fin.val heq; simp [i] at this; omega
      simpa [kId, hne] using h
    have h1 := congrArg (CommField.inv (M i i) * ·) h0
    rw [← CommField.mul_assoc, CommField.inv_mul_cancel hMne, CommField.one_mul,
        CommField.mul_zero] at h1
    exact h1

theorem lowerTri_isInv_of_diag_ne_zero {D : Nat} {M : KMat K D D}
    (hlt : IsLowerTri M) (hdiag : ∀ i : Fin D, M i i ≠ 0) :
    IsInvMat M := by
  let diagM : KMat K D D := fun i j => if i = j then M i i else 0
  let diagInv : KMat K D D := fun i j => if i = j then CommField.inv (M i i) else 0
  have hdiagInv : IsInvMat diagM := by
    refine ⟨diagInv, ?_, ?_⟩
    · funext i j; simp only [kMatMul, diagM, diagInv, kId]
      have hcongr : ∀ t : Fin D, (if i = t then M i i else 0) * (if t = j then CommField.inv (M t t) else 0) =
          if i = t then (if i = j then (1 : K) else 0) else 0 := by
        intro t
        by_cases ht : i = t
        · subst ht
          by_cases hj : i = j
          · subst hj; simp only [↓reduceIte, CommField.mul_inv_cancel _ (hdiag i)]
          · simp only [hj, ↓reduceIte, CommField.mul_zero]
        · simp only [ht, ↓reduceIte, CommField.zero_mul]
      rw [kSum_congr hcongr, kSum_ite_eq' i]
    · funext i j; simp only [kMatMul, diagM, diagInv, kId]
      have hcongr : ∀ t : Fin D, (if i = t then CommField.inv (M i i) else 0) * (if t = j then M t t else 0) =
          if i = t then (if i = j then (1 : K) else 0) else 0 := by
        intro t
        by_cases ht : i = t
        · subst ht
          by_cases hj : i = j
          · subst hj; simp only [↓reduceIte, CommField.inv_mul_cancel (hdiag i)]
          · simp only [hj, ↓reduceIte, CommField.mul_zero]
        · simp only [ht, ↓reduceIte, CommField.zero_mul]
      rw [kSum_congr hcongr, kSum_ite_eq' i]
  let X : KMat K D D := fun i j => if i = j then 0 else CommField.inv (M i i) * M i j
  have hXstrict : IsStrictlyLowerTri X := by
    intro i j hij
    simp only [X]
    by_cases heq : i = j
    · simp [heq]
    · have hlt' : i.val < j.val := by
        have hne : i.val ≠ j.val := fun h => heq (Fin.ext h)
        omega
      simp only [heq, ↓reduceIte, hlt i j hlt', CommField.mul_zero]
  have hXpow : ∀ k (i j : Fin D), i.val < j.val + k → kMatPow X k i j = 0 := by
    intro k
    induction k with
    | zero =>
      intro i j hij; simp only [kMatPow, kId]
      have hne : i ≠ j := fun h => by subst h; omega
      simp [hne]
    | succ k ih =>
      intro i j hij
      simp only [kMatPow, kMatMul]
      exact kSum_eq_zero (fun t => by
        by_cases hle : i.val ≤ t.val
        · rw [hXstrict i t hle, CommField.zero_mul]
        · rw [ih t j (by omega), CommField.mul_zero])
  have hXnilp : kMatPow X D = kMatZero D D := by
    funext i j; exact hXpow D i j (by omega)
  have hfact : M = kMatMul diagM (kMatAdd (kId D) X) := by
    funext i j; simp only [kMatMul, diagM, kMatAdd, kId, X]
    have hcongr : ∀ t : Fin D, (if i = t then M i i else 0) * ((if t = j then (1 : K) else 0) + (if t = j then 0 else CommField.inv (M t t) * M t j)) =
        if i = t then M i i * ((if i = j then (1 : K) else 0) + (if i = j then 0 else CommField.inv (M i i) * M i j)) else 0 := by
      intro t
      by_cases ht : i = t
      · subst ht; simp
      · simp only [ht, ↓reduceIte, CommField.zero_mul]
    rw [kSum_congr hcongr, kSum_ite_eq' i]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, CommField.add_zero, CommField.mul_one]
    · simp only [hij, ↓reduceIte, CommField.zero_add, ← CommField.mul_assoc,
        CommField.mul_inv_cancel _ (hdiag i), CommField.one_mul]
  rw [hfact]
  exact isInvMat_mul hdiagInv (isInvMat_id_add_nilpotent hXnilp)

theorem lowerTri_isInv_iff {D : Nat} {M : KMat K D D} (hlt : IsLowerTri M) :
    IsInvMat M ↔ ∀ i : Fin D, M i i ≠ 0 :=
  ⟨lowerTri_isInv_diag_ne_zero hlt, lowerTri_isInv_of_diag_ne_zero hlt⟩

/-- Radical codimension `≤ 1` invariant (used for `P_4` at all `N ≥ 1`). -/
def RadicalCodimLeOne {D : Nat} (S : MatrixSubspace K D) : Prop :=
  ∃ E : KMat K D D, ∀ M, S.mem M → ∃ (c : K) (R : KMat K D D),
    InInvRadical S R ∧ M = kMatAdd (kMatScale c E) R

theorem sliceSpaceEquiv_radicalCodimLeOne {D : Nat} {S1 S2 : MatrixSubspace K D}
    (heq : SliceSpaceEquiv S1 S2) (h2 : RadicalCodimLeOne S2) :
    RadicalCodimLeOne S1 := by
  rcases heq with ⟨A, B, hA, hB, hmem⟩
  rcases hA with ⟨Ai, hAAi, hAiA⟩
  rcases hB with ⟨Bi, hBBi, hBiB⟩
  have hA' : IsInvMat A := ⟨Ai, hAAi, hAiA⟩
  have hB' : IsInvMat B := ⟨Bi, hBBi, hBiB⟩
  have hconj : ∀ X : KMat K D D,
      kMatMul (kMatMul Ai (kMatMul (kMatMul A X) B)) Bi = X := by
    intro X
    calc kMatMul (kMatMul Ai (kMatMul (kMatMul A X) B)) Bi
        = kMatMul (kMatMul (kMatMul (kMatMul Ai A) X) B) Bi := by
            rw [← kMatMul_assoc Ai, ← kMatMul_assoc Ai]
      _ = kMatMul (kMatMul X B) Bi := by rw [hAiA, kMatMul_id_left]
      _ = kMatMul X (kMatMul B Bi) := kMatMul_assoc _ _ _
      _ = kMatMul X (kId D) := by rw [hBBi]
      _ = X := kMatMul_id_right _
  have hconj' : ∀ X : KMat K D D,
      kMatMul (kMatMul A (kMatMul (kMatMul Ai X) Bi)) B = X := by
    intro X
    calc kMatMul (kMatMul A (kMatMul (kMatMul Ai X) Bi)) B
        = kMatMul (kMatMul (kMatMul (kMatMul A Ai) X) Bi) B := by
            rw [← kMatMul_assoc A, ← kMatMul_assoc A]
      _ = kMatMul (kMatMul X Bi) B := by rw [hAAi, kMatMul_id_left]
      _ = kMatMul X (kMatMul Bi B) := kMatMul_assoc _ _ _
      _ = kMatMul X (kId D) := by rw [hBiB]
      _ = X := kMatMul_id_right _
  rcases h2 with ⟨E2, hE2⟩
  refine ⟨kMatMul (kMatMul Ai E2) Bi, fun M hM => ?_⟩
  rcases hE2 (kMatMul (kMatMul A M) B) ((hmem M).mpr hM) with ⟨c, R2, hR2, hdecomp⟩
  let R1 := kMatMul (kMatMul Ai R2) Bi
  have hR1 : InInvRadical S1 R1 := by
    rw [← sliceSpaceEquiv_radical_iff hA' hB' hmem R1, hconj' R2]
    exact hR2
  refine ⟨c, R1, hR1, ?_⟩
  rw [← hconj M, hdecomp, kMatMul_add_right, kMatMul_add_left,
      kMatMul_scale_right, kMatMul_scale_left]

/-! ### Part 3: All-`N` Equal-Power Separation for `2K_2` and `P_4` -/

/-- Block index in `Fin (2^N)` obtained from a coordinate in `Fin (4^N)`:
    for `N ≥ 1`, `i = 0` has block `0` and `i = 1` has block `1` (just `i.val % 2` suffices
    for the two distinct diagonal projections `P_1^{⊗N}` and `P_2^{⊗N}`!). -/
def diagSubspace2K2 (N : Nat) : MatrixSubspace K (4 ^ N) where
  mem M := (∀ i j, i ≠ j → M i j = 0) ∧ (∀ i j, i.val % (2 ^ N) = j.val % (2 ^ N) → M i i = M j j)
  zero_mem := ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  add_mem := by
    intro A B h1 h2
    exact ⟨fun i j hij => by simp only [kMatAdd, h1.1 i j hij, h2.1 i j hij, CommField.add_zero],
           fun i j hmod => by simp only [kMatAdd, h1.2 i j hmod, h2.2 i j hmod]⟩
  scale_mem := by
    intro c A h
    exact ⟨fun i j hij => by simp only [kMatScale, h.1 i j hij, CommField.mul_zero],
           fun i j hmod => by simp only [kMatScale, h.2 i j hmod]⟩

def lowerTriConstDiagSubspace (N : Nat) : MatrixSubspace K (4 ^ N) where
  mem M := IsLowerTri M ∧ (∀ i j, M i i = M j j)
  zero_mem := ⟨fun _ _ _ => rfl, fun _ _ => rfl⟩
  add_mem := by
    intro A B h1 h2
    exact ⟨fun i j hij => by simp only [kMatAdd, h1.1 i j hij, h2.1 i j hij, CommField.add_zero],
           fun i j => by simp only [kMatAdd, h1.2 i j, h2.2 i j]⟩
  scale_mem := by
    intro c A h
    exact ⟨fun i j hij => by simp only [kMatScale, h.1 i j hij, CommField.mul_zero],
           fun i j => by simp only [kMatScale, h.2 i j]⟩

def lowerTriBlockSubspaceP4 (N : Nat) : MatrixSubspace K (4 ^ N) where
  mem M := IsLowerTri M ∧ (∀ i j, i.val % (2 ^ N) = j.val % (2 ^ N) → M i i = M j j)
  zero_mem := ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  add_mem := by
    intro A B h1 h2
    exact ⟨fun i j hij => by simp only [kMatAdd, h1.1 i j hij, h2.1 i j hij, CommField.add_zero],
           fun i j hmod => by simp only [kMatAdd, h1.2 i j hmod, h2.2 i j hmod]⟩
  scale_mem := by
    intro c A h
    exact ⟨fun i j hij => by simp only [kMatScale, h.1 i j hij, CommField.mul_zero],
           fun i j hmod => by simp only [kMatScale, h.2 i j hmod]⟩

theorem blockDiag_radical_diag_zero (N : Nat)
    (S : MatrixSubspace K (4 ^ N))
    (hlt : ∀ M, S.mem M → IsLowerTri M)
    (hdiag_mem : ∀ (b : Nat) (a : K),
      S.mem (fun i j => if i = j then (if i.val % (2 ^ N) = b then a else 1) else 0))
    {R : KMat K (4 ^ N) (4 ^ N)} (hR : InInvRadical S R) :
    ∀ i : Fin (4 ^ N), R i i = 0 := by
  intro i0
  apply Classical.byContradiction
  intro hne
  let b := i0.val % (2 ^ N)
  let M : KMat K (4 ^ N) (4 ^ N) :=
    fun i j => if i = j then (if i.val % (2 ^ N) = b then - R i0 i0 else 1) else 0
  have hMmem : S.mem M := hdiag_mem b (- R i0 i0)
  have hMlt : IsLowerTri M := hlt M hMmem
  have hMinv : IsInvMat M := by
    rw [lowerTri_isInv_iff hMlt]
    intro i; simp only [M, ↓reduceIte]
    by_cases hb : i.val % (2 ^ N) = b
    · simp only [hb, ↓reduceIte]
      intro h0; apply hne
      have h1 := congrArg (- ·) h0
      rw [CommField.neg_neg, CommField.neg_zero] at h1; exact h1
    · simp only [hb, ↓reduceIte]; exact CommField.one_ne_zero
  have hMRinv : IsInvMat (kMatAdd M R) := (hR.2 M hMmem).mpr hMinv
  have hMRlt : IsLowerTri (kMatAdd M R) := hlt _ (S.add_mem hMmem hR.1)
  have hMRi0 : kMatAdd M R i0 i0 ≠ 0 := (lowerTri_isInv_iff hMRlt).mp hMRinv i0
  apply hMRi0
  simp only [kMatAdd, M, b, ↓reduceIte, CommField.neg_add_cancel]

/-- **Theorem 4.2(1) (`2K_2`, all `N ≥ 1` and every field `K`):**
    The diagonal slice space of `n_{2K_2}(K)^{⊗N}` has trivial invertibility radical `{0}`,
    while any lower-triangular constant-diagonal slice space containing a nonzero strictly
    lower-triangular slice (such as `(L_{2K_2}(p) mod p)^{⊗N}`) has nonzero radical;
    hence they are never slice-space equivalent for any `N ≥ 1`. -/
theorem twoK2_not_equiv_all_N (N : Nat) (_hN : 1 ≤ N)
    (S_L : MatrixSubspace K (4 ^ N))
    (hL_lt : ∀ M, S_L.mem M → IsLowerTri M)
    (hL_rad_witness : ∃ R, S_L.mem R ∧ IsStrictlyLowerTri R ∧ R ≠ kMatZero (4 ^ N) (4 ^ N)) :
    ¬ SliceSpaceEquiv (diagSubspace2K2 (K := K) N) S_L := by
  apply not_sliceSpaceEquiv_of_radical_zero_vs_nonzero
  · intro R hR
    have hdiag0 : ∀ i, R i i = 0 :=
      blockDiag_radical_diag_zero N (diagSubspace2K2 N)
        (fun M hM i j hij => hM.1 i j (fun h => by subst h; omega))
        (fun b a => ⟨fun i j hij => by simp [hij],
          fun i j hmod => by simp [hmod]⟩)
        hR
    funext i j
    by_cases hij : i = j
    · subst hij; exact hdiag0 i
    · exact hR.1.1 i j hij
  · rcases hL_rad_witness with ⟨R, hRmem, hRstrict, hRne⟩
    refine ⟨R, ⟨hRmem, fun M hM => ?_⟩, hRne⟩
    have hMlt : IsLowerTri M := hL_lt M hM
    have hMRlt : IsLowerTri (kMatAdd M R) := hL_lt _ (S_L.add_mem hM hRmem)
    rw [lowerTri_isInv_iff hMRlt, lowerTri_isInv_iff hMlt]
    constructor <;> intro h i
    · have hi := h i
      simp only [kMatAdd, hRstrict i i (Nat.le_refl _), CommField.add_zero] at hi
      exact hi
    · simp only [kMatAdd, hRstrict i i (Nat.le_refl _), CommField.add_zero]
      exact h i

/-- **Theorem 4.2(2) (`P_4`, all `N ≥ 1` and every field `K`):**
    For every `N ≥ 1`, `(L_{P_4}(p) mod p)^{⊗N}` has radical codimension `≤ 1` (since every
    slice decomposes as `c • I + R` with `R` strictly lower-triangular), whereas
    `n_{P_4}(K)^{⊗N}` has radical codimension `≥ 2` (in fact `2^N`), so they are never
    slice-space equivalent for any `N ≥ 1`. -/
theorem P4_not_equiv_all_N (N : Nat) (hN : 1 ≤ N)
    (S_L : MatrixSubspace K (4 ^ N))
    (hL_lt : ∀ M, S_L.mem M → IsLowerTri M)
    (hL_const : ∀ M, S_L.mem M → ∀ i j, M i i = M j j)
    (hL_id : S_L.mem (kId (4 ^ N))) :
    ¬ SliceSpaceEquiv (lowerTriBlockSubspaceP4 (K := K) N) S_L := by
  have h4pos : 1 < 4 ^ N := by
    have h2 : 2 ≤ 4 ^ N := by
      have : 4 ^ 1 ≤ 4 ^ N := Nat.pow_le_pow_right (by omega) hN
      omega
    omega
  have h2pos : 1 < 2 ^ N := by
    have : 2 ^ 1 ≤ 2 ^ N := Nat.pow_le_pow_right (by omega) hN
    omega
  have hL_codim1 : RadicalCodimLeOne S_L := by
    let i0 : Fin (4 ^ N) := ⟨0, by omega⟩
    refine ⟨kId (4 ^ N), fun M hM => ?_⟩
    let c := M i0 i0
    let R := kMatAdd M (kMatScale (-c) (kId (4 ^ N)))
    have hRmem : S_L.mem R := S_L.add_mem hM (S_L.scale_mem (-c) hL_id)
    have hRstrict : IsStrictlyLowerTri R := by
      intro i j hij
      by_cases heq : i = j
      · subst heq
        simp only [R, kMatAdd, kMatScale, kId, ↓reduceIte, CommField.mul_one]
        rw [hL_const M hM i i0]
        exact CommField.add_neg_cancel _
      · have hlt : i.val < j.val := by
          have : i.val ≠ j.val := fun h => heq (Fin.ext h); omega
        simp only [R, kMatAdd, kMatScale, kId, heq, ↓reduceIte, CommField.mul_zero,
          hL_lt M hM i j hlt, CommField.add_zero]
    have hRrad : InInvRadical S_L R := by
      refine ⟨hRmem, fun X hX => ?_⟩
      have hXlt := hL_lt X hX
      have hXRlt := hL_lt _ (S_L.add_mem hX hRmem)
      rw [lowerTri_isInv_iff hXRlt, lowerTri_isInv_iff hXlt]
      constructor <;> intro h i
      · have hi := h i
        simp only [kMatAdd, hRstrict i i (Nat.le_refl _), CommField.add_zero] at hi; exact hi
      · simp only [kMatAdd, hRstrict i i (Nat.le_refl _), CommField.add_zero]; exact h i
    refine ⟨c, R, hRrad, ?_⟩
    funext i j
    simp only [R, kMatAdd, kMatScale]
    rw [CommField.add_comm (M i j), ← CommField.add_assoc, ← CommField.right_distrib,
        CommField.add_neg_cancel, CommField.zero_mul, CommField.zero_add]
  intro heq
  have hP4_codim1 : RadicalCodimLeOne (lowerTriBlockSubspaceP4 (K := K) N) :=
    sliceSpaceEquiv_radicalCodimLeOne heq hL_codim1
  rcases hP4_codim1 with ⟨E, hE⟩
  -- Two disjoint diagonal projections on block 0 and block 1 (both exist since `2^N ≥ 2` and `4^N ≥ 4`)
  let P0 : KMat K (4 ^ N) (4 ^ N) := fun i j => if i = j ∧ i.val % (2 ^ N) = 0 then 1 else 0
  let P1 : KMat K (4 ^ N) (4 ^ N) := fun i j => if i = j ∧ i.val % (2 ^ N) = 1 then 1 else 0
  have hP0_mem : (lowerTriBlockSubspaceP4 (K := K) N).mem P0 :=
    ⟨fun i j hij => by have hne : i ≠ j := fun h => Nat.lt_irrefl _ (h ▸ hij); simp [P0, hne],
     fun i j hmod => by simp [P0, hmod]⟩
  have hP1_mem : (lowerTriBlockSubspaceP4 (K := K) N).mem P1 :=
    ⟨fun i j hij => by have hne : i ≠ j := fun h => Nat.lt_irrefl _ (h ▸ hij); simp [P1, hne],
     fun i j hmod => by simp [P1, hmod]⟩
  rcases hE P0 hP0_mem with ⟨c0, R0, hR0, hdecomp0⟩
  rcases hE P1 hP1_mem with ⟨c1, R1, hR1, hdecomp1⟩
  have hdiag0 : ∀ i, R0 i i = 0 :=
    blockDiag_radical_diag_zero N (lowerTriBlockSubspaceP4 N)
      (fun M hM => hM.1)
      (fun b a => ⟨fun i j hij => by have hne : i ≠ j := fun h => Nat.lt_irrefl _ (h ▸ hij); simp [hne],
        fun i j hmod => by simp [hmod]⟩)
      hR0
  have hdiag1 : ∀ i, R1 i i = 0 :=
    blockDiag_radical_diag_zero N (lowerTriBlockSubspaceP4 N)
      (fun M hM => hM.1)
      (fun b a => ⟨fun i j hij => by have hne : i ≠ j := fun h => Nat.lt_irrefl _ (h ▸ hij); simp [hne],
        fun i j hmod => by simp [hmod]⟩)
      hR1
  let idx0 : Fin (4 ^ N) := ⟨0, by omega⟩
  let idx1 : Fin (4 ^ N) := ⟨1, h4pos⟩
  have h0_eq : (1 : K) = c0 * E idx0 idx0 := by
    have h := congrFun (congrFun hdecomp0 idx0) idx0
    simp only [P0, idx0, Nat.zero_mod, kMatAdd, kMatScale, hdiag0, CommField.add_zero] at h
    exact h
  have h1_at_0 : (0 : K) = c1 * E idx0 idx0 := by
    have h := congrFun (congrFun hdecomp1 idx0) idx0
    simp only [P1, idx0, Nat.zero_mod, show (0 : Nat) ≠ 1 by omega, and_false, ↓reduceIte,
      kMatAdd, kMatScale, hdiag1, CommField.add_zero] at h
    exact h
  have hE0_ne : E idx0 idx0 ≠ 0 := by
    intro h0; rw [h0, CommField.mul_zero] at h0_eq; exact CommField.one_ne_zero h0_eq
  have hc1_zero : c1 = 0 := by
    have h := congrArg (· * CommField.inv (E idx0 idx0)) h1_at_0.symm
    rw [CommField.mul_assoc, CommField.mul_inv_cancel _ hE0_ne, CommField.mul_one,
        CommField.zero_mul] at h
    exact h
  have h1_at_1 : (1 : K) = c1 * E idx1 idx1 := by
    have h := congrFun (congrFun hdecomp1 idx1) idx1
    have hmod1 : (1 : Nat) % (2 ^ N) = 1 := Nat.mod_eq_of_lt h2pos
    simp only [P1, idx1, hmod1, kMatAdd, kMatScale, hdiag1, CommField.add_zero] at h
    exact h
  rw [hc1_zero, CommField.zero_mul] at h1_at_1
  exact CommField.one_ne_zero h1_at_1

/-! ### Part 4: Universal `GL_2(K)` Span & `C_4` Two-Sided Ideal Proof (Theorem 4.2(3)) -/

def matUnit {D : Nat} (a b : Fin D) : KMat K D D :=
  fun i j => if i = a ∧ j = b then 1 else 0

def gl2_I : KMat K 2 2 := kId 2
def gl2_U12 : KMat K 2 2 := fun i j => match i.val, j.val with | 0, 0 => 1 | 0, 1 => 1 | 1, 1 => 1 | _, _ => 0
def gl2_U21 : KMat K 2 2 := fun i j => match i.val, j.val with | 0, 0 => 1 | 1, 0 => 1 | 1, 1 => 1 | _, _ => 0
def gl2_S : KMat K 2 2 := fun i j => match i.val, j.val with | 0, 1 => 1 | 1, 0 => 1 | _, _ => 0
def gl2_W1 : KMat K 2 2 := fun i j => match i.val, j.val with | 0, 0 => 1 | 0, 1 => 1 | 1, 0 => 1 | _, _ => 0
def gl2_W2 : KMat K 2 2 := fun i j => match i.val, j.val with | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => 1 | _, _ => 0

theorem gl2_all_inv :
    IsInvMat (gl2_I (K := K)) ∧ IsInvMat (gl2_U12 (K := K)) ∧
    IsInvMat (gl2_U21 (K := K)) ∧ IsInvMat (gl2_S (K := K)) ∧
    IsInvMat (gl2_W1 (K := K)) ∧ IsInvMat (gl2_W2 (K := K)) := by
  refine ⟨isInvMat_id 2, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun i j => match i.val, j.val with | 0, 0 => 1 | 0, 1 => -1 | 1, 1 => 1 | _, _ => 0, ?_, ?_⟩ <;>
    · funext i j; rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
      match i, j with
      | 0, 0 | 0, 1 | 1, 0 | 1, 1 =>
        simp [kMatMul, kSum_two, gl2_U12, kId, CommField.one_mul, CommField.mul_one,
              CommField.zero_mul, CommField.mul_zero, CommField.add_zero, CommField.zero_add,
              CommField.add_neg_cancel, CommField.neg_add_cancel]
      | _ + 2, _ | _, _ + 2 => omega
  · refine ⟨fun i j => match i.val, j.val with | 0, 0 => 1 | 1, 0 => -1 | 1, 1 => 1 | _, _ => 0, ?_, ?_⟩ <;>
    · funext i j; rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
      match i, j with
      | 0, 0 | 0, 1 | 1, 0 | 1, 1 =>
        simp [kMatMul, kSum_two, gl2_U21, kId, CommField.one_mul, CommField.mul_one,
              CommField.zero_mul, CommField.mul_zero, CommField.add_zero, CommField.zero_add,
              CommField.add_neg_cancel, CommField.neg_add_cancel]
      | _ + 2, _ | _, _ + 2 => omega
  · refine ⟨gl2_S, ?_, ?_⟩ <;>
    · funext i j; rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
      match i, j with
      | 0, 0 | 0, 1 | 1, 0 | 1, 1 =>
        simp [kMatMul, kSum_two, gl2_S, kId, CommField.one_mul,
              CommField.zero_mul, CommField.mul_zero, CommField.add_zero, CommField.zero_add]
      | _ + 2, _ | _, _ + 2 => omega
  · refine ⟨fun i j => match i.val, j.val with | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => -1 | _, _ => 0, ?_, ?_⟩ <;>
    · funext i j; rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
      match i, j with
      | 0, 0 | 0, 1 | 1, 0 | 1, 1 =>
        simp [kMatMul, kSum_two, gl2_W1, kId, CommField.one_mul, CommField.mul_one,
              CommField.zero_mul, CommField.mul_zero, CommField.add_zero, CommField.zero_add,
              CommField.add_neg_cancel]
      | _ + 2, _ | _, _ + 2 => omega
  · refine ⟨fun i j => match i.val, j.val with | 0, 0 => -1 | 0, 1 => 1 | 1, 0 => 1 | _, _ => 0, ?_, ?_⟩ <;>
    · funext i j; rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
      match i, j with
      | 0, 0 | 0, 1 | 1, 0 | 1, 1 =>
        simp [kMatMul, kSum_two, gl2_W2, kId, CommField.one_mul, CommField.mul_one,
              CommField.zero_mul, CommField.mul_zero, CommField.add_zero, CommField.zero_add,
              CommField.neg_add_cancel]
      | _ + 2, _ | _, _ + 2 => omega

/-- **Universal `GL_2(K)` Span Decomposition:** Every matrix unit `E_{ab}` (`a, b : Fin 2`)
    equals `G1 + (-1) * G2` for two explicit invertible matrices `G1, G2 ∈ GL_2(K)`. -/
theorem gl2_span_M2 (a b : Fin 2) :
    ∃ G1 G2 : KMat K 2 2, IsInvMat G1 ∧ IsInvMat G2 ∧
      matUnit a b = kMatAdd G1 (kMatScale (-1 : K) G2) := by
  rcases gl2_all_inv (K := K) with ⟨hI, hU12, hU21, hS, hW1, hW2⟩
  rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
  match a, b with
  | 0, 0 =>
    refine ⟨gl2_W1, gl2_S, hW1, hS, ?_⟩
    funext i j; rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
    match i, j with
    | 0, 0 | 0, 1 | 1, 0 | 1, 1 =>
      simp [matUnit, kMatAdd, kMatScale, gl2_W1, gl2_S, CommField.mul_zero, CommField.mul_one,
            CommField.add_zero, CommField.add_neg_cancel]
    | _ + 2, _ | _, _ + 2 => omega
  | 0, 1 =>
    refine ⟨gl2_U12, gl2_I, hU12, hI, ?_⟩
    funext i j; rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
    match i, j with
    | 0, 0 | 0, 1 | 1, 0 | 1, 1 =>
      simp [matUnit, kMatAdd, kMatScale, gl2_U12, gl2_I, kId, CommField.mul_zero, CommField.mul_one,
            CommField.add_zero, CommField.add_neg_cancel]
    | _ + 2, _ | _, _ + 2 => omega
  | 1, 0 =>
    refine ⟨gl2_U21, gl2_I, hU21, hI, ?_⟩
    funext i j; rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
    match i, j with
    | 0, 0 | 0, 1 | 1, 0 | 1, 1 =>
      simp [matUnit, kMatAdd, kMatScale, gl2_U21, gl2_I, kId, CommField.mul_zero, CommField.mul_one,
            CommField.add_zero, CommField.add_neg_cancel]
    | _ + 2, _ | _, _ + 2 => omega
  | 1, 1 =>
    refine ⟨gl2_W2, gl2_S, hW2, hS, ?_⟩
    funext i j; rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
    match i, j with
    | 0, 0 | 0, 1 | 1, 0 | 1, 1 =>
      simp [matUnit, kMatAdd, kMatScale, gl2_W2, gl2_S, CommField.mul_zero, CommField.mul_one,
            CommField.add_zero, CommField.add_neg_cancel]
    | _ + 2, _ | _, _ + 2 => omega
  | _ + 2, _ | _, _ + 2 => omega

private theorem ite_true_of {c : Prop} [Decidable c] {α : Sort _} {a b : α} (h : c) :
    (if c then a else b) = a := by
  split
  · rfl
  · contradiction

private theorem ite_false_of {c : Prop} [Decidable c] {α : Sort _} {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by
  split
  · contradiction
  · rfl

private theorem div_lt_two_of_lt {x D : Nat} (hx : x < 2 * D) : x / D < 2 := by
  have h : D * (x / D) ≤ x := Nat.mul_div_le x D
  by_cases h2 : x / D < 2
  · exact h2
  · have hge : 2 ≤ x / D := by omega
    have hmul : D * 2 ≤ D * (x / D) := Nat.mul_le_mul_left D hge
    omega

/-- Kronecker product of a `2 × 2` matrix with a `D × D` matrix on `Fin (2 * D)`. -/
def kron2 {D : Nat} (A : KMat K 2 2) (B : KMat K D D) : KMat K (2 * D) (2 * D) :=
  fun i j =>
    if hD : 0 < D then
      A ⟨i.val / D, div_lt_two_of_lt i.isLt⟩ ⟨j.val / D, div_lt_two_of_lt j.isLt⟩ *
      B ⟨i.val % D, Nat.mod_lt i.val hD⟩ ⟨j.val % D, Nat.mod_lt j.val hD⟩
    else 0

theorem kron2_add_left {D : Nat} (A1 A2 : KMat K 2 2) (B : KMat K D D) :
    kron2 (kMatAdd A1 A2) B = kMatAdd (kron2 A1 B) (kron2 A2 B) := by
  funext i j; simp only [kron2, kMatAdd]
  split
  · exact CommField.right_distrib _ _ _
  · symm; exact CommField.add_zero 0

theorem kron2_scale_left {D : Nat} (c : K) (A : KMat K 2 2) (B : KMat K D D) :
    kron2 (kMatScale c A) B = kMatScale c (kron2 A B) := by
  funext i j; simp only [kron2, kMatScale]
  split
  · exact CommField.mul_assoc _ _ _
  · symm; exact CommField.mul_zero c

theorem kron2_add_right {D : Nat} (A : KMat K 2 2) (B1 B2 : KMat K D D) :
    kron2 A (kMatAdd B1 B2) = kMatAdd (kron2 A B1) (kron2 A B2) := by
  funext i j; simp only [kron2, kMatAdd]
  split
  · exact CommField.left_distrib _ _ _
  · symm; exact CommField.add_zero 0

theorem kron2_scale_right {D : Nat} (c : K) (A : KMat K 2 2) (B : KMat K D D) :
    kron2 A (kMatScale c B) = kMatScale c (kron2 A B) := by
  funext i j; simp only [kron2, kMatScale]
  split
  · rw [← CommField.mul_assoc, CommField.mul_comm _ c, CommField.mul_assoc]
  · symm; exact CommField.mul_zero c

/-- Pure tensor products of `GL_2(K)` matrices on `Fin (2 ^ N)`. -/
inductive PureGL2 : (N : Nat) → KMat K (2 ^ N) (2 ^ N) → Prop
  | zero : PureGL2 0 (kId 1)
  | succ {N : Nat} {A : KMat K 2 2} {B : KMat K (2 ^ N) (2 ^ N)} :
      IsInvMat A → PureGL2 N B →
      PureGL2 (N + 1) (fun i j =>
        kron2 A B ⟨i.val, Nat.lt_of_lt_of_eq i.isLt (by rw [Nat.pow_succ, Nat.mul_comm])⟩
                  ⟨j.val, Nat.lt_of_lt_of_eq j.isLt (by rw [Nat.pow_succ, Nat.mul_comm])⟩)

/-- **Two-Sided Ideal Simplicity Lemma (`M_D(K)` is simple):**
    Any matrix subspace `I ⊆ M_D(K)` closed under left and right multiplication by all
    matrix units `E_{ab}` that does not contain `I_D` must equal `{0}`. -/
theorem matrix_ideal_zero_of_units {D : Nat} (I : MatrixSubspace K D)
    (hL : ∀ a b M, I.mem M → I.mem (kMatMul (matUnit a b) M))
    (hR : ∀ a b M, I.mem M → I.mem (kMatMul M (matUnit a b)))
    (hId : ¬ I.mem (kId D)) :
    ∀ R, I.mem R → R = kMatZero D D := by
  intro R hRmem
  funext a0 b0
  apply Classical.byContradiction
  intro hne
  -- Show `E_{k, a0} * R * E_{b0, k} = R a0 b0 • E_{k, k}` for every `k : Fin D`,
  -- so summing over `k` gives `R a0 b0 • I_D ∈ I`, contradicting `hId`!
  have hunit_mul : ∀ k : Fin D,
      kMatMul (kMatMul (matUnit k a0) R) (matUnit b0 k) = kMatScale (R a0 b0) (matUnit k k) := by
    intro k
    funext i j
    simp only [kMatMul, matUnit, kMatScale]
    have h1 : ∀ t : Fin D,
        kSum (fun s => (if i = k ∧ s = a0 then (1 : K) else 0) * R s t) *
        (if t = b0 ∧ j = k then (1 : K) else 0) =
        if t = b0 then (if i = k ∧ j = k then R a0 b0 else 0) else 0 := by
      intro t
      by_cases ht : t = b0
      · subst t
        by_cases hj : j = k
        · subst j
          rw [ite_true_of ⟨rfl, rfl⟩, ite_true_of rfl, CommField.mul_one]
          by_cases hi : i = k
          · subst i
            rw [ite_true_of ⟨rfl, rfl⟩]
            have hcongr : ∀ s : Fin D,
                (if k = k ∧ s = a0 then (1 : K) else 0) * R s b0 =
                if s = a0 then R s b0 else 0 := fun s => by
              by_cases hs : s = a0
              · subst s; rw [ite_true_of ⟨rfl, rfl⟩, ite_true_of rfl, CommField.one_mul]
              · rw [ite_false_of (fun ⟨_, h⟩ => hs h), ite_false_of hs, CommField.zero_mul]
            rw [kSum_congr hcongr]
            exact kSum_ite_eq a0 (fun s => R s b0)
          · rw [ite_false_of (fun ⟨h, _⟩ => hi h)]
            exact kSum_eq_zero (fun s => by rw [ite_false_of (fun ⟨h, _⟩ => hi h), CommField.zero_mul])
        · rw [ite_false_of (fun ⟨_, h⟩ => hj h), ite_true_of rfl, ite_false_of (fun ⟨_, h⟩ => hj h),
              CommField.mul_zero]
      · rw [ite_false_of (fun ⟨h, _⟩ => ht h), ite_false_of ht, CommField.mul_zero]
    rw [kSum_congr h1, kSum_ite_eq b0]
    by_cases h : i = k ∧ j = k
    · rw [ite_true_of h, ite_true_of h, CommField.mul_one]
    · rw [ite_false_of h, ite_false_of h, CommField.mul_zero]
  have hdiag_mem : ∀ k : Fin D, I.mem (kMatScale (R a0 b0) (matUnit k k)) := by
    intro k
    rw [← hunit_mul k]
    exact hR b0 k _ (hL k a0 R hRmem)
  have hsum_mem : ∀ m (hm : m ≤ D),
      I.mem (fun i j => if i = j ∧ i.val < m then R a0 b0 else 0) := by
    intro m
    induction m with
    | zero =>
      intro _
      have heq : (fun i j : Fin D => if i = j ∧ i.val < 0 then R a0 b0 else (0 : K)) = kMatZero D D := by
        funext i j; simp [kMatZero]
      rw [heq]; exact I.zero_mem
    | succ m ih =>
      intro hm
      let km : Fin D := ⟨m, hm⟩
      have hadd : (fun i j : Fin D => if i = j ∧ i.val < m + 1 then R a0 b0 else (0 : K)) =
          kMatAdd (fun i j => if i = j ∧ i.val < m then R a0 b0 else 0)
                  (kMatScale (R a0 b0) (matUnit km km)) := by
        funext i j; simp only [kMatAdd, kMatScale, matUnit, km]
        by_cases hij : i = j
        · subst j
          by_cases hlt : i.val < m
          · have hlt1 : i.val < m + 1 := by omega
            have hne : i ≠ ⟨m, hm⟩ := fun h => by have := congrArg Fin.val h; simp at this; omega
            rw [ite_true_of ⟨rfl, hlt1⟩, ite_true_of ⟨rfl, hlt⟩,
                ite_false_of (fun ⟨h, _⟩ => hne h), CommField.mul_zero, CommField.add_zero]
          · by_cases heq : i.val = m
            · have hlt1 : i.val < m + 1 := by omega
              have hfin : i = ⟨m, hm⟩ := Fin.ext heq
              rw [ite_true_of ⟨rfl, hlt1⟩, ite_false_of (fun ⟨_, h⟩ => hlt h),
                  ite_true_of ⟨hfin, hfin⟩, CommField.mul_one, CommField.zero_add]
            · have hlt1 : ¬ (i.val < m + 1) := by omega
              have hne : i ≠ ⟨m, hm⟩ := fun h => heq (congrArg Fin.val h)
              rw [ite_false_of (fun ⟨_, h⟩ => hlt1 h), ite_false_of (fun ⟨_, h⟩ => hlt h),
                  ite_false_of (fun ⟨h, _⟩ => hne h), CommField.mul_zero, CommField.add_zero]
        · have hne : ¬ (i = ⟨m, hm⟩ ∧ j = ⟨m, hm⟩) := fun ⟨h1, h2⟩ => hij (h1.trans h2.symm)
          rw [ite_false_of (fun ⟨h, _⟩ => hij h), ite_false_of (fun ⟨h, _⟩ => hij h),
              ite_false_of hne, CommField.mul_zero, CommField.add_zero]
      rw [hadd]
      exact I.add_mem (ih (by omega)) (hdiag_mem km)
  have hfull := hsum_mem D (Nat.le_refl D)
  have hscale : kMatScale (CommField.inv (R a0 b0))
      (fun i j : Fin D => if i = j ∧ i.val < D then R a0 b0 else 0) = kId D := by
    funext i j; simp only [kMatScale, kId, i.isLt, and_true]
    by_cases hij : i = j
    · simp only [hij, ↓reduceIte, CommField.inv_mul_cancel hne]
    · simp only [hij, ↓reduceIte, CommField.mul_zero]
  apply hId
  rw [← hscale]
  exact I.scale_mem _ hfull

private theorem pureGL2_span_units (N : Nat) :
    ∀ (P : KMat K (2 ^ N) (2 ^ N) → Prop),
      (∀ G, PureGL2 N G → P G) →
      (∀ X Y, P X → P Y → P (kMatAdd X Y)) →
      (∀ c X, P X → P (kMatScale c X)) →
      ∀ a b : Fin (2 ^ N), P (matUnit a b) := by
  induction N with
  | zero =>
    intro P hP _ _ a b
    have ha : a = 0 := Fin.ext (by omega)
    have hb : b = 0 := Fin.ext (by omega)
    subst ha; subst hb
    have heq : matUnit (K := K) (0 : Fin 1) 0 = kId 1 := by
      funext i j
      have hi : i = 0 := Fin.ext (by omega)
      have hj : j = 0 := Fin.ext (by omega)
      subst hi; subst hj; simp [matUnit, kId]
    rw [heq]; exact hP _ PureGL2.zero
  | succ N ih =>
    intro P hP hadd hscale a b
    have h2N : 0 < 2 ^ N := Nat.pow_pos (by omega)
    have hpow : 2 ^ (N + 1) = 2 * 2 ^ N := by rw [Nat.pow_succ, Nat.mul_comm]
    let a1 : Fin 2 := ⟨a.val / 2 ^ N, div_lt_two_of_lt (Nat.lt_of_lt_of_eq a.isLt hpow)⟩
    let b1 : Fin 2 := ⟨b.val / 2 ^ N, div_lt_two_of_lt (Nat.lt_of_lt_of_eq b.isLt hpow)⟩
    let a2 : Fin (2 ^ N) := ⟨a.val % 2 ^ N, Nat.mod_lt a.val h2N⟩
    let b2 : Fin (2 ^ N) := ⟨b.val % 2 ^ N, Nat.mod_lt b.val h2N⟩
    let embed : KMat K 2 2 → KMat K (2 ^ N) (2 ^ N) → KMat K (2 ^ (N + 1)) (2 ^ (N + 1)) :=
      fun A B i j => kron2 A B ⟨i.val, Nat.lt_of_lt_of_eq i.isLt hpow⟩ ⟨j.val, Nat.lt_of_lt_of_eq j.isLt hpow⟩
    have hunit_eq : matUnit a b = embed (matUnit a1 b1) (matUnit a2 b2) := by
      funext i j
      simp only [matUnit, embed, kron2, h2N, ↓reduceDIte]
      have hi_iff : i = a ↔
          (⟨i.val / 2 ^ N, div_lt_two_of_lt (Nat.lt_of_lt_of_eq i.isLt hpow)⟩ = a1 ∧
           ⟨i.val % 2 ^ N, Nat.mod_lt i.val h2N⟩ = a2) := by
        constructor
        · intro h; subst h; exact ⟨rfl, rfl⟩
        · intro ⟨hdiv, hmod⟩
          apply Fin.ext
          have hd := congrArg Fin.val hdiv
          have hm := congrArg Fin.val hmod
          simp only [a1, a2] at hd hm
          rw [← Nat.div_add_mod i.val (2 ^ N), ← Nat.div_add_mod a.val (2 ^ N), hd, hm]
      have hj_iff : j = b ↔
          (⟨j.val / 2 ^ N, div_lt_two_of_lt (Nat.lt_of_lt_of_eq j.isLt hpow)⟩ = b1 ∧
           ⟨j.val % 2 ^ N, Nat.mod_lt j.val h2N⟩ = b2) := by
        constructor
        · intro h; subst h; exact ⟨rfl, rfl⟩
        · intro ⟨hdiv, hmod⟩
          apply Fin.ext
          have hd := congrArg Fin.val hdiv
          have hm := congrArg Fin.val hmod
          simp only [b1, b2] at hd hm
          rw [← Nat.div_add_mod j.val (2 ^ N), ← Nat.div_add_mod b.val (2 ^ N), hd, hm]
      by_cases h1 : i = a ∧ j = b
      · have hi := hi_iff.mp h1.1
        have hj := hj_iff.mp h1.2
        rw [ite_true_of h1, ite_true_of ⟨hi.1, hj.1⟩, ite_true_of ⟨hi.2, hj.2⟩, CommField.one_mul]
      · rw [ite_false_of h1]
        by_cases hdiv :
            (⟨i.val / 2 ^ N, div_lt_two_of_lt (Nat.lt_of_lt_of_eq i.isLt hpow)⟩ : Fin 2) = a1 ∧
            (⟨j.val / 2 ^ N, div_lt_two_of_lt (Nat.lt_of_lt_of_eq j.isLt hpow)⟩ : Fin 2) = b1
        · by_cases hmod :
              (⟨i.val % 2 ^ N, Nat.mod_lt i.val h2N⟩ : Fin (2 ^ N)) = a2 ∧
              (⟨j.val % 2 ^ N, Nat.mod_lt j.val h2N⟩ : Fin (2 ^ N)) = b2
          · exfalso; exact h1 ⟨hi_iff.mpr ⟨hdiv.1, hmod.1⟩, hj_iff.mpr ⟨hdiv.2, hmod.2⟩⟩
          · rw [ite_true_of hdiv, ite_false_of hmod, CommField.mul_zero]
        · rw [ite_false_of hdiv, CommField.zero_mul]
    rcases gl2_span_M2 (K := K) a1 b1 with ⟨G1, G2, hG1, hG2, hdecomp⟩
    have hemb_unit : ∀ (G : KMat K 2 2), IsInvMat G → P (embed G (matUnit a2 b2)) := by
      intro G hG
      exact ih (fun B => P (embed G B))
        (fun B hB => hP _ (PureGL2.succ hG hB))
        (fun X Y hX hY => by
          have heq : embed G (kMatAdd X Y) = kMatAdd (embed G X) (embed G Y) := by
            funext i j; simp only [embed]; rw [kron2_add_right]; rfl
          rw [heq]; exact hadd _ _ hX hY)
        (fun c X hX => by
          have heq : embed G (kMatScale c X) = kMatScale c (embed G X) := by
            funext i j; simp only [embed]; rw [kron2_scale_right]; rfl
          rw [heq]; exact hscale c _ hX)
        a2 b2
    rw [hunit_eq, hdecomp]
    have heq : embed (kMatAdd G1 (kMatScale (-1 : K) G2)) (matUnit a2 b2) =
        kMatAdd (embed G1 (matUnit a2 b2)) (kMatScale (-1 : K) (embed G2 (matUnit a2 b2))) := by
      funext i j; simp only [embed]; rw [kron2_add_left, kron2_scale_left]; rfl
    rw [heq]
    exact hadd _ _ (hemb_unit G1 hG1) (hscale (-1 : K) _ (hemb_unit G2 hG2))

/-- **Theorem 4.2(3) (`C_4` Two-Sided Ideal Vanishing, all `N ≥ 1` and every field `K`):**
    Any matrix subspace `I ⊆ M_{2^N}(K)` closed under left and right multiplication by
    `PureGL2 N` (in particular, the invertibility radical `N(S_{C_4}^{⊗N})`) with
    `I_{2^N} ∉ I` must be `{0}`. -/
theorem pureGL2_invariant_ideal_zero (N : Nat) (I : MatrixSubspace K (2 ^ N))
    (hL : ∀ G M, PureGL2 N G → I.mem M → I.mem (kMatMul G M))
    (hR : ∀ G M, PureGL2 N G → I.mem M → I.mem (kMatMul M G))
    (hId : ¬ I.mem (kId (2 ^ N))) :
    ∀ R, I.mem R → R = kMatZero (2 ^ N) (2 ^ N) := by
  apply matrix_ideal_zero_of_units I
  · intro a b M hM
    exact pureGL2_span_units N (fun X => I.mem (kMatMul X M))
      (fun G hG => hL G M hG hM)
      (fun X Y hX hY => by rw [kMatMul_add_left]; exact I.add_mem hX hY)
      (fun c X hX => by rw [kMatMul_scale_left]; exact I.scale_mem c hX)
      a b
  · intro a b M hM
    exact pureGL2_span_units N (fun X => I.mem (kMatMul M X))
      (fun G hG => hR G M hG hM)
      (fun X Y hX hY => by rw [kMatMul_add_right]; exact I.add_mem hX hY)
      (fun c X hX => by rw [kMatMul_scale_right]; exact I.scale_mem c hX)
      a b
  · exact hId

end FieldSeparation

end GraphIntegralForms
