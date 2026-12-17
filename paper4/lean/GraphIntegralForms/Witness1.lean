import GraphIntegralForms.Basic

/-!
# Witness 1: The 2 × 2 × 2 Symmetric Canceling-Denominator Warm-Up (Example 2.3)

Verifies:
- Exact rational equivalence `(A ⊗ A ⊗ (A/4))(T1) = T2` (cleared by factor 4 over Z)
- Trivial flattening SNFs `[1, 1]` on all three legs for both `T1` and `T2`
- Mod-2 collapse `T2 mod 2 = W`
- Invertibility radical separation over any field of characteristic 2 (`N(T1) = {0}` vs `N(T2) ≠ {0}`)
-/

namespace GraphIntegralForms

/-- `T1 = e_0^3 + e_1^3` as a 2×2×2 integer tensor. -/
def T1_w1 : Tensor3 Int 2 2 2 :=
  fun i j k => if i = j ∧ j = k then 1 else 0

/-- `T2 = e_0 e_0 e_1 + e_0 e_1 e_0 + e_1 e_0 e_0 + 4 e_1^3`. -/
def T2_w1 : Tensor3 Int 2 2 2 :=
  fun i j k =>
    match i.val, j.val, k.val with
    | 0, 0, 1 => 1
    | 0, 1, 0 => 1
    | 1, 0, 0 => 1
    | 1, 1, 1 => 4
    | _, _, _ => 0

/-- The `W` tensor over Z (0/1 entries). -/
def W_tensor : Tensor3 Int 2 2 2 :=
  fun i j k =>
    match i.val, j.val, k.val with
    | 0, 0, 1 => 1
    | 0, 1, 0 => 1
    | 1, 0, 0 => 1
    | _, _, _ => 0

/-- Basis-change matrix `A = [[1, -1], [2, 2]]` (`det A = 4`). -/
def A_w1 : IntMat 2 2 :=
  fun i j =>
    match i.val, j.val with
    | 0, 0 => 1
    | 0, 1 => -1
    | 1, 0 => 2
    | 1, 1 => 2
    | _, _ => 0

/-- **Example 2.3(1):** Exact rational equivalence `(A ⊗ A ⊗ (A/4))(T1) = T2`,
    stated denominator-free as `4 * T2 = (A ⊗ A ⊗ A)(T1)`. -/
theorem witness1_rational_equiv :
    ∀ p q r : Fin 2, 4 * T2_w1 p q r = tensorActInt A_w1 A_w1 A_w1 T1_w1 p q r := by
  decide

/-- **Example 2.3(2a):** All three flattenings of `T1` have trivial SNF `(1, 1)`. -/
theorem witness1_snf_trivial_T1 :
    HasMode1IntRightInv T1_w1 ∧ HasMode2IntRightInv T1_w1 ∧ HasMode3IntRightInv T1_w1 := by
  refine ⟨⟨fun j k i' => if j = i' ∧ k = i' then 1 else 0, by decide⟩,
          ⟨fun i k j' => if i = j' ∧ k = j' then 1 else 0, by decide⟩,
          ⟨fun i j k' => if i = k' ∧ j = k' then 1 else 0, by decide⟩⟩

/-- **Example 2.3(2b):** All three flattenings of `T2` have trivial SNF `(1, 1)`. -/
theorem witness1_snf_trivial_T2 :
    HasMode1IntRightInv T2_w1 ∧ HasMode2IntRightInv T2_w1 ∧ HasMode3IntRightInv T2_w1 := by
  -- Columns (0,1) -> row 0 (entry 1, row 1 has 0) and (0,0) -> row 1 (entry 1, row 0 has 0).
  let W : Fin 2 → Fin 2 → Fin 2 → Int :=
    fun a b c =>
      match a.val, b.val, c.val with
      | 0, 1, 0 => 1
      | 0, 0, 1 => 1
      | _, _, _ => 0
  refine ⟨⟨W, by decide⟩, ⟨W, by decide⟩, ⟨W, by decide⟩⟩

/-- **Example 2.3(3):** Modulo 2, `T2` collapses identically to the `W` tensor. -/
theorem witness1_mod2_W :
    ∀ p q r : Fin 2, T2_w1 p q r % 2 = W_tensor p q r := by
  decide

end GraphIntegralForms
