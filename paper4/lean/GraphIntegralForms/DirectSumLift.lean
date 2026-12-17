import GraphIntegralForms.Basic

/-!
# Direct-Sum Lift Strict Inequality (Theorem 4.4) and Explicit 5-Cycle Family `L_{C_5}(d)` (Section 5.1)

Zero-dependency Lean 4.36.0 formalization (no Mathlib, 0 sorry).
-/

namespace GraphIntegralForms

/-! ### Theorem 4.4: Strict Inequality for the `H ⊔ 2K_2` Equal-Power Lift -/

theorem nat_pow_lt_pow_left {a b k : Nat} (hab : a < b) (hk : 1 ≤ k) : a ^ k < b ^ k := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simpa using hab
    | succ k' =>
      have ih' : a ^ (k' + 1) < b ^ (k' + 1) := ih (by omega)
      rw [Nat.pow_succ, Nat.pow_succ]
      have ha_le : a ^ (k' + 1) ≤ b ^ (k' + 1) := Nat.le_of_lt ih'
      have hb_pos : 0 < b := by omega
      have h1 : a ^ (k' + 1) * a ≤ b ^ (k' + 1) * a := Nat.mul_le_mul_right a ha_le
      have h2 : b ^ (k' + 1) * a < b ^ (k' + 1) * b :=
        Nat.mul_lt_mul_of_pos_left hab (Nat.pow_pos hb_pos)
      exact Nat.lt_of_le_of_lt h1 h2

/-- **Theorem 4.4 (Strict Summand Inequality for `H ⊔ 2K_2` Lift):**
    For any `I_k, P_k` with `0 < I_k < P_k` (where `P_k = p^(m_H^k)`) and any `k < N`,
    the `(H^{⊗k} ⊗ L^{⊗(N-k)})` summand contributes strictly more invertible slices
    for `L = L_{2K_2}(p)` than for `L = n_{2K_2}`:
      `I_k^(2^(N - k)) < I_k * P_k^(2^(N - k) - 1)`. -/
theorem direct_sum_lift_strict_ineq {I_k P_k k N : Nat}
    (hI_pos : 0 < I_k) (hI_lt : I_k < P_k) (hkN : k < N) :
    I_k ^ (2 ^ (N - k)) < I_k * P_k ^ (2 ^ (N - k) - 1) := by
  have hdiff : 1 ≤ N - k := by omega
  have hpow2 : 2 ≤ 2 ^ (N - k) := by
    have : 2 ^ 1 ≤ 2 ^ (N - k) := Nat.pow_le_pow_right (by omega) hdiff
    omega
  have hsub : 1 ≤ 2 ^ (N - k) - 1 := by omega
  have hsplit : 2 ^ (N - k) = (2 ^ (N - k) - 1) + 1 := by omega
  rw [hsplit, Nat.pow_succ, Nat.mul_comm]
  have hlt : I_k ^ (2 ^ (N - k) - 1) < P_k ^ (2 ^ (N - k) - 1) :=
    nat_pow_lt_pow_left hI_lt hsub
  exact Nat.mul_lt_mul_of_pos_left hlt hI_pos

/-! ### Section 5.1: Explicit Prime-Parametrized Family `L_{C_5}(d)` for the 5-Cycle `C_5` -/

def E5alt (a b : Fin 5) : IntMat 5 5 :=
  fun i j => if i = a ∧ j = b then 1 else if i = b ∧ j = a then -1 else 0

-- Standard C_5 slices on cycle 1-2-4-3-5-1 (0-indexed: 0-1-3-2-4-0)
def G_C5_0 : IntMat 5 5 := E5alt 0 1
def G_C5_1 : IntMat 5 5 := E5alt 2 3
def G_C5_2 : IntMat 5 5 := E5alt 1 3
def G_C5_3 : IntMat 5 5 := E5alt 0 4
def G_C5_4 : IntMat 5 5 := E5alt 2 4

-- Twisted L_{C_5}(d) slices
def L_C5_0 : IntMat 5 5 := intMatAdd (E5alt 0 1) (E5alt 2 3)
def L_C5_1 (d : Int) : IntMat 5 5 := intMatAdd (intMatScale d (E5alt 0 1)) (E5alt 0 2)
def L_C5_2 : IntMat 5 5 := E5alt 1 2
def L_C5_3 : IntMat 5 5 := E5alt 3 4
def L_C5_4 : IntMat 5 5 := E5alt 0 4

def P_d5 (d : Int) : IntMat 5 5 :=
  fun i j =>
    match i.val, j.val with
    | 0, 0 => d
    | 1, 1 => 1
    | 1, 3 => 1
    | 2, 3 => -d
    | 3, 0 => -1
    | 3, 2 => 1
    | 4, 4 => 1
    | _, _ => 0

def T_L_C5 (d : Int) : Tensor3 Int 5 5 5 :=
  fun i j k =>
    match k.val with
    | 0 => L_C5_0 i j
    | 1 => L_C5_1 d i j
    | 2 => L_C5_2 i j
    | 3 => L_C5_3 i j
    | _ => L_C5_4 i j

macro "simp_int5" : tactic =>
  `(tactic| (
    simp only [intMatMul, intMatTrans, intMatAdd, intMatScale, intSum, P_d5,
      G_C5_0, G_C5_1, G_C5_2, G_C5_3, G_C5_4, L_C5_0, L_C5_1, L_C5_2, L_C5_3, L_C5_4, E5alt,
      Int.zero_mul, Int.mul_zero, Int.one_mul, Int.mul_one, Int.add_zero, Int.zero_add,
      Int.neg_zero, Int.mul_neg, Int.neg_mul, Int.neg_neg, Int.neg_one_mul]
    try omega
  ))

/-- **Section 5.1(1):** Exact rational bracket compatibility for all five slices of `L_{C_5}(d)`. -/
theorem L_C5_bracket_compat (d : Int) :
    intMatMul (intMatTrans (P_d5 d)) (intMatMul L_C5_0 (P_d5 d)) =
      intMatAdd (intMatScale d G_C5_0) (intMatScale d G_C5_1) ∧
    intMatMul (intMatTrans (P_d5 d)) (intMatMul (L_C5_1 d) (P_d5 d)) =
      intMatScale (d * d) G_C5_0 ∧
    intMatMul (intMatTrans (P_d5 d)) (intMatMul L_C5_2 (P_d5 d)) =
      intMatScale (-d) G_C5_2 ∧
    intMatMul (intMatTrans (P_d5 d)) (intMatMul L_C5_3 (P_d5 d)) =
      intMatAdd (intMatScale (-1) G_C5_3) G_C5_4 ∧
    intMatMul (intMatTrans (P_d5 d)) (intMatMul L_C5_4 (P_d5 d)) =
      intMatScale d G_C5_3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals (
    funext i j
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩ | ⟨0, _⟩, ⟨3, _⟩ | ⟨0, _⟩, ⟨4, _⟩
    | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩ | ⟨1, _⟩, ⟨3, _⟩ | ⟨1, _⟩, ⟨4, _⟩
    | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ | ⟨2, _⟩, ⟨3, _⟩ | ⟨2, _⟩, ⟨4, _⟩
    | ⟨3, _⟩, ⟨0, _⟩ | ⟨3, _⟩, ⟨1, _⟩ | ⟨3, _⟩, ⟨2, _⟩ | ⟨3, _⟩, ⟨3, _⟩ | ⟨3, _⟩, ⟨4, _⟩
    | ⟨4, _⟩, ⟨0, _⟩ | ⟨4, _⟩, ⟨1, _⟩ | ⟨4, _⟩, ⟨2, _⟩ | ⟨4, _⟩, ⟨3, _⟩ | ⟨4, _⟩, ⟨4, _⟩ =>
      simp_int5
      try (rw [Int.mul_add]; simp only [Int.mul_neg, Int.neg_mul]; omega)
      try (rw [Int.add_mul]; simp only [Int.mul_neg, Int.neg_mul]; omega)
  )

/-- **Section 5.1(2):** Universal trivial flattening SNFs `(1^5, 1^5, 1^5)` for `L_{C_5}(d)`. -/
theorem L_C5_snf_trivial (d : Int) :
    HasMode1IntRightInv (T_L_C5 d) ∧ HasMode2IntRightInv (T_L_C5 d) ∧ HasMode3IntRightInv (T_L_C5 d) := by
  have h1 : HasMode1IntRightInv (T_L_C5 d) := by
    refine ⟨fun j k i' =>
      match j.val, k.val, i'.val with
      | 1, 0, 0 => 1
      | 0, 0, 1 => -1
      | 3, 0, 2 => 1
      | 2, 0, 3 => -1
      | 3, 3, 4 => -1
      | _, _, _ => 0, ?_⟩
    intro i i'
    match i, i' with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩ | ⟨0, _⟩, ⟨3, _⟩ | ⟨0, _⟩, ⟨4, _⟩
    | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩ | ⟨1, _⟩, ⟨3, _⟩ | ⟨1, _⟩, ⟨4, _⟩
    | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ | ⟨2, _⟩, ⟨3, _⟩ | ⟨2, _⟩, ⟨4, _⟩
    | ⟨3, _⟩, ⟨0, _⟩ | ⟨3, _⟩, ⟨1, _⟩ | ⟨3, _⟩, ⟨2, _⟩ | ⟨3, _⟩, ⟨3, _⟩ | ⟨3, _⟩, ⟨4, _⟩
    | ⟨4, _⟩, ⟨0, _⟩ | ⟨4, _⟩, ⟨1, _⟩ | ⟨4, _⟩, ⟨2, _⟩ | ⟨4, _⟩, ⟨3, _⟩ | ⟨4, _⟩, ⟨4, _⟩ =>
      simp [T_L_C5, intSum, intId, L_C5_0, L_C5_3, E5alt, intMatAdd]
  have h2 : HasMode2IntRightInv (T_L_C5 d) := by
    refine ⟨fun i k j' =>
      match i.val, k.val, j'.val with
      | 1, 0, 0 => -1
      | 0, 0, 1 => 1
      | 3, 0, 2 => -1
      | 2, 0, 3 => 1
      | 3, 3, 4 => 1
      | _, _, _ => 0, ?_⟩
    intro j j'
    match j, j' with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩ | ⟨0, _⟩, ⟨3, _⟩ | ⟨0, _⟩, ⟨4, _⟩
    | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩ | ⟨1, _⟩, ⟨3, _⟩ | ⟨1, _⟩, ⟨4, _⟩
    | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ | ⟨2, _⟩, ⟨3, _⟩ | ⟨2, _⟩, ⟨4, _⟩
    | ⟨3, _⟩, ⟨0, _⟩ | ⟨3, _⟩, ⟨1, _⟩ | ⟨3, _⟩, ⟨2, _⟩ | ⟨3, _⟩, ⟨3, _⟩ | ⟨3, _⟩, ⟨4, _⟩
    | ⟨4, _⟩, ⟨0, _⟩ | ⟨4, _⟩, ⟨1, _⟩ | ⟨4, _⟩, ⟨2, _⟩ | ⟨4, _⟩, ⟨3, _⟩ | ⟨4, _⟩, ⟨4, _⟩ =>
      simp [T_L_C5, intSum, intId, L_C5_0, L_C5_3, E5alt, intMatAdd]
  have h3 : HasMode3IntRightInv (T_L_C5 d) := by
    refine ⟨fun i j k' =>
      match i.val, j.val, k'.val with
      | 2, 3, 0 => 1
      | 0, 2, 1 => 1
      | 1, 2, 2 => 1
      | 3, 4, 3 => 1
      | 0, 4, 4 => 1
      | _, _, _ => 0, ?_⟩
    intro k k'
    match k, k' with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩ | ⟨0, _⟩, ⟨3, _⟩ | ⟨0, _⟩, ⟨4, _⟩
    | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩ | ⟨1, _⟩, ⟨3, _⟩ | ⟨1, _⟩, ⟨4, _⟩
    | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ | ⟨2, _⟩, ⟨3, _⟩ | ⟨2, _⟩, ⟨4, _⟩
    | ⟨3, _⟩, ⟨0, _⟩ | ⟨3, _⟩, ⟨1, _⟩ | ⟨3, _⟩, ⟨2, _⟩ | ⟨3, _⟩, ⟨3, _⟩ | ⟨3, _⟩, ⟨4, _⟩
    | ⟨4, _⟩, ⟨0, _⟩ | ⟨4, _⟩, ⟨1, _⟩ | ⟨4, _⟩, ⟨2, _⟩ | ⟨4, _⟩, ⟨3, _⟩ | ⟨4, _⟩, ⟨4, _⟩ =>
      simp [T_L_C5, intSum, intId, L_C5_0, L_C5_1, L_C5_2, L_C5_3, L_C5_4, E5alt, intMatAdd, intMatScale]
  exact ⟨h1, h2, h3⟩

end GraphIntegralForms
