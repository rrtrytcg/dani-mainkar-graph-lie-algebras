/-!
# Foundations for Paper 4: Commutative Fields, Finite Sums, Matrices,
# Order-3 Tensors, Concise-Dimension Rigidity, Integral Twists, and Invertibility Radical

Zero-dependency Lean 4.36.0 formalization (no Mathlib).
-/

namespace GraphIntegralForms

universe u

/-- Commutative field of arbitrary characteristic. -/
class CommField (K : Type u) extends Add K, Neg K, Sub K, Mul K, Zero K, One K where
  inv : K → K
  add_assoc : ∀ a b c : K, (a + b) + c = a + (b + c)
  zero_add : ∀ a : K, 0 + a = a
  add_zero : ∀ a : K, a + 0 = a
  add_comm : ∀ a b : K, a + b = b + a
  neg_add_cancel : ∀ a : K, -a + a = 0
  sub_eq_add_neg : ∀ a b : K, a - b = a + (-b)
  mul_assoc : ∀ a b c : K, (a * b) * c = a * (b * c)
  one_mul : ∀ a : K, 1 * a = a
  mul_one : ∀ a : K, a * 1 = a
  mul_comm : ∀ a b : K, a * b = b * a
  left_distrib : ∀ a b c : K, a * (b + c) = a * b + a * c
  right_distrib : ∀ a b c : K, (a + b) * c = a * c + b * c
  one_ne_zero : (1 : K) ≠ 0
  mul_inv_cancel : ∀ a : K, a ≠ 0 → a * inv a = 1

namespace CommField

variable {K : Type u} [CommField K]

theorem add_neg_cancel (a : K) : a + (-a) = 0 := by
  rw [add_comm, neg_add_cancel]

theorem add_left_cancel {a b c : K} (h : a + b = a + c) : b = c := by
  have h1 : -a + (a + b) = -a + (a + c) := congrArg (-a + ·) h
  rw [← add_assoc, ← add_assoc, neg_add_cancel, zero_add, zero_add] at h1
  exact h1

theorem add_right_cancel {a b c : K} (h : a + c = b + c) : a = b := by
  rw [add_comm a c, add_comm b c] at h
  exact add_left_cancel h

theorem neg_eq_of_add_eq_zero {a b : K} (h : a + b = 0) : -a = b := by
  apply add_left_cancel (a := a)
  rw [add_neg_cancel, h]

theorem neg_zero : -(0 : K) = 0 :=
  neg_eq_of_add_eq_zero (add_zero 0)

theorem neg_neg (a : K) : -(-a) = a :=
  neg_eq_of_add_eq_zero (neg_add_cancel a)

theorem neg_add (a b : K) : -(a + b) = -a + (-b) := by
  apply neg_eq_of_add_eq_zero
  calc (a + b) + (-a + -b)
      = a + (b + (-a + -b)) := add_assoc _ _ _
    _ = a + ((b + -a) + -b) := by rw [← add_assoc b]
    _ = a + ((-a + b) + -b) := by rw [add_comm b (-a)]
    _ = a + (-a + (b + -b)) := by rw [add_assoc (-a)]
    _ = (a + -a) + (b + -b) := by rw [← add_assoc]
    _ = 0 + 0 := by rw [add_neg_cancel, add_neg_cancel]
    _ = 0 := add_zero 0

theorem mul_zero (a : K) : a * 0 = 0 := by
  have h : a * 0 + a * 0 = a * 0 + 0 := by
    rw [← left_distrib, add_zero, add_zero]
  exact add_left_cancel h

theorem zero_mul (a : K) : 0 * a = 0 := by
  rw [mul_comm, mul_zero]

theorem mul_neg (a b : K) : a * (-b) = -(a * b) := by
  symm; apply neg_eq_of_add_eq_zero
  rw [← left_distrib, add_neg_cancel, mul_zero]

theorem neg_mul (a b : K) : (-a) * b = -(a * b) := by
  rw [mul_comm, mul_neg, mul_comm]

theorem inv_mul_cancel {a : K} (ha : a ≠ 0) : inv a * a = 1 := by
  rw [mul_comm, mul_inv_cancel a ha]

theorem inv_ne_zero {a : K} (ha : a ≠ 0) : inv a ≠ 0 := by
  intro h
  have h1 := mul_inv_cancel a ha
  rw [h, mul_zero] at h1
  exact one_ne_zero h1.symm

theorem sub_self (a : K) : a - a = 0 := by
  rw [sub_eq_add_neg, add_neg_cancel]

theorem sub_zero (a : K) : a - 0 = a := by
  rw [sub_eq_add_neg, neg_zero, add_zero]

theorem zero_sub (a : K) : 0 - a = -a := by
  rw [sub_eq_add_neg, zero_add]

theorem mul_sub (a b c : K) : a * (b - c) = a * b - a * c := by
  rw [sub_eq_add_neg, sub_eq_add_neg, left_distrib, mul_neg]

theorem sub_mul (a b c : K) : (a - b) * c = a * c - b * c := by
  rw [sub_eq_add_neg, sub_eq_add_neg, right_distrib, neg_mul]

theorem mul_ne_zero {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro hab
  have h1 : (a * b) * (inv b * inv a) = 0 := by rw [hab, zero_mul]
  have h2 : (a * b) * (inv b * inv a) = 1 := by
    calc (a * b) * (inv b * inv a)
        = a * ((b * inv b) * inv a) := by rw [mul_assoc, ← mul_assoc b]
      _ = a * (1 * inv a) := by rw [mul_inv_cancel b hb]
      _ = a * inv a := by rw [one_mul]
      _ = 1 := mul_inv_cancel a ha
  rw [h2] at h1
  exact one_ne_zero h1

end CommField

/-! ### Finite Sums over `Int` and `CommField K` -/

def intSum : {n : Nat} → (Fin n → Int) → Int
  | 0, _ => 0
  | _ + 1, f => f 0 + intSum (fun i => f i.succ)

theorem intSum_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    intSum f = intSum g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [intSum, h 0]
    congr 1
    exact ih (fun i => h i.succ)

theorem intSum_zero {n : Nat} : intSum (fun _ : Fin n => (0 : Int)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [intSum, ih, Int.add_zero]

theorem intSum_add {n : Nat} (f g : Fin n → Int) :
    intSum (fun i => f i + g i) = intSum f + intSum g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [intSum, ih]
    omega

theorem intSum_mul_left {n : Nat} (c : Int) (f : Fin n → Int) :
    intSum (fun i => c * f i) = c * intSum f := by
  induction n with
  | zero => simp [intSum]
  | succ n ih =>
    simp only [intSum, ih, Int.mul_add]

theorem intSum_mul_right {n : Nat} (f : Fin n → Int) (c : Int) :
    intSum (fun i => f i * c) = intSum f * c := by
  induction n with
  | zero => simp [intSum]
  | succ n ih =>
    simp only [intSum, ih, Int.add_mul]

theorem intSum_comm {m n : Nat} (f : Fin m → Fin n → Int) :
    intSum (fun i => intSum (fun j => f i j)) = intSum (fun j => intSum (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [intSum]
    symm
    exact intSum_zero
  | succ m ih =>
    simp only [intSum]
    rw [ih (fun i j => f i.succ j)]
    rw [← intSum_add]

theorem intSum_eq_zero {n : Nat} {f : Fin n → Int} (h : ∀ i, f i = 0) : intSum f = 0 := by
  rw [intSum_congr h]; exact intSum_zero

theorem intSum_ite_const {n : Nat} (P : Prop) [Decidable P] (f : Fin n → Int) :
    intSum (fun i => if P then f i else 0) = if P then intSum f else 0 := by
  by_cases h : P
  · simp [h]
  · simp only [h, ↓reduceIte]; exact intSum_zero

theorem intSum_two (f : Fin 2 → Int) :
    intSum f = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ := by
  simp [intSum]

theorem intSum_three (f : Fin 3 → Int) :
    intSum f = f ⟨0, by decide⟩ + (f ⟨1, by decide⟩ + f ⟨2, by decide⟩) := by
  simp [intSum]

theorem intSum_four (f : Fin 4 → Int) :
    intSum f = f ⟨0, by decide⟩ + (f ⟨1, by decide⟩ + (f ⟨2, by decide⟩ + f ⟨3, by decide⟩)) := by
  simp [intSum]

theorem intSum_five (f : Fin 5 → Int) :
    intSum f = f ⟨0, by decide⟩ + (f ⟨1, by decide⟩ + (f ⟨2, by decide⟩ + (f ⟨3, by decide⟩ + f ⟨4, by decide⟩))) := by
  simp [intSum]

theorem intSum_ite_eq {n : Nat} (j : Fin n) (f : Fin n → Int) :
    intSum (fun i => if i = j then f i else 0) = f j := by
  induction n with
  | zero => exact j.elim0
  | succ n ih =>
    cases j using Fin.cases with
    | zero =>
      simp only [intSum, ↓reduceIte]
      have h0 : intSum (fun i : Fin n => if i.succ = (0 : Fin (n + 1)) then f i.succ else 0) = 0 :=
        intSum_eq_zero (fun i => by simp [Fin.succ_ne_zero])
      rw [h0, Int.add_zero]
    | succ j' =>
      simp only [intSum]
      have hne : (0 : Fin (n + 1)) ≠ j'.succ := (Fin.succ_ne_zero j').symm
      simp only [hne, ↓reduceIte, Int.zero_add]
      have hcongr : ∀ i : Fin n,
          (if i.succ = j'.succ then f i.succ else (0 : Int)) =
          (if i = j' then f i.succ else 0) := by
        intro i
        by_cases h : i = j'
        · subst h; simp
        · have h' : i.succ ≠ j'.succ := fun heq => h (Fin.succ_inj.mp heq)
          simp [h, h']
      rw [intSum_congr hcongr]
      exact ih j' (fun i => f i.succ)

theorem intSum_ite_eq' {n : Nat} (j : Fin n) (f : Fin n → Int) :
    intSum (fun i => if j = i then f i else 0) = f j := by
  have hcongr : ∀ i : Fin n, (if j = i then f i else (0 : Int)) = (if i = j then f i else 0) := by
    intro i
    by_cases h : i = j
    · subst h; simp
    · have h' : j ≠ i := fun heq => h heq.symm
      simp [h, h']
  rw [intSum_congr hcongr]
  exact intSum_ite_eq j f

def kSum {K : Type u} [CommField K] : {n : Nat} → (Fin n → K) → K
  | 0, _ => 0
  | _ + 1, f => f 0 + kSum (fun i => f i.succ)

section KSum
variable {K : Type u} [CommField K]

theorem kSum_congr {n : Nat} {f g : Fin n → K} (h : ∀ i, f i = g i) :
    kSum f = kSum g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [kSum, h 0]
    congr 1
    exact ih (fun i => h i.succ)

theorem kSum_zero {n : Nat} : kSum (fun _ : Fin n => (0 : K)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [kSum, ih, CommField.add_zero]

theorem kSum_add {n : Nat} (f g : Fin n → K) :
    kSum (fun i => f i + g i) = kSum f + kSum g := by
  induction n with
  | zero => symm; exact CommField.add_zero 0
  | succ n ih =>
    simp only [kSum, ih]
    calc (f 0 + g 0) + (kSum (fun i => f i.succ) + kSum (fun i => g i.succ))
        = f 0 + (g 0 + (kSum (fun i => f i.succ) + kSum (fun i => g i.succ))) := CommField.add_assoc _ _ _
      _ = f 0 + ((g 0 + kSum (fun i => f i.succ)) + kSum (fun i => g i.succ)) := by rw [← CommField.add_assoc (g 0)]
      _ = f 0 + ((kSum (fun i => f i.succ) + g 0) + kSum (fun i => g i.succ)) := by rw [CommField.add_comm (g 0)]
      _ = f 0 + (kSum (fun i => f i.succ) + (g 0 + kSum (fun i => g i.succ))) := by rw [CommField.add_assoc]
      _ = (f 0 + kSum (fun i => f i.succ)) + (g 0 + kSum (fun i => g i.succ)) := by rw [← CommField.add_assoc]

theorem kSum_mul_left {n : Nat} (c : K) (f : Fin n → K) :
    kSum (fun i => c * f i) = c * kSum f := by
  induction n with
  | zero => symm; exact CommField.mul_zero c
  | succ n ih => simp only [kSum, ih, CommField.left_distrib]

theorem kSum_mul_right {n : Nat} (f : Fin n → K) (c : K) :
    kSum (fun i => f i * c) = kSum f * c := by
  induction n with
  | zero => symm; exact CommField.zero_mul c
  | succ n ih => simp only [kSum, ih, CommField.right_distrib]

theorem kSum_comm {m n : Nat} (f : Fin m → Fin n → K) :
    kSum (fun i => kSum (fun j => f i j)) = kSum (fun j => kSum (fun i => f i j)) := by
  induction m with
  | zero => simp only [kSum]; symm; exact kSum_zero
  | succ m ih =>
    simp only [kSum]
    rw [ih (fun i j => f i.succ j), ← kSum_add]

theorem kSum_eq_zero {n : Nat} {f : Fin n → K} (h : ∀ i, f i = 0) : kSum f = 0 := by
  rw [kSum_congr h]; exact kSum_zero

theorem kSum_two (f : Fin 2 → K) :
    kSum f = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ := by
  simp only [kSum, CommField.add_zero]; rfl

theorem kSum_ite_eq {n : Nat} (j : Fin n) (f : Fin n → K) :
    kSum (fun i => if i = j then f i else 0) = f j := by
  induction n with
  | zero => exact j.elim0
  | succ n ih =>
    cases j using Fin.cases with
    | zero =>
      simp only [kSum, ↓reduceIte]
      have h0 : kSum (fun i : Fin n => if i.succ = (0 : Fin (n + 1)) then f i.succ else (0 : K)) = 0 :=
        kSum_eq_zero (fun i => by simp [Fin.succ_ne_zero])
      rw [h0, CommField.add_zero]
    | succ j' =>
      simp only [kSum]
      have hne : (0 : Fin (n + 1)) ≠ j'.succ := (Fin.succ_ne_zero j').symm
      simp only [hne, ↓reduceIte, CommField.zero_add]
      have hcongr : ∀ i : Fin n,
          (if i.succ = j'.succ then f i.succ else (0 : K)) =
          (if i = j' then f i.succ else 0) := by
        intro i
        by_cases h : i = j'
        · subst h; simp
        · have h' : i.succ ≠ j'.succ := fun heq => h (Fin.succ_inj.mp heq)
          simp [h, h']
      rw [kSum_congr hcongr]
      exact ih j' (fun i => f i.succ)

theorem kSum_ite_eq' {n : Nat} (j : Fin n) (f : Fin n → K) :
    kSum (fun i => if j = i then f i else 0) = f j := by
  have hcongr : ∀ i : Fin n, (if j = i then f i else (0 : K)) = (if i = j then f i else 0) := by
    intro i
    by_cases h : i = j
    · subst h; simp
    · have h' : j ≠ i := fun heq => h heq.symm
      simp [h, h']
  rw [kSum_congr hcongr]
  exact kSum_ite_eq j f

end KSum

/-! ### Matrices over `Int` and `CommField K` -/

abbrev IntMat (m n : Nat) := Fin m → Fin n → Int

def intId (n : Nat) : IntMat n n := fun i j => if i = j then 1 else 0

def intMatMul {m k n : Nat} (A : IntMat m k) (B : IntMat k n) : IntMat m n :=
  fun i j => intSum (fun t => A i t * B t j)

def intMatTrans {m n : Nat} (A : IntMat m n) : IntMat n m :=
  fun i j => A j i

def intMatAdd {m n : Nat} (A B : IntMat m n) : IntMat m n :=
  fun i j => A i j + B i j

def intMatScale {m n : Nat} (c : Int) (A : IntMat m n) : IntMat m n :=
  fun i j => c * A i j

/-- Explicit integer right-inverse certificate: proves `M : Z^c -> Z^r` is surjective,
    hence `SNF(M) = (1, ..., 1)` (`r` ones) and full rank `r` modulo every prime `p`. -/
def HasIntRightInverse {r c : Nat} (M : IntMat r c) : Prop :=
  ∃ R : IntMat c r, intMatMul M R = intId r

/-- Explicit `GL_n(Z)` element with witnessed two-sided integer inverse. -/
structure GLZ (n : Nat) where
  mat : IntMat n n
  inv : IntMat n n
  mul_inv : intMatMul mat inv = intId n
  inv_mul : intMatMul inv mat = intId n

theorem intMatTrans_mul {a b c : Nat} (A : IntMat a b) (B : IntMat b c) :
    intMatTrans (intMatMul A B) = intMatMul (intMatTrans B) (intMatTrans A) := by
  funext i j; simp only [intMatTrans, intMatMul]
  apply intSum_congr; intro t; exact Int.mul_comm _ _

theorem intMatTrans_id (n : Nat) : intMatTrans (intId n) = intId n := by
  funext i j; simp only [intMatTrans, intId]
  by_cases hij : j = i
  · subst hij; simp
  · have hij' : i ≠ j := fun h => hij h.symm; simp [hij, hij']

theorem intMatTrans_scale {m n : Nat} (c : Int) (A : IntMat m n) :
    intMatTrans (intMatScale c A) = intMatScale c (intMatTrans A) := rfl

theorem intSum_snoc {n : Nat} (f : Fin (n + 1) → Int) :
    intSum f = intSum (fun i : Fin n => f i.castSucc) + f (Fin.last n) := by
  induction n with
  | zero => simp [intSum, Fin.last]
  | succ n ih =>
    change f 0 + intSum (fun i : Fin (n + 1) => f i.succ) =
      (f (0 : Fin (n + 1)).castSucc + intSum (fun i : Fin n => f i.succ.castSucc)) + f (Fin.last (n + 1))
    rw [ih (fun i : Fin (n + 1) => f i.succ)]
    rw [← Int.add_assoc]
    rfl

theorem intMatMul_assoc {a b c d : Nat} (A : IntMat a b) (B : IntMat b c) (C : IntMat c d) :
    intMatMul (intMatMul A B) C = intMatMul A (intMatMul B C) := by
  funext i j
  simp only [intMatMul]
  calc intSum (fun t => intSum (fun s => A i s * B s t) * C t j)
      = intSum (fun t => intSum (fun s => (A i s * B s t) * C t j)) := by
          apply intSum_congr; intro t; rw [← intSum_mul_right]
    _ = intSum (fun s => intSum (fun t => (A i s * B s t) * C t j)) := intSum_comm _
    _ = intSum (fun s => intSum (fun t => A i s * (B s t * C t j))) := by
          apply intSum_congr; intro s; apply intSum_congr; intro t; exact Int.mul_assoc _ _ _
    _ = intSum (fun s => A i s * intSum (fun t => B s t * C t j)) := by
          apply intSum_congr; intro s; rw [intSum_mul_left]

theorem intMatMul_id_left {m n : Nat} (A : IntMat m n) : intMatMul (intId m) A = A := by
  funext i j
  simp only [intMatMul, intId]
  have hcongr : ∀ t : Fin m, (if i = t then (1 : Int) else 0) * A t j = if i = t then A t j else 0 := by
    intro t; by_cases h : i = t <;> simp [h]
  rw [intSum_congr hcongr]
  exact intSum_ite_eq' i (fun t => A t j)

theorem intMatMul_id_right {m n : Nat} (A : IntMat m n) : intMatMul A (intId n) = A := by
  funext i j
  simp only [intMatMul, intId]
  have hcongr : ∀ t : Fin n, A i t * (if t = j then (1 : Int) else 0) = if t = j then A i t else 0 := by
    intro t; by_cases h : t = j <;> simp [h]
  rw [intSum_congr hcongr]
  exact intSum_ite_eq j (fun t => A i t)

def GLZ.id (n : Nat) : GLZ n where
  mat := intId n
  inv := intId n
  mul_inv := intMatMul_id_left _
  inv_mul := intMatMul_id_left _

def GLZ.mul {n : Nat} (P Q : GLZ n) : GLZ n where
  mat := intMatMul P.mat Q.mat
  inv := intMatMul Q.inv P.inv
  mul_inv := by
    calc intMatMul (intMatMul P.mat Q.mat) (intMatMul Q.inv P.inv)
        = intMatMul P.mat (intMatMul (intMatMul Q.mat Q.inv) P.inv) := by
            rw [intMatMul_assoc, ← intMatMul_assoc Q.mat]
      _ = intMatMul P.mat P.inv := by rw [Q.mul_inv, intMatMul_id_left]
      _ = intId n := P.mul_inv
  inv_mul := by
    calc intMatMul (intMatMul Q.inv P.inv) (intMatMul P.mat Q.mat)
        = intMatMul Q.inv (intMatMul (intMatMul P.inv P.mat) Q.mat) := by
            rw [intMatMul_assoc, ← intMatMul_assoc P.inv]
      _ = intMatMul Q.inv Q.mat := by rw [P.inv_mul, intMatMul_id_left]
      _ = intId n := Q.inv_mul

def GLZ.invTrans {n : Nat} (P : GLZ n) : GLZ n where
  mat := intMatTrans P.inv
  inv := intMatTrans P.mat
  mul_inv := by rw [← intMatTrans_mul, P.mul_inv, intMatTrans_id]
  inv_mul := by rw [← intMatTrans_mul, P.inv_mul, intMatTrans_id]

def matExt1 {n : Nat} (M : IntMat n n) : IntMat (n + 1) (n + 1) :=
  fun i j =>
    if hi : i.val < n then
      if hj : j.val < n then M ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else
      if j.val < n then 0 else 1

theorem matExt1_mul {n : Nat} (A B : IntMat n n) :
    intMatMul (matExt1 A) (matExt1 B) = matExt1 (intMatMul A B) := by
  funext i j
  simp only [intMatMul]
  rw [intSum_snoc]
  by_cases hi : i.val < n
  · by_cases hj : j.val < n
    · simp only [matExt1, hi, hj, ↓reduceDIte, ↓reduceIte, Fin.val_last, Nat.lt_irrefl,
        Int.zero_mul, Int.mul_zero, Int.add_zero, intMatMul]
      apply intSum_congr; intro k
      have hk : k.castSucc.val < n := k.isLt
      simp only [hk, ↓reduceDIte]
      rfl
    · simp only [matExt1, hi, hj, ↓reduceDIte, ↓reduceIte, Fin.val_last, Nat.lt_irrefl,
        Int.zero_mul, Int.mul_zero, Int.add_zero]
      exact intSum_eq_zero (fun k => by
        have hk : k.castSucc.val < n := k.isLt
        simp only [hk, ↓reduceDIte, Int.mul_zero])
  · by_cases hj : j.val < n
    · simp only [matExt1, hi, hj, ↓reduceDIte, ↓reduceIte, Fin.val_last, Nat.lt_irrefl,
        Int.zero_mul, Int.mul_zero, Int.add_zero]
      exact intSum_eq_zero (fun k => by
        have hk : k.castSucc.val < n := k.isLt
        simp only [hk, ↓reduceDIte, ↓reduceIte, Int.zero_mul])
    · simp only [matExt1, hi, hj, ↓reduceDIte, ↓reduceIte, Fin.val_last, Nat.lt_irrefl, Int.mul_one]
      rw [intSum_eq_zero (fun k => by
        have hk : k.castSucc.val < n := k.isLt
        simp only [hk, ↓reduceDIte, ↓reduceIte, Int.zero_mul]), Int.zero_add]

theorem matExt1_id (n : Nat) : matExt1 (intId n) = intId (n + 1) := by
  funext i j
  simp only [matExt1, intId]
  by_cases hi : i.val < n
  · by_cases hj : j.val < n
    · simp only [hi, hj, ↓reduceDIte]
      by_cases heq : i = j
      · subst heq; simp
      · have hne : (⟨i.val, hi⟩ : Fin n) ≠ ⟨j.val, hj⟩ :=
          fun h => heq (Fin.ext (congrArg (fun x : Fin n => x.val) h))
        simp [heq, hne]
    · have hne : i ≠ j := fun h => hj (h ▸ hi)
      simp [hi, hj, hne]
  · by_cases hj : j.val < n
    · have hne : i ≠ j := fun h => hi (h ▸ hj)
      simp [hi, hj, hne]
    · have heq : i = j := Fin.ext (by omega)
      simp [hi, hj, heq]

def GLZ.ext1 {n : Nat} (P : GLZ n) : GLZ (n + 1) where
  mat := matExt1 P.mat
  inv := matExt1 P.inv
  mul_inv := by rw [matExt1_mul, P.mul_inv, matExt1_id]
  inv_mul := by rw [matExt1_mul, P.inv_mul, matExt1_id]

def matLast2 (n : Nat) (M : IntMat 2 2) : IntMat (n + 2) (n + 2) :=
  fun i j =>
    if hi : i.val < n then
      if i = j then 1 else 0
    else if hj : j.val < n then
      0
    else
      M ⟨i.val - n, by omega⟩ ⟨j.val - n, by omega⟩

theorem matLast2_mul (n : Nat) (A B : IntMat 2 2) :
    intMatMul (matLast2 n A) (matLast2 n B) = matLast2 n (intMatMul A B) := by
  funext i j
  simp only [intMatMul]
  rw [intSum_snoc, intSum_snoc]
  by_cases hi : i.val < n
  · have h0 : intSum (fun k : Fin n => matLast2 n A i k.castSucc.castSucc * matLast2 n B k.castSucc.castSucc j) =
        if i = j then 1 else 0 := by
      let i' : Fin n := ⟨i.val, hi⟩
      have hterm : ∀ k : Fin n,
          matLast2 n A i k.castSucc.castSucc * matLast2 n B k.castSucc.castSucc j =
          if k = i' then (if i = j then 1 else 0) else 0 := by
        intro k
        have hk : k.castSucc.castSucc.val < n := k.isLt
        simp only [matLast2, hi, hk, ↓reduceDIte]
        by_cases hki : k = i'
        · subst hki
          have heq : i = i'.castSucc.castSucc := Fin.ext rfl
          rw [← heq]; simp
        · have hne : i ≠ k.castSucc.castSucc := fun h => hki (Fin.ext (congrArg Fin.val h).symm)
          simp [hki, hne]
      rw [intSum_congr hterm, intSum_ite_eq i']
    have hne1 : i ≠ (Fin.last n).castSucc := fun h => by have := congrArg Fin.val h; simp at this; omega
    have hne2 : i ≠ Fin.last (n + 1) := fun h => by have := congrArg Fin.val h; simp at this; omega
    rw [h0]
    simp only [matLast2, hi, ↓reduceDIte, hne1, hne2, ↓reduceIte, Int.zero_mul, Int.add_zero]
  · have hpref : intSum (fun k : Fin n => matLast2 n A i k.castSucc.castSucc * matLast2 n B k.castSucc.castSucc j) = 0 :=
      intSum_eq_zero (fun k => by
        have hk : k.castSucc.castSucc.val < n := k.isLt
        simp only [matLast2, hi, hk, ↓reduceDIte, Int.zero_mul])
    rw [hpref, Int.zero_add]
    by_cases hj : j.val < n
    · simp only [matLast2, hi, hj, ↓reduceDIte, Fin.val_castSucc, Fin.val_last,
        Nat.lt_irrefl, show ¬(n + 1 < n) by omega, Int.mul_zero, Int.add_zero]
    · simp only [matLast2, hi, hj, ↓reduceDIte, Fin.val_castSucc, Fin.val_last,
        Nat.lt_irrefl, show ¬(n + 1 < n) by omega, intMatMul, intSum_two]
      have h0 : n - n = 0 := Nat.sub_self n
      have h1 : n + 1 - n = 1 := by omega
      simp only [h0, h1]

theorem matLast2_id (n : Nat) : matLast2 n (intId 2) = intId (n + 2) := by
  funext i j
  simp only [matLast2, intId]
  by_cases hi : i.val < n
  · simp [hi]
  · by_cases hj : j.val < n
    · have hne : i ≠ j := fun h => hi (h ▸ hj)
      simp [hi, hj, hne]
    · simp only [hi, hj, ↓reduceDIte]
      by_cases heq : i = j
      · subst heq; simp
      · have hne : (⟨i.val - n, by omega⟩ : Fin 2) ≠ ⟨j.val - n, by omega⟩ := by
          intro h; apply heq; apply Fin.ext; have := congrArg Fin.val h; simp at this; omega
        simp [heq, hne]

def GLZ.last2 (n : Nat) (M : GLZ 2) : GLZ (n + 2) where
  mat := matLast2 n M.mat
  inv := matLast2 n M.inv
  mul_inv := by rw [matLast2_mul, M.mul_inv, matLast2_id]
  inv_mul := by rw [matLast2_mul, M.inv_mul, matLast2_id]

/-! ### Matrices over a Field `K` -/

abbrev KMat (K : Type u) (m n : Nat) := Fin m → Fin n → K

section KMat
variable {K : Type u} [CommField K]

def kId (n : Nat) : KMat K n n := fun i j => if i = j then 1 else 0

def kMatMul {m k n : Nat} (A : KMat K m k) (B : KMat K k n) : KMat K m n :=
  fun i j => kSum (fun t => A i t * B t j)

def kMatTrans {m n : Nat} (A : KMat K m n) : KMat K n m :=
  fun i j => A j i

def kMatAdd {m n : Nat} (A B : KMat K m n) : KMat K m n :=
  fun i j => A i j + B i j

def kMatZero (m n : Nat) : KMat K m n := fun _ _ => 0

def kMatScale {m n : Nat} (c : K) (A : KMat K m n) : KMat K m n :=
  fun i j => c * A i j

def IsInvMat {n : Nat} (A : KMat K n n) : Prop :=
  ∃ B : KMat K n n, kMatMul A B = kId n ∧ kMatMul B A = kId n

def HasKRightInverse {r c : Nat} (M : KMat K r c) : Prop :=
  ∃ R : KMat K c r, kMatMul M R = kId r

theorem kMatMul_assoc {a b c d : Nat} (A : KMat K a b) (B : KMat K b c) (C : KMat K c d) :
    kMatMul (kMatMul A B) C = kMatMul A (kMatMul B C) := by
  funext i j
  simp only [kMatMul]
  calc kSum (fun t => kSum (fun s => A i s * B s t) * C t j)
      = kSum (fun t => kSum (fun s => (A i s * B s t) * C t j)) := by
          apply kSum_congr; intro t; rw [← kSum_mul_right]
    _ = kSum (fun s => kSum (fun t => (A i s * B s t) * C t j)) := kSum_comm _
    _ = kSum (fun s => kSum (fun t => A i s * (B s t * C t j))) := by
          apply kSum_congr; intro s; apply kSum_congr; intro t; exact CommField.mul_assoc _ _ _
    _ = kSum (fun s => A i s * kSum (fun t => B s t * C t j)) := by
          apply kSum_congr; intro s; rw [kSum_mul_left]

theorem kMatMul_id_left {m n : Nat} (A : KMat K m n) : kMatMul (kId m) A = A := by
  funext i j
  simp only [kMatMul, kId]
  have hcongr : ∀ t : Fin m, (if i = t then (1 : K) else 0) * A t j = if i = t then A t j else 0 := by
    intro t
    by_cases h : i = t
    · simp only [h, ↓reduceIte, CommField.one_mul]
    · simp only [h, ↓reduceIte, CommField.zero_mul]
  rw [kSum_congr hcongr]
  exact kSum_ite_eq' i (fun t => A t j)

theorem kMatMul_id_right {m n : Nat} (A : KMat K m n) : kMatMul A (kId n) = A := by
  funext i j
  simp only [kMatMul, kId]
  have hcongr : ∀ t : Fin n, A i t * (if t = j then (1 : K) else 0) = if t = j then A i t else 0 := by
    intro t
    by_cases h : t = j
    · simp only [h, ↓reduceIte, CommField.mul_one]
    · simp only [h, ↓reduceIte, CommField.mul_zero]
  rw [kSum_congr hcongr]
  exact kSum_ite_eq j (fun t => A i t)

theorem kMatMul_add_right {m k n : Nat} (A : KMat K m k) (B C : KMat K k n) :
    kMatMul A (kMatAdd B C) = kMatAdd (kMatMul A B) (kMatMul A C) := by
  funext i j
  simp only [kMatMul, kMatAdd]
  rw [← kSum_add]
  apply kSum_congr; intro t
  exact CommField.left_distrib _ _ _

theorem kMatMul_add_left {m k n : Nat} (A B : KMat K m k) (C : KMat K k n) :
    kMatMul (kMatAdd A B) C = kMatAdd (kMatMul A C) (kMatMul B C) := by
  funext i j
  simp only [kMatMul, kMatAdd]
  rw [← kSum_add]
  apply kSum_congr; intro t
  exact CommField.right_distrib _ _ _

theorem kMatMul_scale_right {m k n : Nat} (c : K) (A : KMat K m k) (B : KMat K k n) :
    kMatMul A (kMatScale c B) = kMatScale c (kMatMul A B) := by
  funext i j
  simp only [kMatMul, kMatScale]
  rw [← kSum_mul_left]
  apply kSum_congr; intro t
  rw [← CommField.mul_assoc, CommField.mul_comm (A i t) c, CommField.mul_assoc]

theorem kMatMul_scale_left {m k n : Nat} (c : K) (A : KMat K m k) (B : KMat K k n) :
    kMatMul (kMatScale c A) B = kMatScale c (kMatMul A B) := by
  funext i j
  simp only [kMatMul, kMatScale]
  rw [← kSum_mul_left]
  apply kSum_congr; intro t
  exact CommField.mul_assoc c (A i t) (B t j)

theorem isInvMat_id (n : Nat) : IsInvMat (kId (K := K) n) :=
  ⟨kId n, kMatMul_id_left _, kMatMul_id_left _⟩

theorem isInvMat_mul {n : Nat} {A B : KMat K n n} (hA : IsInvMat A) (hB : IsInvMat B) :
    IsInvMat (kMatMul A B) := by
  rcases hA with ⟨Ai, hAAi, hAiA⟩
  rcases hB with ⟨Bi, hBBi, hBiB⟩
  refine ⟨kMatMul Bi Ai, ?_, ?_⟩
  · calc kMatMul (kMatMul A B) (kMatMul Bi Ai)
        = kMatMul A (kMatMul (kMatMul B Bi) Ai) := by rw [kMatMul_assoc, ← kMatMul_assoc B]
      _ = kMatMul A (kMatMul (kId n) Ai) := by rw [hBBi]
      _ = kMatMul A Ai := by rw [kMatMul_id_left]
      _ = kId n := hAAi
  · calc kMatMul (kMatMul Bi Ai) (kMatMul A B)
        = kMatMul Bi (kMatMul (kMatMul Ai A) B) := by rw [kMatMul_assoc, ← kMatMul_assoc Ai]
      _ = kMatMul Bi (kMatMul (kId n) B) := by rw [hAiA]
      _ = kMatMul Bi B := by rw [kMatMul_id_left]
      _ = kId n := hBiB

theorem isInvMat_scale {n : Nat} {c : K} (hc : c ≠ 0) {A : KMat K n n} (hA : IsInvMat A) :
    IsInvMat (kMatScale c A) := by
  rcases hA with ⟨Ai, h1, h2⟩
  refine ⟨kMatScale (CommField.inv c) Ai, ?_, ?_⟩
  · rw [kMatMul_scale_left, kMatMul_scale_right, h1]
    funext i j; simp only [kMatScale, kId]
    rw [← CommField.mul_assoc, CommField.mul_inv_cancel c hc, CommField.one_mul]
  · rw [kMatMul_scale_left, kMatMul_scale_right, h2]
    funext i j; simp only [kMatScale, kId]
    rw [← CommField.mul_assoc, CommField.inv_mul_cancel hc, CommField.one_mul]

theorem isInvMat_iff_left_right_mul {n : Nat} {A B M : KMat K n n}
    (hA : IsInvMat A) (hB : IsInvMat B) :
    IsInvMat (kMatMul (kMatMul A M) B) ↔ IsInvMat M := by
  constructor
  · intro h
    rcases hA with ⟨Ai, hAAi, hAiA⟩
    rcases hB with ⟨Bi, hBBi, hBiB⟩
    have hAi : IsInvMat Ai := ⟨A, hAiA, hAAi⟩
    have hBi : IsInvMat Bi := ⟨B, hBiB, hBBi⟩
    have h1 := isInvMat_mul (isInvMat_mul hAi h) hBi
    have heq : kMatMul (kMatMul Ai (kMatMul (kMatMul A M) B)) Bi = M := by
      calc kMatMul (kMatMul Ai (kMatMul (kMatMul A M) B)) Bi
          = kMatMul (kMatMul (kMatMul (kMatMul Ai A) M) B) Bi := by
              rw [← kMatMul_assoc Ai, ← kMatMul_assoc Ai]
        _ = kMatMul (kMatMul M B) Bi := by rw [hAiA, kMatMul_id_left]
        _ = kMatMul M (kMatMul B Bi) := kMatMul_assoc _ _ _
        _ = kMatMul M (kId n) := by rw [hBBi]
        _ = M := kMatMul_id_right _
    rw [heq] at h1
    exact h1
  · intro hM
    exact isInvMat_mul (isInvMat_mul hA hM) hB

theorem kMatScale_one {m n : Nat} (A : KMat K m n) : kMatScale (1 : K) A = A := by
  funext i j; exact CommField.one_mul (A i j)

theorem kMatScale_mul {m n : Nat} (a b : K) (A : KMat K m n) :
    kMatScale a (kMatScale b A) = kMatScale (a * b) A := by
  funext i j; exact (CommField.mul_assoc a b (A i j)).symm

theorem kMatAdd_assoc {m n : Nat} (A B C : KMat K m n) :
    kMatAdd (kMatAdd A B) C = kMatAdd A (kMatAdd B C) := by
  funext i j; exact CommField.add_assoc _ _ _

theorem kMatAdd_zero {m n : Nat} (A : KMat K m n) : kMatAdd A (kMatZero m n) = A := by
  funext i j; exact CommField.add_zero _

theorem kMatScale_add {m n : Nat} (c : K) (A B : KMat K m n) :
    kMatScale c (kMatAdd A B) = kMatAdd (kMatScale c A) (kMatScale c B) := by
  funext i j; exact CommField.left_distrib _ _ _

end KMat

/-! ### Order-3 Tensors, Flattenings, Concise-Dimension Rigidity, and Integral Twists -/

abbrev Tensor3 (R : Type u) (d1 d2 d3 : Nat) := Fin d1 → Fin d2 → Fin d3 → R

def tensorActInt {d1 d2 d3 e1 e2 e3 : Nat}
    (A1 : IntMat d1 e1) (A2 : IntMat d2 e2) (A3 : IntMat d3 e3)
    (S : Tensor3 Int e1 e2 e3) : Tensor3 Int d1 d2 d3 :=
  fun i j k =>
    intSum (fun a => intSum (fun b => intSum (fun c =>
      A1 i a * (A2 j b * (A3 k c * S a b c)))))

def tensorActK {K : Type u} [CommField K] {d1 d2 d3 e1 e2 e3 : Nat}
    (A1 : KMat K d1 e1) (A2 : KMat K d2 e2) (A3 : KMat K d3 e3)
    (S : Tensor3 K e1 e2 e3) : Tensor3 K d1 d2 d3 :=
  fun i j k =>
    kSum (fun a => kSum (fun b => kSum (fun c =>
      A1 i a * (A2 j b * (A3 k c * S a b c)))))

/-- Mode-1 right inverse for an order-3 integer tensor `T : Z^{d1} x Z^{d2} x Z^{d3}`:
    `∑_{j, k} T(i, j, k) * W(j, k, i') = δ_{i, i'}`. -/
def HasMode1IntRightInv {d1 d2 d3 : Nat} (T : Tensor3 Int d1 d2 d3) : Prop :=
  ∃ W : Fin d2 → Fin d3 → Fin d1 → Int,
    ∀ i i' : Fin d1,
      intSum (fun j => intSum (fun k => T i j k * W j k i')) = intId d1 i i'

def HasMode2IntRightInv {d1 d2 d3 : Nat} (T : Tensor3 Int d1 d2 d3) : Prop :=
  ∃ W : Fin d1 → Fin d3 → Fin d2 → Int,
    ∀ j j' : Fin d2,
      intSum (fun i => intSum (fun k => T i j k * W i k j')) = intId d2 j j'

def HasMode3IntRightInv {d1 d2 d3 : Nat} (T : Tensor3 Int d1 d2 d3) : Prop :=
  ∃ W : Fin d1 → Fin d2 → Fin d3 → Int,
    ∀ k k' : Fin d3,
      intSum (fun i => intSum (fun j => T i j k * W i j k')) = intId d3 k k'

/-- Mode-1, Mode-2, Mode-3 right inverses over a field `K` (conciseness certificates). -/
def HasMode1KRightInv {K : Type u} [CommField K] {d1 d2 d3 : Nat} (T : Tensor3 K d1 d2 d3) : Prop :=
  ∃ W : Fin d2 → Fin d3 → Fin d1 → K,
    ∀ i i' : Fin d1,
      kSum (fun j => kSum (fun k => T i j k * W j k i')) = kId d1 i i'

def HasMode2KRightInv {K : Type u} [CommField K] {d1 d2 d3 : Nat} (T : Tensor3 K d1 d2 d3) : Prop :=
  ∃ W : Fin d1 → Fin d3 → Fin d2 → K,
    ∀ j j' : Fin d2,
      kSum (fun i => kSum (fun k => T i j k * W i k j')) = kId d2 j j'

def HasMode3KRightInv {K : Type u} [CommField K] {d1 d2 d3 : Nat} (T : Tensor3 K d1 d2 d3) : Prop :=
  ∃ W : Fin d1 → Fin d2 → Fin d3 → K,
    ∀ k k' : Fin d3,
      kSum (fun i => kSum (fun j => T i j k * W i j k')) = kId d3 k k'

/-- **Theorem 2.2 (SNF-Trivial Integral Twist Unimodularity, Mode 1).**
    If `T' = (A1 ⊗ A2 ⊗ A3)(T)` with integral matrices `A1, A2, A3` and `F_1(T')` has
    trivial SNF (witnessed by an integer right inverse), then `A1` has an integer right
    inverse (hence `|det A1| = 1`, `A1 ∈ GL_{d1}(Z)`). -/
theorem integral_twist_mode1_rightInv {d1 d2 d3 : Nat}
    (A1 : IntMat d1 d1) (A2 : IntMat d2 d2) (A3 : IntMat d3 d3)
    (T T' : Tensor3 Int d1 d2 d3)
    (hact : T' = tensorActInt A1 A2 A3 T)
    (hW : HasMode1IntRightInv T') :
    HasIntRightInverse A1 := by
  rcases hW with ⟨W, hW⟩
  refine ⟨fun a i' =>
    intSum (fun j => intSum (fun k =>
      intSum (fun b => intSum (fun c =>
        (A2 j b * (A3 k c * T a b c)) * W j k i')))), ?_⟩
  funext i i'
  simp only [intMatMul]
  have h0 := hW i i'
  rw [hact] at h0
  rw [← h0]
  simp only [tensorActInt]
  -- Pull `A1 i a` into the nested sums and swap summation order.
  calc intSum (fun a => A1 i a * intSum (fun j => intSum (fun k =>
          intSum (fun b => intSum (fun c => (A2 j b * (A3 k c * T a b c)) * W j k i')))))
      = intSum (fun a => intSum (fun j => A1 i a * intSum (fun k =>
          intSum (fun b => intSum (fun c => (A2 j b * (A3 k c * T a b c)) * W j k i'))))) := by
          apply intSum_congr; intro a; rw [← intSum_mul_left]
    _ = intSum (fun j => intSum (fun a => A1 i a * intSum (fun k =>
          intSum (fun b => intSum (fun c => (A2 j b * (A3 k c * T a b c)) * W j k i'))))) :=
          intSum_comm _
    _ = intSum (fun j => intSum (fun a => intSum (fun k => A1 i a *
          intSum (fun b => intSum (fun c => (A2 j b * (A3 k c * T a b c)) * W j k i'))))) := by
          apply intSum_congr; intro j; apply intSum_congr; intro a; rw [← intSum_mul_left]
    _ = intSum (fun j => intSum (fun k => intSum (fun a => A1 i a *
          intSum (fun b => intSum (fun c => (A2 j b * (A3 k c * T a b c)) * W j k i'))))) := by
          apply intSum_congr; intro j; exact intSum_comm _
    _ = intSum (fun j => intSum (fun k =>
          intSum (fun a => intSum (fun b => intSum (fun c =>
            A1 i a * (A2 j b * (A3 k c * T a b c))))) * W j k i')) := by
          apply intSum_congr; intro j; apply intSum_congr; intro k
          rw [← intSum_mul_right]
          apply intSum_congr; intro a
          rw [← intSum_mul_left, ← intSum_mul_right]
          apply intSum_congr; intro b
          rw [← intSum_mul_left, ← intSum_mul_right]
          apply intSum_congr; intro c
          exact (Int.mul_assoc (A1 i a) (A2 j b * (A3 k c * T a b c)) (W j k i')).symm

/-- **Lemma 2.1 (Concise-Dimension Rigidity over any field `K`, Mode 1/2/3).**
    If `T = (A1 ⊗ A2 ⊗ A3)(S)` and `T` is concise on leg `i` (flattening `F_i(T)` has a
    right inverse over `K`), then the square matrix `A_i` has a right inverse over `K`. -/
theorem concise_rigidity_mode1 {K : Type u} [CommField K] {d1 d2 d3 : Nat}
    (A1 : KMat K d1 d1) (A2 : KMat K d2 d2) (A3 : KMat K d3 d3)
    (T S : Tensor3 K d1 d2 d3)
    (hact : T = tensorActK A1 A2 A3 S)
    (hW : HasMode1KRightInv T) :
    HasKRightInverse A1 := by
  rcases hW with ⟨W, hW⟩
  refine ⟨fun a i' =>
    kSum (fun j => kSum (fun k =>
      kSum (fun b => kSum (fun c =>
        (A2 j b * (A3 k c * S a b c)) * W j k i')))), ?_⟩
  funext i i'
  simp only [kMatMul]
  have h0 := hW i i'
  rw [hact] at h0
  rw [← h0]
  simp only [tensorActK]
  calc kSum (fun a => A1 i a * kSum (fun j => kSum (fun k =>
          kSum (fun b => kSum (fun c => (A2 j b * (A3 k c * S a b c)) * W j k i')))))
      = kSum (fun a => kSum (fun j => A1 i a * kSum (fun k =>
          kSum (fun b => kSum (fun c => (A2 j b * (A3 k c * S a b c)) * W j k i'))))) := by
          apply kSum_congr; intro a; rw [← kSum_mul_left]
    _ = kSum (fun j => kSum (fun a => A1 i a * kSum (fun k =>
          kSum (fun b => kSum (fun c => (A2 j b * (A3 k c * S a b c)) * W j k i'))))) :=
          kSum_comm _
    _ = kSum (fun j => kSum (fun a => kSum (fun k => A1 i a *
          kSum (fun b => kSum (fun c => (A2 j b * (A3 k c * S a b c)) * W j k i'))))) := by
          apply kSum_congr; intro j; apply kSum_congr; intro a; rw [← kSum_mul_left]
    _ = kSum (fun j => kSum (fun k => kSum (fun a => A1 i a *
          kSum (fun b => kSum (fun c => (A2 j b * (A3 k c * S a b c)) * W j k i'))))) := by
          apply kSum_congr; intro j; exact kSum_comm _
    _ = kSum (fun j => kSum (fun k =>
          kSum (fun a => kSum (fun b => kSum (fun c =>
            A1 i a * (A2 j b * (A3 k c * S a b c))))) * W j k i')) := by
          apply kSum_congr; intro j; apply kSum_congr; intro k
          rw [← kSum_mul_right]
          apply kSum_congr; intro a
          rw [← kSum_mul_left, ← kSum_mul_right]
          apply kSum_congr; intro b
          rw [← kSum_mul_left, ← kSum_mul_right]
          apply kSum_congr; intro c
          exact (CommField.mul_assoc (A1 i a) (A2 j b * (A3 k c * S a b c)) (W j k i')).symm

theorem concise_rigidity_mode3 {K : Type u} [CommField K] {d1 d2 d3 : Nat}
    (A1 : KMat K d1 d1) (A2 : KMat K d2 d2) (A3 : KMat K d3 d3)
    (T S : Tensor3 K d1 d2 d3)
    (hact : T = tensorActK A1 A2 A3 S)
    (hW : HasMode3KRightInv T) :
    HasKRightInverse A3 := by
  rcases hW with ⟨W, hW⟩
  refine ⟨fun c k' =>
    kSum (fun i => kSum (fun j =>
      kSum (fun a => kSum (fun b =>
        (A1 i a * (A2 j b * S a b c)) * W i j k')))), ?_⟩
  funext k k'
  simp only [kMatMul]
  have h0 := hW k k'
  rw [hact] at h0
  rw [← h0]
  simp only [tensorActK]
  calc kSum (fun c => A3 k c * kSum (fun i => kSum (fun j =>
          kSum (fun a => kSum (fun b => (A1 i a * (A2 j b * S a b c)) * W i j k')))))
      = kSum (fun c => kSum (fun i => A3 k c * kSum (fun j =>
          kSum (fun a => kSum (fun b => (A1 i a * (A2 j b * S a b c)) * W i j k'))))) := by
          apply kSum_congr; intro c; rw [← kSum_mul_left]
    _ = kSum (fun i => kSum (fun c => A3 k c * kSum (fun j =>
          kSum (fun a => kSum (fun b => (A1 i a * (A2 j b * S a b c)) * W i j k'))))) :=
          kSum_comm _
    _ = kSum (fun i => kSum (fun c => kSum (fun j => A3 k c *
          kSum (fun a => kSum (fun b => (A1 i a * (A2 j b * S a b c)) * W i j k'))))) := by
          apply kSum_congr; intro i; apply kSum_congr; intro c; rw [← kSum_mul_left]
    _ = kSum (fun i => kSum (fun j => kSum (fun c => A3 k c *
          kSum (fun a => kSum (fun b => (A1 i a * (A2 j b * S a b c)) * W i j k'))))) := by
          apply kSum_congr; intro i; exact kSum_comm _
    _ = kSum (fun i => kSum (fun j =>
          kSum (fun c => kSum (fun a => kSum (fun b =>
            A3 k c * (A1 i a * (A2 j b * S a b c)) * W i j k'))))) := by
          apply kSum_congr; intro i; apply kSum_congr; intro j; apply kSum_congr; intro c
          rw [← kSum_mul_left]
          apply kSum_congr; intro a
          rw [← kSum_mul_left]
          apply kSum_congr; intro b
          exact (CommField.mul_assoc _ _ _).symm
    _ = kSum (fun i => kSum (fun j =>
          kSum (fun a => kSum (fun c => kSum (fun b =>
            A3 k c * (A1 i a * (A2 j b * S a b c)) * W i j k'))))) := by
          apply kSum_congr; intro i; apply kSum_congr; intro j; exact kSum_comm _
    _ = kSum (fun i => kSum (fun j =>
          kSum (fun a => kSum (fun b => kSum (fun c =>
            A3 k c * (A1 i a * (A2 j b * S a b c)) * W i j k'))))) := by
          apply kSum_congr; intro i; apply kSum_congr; intro j; apply kSum_congr; intro a
          exact kSum_comm _
    _ = kSum (fun i => kSum (fun j =>
          kSum (fun a => kSum (fun b => kSum (fun c =>
            A1 i a * (A2 j b * (A3 k c * S a b c))))) * W i j k')) := by
          apply kSum_congr; intro i; apply kSum_congr; intro j
          rw [← kSum_mul_right]
          apply kSum_congr; intro a
          rw [← kSum_mul_right]
          apply kSum_congr; intro b
          rw [← kSum_mul_right]
          apply kSum_congr; intro c
          congr 1
          calc A3 k c * (A1 i a * (A2 j b * S a b c))
              = (A3 k c * A1 i a) * (A2 j b * S a b c) := (CommField.mul_assoc _ _ _).symm
            _ = (A1 i a * A3 k c) * (A2 j b * S a b c) := by rw [CommField.mul_comm (A3 k c)]
            _ = A1 i a * (A3 k c * (A2 j b * S a b c)) := CommField.mul_assoc _ _ _
            _ = A1 i a * ((A3 k c * A2 j b) * S a b c) := by rw [CommField.mul_assoc (A3 k c)]
            _ = A1 i a * ((A2 j b * A3 k c) * S a b c) := by rw [CommField.mul_comm (A3 k c)]
            _ = A1 i a * (A2 j b * (A3 k c * S a b c)) := by rw [CommField.mul_assoc (A2 j b)]

/-! ### Invertibility Radical of a Matrix Slice Space (Lemma 2.4) -/

/-- A linear subspace of `D x D` matrices over a field `K`. -/
structure MatrixSubspace (K : Type u) [CommField K] (D : Nat) where
  mem : KMat K D D → Prop
  zero_mem : mem (kMatZero D D)
  add_mem : ∀ {A B}, mem A → mem B → mem (kMatAdd A B)
  scale_mem : ∀ (c : K) {A}, mem A → mem (kMatScale c A)

/-- The invertibility radical `N(S)` of a matrix subspace `S ⊆ M_D(K)`. -/
def InInvRadical {K : Type u} [CommField K] {D : Nat}
    (S : MatrixSubspace K D) (R : KMat K D D) : Prop :=
  S.mem R ∧ ∀ M, S.mem M → (IsInvMat (kMatAdd M R) ↔ IsInvMat M)

/-- **Lemma 2.4(1):** `N(S)` is a `K`-linear subspace of `S`. -/
def invRadicalSubspace {K : Type u} [CommField K] {D : Nat}
    (S : MatrixSubspace K D) : MatrixSubspace K D where
  mem := InInvRadical S
  zero_mem := ⟨S.zero_mem, fun M _ => by rw [kMatAdd_zero]⟩
  add_mem := by
    intro R1 R2 h1 h2
    refine ⟨S.add_mem h1.1 h2.1, fun M hM => ?_⟩
    rw [← kMatAdd_assoc, h2.2 (kMatAdd M R1) (S.add_mem hM h1.1), h1.2 M hM]
  scale_mem := by
    intro c R hR
    refine ⟨S.scale_mem c hR.1, fun M hM => ?_⟩
    by_cases hc : c = 0
    · subst hc
      have h0 : kMatScale (0 : K) R = kMatZero D D := by
        funext i j; exact CommField.zero_mul (R i j)
      rw [h0, kMatAdd_zero]
    · have hci : CommField.inv c ≠ 0 := CommField.inv_ne_zero hc
      have heq : kMatAdd M (kMatScale c R) =
          kMatScale c (kMatAdd (kMatScale (CommField.inv c) M) R) := by
        rw [kMatScale_add, kMatScale_mul, CommField.mul_inv_cancel c hc, kMatScale_one]
      rw [heq]
      constructor
      · intro h
        have h1 := isInvMat_scale hci h
        rw [kMatScale_mul, CommField.inv_mul_cancel hc, kMatScale_one] at h1
        have h2 := (hR.2 (kMatScale (CommField.inv c) M) (S.scale_mem _ hM)).mp h1
        have h3 := isInvMat_scale hc h2
        rw [kMatScale_mul, CommField.mul_inv_cancel c hc, kMatScale_one] at h3
        exact h3
      · intro h
        have h1 := isInvMat_scale hci h
        have h2 := (hR.2 (kMatScale (CommField.inv c) M) (S.scale_mem _ hM)).mpr h1
        exact isInvMat_scale hc h2

/-- Equivalence of matrix subspaces induced by unconstrained `3`-tensor isomorphism
    `(A1, A2, A3) ∈ GL_D(K) × GL_D(K) × GL_M(K)`: `S2 = A1 · S1 · A2^T`. -/
def SliceSpaceEquiv {K : Type u} [CommField K] {D : Nat}
    (S1 S2 : MatrixSubspace K D) : Prop :=
  ∃ A B : KMat K D D, IsInvMat A ∧ IsInvMat B ∧
    ∀ M, S2.mem (kMatMul (kMatMul A M) B) ↔ S1.mem M

/-- **Lemma 2.4(2):** Equivalent slice spaces have isomorphic invertibility radicals
    (in particular, `N(S1) = {0}` iff `N(S2) = {0}`). -/
theorem sliceSpaceEquiv_radical_iff {K : Type u} [CommField K] {D : Nat}
    {S1 S2 : MatrixSubspace K D}
    {A B : KMat K D D} (hA : IsInvMat A) (hB : IsInvMat B)
    (heq : ∀ M, S2.mem (kMatMul (kMatMul A M) B) ↔ S1.mem M)
    (R : KMat K D D) :
    InInvRadical S2 (kMatMul (kMatMul A R) B) ↔ InInvRadical S1 R := by
  rcases hA with ⟨Ai, hAAi, hAiA⟩
  rcases hB with ⟨Bi, hBBi, hBiB⟩
  have hA' : IsInvMat A := ⟨Ai, hAAi, hAiA⟩
  have hB' : IsInvMat B := ⟨Bi, hBBi, hBiB⟩
  have hconj : ∀ X : KMat K D D,
      kMatMul (kMatMul A (kMatMul (kMatMul Ai X) Bi)) B = X := by
    intro X
    calc kMatMul (kMatMul A (kMatMul (kMatMul Ai X) Bi)) B
        = kMatMul (kMatMul (kMatMul (kMatMul A Ai) X) Bi) B := by
            rw [← kMatMul_assoc A, ← kMatMul_assoc A]
      _ = kMatMul (kMatMul X Bi) B := by rw [hAAi, kMatMul_id_left]
      _ = kMatMul X (kMatMul Bi B) := kMatMul_assoc _ _ _
      _ = kMatMul X (kId D) := by rw [hBiB]
      _ = X := kMatMul_id_right _
  constructor
  · intro ⟨hR2, hinv2⟩
    refine ⟨(heq R).mp hR2, fun M hM1 => ?_⟩
    have hM2 : S2.mem (kMatMul (kMatMul A M) B) := (heq M).mpr hM1
    have hadd : kMatMul (kMatMul A (kMatAdd M R)) B =
        kMatAdd (kMatMul (kMatMul A M) B) (kMatMul (kMatMul A R) B) := by
      rw [kMatMul_add_right, kMatMul_add_left]
    rw [← isInvMat_iff_left_right_mul hA' hB', hadd, hinv2 _ hM2,
        isInvMat_iff_left_right_mul hA' hB']
  · intro ⟨hR1, hinv1⟩
    refine ⟨(heq R).mpr hR1, fun N hN2 => ?_⟩
    let M := kMatMul (kMatMul Ai N) Bi
    have hNM : kMatMul (kMatMul A M) B = N := hconj N
    have hM1 : S1.mem M := by
      rw [← heq M, hNM]; exact hN2
    have hadd : kMatAdd N (kMatMul (kMatMul A R) B) =
        kMatMul (kMatMul A (kMatAdd M R)) B := by
      rw [kMatMul_add_right, kMatMul_add_left, hNM]
    rw [hadd, isInvMat_iff_left_right_mul hA' hB', hinv1 M hM1,
        ← isInvMat_iff_left_right_mul hA' hB', hNM]

/-- Corollary: If `N(S1) = {0}` while `N(S2)` contains a nonzero element,
    then `S1` and `S2` are not equivalent. -/
theorem not_sliceSpaceEquiv_of_radical_zero_vs_nonzero {K : Type u} [CommField K] {D : Nat}
    {S1 S2 : MatrixSubspace K D}
    (h1 : ∀ R, InInvRadical S1 R → R = kMatZero D D)
    (h2 : ∃ R, InInvRadical S2 R ∧ R ≠ kMatZero D D) :
    ¬ SliceSpaceEquiv S1 S2 := by
  intro ⟨A, B, hA, hB, heq⟩
  rcases h2 with ⟨R2, hR2, hne⟩
  rcases hA with ⟨Ai, hAAi, hAiA⟩
  rcases hB with ⟨Bi, hBBi, hBiB⟩
  have hA' : IsInvMat A := ⟨Ai, hAAi, hAiA⟩
  have hB' : IsInvMat B := ⟨Bi, hBBi, hBiB⟩
  let R1 := kMatMul (kMatMul Ai R2) Bi
  have hconj : kMatMul (kMatMul A R1) B = R2 := by
    calc kMatMul (kMatMul A (kMatMul (kMatMul Ai R2) Bi)) B
        = kMatMul (kMatMul (kMatMul (kMatMul A Ai) R2) Bi) B := by
            rw [← kMatMul_assoc A, ← kMatMul_assoc A]
      _ = kMatMul (kMatMul R2 Bi) B := by rw [hAAi, kMatMul_id_left]
      _ = kMatMul R2 (kMatMul Bi B) := kMatMul_assoc _ _ _
      _ = kMatMul R2 (kId D) := by rw [hBiB]
      _ = R2 := kMatMul_id_right _
  have hR1 : InInvRadical S1 R1 := by
    rw [← sliceSpaceEquiv_radical_iff hA' hB' heq R1, hconj]
    exact hR2
  have hR1z : R1 = kMatZero D D := h1 R1 hR1
  have hR2z : R2 = kMatZero D D := by
    rw [← hconj, hR1z]
    funext i j
    simp only [kMatMul, kMatZero]
    have h0 : ∀ t : Fin D, kSum (fun s => A i s * (0 : K)) * B t j = 0 := by
      intro t
      rw [kSum_congr (fun s => CommField.mul_zero _), kSum_zero, CommField.zero_mul]
    rw [kSum_congr h0, kSum_zero]
  exact hne hR2z

end GraphIntegralForms
