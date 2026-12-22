/-!
# Basic Algebraic Foundations for `PirashviliSplit` (Paper 7)

Zero-dependency Lean 4.36.0 commutative ring / field hierarchy, explicit
small prime fields `Z2`, `Z3`, `Z5`, `Z7`, and `Fin`-sum helpers.
-/

namespace PirashviliSplit

universe u v

/-- Commutative unital ring (arbitrary characteristic, zero Mathlib). -/
class CommRing (R : Type u) extends Add R, Sub R, Neg R, Mul R, Zero R, One R where
  add_assoc : ∀ a b c : R, (a + b) + c = a + (b + c)
  zero_add : ∀ a : R, 0 + a = a
  add_comm : ∀ a b : R, a + b = b + a
  neg_add_cancel : ∀ a : R, -a + a = 0
  sub_eq_add_neg : ∀ a b : R, a - b = a + -b
  mul_assoc : ∀ a b c : R, (a * b) * c = a * (b * c)
  one_mul : ∀ a : R, 1 * a = a
  mul_comm : ∀ a b : R, a * b = b * a
  left_distrib : ∀ a b c : R, a * (b + c) = a * b + a * c

namespace CommRing

variable {R : Type u} [CommRing R]

theorem add_zero (a : R) : a + 0 = a := by
  rw [add_comm, zero_add]

theorem add_neg_cancel (a : R) : a + -a = 0 := by
  rw [add_comm, neg_add_cancel]

theorem mul_one (a : R) : a * 1 = a := by
  rw [mul_comm, one_mul]

theorem right_distrib (a b c : R) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem add_left_cancel {a b c : R} (h : a + b = a + c) : b = c := by
  have h1 : -a + (a + b) = -a + (a + c) := congrArg (-a + ·) h
  rw [← add_assoc, ← add_assoc, neg_add_cancel, zero_add, zero_add] at h1
  exact h1

theorem add_right_cancel {a b c : R} (h : b + a = c + a) : b = c := by
  rw [add_comm b a, add_comm c a] at h
  exact add_left_cancel h

theorem neg_eq_of_add_eq_zero {a b : R} (h : a + b = 0) : -a = b := by
  apply add_left_cancel (a := a)
  rw [add_neg_cancel, h]

theorem neg_zero : -(0 : R) = 0 :=
  neg_eq_of_add_eq_zero (zero_add 0)

theorem neg_neg (a : R) : -(-a) = a :=
  neg_eq_of_add_eq_zero (neg_add_cancel a)

theorem neg_add (a b : R) : -(a + b) = -a + -b := by
  apply neg_eq_of_add_eq_zero
  rw [add_assoc, ← add_assoc b (-a), add_comm b (-a), add_assoc (-a) b (-b),
      add_neg_cancel, add_zero, add_neg_cancel]

theorem mul_zero (a : R) : a * 0 = 0 := by
  have h : a * 0 + a * 0 = a * 0 + 0 := by
    rw [← left_distrib, add_zero, add_zero]
  exact add_left_cancel h

theorem zero_mul (a : R) : 0 * a = 0 := by
  rw [mul_comm, mul_zero]

theorem mul_neg (a b : R) : a * (-b) = -(a * b) := by
  symm
  apply neg_eq_of_add_eq_zero
  rw [← left_distrib, add_neg_cancel, mul_zero]

theorem neg_mul (a b : R) : (-a) * b = -(a * b) := by
  rw [mul_comm, mul_neg, mul_comm]

theorem neg_one_mul (a : R) : (-1 : R) * a = -a := by
  rw [neg_mul, one_mul]

theorem sub_self (a : R) : a - a = 0 := by
  rw [sub_eq_add_neg, add_neg_cancel]

/-- Natural-number scalar embedding `Nat → R`. -/
def ofNat : Nat → R
  | 0 => 0
  | n + 1 => ofNat n + 1

/-- Integer scalar embedding `Int → R`. -/
def ofInt : Int → R
  | Int.ofNat n => ofNat n
  | Int.negSucc n => -(ofNat (n + 1))

theorem ofNat_zero : (ofNat 0 : R) = 0 := rfl
theorem ofNat_one : (ofNat 1 : R) = 1 := zero_add 1

theorem ofNat_add (m n : Nat) : (ofNat (m + n) : R) = ofNat m + ofNat n := by
  induction n with
  | zero => rw [Nat.add_zero, ofNat_zero, add_zero]
  | succ k ih =>
    rw [Nat.add_succ]
    simp only [ofNat]
    rw [ih, add_assoc]

theorem ofNat_mul (m n : Nat) : (ofNat (m * n) : R) = ofNat m * ofNat n := by
  induction n with
  | zero => rw [Nat.mul_zero, ofNat_zero, mul_zero]
  | succ k ih =>
    rw [Nat.mul_succ, ofNat_add, ih]
    simp only [ofNat]
    rw [left_distrib, mul_one]

theorem ofInt_zero : (ofInt 0 : R) = 0 := rfl
theorem ofInt_one : (ofInt 1 : R) = 1 := zero_add 1

theorem ofInt_neg_ofNat (n : Nat) : (ofInt (-(n : Int)) : R) = -(ofNat n) := by
  cases n with
  | zero => exact neg_zero.symm
  | succ k => rfl

theorem ofInt_neg (a : Int) : (ofInt (-a) : R) = -(ofInt a) := by
  cases a with
  | ofNat n => exact ofInt_neg_ofNat n
  | negSucc n =>
    change (ofNat (n + 1) : R) = -(-(ofNat (n + 1) : R))
    exact (neg_neg _).symm

theorem ofInt_add_ofNat (m n : Nat) :
    (ofInt ((m : Int) + (n : Int)) : R) = ofNat m + ofNat n :=
  ofNat_add m n

theorem ofInt_sub_ofNat (m n : Nat) :
    (ofInt ((m : Int) - (n : Int)) : R) = ofNat m + -(ofNat n) := by
  by_cases h : n ≤ m
  · have hm : m = (m - n) + n := (Nat.sub_add_cancel h).symm
    have h1 : ((m : Int) - (n : Int)) = ((m - n : Nat) : Int) := by omega
    rw [h1]
    change (ofNat (m - n) : R) = ofNat m + -(ofNat n)
    apply add_right_cancel (a := ofNat n)
    rw [← ofNat_add, ← hm, add_assoc, neg_add_cancel, add_zero]
  · have hlt : m < n := Nat.lt_of_not_ge h
    have hn : n = (n - m) + m := (Nat.sub_add_cancel (Nat.le_of_lt hlt)).symm
    have h1 : ((m : Int) - (n : Int)) = -((n - m : Nat) : Int) := by omega
    rw [h1, ofInt_neg_ofNat]
    apply add_right_cancel (a := ofNat n)
    rw [add_assoc, neg_add_cancel, add_zero]
    have h2 : (ofNat n : R) = ofNat (n - m) + ofNat m := by
      rw [← ofNat_add, ← hn]
    rw [h2, ← add_assoc, neg_add_cancel, zero_add]

theorem ofInt_add (a b : Int) : (ofInt (a + b) : R) = ofInt a + ofInt b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact ofNat_add m n
    | negSucc n =>
      have h : (Int.ofNat m + Int.negSucc n) = ((m : Int) - ((n + 1 : Nat) : Int)) := by
        rw [Int.ofNat_eq_natCast, Int.negSucc_eq, Int.sub_eq_add_neg, Int.natCast_add, Int.natCast_one]
      rw [h]
      exact ofInt_sub_ofNat m (n + 1)
  | negSucc m =>
    cases b with
    | ofNat n =>
      have h : (Int.negSucc m + Int.ofNat n) = ((n : Int) - ((m + 1 : Nat) : Int)) := by
        rw [Int.ofNat_eq_natCast, Int.negSucc_eq, Int.add_comm, Int.sub_eq_add_neg, Int.natCast_add, Int.natCast_one]
      rw [h, ofInt_sub_ofNat n (m + 1), add_comm]
      rfl
    | negSucc n =>
      have h : (Int.negSucc m + Int.negSucc n) = -(((m + 1) + (n + 1) : Nat) : Int) := by
        rw [Int.negSucc_eq, Int.negSucc_eq, Int.natCast_add, Int.natCast_add, Int.natCast_add,
            Int.natCast_one]
        omega
      rw [h, ofInt_neg_ofNat, ofNat_add, neg_add]
      rfl

theorem ofInt_mul (a b : Int) : (ofInt (a * b) : R) = ofInt a * ofInt b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact ofNat_mul m n
    | negSucc n =>
      have h : (Int.ofNat m * Int.negSucc n) = -(((m * (n + 1)) : Nat) : Int) := by
        rw [Int.ofNat_eq_natCast, Int.negSucc_eq, Int.mul_neg, Int.natCast_mul, Int.natCast_add, Int.natCast_one]
      rw [h, ofInt_neg_ofNat, ofNat_mul]
      exact (mul_neg (ofNat m) (ofNat (n + 1))).symm
  | negSucc m =>
    cases b with
    | ofNat n =>
      have h : (Int.negSucc m * Int.ofNat n) = -((((m + 1) * n) : Nat) : Int) := by
        rw [Int.ofNat_eq_natCast, Int.negSucc_eq, Int.neg_mul, Int.natCast_mul, Int.natCast_add, Int.natCast_one]
      rw [h, ofInt_neg_ofNat, ofNat_mul]
      exact (neg_mul (ofNat (m + 1)) (ofNat n)).symm
    | negSucc n =>
      have h : (Int.negSucc m * Int.negSucc n) = (((m + 1) * (n + 1) : Nat) : Int) := by
        rw [Int.negSucc_eq, Int.negSucc_eq, Int.neg_mul_neg, Int.natCast_mul,
            Int.natCast_add, Int.natCast_add, Int.natCast_one]
      rw [h]
      change (ofNat ((m + 1) * (n + 1)) : R) = -(ofNat (m + 1)) * -(ofNat (n + 1))
      rw [ofNat_mul, neg_mul, mul_neg, neg_neg]

end CommRing

/-- Commutative ring in which `60` is invertible (equivalently `2, 3, 5` are invertible,
    i.e., any commutative `Z[1/30]`-algebra, including every field of `char != 2, 3, 5`). -/
class RingInv60 (R : Type u) extends CommRing R where
  inv60 : R
  sixty_mul_inv60 : CommRing.ofNat 60 * inv60 = 1

namespace RingInv60

variable {R : Type u} [RingInv60 R]

theorem inv60_mul_sixty : inv60 * (CommRing.ofNat 60 : R) = 1 := by
  rw [CommRing.mul_comm, sixty_mul_inv60]

end RingInv60

/-- Commutative field (arbitrary characteristic). -/
class CommField (K : Type u) extends CommRing K where
  inv : K → K
  zero_ne_one : (0 : K) ≠ 1
  mul_inv_cancel : ∀ a : K, a ≠ 0 → a * inv a = 1

/-- Contravariant bridge: any field with `char K ∉ {2, 3, 5}` (i.e. `ofNat 60 ≠ 0`)
    automatically satisfies `RingInv60 K`. -/
@[implicit_reducible]
def CommField.toRingInv60 {K : Type u} [CommField K]
    (h60 : (CommRing.ofNat 60 : K) ≠ 0) : RingInv60 K where
  inv60 := CommField.inv (CommRing.ofNat 60)
  sixty_mul_inv60 := CommField.mul_inv_cancel _ h60

/-! ### Generic Modular Rings `ZMod p` and Concrete Prime Fields `Z2`, `Z3`, `Z5`, `Z7` -/

/-- Residues modulo `p` (for `p ≥ 2`, zero Mathlib). -/
@[ext]
structure ZMod (p : Nat) where
  val : Nat
  isLt : val < p
  deriving DecidableEq, Repr

namespace ZMod

def ofNat (p : Nat) (hp : 0 < p) (n : Nat) : ZMod p :=
  ⟨n % p, Nat.mod_lt n hp⟩

instance (p : Nat) [NeZero p] : Zero (ZMod p) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne p)⟩⟩
instance (p : Nat) [NeZero p] : One (ZMod p) := ⟨ofNat p (Nat.pos_of_ne_zero (NeZero.ne p)) 1⟩
instance (p : Nat) [NeZero p] : Add (ZMod p) :=
  ⟨fun a b => ofNat p (Nat.pos_of_ne_zero (NeZero.ne p)) (a.val + b.val)⟩
instance (p : Nat) [NeZero p] : Neg (ZMod p) :=
  ⟨fun a => ofNat p (Nat.pos_of_ne_zero (NeZero.ne p)) (p - a.val)⟩
instance (p : Nat) [NeZero p] : Sub (ZMod p) := ⟨fun a b => a + (-b)⟩
instance (p : Nat) [NeZero p] : Mul (ZMod p) :=
  ⟨fun a b => ofNat p (Nat.pos_of_ne_zero (NeZero.ne p)) (a.val * b.val)⟩

instance (p : Nat) [NeZero p] : CommRing (ZMod p) where
  add_assoc := fun a b c => by
    apply ZMod.ext
    change ((a.val + b.val) % p + c.val) % p = (a.val + (b.val + c.val) % p) % p
    rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  zero_add := fun a => by
    apply ZMod.ext
    change (0 + a.val) % p = a.val
    rw [Nat.zero_add, Nat.mod_eq_of_lt a.isLt]
  add_comm := fun a b => by
    apply ZMod.ext
    change (a.val + b.val) % p = (b.val + a.val) % p
    rw [Nat.add_comm]
  neg_add_cancel := fun a => by
    apply ZMod.ext
    change ((p - a.val) % p + a.val) % p = 0
    rw [Nat.mod_add_mod, Nat.sub_add_cancel (Nat.le_of_lt a.isLt), Nat.mod_self]
  sub_eq_add_neg := fun _ _ => rfl
  mul_assoc := fun a b c => by
    apply ZMod.ext
    change ((a.val * b.val) % p * c.val) % p = (a.val * ((b.val * c.val) % p)) % p
    rw [Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_assoc]
  one_mul := fun a => by
    apply ZMod.ext
    change ((1 % p) * a.val) % p = a.val
    rw [Nat.mod_mul_mod, Nat.one_mul, Nat.mod_eq_of_lt a.isLt]
  mul_comm := fun a b => by
    apply ZMod.ext
    change (a.val * b.val) % p = (b.val * a.val) % p
    rw [Nat.mul_comm]
  left_distrib := fun a b c => by
    apply ZMod.ext
    change (a.val * ((b.val + c.val) % p)) % p = ((a.val * b.val) % p + (a.val * c.val) % p) % p
    rw [Nat.mul_mod_mod, Nat.mod_add_mod, Nat.add_mod_mod, Nat.left_distrib]

theorem commRing_ofNat_eq (p : Nat) [NeZero p] (n : Nat) :
    (CommRing.ofNat n : ZMod p) = ofNat p (Nat.pos_of_ne_zero (NeZero.ne p)) n := by
  induction n with
  | zero =>
    apply ZMod.ext
    change 0 = 0 % p
    simp
  | succ k ih =>
    apply ZMod.ext
    simp only [CommRing.ofNat, ih]
    change (k % p + 1 % p) % p = (k + 1) % p
    rw [Nat.mod_add_mod, Nat.add_mod_mod]

theorem char_eq_zero (p : Nat) [NeZero p] : (CommRing.ofNat p : ZMod p) = 0 := by
  rw [commRing_ofNat_eq]
  apply ZMod.ext
  change p % p = 0
  exact Nat.mod_self p

theorem zero_ne_one_of_gt_one {p : Nat} [NeZero p] (hp : 1 < p) : (0 : ZMod p) ≠ 1 := by
  intro h
  have hv : (0 : ZMod p).val = (1 : ZMod p).val := congrArg ZMod.val h
  change 0 = 1 % p at hv
  rw [Nat.mod_eq_of_lt hp] at hv
  exact Nat.zero_ne_one hv

end ZMod

abbrev Z2 := ZMod 2
abbrev Z3 := ZMod 3
abbrev Z5 := ZMod 5
abbrev Z7 := ZMod 7

instance : RingInv60 Z7 where
  inv60 := ⟨2, by omega⟩
  sixty_mul_inv60 := by
    rw [ZMod.commRing_ofNat_eq]
    apply ZMod.ext
    decide

/-! ### Finite Sums over `List` and `Fin n` -/

def listSum {R : Type u} [CommRing R] (l : List α) (f : α → R) : R :=
  match l with
  | [] => 0
  | a :: as => f a + listSum as f

theorem listSum_nil {R : Type u} [CommRing R] (f : α → R) : listSum [] f = 0 := rfl

theorem listSum_cons {R : Type u} [CommRing R] (a : α) (as : List α) (f : α → R) :
    listSum (a :: as) f = f a + listSum as f := rfl

theorem listSum_add {R : Type u} [CommRing R] (l : List α) (f g : α → R) :
    listSum l (fun x => f x + g x) = listSum l f + listSum l g := by
  induction l with
  | nil => exact (CommRing.zero_add 0).symm
  | cons a as ih =>
    simp only [listSum_cons, ih]
    rw [CommRing.add_assoc, ← CommRing.add_assoc (g a), CommRing.add_comm (g a) (listSum as f),
        CommRing.add_assoc (listSum as f), ← CommRing.add_assoc]

theorem listSum_neg {R : Type u} [CommRing R] (l : List α) (f : α → R) :
    listSum l (fun x => -(f x)) = -(listSum l f) := by
  induction l with
  | nil => exact CommRing.neg_zero.symm
  | cons a as ih =>
    simp only [listSum_cons, ih, CommRing.neg_add]

theorem listSum_zero {R : Type u} [CommRing R] (l : List α) :
    listSum l (fun _ => (0 : R)) = 0 := by
  induction l with
  | nil => rfl
  | cons _ as ih => simp only [listSum_cons, ih, CommRing.zero_add]

theorem listSum_congr {R : Type u} [CommRing R] (l : List α) {f g : α → R}
    (h : ∀ x ∈ l, f x = g x) : listSum l f = listSum l g := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [listSum_cons]
    rw [h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

theorem listSum_mul_left {R : Type u} [CommRing R] (c : R) (l : List α) (f : α → R) :
    listSum l (fun x => c * f x) = c * listSum l f := by
  induction l with
  | nil => exact (CommRing.mul_zero c).symm
  | cons a as ih => simp only [listSum_cons, ih, CommRing.left_distrib]

theorem listSum_append {R : Type u} [CommRing R] (l₁ l₂ : List α) (f : α → R) :
    listSum (l₁ ++ l₂) f = listSum l₁ f + listSum l₂ f := by
  induction l₁ with
  | nil => exact (CommRing.zero_add _).symm
  | cons a as ih => simp only [List.cons_append, listSum_cons, ih, CommRing.add_assoc]

/-- Sum over `Fin n` via `List.finRange n`. -/
def finSum {R : Type u} [CommRing R] (n : Nat) (f : Fin n → R) : R :=
  listSum (List.finRange n) f

theorem finSum_congr {R : Type u} [CommRing R] (n : Nat) {f g : Fin n → R}
    (h : ∀ i, f i = g i) : finSum n f = finSum n g :=
  listSum_congr _ (fun x _ => h x)

theorem finSum_zero {R : Type u} [CommRing R] (n : Nat) :
    finSum n (fun _ => (0 : R)) = 0 :=
  listSum_zero _

theorem finSum_add {R : Type u} [CommRing R] (n : Nat) (f g : Fin n → R) :
    finSum n (fun i => f i + g i) = finSum n f + finSum n g :=
  listSum_add _ f g

theorem finSum_neg {R : Type u} [CommRing R] (n : Nat) (f : Fin n → R) :
    finSum n (fun i => -(f i)) = -(finSum n f) :=
  listSum_neg _ f

/-- Simple loopless undirected graph on `Fin n`. -/
structure SimpleGraph (n : Nat) where
  adj : Fin n → Fin n → Bool
  loopless : ∀ v, adj v v = false
  symm : ∀ u v, adj u v = adj v u

end PirashviliSplit
