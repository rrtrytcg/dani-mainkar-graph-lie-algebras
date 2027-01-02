/-!
# InfiniteLadders.Basic — Zero-Dependency Algebraic, Order-Theoretic & Graph Foundations

Self-contained foundations with zero external imports (no Mathlib, no `sorry`,
strict `{propext, Classical.choice, Quot.sound}` axiom discipline):

1. `CommRing` and `OrderedField` (for incidence algebras, Dani–Mainkar Lie brackets,
   and `P¹(F)` cyclic sign cocycles).
2. `AbGrp`, `AbHom`, `AbIso`, `IsInjective`, `IsSurjective`, `IsBijective`
   (for Hochschild–Serre pages, Milnor `lim¹` towers, and Boardman convergence).
3. `finSum` over `Fin n` with linearity and Kronecker-delta helpers.
4. `SimpleGraph` (on arbitrary vertex type `V`, covering both finite `Fin n` and
   infinite `Nat × Bool`, `Int × Bool`), `VicinalLe`, `IsTriangleFree`,
   `IsVicinalAntichain`, `IsIndepSet`, and `InducedEmbedding`.
-/

namespace InfiniteLadders

/-! ## 1. Commutative Rings and Ordered Fields -/

class CommRing (R : Type u) extends Add R, Neg R, Sub R, Mul R, Zero R, One R where
  add_assoc : ∀ a b c : R, (a + b) + c = a + (b + c)
  zero_add : ∀ a : R, 0 + a = a
  add_zero : ∀ a : R, a + 0 = a
  add_comm : ∀ a b : R, a + b = b + a
  neg_add_cancel : ∀ a : R, -a + a = 0
  sub_eq_add_neg : ∀ a b : R, a - b = a + (-b)
  mul_assoc : ∀ a b c : R, (a * b) * c = a * (b * c)
  one_mul : ∀ a : R, 1 * a = a
  mul_one : ∀ a : R, a * 1 = a
  mul_comm : ∀ a b : R, a * b = b * a
  left_distrib : ∀ a b c : R, a * (b + c) = a * b + a * c
  right_distrib : ∀ a b c : R, (a + b) * c = a * c + b * c

namespace CommRing

variable {R : Type u} [CommRing R]

theorem add_neg_cancel (a : R) : a + (-a) = 0 := by
  rw [add_comm, neg_add_cancel]

theorem add_left_cancel {a b c : R} (h : a + b = a + c) : b = c := by
  have h1 : -a + (a + b) = -a + (a + c) := congrArg (-a + ·) h
  rw [← add_assoc, ← add_assoc, neg_add_cancel, zero_add, zero_add] at h1
  exact h1

theorem add_right_cancel {a b c : R} (h : a + c = b + c) : a = b := by
  rw [add_comm a c, add_comm b c] at h
  exact add_left_cancel h

theorem neg_eq_of_add_eq_zero {a b : R} (h : a + b = 0) : -a = b := by
  apply add_left_cancel (a := a)
  rw [add_neg_cancel, h]

theorem neg_zero : -(0 : R) = 0 :=
  neg_eq_of_add_eq_zero (zero_add 0)

theorem neg_neg (a : R) : -(-a) = a :=
  neg_eq_of_add_eq_zero (neg_add_cancel a)

theorem neg_add (a b : R) : -(a + b) = -a + (-b) := by
  apply neg_eq_of_add_eq_zero
  calc (a + b) + (-a + -b)
      = a + (b + (-a + -b)) := add_assoc _ _ _
    _ = a + ((-a + -b) + b) := by rw [add_comm b (-a + -b)]
    _ = a + (-a + (-b + b)) := by rw [add_assoc]
    _ = a + (-a + 0) := by rw [neg_add_cancel]
    _ = a + (-a) := by rw [add_zero]
    _ = 0 := add_neg_cancel a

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

theorem sub_self (a : R) : a - a = 0 := by
  rw [sub_eq_add_neg, add_neg_cancel]

theorem eq_of_sub_eq_zero {a b : R} (h : a - b = 0) : a = b := by
  rw [sub_eq_add_neg] at h
  have := congrArg (· + b) h
  rw [add_assoc, neg_add_cancel, add_zero, zero_add] at this
  exact this

end CommRing

instance : CommRing Int where
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  add_comm := Int.add_comm
  neg_add_cancel := Int.add_left_neg
  sub_eq_add_neg := fun a b => Int.sub_eq_add_neg (a := a) (b := b)
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  mul_one := Int.mul_one
  mul_comm := Int.mul_comm
  left_distrib := Int.mul_add
  right_distrib := Int.add_mul

/-- Strictly ordered commutative field (e.g. `ℚ`, `ℝ`) for `P¹(F)` sign cocycles. -/
class OrderedField (F : Type u) extends CommRing F where
  inv : F → F
  one_ne_zero : (1 : F) ≠ 0
  mul_inv_cancel : ∀ a : F, a ≠ 0 → a * inv a = 1
  lt : F → F → Prop
  lt_irrefl : ∀ a : F, ¬ lt a a
  lt_trans : ∀ a b c : F, lt a b → lt b c → lt a c
  lt_trichotomy : ∀ a b : F, lt a b ∨ a = b ∨ lt b a
  add_lt_add_left : ∀ a b c : F, lt a b → lt (c + a) (c + b)
  mul_pos : ∀ a b : F, lt 0 a → lt 0 b → lt 0 (a * b)
  zero_lt_one : lt 0 1

namespace OrderedField

variable {F : Type u} [OrderedField F]

theorem lt_asymm {a b : F} (h : lt a b) : ¬ lt b a :=
  fun hba => lt_irrefl a (lt_trans a b a h hba)

theorem ne_of_lt {a b : F} (h : lt a b) : a ≠ b :=
  fun heq => lt_irrefl a (heq ▸ h)

theorem add_lt_add_right {a b : F} (c : F) (h : lt a b) : lt (a + c) (b + c) := by
  rw [CommRing.add_comm a c, CommRing.add_comm b c]
  exact add_lt_add_left a b c h

theorem sub_pos_iff {a b : F} : lt 0 (b - a) ↔ lt a b := by
  constructor
  · intro h
    have h1 := add_lt_add_right a h
    rw [CommRing.zero_add, CommRing.sub_eq_add_neg, CommRing.add_assoc,
        CommRing.neg_add_cancel, CommRing.add_zero] at h1
    exact h1
  · intro h
    have h1 := add_lt_add_right (-a) h
    rw [CommRing.add_neg_cancel, ← CommRing.sub_eq_add_neg] at h1
    exact h1

theorem neg_pos_iff {a : F} : lt 0 (-a) ↔ lt a 0 := by
  have h := sub_pos_iff (a := a) (b := (0 : F))
  rw [CommRing.sub_eq_add_neg, CommRing.zero_add] at h
  exact h

theorem neg_neg_pos {a : F} (h : lt 0 a) : lt (-a) 0 := by
  have h1 := neg_pos_iff (a := -a)
  rw [CommRing.neg_neg] at h1
  exact h1.mp h

theorem sub_neg_iff {a b : F} : lt (b - a) 0 ↔ lt b a := by
  rw [← neg_pos_iff]
  have hneg : -(b - a) = a - b := by
    rw [CommRing.sub_eq_add_neg, CommRing.neg_add, CommRing.neg_neg,
        CommRing.add_comm, ← CommRing.sub_eq_add_neg]
  rw [hneg]
  exact sub_pos_iff

theorem mul_neg_of_pos_of_neg {a b : F} (ha : lt 0 a) (hb : lt b 0) : lt (a * b) 0 := by
  rw [← neg_pos_iff, ← CommRing.mul_neg]
  exact mul_pos a (-b) ha (neg_pos_iff.mpr hb)

theorem mul_neg_of_neg_of_pos {a b : F} (ha : lt a 0) (hb : lt 0 b) : lt (a * b) 0 := by
  rw [CommRing.mul_comm]
  exact mul_neg_of_pos_of_neg hb ha

theorem mul_pos_of_neg_of_neg {a b : F} (ha : lt a 0) (hb : lt b 0) : lt 0 (a * b) := by
  have h : (-a) * (-b) = a * b := by
    rw [CommRing.neg_mul, CommRing.mul_neg, CommRing.neg_neg]
  rw [← h]
  exact mul_pos (-a) (-b) (neg_pos_iff.mpr ha) (neg_pos_iff.mpr hb)

theorem inv_pos {a : F} (ha : lt 0 a) : lt 0 (inv a) := by
  rcases lt_trichotomy 0 (inv a) with hpos | hzero | hneg
  · exact hpos
  · exfalso
    have h1 := mul_inv_cancel a (ne_of_lt ha).symm
    rw [← hzero, CommRing.mul_zero] at h1
    exact one_ne_zero h1.symm
  · exfalso
    have h1 := mul_neg_of_pos_of_neg ha hneg
    rw [mul_inv_cancel a (ne_of_lt ha).symm] at h1
    exact lt_asymm zero_lt_one h1

theorem inv_neg {a : F} (ha : lt a 0) : lt (inv a) 0 := by
  rcases lt_trichotomy (inv a) 0 with hneg | hzero | hpos
  · exact hneg
  · exfalso
    have h1 := mul_inv_cancel a (ne_of_lt ha)
    rw [hzero, CommRing.mul_zero] at h1
    exact one_ne_zero h1.symm
  · exfalso
    have h1 := mul_neg_of_neg_of_pos ha hpos
    rw [mul_inv_cancel a (ne_of_lt ha)] at h1
    exact lt_asymm zero_lt_one h1

theorem mul_ne_zero {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro hab
  have h := congrArg (· * inv b) hab
  rw [CommRing.mul_assoc, mul_inv_cancel b hb, CommRing.mul_one, CommRing.zero_mul] at h
  exact ha h

theorem inv_mul_cancel {a : F} (ha : a ≠ 0) : inv a * a = 1 := by
  rw [CommRing.mul_comm, mul_inv_cancel a ha]

end OrderedField

/-! ## 2. Minimal Abelian Groups for Homological Algebra & Inverse Towers -/

/-- Minimal abelian group structure (type-parametric, zero Mathlib). -/
structure AbGrp (A : Type u) where
  zero : A
  add : A → A → A
  neg : A → A
  add_comm : ∀ a b, add a b = add b a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero

namespace AbGrp

variable {A : Type u} (ab : AbGrp A)

theorem add_zero (a : A) : ab.add a ab.zero = a := by
  rw [ab.add_comm]; exact ab.zero_add a

theorem neg_add (a : A) : ab.add (ab.neg a) a = ab.zero := by
  rw [ab.add_comm]; exact ab.add_neg a

theorem neg_zero : ab.neg ab.zero = ab.zero := by
  calc ab.neg ab.zero = ab.add ab.zero (ab.neg ab.zero) := (ab.zero_add _).symm
    _ = ab.zero := ab.add_neg _

theorem neg_neg (a : A) : ab.neg (ab.neg a) = a := by
  calc ab.neg (ab.neg a)
      = ab.add ab.zero (ab.neg (ab.neg a)) := (ab.zero_add _).symm
    _ = ab.add (ab.add a (ab.neg a)) (ab.neg (ab.neg a)) := by rw [ab.add_neg]
    _ = ab.add a (ab.add (ab.neg a) (ab.neg (ab.neg a))) := ab.add_assoc _ _ _
    _ = ab.add a ab.zero := by rw [ab.add_neg]
    _ = a := ab.add_zero _

theorem neg_add_distrib (a b : A) : ab.neg (ab.add a b) = ab.add (ab.neg a) (ab.neg b) := by
  have h : ab.add (ab.add a b) (ab.add (ab.neg a) (ab.neg b)) = ab.zero := by
    rw [ab.add_assoc, ← ab.add_assoc b (ab.neg a) (ab.neg b), ab.add_comm b (ab.neg a),
        ab.add_assoc (ab.neg a) b (ab.neg b), ab.add_neg, ab.add_zero, ab.add_neg]
  calc ab.neg (ab.add a b)
      = ab.add (ab.neg (ab.add a b)) ab.zero := (ab.add_zero _).symm
    _ = ab.add (ab.neg (ab.add a b)) (ab.add (ab.add a b) (ab.add (ab.neg a) (ab.neg b))) := by rw [h]
    _ = ab.add (ab.add (ab.neg (ab.add a b)) (ab.add a b)) (ab.add (ab.neg a) (ab.neg b)) := (ab.add_assoc _ _ _).symm
    _ = ab.add ab.zero (ab.add (ab.neg a) (ab.neg b)) := by rw [ab.neg_add]
    _ = ab.add (ab.neg a) (ab.neg b) := ab.zero_add _

def sub (a b : A) : A := ab.add a (ab.neg b)

theorem sub_self (a : A) : ab.sub a a = ab.zero := ab.add_neg a

theorem sub_zero (a : A) : ab.sub a ab.zero = a := by
  unfold sub; rw [ab.neg_zero, ab.add_zero]

theorem add_sub_cancel (a b : A) : ab.add (ab.sub a b) b = a := by
  unfold sub
  rw [ab.add_assoc, ab.neg_add, ab.add_zero]

theorem eq_of_sub_eq_zero {a b : A} (h : ab.sub a b = ab.zero) : a = b := by
  calc a = ab.add (ab.sub a b) b := (ab.add_sub_cancel a b).symm
    _ = ab.add ab.zero b := by rw [h]
    _ = b := ab.zero_add b

end AbGrp

/-- Additive homomorphism between `AbGrp`s. -/
structure AbHom {A : Type u} {B : Type v} (abA : AbGrp A) (abB : AbGrp B) where
  toFun : A → B
  map_add : ∀ x y : A, toFun (abA.add x y) = abB.add (toFun x) (toFun y)

namespace AbHom

theorem map_zero {A : Type u} {B : Type v} {abA : AbGrp A} {abB : AbGrp B}
    (f : AbHom abA abB) : f.toFun abA.zero = abB.zero := by
  have h := f.map_add abA.zero abA.zero
  rw [abA.zero_add] at h
  calc f.toFun abA.zero
      = abB.add (f.toFun abA.zero) abB.zero := (abB.add_zero _).symm
    _ = abB.add (f.toFun abA.zero) (abB.add (f.toFun abA.zero) (abB.neg (f.toFun abA.zero))) := by rw [abB.add_neg]
    _ = abB.add (abB.add (f.toFun abA.zero) (f.toFun abA.zero)) (abB.neg (f.toFun abA.zero)) := (abB.add_assoc _ _ _).symm
    _ = abB.add (f.toFun abA.zero) (abB.neg (f.toFun abA.zero)) := by rw [← h]
    _ = abB.zero := abB.add_neg _

theorem map_neg {A : Type u} {B : Type v} {abA : AbGrp A} {abB : AbGrp B}
    (f : AbHom abA abB) (x : A) : f.toFun (abA.neg x) = abB.neg (f.toFun x) := by
  have h : abB.add (f.toFun x) (f.toFun (abA.neg x)) = abB.zero := by
    rw [← f.map_add, abA.add_neg, f.map_zero]
  calc f.toFun (abA.neg x)
      = abB.add abB.zero (f.toFun (abA.neg x)) := (abB.zero_add _).symm
    _ = abB.add (abB.add (abB.neg (f.toFun x)) (f.toFun x)) (f.toFun (abA.neg x)) := by rw [abB.neg_add]
    _ = abB.add (abB.neg (f.toFun x)) (abB.add (f.toFun x) (f.toFun (abA.neg x))) := abB.add_assoc _ _ _
    _ = abB.neg (f.toFun x) := by rw [h, abB.add_zero]

theorem map_sub {A : Type u} {B : Type v} {abA : AbGrp A} {abB : AbGrp B}
    (f : AbHom abA abB) (x y : A) : f.toFun (abA.sub x y) = abB.sub (f.toFun x) (f.toFun y) := by
  unfold AbGrp.sub
  rw [f.map_add, f.map_neg]

def id {A : Type u} (ab : AbGrp A) : AbHom ab ab where
  toFun := fun x => x
  map_add := fun _ _ => rfl

def comp {A : Type u} {B : Type v} {C : Type w}
    {abA : AbGrp A} {abB : AbGrp B} {abC : AbGrp C}
    (g : AbHom abB abC) (f : AbHom abA abB) : AbHom abA abC where
  toFun := fun x => g.toFun (f.toFun x)
  map_add := fun x y => by rw [f.map_add, g.map_add]

end AbHom

def abInt : AbGrp Int where
  zero := 0
  add := (· + ·)
  neg := (- ·)
  add_comm := Int.add_comm
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_neg := Int.add_right_neg

def IsInjective {A : Type u} {B : Type v} (f : A → B) : Prop :=
  ∀ x y : A, f x = f y → x = y

def IsSurjective {A : Type u} {B : Type v} (f : A → B) : Prop :=
  ∀ y : B, ∃ x : A, f x = y

def IsBijective {A : Type u} {B : Type v} (f : A → B) : Prop :=
  IsInjective f ∧ IsSurjective f

/-! ## 3. Finite Sums over `Fin n` -/

def finSum {R : Type u} [CommRing R] : {n : Nat} → (Fin n → R) → R
  | 0, _ => 0
  | _ + 1, f => f 0 + finSum (fun i => f i.succ)

theorem finSum_zero {R : Type u} [CommRing R] {n : Nat} :
    finSum (n := n) (fun _ => (0 : R)) = 0 := by
  induction n with
  | zero => rfl
  | succ m ih => simp only [finSum, CommRing.zero_add]; exact ih

theorem finSum_congr {R : Type u} [CommRing R] {n : Nat} {f g : Fin n → R}
    (h : ∀ i, f i = g i) : finSum f = finSum g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [finSum]
    rw [h 0, ih (fun i => h i.succ)]

theorem finSum_add {R : Type u} [CommRing R] {n : Nat} (f g : Fin n → R) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  induction n with
  | zero => exact (CommRing.zero_add 0).symm
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun i => f i.succ) (fun i => g i.succ)]
    calc (f 0 + g 0) + (finSum (fun i => f i.succ) + finSum (fun i => g i.succ))
        = f 0 + (g 0 + (finSum (fun i => f i.succ) + finSum (fun i => g i.succ))) := CommRing.add_assoc _ _ _
      _ = f 0 + ((g 0 + finSum (fun i => f i.succ)) + finSum (fun i => g i.succ)) := by
            rw [← CommRing.add_assoc (g 0)]
      _ = f 0 + ((finSum (fun i => f i.succ) + g 0) + finSum (fun i => g i.succ)) := by
            rw [CommRing.add_comm (g 0)]
      _ = f 0 + (finSum (fun i => f i.succ) + (g 0 + finSum (fun i => g i.succ))) := by
            rw [CommRing.add_assoc (finSum (fun i => f i.succ))]
      _ = (f 0 + finSum (fun i => f i.succ)) + (g 0 + finSum (fun i => g i.succ)) := (CommRing.add_assoc _ _ _).symm

theorem finSum_mul_left {R : Type u} [CommRing R] {n : Nat} (c : R) (f : Fin n → R) :
    finSum (fun i => c * f i) = c * finSum f := by
  induction n with
  | zero => exact (CommRing.mul_zero c).symm
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun i => f i.succ), ← CommRing.left_distrib]

theorem finSum_mul_right {R : Type u} [CommRing R] {n : Nat} (f : Fin n → R) (c : R) :
    finSum (fun i => f i * c) = finSum f * c := by
  induction n with
  | zero => exact (CommRing.zero_mul c).symm
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun i => f i.succ), ← CommRing.right_distrib]

theorem finSum_swap {R : Type u} [CommRing R] {m n : Nat} (f : Fin m → Fin n → R) :
    finSum (fun i => finSum (fun j => f i j)) = finSum (fun j => finSum (fun i => f i j)) := by
  induction m with
  | zero =>
    change (0 : R) = finSum (fun _ => (0 : R))
    exact finSum_zero.symm
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i j => f i.succ j), ← finSum_add]

theorem finSum_ite_eq {R : Type u} [CommRing R] {n : Nat} (k : Fin n) (f : Fin n → R) :
    finSum (fun i => if i = k then f i else 0) = f k := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ m ih =>
    simp only [finSum]
    by_cases h0 : (0 : Fin (m + 1)) = k
    · subst h0
      simp only [↓reduceIte]
      have hrest : finSum (fun i : Fin m => if i.succ = (0 : Fin (m + 1)) then f i.succ else (0 : R)) = 0 := by
        rw [finSum_congr (g := fun _ => 0)]
        · exact finSum_zero
        · intro i
          have hne : i.succ ≠ (0 : Fin (m + 1)) := fun h =>
            Nat.succ_ne_zero i.val (congrArg Fin.val h)
          simp [hne]
      rw [hrest, CommRing.add_zero]
    · simp only [h0, ↓reduceIte, CommRing.zero_add]
      have hpos : 0 < k.val := by
        cases hk : k.val with
        | zero => exact absurd (Fin.ext hk.symm) h0
        | succ _ => exact Nat.succ_pos _
      let k' : Fin m := ⟨k.val - 1, by have := k.isLt; omega⟩
      have hk' : k'.succ = k := Fin.ext (by dsimp [k', Fin.succ]; omega)
      rw [finSum_congr (g := fun i : Fin m => if i = k' then f i.succ else 0)]
      · rw [ih k' (fun i => f i.succ), hk']
      · intro i
        by_cases hi : i = k'
        · subst hi; simp [hk']
        · have hne : i.succ ≠ k := by
            intro heq
            apply hi
            apply Fin.ext
            have h1 := congrArg Fin.val heq
            dsimp [Fin.succ, k'] at h1 ⊢
            omega
          simp [hi, hne]

/-! ## 4. General Simple Graphs (Finite and Infinite) & Vicinal Preorder -/

/-- Simple undirected graph on an arbitrary vertex type `V` (finite or infinite). -/
structure SimpleGraph (V : Type u) where
  adj : V → V → Prop
  symm : ∀ {u v}, adj u v → adj v u
  loopless : ∀ v, ¬ adj v v

/-- The vicinal preorder `w ≼_G u ⇔ N_G(w) ⊆ N_G[u]`. -/
def VicinalLe {V : Type u} (G : SimpleGraph V) (w u : V) : Prop :=
  ∀ x : V, G.adj w x → x = u ∨ G.adj u x

theorem vicinalLe_refl {V : Type u} (G : SimpleGraph V) (v : V) : VicinalLe G v v :=
  fun _ h => Or.inr h

theorem vicinalLe_trans {V : Type u} (G : SimpleGraph V) {w u z : V}
    (h1 : VicinalLe G w u) (h2 : VicinalLe G u z) : VicinalLe G w z := by
  intro x hwx
  rcases h1 x hwx with rfl | hux
  · rcases h2 w (G.symm hwx) with rfl | hzw
    · exact Or.inr hwx
    · rcases h1 z (G.symm hzw) with rfl | huz
      · exact Or.inl rfl
      · exact Or.inr (G.symm huz)
  · exact h2 x hux

/-- A graph `G` is triangle-free if no three vertices are pairwise adjacent. -/
def IsTriangleFree {V : Type u} (G : SimpleGraph V) : Prop :=
  ∀ a b c : V, G.adj a b → G.adj b c → ¬ G.adj a c

/-- The vicinal preorder is an antichain iff `w ≼_G u` forces `w = u`. -/
def IsVicinalAntichain {V : Type u} (G : SimpleGraph V) : Prop :=
  ∀ w u : V, VicinalLe G w u → w = u

/-- A subset `S : V → Prop` is an independent set of `G`. -/
def IsIndepSet {V : Type u} (G : SimpleGraph V) (S : V → Prop) : Prop :=
  ∀ u v : V, S u → S v → ¬ G.adj u v

/-- A proper 2-coloring (bipartition) of `G`. -/
def IsProperTwoColoring {V : Type u} (G : SimpleGraph V) (c : V → Bool) : Prop :=
  ∀ u v : V, G.adj u v → c u ≠ c v

/-- An induced-subgraph embedding `ι : H ↪_ind G` with an explicit decidable retraction target. -/
structure InducedEmbedding {V₁ : Type u} {V₂ : Type v}
    (H : SimpleGraph V₁) (G : SimpleGraph V₂) where
  toFun : V₁ → V₂
  inj : IsInjective toFun
  map_adj_iff : ∀ u v : V₁, G.adj (toFun u) (toFun v) ↔ H.adj u v
  retract : V₂ → Option V₁
  retract_toFun : ∀ u : V₁, retract (toFun u) = some u
  toFun_of_retract : ∀ {x : V₂} {u : V₁}, retract x = some u → toFun u = x

/-- A graph contains an induced `C_4` (hence is non-threshold). -/
def HasInducedC4 {V : Type u} (G : SimpleGraph V) : Prop :=
  ∃ a b c d : V,
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    G.adj a b ∧ G.adj b c ∧ G.adj c d ∧ G.adj d a ∧
    ¬ G.adj a c ∧ ¬ G.adj b d

/-- A graph contains an induced `2K_2` (hence is non-threshold). -/
def HasInduced2K2 {V : Type u} (G : SimpleGraph V) : Prop :=
  ∃ a b c d : V,
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    G.adj a b ∧ G.adj c d ∧
    ¬ G.adj a c ∧ ¬ G.adj a d ∧ ¬ G.adj b c ∧ ¬ G.adj b d

end InfiniteLadders
