/-!
# Foundations for Paper 3: Fields, Graph Complement Duality, Disjunctive Vicinal Relation,
# and Graded 2-Step Rigidity Counting

Zero-dependency Lean 4.36.0 formalization.
Separates abstract field typeclasses:
- `CommField K`: arbitrary characteristic (including char 2 and char 3)
- `CharTwo K`: fields of characteristic 2 (`1 + 1 = 0`)
- `CharThree K`: fields of characteristic 3 (`1 + 1 + 1 = 0`)
-/

namespace GraphDeformations

universe u

/-- Commutative field of arbitrary characteristic (including char 2 and char 3). -/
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

/-- Commutative field of characteristic 2 (`1 + 1 = 0`). -/
class CharTwo (K : Type u) extends CommField K where
  two_eq_zero : (1 : K) + 1 = 0

/-- Commutative field of characteristic 3 (`1 + 1 + 1 = 0`). -/
class CharThree (K : Type u) extends CommField K where
  three_eq_zero : (1 : K) + 1 + 1 = 0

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

theorem neg_one_mul (a : K) : (-1 : K) * a = -a := by
  rw [neg_mul, one_mul]

theorem sub_self (a : K) : a - a = 0 := by
  rw [sub_eq_add_neg, add_neg_cancel]

theorem sub_zero (a : K) : a - 0 = a := by
  rw [sub_eq_add_neg, neg_zero, add_zero]

theorem zero_sub (a : K) : 0 - a = -a := by
  rw [sub_eq_add_neg, zero_add]

theorem neg_sub (a b : K) : -(a - b) = b - a := by
  rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, add_comm]

theorem add_add_add_comm (a b c d : K) : (a + b) + (c + d) = (a + c) + (b + d) := by
  calc (a + b) + (c + d)
      = a + (b + (c + d)) := add_assoc _ _ _
    _ = a + ((b + c) + d) := by rw [← add_assoc b]
    _ = a + ((c + b) + d) := by rw [add_comm b c]
    _ = a + (c + (b + d)) := by rw [add_assoc c]
    _ = (a + c) + (b + d) := by rw [← add_assoc]

theorem mul_sub (a b c : K) : a * (b - c) = a * b - a * c := by
  rw [sub_eq_add_neg, sub_eq_add_neg, left_distrib, mul_neg]

theorem sub_mul (a b c : K) : (a - b) * c = a * c - b * c := by
  rw [sub_eq_add_neg, sub_eq_add_neg, right_distrib, neg_mul]

theorem mul_ne_zero {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro hab
  have h1 : (a * b) * (inv b * inv a) = 0 := by rw [hab, zero_mul]
  have h2 : (a * b) * (inv b * inv a) = 1 := by
    calc (a * b) * (inv b * inv a)
        = a * (b * (inv b * inv a)) := mul_assoc _ _ _
      _ = a * ((b * inv b) * inv a) := by rw [← mul_assoc b]
      _ = a * (1 * inv a) := by rw [mul_inv_cancel b hb]
      _ = a * inv a := by rw [one_mul]
      _ = 1 := mul_inv_cancel a ha
  exact one_ne_zero (h2.symm.trans h1)

def pow (a : K) : Nat → K
  | 0 => 1
  | r + 1 => a * pow a r

theorem pow_ne_zero {a : K} (ha : a ≠ 0) : ∀ r : Nat, pow a r ≠ 0
  | 0 => one_ne_zero
  | r + 1 => mul_ne_zero ha (pow_ne_zero ha r)

end CommField

namespace CharTwo

variable {K : Type u} [CharTwo K]

theorem add_self (a : K) : a + a = 0 := by
  calc a + a = (1 : K) * a + 1 * a := by rw [CommField.one_mul]
    _ = (1 + 1) * a := (CommField.right_distrib 1 1 a).symm
    _ = 0 * a := by rw [two_eq_zero]
    _ = 0 := CommField.zero_mul a

theorem neg_eq_self (a : K) : -a = a :=
  CommField.neg_eq_of_add_eq_zero (add_self a)

theorem sub_eq_add (a b : K) : a - b = a + b := by
  rw [CommField.sub_eq_add_neg, neg_eq_self]

end CharTwo

/-! ### Finite sums over `Fin n` -/

section FinSum

variable {K : Type u} [CommField K]

def finSum : {n : Nat} → (Fin n → K) → K
  | 0, _ => 0
  | _ + 1, f => f 0 + finSum (fun i => f i.succ)

theorem finSum_zero : {n : Nat} → finSum (fun _ : Fin n => (0 : K)) = 0
  | 0 => rfl
  | n + 1 => by
    simp only [finSum]
    rw [finSum_zero (n := n), CommField.zero_add]

theorem finSum_congr : {n : Nat} → {f g : Fin n → K} → (∀ i, f i = g i) →
    finSum f = finSum g
  | 0, _, _, _ => rfl
  | _ + 1, f, g, h => by
    simp only [finSum]
    rw [h 0, finSum_congr (fun i => h i.succ)]

theorem finSum_add : {n : Nat} → (f g : Fin n → K) →
    finSum (fun i => f i + g i) = finSum f + finSum g
  | 0, _, _ => (CommField.zero_add 0).symm
  | _ + 1, f, g => by
    simp only [finSum]
    rw [finSum_add (fun i => f i.succ) (fun i => g i.succ)]
    exact CommField.add_add_add_comm _ _ _ _

theorem finSum_neg : {n : Nat} → (f : Fin n → K) →
    finSum (fun i => -(f i)) = -(finSum f)
  | 0, _ => CommField.neg_zero.symm
  | _ + 1, f => by
    simp only [finSum]
    rw [finSum_neg (fun i => f i.succ), CommField.neg_add]

theorem finSum_sub {n : Nat} (f g : Fin n → K) :
    finSum (fun i => f i - g i) = finSum f - finSum g := by
  rw [CommField.sub_eq_add_neg, ← finSum_neg, ← finSum_add]
  apply finSum_congr; intro i; exact CommField.sub_eq_add_neg _ _

theorem finSum_mul_left : {n : Nat} → (c : K) → (f : Fin n → K) →
    finSum (fun i => c * f i) = c * finSum f
  | 0, c, _ => (CommField.mul_zero c).symm
  | _ + 1, c, f => by
    simp only [finSum]
    rw [finSum_mul_left c (fun i => f i.succ), CommField.left_distrib]

theorem finSum_mul_right : {n : Nat} → (f : Fin n → K) → (c : K) →
    finSum (fun i => f i * c) = finSum f * c
  | 0, _, c => (CommField.zero_mul c).symm
  | _ + 1, f, c => by
    simp only [finSum]
    rw [finSum_mul_right (fun i => f i.succ) c, CommField.right_distrib]

theorem finSum_swap : {m n : Nat} → (f : Fin m → Fin n → K) →
    finSum (fun i => finSum (fun j => f i j)) = finSum (fun j => finSum (fun i => f i j))
  | 0, n, _ => by
    simp only [finSum]
    exact (finSum_zero (n := n)).symm
  | m + 1, n, f => by
    simp only [finSum]
    rw [finSum_swap (m := m) (n := n) (fun i j => f i.succ j)]
    rw [← finSum_add]

def kronecker {n : Nat} (i j : Fin n) : K :=
  if i = j then 1 else 0

theorem finSum_ite_eq : {n : Nat} → (j : Fin n) → (f : Fin n → K) →
    finSum (fun i => if i = j then f i else 0) = f j
  | 0, j, _ => Fin.elim0 j
  | n + 1, j, f => by
    cases j using Fin.cases with
    | zero =>
      simp only [finSum, ↓reduceIte]
      have h0 : finSum (fun i : Fin n => if i.succ = (0 : Fin (n + 1)) then f i.succ else 0) = 0 := by
        have hcongr : ∀ i : Fin n, (if i.succ = (0 : Fin (n + 1)) then f i.succ else (0 : K)) = 0 := by
          intro i
          have hne : i.succ ≠ (0 : Fin (n + 1)) := Fin.succ_ne_zero i
          simp only [hne, ↓reduceIte]
        rw [finSum_congr hcongr, finSum_zero]
      rw [h0, CommField.add_zero]
    | succ j' =>
      simp only [finSum]
      have hne0 : (0 : Fin (n + 1)) ≠ j'.succ := (Fin.succ_ne_zero j').symm
      simp only [hne0, ↓reduceIte, CommField.zero_add]
      have hcongr : ∀ i : Fin n,
          (if i.succ = j'.succ then f i.succ else (0 : K)) =
          (if i = j' then f i.succ else 0) := by
        intro i
        by_cases hij : i = j'
        · subst hij; simp only [↓reduceIte]
        · have hne : i.succ ≠ j'.succ := fun h => hij (Fin.succ_inj.mp h)
          simp only [hij, hne, ↓reduceIte]
      rw [finSum_congr hcongr]
      exact finSum_ite_eq j' (fun i => f i.succ)

theorem finSum_ite_eq' {n : Nat} (j : Fin n) (f : Fin n → K) :
    finSum (fun i => if j = i then f i else 0) = f j := by
  have hcongr : ∀ i : Fin n, (if j = i then f i else (0 : K)) = (if i = j then f i else 0) := by
    intro i
    by_cases h : i = j
    · subst h; simp only [↓reduceIte]
    · have h' : j ≠ i := fun heq => h heq.symm
      simp only [h, h', ↓reduceIte]
  rw [finSum_congr hcongr]
  exact finSum_ite_eq j f

theorem finSum_kronecker_mul {n : Nat} (j : Fin n) (f : Fin n → K) :
    finSum (fun i => kronecker i j * f i) = f j := by
  have hcongr : ∀ i : Fin n, kronecker i j * f i = if i = j then f i else 0 := by
    intro i; unfold kronecker
    by_cases h : i = j
    · simp only [h, ↓reduceIte, CommField.one_mul]
    · simp only [h, ↓reduceIte, CommField.zero_mul]
  rw [finSum_congr hcongr]
  exact finSum_ite_eq j f

theorem finSum_mul_kronecker {n : Nat} (j : Fin n) (f : Fin n → K) :
    finSum (fun i => f i * kronecker i j) = f j := by
  have hcongr : ∀ i : Fin n, f i * kronecker i j = kronecker i j * f i :=
    fun i => CommField.mul_comm _ _
  rw [finSum_congr hcongr]
  exact finSum_kronecker_mul j f

theorem finSum_kronecker_mul' {n : Nat} (j : Fin n) (f : Fin n → K) :
    finSum (fun i => kronecker j i * f i) = f j := by
  have hcongr : ∀ i : Fin n, kronecker j i * f i = if j = i then f i else 0 := by
    intro i; unfold kronecker
    by_cases h : j = i
    · simp only [h, ↓reduceIte, CommField.one_mul]
    · simp only [h, ↓reduceIte, CommField.zero_mul]
  rw [finSum_congr hcongr]
  exact finSum_ite_eq' j f

end FinSum

/-! ### Finite Simple Graphs, Complement Duality, Disjunctive Vicinal Relation, & Counts -/

/-- A finite simple undirected graph on vertex set `Fin n`. -/
structure SimpleGraph (n : Nat) where
  adj : Fin n → Fin n → Prop
  symm : ∀ {u v}, adj u v → adj v u
  loopless : ∀ u, ¬ adj u u
  decAdj : DecidableRel adj

attribute [instance] SimpleGraph.decAdj

namespace SimpleGraph

variable {n : Nat} (G : SimpleGraph n)

theorem ne_of_adj {u v : Fin n} (h : G.adj u v) : u ≠ v := by
  intro heq; subst heq; exact G.loopless u h

/-- Graph complement `Ḡ`: `u` and `v` are adjacent iff `u ≠ v` and not adjacent in `G`. -/
def compl : SimpleGraph n where
  adj u v := u ≠ v ∧ ¬ G.adj u v
  symm h := ⟨h.1.symm, fun hadj => h.2 (G.symm hadj)⟩
  loopless _ h := h.1 rfl
  decAdj _ _ := inferInstance

theorem compl_compl_adj (u v : Fin n) : G.compl.compl.adj u v ↔ G.adj u v := by
  constructor
  · intro ⟨hne, hnot⟩
    by_cases h : G.adj u v
    · exact h
    · exact absurd ⟨hne, h⟩ hnot
  · intro h
    exact ⟨G.ne_of_adj h, fun ⟨_, hn⟩ => hn h⟩

def IsIsolated (u : Fin n) : Prop := ∀ v, ¬ G.adj u v

instance decIsIsolated (u : Fin n) : Decidable (G.IsIsolated u) := by
  unfold IsIsolated
  infer_instance

/-- Vicinal preorder: `w ⪯_G u ↔ N_G(w) ⊆ N_G[u]`. -/
def VicinalLe (w u : Fin n) : Prop :=
  ∀ x : Fin n, G.adj w x → G.adj u x ∨ x = u

theorem vicinalLe_refl (u : Fin n) : G.VicinalLe u u := by
  intro x hx; exact Or.inl hx

theorem vicinalLe_trans {x y z : Fin n}
    (hxy : G.VicinalLe x y) (hyz : G.VicinalLe y z) : G.VicinalLe x z := by
  intro v hxv
  rcases hxy v hxv with hyv | hvy
  · exact hyz v hyv
  · subst hvy
    have hyx : G.adj v x := G.symm hxv
    rcases hyz x hyx with hzx | hxz_eq
    · have hxz : G.adj x z := G.symm hzx
      rcases hxy z hxz with hvz | hzv
      · exact Or.inl (G.symm hvz)
      · exact Or.inr hzv.symm
    · exact Or.inl (hxz_eq ▸ hxv)

/-- **Complement Duality of the Vicinal Preorder:** `(V, ⪯_{Ḡ}) = (V, ⪯_G)^op`. -/
theorem vicinalLe_compl_iff (u w : Fin n) :
    G.compl.VicinalLe u w ↔ G.VicinalLe w u := by
  constructor
  · intro h x hwx
    by_cases hxu : x = u
    · exact Or.inr hxu
    · by_cases hux : G.adj u x
      · exact Or.inl hux
      · have hcu : G.compl.adj u x := ⟨fun heq => hxu heq.symm, hux⟩
        rcases h x hcu with ⟨_, hnotwx⟩ | rfl
        · exact absurd hwx hnotwx
        · exact absurd hwx (G.loopless x)
  · intro h x ⟨hux_ne, hnot_ux⟩
    by_cases hxw : x = w
    · exact Or.inr hxw
    · refine Or.inl ⟨fun heq => hxw heq.symm, ?_⟩
      intro hwx
      rcases h x hwx with hux | hxu
      · exact hnot_ux hux
      · exact hux_ne hxu.symm

def IsVicinalAntichain : Prop := ∀ w u : Fin n, G.VicinalLe w u → w = u

theorem isVicinalAntichain_compl_iff :
    G.compl.IsVicinalAntichain ↔ G.IsVicinalAntichain := by
  constructor
  · intro h w u hwu
    exact (h u w ((G.vicinalLe_compl_iff u w).mpr hwu)).symm
  · intro h u w huw
    exact (h w u ((G.vicinalLe_compl_iff u w).mp huw)).symm

def IsVicinalTotal : Prop := ∀ u v : Fin n, G.VicinalLe u v ∨ G.VicinalLe v u

theorem isVicinalTotal_compl_iff :
    G.compl.IsVicinalTotal ↔ G.IsVicinalTotal := by
  constructor
  · intro h u v
    rcases h u v with huv | hvu
    · exact Or.inr ((G.vicinalLe_compl_iff u v).mp huv)
    · exact Or.inl ((G.vicinalLe_compl_iff v u).mp hvu)
  · intro h u v
    rcases h u v with huv | hvu
    · exact Or.inr ((G.vicinalLe_compl_iff v u).mpr huv)
    · exact Or.inl ((G.vicinalLe_compl_iff u v).mpr hvu)

/-- Disjunctive vicinal relation on vertex pairs: `N_G(w) ⊆ N_G[b] ∪ N_G[c]`. -/
def DisjVicinalLe (w b c : Fin n) : Prop :=
  ∀ x : Fin n, G.adj w x → G.adj b x ∨ x = b ∨ G.adj c x ∨ x = c

def IsOrderedTriangle (u v w : Fin n) : Prop :=
  u < v ∧ v < w ∧ G.adj u v ∧ G.adj v w ∧ G.adj u w

def IsIndepTriple (u v w : Fin n) : Prop :=
  u < v ∧ v < w ∧ ¬ G.adj u v ∧ ¬ G.adj v w ∧ ¬ G.adj u w

def IsIndepTripleFree : Prop :=
  ∀ u v w : Fin n, ¬ G.IsIndepTriple u v w

theorem isIndepTriple_compl_iff_orderedTriangle (u v w : Fin n) :
    G.compl.IsIndepTriple u v w ↔ G.IsOrderedTriangle u v w := by
  unfold IsIndepTriple IsOrderedTriangle
  constructor
  · intro ⟨h1, h2, hn1, hn2, hn3⟩
    have hne1 : u ≠ v := Fin.ne_of_lt h1
    have hne2 : v ≠ w := Fin.ne_of_lt h2
    have hne3 : u ≠ w := Fin.ne_of_lt (Nat.lt_trans h1 h2)
    refine ⟨h1, h2, ?_, ?_, ?_⟩
    · by_cases h : G.adj u v; exact h; exact absurd ⟨hne1, h⟩ hn1
    · by_cases h : G.adj v w; exact h; exact absurd ⟨hne2, h⟩ hn2
    · by_cases h : G.adj u w; exact h; exact absurd ⟨hne3, h⟩ hn3
  · intro ⟨h1, h2, ha1, ha2, ha3⟩
    exact ⟨h1, h2, fun ⟨_, hn⟩ => hn ha1, fun ⟨_, hn⟩ => hn ha2, fun ⟨_, hn⟩ => hn ha3⟩

inductive Reachable : Fin n → Fin n → Prop
  | refl (u : Fin n) : Reachable u u
  | step {u v w : Fin n} : G.adj u v → Reachable v w → Reachable u w

theorem reachable_trans {u v w : Fin n}
    (h1 : G.Reachable u v) (h2 : G.Reachable v w) : G.Reachable u w := by
  induction h1 with
  | refl _ => exact h2
  | step hadj _ ih => exact Reachable.step hadj (ih h2)

theorem reachable_symm {u v : Fin n} (h : G.Reachable u v) : G.Reachable v u := by
  induction h with
  | refl u => exact Reachable.refl u
  | step hadj _ ih => exact G.reachable_trans ih (Reachable.step (G.symm hadj) (Reachable.refl _))

def IsConnected : Prop := ∀ u v : Fin n, G.Reachable u v

/-! ### Natural-number finite sums & combinatorial counts for Graded 2-Step Rigidity -/

def natSum : {m : Nat} → (Fin m → Nat) → Nat
  | 0, _ => 0
  | _ + 1, f => f 0 + natSum (fun i => f i.succ)

theorem natSum_congr : {m : Nat} → {f g : Fin m → Nat} → (∀ i, f i = g i) →
    natSum f = natSum g
  | 0, _, _, _ => rfl
  | _ + 1, f, g, h => by
    simp only [natSum]; rw [h 0, natSum_congr (fun i => h i.succ)]

theorem natSum_add : {m : Nat} → (f g : Fin m → Nat) →
    natSum (fun i => f i + g i) = natSum f + natSum g
  | 0, _, _ => rfl
  | _ + 1, f, g => by
    simp only [natSum]
    rw [natSum_add (fun i => f i.succ) (fun i => g i.succ)]
    omega

theorem natSum_le_natSum : {m : Nat} → {f g : Fin m → Nat} → (∀ i, f i ≤ g i) →
    natSum f ≤ natSum g
  | 0, _, _, _ => Nat.le_refl 0
  | _ + 1, f, g, h => by
    simp only [natSum]
    have h1 := h 0
    have h2 := natSum_le_natSum (fun i => h i.succ)
    omega

theorem natSum_swap : {m k : Nat} → (f : Fin m → Fin k → Nat) →
    natSum (fun i => natSum (fun j => f i j)) = natSum (fun j => natSum (fun i => f i j))
  | 0, k, _ => by
    simp only [natSum]
    have h0 : ∀ m : Nat, natSum (fun _ : Fin m => 0) = 0 := by
      intro m; induction m with
      | zero => rfl
      | succ m' ih => simp only [natSum, Nat.zero_add]; exact ih
    exact (h0 k).symm
  | m + 1, k, f => by
    simp only [natSum]
    rw [natSum_swap (m := m) (k := k) (fun i j => f i.succ j), ← natSum_add]

theorem natSum_const : {m : Nat} → (c : Nat) → natSum (fun _ : Fin m => c) = m * c
  | 0, c => (Nat.zero_mul c).symm
  | m + 1, c => by
    simp only [natSum]
    rw [natSum_const (m := m) c, Nat.succ_mul]
    omega

theorem natSum_ite_eq_one : {m : Nat} → (j : Fin m) →
    natSum (fun i : Fin m => if i = j then 1 else 0) = 1
  | 0, j => Fin.elim0 j
  | m + 1, j => by
    cases j using Fin.cases with
    | zero =>
      simp only [natSum, ↓reduceIte]
      have h0 : natSum (fun i : Fin m => if i.succ = (0 : Fin (m + 1)) then 1 else 0) = 0 := by
        have hcongr : ∀ i : Fin m, (if i.succ = (0 : Fin (m + 1)) then 1 else 0) = 0 := by
          intro i; have hne := Fin.succ_ne_zero i; simp only [hne, ↓reduceIte]
        rw [natSum_congr hcongr, natSum_const, Nat.mul_zero]
      omega
    | succ j' =>
      simp only [natSum]
      have hne0 : (0 : Fin (m + 1)) ≠ j'.succ := (Fin.succ_ne_zero j').symm
      simp only [hne0, ↓reduceIte, Nat.zero_add]
      have hcongr : ∀ i : Fin m, (if i.succ = j'.succ then 1 else 0) = (if i = j' then 1 else 0) := by
        intro i
        by_cases hij : i = j'
        · subst hij; simp only [↓reduceIte]
        · have hne : i.succ ≠ j'.succ := fun h => hij (Fin.succ_inj.mp h)
          simp only [hij, hne, ↓reduceIte]
      rw [natSum_congr hcongr]
      exact natSum_ite_eq_one j'

theorem natSum_ge_of_witness : {m : Nat} → {f : Fin m → Nat} → (j : Fin m) →
    f j ≤ natSum f
  | 0, _, j => Fin.elim0 j
  | _ + 1, f, j => by
    cases j using Fin.cases with
    | zero => simp only [natSum]; omega
    | succ j' =>
      simp only [natSum]
      have ih := natSum_ge_of_witness (f := fun i => f i.succ) j'
      omega

theorem natSum_ge_two_witnesses : {m : Nat} → {f : Fin m → Nat} → {j₁ j₂ : Fin m} →
    j₁ ≠ j₂ → f j₁ + f j₂ ≤ natSum f
  | 0, _, j₁, _, _ => Fin.elim0 j₁
  | _ + 1, f, j₁, j₂, hne => by
    cases j₁ using Fin.cases with
    | zero =>
      cases j₂ using Fin.cases with
      | zero => exact absurd rfl hne
      | succ j₂' =>
        simp only [natSum]
        have h := natSum_ge_of_witness (f := fun i => f i.succ) j₂'
        omega
    | succ j₁' =>
      cases j₂ using Fin.cases with
      | zero =>
        simp only [natSum]
        have h := natSum_ge_of_witness (f := fun i => f i.succ) j₁'
        omega
      | succ j₂' =>
        simp only [natSum]
        have hne' : j₁' ≠ j₂' := fun h => hne (congrArg Fin.succ h)
        have ih := natSum_ge_two_witnesses (f := fun i => f i.succ) hne'
        omega

/-- Number of ordered pairs `(i, j)` with `i < j`, equal to `n*(n-1)/2`. -/
theorem natSum_lt_pairs : (n : Nat) →
    natSum (fun i : Fin n => natSum (fun j : Fin n => if i < j then 1 else 0)) = n * (n - 1) / 2
  | 0 => rfl
  | m + 1 => by
    simp only [natSum]
    have h0 : natSum (fun j : Fin m => if (0 : Fin (m + 1)) < j.succ then 1 else 0) = m := by
      have hcongr : ∀ j : Fin m, (if (0 : Fin (m + 1)) < j.succ then 1 else 0) = 1 := by
        intro j
        have hlt : (0 : Fin (m + 1)) < j.succ := Nat.zero_lt_succ j.val
        simp only [hlt, ↓reduceIte]
      rw [natSum_congr hcongr, natSum_const, Nat.mul_one]
    have hrest : natSum (fun i : Fin m =>
        (if i.succ < (0 : Fin (m + 1)) then 1 else 0) +
        natSum (fun j : Fin m => if i.succ < j.succ then 1 else 0)) = m * (m - 1) / 2 := by
      have hcongr : ∀ i : Fin m,
          (if i.succ < (0 : Fin (m + 1)) then 1 else 0) +
          natSum (fun j : Fin m => if i.succ < j.succ then 1 else 0) =
          natSum (fun j : Fin m => if i < j then 1 else 0) := by
        intro i
        have hnot : ¬ (i.succ < (0 : Fin (m + 1))) := Nat.not_lt_zero _
        simp only [hnot, ↓reduceIte, Nat.zero_add]
        apply natSum_congr; intro j
        by_cases h : i < j
        · have h' : i.succ < j.succ := Nat.succ_lt_succ h
          simp only [h, h', ↓reduceIte]
        · have h' : ¬ (i.succ < j.succ) := fun hs => h (Nat.lt_of_succ_lt_succ hs)
          simp only [h, h', ↓reduceIte]
      rw [natSum_congr hcongr]
      exact natSum_lt_pairs m
    have h00 : ¬ ((0 : Fin (m + 1)) < (0 : Fin (m + 1))) := Nat.lt_irrefl 0
    simp only [h00, ↓reduceIte, Nat.zero_add]
    rw [h0, hrest]
    have hmul : (m + 1) * m = 2 * m + m * (m - 1) := by
      cases m with
      | zero => rfl
      | succ k =>
        simp only [Nat.add_sub_cancel]
        have : (k + 2) * (k + 1) = 2 * (k + 1) + (k + 1) * k := by
          rw [Nat.add_mul, Nat.mul_comm (k + 1) k]; omega
        exact this
    simp only [Nat.add_sub_cancel]
    rw [hmul, Nat.add_comm (2 * m), Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
    omega

/-- Edge count `m(G)`. -/
def edgeCount : Nat :=
  natSum fun i : Fin n => natSum fun j : Fin n => if i < j ∧ G.adj i j then 1 else 0

/-- Decidability of `VicinalLe`. -/
instance decVicinalLe (w u : Fin n) : Decidable (G.VicinalLe w u) := by
  unfold VicinalLe
  infer_instance

/-- Size of the vicinal preorder `|⪯_G|`. -/
def vicinalCount : Nat :=
  natSum fun w : Fin n => natSum fun u : Fin n => if G.VicinalLe w u then 1 else 0

/-- Edge-count complement duality: `m(Ḡ) + m(G) = n(n-1)/2`. -/
theorem edgeCount_compl_add : G.compl.edgeCount + G.edgeCount = n * (n - 1) / 2 := by
  unfold edgeCount
  rw [← natSum_add]
  have hcongr : ∀ i : Fin n,
      (natSum fun j : Fin n => if i < j ∧ G.compl.adj i j then 1 else 0) +
      (natSum fun j : Fin n => if i < j ∧ G.adj i j then 1 else 0) =
      natSum fun j : Fin n => if i < j then 1 else 0 := by
    intro i
    rw [← natSum_add]
    apply natSum_congr; intro j
    by_cases hlt : i < j
    · have hne : i ≠ j := Fin.ne_of_lt hlt
      by_cases hadj : G.adj i j
      · have hnc : ¬ G.compl.adj i j := fun ⟨_, hn⟩ => hn hadj
        simp only [hlt, hadj, hnc, and_true, and_false, ↓reduceIte]
      · have hc : G.compl.adj i j := ⟨hne, hadj⟩
        simp only [hlt, hadj, hc, and_true, and_false, ↓reduceIte]
    · simp only [hlt, false_and, ↓reduceIte]
  rw [natSum_congr hcongr]
  exact natSum_lt_pairs n

theorem edgeCount_le_max : G.edgeCount ≤ n * (n - 1) / 2 := by
  have h := G.edgeCount_compl_add; omega

/-- Vicinal preorder size is complement-invariant: `|⪯_{Ḡ}| = |⪯_G|`. -/
theorem vicinalCount_compl : G.compl.vicinalCount = G.vicinalCount := by
  unfold vicinalCount
  rw [natSum_swap]
  apply natSum_congr; intro w
  apply natSum_congr; intro u
  have hiff := G.vicinalLe_compl_iff u w
  by_cases h : G.VicinalLe w u
  · have hc : G.compl.VicinalLe u w := hiff.mpr h
    simp only [h, hc, ↓reduceIte]
  · have hnc : ¬ G.compl.VicinalLe u w := fun hc => h (hiff.mp hc)
    simp only [h, hnc, ↓reduceIte]

theorem vicinalCount_ge_n : n ≤ G.vicinalCount := by
  unfold vicinalCount
  have hle : natSum (fun _ : Fin n => 1) ≤
      natSum (fun w : Fin n => natSum (fun u : Fin n => if G.VicinalLe w u then 1 else 0)) := by
    apply natSum_le_natSum; intro w
    have hw : (if G.VicinalLe w w then 1 else 0) ≤
        natSum (fun u : Fin n => if G.VicinalLe w u then 1 else 0) :=
      natSum_ge_of_witness (f := fun u => if G.VicinalLe w u then 1 else 0) w
    simp only [G.vicinalLe_refl w, ↓reduceIte] at hw
    exact hw
  rw [natSum_const, Nat.mul_one] at hle
  exact hle

theorem vicinalCount_le_sq : G.vicinalCount ≤ n * n := by
  unfold vicinalCount
  have hsq : natSum (fun _ : Fin n => natSum (fun _ : Fin n => 1)) = n * n := by
    have hcongr : ∀ _ : Fin n, natSum (fun _ : Fin n => 1) = n := by
      intro _; rw [natSum_const, Nat.mul_one]
    rw [natSum_congr hcongr, natSum_const]
  calc (natSum fun w : Fin n => natSum fun u : Fin n => if G.VicinalLe w u then 1 else 0)
      ≤ natSum (fun _ : Fin n => natSum (fun _ : Fin n => 1)) := by
        apply natSum_le_natSum; intro w; apply natSum_le_natSum; intro u; split <;> omega
    _ = n * n := hsq

theorem edgeCount_zero_iff : G.edgeCount = 0 ↔ ∀ u v : Fin n, ¬ G.adj u v := by
  constructor
  · intro h0 u v hadj
    have hne := G.ne_of_adj hadj
    by_cases hlt : u < v
    · have h1 : (if u < v ∧ G.adj u v then 1 else 0) ≤ G.edgeCount := by
        calc (if u < v ∧ G.adj u v then 1 else 0)
            ≤ natSum (fun j : Fin n => if u < j ∧ G.adj u j then 1 else 0) :=
              natSum_ge_of_witness (f := fun j => if u < j ∧ G.adj u j then 1 else 0) v
          _ ≤ G.edgeCount :=
              natSum_ge_of_witness (f := fun i => natSum (fun j => if i < j ∧ G.adj i j then 1 else 0)) u
      simp only [hlt, hadj, and_self, ↓reduceIte] at h1
      omega
    · have hgt : v < u := by
        have hne_val : u.val ≠ v.val := Fin.val_ne_of_ne hne
        have hnlt : ¬ (u.val < v.val) := hlt
        exact Nat.lt_of_le_of_ne (Nat.le_of_not_lt hnlt) hne_val.symm
      have hadj' := G.symm hadj
      have h1 : (if v < u ∧ G.adj v u then 1 else 0) ≤ G.edgeCount := by
        calc (if v < u ∧ G.adj v u then 1 else 0)
            ≤ natSum (fun j : Fin n => if v < j ∧ G.adj v j then 1 else 0) :=
              natSum_ge_of_witness (f := fun j => if v < j ∧ G.adj v j then 1 else 0) u
          _ ≤ G.edgeCount :=
              natSum_ge_of_witness (f := fun i => natSum (fun j => if i < j ∧ G.adj i j then 1 else 0)) v
      simp only [hgt, hadj', and_self, ↓reduceIte] at h1
      omega
  · intro hno
    unfold edgeCount
    have hcongr : ∀ i : Fin n, (natSum fun j : Fin n => if i < j ∧ G.adj i j then 1 else 0) = 0 := by
      intro i
      have hc : ∀ j : Fin n, (if i < j ∧ G.adj i j then 1 else 0) = 0 := by
        intro j; simp only [hno i j, and_false, ↓reduceIte]
      rw [natSum_congr hc, natSum_const, Nat.mul_zero]
    rw [natSum_congr hcongr, natSum_const, Nat.mul_zero]

theorem edgeCount_max_iff : G.edgeCount = n * (n - 1) / 2 ↔ ∀ u v : Fin n, u ≠ v → G.adj u v := by
  have hsum := G.edgeCount_compl_add
  constructor
  · intro hmax u v hne
    have hc0 : G.compl.edgeCount = 0 := by omega
    have hnc := (G.compl.edgeCount_zero_iff.mp hc0) u v
    by_cases h : G.adj u v
    · exact h
    · exact absurd ⟨hne, h⟩ hnc
  · intro hall
    have hc0 : G.compl.edgeCount = 0 := by
      rw [G.compl.edgeCount_zero_iff]
      intro u v ⟨hne, hnot⟩
      exact hnot (hall u v hne)
    omega

/-- **Weight-0 Complement Duality (Dimension Formula):**
`m(Ḡ)(C(n,2) - m(Ḡ)) + |⪯_{Ḡ}| = m(G)(C(n,2) - m(G)) + |⪯_G|`. -/
theorem weightZero_dim_compl :
    G.compl.edgeCount * (n * (n - 1) / 2 - G.compl.edgeCount) + G.compl.vicinalCount =
    G.edgeCount * (n * (n - 1) / 2 - G.edgeCount) + G.vicinalCount := by
  have hsum := G.edgeCount_compl_add
  have h1 : n * (n - 1) / 2 - G.compl.edgeCount = G.edgeCount := by omega
  have h2 : n * (n - 1) / 2 - G.edgeCount = G.compl.edgeCount := by omega
  rw [h1, h2, Nat.mul_comm G.compl.edgeCount G.edgeCount, G.vicinalCount_compl]

/-- Every isolated vertex `w` satisfies `w ⪯_G u` for all `u`, contributing `n` to `|⪯_G|`. -/
theorem vicinalLe_of_isolated {w u : Fin n} (hw : G.IsIsolated w) : G.VicinalLe w u := by
  intro x hx; exact absurd hx (hw x)

/-- Count of vertices incident to at least one edge is at most `2 * m(G)`. -/
theorem sum_deg_eq_two_mul_edgeCount :
    natSum (fun u : Fin n => natSum (fun v : Fin n => if G.adj u v then 1 else 0)) =
    2 * G.edgeCount := by
  have hsplit : ∀ u v : Fin n,
      (if G.adj u v then 1 else 0) =
      (if u < v ∧ G.adj u v then 1 else 0) + (if v < u ∧ G.adj v u then 1 else 0) := by
    intro u v
    by_cases hadj : G.adj u v
    · have hne := G.ne_of_adj hadj
      have hadj' := G.symm hadj
      by_cases hlt : u < v
      · have hgt : ¬ (v < u) := Nat.not_lt.mpr (Nat.le_of_lt hlt)
        simp only [hadj, hadj', hlt, hgt, and_true, ↓reduceIte]
      · have hgt : v < u :=
          Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Fin.val_ne_of_ne hne).symm
        simp only [hadj, hadj', hlt, hgt, and_true, ↓reduceIte]
    · have hadj' : ¬ G.adj v u := fun h => hadj (G.symm h)
      simp only [hadj, hadj', and_false, ↓reduceIte]
  have h1 : natSum (fun u : Fin n => natSum (fun v : Fin n => if G.adj u v then 1 else 0)) =
      natSum (fun u : Fin n =>
        (natSum fun v : Fin n => if u < v ∧ G.adj u v then 1 else 0) +
        (natSum fun v : Fin n => if v < u ∧ G.adj v u then 1 else 0)) := by
    apply natSum_congr; intro u
    rw [← natSum_add]
    apply natSum_congr; intro v
    exact hsplit u v
  rw [h1, natSum_add]
  have hswap : natSum (fun u : Fin n => natSum (fun v : Fin n => if v < u ∧ G.adj v u then 1 else 0)) =
      G.edgeCount := by
    rw [natSum_swap]; rfl
  rw [hswap]; unfold edgeCount; omega

theorem two_mul_choose_two : ∀ m : Nat, 2 * (m * (m - 1) / 2) = m * (m - 1)
  | 0 => rfl
  | k + 1 => by
    have ih := two_mul_choose_two k
    simp only [Nat.add_sub_cancel]
    have hmul : (k + 1) * k = k * (k - 1) + 2 * k := by
      cases k with
      | zero => rfl
      | succ r =>
        simp only [Nat.add_sub_cancel]
        calc (r + 1 + 1) * (r + 1) = (r + 1) * (r + 1) + 1 * (r + 1) := Nat.add_mul (r + 1) 1 (r + 1)
          _ = (r + 1) * r + (r + 1) * 1 + 1 * (r + 1) := by rw [Nat.mul_add (r + 1) r 1]
          _ = (r + 1) * r + 2 * (r + 1) := by omega
    rw [hmul, Nat.add_mul_div_left _ _ (by decide : 0 < 2), Nat.mul_add, ih]

/-- If `n ≥ 5` and `G.edgeCount = 1`, then `m*(C(n,2) - m) + |⪯_G| > n^2`. -/
theorem weightZero_pos_of_edgeCount_one (hn : 5 ≤ n) (hm : G.edgeCount = 1) :
    n * n < G.edgeCount * (n * (n - 1) / 2 - G.edgeCount) + G.vicinalCount := by
  -- At most 2 vertices have degree ≥ 1, so at least n - 2 vertices are isolated,
  -- each contributing n to |⪯_G|, and the other 2 vertices contribute ≥ 1 each (actually 2 each!).
  -- In fact, sum of (if IsIsolated w then n else 1) ≤ |⪯_G|, and (n - 2)*n + 2 ≥ n^2 - 2n + 2.
  -- Meanwhile 1 * (C(n,2) - 1) = n(n-1)/2 - 1.
  -- Sum ≥ n^2 - 2n + 2 + n(n-1)/2 - 1 = n^2 + (n^2 - 5n + 2)/2 > n^2 for n ≥ 5!
  have hdeg_sum : natSum (fun u : Fin n => if ¬ G.IsIsolated u then 1 else 0) ≤ 2 := by
    have hle : natSum (fun u : Fin n => if ¬ G.IsIsolated u then 1 else 0) ≤
        natSum (fun u : Fin n => natSum (fun v : Fin n => if G.adj u v then 1 else 0)) := by
      apply natSum_le_natSum; intro u
      by_cases hiso : G.IsIsolated u
      · simp only [hiso, not_true_eq_false, ↓reduceIte]; omega
      · simp only [hiso, not_false_eq_true, ↓reduceIte]
        have hex : ∃ v : Fin n, G.adj u v := by
          apply Classical.byContradiction; intro hno
          exact hiso (fun v hv => hno ⟨v, hv⟩)
        rcases hex with ⟨v, hv⟩
        have h1 := natSum_ge_of_witness (f := fun x => if G.adj u x then 1 else 0) v
        simp only [hv, ↓reduceIte] at h1
        exact h1
    rw [G.sum_deg_eq_two_mul_edgeCount, hm] at hle
    exact hle
  -- Bound |⪯_G| + (n - 1) * (non-isolated count) ≥ n * n
  have hvic : n * n ≤ G.vicinalCount + (n - 1) * natSum (fun u : Fin n => if ¬ G.IsIsolated u then 1 else 0) := by
    have hrow : ∀ w : Fin n,
        n ≤ (natSum fun u : Fin n => if G.VicinalLe w u then 1 else 0) +
            (if ¬ G.IsIsolated w then n - 1 else 0) := by
      intro w
      by_cases hiso : G.IsIsolated w
      · simp only [hiso, not_true_eq_false, ↓reduceIte, Nat.add_zero]
        have hc : ∀ u : Fin n, (if G.VicinalLe w u then 1 else 0) = 1 := by
          intro u; simp only [G.vicinalLe_of_isolated hiso, ↓reduceIte]
        rw [natSum_congr hc, natSum_const, Nat.mul_one]
        exact Nat.le_refl n
      · simp only [hiso, not_false_eq_true, ↓reduceIte]
        have h1 := natSum_ge_of_witness (f := fun u => if G.VicinalLe w u then 1 else 0) w
        simp only [G.vicinalLe_refl w, ↓reduceIte] at h1
        omega
    have hsum := natSum_le_natSum hrow
    rw [natSum_const, natSum_add] at hsum
    have hfactor : natSum (fun w : Fin n => if ¬ G.IsIsolated w then n - 1 else 0) =
        (n - 1) * natSum (fun w : Fin n => if ¬ G.IsIsolated w then 1 else 0) := by
      have : ∀ (k : Nat) (p : Fin k → Prop) [DecidablePred p],
          natSum (fun w : Fin k => if p w then n - 1 else 0) =
          (n - 1) * natSum (fun w : Fin k => if p w then 1 else 0) := by
        intro k; induction k with
        | zero => intro _ _; simp only [natSum, Nat.mul_zero]
        | succ k' ih =>
          intro p _
          simp only [natSum]
          rw [ih (fun i => p i.succ), Nat.mul_add]
          by_cases h0 : p 0
          · simp only [h0, ↓reduceIte, Nat.mul_one]
          · simp only [h0, ↓reduceIte, Nat.mul_zero]
      exact this n (fun w => ¬ G.IsIsolated w)
    rw [hfactor] at hsum
    exact hsum
  have hvic2 : n * n ≤ G.vicinalCount + 2 * (n - 1) := by
    have hmul : (n - 1) * natSum (fun u : Fin n => if ¬ G.IsIsolated u then 1 else 0) ≤ (n - 1) * 2 :=
      Nat.mul_le_mul_left (n - 1) hdeg_sum
    omega
  -- Now n * (n - 1) / 2 ≥ 2 * (n - 1) + 2 for n ≥ 5:
  -- since 2 * (n*(n-1)/2) = n*(n-1) (as one of n, n-1 is even)
  have heven : 2 * (n * (n - 1) / 2) = n * (n - 1) := two_mul_choose_two n
  have hquad : 2 * (2 * (n - 1) + 1) < n * (n - 1) := by
    have h5 : 5 * (n - 1) ≤ n * (n - 1) := Nat.mul_le_mul_right (n - 1) hn
    omega
  rw [hm]
  omega

/-- If `n ≥ 5` and `G.edgeCount = 2`, then `m*(C(n,2) - m) + |⪯_G| > n^2`. -/
theorem weightZero_pos_of_edgeCount_two (hn : 5 ≤ n) (hm : G.edgeCount = 2) :
    n * n < G.edgeCount * (n * (n - 1) / 2 - G.edgeCount) + G.vicinalCount := by
  -- At most 4 vertices are non-isolated, so at least n - 4 ≥ 1 vertex is isolated!
  -- Actually even simpler: non-isolated count ≤ 2*2 = 4, so |⪯_G| ≥ n^2 - 4*(n-1) = n^2 - 4n + 4!
  -- Wait: if n ≥ 5, C(n,2) - 2 = n(n-1)/2 - 2, so 2*(C(n,2)-2) = n(n-1) - 4 = n^2 - n - 4.
  -- For n = 5: 2*(10-2) = 16, n^2 = 25, need |⪯_G| ≥ 10!
  -- Notice: with ≥ 1 isolated vertex w, w contributes n = 5 (i.e. n - 1 = 4 extra above 1),
  -- PLUS any vertex of degree 1 has u ⪯_G v (1 extra above 1)!
  -- Even simpler: by our bound above, |⪯_G| + (n - 1) * (non-iso count) ≥ n^2!
  --Wait: for n = 5, 4*(n-1) = 16 gives |⪯_G| ≥ 25 - 16 = 9, which gives 16 + 9 = 25 (tight!).
  -- We just need 1 MORE extra vicinal pair beyond reflexivity!
  -- Where does it come from? In any graph with edgeCount = 2 and n ≥ 5:
  -- Either non-iso count ≤ 3 (gives |⪯_G| ≥ n^2 - 3(n-1) = n^2 - 3n + 3, so + 16 = 29 > 25!),
  -- OR non-iso count = 4, meaning sum of degrees = 4 across 4 non-isolated vertices,
  -- so EVERY non-isolated vertex has degree 1! For any degree-1 vertex u with neighbor v,
  -- u ⪯_G v with u ≠ v, giving at least 1 extra vicinal pair (in fact 4 extra)!
  have hdeg_sum : natSum (fun u : Fin n => if ¬ G.IsIsolated u then 1 else 0) ≤ 4 := by
    have hle : natSum (fun u : Fin n => if ¬ G.IsIsolated u then 1 else 0) ≤
        natSum (fun u : Fin n => natSum (fun v : Fin n => if G.adj u v then 1 else 0)) := by
      apply natSum_le_natSum; intro u
      by_cases hiso : G.IsIsolated u
      · simp only [hiso, not_true_eq_false, ↓reduceIte]; omega
      · simp only [hiso, not_false_eq_true, ↓reduceIte]
        have hex : ∃ v : Fin n, G.adj u v := by
          apply Classical.byContradiction; intro hno; exact hiso (fun v hv => hno ⟨v, hv⟩)
        rcases hex with ⟨v, hv⟩
        have h1 := natSum_ge_of_witness (f := fun x => if G.adj u x then 1 else 0) v
        simp only [hv, ↓reduceIte] at h1
        exact h1
    rw [G.sum_deg_eq_two_mul_edgeCount, hm] at hle
    exact hle
  -- Every graph with edgeCount = 2 has at least one vertex u of degree 1!
  -- Proof: if every non-isolated vertex had degree ≥ 2, then since there is at least one edge (2 vertices),
  -- if there are ≥ 3 non-isolated vertices then sum of degrees ≥ 6 > 4; if there are 2 non-isolated vertices,
  -- a simple graph on 2 vertices has max degree 1 < 2!
  have hex_deg1 : ∃ u v : Fin n, u ≠ v ∧ G.VicinalLe u v ∧ ¬ G.IsIsolated u := by
    -- Pick an edge (a, b) from edgeCount = 2 > 0
    have hne0 : G.edgeCount ≠ 0 := by omega
    have hex_edge : ∃ a b : Fin n, G.adj a b := by
      apply Classical.byContradiction; intro hno
      have h0 : G.edgeCount = 0 := G.edgeCount_zero_iff.mpr (fun a b h => hno ⟨a, b, h⟩)
      exact hne0 h0
    rcases hex_edge with ⟨a, b, hab⟩
    by_cases ha1 : ∀ x : Fin n, G.adj a x → x = b
    · refine ⟨a, b, G.ne_of_adj hab, ?_, fun hiso => hiso b hab⟩
      intro x hax; exact Or.inr (ha1 x hax)
    · by_cases hb1 : ∀ x : Fin n, G.adj b x → x = a
      · refine ⟨b, a, (G.ne_of_adj hab).symm, ?_, fun hiso => hiso a (G.symm hab)⟩
        intro x hbx; exact Or.inr (hb1 x hbx)
      · -- Both a and b have another neighbor: a has c ≠ b, b has d ≠ a!
        have hexc : ∃ c : Fin n, G.adj a c ∧ c ≠ b := by
          apply Classical.byContradiction; intro hno
          exact ha1 (fun x hax => Classical.byContradiction fun hne => hno ⟨x, hax, hne⟩)
        rcases hexc with ⟨c, hac, hcb⟩
        -- Now (a, b) and (a, c) are ALREADY 2 distinct edges!
        -- So NO OTHER EDGE exists in G! In particular, c has unique neighbor a!
        have hc1 : ∀ x : Fin n, G.adj c x → x = a := by
          intro x hcx
          by_cases hxa : x = a
          · exact hxa
          · -- Then {a,b}, {a,c}, {c,x} would be 3 distinct edges, giving sum of degrees ≥ 6 > 4!
            -- Count directed adjacencies: (a,b),(b,a),(a,c),(c,a),(c,x),(x,c) -> 6 distinct pairs!
            -- Wait: let's check deg(a) ≥ 2, deg(b) ≥ 1, deg(c) ≥ 2, deg(x) ≥ 1!
            -- Note c ≠ a, c ≠ b, x ≠ c, x ≠ a.
            have hca : c ≠ a := (G.ne_of_adj hac).symm
            have hxc : x ≠ c := (G.ne_of_adj hcx).symm
            -- Compute sum of degrees ≥ deg(a) + deg(c) + deg(b) if x = b, else + deg(x)
            have hda : 2 ≤ natSum (fun y : Fin n => if G.adj a y then 1 else 0) := by
              have h := natSum_ge_two_witnesses (f := fun y => if G.adj a y then 1 else 0) hcb.symm
              simp only [hab, hac, ↓reduceIte] at h; exact h
            have hdc : 2 ≤ natSum (fun y : Fin n => if G.adj c y then 1 else 0) := by
              have h := natSum_ge_two_witnesses (f := fun y => if G.adj c y then 1 else 0) hxa
              simp only [G.symm hac, hcx, ↓reduceIte] at h; exact h
            have hdb : 1 ≤ natSum (fun y : Fin n => if G.adj b y then 1 else 0) := by
              have h := natSum_ge_of_witness (f := fun y => if G.adj b y then 1 else 0) a
              simp only [G.symm hab, ↓reduceIte] at h; exact h
            -- Sum of degrees over a, c, b is at least 5 > 4!
            -- Need 3-witness lower bound: a ≠ c, a ≠ b, c ≠ b!
            have hsum5 : 5 ≤ natSum (fun u : Fin n => natSum (fun y : Fin n => if G.adj u y then 1 else 0)) := by
              -- Split off a, then c, then b via indicator
              have h3 : ∀ (f : Fin n → Nat),
                  f a + f b + f c ≤ natSum f := by
                intro f
                have hle : natSum (fun u : Fin n =>
                    (if u = a then f a else 0) + (if u = b then f b else 0) + (if u = c then f c else 0)) ≤
                    natSum f := by
                  apply natSum_le_natSum; intro u
                  have hab_ne : a ≠ b := G.ne_of_adj hab
                  by_cases hua : u = a
                  · subst hua; simp only [↓reduceIte, hab_ne, hca.symm]; omega
                  · by_cases hub : u = b
                    · subst hub; simp only [hua, ↓reduceIte, hcb.symm]; omega
                    · by_cases huc : u = c
                      · subst huc; simp only [hua, hub, ↓reduceIte]; omega
                      · simp only [hua, hub, huc, ↓reduceIte]; omega
                have hval : ∀ j : Fin n, natSum (fun u : Fin n => if u = j then f j else 0) = f j := by
                  intro j
                  have : ∀ (k : Nat) (j : Fin k) (v : Nat),
                      natSum (fun u : Fin k => if u = j then v else 0) = v := by
                    intro k; induction k with
                    | zero => intro j; exact Fin.elim0 j
                    | succ k' ih =>
                      intro j v
                      cases j using Fin.cases with
                      | zero =>
                        simp only [natSum, ↓reduceIte]
                        have h0 : natSum (fun u : Fin k' => if u.succ = (0 : Fin (k' + 1)) then v else 0) = 0 := by
                          have hc : ∀ u : Fin k', (if u.succ = (0 : Fin (k' + 1)) then v else 0) = 0 := by
                            intro u; simp only [Fin.succ_ne_zero u, ↓reduceIte]
                          rw [natSum_congr hc, natSum_const, Nat.mul_zero]
                        omega
                      | succ j' =>
                        simp only [natSum]
                        have hne0 : (0 : Fin (k' + 1)) ≠ j'.succ := (Fin.succ_ne_zero j').symm
                        simp only [hne0, ↓reduceIte, Nat.zero_add]
                        have hc : ∀ u : Fin k', (if u.succ = j'.succ then v else 0) = (if u = j' then v else 0) := by
                          intro u
                          by_cases h : u = j'
                          · subst h; simp only [↓reduceIte]
                          · have h' : u.succ ≠ j'.succ := fun hs => h (Fin.succ_inj.mp hs)
                            simp only [h, h', ↓reduceIte]
                        rw [natSum_congr hc]; exact ih j' v
                  exact this n j (f j)
                rw [natSum_add, natSum_add, hval a, hval b, hval c] at hle
                exact hle
              have h := h3 (fun u => natSum (fun y : Fin n => if G.adj u y then 1 else 0))
              omega
            rw [G.sum_deg_eq_two_mul_edgeCount, hm] at hsum5
            omega
        refine ⟨c, a, (G.ne_of_adj hac).symm, ?_, fun hiso => hiso a (G.symm hac)⟩
        intro x hcx; exact Or.inr (hc1 x hcx)
  rcases hex_deg1 with ⟨u0, v0, huv_ne, huv_le, hu0_ni⟩
  -- Now |⪯_G| ≥ n + (n - 1) * (iso count) + 1 (the +1 comes from u0 ⪯_G v0 with u0 ≠ v0!)
  -- Equivalently: n * n + 1 ≤ |⪯_G| + (n - 1) * (non-iso count) ≤ |⪯_G| + 4 * (n - 1)!
  have hvic_plus : n * n + 1 ≤
      G.vicinalCount + (n - 1) * natSum (fun u : Fin n => if ¬ G.IsIsolated u then 1 else 0) := by
    have hrow : ∀ w : Fin n,
        n + (if w = u0 then 1 else 0) ≤
        (natSum fun u : Fin n => if G.VicinalLe w u then 1 else 0) +
        (if ¬ G.IsIsolated w then n - 1 else 0) := by
      intro w
      by_cases hw0 : w = u0
      · subst hw0
        simp only [↓reduceIte]
        have h2 := natSum_ge_two_witnesses (f := fun u => if G.VicinalLe w u then 1 else 0) huv_ne
        simp only [G.vicinalLe_refl w, huv_le, ↓reduceIte] at h2
        have hni : (if ¬ G.IsIsolated w then n - 1 else 0) = n - 1 := by simp [hu0_ni]
        rw [hni]
        omega
      · simp only [hw0, ↓reduceIte, Nat.add_zero]
        by_cases hiso : G.IsIsolated w
        · simp only [hiso, not_true_eq_false, ↓reduceIte, Nat.add_zero]
          have hc : ∀ u : Fin n, (if G.VicinalLe w u then 1 else 0) = 1 := by
            intro u; simp only [G.vicinalLe_of_isolated hiso, ↓reduceIte]
          rw [natSum_congr hc, natSum_const, Nat.mul_one]
          exact Nat.le_refl n
        · simp only [hiso, not_false_eq_true, ↓reduceIte]
          have h1 := natSum_ge_of_witness (f := fun u => if G.VicinalLe w u then 1 else 0) w
          simp only [G.vicinalLe_refl w, ↓reduceIte] at h1
          omega
    have hsum := natSum_le_natSum hrow
    rw [natSum_add, natSum_const, natSum_ite_eq_one u0, natSum_add] at hsum
    have hfactor : natSum (fun w : Fin n => if ¬ G.IsIsolated w then n - 1 else 0) =
        (n - 1) * natSum (fun w : Fin n => if ¬ G.IsIsolated w then 1 else 0) := by
      have : ∀ (k : Nat) (p : Fin k → Prop) [DecidablePred p],
          natSum (fun w : Fin k => if p w then n - 1 else 0) =
          (n - 1) * natSum (fun w : Fin k => if p w then 1 else 0) := by
        intro k; induction k with
        | zero => intro _ _; simp only [natSum, Nat.mul_zero]
        | succ k' ih =>
          intro p _
          simp only [natSum]
          rw [ih (fun i => p i.succ), Nat.mul_add]
          by_cases h0 : p 0
          · simp only [h0, ↓reduceIte, Nat.mul_one]
          · simp only [h0, ↓reduceIte, Nat.mul_zero]
      exact this n (fun w => ¬ G.IsIsolated w)
    rw [hfactor] at hsum
    exact hsum
  have hmul : (n - 1) * natSum (fun u : Fin n => if ¬ G.IsIsolated u then 1 else 0) ≤ (n - 1) * 4 :=
    Nat.mul_le_mul_left (n - 1) hdeg_sum
  have heven : 2 * (n * (n - 1) / 2) = n * (n - 1) := two_mul_choose_two n
  have h5 : 5 * (n - 1) ≤ n * (n - 1) := Nat.mul_le_mul_right (n - 1) hn
  rw [hm]
  omega

/-- **Complete Graded 2-Step Rigidity Classification for `n ≥ 5`:**
Over any field `k`, for every graph `G` on `n ≥ 5` vertices,
`dim H^2_CE(n_G, n_G)_0 = m*(C(n,2) - m) - n^2 + |⪯_G| = 0` if and only if
`G` is either empty (`m = 0`) or complete (`m = C(n,2)`). -/
theorem graded_two_step_rigid_iff_of_ge_five (hn : 5 ≤ n) :
    G.edgeCount * (n * (n - 1) / 2 - G.edgeCount) + G.vicinalCount = n * n ↔
    G.edgeCount = 0 ∨ G.edgeCount = n * (n - 1) / 2 := by
  let M := n * (n - 1) / 2
  have hM_le : G.edgeCount ≤ M := G.edgeCount_le_max
  constructor
  · intro heq
    by_cases hm0 : G.edgeCount = 0
    · exact Or.inl hm0
    · by_cases hmM : G.edgeCount = M
      · exact Or.inr hmM
      · -- Use complement duality to assume without loss of generality that m ≤ M / 2!
        have hpos : ∀ (H : SimpleGraph n), 1 ≤ H.edgeCount → H.edgeCount ≤ M - 1 →
            H.edgeCount ≤ M - H.edgeCount →
            n * n < H.edgeCount * (M - H.edgeCount) + H.vicinalCount := by
          intro H h1 _ hhalf
          by_cases h_eq1 : H.edgeCount = 1
          · exact H.weightZero_pos_of_edgeCount_one hn h_eq1
          · by_cases h_eq2 : H.edgeCount = 2
            · exact H.weightZero_pos_of_edgeCount_two hn h_eq2
            · -- Now 3 ≤ H.edgeCount and H.edgeCount ≤ M - H.edgeCount, so 3 ≤ M - H.edgeCount too!
              -- Hence H.edgeCount * (M - H.edgeCount) ≥ 3 * (M - 3)!
              have h3 : 3 ≤ H.edgeCount := by omega
              have h3' : 3 ≤ M - H.edgeCount := by omega
              have hprod : 3 * (M - 3) ≤ H.edgeCount * (M - H.edgeCount) := by
                let a := H.edgeCount - 3
                let b := M - H.edgeCount - 3
                have ha : H.edgeCount = a + 3 := by omega
                have hM_sub : M - (a + 3) = b + 3 := by omega
                have hM3 : M - 3 = a + b + 3 := by omega
                rw [ha, hM_sub, hM3]
                have hid : (a + 3) * (b + 3) = 3 * (a + b + 3) + a * b := by
                  rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
                  omega
                rw [hid]; omega
              have heven : 2 * M = n * (n - 1) := two_mul_choose_two n
              have hM_ge10 : 10 ≤ M := by
                have h20 : 20 ≤ n * (n - 1) := by
                  calc 20 = 5 * 4 := rfl
                    _ ≤ n * (n - 1) := Nat.mul_le_mul hn (by omega)
                omega
              have hstrict : n * n < 3 * (M - 3) + n := by
                have hnn : 5 * n ≤ n * n := Nat.mul_le_mul_right n hn
                have hn1 : n * n = n * (n - 1) + n := by
                  calc n * n = n * (n - 1 + 1) := by congr 1; omega
                    _ = n * (n - 1) + n * 1 := Nat.mul_add n (n - 1) 1
                    _ = n * (n - 1) + n := by rw [Nat.mul_one]
                omega
              have hvn := H.vicinalCount_ge_n
              omega
        by_cases hhalf : G.edgeCount ≤ M - G.edgeCount
        · have h := hpos G (by omega) (by omega) hhalf
          exact absurd heq (Nat.ne_of_gt h)
        · have hsum := G.edgeCount_compl_add
          have h := hpos G.compl (by omega) (by omega) (by omega)
          rw [G.weightZero_dim_compl] at h
          exact absurd heq (Nat.ne_of_gt h)
  · intro h
    rcases h with hm0 | hmM
    · have hno := G.edgeCount_zero_iff.mp hm0
      have hvic : G.vicinalCount = n * n := by
        unfold vicinalCount
        have hc : ∀ w : Fin n, (natSum fun u : Fin n => if G.VicinalLe w u then 1 else 0) = n := by
          intro w
          have h1 : ∀ u : Fin n, (if G.VicinalLe w u then 1 else 0) = 1 := by
            intro u
            have hle : G.VicinalLe w u := fun x hx => absurd hx (hno w x)
            simp only [hle, ↓reduceIte]
          rw [natSum_congr h1, natSum_const, Nat.mul_one]
        rw [natSum_congr hc, natSum_const]
      rw [hm0, Nat.zero_mul, Nat.zero_add, hvic]
    · have hall := G.edgeCount_max_iff.mp hmM
      have hvic : G.vicinalCount = n * n := by
        unfold vicinalCount
        have hc : ∀ w : Fin n, (natSum fun u : Fin n => if G.VicinalLe w u then 1 else 0) = n := by
          intro w
          have h1 : ∀ u : Fin n, (if G.VicinalLe w u then 1 else 0) = 1 := by
            intro u
            have hle : G.VicinalLe w u := by
              intro x _
              by_cases hxu : x = u
              · exact Or.inr hxu
              · exact Or.inl (hall u x (fun heq => hxu heq.symm))
            simp only [hle, ↓reduceIte]
          rw [natSum_congr h1, natSum_const, Nat.mul_one]
        rw [natSum_congr hc, natSum_const]
      rw [hmM, Nat.sub_self, Nat.mul_zero, Nat.zero_add, hvic]

/-! ### Disjunctive Vicinal Relation: Universal Bounds, Complete Graphs, & Girth ≥ 5 / δ ≥ 3 -/

/-- Decidability of `DisjVicinalLe`. -/
instance decDisjVicinalLe (w b c : Fin n) : Decidable (G.DisjVicinalLe w b c) := by
  unfold DisjVicinalLe
  infer_instance

/-- Every vertex `b` trivially satisfies `N_G(b) ⊆ N_G[b] ∪ N_G[c]`. -/
theorem disjVicinalLe_left (b c : Fin n) : G.DisjVicinalLe b b c :=
  fun _ hbx => Or.inl hbx

/-- Every vertex `c` trivially satisfies `N_G(c) ⊆ N_G[b] ∪ N_G[c]`. -/
theorem disjVicinalLe_right (b c : Fin n) : G.DisjVicinalLe c b c :=
  fun _ hcx => Or.inr (Or.inr (Or.inl hcx))

/-- Size `|⪯_G^∪|` of the disjunctive vicinal relation over all non-edges `{b, c} ∈ Ē`. -/
def disjVicinalCount : Nat :=
  natSum fun w : Fin n =>
    natSum fun b : Fin n =>
      natSum fun c : Fin n =>
        if b < c ∧ ¬ G.adj b c ∧ G.DisjVicinalLe w b c then 1 else 0

/-- Universal lower bound `2 * m(Ḡ) ≤ |⪯_G^∪|` (endpoints `w = b` and `w = c` always contribute). -/
theorem two_mul_nonEdgeCount_le_disjVicinalCount :
    2 * G.compl.edgeCount ≤ G.disjVicinalCount := by
  unfold disjVicinalCount edgeCount
  -- Swap sums so outer loops are `(b, c)` and inner loop is `w`.
  have hswap1 :
      (natSum fun w : Fin n =>
        natSum fun b : Fin n =>
          natSum fun c : Fin n =>
            if b < c ∧ ¬ G.adj b c ∧ G.DisjVicinalLe w b c then 1 else 0) =
      (natSum fun b : Fin n =>
        natSum fun c : Fin n =>
          natSum fun w : Fin n =>
            if b < c ∧ ¬ G.adj b c ∧ G.DisjVicinalLe w b c then 1 else 0) := by
    rw [natSum_swap]
    apply natSum_congr; intro b
    rw [natSum_swap]
  rw [hswap1]
  have h2 : 2 * (natSum fun b : Fin n => natSum fun c : Fin n => if b < c ∧ G.compl.adj b c then 1 else 0) =
      natSum fun b : Fin n => natSum fun c : Fin n => if b < c ∧ G.compl.adj b c then 2 else 0 := by
    have hmul : ∀ (k : Nat) (f : Fin k → Nat), 2 * natSum f = natSum (fun i => 2 * f i) := by
      intro k; induction k with
      | zero => intro _; simp only [natSum, Nat.mul_zero]
      | succ k' ih => intro f; simp only [natSum, Nat.mul_add]; rw [ih]
    rw [hmul]
    apply natSum_congr; intro b
    rw [hmul]
    apply natSum_congr; intro c
    split <;> omega
  rw [h2]
  apply natSum_le_natSum; intro b
  apply natSum_le_natSum; intro c
  by_cases hbc : b < c ∧ G.compl.adj b c
  · have hcond : b < c ∧ G.compl.adj b c := hbc
    rcases hbc with ⟨hlt, hne, hnot⟩
    have hlhs : (if b < c ∧ G.compl.adj b c then 2 else 0) = 2 := by simp [hcond]
    rw [hlhs]
    have h2w := natSum_ge_two_witnesses
      (f := fun w : Fin n => if b < c ∧ ¬ G.adj b c ∧ G.DisjVicinalLe w b c then 1 else 0) hne
    have hfb : (if b < c ∧ ¬ G.adj b c ∧ G.DisjVicinalLe b b c then 1 else 0) = 1 := by
      simp [hlt, hnot, G.disjVicinalLe_left b c]
    have hfc : (if b < c ∧ ¬ G.adj b c ∧ G.DisjVicinalLe c b c then 1 else 0) = 1 := by
      simp [hlt, hnot, G.disjVicinalLe_right b c]
    rw [hfb, hfc] at h2w
    exact h2w
  · simp only [hbc, ↓reduceIte]
    exact Nat.zero_le _

/-- Universal upper bound `|⪯_G^∪| ≤ n * m(Ḡ)`. -/
theorem disjVicinalCount_le_n_mul_nonEdgeCount :
    G.disjVicinalCount ≤ n * G.compl.edgeCount := by
  unfold disjVicinalCount edgeCount
  have hbound :
      (natSum fun w : Fin n =>
        natSum fun b : Fin n =>
          natSum fun c : Fin n =>
            if b < c ∧ ¬ G.adj b c ∧ G.DisjVicinalLe w b c then 1 else 0) ≤
      (natSum fun _ : Fin n =>
        natSum fun b : Fin n =>
          natSum fun c : Fin n =>
            if b < c ∧ G.compl.adj b c then 1 else 0) := by
    apply natSum_le_natSum; intro w
    apply natSum_le_natSum; intro b
    apply natSum_le_natSum; intro c
    by_cases h : b < c ∧ ¬ G.adj b c ∧ G.DisjVicinalLe w b c
    · rcases h with ⟨hlt, hnot, hdisj⟩
      have hne : b ≠ c := Fin.ne_of_lt hlt
      have hcadj : G.compl.adj b c := ⟨hne, hnot⟩
      simp only [hlt, hnot, hdisj, hcadj, and_self, ↓reduceIte]
      exact Nat.le_refl 1
    · simp only [h, ↓reduceIte]
      exact Nat.zero_le _
  rw [natSum_const] at hbound
  exact hbound

/-- **Pure-β Equality Theorem:** `|⪯_G^∪| = 0` if and only if `G` is complete (`K_n`). -/
theorem disjVicinalCount_zero_iff_complete :
    G.disjVicinalCount = 0 ↔ ∀ u v : Fin n, u ≠ v → G.adj u v := by
  have hlo := G.two_mul_nonEdgeCount_le_disjVicinalCount
  have hhi := G.disjVicinalCount_le_n_mul_nonEdgeCount
  have hsum := G.edgeCount_compl_add
  constructor
  · intro h0
    have hc0 : G.compl.edgeCount = 0 := by omega
    have hmax : G.edgeCount = n * (n - 1) / 2 := by omega
    exact G.edgeCount_max_iff.mp hmax
  · intro hall
    have hmax : G.edgeCount = n * (n - 1) / 2 := G.edgeCount_max_iff.mpr hall
    have hc0 : G.compl.edgeCount = 0 := by omega
    rw [hc0, Nat.mul_zero] at hhi
    omega

/-- **Maximal Disjunctive Vicinal Bound:** `G.DisjVicinalLe w b c` holds for every vertex `w` and
every non-edge `{b, c}` if and only if every independent triple `{a, b, c}` consists solely of
isolated vertices. -/
theorem disjVicinalLe_all_iff_indepTriple_isolated :
    (∀ w b c : Fin n, b ≠ c → ¬ G.adj b c → G.DisjVicinalLe w b c) ↔
    (∀ a b c : Fin n, a ≠ b → a ≠ c → b ≠ c →
      ¬ G.adj a b → ¬ G.adj a c → ¬ G.adj b c → G.IsIsolated a) := by
  constructor
  · intro hall a b c hab hac hbc hnab hnac hnbc w haw
    rcases hall w b c hbc hnbc a (G.symm haw) with hba | rfl | hca | rfl
    · exact hnab (G.symm hba)
    · exact hab rfl
    · exact hnac (G.symm hca)
    · exact hac rfl
  · intro hiso w b c hbc hnbc a hwa
    by_cases hab : a = b
    · exact Or.inr (Or.inl hab)
    · by_cases hac : a = c
      · exact Or.inr (Or.inr (Or.inr hac))
      · by_cases hadj_b : G.adj b a
        · exact Or.inl hadj_b
        · by_cases hadj_c : G.adj c a
          · exact Or.inr (Or.inr (Or.inl hadj_c))
          · exfalso
            have ha_iso := hiso a b c hab hac hbc
              (fun h => hadj_b (G.symm h)) (fun h => hadj_c (G.symm h)) hnbc
            exact ha_iso w (G.symm hwa)

/-- Triangle-freeness (`C_3`-free). -/
def IsTriangleFree : Prop :=
  ∀ a b c : Fin n, ¬ (G.adj a b ∧ G.adj b c ∧ G.adj a c)

/-- Four-cycle-freeness (`C_4`-free): no two distinct vertices share two distinct common neighbors. -/
def IsC4Free : Prop :=
  ∀ u v x y : Fin n, u ≠ v → x ≠ y → G.adj u x → G.adj v x → G.adj u y → G.adj v y → False

/-- Minimum degree at least 3 (`δ(G) ≥ 3`): every vertex has three pairwise distinct neighbors. -/
def HasMinDegThree : Prop :=
  ∀ w : Fin n, ∃ x₁ x₂ x₃ : Fin n,
    x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃ ∧ G.adj w x₁ ∧ G.adj w x₂ ∧ G.adj w x₃

/-- **Disjunctive Vicinal Antichain:** for every non-edge `{b, c}`, `N_G(w) ⊆ N_G[b] ∪ N_G[c]`
forces `w ∈ {b, c}` (equivalently `|⪯_G^∪| = 2 * m(Ḡ)`). -/
def IsDisjVicinalAntichain : Prop :=
  ∀ w b c : Fin n, b ≠ c → ¬ G.adj b c → G.DisjVicinalLe w b c → w = b ∨ w = c

/-- **Girth ≥ 5, δ ≥ 3 Disjunctive-Antichain Criterion:**
Every `C_3`-free, `C_4`-free graph with minimum degree `δ(G) ≥ 3` (e.g., Petersen `P`,
Hoffman–Singleton, and every cubic cage of girth `≥ 5`) is a disjunctive vicinal antichain. -/
theorem isDisjVicinalAntichain_of_girth5_minDeg3
    (hC3 : G.IsTriangleFree) (hC4 : G.IsC4Free) (hd3 : G.HasMinDegThree) :
    G.IsDisjVicinalAntichain := by
  intro w b c _ _ hdisj
  by_cases hwb : w = b
  · exact Or.inl hwb
  · by_cases hwc : w = c
    · exact Or.inr hwc
    · exfalso
      -- Helper: for any v ≠ w, at most one neighbor of w lies in N_G[v]!
      have huniq : ∀ v x y : Fin n, w ≠ v → G.adj w x → G.adj w y →
          (G.adj v x ∨ x = v) → (G.adj v y ∨ y = v) → x = y := by
        intro v x y hwv hwx hwy hx hy
        rcases hx with hvx | rfl
        · rcases hy with hvy | rfl
          · by_cases hxy : x = y
            · exact hxy
            · exact False.elim (hC4 w v x y hwv hxy hwx hvx hwy hvy)
          · exact False.elim (hC3 w x y ⟨hwx, G.symm hvx, hwy⟩)
        · rcases hy with hvy | rfl
          · exact False.elim (hC3 w y x ⟨hwy, G.symm hvy, hwx⟩)
          · rfl
      rcases hd3 w with ⟨x₁, x₂, x₃, h12, h13, h23, hw1, hw2, hw3⟩
      -- Each of x₁, x₂, x₃ lies in N_G[b] or N_G[c]; by pigeonhole, two lie in the same closed neighborhood!
      have h1 := hdisj x₁ hw1
      have h2 := hdisj x₂ hw2
      have h3 := hdisj x₃ hw3
      rcases h1 with hb1 | hb1 | hc1 | hc1
      · rcases h2 with hb2 | hb2 | hc2 | hc2
        · exact h12 (huniq b x₁ x₂ hwb hw1 hw2 (Or.inl hb1) (Or.inl hb2))
        · exact h12 (huniq b x₁ x₂ hwb hw1 hw2 (Or.inl hb1) (Or.inr hb2))
        · rcases h3 with hb3 | hb3 | hc3 | hc3
          · exact h13 (huniq b x₁ x₃ hwb hw1 hw3 (Or.inl hb1) (Or.inl hb3))
          · exact h13 (huniq b x₁ x₃ hwb hw1 hw3 (Or.inl hb1) (Or.inr hb3))
          · exact h23 (huniq c x₂ x₃ hwc hw2 hw3 (Or.inl hc2) (Or.inl hc3))
          · exact h23 (huniq c x₂ x₃ hwc hw2 hw3 (Or.inl hc2) (Or.inr hc3))
        · rcases h3 with hb3 | hb3 | hc3 | hc3
          · exact h13 (huniq b x₁ x₃ hwb hw1 hw3 (Or.inl hb1) (Or.inl hb3))
          · exact h13 (huniq b x₁ x₃ hwb hw1 hw3 (Or.inl hb1) (Or.inr hb3))
          · exact h23 (huniq c x₂ x₃ hwc hw2 hw3 (Or.inr hc2) (Or.inl hc3))
          · exact h23 (huniq c x₂ x₃ hwc hw2 hw3 (Or.inr hc2) (Or.inr hc3))
      · rcases h2 with hb2 | hb2 | hc2 | hc2
        · exact h12 (huniq b x₁ x₂ hwb hw1 hw2 (Or.inr hb1) (Or.inl hb2))
        · exact h12 (huniq b x₁ x₂ hwb hw1 hw2 (Or.inr hb1) (Or.inr hb2))
        · rcases h3 with hb3 | hb3 | hc3 | hc3
          · exact h13 (huniq b x₁ x₃ hwb hw1 hw3 (Or.inr hb1) (Or.inl hb3))
          · exact h13 (huniq b x₁ x₃ hwb hw1 hw3 (Or.inr hb1) (Or.inr hb3))
          · exact h23 (huniq c x₂ x₃ hwc hw2 hw3 (Or.inl hc2) (Or.inl hc3))
          · exact h23 (huniq c x₂ x₃ hwc hw2 hw3 (Or.inl hc2) (Or.inr hc3))
        · rcases h3 with hb3 | hb3 | hc3 | hc3
          · exact h13 (huniq b x₁ x₃ hwb hw1 hw3 (Or.inr hb1) (Or.inl hb3))
          · exact h13 (huniq b x₁ x₃ hwb hw1 hw3 (Or.inr hb1) (Or.inr hb3))
          · exact h23 (huniq c x₂ x₃ hwc hw2 hw3 (Or.inr hc2) (Or.inl hc3))
          · exact h23 (huniq c x₂ x₃ hwc hw2 hw3 (Or.inr hc2) (Or.inr hc3))
      · rcases h2 with hb2 | hb2 | hc2 | hc2
        · rcases h3 with hb3 | hb3 | hc3 | hc3
          · exact h23 (huniq b x₂ x₃ hwb hw2 hw3 (Or.inl hb2) (Or.inl hb3))
          · exact h23 (huniq b x₂ x₃ hwb hw2 hw3 (Or.inl hb2) (Or.inr hb3))
          · exact h13 (huniq c x₁ x₃ hwc hw1 hw3 (Or.inl hc1) (Or.inl hc3))
          · exact h13 (huniq c x₁ x₃ hwc hw1 hw3 (Or.inl hc1) (Or.inr hc3))
        · rcases h3 with hb3 | hb3 | hc3 | hc3
          · exact h23 (huniq b x₂ x₃ hwb hw2 hw3 (Or.inr hb2) (Or.inl hb3))
          · exact h23 (huniq b x₂ x₃ hwb hw2 hw3 (Or.inr hb2) (Or.inr hb3))
          · exact h13 (huniq c x₁ x₃ hwc hw1 hw3 (Or.inl hc1) (Or.inl hc3))
          · exact h13 (huniq c x₁ x₃ hwc hw1 hw3 (Or.inl hc1) (Or.inr hc3))
        · exact h12 (huniq c x₁ x₂ hwc hw1 hw2 (Or.inl hc1) (Or.inl hc2))
        · exact h12 (huniq c x₁ x₂ hwc hw1 hw2 (Or.inl hc1) (Or.inr hc2))
      · rcases h2 with hb2 | hb2 | hc2 | hc2
        · rcases h3 with hb3 | hb3 | hc3 | hc3
          · exact h23 (huniq b x₂ x₃ hwb hw2 hw3 (Or.inl hb2) (Or.inl hb3))
          · exact h23 (huniq b x₂ x₃ hwb hw2 hw3 (Or.inl hb2) (Or.inr hb3))
          · exact h13 (huniq c x₁ x₃ hwc hw1 hw3 (Or.inr hc1) (Or.inl hc3))
          · exact h13 (huniq c x₁ x₃ hwc hw1 hw3 (Or.inr hc1) (Or.inr hc3))
        · rcases h3 with hb3 | hb3 | hc3 | hc3
          · exact h23 (huniq b x₂ x₃ hwb hw2 hw3 (Or.inr hb2) (Or.inl hb3))
          · exact h23 (huniq b x₂ x₃ hwb hw2 hw3 (Or.inr hb2) (Or.inr hb3))
          · exact h13 (huniq c x₁ x₃ hwc hw1 hw3 (Or.inr hc1) (Or.inl hc3))
          · exact h13 (huniq c x₁ x₃ hwc hw1 hw3 (Or.inr hc1) (Or.inr hc3))
        · exact h12 (huniq c x₁ x₂ hwc hw1 hw2 (Or.inr hc1) (Or.inl hc2))
        · exact h12 (huniq c x₁ x₂ hwc hw1 hw2 (Or.inr hc1) (Or.inr hc2))

/-- A disjunctive vicinal antichain achieves the exact universal minimum `|⪯_G^∪| = 2 * m(Ḡ)`. -/
theorem disjVicinalCount_eq_two_mul_of_antichain (h : G.IsDisjVicinalAntichain) :
    G.disjVicinalCount = 2 * G.compl.edgeCount := by
  have hlo := G.two_mul_nonEdgeCount_le_disjVicinalCount
  have hle : G.disjVicinalCount ≤ 2 * G.compl.edgeCount := by
    unfold disjVicinalCount edgeCount
    have hswap1 :
        (natSum fun w : Fin n =>
          natSum fun b : Fin n =>
            natSum fun c : Fin n =>
              if b < c ∧ ¬ G.adj b c ∧ G.DisjVicinalLe w b c then 1 else 0) =
        (natSum fun b : Fin n =>
          natSum fun c : Fin n =>
            natSum fun w : Fin n =>
              if b < c ∧ ¬ G.adj b c ∧ G.DisjVicinalLe w b c then 1 else 0) := by
      rw [natSum_swap]
      apply natSum_congr; intro b
      rw [natSum_swap]
    rw [hswap1]
    have h2 : 2 * (natSum fun b : Fin n => natSum fun c : Fin n => if b < c ∧ G.compl.adj b c then 1 else 0) =
        natSum fun b : Fin n => natSum fun c : Fin n => if b < c ∧ G.compl.adj b c then 2 else 0 := by
      have hmul : ∀ (k : Nat) (f : Fin k → Nat), 2 * natSum f = natSum (fun i => 2 * f i) := by
        intro k; induction k with
        | zero => intro _; simp only [natSum, Nat.mul_zero]
        | succ k' ih => intro f; simp only [natSum, Nat.mul_add]; rw [ih]
      rw [hmul]
      apply natSum_congr; intro b
      rw [hmul]
      apply natSum_congr; intro c
      split <;> omega
    rw [h2]
    apply natSum_le_natSum; intro b
    apply natSum_le_natSum; intro c
    by_cases hbc : b < c ∧ G.compl.adj b c
    · have hcond : b < c ∧ G.compl.adj b c := hbc
      rcases hbc with ⟨hlt, hne, hnot⟩
      have hrhs : (if b < c ∧ G.compl.adj b c then 2 else 0) = 2 := by simp [hcond]
      rw [hrhs]
      have hstep : (natSum fun w : Fin n => if b < c ∧ ¬ G.adj b c ∧ G.DisjVicinalLe w b c then 1 else 0) ≤
          (natSum fun w : Fin n => (if w = b then 1 else 0) + (if w = c then 1 else 0)) := by
        apply natSum_le_natSum; intro w
        by_cases hdisj : G.DisjVicinalLe w b c
        · rcases h w b c hne hnot hdisj with rfl | rfl
          · have h1 : (if w < c ∧ ¬ G.adj w c ∧ G.DisjVicinalLe w w c then 1 else 0) = 1 := by
              simp [hlt, hnot, hdisj]
            rw [h1]; simp only [↓reduceIte]; omega
          · have h1 : (if b < w ∧ ¬ G.adj b w ∧ G.DisjVicinalLe w b w then 1 else 0) = 1 := by
              simp [hlt, hnot, hdisj]
            rw [h1]; simp only [↓reduceIte]; omega
        · have h0 : (if b < c ∧ ¬ G.adj b c ∧ G.DisjVicinalLe w b c then 1 else 0) = 0 := by
            simp [hdisj]
          rw [h0]; omega
      rw [natSum_add, natSum_ite_eq_one b, natSum_ite_eq_one c] at hstep
      exact hstep
    · have h0 : (natSum fun w : Fin n => if b < c ∧ ¬ G.adj b c ∧ G.DisjVicinalLe w b c then 1 else 0) = 0 := by
        have hc : ∀ w : Fin n, (if b < c ∧ ¬ G.adj b c ∧ G.DisjVicinalLe w b c then 1 else 0) = 0 := by
          intro w
          have hnot_cond : ¬ (b < c ∧ ¬ G.adj b c ∧ G.DisjVicinalLe w b c) := by
            intro ⟨hlt, hnot, _⟩
            exact hbc ⟨hlt, Fin.ne_of_lt hlt, hnot⟩
          simp only [hnot_cond, ↓reduceIte]
        rw [natSum_congr hc, natSum_const, Nat.mul_zero]
      rw [h0]; exact Nat.zero_le _
  omega

end SimpleGraph

end GraphDeformations
