/-!
# Foundations: Commutative Fields (Arbitrary Characteristic and Characteristic ≠ 2), Simple Graphs, and the Vicinal Preorder

This file establishes the algebraic and graph-theoretic foundations for our formalization
of Dani–Mainkar 2-step nilpotent graph Lie algebras:
- `CommField K`: a commutative field `K` of arbitrary characteristic (including `char(K) = 2`).
- `FieldNotTwo K`: a commutative field `K` with `1 + 1 ≠ 0`.
- `finSum`: finite summation over `Fin n` with linearity and Kronecker-delta lemmas.
- `SimpleGraph n`: finite simple graphs on `Fin n`.
- `VicinalLe G w u`: the vicinal preorder `N_G(w) ⊆ N_G[u]`, proved reflexive and transitive.
- `vicinal_total_iff_no_P4_C4_2K2`: characterization of threshold graphs as those with
  total vicinal preorder.
- `girth_ge_five_vicinal_antichain`: graphs of girth ≥ 5 and minimum degree ≥ 2 have
  an antichain vicinal preorder.
- `Reachable` and `IsConnected`: graph connectivity.
-/

namespace GraphLie

/-! ## 1. Commutative Fields (Arbitrary Characteristic and Characteristic ≠ 2) -/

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

class FieldNotTwo (K : Type u) extends CommField K where
  two_ne_zero : (1 : K) + 1 ≠ 0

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
  neg_eq_of_add_eq_zero (zero_add 0)

theorem neg_neg (a : K) : -(-a) = a :=
  neg_eq_of_add_eq_zero (neg_add_cancel a)

theorem neg_add (a b : K) : -(a + b) = -a + (-b) := by
  apply neg_eq_of_add_eq_zero
  calc (a + b) + (-a + -b)
      = a + (b + (-a + -b)) := add_assoc _ _ _
    _ = a + ((-a + -b) + b) := by rw [add_comm b (-a + -b)]
    _ = a + (-a + (-b + b)) := by rw [add_assoc]
    _ = a + (-a + 0) := by rw [neg_add_cancel]
    _ = a + (-a) := by rw [add_zero]
    _ = 0 := add_neg_cancel a

theorem mul_zero (a : K) : a * 0 = 0 := by
  have h : a * 0 + a * 0 = a * 0 + 0 := by
    rw [← left_distrib, add_zero, add_zero]
  exact add_left_cancel h

theorem zero_mul (a : K) : 0 * a = 0 := by
  rw [mul_comm, mul_zero]

theorem mul_neg (a b : K) : a * (-b) = -(a * b) := by
  symm
  apply neg_eq_of_add_eq_zero
  rw [← left_distrib, add_neg_cancel, mul_zero]

theorem neg_mul (a b : K) : (-a) * b = -(a * b) := by
  rw [mul_comm, mul_neg, mul_comm]

theorem neg_one_mul (a : K) : (-1 : K) * a = -a := by
  rw [neg_mul, one_mul]

theorem neg_eq_zero_iff (a : K) : -a = 0 ↔ a = 0 := by
  constructor
  · intro h
    have := congrArg (- ·) h
    rw [neg_neg, neg_zero] at this
    exact this
  · intro h; rw [h, neg_zero]

theorem sub_self (a : K) : a - a = 0 := by
  rw [sub_eq_add_neg, add_neg_cancel]

theorem eq_of_sub_eq_zero {a b : K} (h : a - b = 0) : a = b := by
  rw [sub_eq_add_neg] at h
  have := congrArg (· + b) h
  rw [add_assoc, neg_add_cancel, add_zero, zero_add] at this
  exact this

theorem inv_mul_cancel {a : K} (ha : a ≠ 0) : CommField.inv a * a = 1 := by
  rw [mul_comm, mul_inv_cancel a ha]

theorem eq_zero_of_mul_eq_zero_right {a b : K} (hab : a * b = 0) (hb : b ≠ 0) : a = 0 := by
  have h1 : (a * b) * CommField.inv b = 0 * CommField.inv b := congrArg (· * CommField.inv b) hab
  rw [mul_assoc, mul_inv_cancel b hb, mul_one, zero_mul] at h1
  exact h1

end CommField

namespace FieldNotTwo

open CommField

variable {K : Type u} [FieldNotTwo K]

theorem eq_zero_of_add_self_eq_zero {a : K} (h : a + a = 0) : a = 0 := by
  have h2 : ((1 : K) + 1) * a = 0 := by
    rw [right_distrib, one_mul, h]
  have h3 : CommField.inv ((1 : K) + 1) * (((1 : K) + 1) * a) = CommField.inv ((1 : K) + 1) * 0 :=
    congrArg (CommField.inv ((1 : K) + 1) * ·) h2
  rw [← mul_assoc, inv_mul_cancel two_ne_zero, one_mul, mul_zero] at h3
  exact h3

theorem eq_zero_of_eq_neg {a : K} (h : a = -a) : a = 0 := by
  apply eq_zero_of_add_self_eq_zero
  have h1 : a + a = -a + a := congrArg (· + a) h
  rw [neg_add_cancel] at h1
  exact h1

def half : K := CommField.inv ((1 : K) + 1)

theorem half_add_half (a : K) : half * a + half * a = a := by
  have h1 : half + half = (1 : K) := by
    calc half + half
        = half * 1 + half * 1 := by rw [mul_one]
      _ = half * ((1 : K) + 1) := by rw [← left_distrib]
      _ = 1 := inv_mul_cancel two_ne_zero
  calc half * a + half * a
      = (half + half) * a := by rw [← right_distrib]
    _ = 1 * a := by rw [h1]
    _ = a := one_mul a

theorem half_mul_add_sub (a b : K) :
    half * (a + b) + half * (a - b) = a := by
  rw [← left_distrib, sub_eq_add_neg]
  have h : (a + b) + (a + -b) = a + a := by
    calc (a + b) + (a + -b)
        = a + (b + (a + -b)) := add_assoc _ _ _
      _ = a + ((a + -b) + b) := by rw [add_comm b (a + -b)]
      _ = a + (a + (-b + b)) := by rw [add_assoc]
      _ = a + (a + 0) := by rw [neg_add_cancel]
      _ = a + a := by rw [add_zero]
  rw [h, left_distrib, half_add_half]

end FieldNotTwo

/-! ## 2. Finite Sums over `Fin n` -/

section FinSum

variable {K : Type u} [CommField K]

/-- Sum of `f : Fin n → K` over all `i : Fin n`. -/
def finSum : {n : Nat} → (Fin n → K) → K
  | 0, _ => 0
  | _ + 1, f => f 0 + finSum (fun i => f i.succ)

theorem finSum_zero : {n : Nat} → finSum (fun _ : Fin n => (0 : K)) = 0
  | 0 => rfl
  | _ + 1 => by
    simp only [finSum]
    rw [finSum_zero, CommField.zero_add]

theorem finSum_congr : {n : Nat} → {f g : Fin n → K} → (∀ i, f i = g i) →
    finSum f = finSum g
  | 0, _, _, _ => rfl
  | _ + 1, _, _, h => by
    simp only [finSum]
    rw [h 0, finSum_congr (fun i => h i.succ)]

theorem finSum_add : {n : Nat} → (f g : Fin n → K) →
    finSum (fun i => f i + g i) = finSum f + finSum g
  | 0, _, _ => (CommField.zero_add 0).symm
  | _ + 1, f, g => by
    simp only [finSum]
    rw [finSum_add (fun i => f i.succ) (fun i => g i.succ)]
    calc (f 0 + g 0) + (finSum (fun i => f i.succ) + finSum (fun i => g i.succ))
        = f 0 + (g 0 + (finSum (fun i => f i.succ) + finSum (fun i => g i.succ))) :=
            CommField.add_assoc _ _ _
      _ = f 0 + ((g 0 + finSum (fun i => f i.succ)) + finSum (fun i => g i.succ)) := by
            rw [← CommField.add_assoc (g 0)]
      _ = f 0 + ((finSum (fun i => f i.succ) + g 0) + finSum (fun i => g i.succ)) := by
            rw [CommField.add_comm (g 0)]
      _ = f 0 + (finSum (fun i => f i.succ) + (g 0 + finSum (fun i => g i.succ))) := by
            rw [CommField.add_assoc]
      _ = (f 0 + finSum (fun i => f i.succ)) + (g 0 + finSum (fun i => g i.succ)) := by
            rw [← CommField.add_assoc]

theorem finSum_neg : {n : Nat} → (f : Fin n → K) →
    finSum (fun i => -f i) = -finSum f
  | 0, _ => CommField.neg_zero.symm
  | _ + 1, f => by
    simp only [finSum]
    rw [finSum_neg (fun i => f i.succ), CommField.neg_add]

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
    finSum (fun i => finSum (fun j => f i j)) =
    finSum (fun j => finSum (fun i => f i j))
  | 0, _, _ => by
    simp only [finSum]
    exact finSum_zero.symm
  | _ + 1, _, f => by
    simp only [finSum]
    rw [finSum_swap (fun i j => f i.succ j), ← finSum_add]

/-- Kronecker delta on `Fin n`. -/
def kronecker {n : Nat} (i j : Fin n) : K :=
  if i = j then 1 else 0

theorem finSum_ite_eq : {n : Nat} → (j : Fin n) → (f : Fin n → K) →
    finSum (fun i => if i = j then f i else 0) = f j
  | 0, j, _ => Fin.elim0 j
  | _ + 1, j, f => by
    refine Fin.cases ?_ ?_ j
    · simp only [finSum, ↓reduceIte]
      have h0 : finSum (fun i : Fin _ => if i.succ = 0 then f i.succ else (0 : K)) = 0 := by
        rw [finSum_congr (g := fun _ => 0) (fun i => by simp [Fin.succ_ne_zero])]
        exact finSum_zero
      rw [h0, CommField.add_zero]
    · intro k
      simp only [finSum]
      have hne : (0 : Fin _) ≠ k.succ := (Fin.succ_ne_zero k).symm
      simp only [hne, ↓reduceIte]
      rw [CommField.zero_add]
      have hcongr :
          finSum (fun i : Fin _ => if i.succ = k.succ then f i.succ else (0 : K)) =
          finSum (fun i : Fin _ => if i = k then f i.succ else (0 : K)) := by
        apply finSum_congr
        intro i
        by_cases h : i = k
        · subst h; simp
        · have h' : i.succ ≠ k.succ := fun heq => h (Fin.succ_inj.mp heq)
          simp [h, h']
      rw [hcongr]
      exact finSum_ite_eq k (fun i => f i.succ)

theorem finSum_ite_eq' {n : Nat} (j : Fin n) (f : Fin n → K) :
    finSum (fun i => if j = i then f i else 0) = f j := by
  have h : finSum (fun i => if j = i then f i else 0) =
           finSum (fun i => if i = j then f i else 0) := by
    apply finSum_congr
    intro i
    by_cases hij : i = j
    · subst hij; simp
    · have hji : j ≠ i := fun h => hij h.symm
      simp [hij, hji]
  rw [h]
  exact finSum_ite_eq j f

theorem finSum_kronecker_mul {n : Nat} (j : Fin n) (f : Fin n → K) :
    finSum (fun i => kronecker i j * f i) = f j := by
  have h : finSum (fun i => kronecker i j * f i) =
           finSum (fun i => if i = j then f i else 0) := by
    apply finSum_congr
    intro i
    unfold kronecker
    by_cases hij : i = j
    · simp [hij, CommField.one_mul]
    · simp [hij, CommField.zero_mul]
  rw [h]
  exact finSum_ite_eq j f

theorem finSum_mul_kronecker {n : Nat} (j : Fin n) (f : Fin n → K) :
    finSum (fun i => f i * kronecker j i) = f j := by
  have h : finSum (fun i => f i * kronecker j i) =
           finSum (fun i => if j = i then f i else 0) := by
    apply finSum_congr
    intro i
    unfold kronecker
    by_cases hji : j = i
    · simp [hji, CommField.mul_one]
    · simp [hji, CommField.mul_zero]
  rw [h]
  exact finSum_ite_eq' j f

end FinSum

/-! ## 3. Finite Simple Graphs and the Vicinal Preorder -/

/-- A finite simple graph on vertex set `Fin n`. -/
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

/-- A vertex is isolated if it has no neighbors. -/
def IsIsolated (u : Fin n) : Prop := ∀ v, ¬ G.adj u v

/-- The vicinal preorder on `V(G)`: `w ≼_G u ↔ N_G(w) ⊆ N_G[u]`. -/
def VicinalLe (w u : Fin n) : Prop :=
  ∀ x : Fin n, G.adj w x → G.adj u x ∨ x = u

theorem vicinalLe_refl (u : Fin n) : G.VicinalLe u u := by
  intro x hx
  exact Or.inl hx

/-- **Lemma 1.1**: The vicinal relation `N_G(w) ⊆ N_G[u]` is transitive on every
finite simple graph, hence forms a preorder on `V(G)`. -/
theorem vicinalLe_trans {x y z : Fin n}
    (hxy : G.VicinalLe x y) (hyz : G.VicinalLe y z) : G.VicinalLe x z := by
  intro v hxv
  rcases hxy v hxv with hyv | rfl
  · exact hyz v hyv
  · -- Now `v = y`, so `G.adj x v`, hence `G.adj v x`.
    have hvx : G.adj v x := G.symm hxv
    rcases hyz x hvx with hzx | rfl
    · -- `G.adj z x`, so `G.adj x z`, hence by `hxy`, `G.adj v z ∨ z = v`.
      rcases hxy z (G.symm hzx) with hvz_adj | rfl
      · exact Or.inl (G.symm hvz_adj)
      · exact Or.inr rfl
    · -- `x = z`, so `G.adj z v`.
      exact Or.inl hxv

theorem vicinalLe_of_isolated {w u : Fin n} (hw : G.IsIsolated w) : G.VicinalLe w u := by
  intro x hwx
  exact False.elim (hw x hwx)

theorem not_vicinalLe_of_not_isolated_isolated {w u : Fin n}
    (hw : ¬ G.IsIsolated w) (hu : G.IsIsolated u) : ¬ G.VicinalLe w u := by
  intro hle
  apply hw
  intro x hwx
  rcases hle x hwx with hux | rfl
  · exact hu x hux
  · exact hu w (G.symm hwx)

/-- Two vertices are twins (vicinally equivalent) iff `w ≼_G u` and `u ≼_G w`. -/
def IsTwin (w u : Fin n) : Prop := G.VicinalLe w u ∧ G.VicinalLe u w

theorem isTwin_refl (u : Fin n) : G.IsTwin u u :=
  ⟨G.vicinalLe_refl u, G.vicinalLe_refl u⟩

theorem isTwin_symm {w u : Fin n} (h : G.IsTwin w u) : G.IsTwin u w :=
  ⟨h.2, h.1⟩

theorem isTwin_trans {x y z : Fin n} (hxy : G.IsTwin x y) (hyz : G.IsTwin y z) :
    G.IsTwin x z :=
  ⟨G.vicinalLe_trans hxy.1 hyz.1, G.vicinalLe_trans hyz.2 hxy.2⟩

/-- Twin characterization: distinct vertices are twins iff they are either true twins
(adjacent with equal closed neighborhoods) or false twins (non-adjacent with equal
open neighborhoods). -/
theorem isTwin_iff_true_or_false_twin {w u : Fin n} :
    G.IsTwin w u ↔
      (G.adj w u ∧ ∀ x, (G.adj w x ∨ x = w) ↔ (G.adj u x ∨ x = u)) ∨
      (¬ G.adj w u ∧ ∀ x, G.adj w x ↔ G.adj u x) := by
  constructor
  · rintro ⟨hwu, huw⟩
    by_cases hadj : G.adj w u
    · left
      refine ⟨hadj, fun x => ⟨?_, ?_⟩⟩
      · rintro (hwx | rfl)
        · exact hwu x hwx
        · exact Or.inl (G.symm hadj)
      · rintro (hux | rfl)
        · exact huw x hux
        · exact Or.inl hadj
    · right
      refine ⟨hadj, fun x => ⟨?_, ?_⟩⟩
      · intro hwx
        rcases hwu x hwx with hux | rfl
        · exact hux
        · exact False.elim (hadj hwx)
      · intro hux
        rcases huw x hux with hwx | rfl
        · exact hwx
        · exact False.elim (hadj (G.symm hux))
  · rintro (⟨_, hcl⟩ | ⟨_, hop⟩)
    · exact ⟨fun x hwx => (hcl x).mp (Or.inl hwx),
             fun x hux => (hcl x).mpr (Or.inl hux)⟩
    · exact ⟨fun x hwx => Or.inl ((hop x).mp hwx),
             fun x hux => Or.inl ((hop x).mpr hux)⟩

/-- `G` is twin-free iff `VicinalLe` is antisymmetric (a partial order). -/
def IsTwinFree : Prop := ∀ w u : Fin n, G.IsTwin w u → w = u

/-- The vicinal preorder is an antichain iff `w ≼_G u → w = u`. -/
def IsVicinalAntichain : Prop := ∀ w u : Fin n, G.VicinalLe w u → w = u

/-- The vicinal preorder is total iff every pair of vertices is comparable. -/
def IsVicinalTotal : Prop := ∀ u v : Fin n, G.VicinalLe u v ∨ G.VicinalLe v u

/-! ### Threshold Graph Characterization (Forbidden Induced `P_4`, `C_4`, `2K_2`) -/

/-- `G` contains an induced `P_4`: `a - b - c - d`. -/
def HasInducedP4 : Prop :=
  ∃ a b c d : Fin n,
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    G.adj a b ∧ G.adj b c ∧ G.adj c d ∧
    ¬ G.adj a c ∧ ¬ G.adj a d ∧ ¬ G.adj b d

/-- `G` contains an induced `C_4`: `a - b - c - d - a`. -/
def HasInducedC4 : Prop :=
  ∃ a b c d : Fin n,
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    G.adj a b ∧ G.adj b c ∧ G.adj c d ∧ G.adj d a ∧
    ¬ G.adj a c ∧ ¬ G.adj b d

/-- `G` contains an induced `2K_2`: disjoint edges `a - b` and `c - d`. -/
def HasInduced2K2 : Prop :=
  ∃ a b c d : Fin n,
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    G.adj a b ∧ G.adj c d ∧
    ¬ G.adj a c ∧ ¬ G.adj a d ∧ ¬ G.adj b c ∧ ¬ G.adj b d

/-- A graph is a threshold graph iff it has no induced `P_4`, `C_4`, or `2K_2`. -/
def IsThreshold : Prop :=
  ¬ G.HasInducedP4 ∧ ¬ G.HasInducedC4 ∧ ¬ G.HasInduced2K2

/-- **Chvátal–Hammer / Vicinal Characterization of Threshold Graphs**:
A finite simple graph is a threshold graph (free of induced `P_4`, `C_4`, `2K_2`)
if and only if its vicinal preorder is total. -/
theorem isThreshold_iff_vicinalTotal : G.IsThreshold ↔ G.IsVicinalTotal := by
  constructor
  · rintro ⟨hP4, hC4, h2K2⟩ u v
    by_cases huv : G.VicinalLe u v
    · exact Or.inl huv
    · by_cases hvu : G.VicinalLe v u
      · exact Or.inr hvu
      · exfalso
        -- Extract `x ∈ N(u) \ N[v]` and `y ∈ N(v) \ N[u]`.
        have hx_exists : ∃ x, G.adj u x ∧ ¬ G.adj v x ∧ x ≠ v :=
          Classical.byContradiction fun hno => huv fun x hux =>
            Classical.byContradiction fun hnot =>
              hno ⟨x, hux, fun h => hnot (Or.inl h), fun h => hnot (Or.inr h)⟩
        have hy_exists : ∃ y, G.adj v y ∧ ¬ G.adj u y ∧ y ≠ u :=
          Classical.byContradiction fun hno => hvu fun y hvy =>
            Classical.byContradiction fun hnot =>
              hno ⟨y, hvy, fun h => hnot (Or.inl h), fun h => hnot (Or.inr h)⟩
        rcases hx_exists with ⟨x, hux, hnvx, hxv⟩
        rcases hy_exists with ⟨y, hvy, hnuy, hyu⟩
        have hxu : x ≠ u := (G.ne_of_adj hux).symm
        have hyv : y ≠ v := (G.ne_of_adj hvy).symm
        have huv_ne : u ≠ v := by
          intro h; subst h; exact hnvx hux
        have hxy_ne : x ≠ y := by
          intro h; subst h; exact hnuy hux
        by_cases h_uv : G.adj u v
        · by_cases h_xy : G.adj x y
          · -- Induced C_4: x - u - v - y - x
            exact hC4 ⟨x, u, v, y, hxu, hxv, hxy_ne, huv_ne, hyu.symm, hyv.symm,
              G.symm hux, h_uv, hvy, G.symm h_xy,
              fun h => hnvx (G.symm h), hnuy⟩
          · -- Induced P_4: x - u - v - y
            exact hP4 ⟨x, u, v, y, hxu, hxv, hxy_ne, huv_ne, hyu.symm, hyv.symm,
              G.symm hux, h_uv, hvy,
              fun h => hnvx (G.symm h), h_xy, hnuy⟩
        · by_cases h_xy : G.adj x y
          · -- Induced P_4: u - x - y - v
            exact hP4 ⟨u, x, y, v, hxu.symm, hyu.symm, huv_ne, hxy_ne, hxv, hyv,
              hux, h_xy, G.symm hvy,
              hnuy, h_uv, fun h => hnvx (G.symm h)⟩
          · -- Induced 2K_2: (x - u) and (v - y)
            exact h2K2 ⟨x, u, v, y, hxu, hxv, hxy_ne, huv_ne, hyu.symm, hyv.symm,
              G.symm hux, hvy,
              fun h => hnvx (G.symm h), h_xy, h_uv, hnuy⟩
  · intro htot
    refine ⟨?_, ?_, ?_⟩
    · -- No induced P_4: a - b - c - d ⇒ b and c are incomparable
      rintro ⟨a, b, c, d, hab, hac, _, _, hbd, hcd, hab_e, _, hcd_e, hnac, _, hnbd⟩
      rcases htot b c with hbc | hcb
      · rcases hbc a (G.symm hab_e) with hca | rfl
        · exact hnac (G.symm hca)
        · exact hac rfl
      · rcases hcb d hcd_e with hbd_e | rfl
        · exact hnbd hbd_e
        · exact hbd rfl
    · -- No induced C_4: a - b - c - d - a ⇒ a and b are incomparable
      rintro ⟨a, b, c, d, _, hac, _, _, hbd, _, _, hbc_e, _, hda_e, hnac, hnbd⟩
      rcases htot a b with hab | hba
      · rcases hab d (G.symm hda_e) with hbd_e | rfl
        · exact hnbd hbd_e
        · exact hbd rfl
      · rcases hba c hbc_e with hac_e | rfl
        · exact hnac hac_e
        · exact hac rfl
    · -- No induced 2K_2: (a - b) and (c - d) ⇒ a and c are incomparable
      rintro ⟨a, b, c, d, _, _, had, hbc, _, _, hab_e, hcd_e, _, hnad, hnbc, _⟩
      rcases htot a c with hac | hca
      · rcases hac b hab_e with hcb_e | rfl
        · exact hnbc (G.symm hcb_e)
        · exact hbc rfl
      · rcases hca d hcd_e with had_e | rfl
        · exact hnad had_e
        · exact had rfl

/-! ### Girth ≥ 5 Antichain Criterion -/

/-- `G` is triangle-free (no `C_3`). -/
def IsTriangleFree : Prop :=
  ∀ u v w : Fin n, G.adj u v → G.adj v w → ¬ G.adj u w

/-- `G` is `C_4`-free (no 4-cycle, not necessarily induced). -/
def IsC4Free : Prop :=
  ∀ a b c d : Fin n, a ≠ c → b ≠ d →
    G.adj a b → G.adj b c → G.adj c d → ¬ G.adj d a

/-- Every vertex of `G` has degree at least 2 (two distinct neighbors). -/
def MinDegAtLeastTwo : Prop :=
  ∀ u : Fin n, ∃ x y : Fin n, x ≠ y ∧ G.adj u x ∧ G.adj u y

/-- **Girth ≥ 5 Corollary**: Every triangle-free, `C_4`-free graph with minimum degree ≥ 2
has an antichain vicinal preorder. -/
theorem girth_ge_five_vicinal_antichain
    (hC3 : G.IsTriangleFree) (hC4 : G.IsC4Free) (hdeg : G.MinDegAtLeastTwo) :
    G.IsVicinalAntichain := by
  intro w u hwu
  refine Classical.byContradiction fun hne => ?_
  rcases hdeg w with ⟨x, y, hxy, hwx, hwy⟩
  by_cases hadj : G.adj w u
  · -- Pick a neighbor of `w` distinct from `u`
    by_cases hxu : x = u
    · have hyu : y ≠ u := fun h => hxy (hxu.trans h.symm)
      rcases hwu y hwy with huy | rfl
      · exact hC3 w u y hadj huy hwy
      · exact hyu rfl
    · rcases hwu x hwx with hux | rfl
      · exact hC3 w u x hadj hux hwx
      · exact hxu rfl
  · -- Neither `x` nor `y` can equal `u`, so `w - x - u - y - w` is a `C_4`.
    have hux : G.adj u x := by
      rcases hwu x hwx with h | rfl
      · exact h
      · exact False.elim (hadj hwx)
    have huy : G.adj u y := by
      rcases hwu y hwy with h | rfl
      · exact h
      · exact False.elim (hadj hwy)
    exact hC4 w x u y hne hxy hwx (G.symm hux) huy (G.symm hwy)

/-! ### Graph Connectivity -/

/-- Reachability (reflexive-transitive closure of `G.adj`). -/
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
  | refl _ => exact Reachable.refl _
  | step hadj _ ih => exact G.reachable_trans ih (Reachable.step (G.symm hadj) (Reachable.refl _))

/-- A graph is connected iff every pair of vertices is mutually reachable. -/
def IsConnected : Prop := ∀ u v : Fin n, G.Reachable u v

end SimpleGraph

end GraphLie
