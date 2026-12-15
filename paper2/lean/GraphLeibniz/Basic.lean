/-!
# Foundations: Fields, Finite Sums, Simple Graphs, Vicinal Preorder, and Triangles

This file establishes the zero-dependency foundations for our formalization of
adjoint Leibniz cohomology, Pirashvili splitting, equivariant symmetric maps,
and graded deformations of Dani–Mainkar graph Lie algebras:
- `CommField K`: commutative field of arbitrary characteristic (including char 2).
- `FieldNotTwo K`: commutative field with `1 + 1 ≠ 0`.
- `finSum`: finite summation over `Fin n`.
- `SimpleGraph n`: finite simple graphs on `Fin n`, vicinal preorder `VicinalLe`,
  antichains, triangle-freeness, girth ≥ 5 antichain criterion, and connectivity.
-/

namespace GraphLeibniz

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

theorem eq_neg_of_add_eq_zero {a b : K} (h : a + b = 0) : a = -b := by
  have := neg_eq_of_add_eq_zero (add_comm a b ▸ h)
  exact this.symm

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

theorem add_add_add_comm (a b c d : K) : (a + b) + (c + d) = (a + c) + (b + d) := by
  calc (a + b) + (c + d)
      = a + (b + (c + d)) := add_assoc _ _ _
    _ = a + ((b + c) + d) := by rw [← add_assoc b c d]
    _ = a + ((c + b) + d) := by rw [add_comm b c]
    _ = a + (c + (b + d)) := by rw [add_assoc c b d]
    _ = (a + c) + (b + d) := by rw [← add_assoc]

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

theorem sub_zero (a : K) : a - 0 = a := by
  rw [sub_eq_add_neg, neg_zero, add_zero]

theorem zero_sub (a : K) : 0 - a = -a := by
  rw [sub_eq_add_neg, zero_add]

theorem neg_sub (a b : K) : -(a - b) = b - a := by
  rw [sub_eq_add_neg, neg_add, neg_neg, add_comm, ← sub_eq_add_neg]

theorem eq_of_sub_eq_zero {a b : K} (h : a - b = 0) : a = b := by
  rw [sub_eq_add_neg] at h
  have := congrArg (· + b) h
  rw [add_assoc, neg_add_cancel, add_zero, zero_add] at this
  exact this

theorem sub_eq_zero_iff (a b : K) : a - b = 0 ↔ a = b :=
  ⟨eq_of_sub_eq_zero, fun h => h ▸ sub_self a⟩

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

theorem half_mul_add_self (a : K) : half * (a + a) = a := by
  rw [left_distrib, half_add_half]

theorem half_mul_add_sub (a b : K) :
    half * (a + b) + half * (a - b) = a := by
  rw [← left_distrib, sub_eq_add_neg]
  have h : (a + b) + (a + -b) = a + a := by
    calc (a + b) + (a + -b)
        = (a + a) + (b + -b) := add_add_add_comm a b a (-b)
      _ = (a + a) + 0 := by rw [add_neg_cancel]
      _ = a + a := add_zero _
  rw [h, half_mul_add_self]

end FieldNotTwo

/-! ## 2. Finite Sums over `Fin n` -/

section FinSum

variable {K : Type u} [CommField K]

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
    exact CommField.add_add_add_comm _ _ _ _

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

/-! ## 3. Finite Simple Graphs, Vicinal Preorder, Triangles, and Connectivity -/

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

theorem fin_lt_or_gt {a b : Fin n} (h : a ≠ b) : a < b ∨ b < a :=
  Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne h)

def IsIsolated (u : Fin n) : Prop := ∀ v, ¬ G.adj u v

def VicinalLe (w u : Fin n) : Prop :=
  ∀ x : Fin n, G.adj w x → G.adj u x ∨ x = u

theorem vicinalLe_refl (u : Fin n) : G.VicinalLe u u :=
  fun _ hx => Or.inl hx

theorem vicinalLe_trans {x y z : Fin n}
    (hxy : G.VicinalLe x y) (hyz : G.VicinalLe y z) : G.VicinalLe x z := by
  intro v hxv
  rcases hxy v hxv with hyv | rfl
  · exact hyz v hyv
  · have hvx : G.adj v x := G.symm hxv
    rcases hyz x hvx with hzx | rfl
    · rcases hxy z (G.symm hzx) with hvz_adj | rfl
      · exact Or.inl (G.symm hvz_adj)
      · exact Or.inr rfl
    · exact Or.inl hxv

def IsVicinalAntichain : Prop := ∀ w u : Fin n, G.VicinalLe w u → w = u

/-- Ordered triangle `u < v < w` in `G`. -/
def IsOrderedTriangle (u v w : Fin n) : Prop :=
  u < v ∧ v < w ∧ G.adj u v ∧ G.adj v w ∧ G.adj u w

/-- `G` is triangle-free (contains no 3-cycle). -/
def IsTriangleFree : Prop :=
  ∀ u v w : Fin n, G.adj u v → G.adj v w → ¬ G.adj u w

theorem isTriangleFree_iff_no_orderedTriangle :
    G.IsTriangleFree ↔ ∀ u v w : Fin n, ¬ G.IsOrderedTriangle u v w := by
  constructor
  · intro htf u v w ⟨_, _, huv, hvw, huw⟩
    exact htf u v w huv hvw huw
  · intro hno u v w huv hvw huw
    have hne_uv : u ≠ v := G.ne_of_adj huv
    have hne_vw : v ≠ w := G.ne_of_adj hvw
    have hne_uw : u ≠ w := G.ne_of_adj huw
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne_uv) with h1 | h1
    · rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne_vw) with h2 | h2
      · exact hno u v w ⟨h1, h2, huv, hvw, huw⟩
      · rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne_uw) with h3 | h3
        · exact hno u w v ⟨h3, h2, huw, G.symm hvw, huv⟩
        · exact hno w u v ⟨h3, h1, G.symm huw, huv, G.symm hvw⟩
    · rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne_uw) with h2 | h2
      · exact hno v u w ⟨h1, h2, G.symm huv, huw, hvw⟩
      · rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne_vw) with h3 | h3
        · exact hno v w u ⟨h3, h2, hvw, G.symm huw, G.symm huv⟩
        · exact hno w v u ⟨h3, h1, G.symm hvw, G.symm huv, G.symm huw⟩

def IsC4Free : Prop :=
  ∀ a b c d : Fin n, a ≠ c → b ≠ d →
    G.adj a b → G.adj b c → G.adj c d → ¬ G.adj d a

def MinDegAtLeastTwo : Prop :=
  ∀ u : Fin n, ∃ x y : Fin n, x ≠ y ∧ G.adj u x ∧ G.adj u y

/-- No edge of `G` forms an isolated `K_2` component: every edge has an endpoint of degree ≥ 2. -/
def HasNoIsolatedEdge : Prop :=
  ∀ u v : Fin n, G.adj u v → (∃ x : Fin n, x ≠ v ∧ G.adj u x) ∨ (∃ y : Fin n, y ≠ u ∧ G.adj v y)

theorem hasNoIsolatedEdge_of_minDegAtLeastTwo (hdeg : G.MinDegAtLeastTwo) :
    G.HasNoIsolatedEdge := by
  intro u v _
  rcases hdeg u with ⟨x, y, hxy, hux, huy⟩
  by_cases hxv : x = v
  · exact Or.inl ⟨y, fun hy => hxy (hxv.trans hy.symm), huy⟩
  · exact Or.inl ⟨x, hxv, hux⟩

/-- Every graph whose vicinal preorder is an antichain automatically has no isolated edges:
if `{u, v} ∈ E` and `u` had no neighbor other than `v`, then `N_G(u) = {v} ⊆ N_G[v]`,
so `u ≼_G v` with `u ≠ v`, contradicting the antichain property. -/
theorem hasNoIsolatedEdge_of_vicinalAntichain (hant : G.IsVicinalAntichain) :
    G.HasNoIsolatedEdge := by
  intro u v huv
  refine Or.inl (Classical.byContradiction fun hno => ?_)
  have hle : G.VicinalLe u v := fun w huw =>
    Classical.byContradiction fun hnot =>
      hno ⟨w, fun hwv => hnot (Or.inr hwv), huw⟩
  exact G.ne_of_adj huv (hant u v hle)

/-- Every graph with at least two vertices whose vicinal preorder is an antichain has
minimum degree `δ(G) ≥ 2`. -/
theorem minDegAtLeastTwo_of_vicinalAntichain (hn : 2 ≤ n) (hant : G.IsVicinalAntichain) :
    G.MinDegAtLeastTwo := by
  intro u
  have hv_ex : ∃ v : Fin n, v ≠ u := by
    by_cases h0 : u.val = 0
    · exact ⟨⟨1, Nat.lt_of_lt_of_le (by decide) hn⟩, fun h => Nat.one_ne_zero ((congrArg Fin.val h).trans h0)⟩
    · exact ⟨⟨0, Nat.lt_of_lt_of_le (by decide) hn⟩, fun h => h0 (congrArg Fin.val h).symm⟩
  rcases hv_ex with ⟨v, hvu⟩
  have hx_ex : ∃ x : Fin n, G.adj u x :=
    Classical.byContradiction fun hno =>
      hvu.symm (hant u v fun w huw => False.elim (hno ⟨w, huw⟩))
  rcases hx_ex with ⟨x, hux⟩
  have hy_ex : ∃ y : Fin n, y ≠ x ∧ G.adj u y :=
    Classical.byContradiction fun hno =>
      G.ne_of_adj hux (hant u x fun w huw =>
        Classical.byContradiction fun hnot => hno ⟨w, fun hwx => hnot (Or.inr hwx), huw⟩)
  rcases hy_ex with ⟨y, hyx, huy⟩
  exact ⟨x, y, hyx.symm, hux, huy⟩

theorem girth_ge_five_vicinal_antichain
    (hC3 : G.IsTriangleFree) (hC4 : G.IsC4Free) (hdeg : G.MinDegAtLeastTwo) :
    G.IsVicinalAntichain := by
  intro w u hwu
  refine Classical.byContradiction fun hne => ?_
  rcases hdeg w with ⟨x, y, hxy, hwx, hwy⟩
  by_cases hadj : G.adj w u
  · by_cases hxu : x = u
    · have hyu : y ≠ u := fun h => hxy (hxu.trans h.symm)
      rcases hwu y hwy with huy | rfl
      · exact hC3 w u y hadj huy hwy
      · exact hyu rfl
    · rcases hwu x hwx with hux | rfl
      · exact hC3 w u x hadj hux hwx
      · exact hxu rfl
  · have hux : G.adj u x := by
      rcases hwu x hwx with h | rfl
      · exact h
      · exact False.elim (hadj hwx)
    have huy : G.adj u y := by
      rcases hwu y hwy with h | rfl
      · exact h
      · exact False.elim (hadj hwy)
    exact hC4 w x u y hne hxy hwx (G.symm hux) huy (G.symm hwy)

/-- Disjunctive vicinal relation `w ≼^∪_G (b, c)`: `N_G(w) ⊆ N_G[b] ∪ N_G[c]`. -/
def DisjVicinalLe (w b c : Fin n) : Prop :=
  ∀ x : Fin n, G.adj w x → G.adj b x ∨ x = b ∨ G.adj c x ∨ x = c

theorem disjVicinalLe_left (b c : Fin n) : G.DisjVicinalLe b b c :=
  fun _ hbx => Or.inl hbx

theorem disjVicinalLe_right (b c : Fin n) : G.DisjVicinalLe c b c :=
  fun _ hcx => Or.inr (Or.inr (Or.inl hcx))

/-- Minimum degree `δ(G) ≥ 3`: every vertex has at least three pairwise distinct neighbors. -/
def MinDegAtLeastThree : Prop :=
  ∀ u : Fin n, ∃ x y z : Fin n,
    x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ G.adj u x ∧ G.adj u y ∧ G.adj u z

/-- In any graph of girth `≥ 5` and minimum degree `δ(G) ≥ 3`,
`N_G(w) ⊆ N_G[b] ∪ N_G[c]` holds if and only if `w = b ∨ w = c`. -/
theorem girth_ge_five_minDeg3_disjVicinal_iff
    (hC3 : G.IsTriangleFree) (hC4 : G.IsC4Free) (hdeg3 : G.MinDegAtLeastThree)
    (b c w : Fin n) :
    G.DisjVicinalLe w b c ↔ w = b ∨ w = c := by
  constructor
  · intro hdisj
    refine Classical.byContradiction fun hne => ?_
    have hwb : w ≠ b := fun h => hne (Or.inl h)
    have hwc : w ≠ c := fun h => hne (Or.inr h)
    -- Helper: two distinct neighbors of `w` cannot both lie in `N_G[u]` when `w ≠ u`
    have hno2 : ∀ {u p q : Fin n}, w ≠ u → p ≠ q →
        G.adj w p → G.adj w q →
        (G.adj u p ∨ p = u) → (G.adj u q ∨ q = u) → False := by
      intro u p q hwu hpq hwp hwq hp hq
      rcases hp with hup | rfl
      · rcases hq with huq | rfl
        · exact hC4 w p u q hwu hpq hwp (G.symm hup) huq (G.symm hwq)
        · exact hC3 w q p hwq hup hwp
      · rcases hq with huq | rfl
        · exact hC3 w p q hwp huq hwq
        · exact hpq rfl
    rcases hdeg3 w with ⟨x, y, z, hxy, hxz, hyz, hwx, hwy, hwz⟩
    have hx : (G.adj b x ∨ x = b) ∨ (G.adj c x ∨ x = c) := by
      rcases hdisj x hwx with h1 | h2 | h3 | h4
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr h2)
      · exact Or.inr (Or.inl h3)
      · exact Or.inr (Or.inr h4)
    have hy : (G.adj b y ∨ y = b) ∨ (G.adj c y ∨ y = c) := by
      rcases hdisj y hwy with h1 | h2 | h3 | h4
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr h2)
      · exact Or.inr (Or.inl h3)
      · exact Or.inr (Or.inr h4)
    have hz : (G.adj b z ∨ z = b) ∨ (G.adj c z ∨ z = c) := by
      rcases hdisj z hwz with h1 | h2 | h3 | h4
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr h2)
      · exact Or.inr (Or.inl h3)
      · exact Or.inr (Or.inr h4)
    rcases hx with hxb | hxc <;> rcases hy with hyb | hyc <;> rcases hz with hzb | hzc
    · exact hno2 hwb hxy hwx hwy hxb hyb
    · exact hno2 hwb hxy hwx hwy hxb hyb
    · exact hno2 hwb hxz hwx hwz hxb hzb
    · exact hno2 hwc hyz hwy hwz hyc hzc
    · exact hno2 hwb hyz hwy hwz hyb hzb
    · exact hno2 hwc hxz hwx hwz hxc hzc
    · exact hno2 hwc hxy hwx hwy hxc hyc
    · exact hno2 hwc hxy hwx hwy hxc hyc
  · rintro (rfl | rfl)
    · exact G.disjVicinalLe_left _ _
    · exact G.disjVicinalLe_right _ _

/-! ### Graph Connectivity -/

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

def IsConnected : Prop := ∀ u v : Fin n, G.Reachable u v

end SimpleGraph

end GraphLeibniz
