/-!
# Foundations for Paper 6: Commutative Fields, Simple Graphs, and Local Hubs

Zero-dependency Lean 4.36.0 foundations for filtered deformations of Dani-Mainkar
graph Lie algebras. Separates field characteristic hypotheses cleanly:
- `CommField K`: arbitrary characteristic (including char 2 and char 3)
- `FieldNotTwo K`: characteristic != 2 (`1 + 1 != 0`)
- `FieldNotThree K`: characteristic != 3 (`1 + 1 + 1 != 0`)
- `FieldNotFive K`: characteristic != 5 (`1 + 1 + 1 + 1 + 1 != 0`)
- `CharTwo K`: characteristic 2 (`1 + 1 = 0`)
- `CharThree K`: characteristic 3 (`1 + 1 + 1 = 0`)
-/

namespace GraphDeform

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

/-- Commutative field of characteristic != 2. -/
class FieldNotTwo (K : Type u) extends CommField K where
  two_ne_zero : (1 : K) + 1 ≠ 0

/-- Commutative field of characteristic != 3. -/
class FieldNotThree (K : Type u) extends CommField K where
  three_ne_zero : (1 : K) + 1 + 1 ≠ 0

/-- Commutative field of characteristic != 5. -/
class FieldNotFive (K : Type u) extends CommField K where
  five_ne_zero : (1 : K) + 1 + 1 + 1 + 1 ≠ 0

/-- Commutative field of characteristic 2. -/
class CharTwo (K : Type u) extends CommField K where
  two_eq_zero : (1 : K) + 1 = 0

/-- Commutative field of characteristic 3. -/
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

theorem sub_eq_zero_iff (a b : K) : a - b = 0 ↔ a = b := by
  constructor
  · intro h
    have h1 : (a - b) + b = 0 + b := congrArg (· + b) h
    rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero, zero_add] at h1
    exact h1
  · intro h; rw [h, sub_self]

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

theorem eq_zero_of_mul_left_eq_zero {c a : K} (hc : c ≠ 0) (h : c * a = 0) : a = 0 := by
  have h1 : inv c * (c * a) = inv c * 0 := congrArg (inv c * ·) h
  rw [mul_zero, ← mul_assoc, mul_comm (inv c) c, mul_inv_cancel c hc, one_mul] at h1
  exact h1

end CommField

namespace FieldNotTwo

variable {K : Type u} [FieldNotTwo K]

theorem eq_zero_of_add_self_eq_zero {a : K} (h : a + a = 0) : a = 0 := by
  apply CommField.eq_zero_of_mul_left_eq_zero (c := (1 : K) + 1) two_ne_zero
  rw [CommField.right_distrib, CommField.one_mul, h]

end FieldNotTwo

namespace FieldNotThree

variable {K : Type u} [FieldNotThree K]

theorem eq_zero_of_add_three_eq_zero {a : K} (h : a + a + a = 0) : a = 0 := by
  apply CommField.eq_zero_of_mul_left_eq_zero (c := (1 : K) + 1 + 1) three_ne_zero
  rw [CommField.right_distrib, CommField.right_distrib, CommField.one_mul, h]

end FieldNotThree

namespace CommField

variable {K : Type u} [CommField K]

theorem neg_eq_zero_iff (a : K) : -a = 0 ↔ a = 0 := by
  constructor
  · intro h; rw [← neg_neg a, h, neg_zero]
  · intro h; rw [h, neg_zero]

end CommField

/-! ### Finite sums over `Fin n` and `List α` -/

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
  have h1 : finSum (fun i => f i - g i) = finSum (fun i => f i + -(g i)) :=
    finSum_congr (fun i => CommField.sub_eq_add_neg (f i) (g i))
  rw [h1, finSum_add, finSum_neg, ← CommField.sub_eq_add_neg]

theorem finSum_mul_left : {n : Nat} → (c : K) → (f : Fin n → K) →
    finSum (fun i => c * f i) = c * finSum f
  | 0, c, _ => (CommField.mul_zero c).symm
  | _ + 1, c, f => by
    simp only [finSum]
    rw [finSum_mul_left c (fun i => f i.succ), ← CommField.left_distrib]

theorem finSum_mul_right : {n : Nat} → (f : Fin n → K) → (c : K) →
    finSum (fun i => f i * c) = finSum f * c
  | 0, _, c => (CommField.zero_mul c).symm
  | _ + 1, f, c => by
    simp only [finSum]
    rw [finSum_mul_right (fun i => f i.succ) c, ← CommField.right_distrib]

theorem finSum_ite_eq : {n : Nat} → (j : Fin n) → (a : K) →
    finSum (fun i : Fin n => if i = j then a else 0) = a
  | 0, j, _ => Fin.elim0 j
  | n + 1, j, a => by
    refine Fin.cases ?_ ?_ j
    · simp only [finSum, ↓reduceIte]
      have h0 : finSum (fun i : Fin n => if i.succ = (0 : Fin (n + 1)) then a else 0) =
                finSum (fun _ : Fin n => (0 : K)) :=
        finSum_congr (fun i => by simp [Fin.succ_ne_zero i])
      rw [h0, finSum_zero, CommField.add_zero]
    · intro j'
      simp only [finSum]
      have hne0 : (0 : Fin (n + 1)) ≠ j'.succ := (Fin.succ_ne_zero j').symm
      simp only [hne0, ↓reduceIte]
      rw [CommField.zero_add]
      have hc : finSum (fun i : Fin n => if i.succ = j'.succ then a else 0) =
                finSum (fun i : Fin n => if i = j' then a else 0) :=
        finSum_congr (fun i => by
          by_cases h : i = j'
          · subst h; simp
          · have h' : i.succ ≠ j'.succ := fun hs => h (Fin.succ_inj.mp hs)
            simp [h, h'])
      rw [hc, finSum_ite_eq j' a]

theorem finSum_ite_eq' {n : Nat} (j : Fin n) (a : K) :
    finSum (fun i : Fin n => if j = i then a else 0) = a := by
  have hc : finSum (fun i : Fin n => if j = i then a else 0) =
            finSum (fun i : Fin n => if i = j then a else 0) :=
    finSum_congr (fun i => by
      by_cases h : i = j
      · subst h; simp
      · have h' : j ≠ i := Ne.symm h
        simp [h, h'])
  rw [hc]
  exact finSum_ite_eq j a

theorem finSum_swap : {m n : Nat} → (f : Fin m → Fin n → K) →
    finSum (fun i => finSum (fun j => f i j)) = finSum (fun j => finSum (fun i => f i j))
  | 0, _, _ => (finSum_zero).symm
  | m + 1, n, f => by
    simp only [finSum]
    rw [finSum_swap (fun i j => f i.succ j), ← finSum_add]

def listSum : List α → (α → K) → K
  | [], _ => 0
  | x :: xs, f => f x + listSum xs f

theorem listSum_zero (l : List α) : listSum l (fun _ => (0 : K)) = 0 := by
  induction l with
  | nil => rfl
  | cons _ xs ih => simp only [listSum]; rw [ih, CommField.zero_add]

theorem listSum_congr (l : List α) {f g : α → K} (h : ∀ x, f x = g x) :
    listSum l f = listSum l g := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [listSum]; rw [h x, ih]

theorem listSum_add (l : List α) (f g : α → K) :
    listSum l (fun x => f x + g x) = listSum l f + listSum l g := by
  induction l with
  | nil => exact (CommField.zero_add 0).symm
  | cons x xs ih =>
    simp only [listSum]
    rw [ih]
    exact CommField.add_add_add_comm _ _ _ _

theorem listSum_neg (l : List α) (f : α → K) :
    listSum l (fun x => -(f x)) = -(listSum l f) := by
  induction l with
  | nil => exact CommField.neg_zero.symm
  | cons x xs ih => simp only [listSum]; rw [ih, CommField.neg_add]

theorem listSum_sub (l : List α) (f g : α → K) :
    listSum l (fun x => f x - g x) = listSum l f - listSum l g := by
  rw [listSum_congr l (fun x => CommField.sub_eq_add_neg (f x) (g x)),
      listSum_add, listSum_neg, ← CommField.sub_eq_add_neg]

theorem listSum_mul_left (l : List α) (c : K) (f : α → K) :
    listSum l (fun x => c * f x) = c * listSum l f := by
  induction l with
  | nil => exact (CommField.mul_zero c).symm
  | cons x xs ih => simp only [listSum]; rw [ih, ← CommField.left_distrib]

theorem listSum_mul_right (l : List α) (f : α → K) (c : K) :
    listSum l (fun x => f x * c) = listSum l f * c := by
  induction l with
  | nil => exact (CommField.zero_mul c).symm
  | cons x xs ih => simp only [listSum]; rw [ih, ← CommField.right_distrib]

theorem listSum_swap (l₁ : List α) (l₂ : List β) (f : α → β → K) :
    listSum l₁ (fun a => listSum l₂ (fun b => f a b)) =
    listSum l₂ (fun b => listSum l₁ (fun a => f a b)) := by
  induction l₁ with
  | nil => exact (listSum_zero l₂).symm
  | cons a as ih =>
    simp only [listSum]
    rw [ih, ← listSum_add]

theorem listSum_finSum (l : List α) {n : Nat} (f : α → Fin n → K) :
    listSum l (fun a => finSum (fun i => f a i)) =
    finSum (fun i => listSum l (fun a => f a i)) := by
  induction l with
  | nil => exact (finSum_zero).symm
  | cons a as ih =>
    simp only [listSum]
    rw [ih, ← finSum_add]

theorem listSum_ite_eq [DecidableEq α] (l : List α) (hnd : l.Nodup) (y : α) (hmem : y ∈ l) (a : K) :
    listSum l (fun x => if x = y then a else 0) = a := by
  induction l with
  | nil => cases hmem
  | cons x xs ih =>
    have ⟨hx_not_in, hnd_xs⟩ := List.nodup_cons.mp hnd
    simp only [listSum]
    by_cases hxy : x = y
    · subst hxy
      simp only [↓reduceIte]
      have h0 : ∀ (zs : List α), x ∉ zs → listSum zs (fun z => if z = x then a else 0) = 0 := by
        intro zs hnotin
        induction zs with
        | nil => rfl
        | cons z zs' ihz =>
          have hzx : z ≠ x := fun h => hnotin (h ▸ List.Mem.head zs')
          have hx_not_zs' : x ∉ zs' := fun h => hnotin (List.Mem.tail z h)
          simp only [listSum, hzx, ↓reduceIte]
          rw [ihz hx_not_zs', CommField.zero_add]
      rw [h0 xs hx_not_in, CommField.add_zero]
    · simp only [hxy, ↓reduceIte]
      rw [CommField.zero_add]
      have hmem_xs : y ∈ xs := by
        cases hmem with
        | head => exact absurd rfl hxy
        | tail _ h => exact h
      exact ih hnd_xs hmem_xs

end FinSum

/-! ### Simple Graphs, Edges, and Graph-Theoretic Predicates -/

/-- A finite simple undirected graph on `Fin n`. -/
structure SimpleGraph (n : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ u v, adj u v = adj v u
  loopless : ∀ u, adj u u = false

namespace SimpleGraph

variable {n : Nat} (G : SimpleGraph n)

theorem ne_of_adj {u v : Fin n} (h : G.adj u v = true) : u ≠ v := by
  intro heq; subst heq; rw [G.loopless] at h; cases h

/-- Oriented canonical edge of `G`: a pair `(u, v)` with `u < v` and `adj u v = true`. -/
abbrev Edge := { p : Fin n × Fin n // p.1.val < p.2.val ∧ G.adj p.1 p.2 = true }

/-- All canonical edges of `G` as a duplicate-free list. -/
def allEdgesList : List (Edge G) :=
  (List.finRange n).flatMap fun u =>
    (List.finRange n).filterMap fun v =>
      if h : u.val < v.val ∧ G.adj u v = true then some ⟨(u, v), h⟩ else none

theorem mem_allEdgesList (e : Edge G) : e ∈ G.allEdgesList := by
  rcases e with ⟨⟨u, v⟩, huv, hadj⟩
  unfold allEdgesList
  rw [List.mem_flatMap]
  refine ⟨u, List.mem_finRange u, ?_⟩
  rw [List.mem_filterMap]
  refine ⟨v, List.mem_finRange v, ?_⟩
  simp [huv, hadj]

private theorem nodup_append_of_disjoint {α : Type _} {l₁ l₂ : List α}
    (h1 : l₁.Nodup) (h2 : l₂.Nodup) (hdisj : ∀ x, x ∈ l₁ → x ∉ l₂) :
    (l₁ ++ l₂).Nodup := by
  induction l₁ with
  | nil => exact h2
  | cons a as ih =>
    have ⟨ha, has⟩ := List.nodup_cons.mp h1
    rw [List.cons_append]
    refine List.nodup_cons.mpr ⟨?_, ih has (fun x hx => hdisj x (List.Mem.tail a hx))⟩
    intro hmem
    rcases List.mem_append.mp hmem with h | h
    · exact ha h
    · exact hdisj a (List.Mem.head as) h

theorem allEdgesList_nodup : G.allEdgesList.Nodup := by
  unfold allEdgesList
  have hrow : ∀ u : Fin n,
      ((List.finRange n).filterMap fun v =>
        if h : u.val < v.val ∧ G.adj u v = true then some (⟨(u, v), h⟩ : Edge G) else none).Nodup := by
    intro u
    suffices hgen : ∀ (l : List (Fin n)), l.Nodup →
        (l.filterMap fun v =>
          if h : u.val < v.val ∧ G.adj u v = true then some (⟨(u, v), h⟩ : Edge G) else none).Nodup by
      exact hgen (List.finRange n) (List.nodup_finRange n)
    intro l hnd
    induction l with
    | nil => exact List.nodup_nil
    | cons v vs ih =>
      have ⟨hv, hvs⟩ := List.nodup_cons.mp hnd
      simp only [List.filterMap_cons]
      by_cases h : u.val < v.val ∧ G.adj u v = true
      · simp only [h]
        refine List.nodup_cons.mpr ⟨?_, ih hvs⟩
        intro hmem
        rw [List.mem_filterMap] at hmem
        rcases hmem with ⟨v', hv', heq⟩
        split at heq
        · simp only [Option.some.injEq, Subtype.mk.injEq, Prod.mk.injEq] at heq
          exact hv (heq.2 ▸ hv')
        · cases heq
      · simp only [h]
        exact ih hvs
  have hfst : ∀ (u : Fin n) (e : Edge G),
      e ∈ ((List.finRange n).filterMap fun v =>
        if h : u.val < v.val ∧ G.adj u v = true then some (⟨(u, v), h⟩ : Edge G) else none) →
      e.val.1 = u := by
    intro u e hmem
    rw [List.mem_filterMap] at hmem
    rcases hmem with ⟨v, _, heq⟩
    split at heq
    · simp only [Option.some.injEq] at heq
      exact congrArg (fun x => x.val.1) heq.symm
    · cases heq
  suffices hgen : ∀ (l : List (Fin n)), l.Nodup →
      (l.flatMap fun u =>
        (List.finRange n).filterMap fun v =>
          if h : u.val < v.val ∧ G.adj u v = true then some (⟨(u, v), h⟩ : Edge G) else none).Nodup by
    exact hgen (List.finRange n) (List.nodup_finRange n)
  intro l hnd_u
  induction l with
  | nil => exact List.nodup_nil
  | cons u us ih =>
    have ⟨hu, hus⟩ := List.nodup_cons.mp hnd_u
    simp only [List.flatMap_cons]
    refine nodup_append_of_disjoint (hrow u) (ih hus) ?_
    intro e he1 he2
    rw [List.mem_flatMap] at he2
    rcases he2 with ⟨u', hu', he2'⟩
    have h1 := hfst u e he1
    have h2 := hfst u' e he2'
    exact hu ((h1.symm.trans h2) ▸ hu')

/-- Minimum degree at least 1 (`delta(G) >= 1`). -/
def minDegGeOne : Prop :=
  ∀ u : Fin n, ∃ v : Fin n, G.adj u v = true

/-- Minimum degree at least 2 (`delta(G) >= 2`). -/
def minDegGeTwo : Prop :=
  ∀ u : Fin n, ∃ v₁ v₂ : Fin n, v₁ ≠ v₂ ∧ G.adj u v₁ = true ∧ G.adj u v₂ = true

/-- Triangle-free graph (`K_3`-free). -/
def IsTriangleFree : Prop :=
  ∀ u v w : Fin n, G.adj u v = true → G.adj v w = true → G.adj u w = false

/-- Universal vertex (`deg(u) = n - 1`). -/
def IsUniversal (u : Fin n) : Prop :=
  ∀ v : Fin n, v ≠ u → G.adj u v = true

/-- Reachability avoiding a forbidden vertex predicate `avoid`. -/
inductive ReachableAvoid (avoid : Fin n → Prop) (u : Fin n) : Fin n → Prop where
  | refl (hu : ¬ avoid u) : ReachableAvoid avoid u u
  | step {v w : Fin n} (huv : ReachableAvoid avoid u v)
      (hadj : G.adj v w = true) (hw : ¬ avoid w) : ReachableAvoid avoid u w

theorem ReachableAvoid.trans {avoid : Fin n → Prop} {u v w : Fin n}
    (h1 : G.ReachableAvoid avoid u v) (h2 : G.ReachableAvoid avoid v w) :
    G.ReachableAvoid avoid u w := by
  induction h2 with
  | refl _ => exact h1
  | step _ hadj hw ih => exact ReachableAvoid.step ih hadj hw

theorem ReachableAvoid.not_avoid_right {avoid : Fin n → Prop} {u v : Fin n}
    (h : G.ReachableAvoid avoid u v) : ¬ avoid v := by
  cases h with
  | refl hu => exact hu
  | step _ _ hw => exact hw

theorem ReachableAvoid.symm {avoid : Fin n → Prop} {u v : Fin n}
    (h : G.ReachableAvoid avoid u v) : G.ReachableAvoid avoid v u := by
  induction h with
  | refl hu => exact ReachableAvoid.refl hu
  | @step v w huv hadj hw ih =>
    have hstep : G.ReachableAvoid avoid w v :=
      ReachableAvoid.step (ReachableAvoid.refl hw) (G.symm v w ▸ hadj) (ReachableAvoid.not_avoid_right G huv)
    exact ReachableAvoid.trans G hstep ih

/-- Graph connectivity (all pairs reachable avoiding nothing). -/
def IsConnected : Prop :=
  ∀ u v : Fin n, G.ReachableAvoid (fun _ => False) u v

/-- Local hub pair `(x, Q)`: `Q` is a connected component of `G - x` contained in `N_G(x)`. -/
structure IsLocalHub (x : Fin n) (Q : Fin n → Prop) : Prop where
  nonempty : ∃ u, Q u
  not_mem : ¬ Q x
  closed : ∀ u v, Q u → v ≠ x → G.adj u v = true → Q v
  connected : ∀ u v, Q u → Q v → G.ReachableAvoid (· = x) u v
  in_nbhd : ∀ u, Q u → G.adj x u = true

/-- Construct an edge from an ordered pair. -/
def mkEdge {u v : Fin n} (hlt : u.val < v.val) (hadj : G.adj u v = true) : Edge G :=
  ⟨(u, v), hlt, hadj⟩

end SimpleGraph

/-- Sum over all canonical edges of `G`. -/
def edgeSum {n : Nat} (G : SimpleGraph n) {K : Type u} [CommField K]
    (f : G.Edge → K) : K :=
  listSum G.allEdgesList f

theorem edgeSum_zero {n : Nat} {G : SimpleGraph n} {K : Type u} [CommField K] :
    edgeSum G (fun _ => (0 : K)) = 0 :=
  listSum_zero G.allEdgesList

theorem edgeSum_congr {n : Nat} {G : SimpleGraph n} {K : Type u} [CommField K]
    {f g : G.Edge → K} (h : ∀ e, f e = g e) :
    edgeSum G f = edgeSum G g :=
  listSum_congr G.allEdgesList h

theorem edgeSum_add {n : Nat} {G : SimpleGraph n} {K : Type u} [CommField K]
    (f g : G.Edge → K) :
    edgeSum G (fun e => f e + g e) = edgeSum G f + edgeSum G g :=
  listSum_add G.allEdgesList f g

theorem edgeSum_neg {n : Nat} {G : SimpleGraph n} {K : Type u} [CommField K]
    (f : G.Edge → K) :
    edgeSum G (fun e => -(f e)) = -(edgeSum G f) :=
  listSum_neg G.allEdgesList f

theorem edgeSum_sub {n : Nat} {G : SimpleGraph n} {K : Type u} [CommField K]
    (f g : G.Edge → K) :
    edgeSum G (fun e => f e - g e) = edgeSum G f - edgeSum G g :=
  listSum_sub G.allEdgesList f g

theorem edgeSum_mul_left {n : Nat} {G : SimpleGraph n} {K : Type u} [CommField K]
    (c : K) (f : G.Edge → K) :
    edgeSum G (fun e => c * f e) = c * edgeSum G f :=
  listSum_mul_left G.allEdgesList c f

theorem edgeSum_mul_right {n : Nat} {G : SimpleGraph n} {K : Type u} [CommField K]
    (f : G.Edge → K) (c : K) :
    edgeSum G (fun e => f e * c) = edgeSum G f * c :=
  listSum_mul_right G.allEdgesList f c

theorem edgeSum_ite_eq {n : Nat} {G : SimpleGraph n} {K : Type u} [CommField K]
    (e₀ : G.Edge) (a : K) :
    edgeSum G (fun e => if e = e₀ then a else 0) = a :=
  listSum_ite_eq G.allEdgesList G.allEdgesList_nodup e₀ (G.mem_allEdgesList e₀) a

theorem edgeSum_swap {n : Nat} {G : SimpleGraph n} {K : Type u} [CommField K]
    (f : G.Edge → G.Edge → K) :
    edgeSum G (fun e₁ => edgeSum G (fun e₂ => f e₁ e₂)) =
    edgeSum G (fun e₂ => edgeSum G (fun e₁ => f e₁ e₂)) :=
  listSum_swap G.allEdgesList G.allEdgesList f

theorem edgeSum_finSum {n m : Nat} {G : SimpleGraph n} {K : Type u} [CommField K]
    (f : G.Edge → Fin m → K) :
    edgeSum G (fun e => finSum (fun i => f e i)) =
    finSum (fun i => edgeSum G (fun e => f e i)) :=
  listSum_finSum G.allEdgesList f

theorem finSum_eq_zero {n : Nat} {K : Type u} [CommField K] {f : Fin n → K}
    (h : ∀ i, f i = 0) : finSum f = 0 :=
  (finSum_congr h).trans finSum_zero

theorem edgeSum_eq_zero {n : Nat} {G : SimpleGraph n} {K : Type u} [CommField K]
    {f : G.Edge → K} (h : ∀ e, f e = 0) : edgeSum G f = 0 :=
  (edgeSum_congr h).trans edgeSum_zero

theorem ite_true_eq {c : Prop} [Decidable c] {α : Sort _} {a b : α} (h : c) :
    (if c then a else b) = a := by
  split
  · rfl
  · contradiction

theorem ite_false_eq {c : Prop} [Decidable c] {α : Sort _} {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by
  split
  · contradiction
  · rfl

theorem dite_true_eq {c : Prop} [Decidable c] {α : Sort _} {a : c → α} {b : ¬ c → α} (h : c) :
    (if hc : c then a hc else b hc) = a h := by
  split
  · rfl
  · contradiction

theorem dite_false_eq {c : Prop} [Decidable c] {α : Sort _} {a : c → α} {b : ¬ c → α} (h : ¬ c) :
    (if hc : c then a hc else b hc) = b h := by
  split
  · contradiction
  · rfl

end GraphDeform
