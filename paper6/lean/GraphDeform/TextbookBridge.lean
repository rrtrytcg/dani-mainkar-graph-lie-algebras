import GraphDeform.Basic

/-!
# Contravariant Textbook Bridge for Dani-Mainkar Graph Lie Algebras

Establishes the exact equivalence (in both directions, over any `CommField K`
of arbitrary characteristic, including char 2 and char 3) between:
1. Standard textbook Lie algebra axioms (`TextbookLieAlgebra K L`, using strict
   alternation `[x, x] = 0` and the Jacobi identity), and
2. The coordinate weight-(-2) Chevalley-Eilenberg cocycle and Gerstenhaber
   square equations (`IsWeightNegTwoCocycle` and `SqNegTwoZero`).

Also provides a concrete non-vacuity witness on the asymmetric 4-vertex `paw`
graph over every field `K`.
-/

namespace GraphDeform

universe u v

/-- Textbook Lie algebra over a commutative field `K` (arbitrary characteristic).
    Uses strict alternation `bracket_self : bracket x x = zero` so characteristic 2
    is handled faithfully. -/
structure TextbookLieAlgebra (K : Type u) [CommField K] (L : Type v) where
  add : L → L → L
  neg : L → L
  zero : L
  smul : K → L → L
  bracket : L → L → L
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_comm : ∀ x y, add x y = add y x
  neg_add_cancel : ∀ x, add (neg x) x = zero
  smul_add : ∀ c x y, smul c (add x y) = add (smul c x) (smul c y)
  add_smul : ∀ c d x, smul (c + d) x = add (smul c x) (smul d x)
  mul_smul : ∀ c d x, smul (c * d) x = smul c (smul d x)
  one_smul : ∀ x, smul 1 x = x
  bracket_add_left : ∀ x y z, bracket (add x y) z = add (bracket x z) (bracket y z)
  bracket_add_right : ∀ x y z, bracket x (add y z) = add (bracket x y) (bracket x z)
  bracket_smul_left : ∀ c x y, bracket (smul c x) y = smul c (bracket x y)
  bracket_smul_right : ∀ c x y, bracket x (smul c y) = smul c (bracket x y)
  bracket_self : ∀ x, bracket x x = zero
  jacobi : ∀ x y z,
    add (add (bracket (bracket x y) z) (bracket (bracket y z) x))
      (bracket (bracket z x) y) = zero

/-- Skew-symmetry derived from strict alternation in any characteristic. -/
theorem TextbookLieAlgebra.bracket_antisymm {K : Type u} [CommField K] {L : Type v}
    (A : TextbookLieAlgebra K L) (x y : L) :
    A.bracket x y = A.neg (A.bracket y x) := by
  have h0 : A.bracket (A.add x y) (A.add x y) = A.zero := A.bracket_self (A.add x y)
  rw [A.bracket_add_left, A.bracket_add_right, A.bracket_add_right,
      A.bracket_self x, A.bracket_self y, A.zero_add, A.add_comm (A.bracket y x) A.zero,
      A.zero_add] at h0
  -- h0 : add (bracket x y) (bracket y x) = zero
  have h1 : A.add (A.add (A.bracket x y) (A.bracket y x)) (A.neg (A.bracket y x)) =
            A.add A.zero (A.neg (A.bracket y x)) := congrArg (fun t => A.add t (A.neg (A.bracket y x))) h0
  rw [A.add_assoc, A.add_comm (A.bracket y x), A.neg_add_cancel,
      A.add_comm (A.bracket x y) A.zero, A.zero_add, A.zero_add] at h1
  exact h1

/-- Helper: double sum of a strictly alternating bivariate function over a list vanishes
    in EVERY characteristic (no division by 2). -/
theorem listSum_pair_antisymm {K : Type u} [CommField K] {α : Type v}
    (l : List α) (f : α → α → K)
    (hself : ∀ a, f a a = 0)
    (hanti : ∀ a b, f b a = -(f a b)) :
    listSum l (fun a => listSum l (fun b => f a b)) = 0 := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [listSum]
    rw [hself a, CommField.zero_add]
    rw [listSum_add as (fun b => f b a) (fun b => listSum as (fun c => f b c))]
    rw [ih, CommField.add_zero]
    rw [listSum_congr as (fun b => hanti a b), listSum_neg, CommField.add_neg_cancel]

/-! ### Dani-Mainkar Graph Lie Algebra `n_G(K)` -/

/-- Elements of the Dani-Mainkar graph Lie algebra `n_G(K) = V_K ⊕ E_K`. -/
@[ext]
structure GraphLieElem (K : Type u) {n : Nat} (G : SimpleGraph n) where
  vPart : Fin n → K
  ePart : G.Edge → K

namespace GraphLieElem

variable {K : Type u} [CommField K] {n : Nat} {G : SimpleGraph n}

def zero : GraphLieElem K G := ⟨fun _ => 0, fun _ => 0⟩

def add (x y : GraphLieElem K G) : GraphLieElem K G :=
  ⟨fun i => x.vPart i + y.vPart i, fun e => x.ePart e + y.ePart e⟩

def neg (x : GraphLieElem K G) : GraphLieElem K G :=
  ⟨fun i => -(x.vPart i), fun e => -(x.ePart e)⟩

def smul (c : K) (x : GraphLieElem K G) : GraphLieElem K G :=
  ⟨fun i => c * x.vPart i, fun e => c * x.ePart e⟩

def vBasis (a : Fin n) : GraphLieElem K G :=
  ⟨fun i => if i = a then 1 else 0, fun _ => 0⟩

def eBasis (e₀ : G.Edge) : GraphLieElem K G :=
  ⟨fun _ => 0, fun e => if e = e₀ then 1 else 0⟩

/-- Standard 2-step nilpotent Dani-Mainkar bracket `[v_u, v_v] = e_{uv}` (for `u < v`). -/
def stdBracket (x y : GraphLieElem K G) : GraphLieElem K G :=
  ⟨fun _ => 0,
   fun e => x.vPart e.val.1 * y.vPart e.val.2 - x.vPart e.val.2 * y.vPart e.val.1⟩

theorem add_assoc (x y z : GraphLieElem K G) : add (add x y) z = add x (add y z) := by
  ext i <;> exact CommField.add_assoc _ _ _

theorem zero_add (x : GraphLieElem K G) : add zero x = x := by
  ext i <;> exact CommField.zero_add _

theorem add_zero (x : GraphLieElem K G) : add x zero = x := by
  ext i <;> exact CommField.add_zero _

theorem add_comm (x y : GraphLieElem K G) : add x y = add y x := by
  ext i <;> exact CommField.add_comm _ _

theorem neg_add_cancel (x : GraphLieElem K G) : add (neg x) x = zero := by
  ext i <;> exact CommField.neg_add_cancel _

theorem smul_add (c : K) (x y : GraphLieElem K G) :
    smul c (add x y) = add (smul c x) (smul c y) := by
  ext i <;> exact CommField.left_distrib _ _ _

theorem add_smul (c d : K) (x : GraphLieElem K G) :
    smul (c + d) x = add (smul c x) (smul d x) := by
  ext i <;> exact CommField.right_distrib _ _ _

theorem mul_smul (c d : K) (x : GraphLieElem K G) :
    smul (c * d) x = smul c (smul d x) := by
  ext i <;> exact CommField.mul_assoc _ _ _

theorem one_smul (x : GraphLieElem K G) : smul 1 x = x := by
  ext i <;> exact CommField.one_mul _

theorem stdBracket_add_left (x y z : GraphLieElem K G) :
    stdBracket (add x y) z = add (stdBracket x z) (stdBracket y z) := by
  ext i
  · exact (CommField.zero_add 0).symm
  · simp only [stdBracket, add]
    rw [CommField.right_distrib, CommField.right_distrib,
        CommField.sub_eq_add_neg, CommField.sub_eq_add_neg, CommField.sub_eq_add_neg,
        CommField.neg_add]
    exact CommField.add_add_add_comm _ _ _ _

theorem stdBracket_add_right (x y z : GraphLieElem K G) :
    stdBracket x (add y z) = add (stdBracket x y) (stdBracket x z) := by
  ext i
  · exact (CommField.zero_add 0).symm
  · simp only [stdBracket, add]
    rw [CommField.left_distrib, CommField.left_distrib,
        CommField.sub_eq_add_neg, CommField.sub_eq_add_neg, CommField.sub_eq_add_neg,
        CommField.neg_add]
    exact CommField.add_add_add_comm _ _ _ _

theorem stdBracket_smul_left (c : K) (x y : GraphLieElem K G) :
    stdBracket (smul c x) y = smul c (stdBracket x y) := by
  ext i
  · exact (CommField.mul_zero c).symm
  · simp only [stdBracket, smul]
    rw [CommField.mul_sub, CommField.mul_assoc, CommField.mul_assoc]

theorem stdBracket_smul_right (c : K) (x y : GraphLieElem K G) :
    stdBracket x (smul c y) = smul c (stdBracket x y) := by
  ext i
  · exact (CommField.mul_zero c).symm
  · simp only [stdBracket, smul]
    rw [CommField.mul_sub]
    congr 1
    · rw [← CommField.mul_assoc, CommField.mul_comm (x.vPart i.val.1) c, CommField.mul_assoc]
    · rw [← CommField.mul_assoc, CommField.mul_comm (x.vPart i.val.2) c, CommField.mul_assoc]

theorem stdBracket_self (x : GraphLieElem K G) : stdBracket x x = zero := by
  ext i
  · rfl
  · simp only [stdBracket, zero]
    rw [CommField.mul_comm (x.vPart i.val.2) (x.vPart i.val.1), CommField.sub_self]

theorem stdBracket_jacobi (x y z : GraphLieElem K G) :
    add (add (stdBracket (stdBracket x y) z) (stdBracket (stdBracket y z) x))
      (stdBracket (stdBracket z x) y) = zero := by
  ext i
  · simp only [add, stdBracket, zero]
    rw [CommField.zero_add, CommField.zero_add]
  · simp only [add, stdBracket, zero]
    have h0 : ∀ a b : K, (0 : K) * a - 0 * b = 0 := fun a b => by
      rw [CommField.zero_mul, CommField.zero_mul, CommField.sub_self]
    rw [h0, h0, h0, CommField.zero_add, CommField.zero_add]

/-- The Dani-Mainkar graph Lie algebra `n_G(K)` satisfies the textbook Lie algebra axioms
    over every commutative field `K`. -/
def graphLie_isTextbookLie : TextbookLieAlgebra K (GraphLieElem K G) where
  add := add
  neg := neg
  zero := zero
  smul := smul
  bracket := stdBracket
  add_assoc := add_assoc
  zero_add := zero_add
  add_comm := add_comm
  neg_add_cancel := neg_add_cancel
  smul_add := smul_add
  add_smul := add_smul
  mul_smul := mul_smul
  one_smul := one_smul
  bracket_add_left := stdBracket_add_left
  bracket_add_right := stdBracket_add_right
  bracket_smul_left := stdBracket_smul_left
  bracket_smul_right := stdBracket_smul_right
  bracket_self := stdBracket_self
  jacobi := stdBracket_jacobi

end GraphLieElem

/-! ### Weight-(-2) Cochains, Cocycles, Gerstenhaber Square, and Contravariant Bridge -/

/-- A weight-(-2) alternating 2-cochain `ψ = (γ, η) ∈ C^2_{-2}(n_G, n_G)`. -/
structure WeightNegTwoCochain (K : Type u) [CommField K] {n : Nat} (G : SimpleGraph n) where
  /-- `gamma b e w` is the `v_w`-coefficient of `γ(v_b, e)`. -/
  gamma : Fin n → G.Edge → Fin n → K
  /-- `eta e₁ e₂ e'` is the `e'`-coefficient of `η(e₁, e₂)`. -/
  eta : G.Edge → G.Edge → G.Edge → K
  eta_self : ∀ e e', eta e e e' = 0
  eta_antisymm : ∀ e₁ e₂ e', eta e₂ e₁ e' = -(eta e₁ e₂ e')

/-- Signed evaluation of `gamma b [v_x, v_y] w`: returns `0` if `{x, y} ∉ E`. -/
def signedGamma {K : Type u} [CommField K] {n : Nat} {G : SimpleGraph n}
    (ψ : WeightNegTwoCochain K G) (b x y w : Fin n) : K :=
  if h1 : x.val < y.val ∧ G.adj x y = true then
    ψ.gamma b ⟨(x, y), h1⟩ w
  else if h2 : y.val < x.val ∧ G.adj y x = true then
    -(ψ.gamma b ⟨(y, x), h2⟩ w)
  else 0

theorem signedGamma_antisymm {K : Type u} [CommField K] {n : Nat} {G : SimpleGraph n}
    (ψ : WeightNegTwoCochain K G) (b x y w : Fin n) :
    signedGamma ψ b y x w = -(signedGamma ψ b x y w) := by
  unfold signedGamma
  by_cases h1 : x.val < y.val ∧ G.adj x y = true
  · have h1' : ¬ (y.val < x.val ∧ G.adj y x = true) := fun h => Nat.lt_asymm h1.1 h.1
    rw [dite_true_eq h1, dite_false_eq h1', dite_true_eq h1]
  · by_cases h2 : y.val < x.val ∧ G.adj y x = true
    · rw [dite_true_eq h2, dite_false_eq h1, dite_true_eq h2, CommField.neg_neg]
    · rw [dite_false_eq h2, dite_false_eq h1, dite_false_eq h1, dite_false_eq h2, CommField.neg_zero]

/-- Signed evaluation of `eta [v_x, v_y] e₂ e'`: returns `0` if `{x, y} ∉ E`. -/
def signedEta {K : Type u} [CommField K] {n : Nat} {G : SimpleGraph n}
    (ψ : WeightNegTwoCochain K G) (x y : Fin n) (e₂ e' : G.Edge) : K :=
  if h1 : x.val < y.val ∧ G.adj x y = true then
    ψ.eta ⟨(x, y), h1⟩ e₂ e'
  else if h2 : y.val < x.val ∧ G.adj y x = true then
    -(ψ.eta ⟨(y, x), h2⟩ e₂ e')
  else 0

/-- Coordinate `v_w`-component of `[v_a, γ(v_b, e)]_0` on edge `e' = (u, v)`. -/
def brVGamma {K : Type u} [CommField K] {n : Nat} {G : SimpleGraph n}
    (ψ : WeightNegTwoCochain K G) (a b : Fin n) (e e' : G.Edge) : K :=
  (if e'.val.1 = a then ψ.gamma b e e'.val.2 else 0) -
  (if e'.val.2 = a then ψ.gamma b e e'.val.1 else 0)

/-- Coordinate weight-(-2) CE cocycle equations `d^2(ψ) = 0`. -/
structure IsWeightNegTwoCocycle {K : Type u} [CommField K] {n : Nat} (G : SimpleGraph n)
    (ψ : WeightNegTwoCochain K G) : Prop where
  /-- Equation (a): `γ(v_c, [v_a, v_b]) + γ(v_a, [v_b, v_c]) + γ(v_b, [v_c, v_a]) = 0`. -/
  eq_vvv : ∀ a b c w : Fin n,
    signedGamma ψ c a b w + signedGamma ψ a b c w + signedGamma ψ b c a w = 0
  /-- Equation (b): `η([v_a, v_b], e) = [v_a, γ(v_b, e)]_0 - [v_b, γ(v_a, e)]_0`. -/
  eq_vve : ∀ a b : Fin n, ∀ e e' : G.Edge,
    signedEta ψ a b e e' = brVGamma ψ a b e e' - brVGamma ψ b a e e'

/-- Coordinate Gerstenhaber square `Sq(ψ) = 0` in `C^3_{-4}(n_G, n_G)`. -/
structure SqNegTwoZero {K : Type u} [CommField K] {n : Nat} (G : SimpleGraph n)
    (ψ : WeightNegTwoCochain K G) : Prop where
  /-- `V × E × E → V` component: `[D_{e₁}, D_{e₂}] = D_{η(e₁, e₂)}` on `V_K`. -/
  sq_vee : ∀ a w : Fin n, ∀ e₁ e₂ : G.Edge,
    finSum (fun u => ψ.gamma a e₁ u * ψ.gamma u e₂ w) -
    finSum (fun u => ψ.gamma a e₂ u * ψ.gamma u e₁ w) -
    edgeSum G (fun em => ψ.eta e₁ e₂ em * ψ.gamma a em w) = 0
  /-- `E × E × E → E` component: Jacobi identity for `η` on `E_K`. -/
  sq_eee : ∀ e₁ e₂ e₃ e' : G.Edge,
    edgeSum G (fun em => ψ.eta e₁ e₂ em * ψ.eta em e₃ e') +
    edgeSum G (fun em => ψ.eta e₂ e₃ em * ψ.eta em e₁ e') +
    edgeSum G (fun em => ψ.eta e₃ e₁ em * ψ.eta em e₂ e') = 0

/-- Evaluation of `ψ = (γ, η)` as an alternating bilinear map on `n_G(K)`. -/
def evalNegTwo {K : Type u} [CommField K] {n : Nat} {G : SimpleGraph n}
    (ψ : WeightNegTwoCochain K G) (x y : GraphLieElem K G) : GraphLieElem K G where
  vPart w :=
    finSum (fun b => edgeSum G (fun e =>
      (x.vPart b * y.ePart e - y.vPart b * x.ePart e) * ψ.gamma b e w))
  ePart e' :=
    edgeSum G (fun e₁ => edgeSum G (fun e₂ =>
      x.ePart e₁ * y.ePart e₂ * ψ.eta e₁ e₂ e'))

/-- Linearly deformed bracket `μ_0 + ψ` on `n_G(K)`. -/
def deformedBracket {K : Type u} [CommField K] {n : Nat} {G : SimpleGraph n}
    (ψ : WeightNegTwoCochain K G) (x y : GraphLieElem K G) : GraphLieElem K G :=
  GraphLieElem.add (GraphLieElem.stdBracket x y) (evalNegTwo ψ x y)

section BridgeProof

variable {K : Type u} [CommField K] {n : Nat} {G : SimpleGraph n} (ψ : WeightNegTwoCochain K G)

theorem evalNegTwo_add_left (x y z : GraphLieElem K G) :
    evalNegTwo ψ (GraphLieElem.add x y) z =
    GraphLieElem.add (evalNegTwo ψ x z) (evalNegTwo ψ y z) := by
  ext w
  · simp only [evalNegTwo, GraphLieElem.add]
    rw [← finSum_add]
    apply finSum_congr; intro b
    rw [← edgeSum_add]
    apply edgeSum_congr; intro e
    rw [CommField.right_distrib, CommField.left_distrib,
        CommField.sub_eq_add_neg, CommField.sub_eq_add_neg, CommField.sub_eq_add_neg,
        CommField.neg_add, CommField.add_add_add_comm, CommField.right_distrib]
  · simp only [evalNegTwo, GraphLieElem.add]
    rw [← edgeSum_add]
    apply edgeSum_congr; intro e₁
    rw [← edgeSum_add]
    apply edgeSum_congr; intro e₂
    rw [CommField.right_distrib, CommField.right_distrib]

theorem evalNegTwo_add_right (x y z : GraphLieElem K G) :
    evalNegTwo ψ x (GraphLieElem.add y z) =
    GraphLieElem.add (evalNegTwo ψ x y) (evalNegTwo ψ x z) := by
  ext w
  · simp only [evalNegTwo, GraphLieElem.add]
    rw [← finSum_add]
    apply finSum_congr; intro b
    rw [← edgeSum_add]
    apply edgeSum_congr; intro e
    rw [CommField.left_distrib, CommField.right_distrib,
        CommField.sub_eq_add_neg, CommField.sub_eq_add_neg, CommField.sub_eq_add_neg,
        CommField.neg_add, CommField.add_add_add_comm, CommField.right_distrib]
  · simp only [evalNegTwo, GraphLieElem.add]
    rw [← edgeSum_add]
    apply edgeSum_congr; intro e₁
    rw [← edgeSum_add]
    apply edgeSum_congr; intro e₂
    rw [CommField.left_distrib, CommField.right_distrib]

theorem evalNegTwo_smul_left (c : K) (x y : GraphLieElem K G) :
    evalNegTwo ψ (GraphLieElem.smul c x) y = GraphLieElem.smul c (evalNegTwo ψ x y) := by
  ext w
  · simp only [evalNegTwo, GraphLieElem.smul]
    rw [← finSum_mul_left]
    apply finSum_congr; intro b
    rw [← edgeSum_mul_left]
    apply edgeSum_congr; intro e
    have h1 : c * x.vPart b * y.ePart e = c * (x.vPart b * y.ePart e) := CommField.mul_assoc _ _ _
    have h2 : y.vPart b * (c * x.ePart e) = c * (y.vPart b * x.ePart e) := by
      rw [← CommField.mul_assoc, CommField.mul_comm (y.vPart b) c, CommField.mul_assoc]
    rw [h1, h2, ← CommField.mul_sub, CommField.mul_assoc]
  · simp only [evalNegTwo, GraphLieElem.smul]
    rw [← edgeSum_mul_left]
    apply edgeSum_congr; intro e₁
    rw [← edgeSum_mul_left]
    apply edgeSum_congr; intro e₂
    rw [CommField.mul_assoc, CommField.mul_assoc, CommField.mul_assoc]

theorem evalNegTwo_smul_right (c : K) (x y : GraphLieElem K G) :
    evalNegTwo ψ x (GraphLieElem.smul c y) = GraphLieElem.smul c (evalNegTwo ψ x y) := by
  ext w
  · simp only [evalNegTwo, GraphLieElem.smul]
    rw [← finSum_mul_left]
    apply finSum_congr; intro b
    rw [← edgeSum_mul_left]
    apply edgeSum_congr; intro e
    have h1 : x.vPart b * (c * y.ePart e) = c * (x.vPart b * y.ePart e) := by
      rw [← CommField.mul_assoc, CommField.mul_comm (x.vPart b) c, CommField.mul_assoc]
    have h2 : c * y.vPart b * x.ePart e = c * (y.vPart b * x.ePart e) := CommField.mul_assoc _ _ _
    rw [h1, h2, ← CommField.mul_sub, CommField.mul_assoc]
  · simp only [evalNegTwo, GraphLieElem.smul]
    rw [← edgeSum_mul_left]
    apply edgeSum_congr; intro e₁
    rw [← edgeSum_mul_left]
    apply edgeSum_congr; intro e₂
    have h1 : x.ePart e₁ * (c * y.ePart e₂) = c * (x.ePart e₁ * y.ePart e₂) := by
      rw [← CommField.mul_assoc, CommField.mul_comm (x.ePart e₁) c, CommField.mul_assoc]
    rw [h1, CommField.mul_assoc]

theorem evalNegTwo_self (x : GraphLieElem K G) :
    evalNegTwo ψ x x = GraphLieElem.zero := by
  ext w
  · simp only [evalNegTwo, GraphLieElem.zero]
    apply finSum_eq_zero; intro b
    apply edgeSum_eq_zero; intro e
    rw [CommField.sub_self, CommField.zero_mul]
  · simp only [evalNegTwo, GraphLieElem.zero]
    exact listSum_pair_antisymm G.allEdgesList
      (fun e₁ e₂ => x.ePart e₁ * x.ePart e₂ * ψ.eta e₁ e₂ w)
      (fun e => by rw [ψ.eta_self, CommField.mul_zero])
      (fun e₁ e₂ => by
        rw [ψ.eta_antisymm, CommField.mul_neg, CommField.mul_comm (x.ePart e₂) (x.ePart e₁)])

theorem deformedBracket_add_left (x y z : GraphLieElem K G) :
    deformedBracket ψ (GraphLieElem.add x y) z =
    GraphLieElem.add (deformedBracket ψ x z) (deformedBracket ψ y z) := by
  unfold deformedBracket
  rw [GraphLieElem.stdBracket_add_left, evalNegTwo_add_left]
  ext i <;> exact CommField.add_add_add_comm _ _ _ _

theorem deformedBracket_add_right (x y z : GraphLieElem K G) :
    deformedBracket ψ x (GraphLieElem.add y z) =
    GraphLieElem.add (deformedBracket ψ x y) (deformedBracket ψ x z) := by
  unfold deformedBracket
  rw [GraphLieElem.stdBracket_add_right, evalNegTwo_add_right]
  ext i <;> exact CommField.add_add_add_comm _ _ _ _

theorem deformedBracket_smul_left (c : K) (x y : GraphLieElem K G) :
    deformedBracket ψ (GraphLieElem.smul c x) y =
    GraphLieElem.smul c (deformedBracket ψ x y) := by
  unfold deformedBracket
  rw [GraphLieElem.stdBracket_smul_left, evalNegTwo_smul_left, GraphLieElem.smul_add]

theorem deformedBracket_smul_right (c : K) (x y : GraphLieElem K G) :
    deformedBracket ψ x (GraphLieElem.smul c y) =
    GraphLieElem.smul c (deformedBracket ψ x y) := by
  unfold deformedBracket
  rw [GraphLieElem.stdBracket_smul_right, evalNegTwo_smul_right, GraphLieElem.smul_add]

theorem deformedBracket_self (x : GraphLieElem K G) :
    deformedBracket ψ x x = GraphLieElem.zero := by
  unfold deformedBracket
  rw [GraphLieElem.stdBracket_self, evalNegTwo_self, GraphLieElem.zero_add]

/-- Basis evaluations of `deformedBracket`. -/
theorem deformedBracket_vv_vPart (a b w : Fin n) :
    (deformedBracket ψ (GraphLieElem.vBasis a) (GraphLieElem.vBasis b)).vPart w = 0 := by
  simp only [deformedBracket, GraphLieElem.add, GraphLieElem.stdBracket, evalNegTwo,
             GraphLieElem.vBasis]
  rw [CommField.zero_add]
  apply finSum_eq_zero; intro i
  apply edgeSum_eq_zero; intro e
  rw [CommField.mul_zero, CommField.mul_zero, CommField.sub_self, CommField.zero_mul]

theorem deformedBracket_vv_ePart (a b : Fin n) (e : G.Edge) :
    (deformedBracket ψ (GraphLieElem.vBasis a) (GraphLieElem.vBasis b)).ePart e =
    (if e.val.1 = a ∧ e.val.2 = b then 1 else 0) -
    (if e.val.2 = a ∧ e.val.1 = b then 1 else 0) := by
  simp only [deformedBracket, GraphLieElem.add, GraphLieElem.stdBracket, evalNegTwo,
             GraphLieElem.vBasis]
  have h0 : edgeSum G (fun e₁ => edgeSum G (fun e₂ => (0 : K) * 0 * ψ.eta e₁ e₂ e)) = 0 := by
    apply edgeSum_eq_zero; intro e₁
    apply edgeSum_eq_zero; intro e₂
    rw [CommField.zero_mul, CommField.zero_mul]
  rw [h0, CommField.add_zero]
  congr 1
  · by_cases h1 : e.val.1 = a <;> by_cases h2 : e.val.2 = b <;>
      simp [h1, h2, CommField.one_mul, CommField.zero_mul, CommField.mul_zero]
  · by_cases h3 : e.val.2 = a <;> by_cases h4 : e.val.1 = b <;>
      simp [h3, h4, CommField.one_mul, CommField.zero_mul, CommField.mul_zero]

theorem deformedBracket_ve_vPart (a w : Fin n) (e₀ : G.Edge) :
    (deformedBracket ψ (GraphLieElem.vBasis a) (GraphLieElem.eBasis e₀)).vPart w =
    ψ.gamma a e₀ w := by
  simp only [deformedBracket, GraphLieElem.add, GraphLieElem.stdBracket, evalNegTwo,
             GraphLieElem.vBasis, GraphLieElem.eBasis]
  rw [CommField.zero_add]
  refine Eq.trans ?_ (finSum_ite_eq a (ψ.gamma a e₀ w))
  apply finSum_congr; intro b
  by_cases hb : b = a
  · subst hb
    rw [ite_true_eq (a := ψ.gamma b e₀ w) rfl]
    refine Eq.trans ?_ (edgeSum_ite_eq e₀ (ψ.gamma b e₀ w))
    apply edgeSum_congr; intro e
    rw [CommField.zero_mul, CommField.sub_zero, ite_true_eq rfl, CommField.one_mul]
    by_cases he : e = e₀
    · subst he; rw [ite_true_eq rfl, ite_true_eq rfl, CommField.one_mul]
    · rw [ite_false_eq he, ite_false_eq he, CommField.zero_mul]
  · rw [ite_false_eq (a := ψ.gamma a e₀ w) hb]
    apply edgeSum_eq_zero; intro e
    rw [ite_false_eq hb, CommField.zero_mul, CommField.zero_mul, CommField.sub_self, CommField.zero_mul]

theorem deformedBracket_ve_ePart (a : Fin n) (e₀ e' : G.Edge) :
    (deformedBracket ψ (GraphLieElem.vBasis a) (GraphLieElem.eBasis e₀)).ePart e' = 0 := by
  simp only [deformedBracket, GraphLieElem.add, GraphLieElem.stdBracket, evalNegTwo,
             GraphLieElem.vBasis, GraphLieElem.eBasis]
  rw [CommField.mul_zero, CommField.mul_zero, CommField.sub_self, CommField.zero_add]
  apply edgeSum_eq_zero; intro e₁
  apply edgeSum_eq_zero; intro e₂
  rw [CommField.zero_mul, CommField.zero_mul]

theorem deformedBracket_ev_vPart (e₀ : G.Edge) (a w : Fin n) :
    (deformedBracket ψ (GraphLieElem.eBasis e₀) (GraphLieElem.vBasis a)).vPart w =
    -(ψ.gamma a e₀ w) := by
  simp only [deformedBracket, GraphLieElem.add, GraphLieElem.stdBracket, evalNegTwo,
             GraphLieElem.vBasis, GraphLieElem.eBasis]
  rw [CommField.zero_add]
  refine Eq.trans ?_ (finSum_ite_eq a (-(ψ.gamma a e₀ w)))
  apply finSum_congr; intro b
  by_cases hb : b = a
  · subst hb
    rw [ite_true_eq (a := -(ψ.gamma b e₀ w)) rfl]
    refine Eq.trans ?_ (edgeSum_ite_eq e₀ (-(ψ.gamma b e₀ w)))
    apply edgeSum_congr; intro e
    rw [CommField.zero_mul, CommField.zero_sub, CommField.neg_mul, ite_true_eq rfl, CommField.one_mul]
    by_cases he : e = e₀
    · subst he; rw [ite_true_eq rfl, ite_true_eq rfl, CommField.one_mul]
    · rw [ite_false_eq he, ite_false_eq he, CommField.zero_mul, CommField.neg_zero]
  · rw [ite_false_eq (a := -(ψ.gamma a e₀ w)) hb]
    apply edgeSum_eq_zero; intro e
    rw [ite_false_eq hb, CommField.zero_mul, CommField.zero_mul, CommField.sub_self, CommField.zero_mul]

theorem deformedBracket_ev_ePart (e₀ : G.Edge) (a : Fin n) (e' : G.Edge) :
    (deformedBracket ψ (GraphLieElem.eBasis e₀) (GraphLieElem.vBasis a)).ePart e' = 0 := by
  simp only [deformedBracket, GraphLieElem.add, GraphLieElem.stdBracket, evalNegTwo,
             GraphLieElem.vBasis, GraphLieElem.eBasis]
  rw [CommField.zero_mul, CommField.zero_mul, CommField.sub_self, CommField.zero_add]
  apply edgeSum_eq_zero; intro e₁
  apply edgeSum_eq_zero; intro e₂
  rw [CommField.mul_zero, CommField.zero_mul]

theorem deformedBracket_ee_vPart (e₁ e₂ : G.Edge) (w : Fin n) :
    (deformedBracket ψ (GraphLieElem.eBasis e₁) (GraphLieElem.eBasis e₂)).vPart w = 0 := by
  simp only [deformedBracket, GraphLieElem.add, GraphLieElem.stdBracket, evalNegTwo,
             GraphLieElem.eBasis]
  rw [CommField.zero_add]
  apply finSum_eq_zero; intro b
  apply edgeSum_eq_zero; intro e
  rw [CommField.zero_mul, CommField.zero_mul, CommField.sub_self, CommField.zero_mul]

theorem deformedBracket_ee_ePart (e₁ e₂ e' : G.Edge) :
    (deformedBracket ψ (GraphLieElem.eBasis e₁) (GraphLieElem.eBasis e₂)).ePart e' =
    ψ.eta e₁ e₂ e' := by
  simp only [deformedBracket, GraphLieElem.add, GraphLieElem.stdBracket, evalNegTwo,
             GraphLieElem.eBasis]
  rw [CommField.zero_mul, CommField.sub_self, CommField.zero_add]
  refine Eq.trans ?_ (edgeSum_ite_eq e₁ (ψ.eta e₁ e₂ e'))
  apply edgeSum_congr; intro a
  by_cases ha : a = e₁
  · subst ha
    rw [ite_true_eq (a := ψ.eta a e₂ e') rfl]
    refine Eq.trans ?_ (edgeSum_ite_eq e₂ (ψ.eta a e₂ e'))
    apply edgeSum_congr; intro b
    rw [ite_true_eq rfl, CommField.one_mul]
    by_cases hb : b = e₂
    · subst hb; rw [ite_true_eq rfl, ite_true_eq rfl, CommField.one_mul]
    · rw [ite_false_eq hb, ite_false_eq hb, CommField.zero_mul]
  · rw [ite_false_eq (a := ψ.eta e₁ e₂ e') ha]
    apply edgeSum_eq_zero; intro b
    rw [ite_false_eq ha, CommField.zero_mul, CommField.zero_mul]

/-- Helper: signed `stdBracket` on `(v_a, v_b)` paired with any edge function `f`. -/
theorem edgeSum_vv_bracket (a b : Fin n) (f : G.Edge → K) :
    edgeSum G (fun e =>
      (deformedBracket ψ (GraphLieElem.vBasis a) (GraphLieElem.vBasis b)).ePart e * f e) =
    if h1 : a.val < b.val ∧ G.adj a b = true then
      f ⟨(a, b), h1⟩
    else if h2 : b.val < a.val ∧ G.adj b a = true then
      -(f ⟨(b, a), h2⟩)
    else 0 := by
  refine Eq.trans (edgeSum_congr (fun e => by rw [deformedBracket_vv_ePart ψ a b e])) ?_
  by_cases h1 : a.val < b.val ∧ G.adj a b = true
  · rw [dite_true_eq h1]
    refine Eq.trans ?_ (edgeSum_ite_eq ⟨(a, b), h1⟩ (f ⟨(a, b), h1⟩))
    apply edgeSum_congr; intro e
    have hne2 : ¬ (e.val.2 = a ∧ e.val.1 = b) := by
      rintro ⟨rfl, rfl⟩; exact Nat.lt_asymm h1.1 e.property.1
    rw [ite_false_eq hne2, CommField.sub_zero]
    by_cases he : e = ⟨(a, b), h1⟩
    · subst he; rw [ite_true_eq ⟨rfl, rfl⟩, ite_true_eq rfl, CommField.one_mul]
    · have hne1 : ¬ (e.val.1 = a ∧ e.val.2 = b) := by
        rintro ⟨h1', h2'⟩; apply he; apply Subtype.ext; exact Prod.ext h1' h2'
      rw [ite_false_eq hne1, ite_false_eq he, CommField.zero_mul]
  · rw [dite_false_eq h1]
    by_cases h2 : b.val < a.val ∧ G.adj b a = true
    · rw [dite_true_eq h2]
      refine Eq.trans ?_ (edgeSum_ite_eq ⟨(b, a), h2⟩ (-(f ⟨(b, a), h2⟩)))
      apply edgeSum_congr; intro e
      have hne1 : ¬ (e.val.1 = a ∧ e.val.2 = b) := by
        rintro ⟨rfl, rfl⟩; exact Nat.lt_asymm h2.1 e.property.1
      rw [ite_false_eq hne1, CommField.zero_sub]
      by_cases he : e = ⟨(b, a), h2⟩
      · subst he; rw [ite_true_eq ⟨rfl, rfl⟩, ite_true_eq rfl, CommField.neg_one_mul]
      · have hne2 : ¬ (e.val.2 = a ∧ e.val.1 = b) := by
          rintro ⟨h1', h2'⟩; apply he; apply Subtype.ext; exact Prod.ext h2' h1'
        rw [ite_false_eq hne2, ite_false_eq he, CommField.neg_zero, CommField.zero_mul]
    · rw [dite_false_eq h2]
      apply edgeSum_eq_zero; intro e
      have hne1 : ¬ (e.val.1 = a ∧ e.val.2 = b) := by
        rintro ⟨rfl, rfl⟩; exact h1 e.property
      have hne2 : ¬ (e.val.2 = a ∧ e.val.1 = b) := by
        rintro ⟨rfl, rfl⟩; exact h2 e.property
      rw [ite_false_eq hne1, ite_false_eq hne2, CommField.sub_self, CommField.zero_mul]

/-- Jacobi expression for `deformedBracket ψ`. -/
def defJacobi (x y z : GraphLieElem K G) : GraphLieElem K G :=
  GraphLieElem.add
    (GraphLieElem.add
      (deformedBracket ψ (deformedBracket ψ x y) z)
      (deformedBracket ψ (deformedBracket ψ y z) x))
    (deformedBracket ψ (deformedBracket ψ z x) y)

/-- Compute `defJacobi ψ (vBasis a) (vBasis b) (vBasis c)`. -/
theorem defJacobi_vvv (a b c : Fin n) :
    (defJacobi ψ (GraphLieElem.vBasis a) (GraphLieElem.vBasis b) (GraphLieElem.vBasis c)).vPart =
    (fun w => -(signedGamma ψ c a b w + signedGamma ψ a b c w + signedGamma ψ b c a w)) ∧
    (defJacobi ψ (GraphLieElem.vBasis a) (GraphLieElem.vBasis b) (GraphLieElem.vBasis c)).ePart =
    (fun _ => 0) := by
  have stepV : ∀ x y z w : Fin n,
      (deformedBracket ψ (deformedBracket ψ (GraphLieElem.vBasis x) (GraphLieElem.vBasis y))
        (GraphLieElem.vBasis z)).vPart w = -(signedGamma ψ z x y w) := by
    intro x y z w
    generalize hB : deformedBracket ψ (GraphLieElem.vBasis x) (GraphLieElem.vBasis y) = B
    have hBv : ∀ i, B.vPart i = 0 := by rw [← hB]; exact deformedBracket_vv_vPart ψ x y
    simp only [deformedBracket, GraphLieElem.add, GraphLieElem.stdBracket, evalNegTwo]
    rw [CommField.zero_add]
    refine Eq.trans ?_ (finSum_ite_eq z (-(signedGamma ψ z x y w)))
    apply finSum_congr; intro i
    by_cases hi : i = z
    · subst hi
      rw [ite_true_eq rfl]
      refine Eq.trans ?_ (congrArg (- ·) (edgeSum_vv_bracket ψ x y (fun e => ψ.gamma i e w)))
      rw [← edgeSum_neg]
      apply edgeSum_congr; intro e
      rw [hBv i]
      change (0 * (0 : K) - (if i = i then 1 else 0) * B.ePart e) * ψ.gamma i e w = _
      rw [CommField.zero_mul, CommField.zero_sub, ite_true_eq rfl, CommField.one_mul,
          CommField.neg_mul, ← hB]
    · rw [ite_false_eq hi]
      apply edgeSum_eq_zero; intro e
      rw [hBv i]
      change (0 * (0 : K) - (if i = z then 1 else 0) * B.ePart e) * ψ.gamma i e w = 0
      rw [ite_false_eq hi, CommField.zero_mul, CommField.zero_mul, CommField.sub_self,
          CommField.zero_mul]
  have stepE : ∀ x y z : Fin n, ∀ e' : G.Edge,
      (deformedBracket ψ (deformedBracket ψ (GraphLieElem.vBasis x) (GraphLieElem.vBasis y))
        (GraphLieElem.vBasis z)).ePart e' = 0 := by
    intro x y z e'
    generalize hB : deformedBracket ψ (GraphLieElem.vBasis x) (GraphLieElem.vBasis y) = B
    have hBv : ∀ i, B.vPart i = 0 := by rw [← hB]; exact deformedBracket_vv_vPart ψ x y
    simp only [deformedBracket, GraphLieElem.add, GraphLieElem.stdBracket, evalNegTwo]
    rw [hBv, hBv, CommField.zero_mul, CommField.zero_mul, CommField.sub_self, CommField.zero_add]
    apply edgeSum_eq_zero; intro e₁
    apply edgeSum_eq_zero; intro e₂
    change B.ePart e₁ * (0 : K) * ψ.eta e₁ e₂ e' = 0
    rw [CommField.mul_zero, CommField.zero_mul]
  constructor
  · funext w
    simp only [defJacobi, GraphLieElem.add]
    rw [stepV a b c w, stepV b c a w, stepV c a b w,
        CommField.neg_add, CommField.neg_add]
  · funext e'
    simp only [defJacobi, GraphLieElem.add]
    rw [stepE a b c e', stepE b c a e', stepE c a b e',
        CommField.zero_add, CommField.zero_add]

/-- Compute `defJacobi ψ (vBasis a) (vBasis b) (eBasis e)`. -/
theorem defJacobi_vve (a b : Fin n) (e : G.Edge) :
    (defJacobi ψ (GraphLieElem.vBasis a) (GraphLieElem.vBasis b) (GraphLieElem.eBasis e)).vPart =
    (fun _ => 0) ∧
    (defJacobi ψ (GraphLieElem.vBasis a) (GraphLieElem.vBasis b) (GraphLieElem.eBasis e)).ePart =
    (fun e' => signedEta ψ a b e e' - (brVGamma ψ a b e e' - brVGamma ψ b a e e')) := by
  have h_vv_e_v : ∀ w,
      (deformedBracket ψ (deformedBracket ψ (GraphLieElem.vBasis a) (GraphLieElem.vBasis b))
        (GraphLieElem.eBasis e)).vPart w = 0 := by
    intro w
    generalize hB : deformedBracket ψ (GraphLieElem.vBasis a) (GraphLieElem.vBasis b) = B
    have hBv : ∀ i, B.vPart i = 0 := by rw [← hB]; exact deformedBracket_vv_vPart ψ a b
    simp only [deformedBracket, GraphLieElem.add, GraphLieElem.stdBracket, evalNegTwo]
    rw [CommField.zero_add]
    apply finSum_eq_zero; intro i
    apply edgeSum_eq_zero; intro e₂
    rw [hBv i]
    change (0 * (GraphLieElem.eBasis e).ePart e₂ - 0 * B.ePart e₂) * ψ.gamma i e₂ w = 0
    rw [CommField.zero_mul, CommField.zero_mul, CommField.sub_self, CommField.zero_mul]
  have h_ve_v_v : ∀ x y : Fin n, ∀ w,
      (deformedBracket ψ (deformedBracket ψ (GraphLieElem.vBasis x) (GraphLieElem.eBasis e))
        (GraphLieElem.vBasis y)).vPart w = 0 := by
    intro x y w
    generalize hB : deformedBracket ψ (GraphLieElem.vBasis x) (GraphLieElem.eBasis e) = B
    have hBe : ∀ e₂, B.ePart e₂ = 0 := by rw [← hB]; exact deformedBracket_ve_ePart ψ x e
    simp only [deformedBracket, GraphLieElem.add, GraphLieElem.stdBracket, evalNegTwo]
    rw [CommField.zero_add]
    apply finSum_eq_zero; intro i
    apply edgeSum_eq_zero; intro e₂
    rw [hBe e₂]
    change (B.vPart i * 0 - (GraphLieElem.vBasis y).vPart i * 0) * ψ.gamma i e₂ w = 0
    rw [CommField.mul_zero, CommField.mul_zero, CommField.sub_self, CommField.zero_mul]
  have h_ev_v_v : ∀ x y : Fin n, ∀ w,
      (deformedBracket ψ (deformedBracket ψ (GraphLieElem.eBasis e) (GraphLieElem.vBasis x))
        (GraphLieElem.vBasis y)).vPart w = 0 := by
    intro x y w
    generalize hB : deformedBracket ψ (GraphLieElem.eBasis e) (GraphLieElem.vBasis x) = B
    have hBe : ∀ e₂, B.ePart e₂ = 0 := by rw [← hB]; exact deformedBracket_ev_ePart ψ e x
    simp only [deformedBracket, GraphLieElem.add, GraphLieElem.stdBracket, evalNegTwo]
    rw [CommField.zero_add]
    apply finSum_eq_zero; intro i
    apply edgeSum_eq_zero; intro e₂
    rw [hBe e₂]
    change (B.vPart i * 0 - (GraphLieElem.vBasis y).vPart i * 0) * ψ.gamma i e₂ w = 0
    rw [CommField.mul_zero, CommField.mul_zero, CommField.sub_self, CommField.zero_mul]
  have h_vv_e_e : ∀ e',
      (deformedBracket ψ (deformedBracket ψ (GraphLieElem.vBasis a) (GraphLieElem.vBasis b))
        (GraphLieElem.eBasis e)).ePart e' = signedEta ψ a b e e' := by
    intro e'
    generalize hB : deformedBracket ψ (GraphLieElem.vBasis a) (GraphLieElem.vBasis b) = B
    simp only [deformedBracket, GraphLieElem.add, GraphLieElem.stdBracket, evalNegTwo]
    change (B.vPart e'.val.1 * 0 - B.vPart e'.val.2 * 0) +
           edgeSum G (fun e₁ => edgeSum G (fun e₂ =>
             B.ePart e₁ * (if e₂ = e then 1 else 0) * ψ.eta e₁ e₂ e')) = signedEta ψ a b e e'
    rw [CommField.mul_zero, CommField.mul_zero, CommField.sub_self, CommField.zero_add]
    refine Eq.trans ?_ (edgeSum_vv_bracket ψ a b (fun e₁ => ψ.eta e₁ e e'))
    apply edgeSum_congr; intro e₁
    rw [hB]
    refine Eq.trans ?_ (edgeSum_ite_eq e (B.ePart e₁ * ψ.eta e₁ e e'))
    apply edgeSum_congr; intro e₂
    by_cases h2 : e₂ = e
    · subst h2; rw [ite_true_eq rfl, ite_true_eq rfl, CommField.mul_one]
    · rw [ite_false_eq h2, ite_false_eq h2, CommField.mul_zero, CommField.zero_mul]
  have h_ve_v_e : ∀ e',
      (deformedBracket ψ (deformedBracket ψ (GraphLieElem.vBasis b) (GraphLieElem.eBasis e))
        (GraphLieElem.vBasis a)).ePart e' = -(brVGamma ψ a b e e') := by
    intro e'
    generalize hB : deformedBracket ψ (GraphLieElem.vBasis b) (GraphLieElem.eBasis e) = B
    have hBe : ∀ e₁, B.ePart e₁ = 0 := by rw [← hB]; exact deformedBracket_ve_ePart ψ b e
    have hBv : ∀ w, B.vPart w = ψ.gamma b e w := fun w => by rw [← hB]; exact deformedBracket_ve_vPart ψ b w e
    simp only [deformedBracket, GraphLieElem.add, GraphLieElem.stdBracket, evalNegTwo]
    have h0 : edgeSum G (fun e₁ => edgeSum G (fun e₂ =>
        B.ePart e₁ * (GraphLieElem.vBasis a).ePart e₂ * ψ.eta e₁ e₂ e')) = 0 := by
      apply edgeSum_eq_zero; intro e₁
      apply edgeSum_eq_zero; intro e₂
      rw [hBe e₁, CommField.zero_mul, CommField.zero_mul]
    rw [h0, CommField.add_zero, hBv, hBv]
    simp only [GraphLieElem.vBasis, brVGamma]
    rw [CommField.neg_sub]
    congr 1
    · by_cases h2 : e'.val.2 = a <;> simp [h2, CommField.mul_one, CommField.mul_zero]
    · by_cases h1 : e'.val.1 = a <;> simp [h1, CommField.mul_one, CommField.mul_zero]
  have h_ev_v_e : ∀ e',
      (deformedBracket ψ (deformedBracket ψ (GraphLieElem.eBasis e) (GraphLieElem.vBasis a))
        (GraphLieElem.vBasis b)).ePart e' = brVGamma ψ b a e e' := by
    intro e'
    generalize hB : deformedBracket ψ (GraphLieElem.eBasis e) (GraphLieElem.vBasis a) = B
    have hBe : ∀ e₁, B.ePart e₁ = 0 := by rw [← hB]; exact deformedBracket_ev_ePart ψ e a
    have hBv : ∀ w, B.vPart w = -(ψ.gamma a e w) := fun w => by rw [← hB]; exact deformedBracket_ev_vPart ψ e a w
    simp only [deformedBracket, GraphLieElem.add, GraphLieElem.stdBracket, evalNegTwo]
    have h0 : edgeSum G (fun e₁ => edgeSum G (fun e₂ =>
        B.ePart e₁ * (GraphLieElem.vBasis b).ePart e₂ * ψ.eta e₁ e₂ e')) = 0 := by
      apply edgeSum_eq_zero; intro e₁
      apply edgeSum_eq_zero; intro e₂
      rw [hBe e₁, CommField.zero_mul, CommField.zero_mul]
    rw [h0, CommField.add_zero, hBv, hBv]
    simp only [GraphLieElem.vBasis, brVGamma]
    rw [CommField.neg_mul, CommField.neg_mul, CommField.sub_eq_add_neg, CommField.neg_neg,
        CommField.add_comm, ← CommField.sub_eq_add_neg]
    congr 1
    · by_cases h1 : e'.val.1 = b <;> simp [h1, CommField.mul_one, CommField.mul_zero]
    · by_cases h2 : e'.val.2 = b <;> simp [h2, CommField.mul_one, CommField.mul_zero]
  constructor
  · funext w
    simp only [defJacobi, GraphLieElem.add]
    rw [h_vv_e_v w, h_ve_v_v b a w, h_ev_v_v a b w, CommField.zero_add, CommField.zero_add]
  · funext e'
    simp only [defJacobi, GraphLieElem.add]
    rw [h_vv_e_e e', h_ve_v_e e', h_ev_v_e e']
    rw [CommField.sub_eq_add_neg, CommField.sub_eq_add_neg, CommField.neg_add,
        CommField.neg_neg, CommField.add_assoc]

/-- Compute `defJacobi ψ (vBasis a) (eBasis e₁) (eBasis e₂)`. -/
theorem defJacobi_vee (a : Fin n) (e₁ e₂ : G.Edge) :
    (defJacobi ψ (GraphLieElem.vBasis a) (GraphLieElem.eBasis e₁) (GraphLieElem.eBasis e₂)).vPart =
    (fun w =>
      finSum (fun u => ψ.gamma a e₁ u * ψ.gamma u e₂ w) -
      finSum (fun u => ψ.gamma a e₂ u * ψ.gamma u e₁ w) -
      edgeSum G (fun em => ψ.eta e₁ e₂ em * ψ.gamma a em w)) ∧
    (defJacobi ψ (GraphLieElem.vBasis a) (GraphLieElem.eBasis e₁) (GraphLieElem.eBasis e₂)).ePart =
    (fun _ => 0) := by
  have t1v : ∀ w,
      (deformedBracket ψ (deformedBracket ψ (GraphLieElem.vBasis a) (GraphLieElem.eBasis e₁))
        (GraphLieElem.eBasis e₂)).vPart w =
      finSum (fun u => ψ.gamma a e₁ u * ψ.gamma u e₂ w) := by
    intro w
    generalize hB : deformedBracket ψ (GraphLieElem.vBasis a) (GraphLieElem.eBasis e₁) = B
    have hBv : ∀ u, B.vPart u = ψ.gamma a e₁ u := fun u => by rw [← hB]; exact deformedBracket_ve_vPart ψ a u e₁
    simp only [deformedBracket, GraphLieElem.add, GraphLieElem.stdBracket, evalNegTwo]
    rw [CommField.zero_add]
    apply finSum_congr; intro u
    rw [hBv u]
    change edgeSum G (fun e =>
      (ψ.gamma a e₁ u * (if e = e₂ then 1 else 0) - 0 * B.ePart e) * ψ.gamma u e w) =
      ψ.gamma a e₁ u * ψ.gamma u e₂ w
    refine Eq.trans ?_ (edgeSum_ite_eq e₂ (ψ.gamma a e₁ u * ψ.gamma u e₂ w))
    apply edgeSum_congr; intro e
    rw [CommField.zero_mul, CommField.sub_zero]
    by_cases he : e = e₂
    · subst he; rw [ite_true_eq rfl, ite_true_eq rfl, CommField.mul_one]
    · rw [ite_false_eq he, ite_false_eq he, CommField.mul_zero, CommField.zero_mul]
  have t2v : ∀ w,
      (deformedBracket ψ (deformedBracket ψ (GraphLieElem.eBasis e₁) (GraphLieElem.eBasis e₂))
        (GraphLieElem.vBasis a)).vPart w =
      -(edgeSum G (fun em => ψ.eta e₁ e₂ em * ψ.gamma a em w)) := by
    intro w
    generalize hB : deformedBracket ψ (GraphLieElem.eBasis e₁) (GraphLieElem.eBasis e₂) = B
    have hBv : ∀ u, B.vPart u = 0 := by rw [← hB]; exact deformedBracket_ee_vPart ψ e₁ e₂
    have hBe : ∀ em, B.ePart em = ψ.eta e₁ e₂ em := by rw [← hB]; exact deformedBracket_ee_ePart ψ e₁ e₂
    simp only [deformedBracket, GraphLieElem.add, GraphLieElem.stdBracket, evalNegTwo]
    rw [CommField.zero_add]
    refine Eq.trans ?_ (finSum_ite_eq a (-(edgeSum G (fun em => ψ.eta e₁ e₂ em * ψ.gamma a em w))))
    apply finSum_congr; intro u
    by_cases hu : u = a
    · subst hu
      rw [ite_true_eq rfl, ← edgeSum_neg]
      apply edgeSum_congr; intro em
      rw [hBv u, hBe em]
      change (0 * (0 : K) - (if u = u then 1 else 0) * ψ.eta e₁ e₂ em) * ψ.gamma u em w = _
      rw [CommField.zero_mul, CommField.zero_sub, ite_true_eq rfl, CommField.one_mul, CommField.neg_mul]
    · rw [ite_false_eq hu]
      apply edgeSum_eq_zero; intro em
      rw [hBv u]
      change (0 * (0 : K) - (if u = a then 1 else 0) * _) * _ = 0
      rw [ite_false_eq hu, CommField.zero_mul, CommField.zero_mul, CommField.sub_self, CommField.zero_mul]
  have t3v : ∀ w,
      (deformedBracket ψ (deformedBracket ψ (GraphLieElem.eBasis e₂) (GraphLieElem.vBasis a))
        (GraphLieElem.eBasis e₁)).vPart w =
      -(finSum (fun u => ψ.gamma a e₂ u * ψ.gamma u e₁ w)) := by
    intro w
    generalize hB : deformedBracket ψ (GraphLieElem.eBasis e₂) (GraphLieElem.vBasis a) = B
    have hBv : ∀ u, B.vPart u = -(ψ.gamma a e₂ u) := fun u => by rw [← hB]; exact deformedBracket_ev_vPart ψ e₂ a u
    simp only [deformedBracket, GraphLieElem.add, GraphLieElem.stdBracket, evalNegTwo]
    rw [CommField.zero_add, ← finSum_neg]
    apply finSum_congr; intro u
    rw [hBv u]
    change edgeSum G (fun e =>
      (-(ψ.gamma a e₂ u) * (if e = e₁ then 1 else 0) - 0 * B.ePart e) * ψ.gamma u e w) =
      -(ψ.gamma a e₂ u * ψ.gamma u e₁ w)
    refine Eq.trans ?_ (edgeSum_ite_eq e₁ (-(ψ.gamma a e₂ u * ψ.gamma u e₁ w)))
    apply edgeSum_congr; intro e
    rw [CommField.zero_mul, CommField.sub_zero]
    by_cases he : e = e₁
    · subst he; rw [ite_true_eq rfl, ite_true_eq rfl, CommField.mul_one, CommField.neg_mul]
    · rw [ite_false_eq he, ite_false_eq he, CommField.mul_zero, CommField.zero_mul]
  have t1e : ∀ e',
      (deformedBracket ψ (deformedBracket ψ (GraphLieElem.vBasis a) (GraphLieElem.eBasis e₁))
        (GraphLieElem.eBasis e₂)).ePart e' = 0 := by
    intro e'
    generalize hB : deformedBracket ψ (GraphLieElem.vBasis a) (GraphLieElem.eBasis e₁) = B
    have hBe : ∀ ea, B.ePart ea = 0 := by rw [← hB]; exact deformedBracket_ve_ePart ψ a e₁
    simp only [deformedBracket, GraphLieElem.add, GraphLieElem.stdBracket, evalNegTwo]
    change (B.vPart e'.val.1 * 0 - B.vPart e'.val.2 * 0) +
           edgeSum G (fun ea => edgeSum G (fun eb =>
             B.ePart ea * (GraphLieElem.eBasis e₂).ePart eb * ψ.eta ea eb e')) = 0
    rw [CommField.mul_zero, CommField.mul_zero, CommField.sub_self, CommField.zero_add]
    apply edgeSum_eq_zero; intro ea
    apply edgeSum_eq_zero; intro eb
    rw [hBe ea, CommField.zero_mul, CommField.zero_mul]
  have t2e : ∀ e',
      (deformedBracket ψ (deformedBracket ψ (GraphLieElem.eBasis e₁) (GraphLieElem.eBasis e₂))
        (GraphLieElem.vBasis a)).ePart e' = 0 := by
    intro e'
    generalize hB : deformedBracket ψ (GraphLieElem.eBasis e₁) (GraphLieElem.eBasis e₂) = B
    have hBv : ∀ u, B.vPart u = 0 := by rw [← hB]; exact deformedBracket_ee_vPart ψ e₁ e₂
    simp only [deformedBracket, GraphLieElem.add, GraphLieElem.stdBracket, evalNegTwo]
    rw [hBv, hBv, CommField.zero_mul, CommField.zero_mul, CommField.sub_self, CommField.zero_add]
    apply edgeSum_eq_zero; intro ea
    apply edgeSum_eq_zero; intro eb
    change B.ePart ea * (0 : K) * ψ.eta ea eb e' = 0
    rw [CommField.mul_zero, CommField.zero_mul]
  have t3e : ∀ e',
      (deformedBracket ψ (deformedBracket ψ (GraphLieElem.eBasis e₂) (GraphLieElem.vBasis a))
        (GraphLieElem.eBasis e₁)).ePart e' = 0 := by
    intro e'
    generalize hB : deformedBracket ψ (GraphLieElem.eBasis e₂) (GraphLieElem.vBasis a) = B
    have hBe : ∀ ea, B.ePart ea = 0 := by rw [← hB]; exact deformedBracket_ev_ePart ψ e₂ a
    simp only [deformedBracket, GraphLieElem.add, GraphLieElem.stdBracket, evalNegTwo]
    change (B.vPart e'.val.1 * 0 - B.vPart e'.val.2 * 0) +
           edgeSum G (fun ea => edgeSum G (fun eb =>
             B.ePart ea * (GraphLieElem.eBasis e₁).ePart eb * ψ.eta ea eb e')) = 0
    rw [CommField.mul_zero, CommField.mul_zero, CommField.sub_self, CommField.zero_add]
    apply edgeSum_eq_zero; intro ea
    apply edgeSum_eq_zero; intro eb
    rw [hBe ea, CommField.zero_mul, CommField.zero_mul]
  constructor
  · funext w
    simp only [defJacobi, GraphLieElem.add]
    rw [t1v w, t2v w, t3v w, CommField.sub_eq_add_neg, CommField.sub_eq_add_neg,
        CommField.add_assoc, CommField.add_comm (-(edgeSum G _)), ← CommField.add_assoc]
  · funext e'
    simp only [defJacobi, GraphLieElem.add]
    rw [t1e e', t2e e', t3e e', CommField.zero_add, CommField.zero_add]

/-- Compute `defJacobi ψ (eBasis e₁) (eBasis e₂) (eBasis e₃)`. -/
theorem defJacobi_eee (e₁ e₂ e₃ : G.Edge) :
    (defJacobi ψ (GraphLieElem.eBasis e₁) (GraphLieElem.eBasis e₂) (GraphLieElem.eBasis e₃)).vPart =
    (fun _ => 0) ∧
    (defJacobi ψ (GraphLieElem.eBasis e₁) (GraphLieElem.eBasis e₂) (GraphLieElem.eBasis e₃)).ePart =
    (fun e' =>
      edgeSum G (fun em => ψ.eta e₁ e₂ em * ψ.eta em e₃ e') +
      edgeSum G (fun em => ψ.eta e₂ e₃ em * ψ.eta em e₁ e') +
      edgeSum G (fun em => ψ.eta e₃ e₁ em * ψ.eta em e₂ e')) := by
  have stepV : ∀ ea eb ec : G.Edge, ∀ w,
      (deformedBracket ψ (deformedBracket ψ (GraphLieElem.eBasis ea) (GraphLieElem.eBasis eb))
        (GraphLieElem.eBasis ec)).vPart w = 0 := by
    intro ea eb ec w
    generalize hB : deformedBracket ψ (GraphLieElem.eBasis ea) (GraphLieElem.eBasis eb) = B
    have hBv : ∀ i, B.vPart i = 0 := by rw [← hB]; exact deformedBracket_ee_vPart ψ ea eb
    simp only [deformedBracket, GraphLieElem.add, GraphLieElem.stdBracket, evalNegTwo]
    rw [CommField.zero_add]
    apply finSum_eq_zero; intro i
    apply edgeSum_eq_zero; intro e
    rw [hBv i]
    change (0 * (GraphLieElem.eBasis ec).ePart e - 0 * B.ePart e) * ψ.gamma i e w = 0
    rw [CommField.zero_mul, CommField.zero_mul, CommField.sub_self, CommField.zero_mul]
  have stepE : ∀ ea eb ec e' : G.Edge,
      (deformedBracket ψ (deformedBracket ψ (GraphLieElem.eBasis ea) (GraphLieElem.eBasis eb))
        (GraphLieElem.eBasis ec)).ePart e' =
      edgeSum G (fun em => ψ.eta ea eb em * ψ.eta em ec e') := by
    intro ea eb ec e'
    generalize hB : deformedBracket ψ (GraphLieElem.eBasis ea) (GraphLieElem.eBasis eb) = B
    have hBv : ∀ i, B.vPart i = 0 := by rw [← hB]; exact deformedBracket_ee_vPart ψ ea eb
    have hBe : ∀ em, B.ePart em = ψ.eta ea eb em := by rw [← hB]; exact deformedBracket_ee_ePart ψ ea eb
    simp only [deformedBracket, GraphLieElem.add, GraphLieElem.stdBracket, evalNegTwo]
    rw [hBv, hBv, CommField.zero_mul, CommField.zero_mul, CommField.sub_self, CommField.zero_add]
    apply edgeSum_congr; intro em
    rw [hBe em]
    refine Eq.trans ?_ (edgeSum_ite_eq ec (ψ.eta ea eb em * ψ.eta em ec e'))
    apply edgeSum_congr; intro e
    change ψ.eta ea eb em * (if e = ec then 1 else 0) * ψ.eta em e e' = _
    by_cases he : e = ec
    · subst he; rw [ite_true_eq rfl, ite_true_eq rfl, CommField.mul_one]
    · rw [ite_false_eq he, ite_false_eq he, CommField.mul_zero, CommField.zero_mul]
  constructor
  · funext w
    simp only [defJacobi, GraphLieElem.add]
    rw [stepV e₁ e₂ e₃ w, stepV e₂ e₃ e₁ w, stepV e₃ e₁ e₂ w,
        CommField.zero_add, CommField.zero_add]
  · funext e'
    simp only [defJacobi, GraphLieElem.add]
    rw [stepE e₁ e₂ e₃ e', stepE e₂ e₃ e₁ e', stepE e₃ e₁ e₂ e']

/-- Basis expansion of any `x : GraphLieElem K G` (componentwise). -/
def finSumElem : {m : Nat} → (Fin m → GraphLieElem K G) → GraphLieElem K G
  | 0, _ => GraphLieElem.zero
  | _ + 1, f => GraphLieElem.add (f 0) (finSumElem (fun i => f i.succ))

def listSumElem : List α → (α → GraphLieElem K G) → GraphLieElem K G
  | [], _ => GraphLieElem.zero
  | x :: xs, f => GraphLieElem.add (f x) (listSumElem xs f)

theorem finSumElem_vPart : {m : Nat} → (f : Fin m → GraphLieElem K G) → (w : Fin n) →
    (finSumElem f).vPart w = finSum (fun i => (f i).vPart w)
  | 0, _, _ => rfl
  | _ + 1, f, w => by
    simp only [finSumElem, GraphLieElem.add, finSum]
    rw [finSumElem_vPart (fun i => f i.succ) w]

theorem finSumElem_ePart : {m : Nat} → (f : Fin m → GraphLieElem K G) → (e : G.Edge) →
    (finSumElem f).ePart e = finSum (fun i => (f i).ePart e)
  | 0, _, _ => rfl
  | _ + 1, f, e => by
    simp only [finSumElem, GraphLieElem.add, finSum]
    rw [finSumElem_ePart (fun i => f i.succ) e]

theorem listSumElem_vPart (l : List α) (f : α → GraphLieElem K G) (w : Fin n) :
    (listSumElem l f).vPart w = listSum l (fun x => (f x).vPart w) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [listSumElem, GraphLieElem.add, listSum]; rw [ih]

theorem listSumElem_ePart (l : List α) (f : α → GraphLieElem K G) (e : G.Edge) :
    (listSumElem l f).ePart e = listSum l (fun x => (f x).ePart e) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [listSumElem, GraphLieElem.add, listSum]; rw [ih]

theorem elem_decomp (x : GraphLieElem K G) :
    x = GraphLieElem.add
      (finSumElem (fun i => GraphLieElem.smul (x.vPart i) (GraphLieElem.vBasis i)))
      (listSumElem G.allEdgesList (fun e => GraphLieElem.smul (x.ePart e) (GraphLieElem.eBasis e))) := by
  ext w
  · simp only [GraphLieElem.add, finSumElem_vPart, listSumElem_vPart,
               GraphLieElem.smul, GraphLieElem.vBasis, GraphLieElem.eBasis]
    have h0 : listSum G.allEdgesList (fun e => x.ePart e * (0 : K)) = 0 :=
      (listSum_congr G.allEdgesList (fun e => CommField.mul_zero (x.ePart e))).trans (listSum_zero _)
    rw [h0, CommField.add_zero]
    symm
    refine Eq.trans ?_ (finSum_ite_eq' w (x.vPart w))
    apply finSum_congr; intro i
    by_cases h : w = i
    · subst h; rw [ite_true_eq rfl, ite_true_eq rfl, CommField.mul_one]
    · rw [ite_false_eq h, ite_false_eq h, CommField.mul_zero]
  · simp only [GraphLieElem.add, finSumElem_ePart, listSumElem_ePart,
               GraphLieElem.smul, GraphLieElem.vBasis, GraphLieElem.eBasis]
    have h0 : finSum (fun i => x.vPart i * (0 : K)) = 0 :=
      finSum_eq_zero (fun i => CommField.mul_zero (x.vPart i))
    rw [h0, CommField.zero_add]
    symm
    refine Eq.trans ?_ (listSum_ite_eq G.allEdgesList G.allEdgesList_nodup w (G.mem_allEdgesList w) (x.ePart w))
    apply listSum_congr; intro e
    by_cases h : e = w
    · subst h; rw [ite_true_eq rfl, ite_true_eq rfl, CommField.mul_one]
    · rw [ite_false_eq (Ne.symm h), ite_false_eq h, CommField.mul_zero]

/-- Trilinearity and cyclic invariance of `defJacobi ψ`. -/
theorem defJacobi_cyclic (x y z : GraphLieElem K G) :
    defJacobi ψ y z x = defJacobi ψ x y z := by
  unfold defJacobi
  ext i
  · simp only [GraphLieElem.add]
    rw [CommField.add_comm _ ((deformedBracket ψ (deformedBracket ψ x y) z).vPart i),
        ← CommField.add_assoc]
  · simp only [GraphLieElem.add]
    rw [CommField.add_comm _ ((deformedBracket ψ (deformedBracket ψ x y) z).ePart i),
        ← CommField.add_assoc]

private theorem add3_add3 {a₁ a₂ b₁ b₂ c₁ c₂ : K} :
    ((a₁ + a₂) + (b₁ + b₂)) + (c₁ + c₂) = ((a₁ + b₁) + c₁) + ((a₂ + b₂) + c₂) := by
  rw [CommField.add_add_add_comm a₁ a₂ b₁ b₂, CommField.add_add_add_comm (a₁ + b₁) (a₂ + b₂) c₁ c₂]

theorem defJacobi_add_1 (x₁ x₂ y z : GraphLieElem K G) :
    defJacobi ψ (GraphLieElem.add x₁ x₂) y z =
    GraphLieElem.add (defJacobi ψ x₁ y z) (defJacobi ψ x₂ y z) := by
  unfold defJacobi
  rw [deformedBracket_add_left, deformedBracket_add_left,
      deformedBracket_add_right, deformedBracket_add_right, deformedBracket_add_left]
  ext i <;> exact add3_add3

theorem defJacobi_add_2 (x y₁ y₂ z : GraphLieElem K G) :
    defJacobi ψ x (GraphLieElem.add y₁ y₂) z =
    GraphLieElem.add (defJacobi ψ x y₁ z) (defJacobi ψ x y₂ z) := by
  unfold defJacobi
  rw [deformedBracket_add_right, deformedBracket_add_left,
      deformedBracket_add_left, deformedBracket_add_left, deformedBracket_add_right]
  ext i <;> exact add3_add3

theorem defJacobi_add_3 (x y z₁ z₂ : GraphLieElem K G) :
    defJacobi ψ x y (GraphLieElem.add z₁ z₂) =
    GraphLieElem.add (defJacobi ψ x y z₁) (defJacobi ψ x y z₂) := by
  unfold defJacobi
  rw [deformedBracket_add_right, deformedBracket_add_right,
      deformedBracket_add_left, deformedBracket_add_left, deformedBracket_add_left]
  ext i <;> exact add3_add3

theorem defJacobi_smul_1 (c : K) (x y z : GraphLieElem K G) :
    defJacobi ψ (GraphLieElem.smul c x) y z = GraphLieElem.smul c (defJacobi ψ x y z) := by
  unfold defJacobi
  rw [deformedBracket_smul_left, deformedBracket_smul_left,
      deformedBracket_smul_right, deformedBracket_smul_right, deformedBracket_smul_left,
      GraphLieElem.smul_add, GraphLieElem.smul_add]

theorem defJacobi_smul_2 (c : K) (x y z : GraphLieElem K G) :
    defJacobi ψ x (GraphLieElem.smul c y) z = GraphLieElem.smul c (defJacobi ψ x y z) := by
  unfold defJacobi
  rw [deformedBracket_smul_right, deformedBracket_smul_left,
      deformedBracket_smul_left, deformedBracket_smul_left, deformedBracket_smul_right,
      GraphLieElem.smul_add, GraphLieElem.smul_add]

theorem defJacobi_smul_3 (c : K) (x y z : GraphLieElem K G) :
    defJacobi ψ x y (GraphLieElem.smul c z) = GraphLieElem.smul c (defJacobi ψ x y z) := by
  unfold defJacobi
  rw [deformedBracket_smul_right, deformedBracket_smul_right,
      deformedBracket_smul_left, deformedBracket_smul_left, deformedBracket_smul_left,
      GraphLieElem.smul_add, GraphLieElem.smul_add]

theorem defJacobi_zero_1 (y z : GraphLieElem K G) :
    defJacobi ψ GraphLieElem.zero y z = GraphLieElem.zero := by
  have h : (GraphLieElem.zero : GraphLieElem K G) = GraphLieElem.smul (0 : K) GraphLieElem.zero := by
    ext i <;> exact (CommField.zero_mul (0 : K)).symm
  calc defJacobi ψ GraphLieElem.zero y z
      = defJacobi ψ (GraphLieElem.smul (0 : K) GraphLieElem.zero) y z :=
        congrArg (fun t => defJacobi ψ t y z) h
    _ = GraphLieElem.smul (0 : K) (defJacobi ψ GraphLieElem.zero y z) := defJacobi_smul_1 ψ 0 _ y z
    _ = GraphLieElem.zero := by ext i <;> exact CommField.zero_mul (K := K) _

theorem defJacobi_zero_2 (x z : GraphLieElem K G) :
    defJacobi ψ x GraphLieElem.zero z = GraphLieElem.zero := by
  have h : (GraphLieElem.zero : GraphLieElem K G) = GraphLieElem.smul (0 : K) GraphLieElem.zero := by
    ext i <;> exact (CommField.zero_mul (0 : K)).symm
  calc defJacobi ψ x GraphLieElem.zero z
      = defJacobi ψ x (GraphLieElem.smul (0 : K) GraphLieElem.zero) z :=
        congrArg (fun t => defJacobi ψ x t z) h
    _ = GraphLieElem.smul (0 : K) (defJacobi ψ x GraphLieElem.zero z) := defJacobi_smul_2 ψ 0 x _ z
    _ = GraphLieElem.zero := by ext i <;> exact CommField.zero_mul (K := K) _

theorem defJacobi_zero_3 (x y : GraphLieElem K G) :
    defJacobi ψ x y GraphLieElem.zero = GraphLieElem.zero := by
  have h : (GraphLieElem.zero : GraphLieElem K G) = GraphLieElem.smul (0 : K) GraphLieElem.zero := by
    ext i <;> exact (CommField.zero_mul (0 : K)).symm
  calc defJacobi ψ x y GraphLieElem.zero
      = defJacobi ψ x y (GraphLieElem.smul (0 : K) GraphLieElem.zero) :=
        congrArg (fun t => defJacobi ψ x y t) h
    _ = GraphLieElem.smul (0 : K) (defJacobi ψ x y GraphLieElem.zero) := defJacobi_smul_3 ψ 0 x y _
    _ = GraphLieElem.zero := by ext i <;> exact CommField.zero_mul (K := K) _

theorem defJacobi_finSum_1 {m : Nat} (f : Fin m → GraphLieElem K G) (y z : GraphLieElem K G)
    (h : ∀ i, defJacobi ψ (f i) y z = GraphLieElem.zero) :
    defJacobi ψ (finSumElem f) y z = GraphLieElem.zero := by
  induction m with
  | zero => exact defJacobi_zero_1 ψ y z
  | succ k ih =>
    simp only [finSumElem]
    rw [defJacobi_add_1, h 0, ih (fun i => f i.succ) (fun i => h i.succ), GraphLieElem.zero_add]

theorem defJacobi_listSum_1 (l : List α) (f : α → GraphLieElem K G) (y z : GraphLieElem K G)
    (h : ∀ a, defJacobi ψ (f a) y z = GraphLieElem.zero) :
    defJacobi ψ (listSumElem l f) y z = GraphLieElem.zero := by
  induction l with
  | nil => exact defJacobi_zero_1 ψ y z
  | cons a as ih =>
    simp only [listSumElem]
    rw [defJacobi_add_1, h a, ih, GraphLieElem.zero_add]

theorem defJacobi_finSum_2 {m : Nat} (x : GraphLieElem K G) (f : Fin m → GraphLieElem K G)
    (z : GraphLieElem K G) (h : ∀ i, defJacobi ψ x (f i) z = GraphLieElem.zero) :
    defJacobi ψ x (finSumElem f) z = GraphLieElem.zero := by
  induction m with
  | zero => exact defJacobi_zero_2 ψ x z
  | succ k ih =>
    simp only [finSumElem]
    rw [defJacobi_add_2, h 0, ih (fun i => f i.succ) (fun i => h i.succ), GraphLieElem.zero_add]

theorem defJacobi_listSum_2 (l : List α) (x : GraphLieElem K G) (f : α → GraphLieElem K G)
    (z : GraphLieElem K G) (h : ∀ a, defJacobi ψ x (f a) z = GraphLieElem.zero) :
    defJacobi ψ x (listSumElem l f) z = GraphLieElem.zero := by
  induction l with
  | nil => exact defJacobi_zero_2 ψ x z
  | cons a as ih =>
    simp only [listSumElem]
    rw [defJacobi_add_2, h a, ih, GraphLieElem.zero_add]

theorem defJacobi_finSum_3 {m : Nat} (x y : GraphLieElem K G) (f : Fin m → GraphLieElem K G)
    (h : ∀ i, defJacobi ψ x y (f i) = GraphLieElem.zero) :
    defJacobi ψ x y (finSumElem f) = GraphLieElem.zero := by
  induction m with
  | zero => exact defJacobi_zero_3 ψ x y
  | succ k ih =>
    simp only [finSumElem]
    rw [defJacobi_add_3, h 0, ih (fun i => f i.succ) (fun i => h i.succ), GraphLieElem.zero_add]

theorem defJacobi_listSum_3 (l : List α) (x y : GraphLieElem K G) (f : α → GraphLieElem K G)
    (h : ∀ a, defJacobi ψ x y (f a) = GraphLieElem.zero) :
    defJacobi ψ x y (listSumElem l f) = GraphLieElem.zero := by
  induction l with
  | nil => exact defJacobi_zero_3 ψ x y
  | cons a as ih =>
    simp only [listSumElem]
    rw [defJacobi_add_3, h a, ih, GraphLieElem.zero_add]

/-- Contravariant Textbook Bridge:
    The linearly deformed bracket `μ_0 + ψ` satisfies the textbook Jacobi identity on
    ALL triples `x, y, z ∈ n_G(K)` IF AND ONLY IF `ψ` satisfies the coordinate weight-(-2)
    cocycle equations (`d^2 ψ = 0`) and Gerstenhaber square equations (`Sq(ψ) = 0`). -/
theorem deformedBracket_jacobi_iff :
    (∀ x y z : GraphLieElem K G, defJacobi ψ x y z = GraphLieElem.zero) ↔
    (IsWeightNegTwoCocycle G ψ ∧ SqNegTwoZero G ψ) := by
  constructor
  · intro hJ
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · intro a b c w
      have h := congrArg (fun t => t.vPart w)
        (hJ (GraphLieElem.vBasis a) (GraphLieElem.vBasis b) (GraphLieElem.vBasis c))
      rw [(defJacobi_vvv ψ a b c).1] at h
      exact (CommField.neg_eq_zero_iff _).mp h
    · intro a b e e'
      have h := congrArg (fun t => t.ePart e')
        (hJ (GraphLieElem.vBasis a) (GraphLieElem.vBasis b) (GraphLieElem.eBasis e))
      rw [(defJacobi_vve ψ a b e).2] at h
      exact (CommField.sub_eq_zero_iff _ _).mp h
    · intro a w e₁ e₂
      have h := congrArg (fun t => t.vPart w)
        (hJ (GraphLieElem.vBasis a) (GraphLieElem.eBasis e₁) (GraphLieElem.eBasis e₂))
      rw [(defJacobi_vee ψ a e₁ e₂).1] at h
      exact h
    · intro e₁ e₂ e₃ e'
      have h := congrArg (fun t => t.ePart e')
        (hJ (GraphLieElem.eBasis e₁) (GraphLieElem.eBasis e₂) (GraphLieElem.eBasis e₃))
      rw [(defJacobi_eee ψ e₁ e₂ e₃).2] at h
      exact h
  · rintro ⟨hcoc, hsq⟩ x y z
    -- Basis Jacobi vanishing on all 8 combinations via cyclic symmetry
    have hvvv : ∀ a b c, defJacobi ψ (GraphLieElem.vBasis a) (GraphLieElem.vBasis b) (GraphLieElem.vBasis c) = GraphLieElem.zero := by
      intro a b c; ext w
      · rw [(defJacobi_vvv ψ a b c).1]; exact (CommField.neg_eq_zero_iff _).mpr (hcoc.eq_vvv a b c w)
      · rw [(defJacobi_vvv ψ a b c).2]; rfl
    have hvve : ∀ a b e, defJacobi ψ (GraphLieElem.vBasis a) (GraphLieElem.vBasis b) (GraphLieElem.eBasis e) = GraphLieElem.zero := by
      intro a b e; ext w
      · rw [(defJacobi_vve ψ a b e).1]; rfl
      · rw [(defJacobi_vve ψ a b e).2]; exact (CommField.sub_eq_zero_iff _ _).mpr (hcoc.eq_vve a b e w)
    have hvee : ∀ a e₁ e₂, defJacobi ψ (GraphLieElem.vBasis a) (GraphLieElem.eBasis e₁) (GraphLieElem.eBasis e₂) = GraphLieElem.zero := by
      intro a e₁ e₂; ext w
      · rw [(defJacobi_vee ψ a e₁ e₂).1]; exact hsq.sq_vee a w e₁ e₂
      · rw [(defJacobi_vee ψ a e₁ e₂).2]; rfl
    have heee : ∀ e₁ e₂ e₃, defJacobi ψ (GraphLieElem.eBasis e₁) (GraphLieElem.eBasis e₂) (GraphLieElem.eBasis e₃) = GraphLieElem.zero := by
      intro e₁ e₂ e₃; ext w
      · rw [(defJacobi_eee ψ e₁ e₂ e₃).1]; rfl
      · rw [(defJacobi_eee ψ e₁ e₂ e₃).2]; exact hsq.sq_eee e₁ e₂ e₃ w
    have hcyc : ∀ u v w, defJacobi ψ u v w = GraphLieElem.zero → defJacobi ψ v w u = GraphLieElem.zero := by
      intro u v w h
      rw [defJacobi_cyclic]
      exact h
    have hbasis : ∀ b₁ b₂ b₃,
        (b₁ ∈ (List.finRange n).map GraphLieElem.vBasis ∨ b₁ ∈ G.allEdgesList.map GraphLieElem.eBasis) →
        (b₂ ∈ (List.finRange n).map GraphLieElem.vBasis ∨ b₂ ∈ G.allEdgesList.map GraphLieElem.eBasis) →
        (b₃ ∈ (List.finRange n).map GraphLieElem.vBasis ∨ b₃ ∈ G.allEdgesList.map GraphLieElem.eBasis) →
        defJacobi ψ b₁ b₂ b₃ = GraphLieElem.zero := by
      intro b₁ b₂ b₃ h1 h2 h3
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3
      · rw [List.mem_map] at h1 h2 h3
        rcases h1 with ⟨a, _, rfl⟩; rcases h2 with ⟨b, _, rfl⟩; rcases h3 with ⟨c, _, rfl⟩
        exact hvvv a b c
      · rw [List.mem_map] at h1 h2 h3
        rcases h1 with ⟨a, _, rfl⟩; rcases h2 with ⟨b, _, rfl⟩; rcases h3 with ⟨e, _, rfl⟩
        exact hvve a b e
      · rw [List.mem_map] at h1 h2 h3
        rcases h1 with ⟨a, _, rfl⟩; rcases h2 with ⟨e, _, rfl⟩; rcases h3 with ⟨b, _, rfl⟩
        exact hcyc _ _ _ (hvve b a e)
      · rw [List.mem_map] at h1 h2 h3
        rcases h1 with ⟨a, _, rfl⟩; rcases h2 with ⟨e₁, _, rfl⟩; rcases h3 with ⟨e₂, _, rfl⟩
        exact hvee a e₁ e₂
      · rw [List.mem_map] at h1 h2 h3
        rcases h1 with ⟨e, _, rfl⟩; rcases h2 with ⟨a, _, rfl⟩; rcases h3 with ⟨b, _, rfl⟩
        exact hcyc _ _ _ (hcyc _ _ _ (hvve a b e))
      · rw [List.mem_map] at h1 h2 h3
        rcases h1 with ⟨e₁, _, rfl⟩; rcases h2 with ⟨a, _, rfl⟩; rcases h3 with ⟨e₂, _, rfl⟩
        exact hcyc _ _ _ (hcyc _ _ _ (hvee a e₂ e₁))
      · rw [List.mem_map] at h1 h2 h3
        rcases h1 with ⟨e₁, _, rfl⟩; rcases h2 with ⟨e₂, _, rfl⟩; rcases h3 with ⟨a, _, rfl⟩
        exact hcyc _ _ _ (hvee a e₁ e₂)
      · rw [List.mem_map] at h1 h2 h3
        rcases h1 with ⟨e₁, _, rfl⟩; rcases h2 with ⟨e₂, _, rfl⟩; rcases h3 with ⟨e₃, _, rfl⟩
        exact heee e₁ e₂ e₃
    -- Expand x, y, z via elem_decomp
    have hsmul0 : ∀ c : K, GraphLieElem.smul c (GraphLieElem.zero : GraphLieElem K G) = GraphLieElem.zero := by
      intro c; ext i <;> exact CommField.mul_zero c
    have h_any3 : ∀ b₁ b₂,
        (b₁ ∈ (List.finRange n).map GraphLieElem.vBasis ∨ b₁ ∈ G.allEdgesList.map GraphLieElem.eBasis) →
        (b₂ ∈ (List.finRange n).map GraphLieElem.vBasis ∨ b₂ ∈ G.allEdgesList.map GraphLieElem.eBasis) →
        defJacobi ψ b₁ b₂ z = GraphLieElem.zero := by
      intro b₁ b₂ hb1 hb2
      rw [elem_decomp z, defJacobi_add_3]
      rw [defJacobi_finSum_3 ψ b₁ b₂ _ (fun i => by
        rw [defJacobi_smul_3, hbasis b₁ b₂ _ hb1 hb2 (Or.inl (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)), hsmul0])]
      rw [defJacobi_listSum_3 ψ _ b₁ b₂ _ (fun e => by
        rw [defJacobi_smul_3, hbasis b₁ b₂ _ hb1 hb2 (Or.inr (List.mem_map.mpr ⟨e, G.mem_allEdgesList e, rfl⟩)), hsmul0])]
      exact GraphLieElem.zero_add _
    have h_any2 : ∀ b₁,
        (b₁ ∈ (List.finRange n).map GraphLieElem.vBasis ∨ b₁ ∈ G.allEdgesList.map GraphLieElem.eBasis) →
        defJacobi ψ b₁ y z = GraphLieElem.zero := by
      intro b₁ hb1
      rw [elem_decomp y, defJacobi_add_2]
      rw [defJacobi_finSum_2 ψ b₁ _ z (fun i => by
        rw [defJacobi_smul_2, h_any3 b₁ _ hb1 (Or.inl (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)), hsmul0])]
      rw [defJacobi_listSum_2 ψ _ b₁ _ z (fun e => by
        rw [defJacobi_smul_2, h_any3 b₁ _ hb1 (Or.inr (List.mem_map.mpr ⟨e, G.mem_allEdgesList e, rfl⟩)), hsmul0])]
      exact GraphLieElem.zero_add _
    rw [elem_decomp x, defJacobi_add_1]
    rw [defJacobi_finSum_1 ψ _ y z (fun i => by
      rw [defJacobi_smul_1, h_any2 _ (Or.inl (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)), hsmul0])]
    rw [defJacobi_listSum_1 ψ _ _ y z (fun e => by
      rw [defJacobi_smul_1, h_any2 _ (Or.inr (List.mem_map.mpr ⟨e, G.mem_allEdgesList e, rfl⟩)), hsmul0])]
    exact GraphLieElem.zero_add _

/-- Positive bridge constructor: any weight-(-2) cocycle with `Sq(ψ) = 0` yields a genuine
    `TextbookLieAlgebra` structure on `n_G(K)`. -/
def deformed_isTextbookLie (hcoc : IsWeightNegTwoCocycle G ψ) (hsq : SqNegTwoZero G ψ) :
    TextbookLieAlgebra K (GraphLieElem K G) where
  add := GraphLieElem.add
  neg := GraphLieElem.neg
  zero := GraphLieElem.zero
  smul := GraphLieElem.smul
  bracket := deformedBracket ψ
  add_assoc := GraphLieElem.add_assoc
  zero_add := GraphLieElem.zero_add
  add_comm := GraphLieElem.add_comm
  neg_add_cancel := GraphLieElem.neg_add_cancel
  smul_add := GraphLieElem.smul_add
  add_smul := GraphLieElem.add_smul
  mul_smul := GraphLieElem.mul_smul
  one_smul := GraphLieElem.one_smul
  bracket_add_left := deformedBracket_add_left ψ
  bracket_add_right := deformedBracket_add_right ψ
  bracket_smul_left := deformedBracket_smul_left ψ
  bracket_smul_right := deformedBracket_smul_right ψ
  bracket_self := deformedBracket_self ψ
  jacobi := (deformedBracket_jacobi_iff ψ).mpr ⟨hcoc, hsq⟩

end BridgeProof

/-! ### Concrete Asymmetric Non-Vacuity Witness (`paw` graph over arbitrary `CommField K`) -/

/-- The asymmetric 4-vertex paw graph: triangle `{0, 1, 2}` plus leaf edge `{2, 3}`. -/
def pawGraph : SimpleGraph 4 where
  adj u v :=
    match u.val, v.val with
    | 0, 1 | 1, 0 | 0, 2 | 2, 0 | 1, 2 | 2, 1 | 2, 3 | 3, 2 => true
    | _, _ => false
  symm := by decide
  loopless := by decide

/-- Nonzero local-hub weight-(-2) cocycle on `pawGraph`: `γ(v_2, e_{23}) = v_3`, `η = 0`. -/
def pawHubCochain {K : Type u} [CommField K] : WeightNegTwoCochain K pawGraph where
  gamma b e w :=
    if b.val = 2 ∧ e.val.1.val = 2 ∧ e.val.2.val = 3 ∧ w.val = 3 then 1 else 0
  eta _ _ _ := 0
  eta_self _ _ := rfl
  eta_antisymm _ _ _ := CommField.neg_zero.symm

theorem pawHub_isCocycle {K : Type u} [CommField K] :
    IsWeightNegTwoCocycle pawGraph (pawHubCochain (K := K)) := by
  -- Helper: signedGamma pawHubCochain c x y w is nonzero ONLY if c = 2, {x, y} = {2, 3}, w = 3!
  have hsg0 : ∀ c x y w : Fin 4, c.val ≠ 2 ∨ (x.val ≠ 2 ∧ y.val ≠ 2) ∨ (x.val ≠ 3 ∧ y.val ≠ 3) ∨ w.val ≠ 3 →
      signedGamma (pawHubCochain (K := K)) c x y w = 0 := by
    intro c x y w h
    unfold signedGamma pawHubCochain
    by_cases h1 : x.val < y.val ∧ pawGraph.adj x y = true
    · rw [dite_true_eq h1]
      have hf : ¬ (c.val = 2 ∧ x.val = 2 ∧ y.val = 3 ∧ w.val = 3) := by
        rintro ⟨hc, hx, hy, hw⟩
        rcases h with h | ⟨h1', _⟩ | ⟨_, h2'⟩ | h <;> contradiction
      exact ite_false_eq hf
    · rw [dite_false_eq h1]
      by_cases h2 : y.val < x.val ∧ pawGraph.adj y x = true
      · rw [dite_true_eq h2]
        have hf : ¬ (c.val = 2 ∧ y.val = 2 ∧ x.val = 3 ∧ w.val = 3) := by
          rintro ⟨hc, hy, hx, hw⟩
          rcases h with h | ⟨_, h2'⟩ | ⟨h1', _⟩ | h <;> contradiction
        dsimp only
        rw [ite_false_eq hf, CommField.neg_zero]
      · exact dite_false_eq h2
  constructor
  · intro a b c w
    -- In a triple (a, b, c), if c = 2 and {a, b} = {2, 3} then two vertices equal 2 (antisymmetric cancellation)!
    have hself : ∀ x y : Fin 4,
        signedGamma (pawHubCochain (K := K)) y x x w +
        signedGamma (pawHubCochain (K := K)) x x y w +
        signedGamma (pawHubCochain (K := K)) x y x w = 0 := by
      intro x y
      have h0 : signedGamma (pawHubCochain (K := K)) y x x w = 0 := by
        unfold signedGamma
        have hlt : ¬ (x.val < x.val ∧ pawGraph.adj x x = true) := fun h => Nat.lt_irrefl x.val h.1
        simp only [hlt, ↓reduceDIte]
      rw [h0, CommField.zero_add, signedGamma_antisymm (pawHubCochain (K := K)) x x y w,
          CommField.add_neg_cancel]
    by_cases hab : a = b
    · subst hab; exact hself a c
    · by_cases hbc : b = c
      · subst hbc
        have h := hself b a
        rw [CommField.add_comm (signedGamma (pawHubCochain (K := K)) b a b w),
            CommField.add_assoc,
            CommField.add_comm (signedGamma (pawHubCochain (K := K)) b a b w),
            ← CommField.add_assoc]
        exact h
      · by_cases hca : c = a
        · subst hca
          have h := hself c b
          rw [CommField.add_comm _ (signedGamma (pawHubCochain (K := K)) b c c w),
              ← CommField.add_assoc]
          exact h
        · -- a, b, c are pairwise distinct, so for each cyclic term, the vertex argument differs from both edge endpoints!
          have h1 : signedGamma (pawHubCochain (K := K)) c a b w = 0 := by
            apply hsg0
            by_cases hc : c.val = 2
            · right; left
              exact ⟨fun ha => hca (Fin.ext (hc.trans ha.symm)),
                     fun hb => hbc (Fin.ext (hb.trans hc.symm))⟩
            · exact Or.inl hc
          have h2 : signedGamma (pawHubCochain (K := K)) a b c w = 0 := by
            apply hsg0
            by_cases ha : a.val = 2
            · right; left
              exact ⟨fun hb => hab (Fin.ext (ha.trans hb.symm)),
                     fun hc => hca (Fin.ext (hc.trans ha.symm))⟩
            · exact Or.inl ha
          have h3 : signedGamma (pawHubCochain (K := K)) b c a w = 0 := by
            apply hsg0
            by_cases hb : b.val = 2
            · right; left
              exact ⟨fun hc => hbc (Fin.ext (hb.trans hc.symm)),
                     fun ha => hab (Fin.ext (ha.trans hb.symm))⟩
            · exact Or.inl hb
          rw [h1, h2, h3, CommField.zero_add, CommField.zero_add]
  · intro a b e e'
    -- signedEta = 0; and brVGamma a b e e' = 0 ALWAYS because if b=2 and e=(2,3),
    -- gamma outputs w=3, and the ONLY edge containing 3 is (2, 3), which forces a = 2 = b!
    have heta0 : signedEta (pawHubCochain (K := K)) a b e e' = 0 := by
      unfold signedEta pawHubCochain
      split
      · rfl
      · split
        · exact CommField.neg_zero
        · rfl
    rw [heta0]
    by_cases hab : a = b
    · subst hab; exact (CommField.sub_self _).symm
    · have hbr0 : ∀ x y : Fin 4, x ≠ y → brVGamma (pawHubCochain (K := K)) x y e e' = 0 := by
        intro x y hxy
        unfold brVGamma pawHubCochain
        have ht1 : (if e'.val.1 = x then
            (if y.val = 2 ∧ e.val.1.val = 2 ∧ e.val.2.val = 3 ∧ e'.val.2.val = 3 then (1 : K) else 0)
            else 0) = 0 := by
          by_cases h1 : e'.val.1 = x
          · simp only [h1, ↓reduceIte]
            by_cases h2 : y.val = 2 ∧ e.val.1.val = 2 ∧ e.val.2.val = 3 ∧ e'.val.2.val = 3
            · exfalso
              -- e' is an edge of pawGraph with e'.2 = 3 and e'.1 < 3; ONLY (2, 3) is an edge!
              have hadj' := e'.property.2
              have hlt' := e'.property.1
              have hx2 : x.val = 2 := by
                rcases e' with ⟨⟨u, v⟩, huv, ha⟩
                simp only at h1 h2 huv ha
                have hv3 : v.val = 3 := h2.2.2.2
                have hu2 : u.val = 2 := by
                  match u, v, hv3, huv, ha with
                  | ⟨0, _⟩, ⟨3, _⟩, rfl, _, ha => cases ha
                  | ⟨1, _⟩, ⟨3, _⟩, rfl, _, ha => cases ha
                  | ⟨2, _⟩, ⟨3, _⟩, rfl, _, _ => rfl
                  | ⟨3, _⟩, ⟨3, _⟩, rfl, huv, _ => exact absurd huv (Nat.lt_irrefl 3)
                exact h1 ▸ hu2
              exact hxy (Fin.ext (hx2.trans h2.1.symm))
            · simp only [h2, ↓reduceIte]
          · simp only [h1, ↓reduceIte]
        have ht2 : (if e'.val.2 = x then
            (if y.val = 2 ∧ e.val.1.val = 2 ∧ e.val.2.val = 3 ∧ e'.val.1.val = 3 then (1 : K) else 0)
            else 0) = 0 := by
          have hlt' := e'.property.1
          have hne3 : e'.val.1.val ≠ 3 := by omega
          by_cases h1 : e'.val.2 = x <;> simp [h1, hne3]
        rw [ht1, ht2, CommField.sub_self]
      rw [hbr0 a b hab, hbr0 b a (Ne.symm hab), CommField.sub_self]

theorem pawHub_sqZero {K : Type u} [CommField K] :
    SqNegTwoZero pawGraph (pawHubCochain (K := K)) := by
  constructor
  · intro a w e₁ e₂
    have h1 : finSum (fun u => (pawHubCochain (K := K)).gamma a e₁ u * (pawHubCochain (K := K)).gamma u e₂ w) = 0 := by
      apply finSum_eq_zero; intro u
      simp only [pawHubCochain]
      by_cases h : a.val = 2 ∧ e₁.val.1.val = 2 ∧ e₁.val.2.val = 3 ∧ u.val = 3
      · have hu : ¬ (u.val = 2 ∧ e₂.val.1.val = 2 ∧ e₂.val.2.val = 3 ∧ w.val = 3) := by
          intro h2; rw [h.2.2.2] at h2; cases h2.1
        rw [ite_true_eq h, ite_false_eq hu, CommField.mul_zero]
      · rw [ite_false_eq h, CommField.zero_mul]
    have h2 : finSum (fun u => (pawHubCochain (K := K)).gamma a e₂ u * (pawHubCochain (K := K)).gamma u e₁ w) = 0 := by
      apply finSum_eq_zero; intro u
      simp only [pawHubCochain]
      by_cases h : a.val = 2 ∧ e₂.val.1.val = 2 ∧ e₂.val.2.val = 3 ∧ u.val = 3
      · have hu : ¬ (u.val = 2 ∧ e₁.val.1.val = 2 ∧ e₁.val.2.val = 3 ∧ w.val = 3) := by
          intro h2; rw [h.2.2.2] at h2; cases h2.1
        rw [ite_true_eq h, ite_false_eq hu, CommField.mul_zero]
      · rw [ite_false_eq h, CommField.zero_mul]
    have h3 : edgeSum pawGraph (fun em => (pawHubCochain (K := K)).eta e₁ e₂ em * (pawHubCochain (K := K)).gamma a em w) = 0 := by
      apply edgeSum_eq_zero; intro em
      exact CommField.zero_mul _
    rw [h1, h2, h3, CommField.sub_self, CommField.sub_zero]
  · intro e₁ e₂ e₃ e'
    have h0 : edgeSum pawGraph (fun _ => (0 : K) * 0) = 0 :=
      edgeSum_eq_zero (fun _ => CommField.zero_mul (0 : K))
    simp only [pawHubCochain]
    rw [h0, CommField.zero_add, CommField.zero_add]

/-- Non-vacuity witness: `pawHubCochain` produces a genuine non-trivial `TextbookLieAlgebra`
    deformation on the asymmetric `pawGraph` over EVERY field `K`. -/
theorem pawHub_nonvacuous {K : Type u} [CommField K] :
    ∃ A : TextbookLieAlgebra K (GraphLieElem K pawGraph),
      A.bracket (GraphLieElem.vBasis ⟨2, by decide⟩)
        (GraphLieElem.eBasis ⟨(⟨2, by decide⟩, ⟨3, by decide⟩), by decide⟩) ≠
      GraphLieElem.stdBracket (GraphLieElem.vBasis ⟨2, by decide⟩)
        (GraphLieElem.eBasis ⟨(⟨2, by decide⟩, ⟨3, by decide⟩), by decide⟩) := by
  refine ⟨deformed_isTextbookLie (pawHubCochain (K := K)) pawHub_isCocycle pawHub_sqZero, ?_⟩
  intro heq
  have hv := congrArg (fun t => t.vPart ⟨3, by decide⟩) heq
  simp only [deformed_isTextbookLie, deformedBracket_ve_vPart, pawHubCochain,
             GraphLieElem.stdBracket] at hv
  exact CommField.one_ne_zero hv

end GraphDeform
