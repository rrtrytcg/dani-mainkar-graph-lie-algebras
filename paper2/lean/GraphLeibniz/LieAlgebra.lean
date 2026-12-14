import GraphLeibniz.Basic

/-!
# The Dani–Mainkar Graph Lie Algebra `n_G`, Linear/Bilinear Maps, and Derivations

Defines `GraphLieAlg G K = V_K ⊕ E_K` over an arbitrary field `K` (`CommField K`),
proves the Lie algebra axioms and center characterization `z(n_G) = V_K^iso ⊕ E_K`,
and sets up `LinMap`, `BilinMap`, `BilinForm`, `edgeSum`, `InVicinalInc`, and `inducedEdgeMat`.
-/

namespace GraphLeibniz

section LieAlgebra

variable {n : Nat} {K : Type u} [CommField K]

/-- Oriented edges of `G`: pairs `(u, v)` with `u < v` and `G.adj u v`. -/
abbrev Edge (G : SimpleGraph n) : Type :=
  { p : Fin n × Fin n // p.1 < p.2 ∧ G.adj p.1 p.2 }

instance {G : SimpleGraph n} : DecidableEq (Edge G) :=
  fun a b => decidable_of_iff (a.val = b.val) Subtype.ext_iff.symm

namespace Edge

variable {G : SimpleGraph n}

def u (e : Edge G) : Fin n := e.val.1
def v (e : Edge G) : Fin n := e.val.2
theorem lt (e : Edge G) : e.u < e.v := e.property.1
theorem adj (e : Edge G) : G.adj e.u e.v := e.property.2
theorem ne (e : Edge G) : e.u ≠ e.v := Fin.ne_of_lt e.lt

def mkOfAdj {a b : Fin n} (h : G.adj a b) : Edge G :=
  if hlt : a < b then
    ⟨(a, b), ⟨hlt, h⟩⟩
  else
    ⟨(b, a), ⟨Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Fin.val_ne_of_ne (G.ne_of_adj h).symm), G.symm h⟩⟩

end Edge

/-- The Dani–Mainkar 2-step nilpotent Lie algebra `n_G = V_K ⊕ E_K`. -/
@[ext]
structure GraphLieAlg (G : SimpleGraph n) (K : Type u) where
  vert : Fin n → K
  edge : Edge G → K

namespace GraphLieAlg

variable {G : SimpleGraph n}

def zero : GraphLieAlg G K := ⟨fun _ => 0, fun _ => 0⟩
def add (x y : GraphLieAlg G K) : GraphLieAlg G K :=
  ⟨fun i => x.vert i + y.vert i, fun e => x.edge e + y.edge e⟩
def neg (x : GraphLieAlg G K) : GraphLieAlg G K :=
  ⟨fun i => -x.vert i, fun e => -x.edge e⟩
def sub (x y : GraphLieAlg G K) : GraphLieAlg G K :=
  ⟨fun i => x.vert i - y.vert i, fun e => x.edge e - y.edge e⟩
def smul (c : K) (x : GraphLieAlg G K) : GraphLieAlg G K :=
  ⟨fun i => c * x.vert i, fun e => c * x.edge e⟩

instance : Zero (GraphLieAlg G K) := ⟨zero⟩
instance : Add (GraphLieAlg G K) := ⟨add⟩
instance : Neg (GraphLieAlg G K) := ⟨neg⟩
instance : Sub (GraphLieAlg G K) := ⟨sub⟩

@[simp] theorem zero_vert (i : Fin n) : (0 : GraphLieAlg G K).vert i = 0 := rfl
@[simp] theorem zero_edge (e : Edge G) : (0 : GraphLieAlg G K).edge e = 0 := rfl
@[simp] theorem add_vert (x y : GraphLieAlg G K) (i : Fin n) : (x + y).vert i = x.vert i + y.vert i := rfl
@[simp] theorem add_edge (x y : GraphLieAlg G K) (e : Edge G) : (x + y).edge e = x.edge e + y.edge e := rfl
@[simp] theorem neg_vert (x : GraphLieAlg G K) (i : Fin n) : (-x).vert i = -x.vert i := rfl
@[simp] theorem neg_edge (x : GraphLieAlg G K) (e : Edge G) : (-x).edge e = -x.edge e := rfl
@[simp] theorem sub_vert (x y : GraphLieAlg G K) (i : Fin n) : (x - y).vert i = x.vert i - y.vert i := rfl
@[simp] theorem sub_edge (x y : GraphLieAlg G K) (e : Edge G) : (x - y).edge e = x.edge e - y.edge e := rfl
@[simp] theorem smul_vert (c : K) (x : GraphLieAlg G K) (i : Fin n) : (smul c x).vert i = c * x.vert i := rfl
@[simp] theorem smul_edge (c : K) (x : GraphLieAlg G K) (e : Edge G) : (smul c x).edge e = c * x.edge e := rfl

theorem add_zero (x : GraphLieAlg G K) : x + 0 = x := by
  ext i <;> simp [CommField.add_zero]

theorem zero_add (x : GraphLieAlg G K) : 0 + x = x := by
  ext i <;> simp [CommField.zero_add]

theorem add_comm (x y : GraphLieAlg G K) : x + y = y + x := by
  ext i <;> simp [CommField.add_comm]

theorem add_assoc (x y z : GraphLieAlg G K) : (x + y) + z = x + (y + z) := by
  ext i <;> simp [CommField.add_assoc]

theorem neg_zero : -(0 : GraphLieAlg G K) = 0 := by
  ext i <;> simp [CommField.neg_zero]

theorem neg_neg (x : GraphLieAlg G K) : -(-x) = x := by
  ext i <;> simp [CommField.neg_neg]

theorem sub_eq_add_neg (x y : GraphLieAlg G K) : x - y = x + (-y) := by
  ext i <;> simp [CommField.sub_eq_add_neg]

theorem sub_self (x : GraphLieAlg G K) : x - x = 0 := by
  ext i <;> simp [CommField.sub_self]

theorem smul_zero (c : K) : smul c (0 : GraphLieAlg G K) = 0 := by
  ext i <;> simp [CommField.mul_zero]

theorem zero_smul (x : GraphLieAlg G K) : smul (0 : K) x = 0 := by
  ext i <;> simp [CommField.zero_mul]

theorem one_smul (x : GraphLieAlg G K) : smul (1 : K) x = x := by
  ext i <;> simp [CommField.one_mul]

theorem neg_one_smul (x : GraphLieAlg G K) : smul (-1 : K) x = -x := by
  ext i <;> simp [CommField.neg_one_mul]

def vertBasis (i : Fin n) : GraphLieAlg G K :=
  ⟨fun j => kronecker i j, fun _ => 0⟩

def edgeBasis (e : Edge G) : GraphLieAlg G K :=
  ⟨fun _ => 0, fun e' => if e = e' then 1 else 0⟩

def bracket (x y : GraphLieAlg G K) : GraphLieAlg G K :=
  ⟨fun _ => 0, fun e => x.vert e.u * y.vert e.v - x.vert e.v * y.vert e.u⟩

@[simp] theorem bracket_vert (x y : GraphLieAlg G K) (i : Fin n) :
    (bracket x y).vert i = 0 := rfl

@[simp] theorem bracket_edge (x y : GraphLieAlg G K) (e : Edge G) :
    (bracket x y).edge e = x.vert e.u * y.vert e.v - x.vert e.v * y.vert e.u := rfl

theorem bracket_add_left (x y z : GraphLieAlg G K) :
    bracket (x + y) z = bracket x z + bracket y z := by
  ext i
  · simp [CommField.zero_add]
  · simp only [bracket_edge, add_vert, add_edge, CommField.right_distrib,
      CommField.sub_eq_add_neg, CommField.neg_add]
    exact CommField.add_add_add_comm _ _ _ _

theorem bracket_add_right (x y z : GraphLieAlg G K) :
    bracket x (y + z) = bracket x y + bracket x z := by
  ext i
  · simp [CommField.zero_add]
  · simp only [bracket_edge, add_vert, add_edge, CommField.left_distrib,
      CommField.sub_eq_add_neg, CommField.neg_add]
    exact CommField.add_add_add_comm _ _ _ _

theorem bracket_smul_left (c : K) (x y : GraphLieAlg G K) :
    bracket (smul c x) y = smul c (bracket x y) := by
  ext i
  · simp [CommField.mul_zero]
  · simp only [bracket_edge, smul_vert, smul_edge, CommField.sub_eq_add_neg,
      CommField.left_distrib, CommField.mul_neg, CommField.mul_assoc]

theorem bracket_smul_right (c : K) (x y : GraphLieAlg G K) :
    bracket x (smul c y) = smul c (bracket x y) := by
  ext i
  · simp [CommField.mul_zero]
  · simp only [bracket_edge, smul_vert, smul_edge, CommField.sub_eq_add_neg,
      CommField.left_distrib, CommField.mul_neg]
    rw [← CommField.mul_assoc (x.vert i.u), CommField.mul_comm (x.vert i.u) c, CommField.mul_assoc]
    rw [← CommField.mul_assoc (x.vert i.v), CommField.mul_comm (x.vert i.v) c, CommField.mul_assoc]

theorem bracket_zero_left (y : GraphLieAlg G K) : bracket 0 y = 0 := by
  ext i
  · rfl
  · simp [CommField.zero_mul, CommField.sub_self]

theorem bracket_zero_right (x : GraphLieAlg G K) : bracket x 0 = 0 := by
  ext i
  · rfl
  · simp [CommField.mul_zero, CommField.sub_self]

theorem bracket_neg_left (x y : GraphLieAlg G K) : bracket (-x) y = -(bracket x y) := by
  rw [← neg_one_smul x, bracket_smul_left, neg_one_smul]

theorem bracket_neg_right (x y : GraphLieAlg G K) : bracket x (-y) = -(bracket x y) := by
  rw [← neg_one_smul y, bracket_smul_right, neg_one_smul]

theorem bracket_self (x : GraphLieAlg G K) : bracket x x = 0 := by
  ext i
  · rfl
  · simp only [bracket_edge, zero_edge]
    rw [CommField.mul_comm (x.vert i.v) (x.vert i.u), CommField.sub_self]

theorem bracket_antisymm (x y : GraphLieAlg G K) : bracket x y = -(bracket y x) := by
  ext i
  · simp [CommField.neg_zero]
  · simp only [bracket_edge, neg_edge, CommField.sub_eq_add_neg, CommField.neg_add,
      CommField.neg_neg]
    rw [CommField.mul_comm (y.vert i.u) (x.vert i.v),
        CommField.mul_comm (y.vert i.v) (x.vert i.u), CommField.add_comm]

theorem bracket_two_step (x y z : GraphLieAlg G K) :
    bracket (bracket x y) z = 0 := by
  ext i
  · rfl
  · simp only [bracket_edge, bracket_vert, zero_edge, CommField.zero_mul, CommField.sub_self]

theorem bracket_two_step_right (x y z : GraphLieAlg G K) :
    bracket x (bracket y z) = 0 := by
  rw [bracket_antisymm, bracket_two_step, neg_zero]

theorem bracket_jacobi (x y z : GraphLieAlg G K) :
    bracket (bracket x y) z + bracket (bracket y z) x + bracket (bracket z x) y = 0 := by
  rw [bracket_two_step, bracket_two_step, bracket_two_step, zero_add, zero_add]

theorem bracket_vertBasis_edge (e : Edge G) :
    bracket (vertBasis e.u) (vertBasis e.v) = (edgeBasis e : GraphLieAlg G K) := by
  ext i
  · rfl
  · simp only [bracket_edge, vertBasis, edgeBasis, kronecker]
    by_cases he : e = i
    · subst he
      have hne : e.u ≠ e.v := e.ne
      have hne' : e.v ≠ e.u := hne.symm
      simp [hne, hne', CommField.mul_one, CommField.mul_zero,
            CommField.sub_eq_add_neg, CommField.neg_zero, CommField.add_zero]
    · simp only [he, ↓reduceIte]
      have h1 : ¬ (e.u = i.u ∧ e.v = i.v) := by
        rintro ⟨hu, hv⟩; exact he (Subtype.ext (Prod.ext hu hv))
      have h2 : ¬ (e.u = i.v ∧ e.v = i.u) := by
        rintro ⟨huv, hvu⟩
        have hlt1 : e.u < e.v := e.lt
        have hlt2 : i.u < i.v := i.lt
        rw [huv, hvu] at hlt1
        exact Nat.lt_asymm hlt1 hlt2
      have t1 : (if e.u = i.u then (1 : K) else 0) * (if e.v = i.v then 1 else 0) = 0 := by
        by_cases hu : e.u = i.u
        · have hv : e.v ≠ i.v := fun h => h1 ⟨hu, h⟩
          simp [hu, hv, CommField.mul_zero]
        · simp [hu, CommField.zero_mul]
      have t2 : (if e.u = i.v then (1 : K) else 0) * (if e.v = i.u then 1 else 0) = 0 := by
        by_cases huv : e.u = i.v
        · have hvu : e.v ≠ i.u := fun h => h2 ⟨huv, h⟩
          simp [huv, hvu, CommField.mul_zero]
        · simp [huv, CommField.zero_mul]
      rw [t1, t2, CommField.sub_self]

theorem bracket_vertBasis_edge_rev (e : Edge G) :
    bracket (vertBasis e.v) (vertBasis e.u) = -(edgeBasis e : GraphLieAlg G K) := by
  rw [bracket_antisymm, bracket_vertBasis_edge]

theorem bracket_vertBasis_of_lt_adj {u v : Fin n} (hlt : u < v) (hadj : G.adj u v) :
    bracket (vertBasis u : GraphLieAlg G K) (vertBasis v) = edgeBasis ⟨(u, v), ⟨hlt, hadj⟩⟩ :=
  bracket_vertBasis_edge ⟨(u, v), ⟨hlt, hadj⟩⟩

theorem bracket_vertBasis_of_not_adj {u v : Fin n} (h : ¬ G.adj u v) :
    bracket (vertBasis u : GraphLieAlg G K) (vertBasis v) = 0 := by
  ext i
  · rfl
  · simp only [bracket_edge, vertBasis, zero_edge, kronecker]
    have t1 : (if u = i.u then (1 : K) else 0) * (if v = i.v then 1 else 0) = 0 := by
      by_cases hu : u = i.u
      · by_cases hv : v = i.v
        · exfalso; rw [hu, hv] at h; exact h i.adj
        · simp [hu, hv, CommField.mul_zero]
      · simp [hu, CommField.zero_mul]
    have t2 : (if u = i.v then (1 : K) else 0) * (if v = i.u then 1 else 0) = 0 := by
      by_cases hu : u = i.v
      · by_cases hv : v = i.u
        · exfalso; rw [hu, hv] at h; exact h (G.symm i.adj)
        · simp [hu, hv, CommField.mul_zero]
      · simp [hu, CommField.zero_mul]
    rw [t1, t2, CommField.sub_self]

theorem bracket_edgeBasis_left (e : Edge G) (y : GraphLieAlg G K) :
    bracket (edgeBasis e) y = 0 := by
  ext i
  · rfl
  · simp [edgeBasis, CommField.zero_mul, CommField.sub_self]

theorem bracket_edgeBasis_right (x : GraphLieAlg G K) (e : Edge G) :
    bracket x (edgeBasis e) = 0 := by
  ext i
  · rfl
  · simp [edgeBasis, CommField.mul_zero, CommField.sub_self]

def IsCentral (x : GraphLieAlg G K) : Prop :=
  ∀ y : GraphLieAlg G K, bracket x y = 0

theorem isCentral_iff (x : GraphLieAlg G K) :
    IsCentral x ↔ ∀ u : Fin n, ¬ G.IsIsolated u → x.vert u = 0 := by
  constructor
  · intro hcent u hnotiso
    have hv_ex : ∃ v, G.adj u v :=
      Classical.byContradiction fun hno => hnotiso fun v huv => hno ⟨v, huv⟩
    rcases hv_ex with ⟨v, huv⟩
    let e := Edge.mkOfAdj huv
    have heq := congrArg (fun z => z.edge e) (hcent (vertBasis v))
    simp only [bracket_edge, zero_edge, vertBasis, kronecker] at heq
    unfold e Edge.mkOfAdj at heq
    by_cases hlt : u < v
    · simp only [hlt, ↓reduceDIte, Edge.u, Edge.v] at heq
      have hne : v ≠ u := (G.ne_of_adj huv).symm
      simp only [↓reduceIte, hne, CommField.mul_one, CommField.mul_zero,
        CommField.sub_eq_add_neg, CommField.neg_zero, CommField.add_zero] at heq
      exact heq
    · simp only [hlt, ↓reduceDIte, Edge.u, Edge.v] at heq
      have hne : v ≠ u := (G.ne_of_adj huv).symm
      simp only [↓reduceIte, hne, CommField.mul_one, CommField.mul_zero,
        CommField.sub_eq_add_neg, CommField.zero_add] at heq
      exact (CommField.neg_eq_zero_iff (x.vert u)).mp heq
  · intro h y
    ext i
    · rfl
    · simp only [bracket_edge, zero_edge]
      have hu : x.vert i.u = 0 := h i.u fun hiso => hiso i.v i.adj
      have hv : x.vert i.v = 0 := h i.v fun hiso => hiso i.u (G.symm i.adj)
      rw [hu, hv, CommField.zero_mul, CommField.zero_mul, CommField.sub_self]

theorem isCentral_edgeBasis (e : Edge G) : IsCentral (edgeBasis e : GraphLieAlg G K) :=
  fun y => bracket_edgeBasis_left e y

theorem isCentral_zero : IsCentral (0 : GraphLieAlg G K) :=
  fun y => bracket_zero_left y

theorem isCentral_add {x y : GraphLieAlg G K} (hx : IsCentral x) (hy : IsCentral y) :
    IsCentral (x + y) := by
  intro z; rw [bracket_add_left, hx z, hy z, zero_add]

theorem isCentral_neg {x : GraphLieAlg G K} (hx : IsCentral x) : IsCentral (-x) := by
  intro z; rw [bracket_neg_left, hx z, neg_zero]

theorem isCentral_smul {c : K} {x : GraphLieAlg G K} (hx : IsCentral x) :
    IsCentral (smul c x) := by
  intro z; rw [bracket_smul_left, hx z, smul_zero]

/-- Extract the `e`-coordinate of `[x, vertBasis w]` when `w` is an endpoint of `e`. -/
theorem bracket_vertBasis_edge_u (x : GraphLieAlg G K) (e : Edge G) :
    (bracket x (vertBasis e.v)).edge e = x.vert e.u := by
  simp only [bracket_edge, vertBasis, kronecker]
  have hne : e.v ≠ e.u := e.ne.symm
  simp [hne, CommField.mul_one, CommField.mul_zero, CommField.sub_zero]

theorem bracket_vertBasis_edge_v (x : GraphLieAlg G K) (e : Edge G) :
    (bracket x (vertBasis e.u)).edge e = -(x.vert e.v) := by
  simp only [bracket_edge, vertBasis, kronecker]
  have hne : e.u ≠ e.v := e.ne
  simp [hne, CommField.mul_one, CommField.mul_zero, CommField.zero_sub]

theorem bracket_vertBasis_edge_other (x : GraphLieAlg G K) (e : Edge G) (w : Fin n)
    (hu : w ≠ e.u) (hv : w ≠ e.v) :
    (bracket x (vertBasis w)).edge e = 0 := by
  simp only [bracket_edge, vertBasis, kronecker, hu, hv, ↓reduceIte,
    CommField.mul_zero, CommField.sub_self]

end GraphLieAlg

/-! ## Edge Sums, Basis Decomposition, and Linear/Bilinear Maps -/

variable {G : SimpleGraph n}

def edgeSum (f : Edge G → K) : K :=
  finSum fun i => finSum fun j =>
    if h : i < j ∧ G.adj i j then f ⟨(i, j), h⟩ else 0

theorem edgeSum_zero : edgeSum (G := G) (fun _ => (0 : K)) = 0 := by
  unfold edgeSum
  have h1 : ∀ i : Fin n, finSum (fun j : Fin n => if _ : i < j ∧ G.adj i j then (0 : K) else 0) = 0 := by
    intro i
    rw [finSum_congr (g := fun _ => 0) (fun j => by split <;> rfl)]
    exact finSum_zero
  rw [finSum_congr h1]
  exact finSum_zero

theorem edgeSum_congr {f g : Edge G → K} (h : ∀ e, f e = g e) :
    edgeSum f = edgeSum g := by
  unfold edgeSum
  apply finSum_congr; intro i
  apply finSum_congr; intro j
  split
  · exact h _
  · rfl

theorem edgeSum_add (f g : Edge G → K) :
    edgeSum (fun e => f e + g e) = edgeSum f + edgeSum g := by
  unfold edgeSum
  rw [← finSum_add]
  apply finSum_congr; intro i
  rw [← finSum_add]
  apply finSum_congr; intro j
  split
  · rfl
  · exact (CommField.zero_add 0).symm

theorem edgeSum_neg (f : Edge G → K) :
    edgeSum (fun e => -f e) = -edgeSum f := by
  unfold edgeSum
  rw [← finSum_neg]
  apply finSum_congr; intro i
  rw [← finSum_neg]
  apply finSum_congr; intro j
  split
  · rfl
  · exact CommField.neg_zero.symm

theorem edgeSum_mul_left (c : K) (f : Edge G → K) :
    edgeSum (fun e => c * f e) = c * edgeSum f := by
  unfold edgeSum
  rw [← finSum_mul_left]
  apply finSum_congr; intro i
  rw [← finSum_mul_left]
  apply finSum_congr; intro j
  split
  · rfl
  · exact (CommField.mul_zero c).symm

theorem edgeSum_mul_right (f : Edge G → K) (c : K) :
    edgeSum (fun e => f e * c) = edgeSum f * c := by
  rw [edgeSum_congr (fun e => CommField.mul_comm _ _), edgeSum_mul_left, CommField.mul_comm]

theorem edgeSum_finSum_swap {m : Nat} (f : Edge G → Fin m → K) :
    edgeSum (fun e => finSum (fun k => f e k)) =
    finSum (fun k => edgeSum (fun e => f e k)) := by
  unfold edgeSum
  have h1 : ∀ i j : Fin n,
      (if h : i < j ∧ G.adj i j then finSum (fun k => f ⟨(i, j), h⟩ k) else (0 : K)) =
      finSum (fun k => if h : i < j ∧ G.adj i j then f ⟨(i, j), h⟩ k else 0) := by
    intro i j
    split
    · rfl
    · exact finSum_zero.symm
  have h2 : ∀ i : Fin n,
      finSum (fun j => if h : i < j ∧ G.adj i j then finSum (fun k => f ⟨(i, j), h⟩ k) else (0 : K)) =
      finSum (fun k => finSum (fun j => if h : i < j ∧ G.adj i j then f ⟨(i, j), h⟩ k else 0)) := by
    intro i
    rw [finSum_congr (h1 i)]
    exact finSum_swap _
  rw [finSum_congr h2]
  exact finSum_swap _

theorem edgeSum_ite_eq (e0 : Edge G) (f : Edge G → K) :
    edgeSum (fun e => if e = e0 then f e else 0) = f e0 := by
  unfold edgeSum
  have h1 : ∀ i : Fin n,
      finSum (fun j : Fin n =>
        if h : i < j ∧ G.adj i j then
          if (⟨(i, j), h⟩ : Edge G) = e0 then f ⟨(i, j), h⟩ else (0 : K)
        else 0) =
      if i = e0.u then f e0 else 0 := by
    intro i
    by_cases hi : i = e0.u
    · subst hi
      simp only [↓reduceIte]
      have h2 : ∀ j : Fin n,
          (if h : e0.u < j ∧ G.adj e0.u j then
            if (⟨(e0.u, j), h⟩ : Edge G) = e0 then f ⟨(e0.u, j), h⟩ else (0 : K)
          else 0) =
          if j = e0.v then f e0 else 0 := by
        intro j
        by_cases hj : j = e0.v
        · subst hj
          have hprop : e0.u < e0.v ∧ G.adj e0.u e0.v := ⟨e0.lt, e0.adj⟩
          have heq : (⟨(e0.u, e0.v), hprop⟩ : Edge G) = e0 := Subtype.ext rfl
          simp [hprop, heq]
        · simp only [hj, ↓reduceIte]
          split
          · rename_i hprop
            have hne : (⟨(e0.u, j), hprop⟩ : Edge G) ≠ e0 := fun heq => hj (congrArg Edge.v heq)
            simp [hne]
          · rfl
      rw [finSum_congr h2]
      exact finSum_ite_eq e0.v (fun _ => f e0)
    · simp only [hi, ↓reduceIte]
      have h2 : ∀ j : Fin n,
          (if h : i < j ∧ G.adj i j then
            if (⟨(i, j), h⟩ : Edge G) = e0 then f ⟨(i, j), h⟩ else (0 : K)
          else 0) = 0 := by
        intro j
        split
        · rename_i hprop
          have hne : (⟨(i, j), hprop⟩ : Edge G) ≠ e0 := fun heq => hi (congrArg Edge.u heq)
          simp [hne]
        · rfl
      rw [finSum_congr h2]
      exact finSum_zero
  rw [finSum_congr h1]
  exact finSum_ite_eq e0.u (fun _ => f e0)

def finSumVec : {m : Nat} → (Fin m → GraphLieAlg G K) → GraphLieAlg G K
  | 0, _ => 0
  | _ + 1, f => f 0 + finSumVec (fun i => f i.succ)

theorem finSumVec_vert : {m : Nat} → (f : Fin m → GraphLieAlg G K) → (w : Fin n) →
    (finSumVec f).vert w = finSum (fun i => (f i).vert w)
  | 0, _, _ => rfl
  | _ + 1, f, w => by
    simp only [finSumVec, finSum, GraphLieAlg.add_vert]
    rw [finSumVec_vert (fun i => f i.succ) w]

theorem finSumVec_edge : {m : Nat} → (f : Fin m → GraphLieAlg G K) → (e : Edge G) →
    (finSumVec f).edge e = finSum (fun i => (f i).edge e)
  | 0, _, _ => rfl
  | _ + 1, f, e => by
    simp only [finSumVec, finSum, GraphLieAlg.add_edge]
    rw [finSumVec_edge (fun i => f i.succ) e]

def edgeSumVec (f : Edge G → GraphLieAlg G K) : GraphLieAlg G K :=
  finSumVec fun i => finSumVec fun j =>
    if h : i < j ∧ G.adj i j then f ⟨(i, j), h⟩ else 0

theorem edgeSumVec_vert (f : Edge G → GraphLieAlg G K) (w : Fin n) :
    (edgeSumVec f).vert w = edgeSum (fun e => (f e).vert w) := by
  unfold edgeSumVec edgeSum
  rw [finSumVec_vert]
  apply finSum_congr; intro i
  rw [finSumVec_vert]
  apply finSum_congr; intro j
  split <;> rfl

theorem edgeSumVec_edge (f : Edge G → GraphLieAlg G K) (e0 : Edge G) :
    (edgeSumVec f).edge e0 = edgeSum (fun e => (f e).edge e0) := by
  unfold edgeSumVec edgeSum
  rw [finSumVec_edge]
  apply finSum_congr; intro i
  rw [finSumVec_edge]
  apply finSum_congr; intro j
  split <;> rfl

theorem GraphLieAlg.basis_decomp (x : GraphLieAlg G K) :
    x = finSumVec (fun u => GraphLieAlg.smul (x.vert u) (GraphLieAlg.vertBasis u)) +
        edgeSumVec (fun e => GraphLieAlg.smul (x.edge e) (GraphLieAlg.edgeBasis e)) := by
  ext w
  · simp only [GraphLieAlg.add_vert, finSumVec_vert, edgeSumVec_vert,
      GraphLieAlg.smul_vert, GraphLieAlg.vertBasis, GraphLieAlg.edgeBasis]
    have h1 : finSum (fun u => x.vert u * kronecker u w) = x.vert w := by
      rw [finSum_congr fun u => CommField.mul_comm _ _]
      exact finSum_kronecker_mul w x.vert
    have h2 : edgeSum (fun e : Edge G => x.edge e * (0 : K)) = 0 := by
      rw [edgeSum_congr (g := fun _ => 0) (fun e => CommField.mul_zero _)]
      exact edgeSum_zero
    rw [h1, h2, CommField.add_zero]
  · simp only [GraphLieAlg.add_edge, finSumVec_edge, edgeSumVec_edge,
      GraphLieAlg.smul_edge, GraphLieAlg.vertBasis, GraphLieAlg.edgeBasis]
    have h1 : finSum (fun u : Fin n => x.vert u * (0 : K)) = 0 := by
      rw [finSum_congr (g := fun _ => 0) (fun u => CommField.mul_zero _)]
      exact finSum_zero
    have h2 : edgeSum (fun e : Edge G => x.edge e * (if e = w then (1 : K) else 0)) = x.edge w := by
      rw [edgeSum_congr (g := fun e => if e = w then x.edge e else 0) (fun e => by
        by_cases he : e = w
        · simp [he, CommField.mul_one]
        · simp [he, CommField.mul_zero])]
      exact edgeSum_ite_eq w x.edge
    rw [h1, h2, CommField.zero_add]

/-- Expand `[x, y]` as a double vertex-basis sum. -/
theorem GraphLieAlg.bracket_decomp (x y : GraphLieAlg G K) :
    GraphLieAlg.bracket x y =
      finSumVec (fun u => finSumVec (fun v => GraphLieAlg.smul (x.vert u * y.vert v)
        (GraphLieAlg.bracket (GraphLieAlg.vertBasis u) (GraphLieAlg.vertBasis v)))) := by
  ext i
  · simp only [GraphLieAlg.bracket_vert, finSumVec_vert, GraphLieAlg.smul_vert,
      CommField.mul_zero]
    rw [finSum_congr (g := fun _ => 0) fun u => finSum_zero]
    exact finSum_zero.symm
  · simp only [GraphLieAlg.bracket_edge, finSumVec_edge, GraphLieAlg.smul_edge,
      GraphLieAlg.vertBasis]
    have hinner : ∀ u : Fin n,
        finSum (fun w => x.vert u * y.vert w *
          (kronecker u i.u * kronecker w i.v - kronecker u i.v * kronecker w i.u)) =
        x.vert u * kronecker u i.u * y.vert i.v - x.vert u * kronecker u i.v * y.vert i.u := by
      intro u
      have hsub : ∀ w : Fin n,
          x.vert u * y.vert w * (kronecker u i.u * kronecker w i.v - kronecker u i.v * kronecker w i.u) =
          (x.vert u * kronecker u i.u) * (y.vert w * kronecker w i.v) +
          -((x.vert u * kronecker u i.v) * (y.vert w * kronecker w i.u)) := by
        intro w
        rw [CommField.sub_eq_add_neg, CommField.left_distrib, CommField.mul_neg]
        congr 1
        · calc x.vert u * y.vert w * (kronecker u i.u * kronecker w i.v)
              = x.vert u * (y.vert w * (kronecker u i.u * kronecker w i.v)) := CommField.mul_assoc _ _ _
            _ = x.vert u * ((kronecker u i.u * kronecker w i.v) * y.vert w) := by rw [CommField.mul_comm (y.vert w)]
            _ = x.vert u * (kronecker u i.u * (kronecker w i.v * y.vert w)) := by rw [CommField.mul_assoc]
            _ = (x.vert u * kronecker u i.u) * (y.vert w * kronecker w i.v) := by
                rw [← CommField.mul_assoc, CommField.mul_comm (kronecker w i.v)]
        · congr 1
          calc x.vert u * y.vert w * (kronecker u i.v * kronecker w i.u)
              = x.vert u * (y.vert w * (kronecker u i.v * kronecker w i.u)) := CommField.mul_assoc _ _ _
            _ = x.vert u * ((kronecker u i.v * kronecker w i.u) * y.vert w) := by rw [CommField.mul_comm (y.vert w)]
            _ = x.vert u * (kronecker u i.v * (kronecker w i.u * y.vert w)) := by rw [CommField.mul_assoc]
            _ = (x.vert u * kronecker u i.v) * (y.vert w * kronecker w i.u) := by
                rw [← CommField.mul_assoc, CommField.mul_comm (kronecker w i.u)]
      rw [finSum_congr hsub, finSum_add, finSum_neg, finSum_mul_left, finSum_mul_left,
          ← CommField.sub_eq_add_neg]
      have hv1 : finSum (fun w => y.vert w * kronecker w i.v) = y.vert i.v := by
        rw [finSum_congr fun w => CommField.mul_comm _ _]; exact finSum_kronecker_mul i.v y.vert
      have hv2 : finSum (fun w => y.vert w * kronecker w i.u) = y.vert i.u := by
        rw [finSum_congr fun w => CommField.mul_comm _ _]; exact finSum_kronecker_mul i.u y.vert
      rw [hv1, hv2]
    rw [finSum_congr hinner]
    have hsplit : finSum (fun u => x.vert u * kronecker u i.u * y.vert i.v -
                                    x.vert u * kronecker u i.v * y.vert i.u) =
        finSum (fun u => x.vert u * kronecker u i.u * y.vert i.v) +
        -(finSum (fun u => x.vert u * kronecker u i.v * y.vert i.u)) := by
      rw [← finSum_neg, ← finSum_add]
      exact finSum_congr fun u => CommField.sub_eq_add_neg _ _
    rw [hsplit, finSum_mul_right, finSum_mul_right, ← CommField.sub_eq_add_neg]
    have hu1 : finSum (fun u => x.vert u * kronecker u i.u) = x.vert i.u := by
      rw [finSum_congr fun u => CommField.mul_comm _ _]; exact finSum_kronecker_mul i.u x.vert
    have hu2 : finSum (fun u => x.vert u * kronecker u i.v) = x.vert i.v := by
      rw [finSum_congr fun u => CommField.mul_comm _ _]; exact finSum_kronecker_mul i.v x.vert
    rw [hu1, hu2]

/-! ### Linear Maps, Bilinear Maps, and Bilinear Forms -/

@[ext]
structure LinMap (G : SimpleGraph n) (K : Type u) [CommField K] where
  toFun : GraphLieAlg G K → GraphLieAlg G K
  map_add : ∀ x y, toFun (x + y) = toFun x + toFun y
  map_smul : ∀ c x, toFun (GraphLieAlg.smul c x) = GraphLieAlg.smul c (toFun x)

namespace LinMap

theorem map_zero (D : LinMap G K) : D.toFun 0 = 0 := by
  have h := D.map_smul 0 0
  rw [GraphLieAlg.zero_smul, GraphLieAlg.zero_smul] at h
  exact h

theorem map_neg (D : LinMap G K) (x : GraphLieAlg G K) : D.toFun (-x) = -(D.toFun x) := by
  rw [← GraphLieAlg.neg_one_smul x, D.map_smul, GraphLieAlg.neg_one_smul]

theorem map_finSumVec (D : LinMap G K) : {m : Nat} → (f : Fin m → GraphLieAlg G K) →
    D.toFun (finSumVec f) = finSumVec (fun i => D.toFun (f i))
  | 0, _ => D.map_zero
  | _ + 1, f => by
    simp only [finSumVec]
    rw [D.map_add, D.map_finSumVec (fun i => f i.succ)]

theorem map_edgeSumVec (D : LinMap G K) (f : Edge G → GraphLieAlg G K) :
    D.toFun (edgeSumVec f) = edgeSumVec (fun e => D.toFun (f e)) := by
  unfold edgeSumVec
  rw [D.map_finSumVec]
  congr 1; funext i
  rw [D.map_finSumVec]
  congr 1; funext j
  split
  · rfl
  · exact D.map_zero

def matA (D : LinMap G K) (w u : Fin n) : K := (D.toFun (GraphLieAlg.vertBasis u)).vert w
def matB (D : LinMap G K) (e : Edge G) (u : Fin n) : K := (D.toFun (GraphLieAlg.vertBasis u)).edge e
def matC (D : LinMap G K) (w : Fin n) (e : Edge G) : K := (D.toFun (GraphLieAlg.edgeBasis e)).vert w
def matF (D : LinMap G K) (e' e : Edge G) : K := (D.toFun (GraphLieAlg.edgeBasis e)).edge e'

end LinMap

/-- A general `K`-bilinear map `ψ : n_G × n_G → n_G`. -/
@[ext]
structure BilinMap (G : SimpleGraph n) (K : Type u) [CommField K] where
  toFun : GraphLieAlg G K → GraphLieAlg G K → GraphLieAlg G K
  map_add_left : ∀ x₁ x₂ y, toFun (x₁ + x₂) y = toFun x₁ y + toFun x₂ y
  map_add_right : ∀ x y₁ y₂, toFun x (y₁ + y₂) = toFun x y₁ + toFun x y₂
  map_smul_left : ∀ c x y, toFun (GraphLieAlg.smul c x) y = GraphLieAlg.smul c (toFun x y)
  map_smul_right : ∀ c x y, toFun x (GraphLieAlg.smul c y) = GraphLieAlg.smul c (toFun x y)

namespace BilinMap

def fixRight (ψ : BilinMap G K) (y : GraphLieAlg G K) : LinMap G K where
  toFun x := ψ.toFun x y
  map_add x₁ x₂ := ψ.map_add_left x₁ x₂ y
  map_smul c x := ψ.map_smul_left c x y

def fixLeft (ψ : BilinMap G K) (x : GraphLieAlg G K) : LinMap G K where
  toFun y := ψ.toFun x y
  map_add y₁ y₂ := ψ.map_add_right x y₁ y₂
  map_smul c y := ψ.map_smul_right c x y

theorem map_zero_left (ψ : BilinMap G K) (y : GraphLieAlg G K) : ψ.toFun 0 y = 0 :=
  (ψ.fixRight y).map_zero

theorem map_zero_right (ψ : BilinMap G K) (x : GraphLieAlg G K) : ψ.toFun x 0 = 0 :=
  (ψ.fixLeft x).map_zero

theorem map_neg_left (ψ : BilinMap G K) (x y : GraphLieAlg G K) : ψ.toFun (-x) y = -(ψ.toFun x y) :=
  (ψ.fixRight y).map_neg x

theorem map_neg_right (ψ : BilinMap G K) (x y : GraphLieAlg G K) : ψ.toFun x (-y) = -(ψ.toFun x y) :=
  (ψ.fixLeft x).map_neg y

theorem map_finSumVec_left (ψ : BilinMap G K) {m : Nat} (f : Fin m → GraphLieAlg G K)
    (y : GraphLieAlg G K) :
    ψ.toFun (finSumVec f) y = finSumVec (fun i => ψ.toFun (f i) y) :=
  (ψ.fixRight y).map_finSumVec f

theorem map_finSumVec_right (ψ : BilinMap G K) (x : GraphLieAlg G K) {m : Nat}
    (f : Fin m → GraphLieAlg G K) :
    ψ.toFun x (finSumVec f) = finSumVec (fun i => ψ.toFun x (f i)) :=
  (ψ.fixLeft x).map_finSumVec f

theorem map_edgeSumVec_left (ψ : BilinMap G K) (f : Edge G → GraphLieAlg G K)
    (y : GraphLieAlg G K) :
    ψ.toFun (edgeSumVec f) y = edgeSumVec (fun e => ψ.toFun (f e) y) :=
  (ψ.fixRight y).map_edgeSumVec f

theorem map_edgeSumVec_right (ψ : BilinMap G K) (x : GraphLieAlg G K)
    (f : Edge G → GraphLieAlg G K) :
    ψ.toFun x (edgeSumVec f) = edgeSumVec (fun e => ψ.toFun x (f e)) :=
  (ψ.fixLeft x).map_edgeSumVec f

theorem ext_basis {ψ₁ ψ₂ : BilinMap G K}
    (hVV : ∀ u v : Fin n, ψ₁.toFun (GraphLieAlg.vertBasis u) (GraphLieAlg.vertBasis v) =
                          ψ₂.toFun (GraphLieAlg.vertBasis u) (GraphLieAlg.vertBasis v))
    (hVE : ∀ u : Fin n, ∀ e : Edge G, ψ₁.toFun (GraphLieAlg.vertBasis u) (GraphLieAlg.edgeBasis e) =
                                      ψ₂.toFun (GraphLieAlg.vertBasis u) (GraphLieAlg.edgeBasis e))
    (hEV : ∀ e : Edge G, ∀ v : Fin n, ψ₁.toFun (GraphLieAlg.edgeBasis e) (GraphLieAlg.vertBasis v) =
                                      ψ₂.toFun (GraphLieAlg.edgeBasis e) (GraphLieAlg.vertBasis v))
    (hEE : ∀ e₁ e₂ : Edge G, ψ₁.toFun (GraphLieAlg.edgeBasis e₁) (GraphLieAlg.edgeBasis e₂) =
                             ψ₂.toFun (GraphLieAlg.edgeBasis e₁) (GraphLieAlg.edgeBasis e₂)) :
    ψ₁ = ψ₂ := by
  have hfun : ∀ x y : GraphLieAlg G K, ψ₁.toFun x y = ψ₂.toFun x y := by
    intro x y
    conv => lhs; rw [GraphLieAlg.basis_decomp x, GraphLieAlg.basis_decomp y]
    conv => rhs; rw [GraphLieAlg.basis_decomp x, GraphLieAlg.basis_decomp y]
    rw [ψ₁.map_add_right, ψ₂.map_add_right,
        ψ₁.map_finSumVec_right, ψ₂.map_finSumVec_right,
        ψ₁.map_edgeSumVec_right, ψ₂.map_edgeSumVec_right]
    congr 1
    · congr 1; funext v
      rw [ψ₁.map_smul_right, ψ₂.map_smul_right]
      congr 1
      rw [ψ₁.map_add_left, ψ₂.map_add_left,
          ψ₁.map_finSumVec_left, ψ₂.map_finSumVec_left,
          ψ₁.map_edgeSumVec_left, ψ₂.map_edgeSumVec_left]
      congr 1
      · congr 1; funext u; rw [ψ₁.map_smul_left, ψ₂.map_smul_left, hVV u v]
      · congr 1; funext e; rw [ψ₁.map_smul_left, ψ₂.map_smul_left, hEV e v]
    · congr 1; funext e₂
      rw [ψ₁.map_smul_right, ψ₂.map_smul_right]
      congr 1
      rw [ψ₁.map_add_left, ψ₂.map_add_left,
          ψ₁.map_finSumVec_left, ψ₂.map_finSumVec_left,
          ψ₁.map_edgeSumVec_left, ψ₂.map_edgeSumVec_left]
      congr 1
      · congr 1; funext u; rw [ψ₁.map_smul_left, ψ₂.map_smul_left, hVE u e₂]
      · congr 1; funext e₁; rw [ψ₁.map_smul_left, ψ₂.map_smul_left, hEE e₁ e₂]
  ext x y <;> rw [hfun x y]

def zero : BilinMap G K where
  toFun _ _ := 0
  map_add_left _ _ _ := (GraphLieAlg.zero_add 0).symm
  map_add_right _ _ _ := (GraphLieAlg.zero_add 0).symm
  map_smul_left c _ _ := (GraphLieAlg.smul_zero c).symm
  map_smul_right c _ _ := (GraphLieAlg.smul_zero c).symm

def add (ψ₁ ψ₂ : BilinMap G K) : BilinMap G K where
  toFun x y := ψ₁.toFun x y + ψ₂.toFun x y
  map_add_left x₁ x₂ y := by
    rw [ψ₁.map_add_left, ψ₂.map_add_left]
    ext i <;> exact CommField.add_add_add_comm _ _ _ _
  map_add_right x y₁ y₂ := by
    rw [ψ₁.map_add_right, ψ₂.map_add_right]
    ext i <;> exact CommField.add_add_add_comm _ _ _ _
  map_smul_left c x y := by
    rw [ψ₁.map_smul_left, ψ₂.map_smul_left]
    ext i <;> exact (CommField.left_distrib _ _ _).symm
  map_smul_right c x y := by
    rw [ψ₁.map_smul_right, ψ₂.map_smul_right]
    ext i <;> exact (CommField.left_distrib _ _ _).symm

def neg (ψ : BilinMap G K) : BilinMap G K where
  toFun x y := -(ψ.toFun x y)
  map_add_left x₁ x₂ y := by
    rw [ψ.map_add_left]; ext i <;> exact CommField.neg_add _ _
  map_add_right x y₁ y₂ := by
    rw [ψ.map_add_right]; ext i <;> exact CommField.neg_add _ _
  map_smul_left c x y := by
    rw [ψ.map_smul_left]; ext i <;> exact (CommField.mul_neg _ _).symm
  map_smul_right c x y := by
    rw [ψ.map_smul_right]; ext i <;> exact (CommField.mul_neg _ _).symm

def sub (ψ₁ ψ₂ : BilinMap G K) : BilinMap G K := add ψ₁ (neg ψ₂)

def smul (c : K) (ψ : BilinMap G K) : BilinMap G K where
  toFun x y := GraphLieAlg.smul c (ψ.toFun x y)
  map_add_left x₁ x₂ y := by
    rw [ψ.map_add_left]; ext i <;> exact CommField.left_distrib _ _ _
  map_add_right x y₁ y₂ := by
    rw [ψ.map_add_right]; ext i <;> exact CommField.left_distrib _ _ _
  map_smul_left a x y := by
    rw [ψ.map_smul_left]; ext i <;> simp only [GraphLieAlg.smul_vert, GraphLieAlg.smul_edge]
    · rw [← CommField.mul_assoc, CommField.mul_comm c a, CommField.mul_assoc]
    · rw [← CommField.mul_assoc, CommField.mul_comm c a, CommField.mul_assoc]
  map_smul_right a x y := by
    rw [ψ.map_smul_right]; ext i <;> simp only [GraphLieAlg.smul_vert, GraphLieAlg.smul_edge]
    · rw [← CommField.mul_assoc, CommField.mul_comm c a, CommField.mul_assoc]
    · rw [← CommField.mul_assoc, CommField.mul_comm c a, CommField.mul_assoc]

end BilinMap

/-- A scalar `K`-bilinear form `B : n_G × n_G → K`. -/
@[ext]
structure BilinForm (G : SimpleGraph n) (K : Type u) [CommField K] where
  toFun : GraphLieAlg G K → GraphLieAlg G K → K
  map_add_left : ∀ x₁ x₂ y, toFun (x₁ + x₂) y = toFun x₁ y + toFun x₂ y
  map_add_right : ∀ x y₁ y₂, toFun x (y₁ + y₂) = toFun x y₁ + toFun x y₂
  map_smul_left : ∀ c x y, toFun (GraphLieAlg.smul c x) y = c * toFun x y
  map_smul_right : ∀ c x y, toFun x (GraphLieAlg.smul c y) = c * toFun x y

namespace BilinForm

theorem map_zero_left (B : BilinForm G K) (y : GraphLieAlg G K) : B.toFun 0 y = 0 := by
  have h := B.map_smul_left 0 0 y
  rw [GraphLieAlg.zero_smul, CommField.zero_mul] at h
  exact h

theorem map_zero_right (B : BilinForm G K) (x : GraphLieAlg G K) : B.toFun x 0 = 0 := by
  have h := B.map_smul_right 0 x 0
  rw [GraphLieAlg.zero_smul, CommField.zero_mul] at h
  exact h

theorem map_neg_left (B : BilinForm G K) (x y : GraphLieAlg G K) :
    B.toFun (-x) y = -(B.toFun x y) := by
  rw [← GraphLieAlg.neg_one_smul x, B.map_smul_left, CommField.neg_one_mul]

theorem map_neg_right (B : BilinForm G K) (x y : GraphLieAlg G K) :
    B.toFun x (-y) = -(B.toFun x y) := by
  rw [← GraphLieAlg.neg_one_smul y, B.map_smul_right, CommField.neg_one_mul]

theorem map_finSumVec_left (B : BilinForm G K) : {m : Nat} → (f : Fin m → GraphLieAlg G K) →
    (y : GraphLieAlg G K) → B.toFun (finSumVec f) y = finSum (fun i => B.toFun (f i) y)
  | 0, _, y => B.map_zero_left y
  | _ + 1, f, y => by
    simp only [finSumVec, finSum]
    rw [B.map_add_left, B.map_finSumVec_left (fun i => f i.succ) y]

theorem map_finSumVec_right (B : BilinForm G K) (x : GraphLieAlg G K) :
    {m : Nat} → (f : Fin m → GraphLieAlg G K) →
    B.toFun x (finSumVec f) = finSum (fun i => B.toFun x (f i))
  | 0, _ => B.map_zero_right x
  | _ + 1, f => by
    simp only [finSumVec, finSum]
    rw [B.map_add_right, B.map_finSumVec_right x (fun i => f i.succ)]

theorem map_edgeSumVec_left (B : BilinForm G K) (f : Edge G → GraphLieAlg G K) (y : GraphLieAlg G K) :
    B.toFun (edgeSumVec f) y = edgeSum (fun e => B.toFun (f e) y) := by
  unfold edgeSumVec edgeSum
  rw [B.map_finSumVec_left]
  apply finSum_congr; intro i
  rw [B.map_finSumVec_left]
  apply finSum_congr; intro j
  split
  · rfl
  · exact B.map_zero_left y

theorem map_edgeSumVec_right (B : BilinForm G K) (x : GraphLieAlg G K) (f : Edge G → GraphLieAlg G K) :
    B.toFun x (edgeSumVec f) = edgeSum (fun e => B.toFun x (f e)) := by
  unfold edgeSumVec edgeSum
  rw [B.map_finSumVec_right]
  apply finSum_congr; intro i
  rw [B.map_finSumVec_right]
  apply finSum_congr; intro j
  split
  · rfl
  · exact B.map_zero_right x

def add (B₁ B₂ : BilinForm G K) : BilinForm G K where
  toFun x y := B₁.toFun x y + B₂.toFun x y
  map_add_left x₁ x₂ y := by rw [B₁.map_add_left, B₂.map_add_left]; exact CommField.add_add_add_comm _ _ _ _
  map_add_right x y₁ y₂ := by rw [B₁.map_add_right, B₂.map_add_right]; exact CommField.add_add_add_comm _ _ _ _
  map_smul_left c x y := by rw [B₁.map_smul_left, B₂.map_smul_left, CommField.left_distrib]
  map_smul_right c x y := by rw [B₁.map_smul_right, B₂.map_smul_right, CommField.left_distrib]

def neg (B : BilinForm G K) : BilinForm G K where
  toFun x y := -(B.toFun x y)
  map_add_left x₁ x₂ y := by rw [B.map_add_left, CommField.neg_add]
  map_add_right x y₁ y₂ := by rw [B.map_add_right, CommField.neg_add]
  map_smul_left c x y := by rw [B.map_smul_left, CommField.mul_neg]
  map_smul_right c x y := by rw [B.map_smul_right, CommField.mul_neg]

def sub (B₁ B₂ : BilinForm G K) : BilinForm G K := add B₁ (neg B₂)

def smul (c : K) (B : BilinForm G K) : BilinForm G K where
  toFun x y := c * B.toFun x y
  map_add_left x₁ x₂ y := by rw [B.map_add_left, CommField.left_distrib]
  map_add_right x y₁ y₂ := by rw [B.map_add_right, CommField.left_distrib]
  map_smul_left a x y := by
    rw [B.map_smul_left, ← CommField.mul_assoc, CommField.mul_comm c a, CommField.mul_assoc]
  map_smul_right a x y := by
    rw [B.map_smul_right, ← CommField.mul_assoc, CommField.mul_comm c a, CommField.mul_assoc]

/-- Tensor a scalar bilinear form `B` with a vector `c ∈ n_G`. -/
def tensor (B : BilinForm G K) (c : GraphLieAlg G K) : BilinMap G K where
  toFun x y := GraphLieAlg.smul (B.toFun x y) c
  map_add_left x₁ x₂ y := by
    rw [B.map_add_left]; ext i <;> exact CommField.right_distrib _ _ _
  map_add_right x y₁ y₂ := by
    rw [B.map_add_right]; ext i <;> exact CommField.right_distrib _ _ _
  map_smul_left a x y := by
    rw [B.map_smul_left]; ext i <;> exact CommField.mul_assoc _ _ _
  map_smul_right a x y := by
    rw [B.map_smul_right]; ext i <;> exact CommField.mul_assoc _ _ _

/-- Evaluate `B` on general vectors using its four basis blocks. -/
theorem apply_decomp (B : BilinForm G K) (x y : GraphLieAlg G K) :
    B.toFun x y =
      (finSum fun u => finSum fun v => x.vert u * (y.vert v * B.toFun (GraphLieAlg.vertBasis u) (GraphLieAlg.vertBasis v))) +
      (finSum fun u => edgeSum fun e => x.vert u * (y.edge e * B.toFun (GraphLieAlg.vertBasis u) (GraphLieAlg.edgeBasis e))) +
      (edgeSum fun e => finSum fun v => x.edge e * (y.vert v * B.toFun (GraphLieAlg.edgeBasis e) (GraphLieAlg.vertBasis v))) +
      (edgeSum fun e₁ => edgeSum fun e₂ => x.edge e₁ * (y.edge e₂ * B.toFun (GraphLieAlg.edgeBasis e₁) (GraphLieAlg.edgeBasis e₂))) := by
  conv => lhs; rw [GraphLieAlg.basis_decomp x, GraphLieAlg.basis_decomp y]
  rw [B.map_add_left, B.map_add_right, B.map_add_right,
      B.map_finSumVec_left, B.map_finSumVec_left,
      B.map_edgeSumVec_left, B.map_edgeSumVec_left]
  have h1 : finSum (fun u => B.toFun (GraphLieAlg.smul (x.vert u) (GraphLieAlg.vertBasis u))
              (finSumVec fun v => GraphLieAlg.smul (y.vert v) (GraphLieAlg.vertBasis v))) =
            finSum (fun u => finSum fun v => x.vert u * (y.vert v * B.toFun (GraphLieAlg.vertBasis u) (GraphLieAlg.vertBasis v))) := by
    apply finSum_congr; intro u
    rw [B.map_smul_left, B.map_finSumVec_right, ← finSum_mul_left]
    apply finSum_congr; intro v
    rw [B.map_smul_right]
  have h2 : finSum (fun u => B.toFun (GraphLieAlg.smul (x.vert u) (GraphLieAlg.vertBasis u))
              (edgeSumVec fun e => GraphLieAlg.smul (y.edge e) (GraphLieAlg.edgeBasis e))) =
            finSum (fun u => edgeSum fun e => x.vert u * (y.edge e * B.toFun (GraphLieAlg.vertBasis u) (GraphLieAlg.edgeBasis e))) := by
    apply finSum_congr; intro u
    rw [B.map_smul_left, B.map_edgeSumVec_right, ← edgeSum_mul_left]
    apply edgeSum_congr; intro e
    rw [B.map_smul_right]
  have h3 : edgeSum (fun e => B.toFun (GraphLieAlg.smul (x.edge e) (GraphLieAlg.edgeBasis e))
              (finSumVec fun v => GraphLieAlg.smul (y.vert v) (GraphLieAlg.vertBasis v))) =
            edgeSum (fun e => finSum fun v => x.edge e * (y.vert v * B.toFun (GraphLieAlg.edgeBasis e) (GraphLieAlg.vertBasis v))) := by
    apply edgeSum_congr; intro e
    rw [B.map_smul_left, B.map_finSumVec_right, ← finSum_mul_left]
    apply finSum_congr; intro v
    rw [B.map_smul_right]
  have h4 : edgeSum (fun e₁ => B.toFun (GraphLieAlg.smul (x.edge e₁) (GraphLieAlg.edgeBasis e₁))
              (edgeSumVec fun e₂ => GraphLieAlg.smul (y.edge e₂) (GraphLieAlg.edgeBasis e₂))) =
            edgeSum (fun e₁ => edgeSum fun e₂ => x.edge e₁ * (y.edge e₂ * B.toFun (GraphLieAlg.edgeBasis e₁) (GraphLieAlg.edgeBasis e₂))) := by
    apply edgeSum_congr; intro e₁
    rw [B.map_smul_left, B.map_edgeSumVec_right, ← edgeSum_mul_left]
    apply edgeSum_congr; intro e₂
    rw [B.map_smul_right]
  rw [h1, h2, h3, h4, ← CommField.add_assoc]

end BilinForm

/-! ### Vicinal Incidence Algebra and Induced Edge Operator -/

/-- `A ∈ Inc_K(V, ≼_G)`: `A w u = 0` whenever `¬ (w ≼_G u)`. -/
def InVicinalInc (G : SimpleGraph n) (A : Fin n → Fin n → K) : Prop :=
  ∀ w u : Fin n, ¬ G.VicinalLe w u → A w u = 0

/-- Induced edge-space matrix `Â_{e', e} = ([A(e.u), e.v] + [e.u, A(e.v)])_{e'}`. -/
def inducedEdgeMat (G : SimpleGraph n) (A : Fin n → Fin n → K) (e' e : Edge G) : K :=
  (A e'.u e.u * kronecker e.v e'.v - A e'.v e.u * kronecker e.v e'.u) +
  (kronecker e.u e'.u * A e'.v e.v - kronecker e.u e'.v * A e'.u e.v)

/-- `D ∈ Der(n_G)` iff `D([x, y]) = [D(x), y] + [x, D(y)]`. -/
def IsDerivation (G : SimpleGraph n) (D : LinMap G K) : Prop :=
  ∀ x y : GraphLieAlg G K,
    D.toFun (GraphLieAlg.bracket x y) =
      GraphLieAlg.bracket (D.toFun x) y + GraphLieAlg.bracket x (D.toFun y)

end LieAlgebra

end GraphLeibniz
