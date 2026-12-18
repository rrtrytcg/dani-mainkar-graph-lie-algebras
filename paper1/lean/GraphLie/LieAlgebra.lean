import GraphLie.Basic

/-!
# The Dani–Mainkar 2-Step Nilpotent Graph Lie Algebra `n_G`

Given a finite simple graph `G` on `Fin n` and an arbitrary commutative field `K` (including `char(K) = 2`),
we define the Dani–Mainkar graph Lie algebra `GraphLie G K = V_K ⊕ E_K` with bracket:
- `[x, y]_V = 0`
- `[x, y]_e = x_u y_v - x_v y_u` for each oriented edge `e = (u, v)` with `u < v` and `G.adj u v`.

We prove all Lie algebra axioms (bilinearity, alternativity, antisymmetry, 2-step nilpotency,
Jacobi identity), basis bracket formulas, and the exact characterization of the center `z(n_G)`.
-/

namespace GraphLie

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

/-- Construct an edge from any adjacent pair `(a, b)`. -/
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
def smul (c : K) (x : GraphLieAlg G K) : GraphLieAlg G K :=
  ⟨fun i => c * x.vert i, fun e => c * x.edge e⟩

instance : Zero (GraphLieAlg G K) := ⟨zero⟩
instance : Add (GraphLieAlg G K) := ⟨add⟩
instance : Neg (GraphLieAlg G K) := ⟨neg⟩

@[simp] theorem zero_vert (i : Fin n) : (0 : GraphLieAlg G K).vert i = 0 := rfl
@[simp] theorem zero_edge (e : Edge G) : (0 : GraphLieAlg G K).edge e = 0 := rfl
@[simp] theorem add_vert (x y : GraphLieAlg G K) (i : Fin n) : (x + y).vert i = x.vert i + y.vert i := rfl
@[simp] theorem add_edge (x y : GraphLieAlg G K) (e : Edge G) : (x + y).edge e = x.edge e + y.edge e := rfl
@[simp] theorem neg_vert (x : GraphLieAlg G K) (i : Fin n) : (-x).vert i = -x.vert i := rfl
@[simp] theorem neg_edge (x : GraphLieAlg G K) (e : Edge G) : (-x).edge e = -x.edge e := rfl
@[simp] theorem smul_vert (c : K) (x : GraphLieAlg G K) (i : Fin n) : (smul c x).vert i = c * x.vert i := rfl
@[simp] theorem smul_edge (c : K) (x : GraphLieAlg G K) (e : Edge G) : (smul c x).edge e = c * x.edge e := rfl

/-- Vertex basis vector `v_i ∈ V_K ⊆ n_G`. -/
def vertBasis (i : Fin n) : GraphLieAlg G K :=
  ⟨fun j => kronecker i j, fun _ => 0⟩

/-- Edge basis vector `e ∈ E_K ⊆ n_G`. -/
def edgeBasis (e : Edge G) : GraphLieAlg G K :=
  ⟨fun _ => 0, fun e' => if e = e' then 1 else 0⟩

/-- The Lie bracket on `n_G`. -/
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
    calc (x.vert i.u * z.vert i.v + y.vert i.u * z.vert i.v) +
           (-(x.vert i.v * z.vert i.u) + -(y.vert i.v * z.vert i.u))
        = x.vert i.u * z.vert i.v +
          (y.vert i.u * z.vert i.v + (-(x.vert i.v * z.vert i.u) + -(y.vert i.v * z.vert i.u))) :=
            CommField.add_assoc _ _ _
      _ = x.vert i.u * z.vert i.v +
          ((y.vert i.u * z.vert i.v + -(x.vert i.v * z.vert i.u)) + -(y.vert i.v * z.vert i.u)) := by
            rw [← CommField.add_assoc (y.vert i.u * z.vert i.v)]
      _ = x.vert i.u * z.vert i.v +
          ((-(x.vert i.v * z.vert i.u) + y.vert i.u * z.vert i.v) + -(y.vert i.v * z.vert i.u)) := by
            rw [CommField.add_comm (y.vert i.u * z.vert i.v)]
      _ = x.vert i.u * z.vert i.v +
          (-(x.vert i.v * z.vert i.u) + (y.vert i.u * z.vert i.v + -(y.vert i.v * z.vert i.u))) := by
            rw [CommField.add_assoc]
      _ = (x.vert i.u * z.vert i.v + -(x.vert i.v * z.vert i.u)) +
          (y.vert i.u * z.vert i.v + -(y.vert i.v * z.vert i.u)) := by
            rw [← CommField.add_assoc]

theorem bracket_add_right (x y z : GraphLieAlg G K) :
    bracket x (y + z) = bracket x y + bracket x z := by
  ext i
  · simp [CommField.zero_add]
  · simp only [bracket_edge, add_vert, add_edge, CommField.left_distrib,
      CommField.sub_eq_add_neg, CommField.neg_add]
    calc (x.vert i.u * y.vert i.v + x.vert i.u * z.vert i.v) +
           (-(x.vert i.v * y.vert i.u) + -(x.vert i.v * z.vert i.u))
        = x.vert i.u * y.vert i.v +
          (x.vert i.u * z.vert i.v + (-(x.vert i.v * y.vert i.u) + -(x.vert i.v * z.vert i.u))) :=
            CommField.add_assoc _ _ _
      _ = x.vert i.u * y.vert i.v +
          ((x.vert i.u * z.vert i.v + -(x.vert i.v * y.vert i.u)) + -(x.vert i.v * z.vert i.u)) := by
            rw [← CommField.add_assoc (x.vert i.u * z.vert i.v)]
      _ = x.vert i.u * y.vert i.v +
          ((-(x.vert i.v * y.vert i.u) + x.vert i.u * z.vert i.v) + -(x.vert i.v * z.vert i.u)) := by
            rw [CommField.add_comm (x.vert i.u * z.vert i.v)]
      _ = x.vert i.u * y.vert i.v +
          (-(x.vert i.v * y.vert i.u) + (x.vert i.u * z.vert i.v + -(x.vert i.v * z.vert i.u))) := by
            rw [CommField.add_assoc]
      _ = (x.vert i.u * y.vert i.v + -(x.vert i.v * y.vert i.u)) +
          (x.vert i.u * z.vert i.v + -(x.vert i.v * z.vert i.u)) := by
            rw [← CommField.add_assoc]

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

/-- Alternativity: `[x, x] = 0`. -/
theorem bracket_self (x : GraphLieAlg G K) : bracket x x = 0 := by
  ext i
  · rfl
  · simp only [bracket_edge, zero_edge]
    rw [CommField.mul_comm (x.vert i.v) (x.vert i.u), CommField.sub_self]

/-- Antisymmetry: `[x, y] = -[y, x]`. -/
theorem bracket_antisymm (x y : GraphLieAlg G K) : bracket x y = -(bracket y x) := by
  ext i
  · simp [CommField.neg_zero]
  · simp only [bracket_edge, neg_edge, CommField.sub_eq_add_neg, CommField.neg_add,
      CommField.neg_neg]
    rw [CommField.mul_comm (y.vert i.u) (x.vert i.v),
        CommField.mul_comm (y.vert i.v) (x.vert i.u), CommField.add_comm]

/-- 2-step nilpotency: `[[x, y], z] = 0`. -/
theorem bracket_two_step (x y z : GraphLieAlg G K) :
    bracket (bracket x y) z = 0 := by
  ext i
  · rfl
  · simp only [bracket_edge, bracket_vert, zero_edge, CommField.zero_mul, CommField.sub_self]

/-- Jacobi identity: `[[x, y], z] + [[y, z], x] + [[z, x], y] = 0`. -/
theorem bracket_jacobi (x y z : GraphLieAlg G K) :
    bracket (bracket x y) z + bracket (bracket y z) x + bracket (bracket z x) y = 0 := by
  rw [bracket_two_step, bracket_two_step, bracket_two_step]
  ext i
  · simp [CommField.zero_add]
  · simp [CommField.zero_add]

/-- Every edge basis vector is the bracket of its two endpoint vertex basis vectors. -/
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
        rintro ⟨hu, hv⟩
        apply he
        exact Subtype.ext (Prod.ext hu hv)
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

/-- Non-adjacent vertices have zero bracket. -/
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

/-- Edge basis vectors are central. -/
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

/-- Characterization of the center `z(n_G)`: an element `x` is central iff its vertex
component vanishes on every non-isolated vertex. -/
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

end GraphLieAlg

end LieAlgebra

end GraphLie
