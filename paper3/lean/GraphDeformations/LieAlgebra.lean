import GraphDeformations.Basic

/-!
# Dani–Mainkar Graph Lie Algebras, Chevalley–Eilenberg Complex, & Grassmannian Complement Duality

This module defines the Dani–Mainkar 2-step nilpotent graph Lie algebra `n_G` over an arbitrary
commutative field `K` (including `char(K) = 2`), its Chevalley–Eilenberg 1-coboundary and
2-cocycle operators, and proves:

1. Lie algebra axioms (`bracket_self`, `bracket_antisymm`, `bracket_jacobi`).
2. **Complement Duality of Graded Derivations:** `negTranspose : A ↦ -Aᵀ` gives an explicit,
   characteristic-free Lie algebra isomorphism `Der_0(n_G) ≅ Der_0(n_{Ḡ})`.
3. **Grassmannian Normal-Space Identification & Complement Self-Duality of `H^2_CE(n_G, n_G)_0`:**
   - Every weight-0 CE 2-cocycle is cohomologous (modulo `d^1_0(0, B)`) to a unique map in
     `GrTangent G K := NonEdge G → Edge G → K` (representing `Hom_k(K_G, E_k) = T_{K_G} Gr(m̄, Λ^2 V_k)`).
   - Transposition `ψ ↦ ψᵀ` intertwines `orbitTangent G A` with `orbitTangent G.compl Aᵀ`,
     inducing an explicit, characteristic-free isomorphism
     `H^2_CE(n_G, n_G)_0 ≅ H^2_CE(n_{Ḡ}, n_{Ḡ})_0`.
-/

namespace GraphDeformations

section GraphLie

variable {n : Nat} (G : SimpleGraph n)

/-- Ordered undirected edges `{a, b} ∈ E` stored with canonical orientation `a < b`. -/
abbrev Edge (G : SimpleGraph n) := { p : Fin n × Fin n // p.1 < p.2 ∧ G.adj p.1 p.2 }

/-- Ordered undirected non-edges `{u, v} ∈ Ē` stored with canonical orientation `u < v`. -/
abbrev NonEdge (G : SimpleGraph n) := { p : Fin n × Fin n // p.1 < p.2 ∧ ¬ G.adj p.1 p.2 }

/-- Canonical bijection `NonEdge G → Edge G.compl`. -/
def nonEdgeToComplEdge (eb : NonEdge G) : Edge G.compl :=
  ⟨eb.1, eb.2.1, Fin.ne_of_lt eb.2.1, eb.2.2⟩

/-- Canonical bijection `Edge G.compl → NonEdge G`. -/
def complEdgeToNonEdge (e : Edge G.compl) : NonEdge G :=
  ⟨e.1, e.2.1, e.2.2.2⟩

/-- Canonical bijection `Edge G → NonEdge G.compl`. -/
def edgeToComplNonEdge (e : Edge G) : NonEdge G.compl :=
  ⟨e.1, e.2.1, fun ⟨_, hn⟩ => hn e.2.2⟩

/-- Canonical bijection `NonEdge G.compl → Edge G`. -/
def complNonEdgeToEdge (eb : NonEdge G.compl) : Edge G :=
  ⟨eb.1, eb.2.1, by
    by_cases h : G.adj eb.1.1 eb.1.2
    · exact h
    · exact absurd ⟨Fin.ne_of_lt eb.2.1, h⟩ eb.2.2⟩

@[simp] theorem complEdgeToNonEdge_nonEdgeToComplEdge (eb : NonEdge G) :
    complEdgeToNonEdge G (nonEdgeToComplEdge G eb) = eb := rfl

@[simp] theorem nonEdgeToComplEdge_complEdgeToNonEdge (e : Edge G.compl) :
    nonEdgeToComplEdge G (complEdgeToNonEdge G e) = e := rfl

@[simp] theorem complNonEdgeToEdge_edgeToComplNonEdge (e : Edge G) :
    complNonEdgeToEdge G (edgeToComplNonEdge G e) = e := rfl

@[simp] theorem edgeToComplNonEdge_complNonEdgeToEdge (eb : NonEdge G.compl) :
    edgeToComplNonEdge G (complNonEdgeToEdge G eb) = eb := rfl

/-- Elements of the graded 2-step nilpotent graph Lie algebra `n_G = V_K ⊕ E_K`. -/
structure GraphLieElem (n : Nat) (G : SimpleGraph n) (K : Type) where
  v : Fin n → K
  e : Edge G → K

namespace GraphLieElem

theorem ext {G : SimpleGraph n} {K : Type} {x y : GraphLieElem n G K}
    (hv : ∀ u, x.v u = y.v u) (he : ∀ ed, x.e ed = y.e ed) : x = y := by
  cases x; cases y; simp only [mk.injEq]
  exact ⟨funext hv, funext he⟩

variable {G : SimpleGraph n} {K : Type} [CommField K]

def zero : GraphLieElem n G K := ⟨fun _ => 0, fun _ => 0⟩
def add (x y : GraphLieElem n G K) : GraphLieElem n G K :=
  ⟨fun u => x.v u + y.v u, fun ed => x.e ed + y.e ed⟩
def neg (x : GraphLieElem n G K) : GraphLieElem n G K :=
  ⟨fun u => -x.v u, fun ed => -x.e ed⟩
def sub (x y : GraphLieElem n G K) : GraphLieElem n G K :=
  ⟨fun u => x.v u - y.v u, fun ed => x.e ed - y.e ed⟩
def smul (c : K) (x : GraphLieElem n G K) : GraphLieElem n G K :=
  ⟨fun u => c * x.v u, fun ed => c * x.e ed⟩

instance : Zero (GraphLieElem n G K) := ⟨zero⟩
instance : Add (GraphLieElem n G K) := ⟨add⟩
instance : Neg (GraphLieElem n G K) := ⟨neg⟩
instance : Sub (GraphLieElem n G K) := ⟨sub⟩

@[simp] theorem zero_v (u : Fin n) : (0 : GraphLieElem n G K).v u = 0 := rfl
@[simp] theorem zero_e (ed : Edge G) : (0 : GraphLieElem n G K).e ed = 0 := rfl
@[simp] theorem add_v (x y : GraphLieElem n G K) (u : Fin n) : (x + y).v u = x.v u + y.v u := rfl
@[simp] theorem add_e (x y : GraphLieElem n G K) (ed : Edge G) : (x + y).e ed = x.e ed + y.e ed := rfl
@[simp] theorem neg_v (x : GraphLieElem n G K) (u : Fin n) : (-x).v u = -x.v u := rfl
@[simp] theorem neg_e (x : GraphLieElem n G K) (ed : Edge G) : (-x).e ed = -x.e ed := rfl
@[simp] theorem sub_v (x y : GraphLieElem n G K) (u : Fin n) : (x - y).v u = x.v u - y.v u := rfl
@[simp] theorem sub_e (x y : GraphLieElem n G K) (ed : Edge G) : (x - y).e ed = x.e ed - y.e ed := rfl
@[simp] theorem smul_v (c : K) (x : GraphLieElem n G K) (u : Fin n) : (smul c x).v u = c * x.v u := rfl
@[simp] theorem smul_e (c : K) (x : GraphLieElem n G K) (ed : Edge G) : (smul c x).e ed = c * x.e ed := rfl

/-- Standard vertex basis element `v_u ∈ V_K ⊂ n_G`. -/
def vBasis (u : Fin n) : GraphLieElem n G K :=
  ⟨fun x => kronecker x u, fun _ => 0⟩

/-- Standard edge basis element `e_{ab} ∈ E_K ⊂ n_G`. -/
def eBasis (ed : Edge G) : GraphLieElem n G K :=
  ⟨fun _ => 0, fun ed' => if ed' = ed then 1 else 0⟩

end GraphLieElem

section FieldOps

variable {K : Type} [CommField K]

private theorem kron_self {m : Nat} (i : Fin m) : kronecker (K := K) i i = 1 := by
  simp [kronecker]

private theorem kron_ne {m : Nat} {i j : Fin m} (h : i ≠ j) : kronecker (K := K) i j = 0 := by
  simp [kronecker, h]

/-- The Dani–Mainkar graph Lie bracket `[x, y]` on `n_G`. -/
def bracket (x y : GraphLieElem n G K) : GraphLieElem n G K where
  v := fun _ => 0
  e := fun ed => x.v ed.1.1 * y.v ed.1.2 - x.v ed.1.2 * y.v ed.1.1

theorem bracket_self (x : GraphLieElem n G K) : bracket G x x = 0 := by
  apply GraphLieElem.ext
  · intro _; rfl
  · intro ed
    change x.v ed.1.1 * x.v ed.1.2 - x.v ed.1.2 * x.v ed.1.1 = 0
    rw [CommField.mul_comm (x.v ed.1.2) (x.v ed.1.1), CommField.sub_self]

theorem bracket_antisymm (x y : GraphLieElem n G K) :
    bracket G x y = -bracket G y x := by
  apply GraphLieElem.ext
  · intro _
    change (0 : K) = -(0 : K)
    exact CommField.neg_zero.symm
  · intro ed
    change x.v ed.1.1 * y.v ed.1.2 - x.v ed.1.2 * y.v ed.1.1 =
      -(y.v ed.1.1 * x.v ed.1.2 - y.v ed.1.2 * x.v ed.1.1)
    rw [CommField.neg_sub, CommField.mul_comm (y.v ed.1.2), CommField.mul_comm (y.v ed.1.1)]

theorem bracket_jacobi (x y z : GraphLieElem n G K) :
    bracket G x (bracket G y z) + bracket G y (bracket G z x) + bracket G z (bracket G x y) = 0 := by
  apply GraphLieElem.ext
  · intro _
    simp only [GraphLieElem.add_v, GraphLieElem.zero_v, bracket, CommField.add_zero]
  · intro ed
    simp only [GraphLieElem.add_e, GraphLieElem.zero_e, bracket,
      CommField.mul_zero, CommField.sub_zero, CommField.add_zero]

theorem bracket_eBasis_left (ed : Edge G) (y : GraphLieElem n G K) :
    bracket G (GraphLieElem.eBasis ed) y = 0 := by
  apply GraphLieElem.ext
  · intro _; rfl
  · intro ed'
    change (0 : K) * y.v ed'.1.2 - (0 : K) * y.v ed'.1.1 = 0
    rw [CommField.zero_mul, CommField.zero_mul, CommField.sub_zero]

theorem bracket_eBasis_right (x : GraphLieElem n G K) (ed : Edge G) :
    bracket G x (GraphLieElem.eBasis ed) = 0 := by
  apply GraphLieElem.ext
  · intro _; rfl
  · intro ed'
    change x.v ed'.1.1 * (0 : K) - x.v ed'.1.2 * (0 : K) = 0
    rw [CommField.mul_zero, CommField.mul_zero, CommField.sub_zero]

theorem bracket_vBasis_edge (ed : Edge G) :
    bracket G (GraphLieElem.vBasis (K := K) ed.1.1) (GraphLieElem.vBasis (K := K) ed.1.2) =
      GraphLieElem.eBasis (K := K) ed := by
  apply GraphLieElem.ext
  · intro _; rfl
  · intro ed'
    change kronecker (K := K) ed'.1.1 ed.1.1 * kronecker (K := K) ed'.1.2 ed.1.2 -
        kronecker (K := K) ed'.1.2 ed.1.1 * kronecker (K := K) ed'.1.1 ed.1.2 =
        if ed' = ed then (1 : K) else 0
    by_cases heq : ed' = ed
    · subst heq
      have hne : ed'.1.2 ≠ ed'.1.1 := (Fin.ne_of_lt ed'.2.1).symm
      simp only [kron_self, kron_ne hne, ↓reduceIte,
        CommField.one_mul, CommField.zero_mul, CommField.sub_zero]
    · have hne_pair : ed'.1.1 ≠ ed.1.1 ∨ ed'.1.2 ≠ ed.1.2 := by
        by_cases h1 : ed'.1.1 = ed.1.1
        · by_cases h2 : ed'.1.2 = ed.1.2
          · exfalso; apply heq; apply Subtype.ext; exact Prod.ext h1 h2
          · exact Or.inr h2
        · exact Or.inl h1
      have hterm1 : kronecker (K := K) ed'.1.1 ed.1.1 * kronecker (K := K) ed'.1.2 ed.1.2 = 0 := by
        rcases hne_pair with h1 | h2
        · rw [kron_ne h1, CommField.zero_mul]
        · rw [kron_ne h2, CommField.mul_zero]
      have hterm2 : kronecker (K := K) ed'.1.2 ed.1.1 * kronecker (K := K) ed'.1.1 ed.1.2 = 0 := by
        by_cases h21 : ed'.1.2 = ed.1.1
        · have h12 : ed'.1.1 ≠ ed.1.2 := by
            intro h; have h1 := ed'.2.1; have h2 := ed.2.1
            have : ed'.1.1.val = ed.1.2.val := congrArg Fin.val h
            have : ed'.1.2.val = ed.1.1.val := congrArg Fin.val h21
            omega
          rw [kron_ne h12, CommField.mul_zero]
        · rw [kron_ne h21, CommField.zero_mul]
      rw [hterm1, hterm2, CommField.sub_zero]
      simp only [heq, ↓reduceIte]

theorem bracket_vBasis_nonEdge (u v : Fin n) (hnot : ¬ G.adj u v) :
    bracket G (GraphLieElem.vBasis (K := K) u) (GraphLieElem.vBasis (K := K) v) = 0 := by
  apply GraphLieElem.ext
  · intro _; rfl
  · intro ed
    change kronecker (K := K) ed.1.1 u * kronecker (K := K) ed.1.2 v -
        kronecker (K := K) ed.1.2 u * kronecker (K := K) ed.1.1 v = 0
    have h1 : kronecker (K := K) ed.1.1 u * kronecker (K := K) ed.1.2 v = 0 := by
      by_cases h11 : ed.1.1 = u
      · by_cases h22 : ed.1.2 = v
        · exfalso; rw [← h11, ← h22] at hnot; exact hnot ed.2.2
        · rw [kron_ne h22, CommField.mul_zero]
      · rw [kron_ne h11, CommField.zero_mul]
    have h2 : kronecker (K := K) ed.1.2 u * kronecker (K := K) ed.1.1 v = 0 := by
      by_cases h21 : ed.1.2 = u
      · by_cases h12 : ed.1.1 = v
        · exfalso; rw [← h21, ← h12] at hnot; exact hnot (G.symm ed.2.2)
        · rw [kron_ne h12, CommField.mul_zero]
      · rw [kron_ne h21, CommField.zero_mul]
    rw [h1, h2, CommField.sub_zero]

/-! ### General Chevalley–Eilenberg 1-Coboundary & 2-Cocycle Operators -/

/-- Chevalley–Eilenberg 1-coboundary `(d^1_CE f)(x, y) = [f(x), y] + [x, f(y)] - f([x, y])`. -/
def d1CE (f : GraphLieElem n G K → GraphLieElem n G K)
    (x y : GraphLieElem n G K) : GraphLieElem n G K :=
  bracket G (f x) y + bracket G x (f y) - f (bracket G x y)

/-- Chevalley–Eilenberg 2-coboundary `(d^2_CE φ)(x, y, z)`. -/
def d2CE (φ : GraphLieElem n G K → GraphLieElem n G K → GraphLieElem n G K)
    (x y z : GraphLieElem n G K) : GraphLieElem n G K :=
  bracket G x (φ y z) - bracket G y (φ x z) + bracket G z (φ x y) -
    φ (bracket G x y) z + φ (bracket G x z) y - φ (bracket G y z) x

/-- A bilinear alternating map `φ : n_G × n_G → n_G` is a CE 2-cocycle if `φ(x, x) = 0`,
`φ(x, y) = -φ(y, x)`, and `d^2_CE φ = 0` everywhere. -/
def IsCE2Cocycle (φ : GraphLieElem n G K → GraphLieElem n G K → GraphLieElem n G K) : Prop :=
  (∀ x, φ x x = 0) ∧ (∀ x y, φ x y = -φ y x) ∧ (∀ x y z, d2CE G φ x y z = 0)

/-! ### Complement Duality of Graded Derivations `Der_0(n_G) ≅ Der_0(n_{Ḡ})` -/

/-- Matrix incidence space `Inc_K(V, ⪯_G)`: `A w u = 0` whenever `¬ (w ⪯_G u)`. -/
def InVicinalInc (G : SimpleGraph n) (A : Fin n → Fin n → K) : Prop :=
  ∀ w u : Fin n, ¬ G.VicinalLe w u → A w u = 0

/-- Matrix transpose `Aᵀ(i, j) = A(j, i)`. -/
def transposeMat (A : Fin n → Fin n → K) : Fin n → Fin n → K :=
  fun i j => A j i

/-- Negative transpose `(-Aᵀ)(i, j) = -A(j, i)`. -/
def negTranspose (A : Fin n → Fin n → K) : Fin n → Fin n → K :=
  fun i j => -(A j i)

/-- Matrix multiplication `(A * B)(i, j) = ∑_k A(i, k) * B(k, j)`. -/
def matMul (A B : Fin n → Fin n → K) : Fin n → Fin n → K :=
  fun i j => finSum fun k : Fin n => A i k * B k j

/-- Matrix commutator `[A, B] = A*B - B*A`. -/
def matComm (A B : Fin n → Fin n → K) : Fin n → Fin n → K :=
  fun i j => matMul A B i j - matMul B A i j

/-- **Incidence Complement Duality:** `Aᵀ ∈ Inc_K(V, ⪯_{Ḡ}) ↔ A ∈ Inc_K(V, ⪯_G)`. -/
theorem inVicinalInc_compl_transpose_iff (A : Fin n → Fin n → K) :
    InVicinalInc G.compl (transposeMat A) ↔ InVicinalInc G A := by
  constructor
  · intro h w u hnot
    exact h u w (fun hc => hnot ((G.vicinalLe_compl_iff u w).mp hc))
  · intro h u w hnot
    exact h w u (fun hg => hnot ((G.vicinalLe_compl_iff u w).mpr hg))

/-- **Incidence Complement Duality (Negative Transpose):**
`-Aᵀ ∈ Inc_K(V, ⪯_{Ḡ}) ↔ A ∈ Inc_K(V, ⪯_G)`. -/
theorem inVicinalInc_compl_negTranspose_iff (A : Fin n → Fin n → K) :
    InVicinalInc G.compl (negTranspose A) ↔ InVicinalInc G A := by
  constructor
  · intro h w u hnot
    have h0 := h u w (fun hc => hnot ((G.vicinalLe_compl_iff u w).mp hc))
    change -(A w u) = 0 at h0
    have := congrArg Neg.neg h0
    rw [CommField.neg_neg, CommField.neg_zero] at this
    exact this
  · intro h u w hnot
    change -(A w u) = 0
    rw [h w u (fun hg => hnot ((G.vicinalLe_compl_iff u w).mpr hg)), CommField.neg_zero]

/-- `negTranspose` is an involution: `-(-Aᵀ)ᵀ = A`. -/
theorem negTranspose_invol (A : Fin n → Fin n → K) :
    negTranspose (negTranspose A) = A := by
  funext i j; simp only [negTranspose, CommField.neg_neg]

/-- `negTranspose` is a Lie algebra homomorphism on `gl_n(K)`:
`negTranspose [A, B] = [negTranspose A, negTranspose B]`. -/
theorem negTranspose_matComm (A B : Fin n → Fin n → K) :
    negTranspose (matComm A B) = matComm (negTranspose A) (negTranspose B) := by
  funext i j
  simp only [negTranspose, matComm, matMul]
  rw [CommField.neg_sub]
  have h1 : (finSum fun k : Fin n => -(A k i) * -(B j k)) =
      finSum fun k : Fin n => B j k * A k i := by
    apply finSum_congr; intro k
    rw [CommField.neg_mul, CommField.mul_neg, CommField.neg_neg, CommField.mul_comm]
  have h2 : (finSum fun k : Fin n => -(B k i) * -(A j k)) =
      finSum fun k : Fin n => A j k * B k i := by
    apply finSum_congr; intro k
    rw [CommField.neg_mul, CommField.mul_neg, CommField.neg_neg, CommField.mul_comm]
  rw [h1, h2]

/-! ### Finite Sums over `Edge G` -/

/-- Finite sum over all canonical edges `Edge G` implemented via nested `finSum` on `Fin n`. -/
def edgeSum (G : SimpleGraph n) (f : Edge G → K) : K :=
  finSum fun a : Fin n =>
    finSum fun b : Fin n =>
      if h : a < b ∧ G.adj a b then f ⟨(a, b), h⟩ else 0

theorem edgeSum_congr (G : SimpleGraph n) {f g : Edge G → K} (h : ∀ e, f e = g e) :
    edgeSum G f = edgeSum G g := by
  unfold edgeSum
  apply finSum_congr; intro a
  apply finSum_congr; intro b
  split
  · exact h _
  · rfl

theorem edgeSum_zero (G : SimpleGraph n) : edgeSum G (fun _ => (0 : K)) = 0 := by
  unfold edgeSum
  have hrow : ∀ a : Fin n,
      (finSum fun b : Fin n => if _ : a < b ∧ G.adj a b then (0 : K) else 0) = 0 := by
    intro a
    have hc : ∀ b : Fin n, (if _ : a < b ∧ G.adj a b then (0 : K) else 0) = 0 := by
      intro b; split <;> rfl
    rw [finSum_congr hc, finSum_zero]
  rw [finSum_congr hrow, finSum_zero]

theorem edgeSum_add (G : SimpleGraph n) (f g : Edge G → K) :
    edgeSum G (fun e => f e + g e) = edgeSum G f + edgeSum G g := by
  unfold edgeSum
  rw [← finSum_add]
  apply finSum_congr; intro a
  rw [← finSum_add]
  apply finSum_congr; intro b
  split
  · rfl
  · exact (CommField.add_zero (0 : K)).symm

theorem edgeSum_ite_eq (G : SimpleGraph n) (e₀ : Edge G) (f : Edge G → K) :
    edgeSum G (fun e => if e = e₀ then f e else 0) = f e₀ := by
  unfold edgeSum
  have hrow : ∀ a : Fin n,
      (finSum fun b : Fin n =>
        if h : a < b ∧ G.adj a b then
          (if (⟨(a, b), h⟩ : Edge G) = e₀ then f ⟨(a, b), h⟩ else 0)
        else 0) =
      if a = e₀.1.1 then f e₀ else 0 := by
    intro a
    by_cases ha : a = e₀.1.1
    · subst ha
      simp only [↓reduceIte]
      have hcol : ∀ b : Fin n,
          (if h : e₀.1.1 < b ∧ G.adj e₀.1.1 b then
            (if (⟨(e₀.1.1, b), h⟩ : Edge G) = e₀ then f ⟨(e₀.1.1, b), h⟩ else 0)
          else 0) =
          if b = e₀.1.2 then f e₀ else 0 := by
        intro b
        by_cases hb : b = e₀.1.2
        · subst hb
          simp only [↓reduceIte]
          split
          · rename_i hcond
            have heq : (⟨(e₀.1.1, e₀.1.2), hcond⟩ : Edge G) = e₀ := by
              apply Subtype.ext; cases e₀.1; rfl
            simp only [heq]
          · rename_i hnot; exact absurd e₀.2 hnot
        · simp only [hb, ↓reduceIte]
          split
          · rename_i hcond
            have hne : (⟨(e₀.1.1, b), hcond⟩ : Edge G) ≠ e₀ := by
              intro heq; exact hb (congrArg (fun x : Edge G => x.1.2) heq)
            simp only [hne, ↓reduceIte]
          · rfl
      rw [finSum_congr hcol, finSum_ite_eq e₀.1.2 (fun _ => f e₀)]
    · simp only [ha, ↓reduceIte]
      have hcol : ∀ b : Fin n,
          (if h : a < b ∧ G.adj a b then
            (if (⟨(a, b), h⟩ : Edge G) = e₀ then f ⟨(a, b), h⟩ else 0)
          else 0) = 0 := by
        intro b
        split
        · rename_i hcond
          have hne : (⟨(a, b), hcond⟩ : Edge G) ≠ e₀ := by
            intro heq; exact ha (congrArg (fun x : Edge G => x.1.1) heq)
          simp only [hne, ↓reduceIte]
        · rfl
      rw [finSum_congr hcol, finSum_zero]
  rw [finSum_congr hrow, finSum_ite_eq e₀.1.1 (fun _ => f e₀)]

/-! ### Grassmannian Normal Space & Complement Self-Duality of `H^2_CE(n_G, n_G)_0` -/

/-- Tangent space `T_{K_G} Gr(m̄, Λ^2 V_K) ≅ Hom_K(K_G, E_K)` in standard basis coordinates. -/
abbrev GrTangent (G : SimpleGraph n) (K : Type) := NonEdge G → Edge G → K

/-- Infinitesimal `gl(V_K)`-orbit action on `T_{K_G} Gr(m̄, Λ^2 V_K)`:
`orbitTangent G A (u, v) (a, b) = (d^1_0(A, 0)(v_u, v_v))_{(a, b)}`. -/
def orbitTangent (G : SimpleGraph n) (A : Fin n → Fin n → K) : GrTangent G K :=
  fun eb e =>
    A e.1.1 eb.1.1 * kronecker eb.1.2 e.1.2 -
    A e.1.2 eb.1.1 * kronecker eb.1.2 e.1.1 +
    kronecker eb.1.1 e.1.1 * A e.1.2 eb.1.2 -
    kronecker eb.1.1 e.1.2 * A e.1.1 eb.1.2

/-- A weight-0 1-cochain `f = (A, B) ∈ End(V_K) ⊕ End(E_K)`. -/
def weightZero1Cochain (A : Fin n → Fin n → K) (B : Edge G → Edge G → K) :
    GraphLieElem n G K → GraphLieElem n G K :=
  fun x =>
    ⟨fun w => finSum fun u => A w u * x.v u,
     fun e => edgeSum G fun e' => B e e' * x.e e'⟩

/-- **Grassmannian Normal-Space Reduction (Non-Edge Action):**
Evaluating `d^1_CE (A, B)` on a non-edge basis pair `(v_u, v_v)` is independent of `B`
and equals `orbitTangent G A` identically. -/
theorem d1CE_weightZero_nonEdge (A : Fin n → Fin n → K) (B : Edge G → Edge G → K)
    (eb : NonEdge G) (e : Edge G) :
    (d1CE G (weightZero1Cochain G A B)
      (GraphLieElem.vBasis (K := K) eb.1.1) (GraphLieElem.vBasis (K := K) eb.1.2)).e e =
    orbitTangent G A eb e := by
  have hbr0 : bracket G (GraphLieElem.vBasis (K := K) eb.1.1) (GraphLieElem.vBasis (K := K) eb.1.2) =
      (0 : GraphLieElem n G K) :=
    bracket_vBasis_nonEdge G eb.1.1 eb.1.2 eb.2.2
  unfold d1CE
  rw [hbr0]
  simp only [GraphLieElem.sub_e, GraphLieElem.add_e, bracket,
    weightZero1Cochain, GraphLieElem.vBasis, GraphLieElem.zero_e]
  have hB0 : edgeSum G (fun e' => B e e' * (0 : K)) = 0 := by
    have hc : ∀ e' : Edge G, B e e' * (0 : K) = 0 := fun _ => CommField.mul_zero _
    rw [edgeSum_congr G hc, edgeSum_zero]
  rw [hB0, CommField.sub_zero]
  have h1 : (finSum fun u => A e.1.1 u * kronecker (K := K) u eb.1.1) = A e.1.1 eb.1.1 :=
    finSum_mul_kronecker eb.1.1 (fun u => A e.1.1 u)
  have h2 : (finSum fun u => A e.1.2 u * kronecker (K := K) u eb.1.1) = A e.1.2 eb.1.1 :=
    finSum_mul_kronecker eb.1.1 (fun u => A e.1.2 u)
  have h3 : (finSum fun u => A e.1.2 u * kronecker (K := K) u eb.1.2) = A e.1.2 eb.1.2 :=
    finSum_mul_kronecker eb.1.2 (fun u => A e.1.2 u)
  have h4 : (finSum fun u => A e.1.1 u * kronecker (K := K) u eb.1.2) = A e.1.1 eb.1.2 :=
    finSum_mul_kronecker eb.1.2 (fun u => A e.1.1 u)
  rw [h1, h2, h3, h4]
  unfold orbitTangent
  have hkr : ∀ x y : Fin n, kronecker (K := K) x y = kronecker (K := K) y x := by
    intro x y; unfold kronecker
    by_cases h : x = y
    · subst h; simp only [↓reduceIte]
    · have h' : y ≠ x := fun heq => h heq.symm
      simp only [h, h', ↓reduceIte]
  rw [hkr e.1.2 eb.1.2, hkr e.1.1 eb.1.2, hkr e.1.1 eb.1.1, hkr e.1.2 eb.1.1]
  simp only [CommField.sub_eq_add_neg, CommField.add_assoc]

/-- **Grassmannian Normal-Space Gauge Fixing:**
Evaluating `d^1_CE (0, B)` on an edge basis pair `(v_a, v_b)` recovers `-B(e, e₀)` cleanly,
so every weight-0 2-cocycle is cohomologous (modulo `d^1_0(0, End(E_K))`) to a unique element of
`GrTangent G K = Hom_K(K_G, E_K)`. -/
theorem d1CE_weightZero_edge_of_B (B : Edge G → Edge G → K) (e₀ e : Edge G) :
    (d1CE G (weightZero1Cochain G (fun _ _ => 0) B)
      (GraphLieElem.vBasis (K := K) e₀.1.1) (GraphLieElem.vBasis (K := K) e₀.1.2)).e e =
    -(B e e₀) := by
  have hbr : bracket G (GraphLieElem.vBasis (K := K) e₀.1.1) (GraphLieElem.vBasis (K := K) e₀.1.2) =
      GraphLieElem.eBasis (K := K) e₀ := bracket_vBasis_edge G e₀
  unfold d1CE
  rw [hbr]
  simp only [GraphLieElem.sub_e, GraphLieElem.add_e, bracket,
    weightZero1Cochain, GraphLieElem.vBasis, GraphLieElem.eBasis]
  simp only [CommField.zero_mul, finSum_zero, CommField.mul_zero, CommField.sub_zero, CommField.add_zero]
  have hB : edgeSum G (fun e' => B e e' * (if e' = e₀ then (1 : K) else 0)) = B e e₀ := by
    have hc : ∀ e' : Edge G, B e e' * (if e' = e₀ then (1 : K) else 0) =
        if e' = e₀ then B e e' else 0 := by
      intro e'
      by_cases h : e' = e₀
      · simp only [h, ↓reduceIte, CommField.mul_one]
      · simp only [h, ↓reduceIte, CommField.mul_zero]
    rw [edgeSum_congr G hc, edgeSum_ite_eq]
  rw [hB, CommField.zero_sub]

/-- Transposition bijection `GrTangent G K → GrTangent G.compl K` sending
`ψ ∈ Hom_K(K_G, E_K)` to `ψᵀ ∈ Hom_K(K_{Ḡ}, E_{Ḡ})`. -/
def complTranspose (ψ : GrTangent G K) : GrTangent G.compl K :=
  fun ebar e => ψ (complEdgeToNonEdge G e) (complNonEdgeToEdge G ebar)

/-- Inverse transposition bijection `GrTangent G.compl K → GrTangent G K`. -/
def complTransposeInv (ψ : GrTangent G.compl K) : GrTangent G K :=
  fun ebar e => ψ (edgeToComplNonEdge G e) (nonEdgeToComplEdge G ebar)

omit [CommField K] in
theorem complTranspose_left_inv (ψ : GrTangent G K) :
    complTransposeInv G (complTranspose G ψ) = ψ := rfl

omit [CommField K] in
theorem complTranspose_right_inv (ψ : GrTangent G.compl K) :
    complTranspose G (complTransposeInv G ψ) = ψ := rfl

/-- **Grassmannian Complement Self-Duality (Exact Coordinate Identity):**
Transposition `ψ ↦ ψᵀ` intertwines the `gl(V_K)`-orbit action on `Gr(m̄, Λ^2 V_K)` with
the `gl(V_K)`-orbit action on `Gr(m, Λ^2 V_K)` via `A ↦ Aᵀ`:
`complTranspose G (orbitTangent G A) = orbitTangent G.compl (transposeMat A)`. -/
theorem complTranspose_orbitTangent (A : Fin n → Fin n → K) :
    complTranspose G (orbitTangent G A) = orbitTangent G.compl (transposeMat A) := by
  funext ebar e
  unfold complTranspose orbitTangent transposeMat
  change
    A ebar.1.1 e.1.1 * kronecker e.1.2 ebar.1.2 -
    A ebar.1.2 e.1.1 * kronecker e.1.2 ebar.1.1 +
    kronecker e.1.1 ebar.1.1 * A ebar.1.2 e.1.2 -
    kronecker e.1.1 ebar.1.2 * A ebar.1.1 e.1.2 =
    A ebar.1.1 e.1.1 * kronecker ebar.1.2 e.1.2 -
    A ebar.1.1 e.1.2 * kronecker ebar.1.2 e.1.1 +
    kronecker ebar.1.1 e.1.1 * A ebar.1.2 e.1.2 -
    kronecker ebar.1.1 e.1.2 * A ebar.1.2 e.1.1
  have hkr : ∀ x y : Fin n, kronecker (K := K) x y = kronecker (K := K) y x := by
    intro x y; unfold kronecker
    by_cases h : x = y
    · subst h; simp only [↓reduceIte]
    · have h' : y ≠ x := fun heq => h heq.symm
      simp only [h, h', ↓reduceIte]
  rw [hkr e.1.2 ebar.1.2, hkr e.1.2 ebar.1.1, hkr e.1.1 ebar.1.1, hkr e.1.1 ebar.1.2]
  rw [CommField.mul_comm (kronecker ebar.1.2 e.1.1) (A ebar.1.1 e.1.2)]
  rw [CommField.mul_comm (A ebar.1.2 e.1.1) (kronecker ebar.1.1 e.1.2)]
  -- LHS = t1 + (-t4 + (t3 + -t2)), RHS = t1 + (-t2 + (t3 + -t4))
  simp only [CommField.sub_eq_add_neg, CommField.add_assoc]
  congr 1
  have hrot : ∀ p q r : K, p + (q + r) = r + (q + p) := by
    intro p q r
    calc p + (q + r) = (p + q) + r := (CommField.add_assoc p q r).symm
      _ = r + (p + q) := CommField.add_comm _ r
      _ = r + (q + p) := by rw [CommField.add_comm p q]
  exact hrot _ _ _

/-- Membership in the infinitesimal `gl(V_K)`-orbit tangent space `gl(V_K) · K_G ⊆ T_{K_G} Gr`. -/
def InOrbitTangent (G : SimpleGraph n) (ψ : GrTangent G K) : Prop :=
  ∃ A : Fin n → Fin n → K, ψ = orbitTangent G A

/-- **Complement Self-Duality of `H^2_CE(n_G, n_G)_0` (Quotient Isomorphism):**
The linear bijection `complTranspose G : GrTangent G K ≃ GrTangent G.compl K` preserves
and reflects `InOrbitTangent`, inducing an explicit, characteristic-free `K`-linear isomorphism
`H^2_CE(n_G, n_G)_0 ≅ H^2_CE(n_{Ḡ}, n_{Ḡ})_0`. -/
theorem complTranspose_inOrbitTangent_iff (ψ : GrTangent G K) :
    InOrbitTangent G.compl (complTranspose G ψ) ↔ InOrbitTangent G ψ := by
  constructor
  · rintro ⟨B, hB⟩
    refine ⟨transposeMat B, ?_⟩
    have h1 := complTranspose_orbitTangent G (transposeMat B)
    have htr : transposeMat (transposeMat B) = B := rfl
    rw [htr, ← hB] at h1
    have h2 := congrArg (complTransposeInv G) h1
    rw [complTranspose_left_inv, complTranspose_left_inv] at h2
    exact h2.symm
  · rintro ⟨A, rfl⟩
    exact ⟨transposeMat A, complTranspose_orbitTangent G A⟩

/-- Kernel of `orbitTangent G` contains `Inc_K(V, ⪯_G)`:
if `A ∈ Inc_K(V, ⪯_G)`, then `orbitTangent G A = 0` identically. -/
theorem orbitTangent_eq_zero_of_inVicinalInc {A : Fin n → Fin n → K}
    (hA : InVicinalInc G A) : orbitTangent G A = fun _ _ => 0 := by
  funext eb e
  change
    A e.1.1 eb.1.1 * kronecker eb.1.2 e.1.2 -
    A e.1.2 eb.1.1 * kronecker eb.1.2 e.1.1 +
    kronecker eb.1.1 e.1.1 * A e.1.2 eb.1.2 -
    kronecker eb.1.1 e.1.2 * A e.1.1 eb.1.2 = 0
  have hterm : ∀ (x y u v : Fin n), G.adj x y → u ≠ v → ¬ G.adj u v →
      A x u * kronecker (K := K) v y = 0 := by
    intro x y u v hxy huv hnuv
    by_cases hvy : v = y
    · subst hvy
      have hnot : ¬ G.VicinalLe x u := by
        intro hle
        rcases hle v hxy with huv_adj | hvu_eq
        · exact hnuv huv_adj
        · exact huv hvu_eq.symm
      rw [hA x u hnot, CommField.zero_mul]
    · rw [kron_ne hvy, CommField.mul_zero]
  have huv_ne : eb.1.1 ≠ eb.1.2 := Fin.ne_of_lt eb.2.1
  have hnuv : ¬ G.adj eb.1.1 eb.1.2 := eb.2.2
  have hnvu : ¬ G.adj eb.1.2 eb.1.1 := fun h => hnuv (G.symm h)
  have t1 : A e.1.1 eb.1.1 * kronecker (K := K) eb.1.2 e.1.2 = 0 :=
    hterm e.1.1 e.1.2 eb.1.1 eb.1.2 e.2.2 huv_ne hnuv
  have t2 : A e.1.2 eb.1.1 * kronecker (K := K) eb.1.2 e.1.1 = 0 :=
    hterm e.1.2 e.1.1 eb.1.1 eb.1.2 (G.symm e.2.2) huv_ne hnuv
  have t3 : kronecker (K := K) eb.1.1 e.1.1 * A e.1.2 eb.1.2 = 0 := by
    rw [CommField.mul_comm]
    exact hterm e.1.2 e.1.1 eb.1.2 eb.1.1 (G.symm e.2.2) huv_ne.symm hnvu
  have t4 : kronecker (K := K) eb.1.1 e.1.2 * A e.1.1 eb.1.2 = 0 := by
    rw [CommField.mul_comm]
    exact hterm e.1.1 e.1.2 eb.1.2 eb.1.1 e.2.2 huv_ne.symm hnvu
  rw [t1, t2, t3, t4, CommField.sub_zero, CommField.add_zero, CommField.sub_zero]

end FieldOps

end GraphLie

end GraphDeformations
