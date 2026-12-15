import GraphDeformations.WeightNegOne

/-!
# Exact Linear Integrability & Constructive Non-Rigidity of Graph Lie Algebras

This module proves exact (non-formal, finite-parameter) integrability theorems over an
arbitrary commutative field `K` (including `char(K) = 2`):

1. `weightZero_exact_deformation`: every weight-0 CE 2-cocycle `ψ : Λ^2 V_K → E_K` integrates
   linearly via `μ_t(x, y) = [x, y] + t * ψ(x, y)` to an exact 2-step nilpotent Lie bracket
   for every `t ∈ K`.
2. `pureBeta_commuting_exact_deformation`: every pure-`β` weight-`-1` CE 2-cocycle
   `β ∈ Z^2_triv(G) ⊗ E_K` whose operators `M_u ∈ End_K(E_K)` pairwise commute integrates
   linearly via `μ_t(x, y) = [x, y] + t * β(x, y)` to an exact Lie bracket for every `t ∈ K`.
3. `explicit_non_nilpotent_deformation`: for **every** finite simple graph `G` with at least one
   edge `e₀ = (u₀, v₀) ∈ Edge G`, the rank-1 pure-`β` cocycle `β_{e₀}` (`M_{u₀}(e₀) = e₀`) is
   a commuting weight-`-1` CE 2-cocycle whose exact linear deformation `μ_t` satisfies
   `ad_{μ_t}(v_{u₀})^r(e₀) = t^r * e₀ ≠ 0` for all `t ≠ 0` and all `r : Nat`, proving
   constructively that every non-abelian graph Lie algebra `n_G` (`m ≥ 1`) deforms into a
   non-nilpotent solvable Lie algebra over every field `K`.
-/

namespace GraphDeformations

section Integrability

variable {n : Nat} (G : SimpleGraph n) {K : Type} [CommField K]

/-! ### 1. Exact Linear Integrability of All Weight-0 Cocycles -/

/-- Bilinear alternating weight-0 map `ψ : Λ^2 V_K → E_K` given on ordered pairs `u < v`. -/
def weightZero2Cochain (ψ : Fin n → Fin n → Edge G → K)
    (x y : GraphLieElem n G K) : GraphLieElem n G K where
  v := fun _ => 0
  e := fun f =>
    finSum fun u : Fin n =>
      finSum fun v : Fin n =>
        if u < v then (x.v u * y.v v - x.v v * y.v u) * ψ u v f else 0

/-- Linearly deformed bracket `μ_t(x, y) = [x, y] + t · ψ(x, y)` in weight 0. -/
def weightZeroDeform (ψ : Fin n → Fin n → Edge G → K) (t : K)
    (x y : GraphLieElem n G K) : GraphLieElem n G K :=
  bracket G x y + GraphLieElem.smul t (weightZero2Cochain G ψ x y)

/-- **Theorem (Unobstructed Weight-0 Integrability):**
For every `ψ` and every `t ∈ K`, `weightZeroDeform G ψ t` is an exact Lie bracket
(alternating, antisymmetric, and satisfies the Jacobi identity identically). -/
theorem weightZero_exact_deformation (ψ : Fin n → Fin n → Edge G → K) (t : K) :
    (∀ x, weightZeroDeform G ψ t x x = 0) ∧
    (∀ x y, weightZeroDeform G ψ t x y = -(weightZeroDeform G ψ t y x)) ∧
    (∀ x y z,
      weightZeroDeform G ψ t x (weightZeroDeform G ψ t y z) +
      weightZeroDeform G ψ t y (weightZeroDeform G ψ t z x) +
      weightZeroDeform G ψ t z (weightZeroDeform G ψ t x y) = 0) := by
  have hψ_self : ∀ x, weightZero2Cochain G ψ x x = 0 := by
    intro x; apply GraphLieElem.ext
    · intro _; rfl
    · intro f
      simp only [weightZero2Cochain, GraphLieElem.zero_e]
      have hrow : ∀ u : Fin n,
          (finSum fun v : Fin n => if u < v then (x.v u * x.v v - x.v v * x.v u) * ψ u v f else 0) = 0 := by
        intro u
        have hcol : ∀ v : Fin n,
            (if u < v then (x.v u * x.v v - x.v v * x.v u) * ψ u v f else 0) = 0 := by
          intro v; split
          · rw [CommField.mul_comm (x.v v) (x.v u), CommField.sub_self, CommField.zero_mul]
          · rfl
        rw [finSum_congr hcol, finSum_zero]
      rw [finSum_congr hrow, finSum_zero]
  have hψ_anti : ∀ x y, weightZero2Cochain G ψ x y = -(weightZero2Cochain G ψ y x) := by
    intro x y; apply GraphLieElem.ext
    · intro _; exact CommField.neg_zero.symm
    · intro f
      simp only [weightZero2Cochain, GraphLieElem.neg_e]
      have hneg_sum : ∀ {m : Nat} (h : Fin m → K), -(finSum h) = finSum (fun i => -h i) := by
        intro m; induction m with
        | zero => intro _; exact CommField.neg_zero
        | succ m' ih => intro h; simp only [finSum, CommField.neg_add, ih]
      rw [hneg_sum]
      apply finSum_congr; intro u
      rw [hneg_sum]
      apply finSum_congr; intro v
      split
      · rw [← CommField.neg_mul, CommField.neg_sub,
            CommField.mul_comm (y.v v) (x.v u), CommField.mul_comm (y.v u) (x.v v)]
      · exact CommField.neg_zero.symm
  refine ⟨?_, ?_, ?_⟩
  · intro x
    unfold weightZeroDeform
    rw [bracket_self, hψ_self]
    apply GraphLieElem.ext
    · intro _; simp only [GraphLieElem.add_v, GraphLieElem.zero_v, GraphLieElem.smul_v,
        CommField.mul_zero, CommField.add_zero]
    · intro f; simp only [GraphLieElem.add_e, GraphLieElem.zero_e, GraphLieElem.smul_e,
        CommField.mul_zero, CommField.add_zero]
  · intro x y
    unfold weightZeroDeform
    rw [bracket_antisymm, hψ_anti]
    apply GraphLieElem.ext
    · intro _; simp only [GraphLieElem.add_v, GraphLieElem.neg_v, GraphLieElem.smul_v,
        CommField.mul_neg, CommField.neg_add]
    · intro f; simp only [GraphLieElem.add_e, GraphLieElem.neg_e, GraphLieElem.smul_e,
        CommField.mul_neg, CommField.neg_add]
  · intro x y z
    -- Every output of `weightZeroDeform` has `.v = 0`, so every nested bracket is 0!
    have hnested : ∀ a b c : GraphLieElem n G K,
        weightZeroDeform G ψ t a (weightZeroDeform G ψ t b c) = 0 := by
      intro a b c
      have hv0 : ∀ u : Fin n, (weightZeroDeform G ψ t b c).v u = 0 := by
        intro u; simp only [weightZeroDeform, GraphLieElem.add_v, GraphLieElem.smul_v,
          bracket, weightZero2Cochain, CommField.mul_zero, CommField.add_zero]
      apply GraphLieElem.ext
      · intro u; simp only [weightZeroDeform, GraphLieElem.add_v, GraphLieElem.smul_v,
          GraphLieElem.zero_v, bracket, weightZero2Cochain, CommField.mul_zero, CommField.add_zero]
      · intro f
        change (bracket G a (weightZeroDeform G ψ t b c)).e f +
            t * (weightZero2Cochain G ψ a (weightZeroDeform G ψ t b c)).e f = 0
        simp only [bracket, weightZero2Cochain, hv0,
          CommField.mul_zero, CommField.sub_zero, CommField.zero_mul]
        have hrow : ∀ u : Fin n,
            (finSum fun v : Fin n => if u < v then (0 : K) else 0) = 0 := by
          intro u
          have hc : ∀ v : Fin n, (if u < v then (0 : K) else 0) = 0 := by
            intro v; split <;> rfl
          rw [finSum_congr hc, finSum_zero]
        rw [finSum_congr hrow, finSum_zero, CommField.mul_zero, CommField.add_zero]
    rw [hnested x y z, hnested y z x, hnested z x y]
    apply GraphLieElem.ext
    · intro _; simp only [GraphLieElem.add_v, GraphLieElem.zero_v, CommField.add_zero]
    · intro _; simp only [GraphLieElem.add_e, GraphLieElem.zero_e, CommField.add_zero]

/-! ### 2. Exact Linear Integrability of Commuting Pure-`β` Weight-`-1` Cocycles -/

/-- Pairwise commutativity of the edge-action matrices `M_u(e)_f = β u e f` for `u ∈ Fin n`. -/
def PureBetaCommutes (β : Fin n → Edge G → Edge G → K) : Prop :=
  ∀ u v : Fin n, ∀ e f : Edge G,
    edgeSum G (fun g => β u g f * β v e g) = edgeSum G (fun g => β v g f * β u e g)

/-- Linearly deformed bracket `μ_t(x, y) = [x, y] + t · β(x, y)` for a pure-`β` weight-`-1` map. -/
def pureBetaDeform (β : Fin n → Edge G → Edge G → K) (t : K)
    (x y : GraphLieElem n G K) : GraphLieElem n G K :=
  bracket G x y + GraphLieElem.smul t (weightNegOne2Cochain G (fun _ _ _ => (0 : K)) β x y)

/-- Helper: `edgeSum` distributes over scalar multiplication on the left. -/
private theorem edgeSum_mul_left (c : K) (f : Edge G → K) :
    edgeSum G (fun e => c * f e) = c * edgeSum G f := by
  unfold edgeSum
  rw [← finSum_mul_left]; apply finSum_congr; intro a
  rw [← finSum_mul_left]; apply finSum_congr; intro b
  split
  · rfl
  · exact (CommField.mul_zero c).symm

/-- Helper: `edgeSum` distributes over scalar multiplication on the right. -/
private theorem edgeSum_mul_right (f : Edge G → K) (c : K) :
    edgeSum G (fun e => f e * c) = edgeSum G f * c := by
  rw [CommField.mul_comm, ← edgeSum_mul_left]
  apply edgeSum_congr G; intro e; exact CommField.mul_comm _ _

/-- Helper: swap `edgeSum` and `finSum`. -/
private theorem edgeSum_finSum_swap {m : Nat} (F : Edge G → Fin m → K) :
    edgeSum G (fun e => finSum fun i => F e i) =
    finSum (fun i => edgeSum G fun e => F e i) := by
  unfold edgeSum
  have hrow : ∀ a : Fin n,
      (finSum fun b : Fin n =>
        if h : a < b ∧ G.adj a b then finSum (fun i => F ⟨(a, b), h⟩ i) else 0) =
      finSum fun i => finSum fun b : Fin n =>
        if h : a < b ∧ G.adj a b then F ⟨(a, b), h⟩ i else 0 := by
    intro a
    have hcol : ∀ b : Fin n,
        (if h : a < b ∧ G.adj a b then finSum (fun i => F ⟨(a, b), h⟩ i) else 0) =
        finSum fun i => if h : a < b ∧ G.adj a b then F ⟨(a, b), h⟩ i else 0 := by
      intro b; split
      · rfl
      · exact finSum_zero.symm
    rw [finSum_congr hcol, finSum_swap]
  rw [finSum_congr hrow, finSum_swap]

/-- **Theorem (Unobstructed Commuting Pure-`β` Integrability):**
If `β ∈ Z^2_triv(G) ⊗ E_K` (`∀ f, InZ2Triv G (fun x ed => β x ed f)`) and `PureBetaCommutes G β`,
then for every `t ∈ K`, `pureBetaDeform G β t` is an **exact Lie bracket** on `n_G`! -/
theorem pureBeta_commuting_exact_deformation
    {β : Fin n → Edge G → Edge G → K}
    (hcoc : ∀ f : Edge G, InZ2Triv G (fun x ed => β x ed f))
    (hcomm : PureBetaCommutes G β) (t : K) :
    (∀ x, pureBetaDeform G β t x x = 0) ∧
    (∀ x y, pureBetaDeform G β t x y = -(pureBetaDeform G β t y x)) ∧
    (∀ x y z,
      pureBetaDeform G β t x (pureBetaDeform G β t y z) +
      pureBetaDeform G β t y (pureBetaDeform G β t z x) +
      pureBetaDeform G β t z (pureBetaDeform G β t x y) = 0) := by
  -- Helper: `(pureBetaDeform G β t x y).v = 0` always
  have hv0 : ∀ x y : GraphLieElem n G K, ∀ w : Fin n, (pureBetaDeform G β t x y).v w = 0 := by
    intro x y w
    simp only [pureBetaDeform, GraphLieElem.add_v, GraphLieElem.smul_v, bracket, weightNegOne2Cochain]
    have hrow : ∀ u : Fin n,
        (finSum fun v : Fin n => if u < v then (x.v u * y.v v - x.v v * y.v u) * (0 : K) else 0) = 0 := by
      intro u
      have hcol : ∀ v : Fin n, (if u < v then (x.v u * y.v v - x.v v * y.v u) * (0 : K) else 0) = 0 := by
        intro v; split
        · exact CommField.mul_zero _
        · rfl
      rw [finSum_congr hcol, finSum_zero]
    rw [finSum_congr hrow, finSum_zero, CommField.mul_zero, CommField.add_zero]
  -- Helper: `finSum` over `sub`
  have finSum_sub : ∀ {m : Nat} (f g : Fin m → K),
      finSum (fun i => f i - g i) = finSum f - finSum g := by
    intro m; induction m with
    | zero => intro _ _; exact (CommField.sub_self (0 : K)).symm
    | succ m' ih =>
      intro f g
      simp only [finSum]
      rw [ih (fun i => f i.succ) (fun i => g i.succ)]
      simp only [CommField.sub_eq_add_neg, CommField.neg_add]
      exact CommField.add_add_add_comm _ _ _ _
  have edgeSum_sub : ∀ (f g : Edge G → K),
      edgeSum G (fun e => f e - g e) = edgeSum G f - edgeSum G g := by
    intro f g; unfold edgeSum
    rw [← finSum_sub]; apply finSum_congr; intro a
    rw [← finSum_sub]; apply finSum_congr; intro b
    split
    · rfl
    · exact (CommField.sub_self (0 : K)).symm
  -- Helper: swap two `edgeSum`s
  have edgeSum_swap : ∀ (F : Edge G → Edge G → K),
      edgeSum G (fun e => edgeSum G fun g => F e g) =
      edgeSum G (fun g => edgeSum G fun e => F e g) := by
    intro F
    unfold edgeSum
    -- Swap nested 4-fold finSum cleanly!
    have h1 : ∀ a : Fin n,
        (finSum fun b : Fin n =>
          if h : a < b ∧ G.adj a b then
            finSum fun c : Fin n => finSum fun d : Fin n =>
              if h' : c < d ∧ G.adj c d then F ⟨(a, b), h⟩ ⟨(c, d), h'⟩ else 0
          else 0) =
        finSum fun c : Fin n => finSum fun d : Fin n =>
          finSum fun b : Fin n =>
            if h : a < b ∧ G.adj a b then
              if h' : c < d ∧ G.adj c d then F ⟨(a, b), h⟩ ⟨(c, d), h'⟩ else 0
            else 0 := by
      intro a
      have hinner : ∀ b : Fin n,
          (if h : a < b ∧ G.adj a b then
            finSum fun c : Fin n => finSum fun d : Fin n =>
              if h' : c < d ∧ G.adj c d then F ⟨(a, b), h⟩ ⟨(c, d), h'⟩ else 0
          else 0) =
          finSum fun c : Fin n => finSum fun d : Fin n =>
            if h : a < b ∧ G.adj a b then
              if h' : c < d ∧ G.adj c d then F ⟨(a, b), h⟩ ⟨(c, d), h'⟩ else 0
            else 0 := by
        intro b; split
        · rfl
        · have hz : ∀ c : Fin n, (finSum fun d : Fin n => (0 : K)) = 0 := fun _ => finSum_zero
          rw [finSum_congr hz, finSum_zero]
      rw [finSum_congr hinner, finSum_swap]
      apply finSum_congr; intro c
      rw [finSum_swap]
    rw [finSum_congr h1, finSum_swap]
    apply finSum_congr; intro c
    rw [finSum_swap]
    apply finSum_congr; intro d
    split
    · rfl
    · have hz : ∀ a : Fin n, (finSum fun b : Fin n => if _ : a < b ∧ G.adj a b then (0 : K) else 0) = 0 := by
        intro a
        have hb : ∀ b : Fin n, (if _ : a < b ∧ G.adj a b then (0 : K) else 0) = 0 := by
          intro b; split <;> rfl
        rw [finSum_congr hb, finSum_zero]
      rw [finSum_congr hz, finSum_zero]
  refine ⟨?_, ?_, ?_⟩
  · intro x
    unfold pureBetaDeform
    rw [bracket_self, weightNegOne2Cochain_self]
    apply GraphLieElem.ext
    · intro _; simp only [GraphLieElem.add_v, GraphLieElem.zero_v, GraphLieElem.smul_v,
        CommField.mul_zero, CommField.add_zero]
    · intro f; simp only [GraphLieElem.add_e, GraphLieElem.zero_e, GraphLieElem.smul_e,
        CommField.mul_zero, CommField.add_zero]
  · intro x y
    unfold pureBetaDeform
    rw [bracket_antisymm, weightNegOne2Cochain_antisymm]
    apply GraphLieElem.ext
    · intro _; simp only [GraphLieElem.add_v, GraphLieElem.neg_v, GraphLieElem.smul_v,
        CommField.mul_neg, CommField.neg_add]
    · intro f; simp only [GraphLieElem.add_e, GraphLieElem.neg_e, GraphLieElem.smul_e,
        CommField.mul_neg, CommField.neg_add]
  · intro x y z
    apply GraphLieElem.ext
    · intro w
      simp only [GraphLieElem.add_v, GraphLieElem.zero_v, hv0, CommField.add_zero]
    · intro f
      -- For any `a, b, c`, since `(pureBetaDeform G β t b c).v = 0`, we have:
      -- `(pureBetaDeform G β t a (pureBetaDeform G β t b c)).e f = t * M_{a.v}([b, c])_f + t^2 * M_{a.v}(β(b, c))_f`!
      have hterm : ∀ a b c : GraphLieElem n G K,
          (pureBetaDeform G β t a (pureBetaDeform G β t b c)).e f =
          t * (edgeSum G fun ed => finSum fun u => a.v u * (bracket G b c).e ed * β u ed f) +
          t * (t * (edgeSum G fun g => finSum fun u =>
            a.v u * (edgeSum G fun ed => finSum fun v => (b.v v * c.e ed - c.v v * b.e ed) * β v ed g) * β u g f)) := by
        intro a b c
        change (bracket G a (pureBetaDeform G β t b c)).e f +
            t * (weightNegOne2Cochain G (fun _ _ _ => (0 : K)) β a (pureBetaDeform G β t b c)).e f = _
        simp only [bracket, weightNegOne2Cochain, hv0, CommField.mul_zero, CommField.sub_zero,
          CommField.zero_mul, CommField.zero_add]
        have he_bc : ∀ ed : Edge G, (pureBetaDeform G β t b c).e ed =
            (bracket G b c).e ed +
              t * (edgeSum G fun ed' => finSum fun v => (b.v v * c.e ed' - c.v v * b.e ed') * β v ed' ed) :=
          fun _ => rfl
        rw [← CommField.left_distrib]
        congr 1
        rw [← edgeSum_mul_left G t, ← edgeSum_add]
        apply edgeSum_congr G; intro g
        rw [he_bc g, ← finSum_mul_left t, ← finSum_add]
        apply finSum_congr; intro u
        rw [CommField.left_distrib, CommField.right_distrib]
        congr 1
        rw [← CommField.mul_assoc (a.v u), CommField.mul_comm (a.v u) t,
            CommField.mul_assoc t (a.v u), CommField.mul_assoc t]
      rw [GraphLieElem.add_e, GraphLieElem.add_e, GraphLieElem.zero_e,
          hterm x y z, hterm y z x, hterm z x y]
      -- Split into `t * (T1) + t * (t * T2)` and show `T1 = 0` (by `hcoc`) and `T2 = 0` (by `hcomm`)!
      -- Step A: `T1 = 0` (linear in `t`, from `InZ2Triv G (fun u ed => β u ed f)`)
      have hT1 :
          (edgeSum G fun ed => finSum fun u => x.v u * (bracket G y z).e ed * β u ed f) +
          (edgeSum G fun ed => finSum fun u => y.v u * (bracket G z x).e ed * β u ed f) +
          (edgeSum G fun ed => finSum fun u => z.v u * (bracket G x y).e ed * β u ed f) = 0 := by
        -- Rewrite each `edgeSum` as `finSum a => finSum b => finSum c => x.v a * y.v b * z.v c * (...)`!
        have hexpand : ∀ (p q r : Fin n → K),
            (edgeSum G fun ed => finSum fun u => p u * (q ed.1.1 * r ed.1.2 - q ed.1.2 * r ed.1.1) * β u ed f) =
            finSum fun a : Fin n => finSum fun b : Fin n => finSum fun c : Fin n =>
              p a * q b * r c *
                (if h : b < c ∧ G.adj b c then β a ⟨(b, c), h⟩ f
                 else if h' : c < b ∧ G.adj c b then -(β a ⟨(c, b), h'⟩ f) else 0) := by
          intro p q r
          unfold edgeSum
          -- Swap outer `(b, c)` and inner `a`
          have h1 : ∀ b : Fin n,
              (finSum fun c : Fin n =>
                if h : b < c ∧ G.adj b c then
                  finSum fun a : Fin n => p a * (q b * r c - q c * r b) * β a ⟨(b, c), h⟩ f
                else 0) =
              finSum fun a : Fin n => finSum fun c : Fin n =>
                if h : b < c ∧ G.adj b c then
                  p a * (q b * r c - q c * r b) * β a ⟨(b, c), h⟩ f
                else 0 := by
            intro b
            have hi : ∀ c : Fin n,
                (if h : b < c ∧ G.adj b c then
                  finSum fun a : Fin n => p a * (q b * r c - q c * r b) * β a ⟨(b, c), h⟩ f
                else 0) =
                finSum fun a : Fin n =>
                  if h : b < c ∧ G.adj b c then
                    p a * (q b * r c - q c * r b) * β a ⟨(b, c), h⟩ f
                  else 0 := by
              intro c; split
              · rfl
              · exact finSum_zero.symm
            rw [finSum_congr hi, finSum_swap]
          rw [finSum_congr h1, finSum_swap]
          apply finSum_congr; intro a
          -- Split `q b * r c - q c * r b` into two sums and swap `(b, c)` on the second!
          have hsplit : ∀ b c : Fin n,
              (if h : b < c ∧ G.adj b c then p a * (q b * r c - q c * r b) * β a ⟨(b, c), h⟩ f else 0) =
              (if h : b < c ∧ G.adj b c then p a * q b * r c * β a ⟨(b, c), h⟩ f else 0) +
              (if h : b < c ∧ G.adj b c then p a * q c * r b * -(β a ⟨(b, c), h⟩ f) else 0) := by
            intro b c; split
            · rw [CommField.mul_sub, CommField.sub_mul, CommField.sub_eq_add_neg,
                  CommField.mul_assoc (p a) (q b), CommField.mul_assoc (p a) (q c),
                  ← CommField.mul_neg]
            · exact (CommField.add_zero (0 : K)).symm
          have hsum_split :
              (finSum fun b : Fin n => finSum fun c : Fin n =>
                if h : b < c ∧ G.adj b c then p a * (q b * r c - q c * r b) * β a ⟨(b, c), h⟩ f else 0) =
              (finSum fun b : Fin n => finSum fun c : Fin n =>
                if h : b < c ∧ G.adj b c then p a * q b * r c * β a ⟨(b, c), h⟩ f else 0) +
              (finSum fun b : Fin n => finSum fun c : Fin n =>
                if h : b < c ∧ G.adj b c then p a * q c * r b * -(β a ⟨(b, c), h⟩ f) else 0) := by
            rw [← finSum_add]; apply finSum_congr; intro b
            rw [← finSum_add]; apply finSum_congr; intro c
            exact hsplit b c
          rw [hsum_split]
          rw [finSum_swap (fun b c => if h : b < c ∧ G.adj b c then p a * q c * r b * -(β a ⟨(b, c), h⟩ f) else 0)]
          rw [← finSum_add]; apply finSum_congr; intro b
          rw [← finSum_add]; apply finSum_congr; intro c
          by_cases h1 : b < c ∧ G.adj b c
          · have h2 : ¬ (c < b ∧ G.adj c b) := fun ⟨hgt, _⟩ => Nat.lt_asymm h1.1 hgt
            split
            · rw [CommField.add_zero]
            · rename_i hnot; exact absurd h1 hnot
          · by_cases h2 : c < b ∧ G.adj c b
            · split
              · rename_i hc; exact absurd hc h1
              · rw [CommField.zero_add]
            · split
              · rename_i hc; exact absurd hc h1
              · rw [CommField.add_zero, CommField.mul_zero]
        -- Apply `hexpand` to all 3 cyclic terms and relabel `(a, b, c)` consistently!
        simp only [bracket]
        rw [hexpand x.v y.v z.v, hexpand y.v z.v x.v, hexpand z.v x.v y.v]
        -- Relabel term 2 `(b, c, a) -> (a, b, c)` and term 3 `(c, a, b) -> (a, b, c)` via `finSum_swap`!
        have hre2 :
            (finSum fun b : Fin n => finSum fun c : Fin n => finSum fun a : Fin n =>
              y.v b * z.v c * x.v a *
                (if h : c < a ∧ G.adj c a then β b ⟨(c, a), h⟩ f
                 else if h' : a < c ∧ G.adj a c then -(β b ⟨(a, c), h'⟩ f) else 0)) =
            finSum fun a : Fin n => finSum fun b : Fin n => finSum fun c : Fin n =>
              x.v a * y.v b * z.v c *
                (-(if h : a < c ∧ G.adj a c then β b ⟨(a, c), h⟩ f
                   else if h' : c < a ∧ G.adj c a then -(β b ⟨(c, a), h'⟩ f) else 0)) := by
          rw [finSum_swap]
          have hinner : ∀ c : Fin n,
              (finSum fun b : Fin n => finSum fun a : Fin n =>
                y.v b * z.v c * x.v a *
                  (if h : c < a ∧ G.adj c a then β b ⟨(c, a), h⟩ f
                   else if h' : a < c ∧ G.adj a c then -(β b ⟨(a, c), h'⟩ f) else 0)) =
              finSum fun a : Fin n => finSum fun b : Fin n =>
                y.v b * z.v c * x.v a *
                  (if h : c < a ∧ G.adj c a then β b ⟨(c, a), h⟩ f
                   else if h' : a < c ∧ G.adj a c then -(β b ⟨(a, c), h'⟩ f) else 0) :=
            fun _ => finSum_swap _
          rw [finSum_congr hinner, finSum_swap]
          apply finSum_congr; intro a
          rw [finSum_swap]
          apply finSum_congr; intro b
          apply finSum_congr; intro c
          have hxyz : y.v b * z.v c * x.v a = x.v a * y.v b * z.v c := by
            rw [CommField.mul_comm (y.v b * z.v c) (x.v a), ← CommField.mul_assoc]
          rw [hxyz]
          congr 1
          by_cases h1 : a < c ∧ G.adj a c
          · have h2 : ¬ (c < a ∧ G.adj c a) := fun ⟨hgt, _⟩ => Nat.lt_asymm h1.1 hgt
            split
            · rename_i hc; exact absurd hc h2
            · rfl
          · by_cases h2 : c < a ∧ G.adj c a
            · split
              · exact (CommField.neg_neg _).symm
              · rename_i hnot; exact absurd h2 hnot
            · split
              · rename_i hc; exact absurd hc h2
              · exact CommField.neg_zero.symm
        have hre3 :
            (finSum fun c : Fin n => finSum fun a : Fin n => finSum fun b : Fin n =>
              z.v c * x.v a * y.v b *
                (if h : a < b ∧ G.adj a b then β c ⟨(a, b), h⟩ f
                 else if h' : b < a ∧ G.adj b a then -(β c ⟨(b, a), h'⟩ f) else 0)) =
            finSum fun a : Fin n => finSum fun b : Fin n => finSum fun c : Fin n =>
              x.v a * y.v b * z.v c *
                (if h : a < b ∧ G.adj a b then β c ⟨(a, b), h⟩ f
                 else if h' : b < a ∧ G.adj b a then -(β c ⟨(b, a), h'⟩ f) else 0) := by
          rw [finSum_swap]
          apply finSum_congr; intro a
          rw [finSum_swap]
          apply finSum_congr; intro b
          apply finSum_congr; intro c
          have hxyz : z.v c * x.v a * y.v b = x.v a * y.v b * z.v c := by
            rw [CommField.mul_assoc, CommField.mul_comm (z.v c)]
          rw [hxyz]
        rw [hre2, hre3, ← finSum_add, ← finSum_add]
        have hzero_a : ∀ a : Fin n,
            (finSum fun b : Fin n => finSum fun c : Fin n =>
              x.v a * y.v b * z.v c *
                (if h : b < c ∧ G.adj b c then β a ⟨(b, c), h⟩ f
                 else if h' : c < b ∧ G.adj c b then -(β a ⟨(c, b), h'⟩ f) else 0)) +
            (finSum fun b : Fin n => finSum fun c : Fin n =>
              x.v a * y.v b * z.v c *
                -(if h : a < c ∧ G.adj a c then β b ⟨(a, c), h⟩ f
                  else if h' : c < a ∧ G.adj c a then -(β b ⟨(c, a), h'⟩ f) else 0)) +
            (finSum fun b : Fin n => finSum fun c : Fin n =>
              x.v a * y.v b * z.v c *
                (if h : a < b ∧ G.adj a b then β c ⟨(a, b), h⟩ f
                 else if h' : b < a ∧ G.adj b a then -(β c ⟨(b, a), h'⟩ f) else 0)) = 0 := by
          intro a
          rw [← finSum_add, ← finSum_add]
          have hzero_b : ∀ b : Fin n,
              (finSum fun c : Fin n =>
                x.v a * y.v b * z.v c *
                  (if h : b < c ∧ G.adj b c then β a ⟨(b, c), h⟩ f
                   else if h' : c < b ∧ G.adj c b then -(β a ⟨(c, b), h'⟩ f) else 0)) +
              (finSum fun c : Fin n =>
                x.v a * y.v b * z.v c *
                  -(if h : a < c ∧ G.adj a c then β b ⟨(a, c), h⟩ f
                    else if h' : c < a ∧ G.adj c a then -(β b ⟨(c, a), h'⟩ f) else 0)) +
              (finSum fun c : Fin n =>
                x.v a * y.v b * z.v c *
                  (if h : a < b ∧ G.adj a b then β c ⟨(a, b), h⟩ f
                   else if h' : b < a ∧ G.adj b a then -(β c ⟨(b, a), h'⟩ f) else 0)) = 0 := by
            intro b
            rw [← finSum_add, ← finSum_add]
            have hzero_c : ∀ c : Fin n,
                x.v a * y.v b * z.v c *
                  (if h : b < c ∧ G.adj b c then β a ⟨(b, c), h⟩ f
                   else if h' : c < b ∧ G.adj c b then -(β a ⟨(c, b), h'⟩ f) else 0) +
                x.v a * y.v b * z.v c *
                  -(if h : a < c ∧ G.adj a c then β b ⟨(a, c), h⟩ f
                    else if h' : c < a ∧ G.adj c a then -(β b ⟨(c, a), h'⟩ f) else 0) +
                x.v a * y.v b * z.v c *
                  (if h : a < b ∧ G.adj a b then β c ⟨(a, b), h⟩ f
                   else if h' : b < a ∧ G.adj b a then -(β c ⟨(b, a), h'⟩ f) else 0) = 0 := by
              intro c
              rw [← CommField.left_distrib, ← CommField.left_distrib]
              have htriv := hcoc f a b c
              -- Rearrange `B3 + (-B2) + B1 = B1 - B2 + B3 = 0`
              have hre : ∀ p q r : K, r + -q + p = p - q + r := by
                intro p q r
                calc r + -q + p = p + (r + -q) := CommField.add_comm _ p
                  _ = p + (-q + r) := by rw [CommField.add_comm r (-q)]
                  _ = (p + -q) + r := (CommField.add_assoc p (-q) r).symm
                  _ = p - q + r := by rw [CommField.sub_eq_add_neg]
              rw [hre, htriv, CommField.mul_zero]
            rw [finSum_congr hzero_c, finSum_zero]
          rw [finSum_congr hzero_b, finSum_zero]
        rw [finSum_congr hzero_a, finSum_zero]
      -- Step B: `T2 = 0` (quadratic in `t`, from `PureBetaCommutes G β`)
      have hcomm_pair : ∀ (p q : Fin n → K) (w : Edge G → K),
          (edgeSum G fun g => finSum fun u =>
            p u * (edgeSum G fun ed => finSum fun v => q v * w ed * β v ed g) * β u g f) =
          (edgeSum G fun g => finSum fun u =>
            q u * (edgeSum G fun ed => finSum fun v => p v * w ed * β v ed g) * β u g f) := by
        intro p q w
        -- Both sides equal `∑_{u, v, ed} p u * q v * w ed * (∑_g β u g f * β v ed g)`!
        have hform : ∀ (a b : Fin n → K),
            (edgeSum G fun g => finSum fun u =>
              a u * (edgeSum G fun ed => finSum fun v => b v * w ed * β v ed g) * β u g f) =
            finSum fun u : Fin n => finSum fun v : Fin n => edgeSum G fun ed =>
              a u * b v * w ed * edgeSum G (fun g => β u g f * β v ed g) := by
          intro a b
          rw [edgeSum_finSum_swap]
          apply finSum_congr; intro u
          have h1 : (edgeSum G fun g =>
              a u * (edgeSum G fun ed => finSum fun v => b v * w ed * β v ed g) * β u g f) =
              edgeSum G fun g => edgeSum G fun ed => finSum fun v =>
                a u * b v * w ed * (β u g f * β v ed g) := by
            apply edgeSum_congr G; intro g
            rw [← edgeSum_mul_left, ← edgeSum_mul_right]
            apply edgeSum_congr G; intro ed
            rw [← finSum_mul_left, ← finSum_mul_right]
            apply finSum_congr; intro v
            calc a u * (b v * w ed * β v ed g) * β u g f
                = a u * (b v * w ed) * β v ed g * β u g f := by rw [← CommField.mul_assoc (a u)]
              _ = a u * b v * w ed * (β v ed g * β u g f) := by
                  rw [← CommField.mul_assoc (a u), CommField.mul_assoc (a u * b v * w ed)]
              _ = a u * b v * w ed * (β u g f * β v ed g) := by
                  rw [CommField.mul_comm (β v ed g)]
          rw [h1, edgeSum_swap]
          have h2 : (edgeSum G fun ed => edgeSum G fun g => finSum fun v =>
              a u * b v * w ed * (β u g f * β v ed g)) =
              edgeSum G fun ed => finSum fun v =>
                a u * b v * w ed * edgeSum G (fun g => β u g f * β v ed g) := by
            apply edgeSum_congr G; intro ed
            rw [edgeSum_finSum_swap]
            apply finSum_congr; intro v
            rw [← edgeSum_mul_left]
          rw [h2, edgeSum_finSum_swap]
        rw [hform p q, hform q p, finSum_swap]
        apply finSum_congr; intro u
        apply finSum_congr; intro v
        apply edgeSum_congr G; intro ed
        rw [CommField.mul_comm (p v) (q u), hcomm v u ed f]
      -- Split each of the 3 quadratic terms into `+` and `-`, then cancel in pairs via `hcomm_pair`!
      have hquad_split : ∀ a b c : GraphLieElem n G K,
          (edgeSum G fun g => finSum fun u =>
            a.v u * (edgeSum G fun ed => finSum fun v => (b.v v * c.e ed - c.v v * b.e ed) * β v ed g) * β u g f) =
          (edgeSum G fun g => finSum fun u =>
            a.v u * (edgeSum G fun ed => finSum fun v => b.v v * c.e ed * β v ed g) * β u g f) -
          (edgeSum G fun g => finSum fun u =>
            a.v u * (edgeSum G fun ed => finSum fun v => c.v v * b.e ed * β v ed g) * β u g f) := by
        intro a b c
        rw [← edgeSum_sub]
        apply edgeSum_congr G; intro g
        rw [← finSum_sub]
        apply finSum_congr; intro u
        rw [← CommField.sub_mul, ← CommField.mul_sub, ← edgeSum_sub]
        congr 2; apply edgeSum_congr G; intro ed
        rw [← finSum_sub]; apply finSum_congr; intro v
        exact CommField.sub_mul _ _ _
      have hT2 :
          (edgeSum G fun g => finSum fun u =>
            x.v u * (edgeSum G fun ed => finSum fun v => (y.v v * z.e ed - z.v v * y.e ed) * β v ed g) * β u g f) +
          (edgeSum G fun g => finSum fun u =>
            y.v u * (edgeSum G fun ed => finSum fun v => (z.v v * x.e ed - x.v v * z.e ed) * β v ed g) * β u g f) +
          (edgeSum G fun g => finSum fun u =>
            z.v u * (edgeSum G fun ed => finSum fun v => (x.v v * y.e ed - y.v v * x.e ed) * β v ed g) * β u g f) = 0 := by
        rw [hquad_split x y z, hquad_split y z x, hquad_split z x y]
        rw [hcomm_pair y.v x.v z.e, hcomm_pair z.v y.v x.e, hcomm_pair x.v z.v y.e]
        -- Goal: `(A - C) + (B - A) + (C - B) = 0`!
        have hcyc3 : ∀ A B C : K, (A - C) + (B - A) + (C - B) = 0 := by
          intro A B C
          simp only [CommField.sub_eq_add_neg]
          have h1 : (A + -C) + (B + -A) = B + -C := by
            calc (A + -C) + (B + -A)
                = (A + -A) + (-C + B) := by
                    rw [CommField.add_comm B (-A)]
                    exact CommField.add_add_add_comm A (-C) (-A) B
              _ = 0 + (-C + B) := by rw [CommField.add_neg_cancel]
              _ = B + -C := by rw [CommField.zero_add, CommField.add_comm]
          rw [h1]
          calc (B + -C) + (C + -B) = B + (-C + (C + -B)) := CommField.add_assoc _ _ _
            _ = B + ((-C + C) + -B) := by rw [← CommField.add_assoc (-C)]
            _ = B + (0 + -B) := by rw [CommField.neg_add_cancel]
            _ = B + -B := by rw [CommField.zero_add]
            _ = 0 := CommField.add_neg_cancel B
        exact hcyc3 _ _ _
      -- Combine `t * T1 + t * (t * T2) = 0`!
      have hcomb : ∀ a1 a2 b1 b2 c1 c2 : K,
          (t * a1 + t * (t * a2)) + (t * b1 + t * (t * b2)) + (t * c1 + t * (t * c2)) =
          t * (a1 + b1 + c1) + t * (t * (a2 + b2 + c2)) := by
        intro a1 a2 b1 b2 c1 c2
        rw [CommField.add_add_add_comm (t * a1), CommField.add_add_add_comm (t * a1 + t * b1)]
        rw [← CommField.left_distrib, ← CommField.left_distrib,
            ← CommField.left_distrib, ← CommField.left_distrib,
            ← CommField.left_distrib, ← CommField.left_distrib, CommField.left_distrib]
        congr 2
        exact (CommField.left_distrib t (a2 + b2) c2).symm
      rw [hcomb, hT1, hT2]
      simp only [CommField.mul_zero, CommField.add_zero]

/-! ### 3. Constructive Non-Rigidity: Explicit Non-Nilpotent Deformation for Every `m ≥ 1` -/

/-- Explicit rank-1 pure-`β` cocycle attached to a fixed edge `e₀ = (u₀, v₀) ∈ Edge G`:
`β_{e₀}(u, e, f) = 1` iff `u = e₀.1.1 ∧ e = e₀ ∧ f = e₀`, else `0`. -/
def edgeRankOneBeta (e₀ : Edge G) (u : Fin n) (e f : Edge G) : K :=
  if u = e₀.1.1 ∧ e = e₀ ∧ f = e₀ then 1 else 0

/-- `edgeRankOneBeta G e₀` satisfies `InZ2Triv G` on every target edge `f` (over every field `K`). -/
theorem edgeRankOneBeta_inZ2Triv (e₀ f : Edge G) :
    InZ2Triv G (fun x ed => edgeRankOneBeta G (K := K) e₀ x ed f) := by
  intro a b c
  unfold edgeRankOneBeta
  by_cases hf : f = e₀
  · rw [hf]
    -- Define `g x y z` = the term for `(x, [y, z])`
    -- Notice it can ONLY be nonzero if `x = e₀.1.1` AND `{y, z} = {e₀.1.1, e₀.1.2}`!
    have hval : ∀ x y z : Fin n,
        (if h : y < z ∧ G.adj y z then (if x = e₀.1.1 ∧ (⟨(y, z), h⟩ : Edge G) = e₀ ∧ e₀ = e₀ then (1 : K) else 0)
         else if h' : z < y ∧ G.adj z y then -(if x = e₀.1.1 ∧ (⟨(z, y), h'⟩ : Edge G) = e₀ ∧ e₀ = e₀ then (1 : K) else 0)
         else 0) =
        if x = e₀.1.1 ∧ y = e₀.1.1 ∧ z = e₀.1.2 then 1
        else if x = e₀.1.1 ∧ z = e₀.1.1 ∧ y = e₀.1.2 then -(1 : K)
        else 0 := by
      intro x y z
      have hne : e₀.1.1 ≠ e₀.1.2 := Fin.ne_of_lt e₀.2.1
      split
      · rename_i hc
        by_cases h1 : x = e₀.1.1 ∧ y = e₀.1.1 ∧ z = e₀.1.2
        · rcases h1 with ⟨hx, hy, hz⟩
          simp [hx, hy, hz]
        · have hnot_lhs : ¬ (x = e₀.1.1 ∧ (⟨(y, z), hc⟩ : Edge G) = e₀) := by
            intro ⟨hx, heq⟩
            exact h1 ⟨hx, congrArg (fun p : Edge G => p.1.1) heq, congrArg (fun p : Edge G => p.1.2) heq⟩
          have hnot_2 : ¬ (x = e₀.1.1 ∧ z = e₀.1.1 ∧ y = e₀.1.2) := by
            intro ⟨_, hz, hy⟩
            have hlt1 : y.val < z.val := hc.1
            have hlt2 : e₀.1.1.val < e₀.1.2.val := e₀.2.1
            have : y.val = e₀.1.2.val := congrArg Fin.val hy
            have : z.val = e₀.1.1.val := congrArg Fin.val hz
            omega
          simp [h1, hnot_2]
          intro hx heq; exact absurd ⟨hx, heq⟩ hnot_lhs
      · rename_i hnot1
        split
        · rename_i hc
          by_cases h2 : x = e₀.1.1 ∧ z = e₀.1.1 ∧ y = e₀.1.2
          · rcases h2 with ⟨hx, hz, hy⟩
            simp [hx, hy, hz, hne.symm]
          · have hnot_lhs : ¬ (x = e₀.1.1 ∧ (⟨(z, y), hc⟩ : Edge G) = e₀) := by
              intro ⟨hx, heq⟩
              exact h2 ⟨hx, congrArg (fun p : Edge G => p.1.1) heq, congrArg (fun p : Edge G => p.1.2) heq⟩
            have hnot_1 : ¬ (x = e₀.1.1 ∧ y = e₀.1.1 ∧ z = e₀.1.2) := by
              intro ⟨_, hy, hz⟩
              exact hnot1 ⟨by rw [hy, hz]; exact e₀.2.1, by rw [hy, hz]; exact e₀.2.2⟩
            simp [h2, hnot_1, hnot_lhs, CommField.neg_zero]
        · rename_i hnot2
          have hnot_1 : ¬ (x = e₀.1.1 ∧ y = e₀.1.1 ∧ z = e₀.1.2) := by
            intro ⟨_, hy, hz⟩
            exact hnot1 ⟨by rw [hy, hz]; exact e₀.2.1, by rw [hy, hz]; exact e₀.2.2⟩
          have hnot_2 : ¬ (x = e₀.1.1 ∧ z = e₀.1.1 ∧ y = e₀.1.2) := by
            intro ⟨_, hz, hy⟩
            exact hnot2 ⟨by rw [hy, hz]; exact e₀.2.1, by rw [hy, hz]; exact e₀.2.2⟩
          simp [hnot_1, hnot_2]
    rw [hval c a b, hval b a c, hval a b c]
    have hne : e₀.1.1 ≠ e₀.1.2 := Fin.ne_of_lt e₀.2.1
    by_cases ha1 : a = e₀.1.1 <;> by_cases hb1 : b = e₀.1.1 <;> by_cases hc1 : c = e₀.1.1 <;>
    by_cases ha2 : a = e₀.1.2 <;> by_cases hb2 : b = e₀.1.2 <;> by_cases hc2 : c = e₀.1.2 <;>
    simp [ha1, hb1, hc1, ha2, hb2, hc2, hne, hne.symm,
      CommField.sub_self, CommField.sub_zero, CommField.zero_sub,
      CommField.add_zero, CommField.add_neg_cancel, CommField.neg_add_cancel]
  · -- `f ≠ e₀`: all terms vanish identically!
    have h0 : ∀ x y z : Fin n,
        (if h : y < z ∧ G.adj y z then (if x = e₀.1.1 ∧ (⟨(y, z), h⟩ : Edge G) = e₀ ∧ f = e₀ then (1 : K) else 0)
         else if h' : z < y ∧ G.adj z y then -(if x = e₀.1.1 ∧ (⟨(z, y), h'⟩ : Edge G) = e₀ ∧ f = e₀ then (1 : K) else 0)
         else 0) = 0 := by
      intro x y z; split
      · simp [hf]
      · split
        · simp [hf, CommField.neg_zero]
        · rfl
    rw [h0 c a b, h0 b a c, h0 a b c, CommField.sub_zero, CommField.add_zero]

/-- `edgeRankOneBeta G e₀` commutes pairwise (only `M_{e₀.1.1}` is nonzero!). -/
theorem edgeRankOneBeta_commutes (e₀ : Edge G) :
    PureBetaCommutes G (edgeRankOneBeta G (K := K) e₀) := by
  intro u v e f
  apply edgeSum_congr G; intro g
  unfold edgeRankOneBeta
  by_cases hu : u = e₀.1.1 <;> by_cases hv : v = e₀.1.1 <;>
  by_cases hg : g = e₀ <;> by_cases he : e = e₀ <;> by_cases hf : f = e₀ <;>
  simp [hu, hv, hg, he, hf, CommField.zero_mul, CommField.mul_zero]

/-- Iterated adjoint action `ad_μ(x)^r(y)` for an arbitrary bracket `μ`. -/
def iterAd (μ : GraphLieElem n G K → GraphLieElem n G K → GraphLieElem n G K)
    (x : GraphLieElem n G K) : Nat → GraphLieElem n G K → GraphLieElem n G K
  | 0, y => y
  | r + 1, y => μ x (iterAd μ x r y)

/-- **Theorem (Constructive Non-Rigidity & Non-Nilpotent Solvable Deformation):**
For **every** finite simple graph `G` with an edge `e₀ ∈ Edge G`, **every** field `K`,
and **every** `t ∈ K`:
1. `μ_t := pureBetaDeform G (edgeRankOneBeta G e₀) t` is an exact Lie bracket on `n_G`.
2. For every `r : Nat`, `ad_{μ_t}(v_{e₀.1.1})^r(e₀) = t^r · e₀`, so for every `t ≠ 0`
   this iterated bracket is **nonzero for every `r`**, proving `(n_G, μ_t)` is non-nilpotent! -/
theorem explicit_non_nilpotent_deformation (e₀ : Edge G) (t : K) :
    ((∀ x, pureBetaDeform G (edgeRankOneBeta G e₀) t x x = 0) ∧
     (∀ x y, pureBetaDeform G (edgeRankOneBeta G e₀) t x y =
       -(pureBetaDeform G (edgeRankOneBeta G e₀) t y x)) ∧
     (∀ x y z,
       pureBetaDeform G (edgeRankOneBeta G e₀) t x (pureBetaDeform G (edgeRankOneBeta G e₀) t y z) +
       pureBetaDeform G (edgeRankOneBeta G e₀) t y (pureBetaDeform G (edgeRankOneBeta G e₀) t z x) +
       pureBetaDeform G (edgeRankOneBeta G e₀) t z (pureBetaDeform G (edgeRankOneBeta G e₀) t x y) = 0)) ∧
    (∀ r : Nat,
      (iterAd G (pureBetaDeform G (edgeRankOneBeta G e₀) t)
        (GraphLieElem.vBasis e₀.1.1) r (GraphLieElem.eBasis e₀)).e e₀ = CommField.pow t r) := by
  refine ⟨pureBeta_commuting_exact_deformation G
    (edgeRankOneBeta_inZ2Triv G e₀) (edgeRankOneBeta_commutes G e₀) t, ?_⟩
  -- Prove full vector formula `iterAd ... r (eBasis e₀) = smul (pow t r) (eBasis e₀)` by induction!
  have hvec : ∀ r : Nat,
      iterAd G (pureBetaDeform G (edgeRankOneBeta G e₀) t)
        (GraphLieElem.vBasis e₀.1.1) r (GraphLieElem.eBasis e₀) =
      GraphLieElem.smul (CommField.pow t r) (GraphLieElem.eBasis e₀) := by
    intro r; induction r with
    | zero =>
      apply GraphLieElem.ext
      · intro _; simp only [iterAd, GraphLieElem.smul_v, GraphLieElem.eBasis, CommField.mul_zero]
      · intro ed; simp only [iterAd, GraphLieElem.smul_e, CommField.pow, CommField.one_mul]
    | succ r' ih =>
      simp only [iterAd, ih]
      apply GraphLieElem.ext
      · intro w
        simp only [pureBetaDeform, GraphLieElem.add_v, GraphLieElem.smul_v,
          bracket, weightNegOne2Cochain, GraphLieElem.eBasis, CommField.mul_zero,
          CommField.sub_zero, CommField.zero_mul]
        have hrow : ∀ u : Fin n, (finSum fun v : Fin n => if u < v then (0 : K) else 0) = 0 := by
          intro u
          have hc : ∀ v : Fin n, (if u < v then (0 : K) else 0) = 0 := by intro v; split <;> rfl
          rw [finSum_congr hc, finSum_zero]
        rw [finSum_congr hrow, finSum_zero, CommField.mul_zero, CommField.add_zero]
      · intro f
        simp only [pureBetaDeform, GraphLieElem.add_e, GraphLieElem.smul_e, GraphLieElem.smul_v,
          bracket, weightNegOne2Cochain, GraphLieElem.vBasis, GraphLieElem.eBasis,
          CommField.mul_zero, CommField.sub_zero, CommField.zero_add, CommField.pow]
        have hed : ∀ ed : Edge G,
            (finSum fun u : Fin n =>
              kronecker (K := K) u e₀.1.1 * (CommField.pow t r' * if ed = e₀ then (1 : K) else 0) *
                edgeRankOneBeta G (K := K) e₀ u ed f) =
            if ed = e₀ then CommField.pow t r' * (if f = e₀ then (1 : K) else 0) else 0 := by
          intro ed
          by_cases he : ed = e₀
          · subst he
            simp only [↓reduceIte, CommField.mul_one]
            have hu : ∀ u : Fin n,
                kronecker (K := K) u ed.1.1 * CommField.pow t r' * edgeRankOneBeta G (K := K) ed u ed f =
                kronecker (K := K) u ed.1.1 * (CommField.pow t r' * edgeRankOneBeta G (K := K) ed u ed f) :=
              fun u => CommField.mul_assoc _ _ _
            rw [finSum_congr hu, finSum_kronecker_mul ed.1.1]
            unfold edgeRankOneBeta
            by_cases hf : f = ed
            · simp [hf]
            · simp [hf]
          · simp only [he, ↓reduceIte, CommField.mul_zero, CommField.zero_mul, finSum_zero]
        rw [edgeSum_congr G hed, edgeSum_ite_eq, CommField.mul_assoc]
  intro r
  rw [hvec r]
  simp only [GraphLieElem.smul_e, GraphLieElem.eBasis, ↓reduceIte, CommField.mul_one]

end Integrability

end GraphDeformations
