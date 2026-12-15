import GraphLeibniz.GradedDeformations

/-!
# Characteristic-Free Classification of Weight `-1` Adjoint Lie Cohomology

This module proves the exact split short exact sequence
`0 → Z^2_CE(n_G, k)_{-3} ⊗ E_k → H^2_CE(n_G, n_G)_{-1} → Inc_k^∪(G) → 0`
over an **arbitrary field `K`** (`CommField K`, including `char(K) = 2`):

1. `d1NegOne_injective`: the weight-`-1` coboundary differential
   `d^1_{-1} : Hom_K(E_K, V_K) → Z^2_CE(n_G, n_G)_{-1}` is universally injective.
2. `weightNegOne_gauge_fix`: every weight-`-1` alternating 2-cochain `(α, β)` differs by an
   exact coboundary `d^1_{-1}(g)` from a unique gauge-fixed representative `(α', β')` with
   `α'|_E = 0` (leaving `α` unchanged on non-edges).
3. `weightNegOne_isLie2Cocycle_iff`: `weightNegOne2Cochain G α β` is a full Chevalley–Eilenberg
   2-cocycle (`IsLie2CocycleCF`) iff the explicit vertex-triple equation `WeightNegOneCocycleEq G α β`
   holds.
4. `weightNegOne_alpha_in_disjVicinalInc`: for every gauge-fixed weight-`-1` Lie 2-cocycle
   `(α, β)`, the `α`-component lies in the disjunctive vicinal incidence space `Inc_K^∪(G)`
   (`α(b, c)_w = 0` whenever `¬ G.DisjVicinalLe w b c`).
5. `weightNegOne_pureBeta_iff`: a pure-`β` pair `(0, β)` is a weight-`-1` Lie 2-cocycle iff
   each target-edge slice `β(·, ·, f)` lies in `Z^2_CE(n_G, k)_{-3}` (`InZ2Triv G`).
6. `liftNegOne_isLie2Cocycle`: explicit characteristic-free right inverse
   `α ↦ weightNegOne2Cochain G α (liftBeta G α)` producing a full `IsLie2CocycleCF G` for
   every `α ∈ Inc_K^∪(G)` over every field `K` (including `char(K) = 2`).
-/

namespace GraphLeibniz

section WeightNegOne

variable {n : Nat} {K : Type u} [CommField K] (G : SimpleGraph n)

/-- Weight-`-1` 1-cochain `g : E_K → V_K` (vanishing on `V_K`), bundled as a `LinMap G K`. -/
def weightNegOne1Cochain (g : Edge G → Fin n → K) : LinMap G K where
  toFun x := ⟨fun w => edgeSum (fun e => g e w * x.edge e), fun _ => 0⟩
  map_add x y := by
    ext w
    · simp only [GraphLieAlg.add_vert, GraphLieAlg.add_edge, CommField.left_distrib, edgeSum_add]
    · simp only [GraphLieAlg.add_edge, CommField.add_zero]
  map_smul c x := by
    ext w
    · simp only [GraphLieAlg.smul_vert, GraphLieAlg.smul_edge]
      rw [← edgeSum_mul_left]
      apply edgeSum_congr; intro e
      rw [← CommField.mul_assoc, CommField.mul_comm (g e w) c, CommField.mul_assoc]
    · simp only [GraphLieAlg.smul_edge, CommField.mul_zero]

/-- Bilinear alternating weight-`-1` 2-cochain `(α, β)` bundled as a `BilinMap G K`:
`α : Fin n → Fin n → Fin n → K` encodes `α(v_u, v_v)_w` (summed over `u < v` so `φ(x, x) = 0`
identically even in `char(K) = 2`), and `β : Fin n → Edge G → Edge G → K` encodes `β(v_u, e)_f`. -/
def weightNegOne2Cochain (α : Fin n → Fin n → Fin n → K)
    (β : Fin n → Edge G → Edge G → K) : BilinMap G K where
  toFun x y :=
    ⟨fun w =>
      finSum fun u : Fin n =>
        finSum fun v : Fin n =>
          if u < v then (x.vert u * y.vert v - x.vert v * y.vert u) * α u v w else 0,
     fun f =>
      edgeSum fun ed : Edge G =>
        finSum fun u : Fin n =>
          (x.vert u * y.edge ed - y.vert u * x.edge ed) * β u ed f⟩
  map_add_left x₁ x₂ y := by
    ext w
    · simp only [GraphLieAlg.add_vert]
      rw [← finSum_add]; apply finSum_congr; intro u
      rw [← finSum_add]; apply finSum_congr; intro v
      split
      · simp only [CommField.right_distrib, CommField.sub_eq_add_neg, CommField.neg_add,
          CommField.neg_mul]
        exact CommField.add_add_add_comm _ _ _ _
      · exact (CommField.add_zero 0).symm
    · simp only [GraphLieAlg.add_edge, GraphLieAlg.add_vert]
      rw [← edgeSum_add]; apply edgeSum_congr; intro ed
      rw [← finSum_add]; apply finSum_congr; intro u
      simp only [CommField.left_distrib, CommField.right_distrib, CommField.sub_eq_add_neg,
        CommField.neg_add, CommField.neg_mul]
      exact CommField.add_add_add_comm _ _ _ _
  map_add_right x y₁ y₂ := by
    ext w
    · simp only [GraphLieAlg.add_vert]
      rw [← finSum_add]; apply finSum_congr; intro u
      rw [← finSum_add]; apply finSum_congr; intro v
      split
      · simp only [CommField.left_distrib, CommField.right_distrib, CommField.sub_eq_add_neg,
          CommField.neg_add, CommField.neg_mul]
        exact CommField.add_add_add_comm _ _ _ _
      · exact (CommField.add_zero 0).symm
    · simp only [GraphLieAlg.add_edge, GraphLieAlg.add_vert]
      rw [← edgeSum_add]; apply edgeSum_congr; intro ed
      rw [← finSum_add]; apply finSum_congr; intro u
      simp only [CommField.left_distrib, CommField.right_distrib, CommField.sub_eq_add_neg,
        CommField.neg_add, CommField.neg_mul]
      exact CommField.add_add_add_comm _ _ _ _
  map_smul_left c x y := by
    ext w
    · simp only [GraphLieAlg.smul_vert]
      rw [← finSum_mul_left]; apply finSum_congr; intro u
      rw [← finSum_mul_left]; apply finSum_congr; intro v
      split
      · simp only [CommField.sub_eq_add_neg, CommField.left_distrib, CommField.right_distrib,
          CommField.mul_neg, CommField.neg_mul, CommField.mul_assoc]
      · exact (CommField.mul_zero c).symm
    · simp only [GraphLieAlg.smul_edge, GraphLieAlg.smul_vert]
      rw [← edgeSum_mul_left]; apply edgeSum_congr; intro ed
      rw [← finSum_mul_left]; apply finSum_congr; intro u
      simp only [CommField.sub_eq_add_neg, CommField.left_distrib, CommField.right_distrib,
        CommField.mul_neg, CommField.neg_mul, CommField.mul_assoc]
      congr 1; congr 1
      rw [← CommField.mul_assoc (y.vert u), CommField.mul_comm (y.vert u) c, CommField.mul_assoc]
  map_smul_right c x y := by
    ext w
    · simp only [GraphLieAlg.smul_vert]
      rw [← finSum_mul_left]; apply finSum_congr; intro u
      rw [← finSum_mul_left]; apply finSum_congr; intro v
      split
      · simp only [CommField.sub_eq_add_neg, CommField.left_distrib, CommField.right_distrib,
          CommField.mul_neg, CommField.neg_mul, CommField.mul_assoc]
        congr 1
        · rw [← CommField.mul_assoc (x.vert u), CommField.mul_comm (x.vert u) c, CommField.mul_assoc]
        · congr 1
          rw [← CommField.mul_assoc (x.vert v), CommField.mul_comm (x.vert v) c, CommField.mul_assoc]
      · exact (CommField.mul_zero c).symm
    · simp only [GraphLieAlg.smul_edge, GraphLieAlg.smul_vert]
      rw [← edgeSum_mul_left]; apply edgeSum_congr; intro ed
      rw [← finSum_mul_left]; apply finSum_congr; intro u
      simp only [CommField.sub_eq_add_neg, CommField.left_distrib, CommField.right_distrib,
        CommField.mul_neg, CommField.neg_mul, CommField.mul_assoc]
      congr 1
      rw [← CommField.mul_assoc (x.vert u), CommField.mul_comm (x.vert u) c, CommField.mul_assoc]

theorem weightNegOne2Cochain_isAlt (α : Fin n → Fin n → Fin n → K)
    (β : Fin n → Edge G → Edge G → K) :
    IsAltBilinCF (weightNegOne2Cochain G α β) := by
  intro x
  ext w
  · simp only [weightNegOne2Cochain, GraphLieAlg.zero_vert]
    rw [finSum_congr (g := fun _ => 0) fun u => by
      rw [finSum_congr (g := fun _ => 0) fun v => by
        split
        · rw [CommField.mul_comm (x.vert v) (x.vert u), CommField.sub_self, CommField.zero_mul]
        · rfl]
      exact finSum_zero]
    exact finSum_zero
  · simp only [weightNegOne2Cochain, GraphLieAlg.zero_edge]
    rw [edgeSum_congr (g := fun _ => 0) fun ed => by
      rw [finSum_congr (g := fun _ => 0) fun u => by
        rw [CommField.sub_self, CommField.zero_mul]]
      exact finSum_zero]
    exact edgeSum_zero

/-- Helper: evaluating `weightNegOne2Cochain G α β` on `(vertBasis a, vertBasis b)` for `a < b`. -/
theorem weightNegOne2Cochain_vertBasis_lt (α : Fin n → Fin n → Fin n → K)
    (β : Fin n → Edge G → Edge G → K) {a b : Fin n} (hab : a < b) :
    (weightNegOne2Cochain G α β).toFun (GraphLieAlg.vertBasis a) (GraphLieAlg.vertBasis b) =
      ⟨fun w => α a b w, fun _ => 0⟩ := by
  ext w
  · simp only [weightNegOne2Cochain, GraphLieAlg.vertBasis]
    have hrow : ∀ u : Fin n,
        (finSum fun v : Fin n =>
          if u < v then
            (kronecker (K := K) a u * kronecker (K := K) b v -
             kronecker (K := K) a v * kronecker (K := K) b u) * α u v w
          else 0) = if u = a then α a b w else 0 := by
      intro u
      by_cases hua : u = a
      · subst hua
        simp only [↓reduceIte]
        have hcol : ∀ v : Fin n,
            (if u < v then
              (kronecker (K := K) u u * kronecker (K := K) b v -
               kronecker (K := K) u v * kronecker (K := K) b u) * α u v w
            else 0) = if v = b then α u b w else 0 := by
          intro v
          by_cases hvb : v = b
          · subst hvb
            have hne : u ≠ v := Fin.ne_of_lt hab
            simp only [hab, ↓reduceIte, kronecker, hne, hne.symm,
              CommField.one_mul, CommField.zero_mul, CommField.sub_zero]
          · simp only [hvb, ↓reduceIte]
            split
            · have hub : b ≠ u := (Fin.ne_of_lt hab).symm
              have hbv : b ≠ v := fun h => hvb h.symm
              simp only [kronecker, hbv, hub, ↓reduceIte,
                CommField.mul_zero, CommField.sub_zero, CommField.zero_mul]
            · rfl
        rw [finSum_congr hcol, finSum_ite_eq b (fun _ => α u b w)]
      · simp only [hua, ↓reduceIte]
        have hau : a ≠ u := fun h => hua h.symm
        have hcol : ∀ v : Fin n,
            (if u < v then
              (kronecker (K := K) a u * kronecker (K := K) b v -
               kronecker (K := K) a v * kronecker (K := K) b u) * α u v w
            else 0) = 0 := by
          intro v
          split
          · rename_i huv
            have h1 : kronecker (K := K) a u * kronecker (K := K) b v = 0 := by
              simp only [kronecker, hau, ↓reduceIte, CommField.zero_mul]
            have h2 : kronecker (K := K) a v * kronecker (K := K) b u = 0 := by
              by_cases hav : a = v
              · subst hav
                have hbu : b ≠ u := by
                  intro heq; subst heq
                  have : a.val < b.val := hab
                  have : b.val < a.val := huv
                  omega
                simp only [kronecker, hbu, ↓reduceIte, CommField.mul_zero]
              · simp only [kronecker, hav, ↓reduceIte, CommField.zero_mul]
            rw [h1, h2, CommField.sub_zero, CommField.zero_mul]
          · rfl
        rw [finSum_congr hcol, finSum_zero]
    rw [finSum_congr hrow, finSum_ite_eq a (fun _ => α a b w)]
  · simp only [weightNegOne2Cochain, GraphLieAlg.vertBasis]
    rw [edgeSum_congr (g := fun _ => 0) fun ed => by
      rw [finSum_congr (g := fun _ => 0) fun u => by
        rw [CommField.mul_zero, CommField.mul_zero, CommField.sub_zero, CommField.zero_mul]]
      exact finSum_zero]
    exact edgeSum_zero

/-- Evaluating `weightNegOne2Cochain G α β` on `(vertBasis a, edgeBasis ed₀)`. -/
theorem weightNegOne2Cochain_vertBasis_edgeBasis (α : Fin n → Fin n → Fin n → K)
    (β : Fin n → Edge G → Edge G → K) (a : Fin n) (ed₀ : Edge G) :
    (weightNegOne2Cochain G α β).toFun (GraphLieAlg.vertBasis a) (GraphLieAlg.edgeBasis ed₀) =
      ⟨fun _ => 0, fun f => β a ed₀ f⟩ := by
  ext w
  · simp only [weightNegOne2Cochain, GraphLieAlg.vertBasis, GraphLieAlg.edgeBasis]
    rw [finSum_congr (g := fun _ => 0) fun u => by
      rw [finSum_congr (g := fun _ => 0) fun v => by
        split
        · rw [CommField.mul_zero, CommField.mul_zero, CommField.sub_zero, CommField.zero_mul]
        · rfl]
      exact finSum_zero]
    exact finSum_zero
  · simp only [weightNegOne2Cochain, GraphLieAlg.vertBasis, GraphLieAlg.edgeBasis]
    have hed : ∀ ed : Edge G,
        (finSum fun u : Fin n =>
          (kronecker (K := K) a u * (if ed₀ = ed then (1 : K) else 0) - (0 : K) * (0 : K)) * β u ed w) =
        if ed = ed₀ then β a ed w else 0 := by
      intro ed
      by_cases h : ed = ed₀
      · subst h
        simp only [↓reduceIte, CommField.mul_one, CommField.zero_mul, CommField.sub_zero]
        have hkr : ∀ u : Fin n, kronecker (K := K) a u * β u ed w = kronecker (K := K) u a * β u ed w := by
          intro u; unfold kronecker
          by_cases hu : u = a
          · subst hu; simp only [↓reduceIte]
          · have hu' : a ≠ u := fun heq => hu heq.symm
            simp only [hu, hu', ↓reduceIte]
        rw [finSum_congr hkr]
        exact finSum_kronecker_mul a (fun u => β u ed w)
      · have h' : ed₀ ≠ ed := fun heq => h heq.symm
        simp only [h, h', ↓reduceIte, CommField.mul_zero, CommField.sub_zero,
          CommField.zero_mul, finSum_zero]
    rw [edgeSum_congr hed, edgeSum_ite_eq]

/-- Evaluating `weightNegOne2Cochain G α β` on `(edgeBasis e₁, edgeBasis e₂)` gives `0`. -/
theorem weightNegOne2Cochain_edgeBasis_edgeBasis (α : Fin n → Fin n → Fin n → K)
    (β : Fin n → Edge G → Edge G → K) (e₁ e₂ : Edge G) :
    (weightNegOne2Cochain G α β).toFun (GraphLieAlg.edgeBasis e₁) (GraphLieAlg.edgeBasis e₂) = 0 := by
  ext w
  · simp only [weightNegOne2Cochain, GraphLieAlg.edgeBasis, GraphLieAlg.zero_vert]
    rw [finSum_congr (g := fun _ => 0) fun u => by
      rw [finSum_congr (g := fun _ => 0) fun v => by
        split
        · rw [CommField.zero_mul, CommField.sub_zero, CommField.zero_mul]
        · rfl]
      exact finSum_zero]
    exact finSum_zero
  · simp only [weightNegOne2Cochain, GraphLieAlg.edgeBasis, GraphLieAlg.zero_edge]
    rw [edgeSum_congr (g := fun _ => 0) fun ed => by
      rw [finSum_congr (g := fun _ => 0) fun u => by
        simp only [CommField.zero_mul, CommField.sub_zero]]
      exact finSum_zero]
    exact edgeSum_zero

/-! ### 1. Injectivity of `d^1_{-1}` and Unique Gauge Fixing (`α|_E = 0`) -/

/-- Evaluating `d^1_CE (weightNegOne1Cochain G g)` on an edge `(v_u, v_v)` recovers `-g e w`. -/
theorem d1NegOne_on_edge (g : Edge G → Fin n → K) (e : Edge G) (w : Fin n) :
    (d1CE (weightNegOne1Cochain G g)
      (GraphLieAlg.vertBasis e.u) (GraphLieAlg.vertBasis e.v)).vert w = -(g e w) := by
  unfold d1CE
  rw [GraphLieAlg.bracket_vertBasis_edge]
  simp only [GraphLieAlg.sub_vert, GraphLieAlg.add_vert, GraphLieAlg.bracket_vert,
    weightNegOne1Cochain, GraphLieAlg.edgeBasis, CommField.add_zero]
  have hsum : edgeSum (fun ed => g ed w * (if e = ed then (1 : K) else 0)) = g e w := by
    have hc : ∀ ed : Edge G, g ed w * (if e = ed then (1 : K) else 0) =
        if ed = e then g ed w else 0 := by
      intro ed
      by_cases h : ed = e
      · subst h; simp only [↓reduceIte, CommField.mul_one]
      · have h' : e ≠ ed := fun heq => h heq.symm
        simp only [h, h', ↓reduceIte, CommField.mul_zero]
    rw [edgeSum_congr hc, edgeSum_ite_eq]
  rw [hsum, CommField.zero_sub]

/-- **Theorem (Universal Injectivity of `d^1_{-1}`):**
Over an arbitrary field `K`, `d^1_CE (weightNegOne1Cochain G g) = 0` implies `g = 0`. -/
theorem d1NegOne_injective (g : Edge G → Fin n → K)
    (h : ∀ x y : GraphLieAlg G K, d1CE (weightNegOne1Cochain G g) x y = 0) :
    g = fun _ _ => 0 := by
  funext e w
  have hev := congrArg (fun z : GraphLieAlg G K => z.vert w)
    (h (GraphLieAlg.vertBasis e.u) (GraphLieAlg.vertBasis e.v))
  rw [d1NegOne_on_edge G g e w] at hev
  change -(g e w) = 0 at hev
  have := congrArg Neg.neg hev
  rw [CommField.neg_neg, CommField.neg_zero] at this
  exact this

/-- Coboundary-adjusted `(α', β')` representing `φ + d^1_{-1}(g)` in coordinate form. -/
def gaugeShiftAlpha (α : Fin n → Fin n → Fin n → K) (g : Edge G → Fin n → K) :
    Fin n → Fin n → Fin n → K :=
  fun u v w =>
    if h : u < v ∧ G.adj u v then α u v w - g ⟨(u, v), h⟩ w else α u v w

def gaugeShiftBeta (β : Fin n → Edge G → Edge G → K) (g : Edge G → Fin n → K) :
    Fin n → Edge G → Edge G → K :=
  fun a ed f =>
    β a ed f + (kronecker a f.u * g ed f.v - kronecker a f.v * g ed f.u)

/-- Gauge-fixing `g e w := α e.u e.v w` zeroes out `α` on all edges `e ∈ Edge G`. -/
theorem gaugeShiftAlpha_vanishes_on_edges (α : Fin n → Fin n → Fin n → K) :
    ∀ e : Edge G, ∀ w : Fin n,
      gaugeShiftAlpha G α (fun ed w' => α ed.u ed.v w') e.u e.v w = 0 := by
  intro e w
  unfold gaugeShiftAlpha
  have h : e.u < e.v ∧ G.adj e.u e.v := ⟨e.lt, e.adj⟩
  rw [dite_eq_left h]
  exact CommField.sub_self _

/-- Gauge-fixing leaves `α` unchanged on every non-edge `{u, v} ∉ E`. -/
theorem gaugeShiftAlpha_unchanged_on_nonEdges (α : Fin n → Fin n → Fin n → K)
    (g : Edge G → Fin n → K) {u v : Fin n} (hnuv : ¬ G.adj u v) (w : Fin n) :
    gaugeShiftAlpha G α g u v w = α u v w := by
  unfold gaugeShiftAlpha
  have h : ¬ (u < v ∧ G.adj u v) := fun ⟨_, hadj⟩ => hnuv hadj
  exact dite_eq_right h

/-- Exact cochain identity: `weightNegOne2Cochain G (gaugeShiftAlpha G α g) (gaugeShiftBeta G β g)`
equals `weightNegOne2Cochain G α β + d^1_CE (weightNegOne1Cochain G g)` for ALL `x, y ∈ n_G`. -/
theorem weightNegOne_gauge_shift_eq (α : Fin n → Fin n → Fin n → K)
    (β : Fin n → Edge G → Edge G → K) (g : Edge G → Fin n → K)
    (x y : GraphLieAlg G K) :
    (weightNegOne2Cochain G (gaugeShiftAlpha G α g) (gaugeShiftBeta G β g)).toFun x y =
      (weightNegOne2Cochain G α β).toFun x y + d1CE (weightNegOne1Cochain G g) x y := by
  ext w
  · -- Vertex coordinate `w`:
    simp only [weightNegOne2Cochain, GraphLieAlg.add_vert, d1CE, GraphLieAlg.sub_vert,
      GraphLieAlg.bracket_vert, CommField.add_zero, CommField.zero_sub,
      weightNegOne1Cochain, GraphLieAlg.bracket_edge]
    -- Expand `gaugeShiftAlpha` difference as `- edgeSum (fun e => g e w * (x.v e.u * y.v e.v - x.v e.v * y.v e.u))`
    have hsplit : ∀ u v : Fin n,
        (if u < v then (x.vert u * y.vert v - x.vert v * y.vert u) * gaugeShiftAlpha G α g u v w else 0) =
        (if u < v then (x.vert u * y.vert v - x.vert v * y.vert u) * α u v w else 0) +
        -(if h : u < v ∧ G.adj u v then
            g ⟨(u, v), h⟩ w * (x.vert u * y.vert v - x.vert v * y.vert u) else 0) := by
      intro u v
      unfold gaugeShiftAlpha
      by_cases hlt : u < v
      · by_cases hadj : G.adj u v
        · have h : u < v ∧ G.adj u v := ⟨hlt, hadj⟩
          rw [dite_eq_left h, dite_eq_left h]
          simp only [hlt, ↓reduceIte]
          rw [CommField.sub_eq_add_neg (α u v w), CommField.left_distrib, CommField.mul_neg]
          congr 1; congr 1
          exact CommField.mul_comm _ _
        · have h : ¬ (u < v ∧ G.adj u v) := fun ⟨_, ha⟩ => hadj ha
          rw [dite_eq_right h, dite_eq_right h]
          simp only [hlt, ↓reduceIte, CommField.neg_zero, CommField.add_zero]
      · have h : ¬ (u < v ∧ G.adj u v) := fun ⟨hl, _⟩ => hlt hl
        rw [dite_eq_right h, dite_eq_right h]
        simp only [hlt, ↓reduceIte, CommField.neg_zero, CommField.add_zero]
    have hrow : ∀ u : Fin n,
        (finSum fun v : Fin n =>
          if u < v then (x.vert u * y.vert v - x.vert v * y.vert u) * gaugeShiftAlpha G α g u v w else 0) =
        (finSum fun v : Fin n =>
          if u < v then (x.vert u * y.vert v - x.vert v * y.vert u) * α u v w else 0) +
        -(finSum fun v : Fin n =>
          if h : u < v ∧ G.adj u v then
            g ⟨(u, v), h⟩ w * (x.vert u * y.vert v - x.vert v * y.vert u) else 0) := by
      intro u
      rw [finSum_congr (hsplit u), finSum_add, finSum_neg]
    rw [finSum_congr hrow, finSum_add, finSum_neg]
    rfl
  · -- Edge coordinate `f` (named `w`):
    simp only [weightNegOne2Cochain, GraphLieAlg.add_edge, d1CE, GraphLieAlg.sub_edge,
      GraphLieAlg.bracket_edge, weightNegOne1Cochain, CommField.sub_zero]
    have hsplit : ∀ ed : Edge G,
        (finSum fun u : Fin n =>
          (x.vert u * y.edge ed - y.vert u * x.edge ed) * gaugeShiftBeta G β g u ed w) =
        (finSum fun u : Fin n =>
          (x.vert u * y.edge ed - y.vert u * x.edge ed) * β u ed w) +
        ((g ed w.u * x.edge ed) * y.vert w.v - (g ed w.v * x.edge ed) * y.vert w.u) +
        (x.vert w.u * (g ed w.v * y.edge ed) - x.vert w.v * (g ed w.u * y.edge ed)) := by
      intro ed
      have hterm : ∀ u : Fin n,
          (x.vert u * y.edge ed - y.vert u * x.edge ed) * gaugeShiftBeta G β g u ed w =
          (x.vert u * y.edge ed - y.vert u * x.edge ed) * β u ed w +
          (kronecker u w.u * ((x.vert u * y.edge ed - y.vert u * x.edge ed) * g ed w.v) +
           -(kronecker u w.v * ((x.vert u * y.edge ed - y.vert u * x.edge ed) * g ed w.u))) := by
        intro u
        unfold gaugeShiftBeta
        rw [CommField.left_distrib]
        congr 1
        rw [CommField.sub_eq_add_neg (kronecker u w.u * g ed w.v), CommField.left_distrib,
            CommField.mul_neg]
        congr 1
        · rw [← CommField.mul_assoc, CommField.mul_comm _ (kronecker u w.u), CommField.mul_assoc]
        · congr 1
          rw [← CommField.mul_assoc, CommField.mul_comm _ (kronecker u w.v), CommField.mul_assoc]
      rw [finSum_congr hterm, finSum_add, finSum_add, finSum_neg,
          finSum_kronecker_mul w.u, finSum_kronecker_mul w.v]
      rw [CommField.add_assoc]
      congr 1
      have h1 : (x.vert w.u * y.edge ed - y.vert w.u * x.edge ed) * g ed w.v =
          x.vert w.u * (g ed w.v * y.edge ed) + -((g ed w.v * x.edge ed) * y.vert w.u) := by
        rw [CommField.sub_eq_add_neg, CommField.right_distrib, CommField.neg_mul]
        congr 1
        · rw [CommField.mul_assoc, CommField.mul_comm (y.edge ed)]
        · congr 1
          rw [CommField.mul_comm (y.vert w.u * x.edge ed), ← CommField.mul_assoc,
              CommField.mul_comm (g ed w.v) (y.vert w.u), CommField.mul_assoc,
              CommField.mul_comm (y.vert w.u)]
      have h2 : -((x.vert w.v * y.edge ed - y.vert w.v * x.edge ed) * g ed w.u) =
          (g ed w.u * x.edge ed) * y.vert w.v + -(x.vert w.v * (g ed w.u * y.edge ed)) := by
        rw [CommField.sub_eq_add_neg, CommField.right_distrib, CommField.neg_mul,
            CommField.neg_add, CommField.neg_neg, CommField.add_comm]
        congr 1
        · rw [CommField.mul_comm (y.vert w.v * x.edge ed), ← CommField.mul_assoc,
              CommField.mul_comm (g ed w.u) (y.vert w.v), CommField.mul_assoc,
              CommField.mul_comm (y.vert w.v)]
        · congr 1
          rw [CommField.mul_assoc, CommField.mul_comm (y.edge ed)]
      rw [h1, h2, CommField.sub_eq_add_neg, CommField.sub_eq_add_neg]
      have h4 : ∀ p q r s : K, (p + q) + (r + s) = (r + q) + (p + s) := by
        intro p q r s
        rw [CommField.add_comm p q, CommField.add_add_add_comm,
            CommField.add_comm q r, CommField.add_comm p s, CommField.add_comm s p]
      exact h4 _ _ _ _
    rw [edgeSum_congr hsplit, edgeSum_add, edgeSum_add]
    rw [CommField.add_assoc]
    congr 1
    congr 1
    · rw [CommField.sub_eq_add_neg, ← edgeSum_mul_right, ← edgeSum_mul_right,
          ← edgeSum_neg, ← edgeSum_add]
      apply edgeSum_congr; intro ed
      exact CommField.sub_eq_add_neg _ _
    · rw [CommField.sub_eq_add_neg, ← edgeSum_mul_left, ← edgeSum_mul_left,
          ← edgeSum_neg, ← edgeSum_add]
      apply edgeSum_congr; intro ed
      exact CommField.sub_eq_add_neg _ _

/-! ### 2. Exact Weight-`-1` Cocycle Condition and Full `IsLie2CocycleCF` Equivalence -/

/-- Skew-extended `α` for arbitrary vertex pairs `(u, v)`. -/
def αExt (α : Fin n → Fin n → Fin n → K) (u v w : Fin n) : K :=
  if u < v then α u v w else if v < u then -(α v u w) else 0

theorem αExt_self (α : Fin n → Fin n → Fin n → K) (u w : Fin n) :
    αExt α u u w = 0 := by
  unfold αExt
  have h : ¬ (u < u) := Nat.lt_irrefl _
  simp only [h, ↓reduceIte]

theorem αExt_antisymm (α : Fin n → Fin n → Fin n → K) (u v w : Fin n) :
    αExt α v u w = -(αExt α u v w) := by
  unfold αExt
  by_cases hlt : u < v
  · have hgt : ¬ (v < u) := Nat.not_lt.mpr (Nat.le_of_lt hlt)
    simp only [hlt, hgt, ↓reduceIte]
  · by_cases hgt : v < u
    · simp only [hlt, hgt, ↓reduceIte, CommField.neg_neg]
    · simp only [hlt, hgt, ↓reduceIte, CommField.neg_zero]

/-- Bracket-contracted `β` on an arbitrary vertex pair `(u, v)`. -/
def βBracket (β : Fin n → Edge G → Edge G → K) (x u v : Fin n) (f : Edge G) : K :=
  if h : u < v ∧ G.adj u v then β x ⟨(u, v), h⟩ f
  else if h' : v < u ∧ G.adj v u then -(β x ⟨(v, u), h'⟩ f)
  else 0

/-- `[v_u, αExt(v_v, v_w)]_f` in explicit edge-`f` coordinates. -/
def bracketAlpha (α : Fin n → Fin n → Fin n → K) (u v w : Fin n) (f : Edge G) : K :=
  kronecker u f.u * αExt α v w f.v - kronecker u f.v * αExt α v w f.u

/-- Weight-`-1` CE 2-cocycle equation on all vertex triples `(a, b, c)` and target edges `f`. -/
def WeightNegOneCocycleEq (α : Fin n → Fin n → Fin n → K)
    (β : Fin n → Edge G → Edge G → K) : Prop :=
  ∀ a b c : Fin n, ∀ f : Edge G,
    bracketAlpha G α a b c f - bracketAlpha G α b a c f + bracketAlpha G α c a b f +
      βBracket G β c a b f - βBracket G β b a c f + βBracket G β a b c f = 0

/-- Evaluating `d2CE` of `weightNegOne2Cochain G α β` on `(vertBasis a, vertBasis b, vertBasis c)`
produces `WeightNegOneCocycleEq` identically on every edge coordinate `f` (and `0` on vertices). -/
theorem d2CE_weightNegOne_vertBasis (α : Fin n → Fin n → Fin n → K)
    (β : Fin n → Edge G → Edge G → K) (a b c : Fin n) (f : Edge G) :
    (d2CE (weightNegOne2Cochain G α β)
      (GraphLieAlg.vertBasis a)
      (GraphLieAlg.vertBasis b)
      (GraphLieAlg.vertBasis c)).edge f =
    bracketAlpha G α a b c f - bracketAlpha G α b a c f + bracketAlpha G α c a b f +
      βBracket G β c a b f - βBracket G β b a c f + βBracket G β a b c f := by
  have hskew := isAltBilinCF_skew (weightNegOne2Cochain_isAlt G α β)
  have hφ_vv : ∀ u v : Fin n,
      (weightNegOne2Cochain G α β).toFun (GraphLieAlg.vertBasis u) (GraphLieAlg.vertBasis v) =
        ⟨fun w => αExt α u v w, fun _ => 0⟩ := by
    intro u v
    by_cases hlt : u < v
    · rw [weightNegOne2Cochain_vertBasis_lt G α β hlt]
      ext w
      · simp only [αExt, hlt, ↓reduceIte]
      · rfl
    · by_cases hgt : v < u
      · rw [hskew, weightNegOne2Cochain_vertBasis_lt G α β hgt]
        ext w
        · simp only [GraphLieAlg.neg_vert, αExt, hlt, hgt, ↓reduceIte]
        · exact CommField.neg_zero
      · have heq : u = v := Fin.ext (Nat.le_antisymm (Nat.le_of_not_lt hgt) (Nat.le_of_not_lt hlt))
        subst heq
        rw [weightNegOne2Cochain_isAlt G α β]
        ext w
        · exact (αExt_self α u w).symm
        · rfl
  have hbr_φ : ∀ u v w : Fin n,
      (GraphLieAlg.bracket (GraphLieAlg.vertBasis u)
        ((weightNegOne2Cochain G α β).toFun (GraphLieAlg.vertBasis v) (GraphLieAlg.vertBasis w))).edge f =
      bracketAlpha G α u v w f := by
    intro u v w
    rw [hφ_vv v w]
    rfl
  have hbr_φ_rev : ∀ u v w : Fin n,
      (GraphLieAlg.bracket
        ((weightNegOne2Cochain G α β).toFun (GraphLieAlg.vertBasis v) (GraphLieAlg.vertBasis w))
        (GraphLieAlg.vertBasis u)).edge f =
      -(bracketAlpha G α u v w f) := by
    intro u v w
    rw [GraphLieAlg.bracket_antisymm, GraphLieAlg.neg_edge, hbr_φ]
  have hφ_br_right : ∀ x u v : Fin n,
      ((weightNegOne2Cochain G α β).toFun (GraphLieAlg.vertBasis x)
        (GraphLieAlg.bracket (GraphLieAlg.vertBasis u) (GraphLieAlg.vertBasis v))).edge f =
      βBracket G β x u v f := by
    intro x u v
    unfold βBracket
    by_cases h1 : u < v ∧ G.adj u v
    · rw [GraphLieAlg.bracket_vertBasis_of_lt_adj h1.1 h1.2,
          weightNegOne2Cochain_vertBasis_edgeBasis, dite_eq_left h1]
    · by_cases h2 : v < u ∧ G.adj v u
      · rw [GraphLieAlg.bracket_antisymm, GraphLieAlg.bracket_vertBasis_of_lt_adj h2.1 h2.2,
            (weightNegOne2Cochain G α β).map_neg_right,
            weightNegOne2Cochain_vertBasis_edgeBasis, dite_eq_right h1, dite_eq_left h2]
        rfl
      · have hnot : ¬ G.adj u v := by
          intro hadj
          rcases SimpleGraph.fin_lt_or_gt (G.ne_of_adj hadj) with hlt | hgt
          · exact h1 ⟨hlt, hadj⟩
          · exact h2 ⟨hgt, G.symm hadj⟩
        rw [GraphLieAlg.bracket_vertBasis_of_not_adj hnot,
            (weightNegOne2Cochain G α β).map_zero_right, dite_eq_right h1, dite_eq_right h2]
        rfl
  have hφ_br_left : ∀ x u v : Fin n,
      ((weightNegOne2Cochain G α β).toFun
        (GraphLieAlg.bracket (GraphLieAlg.vertBasis u) (GraphLieAlg.vertBasis v))
        (GraphLieAlg.vertBasis x)).edge f =
      -(βBracket G β x u v f) := by
    intro x u v
    rw [hskew, GraphLieAlg.neg_edge, hφ_br_right]
  unfold d2CE
  simp only [GraphLieAlg.add_edge, GraphLieAlg.sub_edge,
    hbr_φ, hbr_φ_rev, hφ_br_right, hφ_br_left]
  simp only [CommField.sub_eq_add_neg, CommField.neg_neg]
  -- Reorder the 6 summands via commutativity & associativity!
  have h6 : ∀ p q r x y z : K,
      (p + -q + r) + (z + -y + x) = p + -q + r + x + -y + z := by
    intro p q r x y z
    rw [CommField.add_assoc (p + -q + r), CommField.add_assoc (p + -q + r)]
    congr 1
    rw [CommField.add_comm z (-y), CommField.add_assoc (-y), CommField.add_comm z x,
        ← CommField.add_assoc (-y), CommField.add_comm (-y) x, CommField.add_assoc x]
  exact h6 _ _ _ _ _ _

/-- Trilinearity helper: `d2CE (weightNegOne2Cochain G α β)` vanishes whenever any argument is
an edge basis vector `edgeBasis e`, and its vertex component is always `0`. -/
theorem weightNegOne_isLie2Cocycle_iff (α : Fin n → Fin n → Fin n → K)
    (β : Fin n → Edge G → Edge G → K) :
    IsLie2CocycleCF G (weightNegOne2Cochain G α β) ↔ WeightNegOneCocycleEq G α β := by
  let φ := weightNegOne2Cochain G α β
  have hskew := isAltBilinCF_skew (weightNegOne2Cochain_isAlt G α β)
  -- Vertex component of `d2CE φ x y z` is always `0` (brackets land in E_K, φ(·, E_K) lands in E_K).
  have hd2_vert : ∀ x y z : GraphLieAlg G K, ∀ w : Fin n, (d2CE φ x y z).vert w = 0 := by
    intro x y z w
    have hφ_e_v : ∀ a b : GraphLieAlg G K, (φ.toFun a b).vert w = 0 ∨ True := fun _ _ => Or.inr trivial
    have hφ_br_v : ∀ a b c : GraphLieAlg G K,
        (φ.toFun a (GraphLieAlg.bracket b c)).vert w = 0 := by
      intro a b c
      simp only [φ, weightNegOne2Cochain, GraphLieAlg.bracket_vert]
      rw [finSum_congr (g := fun _ => 0) fun u => by
        rw [finSum_congr (g := fun _ => 0) fun v => by
          split
          · rw [CommField.mul_zero, CommField.mul_zero, CommField.sub_zero, CommField.zero_mul]
          · rfl]
        exact finSum_zero]
      exact finSum_zero
    have hφ_br_l : ∀ a b c : GraphLieAlg G K,
        (φ.toFun (GraphLieAlg.bracket a b) c).vert w = 0 := by
      intro a b c
      rw [hskew, GraphLieAlg.neg_vert, hφ_br_v, CommField.neg_zero]
    unfold d2CE
    simp only [GraphLieAlg.add_vert, GraphLieAlg.sub_vert, GraphLieAlg.bracket_vert,
      hφ_br_v, hφ_br_l, CommField.add_zero, CommField.sub_zero]
  constructor
  · intro ⟨_, hc⟩ a b c f
    have h0 := congrArg (fun z : GraphLieAlg G K => z.edge f)
      (hc (GraphLieAlg.vertBasis a) (GraphLieAlg.vertBasis b) (GraphLieAlg.vertBasis c))
    rw [d2CE_weightNegOne_vertBasis] at h0
    exact h0
  · intro hcoc
    refine ⟨weightNegOne2Cochain_isAlt G α β, ?_⟩
    -- Prove `d2CE φ x y z = 0` for all `x, y, z` by expanding in the vertex + edge basis!
    have hd2_edge_arg : ∀ x y : GraphLieAlg G K, ∀ e : Edge G,
        d2CE φ x y (GraphLieAlg.edgeBasis e) = 0 ∧
        d2CE φ x (GraphLieAlg.edgeBasis e) y = 0 ∧
        d2CE φ (GraphLieAlg.edgeBasis e) x y = 0 := by
      -- For any `a`, `(φ.toFun a (edgeBasis e)).vert = 0` and `(φ.toFun (edgeBasis e) a).vert = 0`
      have hφ_re : ∀ a : GraphLieAlg G K, ∀ e : Edge G, ∀ w : Fin n,
          (φ.toFun a (GraphLieAlg.edgeBasis e)).vert w = 0 := by
        intro a e w
        simp only [φ, weightNegOne2Cochain, GraphLieAlg.edgeBasis]
        rw [finSum_congr (g := fun _ => 0) fun u => by
          rw [finSum_congr (g := fun _ => 0) fun v => by
            split
            · rw [CommField.mul_zero, CommField.mul_zero, CommField.sub_zero, CommField.zero_mul]
            · rfl]
          exact finSum_zero]
        exact finSum_zero
      have hφ_le : ∀ a : GraphLieAlg G K, ∀ e : Edge G, ∀ w : Fin n,
          (φ.toFun (GraphLieAlg.edgeBasis e) a).vert w = 0 := by
        intro a e w
        rw [hskew, GraphLieAlg.neg_vert, hφ_re, CommField.neg_zero]
      have hbr_zero_v : ∀ a b : GraphLieAlg G K, (∀ w, a.vert w = 0) →
          GraphLieAlg.bracket a b = 0 := by
        intro a b ha; ext w
        · rfl
        · simp only [GraphLieAlg.bracket_edge, GraphLieAlg.zero_edge, ha,
            CommField.zero_mul, CommField.sub_zero]
      have hbr_zero_vr : ∀ a b : GraphLieAlg G K, (∀ w, b.vert w = 0) →
          GraphLieAlg.bracket a b = 0 := by
        intro a b hb; rw [GraphLieAlg.bracket_antisymm, hbr_zero_v b a hb, GraphLieAlg.neg_zero]
      have hφ_br_e : ∀ a b : GraphLieAlg G K, ∀ e : Edge G,
          φ.toFun (GraphLieAlg.bracket a b) (GraphLieAlg.edgeBasis e) = 0 := by
        intro a b e
        ext w
        · exact hφ_re _ e w
        · simp only [φ, weightNegOne2Cochain, GraphLieAlg.bracket_vert, GraphLieAlg.edgeBasis,
            GraphLieAlg.zero_edge]
          rw [edgeSum_congr (g := fun _ => 0) fun ed => by
            rw [finSum_congr (g := fun _ => 0) fun u => by
              simp only [CommField.zero_mul, CommField.sub_zero]]
            exact finSum_zero]
          exact edgeSum_zero
      have hφ_e_br : ∀ a b : GraphLieAlg G K, ∀ e : Edge G,
          φ.toFun (GraphLieAlg.edgeBasis e) (GraphLieAlg.bracket a b) = 0 := by
        intro a b e; rw [hskew, hφ_br_e, GraphLieAlg.neg_zero]
      intro x y e
      have hev : ∀ w, (GraphLieAlg.edgeBasis e : GraphLieAlg G K).vert w = 0 := fun _ => rfl
      refine ⟨?_, ?_, ?_⟩
      · unfold d2CE
        rw [hbr_zero_vr x _ (hφ_re y e), hbr_zero_v _ y (hφ_re x e),
            hbr_zero_vr _ _ hev, hbr_zero_vr y _ hev, hbr_zero_vr x _ hev,
            φ.map_zero_right, φ.map_zero_left, hφ_br_e x y e,
            GraphLieAlg.add_zero, GraphLieAlg.sub_self, GraphLieAlg.add_zero]
      · unfold d2CE
        rw [hbr_zero_vr x _ (hφ_le y e), hbr_zero_vr _ _ hev, hbr_zero_v _ y (hφ_re x e),
            hbr_zero_v _ y hev, hbr_zero_vr x _ hev,
            φ.map_zero_right, φ.map_zero_left, hφ_br_e x y e,
            GraphLieAlg.add_zero, GraphLieAlg.sub_self, GraphLieAlg.add_zero]
      · unfold d2CE
        rw [hbr_zero_v _ _ hev, hbr_zero_v _ x (hφ_le y e), hbr_zero_v _ y (hφ_le x e),
            hbr_zero_v _ y hev, hbr_zero_v _ x hev,
            hφ_e_br x y e, φ.map_zero_left, φ.map_zero_left,
            GraphLieAlg.add_zero, GraphLieAlg.sub_self, GraphLieAlg.add_zero]
    -- Multilinearity of `d2CE φ`
    have h6add : ∀ a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ e₁ e₂ f₁ f₂ : K,
        (((a₁ + a₂) + (b₁ + b₂) - (c₁ + c₂)) + ((d₁ + d₂) + (e₁ + e₂) - (f₁ + f₂))) =
        ((a₁ + b₁ - c₁) + (d₁ + e₁ - f₁)) + ((a₂ + b₂ - c₂) + (d₂ + e₂ - f₂)) := by
      intro a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ e₁ e₂ f₁ f₂
      have h3 : ∀ x₁ x₂ y₁ y₂ z₁ z₂ : K,
          ((x₁ + x₂) + (y₁ + y₂) - (z₁ + z₂)) = (x₁ + y₁ - z₁) + (x₂ + y₂ - z₂) := by
        intro x₁ x₂ y₁ y₂ z₁ z₂
        simp only [CommField.sub_eq_add_neg, CommField.neg_add]
        rw [CommField.add_add_add_comm x₁ x₂ y₁ y₂, CommField.add_add_add_comm (x₁ + y₁) (x₂ + y₂) (-z₁) (-z₂)]
      rw [h3 a₁ a₂ b₁ b₂ c₁ c₂, h3 d₁ d₂ e₁ e₂ f₁ f₂, CommField.add_add_add_comm]
    have h6smul : ∀ c a b d e f g : K,
        ((c * a + c * b - c * d) + (c * e + c * f - c * g)) = c * ((a + b - d) + (e + f - g)) := by
      intro c a b d e f g
      simp only [CommField.sub_eq_add_neg, CommField.left_distrib, CommField.mul_neg]
    have hd2_add1 : ∀ x₁ x₂ y z, d2CE φ (x₁ + x₂) y z = d2CE φ x₁ y z + d2CE φ x₂ y z := by
      intro x₁ x₂ y z; unfold d2CE
      rw [GraphLieAlg.bracket_add_left, φ.map_add_left, φ.map_add_left,
          GraphLieAlg.bracket_add_left, GraphLieAlg.bracket_add_left,
          φ.map_add_left, GraphLieAlg.bracket_add_left, GraphLieAlg.bracket_add_left,
          φ.map_add_left, φ.map_add_left]
      ext w
      · exact h6add _ _ _ _ _ _ _ _ _ _ _ _
      · exact h6add _ _ _ _ _ _ _ _ _ _ _ _
    have hd2_add2 : ∀ x y₁ y₂ z, d2CE φ x (y₁ + y₂) z = d2CE φ x y₁ z + d2CE φ x y₂ z := by
      intro x y₁ y₂ z; unfold d2CE
      rw [φ.map_add_left, GraphLieAlg.bracket_add_right, GraphLieAlg.bracket_add_right,
          φ.map_add_right, GraphLieAlg.bracket_add_left,
          GraphLieAlg.bracket_add_left, φ.map_add_right, φ.map_add_right,
          GraphLieAlg.bracket_add_right, φ.map_add_left]
      ext w
      · exact h6add _ _ _ _ _ _ _ _ _ _ _ _
      · exact h6add _ _ _ _ _ _ _ _ _ _ _ _
    have hd2_add3 : ∀ x y z₁ z₂, d2CE φ x y (z₁ + z₂) = d2CE φ x y z₁ + d2CE φ x y z₂ := by
      intro x y z₁ z₂; unfold d2CE
      rw [φ.map_add_right, GraphLieAlg.bracket_add_right, φ.map_add_right,
          GraphLieAlg.bracket_add_left, GraphLieAlg.bracket_add_right,
          GraphLieAlg.bracket_add_right, φ.map_add_right, GraphLieAlg.bracket_add_right,
          φ.map_add_left, φ.map_add_right]
      ext w
      · exact h6add _ _ _ _ _ _ _ _ _ _ _ _
      · exact h6add _ _ _ _ _ _ _ _ _ _ _ _
    have hd2_smul1 : ∀ c x y z, d2CE φ (GraphLieAlg.smul c x) y z = GraphLieAlg.smul c (d2CE φ x y z) := by
      intro c x y z; unfold d2CE
      rw [GraphLieAlg.bracket_smul_left, φ.map_smul_left, φ.map_smul_left,
          GraphLieAlg.bracket_smul_left, GraphLieAlg.bracket_smul_left,
          φ.map_smul_left, GraphLieAlg.bracket_smul_left, GraphLieAlg.bracket_smul_left,
          φ.map_smul_left, φ.map_smul_left]
      ext w
      · exact h6smul _ _ _ _ _ _ _
      · exact h6smul _ _ _ _ _ _ _
    have hd2_smul2 : ∀ c x y z, d2CE φ x (GraphLieAlg.smul c y) z = GraphLieAlg.smul c (d2CE φ x y z) := by
      intro c x y z; unfold d2CE
      rw [φ.map_smul_left, GraphLieAlg.bracket_smul_right, GraphLieAlg.bracket_smul_right,
          φ.map_smul_right, GraphLieAlg.bracket_smul_left,
          GraphLieAlg.bracket_smul_left, φ.map_smul_right, φ.map_smul_right,
          GraphLieAlg.bracket_smul_right, φ.map_smul_left]
      ext w
      · exact h6smul _ _ _ _ _ _ _
      · exact h6smul _ _ _ _ _ _ _
    have hd2_smul3 : ∀ c x y z, d2CE φ x y (GraphLieAlg.smul c z) = GraphLieAlg.smul c (d2CE φ x y z) := by
      intro c x y z; unfold d2CE
      rw [φ.map_smul_right, GraphLieAlg.bracket_smul_right, φ.map_smul_right,
          GraphLieAlg.bracket_smul_left, GraphLieAlg.bracket_smul_right,
          GraphLieAlg.bracket_smul_right, φ.map_smul_right, GraphLieAlg.bracket_smul_right,
          φ.map_smul_left, φ.map_smul_right]
      ext w
      · exact h6smul _ _ _ _ _ _ _
      · exact h6smul _ _ _ _ _ _ _
    have hd2_zero1 : ∀ y z, d2CE φ 0 y z = 0 := by
      intro y z; have := hd2_smul1 0 0 y z; rw [GraphLieAlg.zero_smul, GraphLieAlg.zero_smul] at this; exact this
    have hd2_zero2 : ∀ x z, d2CE φ x 0 z = 0 := by
      intro x z; have := hd2_smul2 0 x 0 z; rw [GraphLieAlg.zero_smul, GraphLieAlg.zero_smul] at this; exact this
    have hd2_zero3 : ∀ x y, d2CE φ x y 0 = 0 := by
      intro x y; have := hd2_smul3 0 x y 0; rw [GraphLieAlg.zero_smul, GraphLieAlg.zero_smul] at this; exact this
    -- Sum helpers for `finSumVec` and `edgeSumVec`
    have hd2_fin1 : ∀ {m : Nat} (f : Fin m → GraphLieAlg G K) (y z : GraphLieAlg G K),
        (∀ i, d2CE φ (f i) y z = 0) → d2CE φ (finSumVec f) y z = 0 := by
      intro m; induction m with
      | zero => intro _ y z _; exact hd2_zero1 y z
      | succ m' ih =>
        intro f y z h
        simp only [finSumVec]
        rw [hd2_add1, h 0, ih (fun i => f i.succ) y z (fun i => h i.succ), GraphLieAlg.add_zero]
    have hd2_fin2 : ∀ {m : Nat} (x : GraphLieAlg G K) (f : Fin m → GraphLieAlg G K) (z : GraphLieAlg G K),
        (∀ i, d2CE φ x (f i) z = 0) → d2CE φ x (finSumVec f) z = 0 := by
      intro m; induction m with
      | zero => intro x _ z _; exact hd2_zero2 x z
      | succ m' ih =>
        intro x f z h
        simp only [finSumVec]
        rw [hd2_add2, h 0, ih x (fun i => f i.succ) z (fun i => h i.succ), GraphLieAlg.add_zero]
    have hd2_fin3 : ∀ {m : Nat} (x y : GraphLieAlg G K) (f : Fin m → GraphLieAlg G K),
        (∀ i, d2CE φ x y (f i) = 0) → d2CE φ x y (finSumVec f) = 0 := by
      intro m; induction m with
      | zero => intro x y _ _; exact hd2_zero3 x y
      | succ m' ih =>
        intro x y f h
        simp only [finSumVec]
        rw [hd2_add3, h 0, ih x y (fun i => f i.succ) (fun i => h i.succ), GraphLieAlg.add_zero]
    have hd2_edge1 : ∀ (f : Edge G → GraphLieAlg G K) (y z : GraphLieAlg G K),
        (∀ e, d2CE φ (f e) y z = 0) → d2CE φ (edgeSumVec f) y z = 0 := by
      intro f y z h; unfold edgeSumVec
      apply hd2_fin1; intro i; apply hd2_fin1; intro j
      split
      · exact h _
      · exact hd2_zero1 y z
    have hd2_edge2 : ∀ (x : GraphLieAlg G K) (f : Edge G → GraphLieAlg G K) (z : GraphLieAlg G K),
        (∀ e, d2CE φ x (f e) z = 0) → d2CE φ x (edgeSumVec f) z = 0 := by
      intro x f z h; unfold edgeSumVec
      apply hd2_fin2; intro i; apply hd2_fin2; intro j
      split
      · exact h _
      · exact hd2_zero2 x z
    have hd2_edge3 : ∀ (x y : GraphLieAlg G K) (f : Edge G → GraphLieAlg G K),
        (∀ e, d2CE φ x y (f e) = 0) → d2CE φ x y (edgeSumVec f) = 0 := by
      intro x y f h; unfold edgeSumVec
      apply hd2_fin3; intro i; apply hd2_fin3; intro j
      split
      · exact h _
      · exact hd2_zero3 x y
    -- Vertex-basis triple vanishes by `hcoc`
    have hd2_vvv : ∀ a b c : Fin n,
        d2CE φ (GraphLieAlg.vertBasis a) (GraphLieAlg.vertBasis b) (GraphLieAlg.vertBasis c) = 0 := by
      intro a b c; ext w
      · exact hd2_vert _ _ _ w
      · rw [d2CE_weightNegOne_vertBasis]; exact hcoc a b c w
    -- Expand `x`, `y`, `z` via `basis_decomp`
    intro x y z
    rw [GraphLieAlg.basis_decomp x, hd2_add1]
    have hx_e : d2CE φ (edgeSumVec fun e => GraphLieAlg.smul (x.edge e) (GraphLieAlg.edgeBasis e)) y z = 0 :=
      hd2_edge1 _ y z fun e => by rw [hd2_smul1, (hd2_edge_arg y z e).2.2, GraphLieAlg.smul_zero]
    rw [hx_e, GraphLieAlg.add_zero]
    apply hd2_fin1; intro a
    rw [hd2_smul1]; suffices d2CE φ (GraphLieAlg.vertBasis a) y z = 0 by rw [this, GraphLieAlg.smul_zero]
    rw [GraphLieAlg.basis_decomp y, hd2_add2]
    have hy_e : d2CE φ (GraphLieAlg.vertBasis a)
        (edgeSumVec fun e => GraphLieAlg.smul (y.edge e) (GraphLieAlg.edgeBasis e)) z = 0 :=
      hd2_edge2 _ _ z fun e => by rw [hd2_smul2, (hd2_edge_arg _ z e).2.1, GraphLieAlg.smul_zero]
    rw [hy_e, GraphLieAlg.add_zero]
    apply hd2_fin2; intro b
    rw [hd2_smul2]; suffices d2CE φ (GraphLieAlg.vertBasis a) (GraphLieAlg.vertBasis b) z = 0 by
      rw [this, GraphLieAlg.smul_zero]
    rw [GraphLieAlg.basis_decomp z, hd2_add3]
    have hz_e : d2CE φ (GraphLieAlg.vertBasis a) (GraphLieAlg.vertBasis b)
        (edgeSumVec fun e => GraphLieAlg.smul (z.edge e) (GraphLieAlg.edgeBasis e)) = 0 :=
      hd2_edge3 _ _ _ fun e => by rw [hd2_smul3, (hd2_edge_arg _ _ e).1, GraphLieAlg.smul_zero]
    rw [hz_e, GraphLieAlg.add_zero]
    apply hd2_fin3; intro c
    rw [hd2_smul3, hd2_vvv a b c, GraphLieAlg.smul_zero]

/-! ### 3. Disjunctive Vicinal Incidence Space `Inc_K^∪(G)` and Necessity -/

/-- The disjunctive vicinal incidence space `Inc_K^∪(G)`:
`α` vanishes on all edges and satisfies `α(b, c)_w = 0` whenever `¬ G.DisjVicinalLe w b c`
(i.e. `N_G(w) ⊈ N_G[b] ∪ N_G[c]`). -/
def InDisjVicinalInc (G : SimpleGraph n) (α : Fin n → Fin n → Fin n → K) : Prop :=
  (∀ u v w : Fin n, G.adj u v → α u v w = 0) ∧
  (∀ b c w : Fin n, b < c → ¬ G.adj b c → ¬ G.DisjVicinalLe w b c → α b c w = 0)

/-- **Theorem (Necessity of `Inc_K^∪(G)`):**
For every gauge-fixed weight-`-1` Lie 2-cocycle `(α, β)` (i.e., `α|_E = 0` and
`IsLie2CocycleCF G (weightNegOne2Cochain G α β)`), we have `α ∈ Inc_K^∪(G)`. -/
theorem weightNegOne_alpha_in_disjVicinalInc
    {α : Fin n → Fin n → Fin n → K} {β : Fin n → Edge G → Edge G → K}
    (hgauge : ∀ u v w : Fin n, G.adj u v → α u v w = 0)
    (hcoc_cf : IsLie2CocycleCF G (weightNegOne2Cochain G α β)) :
    InDisjVicinalInc G α := by
  have hcoc : WeightNegOneCocycleEq G α β := (weightNegOne_isLie2Cocycle_iff G α β).mp hcoc_cf
  refine ⟨hgauge, ?_⟩
  intro b c w hbc hnbc hnot_disj
  have hex : ∃ a : Fin n, G.adj w a ∧ ¬ G.adj b a ∧ a ≠ b ∧ ¬ G.adj c a ∧ a ≠ c := by
    apply Classical.byContradiction; intro hno
    apply hnot_disj; intro x hwx
    by_cases hbx : G.adj b x
    · exact Or.inl hbx
    · by_cases hxb : x = b
      · exact Or.inr (Or.inl hxb)
      · by_cases hcx : G.adj c x
        · exact Or.inr (Or.inr (Or.inl hcx))
        · by_cases hxc : x = c
          · exact Or.inr (Or.inr (Or.inr hxc))
          · exact False.elim (hno ⟨x, hwx, hbx, hxb, hcx, hxc⟩)
  rcases hex with ⟨a, hwa, hnba, hab_ne, hnca, hac_ne⟩
  have hwa_ne : w ≠ a := G.ne_of_adj hwa
  have hbw : b ≠ w := fun heq => hnba (heq ▸ hwa)
  have hcw : c ≠ w := fun heq => hnca (heq ▸ hwa)
  have hnab : ¬ G.adj a b := fun h => hnba (G.symm h)
  have hnac : ¬ G.adj a c := fun h => hnca (G.symm h)
  have hβ0 : ∀ x u v : Fin n, ¬ G.adj u v → ∀ f : Edge G, βBracket G β x u v f = 0 := by
    intro x u v hnuv f
    unfold βBracket
    have hn1 : ¬ (u < v ∧ G.adj u v) := fun ⟨_, h⟩ => hnuv h
    have hn2 : ¬ (v < u ∧ G.adj v u) := fun ⟨_, h⟩ => hnuv (G.symm h)
    simp only [hn1, hn2, ↓reduceDIte]
  have hbr0 : ∀ z u v : Fin n, ∀ f : Edge G, z ≠ f.u → z ≠ f.v →
      bracketAlpha G α z u v f = 0 := by
    intro z u v f h1 h2
    unfold bracketAlpha
    simp only [kronecker, h1, h2, ↓reduceIte, CommField.zero_mul, CommField.sub_zero]
  by_cases hlt : w < a
  · let f : Edge G := ⟨(w, a), hlt, hwa⟩
    have heq := hcoc a b c f
    rw [hβ0 c a b hnab f, hβ0 b a c hnac f, hβ0 a b c hnbc f] at heq
    rw [hbr0 b a c f hbw hab_ne.symm, hbr0 c a b f hcw hac_ne.symm] at heq
    simp only [CommField.sub_zero, CommField.add_zero] at heq
    unfold bracketAlpha at heq
    simp only [f, Edge.u, Edge.v, kronecker, hwa_ne.symm, ↓reduceIte,
      CommField.zero_mul, CommField.one_mul, CommField.zero_sub] at heq
    have hα : αExt α b c w = α b c w := by simp only [αExt, hbc, ↓reduceIte]
    rw [hα] at heq
    have hneg := congrArg Neg.neg heq
    rw [CommField.neg_neg, CommField.neg_zero] at hneg
    exact hneg
  · have hgt : a < w :=
      Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Fin.val_ne_of_ne hwa_ne).symm
    let f : Edge G := ⟨(a, w), hgt, G.symm hwa⟩
    have heq := hcoc a b c f
    rw [hβ0 c a b hnab f, hβ0 b a c hnac f, hβ0 a b c hnbc f] at heq
    rw [hbr0 b a c f hab_ne.symm hbw, hbr0 c a b f hac_ne.symm hcw] at heq
    simp only [CommField.sub_zero, CommField.add_zero] at heq
    unfold bracketAlpha at heq
    simp only [f, Edge.u, Edge.v, kronecker, hwa_ne.symm, ↓reduceIte,
      CommField.one_mul, CommField.zero_mul, CommField.sub_zero] at heq
    have hα : αExt α b c w = α b c w := by simp only [αExt, hbc, ↓reduceIte]
    rw [hα] at heq
    exact heq

/-! ### 4. Pure-`β` Kernel Characterization `Z^2_CE(n_G, k)_{-3} ⊗ E_K` -/

/-- A scalar map `β₀ : Fin n → Edge G → K` lies in `Z^2_CE(n_G, k)_{-3}` iff on every triple `(a, b, c)`,
`β₀(c, [v_a, v_b]) - β₀(b, [v_a, v_c]) + β₀(a, [v_b, v_c]) = 0`. -/
def InZ2Triv (G : SimpleGraph n) (β₀ : Fin n → Edge G → K) : Prop :=
  ∀ a b c : Fin n,
    (if h : a < b ∧ G.adj a b then β₀ c ⟨(a, b), h⟩
     else if h' : b < a ∧ G.adj b a then -(β₀ c ⟨(b, a), h'⟩) else 0) -
    (if h : a < c ∧ G.adj a c then β₀ b ⟨(a, c), h⟩
     else if h' : c < a ∧ G.adj c a then -(β₀ b ⟨(c, a), h'⟩) else 0) +
    (if h : b < c ∧ G.adj b c then β₀ a ⟨(b, c), h⟩
     else if h' : c < b ∧ G.adj c b then -(β₀ a ⟨(c, b), h'⟩) else 0) = 0

/-- **Pure-`β` Kernel Characterization:**
`(0, β)` is a weight-`-1` Lie 2-cocycle if and only if for every target edge `f ∈ Edge G`,
the slice `fun x ed => β x ed f` lies in `Z^2_CE(n_G, k)_{-3}`. -/
theorem weightNegOne_pureBeta_iff (β : Fin n → Edge G → Edge G → K) :
    IsLie2CocycleCF G (weightNegOne2Cochain G (fun _ _ _ => (0 : K)) β) ↔
    ∀ f : Edge G, InZ2Triv G (fun x ed => β x ed f) := by
  rw [weightNegOne_isLie2Cocycle_iff]
  have hbr0 : ∀ u v w : Fin n, ∀ f : Edge G, bracketAlpha G (fun _ _ _ => (0 : K)) u v w f = 0 := by
    intro u v w f
    unfold bracketAlpha αExt
    dsimp only
    have h0 : ∀ x y : Fin n, (if x < y then (0 : K) else if y < x then -(0 : K) else 0) = 0 := by
      intro x y; split
      · rfl
      · split
        · exact CommField.neg_zero
        · rfl
    rw [h0 v w, CommField.mul_zero, CommField.mul_zero, CommField.sub_zero]
  unfold WeightNegOneCocycleEq InZ2Triv βBracket
  constructor
  · intro h f a b c
    have heq := h a b c f
    rw [hbr0 a b c f, hbr0 b a c f, hbr0 c a b f,
        CommField.sub_zero, CommField.add_zero, CommField.zero_add] at heq
    exact heq
  · intro h a b c f
    rw [hbr0 a b c f, hbr0 b a c f, hbr0 c a b f,
        CommField.sub_zero, CommField.add_zero, CommField.zero_add]
    exact h f a b c

/-! ### 5. Explicit Characteristic-Free Splitting `liftNegOne : Inc_K^∪(G) → Z^2_CE(n_G, n_G)_{-1}` -/

/-- Explicit characteristic-free right-inverse `β`-lift for any `α ∈ Inc_K^∪(G)`. -/
def liftBeta (α : Fin n → Fin n → Fin n → K) (x : Fin n) (ed : Edge G) (f : Edge G) : K :=
  let u := ed.u
  let v := ed.v
  if x = u ∨ x = v then 0
  else if ¬ G.adj u x ∧ ¬ G.adj v x then
    -(bracketAlpha G α u v x f) + bracketAlpha G α v u x f
  else if G.adj u x ∧ ¬ G.adj v x then
    if v < x then -(bracketAlpha G α u v x f) else 0
  else if ¬ G.adj u x ∧ G.adj v x then
    if u < x then bracketAlpha G α v u x f else 0
  else
    0

private theorem bracketAlpha_swap (α : Fin n → Fin n → Fin n → K) (u v w : Fin n) (f : Edge G) :
    bracketAlpha G α u w v f = -(bracketAlpha G α u v w f) := by
  unfold bracketAlpha
  rw [αExt_antisymm α v w f.v, αExt_antisymm α v w f.u,
      CommField.mul_neg, CommField.mul_neg, CommField.sub_eq_add_neg,
      CommField.neg_neg, CommField.neg_sub, CommField.sub_eq_add_neg, CommField.add_comm]

private theorem bracketAlpha_of_adj {α : Fin n → Fin n → Fin n → K}
    (hα : InDisjVicinalInc G α) {u v w : Fin n} (hadj : G.adj v w) (f : Edge G) :
    bracketAlpha G α u v w f = 0 := by
  have hα0 : ∀ z : Fin n, αExt α v w z = 0 := by
    intro z; unfold αExt
    split
    · exact hα.1 v w z hadj
    · split
      · rw [hα.1 w v z (G.symm hadj), CommField.neg_zero]
      · rfl
  unfold bracketAlpha
  rw [hα0 f.v, hα0 f.u, CommField.mul_zero, CommField.mul_zero, CommField.sub_zero]

private theorem bracketAlpha_of_indep {α : Fin n → Fin n → Fin n → K}
    (hα : InDisjVicinalInc G α) {a b c : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hnab : ¬ G.adj a b) (hnac : ¬ G.adj a c) (hnbc : ¬ G.adj b c) (f : Edge G) :
    bracketAlpha G α a b c f = 0 := by
  have hvanish : ∀ w : Fin n, G.adj w a → αExt α b c w = 0 := by
    intro w hwa
    have hnot_disj : ¬ G.DisjVicinalLe w b c := by
      intro hdisj
      rcases hdisj a hwa with hba | rfl | hca | rfl
      · exact hnab (G.symm hba)
      · exact hab rfl
      · exact hnac (G.symm hca)
      · exact hac rfl
    unfold αExt
    by_cases hlt : b < c
    · simp only [hlt, ↓reduceIte]
      exact hα.2 b c w hlt hnbc hnot_disj
    · have hgt : c < b :=
        Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Fin.val_ne_of_ne hbc).symm
      have hnot_disj' : ¬ G.DisjVicinalLe w c b := by
        intro hdisj; apply hnot_disj; intro x hwx
        rcases hdisj x hwx with h1 | h2 | h3 | h4
        · exact Or.inr (Or.inr (Or.inl h1))
        · exact Or.inr (Or.inr (Or.inr h2))
        · exact Or.inl h3
        · exact Or.inr (Or.inl h4)
      simp only [hlt, hgt, ↓reduceIte]
      rw [hα.2 c b w hgt (fun h => hnbc (G.symm h)) hnot_disj', CommField.neg_zero]
  unfold bracketAlpha
  have t1 : kronecker (K := K) a f.u * αExt α b c f.v = 0 := by
    by_cases h : a = f.u
    · subst h
      rw [hvanish f.v (G.symm f.adj), CommField.mul_zero]
    · simp only [kronecker, h, ↓reduceIte, CommField.zero_mul]
  have t2 : kronecker (K := K) a f.v * αExt α b c f.u = 0 := by
    by_cases h : a = f.v
    · subst h
      rw [hvanish f.u f.adj, CommField.mul_zero]
    · simp only [kronecker, h, ↓reduceIte, CommField.zero_mul]
  rw [t1, t2, CommField.sub_zero]

private theorem liftNegOne_cocycle_ordered {α : Fin n → Fin n → Fin n → K}
    (hα : InDisjVicinalInc G α) {a b c : Fin n} (hab : a < b) (hbc : b < c) (f : Edge G) :
    bracketAlpha G α a b c f - bracketAlpha G α b a c f + bracketAlpha G α c a b f +
      βBracket G (liftBeta G α) c a b f - βBracket G (liftBeta G α) b a c f +
      βBracket G (liftBeta G α) a b c f = 0 := by
  have hac : a < c := Nat.lt_trans hab hbc
  have hab_ne : a ≠ b := Fin.ne_of_lt hab
  have hbc_ne : b ≠ c := Fin.ne_of_lt hbc
  have hac_ne : a ≠ c := Fin.ne_of_lt hac
  have hβ_lt : ∀ {u v x : Fin n} (huv : u < v),
      βBracket G (liftBeta G α) x u v f =
      if h : G.adj u v then liftBeta G α x ⟨(u, v), huv, h⟩ f else 0 := by
    intro u v x huv
    unfold βBracket
    have hnot_gt : ¬ (v < u ∧ G.adj v u) := fun ⟨hgt, _⟩ => Nat.lt_asymm huv hgt
    by_cases hadj : G.adj u v
    · have hcond : u < v ∧ G.adj u v := ⟨huv, hadj⟩
      rw [dite_eq_left hcond, dite_eq_left hadj]
    · have hnot1 : ¬ (u < v ∧ G.adj u v) := fun ⟨_, h⟩ => hadj h
      rw [dite_eq_right hnot1, dite_eq_right hnot_gt, dite_eq_right hadj]
  rw [hβ_lt hab, hβ_lt hac, hβ_lt hbc]
  by_cases e_ab : G.adj a b <;> by_cases e_ac : G.adj a c <;> by_cases e_bc : G.adj b c
  · rw [bracketAlpha_of_adj G hα e_bc f, bracketAlpha_of_adj G hα e_ac f,
        bracketAlpha_of_adj G hα e_ab f]
    simp only [e_ab, e_ac, e_bc, ↓reduceDIte, liftBeta, Edge.u, Edge.v,
      hab_ne, hbc_ne, hac_ne, hab_ne.symm, hbc_ne.symm, hac_ne.symm,
      G.symm e_ab, G.symm e_ac, G.symm e_bc,
      or_self, not_true_eq_false, and_self, and_false, false_and, ↓reduceIte,
      CommField.sub_zero, CommField.add_zero]
  · rw [bracketAlpha_of_adj G hα e_ac f, bracketAlpha_of_adj G hα e_ab f]
    have hnot_cb : ¬ G.adj c b := fun h => e_bc (G.symm h)
    have hnot_c_lt_b : ¬ (c < b) := Nat.not_lt.mpr (Nat.le_of_lt hbc)
    simp only [e_ab, e_ac, e_bc, ↓reduceDIte, liftBeta, Edge.u, Edge.v,
      hbc_ne, hab_ne.symm, hbc_ne.symm, hac_ne.symm,
      hnot_cb, hbc, hnot_c_lt_b,
      or_self, not_true_eq_false, not_false_eq_true, and_self, false_and, ↓reduceIte,
      CommField.sub_zero, CommField.add_zero, CommField.add_neg_cancel]
  · rw [bracketAlpha_of_adj G hα e_bc f, bracketAlpha_of_adj G hα e_ab f]
    have hnot_ca : ¬ G.adj c a := fun h => e_ac (G.symm h)
    have hnot_c_lt_a : ¬ (c < a) := Nat.not_lt.mpr (Nat.le_of_lt hac)
    simp only [e_ab, e_ac, e_bc, ↓reduceDIte, liftBeta, Edge.u, Edge.v,
      hab_ne, hac_ne, hbc_ne.symm, hac_ne.symm,
      G.symm e_ab, hnot_ca, hac, hnot_c_lt_a,
      or_self, not_true_eq_false, not_false_eq_true, and_self, and_false, false_and, ↓reduceIte,
      CommField.zero_sub, CommField.add_zero, CommField.sub_zero, CommField.neg_add_cancel]
  · rw [bracketAlpha_of_adj G hα e_ab f]
    simp only [e_ab, e_ac, e_bc, ↓reduceDIte, liftBeta, Edge.u, Edge.v,
      hbc_ne.symm, hac_ne.symm,
      or_self, not_false_eq_true, and_self, ↓reduceIte,
      CommField.add_zero, CommField.sub_zero]
    rw [CommField.sub_eq_add_neg, CommField.add_add_add_comm,
        CommField.add_neg_cancel, CommField.neg_add_cancel, CommField.add_zero]
  · rw [bracketAlpha_of_adj G hα e_bc f, bracketAlpha_of_adj G hα e_ac f]
    have hnot_ba : ¬ G.adj b a := fun h => e_ab (G.symm h)
    have hnot_b_lt_a : ¬ (b < a) := Nat.not_lt.mpr (Nat.le_of_lt hab)
    simp only [e_ab, e_ac, e_bc, ↓reduceDIte, liftBeta, Edge.u, Edge.v,
      hab_ne, hbc_ne, hac_ne, hab_ne.symm,
      G.symm e_bc, G.symm e_ac, hnot_ba, hab, hnot_b_lt_a,
      or_self, not_true_eq_false, not_false_eq_true, and_self, and_false, ↓reduceIte,
      CommField.zero_add, CommField.add_zero, CommField.sub_self]
  · rw [bracketAlpha_of_adj G hα e_ac f]
    have hnot_cb : ¬ G.adj c b := fun h => e_bc (G.symm h)
    simp only [e_ab, e_ac, e_bc, hnot_cb, ↓reduceDIte, liftBeta, Edge.u, Edge.v,
      hbc_ne, hab_ne.symm,
      or_self, not_false_eq_true, and_self, ↓reduceIte,
      CommField.sub_zero, CommField.add_zero]
    rw [bracketAlpha_swap G α a b c f, CommField.neg_neg]
    exact CommField.sub_self _
  · rw [bracketAlpha_of_adj G hα e_bc f]
    have hnot_ba : ¬ G.adj b a := fun h => e_ab (G.symm h)
    have hnot_ca : ¬ G.adj c a := fun h => e_ac (G.symm h)
    simp only [e_ab, e_ac, e_bc, hnot_ba, hnot_ca, ↓reduceDIte, liftBeta, Edge.u, Edge.v,
      hab_ne, hac_ne,
      or_self, not_false_eq_true, and_self, ↓reduceIte,
      CommField.zero_sub, CommField.add_zero, CommField.sub_zero]
    rw [bracketAlpha_swap G α b a c f, bracketAlpha_swap G α c a b f, CommField.neg_neg]
    rw [CommField.add_add_add_comm, CommField.neg_add_cancel, CommField.add_neg_cancel, CommField.add_zero]
  · rw [bracketAlpha_of_indep G hα hab_ne hac_ne hbc_ne e_ab e_ac e_bc f,
        bracketAlpha_of_indep G hα hab_ne.symm hbc_ne hac_ne (fun h => e_ab (G.symm h)) e_bc e_ac f,
        bracketAlpha_of_indep G hα hac_ne.symm hbc_ne.symm hab_ne (fun h => e_ac (G.symm h)) (fun h => e_bc (G.symm h)) e_ab f]
    simp only [e_ab, e_ac, e_bc, ↓reduceDIte, CommField.sub_zero, CommField.add_zero]

/-- **Theorem (Characteristic-Free Weight-`-1` Splitting):**
For every `α ∈ Inc_K^∪(G)`, `weightNegOne2Cochain G α (liftBeta G α)` is a full
Chevalley–Eilenberg 2-cocycle (`IsLie2CocycleCF G`) over every field `K` (including `char(K) = 2`). -/
theorem liftNegOne_isLie2Cocycle {α : Fin n → Fin n → Fin n → K} (hα : InDisjVicinalInc G α) :
    IsLie2CocycleCF G (weightNegOne2Cochain G α (liftBeta G α)) := by
  rw [weightNegOne_isLie2Cocycle_iff]
  let S : Fin n → Fin n → Fin n → Edge G → K := fun a b c f =>
    bracketAlpha G α a b c f - bracketAlpha G α b a c f + bracketAlpha G α c a b f +
      βBracket G (liftBeta G α) c a b f - βBracket G (liftBeta G α) b a c f +
      βBracket G (liftBeta G α) a b c f
  have hord : ∀ {p q r : Fin n} (hpq : p < q) (hqr : q < r) (f : Edge G), S p q r f = 0 :=
    fun hpq hqr f => liftNegOne_cocycle_ordered G hα hpq hqr f
  have hβ_self : ∀ x u : Fin n, ∀ f : Edge G, βBracket G (liftBeta G α) x u u f = 0 := by
    intro x u f; unfold βBracket
    have h : ¬ (u < u ∧ G.adj u u) := fun ⟨hlt, _⟩ => Nat.lt_irrefl _ hlt
    rw [dite_eq_right h, dite_eq_right h]
  have hβ_antisymm : ∀ x u v : Fin n, ∀ f : Edge G,
      βBracket G (liftBeta G α) x v u f = -(βBracket G (liftBeta G α) x u v f) := by
    intro x u v f; unfold βBracket
    by_cases h1 : u < v ∧ G.adj u v
    · have h2 : ¬ (v < u ∧ G.adj v u) := fun ⟨hgt, _⟩ => Nat.lt_asymm h1.1 hgt
      rw [dite_eq_right h2, dite_eq_left h1, dite_eq_left h1]
    · by_cases h2 : v < u ∧ G.adj v u
      · rw [dite_eq_left h2, dite_eq_right h1, dite_eq_left h2, CommField.neg_neg]
      · rw [dite_eq_right h2, dite_eq_right h1, dite_eq_right h1, dite_eq_right h2, CommField.neg_zero]
  have hβ_diag : ∀ u v : Fin n, ∀ f : Edge G, βBracket G (liftBeta G α) u u v f = 0 := by
    intro u v f; unfold βBracket
    by_cases h1 : u < v ∧ G.adj u v
    · rw [dite_eq_left h1]
      simp only [liftBeta, Edge.u, true_or, ↓reduceIte]
    · by_cases h2 : v < u ∧ G.adj v u
      · rw [dite_eq_right h1, dite_eq_left h2]
        simp only [liftBeta, Edge.v, or_true, ↓reduceIte, CommField.neg_zero]
      · rw [dite_eq_right h1, dite_eq_right h2]
  have hβ_diag' : ∀ u v : Fin n, ∀ f : Edge G, βBracket G (liftBeta G α) v u v f = 0 := by
    intro u v f; rw [hβ_antisymm, hβ_diag, CommField.neg_zero]
  have hbr_self : ∀ u v : Fin n, ∀ f : Edge G, bracketAlpha G α u v v f = 0 := by
    intro u v f; unfold bracketAlpha
    rw [αExt_self, αExt_self, CommField.mul_zero, CommField.mul_zero, CommField.sub_zero]
  have hS_ab : ∀ a c : Fin n, ∀ f : Edge G, S a a c f = 0 := by
    intro a c f; simp only [S, hbr_self, hβ_self, hβ_diag,
      CommField.sub_self, CommField.add_zero]
  have hS_bc : ∀ a b : Fin n, ∀ f : Edge G, S a b b f = 0 := by
    intro a b f
    simp only [S, hbr_self, hβ_self, hβ_diag',
      CommField.zero_sub, CommField.neg_add_cancel, CommField.add_zero, CommField.sub_zero]
  have hS_swap12 : ∀ a b c : Fin n, ∀ f : Edge G, S b a c f = -(S a b c f) := by
    intro a b c f
    simp only [S]
    rw [bracketAlpha_swap G α c a b f, hβ_antisymm c a b f]
    simp only [CommField.sub_eq_add_neg, CommField.neg_add, CommField.neg_neg]
    have h6 : ∀ p q r x y z : K,
        q + -p + -r + -x + -z + y = -p + q + -r + -x + y + -z := by
      intro p q r x y z
      rw [CommField.add_comm q (-p)]
      rw [CommField.add_assoc (-p + q + -r + -x), CommField.add_comm (-z) y, ← CommField.add_assoc]
    exact h6 _ _ _ _ _ _
  have hS_swap23 : ∀ a b c : Fin n, ∀ f : Edge G, S a c b f = -(S a b c f) := by
    intro a b c f
    simp only [S]
    rw [bracketAlpha_swap G α a b c f, hβ_antisymm a b c f]
    simp only [CommField.sub_eq_add_neg, CommField.neg_add, CommField.neg_neg]
    have h6 : ∀ p q r x y z : K,
        -p + -r + q + y + -x + -z = -p + q + -r + -x + y + -z := by
      intro p q r x y z
      rw [CommField.add_assoc (-p), CommField.add_comm (-r) q, ← CommField.add_assoc (-p)]
      rw [CommField.add_assoc (-p + q + -r), CommField.add_comm y (-x), ← CommField.add_assoc (-p + q + -r)]
    exact h6 _ _ _ _ _ _
  intro a b c f
  change S a b c f = 0
  by_cases hab : a = b
  · subst hab; exact hS_ab a c f
  · by_cases hbc : b = c
    · subst hbc; exact hS_bc a b f
    · by_cases hac : a = c
      · subst hac
        rw [hS_swap23, hS_ab, CommField.neg_zero]
      · rcases SimpleGraph.fin_lt_or_gt hab with h_ab | h_ba
        · rcases SimpleGraph.fin_lt_or_gt hbc with h_bc | h_cb
          · exact hord h_ab h_bc f
          · rcases SimpleGraph.fin_lt_or_gt hac with h_ac | h_ca
            · rw [hS_swap23, hord h_ac h_cb f, CommField.neg_zero]
            · rw [hS_swap23, hS_swap12, CommField.neg_neg]
              exact hord h_ca h_ab f
        · rcases SimpleGraph.fin_lt_or_gt hac with h_ac | h_ca
          · rw [hS_swap12, hord h_ba h_ac f, CommField.neg_zero]
          · rcases SimpleGraph.fin_lt_or_gt hbc with h_bc | h_cb
            · rw [hS_swap12, hS_swap23, CommField.neg_neg]
              exact hord h_bc h_ca f
            · rw [hS_swap12, hS_swap23, hS_swap12, CommField.neg_neg, hord h_cb h_ba f, CommField.neg_zero]

end WeightNegOne

end GraphLeibniz
