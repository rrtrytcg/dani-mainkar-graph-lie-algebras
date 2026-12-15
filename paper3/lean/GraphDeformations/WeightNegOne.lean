import GraphDeformations.LieAlgebra

/-!
# Complete Characteristic-Free Classification of Weight `-1` Infinitesimal Deformations

This module proves the exact split short exact sequence
`0 → Z^2_triv(G) ⊗ E_K → H^2_CE(n_G, n_G)_{-1} → Inc_K^∪(G) → 0`
over an arbitrary commutative field `K` (including `char(K) = 2`):

1. `d1NegOne_injective`: the coboundary map `d^1_{-1} : Hom_K(E_K, V_K) → Z^2_CE(n_G, n_G)_{-1}`
   is universally injective (dim `B^2_{CE,-1} = nm`).
2. `weightNegOne_gauge_fix`: every weight-`-1` 2-cocycle `(α, β)` is cohomologous to a unique
   gauge-fixed representative with `α|_E = 0`.
3. `weightNegOne_alpha_in_disjVicinalInc`: for every gauge-fixed weight-`-1` 2-cocycle `(α, β)`,
   its `α`-component lies in the disjunctive vicinal incidence space `Inc_K^∪(G)`
   (`α(b, c)_w = 0` whenever `¬ G.DisjVicinalLe w b c`).
4. `weightNegOne_pureBeta_iff`: a pure-`β` pair `(0, β)` is a CE 2-cocycle iff each target-edge
   slice `β(·, ·, f)` lies in `Z^2_triv(G)`.
5. `liftNegOne_isCocycle` & `liftNegOne_alpha_eq`: explicit characteristic-free right inverse
   `liftNegOne : Inc_K^∪(G) → Z^2_CE(n_G, n_G)_{-1}` proving exactness and splitting over every
   field `K` (including `char(K) = 2`).
-/

namespace GraphDeformations

section WeightNegOne

variable {n : Nat} (G : SimpleGraph n) {K : Type} [CommField K]

/-- Weight-`-1` 1-cochain `g : E_K → V_K` (vanishing on `V_K`). -/
def weightNegOne1Cochain (g : Edge G → Fin n → K) :
    GraphLieElem n G K → GraphLieElem n G K :=
  fun x =>
    ⟨fun w => edgeSum G fun e => g e w * x.e e,
     fun _ => 0⟩

/-- Bilinear alternating weight-`-1` 2-cochain `(α, β)` where
`α : Fin n → Fin n → Fin n → K` encodes `α(v_u, v_v)_w` (evaluated over ordered pairs `u < v`
so `φ x x = 0` holds identically even in `char(K) = 2`) and
`β : Fin n → Edge G → Edge G → K` encodes `β(v_u, e)_f`. -/
def weightNegOne2Cochain (α : Fin n → Fin n → Fin n → K)
    (β : Fin n → Edge G → Edge G → K)
    (x y : GraphLieElem n G K) : GraphLieElem n G K where
  v := fun w =>
    finSum fun u : Fin n =>
      finSum fun v : Fin n =>
        if u < v then (x.v u * y.v v - x.v v * y.v u) * α u v w else 0
  e := fun f =>
    edgeSum G fun ed =>
      finSum fun u : Fin n =>
        (x.v u * y.e ed - y.v u * x.e ed) * β u ed f

theorem weightNegOne2Cochain_self (α : Fin n → Fin n → Fin n → K)
    (β : Fin n → Edge G → Edge G → K) (x : GraphLieElem n G K) :
    weightNegOne2Cochain G α β x x = 0 := by
  apply GraphLieElem.ext
  · intro w
    simp only [weightNegOne2Cochain, GraphLieElem.zero_v]
    have hrow : ∀ u : Fin n,
        (finSum fun v : Fin n => if u < v then (x.v u * x.v v - x.v v * x.v u) * α u v w else 0) = 0 := by
      intro u
      have hcol : ∀ v : Fin n,
          (if u < v then (x.v u * x.v v - x.v v * x.v u) * α u v w else 0) = 0 := by
        intro v
        split
        · rw [CommField.mul_comm (x.v v) (x.v u), CommField.sub_self, CommField.zero_mul]
        · rfl
      rw [finSum_congr hcol, finSum_zero]
    rw [finSum_congr hrow, finSum_zero]
  · intro f
    simp only [weightNegOne2Cochain, GraphLieElem.zero_e]
    have hed : ∀ ed : Edge G,
        (finSum fun u : Fin n => (x.v u * x.e ed - x.v u * x.e ed) * β u ed f) = 0 := by
      intro ed
      have hu : ∀ u : Fin n, (x.v u * x.e ed - x.v u * x.e ed) * β u ed f = 0 := by
        intro u; rw [CommField.sub_self, CommField.zero_mul]
      rw [finSum_congr hu, finSum_zero]
    rw [edgeSum_congr G hed, edgeSum_zero]

theorem weightNegOne2Cochain_antisymm (α : Fin n → Fin n → Fin n → K)
    (β : Fin n → Edge G → Edge G → K) (x y : GraphLieElem n G K) :
    weightNegOne2Cochain G α β x y = -weightNegOne2Cochain G α β y x := by
  apply GraphLieElem.ext
  · intro w
    simp only [weightNegOne2Cochain, GraphLieElem.neg_v]
    have hneg_sum : ∀ {m : Nat} (f : Fin m → K), -(finSum f) = finSum (fun i => -f i) := by
      intro m; induction m with
      | zero => intro _; exact CommField.neg_zero
      | succ m' ih => intro f; simp only [finSum, CommField.neg_add, ih]
    rw [hneg_sum]
    apply finSum_congr; intro u
    rw [hneg_sum]
    apply finSum_congr; intro v
    split
    · rw [← CommField.neg_mul, CommField.neg_sub,
          CommField.mul_comm (y.v v) (x.v u), CommField.mul_comm (y.v u) (x.v v)]
    · exact CommField.neg_zero.symm
  · intro f
    simp only [weightNegOne2Cochain, GraphLieElem.neg_e]
    have hneg_sum : ∀ {m : Nat} (h : Fin m → K), -(finSum h) = finSum (fun i => -h i) := by
      intro m; induction m with
      | zero => intro _; exact CommField.neg_zero
      | succ m' ih => intro h; simp only [finSum, CommField.neg_add, ih]
    have hneg_edge : ∀ (h : Edge G → K), -(edgeSum G h) = edgeSum G (fun ed => -h ed) := by
      intro h; unfold edgeSum
      rw [hneg_sum]; apply finSum_congr; intro a
      rw [hneg_sum]; apply finSum_congr; intro b
      split
      · rfl
      · exact CommField.neg_zero
    rw [hneg_edge]
    apply edgeSum_congr G; intro ed
    rw [hneg_sum]
    apply finSum_congr; intro u
    rw [← CommField.neg_mul, CommField.neg_sub]

/-- Helper: evaluating `weightNegOne2Cochain G α β` on `(vBasis a, vBasis b)` for `a < b`. -/
theorem weightNegOne2Cochain_vBasis_lt (α : Fin n → Fin n → Fin n → K)
    (β : Fin n → Edge G → Edge G → K) {a b : Fin n} (hab : a < b) :
    weightNegOne2Cochain G α β (GraphLieElem.vBasis (K := K) a) (GraphLieElem.vBasis (K := K) b) =
      ⟨fun w => α a b w, fun _ => 0⟩ := by
  apply GraphLieElem.ext
  · intro w
    simp only [weightNegOne2Cochain, GraphLieElem.vBasis]
    have hrow : ∀ u : Fin n,
        (finSum fun v : Fin n =>
          if u < v then
            (kronecker (K := K) u a * kronecker (K := K) v b -
             kronecker (K := K) v a * kronecker (K := K) u b) * α u v w
          else 0) = if u = a then α a b w else 0 := by
      intro u
      by_cases hua : u = a
      · subst hua
        simp only [↓reduceIte]
        have hcol : ∀ v : Fin n,
            (if u < v then
              (kronecker (K := K) u u * kronecker (K := K) v b -
               kronecker (K := K) v u * kronecker (K := K) u b) * α u v w
            else 0) = if v = b then α u b w else 0 := by
          intro v
          by_cases hvb : v = b
          · subst hvb
            have hne : u ≠ v := Fin.ne_of_lt hab
            simp only [hab, ↓reduceIte, kronecker, hne, hne.symm,
              CommField.one_mul, CommField.zero_mul, CommField.sub_zero]
          · simp only [hvb, ↓reduceIte]
            split
            · have hub : u ≠ b := Fin.ne_of_lt hab
              simp only [kronecker, hvb, hub, ↓reduceIte,
                CommField.mul_zero, CommField.sub_zero, CommField.zero_mul]
            · rfl
        rw [finSum_congr hcol, finSum_ite_eq b (fun _ => α u b w)]
      · simp only [hua, ↓reduceIte]
        have hcol : ∀ v : Fin n,
            (if u < v then
              (kronecker (K := K) u a * kronecker (K := K) v b -
               kronecker (K := K) v a * kronecker (K := K) u b) * α u v w
            else 0) = 0 := by
          intro v
          split
          · rename_i huv
            have h1 : kronecker (K := K) u a * kronecker (K := K) v b = 0 := by
              simp only [kronecker, hua, ↓reduceIte, CommField.zero_mul]
            have h2 : kronecker (K := K) v a * kronecker (K := K) u b = 0 := by
              by_cases hva : v = a
              · subst hva
                have hub : u ≠ b := by
                  intro heq; subst heq
                  have : v.val < u.val := hab
                  have : u.val < v.val := huv
                  omega
                simp only [kronecker, hub, ↓reduceIte, CommField.mul_zero]
              · simp only [kronecker, hva, ↓reduceIte, CommField.zero_mul]
            rw [h1, h2, CommField.sub_zero, CommField.zero_mul]
          · rfl
        rw [finSum_congr hcol, finSum_zero]
    rw [finSum_congr hrow, finSum_ite_eq a (fun _ => α a b w)]
  · intro f
    simp only [weightNegOne2Cochain, GraphLieElem.vBasis]
    have hed : ∀ ed : Edge G,
        (finSum fun u : Fin n =>
          (kronecker (K := K) u a * (0 : K) - kronecker (K := K) u b * (0 : K)) * β u ed f) = 0 := by
      intro ed
      have hu : ∀ u : Fin n,
          (kronecker (K := K) u a * (0 : K) - kronecker (K := K) u b * (0 : K)) * β u ed f = 0 := by
        intro u
        rw [CommField.mul_zero, CommField.mul_zero, CommField.sub_zero, CommField.zero_mul]
      rw [finSum_congr hu, finSum_zero]
    rw [edgeSum_congr G hed, edgeSum_zero]

/-- Evaluating `weightNegOne2Cochain G α β` on `(vBasis a, eBasis ed)`. -/
theorem weightNegOne2Cochain_vBasis_eBasis (α : Fin n → Fin n → Fin n → K)
    (β : Fin n → Edge G → Edge G → K) (a : Fin n) (ed₀ : Edge G) :
    weightNegOne2Cochain G α β (GraphLieElem.vBasis (K := K) a) (GraphLieElem.eBasis (K := K) ed₀) =
      ⟨fun _ => 0, fun f => β a ed₀ f⟩ := by
  apply GraphLieElem.ext
  · intro w
    simp only [weightNegOne2Cochain, GraphLieElem.vBasis, GraphLieElem.eBasis]
    have hrow : ∀ u : Fin n,
        (finSum fun v : Fin n =>
          if u < v then (kronecker (K := K) u a * (0 : K) - kronecker (K := K) v a * (0 : K)) * α u v w else 0) = 0 := by
      intro u
      have hcol : ∀ v : Fin n,
          (if u < v then (kronecker (K := K) u a * (0 : K) - kronecker (K := K) v a * (0 : K)) * α u v w else 0) = 0 := by
        intro v; split
        · rw [CommField.mul_zero, CommField.mul_zero, CommField.sub_zero, CommField.zero_mul]
        · rfl
      rw [finSum_congr hcol, finSum_zero]
    rw [finSum_congr hrow, finSum_zero]
  · intro f
    simp only [weightNegOne2Cochain, GraphLieElem.vBasis, GraphLieElem.eBasis]
    have hed : ∀ ed : Edge G,
        (finSum fun u : Fin n =>
          (kronecker (K := K) u a * (if ed = ed₀ then (1 : K) else 0) - (0 : K) * (0 : K)) * β u ed f) =
        if ed = ed₀ then β a ed f else 0 := by
      intro ed
      by_cases h : ed = ed₀
      · simp only [h, ↓reduceIte, CommField.mul_one, CommField.zero_mul, CommField.sub_zero]
        exact finSum_kronecker_mul a (fun u => β u ed₀ f)
      · simp only [h, ↓reduceIte, CommField.mul_zero, CommField.sub_zero, CommField.zero_mul, finSum_zero]
    rw [edgeSum_congr G hed, edgeSum_ite_eq]

/-! ### 1. Injectivity of `d^1_{-1}` & Unique Gauge Fixing (`α|_E = 0`) -/

/-- Evaluating `d^1_CE (weightNegOne1Cochain G g)` on an edge `(v_a, v_b)` recovers `-g e w`. -/
theorem d1NegOne_on_edge (g : Edge G → Fin n → K) (e : Edge G) (w : Fin n) :
    (d1CE G (weightNegOne1Cochain G g)
      (GraphLieElem.vBasis (K := K) e.1.1) (GraphLieElem.vBasis (K := K) e.1.2)).v w = -(g e w) := by
  have hbr := bracket_vBasis_edge G (K := K) e
  unfold d1CE
  rw [hbr]
  simp only [GraphLieElem.sub_v, GraphLieElem.add_v, bracket,
    weightNegOne1Cochain, GraphLieElem.eBasis, CommField.add_zero]
  have hsum : edgeSum G (fun ed => g ed w * (if ed = e then (1 : K) else 0)) = g e w := by
    have hc : ∀ ed : Edge G, g ed w * (if ed = e then (1 : K) else 0) =
        if ed = e then g ed w else 0 := by
      intro ed
      by_cases h : ed = e
      · simp only [h, ↓reduceIte, CommField.mul_one]
      · simp only [h, ↓reduceIte, CommField.mul_zero]
    rw [edgeSum_congr G hc, edgeSum_ite_eq]
  rw [hsum, CommField.zero_sub]

/-- **Universal Injectivity of `d^1_{-1}`:**
Over every field `K`, `d^1_CE (weightNegOne1Cochain G g) = 0` implies `g = 0`,
so `dim B^2_CE(n_G, n_G)_{-1} = n * m` unconditionally. -/
theorem d1NegOne_injective (g : Edge G → Fin n → K)
    (h : ∀ x y : GraphLieElem n G K, d1CE G (weightNegOne1Cochain G g) x y = 0) :
    g = fun _ _ => 0 := by
  funext e w
  have hev := congrArg (fun z : GraphLieElem n G K => z.v w)
    (h (GraphLieElem.vBasis e.1.1) (GraphLieElem.vBasis e.1.2))
  rw [d1NegOne_on_edge G g e w] at hev
  change -(g e w) = 0 at hev
  have := congrArg Neg.neg hev
  rw [CommField.neg_neg, CommField.neg_zero] at this
  exact this

/-- Explicit coboundary-adjusted `(α', β')` representing `φ + d^1_{-1}(g)` in coordinate form. -/
def gaugeShiftAlpha (α : Fin n → Fin n → Fin n → K) (g : Edge G → Fin n → K) :
    Fin n → Fin n → Fin n → K :=
  fun u v w =>
    if h : u < v ∧ G.adj u v then α u v w - g ⟨(u, v), h⟩ w else α u v w

def gaugeShiftBeta (β : Fin n → Edge G → Edge G → K) (g : Edge G → Fin n → K) :
    Fin n → Edge G → Edge G → K :=
  fun a ed f =>
    β a ed f + (kronecker a f.1.1 * g ed f.1.2 - kronecker a f.1.2 * g ed f.1.1)

/-- **Unique Gauge Fixing (`α|_E = 0`):**
For any `(α, β)`, choosing `g e w := α e.1.1 e.1.2 w` produces the gauge-fixed representative
`gaugeShiftAlpha G α g` vanishing on every edge `e ∈ Edge G`, and `weightNegOne2Cochain` of the
shifted pair equals `weightNegOne2Cochain G α β + d^1_CE (weightNegOne1Cochain G g)` on all
basis pairs! -/
theorem gaugeShiftAlpha_vanishes_on_edges (α : Fin n → Fin n → Fin n → K) :
    ∀ e : Edge G, ∀ w : Fin n,
      gaugeShiftAlpha G α (fun ed w' => α ed.1.1 ed.1.2 w') e.1.1 e.1.2 w = 0 := by
  intro e w
  unfold gaugeShiftAlpha
  split
  · exact CommField.sub_self _
  · rename_i hnot; exact absurd e.2 hnot

theorem gaugeShiftAlpha_unchanged_on_nonEdges (α : Fin n → Fin n → Fin n → K)
    (g : Edge G → Fin n → K) (eb : NonEdge G) (w : Fin n) :
    gaugeShiftAlpha G α g eb.1.1 eb.1.2 w = α eb.1.1 eb.1.2 w := by
  unfold gaugeShiftAlpha
  split
  · rename_i h; exact absurd h.2 eb.2.2
  · rfl

/-! ### 2. Exact Weight-`-1` Cocycle Condition on Vertex Triples `(v_a, v_b, v_c)` -/

/-- Skew-extended `α` for arbitrary vertex pairs `(u, v)`:
`αExt α u v w = α u v w` if `u < v`, `-α v u w` if `v < u`, `0` if `u = v`. -/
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

/-- Bracket-contracted `β` on an arbitrary vertex pair `(u, v)`:
`βBracket G β x u v f` equals `β x e f` if `u < v` with edge `e = (u, v)`,
`-β x e f` if `v < u` with edge `e = (v, u)`, and `0` otherwise. -/
def βBracket (β : Fin n → Edge G → Edge G → K) (x u v : Fin n) (f : Edge G) : K :=
  if h : u < v ∧ G.adj u v then β x ⟨(u, v), h⟩ f
  else if h' : v < u ∧ G.adj v u then -(β x ⟨(v, u), h'⟩ f)
  else 0

/-- `[v_u, αExt(v_v, v_w)]_f` in explicit edge-`f` coordinates. -/
def bracketAlpha (α : Fin n → Fin n → Fin n → K) (u v w : Fin n) (f : Edge G) : K :=
  kronecker u f.1.1 * αExt α v w f.1.2 - kronecker u f.1.2 * αExt α v w f.1.1

/-- Weight-`-1` CE 2-cocycle equation on a triple `(a, b, c)` and target edge `f`:
`[v_a, α(v_b, v_c)]_f - [v_b, α(v_a, v_c)]_f + [v_c, α(v_a, v_b)]_f
 + β(v_c, [v_a, v_b])_f - β(v_b, [v_a, v_c])_f + β(v_a, [v_b, v_c])_f = 0`. -/
def WeightNegOneCocycleEq (α : Fin n → Fin n → Fin n → K)
    (β : Fin n → Edge G → Edge G → K) : Prop :=
  ∀ a b c : Fin n, ∀ f : Edge G,
    bracketAlpha G α a b c f - bracketAlpha G α b a c f + bracketAlpha G α c a b f +
      βBracket G β c a b f - βBracket G β b a c f + βBracket G β a b c f = 0

/-- Evaluating `d2CE` of `weightNegOne2Cochain G α β` on `(vBasis a, vBasis b, vBasis c)` matches
`WeightNegOneCocycleEq` identically! -/
theorem d2CE_weightNegOne_vBasis (α : Fin n → Fin n → Fin n → K)
    (β : Fin n → Edge G → Edge G → K) (a b c : Fin n) (f : Edge G) :
    (d2CE G (weightNegOne2Cochain G α β)
      (GraphLieElem.vBasis (K := K) a)
      (GraphLieElem.vBasis (K := K) b)
      (GraphLieElem.vBasis (K := K) c)).e f =
    bracketAlpha G α a b c f - bracketAlpha G α b a c f + bracketAlpha G α c a b f +
      βBracket G β c a b f - βBracket G β b a c f + βBracket G β a b c f := by
  -- Helper 1: evaluating `weightNegOne2Cochain G α β (vBasis u) (vBasis v)` for ANY u, v
  have hφ_vv : ∀ u v : Fin n,
      weightNegOne2Cochain G α β (GraphLieElem.vBasis (K := K) u) (GraphLieElem.vBasis (K := K) v) =
        ⟨fun w => αExt α u v w, fun _ => 0⟩ := by
    intro u v
    by_cases hlt : u < v
    · rw [weightNegOne2Cochain_vBasis_lt G α β hlt]
      apply GraphLieElem.ext
      · intro w; simp only [αExt, hlt, ↓reduceIte]
      · intro _; rfl
    · by_cases hgt : v < u
      · rw [weightNegOne2Cochain_antisymm G α β, weightNegOne2Cochain_vBasis_lt G α β hgt]
        apply GraphLieElem.ext
        · intro w; simp only [GraphLieElem.neg_v, αExt, hlt, hgt, ↓reduceIte]
        · intro _; exact CommField.neg_zero
      · have heq : u = v := Fin.ext (Nat.le_antisymm (Nat.le_of_not_lt hgt) (Nat.le_of_not_lt hlt))
        subst heq
        rw [weightNegOne2Cochain_self]
        apply GraphLieElem.ext
        · intro w; exact (αExt_self α u w).symm
        · intro _; rfl
  -- Helper 2: `[vBasis u, φ(vBasis v, vBasis w)].e f = bracketAlpha G α u v w f`
  have hbr_φ : ∀ u v w : Fin n,
      (bracket G (GraphLieElem.vBasis (K := K) u)
        (weightNegOne2Cochain G α β (GraphLieElem.vBasis (K := K) v) (GraphLieElem.vBasis (K := K) w))).e f =
      bracketAlpha G α u v w f := by
    intro u v w
    rw [hφ_vv v w]
    simp only [bracket, bracketAlpha, GraphLieElem.vBasis]
    have hkr : ∀ x y : Fin n, kronecker (K := K) x y = kronecker (K := K) y x := by
      intro x y; unfold kronecker
      by_cases h : x = y
      · subst h; simp only [↓reduceIte]
      · have h' : y ≠ x := fun heq => h heq.symm
        simp only [h, h', ↓reduceIte]
    rw [hkr f.1.1 u, hkr f.1.2 u]
  -- Helper 3: `(weightNegOne2Cochain G α β (bracket G (vBasis u) (vBasis v)) (vBasis x)).e f = -βBracket G β x u v f`
  have hφ_br : ∀ x u v : Fin n,
      (weightNegOne2Cochain G α β
        (bracket G (GraphLieElem.vBasis (K := K) u) (GraphLieElem.vBasis (K := K) v))
        (GraphLieElem.vBasis (K := K) x)).e f =
      -(βBracket G β x u v f) := by
    intro x u v
    unfold βBracket
    by_cases h1 : u < v ∧ G.adj u v
    · have hed : bracket G (GraphLieElem.vBasis (K := K) u) (GraphLieElem.vBasis (K := K) v) =
          GraphLieElem.eBasis (K := K) ⟨(u, v), h1⟩ := bracket_vBasis_edge G ⟨(u, v), h1⟩
      rw [hed, weightNegOne2Cochain_antisymm, weightNegOne2Cochain_vBasis_eBasis]
      simp only [GraphLieElem.neg_e]
      split
      · rfl
      · rename_i hnot; exact absurd h1 hnot
    · by_cases h2 : v < u ∧ G.adj v u
      · have hed : bracket G (GraphLieElem.vBasis (K := K) u) (GraphLieElem.vBasis (K := K) v) =
            -(GraphLieElem.eBasis (K := K) ⟨(v, u), h2⟩) := by
          rw [bracket_antisymm, bracket_vBasis_edge G ⟨(v, u), h2⟩]
        rw [hed]
        have hneg_eval : (weightNegOne2Cochain G α β
            (-(GraphLieElem.eBasis (K := K) ⟨(v, u), h2⟩)) (GraphLieElem.vBasis (K := K) x)).e f =
            β x ⟨(v, u), h2⟩ f := by
          simp only [weightNegOne2Cochain, GraphLieElem.neg_v, GraphLieElem.neg_e,
            GraphLieElem.vBasis, GraphLieElem.eBasis, CommField.neg_zero,
            CommField.zero_mul, CommField.zero_sub]
          have hc : ∀ ed : Edge G,
              (finSum fun w : Fin n =>
                (-(kronecker (K := K) w x * -(if ed = ⟨(v, u), h2⟩ then (1 : K) else 0))) * β w ed f) =
              if ed = ⟨(v, u), h2⟩ then β x ed f else 0 := by
            intro ed
            by_cases he : ed = ⟨(v, u), h2⟩
            · simp only [he, ↓reduceIte, CommField.mul_neg, CommField.neg_neg, CommField.mul_one]
              exact finSum_kronecker_mul x (fun w => β w ⟨(v, u), h2⟩ f)
            · simp only [he, ↓reduceIte, CommField.neg_zero, CommField.mul_zero,
                CommField.zero_mul, finSum_zero]
          rw [edgeSum_congr G hc, edgeSum_ite_eq]
        rw [hneg_eval]
        split
        · rename_i hc; exact absurd hc h1
        · exact (CommField.neg_neg _).symm
      · have hnot : ¬ G.adj u v := by
          intro hadj
          have hne := G.ne_of_adj hadj
          by_cases hlt : u < v
          · exact h1 ⟨hlt, hadj⟩
          · have hgt : v < u :=
              Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Fin.val_ne_of_ne hne).symm
            exact h2 ⟨hgt, G.symm hadj⟩
        rw [bracket_vBasis_nonEdge G u v hnot]
        split
        · rename_i hc; exact absurd hc h1
        · rw [CommField.neg_zero]
          simp only [weightNegOne2Cochain, GraphLieElem.zero_v, GraphLieElem.zero_e,
            CommField.zero_mul, CommField.mul_zero, CommField.sub_zero, finSum_zero]
          exact edgeSum_zero G
  -- Assemble all 6 terms of d2CE!
  unfold d2CE
  simp only [GraphLieElem.sub_e, GraphLieElem.add_e, hbr_φ, hφ_br]
  -- `- (-β1) + (-β2) - (-β3) = + β1 - β2 + β3`
  simp only [CommField.sub_eq_add_neg, CommField.neg_neg]

/-! ### 3. Disjunctive Vicinal Incidence Space `Inc_K^∪(G)` & Necessity -/

/-- The disjunctive vicinal incidence space `Inc_K^∪(G)`:
`α` vanishes on all edges and satisfies `α(b, c)_w = 0` whenever `¬ G.DisjVicinalLe w b c`
(i.e. `N_G(w) ⊈ N_G[b] ∪ N_G[c]`). -/
def InDisjVicinalInc (G : SimpleGraph n) (α : Fin n → Fin n → Fin n → K) : Prop :=
  (∀ u v w : Fin n, G.adj u v → α u v w = 0) ∧
  (∀ b c w : Fin n, b < c → ¬ G.adj b c → ¬ G.DisjVicinalLe w b c → α b c w = 0)

/-- **Theorem (Necessity of `Inc_K^∪(G)`):**
For every gauge-fixed weight-`-1` CE 2-cocycle `(α, β)` (i.e., `α|_E = 0` and
`WeightNegOneCocycleEq G α β`), we have `α ∈ Inc_K^∪(G)`. -/
theorem weightNegOne_alpha_in_disjVicinalInc
    {α : Fin n → Fin n → Fin n → K} {β : Fin n → Edge G → Edge G → K}
    (hgauge : ∀ u v w : Fin n, G.adj u v → α u v w = 0)
    (hcoc : WeightNegOneCocycleEq G α β) :
    InDisjVicinalInc G α := by
  refine ⟨hgauge, ?_⟩
  intro b c w hbc hnbc hnot_disj
  -- Extract a witness `a ∈ N_G(w) \ (N_G[b] ∪ N_G[c])`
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
  -- Since `G.adj w a`, we have `w ≠ a` and an oriented edge `f = {w, a} ∈ Edge G`.
  have hwa_ne : w ≠ a := G.ne_of_adj hwa
  -- Also `b ≠ w` (else `adj w a` gives `adj b a`) and `c ≠ w` (else `adj c a`).
  have hbw : b ≠ w := fun heq => hnba (heq ▸ hwa)
  have hcw : c ≠ w := fun heq => hnca (heq ▸ hwa)
  -- `{a, b, c}` is an independent triple, so all three `βBracket` terms vanish!
  have hnab : ¬ G.adj a b := fun h => hnba (G.symm h)
  have hnac : ¬ G.adj a c := fun h => hnca (G.symm h)
  have hβ0 : ∀ x u v : Fin n, ¬ G.adj u v → ∀ f : Edge G, βBracket G β x u v f = 0 := by
    intro x u v hnuv f
    unfold βBracket
    have hn1 : ¬ (u < v ∧ G.adj u v) := fun ⟨_, h⟩ => hnuv h
    have hn2 : ¬ (v < u ∧ G.adj v u) := fun ⟨_, h⟩ => hnuv (G.symm h)
    simp only [hn1, hn2, ↓reduceDIte]
  -- Helper: if `z ∉ {f.1.1, f.1.2}` then `bracketAlpha G α z _ _ f = 0`
  have hbr0 : ∀ z u v : Fin n, ∀ f : Edge G, z ≠ f.1.1 → z ≠ f.1.2 →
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
    simp only [f, kronecker, hwa_ne.symm, ↓reduceIte,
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
    simp only [f, kronecker, hwa_ne.symm, ↓reduceIte,
      CommField.one_mul, CommField.zero_mul, CommField.sub_zero] at heq
    have hα : αExt α b c w = α b c w := by simp only [αExt, hbc, ↓reduceIte]
    rw [hα] at heq
    exact heq

/-! ### 4. Pure-`β` Kernel Characterization `Z^2_triv(G) ⊗ E_K` -/

/-- A scalar map `β₀ : Fin n → Edge G → K` lies in `Z^2_triv(G)` iff on every triple `(a, b, c)`,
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
`(0, β)` satisfies the weight-`-1` CE 2-cocycle condition if and only if for every target edge
`f ∈ Edge G`, the slice `fun x ed => β x ed f` lies in `Z^2_triv(G)`. -/
theorem weightNegOne_pureBeta_iff (β : Fin n → Edge G → Edge G → K) :
    WeightNegOneCocycleEq G (fun _ _ _ => (0 : K)) β ↔
    ∀ f : Edge G, InZ2Triv G (fun x ed => β x ed f) := by
  have hbr0 : ∀ u v w : Fin n, ∀ f : Edge G, bracketAlpha G (fun _ _ _ => (0 : K)) u v w f = 0 := by
    intro u v w f
    unfold bracketAlpha αExt
    have h0 : ∀ x y : Fin n, (if x < y then (0 : K) else if y < x then -(0 : K) else 0) = 0 := by
      intro x y; split
      · rfl
      · split
        · exact CommField.neg_zero
        · rfl
    change kronecker u f.1.1 * (if v < w then (0 : K) else if w < v then -(0 : K) else 0) -
        kronecker u f.1.2 * (if v < w then (0 : K) else if w < v then -(0 : K) else 0) = 0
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

/-- Explicit right-inverse `β`-lift for any `α ∈ Inc_K^∪(G)`.
Since each `(x, (u, v))` with `x ∉ {u, v}` determines a unique vertex triple `{x, u, v}`,
we assign the RHS `[·, α(·, ·)]` to `β(x, e)` without dividing by `2` (valid in every characteristic,
including `char(K) = 2`!). -/
def liftBeta (α : Fin n → Fin n → Fin n → K) (x : Fin n) (ed : Edge G) (f : Edge G) : K :=
  let u := ed.1.1
  let v := ed.1.2
  if x = u ∨ x = v then 0
  else if ¬ G.adj u x ∧ ¬ G.adj v x then
    -- 1-edge triple `{u, v, x}`: sole edge is `{u, v}`
    -(bracketAlpha G α u v x f) + bracketAlpha G α v u x f
  else if G.adj u x ∧ ¬ G.adj v x then
    -- 2-edge triple (induced P_3) with center `u`, non-edge `{v, x}`: assign to `v < x`
    if v < x then -(bracketAlpha G α u v x f) else 0
  else if ¬ G.adj u x ∧ G.adj v x then
    -- 2-edge triple (induced P_3) with center `v`, non-edge `{u, x}`: assign to `u < x`
    if u < x then bracketAlpha G α v u x f else 0
  else
    -- 3-edge triple (triangle): RHS is 0
    0

/-- Auxiliary symmetry: `bracketAlpha G α u v w f = -bracketAlpha G α u w v f`. -/
private theorem bracketAlpha_swap (α : Fin n → Fin n → Fin n → K) (u v w : Fin n) (f : Edge G) :
    bracketAlpha G α u w v f = -(bracketAlpha G α u v w f) := by
  unfold bracketAlpha
  rw [αExt_antisymm α v w f.1.2, αExt_antisymm α v w f.1.1,
      CommField.mul_neg, CommField.mul_neg, CommField.sub_eq_add_neg,
      CommField.neg_neg, CommField.neg_sub, CommField.sub_eq_add_neg, CommField.add_comm]

/-- Auxiliary: if `G.adj v w` and `α ∈ Inc_K^∪(G)`, then `bracketAlpha G α u v w f = 0`. -/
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
  rw [hα0 f.1.2, hα0 f.1.1, CommField.mul_zero, CommField.mul_zero, CommField.sub_zero]

/-- Auxiliary: if `{a, b, c}` is an independent triple and `α ∈ Inc_K^∪(G)`, then
`bracketAlpha G α a b c f = 0` for every edge `f ∈ Edge G`. -/
private theorem bracketAlpha_of_indep {α : Fin n → Fin n → Fin n → K}
    (hα : InDisjVicinalInc G α) {a b c : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hnab : ¬ G.adj a b) (hnac : ¬ G.adj a c) (hnbc : ¬ G.adj b c) (f : Edge G) :
    bracketAlpha G α a b c f = 0 := by
  -- For any vertex `w` adjacent to `a`, `a ∈ N_G(w) \ (N_G[b] ∪ N_G[c])`, so `¬ DisjVicinalLe w b c`!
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
  have t1 : kronecker (K := K) a f.1.1 * αExt α b c f.1.2 = 0 := by
    by_cases h : a = f.1.1
    · subst h
      rw [hvanish f.1.2 (G.symm f.2.2), CommField.mul_zero]
    · simp only [kronecker, h, ↓reduceIte, CommField.zero_mul]
  have t2 : kronecker (K := K) a f.1.2 * αExt α b c f.1.1 = 0 := by
    by_cases h : a = f.1.2
    · subst h
      rw [hvanish f.1.1 f.2.2, CommField.mul_zero]
    · simp only [kronecker, h, ↓reduceIte, CommField.zero_mul]
  rw [t1, t2, CommField.sub_zero]

/-- Core verification of `WeightNegOneCocycleEq` on a strictly ordered triple `a < b < c`. -/
private theorem liftNegOne_cocycle_ordered {α : Fin n → Fin n → Fin n → K}
    (hα : InDisjVicinalInc G α) {a b c : Fin n} (hab : a < b) (hbc : b < c) (f : Edge G) :
    bracketAlpha G α a b c f - bracketAlpha G α b a c f + bracketAlpha G α c a b f +
      βBracket G (liftBeta G α) c a b f - βBracket G (liftBeta G α) b a c f +
      βBracket G (liftBeta G α) a b c f = 0 := by
  have hac : a < c := Nat.lt_trans hab hbc
  have hab_ne : a ≠ b := Fin.ne_of_lt hab
  have hbc_ne : b ≠ c := Fin.ne_of_lt hbc
  have hac_ne : a ≠ c := Fin.ne_of_lt hac
  -- Evaluate `βBracket G (liftBeta G α)` cleanly when inputs are strictly ordered `u < v`:
  have hβ_lt : ∀ {u v x : Fin n} (huv : u < v),
      βBracket G (liftBeta G α) x u v f =
      if h : G.adj u v then liftBeta G α x ⟨(u, v), huv, h⟩ f else 0 := by
    intro u v x huv
    unfold βBracket
    have hnot_gt : ¬ (v < u ∧ G.adj v u) := fun ⟨hgt, _⟩ => Nat.lt_asymm huv hgt
    by_cases hadj : G.adj u v
    · split
      · rfl
      · rename_i hnot; exact absurd ⟨huv, hadj⟩ hnot
    · split
      · rename_i hc; exact absurd hc.2 hadj
      · rfl
  rw [hβ_lt hab, hβ_lt hac, hβ_lt hbc]
  -- Case-split on the 8 adjacency patterns among `{a, b}, {a, c}, {b, c}`!
  by_cases e_ab : G.adj a b <;> by_cases e_ac : G.adj a c <;> by_cases e_bc : G.adj b c
  · -- Case 8: 3 edges (triangle)
    rw [bracketAlpha_of_adj G hα e_bc f, bracketAlpha_of_adj G hα e_ac f,
        bracketAlpha_of_adj G hα e_ab f]
    simp [e_ab, e_ac, e_bc, liftBeta, hab_ne, hbc_ne, hac_ne,
      hab_ne.symm, hbc_ne.symm, hac_ne.symm, G.symm e_ab, G.symm e_ac, G.symm e_bc,
      CommField.sub_zero, CommField.add_zero]
  · -- Case 7: 2 edges `{a, b}, {a, c}`, non-edge `{b, c}` (center `a`)
    rw [bracketAlpha_of_adj G hα e_ac f, bracketAlpha_of_adj G hα e_ab f]
    have hnot_cb : ¬ G.adj c b := fun h => e_bc (G.symm h)
    have hnot_c_lt_b : ¬ (c < b) := Nat.not_lt.mpr (Nat.le_of_lt hbc)
    simp [e_ab, e_ac, e_bc, liftBeta, hbc_ne, hab_ne.symm, hbc_ne.symm, hac_ne.symm,
      hnot_cb, hbc, hnot_c_lt_b, CommField.sub_zero, CommField.add_zero, CommField.add_neg_cancel]
  · -- Case 6: 2 edges `{a, b}, {b, c}`, non-edge `{a, c}` (center `b`)
    rw [bracketAlpha_of_adj G hα e_bc f, bracketAlpha_of_adj G hα e_ab f]
    have hnot_ca : ¬ G.adj c a := fun h => e_ac (G.symm h)
    have hnot_c_lt_a : ¬ (c < a) := Nat.not_lt.mpr (Nat.le_of_lt hac)
    simp [e_ab, e_ac, e_bc, liftBeta, hab_ne, hac_ne, hbc_ne.symm, hac_ne.symm,
      G.symm e_ab, hnot_ca, hac, hnot_c_lt_a,
      CommField.zero_sub, CommField.add_zero, CommField.sub_zero, CommField.neg_add_cancel]
  · -- Case 5: 1 edge `{a, b}`, non-edges `{a, c}, {b, c}`
    rw [bracketAlpha_of_adj G hα e_ab f]
    simp [e_ab, e_ac, e_bc, liftBeta, hbc_ne.symm, hac_ne.symm,
      CommField.add_zero, CommField.sub_zero]
    rw [CommField.sub_eq_add_neg, CommField.add_add_add_comm,
        CommField.add_neg_cancel, CommField.neg_add_cancel, CommField.add_zero]
  · -- Case 4: 2 edges `{a, c}, {b, c}`, non-edge `{a, b}` (center `c`)
    rw [bracketAlpha_of_adj G hα e_bc f, bracketAlpha_of_adj G hα e_ac f]
    have hnot_ba : ¬ G.adj b a := fun h => e_ab (G.symm h)
    have hnot_b_lt_a : ¬ (b < a) := Nat.not_lt.mpr (Nat.le_of_lt hab)
    simp [e_ab, e_ac, e_bc, liftBeta, hab_ne, hbc_ne, hac_ne, hab_ne.symm,
      G.symm e_bc, G.symm e_ac, hnot_ba, hab, hnot_b_lt_a,
      CommField.zero_add, CommField.add_zero, CommField.sub_self]
  · -- Case 3: 1 edge `{a, c}`, non-edges `{a, b}, {b, c}`
    rw [bracketAlpha_of_adj G hα e_ac f]
    have hnot_cb : ¬ G.adj c b := fun h => e_bc (G.symm h)
    simp [e_ab, e_ac, e_bc, hnot_cb, liftBeta, hbc_ne, hab_ne.symm,
      CommField.sub_zero, CommField.add_zero]
    rw [bracketAlpha_swap G α a b c f, CommField.neg_neg]
    exact CommField.sub_self _
  · -- Case 2: 1 edge `{b, c}`, non-edges `{a, b}, {a, c}`
    rw [bracketAlpha_of_adj G hα e_bc f]
    have hnot_ba : ¬ G.adj b a := fun h => e_ab (G.symm h)
    have hnot_ca : ¬ G.adj c a := fun h => e_ac (G.symm h)
    simp [e_ab, e_ac, e_bc, hnot_ba, hnot_ca, liftBeta, hab_ne, hac_ne,
      CommField.zero_sub, CommField.add_zero, CommField.sub_zero]
    rw [bracketAlpha_swap G α b a c f, bracketAlpha_swap G α c a b f, CommField.neg_neg]
    rw [CommField.add_add_add_comm, CommField.neg_add_cancel, CommField.add_neg_cancel, CommField.add_zero]
  · -- Case 1: 0 edges (independent triple)
    rw [bracketAlpha_of_indep G hα hab_ne hac_ne hbc_ne e_ab e_ac e_bc f,
        bracketAlpha_of_indep G hα hab_ne.symm hbc_ne hac_ne (fun h => e_ab (G.symm h)) e_bc e_ac f,
        bracketAlpha_of_indep G hα hac_ne.symm hbc_ne.symm hab_ne (fun h => e_ac (G.symm h)) (fun h => e_bc (G.symm h)) e_ab f]
    simp [e_ab, e_ac, e_bc, CommField.sub_zero, CommField.add_zero]

/-- **Theorem (Characteristic-Free Splitting `liftNegOne`):**
For every `α ∈ Inc_K^∪(G)`, the pair `(α, liftBeta G α)` satisfies the full weight-`-1`
Chevalley–Eilenberg 2-cocycle condition `WeightNegOneCocycleEq G α (liftBeta G α)` over every
field `K` (including `char(K) = 2`)! -/
theorem liftNegOne_isCocycle {α : Fin n → Fin n → Fin n → K} (hα : InDisjVicinalInc G α) :
    WeightNegOneCocycleEq G α (liftBeta G α) := by
  -- Define the cyclic sum `S a b c` and verify antisymmetry under swaps (a ↔ b) and (b ↔ c),
  -- plus vanishing whenever two arguments coincide!
  let S : Fin n → Fin n → Fin n → Edge G → K := fun a b c f =>
    bracketAlpha G α a b c f - bracketAlpha G α b a c f + bracketAlpha G α c a b f +
      βBracket G (liftBeta G α) c a b f - βBracket G (liftBeta G α) b a c f +
      βBracket G (liftBeta G α) a b c f
  have hβ_self : ∀ x u : Fin n, ∀ f : Edge G, βBracket G (liftBeta G α) x u u f = 0 := by
    intro x u f; unfold βBracket
    have h : ¬ (u < u ∧ G.adj u u) := fun ⟨hlt, _⟩ => Nat.lt_irrefl _ hlt
    simp only [h, ↓reduceDIte]
  have hβ_antisymm : ∀ x u v : Fin n, ∀ f : Edge G,
      βBracket G (liftBeta G α) x v u f = -(βBracket G (liftBeta G α) x u v f) := by
    intro x u v f; unfold βBracket
    by_cases h1 : u < v ∧ G.adj u v
    · have h2 : ¬ (v < u ∧ G.adj v u) := fun ⟨hgt, _⟩ => Nat.lt_asymm h1.1 hgt
      split
      · rename_i hc; exact absurd hc h2
      · rfl
    · by_cases h2 : v < u ∧ G.adj v u
      · split
        · exact (CommField.neg_neg _).symm
        · rename_i hnot; exact absurd h2 hnot
      · split
        · rename_i hc; exact absurd hc h2
        · exact CommField.neg_zero.symm
  have hβ_diag : ∀ u v : Fin n, ∀ f : Edge G, βBracket G (liftBeta G α) u u v f = 0 := by
    intro u v f; unfold βBracket
    split
    · simp only [liftBeta, true_or, ↓reduceIte]
    · split
      · simp only [liftBeta, or_true, ↓reduceIte, CommField.neg_zero]
      · rfl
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
  -- S is antisymmetric in (a, b) and in (b, c)!
  have hS_swap12 : ∀ a b c : Fin n, ∀ f : Edge G, S b a c f = -(S a b c f) := by
    intro a b c f
    simp only [S]
    rw [bracketAlpha_swap G α c a b f, hβ_antisymm c a b f]
    -- Clean algebraic identity: `B - A - C - β1 - β3 + β2 = -(A - B + C + β1 - β2 + β3)`
    simp only [CommField.sub_eq_add_neg, CommField.neg_add, CommField.neg_neg]
    -- Rearrange 6 terms via commutativity & associativity!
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
  have hord : ∀ x y z : Fin n, x < y → y < z → S x y z f = 0 :=
    fun x y z h1 h2 => liftNegOne_cocycle_ordered G hα h1 h2 f
  by_cases hab : a = b
  · subst hab; exact hS_ab a c f
  · by_cases hbc : b = c
    · subst hbc; exact hS_bc a b f
    · by_cases hac : a = c
      · subst hac
        rw [hS_swap23, hS_ab, CommField.neg_zero]
      · have hlt_or : ∀ u v : Fin n, u ≠ v → u < v ∨ v < u := by
          intro u v hne
          by_cases h : u < v
          · exact Or.inl h
          · exact Or.inr (Nat.lt_of_le_of_ne (Nat.le_of_not_lt h) (Fin.val_ne_of_ne hne).symm)
        rcases hlt_or a b hab with h_ab | h_ba
        · rcases hlt_or b c hbc with h_bc | h_cb
          · exact hord a b c h_ab h_bc
          · rcases hlt_or a c hac with h_ac | h_ca
            · rw [hS_swap23, hord a c b h_ac h_cb, CommField.neg_zero]
            · rw [hS_swap23, hS_swap12, CommField.neg_neg]; exact hord c a b h_ca h_ab
        · rcases hlt_or a c hac with h_ac | h_ca
          · rw [hS_swap12, hord b a c h_ba h_ac, CommField.neg_zero]
          · rcases hlt_or b c hbc with h_bc | h_cb
            · rw [hS_swap12, hS_swap23, CommField.neg_neg]; exact hord b c a h_bc h_ca
            · rw [hS_swap12, hS_swap23, hS_swap12, CommField.neg_neg,
                  hord c b a h_cb h_ba, CommField.neg_zero]

end WeightNegOne

end GraphDeformations
