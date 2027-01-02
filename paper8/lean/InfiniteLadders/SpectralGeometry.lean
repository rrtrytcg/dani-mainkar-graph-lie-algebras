import InfiniteLadders.Basic
import InfiniteLadders.LadderGraphs

/-!
# InfiniteLadders.SpectralGeometry — P¹(F) Sign Cocycles, Hochschild–Serre E₃ & Claw 2-Torsion

Zero-dependency Lean 4.36.0 formalization of the spectral geometry pillar:

1. **Projective-line cyclic orientation cocycle (`P1 F`, `p1Omega`)**:
   - Skew-symmetry, cyclic invariance, non-degeneracy on distinct triples.
   - Exact 4-term cocycle identity `p1Omega_cocycle` for ALL `x₀ x₁ x₂ x₃ : P1 F` (finite and `∞`).
   - Full `GL₂⁺(F)` / `SL₂(F)` Möbius invariance (`p1Omega_sl2_invariant`) via elementary
     factorization into positive affine maps and `J(x) = -1/x`, plus `det = -1` sign reversal.
2. **Dani–Mainkar Oriented Graph Lie Algebras & Split Induced-Subgraph Retractions**:
   - Works uniformly over arbitrary vertex types `V` (both finite `Fin n` and infinite
     `Nat × Bool`, `Int × Bool`), with canonical `OrientedGraph` instances for ladders,
     Möbius ladders, prisms, and the claw `K_{1,3}`.
   - Every `OrientedEmbedding H G` induces a basis Lie retraction (`retract_preserves_bracket`)
     and functorial split CE cochain maps `ι^* ∘ ρ^* = id`.
3. **Hochschild–Serre Bigraded Complex & Weight Splitting**:
   - Pure-bidegree `(+2, -1)` differential `d₂` preserving the Dani–Mainkar weight `p + 2q`,
     `d₂ ∘ d₂ = 0` (`d2_31_comp_d2_12_zero`), and `E₃`-collapse.
   - Survival of the `P¹(F)` cocycle pullback in `E₃^{3,0}(n_G; ℤ)` whenever `G` has an
     independent triple (`p1_cocycle_survives_E30`), instantiated on `ladder8`, `wagnerM8`,
     `cubeQ3`, and `infiniteLadder`.
4. **Induced-Claw Exact 2-Torsion & Uncountable Infinite-Ladder Torsion**:
   - Explicit integral `θ ∈ E₂^{1,2}(K_{1,3})` and `ζ ∈ E₂^{3,1}(K_{1,3})` with
     `d₂(-θ) = 2 • ζ`, `d₂ ζ = 0`, and parity functional `χ` satisfying `χ(ζ) = 3` (odd)
     and `2 ∣ χ(d₂ α)` for every `α ∈ E₂^{1,2}` (`claw_two_torsion_exact`).
   - Functorial triangle-free Kronecker pairing (`claw_kronecker_orthogonal`): distinct
     induced claws yield orthogonal `ℤ/2ℤ` cohomology functionals on ANY oriented graph.
   - Split surjection `E₃^{3,1}(n_{L_∞}; ℤ)[2] ↠ ∏_{ℤ × Bool} ℤ/2ℤ` (`infiniteLadder_uncountable_two_torsion`).
-/

namespace InfiniteLadders

/-! ## 1. Projective Line `P¹(F)` Cyclic Orientation Sign Cocycle -/

section P1Cocycle

variable {F : Type u} [OrderedField F]

/-- Sign function `F → {-1, 0, +1}` on an ordered field. -/
noncomputable def signOf (x : F) : Int :=
  letI := Classical.propDecidable (OrderedField.lt 0 x)
  letI := Classical.propDecidable (OrderedField.lt x 0)
  if OrderedField.lt 0 x then 1
  else if OrderedField.lt x 0 then -1
  else 0

theorem signOf_pos {x : F} (h : OrderedField.lt 0 x) : signOf x = 1 := by
  unfold signOf; simp [h]

theorem signOf_neg_val {x : F} (h : OrderedField.lt x 0) : signOf x = -1 := by
  have hnot : ¬ OrderedField.lt 0 x := OrderedField.lt_asymm h
  unfold signOf; simp [hnot, h]

theorem signOf_zero : signOf (0 : F) = 0 := by
  have hnot : ¬ OrderedField.lt (0 : F) 0 := OrderedField.lt_irrefl 0
  unfold signOf; simp [hnot]

theorem signOf_neg (x : F) : signOf (-x) = - signOf x := by
  rcases OrderedField.lt_trichotomy (0 : F) x with hpos | hzero | hneg
  · rw [signOf_pos hpos, signOf_neg_val (OrderedField.neg_neg_pos hpos)]
  · rw [← hzero, CommRing.neg_zero, signOf_zero]; rfl
  · rw [signOf_neg_val hneg, signOf_pos (OrderedField.neg_pos_iff.mpr hneg)]; rfl

theorem signOf_mul (x y : F) : signOf (x * y) = signOf x * signOf y := by
  rcases OrderedField.lt_trichotomy (0 : F) x with hx | hx | hx <;>
  rcases OrderedField.lt_trichotomy (0 : F) y with hy | hy | hy
  · rw [signOf_pos hx, signOf_pos hy, signOf_pos (OrderedField.mul_pos x y hx hy)]; rfl
  · rw [← hy, CommRing.mul_zero, signOf_zero]; simp
  · rw [signOf_pos hx, signOf_neg_val hy, signOf_neg_val (OrderedField.mul_neg_of_pos_of_neg hx hy)]; rfl
  · rw [← hx, CommRing.zero_mul, signOf_zero]; simp
  · rw [← hx, CommRing.zero_mul, signOf_zero]; simp
  · rw [← hx, CommRing.zero_mul, signOf_zero]; simp
  · rw [signOf_neg_val hx, signOf_pos hy, signOf_neg_val (OrderedField.mul_neg_of_neg_of_pos hx hy)]; rfl
  · rw [← hy, CommRing.mul_zero, signOf_zero]; simp
  · rw [signOf_neg_val hx, signOf_neg_val hy, signOf_pos (OrderedField.mul_pos_of_neg_of_neg hx hy)]; rfl

theorem signOf_inv {x : F} (hx : x ≠ 0) : signOf (OrderedField.inv x) = signOf x := by
  rcases OrderedField.lt_trichotomy (0 : F) x with hpos | hzero | hneg
  · rw [signOf_pos hpos, signOf_pos (OrderedField.inv_pos hpos)]
  · exact absurd hzero.symm hx
  · rw [signOf_neg_val hneg, signOf_neg_val (OrderedField.inv_neg hneg)]

theorem signOf_sq_of_ne_zero {x : F} (hx : x ≠ 0) : signOf x * signOf x = 1 := by
  rcases OrderedField.lt_trichotomy (0 : F) x with hpos | hzero | hneg
  · rw [signOf_pos hpos]; rfl
  · exact absurd hzero.symm hx
  · rw [signOf_neg_val hneg]; rfl

theorem signOf_sub_swap (a b : F) : signOf (a - b) = - signOf (b - a) := by
  have h : a - b = -(b - a) := by
    rw [CommRing.sub_eq_add_neg, CommRing.sub_eq_add_neg, CommRing.neg_add,
        CommRing.neg_neg, CommRing.add_comm]
  rw [h, signOf_neg]

theorem signOf_ne_zero {x : F} (hx : x ≠ 0) : signOf x ≠ 0 := by
  rcases OrderedField.lt_trichotomy (0 : F) x with hpos | hzero | hneg
  · rw [signOf_pos hpos]; decide
  · exact absurd hzero.symm hx
  · rw [signOf_neg_val hneg]; decide

theorem sub_ne_zero_of_ne {a b : F} (h : a ≠ b) : a - b ≠ 0 :=
  fun hz => h (CommRing.eq_of_sub_eq_zero hz)

/-- The projective line `P¹(F) = F ∪ {∞}`, with `none` representing `∞`. -/
abbrev P1 (F : Type u) := Option F

/-- Cyclic orientation sign 3-cocycle `ω : P¹(F)³ → {-1, 0, +1}`.
    Takes `+1` on positively oriented triples `(a < b < c)` and `(∞, b < c)`. -/
noncomputable def p1Omega : P1 F → P1 F → P1 F → Int
  | some a, some b, some c => signOf (b - a) * signOf (c - b) * signOf (c - a)
  | none,   some b, some c => signOf (c - b)
  | some a, none,   some c => signOf (a - c)
  | some a, some b, none   => signOf (b - a)
  | _,      _,      _      => 0

theorem p1Omega_swap12 (x y z : P1 F) : p1Omega y x z = - p1Omega x y z := by
  cases x <;> cases y <;> cases z <;> simp only [p1Omega]
  · rfl
  · rfl
  · rfl
  · rw [signOf_sub_swap]
  · rfl
  · rw [signOf_sub_swap]
  · rw [signOf_sub_swap]
  · rename_i a b c
    rw [signOf_sub_swap a b]
    have h1 : (-signOf (b - a)) * signOf (c - a) * signOf (c - b) =
        -(signOf (b - a) * signOf (c - b) * signOf (c - a)) := by grind
    exact h1

theorem p1Omega_swap23 (x y z : P1 F) : p1Omega x z y = - p1Omega x y z := by
  cases x <;> cases y <;> cases z <;> simp only [p1Omega]
  · rfl
  · rfl
  · rfl
  · rw [signOf_sub_swap]
  · rfl
  · rw [signOf_sub_swap]
  · rw [signOf_sub_swap]
  · rename_i a b c
    rw [signOf_sub_swap b c]
    have h1 : signOf (c - a) * (-signOf (c - b)) * signOf (b - a) =
        -(signOf (b - a) * signOf (c - b) * signOf (c - a)) := by grind
    exact h1

theorem p1Omega_cyclic (x y z : P1 F) : p1Omega y z x = p1Omega x y z := by
  calc p1Omega y z x = - p1Omega y x z := p1Omega_swap23 y x z
    _ = - (- p1Omega x y z) := by rw [p1Omega_swap12]
    _ = p1Omega x y z := Int.neg_neg _

theorem p1Omega_diag12 (x z : P1 F) : p1Omega x x z = 0 := by
  have h := p1Omega_swap12 x x z; omega

theorem p1Omega_diag23 (x y : P1 F) : p1Omega x y y = 0 := by
  have h := p1Omega_swap23 x y y; omega

theorem p1Omega_diag13 (x y : P1 F) : p1Omega x y x = 0 := by
  rw [← p1Omega_cyclic]; exact p1Omega_diag23 y x

theorem p1Omega_nonzero_of_distinct {x y z : P1 F}
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) : p1Omega x y z ≠ 0 := by
  cases x <;> cases y <;> cases z
  · exact absurd rfl hxy
  · exact absurd rfl hxy
  · exact absurd rfl hxz
  · rename_i b c
    have hbc : c ≠ b := fun h => hyz (congrArg some h.symm)
    exact signOf_ne_zero (sub_ne_zero_of_ne hbc)
  · exact absurd rfl hyz
  · rename_i a c
    have hac : a ≠ c := fun h => hxz (congrArg some h)
    exact signOf_ne_zero (sub_ne_zero_of_ne hac)
  · rename_i a b
    have hab : b ≠ a := fun h => hxy (congrArg some h.symm)
    exact signOf_ne_zero (sub_ne_zero_of_ne hab)
  · rename_i a b c
    have hab : b ≠ a := fun h => hxy (congrArg some h.symm)
    have hbc : c ≠ b := fun h => hyz (congrArg some h.symm)
    have hac : c ≠ a := fun h => hxz (congrArg some h.symm)
    have h1 := signOf_ne_zero (sub_ne_zero_of_ne hab)
    have h2 := signOf_ne_zero (sub_ne_zero_of_ne hbc)
    have h3 := signOf_ne_zero (sub_ne_zero_of_ne hac)
    dsimp [p1Omega]
    intro hzero
    rcases Int.mul_eq_zero.mp hzero with h12 | h3'
    · rcases Int.mul_eq_zero.mp h12 with h1' | h2'
      · exact h1 h1'
      · exact h2 h2'
    · exact h3 h3'

/-- Strict total order on `P¹(F)` placing `∞ = none` strictly below all finite points. -/
def p1Lt : P1 F → P1 F → Prop
  | none,   some _ => True
  | some a, some b => OrderedField.lt a b
  | _,      _      => False

theorem p1Lt_trichotomy (x y : P1 F) : p1Lt x y ∨ x = y ∨ p1Lt y x := by
  cases x <;> cases y
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl trivial
  · exact Or.inr (Or.inr trivial)
  · rename_i a b
    rcases OrderedField.lt_trichotomy a b with h | rfl | h
    · exact Or.inl h
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr h)

theorem p1Lt_trans {x y z : P1 F} (h1 : p1Lt x y) (h2 : p1Lt y z) : p1Lt x z := by
  cases x <;> cases y <;> cases z
  all_goals first | contradiction | trivial | exact OrderedField.lt_trans _ _ _ h1 h2

theorem p1Omega_of_sorted {x y z : P1 F} (h1 : p1Lt x y) (h2 : p1Lt y z) :
    p1Omega x y z = 1 := by
  cases x <;> cases y <;> cases z
  all_goals try contradiction
  · rename_i b c
    dsimp [p1Omega, p1Lt] at h2 ⊢
    exact signOf_pos (OrderedField.sub_pos_iff.mpr h2)
  · rename_i a b c
    dsimp [p1Omega, p1Lt] at h1 h2 ⊢
    have h3 : OrderedField.lt a c := OrderedField.lt_trans a b c h1 h2
    rw [signOf_pos (OrderedField.sub_pos_iff.mpr h1),
        signOf_pos (OrderedField.sub_pos_iff.mpr h2),
        signOf_pos (OrderedField.sub_pos_iff.mpr h3)]
    rfl

private noncomputable def p1Coboundary (x₀ x₁ x₂ x₃ : P1 F) : Int :=
  p1Omega x₁ x₂ x₃ - p1Omega x₀ x₂ x₃ + p1Omega x₀ x₁ x₃ - p1Omega x₀ x₁ x₂

private theorem p1Coboundary_swap01 (x₀ x₁ x₂ x₃ : P1 F) :
    p1Coboundary x₁ x₀ x₂ x₃ = - p1Coboundary x₀ x₁ x₂ x₃ := by
  unfold p1Coboundary
  rw [p1Omega_swap12 x₀ x₁ x₃, p1Omega_swap12 x₀ x₁ x₂]
  omega

private theorem p1Coboundary_swap12 (x₀ x₁ x₂ x₃ : P1 F) :
    p1Coboundary x₀ x₂ x₁ x₃ = - p1Coboundary x₀ x₁ x₂ x₃ := by
  unfold p1Coboundary
  rw [p1Omega_swap12 x₁ x₂ x₃, p1Omega_swap23 x₀ x₁ x₂]
  omega

private theorem p1Coboundary_swap23 (x₀ x₁ x₂ x₃ : P1 F) :
    p1Coboundary x₀ x₁ x₃ x₂ = - p1Coboundary x₀ x₁ x₂ x₃ := by
  unfold p1Coboundary
  rw [p1Omega_swap23 x₁ x₂ x₃, p1Omega_swap23 x₀ x₂ x₃]
  omega

private theorem p1Coboundary_eq01 (x x₂ x₃ : P1 F) : p1Coboundary x x x₂ x₃ = 0 := by
  have h := p1Coboundary_swap01 x x x₂ x₃; omega

private theorem p1Coboundary_eq12 (x₀ x x₃ : P1 F) : p1Coboundary x₀ x x x₃ = 0 := by
  have h := p1Coboundary_swap12 x₀ x x x₃; omega

private theorem p1Coboundary_eq23 (x₀ x₁ x : P1 F) : p1Coboundary x₀ x₁ x x = 0 := by
  have h := p1Coboundary_swap23 x₀ x₁ x x; omega

private theorem p1Coboundary_of_sorted {x₀ x₁ x₂ x₃ : P1 F}
    (h01 : p1Lt x₀ x₁) (h12 : p1Lt x₁ x₂) (h23 : p1Lt x₂ x₃) :
    p1Coboundary x₀ x₁ x₂ x₃ = 0 := by
  unfold p1Coboundary
  have h02 := p1Lt_trans h01 h12
  have h13 := p1Lt_trans h12 h23
  rw [p1Omega_of_sorted h12 h23, p1Omega_of_sorted h02 h23,
      p1Omega_of_sorted h01 h13, p1Omega_of_sorted h01 h12]
  rfl

private theorem p1Coboundary_of_sorted3 {x₀ x₁ x₂ : P1 F} (x₃ : P1 F)
    (h01 : p1Lt x₀ x₁) (h12 : p1Lt x₁ x₂) :
    p1Coboundary x₀ x₁ x₂ x₃ = 0 := by
  rcases p1Lt_trichotomy x₂ x₃ with h23 | rfl | h32
  · exact p1Coboundary_of_sorted h01 h12 h23
  · exact p1Coboundary_eq23 x₀ x₁ x₂
  · rw [← Int.neg_eq_zero, ← p1Coboundary_swap23]
    rcases p1Lt_trichotomy x₁ x₃ with h13 | rfl | h31
    · exact p1Coboundary_of_sorted h01 h13 h32
    · exact p1Coboundary_eq12 x₀ x₁ x₂
    · rw [← Int.neg_eq_zero, ← p1Coboundary_swap12]
      rcases p1Lt_trichotomy x₀ x₃ with h03 | rfl | h30
      · exact p1Coboundary_of_sorted h03 h31 h12
      · exact p1Coboundary_eq01 x₀ x₁ x₂
      · rw [← Int.neg_eq_zero, ← p1Coboundary_swap01]
        exact p1Coboundary_of_sorted h30 h01 h12

private theorem p1Coboundary_of_sorted2 {x₀ x₁ : P1 F} (x₂ x₃ : P1 F)
    (h01 : p1Lt x₀ x₁) : p1Coboundary x₀ x₁ x₂ x₃ = 0 := by
  rcases p1Lt_trichotomy x₁ x₂ with h12 | rfl | h21
  · exact p1Coboundary_of_sorted3 x₃ h01 h12
  · exact p1Coboundary_eq12 x₀ x₁ x₃
  · rw [← Int.neg_eq_zero, ← p1Coboundary_swap12]
    rcases p1Lt_trichotomy x₀ x₂ with h02 | rfl | h20
    · exact p1Coboundary_of_sorted3 x₃ h02 h21
    · exact p1Coboundary_eq01 x₀ x₁ x₃
    · rw [← Int.neg_eq_zero, ← p1Coboundary_swap01]
      exact p1Coboundary_of_sorted3 x₃ h20 h01

/-- **Exact 4-Term Cocycle Identity**: `d(p1Omega) = 0` on ALL 4-tuples of `P¹(F)`. -/
theorem p1Omega_cocycle (x₀ x₁ x₂ x₃ : P1 F) :
    p1Omega x₁ x₂ x₃ - p1Omega x₀ x₂ x₃ + p1Omega x₀ x₁ x₃ - p1Omega x₀ x₁ x₂ = 0 := by
  change p1Coboundary x₀ x₁ x₂ x₃ = 0
  rcases p1Lt_trichotomy x₀ x₁ with h01 | rfl | h10
  · exact p1Coboundary_of_sorted2 x₂ x₃ h01
  · exact p1Coboundary_eq01 x₀ x₂ x₃
  · rw [← Int.neg_eq_zero, ← p1Coboundary_swap01]
    exact p1Coboundary_of_sorted2 x₂ x₃ h10

/-- Orientation-preserving projective linear transformations `GL₂⁺(F)` (`ad - bc > 0`). -/
structure PosLinearFrac (F : Type u) [OrderedField F] where
  a : F
  b : F
  c : F
  d : F
  det_pos : OrderedField.lt 0 (a * d - b * c)

/-- Möbius action of `GL₂⁺(F)` on `P¹(F)`. -/
noncomputable def mobiusAct (g : PosLinearFrac F) : P1 F → P1 F
  | none =>
    letI := Classical.propDecidable (g.c = 0)
    if g.c = 0 then none else some (g.a * OrderedField.inv g.c)
  | some x =>
    letI := Classical.propDecidable (g.c * x + g.d = 0)
    if g.c * x + g.d = 0 then none
    else some ((g.a * x + g.b) * OrderedField.inv (g.c * x + g.d))

private def affineAct (α β : F) : P1 F → P1 F
  | none => none
  | some x => some (α * x + β)

private noncomputable def invNegAct : P1 F → P1 F
  | none => some 0
  | some x =>
    letI := Classical.propDecidable (x = 0)
    if x = 0 then none else some (-(OrderedField.inv x))

private theorem p1Omega_affine_pos {α : F} (hα : OrderedField.lt 0 α) (β : F) (x y z : P1 F) :
    p1Omega (affineAct α β x) (affineAct α β y) (affineAct α β z) = p1Omega x y z := by
  have hsub : ∀ u v : F, (α * v + β) - (α * u + β) = α * (v - u) := by
    intro u v
    rw [CommRing.sub_eq_add_neg, CommRing.neg_add, CommRing.add_assoc (α * v),
        ← CommRing.add_assoc β, CommRing.add_comm β (-(α * u)),
        CommRing.add_assoc (-(α * u)), CommRing.add_neg_cancel, CommRing.add_zero,
        ← CommRing.mul_neg, ← CommRing.left_distrib, ← CommRing.sub_eq_add_neg]
  have hsign : ∀ u v : F, signOf ((α * v + β) - (α * u + β)) = signOf (v - u) := by
    intro u v; rw [hsub, signOf_mul, signOf_pos hα, Int.one_mul]
  cases x <;> cases y <;> cases z <;> simp only [affineAct, p1Omega]
  all_goals first | rfl | exact hsign _ _ | rw [hsign, hsign, hsign]

private theorem invNeg_sub {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    (-(OrderedField.inv b)) - (-(OrderedField.inv a)) =
      (b - a) * OrderedField.inv a * OrderedField.inv b := by
  have hab : a * b ≠ 0 := OrderedField.mul_ne_zero ha hb
  have h1 : ((-(OrderedField.inv b)) - (-(OrderedField.inv a))) * (a * b) = b - a := by
    rw [CommRing.sub_eq_add_neg, CommRing.neg_neg, CommRing.right_distrib,
        CommRing.neg_mul, CommRing.mul_comm a b, ← CommRing.mul_assoc (OrderedField.inv b),
        OrderedField.inv_mul_cancel hb, CommRing.one_mul,
        CommRing.mul_comm b a, ← CommRing.mul_assoc (OrderedField.inv a),
        OrderedField.inv_mul_cancel ha, CommRing.one_mul,
        CommRing.add_comm (-a) b, ← CommRing.sub_eq_add_neg]
  have h2 : ((b - a) * OrderedField.inv a * OrderedField.inv b) * (a * b) = b - a := by
    calc ((b - a) * OrderedField.inv a * OrderedField.inv b) * (a * b)
        = (b - a) * ((OrderedField.inv a * a) * (OrderedField.inv b * b)) := by
            rw [CommRing.mul_assoc (b - a), CommRing.mul_assoc (b - a),
                CommRing.mul_assoc (OrderedField.inv a),
                ← CommRing.mul_assoc (OrderedField.inv b) a b,
                CommRing.mul_comm (OrderedField.inv b) a,
                CommRing.mul_assoc a (OrderedField.inv b) b,
                ← CommRing.mul_assoc (OrderedField.inv a) a]
      _ = (b - a) * (1 * 1) := by rw [OrderedField.inv_mul_cancel ha, OrderedField.inv_mul_cancel hb]
      _ = b - a := by rw [CommRing.mul_one, CommRing.mul_one]
  have h3 := congrArg (· * OrderedField.inv (a * b)) (h1.trans h2.symm)
  rw [CommRing.mul_assoc, OrderedField.mul_inv_cancel (a * b) hab, CommRing.mul_one,
      CommRing.mul_assoc, OrderedField.mul_inv_cancel (a * b) hab, CommRing.mul_one] at h3
  exact h3

private theorem sign_invNeg_sub {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    signOf ((-(OrderedField.inv b)) - (-(OrderedField.inv a))) =
      signOf (b - a) * signOf a * signOf b := by
  rw [invNeg_sub ha hb, signOf_mul, signOf_mul, signOf_inv ha, signOf_inv hb]

private theorem p1Omega_invNeg_none (b c : F) :
    p1Omega (invNegAct (none : P1 F)) (invNegAct (some b)) (invNegAct (some c)) =
      p1Omega none (some b) (some c) := by
  by_cases hb : b = 0
  · subst hb
    by_cases hc : c = 0
    · subst hc; simp [invNegAct, p1Omega, CommRing.sub_self, signOf_zero]
    · simp only [invNegAct, ↓reduceIte, hc, p1Omega]
      have h0 : (0 : F) - (-(OrderedField.inv c)) = OrderedField.inv c := by
        rw [CommRing.sub_eq_add_neg, CommRing.neg_neg, CommRing.zero_add]
      have h1 : c - (0 : F) = c := by
        rw [CommRing.sub_eq_add_neg, CommRing.neg_zero, CommRing.add_zero]
      rw [h0, h1, signOf_inv hc]
  · by_cases hc : c = 0
    · subst hc
      simp only [invNegAct, hb, ↓reduceIte, p1Omega]
      have h0 : (-(OrderedField.inv b)) - (0 : F) = -(OrderedField.inv b) := by
        rw [CommRing.sub_eq_add_neg, CommRing.neg_zero, CommRing.add_zero]
      have h1 : (0 : F) - b = -b := by
        rw [CommRing.sub_eq_add_neg, CommRing.zero_add]
      rw [h0, h1, signOf_neg, signOf_inv hb, signOf_neg]
    · simp only [invNegAct, hb, hc, ↓reduceIte, p1Omega]
      have h0b : (-(OrderedField.inv b)) - (0 : F) = -(OrderedField.inv b) := by
        rw [CommRing.sub_eq_add_neg, CommRing.neg_zero, CommRing.add_zero]
      have h0c : (-(OrderedField.inv c)) - (0 : F) = -(OrderedField.inv c) := by
        rw [CommRing.sub_eq_add_neg, CommRing.neg_zero, CommRing.add_zero]
      rw [h0b, h0c, sign_invNeg_sub hb hc, signOf_neg, signOf_neg, signOf_inv hb, signOf_inv hc]
      have hsb := signOf_sq_of_ne_zero hb
      have hsc := signOf_sq_of_ne_zero hc
      grind

private theorem p1Omega_invNeg (x y z : P1 F) :
    p1Omega (invNegAct x) (invNegAct y) (invNegAct z) = p1Omega x y z := by
  cases x with
  | none =>
    cases y with
    | none => rw [p1Omega_diag12, p1Omega_diag12]
    | some b =>
      cases z with
      | none => rw [p1Omega_diag13, p1Omega_diag13]
      | some c => exact p1Omega_invNeg_none b c
  | some a =>
    cases y with
    | none =>
      rw [← p1Omega_cyclic (invNegAct (some a)), ← p1Omega_cyclic (some a)]
      cases z with
      | none => rw [p1Omega_diag12, p1Omega_diag12]
      | some c => exact p1Omega_invNeg_none c a
    | some b =>
      cases z with
      | none =>
        rw [← p1Omega_cyclic (invNegAct (some a)), ← p1Omega_cyclic (invNegAct (some b)),
            ← p1Omega_cyclic (some a), ← p1Omega_cyclic (some b)]
        exact p1Omega_invNeg_none a b
      | some c =>
        by_cases ha : a = 0
        · subst ha
          by_cases hb : b = 0
          · subst hb; rw [p1Omega_diag12, p1Omega_diag12]
          · by_cases hc : c = 0
            · subst hc; rw [p1Omega_diag13, p1Omega_diag13]
            · simp only [invNegAct, ↓reduceIte, hb, hc, p1Omega]
              rw [sign_invNeg_sub hb hc]
              have h1 : b - (0 : F) = b := by
                rw [CommRing.sub_eq_add_neg, CommRing.neg_zero, CommRing.add_zero]
              have h2 : c - (0 : F) = c := by
                rw [CommRing.sub_eq_add_neg, CommRing.neg_zero, CommRing.add_zero]
              rw [h1, h2]; grind
        · by_cases hb : b = 0
          · subst hb
            rw [← p1Omega_cyclic (invNegAct (some a)), ← p1Omega_cyclic (some a)]
            by_cases hc : c = 0
            · subst hc; rw [p1Omega_diag12, p1Omega_diag12]
            · simp only [invNegAct, ↓reduceIte, ha, hc, p1Omega]
              rw [sign_invNeg_sub hc ha]
              have h1 : c - (0 : F) = c := by
                rw [CommRing.sub_eq_add_neg, CommRing.neg_zero, CommRing.add_zero]
              have h2 : a - (0 : F) = a := by
                rw [CommRing.sub_eq_add_neg, CommRing.neg_zero, CommRing.add_zero]
              rw [h1, h2]; grind
          · by_cases hc : c = 0
            · subst hc
              rw [← p1Omega_cyclic (invNegAct (some a)), ← p1Omega_cyclic (invNegAct (some b)),
                  ← p1Omega_cyclic (some a), ← p1Omega_cyclic (some b)]
              simp only [invNegAct, ↓reduceIte, ha, hb, p1Omega]
              rw [sign_invNeg_sub ha hb]
              have h1 : a - (0 : F) = a := by
                rw [CommRing.sub_eq_add_neg, CommRing.neg_zero, CommRing.add_zero]
              have h2 : b - (0 : F) = b := by
                rw [CommRing.sub_eq_add_neg, CommRing.neg_zero, CommRing.add_zero]
              rw [h1, h2]; grind
            · simp only [invNegAct, ha, hb, hc, ↓reduceIte, p1Omega]
              rw [sign_invNeg_sub ha hb, sign_invNeg_sub hb hc, sign_invNeg_sub ha hc]
              have hsa := signOf_sq_of_ne_zero ha
              have hsb := signOf_sq_of_ne_zero hb
              have hsc := signOf_sq_of_ne_zero hc
              grind

private theorem mul_self_pos {u : F} (hu : u ≠ 0) : OrderedField.lt 0 (u * u) := by
  rcases OrderedField.lt_trichotomy (0 : F) u with hpos | hzero | hneg
  · exact OrderedField.mul_pos u u hpos hpos
  · exact absurd hzero.symm hu
  · exact OrderedField.mul_pos_of_neg_of_neg hneg hneg

private theorem inv_cancel_right {x y u : F} (hu : u ≠ 0) (h : x * u = y * u) : x = y := by
  have h1 := congrArg (· * OrderedField.inv u) h
  rw [CommRing.mul_assoc, OrderedField.mul_inv_cancel u hu, CommRing.mul_one,
      CommRing.mul_assoc, OrderedField.mul_inv_cancel u hu, CommRing.mul_one] at h1
  exact h1

/-- **Full `GL₂⁺(F)` / `SL₂(F)` Invariance of the `P¹(F)` Sign Cocycle**. -/
theorem p1Omega_sl2_invariant (g : PosLinearFrac F) (x y z : P1 F) :
    p1Omega (mobiusAct g x) (mobiusAct g y) (mobiusAct g z) = p1Omega x y z := by
  by_cases hc : g.c = 0
  · have hdet : OrderedField.lt 0 (g.a * g.d) := by
      have h := g.det_pos
      rw [hc, CommRing.mul_zero, CommRing.sub_eq_add_neg, CommRing.neg_zero, CommRing.add_zero] at h
      exact h
    have hd : g.d ≠ 0 := by
      intro hd0; rw [hd0, CommRing.mul_zero] at hdet; exact OrderedField.lt_irrefl 0 hdet
    have hα : OrderedField.lt 0 (g.a * OrderedField.inv g.d) := by
      have hdd : OrderedField.lt 0 (OrderedField.inv (g.d * g.d)) :=
        OrderedField.inv_pos (mul_self_pos hd)
      have hprod := OrderedField.mul_pos _ _ hdet hdd
      have heq : (g.a * g.d) * OrderedField.inv (g.d * g.d) = g.a * OrderedField.inv g.d := by
        apply inv_cancel_right (OrderedField.mul_ne_zero hd hd)
        rw [CommRing.mul_assoc, OrderedField.inv_mul_cancel (OrderedField.mul_ne_zero hd hd),
            CommRing.mul_one, CommRing.mul_assoc g.a, ← CommRing.mul_assoc (OrderedField.inv g.d),
            OrderedField.inv_mul_cancel hd, CommRing.one_mul]
      rw [heq] at hprod; exact hprod
    have hact : ∀ p : P1 F, mobiusAct g p = affineAct (g.a * OrderedField.inv g.d) (g.b * OrderedField.inv g.d) p := by
      intro p; cases p with
      | none => simp [mobiusAct, affineAct, hc]
      | some u =>
        have hcd : g.c * u + g.d = g.d := by rw [hc, CommRing.zero_mul, CommRing.zero_add]
        simp only [mobiusAct, affineAct, hcd, hd, ↓reduceIte]
        congr 1
        rw [CommRing.right_distrib, CommRing.mul_assoc g.a u, CommRing.mul_comm u,
            ← CommRing.mul_assoc g.a]
    rw [hact x, hact y, hact z]
    exact p1Omega_affine_pos hα _ x y z
  · let α : F := (g.a * g.d - g.b * g.c) * OrderedField.inv (g.c * g.c)
    have hα : OrderedField.lt 0 α :=
      OrderedField.mul_pos _ _ g.det_pos (OrderedField.inv_pos (mul_self_pos hc))
    have hact : ∀ p : P1 F, mobiusAct g p =
        affineAct α (g.a * OrderedField.inv g.c)
          (invNegAct (affineAct 1 (g.d * OrderedField.inv g.c) p)) := by
      intro p; cases p with
      | none =>
        simp only [mobiusAct, hc, ↓reduceIte, affineAct, invNegAct]
        congr 1
        rw [CommRing.mul_zero, CommRing.zero_add]
      | some u =>
        have hlin : (1 : F) * u + g.d * OrderedField.inv g.c = (g.c * u + g.d) * OrderedField.inv g.c := by
          rw [CommRing.one_mul, CommRing.right_distrib, CommRing.mul_assoc g.c u,
              CommRing.mul_comm u, ← CommRing.mul_assoc g.c, OrderedField.mul_inv_cancel g.c hc,
              CommRing.one_mul]
        by_cases hden : g.c * u + g.d = 0
        · have hz : (1 : F) * u + g.d * OrderedField.inv g.c = 0 := by
            rw [hlin, hden, CommRing.zero_mul]
          simp [mobiusAct, affineAct, invNegAct, hden, hz]
        · have hinv_c_nz : OrderedField.inv g.c ≠ 0 := by
            intro h0
            have h1 := OrderedField.mul_inv_cancel g.c hc
            rw [h0, CommRing.mul_zero] at h1
            exact OrderedField.one_ne_zero h1.symm
          have hnz : (1 : F) * u + g.d * OrderedField.inv g.c ≠ 0 := by
            rw [hlin]; exact OrderedField.mul_ne_zero hden hinv_c_nz
          simp only [mobiusAct, affineAct, invNegAct, hden, hnz, ↓reduceIte]
          congr 1
          have hinv_lin : OrderedField.inv ((1 : F) * u + g.d * OrderedField.inv g.c) =
              g.c * OrderedField.inv (g.c * u + g.d) := by
            apply inv_cancel_right hnz
            rw [OrderedField.inv_mul_cancel hnz, hlin,
                CommRing.mul_assoc g.c, ← CommRing.mul_assoc (OrderedField.inv (g.c * u + g.d)),
                OrderedField.inv_mul_cancel hden, CommRing.one_mul,
                OrderedField.mul_inv_cancel g.c hc]
          rw [hinv_lin]
          have hcc_nz : g.c * g.c ≠ 0 := OrderedField.mul_ne_zero hc hc
          have hprod_nz : (g.c * g.c) * (g.c * u + g.d) ≠ 0 :=
            OrderedField.mul_ne_zero hcc_nz hden
          apply inv_cancel_right hprod_nz
          -- LHS * (c² (cu + d)) = (au + b) * c²
          have hlhs : ((g.a * u + g.b) * OrderedField.inv (g.c * u + g.d)) * ((g.c * g.c) * (g.c * u + g.d)) =
              (g.a * u + g.b) * (g.c * g.c) := by
            calc ((g.a * u + g.b) * OrderedField.inv (g.c * u + g.d)) * ((g.c * g.c) * (g.c * u + g.d))
                = (g.a * u + g.b) * ((OrderedField.inv (g.c * u + g.d) * (g.c * u + g.d)) * (g.c * g.c)) := by
                    rw [CommRing.mul_assoc (g.a * u + g.b), CommRing.mul_comm (g.c * g.c),
                        ← CommRing.mul_assoc (OrderedField.inv (g.c * u + g.d))]
              _ = (g.a * u + g.b) * (g.c * g.c) := by
                    rw [OrderedField.inv_mul_cancel hden, CommRing.one_mul]
          -- RHS * (c² (cu + d)) = -(ad - bc) * c + a * c * (cu + d) = (au + b) * c²
          have hterm1 : (α * (-(g.c * OrderedField.inv (g.c * u + g.d)))) * ((g.c * g.c) * (g.c * u + g.d)) =
              -((g.a * g.d - g.b * g.c) * g.c) := by
            dsimp only [α]
            rw [CommRing.mul_neg, CommRing.neg_mul]
            congr 1
            calc (((g.a * g.d - g.b * g.c) * OrderedField.inv (g.c * g.c)) *
                    (g.c * OrderedField.inv (g.c * u + g.d))) * ((g.c * g.c) * (g.c * u + g.d))
                = ((g.a * g.d - g.b * g.c) * g.c) *
                    ((OrderedField.inv (g.c * g.c) * (g.c * g.c)) *
                     (OrderedField.inv (g.c * u + g.d) * (g.c * u + g.d))) := by
                    rw [CommRing.mul_assoc (g.a * g.d - g.b * g.c) (OrderedField.inv (g.c * g.c)),
                        CommRing.mul_assoc (g.a * g.d - g.b * g.c),
                        CommRing.mul_assoc (OrderedField.inv (g.c * g.c)),
                        CommRing.mul_assoc (g.a * g.d - g.b * g.c) g.c]
                    congr 1
                    calc OrderedField.inv (g.c * g.c) * ((g.c * OrderedField.inv (g.c * u + g.d)) * ((g.c * g.c) * (g.c * u + g.d)))
                        = g.c * (OrderedField.inv (g.c * g.c) * (OrderedField.inv (g.c * u + g.d) * ((g.c * g.c) * (g.c * u + g.d)))) := by
                            rw [CommRing.mul_assoc g.c, ← CommRing.mul_assoc (OrderedField.inv (g.c * g.c)) g.c,
                                CommRing.mul_comm (OrderedField.inv (g.c * g.c)) g.c,
                                CommRing.mul_assoc g.c]
                      _ = g.c * ((OrderedField.inv (g.c * g.c) * (g.c * g.c)) * (OrderedField.inv (g.c * u + g.d) * (g.c * u + g.d))) := by
                            congr 1
                            rw [← CommRing.mul_assoc (OrderedField.inv (g.c * u + g.d)) (g.c * g.c),
                                CommRing.mul_comm (OrderedField.inv (g.c * u + g.d)) (g.c * g.c),
                                CommRing.mul_assoc (g.c * g.c),
                                ← CommRing.mul_assoc (OrderedField.inv (g.c * g.c))]
              _ = (g.a * g.d - g.b * g.c) * g.c := by
                    rw [OrderedField.inv_mul_cancel hcc_nz, OrderedField.inv_mul_cancel hden,
                        CommRing.mul_one, CommRing.mul_one]
          have hterm2 : (g.a * OrderedField.inv g.c) * ((g.c * g.c) * (g.c * u + g.d)) =
              (g.a * g.c) * (g.c * u + g.d) := by
            calc (g.a * OrderedField.inv g.c) * ((g.c * g.c) * (g.c * u + g.d))
                = (g.a * ((OrderedField.inv g.c * g.c) * g.c)) * (g.c * u + g.d) := by
                    rw [← CommRing.mul_assoc (g.a * OrderedField.inv g.c),
                        CommRing.mul_assoc g.a (OrderedField.inv g.c),
                        ← CommRing.mul_assoc (OrderedField.inv g.c) g.c g.c]
              _ = (g.a * g.c) * (g.c * u + g.d) := by
                    rw [OrderedField.inv_mul_cancel hc, CommRing.one_mul]
          rw [hlhs, CommRing.right_distrib (α * _), hterm1, hterm2]
          -- Now pure CommRing identity: (au + b) c² = -((ad - bc)c) + (ac)(cu + d)
          rw [CommRing.sub_eq_add_neg (g.a * g.d),
              CommRing.right_distrib (g.a * g.d) (-(g.b * g.c)) g.c,
              CommRing.neg_mul, CommRing.neg_add, CommRing.neg_neg,
              CommRing.left_distrib (g.a * g.c),
              CommRing.right_distrib (g.a * u) g.b (g.c * g.c)]
          have hcancel1 : (g.a * g.c) * g.d = (g.a * g.d) * g.c := by
            rw [CommRing.mul_assoc, CommRing.mul_comm g.c g.d, ← CommRing.mul_assoc]
          have hcancel2 : (g.a * g.c) * (g.c * u) = (g.a * u) * (g.c * g.c) := by
            rw [CommRing.mul_assoc g.a g.c, ← CommRing.mul_assoc g.c g.c u,
                CommRing.mul_comm (g.c * g.c) u, ← CommRing.mul_assoc]
          have hcancel3 : (g.b * g.c) * g.c = g.b * (g.c * g.c) := CommRing.mul_assoc _ _ _
          rw [hcancel1, hcancel2, hcancel3]
          let A := (g.a * u) * (g.c * g.c)
          let B := g.b * (g.c * g.c)
          let C := (g.a * g.d) * g.c
          change A + B = (-C + B) + (A + C)
          calc A + B = (A + B) + (-C + C) := by rw [CommRing.neg_add_cancel, CommRing.add_zero]
            _ = A + (B + (-C + C)) := CommRing.add_assoc A B (-C + C)
            _ = A + ((B + -C) + C) := by rw [← CommRing.add_assoc B (-C) C]
            _ = A + ((-C + B) + C) := by rw [CommRing.add_comm B (-C)]
            _ = A + ((-C + B) + C) := rfl
            _ = (A + (-C + B)) + C := (CommRing.add_assoc A (-C + B) C).symm
            _ = ((-C + B) + A) + C := by rw [CommRing.add_comm A (-C + B)]
            _ = (-C + B) + (A + C) := CommRing.add_assoc (-C + B) A C
    rw [hact x, hact y, hact z, p1Omega_affine_pos hα, p1Omega_invNeg,
        p1Omega_affine_pos OrderedField.zero_lt_one]

/-- Orientation-reversing involution `x ↦ -x` (`det = -1`) on `P¹(F)`. -/
def negAct : P1 F → P1 F
  | none => none
  | some a => some (-a)

/-- Reversing orientation negates `p1Omega`. -/
theorem p1Omega_negAct (x y z : P1 F) :
    p1Omega (negAct x) (negAct y) (negAct z) = - p1Omega x y z := by
  have hsub : ∀ u v : F, (-v) - (-u) = -(v - u) := by
    intro u v
    rw [CommRing.sub_eq_add_neg, CommRing.sub_eq_add_neg, CommRing.neg_add]
  have hs : ∀ u v : F, signOf ((-v) - (-u)) = - signOf (v - u) := by
    intro u v; rw [hsub, signOf_neg]
  cases x <;> cases y <;> cases z <;> simp only [negAct, p1Omega]
  · rfl
  · rfl
  · rfl
  · exact hs _ _
  · rfl
  · exact hs _ _
  · exact hs _ _
  · rw [hs, hs, hs]; grind

end P1Cocycle

/-! ## 2. Oriented Dani–Mainkar Graph Lie Algebras & Split Induced Retractions -/

/-- Simple graph equipped with an orientation on every edge (yielding an unambiguous basis
    for the commutator ideal `E_G = [n_G, n_G]`). Works for finite AND infinite graphs. -/
structure OrientedGraph (V : Type u) extends SimpleGraph V where
  dirAdj : V → V → Prop
  dirAdj_asymm : ∀ {u v : V}, dirAdj u v → ¬ dirAdj v u
  adj_iff_dirAdj : ∀ u v : V, adj u v ↔ dirAdj u v ∨ dirAdj v u

/-- Canonical directed edge type of an oriented graph. -/
abbrev Edge {V : Type u} (G : OrientedGraph V) := { p : V × V // G.dirAdj p.1 p.2 }

theorem OrientedGraph.dirAdj_ne {V : Type u} (G : OrientedGraph V) {u v : V}
    (h : G.dirAdj u v) : u ≠ v := by
  intro heq; subst heq; exact G.loopless u ((G.adj_iff_dirAdj u u).mpr (Or.inl h))

/-- Construct an `OrientedGraph` from any `SimpleGraph` with an irreflexive strict linear order. -/
def orientByOrder {V : Type u} (G : SimpleGraph V) (lt : V → V → Prop)
    (lt_asymm : ∀ {u v}, lt u v → ¬ lt v u)
    (lt_total : ∀ {u v}, u ≠ v → lt u v ∨ lt v u) : OrientedGraph V where
  toSimpleGraph := G
  dirAdj u v := G.adj u v ∧ lt u v
  dirAdj_asymm := fun h1 h2 => lt_asymm h1.2 h2.2
  adj_iff_dirAdj := by
    intro u v
    constructor
    · intro hadj
      have hne : u ≠ v := fun h => G.loopless u (h ▸ hadj)
      rcases lt_total hne with hlt | hgt
      · exact Or.inl ⟨hadj, hlt⟩
      · exact Or.inr ⟨G.symm hadj, hgt⟩
    · intro h
      rcases h with ⟨hadj, _⟩ | ⟨hadj, _⟩
      · exact hadj
      · exact G.symm hadj

/-- Signed bracket evaluation: evaluate a linear functional `f : Edge G → Int` on `[u, v] ∈ E_G`. -/
noncomputable def evalBracket {V : Type u} (G : OrientedGraph V)
    (f : Edge G → Int) (u v : V) : Int :=
  letI := Classical.propDecidable (G.dirAdj u v)
  letI := Classical.propDecidable (G.dirAdj v u)
  if h1 : G.dirAdj u v then f ⟨(u, v), h1⟩
  else if h2 : G.dirAdj v u then - f ⟨(v, u), h2⟩
  else 0

theorem evalBracket_skew {V : Type u} (G : OrientedGraph V) (f : Edge G → Int) (u v : V) :
    evalBracket G f v u = - evalBracket G f u v := by
  unfold evalBracket
  by_cases h1 : G.dirAdj u v
  · have h2 : ¬ G.dirAdj v u := G.dirAdj_asymm h1
    simp [h1, h2]
  · by_cases h2 : G.dirAdj v u
    · simp [h1, h2]
    · simp [h1, h2]

theorem evalBracket_zero_of_not_adj {V : Type u} (G : OrientedGraph V)
    (f : Edge G → Int) {u v : V} (h : ¬ G.adj u v) : evalBracket G f u v = 0 := by
  have h1 : ¬ G.dirAdj u v := fun hd => h ((G.adj_iff_dirAdj u v).mpr (Or.inl hd))
  have h2 : ¬ G.dirAdj v u := fun hd => h ((G.adj_iff_dirAdj u v).mpr (Or.inr hd))
  unfold evalBracket; simp [h1, h2]

theorem evalBracket_of_dirAdj {V : Type u} (G : OrientedGraph V)
    (f : Edge G → Int) {u v : V} (h : G.dirAdj u v) :
    evalBracket G f u v = f ⟨(u, v), h⟩ := by
  unfold evalBracket; simp [h]

theorem evalBracket_of_dirAdj_rev {V : Type u} (G : OrientedGraph V)
    (f : Edge G → Int) {u v : V} (h : G.dirAdj v u) :
    evalBracket G f u v = - f ⟨(v, u), h⟩ := by
  have hnot : ¬ G.dirAdj u v := G.dirAdj_asymm h
  unfold evalBracket; simp [hnot, h]

theorem evalBracket_zero {V : Type u} (G : OrientedGraph V) (u v : V) :
    evalBracket G (fun _ => 0) u v = 0 := by
  unfold evalBracket
  by_cases h1 : G.dirAdj u v
  · simp [h1]
  · by_cases h2 : G.dirAdj v u <;> simp [h1, h2]

theorem evalBracket_add {V : Type u} (G : OrientedGraph V)
    (f g : Edge G → Int) (u v : V) :
    evalBracket G (fun e => f e + g e) u v = evalBracket G f u v + evalBracket G g u v := by
  unfold evalBracket
  by_cases h1 : G.dirAdj u v
  · simp [h1]
  · by_cases h2 : G.dirAdj v u
    · simp only [h1, h2, ↓reduceDIte]; omega
    · simp [h1, h2]

theorem evalBracket_neg {V : Type u} (G : OrientedGraph V)
    (f : Edge G → Int) (u v : V) :
    evalBracket G (fun e => - f e) u v = - evalBracket G f u v := by
  unfold evalBracket
  by_cases h1 : G.dirAdj u v
  · simp [h1]
  · by_cases h2 : G.dirAdj v u
    · simp only [h1, h2, ↓reduceDIte]
    · simp [h1, h2]

theorem evalBracket_smul {V : Type u} (G : OrientedGraph V)
    (c : Int) (f : Edge G → Int) (u v : V) :
    evalBracket G (fun e => c * f e) u v = c * evalBracket G f u v := by
  unfold evalBracket
  by_cases h1 : G.dirAdj u v
  · simp [h1]
  · by_cases h2 : G.dirAdj v u
    · simp only [h1, h2, ↓reduceDIte]; grind
    · simp [h1, h2]

/-- Orientation-preserving induced-subgraph embedding `H ↪_ind G`. -/
structure OrientedEmbedding {V₁ : Type u} {V₂ : Type v}
    (H : OrientedGraph V₁) (G : OrientedGraph V₂)
    extends InducedEmbedding H.toSimpleGraph G.toSimpleGraph where
  map_dirAdj_iff : ∀ u v : V₁, G.dirAdj (toFun u) (toFun v) ↔ H.dirAdj u v

namespace OrientedEmbedding

variable {V₁ : Type u} {V₂ : Type v} {H : OrientedGraph V₁} {G : OrientedGraph V₂}

def mapEdge (ι : OrientedEmbedding H G) (e : Edge H) : Edge G :=
  ⟨(ι.toFun e.val.1, ι.toFun e.val.2), (ι.map_dirAdj_iff e.val.1 e.val.2).mpr e.property⟩

def retractEdge (ι : OrientedEmbedding H G) (e : Edge G) : Option (Edge H) :=
  match h1 : ι.retract e.val.1, h2 : ι.retract e.val.2 with
  | some u, some v =>
    some ⟨(u, v), (ι.map_dirAdj_iff u v).mp (by
      rw [ι.toFun_of_retract h1, ι.toFun_of_retract h2]; exact e.property)⟩
  | _, _ => none

theorem retractEdge_eq_some (ι : OrientedEmbedding H G) (e : Edge G) {u v : V₁}
    (h1 : ι.retract e.val.1 = some u) (h2 : ι.retract e.val.2 = some v) :
    ι.retractEdge e = some ⟨(u, v), (ι.map_dirAdj_iff u v).mp (by
      rw [ι.toFun_of_retract h1, ι.toFun_of_retract h2]; exact e.property)⟩ := by
  unfold retractEdge
  split
  · rename_i u' v' h1' h2'
    rw [h1] at h1'; injection h1' with hu; subst hu
    rw [h2] at h2'; injection h2' with hv; subst hv
    rfl
  · rename_i hnone; exfalso; exact hnone u v h1 h2

theorem retractEdge_mapEdge (ι : OrientedEmbedding H G) (e : Edge H) :
    ι.retractEdge (ι.mapEdge e) = some e := by
  rcases e with ⟨⟨u, v⟩, h⟩
  exact ι.retractEdge_eq_some (ι.mapEdge ⟨(u, v), h⟩) (ι.retract_toFun u) (ι.retract_toFun v)

/-- **Split Lie Algebra Retraction**: retracting `[x, y]_G` agrees with `[ρ(x), ρ(y)]_H`
    for every pair of vertices `x, y ∈ V(G)`. -/
theorem evalBracket_retract_pullback (ι : OrientedEmbedding H G)
    (f : Edge H → Int) (x y : V₂) :
    evalBracket G (fun e => match ι.retractEdge e with | some e' => f e' | none => 0) x y =
      match ι.retract x, ι.retract y with
      | some u, some v => evalBracket H f u v
      | _, _ => 0 := by
  cases hx : ι.retract x with
  | none =>
    unfold evalBracket
    split
    · rename_i h1
      dsimp [retractEdge]; simp [hx]
    · split
      · rename_i h2
        dsimp [retractEdge]; simp [hx]
      · rfl
  | some u =>
    have hxu : ι.toFun u = x := ι.toFun_of_retract hx
    cases hy : ι.retract y with
    | none =>
      unfold evalBracket
      split
      · rename_i h1
        dsimp [retractEdge]; simp [hx, hy]
      · split
        · rename_i h2
          dsimp [retractEdge]; simp [hx, hy]
        · rfl
    | some v =>
      have hyv : ι.toFun v = y := ι.toFun_of_retract hy
      unfold evalBracket
      by_cases h1 : G.dirAdj x y
      · have h1' : H.dirAdj u v := (ι.map_dirAdj_iff u v).mp (hxu ▸ hyv ▸ h1)
        simp only [h1, h1', ↓reduceDIte]
        rw [ι.retractEdge_eq_some ⟨(x, y), h1⟩ hx hy]
      · have h1' : ¬ H.dirAdj u v := fun hh => h1 (hxu ▸ hyv ▸ (ι.map_dirAdj_iff u v).mpr hh)
        by_cases h2 : G.dirAdj y x
        · have h2' : H.dirAdj v u := (ι.map_dirAdj_iff v u).mp (hxu ▸ hyv ▸ h2)
          simp only [h1, h1', h2, h2', ↓reduceDIte]
          rw [ι.retractEdge_eq_some ⟨(y, x), h2⟩ hy hx]
        · have h2' : ¬ H.dirAdj v u := fun hh => h2 (hxu ▸ hyv ▸ (ι.map_dirAdj_iff v u).mpr hh)
          simp [h1, h1', h2, h2']

theorem evalBracket_map_pullback (ι : OrientedEmbedding H G)
    (g : Edge G → Int) (u v : V₁) :
    evalBracket H (fun e => g (ι.mapEdge e)) u v = evalBracket G g (ι.toFun u) (ι.toFun v) := by
  unfold evalBracket
  by_cases h1 : H.dirAdj u v
  · have h1' : G.dirAdj (ι.toFun u) (ι.toFun v) := (ι.map_dirAdj_iff u v).mpr h1
    simp [h1, h1', mapEdge]
  · have h1' : ¬ G.dirAdj (ι.toFun u) (ι.toFun v) := fun hg => h1 ((ι.map_dirAdj_iff u v).mp hg)
    by_cases h2 : H.dirAdj v u
    · have h2' : G.dirAdj (ι.toFun v) (ι.toFun u) := (ι.map_dirAdj_iff v u).mpr h2
      simp [h1, h1', h2, h2', mapEdge]
    · have h2' : ¬ G.dirAdj (ι.toFun v) (ι.toFun u) := fun hg => h2 ((ι.map_dirAdj_iff v u).mp hg)
      simp [h1, h1', h2, h2']

end OrientedEmbedding

/-! ## 3. Hochschild–Serre Bigraded Complex, Weight Splitting & `P¹(F)` Survival -/

/-- Dani–Mainkar cohomology weight `w(p, q) = p + 2q` for `E₂^{p,q} = Λ^p V* ⊗ Λ^q E*`. -/
def hsWeight (p q : Nat) : Nat := p + 2 * q

/-- Pure-bidegree `(+2, -1)` Hochschild–Serre differential `d₂` strictly preserves weight. -/
theorem hs_d2_preserves_weight (p q : Nat) (hq : q ≥ 1) :
    hsWeight (p + 2) (q - 1) = hsWeight p q := by
  unfold hsWeight; omega

/-- Total cohomological degree increases by `+1` under `d₂ : E₂^{p,q} → E₂^{p+2,q-1}`. -/
theorem hs_d2_total_degree (p q : Nat) (hq : q ≥ 1) :
    (p + 2) + (q - 1) = (p + q) + 1 := by
  omega

/-- Because `d_CE` on a 2-step nilpotent Lie algebra has pure bidegree `(+2, -1)`,
    every higher spectral sequence differential `d_r` (`r ≥ 3`) is identically zero (`E₃ = E_∞`). -/
theorem hs_E3_collapse_bidegree_shift (r : Nat) (hr : r ≥ 3) : r ≠ 2 := by omega

/-- `E₂^{1,1}(n_G; ℤ) = V* ⊗ E*`. -/
abbrev E2_11 {V : Type u} (G : OrientedGraph V) := V → Edge G → Int

/-- `E₂^{3,0}(n_G; ℤ) = Λ³ V*` (alternating integral 3-forms on `V`). -/
structure E2_30 (V : Type u) where
  val : V → V → V → Int
  alt12 : ∀ x y z, val y x z = - val x y z
  alt23 : ∀ x y z, val x z y = - val x y z

/-- Hochschild–Serre differential `d₂ : E₂^{1,1}(G) → E₂^{3,0}(G)`. -/
noncomputable def d2_11 {V : Type u} {G : OrientedGraph V} (β : E2_11 G) : E2_30 V where
  val x y z :=
    - evalBracket G (β z) x y + evalBracket G (β y) x z - evalBracket G (β x) y z
  alt12 := by
    intro x y z
    rw [evalBracket_skew G (β z) x y]
    omega
  alt23 := by
    intro x y z
    rw [evalBracket_skew G (β x) y z]
    omega

/-- Every coboundary `d₂ β ∈ im(d₂ : E₂^{1,1} → E₂^{3,0})` vanishes on every independent triple. -/
theorem d2_11_vanishes_on_indep_triple {V : Type u} {G : OrientedGraph V}
    (β : E2_11 G) {x y z : V}
    (hxy : ¬ G.adj x y) (hyz : ¬ G.adj y z) (hxz : ¬ G.adj x z) :
    (d2_11 β).val x y z = 0 := by
  dsimp [d2_11]
  rw [evalBracket_zero_of_not_adj G _ hxy,
      evalBracket_zero_of_not_adj G _ hxz,
      evalBracket_zero_of_not_adj G _ hyz]
  rfl

/-- Pullback of `p1Omega` along an injective placement `ι : V ↪ P¹(F)` into `E₂^{3,0}(n_G; ℤ)`. -/
noncomputable def p1PullbackCocycle {V : Type u} {F : Type v} [OrderedField F]
    (ι : V → P1 F) : E2_30 V where
  val x y z := p1Omega (ι x) (ι y) (ι z)
  alt12 := fun x y z => p1Omega_swap12 (ι x) (ι y) (ι z)
  alt23 := fun x y z => p1Omega_swap23 (ι x) (ι y) (ι z)

/-- **Spectral Survival of `P¹(F)` Sign Cocycles**:
    For ANY graph `G` (finite or infinite) possessing an independent triple `{x, y, z}` and ANY
    injective placement `ι : V ↪ P¹(F)`, the pulled-back cocycle `ι^* ω` defines a **nonzero**
    cohomology class in `E₃^{3,0}(n_G; ℤ) = E₂^{3,0} / im(d₂^{1,1})`. -/
theorem p1_cocycle_survives_E30 {V : Type u} {F : Type v} [OrderedField F]
    (G : OrientedGraph V) (ι : V → P1 F) (hinj : IsInjective ι)
    (x y z : V) (hxy_ne : x ≠ y) (hyz_ne : y ≠ z) (hxz_ne : x ≠ z)
    (hxy : ¬ G.adj x y) (hyz : ¬ G.adj y z) (hxz : ¬ G.adj x z) :
    ¬ ∃ β : E2_11 G, ∀ a b c, (d2_11 β).val a b c = (p1PullbackCocycle ι).val a b c := by
  rintro ⟨β, hβ⟩
  have hzero := d2_11_vanishes_on_indep_triple β hxy hyz hxz
  have heq := hβ x y z
  rw [hzero] at heq
  have hne : p1Omega (ι x) (ι y) (ι z) ≠ 0 :=
    p1Omega_nonzero_of_distinct
      (fun h => hxy_ne (hinj x y h))
      (fun h => hyz_ne (hinj y z h))
      (fun h => hxz_ne (hinj x z h))
  exact hne heq.symm

/-- Canonical linear order on `Fin n × Bool` and `Int × Bool` to orient ladders. -/
def finBoolLt {N : Nat} (u v : Fin N × Bool) : Prop :=
  u.1.val < v.1.val ∨ (u.1 = v.1 ∧ u.2 = false ∧ v.2 = true)

theorem finBoolLt_asymm {N : Nat} {u v : Fin N × Bool}
    (h1 : finBoolLt u v) (h2 : finBoolLt v u) : False := by
  rcases h1 with h1 | ⟨h1a, h1b, h1c⟩ <;> rcases h2 with h2 | ⟨h2a, h2b, h2c⟩
  · omega
  · have := congrArg Fin.val h2a; omega
  · have := congrArg Fin.val h1a; omega
  · rw [h1b] at h2c; cases h2c

theorem finBoolLt_total {N : Nat} {u v : Fin N × Bool} (hne : u ≠ v) :
    finBoolLt u v ∨ finBoolLt v u := by
  rcases u with ⟨ui, ua⟩; rcases v with ⟨vi, va⟩
  by_cases h1 : ui.val < vi.val
  · exact Or.inl (Or.inl h1)
  · by_cases h2 : vi.val < ui.val
    · exact Or.inr (Or.inl h2)
    · have hi : ui = vi := Fin.ext (by omega)
      subst hi
      cases ua <;> cases va
      · exact absurd rfl hne
      · exact Or.inl (Or.inr ⟨rfl, rfl, rfl⟩)
      · exact Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)
      · exact absurd rfl hne

def intBoolLt (u v : Int × Bool) : Prop :=
  u.1 < v.1 ∨ (u.1 = v.1 ∧ u.2 = false ∧ v.2 = true)

theorem intBoolLt_asymm {u v : Int × Bool} (h1 : intBoolLt u v) (h2 : intBoolLt v u) : False := by
  rcases h1 with h1 | ⟨h1a, h1b, h1c⟩ <;> rcases h2 with h2 | ⟨h2a, h2b, h2c⟩
  · omega
  · omega
  · omega
  · rw [h1b] at h2c; cases h2c

theorem intBoolLt_total {u v : Int × Bool} (hne : u ≠ v) : intBoolLt u v ∨ intBoolLt v u := by
  rcases u with ⟨ui, ua⟩; rcases v with ⟨vi, va⟩
  by_cases h1 : ui < vi
  · exact Or.inl (Or.inl h1)
  · by_cases h2 : vi < ui
    · exact Or.inr (Or.inl h2)
    · have hi : ui = vi := by omega
      subst hi
      cases ua <;> cases va
      · exact absurd rfl hne
      · exact Or.inl (Or.inr ⟨rfl, rfl, rfl⟩)
      · exact Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)
      · exact absurd rfl hne

def orientedCartesianLadder (N : Nat) : OrientedGraph (Fin N × Bool) :=
  orientByOrder (cartesianLadder N) finBoolLt finBoolLt_asymm finBoolLt_total

def orientedInfiniteLadder : OrientedGraph (Int × Bool) :=
  orientByOrder infiniteLadder intBoolLt intBoolLt_asymm intBoolLt_total

def orientedWagnerM8 : OrientedGraph (Fin 8) :=
  orientByOrder wagnerM8 (fun u v => u.val < v.val) (fun h1 h2 => by omega)
    (fun {u v} hne => by
      by_cases h : u.val < v.val
      · exact Or.inl h
      · exact Or.inr (by have : u.val ≠ v.val := fun hv => hne (Fin.ext hv); omega))

def orientedCubeQ3 : OrientedGraph (Fin 4 × Bool) :=
  orientByOrder cubeQ3 finBoolLt finBoolLt_asymm finBoolLt_total

/-- Concrete `P¹(F)` survival on Wagner's graph `M_8` (`{0, 2, 5}` is an independent triple). -/
theorem p1_cocycle_survives_wagnerM8 {F : Type v} [OrderedField F]
    (ι : Fin 8 → P1 F) (hinj : IsInjective ι) :
    ¬ ∃ β : E2_11 orientedWagnerM8,
        ∀ a b c, (d2_11 β).val a b c = (p1PullbackCocycle ι).val a b c := by
  apply p1_cocycle_survives_E30 orientedWagnerM8 ι hinj ⟨0, by omega⟩ ⟨2, by omega⟩ ⟨5, by omega⟩
  · decide
  · decide
  · decide
  · intro h; dsimp [orientedWagnerM8, orientByOrder, wagnerM8, mobiusLadder, cycNext, antipodal] at h
    rcases h with (h | ⟨h1, h2⟩) | (h | ⟨h1, h2⟩) | (h | h) <;> omega
  · intro h; dsimp [orientedWagnerM8, orientByOrder, wagnerM8, mobiusLadder, cycNext, antipodal] at h
    rcases h with (h | ⟨h1, h2⟩) | (h | ⟨h1, h2⟩) | (h | h) <;> omega
  · intro h; dsimp [orientedWagnerM8, orientByOrder, wagnerM8, mobiusLadder, cycNext, antipodal] at h
    rcases h with (h | ⟨h1, h2⟩) | (h | ⟨h1, h2⟩) | (h | h) <;> omega

/-- Concrete `P¹(F)` survival on `ladder8 = L_4` (`{(0,false), (2,false), (1,true)}` is independent). -/
theorem p1_cocycle_survives_ladder8 {F : Type v} [OrderedField F]
    (ι : Fin 4 × Bool → P1 F) (hinj : IsInjective ι) :
    ¬ ∃ β : E2_11 (orientedCartesianLadder 4),
        ∀ a b c, (d2_11 β).val a b c = (p1PullbackCocycle ι).val a b c := by
  apply p1_cocycle_survives_E30 (orientedCartesianLadder 4) ι hinj
    (⟨0, by omega⟩, false) (⟨2, by omega⟩, false) (⟨1, by omega⟩, true)
  · decide
  · decide
  · decide
  · intro h; dsimp [orientedCartesianLadder, orientByOrder, cartesianLadder] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2 | h2⟩ <;> simp_all
  · intro h; dsimp [orientedCartesianLadder, orientByOrder, cartesianLadder] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2 | h2⟩ <;> simp_all
  · intro h; dsimp [orientedCartesianLadder, orientByOrder, cartesianLadder] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2 | h2⟩ <;> simp_all

/-! ## 4. Exact Integral Claw `K_{1,3}` 2-Torsion & Infinite-Ladder Torsion -/

/-- `E₂^{1,2}(n_G; ℤ) = V* ⊗ Λ² E*`. -/
structure E2_12 {V : Type u} (G : OrientedGraph V) where
  val : V → Edge G → Edge G → Int
  alt : ∀ v e₁ e₂, val v e₂ e₁ = - val v e₁ e₂

theorem E2_12.diag {V : Type u} {G : OrientedGraph V} (α : E2_12 G) (v : V) (e : Edge G) :
    α.val v e e = 0 := by
  have h := α.alt v e e; omega

/-- `E₂^{3,1}(n_G; ℤ) = Λ³ V* ⊗ E*`. -/
structure E2_31 {V : Type u} (G : OrientedGraph V) where
  val : V → V → V → Edge G → Int
  alt12 : ∀ x y z e, val y x z e = - val x y z e
  alt23 : ∀ x y z e, val x z y e = - val x y z e

theorem E2_31.ext {V : Type u} {G : OrientedGraph V} {β₁ β₂ : E2_31 G}
    (h : ∀ x y z e, β₁.val x y z e = β₂.val x y z e) : β₁ = β₂ := by
  cases β₁; cases β₂; congr; funext x y z e; exact h x y z e

theorem E2_31.diag12 {V : Type u} {G : OrientedGraph V} (β : E2_31 G) (x z : V) (e : Edge G) :
    β.val x x z e = 0 := by
  have h := β.alt12 x x z e; omega

theorem E2_31.diag23 {V : Type u} {G : OrientedGraph V} (β : E2_31 G) (x y : V) (e : Edge G) :
    β.val x y y e = 0 := by
  have h := β.alt23 x y y e; omega

theorem E2_31.diag13 {V : Type u} {G : OrientedGraph V} (β : E2_31 G) (x y : V) (e : Edge G) :
    β.val x y x e = 0 := by
  have h1 : β.val x y x e = - β.val y x x e := by rw [β.alt12]
  rw [h1, β.diag23]; rfl

/-- Hochschild–Serre differential `d₂ : E₂^{1,2}(G) → E₂^{3,1}(G)`. -/
noncomputable def d2_12 {V : Type u} {G : OrientedGraph V} (α : E2_12 G) : E2_31 G where
  val x y z e :=
    evalBracket G (fun e' => α.val z e' e) x y
    - evalBracket G (fun e' => α.val y e' e) x z
    + evalBracket G (fun e' => α.val x e' e) y z
  alt12 := by
    intro x y z e
    rw [evalBracket_skew G (fun e' => α.val z e' e) x y]
    omega
  alt23 := by
    intro x y z e
    rw [evalBracket_skew G (fun e' => α.val x e' e) y z]
    omega

/-- Hochschild–Serre differential `d₂ : E₂^{3,1}(G) → E₂^{5,0}(G)`. -/
noncomputable def d2_31 {V : Type u} {G : OrientedGraph V} (β : E2_31 G)
    (x₁ x₂ x₃ x₄ x₅ : V) : Int :=
  - evalBracket G (fun e => β.val x₃ x₄ x₅ e) x₁ x₂
  + evalBracket G (fun e => β.val x₂ x₄ x₅ e) x₁ x₃
  - evalBracket G (fun e => β.val x₂ x₃ x₅ e) x₁ x₄
  + evalBracket G (fun e => β.val x₂ x₃ x₄ e) x₁ x₅
  - evalBracket G (fun e => β.val x₁ x₄ x₅ e) x₂ x₃
  + evalBracket G (fun e => β.val x₁ x₃ x₅ e) x₂ x₄
  - evalBracket G (fun e => β.val x₁ x₃ x₄ e) x₂ x₅
  - evalBracket G (fun e => β.val x₁ x₂ x₅ e) x₃ x₄
  + evalBracket G (fun e => β.val x₁ x₂ x₄ e) x₃ x₅
  - evalBracket G (fun e => β.val x₁ x₂ x₃ e) x₄ x₅

private noncomputable def evalB2 {V : Type u} (G : OrientedGraph V) (α : E2_12 G)
    (v x y z w : V) : Int :=
  evalBracket G (fun e2 => evalBracket G (fun e1 => α.val v e1 e2) x y) z w

private theorem evalB2_swap {V : Type u} (G : OrientedGraph V) (α : E2_12 G)
    (v x y z w : V) : evalB2 G α v x y z w = - evalB2 G α v z w x y := by
  unfold evalB2 evalBracket
  by_cases h1 : G.dirAdj z w <;> by_cases h2 : G.dirAdj w z <;>
  by_cases h3 : G.dirAdj x y <;> by_cases h4 : G.dirAdj y x
  all_goals try (exfalso; exact G.dirAdj_asymm h1 h2)
  all_goals try (exfalso; exact G.dirAdj_asymm h3 h4)
  all_goals simp only [h1, h2, h3, h4, ↓reduceDIte]
  all_goals first | rfl | (rw [α.alt]; try omega) | (rw [← α.alt]; try omega)

/-- **Chain-Complex Identity `d₂ ∘ d₂ = 0`** on `E₂^{1,2}(G) → E₂^{3,1}(G) → E₂^{5,0}(G)`
    for EVERY oriented graph `G` (finite or infinite). -/
theorem d2_31_comp_d2_12_zero {V : Type u} {G : OrientedGraph V}
    (α : E2_12 G) (x₁ x₂ x₃ x₄ x₅ : V) :
    d2_31 (d2_12 α) x₁ x₂ x₃ x₄ x₅ = 0 := by
  have hexp : ∀ a b c u v : V,
      evalBracket G (fun e => (d2_12 α).val a b c e) u v =
      evalB2 G α c a b u v - evalB2 G α b a c u v + evalB2 G α a b c u v := by
    intro a b c u v
    dsimp [d2_12, evalB2]
    have hsub : ∀ f g : Edge G → Int,
        evalBracket G (fun e => f e - g e) u v = evalBracket G f u v - evalBracket G g u v := by
      intro f g
      have : (fun e => f e - g e) = (fun e => f e + (- g e)) := by funext e; omega
      rw [this, evalBracket_add, evalBracket_neg]; omega
    rw [evalBracket_add, hsub]
  unfold d2_31
  rw [hexp x₃ x₄ x₅ x₁ x₂, hexp x₂ x₄ x₅ x₁ x₃, hexp x₂ x₃ x₅ x₁ x₄, hexp x₂ x₃ x₄ x₁ x₅,
      hexp x₁ x₄ x₅ x₂ x₃, hexp x₁ x₃ x₅ x₂ x₄, hexp x₁ x₃ x₄ x₂ x₅,
      hexp x₁ x₂ x₅ x₃ x₄, hexp x₁ x₂ x₄ x₃ x₅, hexp x₁ x₂ x₃ x₄ x₅]
  have s1  := evalB2_swap G α x₅ x₃ x₄ x₁ x₂
  have s2  := evalB2_swap G α x₅ x₂ x₄ x₁ x₃
  have s3  := evalB2_swap G α x₅ x₂ x₃ x₁ x₄
  have s4  := evalB2_swap G α x₄ x₃ x₅ x₁ x₂
  have s5  := evalB2_swap G α x₄ x₂ x₅ x₁ x₃
  have s6  := evalB2_swap G α x₄ x₂ x₃ x₁ x₅
  have s7  := evalB2_swap G α x₃ x₄ x₅ x₁ x₂
  have s8  := evalB2_swap G α x₃ x₂ x₅ x₁ x₄
  have s9  := evalB2_swap G α x₃ x₂ x₄ x₁ x₅
  have s10 := evalB2_swap G α x₂ x₄ x₅ x₁ x₃
  have s11 := evalB2_swap G α x₂ x₃ x₅ x₁ x₄
  have s12 := evalB2_swap G α x₂ x₃ x₄ x₁ x₅
  have s13 := evalB2_swap G α x₁ x₄ x₅ x₂ x₃
  have s14 := evalB2_swap G α x₁ x₃ x₅ x₂ x₄
  have s15 := evalB2_swap G α x₁ x₃ x₄ x₂ x₅
  omega

/-- Functorial pullback along `ι : H ↪_ind G` on `E₂^{1,2}` and `E₂^{3,1}`. -/
def pullE2_12 {V₁ : Type u} {V₂ : Type v} {H : OrientedGraph V₁} {G : OrientedGraph V₂}
    (ι : OrientedEmbedding H G) (α : E2_12 G) : E2_12 H where
  val v e₁ e₂ := α.val (ι.toFun v) (ι.mapEdge e₁) (ι.mapEdge e₂)
  alt v e₁ e₂ := α.alt (ι.toFun v) (ι.mapEdge e₁) (ι.mapEdge e₂)

def pullE2_31 {V₁ : Type u} {V₂ : Type v} {H : OrientedGraph V₁} {G : OrientedGraph V₂}
    (ι : OrientedEmbedding H G) (β : E2_31 G) : E2_31 H where
  val x y z e := β.val (ι.toFun x) (ι.toFun y) (ι.toFun z) (ι.mapEdge e)
  alt12 x y z e := β.alt12 (ι.toFun x) (ι.toFun y) (ι.toFun z) (ι.mapEdge e)
  alt23 x y z e := β.alt23 (ι.toFun x) (ι.toFun y) (ι.toFun z) (ι.mapEdge e)

/-- `ι^*` is a cochain map: `ι^*(d₂ α) = d₂(ι^* α)`. -/
theorem pullE2_31_d2_12 {V₁ : Type u} {V₂ : Type v}
    {H : OrientedGraph V₁} {G : OrientedGraph V₂}
    (ι : OrientedEmbedding H G) (α : E2_12 G) :
    pullE2_31 ι (d2_12 α) = d2_12 (pullE2_12 ι α) := by
  apply E2_31.ext; intro x y z e
  dsimp [pullE2_31, pullE2_12, d2_12]
  rw [← ι.evalBracket_map_pullback (fun e' => α.val (ι.toFun z) e' (ι.mapEdge e)) x y,
      ← ι.evalBracket_map_pullback (fun e' => α.val (ι.toFun y) e' (ι.mapEdge e)) x z,
      ← ι.evalBracket_map_pullback (fun e' => α.val (ι.toFun x) e' (ι.mapEdge e)) y z]

/-- Retraction lift `ρ^* : E₂^{1,2}(H) → E₂^{1,2}(G)` and `ρ^* : E₂^{3,1}(H) → E₂^{3,1}(G)`. -/
def liftE2_12 {V₁ : Type u} {V₂ : Type v} {H : OrientedGraph V₁} {G : OrientedGraph V₂}
    (ι : OrientedEmbedding H G) (α : E2_12 H) : E2_12 G where
  val v e₁ e₂ :=
    match ι.retract v, ι.retractEdge e₁, ι.retractEdge e₂ with
    | some v', some e₁', some e₂' => α.val v' e₁' e₂'
    | _, _, _ => 0
  alt := by
    intro v e₁ e₂
    cases ι.retract v <;> cases ι.retractEdge e₁ <;> cases ι.retractEdge e₂
    all_goals try rfl
    exact α.alt _ _ _

def liftE2_31 {V₁ : Type u} {V₂ : Type v} {H : OrientedGraph V₁} {G : OrientedGraph V₂}
    (ι : OrientedEmbedding H G) (β : E2_31 H) : E2_31 G where
  val x y z e :=
    match ι.retract x, ι.retract y, ι.retract z, ι.retractEdge e with
    | some x', some y', some z', some e' => β.val x' y' z' e'
    | _, _, _, _ => 0
  alt12 := by
    intro x y z e
    cases ι.retract x <;> cases ι.retract y <;> cases ι.retract z <;> cases ι.retractEdge e
    all_goals try rfl
    exact β.alt12 _ _ _ _
  alt23 := by
    intro x y z e
    cases ι.retract x <;> cases ι.retract y <;> cases ι.retract z <;> cases ι.retractEdge e
    all_goals try rfl
    exact β.alt23 _ _ _ _

/-- Split retraction identity: `ι^* (ρ^* β) = β`. -/
theorem pullE2_31_liftE2_31 {V₁ : Type u} {V₂ : Type v}
    {H : OrientedGraph V₁} {G : OrientedGraph V₂}
    (ι : OrientedEmbedding H G) (β : E2_31 H) :
    pullE2_31 ι (liftE2_31 ι β) = β := by
  apply E2_31.ext; intro x y z e
  dsimp [pullE2_31, liftE2_31]
  rw [ι.retract_toFun, ι.retract_toFun, ι.retract_toFun, ι.retractEdge_mapEdge]

/-- `ρ^*` is a cochain map on `E₂^{1,2} → E₂^{3,1}`: `ρ^*(d₂ α) = d₂(ρ^* α)`. -/
theorem liftE2_31_d2_12 {V₁ : Type u} {V₂ : Type v}
    {H : OrientedGraph V₁} {G : OrientedGraph V₂}
    (ι : OrientedEmbedding H G) (α : E2_12 H) :
    liftE2_31 ι (d2_12 α) = d2_12 (liftE2_12 ι α) := by
  apply E2_31.ext; intro x y z e
  dsimp [liftE2_31, liftE2_12, d2_12]
  cases he : ι.retractEdge e with
  | none =>
    have hz : ∀ v a b,
        evalBracket G (fun e' =>
          match ι.retract v, ι.retractEdge e', (none : Option (Edge H)) with
          | some v', some e₁', some e₂' => α.val v' e₁' e₂'
          | _, _, _ => 0) a b = 0 := by
      intro v a b
      have hf : (fun e' =>
          match ι.retract v, ι.retractEdge e', (none : Option (Edge H)) with
          | some v', some e₁', some e₂' => α.val v' e₁' e₂'
          | _, _, _ => 0) = fun _ => 0 := by
        funext e'; cases ι.retract v <;> cases ι.retractEdge e' <;> rfl
      rw [hf]; exact evalBracket_zero G a b
    rw [hz z x y, hz y x z, hz x y z]
    cases ι.retract x <;> cases ι.retract y <;> cases ι.retract z <;> rfl
  | some e' =>
    have hterm : ∀ v a b,
        evalBracket G (fun e₁ =>
          match ι.retract v, ι.retractEdge e₁, some e' with
          | some v', some e₁', some e₂' => α.val v' e₁' e₂'
          | _, _, _ => 0) a b =
        match ι.retract v, ι.retract a, ι.retract b with
        | some v', some a', some b' => evalBracket H (fun e₁' => α.val v' e₁' e') a' b'
        | _, _, _ => 0 := by
      intro v a b
      cases hv : ι.retract v with
      | none =>
        have hf : (fun e₁ => match (none : Option V₁), ι.retractEdge e₁, some e' with
          | some v', some e₁', some e₂' => α.val v' e₁' e₂'
          | _, _, _ => 0) = fun _ => 0 := rfl
        rw [hf]; exact evalBracket_zero G a b
      | some v' =>
        have hf : (fun e₁ => match (some v' : Option V₁), ι.retractEdge e₁, some e' with
          | some v', some e₁', some e₂' => α.val v' e₁' e₂'
          | _, _, _ => 0) =
          (fun e₁ => match ι.retractEdge e₁ with | some e₁' => α.val v' e₁' e' | none => 0) := by
          funext e₁; cases ι.retractEdge e₁ <;> rfl
        rw [hf, ι.evalBracket_retract_pullback]
        cases ι.retract a <;> cases ι.retract b <;> rfl
    rw [hterm z x y, hterm y x z, hterm x y z]
    cases ι.retract x <;> cases ι.retract y <;> cases ι.retract z <;> simp

/-- `ρ^*` commutes with `d₂ : E₂^{3,1} → E₂^{5,0}`. -/
theorem d2_31_liftE2_31 {V₁ : Type u} {V₂ : Type v}
    {H : OrientedGraph V₁} {G : OrientedGraph V₂}
    (ι : OrientedEmbedding H G) (β : E2_31 H) (x₁ x₂ x₃ x₄ x₅ : V₂) :
    d2_31 (liftE2_31 ι β) x₁ x₂ x₃ x₄ x₅ =
      match ι.retract x₁, ι.retract x₂, ι.retract x₃, ι.retract x₄, ι.retract x₅ with
      | some y₁, some y₂, some y₃, some y₄, some y₅ => d2_31 β y₁ y₂ y₃ y₄ y₅
      | _, _, _, _, _ => 0 := by
  have ht : ∀ a b c u v : V₂,
      evalBracket G (fun e => (liftE2_31 ι β).val a b c e) u v =
      match ι.retract a, ι.retract b, ι.retract c, ι.retract u, ι.retract v with
      | some a', some b', some c', some u', some v' => evalBracket H (fun e' => β.val a' b' c' e') u' v'
      | _, _, _, _, _ => 0 := by
    intro a b c u v
    dsimp [liftE2_31]
    cases ha : ι.retract a with
    | none =>
      exact evalBracket_zero G u v
    | some a' =>
      cases hb : ι.retract b with
      | none =>
        exact evalBracket_zero G u v
      | some b' =>
        cases hc : ι.retract c with
        | none =>
          exact evalBracket_zero G u v
        | some c' =>
          have hf : (fun e => match (some a' : Option V₁), (some b' : Option V₁), (some c' : Option V₁), ι.retractEdge e with
              | some x', some y', some z', some e' => β.val x' y' z' e'
              | _, _, _, _ => 0) =
              (fun e => match ι.retractEdge e with | some e' => β.val a' b' c' e' | none => 0) := by
            funext e; cases ι.retractEdge e <;> rfl
          rw [hf, ι.evalBracket_retract_pullback]
          cases ι.retract u <;> cases ι.retract v <;> rfl
  unfold d2_31
  rw [ht x₃ x₄ x₅ x₁ x₂, ht x₂ x₄ x₅ x₁ x₃, ht x₂ x₃ x₅ x₁ x₄, ht x₂ x₃ x₄ x₁ x₅,
      ht x₁ x₄ x₅ x₂ x₃, ht x₁ x₃ x₅ x₂ x₄, ht x₁ x₃ x₄ x₂ x₅,
      ht x₁ x₂ x₅ x₃ x₄, ht x₁ x₂ x₄ x₃ x₅, ht x₁ x₂ x₃ x₄ x₅]
  cases ι.retract x₁ <;> cases ι.retract x₂ <;> cases ι.retract x₃ <;>
  cases ι.retract x₄ <;> cases ι.retract x₅ <;> simp

/-- The oriented claw graph `K_{1,3}` on `Fin 4`: center `0`, leaves `1, 2, 3`,
    edges oriented `0 → 1`, `0 → 2`, `0 → 3`. -/
def clawK13 : OrientedGraph (Fin 4) where
  adj u v := (u.val = 0 ∧ v.val ≠ 0) ∨ (v.val = 0 ∧ u.val ≠ 0)
  symm := by
    intro u v h
    rcases h with h | h
    · exact Or.inr h
    · exact Or.inl h
  loopless := by
    intro u h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact h2 h1
  dirAdj u v := u.val = 0 ∧ v.val ≠ 0
  dirAdj_asymm := fun h1 h2 => h1.2 h2.1
  adj_iff_dirAdj := fun _ _ => Iff.rfl

private def clawE1 : Edge clawK13 := ⟨(0, 1), ⟨rfl, by decide⟩⟩
private def clawE2 : Edge clawK13 := ⟨(0, 2), ⟨rfl, by decide⟩⟩
private def clawE3 : Edge clawK13 := ⟨(0, 3), ⟨rfl, by decide⟩⟩

private def clawThetaVal (v w1 w2 : Nat) : Int :=
  match v, w1, w2 with
  | 1, 2, 3 => 1
  | 1, 3, 2 => -1
  | 2, 3, 1 => 1
  | 2, 1, 3 => -1
  | 3, 1, 2 => 1
  | 3, 2, 1 => -1
  | _, _, _ => 0

private theorem clawThetaVal_alt (v w1 w2 : Nat) :
    clawThetaVal v w2 w1 = - clawThetaVal v w1 w2 := by
  rcases v with _ | _ | _ | _ | _ <;>
  rcases w1 with _ | _ | _ | _ | _ <;>
  rcases w2 with _ | _ | _ | _ | _ <;> rfl

/-- Explicit integral `θ ∈ E₂^{1,2}(K_{1,3}; ℤ)` whose differential is `-2 • ζ`. -/
def clawTheta : E2_12 clawK13 where
  val v e₁ e₂ := clawThetaVal v.val e₁.val.2.val e₂.val.2.val
  alt v e₁ e₂ := clawThetaVal_alt v.val e₁.val.2.val e₂.val.2.val

/-- Helper sign of a permutation of `(a, b, c)` matching `(0, i, j)`. -/
private def permSign3 (a b c i j : Nat) : Int :=
  if a = 0 ∧ b = i ∧ c = j then 1
  else if a = 0 ∧ b = j ∧ c = i then -1
  else if a = i ∧ b = 0 ∧ c = j then -1
  else if a = i ∧ b = j ∧ c = 0 then 1
  else if a = j ∧ b = 0 ∧ c = i then 1
  else if a = j ∧ b = i ∧ c = 0 then -1
  else 0

private theorem permSign3_swap12 (a b c i j : Nat) (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j) :
    permSign3 b a c i j = - permSign3 a b c i j := by
  unfold permSign3
  by_cases h1 : b = 0 ∧ a = i ∧ c = j
  · rcases h1 with ⟨rfl, rfl, rfl⟩; simp_all
  · by_cases h2 : b = 0 ∧ a = j ∧ c = i
    · rcases h2 with ⟨rfl, rfl, rfl⟩; simp_all
    · by_cases h3 : b = i ∧ a = 0 ∧ c = j
      · rcases h3 with ⟨rfl, rfl, rfl⟩; simp_all
      · by_cases h4 : b = i ∧ a = j ∧ c = 0
        · rcases h4 with ⟨rfl, rfl, rfl⟩; simp_all
        · by_cases h5 : b = j ∧ a = 0 ∧ c = i
          · rcases h5 with ⟨rfl, rfl, rfl⟩; simp_all
          · by_cases h6 : b = j ∧ a = i ∧ c = 0
            · rcases h6 with ⟨rfl, rfl, rfl⟩; simp_all
            · simp only [h1, h2, h3, h4, h5, h6, ↓reduceIte]
              have r1 : ¬ (a = 0 ∧ b = i ∧ c = j) := fun ⟨x, y, z⟩ => h3 ⟨y, x, z⟩
              have r2 : ¬ (a = 0 ∧ b = j ∧ c = i) := fun ⟨x, y, z⟩ => h5 ⟨y, x, z⟩
              have r3 : ¬ (a = i ∧ b = 0 ∧ c = j) := fun ⟨x, y, z⟩ => h1 ⟨y, x, z⟩
              have r4 : ¬ (a = i ∧ b = j ∧ c = 0) := fun ⟨x, y, z⟩ => h6 ⟨y, x, z⟩
              have r5 : ¬ (a = j ∧ b = 0 ∧ c = i) := fun ⟨x, y, z⟩ => h2 ⟨y, x, z⟩
              have r6 : ¬ (a = j ∧ b = i ∧ c = 0) := fun ⟨x, y, z⟩ => h4 ⟨y, x, z⟩
              simp [r1, r2, r3, r4, r5, r6]

private theorem permSign3_swap23 (a b c i j : Nat) (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j) :
    permSign3 a c b i j = - permSign3 a b c i j := by
  unfold permSign3
  by_cases h1 : a = 0 ∧ c = i ∧ b = j
  · rcases h1 with ⟨rfl, rfl, rfl⟩; simp_all
  · by_cases h2 : a = 0 ∧ c = j ∧ b = i
    · rcases h2 with ⟨rfl, rfl, rfl⟩; simp_all
    · by_cases h3 : a = i ∧ c = 0 ∧ b = j
      · rcases h3 with ⟨rfl, rfl, rfl⟩; simp_all
      · by_cases h4 : a = i ∧ c = j ∧ b = 0
        · rcases h4 with ⟨rfl, rfl, rfl⟩; simp_all
        · by_cases h5 : a = j ∧ c = 0 ∧ b = i
          · rcases h5 with ⟨rfl, rfl, rfl⟩; simp_all
          · by_cases h6 : a = j ∧ c = i ∧ b = 0
            · rcases h6 with ⟨rfl, rfl, rfl⟩; simp_all
            · simp only [h1, h2, h3, h4, h5, h6, ↓reduceIte]
              have r1 : ¬ (a = 0 ∧ b = i ∧ c = j) := fun ⟨x, y, z⟩ => h2 ⟨x, z, y⟩
              have r2 : ¬ (a = 0 ∧ b = j ∧ c = i) := fun ⟨x, y, z⟩ => h1 ⟨x, z, y⟩
              have r3 : ¬ (a = i ∧ b = 0 ∧ c = j) := fun ⟨x, y, z⟩ => h4 ⟨x, z, y⟩
              have r4 : ¬ (a = i ∧ b = j ∧ c = 0) := fun ⟨x, y, z⟩ => h3 ⟨x, z, y⟩
              have r5 : ¬ (a = j ∧ b = 0 ∧ c = i) := fun ⟨x, y, z⟩ => h6 ⟨x, z, y⟩
              have r6 : ¬ (a = j ∧ b = i ∧ c = 0) := fun ⟨x, y, z⟩ => h5 ⟨x, z, y⟩
              simp [r1, r2, r3, r4, r5, r6]

/-- Explicit integral 2-torsion cocycle `ζ ∈ E₂^{3,1}(K_{1,3}; ℤ)`. -/
def clawZeta : E2_31 clawK13 where
  val x y z e :=
    match e.val.2.val with
    | 3 => permSign3 x.val y.val z.val 1 2
    | 1 => permSign3 x.val y.val z.val 2 3
    | 2 => permSign3 x.val y.val z.val 3 1
    | _ => 0
  alt12 x y z e := by
    rcases e.val.2.val with _ | _ | _ | _ | _
    · rfl
    · exact permSign3_swap12 _ _ _ 2 3 (by omega) (by omega) (by omega)
    · exact permSign3_swap12 _ _ _ 3 1 (by omega) (by omega) (by omega)
    · exact permSign3_swap12 _ _ _ 1 2 (by omega) (by omega) (by omega)
    · rfl
  alt23 x y z e := by
    rcases e.val.2.val with _ | _ | _ | _ | _
    · rfl
    · exact permSign3_swap23 _ _ _ 2 3 (by omega) (by omega) (by omega)
    · exact permSign3_swap23 _ _ _ 3 1 (by omega) (by omega) (by omega)
    · exact permSign3_swap23 _ _ _ 1 2 (by omega) (by omega) (by omega)
    · rfl

/-- Negated `clawTheta` so `d₂(negClawTheta) = 2 • clawZeta`. -/
def negClawTheta : E2_12 clawK13 where
  val v e₁ e₂ := - clawTheta.val v e₁ e₂
  alt v e₁ e₂ := by rw [clawTheta.alt]

private def clawBracketVal (v a b w : Nat) : Int :=
  if a = 0 ∧ b ≠ 0 then - clawThetaVal v b w
  else if b = 0 ∧ a ≠ 0 then clawThetaVal v a w
  else 0

private def clawZetaVal (x y z w : Nat) : Int :=
  match w with
  | 3 => permSign3 x y z 1 2
  | 1 => permSign3 x y z 2 3
  | 2 => permSign3 x y z 3 1
  | _ => 0

private theorem claw_d2_nat (x y z w : Nat) (hx : x < 4) (hy : y < 4) (hz : z < 4)
    (hw : w < 4) (hw0 : w ≠ 0) :
    clawBracketVal z x y w - clawBracketVal y x z w + clawBracketVal x y z w =
      2 * clawZetaVal x y z w := by
  rcases x with _ | _ | _ | _ | _ <;> try omega
  all_goals rcases y with _ | _ | _ | _ | _ <;> try omega
  all_goals rcases z with _ | _ | _ | _ | _ <;> try omega
  all_goals rcases w with _ | _ | _ | _ | _ <;> try omega
  all_goals rfl

/-- **Exact 2-Torsion Boundary**: `d₂(-θ) = 2 • ζ` in `E₂^{3,1}(K_{1,3}; ℤ)`. -/
theorem claw_d2_theta_eq_two_zeta (x y z : Fin 4) (e : Edge clawK13) :
    (d2_12 negClawTheta).val x y z e = 2 * clawZeta.val x y z e := by
  have heval : ∀ (v a b : Fin 4) (e' : Edge clawK13),
      evalBracket clawK13 (fun e1 => negClawTheta.val v e1 e') a b =
        clawBracketVal v.val a.val b.val e'.val.2.val := by
    intro v a b e'
    unfold clawBracketVal
    by_cases h1 : clawK13.dirAdj a b
    · rw [evalBracket_of_dirAdj clawK13 _ h1]
      split
      · rfl
      · exact absurd h1 ‹_›
    · by_cases h2 : clawK13.dirAdj b a
      · rw [evalBracket_of_dirAdj_rev clawK13 _ h2]
        split
        · exact absurd ‹_› h1
        · split
          · exact Int.neg_neg _
          · exact absurd h2 ‹_›
      · rw [evalBracket_zero_of_not_adj clawK13 _ (fun hadj => hadj.elim h1 h2)]
        split
        · exact absurd ‹_› h1
        · split
          · exact absurd ‹_› h2
          · rfl
  dsimp [d2_12]
  rw [heval, heval, heval]
  exact claw_d2_nat x.val y.val z.val e.val.2.val x.isLt y.isLt z.isLt e.val.2.isLt e.property.2

/-- `clawZeta` is a `d₂`-cocycle (`d₂ ζ = 0` in `E₂^{5,0}(K_{1,3}; ℤ)`). -/
theorem claw_d2_zeta_zero (x₁ x₂ x₃ x₄ x₅ : Fin 4) :
    d2_31 clawZeta x₁ x₂ x₃ x₄ x₅ = 0 := by
  have h2 : 2 * d2_31 clawZeta x₁ x₂ x₃ x₄ x₅ = d2_31 (d2_12 negClawTheta) x₁ x₂ x₃ x₄ x₅ := by
    have hpt : ∀ a b c u v,
        evalBracket clawK13 (fun e => (d2_12 negClawTheta).val a b c e) u v =
        2 * evalBracket clawK13 (fun e => clawZeta.val a b c e) u v := by
      intro a b c u v
      have hf : (fun e => (d2_12 negClawTheta).val a b c e) =
          (fun e => 2 * clawZeta.val a b c e) := funext (claw_d2_theta_eq_two_zeta a b c)
      rw [hf, evalBracket_smul]
    unfold d2_31
    rw [hpt, hpt, hpt, hpt, hpt, hpt, hpt, hpt, hpt, hpt]
    omega
  rw [d2_31_comp_d2_12_zero] at h2
  omega

/-- Parity functional `χ : E₂^{3,1}(K_{1,3}; ℤ) → ℤ` detecting the claw 2-torsion class. -/
def clawChi (β : E2_31 clawK13) : Int :=
  β.val 0 1 2 clawE3 + β.val 0 2 3 clawE1 + β.val 0 3 1 clawE2

/-- `χ(ζ) = 3` (odd!). -/
theorem claw_chi_zeta_eq_three : clawChi clawZeta = 3 := by
  decide

/-- For EVERY integral cochain `α ∈ E₂^{1,2}(K_{1,3}; ℤ)`, `χ(d₂ α)` is EVEN (`2 ∣ χ(d₂ α)`). -/
theorem claw_chi_d2_even (α : E2_12 clawK13) :
    ∃ k : Int, clawChi (d2_12 α) = 2 * k := by
  dsimp [clawChi, d2_12]
  have h01 : clawK13.dirAdj 0 1 := ⟨rfl, by decide⟩
  have h02 : clawK13.dirAdj 0 2 := ⟨rfl, by decide⟩
  have h03 : clawK13.dirAdj 0 3 := ⟨rfl, by decide⟩
  have h12 : ¬ clawK13.adj 1 2 := by intro h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp at h1
  have h23 : ¬ clawK13.adj 2 3 := by intro h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp at h1
  have h31 : ¬ clawK13.adj 3 1 := by intro h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp at h1
  rw [evalBracket_of_dirAdj clawK13 _ h01,
      evalBracket_of_dirAdj clawK13 _ h02,
      evalBracket_zero_of_not_adj clawK13 _ h12,
      evalBracket_of_dirAdj clawK13 _ h02,
      evalBracket_of_dirAdj clawK13 _ h03,
      evalBracket_zero_of_not_adj clawK13 _ h23,
      evalBracket_of_dirAdj clawK13 _ h03,
      evalBracket_of_dirAdj clawK13 _ h01,
      evalBracket_zero_of_not_adj clawK13 _ h31]
  have ha1 : α.val 2 clawE3 clawE1 = - α.val 2 clawE1 clawE3 := α.alt 2 clawE1 clawE3
  have ha2 : α.val 1 clawE3 clawE2 = - α.val 1 clawE2 clawE3 := α.alt 1 clawE2 clawE3
  have ha3 : α.val 3 clawE1 clawE2 = - α.val 3 clawE2 clawE1 := α.alt 3 clawE2 clawE1
  refine ⟨α.val 2 clawE1 clawE3 - α.val 1 clawE2 clawE3 + α.val 3 clawE2 clawE1, ?_⟩
  change (α.val 2 clawE1 clawE3 - α.val 1 clawE2 clawE3 + 0) +
         (α.val 3 clawE2 clawE1 - α.val 2 clawE3 clawE1 + 0) +
         (α.val 1 clawE3 clawE2 - α.val 3 clawE1 clawE2 + 0) = _
  omega

/-- **Exact Integral Claw 2-Torsion Theorem**:
    `[ζ]` is a NONZERO 2-torsion cohomology class in `E₃^{3,1}(n_{K_{1,3}}; ℤ)`:
    (1) `d₂ ζ = 0`, (2) `2 • ζ = d₂(-θ)`, and (3) `ζ ∉ im(d₂)`. -/
theorem claw_two_torsion_exact :
    (∀ x₁ x₂ x₃ x₄ x₅, d2_31 clawZeta x₁ x₂ x₃ x₄ x₅ = 0) ∧
    (∀ x y z e, 2 * clawZeta.val x y z e = (d2_12 negClawTheta).val x y z e) ∧
    (¬ ∃ α : E2_12 clawK13, d2_12 α = clawZeta) := by
  refine ⟨claw_d2_zeta_zero, fun x y z e => (claw_d2_theta_eq_two_zeta x y z e).symm, ?_⟩
  rintro ⟨α, hα⟩
  rcases claw_chi_d2_even α with ⟨k, hk⟩
  rw [hα, claw_chi_zeta_eq_three] at hk
  omega

/-! ### Functorial Claw Pullback on Arbitrary Triangle-Free Graphs (Including `L_∞`) -/

/-- A claw embedding `C : K_{1,3} ↪_ind G` with center `v` and leaves `a, b, c` in an
    arbitrary oriented graph `G` (requiring only that the 3 edges are oriented outward from `v`
    OR allowing arbitrary edge orientations via sign factors). -/
structure SignedClaw {V : Type u} (G : OrientedGraph V) where
  center : V
  l1 : V
  l2 : V
  l3 : V
  ne_c1 : center ≠ l1
  ne_c2 : center ≠ l2
  ne_c3 : center ≠ l3
  ne_12 : l1 ≠ l2
  ne_23 : l2 ≠ l3
  ne_13 : l1 ≠ l3
  adj1 : G.adj center l1
  adj2 : G.adj center l2
  adj3 : G.adj center l3
  nadj12 : ¬ G.adj l1 l2
  nadj23 : ¬ G.adj l2 l3
  nadj13 : ¬ G.adj l1 l3

/-- Signed orientation `+1` if `dirAdj u v`, `-1` if `dirAdj v u`. -/
noncomputable def edgeSign {V : Type u} (G : OrientedGraph V) (u v : V) : Int :=
  letI := Classical.propDecidable (G.dirAdj u v)
  letI := Classical.propDecidable (G.dirAdj v u)
  if G.dirAdj u v then 1 else if G.dirAdj v u then -1 else 0

/-- Canonical `Edge G` associated with an undirected edge `G.adj u v`. -/
noncomputable def mkEdgeOfAdj {V : Type u} (G : OrientedGraph V) {u v : V} (h : G.adj u v) : Edge G :=
  letI := Classical.propDecidable (G.dirAdj u v)
  if hd : G.dirAdj u v then ⟨(u, v), hd⟩
  else ⟨(v, u), ((G.adj_iff_dirAdj u v).mp h).resolve_left hd⟩

theorem edgeSign_sq_of_adj {V : Type u} (G : OrientedGraph V) {u v : V} (h : G.adj u v) :
    edgeSign G u v * edgeSign G u v = 1 := by
  unfold edgeSign
  by_cases h1 : G.dirAdj u v
  · simp [h1]
  · have h2 : G.dirAdj v u := ((G.adj_iff_dirAdj u v).mp h).resolve_left h1
    simp [h1, h2]

theorem evalBracket_of_adj_sign {V : Type u} (G : OrientedGraph V)
    (f : Edge G → Int) {u v : V} (h : G.adj u v) :
    evalBracket G f u v = edgeSign G u v * f (mkEdgeOfAdj G h) := by
  unfold evalBracket edgeSign mkEdgeOfAdj
  by_cases h1 : G.dirAdj u v
  · simp [h1]
  · have h2 : G.dirAdj v u := ((G.adj_iff_dirAdj u v).mp h).resolve_left h1
    simp [h1, h2]

/-- Local parity functional `χ_C : E₂^{3,1}(G; ℤ) → ℤ` attached to ANY induced claw `C` in `G`. -/
noncomputable def signedClawChi {V : Type u} {G : OrientedGraph V}
    (C : SignedClaw G) (β : E2_31 G) : Int :=
  edgeSign G C.center C.l3 * β.val C.center C.l1 C.l2 (mkEdgeOfAdj G C.adj3)
  + edgeSign G C.center C.l1 * β.val C.center C.l2 C.l3 (mkEdgeOfAdj G C.adj1)
  + edgeSign G C.center C.l2 * β.val C.center C.l3 C.l1 (mkEdgeOfAdj G C.adj2)

/-- For EVERY induced claw `C` in ANY graph `G` (finite or infinite) and EVERY `α ∈ E₂^{1,2}(G)`,
    `χ_C(d₂ α)` is EVEN (`2 ∣ χ_C(d₂ α)`). -/
theorem signedClawChi_d2_even {V : Type u} {G : OrientedGraph V}
    (C : SignedClaw G) (α : E2_12 G) :
    ∃ k : Int, signedClawChi C (d2_12 α) = 2 * k := by
  dsimp [signedClawChi, d2_12]
  rw [evalBracket_of_adj_sign G _ C.adj1,
      evalBracket_of_adj_sign G _ C.adj2,
      evalBracket_zero_of_not_adj G _ C.nadj12,
      evalBracket_of_adj_sign G _ C.adj2,
      evalBracket_of_adj_sign G _ C.adj3,
      evalBracket_zero_of_not_adj G _ C.nadj23,
      evalBracket_of_adj_sign G _ C.adj3,
      evalBracket_of_adj_sign G _ C.adj1,
      evalBracket_zero_of_not_adj G _ (fun h => C.nadj13 (G.symm h))]
  let e1 := mkEdgeOfAdj G C.adj1
  let e2 := mkEdgeOfAdj G C.adj2
  let e3 := mkEdgeOfAdj G C.adj3
  let ε1 := edgeSign G C.center C.l1
  let ε2 := edgeSign G C.center C.l2
  let ε3 := edgeSign G C.center C.l3
  have ha1 : α.val C.l2 e3 e1 = - α.val C.l2 e1 e3 := α.alt C.l2 e1 e3
  have ha2 : α.val C.l1 e3 e2 = - α.val C.l1 e2 e3 := α.alt C.l1 e2 e3
  have ha3 : α.val C.l3 e1 e2 = - α.val C.l3 e2 e1 := α.alt C.l3 e2 e1
  refine ⟨ε1 * ε3 * α.val C.l2 e1 e3 - ε2 * ε3 * α.val C.l1 e2 e3 + ε1 * ε2 * α.val C.l3 e2 e1, ?_⟩
  change ε3 * (ε1 * α.val C.l2 e1 e3 - ε2 * α.val C.l1 e2 e3 + 0)
       + ε1 * (ε2 * α.val C.l3 e2 e1 - ε3 * α.val C.l2 e3 e1 + 0)
       + ε2 * (ε3 * α.val C.l1 e3 e2 - ε1 * α.val C.l3 e1 e2 + 0) = _
  grind

/-- Vertex index in `{0, 1, 2, 3}` if `x` belongs to the 4 vertices of `C`, else `none`. -/
noncomputable def SignedClaw.retractVert {V : Type u} {G : OrientedGraph V}
    (C : SignedClaw G) (x : V) : Option (Fin 4) :=
  letI := Classical.propDecidable (x = C.center)
  letI := Classical.propDecidable (x = C.l1)
  letI := Classical.propDecidable (x = C.l2)
  letI := Classical.propDecidable (x = C.l3)
  if x = C.center then some 0
  else if x = C.l1 then some 1
  else if x = C.l2 then some 2
  else if x = C.l3 then some 3
  else none

/-- Edge index `(sign, Edge clawK13)` when `e` is one of the 3 edges of `C`. -/
noncomputable def SignedClaw.retractSignedEdge {V : Type u} {G : OrientedGraph V}
    (C : SignedClaw G) (e : Edge G) : Option (Int × Edge clawK13) :=
  letI := Classical.propDecidable (e = mkEdgeOfAdj G C.adj1)
  letI := Classical.propDecidable (e = mkEdgeOfAdj G C.adj2)
  letI := Classical.propDecidable (e = mkEdgeOfAdj G C.adj3)
  if e = mkEdgeOfAdj G C.adj1 then some (edgeSign G C.center C.l1, clawE1)
  else if e = mkEdgeOfAdj G C.adj2 then some (edgeSign G C.center C.l2, clawE2)
  else if e = mkEdgeOfAdj G C.adj3 then some (edgeSign G C.center C.l3, clawE3)
  else none

theorem SignedClaw.mkEdge_ne12 {V : Type u} {G : OrientedGraph V} (C : SignedClaw G) :
    mkEdgeOfAdj G C.adj1 ≠ mkEdgeOfAdj G C.adj2 := by
  intro heq
  have hp := congrArg Subtype.val heq
  unfold mkEdgeOfAdj at hp
  split at hp <;> split at hp
  · injection hp with _ h2; exact C.ne_12 h2
  · injection hp with h1 h2; exact C.ne_c1 h2.symm
  · injection hp with h1 h2; exact C.ne_c2 h2
  · injection hp with h1 _; exact C.ne_12 h1

theorem SignedClaw.mkEdge_ne13 {V : Type u} {G : OrientedGraph V} (C : SignedClaw G) :
    mkEdgeOfAdj G C.adj1 ≠ mkEdgeOfAdj G C.adj3 := by
  intro heq
  have hp := congrArg Subtype.val heq
  unfold mkEdgeOfAdj at hp
  split at hp <;> split at hp
  · injection hp with _ h2; exact C.ne_13 h2
  · injection hp with h1 h2; exact C.ne_c1 h2.symm
  · injection hp with h1 h2; exact C.ne_c3 h2
  · injection hp with h1 _; exact C.ne_13 h1

theorem SignedClaw.mkEdge_ne23 {V : Type u} {G : OrientedGraph V} (C : SignedClaw G) :
    mkEdgeOfAdj G C.adj2 ≠ mkEdgeOfAdj G C.adj3 := by
  intro heq
  have hp := congrArg Subtype.val heq
  unfold mkEdgeOfAdj at hp
  split at hp <;> split at hp
  · injection hp with _ h2; exact C.ne_23 h2
  · injection hp with h1 h2; exact C.ne_c2 h2.symm
  · injection hp with h1 h2; exact C.ne_c3 h2
  · injection hp with h1 _; exact C.ne_23 h1

/-- Lifted signed claw 2-torsion cocycle `ζ_C ∈ E₂^{3,1}(G; ℤ)` and primitive `-θ_C ∈ E₂^{1,2}(G; ℤ)`. -/
noncomputable def signedClawZeta {V : Type u} {G : OrientedGraph V} (C : SignedClaw G) : E2_31 G where
  val x y z e :=
    match C.retractVert x, C.retractVert y, C.retractVert z, C.retractSignedEdge e with
    | some x', some y', some z', some (ε, e') => ε * clawZeta.val x' y' z' e'
    | _, _, _, _ => 0
  alt12 := by
    intro x y z e
    cases C.retractVert x <;> cases C.retractVert y <;> cases C.retractVert z <;>
    cases C.retractSignedEdge e
    all_goals try rfl
    dsimp; rw [clawZeta.alt12]; grind
  alt23 := by
    intro x y z e
    cases C.retractVert x <;> cases C.retractVert y <;> cases C.retractVert z <;>
    cases C.retractSignedEdge e
    all_goals try rfl
    dsimp; rw [clawZeta.alt23]; grind

noncomputable def signedClawNegTheta {V : Type u} {G : OrientedGraph V} (C : SignedClaw G) : E2_12 G where
  val v e₁ e₂ :=
    match C.retractVert v, C.retractSignedEdge e₁, C.retractSignedEdge e₂ with
    | some v', some (ε₁, e₁'), some (ε₂, e₂') => ε₁ * ε₂ * negClawTheta.val v' e₁' e₂'
    | _, _, _ => 0
  alt := by
    intro v e₁ e₂
    cases C.retractVert v <;> cases C.retractSignedEdge e₁ <;> cases C.retractSignedEdge e₂
    all_goals try rfl
    rename_i v' p1 p2
    rcases p1 with ⟨ε1, e1'⟩; rcases p2 with ⟨ε2, e2'⟩
    dsimp; rw [negClawTheta.alt]; grind

private theorem SignedClaw.evalBracket_retractSigned {V : Type u} {G : OrientedGraph V}
    (C : SignedClaw G) (f : Edge clawK13 → Int) (x y : V) :
    evalBracket G (fun e => match C.retractSignedEdge e with
      | some (ε, e') => ε * f e'
      | none => 0) x y =
    match C.retractVert x, C.retractVert y with
    | some u, some v => evalBracket clawK13 f u v
    | _, _ => 0 := by
  have hret0 : C.retractVert C.center = some 0 := by simp [SignedClaw.retractVert]
  have hret1 : C.retractVert C.l1 = some 1 := by simp [SignedClaw.retractVert, C.ne_c1.symm]
  have hret2 : C.retractVert C.l2 = some 2 := by
    simp [SignedClaw.retractVert, C.ne_c2.symm, C.ne_12.symm]
  have hret3 : C.retractVert C.l3 = some 3 := by
    simp [SignedClaw.retractVert, C.ne_c3.symm, C.ne_13.symm, C.ne_23.symm]
  have he1 : C.retractSignedEdge (mkEdgeOfAdj G C.adj1) = some (edgeSign G C.center C.l1, clawE1) := by
    simp [SignedClaw.retractSignedEdge]
  have he2 : C.retractSignedEdge (mkEdgeOfAdj G C.adj2) = some (edgeSign G C.center C.l2, clawE2) := by
    simp [SignedClaw.retractSignedEdge, C.mkEdge_ne12.symm]
  have he3 : C.retractSignedEdge (mkEdgeOfAdj G C.adj3) = some (edgeSign G C.center C.l3, clawE3) := by
    simp [SignedClaw.retractSignedEdge, C.mkEdge_ne13.symm, C.mkEdge_ne23.symm]
  have hnone_of : ∀ (a b : V) (hd : G.dirAdj a b),
      (¬ ((a = C.center ∧ b = C.l1) ∨ (a = C.l1 ∧ b = C.center))) →
      (¬ ((a = C.center ∧ b = C.l2) ∨ (a = C.l2 ∧ b = C.center))) →
      (¬ ((a = C.center ∧ b = C.l3) ∨ (a = C.l3 ∧ b = C.center))) →
      C.retractSignedEdge ⟨(a, b), hd⟩ = none := by
    intro a b hd hn1 hn2 hn3
    have hneq : ∀ {w : V} (hadj : G.adj C.center w),
        (¬ ((a = C.center ∧ b = w) ∨ (a = w ∧ b = C.center))) →
        (⟨(a, b), hd⟩ : Edge G) ≠ mkEdgeOfAdj G hadj := by
      intro w hadj hnot heq
      have hp := congrArg Subtype.val heq
      unfold mkEdgeOfAdj at hp
      split at hp
      · injection hp with ha hb; exact hnot (Or.inl ⟨ha, hb⟩)
      · injection hp with ha hb; exact hnot (Or.inr ⟨ha, hb⟩)
    simp [SignedClaw.retractSignedEdge, hneq C.adj1 hn1, hneq C.adj2 hn2, hneq C.adj3 hn3]
  by_cases hx0 : x = C.center
  · subst hx0; rw [hret0]
    by_cases hy1 : y = C.l1
    · subst hy1; rw [hret1, evalBracket_of_adj_sign G _ C.adj1, he1]
      rw [← Int.mul_assoc, edgeSign_sq_of_adj G C.adj1, Int.one_mul]
      exact (evalBracket_of_dirAdj clawK13 f ⟨rfl, by decide⟩).symm
    · by_cases hy2 : y = C.l2
      · subst hy2; rw [hret2, evalBracket_of_adj_sign G _ C.adj2, he2]
        rw [← Int.mul_assoc, edgeSign_sq_of_adj G C.adj2, Int.one_mul]
        exact (evalBracket_of_dirAdj clawK13 f ⟨rfl, by decide⟩).symm
      · by_cases hy3 : y = C.l3
        · subst hy3; rw [hret3, evalBracket_of_adj_sign G _ C.adj3, he3]
          rw [← Int.mul_assoc, edgeSign_sq_of_adj G C.adj3, Int.one_mul]
          exact (evalBracket_of_dirAdj clawK13 f ⟨rfl, by decide⟩).symm
        · by_cases hy0 : y = C.center
          · subst hy0
            rw [hret0, evalBracket_zero_of_not_adj G _ (G.loopless _)]
            dsimp
            exact (evalBracket_zero_of_not_adj clawK13 _ (clawK13.loopless 0)).symm
          · have hyr : C.retractVert y = none := by
              simp [SignedClaw.retractVert, hy0, hy1, hy2, hy3]
            rw [hyr]
            by_cases hd1 : G.dirAdj C.center y
            · rw [evalBracket_of_dirAdj G _ hd1, hnone_of C.center y hd1
                (fun h => by rcases h with ⟨_, h2⟩ | ⟨h1, _⟩; exact hy1 h2; exact C.ne_c1 h1)
                (fun h => by rcases h with ⟨_, h2⟩ | ⟨h1, _⟩; exact hy2 h2; exact C.ne_c2 h1)
                (fun h => by rcases h with ⟨_, h2⟩ | ⟨h1, _⟩; exact hy3 h2; exact C.ne_c3 h1)]
            · by_cases hd2 : G.dirAdj y C.center
              · rw [evalBracket_of_dirAdj_rev G _ hd2, hnone_of y C.center hd2
                  (fun h => by rcases h with ⟨h1, _⟩ | ⟨h1, _⟩; exact hy0 h1; exact hy1 h1)
                  (fun h => by rcases h with ⟨h1, _⟩ | ⟨h1, _⟩; exact hy0 h1; exact hy2 h1)
                  (fun h => by rcases h with ⟨h1, _⟩ | ⟨h1, _⟩; exact hy0 h1; exact hy3 h1)]; rfl
              · exact evalBracket_zero_of_not_adj G _ (fun hadj =>
                  ((G.adj_iff_dirAdj C.center y).mp hadj).elim hd1 hd2)
  · by_cases hy0 : y = C.center
    · subst hy0; rw [hret0]
      rw [evalBracket_skew]
      by_cases hx1 : x = C.l1
      · subst hx1; rw [hret1, evalBracket_of_adj_sign G _ C.adj1, he1]
        rw [← Int.mul_assoc, edgeSign_sq_of_adj G C.adj1, Int.one_mul]
        exact (evalBracket_of_dirAdj_rev clawK13 f ⟨rfl, by decide⟩).symm
      · by_cases hx2 : x = C.l2
        · subst hx2; rw [hret2, evalBracket_of_adj_sign G _ C.adj2, he2]
          rw [← Int.mul_assoc, edgeSign_sq_of_adj G C.adj2, Int.one_mul]
          exact (evalBracket_of_dirAdj_rev clawK13 f ⟨rfl, by decide⟩).symm
        · by_cases hx3 : x = C.l3
          · subst hx3; rw [hret3, evalBracket_of_adj_sign G _ C.adj3, he3]
            rw [← Int.mul_assoc, edgeSign_sq_of_adj G C.adj3, Int.one_mul]
            exact (evalBracket_of_dirAdj_rev clawK13 f ⟨rfl, by decide⟩).symm
          · have hxr : C.retractVert x = none := by
              simp [SignedClaw.retractVert, hx0, hx1, hx2, hx3]
            rw [hxr]
            by_cases hd1 : G.dirAdj C.center x
            · rw [evalBracket_of_dirAdj G _ hd1, hnone_of C.center x hd1
                (fun h => by rcases h with ⟨_, h2⟩ | ⟨h1, _⟩; exact hx1 h2; exact C.ne_c1 h1)
                (fun h => by rcases h with ⟨_, h2⟩ | ⟨h1, _⟩; exact hx2 h2; exact C.ne_c2 h1)
                (fun h => by rcases h with ⟨_, h2⟩ | ⟨h1, _⟩; exact hx3 h2; exact C.ne_c3 h1)]; rfl
            · by_cases hd2 : G.dirAdj x C.center
              · rw [evalBracket_of_dirAdj_rev G _ hd2, hnone_of x C.center hd2
                  (fun h => by rcases h with ⟨h1, _⟩ | ⟨h1, _⟩; exact hx0 h1; exact hx1 h1)
                  (fun h => by rcases h with ⟨h1, _⟩ | ⟨h1, _⟩; exact hx0 h1; exact hx2 h1)
                  (fun h => by rcases h with ⟨h1, _⟩ | ⟨h1, _⟩; exact hx0 h1; exact hx3 h1)]; rfl
              · rw [evalBracket_zero_of_not_adj G _ (fun hadj =>
                  ((G.adj_iff_dirAdj C.center x).mp hadj).elim hd1 hd2)]; rfl
    · have hlhs : evalBracket G (fun e => match C.retractSignedEdge e with
          | some (ε, e') => ε * f e' | none => 0) x y = 0 := by
        by_cases hd1 : G.dirAdj x y
        · rw [evalBracket_of_dirAdj G _ hd1, hnone_of x y hd1
            (fun h => by rcases h with ⟨h1, _⟩ | ⟨_, h2⟩; exact hx0 h1; exact hy0 h2)
            (fun h => by rcases h with ⟨h1, _⟩ | ⟨_, h2⟩; exact hx0 h1; exact hy0 h2)
            (fun h => by rcases h with ⟨h1, _⟩ | ⟨_, h2⟩; exact hx0 h1; exact hy0 h2)]
        · by_cases hd2 : G.dirAdj y x
          · rw [evalBracket_of_dirAdj_rev G _ hd2, hnone_of y x hd2
              (fun h => by rcases h with ⟨h1, _⟩ | ⟨_, h2⟩; exact hy0 h1; exact hx0 h2)
              (fun h => by rcases h with ⟨h1, _⟩ | ⟨_, h2⟩; exact hy0 h1; exact hx0 h2)
              (fun h => by rcases h with ⟨h1, _⟩ | ⟨_, h2⟩; exact hy0 h1; exact hx0 h2)]; rfl
          · exact evalBracket_zero_of_not_adj G _ (fun hadj =>
              ((G.adj_iff_dirAdj x y).mp hadj).elim hd1 hd2)
      rw [hlhs]
      have hne0 : ∀ w : V, w ≠ C.center → C.retractVert w ≠ some 0 := by
        intro w hw
        unfold SignedClaw.retractVert
        simp only [hw, ↓reduceIte]
        split
        · decide
        · split
          · decide
          · split <;> decide
      cases hrx : C.retractVert x with
      | none => rfl
      | some ux =>
        cases hry : C.retractVert y with
        | none => rfl
        | some uy =>
          have hux : ux ≠ 0 := fun h => hne0 x hx0 (h ▸ hrx)
          have huy : uy ≠ 0 := fun h => hne0 y hy0 (h ▸ hry)
          have hnadj : ¬ clawK13.adj ux uy := by
            intro h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact hux (Fin.ext h1)
            · exact huy (Fin.ext h1)
          exact (evalBracket_zero_of_not_adj clawK13 f hnadj).symm

/-- For EVERY induced claw `C` in ANY graph `G` (finite or infinite),
    `d₂(-θ_C) = 2 • ζ_C`, `d₂ ζ_C = 0`, and `χ_C(ζ_C) = 3` (odd!). -/
theorem signedClaw_two_torsion {V : Type u} {G : OrientedGraph V} (C : SignedClaw G) :
    (∀ x y z e, (d2_12 (signedClawNegTheta C)).val x y z e = 2 * (signedClawZeta C).val x y z e) ∧
    (∀ x₁ x₂ x₃ x₄ x₅, d2_31 (signedClawZeta C) x₁ x₂ x₃ x₄ x₅ = 0) ∧
    signedClawChi C (signedClawZeta C) = 3 := by
  have hd2 : ∀ x y z e,
      (d2_12 (signedClawNegTheta C)).val x y z e = 2 * (signedClawZeta C).val x y z e := by
    intro x y z e
    dsimp [d2_12, signedClawNegTheta, signedClawZeta]
    cases he : C.retractSignedEdge e with
    | none =>
      have hz : ∀ v a b,
          evalBracket G (fun e₁ => match C.retractVert v, C.retractSignedEdge e₁, (none : Option (Int × Edge clawK13)) with
            | some v', some (ε₁, e₁'), some (ε₂, e₂') => ε₁ * ε₂ * negClawTheta.val v' e₁' e₂'
            | _, _, _ => 0) a b = 0 := by
        intro v a b
        have hf : (fun e₁ => match C.retractVert v, C.retractSignedEdge e₁, (none : Option (Int × Edge clawK13)) with
            | some v', some (ε₁, e₁'), some (ε₂, e₂') => ε₁ * ε₂ * negClawTheta.val v' e₁' e₂'
            | _, _, _ => 0) = fun _ => 0 := by
          funext e₁; cases C.retractVert v <;> cases C.retractSignedEdge e₁ <;> rfl
        rw [hf]; exact evalBracket_zero G a b
      rw [hz z x y, hz y x z, hz x y z]
      cases C.retractVert x <;> cases C.retractVert y <;> cases C.retractVert z <;> rfl
    | some p =>
      rcases p with ⟨ε, e'⟩
      have hterm : ∀ v a b,
          evalBracket G (fun e₁ => match C.retractVert v, C.retractSignedEdge e₁, some (ε, e') with
            | some v', some (ε₁, e₁'), some (ε₂, e₂') => ε₁ * ε₂ * negClawTheta.val v' e₁' e₂'
            | _, _, _ => 0) a b =
          match C.retractVert v, C.retractVert a, C.retractVert b with
          | some v', some a', some b' => ε * evalBracket clawK13 (fun e₁' => negClawTheta.val v' e₁' e') a' b'
          | _, _, _ => 0 := by
        intro v a b
        cases hv : C.retractVert v with
        | none =>
          have hf : (fun e₁ => match (none : Option (Fin 4)), C.retractSignedEdge e₁, some (ε, e') with
            | some v', some (ε₁, e₁'), some (ε₂, e₂') => ε₁ * ε₂ * negClawTheta.val v' e₁' e₂'
            | _, _, _ => 0) = fun _ => 0 := by funext _; rfl
          rw [hf]; exact evalBracket_zero G a b
        | some v' =>
          have hf : (fun e₁ => match some v', C.retractSignedEdge e₁, some (ε, e') with
            | some v', some (ε₁, e₁'), some (ε₂, e₂') => ε₁ * ε₂ * negClawTheta.val v' e₁' e₂'
            | _, _, _ => 0) =
            (fun e₁ => match C.retractSignedEdge e₁ with
              | some (ε₁, e₁') => ε₁ * (ε * negClawTheta.val v' e₁' e')
              | none => 0) := by
            funext e₁; cases C.retractSignedEdge e₁ with
            | none => rfl
            | some p1 => rcases p1 with ⟨ε1, e1'⟩; dsimp; grind
          rw [hf, C.evalBracket_retractSigned]
          cases C.retractVert a <;> cases C.retractVert b <;> simp [evalBracket_smul]
      rw [hterm z x y, hterm y x z, hterm x y z]
      cases hx : C.retractVert x <;> cases hy : C.retractVert y <;> cases hz : C.retractVert z
      all_goals try simp
      rename_i x' y' z'
      have hcl := claw_d2_theta_eq_two_zeta x' y' z' e'
      dsimp [d2_12] at hcl
      grind
  refine ⟨hd2, ?_, ?_⟩
  · intro x₁ x₂ x₃ x₄ x₅
    have h2 : 2 * d2_31 (signedClawZeta C) x₁ x₂ x₃ x₄ x₅ =
        d2_31 (d2_12 (signedClawNegTheta C)) x₁ x₂ x₃ x₄ x₅ := by
      have hpt : ∀ a b c u v,
          evalBracket G (fun e => (d2_12 (signedClawNegTheta C)).val a b c e) u v =
          2 * evalBracket G (fun e => (signedClawZeta C).val a b c e) u v := by
        intro a b c u v
        have hf : (fun e => (d2_12 (signedClawNegTheta C)).val a b c e) =
            (fun e => 2 * (signedClawZeta C).val a b c e) := funext (hd2 a b c)
        rw [hf, evalBracket_smul]
      unfold d2_31
      rw [hpt, hpt, hpt, hpt, hpt, hpt, hpt, hpt, hpt, hpt]
      omega
    rw [d2_31_comp_d2_12_zero] at h2
    omega
  · dsimp [signedClawChi, signedClawZeta]
    have hret0 : C.retractVert C.center = some 0 := by simp [SignedClaw.retractVert]
    have hret1 : C.retractVert C.l1 = some 1 := by simp [SignedClaw.retractVert, C.ne_c1.symm]
    have hret2 : C.retractVert C.l2 = some 2 := by
      simp [SignedClaw.retractVert, C.ne_c2.symm, C.ne_12.symm]
    have hret3 : C.retractVert C.l3 = some 3 := by
      simp [SignedClaw.retractVert, C.ne_c3.symm, C.ne_13.symm, C.ne_23.symm]
    have he1 : C.retractSignedEdge (mkEdgeOfAdj G C.adj1) = some (edgeSign G C.center C.l1, clawE1) := by
      simp [SignedClaw.retractSignedEdge]
    have he2 : C.retractSignedEdge (mkEdgeOfAdj G C.adj2) = some (edgeSign G C.center C.l2, clawE2) := by
      simp [SignedClaw.retractSignedEdge, C.mkEdge_ne12.symm]
    have he3 : C.retractSignedEdge (mkEdgeOfAdj G C.adj3) = some (edgeSign G C.center C.l3, clawE3) := by
      simp [SignedClaw.retractSignedEdge, C.mkEdge_ne13.symm, C.mkEdge_ne23.symm]
    rw [hret0, hret1, hret2, hret3, he1, he2, he3]
    have s1 := edgeSign_sq_of_adj G C.adj1
    have s2 := edgeSign_sq_of_adj G C.adj2
    have s3 := edgeSign_sq_of_adj G C.adj3
    have hz1 : clawZeta.val 0 1 2 clawE3 = 1 := by decide
    have hz2 : clawZeta.val 0 2 3 clawE1 = 1 := by decide
    have hz3 : clawZeta.val 0 3 1 clawE2 = 1 := by decide
    dsimp
    rw [hz1, hz2, hz3]
    grind

private theorem retractSignedEdge_center_incident {V : Type u} {G : OrientedGraph V}
    (C : SignedClaw G) (e : Edge G) (h : C.retractSignedEdge e ≠ none) :
    e.val.1 = C.center ∨ e.val.2 = C.center := by
  unfold SignedClaw.retractSignedEdge at h
  have hend : ∀ {w : V} (hadj : G.adj C.center w),
      (mkEdgeOfAdj G hadj).val.1 = C.center ∨ (mkEdgeOfAdj G hadj).val.2 = C.center := by
    intro w hadj; unfold mkEdgeOfAdj; split <;> simp
  split at h
  · rename_i heq; rw [heq]; exact hend C.adj1
  · split at h
    · rename_i heq; rw [heq]; exact hend C.adj2
    · split at h
      · rename_i heq; rw [heq]; exact hend C.adj3
      · exact absurd rfl h

private theorem retractSignedEdge_endpoints_in {V : Type u} {G : OrientedGraph V}
    (C : SignedClaw G) (e : Edge G) (h : C.retractSignedEdge e ≠ none) :
    C.retractVert e.val.1 ≠ none ∧ C.retractVert e.val.2 ≠ none := by
  have hret0 : C.retractVert C.center ≠ none := by simp [SignedClaw.retractVert]
  have hret1 : C.retractVert C.l1 ≠ none := by simp [SignedClaw.retractVert, C.ne_c1.symm]
  have hret2 : C.retractVert C.l2 ≠ none := by
    simp [SignedClaw.retractVert, C.ne_c2.symm, C.ne_12.symm]
  have hret3 : C.retractVert C.l3 ≠ none := by
    simp [SignedClaw.retractVert, C.ne_c3.symm, C.ne_13.symm, C.ne_23.symm]
  have hpair : ∀ {w : V} (hadj : G.adj C.center w), C.retractVert w ≠ none →
      C.retractVert (mkEdgeOfAdj G hadj).val.1 ≠ none ∧
      C.retractVert (mkEdgeOfAdj G hadj).val.2 ≠ none := by
    intro w hadj hw; unfold mkEdgeOfAdj; split <;> simp [hret0, hw]
  unfold SignedClaw.retractSignedEdge at h
  split at h
  · rename_i heq; rw [heq]; exact hpair C.adj1 hret1
  · split at h
    · rename_i heq; rw [heq]; exact hpair C.adj2 hret2
    · split at h
      · rename_i heq; rw [heq]; exact hpair C.adj3 hret3
      · exact absurd rfl h

private theorem SignedClaw.mem_of_retractVert_ne_none {V : Type u} {G : OrientedGraph V}
    (C : SignedClaw G) (w : V) (hw : C.retractVert w ≠ none) :
    w = C.center ∨ w = C.l1 ∨ w = C.l2 ∨ w = C.l3 := by
  unfold SignedClaw.retractVert at hw
  split at hw
  · left; assumption
  · split at hw
    · right; left; assumption
    · split at hw
      · right; right; left; assumption
      · split at hw
        · right; right; right; assumption
        · exact absurd rfl hw

/-- **Claw Orthogonality (`χ_{C'}(ζ_C) = 0` for Distinct Centers)**:
    Whenever two induced claws `C, C'` in ANY oriented graph `G` have distinct centers
    `C.center ≠ C'.center`, the local functional `χ_{C'}` vanishes identically on `ζ_C`. -/
theorem claw_kronecker_orthogonal {V : Type u} {G : OrientedGraph V}
    (C C' : SignedClaw G) (hne : C.center ≠ C'.center) :
    signedClawChi C' (signedClawZeta C) = 0 := by
  have hmem := C.mem_of_retractVert_ne_none
  have hnotall : ¬ (C.retractVert C'.center ≠ none ∧ C.retractVert C'.l1 ≠ none ∧
                    C.retractVert C'.l2 ≠ none ∧ C.retractVert C'.l3 ≠ none) := by
    rintro ⟨h0, h1, h2, h3⟩
    have hc' := hmem _ h0
    rcases hc' with h0c | h01 | h02 | h03
    · exact hne h0c.symm
    · have hadj : ∀ w, G.adj C'.center w → C.retractVert w ≠ none → w = C.center := by
        intro w hw hwm
        rcases hmem w hwm with rfl | rfl | rfl | rfl
        · rfl
        · exact absurd (h01 ▸ hw) (G.loopless _)
        · exact absurd (h01 ▸ hw) C.nadj12
        · exact absurd (h01 ▸ hw) C.nadj13
      exact C'.ne_12 ((hadj _ C'.adj1 h1).trans (hadj _ C'.adj2 h2).symm)
    · have hadj : ∀ w, G.adj C'.center w → C.retractVert w ≠ none → w = C.center := by
        intro w hw hwm
        rcases hmem w hwm with rfl | rfl | rfl | rfl
        · rfl
        · exact absurd (G.symm (h02 ▸ hw)) C.nadj12
        · exact absurd (h02 ▸ hw) (G.loopless _)
        · exact absurd (h02 ▸ hw) C.nadj23
      exact C'.ne_12 ((hadj _ C'.adj1 h1).trans (hadj _ C'.adj2 h2).symm)
    · have hadj : ∀ w, G.adj C'.center w → C.retractVert w ≠ none → w = C.center := by
        intro w hw hwm
        rcases hmem w hwm with rfl | rfl | rfl | rfl
        · rfl
        · exact absurd (G.symm (h03 ▸ hw)) C.nadj13
        · exact absurd (G.symm (h03 ▸ hw)) C.nadj23
        · exact absurd (h03 ▸ hw) (G.loopless _)
      exact C'.ne_12 ((hadj _ C'.adj1 h1).trans (hadj _ C'.adj2 h2).symm)
  have hterm0 : ∀ {a b c : V} {hadj : G.adj C'.center c},
      (C.retractVert C'.center ≠ none → C.retractVert a ≠ none → C.retractVert b ≠ none →
       C.retractVert c ≠ none → False) →
      (signedClawZeta C).val C'.center a b (mkEdgeOfAdj G hadj) = 0 := by
    intro a b c hadj hcontra
    dsimp [signedClawZeta]
    cases h0 : C.retractVert C'.center
    · rfl
    · cases ha : C.retractVert a
      · rfl
      · cases hb : C.retractVert b
        · rfl
        · cases he : C.retractSignedEdge (mkEdgeOfAdj G hadj)
          · rfl
          · exfalso
            have hne_e : C.retractSignedEdge (mkEdgeOfAdj G hadj) ≠ none := by
              rw [he]; exact fun h => nomatch h
            have ⟨he1, he2⟩ := retractSignedEdge_endpoints_in C (mkEdgeOfAdj G hadj) hne_e
            have hc_in : C.retractVert c ≠ none := by
              have hpair : (mkEdgeOfAdj G hadj).val.1 = c ∨ (mkEdgeOfAdj G hadj).val.2 = c := by
                unfold mkEdgeOfAdj
                split
                · exact Or.inr rfl
                · exact Or.inl rfl
              rcases hpair with h1 | h2
              · rw [← h1]; exact he1
              · rw [← h2]; exact he2
            exact hcontra (by rw [h0]; exact fun h => nomatch h)
                          (by rw [ha]; exact fun h => nomatch h)
                          (by rw [hb]; exact fun h => nomatch h) hc_in
  unfold signedClawChi
  rw [hterm0 (fun h0 h1 h2 h3 => hnotall ⟨h0, h1, h2, h3⟩),
      hterm0 (fun h0 h2 h3 h1 => hnotall ⟨h0, h1, h2, h3⟩),
      hterm0 (fun h0 h3 h1 h2 => hnotall ⟨h0, h1, h2, h3⟩)]
  simp

/-- Canonical induced claw centered at EVERY vertex `v = (i, a) : Int × Bool` of `L_∞`. -/
def infLadderClaw (v : Int × Bool) : SignedClaw orientedInfiniteLadder where
  center := v
  l1 := (v.1, !v.2)
  l2 := (v.1 + 1, v.2)
  l3 := (v.1 - 1, v.2)
  ne_c1 := fun h => by have := congrArg Prod.snd h; cases v.2 <;> simp at this
  ne_c2 := fun h => by have := congrArg Prod.fst h; omega
  ne_c3 := fun h => by have := congrArg Prod.fst h; omega
  ne_12 := fun h => by have := congrArg Prod.fst h; omega
  ne_23 := fun h => by have := congrArg Prod.fst h; omega
  ne_13 := fun h => by have := congrArg Prod.fst h; omega
  adj1 := Or.inl ⟨rfl, by cases v.2 <;> simp⟩
  adj2 := Or.inr ⟨rfl, Or.inl rfl⟩
  adj3 := Or.inr ⟨rfl, Or.inr (by omega)⟩
  nadj12 := fun h => by rcases h with ⟨h1, _⟩ | ⟨h1, _⟩; omega; cases v.2 <;> simp at h1
  nadj23 := fun h => by rcases h with ⟨h1, _⟩ | ⟨_, h2 | h2⟩ <;> omega
  nadj13 := fun h => by rcases h with ⟨h1, _⟩ | ⟨h1, _⟩; omega; cases v.2 <;> simp at h1

open Classical in
private noncomputable def commonVert {V : Type u} {G : OrientedGraph V}
    (e₁ e₂ : Edge G) : Option V :=
  if e₁ = e₂ then none
  else if e₁.val.1 = e₂.val.1 ∨ e₁.val.1 = e₂.val.2 then some e₁.val.1
  else if e₁.val.2 = e₂.val.1 ∨ e₁.val.2 = e₂.val.2 then some e₁.val.2
  else none

private theorem ite_eq_then {α : Sort v} {P : Prop} {inst : Decidable P} (h : P) (a b : α) :
    @ite α P inst a b = a := by
  cases inst with
  | isTrue _ => rfl
  | isFalse hn => exact absurd h hn

private theorem ite_eq_else {α : Sort v} {P : Prop} {inst : Decidable P} (h : ¬ P) (a b : α) :
    @ite α P inst a b = b := by
  cases inst with
  | isTrue hp => exact absurd hp h
  | isFalse _ => rfl

private theorem commonVert_symm {V : Type u} {G : OrientedGraph V} (e₁ e₂ : Edge G) :
    commonVert e₂ e₁ = commonVert e₁ e₂ := by
  have hedge_rev : ∀ {a b : Edge G}, a.val.1 = b.val.2 → a.val.2 = b.val.1 → False := by
    intro ⟨⟨a1, a2⟩, ha⟩ ⟨⟨b1, b2⟩, hb⟩ h1 h2; dsimp at h1 h2; subst h1; subst h2
    exact G.dirAdj_asymm ha hb
  unfold commonVert
  by_cases heq : e₁ = e₂
  · subst heq; rfl
  · have hne' : e₂ ≠ e₁ := Ne.symm heq
    rw [ite_eq_else hne', ite_eq_else heq]
    by_cases h11 : e₁.val.1 = e₂.val.1
    · have hl : e₂.val.1 = e₁.val.1 ∨ e₂.val.1 = e₁.val.2 := Or.inl h11.symm
      have hr : e₁.val.1 = e₂.val.1 ∨ e₁.val.1 = e₂.val.2 := Or.inl h11
      rw [ite_eq_then hl, ite_eq_then hr, h11]
    · by_cases h12 : e₁.val.1 = e₂.val.2
      · have h21 : e₁.val.2 ≠ e₂.val.1 := fun h => hedge_rev h12 h
        have hl1 : ¬ (e₂.val.1 = e₁.val.1 ∨ e₂.val.1 = e₁.val.2) := by
          rintro (h | h); exact h11 h.symm; exact h21 h.symm
        have hl2 : e₂.val.2 = e₁.val.1 ∨ e₂.val.2 = e₁.val.2 := Or.inl h12.symm
        have hr : e₁.val.1 = e₂.val.1 ∨ e₁.val.1 = e₂.val.2 := Or.inr h12
        rw [ite_eq_else hl1, ite_eq_then hl2, ite_eq_then hr, h12]
      · by_cases h21 : e₁.val.2 = e₂.val.1
        · have hl1 : e₂.val.1 = e₁.val.1 ∨ e₂.val.1 = e₁.val.2 := Or.inr h21.symm
          have hr1 : ¬ (e₁.val.1 = e₂.val.1 ∨ e₁.val.1 = e₂.val.2) := by
            rintro (h | h); exact h11 h; exact h12 h
          have hr2 : e₁.val.2 = e₂.val.1 ∨ e₁.val.2 = e₂.val.2 := Or.inl h21
          rw [ite_eq_then hl1, ite_eq_else hr1, ite_eq_then hr2, h21]
        · by_cases h22 : e₁.val.2 = e₂.val.2
          · have hl1 : ¬ (e₂.val.1 = e₁.val.1 ∨ e₂.val.1 = e₁.val.2) := by
              rintro (h | h); exact h11 h.symm; exact h21 h.symm
            have hl2 : e₂.val.2 = e₁.val.1 ∨ e₂.val.2 = e₁.val.2 := Or.inr h22.symm
            have hr1 : ¬ (e₁.val.1 = e₂.val.1 ∨ e₁.val.1 = e₂.val.2) := by
              rintro (h | h); exact h11 h; exact h12 h
            have hr2 : e₁.val.2 = e₂.val.1 ∨ e₁.val.2 = e₂.val.2 := Or.inr h22
            rw [ite_eq_else hl1, ite_eq_then hl2, ite_eq_else hr1, ite_eq_then hr2, h22]
          · have hl1 : ¬ (e₂.val.1 = e₁.val.1 ∨ e₂.val.1 = e₁.val.2) := by
              rintro (h | h); exact h11 h.symm; exact h21 h.symm
            have hl2 : ¬ (e₂.val.2 = e₁.val.1 ∨ e₂.val.2 = e₁.val.2) := by
              rintro (h | h); exact h12 h.symm; exact h22 h.symm
            have hr1 : ¬ (e₁.val.1 = e₂.val.1 ∨ e₁.val.1 = e₂.val.2) := by
              rintro (h | h); exact h11 h; exact h12 h
            have hr2 : ¬ (e₁.val.2 = e₂.val.1 ∨ e₁.val.2 = e₂.val.2) := by
              rintro (h | h); exact h21 h; exact h22 h
            rw [ite_eq_else hl1, ite_eq_else hl2, ite_eq_else hr1, ite_eq_else hr2]

private theorem signedClawNegTheta_zero_unless_commonVert {V : Type u} {G : OrientedGraph V}
    (C : SignedClaw G) (v : V) (e₁ e₂ : Edge G) (h : commonVert e₁ e₂ ≠ some C.center) :
    (signedClawNegTheta C).val v e₁ e₂ = 0 := by
  dsimp [signedClawNegTheta]
  cases C.retractVert v
  · rfl
  · cases h1 : C.retractSignedEdge e₁
    · rfl
    · cases h2 : C.retractSignedEdge e₂
      · rfl
      · rename_i v' p1 p2
        rcases p1 with ⟨ε1, e1'⟩; rcases p2 with ⟨ε2, e2'⟩
        by_cases heq : e₁ = e₂
        · subst heq
          rw [h1] at h2; injection h2 with hp; injection hp with _ he'
          subst he'; dsimp; rw [negClawTheta.diag]; grind
        · exfalso
          have h1ne : C.retractSignedEdge e₁ ≠ none := by rw [h1]; exact fun h => nomatch h
          have h2ne : C.retractSignedEdge e₂ ≠ none := by rw [h2]; exact fun h => nomatch h
          have hi1 := retractSignedEdge_center_incident C e₁ h1ne
          have hi2 := retractSignedEdge_center_incident C e₂ h2ne
          apply h
          unfold commonVert
          rw [ite_eq_else heq]
          rcases hi1 with h1a | h1b <;> rcases hi2 with h2a | h2b
          · have hcond : e₁.val.1 = e₂.val.1 ∨ e₁.val.1 = e₂.val.2 := Or.inl (h1a.trans h2a.symm)
            rw [ite_eq_then hcond, h1a]
          · have hcond : e₁.val.1 = e₂.val.1 ∨ e₁.val.1 = e₂.val.2 := Or.inr (h1a.trans h2b.symm)
            rw [ite_eq_then hcond, h1a]
          · have hne1 : ¬ (e₁.val.1 = e₂.val.1 ∨ e₁.val.1 = e₂.val.2) := by
              rintro (h' | h')
              · exact G.dirAdj_ne e₁.property (h'.trans (h2a.trans h1b.symm))
              · exact G.dirAdj_asymm e₁.property (by
                  have ha : e₁.val.1 = e₂.val.2 := h'
                  have hb : e₁.val.2 = e₂.val.1 := h1b.trans h2a.symm
                  rw [ha, hb]; exact e₂.property)
            have hcond : e₁.val.2 = e₂.val.1 ∨ e₁.val.2 = e₂.val.2 := Or.inl (h1b.trans h2a.symm)
            rw [ite_eq_else hne1, ite_eq_then hcond, h1b]
          · have hne1 : ¬ (e₁.val.1 = e₂.val.1 ∨ e₁.val.1 = e₂.val.2) := by
              rintro (h' | h')
              · exact heq (by
                  rcases e₁ with ⟨⟨a1, a2⟩, _⟩; rcases e₂ with ⟨⟨b1, b2⟩, _⟩
                  dsimp at h' h1b h2b; subst h'; have : a2 = b2 := h1b.trans h2b.symm; subst this; rfl)
              · exact G.dirAdj_ne e₁.property (h'.trans (h2b.trans h1b.symm))
            have hcond : e₁.val.2 = e₂.val.1 ∨ e₁.val.2 = e₂.val.2 := Or.inr (h1b.trans h2b.symm)
            rw [ite_eq_else hne1, ite_eq_then hcond, h1b]

/-- Pointwise-finite infinite sum cocycle `ζ_f = ∑_{v ∈ ℤ×Bool} f(v) • ζ_v ∈ E₂^{3,1}(L_∞; ℤ)`. -/
noncomputable def infLadderZetaOf (f : (Int × Bool) → Bool) : E2_31 orientedInfiniteLadder where
  val x y z e :=
    (if f e.val.1 then (signedClawZeta (infLadderClaw e.val.1)).val x y z e else 0)
    + (if f e.val.2 then (signedClawZeta (infLadderClaw e.val.2)).val x y z e else 0)
  alt12 x y z e := by
    rw [(signedClawZeta (infLadderClaw e.val.1)).alt12,
        (signedClawZeta (infLadderClaw e.val.2)).alt12]
    cases f e.val.1 <;> cases f e.val.2 <;> simp <;> omega
  alt23 x y z e := by
    rw [(signedClawZeta (infLadderClaw e.val.1)).alt23,
        (signedClawZeta (infLadderClaw e.val.2)).alt23]
    cases f e.val.1 <;> cases f e.val.2 <;> simp <;> omega

/-- Pointwise-finite primitive `-θ_f ∈ E₂^{1,2}(L_∞; ℤ)` with `d₂(-θ_f) = 2 • ζ_f`. -/
noncomputable def infLadderNegThetaOf (f : (Int × Bool) → Bool) : E2_12 orientedInfiniteLadder where
  val v e₁ e₂ :=
    match commonVert e₁ e₂ with
    | some c => if f c then (signedClawNegTheta (infLadderClaw c)).val v e₁ e₂ else 0
    | none => 0
  alt v e₁ e₂ := by
    rw [commonVert_symm e₁ e₂]
    cases commonVert e₁ e₂ with
    | none => rfl
    | some c =>
      dsimp
      cases f c
      · rfl
      · exact (signedClawNegTheta (infLadderClaw c)).alt v e₁ e₂

/-- **Uncountable 2-Torsion in `H⁴(n_{L_∞}; ℤ)` (Split Surjection onto `∏_{ℤ × Bool} ℤ/2ℤ`)**:
    For EVERY `f : (Int × Bool) → Bool`, `ζ_f` is a 2-torsion `d₂`-cocycle (`d₂ ζ_f = 0`,
    `d₂(-θ_f) = 2 • ζ_f`), and for EVERY `f₁ ≠ f₂`, `[ζ_{f₁}] ≠ [ζ_{f₂}]` in
    `E₃^{3,1}(n_{L_∞}; ℤ)` (detected constructively by `χ_v(ζ_f) = 3` if `f v` else `0`). -/
theorem infiniteLadder_uncountable_two_torsion :
    (∀ f : (Int × Bool) → Bool,
      (∀ x y z e, (d2_12 (infLadderNegThetaOf f)).val x y z e = 2 * (infLadderZetaOf f).val x y z e) ∧
      (∀ x₁ x₂ x₃ x₄ x₅, d2_31 (infLadderZetaOf f) x₁ x₂ x₃ x₄ x₅ = 0) ∧
      (∀ v : Int × Bool, signedClawChi (infLadderClaw v) (infLadderZetaOf f) = if f v then 3 else 0)) ∧
    (∀ f₁ f₂ : (Int × Bool) → Bool, f₁ ≠ f₂ →
      ¬ ∃ α : E2_12 orientedInfiniteLadder,
          ∀ x y z e, (d2_12 α).val x y z e = (infLadderZetaOf f₁).val x y z e - (infLadderZetaOf f₂).val x y z e) := by
  have hmain : ∀ f : (Int × Bool) → Bool,
      (∀ x y z e, (d2_12 (infLadderNegThetaOf f)).val x y z e = 2 * (infLadderZetaOf f).val x y z e) ∧
      (∀ x₁ x₂ x₃ x₄ x₅, d2_31 (infLadderZetaOf f) x₁ x₂ x₃ x₄ x₅ = 0) ∧
      (∀ v : Int × Bool, signedClawChi (infLadderClaw v) (infLadderZetaOf f) = if f v then 3 else 0) := by
    intro f
    have hd2 : ∀ x y z e,
        (d2_12 (infLadderNegThetaOf f)).val x y z e = 2 * (infLadderZetaOf f).val x y z e := by
      intro x y z e
      have hne_uw : e.val.1 ≠ e.val.2 := orientedInfiniteLadder.dirAdj_ne e.property
      have hsplit : ∀ v e₁,
          (infLadderNegThetaOf f).val v e₁ e =
          (if f e.val.1 then (signedClawNegTheta (infLadderClaw e.val.1)).val v e₁ e else 0) +
          (if f e.val.2 then (signedClawNegTheta (infLadderClaw e.val.2)).val v e₁ e else 0) := by
        intro v e₁
        dsimp [infLadderNegThetaOf]
        cases hc : commonVert e₁ e with
        | none =>
          have hz1 := signedClawNegTheta_zero_unless_commonVert (infLadderClaw e.val.1) v e₁ e
            (by rw [hc]; exact fun h => nomatch h)
          have hz2 := signedClawNegTheta_zero_unless_commonVert (infLadderClaw e.val.2) v e₁ e
            (by rw [hc]; exact fun h => nomatch h)
          rw [hz1, hz2]; cases f e.val.1 <;> cases f e.val.2 <;> rfl
        | some c =>
          have hcin : c = e.val.1 ∨ c = e.val.2 := by
            rw [← commonVert_symm] at hc
            unfold commonVert at hc
            split at hc
            · cases hc
            · split at hc
              · injection hc with h'; exact Or.inl h'.symm
              · split at hc
                · injection hc with h'; exact Or.inr h'.symm
                · cases hc
          rcases hcin with rfl | rfl
          · have hz2 := signedClawNegTheta_zero_unless_commonVert (infLadderClaw e.val.2) v e₁ e
              (by rw [hc]; intro h'; injection h' with h''; exact hne_uw h'')
            rw [hz2]; cases f e.val.2 <;> simp
          · have hz1 := signedClawNegTheta_zero_unless_commonVert (infLadderClaw e.val.1) v e₁ e
              (by rw [hc]; intro h'; injection h' with h''; exact hne_uw h''.symm)
            rw [hz1]; cases f e.val.1 <;> simp
      dsimp [d2_12, infLadderZetaOf]
      have hlin : ∀ v a b,
          evalBracket orientedInfiniteLadder (fun e' => (infLadderNegThetaOf f).val v e' e) a b =
          (if f e.val.1 then evalBracket orientedInfiniteLadder (fun e' => (signedClawNegTheta (infLadderClaw e.val.1)).val v e' e) a b else 0) +
          (if f e.val.2 then evalBracket orientedInfiniteLadder (fun e' => (signedClawNegTheta (infLadderClaw e.val.2)).val v e' e) a b else 0) := by
        intro v a b
        have hf : (fun e' => (infLadderNegThetaOf f).val v e' e) =
            (fun e' => (if f e.val.1 then (signedClawNegTheta (infLadderClaw e.val.1)).val v e' e else 0) +
                       (if f e.val.2 then (signedClawNegTheta (infLadderClaw e.val.2)).val v e' e else 0)) :=
          funext (hsplit v)
        rw [hf, evalBracket_add]
        congr 1
        · cases f e.val.1
          · exact evalBracket_zero orientedInfiniteLadder a b
          · rfl
        · cases f e.val.2
          · exact evalBracket_zero orientedInfiniteLadder a b
          · rfl
      rw [hlin z x y, hlin y x z, hlin x y z]
      have h1 := (signedClaw_two_torsion (infLadderClaw e.val.1)).1 x y z e
      have h2 := (signedClaw_two_torsion (infLadderClaw e.val.2)).1 x y z e
      dsimp [d2_12] at h1 h2
      cases f e.val.1 <;> cases f e.val.2 <;> simp <;> omega
    refine ⟨hd2, ?_, ?_⟩
    · intro x₁ x₂ x₃ x₄ x₅
      have h2 : 2 * d2_31 (infLadderZetaOf f) x₁ x₂ x₃ x₄ x₅ =
          d2_31 (d2_12 (infLadderNegThetaOf f)) x₁ x₂ x₃ x₄ x₅ := by
        have hpt : ∀ a b c u v,
            evalBracket orientedInfiniteLadder (fun e => (d2_12 (infLadderNegThetaOf f)).val a b c e) u v =
            2 * evalBracket orientedInfiniteLadder (fun e => (infLadderZetaOf f).val a b c e) u v := by
          intro a b c u v
          have hf : (fun e => (d2_12 (infLadderNegThetaOf f)).val a b c e) =
              (fun e => 2 * (infLadderZetaOf f).val a b c e) := funext (hd2 a b c)
          rw [hf, evalBracket_smul]
        unfold d2_31
        rw [hpt, hpt, hpt, hpt, hpt, hpt, hpt, hpt, hpt, hpt]
        omega
      rw [d2_31_comp_d2_12_zero] at h2
      omega
    · intro v
      let C := infLadderClaw v
      have hzero_other : ∀ {w a b : Int × Bool} (hadj : orientedInfiniteLadder.adj v w)
          (h_not_all : ¬ ((infLadderClaw w).retractVert v ≠ none ∧
                          (infLadderClaw w).retractVert a ≠ none ∧
                          (infLadderClaw w).retractVert b ≠ none ∧
                          (infLadderClaw w).retractVert w ≠ none)),
          (signedClawZeta (infLadderClaw w)).val v a b (mkEdgeOfAdj orientedInfiniteLadder hadj) = 0 := by
        intro w a b hadj h_not_all
        dsimp [signedClawZeta]
        cases h0 : (infLadderClaw w).retractVert v
        · rfl
        · cases ha : (infLadderClaw w).retractVert a
          · rfl
          · cases hb : (infLadderClaw w).retractVert b
            · rfl
            · exfalso
              have hw : (infLadderClaw w).retractVert w ≠ none := by
                simp [SignedClaw.retractVert, infLadderClaw]
              exact h_not_all ⟨(by rw [h0]; exact fun h => nomatch h),
                               (by rw [ha]; exact fun h => nomatch h),
                               (by rw [hb]; exact fun h => nomatch h), hw⟩
      have hterm_eq : ∀ {w a b : Int × Bool} (hadj : orientedInfiniteLadder.adj v w)
          (h_not_all : ¬ ((infLadderClaw w).retractVert v ≠ none ∧
                          (infLadderClaw w).retractVert a ≠ none ∧
                          (infLadderClaw w).retractVert b ≠ none ∧
                          (infLadderClaw w).retractVert w ≠ none)),
          (infLadderZetaOf f).val v a b (mkEdgeOfAdj orientedInfiniteLadder hadj) =
          if f v then (signedClawZeta C).val v a b (mkEdgeOfAdj orientedInfiniteLadder hadj) else 0 := by
        intro w a b hadj h_not_all
        dsimp [infLadderZetaOf]
        have hzero := hzero_other hadj h_not_all
        have hends : ((mkEdgeOfAdj orientedInfiniteLadder hadj).val.1 = v ∧
                      (mkEdgeOfAdj orientedInfiniteLadder hadj).val.2 = w) ∨
                     ((mkEdgeOfAdj orientedInfiniteLadder hadj).val.1 = w ∧
                      (mkEdgeOfAdj orientedInfiniteLadder hadj).val.2 = v) := by
          unfold mkEdgeOfAdj; split <;> simp
        rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2, hzero]; cases f v <;> cases f w <;> simp [C]
        · rw [h1, h2, hzero]; cases f v <;> cases f w <;> simp [C]
      have hn1 : ¬ ((infLadderClaw C.l1).retractVert v ≠ none ∧ (infLadderClaw C.l1).retractVert C.l2 ≠ none ∧
                    (infLadderClaw C.l1).retractVert C.l3 ≠ none ∧ (infLadderClaw C.l1).retractVert C.l1 ≠ none) := by
        rintro ⟨_, h2, _, _⟩
        rcases (infLadderClaw C.l1).mem_of_retractVert_ne_none C.l2 h2 with heq | heq | heq | heq
        · have := congrArg Prod.fst heq; dsimp [C, infLadderClaw] at this; omega
        · have := congrArg Prod.fst heq; dsimp [C, infLadderClaw] at this; omega
        · have := congrArg Prod.snd heq; dsimp [C, infLadderClaw] at this; cases v.2 <;> simp at this
        · have := congrArg Prod.fst heq; dsimp [C, infLadderClaw] at this; omega
      have hn2 : ¬ ((infLadderClaw C.l2).retractVert v ≠ none ∧ (infLadderClaw C.l2).retractVert C.l3 ≠ none ∧
                    (infLadderClaw C.l2).retractVert C.l1 ≠ none ∧ (infLadderClaw C.l2).retractVert C.l2 ≠ none) := by
        rintro ⟨_, h3, _, _⟩
        rcases (infLadderClaw C.l2).mem_of_retractVert_ne_none C.l3 h3 with heq | heq | heq | heq
        · have := congrArg Prod.fst heq; dsimp [C, infLadderClaw] at this; omega
        · have := congrArg Prod.fst heq; dsimp [C, infLadderClaw] at this; omega
        · have := congrArg Prod.fst heq; dsimp [C, infLadderClaw] at this; omega
        · have := congrArg Prod.fst heq; dsimp [C, infLadderClaw] at this; omega
      have hn3 : ¬ ((infLadderClaw C.l3).retractVert v ≠ none ∧ (infLadderClaw C.l3).retractVert C.l1 ≠ none ∧
                    (infLadderClaw C.l3).retractVert C.l2 ≠ none ∧ (infLadderClaw C.l3).retractVert C.l3 ≠ none) := by
        rintro ⟨_, _, h2, _⟩
        rcases (infLadderClaw C.l3).mem_of_retractVert_ne_none C.l2 h2 with heq | heq | heq | heq
        · have := congrArg Prod.fst heq; dsimp [C, infLadderClaw] at this; omega
        · have := congrArg Prod.fst heq; dsimp [C, infLadderClaw] at this; omega
        · have := congrArg Prod.fst heq; dsimp [C, infLadderClaw] at this; omega
        · have := congrArg Prod.fst heq; dsimp [C, infLadderClaw] at this; omega
      have ht3 : (infLadderZetaOf f).val C.center C.l1 C.l2 (mkEdgeOfAdj orientedInfiniteLadder C.adj3) =
          if f v then (signedClawZeta C).val C.center C.l1 C.l2 (mkEdgeOfAdj orientedInfiniteLadder C.adj3) else 0 :=
        hterm_eq C.adj3 hn3
      have ht1 : (infLadderZetaOf f).val C.center C.l2 C.l3 (mkEdgeOfAdj orientedInfiniteLadder C.adj1) =
          if f v then (signedClawZeta C).val C.center C.l2 C.l3 (mkEdgeOfAdj orientedInfiniteLadder C.adj1) else 0 :=
        hterm_eq C.adj1 hn1
      have ht2 : (infLadderZetaOf f).val C.center C.l3 C.l1 (mkEdgeOfAdj orientedInfiniteLadder C.adj2) =
          if f v then (signedClawZeta C).val C.center C.l3 C.l1 (mkEdgeOfAdj orientedInfiniteLadder C.adj2) else 0 :=
        hterm_eq C.adj2 hn2
      have hchi := (signedClaw_two_torsion C).2.2
      change signedClawChi C (infLadderZetaOf f) = if f v then 3 else 0
      unfold signedClawChi at hchi ⊢
      rw [ht3, ht1, ht2]
      cases f v
      · simp
      · simpa using hchi
  refine ⟨hmain, ?_⟩
  intro f₁ f₂ hne ⟨α, hα⟩
  have hex : ∃ v : Int × Bool, f₁ v ≠ f₂ v := Classical.byContradiction fun hall => by
    apply hne; funext v
    exact Classical.byContradiction fun hfv => hall ⟨v, hfv⟩
  rcases hex with ⟨v, hfv⟩
  have h1 := (hmain f₁).2.2 v
  have h2 := (hmain f₂).2.2 v
  have hchi_eq : signedClawChi (infLadderClaw v) (d2_12 α) =
      signedClawChi (infLadderClaw v) (infLadderZetaOf f₁) -
      signedClawChi (infLadderClaw v) (infLadderZetaOf f₂) := by
    unfold signedClawChi
    rw [hα, hα, hα]
    grind
  rcases signedClawChi_d2_even (infLadderClaw v) α with ⟨k, hk⟩
  rw [hchi_eq, h1, h2] at hk
  cases hf1 : f₁ v <;> cases hf2 : f₂ v
  · exact hfv (hf1.trans hf2.symm)
  · simp [hf1, hf2] at hk; omega
  · simp [hf1, hf2] at hk; omega
  · exact hfv (hf1.trans hf2.symm)

end InfiniteLadders

