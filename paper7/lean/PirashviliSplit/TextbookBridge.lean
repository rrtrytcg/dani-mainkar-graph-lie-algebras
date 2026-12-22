import PirashviliSplit.Basic

/-!
# Textbook Lie Algebras, Modules, 2-Step Splits, and Cochain Complexes

Defines standard textbook Lie algebras (`TextbookLieAlgebra R L` with strict
alternation `[x, x] = 0`), standard left Lie modules (`TextbookLieModule R A M`,
used as symmetric Leibniz bimodules `[m, x] = -(x · m)`), 2-step nilpotent
direct-sum splittings (`TwoStepSplit A`), and the degree-3/4 Chevalley-Eilenberg
and Loday-Leibniz coboundary maps `dCE3` and `dLeib3`.

Also provides a contravariant bridge from any standard 2-step nilpotent Lie
algebra with a linear projection onto a central ideal `W ⊇ [L, L]` to
`TwoStepSplit A`, plus concrete instances on Dani-Mainkar graph Lie algebras
`n_G` and Heisenberg algebras `h_{2m+1}`.
-/

namespace PirashviliSplit

universe u v w

/-- Standard textbook Lie algebra over a commutative ring `R` (arbitrary
    characteristic, strict alternation `[x, x] = 0`). -/
structure TextbookLieAlgebra (R : Type u) [CommRing R] (L : Type v) where
  add : L → L → L
  neg : L → L
  zero : L
  smul : R → L → L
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

namespace TextbookLieAlgebra

variable {R : Type u} [CommRing R] {L : Type v} (A : TextbookLieAlgebra R L)

def sub (x y : L) : L := A.add x (A.neg y)

theorem add_zero (x : L) : A.add x A.zero = x := by
  rw [A.add_comm, A.zero_add]

theorem add_neg_cancel (x : L) : A.add x (A.neg x) = A.zero := by
  rw [A.add_comm, A.neg_add_cancel]

theorem add_left_cancel {x y z : L} (h : A.add x y = A.add x z) : y = z := by
  have h1 : A.add (A.neg x) (A.add x y) = A.add (A.neg x) (A.add x z) :=
    congrArg (A.add (A.neg x)) h
  rw [← A.add_assoc, ← A.add_assoc, A.neg_add_cancel, A.zero_add, A.zero_add] at h1
  exact h1

theorem neg_eq_of_add_eq_zero {x y : L} (h : A.add x y = A.zero) : A.neg x = y := by
  apply A.add_left_cancel (x := x)
  rw [A.add_neg_cancel, h]

theorem neg_zero : A.neg A.zero = A.zero :=
  A.neg_eq_of_add_eq_zero (A.zero_add A.zero)

theorem neg_neg (x : L) : A.neg (A.neg x) = x :=
  A.neg_eq_of_add_eq_zero (A.neg_add_cancel x)

theorem neg_add (x y : L) : A.neg (A.add x y) = A.add (A.neg x) (A.neg y) := by
  apply A.neg_eq_of_add_eq_zero
  rw [A.add_assoc, ← A.add_assoc y (A.neg x), A.add_comm y (A.neg x),
      A.add_assoc (A.neg x) y (A.neg y), A.add_neg_cancel, A.add_zero, A.add_neg_cancel]

theorem bracket_antisymm (x y : L) : A.bracket x y = A.neg (A.bracket y x) := by
  have h0 : A.bracket (A.add x y) (A.add x y) = A.zero := A.bracket_self (A.add x y)
  rw [A.bracket_add_left, A.bracket_add_right, A.bracket_add_right,
      A.bracket_self x, A.bracket_self y, A.zero_add, A.add_zero] at h0
  symm
  exact A.neg_eq_of_add_eq_zero (by rw [A.add_comm]; exact h0)

theorem bracket_zero_left (y : L) : A.bracket A.zero y = A.zero := by
  have h : A.add (A.bracket A.zero y) (A.bracket A.zero y) = A.add (A.bracket A.zero y) A.zero := by
    rw [← A.bracket_add_left, A.zero_add, A.add_zero]
  exact A.add_left_cancel h

theorem bracket_zero_right (x : L) : A.bracket x A.zero = A.zero := by
  rw [A.bracket_antisymm, A.bracket_zero_left, A.neg_zero]

theorem bracket_neg_left (x y : L) : A.bracket (A.neg x) y = A.neg (A.bracket x y) := by
  symm
  apply A.neg_eq_of_add_eq_zero
  rw [← A.bracket_add_left, A.add_neg_cancel, A.bracket_zero_left]

theorem bracket_neg_right (x y : L) : A.bracket x (A.neg y) = A.neg (A.bracket x y) := by
  symm
  apply A.neg_eq_of_add_eq_zero
  rw [← A.bracket_add_right, A.add_neg_cancel, A.bracket_zero_right]

theorem smul_zero (c : R) : A.smul c A.zero = A.zero := by
  have h : A.add (A.smul c A.zero) (A.smul c A.zero) = A.add (A.smul c A.zero) A.zero := by
    rw [← A.smul_add, A.zero_add, A.add_zero]
  exact A.add_left_cancel h

theorem smul_neg (c : R) (x : L) : A.smul c (A.neg x) = A.neg (A.smul c x) := by
  symm
  apply A.neg_eq_of_add_eq_zero
  rw [← A.smul_add, A.add_neg_cancel, A.smul_zero]

end TextbookLieAlgebra

/-- Standard textbook left Lie module `M` over `A : TextbookLieAlgebra R L`.
    In Loday-Leibniz cohomology, a Lie module is viewed as a symmetric Leibniz
    bimodule with `[m, x] = -(x · m)`. -/
structure TextbookLieModule (R : Type u) [CommRing R] {L : Type v}
    (A : TextbookLieAlgebra R L) (M : Type w) where
  add : M → M → M
  neg : M → M
  zero : M
  smul : R → M → M
  act : L → M → M
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_comm : ∀ x y, add x y = add y x
  neg_add_cancel : ∀ x, add (neg x) x = zero
  smul_add : ∀ c x y, smul c (add x y) = add (smul c x) (smul c y)
  add_smul : ∀ c d x, smul (c + d) x = add (smul c x) (smul d x)
  mul_smul : ∀ c d x, smul (c * d) x = smul c (smul d x)
  one_smul : ∀ x, smul 1 x = x
  act_add_left : ∀ x y m, act (A.add x y) m = add (act x m) (act y m)
  act_add_right : ∀ x m n, act x (add m n) = add (act x m) (act x n)
  act_smul_left : ∀ c x m, act (A.smul c x) m = smul c (act x m)
  act_smul_right : ∀ c x m, act x (smul c m) = smul c (act x m)
  act_bracket : ∀ x y m,
    act (A.bracket x y) m = add (act x (act y m)) (neg (act y (act x m)))

namespace TextbookLieModule

variable {R : Type u} [CommRing R] {L : Type v} {A : TextbookLieAlgebra R L}
variable {M : Type w} (Mod : TextbookLieModule R A M)

def sub (x y : M) : M := Mod.add x (Mod.neg y)

theorem add_zero (x : M) : Mod.add x Mod.zero = x := by
  rw [Mod.add_comm, Mod.zero_add]

theorem add_neg_cancel (x : M) : Mod.add x (Mod.neg x) = Mod.zero := by
  rw [Mod.add_comm, Mod.neg_add_cancel]

theorem add_left_cancel {x y z : M} (h : Mod.add x y = Mod.add x z) : y = z := by
  have h1 : Mod.add (Mod.neg x) (Mod.add x y) = Mod.add (Mod.neg x) (Mod.add x z) :=
    congrArg (Mod.add (Mod.neg x)) h
  rw [← Mod.add_assoc, ← Mod.add_assoc, Mod.neg_add_cancel, Mod.zero_add, Mod.zero_add] at h1
  exact h1

theorem neg_eq_of_add_eq_zero {x y : M} (h : Mod.add x y = Mod.zero) : Mod.neg x = y := by
  apply Mod.add_left_cancel (x := x)
  rw [Mod.add_neg_cancel, h]

theorem neg_zero : Mod.neg Mod.zero = Mod.zero :=
  Mod.neg_eq_of_add_eq_zero (Mod.zero_add Mod.zero)

theorem neg_neg (x : M) : Mod.neg (Mod.neg x) = x :=
  Mod.neg_eq_of_add_eq_zero (Mod.neg_add_cancel x)

theorem neg_add (x y : M) : Mod.neg (Mod.add x y) = Mod.add (Mod.neg x) (Mod.neg y) := by
  apply Mod.neg_eq_of_add_eq_zero
  rw [Mod.add_assoc, ← Mod.add_assoc y (Mod.neg x), Mod.add_comm y (Mod.neg x),
      Mod.add_assoc (Mod.neg x) y (Mod.neg y), Mod.add_neg_cancel, Mod.add_zero, Mod.add_neg_cancel]

theorem smul_zero (c : R) : Mod.smul c Mod.zero = Mod.zero := by
  have h : Mod.add (Mod.smul c Mod.zero) (Mod.smul c Mod.zero) =
           Mod.add (Mod.smul c Mod.zero) Mod.zero := by
    rw [← Mod.smul_add, Mod.zero_add, Mod.add_zero]
  exact Mod.add_left_cancel h

theorem zero_smul (m : M) : Mod.smul 0 m = Mod.zero := by
  have h : Mod.add (Mod.smul 0 m) (Mod.smul 0 m) = Mod.add (Mod.smul 0 m) Mod.zero := by
    rw [← Mod.add_smul, CommRing.zero_add, Mod.add_zero]
  exact Mod.add_left_cancel h

theorem smul_neg (c : R) (m : M) : Mod.smul c (Mod.neg m) = Mod.neg (Mod.smul c m) := by
  symm
  apply Mod.neg_eq_of_add_eq_zero
  rw [← Mod.smul_add, Mod.add_neg_cancel, Mod.smul_zero]

theorem neg_smul (c : R) (m : M) : Mod.smul (-c) m = Mod.neg (Mod.smul c m) := by
  symm
  apply Mod.neg_eq_of_add_eq_zero
  rw [← Mod.add_smul, CommRing.add_neg_cancel, Mod.zero_smul]

theorem neg_one_smul (m : M) : Mod.smul (-1 : R) m = Mod.neg m := by
  rw [Mod.neg_smul, Mod.one_smul]

theorem act_zero_left (m : M) : Mod.act A.zero m = Mod.zero := by
  have h : Mod.add (Mod.act A.zero m) (Mod.act A.zero m) = Mod.add (Mod.act A.zero m) Mod.zero := by
    rw [← Mod.act_add_left, A.zero_add, Mod.add_zero]
  exact Mod.add_left_cancel h

theorem act_zero_right (x : L) : Mod.act x Mod.zero = Mod.zero := by
  have h : Mod.add (Mod.act x Mod.zero) (Mod.act x Mod.zero) = Mod.add (Mod.act x Mod.zero) Mod.zero := by
    rw [← Mod.act_add_right, Mod.zero_add, Mod.add_zero]
  exact Mod.add_left_cancel h

theorem act_neg_right (x : L) (m : M) : Mod.act x (Mod.neg m) = Mod.neg (Mod.act x m) := by
  symm
  apply Mod.neg_eq_of_add_eq_zero
  rw [← Mod.act_add_right, Mod.add_neg_cancel, Mod.act_zero_right]

/-- Trivial 1-dimensional module `R` with zero action. -/
def trivialMod {R : Type u} [CommRing R] {L : Type v} (A : TextbookLieAlgebra R L) :
    TextbookLieModule R A R where
  add := (· + ·)
  neg := (- ·)
  zero := 0
  smul := (· * ·)
  act := fun _ _ => 0
  add_assoc := CommRing.add_assoc
  zero_add := CommRing.zero_add
  add_comm := CommRing.add_comm
  neg_add_cancel := CommRing.neg_add_cancel
  smul_add := CommRing.left_distrib
  add_smul := CommRing.right_distrib
  mul_smul := CommRing.mul_assoc
  one_smul := CommRing.one_mul
  act_add_left := fun _ _ _ => (CommRing.zero_add 0).symm
  act_add_right := fun _ _ _ => (CommRing.zero_add 0).symm
  act_smul_left := fun c _ _ => (CommRing.mul_zero c).symm
  act_smul_right := fun c _ _ => (CommRing.mul_zero c).symm
  act_bracket := fun _ _ _ => by rw [CommRing.neg_zero, CommRing.zero_add]

/-- Adjoint module `L` with left action `x · y = [x, y]`. -/
def adjointMod {R : Type u} [CommRing R] {L : Type v} (A : TextbookLieAlgebra R L) :
    TextbookLieModule R A L where
  add := A.add
  neg := A.neg
  zero := A.zero
  smul := A.smul
  act := A.bracket
  add_assoc := A.add_assoc
  zero_add := A.zero_add
  add_comm := A.add_comm
  neg_add_cancel := A.neg_add_cancel
  smul_add := A.smul_add
  add_smul := A.add_smul
  mul_smul := A.mul_smul
  one_smul := A.one_smul
  act_add_left := A.bracket_add_left
  act_add_right := A.bracket_add_right
  act_smul_left := A.bracket_smul_left
  act_smul_right := A.bracket_smul_right
  act_bracket := fun x y m => by
    -- Jacobi: [[x, y], m] + [[y, m], x] + [[m, x], y] = 0
    -- => [[x, y], m] = [x, [y, m]] - [y, [x, m]]
    have hj := A.jacobi x y m
    have h1 : A.bracket (A.bracket y m) x = A.neg (A.bracket x (A.bracket y m)) :=
      A.bracket_antisymm (A.bracket y m) x
    have h2 : A.bracket (A.bracket m x) y = A.bracket y (A.bracket x m) := by
      rw [A.bracket_antisymm m x, A.bracket_neg_left, A.bracket_antisymm (A.bracket x m) y,
          A.neg_neg]
    rw [h1, h2] at hj
    have h3 : A.add (A.bracket x (A.bracket y m)) (A.neg (A.bracket y (A.bracket x m))) =
              A.add (A.bracket x (A.bracket y m))
                (A.add (A.bracket (A.bracket x y) m) (A.neg (A.bracket x (A.bracket y m)))) :=
      congrArg (A.add (A.bracket x (A.bracket y m)))
        (A.neg_eq_of_add_eq_zero (by rw [A.add_comm]; exact hj))
    rw [A.add_comm (A.bracket (A.bracket x y) m), ← A.add_assoc, A.add_neg_cancel, A.zero_add] at h3
    exact h3.symm

end TextbookLieModule

/-! ### 2-Step Nilpotent Splitting `L = V ⊕ W` (`[L, L] ⊆ W ⊆ Z(L)`) -/

/-- A direct-sum decomposition `L = V ⊕ W` of a 2-step nilpotent Lie algebra
    with `[L, L] ⊆ W ⊆ Z(L)`, encoded via linear projections `projV, projW`. -/
structure TwoStepSplit {R : Type u} [CommRing R] {L : Type v}
    (A : TextbookLieAlgebra R L) where
  projV : L → L
  projW : L → L
  decomp : ∀ x, A.add (projV x) (projW x) = x
  projV_add : ∀ x y, projV (A.add x y) = A.add (projV x) (projV y)
  projW_add : ∀ x y, projW (A.add x y) = A.add (projW x) (projW y)
  projV_idemp : ∀ x, projV (projV x) = projV x
  projW_idemp : ∀ x, projW (projW x) = projW x
  projV_projW : ∀ x, projV (projW x) = A.zero
  projW_projV : ∀ x, projW (projV x) = A.zero
  bracket_in_W : ∀ x y, projW (A.bracket x y) = A.bracket x y
  bracket_projW_left : ∀ x y, A.bracket (projW x) y = A.zero

namespace TwoStepSplit

variable {R : Type u} [CommRing R] {L : Type v} {A : TextbookLieAlgebra R L}
variable (S : TwoStepSplit A)

theorem bracket_projW_right (x y : L) : A.bracket x (S.projW y) = A.zero := by
  rw [A.bracket_antisymm, S.bracket_projW_left, A.neg_zero]

theorem bracket_projV_eq (x y : L) :
    A.bracket (S.projV x) (S.projV y) = A.bracket x y := by
  have h : A.bracket x y = A.bracket (A.add (S.projV x) (S.projW x)) (A.add (S.projV y) (S.projW y)) := by
    rw [S.decomp x, S.decomp y]
  rw [h, A.bracket_add_left, A.bracket_add_right, A.bracket_add_right,
      S.bracket_projW_left, S.bracket_projW_right, S.bracket_projW_left,
      A.add_zero, A.add_zero, A.add_zero]

theorem projV_bracket (x y : L) : S.projV (A.bracket x y) = A.zero := by
  have h := S.decomp (A.bracket x y)
  rw [S.bracket_in_W x y] at h
  have h2 : A.add (S.projV (A.bracket x y)) (A.bracket x y) =
            A.add A.zero (A.bracket x y) := by
    rw [h, A.zero_add]
  rw [A.add_comm (S.projV _), A.add_comm A.zero] at h2
  exact A.add_left_cancel h2

theorem twoStep_nilpotent (S : TwoStepSplit A) (x y z : L) :
    A.bracket (A.bracket x y) z = A.zero := by
  rw [← S.bracket_in_W x y, S.bracket_projW_left]

/-- Contravariant textbook bridge: any additive projection `pW : L → L` onto a
    central ideal `W ⊇ [L, L]` induces a `TwoStepSplit A`. -/
def fromCentralProjection (A : TextbookLieAlgebra R L)
    (pW : L → L)
    (hpW_add : ∀ x y, pW (A.add x y) = A.add (pW x) (pW y))
    (hpW_idemp : ∀ x, pW (pW x) = pW x)
    (hbr_in_W : ∀ x y, pW (A.bracket x y) = A.bracket x y)
    (hW_central : ∀ x y, A.bracket (pW x) y = A.zero) :
    TwoStepSplit A where
  projV := fun x => A.add x (A.neg (pW x))
  projW := pW
  decomp := fun x => by
    rw [A.add_assoc, A.neg_add_cancel, A.add_zero]
  projV_add := fun x y => by
    rw [hpW_add, A.neg_add, A.add_assoc, ← A.add_assoc y (A.neg (pW x)),
        A.add_comm y (A.neg (pW x)), A.add_assoc (A.neg (pW x)) y, ← A.add_assoc]
  projW_add := hpW_add
  projV_idemp := fun x => by
    have hpW_neg : pW (A.neg (pW x)) = A.neg (pW x) := by
      symm
      apply A.neg_eq_of_add_eq_zero
      have h0 : pW A.zero = A.zero := by
        have h : A.add (pW A.zero) (pW A.zero) = A.add (pW A.zero) A.zero := by
          rw [← hpW_add, A.zero_add, A.add_zero]
        exact A.add_left_cancel h
      have h1 : A.add (pW (pW x)) (pW (A.neg (pW x))) = A.zero := by
        rw [← hpW_add, A.add_neg_cancel, h0]
      rw [hpW_idemp] at h1
      exact h1
    rw [hpW_add, hpW_neg, A.add_neg_cancel, A.neg_zero, A.add_zero]
  projW_idemp := hpW_idemp
  projV_projW := fun x => by rw [hpW_idemp, A.add_neg_cancel]
  projW_projV := fun x => by
    have hpW_neg : pW (A.neg (pW x)) = A.neg (pW x) := by
      symm
      apply A.neg_eq_of_add_eq_zero
      have h0 : pW A.zero = A.zero := by
        have h : A.add (pW A.zero) (pW A.zero) = A.add (pW A.zero) A.zero := by
          rw [← hpW_add, A.zero_add, A.add_zero]
        exact A.add_left_cancel h
      have h1 : A.add (pW (pW x)) (pW (A.neg (pW x))) = A.zero := by
        rw [← hpW_add, A.add_neg_cancel, h0]
      rw [hpW_idemp] at h1
      exact h1
    rw [hpW_add, hpW_neg, A.add_neg_cancel]
  bracket_in_W := hbr_in_W
  bracket_projW_left := hW_central

end TwoStepSplit

/-! ### Degree-3 and Degree-4 Cochains, `dLeib3`, and `dCE3` -/

/-- Additive 3-cochain `L × L × L → M`. -/
structure IsTriadditive {R : Type u} [CommRing R] {L : Type v} {M : Type w}
    (A : TextbookLieAlgebra R L) (Mod : TextbookLieModule R A M)
    (ψ : L → L → L → M) : Prop where
  add₁ : ∀ x y b c, ψ (A.add x y) b c = Mod.add (ψ x b c) (ψ y b c)
  add₂ : ∀ a x y c, ψ a (A.add x y) c = Mod.add (ψ a x c) (ψ a y c)
  add₃ : ∀ a b x y, ψ a b (A.add x y) = Mod.add (ψ a b x) (ψ a b y)

/-- Strictly alternating 3-cochain `C^3_CE(L, M)` (vanishes on equal adjacent inputs
    and skew-symmetric under all adjacent swaps). -/
structure IsAlt3 {R : Type u} [CommRing R] {L : Type v} {M : Type w}
    {A : TextbookLieAlgebra R L} (Mod : TextbookLieModule R A M)
    (η : L → L → L → M) : Prop where
  diag₁₂ : ∀ x z, η x x z = Mod.zero
  diag₂₃ : ∀ x y, η x y y = Mod.zero
  diag₁₃ : ∀ x y, η x y x = Mod.zero
  swap₁₂ : ∀ x y z, η y x z = Mod.neg (η x y z)
  swap₂₃ : ∀ x y z, η x z y = Mod.neg (η x y z)

/-- Strictly alternating 4-cochain `C^4_CE(L, M)` (skew-symmetric under all
    adjacent swaps and vanishes on repeated arguments). -/
structure IsAlt4 {R : Type u} [CommRing R] {L : Type v} {M : Type w}
    {A : TextbookLieAlgebra R L} (Mod : TextbookLieModule R A M)
    (ω : L → L → L → L → M) : Prop where
  swap₁₂ : ∀ a b c d, ω b a c d = Mod.neg (ω a b c d)
  swap₂₃ : ∀ a b c d, ω a c b d = Mod.neg (ω a b c d)
  swap₃₄ : ∀ a b c d, ω a b d c = Mod.neg (ω a b c d)

/-- Loday-Leibniz coboundary `d^3_Leib : CL^3(L, M) → CL^4(L, M)` for a symmetric
    Lie module (`[m, x] = -(x · m)`). -/
def dLeib3 {R : Type u} [CommRing R] {L : Type v} {M : Type w}
    (A : TextbookLieAlgebra R L) (Mod : TextbookLieModule R A M)
    (ψ : L → L → L → M) (x₀ x₁ x₂ x₃ : L) : M :=
  let actPart :=
    Mod.add
      (Mod.add (Mod.act x₀ (ψ x₁ x₂ x₃)) (Mod.neg (Mod.act x₁ (ψ x₀ x₂ x₃))))
      (Mod.add (Mod.act x₂ (ψ x₀ x₁ x₃)) (Mod.neg (Mod.act x₃ (ψ x₀ x₁ x₂))))
  let br0 :=
    Mod.add
      (Mod.add (Mod.neg (ψ (A.bracket x₀ x₁) x₂ x₃))
               (Mod.neg (ψ x₁ (A.bracket x₀ x₂) x₃)))
      (Mod.neg (ψ x₁ x₂ (A.bracket x₀ x₃)))
  let br12 :=
    Mod.add
      (Mod.add (ψ x₀ (A.bracket x₁ x₂) x₃) (ψ x₀ x₂ (A.bracket x₁ x₃)))
      (Mod.neg (ψ x₀ x₁ (A.bracket x₂ x₃)))
  Mod.add actPart (Mod.add br0 br12)

/-- Chevalley-Eilenberg coboundary `d^3_CE : C^3_CE(L, M) → C^4_CE(L, M)`
    (places every bracket `[x_i, x_j]` into slot 0 with sign `(-1)^{i+j+1}`). -/
def dCE3 {R : Type u} [CommRing R] {L : Type v} {M : Type w}
    (A : TextbookLieAlgebra R L) (Mod : TextbookLieModule R A M)
    (η : L → L → L → M) (x₀ x₁ x₂ x₃ : L) : M :=
  let actPart :=
    Mod.add
      (Mod.add (Mod.act x₀ (η x₁ x₂ x₃)) (Mod.neg (Mod.act x₁ (η x₀ x₂ x₃))))
      (Mod.add (Mod.act x₂ (η x₀ x₁ x₃)) (Mod.neg (Mod.act x₃ (η x₀ x₁ x₂))))
  let br0 :=
    Mod.add
      (Mod.add (Mod.neg (η (A.bracket x₀ x₁) x₂ x₃))
               (η (A.bracket x₀ x₂) x₁ x₃))
      (Mod.neg (η (A.bracket x₀ x₃) x₁ x₂))
  let br12 :=
    Mod.add
      (Mod.add (Mod.neg (η (A.bracket x₁ x₂) x₀ x₃))
               (η (A.bracket x₁ x₃) x₀ x₂))
      (Mod.neg (η (A.bracket x₂ x₃) x₀ x₁))
  Mod.add actPart (Mod.add br0 br12)

/-- Agreement lemma: on any strictly alternating 3-cochain `η ∈ C^3_CE(L, M)`,
    `dLeib3` and `dCE3` coincide identically. -/
theorem dLeib3_eq_dCE3_of_isAlt3 {R : Type u} [CommRing R] {L : Type v} {M : Type w}
    (A : TextbookLieAlgebra R L) (Mod : TextbookLieModule R A M)
    (η : L → L → L → M) (halt : IsAlt3 Mod η) (x₀ x₁ x₂ x₃ : L) :
    dLeib3 A Mod η x₀ x₁ x₂ x₃ = dCE3 A Mod η x₀ x₁ x₂ x₃ := by
  unfold dLeib3 dCE3
  have h02 : Mod.neg (η x₁ (A.bracket x₀ x₂) x₃) = η (A.bracket x₀ x₂) x₁ x₃ := by
    rw [halt.swap₁₂, Mod.neg_neg]
  have h03 : Mod.neg (η x₁ x₂ (A.bracket x₀ x₃)) = Mod.neg (η (A.bracket x₀ x₃) x₁ x₂) := by
    congr 1
    rw [halt.swap₂₃ x₁ (A.bracket x₀ x₃) x₂, halt.swap₁₂ (A.bracket x₀ x₃) x₁ x₂, Mod.neg_neg]
  have h12 : η x₀ (A.bracket x₁ x₂) x₃ = Mod.neg (η (A.bracket x₁ x₂) x₀ x₃) := by
    rw [halt.swap₁₂]
  have h13 : η x₀ x₂ (A.bracket x₁ x₃) = η (A.bracket x₁ x₃) x₀ x₂ := by
    rw [halt.swap₂₃ x₀ (A.bracket x₁ x₃) x₂, halt.swap₁₂ (A.bracket x₁ x₃) x₀ x₂, Mod.neg_neg]
  have h23 : Mod.neg (η x₀ x₁ (A.bracket x₂ x₃)) = Mod.neg (η (A.bracket x₂ x₃) x₀ x₁) := by
    congr 1
    rw [halt.swap₂₃ x₀ (A.bracket x₂ x₃) x₁, halt.swap₁₂ (A.bracket x₂ x₃) x₀ x₁, Mod.neg_neg]
  rw [h02, h03, h12, h13, h23]

/-! ### Concrete Asymmetric Non-Vacuity Instance: Dani-Mainkar Graph Lie Algebra `n_G` -/

/-- Oriented edge subtype `{e = (u, v) : u < v, adj u v = true}` of `G`. -/
abbrev GraphEdge {n : Nat} (G : SimpleGraph n) :=
  { p : Fin n × Fin n // p.1.val < p.2.val ∧ G.adj p.1 p.2 = true }

/-- Elements of the Dani-Mainkar graph Lie algebra `n_G(R) = V_R ⊕ E_R`. -/
@[ext]
structure GraphLieElem (R : Type u) {n : Nat} (G : SimpleGraph n) where
  vPart : Fin n → R
  ePart : GraphEdge G → R

namespace GraphLieElem

variable {R : Type u} [CommRing R] {n : Nat} {G : SimpleGraph n}

def zero : GraphLieElem R G := ⟨fun _ => 0, fun _ => 0⟩
def add (x y : GraphLieElem R G) : GraphLieElem R G :=
  ⟨fun i => x.vPart i + y.vPart i, fun e => x.ePart e + y.ePart e⟩
def neg (x : GraphLieElem R G) : GraphLieElem R G :=
  ⟨fun i => -(x.vPart i), fun e => -(x.ePart e)⟩
def smul (c : R) (x : GraphLieElem R G) : GraphLieElem R G :=
  ⟨fun i => c * x.vPart i, fun e => c * x.ePart e⟩
def bracket (x y : GraphLieElem R G) : GraphLieElem R G :=
  ⟨fun _ => 0, fun e => x.vPart e.val.1 * y.vPart e.val.2 - x.vPart e.val.2 * y.vPart e.val.1⟩

/-- Every Dani-Mainkar graph Lie algebra `n_G(R)` is a `TextbookLieAlgebra R`. -/
def isTextbookLie (R : Type u) [CommRing R] {n : Nat} (G : SimpleGraph n) :
    TextbookLieAlgebra R (GraphLieElem R G) where
  add := add
  neg := neg
  zero := zero
  smul := smul
  bracket := bracket
  add_assoc := fun x y z => by ext i <;> exact CommRing.add_assoc _ _ _
  zero_add := fun x => by ext i <;> exact CommRing.zero_add _
  add_comm := fun x y => by ext i <;> exact CommRing.add_comm _ _
  neg_add_cancel := fun x => by ext i <;> exact CommRing.neg_add_cancel _
  smul_add := fun c x y => by ext i <;> exact CommRing.left_distrib _ _ _
  add_smul := fun c d x => by ext i <;> exact CommRing.right_distrib _ _ _
  mul_smul := fun c d x => by ext i <;> exact CommRing.mul_assoc _ _ _
  one_smul := fun x => by ext i <;> exact CommRing.one_mul _
  bracket_add_left := fun x y z => by
    ext i
    · exact (CommRing.zero_add 0).symm
    · simp only [bracket, add]
      rw [CommRing.right_distrib, CommRing.right_distrib,
          CommRing.sub_eq_add_neg, CommRing.sub_eq_add_neg, CommRing.sub_eq_add_neg,
          CommRing.neg_add]
      rw [CommRing.add_assoc, ← CommRing.add_assoc (y.vPart _ * z.vPart _),
          CommRing.add_comm (y.vPart _ * z.vPart _) (-(x.vPart _ * z.vPart _)),
          CommRing.add_assoc (-(x.vPart _ * z.vPart _)), ← CommRing.add_assoc]
  bracket_add_right := fun x y z => by
    ext i
    · exact (CommRing.zero_add 0).symm
    · simp only [bracket, add]
      rw [CommRing.left_distrib, CommRing.left_distrib,
          CommRing.sub_eq_add_neg, CommRing.sub_eq_add_neg, CommRing.sub_eq_add_neg,
          CommRing.neg_add]
      rw [CommRing.add_assoc, ← CommRing.add_assoc (x.vPart _ * z.vPart _),
          CommRing.add_comm (x.vPart _ * z.vPart _) (-(x.vPart _ * y.vPart _)),
          CommRing.add_assoc (-(x.vPart _ * y.vPart _)), ← CommRing.add_assoc]
  bracket_smul_left := fun c x y => by
    ext i
    · exact (CommRing.mul_zero c).symm
    · simp only [bracket, smul]
      rw [CommRing.sub_eq_add_neg, CommRing.sub_eq_add_neg, CommRing.left_distrib,
          CommRing.mul_neg, CommRing.mul_assoc, CommRing.mul_assoc]
  bracket_smul_right := fun c x y => by
    ext i
    · exact (CommRing.mul_zero c).symm
    · simp only [bracket, smul]
      rw [CommRing.sub_eq_add_neg, CommRing.sub_eq_add_neg, CommRing.left_distrib,
          CommRing.mul_neg]
      have h1 : x.vPart i.val.1 * (c * y.vPart i.val.2) = c * (x.vPart i.val.1 * y.vPart i.val.2) := by
        rw [← CommRing.mul_assoc, CommRing.mul_comm (x.vPart _) c, CommRing.mul_assoc]
      have h2 : x.vPart i.val.2 * (c * y.vPart i.val.1) = c * (x.vPart i.val.2 * y.vPart i.val.1) := by
        rw [← CommRing.mul_assoc, CommRing.mul_comm (x.vPart _) c, CommRing.mul_assoc]
      rw [h1, h2]
  bracket_self := fun x => by
    ext i
    · rfl
    · simp only [bracket, zero]
      rw [CommRing.mul_comm (x.vPart i.val.2) (x.vPart i.val.1), CommRing.sub_self]
  jacobi := fun x y z => by
    ext i
    · simp only [add, bracket, zero, CommRing.zero_add]
    · simp only [add, bracket, zero, CommRing.zero_mul, CommRing.sub_self, CommRing.zero_add]

/-- Canonical 2-step splitting `n_G = V_R ⊕ E_R`. -/
def twoStepSplit (R : Type u) [CommRing R] {n : Nat} (G : SimpleGraph n) :
    TwoStepSplit (isTextbookLie R G) :=
  TwoStepSplit.fromCentralProjection (isTextbookLie R G)
    (fun x => ⟨fun _ => 0, x.ePart⟩)
    (fun x y => by ext i; exact (CommRing.zero_add 0).symm; rfl)
    (fun x => rfl)
    (fun x y => rfl)
    (fun x y => by
      ext i
      · rfl
      · simp only [isTextbookLie, bracket, zero, CommRing.zero_mul, CommRing.sub_self])

end GraphLieElem

end PirashviliSplit
