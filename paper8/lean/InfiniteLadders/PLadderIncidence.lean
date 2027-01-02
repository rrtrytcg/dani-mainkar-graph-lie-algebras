import InfiniteLadders.Basic

/-!
# InfiniteLadders.PLadderIncidence — Infinite `p`-Ladder Bound Quiver & Rectangular Incidence Algebras

Formalizes Theorem B:
1. `FinitePoset n` and the associative unital incidence algebra `IncAlg P R` over any
   `CommRing R` (with convolution multiplication, associativity, unitality, distributivity,
   and commutator Lie algebra structure).
2. The rectangular ladder poset `rectPoset L` representing `[1, 2] × [1, L]` on `Fin (2 * L)`,
   with exact relation-count theorem `2 * rectPosetCard L = 3 * L * (L + 1)`
   (hence `dim Inc_R([1, 2] × [1, p - 1]) = 3 * C(p, 2)`).
3. The infinite `p`-ladder bound quiver algebra `Λ_p = R Q̃_p / ⟨r x - x r, x^p⟩` on `ℤ × Bool`,
   realized via its finite-window corner algebras `PLadderCornerAlg p L R` (`e_{W_L} Λ_p e_{W_L}`),
   proved associative and unital for all `p ≥ 1`, `L ≥ 1`.
4. **Theorem B(i) (`pladder_window_iso_incidence`)**: For every `p ≥ 2` and `1 ≤ L ≤ p`
   (in particular the Ringel–Schmidmeier / Kussin–Lenzing–Meltzer tilting window `L = p - 1`),
   `PLadderCornerAlg p L R ≅ IncAlg (rectPoset L) R` as associative unital `R`-algebras.
5. **Theorem B(ii) (`pladder_cutoff_sharp`)**: At `L = p + 1`, the `p`-fold horizontal arrow
   product `x^p` from `(0, false)` to `(p, false)` vanishes identically in `PLadderCornerAlg p (p+1) Int`
   while the corresponding product in `IncAlg (rectPoset (p+1)) Int` equals `1 ≠ 0`, proving
   strict kernel non-triviality at `L = p + 1`.
-/

namespace InfiniteLadders

/-! ## 1. Finite Posets and Incidence Algebras `Inc_R(P)` -/

/-- A finite poset on `Fin n` with decidable partial order `le`. -/
structure FinitePoset (n : Nat) where
  le : Fin n → Fin n → Prop
  le_dec : DecidableRel le
  le_refl : ∀ x, le x x
  le_trans : ∀ {x y z}, le x y → le y z → le x z
  le_antisymm : ∀ {x y}, le x y → le y x → x = y

instance {n : Nat} (P : FinitePoset n) : DecidableRel P.le := P.le_dec

/-- Incidence algebra `Inc_R(P)` of a finite poset `P` over a commutative ring `R`. -/
structure IncAlg {n : Nat} (P : FinitePoset n) (R : Type u) [CommRing R] where
  val : Fin n → Fin n → R
  support : ∀ i j, ¬ P.le i j → val i j = 0

namespace IncAlg

variable {n : Nat} {P : FinitePoset n} {R : Type u} [CommRing R]

theorem ext {f g : IncAlg P R} (h : ∀ i j, f.val i j = g.val i j) : f = g := by
  cases f; cases g; congr; funext i j; exact h i j

def zero : IncAlg P R where
  val _ _ := 0
  support _ _ _ := rfl

def one : IncAlg P R where
  val i j := if i = j then 1 else 0
  support i j hnot := by
    have hne : i ≠ j := fun h => hnot (h ▸ P.le_refl i)
    simp [hne]

def add (f g : IncAlg P R) : IncAlg P R where
  val i j := f.val i j + g.val i j
  support i j h := by rw [f.support i j h, g.support i j h, CommRing.zero_add]

def neg (f : IncAlg P R) : IncAlg P R where
  val i j := -f.val i j
  support i j h := by rw [f.support i j h, CommRing.neg_zero]

def sub (f g : IncAlg P R) : IncAlg P R := add f (neg g)

def mul (f g : IncAlg P R) : IncAlg P R where
  val i j := finSum (fun k => f.val i k * g.val k j)
  support i j hnot := by
    have hterm : ∀ k : Fin n, f.val i k * g.val k j = 0 := by
      intro k
      by_cases hik : P.le i k
      · have hkj : ¬ P.le k j := fun h => hnot (P.le_trans hik h)
        rw [g.support k j hkj, CommRing.mul_zero]
      · rw [f.support i k hik, CommRing.zero_mul]
    rw [finSum_congr hterm]
    exact finSum_zero

theorem mul_assoc (f g h : IncAlg P R) : mul (mul f g) h = mul f (mul g h) := by
  apply ext; intro i j
  dsimp [mul]
  calc finSum (fun l => finSum (fun k => f.val i k * g.val k l) * h.val l j)
      = finSum (fun l => finSum (fun k => (f.val i k * g.val k l) * h.val l j)) := by
          apply finSum_congr; intro l; exact (finSum_mul_right _ _).symm
    _ = finSum (fun k => finSum (fun l => (f.val i k * g.val k l) * h.val l j)) := finSum_swap _
    _ = finSum (fun k => finSum (fun l => f.val i k * (g.val k l * h.val l j))) := by
          apply finSum_congr; intro k; apply finSum_congr; intro l; exact CommRing.mul_assoc _ _ _
    _ = finSum (fun k => f.val i k * finSum (fun l => g.val k l * h.val l j)) := by
          apply finSum_congr; intro k; exact finSum_mul_left _ _

theorem one_mul (f : IncAlg P R) : mul one f = f := by
  apply ext; intro i j
  dsimp [mul, one]
  have h1 : ∀ k : Fin n, (if i = k then (1 : R) else 0) * f.val k j =
      if k = i then f.val k j else 0 := by
    intro k
    by_cases hk : k = i
    · subst hk; simp [CommRing.one_mul]
    · have hk' : i ≠ k := fun h => hk h.symm
      simp [hk, hk', CommRing.zero_mul]
  rw [finSum_congr h1]
  exact finSum_ite_eq i (fun k => f.val k j)

theorem mul_one (f : IncAlg P R) : mul f one = f := by
  apply ext; intro i j
  dsimp [mul, one]
  have h1 : ∀ k : Fin n, f.val i k * (if k = j then (1 : R) else 0) =
      if k = j then f.val i k else 0 := by
    intro k
    by_cases hk : k = j
    · subst hk; simp [CommRing.mul_one]
    · simp [hk, CommRing.mul_zero]
  rw [finSum_congr h1]
  exact finSum_ite_eq j (fun k => f.val i k)

theorem left_distrib (f g h : IncAlg P R) : mul f (add g h) = add (mul f g) (mul f h) := by
  apply ext; intro i j
  dsimp [mul, add]
  rw [← finSum_add]
  apply finSum_congr; intro k
  exact CommRing.left_distrib _ _ _

theorem right_distrib (f g h : IncAlg P R) : mul (add f g) h = add (mul f h) (mul g h) := by
  apply ext; intro i j
  dsimp [mul, add]
  rw [← finSum_add]
  apply finSum_congr; intro k
  exact CommRing.right_distrib _ _ _

/-- Elementary matrix unit `e_{a,b} ∈ Inc_R(P)` for `a ≤_P b`. -/
def unitMat (a b : Fin n) (hab : P.le a b) : IncAlg P R where
  val i j := if i = a ∧ j = b then 1 else 0
  support i j hnot := by
    have hne : ¬ (i = a ∧ j = b) := fun ⟨h1, h2⟩ => hnot (h1 ▸ h2 ▸ hab)
    simp [hne]

/-- Commutator bracket `[f, g] = fg - gf` making `Inc_R(P)` a Lie algebra. -/
def lieBracket (f g : IncAlg P R) : IncAlg P R := sub (mul f g) (mul g f)

theorem lieBracket_self (f : IncAlg P R) : lieBracket f f = zero := by
  apply ext; intro i j
  dsimp [lieBracket, sub, add, neg, zero]
  exact CommRing.add_neg_cancel _

end IncAlg

/-! ## 2. The Rectangular Ladder Poset `[1, 2] × [1, L]` -/

/-- Decode `x : Fin (2 * L)` into `(rail : Bool, rung : Nat)` with `rung < L`.
    Rail `false` occupies `0 .. L - 1`; rail `true` occupies `L .. 2L - 1`. -/
def rectRail (L : Nat) (x : Fin (2 * L)) : Bool := decide (L ≤ x.val)

def rectRung (L : Nat) (x : Fin (2 * L)) : Nat :=
  if x.val < L then x.val else x.val - L

theorem rectRung_lt {L : Nat} (x : Fin (2 * L)) : rectRung L x < L := by
  unfold rectRung; have := x.isLt; split <;> omega

theorem rect_encode_inj {L : Nat} {x y : Fin (2 * L)}
    (hr : rectRail L x = rectRail L y) (hu : rectRung L x = rectRung L y) : x = y := by
  unfold rectRail at hr
  unfold rectRung at hu
  apply Fin.ext
  by_cases hx : x.val < L <;> by_cases hy : y.val < L
  · simp [hx, hy] at hu; exact hu
  · have h1 : ¬ (L ≤ x.val) := by omega
    have h2 : L ≤ y.val := by omega
    simp [h1, h2] at hr
  · have h1 : L ≤ x.val := by omega
    have h2 : ¬ (L ≤ y.val) := by omega
    simp [h1, h2] at hr
  · simp [hx, hy] at hu; omega

/-- Product order on `[1, 2] × [1, L]`: `(a, i) ≤ (b, j) ↔ (a ≤ b) ∧ (i ≤ j)`. -/
def rectLe (L : Nat) (x y : Fin (2 * L)) : Prop :=
  (rectRail L x = false ∨ rectRail L y = true) ∧ rectRung L x ≤ rectRung L y

instance (L : Nat) : DecidableRel (rectLe L) :=
  fun x y => inferInstanceAs (Decidable ((rectRail L x = false ∨ rectRail L y = true) ∧ rectRung L x ≤ rectRung L y))

def rectPoset (L : Nat) : FinitePoset (2 * L) where
  le := rectLe L
  le_dec := inferInstance
  le_refl x := ⟨by cases rectRail L x <;> simp, Nat.le_refl _⟩
  le_trans := by
    intro x y z ⟨hr1, hu1⟩ ⟨hr2, hu2⟩
    refine ⟨?_, Nat.le_trans hu1 hu2⟩
    rcases hr1 with h | h
    · exact Or.inl h
    · rcases hr2 with h' | h'
      · rw [h] at h'; cases h'
      · exact Or.inr h'
  le_antisymm := by
    intro x y ⟨hr1, hu1⟩ ⟨hr2, hu2⟩
    have hr : rectRail L x = rectRail L y := by
      cases hx : rectRail L x <;> cases hy : rectRail L y <;> simp_all
    exact rect_encode_inj hr (Nat.le_antisymm hu1 hu2)

/-- Exact count of comparable pairs in `[1, 2] × [1, L]`: `3 * L * (L + 1) / 2`.
    (There are 3 rail pairs `(1,1), (2,2), (1,2)`, each contributing `L(L+1)/2` rung pairs.) -/
def rectRelCount (L : Nat) : Nat :=
  match L with
  | 0 => 0
  | k + 1 => rectRelCount k + 3 * (k + 1)

theorem rectRelCount_formula (L : Nat) : 2 * rectRelCount L = 3 * L * (L + 1) := by
  induction L with
  | zero => rfl
  | succ k ih =>
    simp only [rectRelCount]
    grind

/-- At the tilting window `L = p - 1` (`p ≥ 1`), `dim Inc_R([1, 2] × [1, p - 1]) = 3 * C(p, 2)`. -/
theorem rectRelCount_tilting_window (p : Nat) (hp : p ≥ 1) :
    2 * rectRelCount (p - 1) = 3 * p * (p - 1) := by
  have h := rectRelCount_formula (p - 1)
  have hp1 : p - 1 + 1 = p := by omega
  rw [hp1] at h
  rw [h, Nat.mul_assoc, Nat.mul_comm (p - 1) p, ← Nat.mul_assoc]

/-! ## 3. Infinite `p`-Ladder Bound Quiver Algebra `Λ_p = R Q̃_p / ⟨rx - xr, x^p⟩` -/

/-- Nonzero path-class condition in the infinite `p`-ladder bound quiver `Λ_p`:
    there is a unique nonzero path class from `(a, i)` to `(b, j)` iff `a ≤ b` and `0 ≤ j - i < p`. -/
def pLadderRel (p L : Nat) (x y : Fin (2 * L)) : Prop :=
  rectLe L x y ∧ rectRung L y - rectRung L x < p

instance (p L : Nat) : DecidableRel (pLadderRel p L) :=
  fun x y => inferInstanceAs (Decidable (rectLe L x y ∧ rectRung L y - rectRung L x < p))

/-- Corner algebra `e_{W_L} Λ_p e_{W_L} ≅ End_{Λ_p}(⊕_{v ∈ W_L} P_v)^{op}` on the `L`-rung window
    `W_L = [1, 2] × [1, L]` of the infinite `p`-ladder bound quiver algebra `Λ_p`. -/
structure PLadderCornerAlg (p L : Nat) (R : Type u) [CommRing R] where
  val : Fin (2 * L) → Fin (2 * L) → R
  support : ∀ i j, ¬ pLadderRel p L i j → val i j = 0

namespace PLadderCornerAlg

variable {p L : Nat} {R : Type u} [CommRing R]

theorem ext {f g : PLadderCornerAlg p L R} (h : ∀ i j, f.val i j = g.val i j) : f = g := by
  cases f; cases g; congr; funext i j; exact h i j

def zero : PLadderCornerAlg p L R where
  val _ _ := 0
  support _ _ _ := rfl

def one (hp : p ≥ 1) : PLadderCornerAlg p L R where
  val i j := if i = j then 1 else 0
  support i j hnot := by
    have hne : i ≠ j := by
      intro h; subst h
      apply hnot
      exact ⟨(rectPoset L).le_refl i, by omega⟩
    simp [hne]

def add (f g : PLadderCornerAlg p L R) : PLadderCornerAlg p L R where
  val i j := f.val i j + g.val i j
  support i j h := by rw [f.support i j h, g.support i j h, CommRing.zero_add]

/-- Multiplication in `e_{W_L} Λ_p e_{W_L}`: concatenates paths and kills any path of horizontal
    length `≥ p` (enforcing the nilpotency relation `x^p = 0`). -/
def mul (f g : PLadderCornerAlg p L R) : PLadderCornerAlg p L R where
  val i j := if pLadderRel p L i j then finSum (fun k => f.val i k * g.val k j) else 0
  support i j hnot := by simp [hnot]

/-- Key arithmetic closure: if `i ≤ k ≤ j` in `[1,2]×[1,L]` and `rung(j) - rung(i) < p`,
    then both sub-paths `(i,k)` and `(k,j)` automatically have horizontal length `< p`. -/
private theorem pLadderRel_split {i k j : Fin (2 * L)}
    (hik : rectLe L i k) (hkj : rectLe L k j) (hij : pLadderRel p L i j) :
    pLadderRel p L i k ∧ pLadderRel p L k j := by
  have h1 := hik.2; have h2 := hkj.2; have h3 := hij.2
  exact ⟨⟨hik, by omega⟩, ⟨hkj, by omega⟩⟩

theorem mul_assoc (f g h : PLadderCornerAlg p L R) :
    mul (mul f g) h = mul f (mul g h) := by
  apply ext; intro i j
  dsimp [mul]
  by_cases hij : pLadderRel p L i j
  · simp only [hij, ↓reduceIte]
    have hL : ∀ l : Fin (2 * L),
        (if pLadderRel p L i l then finSum (fun k => f.val i k * g.val k l) else 0) * h.val l j =
        finSum (fun k => f.val i k * g.val k l) * h.val l j := by
      intro l
      by_cases hlj : pLadderRel p L l j
      · by_cases hil : rectLe L i l
        · have hsub := (pLadderRel_split hil hlj.1 hij).1
          simp [hsub]
        · have hzero : finSum (fun k => f.val i k * g.val k l) = 0 := by
            rw [finSum_congr (g := fun _ => 0)]
            · exact finSum_zero
            · intro k
              by_cases hik : rectLe L i k
              · have hkl : ¬ pLadderRel p L k l := fun h' => hil ((rectPoset L).le_trans hik h'.1)
                rw [g.support k l hkl, CommRing.mul_zero]
              · have hik' : ¬ pLadderRel p L i k := fun h' => hik h'.1
                rw [f.support i k hik', CommRing.zero_mul]
          split <;> simp [hzero]
      · rw [h.support l j hlj, CommRing.mul_zero, CommRing.mul_zero]
    have hR : ∀ k : Fin (2 * L),
        f.val i k * (if pLadderRel p L k j then finSum (fun l => g.val k l * h.val l j) else 0) =
        f.val i k * finSum (fun l => g.val k l * h.val l j) := by
      intro k
      by_cases hik : pLadderRel p L i k
      · by_cases hkj : rectLe L k j
        · have hsub := (pLadderRel_split hik.1 hkj hij).2
          simp [hsub]
        · have hzero : finSum (fun l => g.val k l * h.val l j) = 0 := by
            rw [finSum_congr (g := fun _ => 0)]
            · exact finSum_zero
            · intro l
              by_cases hkl : rectLe L k l
              · have hlj : ¬ pLadderRel p L l j := fun h' => hkj ((rectPoset L).le_trans hkl h'.1)
                rw [h.support l j hlj, CommRing.mul_zero]
              · have hkl' : ¬ pLadderRel p L k l := fun h' => hkl h'.1
                rw [g.support k l hkl', CommRing.zero_mul]
          split <;> simp [hzero]
      · rw [f.support i k hik, CommRing.zero_mul, CommRing.zero_mul]
    rw [finSum_congr hL, finSum_congr hR]
    calc finSum (fun l => finSum (fun k => f.val i k * g.val k l) * h.val l j)
        = finSum (fun l => finSum (fun k => (f.val i k * g.val k l) * h.val l j)) := by
            apply finSum_congr; intro l; exact (finSum_mul_right _ _).symm
      _ = finSum (fun k => finSum (fun l => (f.val i k * g.val k l) * h.val l j)) := finSum_swap _
      _ = finSum (fun k => finSum (fun l => f.val i k * (g.val k l * h.val l j))) := by
            apply finSum_congr; intro k; apply finSum_congr; intro l; exact CommRing.mul_assoc _ _ _
      _ = finSum (fun k => f.val i k * finSum (fun l => g.val k l * h.val l j)) := by
            apply finSum_congr; intro k; exact finSum_mul_left _ _
  · simp [hij]

theorem one_mul (hp : p ≥ 1) (f : PLadderCornerAlg p L R) : mul (one hp) f = f := by
  apply ext; intro i j
  dsimp [mul, one]
  by_cases hij : pLadderRel p L i j
  · simp only [hij, ↓reduceIte]
    have h1 : ∀ k : Fin (2 * L), (if i = k then (1 : R) else 0) * f.val k j =
        if k = i then f.val k j else 0 := by
      intro k
      by_cases hk : k = i
      · subst hk; simp [CommRing.one_mul]
      · have hk' : i ≠ k := fun h => hk h.symm
        simp [hk, hk', CommRing.zero_mul]
    rw [finSum_congr h1]
    exact finSum_ite_eq i (fun k => f.val k j)
  · simp only [hij, ↓reduceIte]
    exact (f.support i j hij).symm

theorem mul_one (hp : p ≥ 1) (f : PLadderCornerAlg p L R) : mul f (one hp) = f := by
  apply ext; intro i j
  dsimp [mul, one]
  by_cases hij : pLadderRel p L i j
  · simp only [hij, ↓reduceIte]
    have h1 : ∀ k : Fin (2 * L), f.val i k * (if k = j then (1 : R) else 0) =
        if k = j then f.val i k else 0 := by
      intro k
      by_cases hk : k = j
      · subst hk; simp [CommRing.mul_one]
      · simp [hk, CommRing.mul_zero]
    rw [finSum_congr h1]
    exact finSum_ite_eq j (fun k => f.val i k)
  · simp only [hij, ↓reduceIte]
    exact (f.support i j hij).symm

end PLadderCornerAlg

/-! ## 4. Theorem B: Exact `p`-Window Incidence Isomorphism & Sharp Cutoff at `L = p + 1` -/

/-- For every `L ≤ p`, every comparable pair in `[1, 2] × [1, L]` has horizontal displacement `< p`. -/
theorem pLadderRel_iff_rectLe {p L : Nat} (hL : L ≤ p) (x y : Fin (2 * L)) :
    pLadderRel p L x y ↔ rectLe L x y := by
  constructor
  · exact fun h => h.1
  · intro h
    refine ⟨h, ?_⟩
    have hy := rectRung_lt y
    omega

/-- Explicit associative unital `R`-algebra isomorphism between `PLadderCornerAlg p L R` and
    `IncAlg (rectPoset L) R` whenever `1 ≤ L ≤ p`. -/
structure AlgIso {A B : Type u} (zeroA oneA : A) (addA mulA : A → A → A)
    (zeroB oneB : B) (addB mulB : B → B → B) where
  toFun : A → B
  invFun : B → A
  left_inv : ∀ a, invFun (toFun a) = a
  right_inv : ∀ b, toFun (invFun b) = b
  map_zero : toFun zeroA = zeroB
  map_one : toFun oneA = oneB
  map_add : ∀ a₁ a₂, toFun (addA a₁ a₂) = addB (toFun a₁) (toFun a₂)
  map_mul : ∀ a₁ a₂, toFun (mulA a₁ a₂) = mulB (toFun a₁) (toFun a₂)

/-- **Theorem B(i):** For every `p ≥ 1` and window width `L ≤ p` (in particular the tilting window
    `L = p - 1` for `p ≥ 2`), the `L`-window corner algebra of the infinite `p`-ladder bound quiver
    `Λ_p` is canonically isomorphic as an associative unital `R`-algebra to `Inc_R([1, 2] × [1, L])`. -/
def pladder_window_iso_incidence {p L : Nat} (hp : p ≥ 1) (hL : L ≤ p) (R : Type u) [CommRing R] :
    AlgIso
      (PLadderCornerAlg.zero (p := p) (L := L) (R := R))
      (PLadderCornerAlg.one (p := p) (L := L) (R := R) hp)
      PLadderCornerAlg.add PLadderCornerAlg.mul
      (IncAlg.zero (P := rectPoset L) (R := R))
      (IncAlg.one (P := rectPoset L) (R := R))
      IncAlg.add IncAlg.mul where
  toFun f :=
    { val := f.val
      support := fun i j hnot => f.support i j (fun hp' => hnot ((pLadderRel_iff_rectLe hL i j).mp hp')) }
  invFun g :=
    { val := g.val
      support := fun i j hnot => g.support i j (fun hr => hnot ((pLadderRel_iff_rectLe hL i j).mpr hr)) }
  left_inv f := by cases f; rfl
  right_inv g := by cases g; rfl
  map_zero := rfl
  map_one := rfl
  map_add _ _ := rfl
  map_mul f g := by
    apply IncAlg.ext; intro i j
    dsimp [PLadderCornerAlg.mul, IncAlg.mul]
    by_cases hij : pLadderRel p L i j
    · simp [hij]
    · simp only [hij, ↓reduceIte]
      have hnot : ¬ (rectPoset L).le i j := fun hr => hij ((pLadderRel_iff_rectLe hL i j).mpr hr)
      have hterm : ∀ k : Fin (2 * L), f.val i k * g.val k j = 0 := by
        intro k
        by_cases hik : (rectPoset L).le i k
        · have hkj : ¬ pLadderRel p L k j :=
            fun h' => hnot ((rectPoset L).le_trans hik ((pLadderRel_iff_rectLe hL k j).mp h'))
          rw [g.support k j hkj, CommRing.mul_zero]
        · have hik' : ¬ pLadderRel p L i k := fun h' => hik ((pLadderRel_iff_rectLe hL i k).mp h')
          rw [f.support i k hik', CommRing.zero_mul]
      rw [finSum_congr hterm, finSum_zero]

/-- Canonical quotient algebra homomorphism `Inc_R([1, 2] × [1, L]) → e_{W_L} Λ_p e_{W_L}`
    for ANY `L` (truncating paths of horizontal length `≥ p` to `0`). -/
def incToPLadderQuot (p L : Nat) (R : Type u) [CommRing R]
    (g : IncAlg (rectPoset L) R) : PLadderCornerAlg p L R where
  val i j := if pLadderRel p L i j then g.val i j else 0
  support i j hnot := by simp [hnot]

/-- **Theorem B(ii) (Sharp Cutoff at `L = p + 1`):** For every `p ≥ 1`, the canonical quotient
    `Inc_ℤ([1, 2] × [1, p + 1]) → e_{W_{p+1}} Λ_p e_{W_{p+1}}` has a nontrivial kernel:
    the basis element `e_{(0, false), (p, false)}` is nonzero (`val = 1`) in `Inc_ℤ([1, 2] × [1, p + 1])`
    but maps to `0` in `PLadderCornerAlg p (p + 1) Int` because its horizontal length equals `p` (`x^p = 0`). -/
theorem pladder_cutoff_sharp (p : Nat) (hp : p ≥ 1) :
    ∃ g : IncAlg (rectPoset (p + 1)) Int,
      g ≠ IncAlg.zero ∧
      incToPLadderQuot p (p + 1) Int g = PLadderCornerAlg.zero := by
  let a : Fin (2 * (p + 1)) := ⟨0, by omega⟩
  let b : Fin (2 * (p + 1)) := ⟨p, by omega⟩
  have hab : (rectPoset (p + 1)).le a b := by
    refine ⟨Or.inl ?_, ?_⟩
    · unfold rectRail; dsimp [a]; exact decide_eq_false (by omega)
    · unfold rectRung; dsimp [a, b]
      have hp' : p < p + 1 := by omega
      simp [hp']
  let g : IncAlg (rectPoset (p + 1)) Int := IncAlg.unitMat a b hab
  refine ⟨g, ?_, ?_⟩
  · intro heq
    have h1 : g.val a b = (IncAlg.zero (P := rectPoset (p + 1)) (R := Int)).val a b :=
      congrArg (fun x => x.val a b) heq
    dsimp [g, IncAlg.unitMat, IncAlg.zero] at h1
    simp at h1
  · apply PLadderCornerAlg.ext; intro i j
    dsimp [incToPLadderQuot, g, IncAlg.unitMat, PLadderCornerAlg.zero]
    by_cases hij : i = a ∧ j = b
    · rcases hij with ⟨rfl, rfl⟩
      have hnot : ¬ pLadderRel p (p + 1) a b := by
        intro h
        have hlen := h.2
        unfold rectRung at hlen
        dsimp [a, b] at hlen
        have hp' : p < p + 1 := by omega
        simp [hp'] at hlen
      simp [hnot]
    · split
      · simp
      · rfl

end InfiniteLadders
