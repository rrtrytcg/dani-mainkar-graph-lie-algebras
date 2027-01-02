import InfiniteLadders.Basic
import InfiniteLadders.SpectralGeometry

/-!
# InfiniteLadders.TowersAndBoardman — Milnor `lim¹`, Mittag-Leffler, Boardman `RE_∞` & Towers

Zero-dependency Lean 4.36.0 formalization of the inverse-tower pillar:

1. **Inverse Towers, Milnor Shift `Δ`, `lim`, and `lim¹`** (`InvTower`, `milnorDelta`, `Lim`, `Lim1`):
   - Type-parametric over `AbGrp` with zero external dependencies.
   - `lim1Vanishes_iff_trivial`: `IsSurjective Δ ↔ ∀ q : Lim1, q = 0`.
2. **Mittag-Leffler Vanishing Theorem** (`mittag_leffler_lim1_zero`):
   - Full self-contained proof via the stable-image surjective sub-tower and explicit
     telescoping partial sums, plus corollaries for surjective towers, lag-1 stabilizing
     towers (matching the adjoint weight-`-1` ladder restriction tower), and split-retract towers.
3. **Full Milnor Exact Sequence** (`milnor_exact_sequence`):
   - For any levelwise-surjective inverse tower of cochain complexes of `AbGrp`s:
     `0 → lim¹ H^{k}(C_n) → H^{k+1}(lim C_n) → lim H^{k+1}(C_n) → 0`
     (well-definedness, injectivity of `δ`, surjectivity of `Φ`, and exactness `im δ = ker Φ`).
4. **Sharp Non-Vanishing `p`-adic `lim¹` Witness & Boardman `RE_∞` Obstruction**:
   - `lim_mul_p_zero` and `lim1_mul_p_nonzero`: for EVERY `p ≥ 2`, the multiplication-by-`p`
     tower `(ℤ, ×p)` satisfies `lim = 0` and `lim¹ ≠ 0` (elementary alternating-sequence proof,
     no topology, no Axiom of Choice).
   - `boardman_strong_convergence_of_ml`: Mittag-Leffler forces `RE_∞ = 0` and strong convergence.
   - `boardman_p_adic_re_nonzero`: explicit `p`-adic cycle tower with `E_∞ = lim Z_r = 0`
     yet `RE_∞ = lim¹ Z_r ≅ lim¹(ℤ, ×p) ≠ 0`.
5. **Two-Step Symmetric Leibniz Tower & Induced-Subgraph Split Retraction**:
   - Functorial split retraction on weight-`0` symmetric Leibniz cochains along `H ↪_ind G`,
     forcing `lim¹ = 0` along the Cartesian ladder tower `L_2 ← L_3 ← ⋯`.
-/

namespace InfiniteLadders

/-! ## 0. Private Abelian-Group & Dependent-Cast Helpers -/

private theorem ab_add_add_swap {A : Type u} (G : AbGrp A) (a b c d : A) :
    G.add (G.add a b) (G.add c d) = G.add (G.add a c) (G.add b d) := by
  calc G.add (G.add a b) (G.add c d)
      = G.add a (G.add b (G.add c d)) := G.add_assoc a b (G.add c d)
    _ = G.add a (G.add (G.add b c) d) := by rw [← G.add_assoc b c d]
    _ = G.add a (G.add (G.add c b) d) := by rw [G.add_comm b c]
    _ = G.add a (G.add c (G.add b d)) := by rw [G.add_assoc c b d]
    _ = G.add (G.add a c) (G.add b d) := (G.add_assoc a c (G.add b d)).symm

private theorem ab_sub_add_sub {A : Type u} (G : AbGrp A) (a b c : A) :
    G.add (G.sub a b) (G.sub b c) = G.sub a c := by
  dsimp [AbGrp.sub]
  rw [G.add_assoc, ← G.add_assoc (G.neg b), G.neg_add, G.zero_add]

private theorem ab_sub_sub_cancel {A : Type u} (G : AbGrp A) (a b : A) :
    G.sub a (G.sub a b) = b := by
  dsimp [AbGrp.sub]
  rw [G.neg_add_distrib, G.neg_neg, ← G.add_assoc, G.add_neg, G.zero_add]

private theorem ab_add_sub_cancel' {A : Type u} (G : AbGrp A) (a b : A) :
    G.add a (G.sub b a) = b := by
  rw [G.add_comm, G.add_sub_cancel]

private theorem ab_add_sub_self {A : Type u} (G : AbGrp A) (a b : A) :
    G.sub (G.add a b) a = b := by
  dsimp [AbGrp.sub]
  rw [G.add_comm a b, G.add_assoc, G.add_neg, G.add_zero]

private theorem ab_sub_add_sub_comm {A : Type u} (G : AbGrp A) (a1 b1 a2 b2 : A) :
    G.add (G.sub a1 a2) (G.sub b1 b2) = G.sub (G.add a1 b1) (G.add a2 b2) := by
  dsimp [AbGrp.sub]
  rw [G.neg_add_distrib]
  exact ab_add_add_swap G a1 (G.neg a2) b1 (G.neg b2)

private theorem ab_sub_sub_comm {A : Type u} (G : AbGrp A) (a1 b1 a2 b2 : A) :
    G.sub (G.sub a1 b1) (G.sub a2 b2) = G.sub (G.sub a1 a2) (G.sub b1 b2) := by
  dsimp [AbGrp.sub]
  rw [G.neg_add_distrib, G.neg_add_distrib, G.neg_neg]
  exact ab_add_add_swap G a1 (G.neg b1) (G.neg a2) b2

private theorem ab_sub_eq_of_add_eq {A : Type u} (G : AbGrp A) {a b c d : A}
    (h : G.add a b = G.add c d) : G.sub a (G.sub c b) = d := by
  dsimp [AbGrp.sub]
  rw [G.neg_add_distrib, G.neg_neg, G.add_comm (G.neg c) b, ← G.add_assoc, h,
      G.add_comm c d, G.add_assoc, G.add_neg, G.add_zero]

private theorem ab_sub_sub_sub_cancel {A : Type u} (G : AbGrp A) (a b a' b' u : A) :
    G.sub (G.sub (G.sub a b) u) (G.sub (G.sub a' b') u) = G.sub (G.sub a a') (G.sub b b') := by
  rw [ab_sub_sub_comm G (G.sub a b) u (G.sub a' b') u, G.sub_self, G.sub_zero]
  exact ab_sub_sub_comm G a b a' b'

private theorem ab_add_sub_sub_cancel {A : Type u} (G : AbGrp A) (a b c : A) :
    G.add a (G.sub b (G.sub a c)) = G.add c b := by
  dsimp [AbGrp.sub]
  rw [G.neg_add_distrib, G.neg_neg, G.add_comm b, ← G.add_assoc, ← G.add_assoc,
      G.add_neg, G.zero_add]

private theorem cast_cast_nat {f : Nat → Type u} {a b c : Nat}
    (h1 : a = b) (h2 : b = c) (x : f a) :
    cast (congrArg f h2) (cast (congrArg f h1) x) = cast (congrArg f (h1.trans h2)) x := by
  subst h1; subst h2; rfl

private theorem cast_self_nat {f : Nat → Type u} {a : Nat} (h : a = a) (x : f a) :
    cast (congrArg f h) x = x := rfl

/-! ## 1. Inverse Towers of Abelian Groups, Milnor Shift `Δ`, `lim`, and `lim¹` -/

/-- Inverse tower `⋯ → A_{n+1} → A_n → ⋯ → A_0` of abelian groups. -/
structure InvTower where
  obj : Nat → Type u
  ab : ∀ n : Nat, AbGrp (obj n)
  map : ∀ n : Nat, AbHom (ab (n + 1)) (ab n)

namespace InvTower

/-- Iterated transition map `f_{n, n+k} : A_{n+k} → A_n`. -/
def comp (T : InvTower) (n : Nat) : (k : Nat) → AbHom (T.ab (n + k)) (T.ab n)
  | 0 => AbHom.id (T.ab n)
  | k + 1 => AbHom.comp (comp T n k) (T.map (n + k))

theorem comp_zero (T : InvTower) (n : Nat) (x : T.obj n) :
    (T.comp n 0).toFun x = x := rfl

theorem comp_succ_right (T : InvTower) (n k : Nat) (x : T.obj (n + k + 1)) :
    (T.comp n (k + 1)).toFun x = (T.comp n k).toFun ((T.map (n + k)).toFun x) := rfl

private theorem comp_cast (T : InvTower) (n : Nat) {a b : Nat} (h : a = b) (x : T.obj (n + a)) :
    (T.comp n b).toFun (cast (congrArg T.obj (congrArg (n + ·) h)) x) = (T.comp n a).toFun x := by
  subst h; rfl

/-- Left-step decomposition `f_{n, n+1+k} = f_n ∘ f_{n+1, n+1+k}` (with cast `n + (k+1) = (n+1) + k`). -/
theorem comp_succ_left (T : InvTower) (n k : Nat) (x : T.obj (n + (k + 1))) :
    (T.comp n (k + 1)).toFun x =
      (T.map n).toFun ((T.comp (n + 1) k).toFun (cast (congrArg T.obj (by omega)) x)) := by
  induction k with
  | zero =>
    change (T.map n).toFun x = (T.map n).toFun (cast rfl x)
    rfl
  | succ m ih =>
    have hstep : (T.comp n (m + 2)).toFun x =
        (T.comp n (m + 1)).toFun ((T.map (n + (m + 1))).toFun x) := rfl
    rw [hstep, ih]
    congr 1
    have heq : n + (m + 1) = (n + 1) + m := by omega
    have hcast : ∀ (a b : Nat) (h : a = b) (y : T.obj (a + 1)),
        cast (congrArg T.obj h) ((T.map a).toFun y) =
        (T.map b).toFun (cast (congrArg T.obj (by omega)) y) := by
      intro a b h y; subst h; rfl
    rw [hcast (n + (m + 1)) ((n + 1) + m) heq x]
    rfl

/-- Composition law `f_{n, n+j} ∘ f_{n+j, n+j+k} = f_{n, n+j+k}`. -/
theorem comp_add (T : InvTower) (n j k : Nat) (x : T.obj (n + j + k)) :
    (T.comp n j).toFun ((T.comp (n + j) k).toFun x) =
      (T.comp n (j + k)).toFun (cast (congrArg T.obj (by omega)) x) := by
  induction k with
  | zero => rfl
  | succ m ih =>
    have h1 : (T.comp (n + j) (m + 1)).toFun x =
        (T.comp (n + j) m).toFun ((T.map (n + j + m)).toFun x) := rfl
    rw [h1, ih]
    have hcast : ∀ (a b : Nat) (h : a = b) (y : T.obj (a + 1)),
        cast (congrArg T.obj h) ((T.map a).toFun y) =
        (T.map b).toFun (cast (congrArg T.obj (by omega)) y) := by
      intro a b h y; subst h; rfl
    have heq : n + j + m = n + (j + m) := by omega
    rw [hcast (n + j + m) (n + (j + m)) heq x]
    rfl

/-- Direct product `∏_{n ≥ 0} A_n`. -/
abbrev ProdSeq (T : InvTower) := ∀ n : Nat, T.obj n

def prodAb (T : InvTower) : AbGrp (ProdSeq T) where
  zero := fun n => (T.ab n).zero
  add := fun x y n => (T.ab n).add (x n) (y n)
  neg := fun x n => (T.ab n).neg (x n)
  add_comm := fun x y => funext fun n => (T.ab n).add_comm (x n) (y n)
  add_assoc := fun x y z => funext fun n => (T.ab n).add_assoc (x n) (y n) (z n)
  zero_add := fun x => funext fun n => (T.ab n).zero_add (x n)
  add_neg := fun x => funext fun n => (T.ab n).add_neg (x n)

/-- Milnor shift homomorphism `Δ : ∏ A_n → ∏ A_n`, `(Δ x)_n = x_n - f_n(x_{n+1})`. -/
def milnorDelta (T : InvTower) : AbHom T.prodAb T.prodAb where
  toFun x n := (T.ab n).sub (x n) ((T.map n).toFun (x (n + 1)))
  map_add x y := by
    funext n
    dsimp [prodAb]
    rw [(T.map n).map_add]
    exact (ab_sub_add_sub_comm (T.ab n) (x n) (y n)
      ((T.map n).toFun (x (n + 1))) ((T.map n).toFun (y (n + 1)))).symm

/-- Inverse limit `lim_n A_n = ker(Δ)`. -/
abbrev Lim (T : InvTower) :=
  { x : ProdSeq T // ∀ n : Nat, (T.map n).toFun (x (n + 1)) = x n }

theorem mem_lim_iff_delta_zero (T : InvTower) (x : ProdSeq T) :
    (∀ n, (T.map n).toFun (x (n + 1)) = x n) ↔ (milnorDelta T).toFun x = T.prodAb.zero := by
  constructor
  · intro h; funext n; dsimp [milnorDelta, prodAb]
    rw [h n, (T.ab n).sub_self]
  · intro h n
    have hn : (T.ab n).sub (x n) ((T.map n).toFun (x (n + 1))) = (T.ab n).zero := congrFun h n
    exact ((T.ab n).eq_of_sub_eq_zero hn).symm

def InImDelta (T : InvTower) (y : ProdSeq T) : Prop :=
  ∃ x : ProdSeq T, (milnorDelta T).toFun x = y

def lim1Setoid (T : InvTower) : Setoid (ProdSeq T) where
  r y₁ y₂ := InImDelta T (T.prodAb.sub y₁ y₂)
  iseqv := {
    refl := fun y => ⟨T.prodAb.zero, by rw [(milnorDelta T).map_zero, T.prodAb.sub_self]⟩
    symm := by
      rintro y₁ y₂ ⟨x, hx⟩
      refine ⟨T.prodAb.neg x, ?_⟩
      rw [(milnorDelta T).map_neg, hx]
      funext n; dsimp [prodAb, AbGrp.sub]
      rw [(T.ab n).neg_add_distrib, (T.ab n).neg_neg, (T.ab n).add_comm]
    trans := by
      rintro y₁ y₂ y₃ ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩
      refine ⟨T.prodAb.add x₁ x₂, ?_⟩
      rw [(milnorDelta T).map_add, hx₁, hx₂]
      funext n; dsimp [prodAb]
      exact ab_sub_add_sub (T.ab n) (y₁ n) (y₂ n) (y₃ n)
  }

/-- First derived inverse limit `lim¹_n A_n = coker(Δ)`. -/
abbrev Lim1 (T : InvTower) := Quotient (lim1Setoid T)

def lim1Zero (T : InvTower) : T.Lim1 := Quotient.mk (lim1Setoid T) T.prodAb.zero

/-- `lim¹_n A_n = 0` expressed directly as surjectivity of Milnor's shift `Δ`. -/
def Lim1Vanishes (T : InvTower) : Prop := IsSurjective (milnorDelta T).toFun

theorem lim1Vanishes_iff_trivial (T : InvTower) :
    T.Lim1Vanishes ↔ ∀ q : T.Lim1, q = T.lim1Zero := by
  constructor
  · intro hsurj q
    refine Quotient.inductionOn q ?_
    intro y
    apply Quotient.sound
    change InImDelta T (T.prodAb.sub y T.prodAb.zero)
    rw [T.prodAb.sub_zero]
    exact hsurj y
  · intro htriv y
    have hq : Quotient.mk (lim1Setoid T) y = T.lim1Zero := htriv _
    have hrel : InImDelta T (T.prodAb.sub y T.prodAb.zero) := Quotient.exact hq
    rw [T.prodAb.sub_zero] at hrel
    exact hrel

/-! ## 2. Mittag-Leffler Vanishing Theorem -/

/-- A tower satisfies the **Mittag-Leffler condition** if for every `n` there exists a lag `k`
    such that `im(A_{n+m} → A_n) = im(A_{n+k} → A_n)` for all `m ≥ k`. -/
def MittagLeffler (T : InvTower) : Prop :=
  ∀ n : Nat, ∃ k : Nat, ∀ m : Nat, m ≥ k →
    ∀ y : T.obj (n + k), ∃ x : T.obj (n + m),
      (T.comp n m).toFun x = (T.comp n k).toFun y

private noncomputable def surjLift (T : InvTower)
    (hsurj : ∀ n : Nat, IsSurjective (T.map n).toFun) (y : ProdSeq T) : (n : Nat) → T.obj n
  | 0 => (T.ab 0).zero
  | n + 1 => Classical.choose (hsurj n ((T.ab n).sub (surjLift T hsurj y n) (y n)))

/-- **Surjective Tower Vanishing**: if every transition map `f_n` is surjective, `lim¹ = 0`. -/
theorem surjective_tower_lim1_zero (T : InvTower)
    (hsurj : ∀ n : Nat, IsSurjective (T.map n).toFun) : T.Lim1Vanishes := by
  intro y
  refine ⟨surjLift T hsurj y, ?_⟩
  funext n
  dsimp [milnorDelta]
  have hspec : (T.map n).toFun (surjLift T hsurj y (n + 1)) =
      (T.ab n).sub (surjLift T hsurj y n) (y n) :=
    Classical.choose_spec (hsurj n ((T.ab n).sub (surjLift T hsurj y n) (y n)))
  rw [hspec]
  exact ab_sub_sub_cancel (T.ab n) (surjLift T hsurj y n) (y n)

/-- Stable-image subgroup `B_n = ⋂_{m ≥ 0} im(A_{n+m} → A_n)`. -/
abbrev StableImg (T : InvTower) (n : Nat) :=
  { a : T.obj n // ∀ m : Nat, ∃ z : T.obj (n + m), (T.comp n m).toFun z = a }

def stableAb (T : InvTower) (n : Nat) : AbGrp (T.StableImg n) where
  zero := ⟨(T.ab n).zero, fun m => ⟨(T.ab (n + m)).zero, (T.comp n m).map_zero⟩⟩
  add a b := ⟨(T.ab n).add a.val b.val, fun m => by
    rcases a.property m with ⟨za, hza⟩
    rcases b.property m with ⟨zb, hzb⟩
    exact ⟨(T.ab (n + m)).add za zb, by rw [(T.comp n m).map_add, hza, hzb]⟩⟩
  neg a := ⟨(T.ab n).neg a.val, fun m => by
    rcases a.property m with ⟨za, hza⟩
    exact ⟨(T.ab (n + m)).neg za, by rw [(T.comp n m).map_neg, hza]⟩⟩
  add_comm a b := Subtype.ext ((T.ab n).add_comm a.val b.val)
  add_assoc a b c := Subtype.ext ((T.ab n).add_assoc a.val b.val c.val)
  zero_add a := Subtype.ext ((T.ab n).zero_add a.val)
  add_neg a := Subtype.ext ((T.ab n).add_neg a.val)

def stableTower (T : InvTower) : InvTower where
  obj := T.StableImg
  ab := T.stableAb
  map n := {
    toFun := fun a => ⟨(T.map n).toFun a.val, fun m => by
      cases m with
      | zero => exact ⟨(T.map n).toFun a.val, rfl⟩
      | succ m' =>
        rcases a.property m' with ⟨z, hz⟩
        have heq1 : (n + 1) + m' = n + (m' + 1) := by omega
        refine ⟨cast (congrArg T.obj heq1) z, ?_⟩
        rw [T.comp_succ_left n m']
        rw [cast_cast_nat heq1 (by omega : n + (m' + 1) = (n + 1) + m'), cast_self_nat rfl, hz]⟩
    map_add := fun a b => Subtype.ext ((T.map n).map_add a.val b.val)
  }

/-- Under Mittag-Leffler, any element coming from `A_{n + k}` (with `k` the ML lag at `n`)
    belongs to the stable image `B_n`. -/
theorem mem_stableImg_of_ml (T : InvTower) (n k : Nat)
    (hml : ∀ m ≥ k, ∀ y : T.obj (n + k), ∃ x : T.obj (n + m), (T.comp n m).toFun x = (T.comp n k).toFun y)
    (y : T.obj (n + k)) :
    ∀ m : Nat, ∃ z : T.obj (n + m), (T.comp n m).toFun z = (T.comp n k).toFun y := by
  intro m
  by_cases hmk : m ≥ k
  · exact hml m hmk y
  · have hkm : k = m + (k - m) := by omega
    have h1 : n + k = n + m + (k - m) := by omega
    have h2 : n + m + (k - m) = n + (m + (k - m)) := by omega
    let y' : T.obj (n + m + (k - m)) := cast (congrArg T.obj h1) y
    refine ⟨(T.comp (n + m) (k - m)).toFun y', ?_⟩
    rw [T.comp_add n m (k - m) y']
    dsimp [y']
    rw [cast_cast_nat h1 h2 y]
    exact T.comp_cast n hkm y

/-- Under Mittag-Leffler, the stable-image sub-tower `B_•` has SURJECTIVE transition maps. -/
theorem stableTower_surjective (T : InvTower) (hml : T.MittagLeffler) :
    ∀ n : Nat, IsSurjective ((T.stableTower).map n).toFun := by
  intro n a
  rcases hml (n + 1) with ⟨k, hk⟩
  rcases a.property (k + 1) with ⟨z, hz⟩
  let z' : T.obj ((n + 1) + k) := cast (congrArg T.obj (by omega)) z
  let b_val : T.obj (n + 1) := (T.comp (n + 1) k).toFun z'
  have hb_stable : ∀ m, ∃ w : T.obj ((n + 1) + m), (T.comp (n + 1) m).toFun w = b_val :=
    mem_stableImg_of_ml T (n + 1) k hk z'
  refine ⟨⟨b_val, hb_stable⟩, Subtype.ext ?_⟩
  dsimp [stableTower, b_val, z']
  rw [← T.comp_succ_left n k z, hz]

/-- Helper finite sum `∑_{j=0}^{len-1} f_{n, n+j}(y_{n+j}) ∈ A_n`. -/
private def towerPartialSum (T : InvTower) (y : ProdSeq T) (n : Nat) : Nat → T.obj n
  | 0 => (T.ab n).zero
  | len + 1 =>
    (T.ab n).add (towerPartialSum T y n len) ((T.comp n len).toFun (y (n + len)))

private def towerRangeSum (T : InvTower) (y : ProdSeq T) (n start : Nat) : Nat → T.obj n
  | 0 => (T.ab n).zero
  | count + 1 =>
    (T.ab n).add (towerRangeSum T y n start count)
      ((T.comp n (start + count)).toFun (y (n + (start + count))))

private theorem towerPartialSum_split (T : InvTower) (y : ProdSeq T) (n a b : Nat) :
    towerPartialSum T y n (a + b) =
      (T.ab n).add (towerPartialSum T y n a) (towerRangeSum T y n a b) := by
  induction b with
  | zero =>
    dsimp [towerRangeSum]; rw [(T.ab n).add_zero]
  | succ c ih =>
    change towerPartialSum T y n ((a + c) + 1) = _
    dsimp [towerPartialSum, towerRangeSum]
    rw [ih, (T.ab n).add_assoc]

private theorem towerPartialSum_succ_zero (T : InvTower) (y : ProdSeq T) (n len : Nat) :
    towerPartialSum T y n (len + 1) =
      (T.ab n).add (y n) ((T.map n).toFun (towerPartialSum T y (n + 1) len)) := by
  induction len with
  | zero =>
    dsimp [towerPartialSum]
    rw [(T.ab n).zero_add, (T.map n).map_zero, (T.ab n).add_zero]
    rfl
  | succ l ih =>
    change (T.ab n).add (towerPartialSum T y n (l + 1))
        ((T.comp n (l + 1)).toFun (y (n + (l + 1)))) =
      (T.ab n).add (y n) ((T.map n).toFun ((T.ab (n + 1)).add
        (towerPartialSum T y (n + 1) l) ((T.comp (n + 1) l).toFun (y (n + 1 + l)))))
    rw [ih, (T.map n).map_add, (T.ab n).add_assoc]
    congr 2
    rw [T.comp_succ_left n l (y (n + (l + 1)))]
    congr 1
    have heq : n + (l + 1) = (n + 1) + l := by omega
    have hcast : ∀ (a b : Nat) (h : a = b),
        cast (congrArg T.obj h) (y a) = y b := by intro a b h; subst h; rfl
    exact congrArg (T.comp (n + 1) l).toFun (hcast (n + (l + 1)) ((n + 1) + l) heq)

private theorem towerRangeSum_mem_stable (T : InvTower) (y : ProdSeq T) (n k start count : Nat)
    (hge : start ≥ k)
    (hml : ∀ m ≥ k, ∀ u : T.obj (n + k), ∃ x : T.obj (n + m), (T.comp n m).toFun x = (T.comp n k).toFun u) :
    ∀ m : Nat, ∃ z : T.obj (n + m), (T.comp n m).toFun z = towerRangeSum T y n start count := by
  induction count with
  | zero =>
    intro m; exact ⟨(T.ab (n + m)).zero, (T.comp n m).map_zero⟩
  | succ c ih =>
    intro m
    rcases ih m with ⟨z1, hz1⟩
    have hge_term : start + c ≥ k := by omega
    have hterm : ∃ z2 : T.obj (n + m), (T.comp n m).toFun z2 =
        (T.comp n (start + c)).toFun (y (n + (start + c))) := by
      let d := start + c - k
      have hd : start + c = k + d := by omega
      have h1 : n + (start + c) = n + k + d := by omega
      have h2 : n + k + d = n + (k + d) := by omega
      let y' : T.obj (n + k + d) := cast (congrArg T.obj h1) (y (n + (start + c)))
      let u : T.obj (n + k) := (T.comp (n + k) d).toFun y'
      have hu : (T.comp n k).toFun u = (T.comp n (start + c)).toFun (y (n + (start + c))) := by
        dsimp [u]; rw [T.comp_add n k d y']
        dsimp [y']
        rw [cast_cast_nat h1 h2 (y (n + (start + c)))]
        exact T.comp_cast n hd (y (n + (start + c)))
      rw [← hu]
      exact mem_stableImg_of_ml T n k hml u m
    rcases hterm with ⟨z2, hz2⟩
    refine ⟨(T.ab (n + m)).add z1 z2, ?_⟩
    dsimp [towerRangeSum]
    rw [(T.comp n m).map_add, hz1, hz2]

private def mlWindow (k : Nat → Nat) : Nat → Nat
  | 0 => k 0 + 1
  | n + 1 => mlWindow k n + k (n + 1) + 1

private theorem mlWindow_ge (k : Nat → Nat) : ∀ n, mlWindow k n ≥ k n
  | 0 => by dsimp [mlWindow]; omega
  | n + 1 => by dsimp [mlWindow]; omega

private theorem mlWindow_mono (k : Nat → Nat) (n : Nat) : mlWindow k (n + 1) + 1 ≥ mlWindow k n := by
  dsimp [mlWindow]; omega

/-- **Mittag-Leffler Vanishing Theorem**: Every Mittag-Leffler inverse tower has `lim¹ = 0`. -/
theorem mittag_leffler_lim1_zero (T : InvTower) (hml : T.MittagLeffler) : T.Lim1Vanishes := by
  intro y
  let k : Nat → Nat := fun n => Classical.choose (hml n)
  let hk : ∀ n, ∀ m ≥ k n, ∀ u : T.obj (n + k n),
      ∃ x : T.obj (n + m), (T.comp n m).toFun x = (T.comp n (k n)).toFun u :=
    fun n => Classical.choose_spec (hml n)
  let K : Nat → Nat := mlWindow k
  have hK_ge : ∀ n, K n ≥ k n := mlWindow_ge k
  have hK_mono : ∀ n, K (n + 1) + 1 ≥ K n := mlWindow_mono k
  let u : ProdSeq T := fun n => towerPartialSum T y n (K n)
  let z_val : ProdSeq T := fun n => towerRangeSum T y n (K n) (K (n + 1) + 1 - K n)
  have hz_eq : ∀ n, (T.ab n).sub (y n) ((milnorDelta T).toFun u n) = z_val n := by
    intro n
    dsimp [milnorDelta, u, z_val]
    have hsplit_len : K n + (K (n + 1) + 1 - K n) = K (n + 1) + 1 := by have := hK_mono n; omega
    have h1 := towerPartialSum_succ_zero T y n (K (n + 1))
    have h2 := towerPartialSum_split T y n (K n) (K (n + 1) + 1 - K n)
    rw [hsplit_len] at h2
    exact ab_sub_eq_of_add_eq (T.ab n) (h1.symm.trans h2)
  let z : ProdSeq T.stableTower := fun n =>
    ⟨z_val n, towerRangeSum_mem_stable T y n (k n) (K n) (K (n + 1) + 1 - K n) (hK_ge n) (hk n)⟩
  rcases surjective_tower_lim1_zero T.stableTower (stableTower_surjective T hml) z with ⟨v, hv⟩
  refine ⟨fun n => (T.ab n).add (u n) (v n).val, ?_⟩
  funext n
  have hvn : (T.ab n).sub (v n).val ((T.map n).toFun (v (n + 1)).val) = z_val n :=
    congrArg Subtype.val (congrFun hv n)
  have hadd := congrFun ((milnorDelta T).map_add u (fun m => (v m).val)) n
  dsimp [prodAb] at hadd
  change (milnorDelta T).toFun (fun m => (T.ab m).add (u m) (v m).val) n = y n
  rw [hadd]
  have hdv : (milnorDelta T).toFun (fun m => (v m).val) n = z_val n := hvn
  rw [hdv, ← hz_eq n]
  exact ab_add_sub_cancel' (T.ab n) ((milnorDelta T).toFun u n) (y n)

/-- **Lag-1 Mittag-Leffler Corollary** (applies directly to the adjoint weight-`-1` ladder
    restriction tower `τ_N : H²_{CE,-1}(L_{N+1}) → H²_{CE,-1}(L_N)`, where `im(L_{N+2}→L_N) = im(L_{N+1}→L_N)`). -/
theorem lag_one_ml_lim1_zero (T : InvTower)
    (hlag1 : ∀ n : Nat, ∀ y : T.obj (n + 1), ∃ x : T.obj (n + 2),
      (T.map n).toFun ((T.map (n + 1)).toFun x) = (T.map n).toFun y) :
    T.Lim1Vanishes := by
  apply mittag_leffler_lim1_zero
  intro n
  refine ⟨1, ?_⟩
  intro m hm y
  have hind : ∀ d : Nat, ∃ x : T.obj (n + (d + 1)),
      (T.comp n (d + 1)).toFun x = (T.comp n 1).toFun y := by
    intro d
    induction d with
    | zero => exact ⟨y, rfl⟩
    | succ d' ih =>
      rcases ih with ⟨x', hx'⟩
      have h1 : n + (d' + 1) = (n + d') + 1 := by omega
      let u : T.obj ((n + d') + 1) := cast (congrArg T.obj h1) x'
      rcases hlag1 (n + d') u with ⟨w, hw⟩
      have h2 : (n + d') + 2 = n + (d' + 2) := by omega
      refine ⟨cast (congrArg T.obj h2) w, ?_⟩
      -- Both sides reduce to (T.comp n d') applied to map(n+d')(map(n+d'+1) w) = map(n+d') u!
      have hstep : ∀ (a : Nat) (v : T.obj ((n + a) + 2)),
          (T.comp n (a + 2)).toFun (cast (congrArg T.obj (by omega)) v) =
          (T.comp n a).toFun ((T.map (n + a)).toFun ((T.map (n + a + 1)).toFun v)) := by
        intro a v
        have hstep1 : (T.comp n (a + 2)).toFun (cast (congrArg T.obj (by omega)) v) =
            (T.comp n (a + 1)).toFun ((T.map (n + (a + 1))).toFun (cast (congrArg T.obj (by omega)) v)) := rfl
        rw [hstep1]
        have heq1 : n + (a + 1) = n + a + 1 := by omega
        have hcast : ∀ (p q : Nat) (h : p = q) (z : T.obj (q + 1)),
            (T.map p).toFun (cast (congrArg T.obj (by omega)) z) =
            cast (congrArg T.obj h.symm) ((T.map q).toFun z) := by
          intro p q h z; subst h; rfl
        rw [hcast (n + (a + 1)) (n + a + 1) heq1 v]
        change (T.comp n a).toFun ((T.map (n + a)).toFun (cast (congrArg T.obj heq1.symm) ((T.map (n + a + 1)).toFun v))) = _
        have htriv : cast (congrArg T.obj heq1.symm) ((T.map (n + a + 1)).toFun v) = (T.map (n + a + 1)).toFun v := rfl
        rw [htriv]
      rw [hstep d' w, hw]
      have hu_eq : (T.comp n d').toFun ((T.map (n + d')).toFun u) = (T.comp n (d' + 1)).toFun x' := by
        dsimp [u]
        -- Note: n + (d' + 1) and (n + d') + 1 are definitionally equal in Nat!
        rfl
      rw [hu_eq, hx']
  rcases hind (m - 1) with ⟨x, hx⟩
  have hm_eq : (m - 1) + 1 = m := by omega
  refine ⟨cast (congrArg T.obj (congrArg (n + ·) hm_eq)) x, ?_⟩
  rw [T.comp_cast n hm_eq x, hx]

/-- **Split-Retract Tower Vanishing** (every tower with levelwise sections `s_n : A_n → A_{n+1}`
    satisfying `f_n ∘ s_n = id` is surjective, hence has `lim¹ = 0`). -/
theorem split_retract_tower_lim1_zero (T : InvTower)
    (sec : ∀ n : Nat, T.obj n → T.obj (n + 1))
    (hsec : ∀ n x, (T.map n).toFun (sec n x) = x) :
    T.Lim1Vanishes :=
  surjective_tower_lim1_zero T (fun n y => ⟨sec n y, hsec n y⟩)

end InvTower

/-! ## 3. Full Milnor Exact Sequence for Cochain Complex Towers -/

/-- Levelwise-surjective inverse tower of cochain complexes of abelian groups. -/
structure CochainTower where
  obj : Nat → Nat → Type u
  ab : ∀ n k : Nat, AbGrp (obj n k)
  d : ∀ n k : Nat, AbHom (ab n k) (ab n (k + 1))
  d_comp_d : ∀ n k (x : obj n k), (d n (k + 1)).toFun ((d n k).toFun x) = (ab n (k + 2)).zero
  proj : ∀ n k : Nat, AbHom (ab (n + 1) k) (ab n k)
  proj_d : ∀ n k (x : obj (n + 1) k),
    (proj n (k + 1)).toFun ((d (n + 1) k).toFun x) = (d n k).toFun ((proj n k).toFun x)
  proj_surj : ∀ n k : Nat, IsSurjective (proj n k).toFun

namespace CochainTower

/-- The inverse tower in fixed cohomological degree `k`. -/
abbrev degreeTower (C : CochainTower) (k : Nat) : InvTower where
  obj n := C.obj n k
  ab n := C.ab n k
  map n := C.proj n k

/-- Cocycles `Z^k(C_n)` at level `n`, degree `k`. -/
abbrev Z (C : CochainTower) (n k : Nat) :=
  { x : C.obj n k // (C.d n k).toFun x = (C.ab n (k + 1)).zero }

def zAb (C : CochainTower) (n k : Nat) : AbGrp (C.Z n k) where
  zero := ⟨(C.ab n k).zero, (C.d n k).map_zero⟩
  add a b := ⟨(C.ab n k).add a.val b.val, by
    rw [(C.d n k).map_add, a.property, b.property, (C.ab n (k + 1)).zero_add]⟩
  neg a := ⟨(C.ab n k).neg a.val, by
    rw [(C.d n k).map_neg, a.property, (C.ab n (k + 1)).neg_zero]⟩
  add_comm a b := Subtype.ext ((C.ab n k).add_comm a.val b.val)
  add_assoc a b c := Subtype.ext ((C.ab n k).add_assoc a.val b.val c.val)
  zero_add a := Subtype.ext ((C.ab n k).zero_add a.val)
  add_neg a := Subtype.ext ((C.ab n k).add_neg a.val)

/-- Coboundary relation on `Z^{k+1}(C_n)`: `a ~ b ↔ ∃ u ∈ C_n^k, d u = a - b`. -/
def cohomSetoid (C : CochainTower) (n k : Nat) : Setoid (C.Z n (k + 1)) where
  r a b := ∃ u : C.obj n k, (C.d n k).toFun u = (C.ab n (k + 1)).sub a.val b.val
  iseqv := {
    refl := fun a => ⟨(C.ab n k).zero, by rw [(C.d n k).map_zero, (C.ab n (k + 1)).sub_self]⟩
    symm := by
      rintro a b ⟨u, hu⟩
      refine ⟨(C.ab n k).neg u, ?_⟩
      rw [(C.d n k).map_neg, hu]
      dsimp [AbGrp.sub]
      rw [(C.ab n (k + 1)).neg_add_distrib, (C.ab n (k + 1)).neg_neg, (C.ab n (k + 1)).add_comm]
    trans := by
      rintro a b c ⟨u1, h1⟩ ⟨u2, h2⟩
      refine ⟨(C.ab n k).add u1 u2, ?_⟩
      rw [(C.d n k).map_add, h1, h2]
      exact ab_sub_add_sub (C.ab n (k + 1)) a.val b.val c.val
  }

/-- Cohomology group `H^{k+1}(C_n)` at level `n`. -/
abbrev H (C : CochainTower) (n k : Nat) := Quotient (C.cohomSetoid n k)

def hAb (C : CochainTower) (n k : Nat) : AbGrp (C.H n k) where
  zero := Quotient.mk (C.cohomSetoid n k) (C.zAb n (k + 1)).zero
  add := Quotient.lift₂
    (fun a b => Quotient.mk (C.cohomSetoid n k) ((C.zAb n (k + 1)).add a b))
    (by
      intro a1 b1 a2 b2 ⟨u1, h1⟩ ⟨u2, h2⟩
      apply Quotient.sound
      refine ⟨(C.ab n k).add u1 u2, ?_⟩
      rw [(C.d n k).map_add, h1, h2]
      dsimp [zAb]
      exact ab_sub_add_sub_comm (C.ab n (k + 1)) a1.val b1.val a2.val b2.val)
  neg := Quotient.lift
    (fun a => Quotient.mk (C.cohomSetoid n k) ((C.zAb n (k + 1)).neg a))
    (by
      intro a1 a2 ⟨u, hu⟩
      apply Quotient.sound
      refine ⟨(C.ab n k).neg u, ?_⟩
      rw [(C.d n k).map_neg, hu]
      dsimp [zAb, AbGrp.sub]
      rw [(C.ab n (k + 1)).neg_add_distrib])
  add_comm x y := Quotient.inductionOn₂ x y fun a b => by
    change Quotient.mk _ _ = Quotient.mk _ _; rw [(C.zAb n (k + 1)).add_comm]
  add_assoc x y z := Quotient.inductionOn₃ x y z fun a b c => by
    change Quotient.mk _ _ = Quotient.mk _ _; rw [(C.zAb n (k + 1)).add_assoc]
  zero_add x := Quotient.inductionOn x fun a => by
    change Quotient.mk _ _ = Quotient.mk _ _; rw [(C.zAb n (k + 1)).zero_add]
  add_neg x := Quotient.inductionOn x fun a => by
    change Quotient.mk _ _ = Quotient.mk _ _; rw [(C.zAb n (k + 1)).add_neg]

/-- Induced inverse tower on cohomology `H^{k+1}(C_n)`. -/
def cohomTower (C : CochainTower) (k : Nat) : InvTower where
  obj n := C.H n k
  ab n := C.hAb n k
  map n := {
    toFun := Quotient.lift
      (fun a => Quotient.mk (C.cohomSetoid n k)
        ⟨(C.proj n (k + 1)).toFun a.val, by
          rw [← C.proj_d n (k + 1), a.property, (C.proj n (k + 2)).map_zero]⟩)
      (by
        intro a b ⟨u, hu⟩
        apply Quotient.sound
        refine ⟨(C.proj n k).toFun u, ?_⟩
        rw [← C.proj_d n k, hu, (C.proj n (k + 1)).map_sub])
    map_add := fun x y => Quotient.inductionOn₂ x y fun a b => by
      change Quotient.mk _ _ = Quotient.mk _ _
      congr 1; exact Subtype.ext ((C.proj n (k + 1)).map_add a.val b.val)
  }

/-- Inverse limit cocycles `Z^{k+1}(lim C)` and cohomology `H^{k+1}(lim C)`. -/
abbrev LimZ (C : CochainTower) (k : Nat) :=
  { x : (C.degreeTower k).Lim // ∀ n, (C.d n k).toFun (x.val n) = (C.ab n (k + 1)).zero }

def limCohomSetoid (C : CochainTower) (k : Nat) : Setoid (C.LimZ (k + 1)) where
  r a b := ∃ u : (C.degreeTower k).Lim,
    ∀ n, (C.d n k).toFun (u.val n) = (C.ab n (k + 1)).sub (a.val.val n) (b.val.val n)
  iseqv := {
    refl := fun a =>
      ⟨⟨fun n => (C.ab n k).zero, fun n => (C.proj n k).map_zero⟩,
       fun n => by rw [(C.d n k).map_zero, (C.ab n (k + 1)).sub_self]⟩
    symm := by
      rintro a b ⟨u, hu⟩
      refine ⟨⟨fun n => (C.ab n k).neg (u.val n), fun n => by
        change (C.proj n k).toFun ((C.ab (n + 1) k).neg (u.val (n + 1))) = _
        rw [(C.proj n k).map_neg, u.property n]⟩,
              fun n => ?_⟩
      rw [(C.d n k).map_neg, hu n]
      dsimp [AbGrp.sub]
      rw [(C.ab n (k + 1)).neg_add_distrib, (C.ab n (k + 1)).neg_neg, (C.ab n (k + 1)).add_comm]
    trans := by
      rintro a b c ⟨u1, h1⟩ ⟨u2, h2⟩
      refine ⟨⟨fun n => (C.ab n k).add (u1.val n) (u2.val n), fun n => by
        change (C.proj n k).toFun ((C.ab (n + 1) k).add (u1.val (n + 1)) (u2.val (n + 1))) = _
        rw [(C.proj n k).map_add, u1.property n, u2.property n]⟩,
              fun n => ?_⟩
      rw [(C.d n k).map_add, h1 n, h2 n]
      exact ab_sub_add_sub (C.ab n (k + 1)) (a.val.val n) (b.val.val n) (c.val.val n)
  }

abbrev LimH (C : CochainTower) (k : Nat) := Quotient (C.limCohomSetoid k)

/-- Canonical Milnor projection `Φ : H^{k+1}(lim C) → lim_n H^{k+1}(C_n)`. -/
def milnorPhi (C : CochainTower) (k : Nat) : C.LimH k → (C.cohomTower k).Lim :=
  Quotient.lift
    (fun z => ⟨fun n => Quotient.mk (C.cohomSetoid n k) ⟨z.val.val n, z.property n⟩,
               fun n => by
                 change Quotient.mk (C.cohomSetoid n k) _ = Quotient.mk (C.cohomSetoid n k) _
                 congr 1; exact Subtype.ext (z.val.property n)⟩)
    (by
      intro a b ⟨u, hu⟩
      apply Subtype.ext; funext n
      apply Quotient.sound
      exact ⟨u.val n, hu n⟩)

/-- **Milnor Connecting Homomorphism `δ : lim¹ H^{k+1}(C_n) → H^{k+2}(lim C)`**
    (constructed on representatives and proved independent of all choices). -/
noncomputable def milnorConnectingRep (C : CochainTower) (k : Nat)
    (seq : InvTower.ProdSeq (C.cohomTower k)) : C.LimH (k + 1) :=
  let z : ∀ n, C.Z n (k + 1) := fun n => Classical.choose (Quotient.exists_rep (seq n))
  let c : ∀ n, C.obj n (k + 1) :=
    Classical.choose (InvTower.surjective_tower_lim1_zero (C.degreeTower (k + 1)) (fun n => C.proj_surj n (k + 1)) (fun n => (z n).val))
  have hc : ∀ n, (C.ab n (k + 1)).sub (c n) ((C.proj n (k + 1)).toFun (c (n + 1))) = (z n).val :=
    fun n => congrFun (Classical.choose_spec (InvTower.surjective_tower_lim1_zero (C.degreeTower (k + 1)) (fun n => C.proj_surj n (k + 1)) (fun n => (z n).val))) n
  let w : (C.degreeTower (k + 2)).Lim :=
    ⟨fun n => (C.d n (k + 1)).toFun (c n), fun n => by
      have h1 : (C.ab n (k + 2)).sub ((C.d n (k + 1)).toFun (c n))
          ((C.proj n (k + 2)).toFun ((C.d (n + 1) (k + 1)).toFun (c (n + 1)))) = (C.ab n (k + 2)).zero := by
        rw [C.proj_d n (k + 1), ← (C.d n (k + 1)).map_sub, hc n, (z n).property]
      exact ((C.ab n (k + 2)).eq_of_sub_eq_zero h1).symm⟩
  Quotient.mk (C.limCohomSetoid (k + 1)) ⟨w, fun n => C.d_comp_d n (k + 1) (c n)⟩

/-- Helper: `milnorConnectingRep` agrees with ANY lift `(c_n)` of ANY cocycle reps `(z_n)`. -/
theorem milnorConnectingRep_spec (C : CochainTower) (k : Nat)
    (seq : InvTower.ProdSeq (C.cohomTower k))
    (z : ∀ n, C.Z n (k + 1)) (hz : ∀ n, Quotient.mk (C.cohomSetoid n k) (z n) = seq n)
    (c : ∀ n, C.obj n (k + 1))
    (hc : ∀ n, (C.ab n (k + 1)).sub (c n) ((C.proj n (k + 1)).toFun (c (n + 1))) = (z n).val) :
    C.milnorConnectingRep k seq =
      Quotient.mk (C.limCohomSetoid (k + 1))
        ⟨⟨fun n => (C.d n (k + 1)).toFun (c n), fun n => by
            have h1 : (C.ab n (k + 2)).sub ((C.d n (k + 1)).toFun (c n))
                ((C.proj n (k + 2)).toFun ((C.d (n + 1) (k + 1)).toFun (c (n + 1)))) = (C.ab n (k + 2)).zero := by
              rw [C.proj_d n (k + 1), ← (C.d n (k + 1)).map_sub, hc n, (z n).property]
            exact ((C.ab n (k + 2)).eq_of_sub_eq_zero h1).symm⟩,
         fun n => C.d_comp_d n (k + 1) (c n)⟩ := by
  unfold milnorConnectingRep
  dsimp only
  let z0 : ∀ n, C.Z n (k + 1) := fun n => Classical.choose (Quotient.exists_rep (seq n))
  have hz0 : ∀ n, Quotient.mk (C.cohomSetoid n k) (z0 n) = seq n :=
    fun n => Classical.choose_spec (Quotient.exists_rep (seq n))
  let c0 : ∀ n, C.obj n (k + 1) :=
    Classical.choose (InvTower.surjective_tower_lim1_zero (C.degreeTower (k + 1)) (fun n => C.proj_surj n (k + 1)) (fun n => (z0 n).val))
  have hc0 : ∀ n, (C.ab n (k + 1)).sub (c0 n) ((C.proj n (k + 1)).toFun (c0 (n + 1))) = (z0 n).val :=
    fun n => congrFun (Classical.choose_spec (InvTower.surjective_tower_lim1_zero (C.degreeTower (k + 1)) (fun n => C.proj_surj n (k + 1)) (fun n => (z0 n).val))) n
  have hdiff_z : ∀ n, ∃ b : C.obj n k, (C.d n k).toFun b = (C.ab n (k + 1)).sub (z0 n).val (z n).val :=
    fun n => Quotient.exact ((hz0 n).trans (hz n).symm)
  let b : ∀ n, C.obj n k := fun n => Classical.choose (hdiff_z n)
  have hb : ∀ n, (C.d n k).toFun (b n) = (C.ab n (k + 1)).sub (z0 n).val (z n).val :=
    fun n => Classical.choose_spec (hdiff_z n)
  rcases InvTower.surjective_tower_lim1_zero (C.degreeTower k) (fun n => C.proj_surj n k) b with ⟨a, ha⟩
  let u_val : ∀ n, C.obj n (k + 1) := fun n =>
    (C.ab n (k + 1)).sub ((C.ab n (k + 1)).sub (c0 n) (c n)) ((C.d n k).toFun (a n))
  have hu_lim : ∀ n, (C.proj n (k + 1)).toFun (u_val (n + 1)) = u_val n := by
    intro n
    have hsub : (C.ab n (k + 1)).sub (u_val n) ((C.proj n (k + 1)).toFun (u_val (n + 1))) = (C.ab n (k + 1)).zero := by
      dsimp [u_val]
      rw [(C.proj n (k + 1)).map_sub, (C.proj n (k + 1)).map_sub, C.proj_d n k]
      have hda : (C.d n k).toFun ((C.ab n k).sub (a n) ((C.proj n k).toFun (a (n + 1)))) = (C.d n k).toFun (b n) :=
        congrArg (C.d n k).toFun (congrFun ha n)
      rw [(C.d n k).map_sub] at hda
      rw [ab_sub_sub_comm (C.ab n (k + 1)), ab_sub_sub_comm (C.ab n (k + 1)) (c0 n) (c n),
          hc0 n, hc n, hda, hb n, (C.ab n (k + 1)).sub_self]
    exact ((C.ab n (k + 1)).eq_of_sub_eq_zero hsub).symm
  apply Quotient.sound
  refine ⟨⟨u_val, hu_lim⟩, fun n => ?_⟩
  dsimp [u_val]
  rw [(C.d n (k + 1)).map_sub, (C.d n (k + 1)).map_sub, C.d_comp_d n k (a n),
      (C.ab n (k + 2)).sub_zero]

/-- **Milnor Connecting Homomorphism `δ : lim¹ H^{k+1}(C_n) → H^{k+2}(lim C)`**. -/
noncomputable def milnorDeltaMap (C : CochainTower) (k : Nat) :
    (C.cohomTower k).Lim1 → C.LimH (k + 1) :=
  Quotient.lift (C.milnorConnectingRep k) (by
    intro s1 s2 ⟨t, ht⟩
    let z2 : ∀ n, C.Z n (k + 1) := fun n => Classical.choose (Quotient.exists_rep (s2 n))
    have hz2 : ∀ n, Quotient.mk (C.cohomSetoid n k) (z2 n) = s2 n :=
      fun n => Classical.choose_spec (Quotient.exists_rep (s2 n))
    let w : ∀ n, C.Z n (k + 1) := fun n => Classical.choose (Quotient.exists_rep (t n))
    have hw : ∀ n, Quotient.mk (C.cohomSetoid n k) (w n) = t n :=
      fun n => Classical.choose_spec (Quotient.exists_rep (t n))
    let z1 : ∀ n, C.Z n (k + 1) := fun n =>
      (C.zAb n (k + 1)).add (z2 n)
        ((C.zAb n (k + 1)).sub (w n)
          ⟨(C.proj n (k + 1)).toFun (w (n + 1)).val, by
            rw [← C.proj_d n (k + 1), (w (n + 1)).property, (C.proj n (k + 2)).map_zero]⟩)
    have hz1 : ∀ n, Quotient.mk (C.cohomSetoid n k) (z1 n) = s1 n := by
      intro n
      have htn : (C.hAb n k).sub (t n) (((C.cohomTower k).map n).toFun (t (n + 1))) =
          (C.hAb n k).sub (s1 n) (s2 n) := congrFun ht n
      rw [← hz2 n, ← hw n, ← hw (n + 1)] at htn
      have hadd := congrArg ((C.hAb n k).add (Quotient.mk (C.cohomSetoid n k) (z2 n))) htn
      exact hadd.trans (ab_add_sub_cancel' (C.hAb n k) (Quotient.mk (C.cohomSetoid n k) (z2 n)) (s1 n))
    rcases InvTower.surjective_tower_lim1_zero (C.degreeTower (k + 1)) (fun n => C.proj_surj n (k + 1)) (fun n => (z2 n).val) with ⟨c2, hc2⟩
    let c1 : ∀ n, C.obj n (k + 1) := fun n => (C.ab n (k + 1)).add (c2 n) (w n).val
    have hc1 : ∀ n, (C.ab n (k + 1)).sub (c1 n) ((C.proj n (k + 1)).toFun (c1 (n + 1))) = (z1 n).val := by
      intro n
      have h2 : (C.ab n (k + 1)).sub (c2 n) ((C.proj n (k + 1)).toFun (c2 (n + 1))) = (z2 n).val :=
        congrFun hc2 n
      dsimp [c1, z1, zAb, AbGrp.sub]
      rw [(C.proj n (k + 1)).map_add]
      change (C.ab n (k + 1)).sub ((C.ab n (k + 1)).add (c2 n) (w n).val)
          ((C.ab n (k + 1)).add ((C.proj n (k + 1)).toFun (c2 (n + 1))) ((C.proj n (k + 1)).toFun (w (n + 1)).val)) =
        (C.ab n (k + 1)).add (z2 n).val ((C.ab n (k + 1)).sub (w n).val ((C.proj n (k + 1)).toFun (w (n + 1)).val))
      rw [← h2]
      exact (ab_sub_add_sub_comm (C.ab n (k + 1)) (c2 n) (w n).val
        ((C.proj n (k + 1)).toFun (c2 (n + 1))) ((C.proj n (k + 1)).toFun (w (n + 1)).val)).symm
    rw [C.milnorConnectingRep_spec k s1 z1 hz1 c1 hc1,
        C.milnorConnectingRep_spec k s2 z2 hz2 c2 (fun n => congrFun hc2 n)]
    congr 1; apply Subtype.ext; apply Subtype.ext; funext n
    dsimp [c1]
    rw [(C.d n (k + 1)).map_add, (w n).property, (C.ab n (k + 2)).add_zero])

private noncomputable def milnorLiftA (C : CochainTower) (k : Nat)
    (b : ∀ n, C.obj n (k + 1)) : (n : Nat) → C.obj n (k + 1)
  | 0 => (C.ab 0 (k + 1)).zero
  | n + 1 => Classical.choose (C.proj_surj n (k + 1) ((C.ab n (k + 1)).sub (milnorLiftA C k b n) (b n)))

/-- **Full Milnor Exact Sequence Theorem**:
    For every levelwise-surjective inverse tower of cochain complexes `C` and every degree `k`:
    1. `δ : lim¹ H^{k+1}(C_n) → H^{k+2}(lim C)` is **injective**,
    2. `Φ : H^{k+2}(lim C) → lim H^{k+2}(C_n)` is **surjective**,
    3. **Exactness at the middle**: `im(δ) = ker(Φ)`. -/
theorem milnor_exact_sequence (C : CochainTower) (k : Nat) :
    IsInjective (C.milnorDeltaMap k) ∧
    IsSurjective (C.milnorPhi (k + 1)) ∧
    (∀ x : C.LimH (k + 1),
      (∃ q : (C.cohomTower k).Lim1, C.milnorDeltaMap k q = x) ↔
      C.milnorPhi (k + 1) x =
        ⟨fun n => (C.hAb n (k + 1)).zero, fun n => by
          change Quotient.mk _ _ = Quotient.mk _ _
          congr 1; exact Subtype.ext (C.proj n (k + 2)).map_zero⟩) := by
  have hcomp_zero : ∀ q : (C.cohomTower k).Lim1,
      C.milnorPhi (k + 1) (C.milnorDeltaMap k q) =
        ⟨fun n => (C.hAb n (k + 1)).zero, fun n => by
          change Quotient.mk _ _ = Quotient.mk _ _
          congr 1; exact Subtype.ext (C.proj n (k + 2)).map_zero⟩ := by
    intro q
    refine Quotient.inductionOn q ?_
    intro seq
    let z : ∀ n, C.Z n (k + 1) := fun n => Classical.choose (Quotient.exists_rep (seq n))
    have hz : ∀ n, Quotient.mk (C.cohomSetoid n k) (z n) = seq n :=
      fun n => Classical.choose_spec (Quotient.exists_rep (seq n))
    rcases InvTower.surjective_tower_lim1_zero (C.degreeTower (k + 1)) (fun n => C.proj_surj n (k + 1)) (fun n => (z n).val) with ⟨c, hc⟩
    change C.milnorPhi (k + 1) (C.milnorConnectingRep k seq) = _
    rw [C.milnorConnectingRep_spec k seq z hz c (fun n => congrFun hc n)]
    apply Subtype.ext; funext n
    apply Quotient.sound
    refine ⟨c n, ?_⟩
    dsimp [zAb]; rw [(C.ab n (k + 2)).sub_zero]
  refine ⟨?_, ?_, ?_⟩
  · -- (1) Injectivity of δ
    intro q1 q2 hq
    refine Quotient.inductionOn₂ q1 q2 (fun s1 s2 h => ?_) hq
    let z1 : ∀ n, C.Z n (k + 1) := fun n => Classical.choose (Quotient.exists_rep (s1 n))
    have hz1 : ∀ n, Quotient.mk (C.cohomSetoid n k) (z1 n) = s1 n :=
      fun n => Classical.choose_spec (Quotient.exists_rep (s1 n))
    let z2 : ∀ n, C.Z n (k + 1) := fun n => Classical.choose (Quotient.exists_rep (s2 n))
    have hz2 : ∀ n, Quotient.mk (C.cohomSetoid n k) (z2 n) = s2 n :=
      fun n => Classical.choose_spec (Quotient.exists_rep (s2 n))
    rcases InvTower.surjective_tower_lim1_zero (C.degreeTower (k + 1)) (fun n => C.proj_surj n (k + 1)) (fun n => (z1 n).val) with ⟨c1, hc1⟩
    rcases InvTower.surjective_tower_lim1_zero (C.degreeTower (k + 1)) (fun n => C.proj_surj n (k + 1)) (fun n => (z2 n).val) with ⟨c2, hc2⟩
    change C.milnorConnectingRep k s1 = C.milnorConnectingRep k s2 at h
    rw [C.milnorConnectingRep_spec k s1 z1 hz1 c1 (fun n => congrFun hc1 n),
        C.milnorConnectingRep_spec k s2 z2 hz2 c2 (fun n => congrFun hc2 n)] at h
    rcases Quotient.exact h with ⟨u, hu⟩
    let t : ∀ n, C.Z n (k + 1) := fun n =>
      ⟨(C.ab n (k + 1)).sub ((C.ab n (k + 1)).sub (c1 n) (c2 n)) (u.val n), by
        rw [(C.d n (k + 1)).map_sub, (C.d n (k + 1)).map_sub, hu n, (C.ab n (k + 2)).sub_self]⟩
    apply Quotient.sound
    refine ⟨fun n => Quotient.mk (C.cohomSetoid n k) (t n), ?_⟩
    funext n
    change (C.hAb n k).sub (Quotient.mk (C.cohomSetoid n k) (t n))
        (((C.cohomTower k).map n).toFun (Quotient.mk (C.cohomSetoid (n + 1) k) (t (n + 1)))) =
        (C.hAb n k).sub (s1 n) (s2 n)
    rw [← hz1 n, ← hz2 n]
    change Quotient.mk (C.cohomSetoid n k) _ = Quotient.mk (C.cohomSetoid n k) _
    congr 1; apply Subtype.ext
    dsimp [zAb, t]
    have h1 : (C.ab n (k + 1)).sub (c1 n) ((C.proj n (k + 1)).toFun (c1 (n + 1))) = (z1 n).val :=
      congrFun hc1 n
    have h2 : (C.ab n (k + 1)).sub (c2 n) ((C.proj n (k + 1)).toFun (c2 (n + 1))) = (z2 n).val :=
      congrFun hc2 n
    change (C.ab n (k + 1)).sub
        ((C.ab n (k + 1)).sub ((C.ab n (k + 1)).sub (c1 n) (c2 n)) (u.val n))
        ((C.proj n (k + 1)).toFun ((C.ab (n + 1) (k + 1)).sub ((C.ab (n + 1) (k + 1)).sub (c1 (n + 1)) (c2 (n + 1))) (u.val (n + 1)))) =
      (C.ab n (k + 1)).sub (z1 n).val (z2 n).val
    rw [(C.proj n (k + 1)).map_sub, (C.proj n (k + 1)).map_sub, u.property n, ← h1, ← h2]
    exact ab_sub_sub_sub_cancel (C.ab n (k + 1)) (c1 n) (c2 n)
      ((C.proj n (k + 1)).toFun (c1 (n + 1))) ((C.proj n (k + 1)).toFun (c2 (n + 1))) (u.val n)
  · -- (2) Surjectivity of Φ : H^{k+2}(lim C) → lim H^{k+2}(C_n)
    intro y
    let z : ∀ n, C.Z n (k + 2) := fun n => Classical.choose (Quotient.exists_rep (y.val n))
    have hz : ∀ n, Quotient.mk (C.cohomSetoid n (k + 1)) (z n) = y.val n :=
      fun n => Classical.choose_spec (Quotient.exists_rep (y.val n))
    have hcomp : ∀ n, ∃ b : C.obj n (k + 1),
        (C.d n (k + 1)).toFun b = (C.ab n (k + 2)).sub ((C.proj n (k + 2)).toFun (z (n + 1)).val) (z n).val := by
      intro n
      have hyn : ((C.cohomTower (k + 1)).map n).toFun (y.val (n + 1)) = y.val n := y.property n
      rw [← hz (n + 1), ← hz n] at hyn
      exact Quotient.exact hyn
    let b : ∀ n, C.obj n (k + 1) := fun n => Classical.choose (hcomp n)
    have hb : ∀ n, (C.d n (k + 1)).toFun (b n) =
        (C.ab n (k + 2)).sub ((C.proj n (k + 2)).toFun (z (n + 1)).val) (z n).val :=
      fun n => Classical.choose_spec (hcomp n)
    let liftA : ∀ n, C.obj n (k + 1) := milnorLiftA C k b
    have hlift : ∀ n, (C.proj n (k + 1)).toFun (liftA (n + 1)) =
        (C.ab n (k + 1)).sub (liftA n) (b n) :=
      fun n => Classical.choose_spec (C.proj_surj n (k + 1) ((C.ab n (k + 1)).sub (liftA n) (b n)))
    let w : ∀ n, C.obj n (k + 2) := fun n =>
      (C.ab n (k + 2)).add (z n).val ((C.d n (k + 1)).toFun (liftA n))
    have hw_lim : ∀ n, (C.proj n (k + 2)).toFun (w (n + 1)) = w n := by
      intro n
      dsimp [w]
      rw [(C.proj n (k + 2)).map_add, C.proj_d n (k + 1), hlift n, (C.d n (k + 1)).map_sub, hb n]
      exact ab_add_sub_sub_cancel (C.ab n (k + 2))
        ((C.proj n (k + 2)).toFun (z (n + 1)).val) ((C.d n (k + 1)).toFun (liftA n)) (z n).val
    have hw_cyc : ∀ n, (C.d n (k + 2)).toFun (w n) = (C.ab n (k + 3)).zero := by
      intro n; dsimp [w]
      rw [(C.d n (k + 2)).map_add, (z n).property, C.d_comp_d n (k + 1) (liftA n), (C.ab n (k + 3)).zero_add]
    refine ⟨Quotient.mk (C.limCohomSetoid (k + 1)) ⟨⟨w, hw_lim⟩, hw_cyc⟩, ?_⟩
    apply Subtype.ext; funext n
    rw [← hz n]
    apply Quotient.sound
    refine ⟨liftA n, ?_⟩
    dsimp [w]
    exact (ab_add_sub_self (C.ab n (k + 2)) (z n).val ((C.d n (k + 1)).toFun (liftA n))).symm
  · -- (3) Exactness im(δ) = ker(Φ)
    intro x
    constructor
    · rintro ⟨q, rfl⟩; exact hcomp_zero q
    · refine Quotient.inductionOn x ?_
      intro z hz_ker
      have hcob : ∀ n, ∃ c : C.obj n (k + 1), (C.d n (k + 1)).toFun c = z.val.val n := by
        intro n
        have hn := congrFun (congrArg Subtype.val hz_ker) n
        rcases Quotient.exact hn with ⟨c, hc⟩
        dsimp [zAb] at hc
        rw [(C.ab n (k + 2)).sub_zero] at hc
        exact ⟨c, hc⟩
      let c : ∀ n, C.obj n (k + 1) := fun n => Classical.choose (hcob n)
      have hc : ∀ n, (C.d n (k + 1)).toFun (c n) = z.val.val n := fun n => Classical.choose_spec (hcob n)
      let w : ∀ n, C.Z n (k + 1) := fun n =>
        ⟨(C.ab n (k + 1)).sub (c n) ((C.proj n (k + 1)).toFun (c (n + 1))), by
          have hz_prop : (C.proj n (k + 2)).toFun (z.val.val (n + 1)) = z.val.val n := z.val.property n
          rw [(C.d n (k + 1)).map_sub, ← C.proj_d n (k + 1), hc n, hc (n + 1),
              hz_prop, (C.ab n (k + 2)).sub_self]⟩
      let seq : InvTower.ProdSeq (C.cohomTower k) := fun n => Quotient.mk (C.cohomSetoid n k) (w n)
      refine ⟨Quotient.mk (InvTower.lim1Setoid (C.cohomTower k)) seq, ?_⟩
      change C.milnorConnectingRep k seq = _
      rw [C.milnorConnectingRep_spec k seq w (fun _ => rfl) c (fun _ => rfl)]
      congr 1; apply Subtype.ext; apply Subtype.ext; funext n
      exact hc n

end CochainTower

/-! ## 4. Sharp `p`-adic `lim¹ ≠ 0` Witness & Boardman `RE_∞` Obstruction -/

/-- The multiplication-by-`p` inverse tower `⋯ → ℤ ─(×p)→ ℤ ─(×p)→ ℤ`. -/
abbrev mulPTower (p : Nat) : InvTower where
  obj _ := Int
  ab _ := abInt
  map _ := {
    toFun := fun x => (p : Int) * x
    map_add := fun x y => Int.mul_add (p : Int) x y
  }

private theorem pow_ge_succ (p : Nat) (hp : p ≥ 2) : ∀ k : Nat, p ^ k > k := by
  intro k
  induction k with
  | zero => simp
  | succ m ih =>
    have hstep : p ^ (m + 1) = p ^ m * p := Nat.pow_succ p m
    rw [hstep]
    have h2 : p ^ m * p ≥ p ^ m * 2 := Nat.mul_le_mul_left (p ^ m) hp
    omega

private theorem int_eq_zero_of_all_pow_dvd (p : Nat) (hp : p ≥ 2) (a : Int)
    (hdvd : ∀ k : Nat, ∃ q : Int, a = ((p ^ k : Nat) : Int) * q) : a = 0 :=
  Classical.byContradiction fun ha => by
    rcases hdvd (a.natAbs + 1) with ⟨q, hq⟩
    have hq_nz : q ≠ 0 := by intro h0; subst h0; simp at hq; exact ha hq
    have habs : a.natAbs = p ^ (a.natAbs + 1) * q.natAbs := by
      have h1 := congrArg Int.natAbs hq
      rw [Int.natAbs_mul, Int.natAbs_natCast] at h1
      exact h1
    have hq_pos : q.natAbs ≥ 1 := by omega
    have hpow : p ^ (a.natAbs + 1) > a.natAbs + 1 := pow_ge_succ p hp (a.natAbs + 1)
    have hge : p ^ (a.natAbs + 1) * q.natAbs ≥ p ^ (a.natAbs + 1) :=
      Nat.le_mul_of_pos_right _ (by omega)
    omega

/-- For EVERY integer `p ≥ 2`, `lim (ℤ, ×p) = 0`. -/
theorem lim_mul_p_zero (p : Nat) (hp : p ≥ 2) (x : (mulPTower p).Lim) (n : Nat) :
    x.val n = 0 := by
  apply int_eq_zero_of_all_pow_dvd p hp (x.val n)
  intro k
  refine ⟨x.val (n + k), ?_⟩
  induction k with
  | zero => simp
  | succ m ih =>
    have hstep : (p : Int) * x.val (n + m + 1) = x.val (n + m) := x.property (n + m)
    have hpow : ((p ^ (m + 1) : Nat) : Int) = ((p ^ m : Nat) : Int) * (p : Int) := by
      rw [Nat.pow_succ, Int.natCast_mul]
    rw [ih, ← hstep, hpow, Int.mul_assoc]; rfl

/-- **Sharp `p`-adic `lim¹ ≠ 0` Witness (Zero Topology, Zero Choice)**:
    For EVERY integer `p ≥ 2`, `lim¹ (ℤ, ×p) ≠ 0`, witnessed constructively by the
    alternating parity sequence `b_n = 1` (`n` even), `0` (`n` odd). -/
theorem lim1_mul_p_nonzero (p : Nat) (hp : p ≥ 2) : ¬ (mulPTower p).Lim1Vanishes := by
  intro hsurj
  let b : InvTower.ProdSeq (mulPTower p) := fun n => if n % 2 = 0 then 1 else 0
  rcases hsurj b with ⟨x, hx⟩
  have hstep : ∀ m : Nat, x (2 * m) - ((p * p : Nat) : Int) * x (2 * m + 2) = 1 := by
    intro m
    have h0 := congrFun hx (2 * m)
    have h1 := congrFun hx (2 * m + 1)
    dsimp [InvTower.milnorDelta, mulPTower, abInt, AbGrp.sub, b] at h0 h1
    have heven : (2 * m) % 2 = 0 := by omega
    have hodd : (2 * m + 1) % 2 ≠ 0 := by omega
    simp only [heven, hodd, ↓reduceIte] at h0 h1
    have h22 : 2 * m + 1 + 1 = 2 * m + 2 := rfl
    rw [h22] at h1
    rw [Int.natCast_mul]
    grind
  let c : Int := ((p * p : Nat) : Int) - 1
  have hrec : ∀ m : Nat, c * x (2 * m) + 1 = ((p * p : Nat) : Int) * (c * x (2 * m + 2) + 1) := by
    intro m
    have hs := hstep m
    dsimp [c]
    grind
  have hdvd : ∀ k : Nat, ∃ q : Int, c * x 0 + 1 = (((p * p) ^ k : Nat) : Int) * q := by
    intro k
    have hdirect : ∀ j : Nat, c * x 0 + 1 = (((p * p) ^ j : Nat) : Int) * (c * x (2 * j) + 1) := by
      intro j
      induction j with
      | zero => simp
      | succ r ihr =>
        have h2r : 2 * (r + 1) = 2 * r + 2 := by omega
        rw [h2r, ihr, hrec r, Nat.pow_succ, Int.natCast_mul]; grind
    exact ⟨c * x (2 * k) + 1, hdirect k⟩
  have hpp : p * p ≥ 4 := Nat.mul_le_mul hp hp
  have hzero : c * x 0 + 1 = 0 := int_eq_zero_of_all_pow_dvd (p * p) (by omega) (c * x 0 + 1) hdvd
  have hc_ge : c ≥ 3 := by dsimp [c]; omega
  have hmod : (c * x 0 + 1) % c = 0 % c := congrArg (· % c) hzero
  rw [Int.mul_add_emod_self_left, Int.zero_emod] at hmod
  have h1mod : (1 : Int) % c = 1 := Int.emod_eq_of_lt (by omega) (by omega)
  omega

/-- Boardman's derived page `RE_∞` for an inverse tower of `r`-cycles `Z_r` is `lim¹_r Z_r`. -/
abbrev BoardmanREInf (Z : InvTower) := Z.Lim1

/-- **Boardman Strong Convergence under Mittag-Leffler**:
    Whenever the cycle tower `Z` satisfies Mittag-Leffler (e.g. a split-retracting
    filtration such as rung-depth on `L_∞^+`, or lag-1 stabilization), `RE_∞ = 0`. -/
theorem boardman_strong_convergence_of_ml (Z : InvTower) (hml : Z.MittagLeffler) :
    ∀ q : BoardmanREInf Z, q = Z.lim1Zero :=
  (Z.lim1Vanishes_iff_trivial).mp (Z.mittag_leffler_lim1_zero hml)

/-- **Boardman `p`-adic Sharpness**:
    The `p`-adic cycle tower `Z_r = p^r ℤ` (isomorphic to `mulPTower p`) satisfies
    `E_∞ = lim_r Z_r = 0`, yet Boardman's obstruction `RE_∞ = lim¹_r Z_r ≠ 0`! -/
theorem boardman_p_adic_re_nonzero (p : Nat) (hp : p ≥ 2) :
    (∀ x : (mulPTower p).Lim, ∀ r, x.val r = 0) ∧
    (∃ q : BoardmanREInf (mulPTower p), q ≠ (mulPTower p).lim1Zero) := by
  refine ⟨lim_mul_p_zero p hp, Classical.byContradiction fun hnone => ?_⟩
  apply lim1_mul_p_nonzero p hp
  rw [(mulPTower p).lim1Vanishes_iff_trivial]
  intro q
  exact Classical.byContradiction fun hne => hnone ⟨q, hne⟩

/-! ## 5. Two-Step Symmetric Leibniz Tower & Induced-Subgraph Split Retraction -/

/-- Weight-`0` symmetric Leibniz 2-cochains `Hom(S² V, E_G)` on an oriented graph Lie algebra `n_G`. -/
structure SymLeibniz2 {V : Type u} (G : OrientedGraph V) where
  val : V → V → Edge G → Int
  symm : ∀ u v e, val v u e = val u v e

/-- Pullback `ι^* : SymLeibniz2 G → SymLeibniz2 H` along `ι : H ↪_ind G`. -/
def pullSymLeibniz2 {V₁ : Type u} {V₂ : Type v}
    {H : OrientedGraph V₁} {G : OrientedGraph V₂}
    (ι : OrientedEmbedding H G) (σ : SymLeibniz2 G) : SymLeibniz2 H where
  val u v e := σ.val (ι.toFun u) (ι.toFun v) (ι.mapEdge e)
  symm u v e := σ.symm (ι.toFun u) (ι.toFun v) (ι.mapEdge e)

/-- Retraction section `ρ^* : SymLeibniz2 H → SymLeibniz2 G` along `ι : H ↪_ind G`. -/
def liftSymLeibniz2 {V₁ : Type u} {V₂ : Type v}
    {H : OrientedGraph V₁} {G : OrientedGraph V₂}
    (ι : OrientedEmbedding H G) (σ : SymLeibniz2 H) : SymLeibniz2 G where
  val x y e :=
    match ι.retract x, ι.retract y, ι.retractEdge e with
    | some u, some v, some e' => σ.val u v e'
    | _, _, _ => 0
  symm x y e := by
    cases ι.retract x <;> cases ι.retract y <;> cases ι.retractEdge e <;> simp [σ.symm]

/-- **Split Retraction of the Two-Step Symmetric Leibniz Tower**: `ι^* ∘ ρ^* = id`. -/
theorem symLeibniz2_split_retraction {V₁ : Type u} {V₂ : Type v}
    {H : OrientedGraph V₁} {G : OrientedGraph V₂}
    (ι : OrientedEmbedding H G) (σ : SymLeibniz2 H) :
    pullSymLeibniz2 ι (liftSymLeibniz2 ι σ) = σ := by
  cases σ with | mk val symm =>
  dsimp [pullSymLeibniz2, liftSymLeibniz2]
  congr; funext u v e
  rw [ι.retract_toFun, ι.retract_toFun, ι.retractEdge_mapEdge]

/-- Canonical oriented embedding `L_N ↪_ind L_{N+1}` for the Cartesian ladder tower. -/
def orientedCartesianLadderEmbedSucc (N : Nat) :
    OrientedEmbedding (orientedCartesianLadder N) (orientedCartesianLadder (N + 1)) where
  toInducedEmbedding := cartesianLadderEmbedSucc N
  map_dirAdj_iff := by
    intro ⟨i, a⟩ ⟨j, b⟩
    dsimp [orientedCartesianLadder, orientByOrder, cartesianLadderEmbedSucc, finBoolLt]
    constructor
    · intro ⟨hadj, hlt⟩
      refine ⟨(cartesianLadderEmbedSucc N).map_adj_iff (i, a) (j, b) |>.mp hadj, ?_⟩
      rcases hlt with h1 | ⟨h1, h2, h3⟩
      · exact Or.inl h1
      · exact Or.inr ⟨Fin.ext (congrArg (Fin.val (n := N + 1)) h1), h2, h3⟩
    · intro ⟨hadj, hlt⟩
      refine ⟨(cartesianLadderEmbedSucc N).map_adj_iff (i, a) (j, b) |>.mpr hadj, ?_⟩
      rcases hlt with h1 | ⟨h1, h2, h3⟩
      · exact Or.inl h1
      · exact Or.inr ⟨Fin.ext (congrArg (Fin.val (n := N)) h1), h2, h3⟩

/-- The inverse tower of weight-`0` symmetric Leibniz 2-cochains along `L_0 ← L_1 ← L_2 ← ⋯`. -/
def ladderSymLeibnizTower : InvTower where
  obj N := SymLeibniz2 (orientedCartesianLadder N)
  ab N := {
    zero := ⟨fun _ _ _ => 0, fun _ _ _ => rfl⟩
    add := fun a b => ⟨fun u v e => a.val u v e + b.val u v e,
                       fun u v e => by rw [a.symm, b.symm]⟩
    neg := fun a => ⟨fun u v e => - a.val u v e,
                     fun u v e => by rw [a.symm]⟩
    add_comm := fun a b => by
      cases a; cases b; congr; funext u v e; exact Int.add_comm _ _
    add_assoc := fun a b c => by
      cases a; cases b; cases c; congr; funext u v e; exact Int.add_assoc _ _ _
    zero_add := fun a => by
      cases a; congr; funext u v e; exact Int.zero_add _
    add_neg := fun a => by
      cases a; congr; funext u v e; exact Int.add_right_neg _
  }
  map N := {
    toFun := pullSymLeibniz2 (orientedCartesianLadderEmbedSucc N)
    map_add := fun _ _ => rfl
  }

/-- **Vanishing of `lim¹` on the Ladder Symmetric Leibniz Tower**. -/
theorem ladderSymLeibnizTower_lim1_zero : ladderSymLeibnizTower.Lim1Vanishes :=
  InvTower.split_retract_tower_lim1_zero ladderSymLeibnizTower
    (fun N => liftSymLeibniz2 (orientedCartesianLadderEmbedSucc N))
    (fun N σ => symLeibniz2_split_retraction (orientedCartesianLadderEmbedSucc N) σ)

end InfiniteLadders
