import GraphDeform.WeightNegOne

/-!
# Exact Kernel-Checked Witnesses for Theorems 2 and 3

Zero-dependency Lean 4.36.0 proofs (zero `native_decide`, zero external tactics,
5-kernel replay safe) for every headline exhibit:
1. Concrete prime fields `Z2` (`CharTwo`) and `Z3` (`CharThree`).
2. `P_4 / F_2` (3-entry jump cocycle → `TextbookLieAlgebra Z2`) and `P_4 / char ≠ 2`
   (9-entry cocycle with `Sq = 4 ≠ 0` under `[FieldNotTwo K]`).
3. `K_3 / F_3` (5-entry `jump[0]` → 6-dim perfect `TextbookLieAlgebra Z3`,
   `jump[1] + jump[2]` obstructed, and exact hyperbolic quadric `Sq = 0 ↔ a₁ * a₂ = 0`
   over all 27 elements of `Z3^3`).
4. `K_3` simultaneous 3-torsion + universal `char ≠ 5` Order-3 Massey witness
   (2-entry `φ₁` over arbitrary `CommField K`, `d²φ₂_Z = 3·Sq(φ₁)`, mod-3 dual
   obstruction under `[CharThree K]`, and 3-entry Massey dual + 6-term row identity
   ruling out Order-3 integration under `[FieldNotFive K]`).
5. `G5_m7_23333 (D]w) / F_3`: 12-dim perfect `TextbookLieAlgebra Z3` (52-entry jump).
6. `G6_EhMg / F_2`: leaf-free 14-dim solvable `TextbookLieAlgebra Z2` (7-entry jump).
-/

namespace GraphDeform

universe u

/-! ### 1. Concrete Prime Fields `Z2` and `Z3` -/

/-- The field `F_2` with 2 elements. -/
inductive Z2 where
  | z0
  | z1
  deriving DecidableEq

namespace Z2

def add : Z2 → Z2 → Z2
  | z0, x => x
  | x, z0 => x
  | z1, z1 => z0

def neg : Z2 → Z2 := id

def mul : Z2 → Z2 → Z2
  | z1, z1 => z1
  | _, _ => z0

def inv : Z2 → Z2 := id

instance : Add Z2 := ⟨add⟩
instance : Neg Z2 := ⟨neg⟩
instance : Sub Z2 := ⟨add⟩
instance : Mul Z2 := ⟨mul⟩
instance : Zero Z2 := ⟨z0⟩
instance : One Z2 := ⟨z1⟩

instance : CommField Z2 where
  inv := inv
  add_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  zero_add := by intro a; cases a <;> rfl
  add_zero := by intro a; cases a <;> rfl
  add_comm := by intro a b; cases a <;> cases b <;> rfl
  neg_add_cancel := by intro a; cases a <;> rfl
  sub_eq_add_neg := by intro a b; cases a <;> cases b <;> rfl
  mul_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  one_mul := by intro a; cases a <;> rfl
  mul_one := by intro a; cases a <;> rfl
  mul_comm := by intro a b; cases a <;> cases b <;> rfl
  left_distrib := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  right_distrib := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  one_ne_zero := by intro h; cases h
  mul_inv_cancel := by intro a ha; cases a; exact absurd rfl ha; rfl

instance : CharTwo Z2 where
  two_eq_zero := rfl

end Z2

/-- The field `F_3` with 3 elements. -/
inductive Z3 where
  | z0
  | z1
  | z2
  deriving DecidableEq

namespace Z3

def add : Z3 → Z3 → Z3
  | z0, x => x
  | x, z0 => x
  | z1, z1 => z2
  | z1, z2 => z0
  | z2, z1 => z0
  | z2, z2 => z1

def neg : Z3 → Z3
  | z0 => z0
  | z1 => z2
  | z2 => z1

def sub (a b : Z3) : Z3 := add a (neg b)

def mul : Z3 → Z3 → Z3
  | z0, _ => z0
  | _, z0 => z0
  | z1, x => x
  | x, z1 => x
  | z2, z2 => z1

def inv : Z3 → Z3 := id

instance : Add Z3 := ⟨add⟩
instance : Neg Z3 := ⟨neg⟩
instance : Sub Z3 := ⟨sub⟩
instance : Mul Z3 := ⟨mul⟩
instance : Zero Z3 := ⟨z0⟩
instance : One Z3 := ⟨z1⟩

instance : CommField Z3 where
  inv := inv
  add_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  zero_add := by intro a; cases a <;> rfl
  add_zero := by intro a; cases a <;> rfl
  add_comm := by intro a b; cases a <;> cases b <;> rfl
  neg_add_cancel := by intro a; cases a <;> rfl
  sub_eq_add_neg := by intro a b; cases a <;> cases b <;> rfl
  mul_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  one_mul := by intro a; cases a <;> rfl
  mul_one := by intro a; cases a <;> rfl
  mul_comm := by intro a b; cases a <;> cases b <;> rfl
  left_distrib := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  right_distrib := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  one_ne_zero := by intro h; cases h
  mul_inv_cancel := by intro a ha; cases a; exact absurd rfl ha; rfl; rfl

instance : CharThree Z3 where
  three_eq_zero := rfl

end Z3

/-! ### 2. Pure-Kernel Decidable Reflection Helpers for Finite Graphs -/

section FiniteReflection

def forallFin : {n : Nat} → (Fin n → Bool) → Bool
  | 0, _ => true
  | _ + 1, p => p 0 && forallFin (fun i => p i.succ)

theorem forallFin_sound : {n : Nat} → {p : Fin n → Bool} →
    forallFin p = true → ∀ i : Fin n, p i = true
  | 0, _, _, i => Fin.elim0 i
  | _ + 1, p, h, i => by
    simp only [forallFin, Bool.and_eq_true] at h
    refine Fin.cases h.1 (fun j => forallFin_sound h.2 j) i

def forallList {α : Type _} : List α → (α → Bool) → Bool
  | [], _ => true
  | x :: xs, p => p x && forallList xs p

theorem forallList_sound {α : Type _} : (l : List α) → {p : α → Bool} →
    forallList l p = true → ∀ x, x ∈ l → p x = true
  | [], _, _, _, hmem => by cases hmem
  | y :: ys, p, h, x, hmem => by
    simp only [forallList, Bool.and_eq_true] at h
    cases hmem with
    | head => exact h.1
    | tail _ hm => exact forallList_sound ys h.2 x hm

variable {K : Type u} [CommField K] [DecidableEq K] {n : Nat} (G : SimpleGraph n)

/-- Pure-kernel Boolean checker for `IsWeightNegTwoCocycle G ψ`. -/
def checkCocycleNegTwo (ψ : WeightNegTwoCochain K G) : Bool :=
  (forallFin fun a => forallFin fun b => forallFin fun c => forallFin fun w =>
    decide (signedGamma ψ c a b w + signedGamma ψ a b c w + signedGamma ψ b c a w = 0)) &&
  (forallFin fun a => forallFin fun b =>
    forallList G.allEdgesList fun e => forallList G.allEdgesList fun e' =>
      decide (signedEta ψ a b e e' = brVGamma ψ a b e e' - brVGamma ψ b a e e'))

theorem checkCocycleNegTwo_sound (ψ : WeightNegTwoCochain K G)
    (h : checkCocycleNegTwo G ψ = true) :
    IsWeightNegTwoCocycle G ψ := by
  simp only [checkCocycleNegTwo, Bool.and_eq_true] at h
  constructor
  · intro a b c w
    exact of_decide_eq_true (forallFin_sound (forallFin_sound (forallFin_sound (forallFin_sound h.1 a) b) c) w)
  · intro a b e e'
    exact of_decide_eq_true
      (forallList_sound G.allEdgesList
        (forallList_sound G.allEdgesList
          (forallFin_sound (forallFin_sound h.2 a) b) e (G.mem_allEdgesList e))
        e' (G.mem_allEdgesList e'))

/-- Pure-kernel Boolean checker for `Sq_VEE(ψ) = 0` (which suffices for full `SqNegTwoZero`
    via `step1_vRep_reduction`!). -/
def checkSqVEE (ψ : WeightNegTwoCochain K G) : Bool :=
  forallFin fun a => forallFin fun w =>
    forallList G.allEdgesList fun e₁ => forallList G.allEdgesList fun e₂ =>
      decide (
        finSum (fun u => ψ.gamma a e₁ u * ψ.gamma u e₂ w) -
        finSum (fun u => ψ.gamma a e₂ u * ψ.gamma u e₁ w) -
        edgeSum G (fun em => ψ.eta e₁ e₂ em * ψ.gamma a em w) = 0)

theorem checkSqVEE_sound (ψ : WeightNegTwoCochain K G)
    (hcoc : IsWeightNegTwoCocycle G ψ) (h : checkSqVEE G ψ = true) :
    SqNegTwoZero G ψ := by
  apply step1_vRep_reduction ψ hcoc
  intro a w e₁ e₂
  exact of_decide_eq_true
    (forallList_sound G.allEdgesList
      (forallList_sound G.allEdgesList
        (forallFin_sound (forallFin_sound h a) w) e₁ (G.mem_allEdgesList e₁))
      e₂ (G.mem_allEdgesList e₂))

end FiniteReflection

/-! ### 3. Exhibit 1: `P_4 / F_2` (Linearly Integrable Jump) and `P_4 / char ≠ 2` (`Sq = 4 ≠ 0`) -/

def P4Graph : SimpleGraph 4 where
  adj u v :=
    match u.val, v.val with
    | 0, 1 | 1, 0 | 1, 2 | 2, 1 | 2, 3 | 3, 2 => true
    | _, _ => false
  symm := by decide
  loopless := by decide

/-- Map canonical edge of `P4Graph` to its index `0..2` (`0:(0,1), 1:(1,2), 2:(2,3)`). -/
def p4EdgeIdx (e : P4Graph.Edge) : Nat :=
  match e.val.1.val, e.val.2.val with
  | 0, 1 => 0 | 1, 2 => 1 | 2, 3 => 2
  | _, _ => 3

/-- Minimal 3-entry `F_2` modular jump cocycle on `P_4`:
    `γ(v_0, e_{12}) = v_0`, `γ(v_2, e_{01}) = v_0`, `η(e_{01}, e_{12}) = e_{01}`. -/
def p4JumpF2 : WeightNegTwoCochain Z2 P4Graph where
  gamma b e w :=
    match b.val, p4EdgeIdx e, w.val with
    | 0, 1, 0 => Z2.z1 | 2, 0, 0 => Z2.z1
    | _, _, _ => Z2.z0
  eta e₁ e₂ e' :=
    let i := p4EdgeIdx e₁
    let j := p4EdgeIdx e₂
    let k := p4EdgeIdx e'
    let raw (a b c : Nat) : Z2 :=
      match a, b, c with
      | 0, 1, 0 => Z2.z1
      | _, _, _ => Z2.z0
    if i < j then raw i j k
    else if j < i then raw j i k
    else Z2.z0
  eta_self := by
    intro e e'
    have hlt : ¬ (p4EdgeIdx e < p4EdgeIdx e) := Nat.lt_irrefl _
    simp [hlt]; rfl
  eta_antisymm := by
    intro e₁ e₂ e'
    by_cases h1 : p4EdgeIdx e₁ < p4EdgeIdx e₂
    · have h2 : ¬ (p4EdgeIdx e₂ < p4EdgeIdx e₁) := Nat.lt_asymm h1
      simp [h1, h2]; rfl
    · by_cases h2 : p4EdgeIdx e₂ < p4EdgeIdx e₁
      · simp [h1, h2]; rfl
      · simp [h1, h2]; rfl

theorem p4JumpF2_isCocycle : IsWeightNegTwoCocycle P4Graph p4JumpF2 :=
  checkCocycleNegTwo_sound P4Graph p4JumpF2 (by decide)

theorem p4JumpF2_sqZero : SqNegTwoZero P4Graph p4JumpF2 :=
  checkSqVEE_sound P4Graph p4JumpF2 p4JumpF2_isCocycle (by decide)

/-- Genuine `TextbookLieAlgebra Z2` structure on `n_{P_4}(F_2)` deformed by the non-liftable
    characteristic-2 modular jump `p4JumpF2`. -/
def p4JumpF2_textbookLie : TextbookLieAlgebra Z2 (GraphLieElem Z2 P4Graph) :=
  deformed_isTextbookLie p4JumpF2 p4JumpF2_isCocycle p4JumpF2_sqZero

/-- The 9-entry weight-(-2) cocycle on `P_4` over ANY commutative field `K`,
    whose Gerstenhaber square has single nonzero entry `(v_1, e_{01}, e_{12}) ↦ 4 v_0`,
    proving obstruction in every characteristic `≠ 2` and collapse in characteristic `2`. -/
def p4Char0Obs {K : Type u} [CommField K] : WeightNegTwoCochain K P4Graph where
  gamma b e w :=
    match b.val, e.val.1.val, e.val.2.val, w.val with
    | 0, 1, 2, 0 => 1
    | 1, 0, 1, 0 => 1
    | 1, 1, 2, 1 => -((1 : K) + 1)
    | 1, 2, 3, 3 => 1
    | 2, 0, 1, 0 => -1
    | 2, 1, 2, 2 => (1 : K) + 1
    | 3, 1, 2, 3 => -1
    | _, _, _, _ => 0
  eta e₁ e₂ e' :=
    match e₁.val.1.val, e₁.val.2.val, e₂.val.1.val, e₂.val.2.val, e'.val.1.val, e'.val.2.val with
    | 0, 1, 1, 2, 0, 1 => -1
    | 1, 2, 0, 1, 0, 1 => 1
    | 1, 2, 2, 3, 2, 3 => -1
    | 2, 3, 1, 2, 2, 3 => 1
    | _, _, _, _, _, _ => 0
  eta_self := by
    intro e e'
    rcases e with ⟨⟨a, b⟩, hab, ha⟩
    match a, b, hab, ha with
    | ⟨0, _⟩, ⟨1, _⟩, _, _ | ⟨1, _⟩, ⟨2, _⟩, _, _ | ⟨2, _⟩, ⟨3, _⟩, _, _ => rfl
    | ⟨0, _⟩, ⟨0, _⟩, h, _ | ⟨1, _⟩, ⟨0, _⟩, h, _ | ⟨1, _⟩, ⟨1, _⟩, h, _
    | ⟨2, _⟩, ⟨0, _⟩, h, _ | ⟨2, _⟩, ⟨1, _⟩, h, _ | ⟨2, _⟩, ⟨2, _⟩, h, _
    | ⟨3, _⟩, ⟨0, _⟩, h, _ | ⟨3, _⟩, ⟨1, _⟩, h, _ | ⟨3, _⟩, ⟨2, _⟩, h, _ | ⟨3, _⟩, ⟨3, _⟩, h, _ => simp at h
    | ⟨0, _⟩, ⟨2, _⟩, _, h | ⟨0, _⟩, ⟨3, _⟩, _, h | ⟨1, _⟩, ⟨3, _⟩, _, h => cases h
  eta_antisymm := by
    intro e₁ e₂ e'
    rcases e₁ with ⟨⟨a₁, b₁⟩, h1, ha1⟩
    rcases e₂ with ⟨⟨a₂, b₂⟩, h2, ha2⟩
    rcases e' with ⟨⟨a₃, b₃⟩, h3, ha3⟩
    have hE : ∀ (x y : Fin 4), x.val < y.val → P4Graph.adj x y = true →
        (x.val = 0 ∧ y.val = 1) ∨ (x.val = 1 ∧ y.val = 2) ∨ (x.val = 2 ∧ y.val = 3) := by
      intro x y hlt ha
      match x, y, hlt, ha with
      | ⟨0, _⟩, ⟨1, _⟩, _, _ => exact Or.inl ⟨rfl, rfl⟩
      | ⟨1, _⟩, ⟨2, _⟩, _, _ => exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      | ⟨2, _⟩, ⟨3, _⟩, _, _ => exact Or.inr (Or.inr ⟨rfl, rfl⟩)
      | ⟨0, _⟩, ⟨0, _⟩, h, _ | ⟨1, _⟩, ⟨0, _⟩, h, _ | ⟨1, _⟩, ⟨1, _⟩, h, _
      | ⟨2, _⟩, ⟨0, _⟩, h, _ | ⟨2, _⟩, ⟨1, _⟩, h, _ | ⟨2, _⟩, ⟨2, _⟩, h, _
      | ⟨3, _⟩, ⟨0, _⟩, h, _ | ⟨3, _⟩, ⟨1, _⟩, h, _ | ⟨3, _⟩, ⟨2, _⟩, h, _ | ⟨3, _⟩, ⟨3, _⟩, h, _ => simp at h
      | ⟨0, _⟩, ⟨2, _⟩, _, h | ⟨0, _⟩, ⟨3, _⟩, _, h | ⟨1, _⟩, ⟨3, _⟩, _, h => cases h
    rcases hE a₁ b₁ h1 ha1 with ⟨p1, q1⟩ | ⟨p1, q1⟩ | ⟨p1, q1⟩ <;>
    rcases hE a₂ b₂ h2 ha2 with ⟨p2, q2⟩ | ⟨p2, q2⟩ | ⟨p2, q2⟩ <;>
    rcases hE a₃ b₃ h3 ha3 with ⟨p3, q3⟩ | ⟨p3, q3⟩ | ⟨p3, q3⟩ <;>
    simp [p1, q1, p2, q2, p3, q3, CommField.neg_zero, CommField.neg_neg]

/-- On `P_4`, `p4Char0Obs` has `Sq_VEE(v_1, e_{01}, e_{12})_{v_0} = 4 = (1 + 1) * (1 + 1)`,
    so `p4Char0Obs` is obstructed over EVERY field of characteristic `≠ 2`. -/
theorem p4Char0Obs_obstructed_not_two {K : Type u} [FieldNotTwo K] :
    ¬ SqNegTwoZero P4Graph (p4Char0Obs (K := K)) := by
  intro hsq
  let v1 : Fin 4 := ⟨1, by decide⟩
  let v0 : Fin 4 := ⟨0, by decide⟩
  let e01 : P4Graph.Edge := ⟨(⟨0, by decide⟩, ⟨1, by decide⟩), by decide⟩
  let e12 : P4Graph.Edge := ⟨(⟨1, by decide⟩, ⟨2, by decide⟩), by decide⟩
  have h := hsq.sq_vee v1 v0 e01 e12
  -- Evaluate the 3 sums explicitly:
  -- finSum 1: u=0 gives 1*1=1, others 0 -> 1
  -- finSum 2: u=1 gives -2*1=-2, others 0 -> -2
  -- edgeSum: em=e01 gives -1*1=-1, others 0 -> -1
  -- Total: 1 - (-2) - (-1) = 1 + 2 + 1 = (1 + 1) * (1 + 1) = 4!
  have hs1 : finSum (fun u : Fin 4 => (p4Char0Obs (K := K)).gamma v1 e01 u * (p4Char0Obs (K := K)).gamma u e12 v0) = 1 := by
    simp [finSum, p4Char0Obs, v1, v0, e01, e12, CommField.one_mul, CommField.mul_zero, CommField.add_zero]
  have hs2 : finSum (fun u : Fin 4 => (p4Char0Obs (K := K)).gamma v1 e12 u * (p4Char0Obs (K := K)).gamma u e01 v0) = -((1 : K) + 1) := by
    simp [finSum, p4Char0Obs, v1, v0, e01, e12, CommField.mul_one, CommField.zero_mul,
          CommField.mul_zero, CommField.zero_add, CommField.add_zero]
  have hP4_edges : P4Graph.allEdgesList =
      [⟨(⟨0, by decide⟩, ⟨1, by decide⟩), by decide⟩,
       ⟨(⟨1, by decide⟩, ⟨2, by decide⟩), by decide⟩,
       ⟨(⟨2, by decide⟩, ⟨3, by decide⟩), by decide⟩] := by decide
  have hs3 : edgeSum P4Graph (fun em => (p4Char0Obs (K := K)).eta e01 e12 em * (p4Char0Obs (K := K)).gamma v1 em v0) = -1 := by
    unfold edgeSum
    rw [hP4_edges]
    simp [listSum, p4Char0Obs, v1, v0, e01, e12, CommField.mul_one, CommField.zero_mul,
          CommField.add_zero]
  rw [hs1, hs2, hs3] at h
  have h4 : (1 : K) - -((1 : K) + 1) - -1 = ((1 : K) + 1) * ((1 : K) + 1) := by
    rw [CommField.sub_eq_add_neg, CommField.sub_eq_add_neg, CommField.neg_neg, CommField.neg_neg]
    calc (1 : K) + (1 + 1) + 1
        = ((1 : K) + 1) + ((1 : K) + 1) := by
          rw [CommField.add_assoc (1 : K) (1 + 1) 1, CommField.add_comm ((1 : K) + 1) 1,
              ← CommField.add_assoc]
      _ = ((1 : K) + 1) * 1 + ((1 : K) + 1) * 1 := by rw [CommField.mul_one]
      _ = ((1 : K) + 1) * ((1 : K) + 1) := (CommField.left_distrib _ _ _).symm
  rw [h4] at h
  exact CommField.mul_ne_zero FieldNotTwo.two_ne_zero FieldNotTwo.two_ne_zero h

/-! ### 4. Exhibit 2: `K_3 / F_3` Hyperbolic Quadric `a₁ * a₂ = 0` and Perfect `sl_2(F_3) ⋉ Z_0(1)` -/

def K3Graph : SimpleGraph 3 where
  adj u v := u != v
  symm := by decide
  loopless := by decide

/-- Map canonical edge of `K3Graph` to its index `0..2` (`0:(0,1), 1:(0,2), 2:(1,2)`). -/
def k3EdgeIdx (e : K3Graph.Edge) : Nat :=
  match e.val.1.val, e.val.2.val with
  | 0, 1 => 0 | 0, 2 => 1 | 1, 2 => 2
  | _, _ => 3

/-- Linear combination `a₀ j₀ + a₁ j₁ + a₂ j₂` of the 3 pure-jump weight-(-2) cocycles on `K_3 / F_3`. -/
def k3JumpCombo (a₀ a₁ a₂ : Z3) : WeightNegTwoCochain Z3 K3Graph where
  gamma b e w :=
    (match b.val, k3EdgeIdx e, w.val with
     | 0, 1, 0 => a₀ * Z3.z2 | 1, 1, 1 => a₀ * Z3.z2
     | 2, 0, 1 => a₀ * Z3.z2 | 2, 1, 2 => a₀
     | _, _, _ => Z3.z0) +
    (match b.val, k3EdgeIdx e, w.val with
     | 0, 0, 0 => a₁ | 1, 0, 1 => a₁ * Z3.z2
     | 1, 1, 2 => a₁ | 2, 0, 2 => a₁
     | _, _, _ => Z3.z0) +
    (match b.val, k3EdgeIdx e, w.val with
     | 0, 2, 0 => a₂ * Z3.z2 | 1, 2, 1 => a₂ * Z3.z2
     | 2, 0, 0 => a₂ | 2, 2, 2 => a₂
     | _, _, _ => Z3.z0)
  eta e₁ e₂ e' :=
    let i := k3EdgeIdx e₁
    let j := k3EdgeIdx e₂
    let k := k3EdgeIdx e'
    let raw (a b c : Nat) : Z3 :=
      (match a, b, c with | 0, 1, 0 => a₀ | _, _, _ => Z3.z0) +
      (match a, b, c with | 0, 1, 1 => a₁ | _, _, _ => Z3.z0) +
      (match a, b, c with | 0, 2, 0 => a₂ | _, _, _ => Z3.z0)
    if i < j then raw i j k
    else if j < i then -(raw j i k)
    else Z3.z0
  eta_self := by
    intro e e'
    have hlt : ¬ (k3EdgeIdx e < k3EdgeIdx e) := Nat.lt_irrefl _
    simp [hlt]; rfl
  eta_antisymm := by
    intro e₁ e₂ e'
    by_cases h1 : k3EdgeIdx e₁ < k3EdgeIdx e₂
    · have h2 : ¬ (k3EdgeIdx e₂ < k3EdgeIdx e₁) := Nat.lt_asymm h1
      simp [h1, h2]
    · by_cases h2 : k3EdgeIdx e₂ < k3EdgeIdx e₁
      · simp [h1, h2, CommField.neg_neg]
      · simp [h1, h2]; rfl

theorem k3JumpCombo_isCocycle (a₀ a₁ a₂ : Z3) :
    IsWeightNegTwoCocycle K3Graph (k3JumpCombo a₀ a₁ a₂) := by
  have hall : ∀ x y z : Z3, checkCocycleNegTwo K3Graph (k3JumpCombo x y z) = true := by
    intro x y z; cases x <;> cases y <;> cases z <;> decide
  exact checkCocycleNegTwo_sound K3Graph (k3JumpCombo a₀ a₁ a₂) (hall a₀ a₁ a₂)

/-- Exact hyperbolic quadric on the 3-dimensional pure-jump space `J(K_3, F_3)`:
    `Sq(a₀ j₀ + a₁ j₁ + a₂ j₂) = 0 ↔ a₁ * a₂ = 0` (two planes meeting in the line `a₁ = a₂ = 0`). -/
theorem k3JumpCombo_quadric_iff (a₀ a₁ a₂ : Z3) :
    SqNegTwoZero K3Graph (k3JumpCombo a₀ a₁ a₂) ↔ a₁ * a₂ = Z3.z0 := by
  constructor
  · intro hsq
    let v0 : Fin 3 := ⟨0, by decide⟩
    let e01 : K3Graph.Edge := ⟨(⟨0, by decide⟩, ⟨1, by decide⟩), by decide⟩
    let e12 : K3Graph.Edge := ⟨(⟨1, by decide⟩, ⟨2, by decide⟩), by decide⟩
    have hv := hsq.sq_vee v0 v0 e01 e12
    revert hv
    cases a₀ <;> cases a₁ <;> cases a₂ <;> decide
  · intro hzero
    apply checkSqVEE_sound K3Graph (k3JumpCombo a₀ a₁ a₂) (k3JumpCombo_isCocycle a₀ a₁ a₂)
    cases a₀ <;> cases a₁ <;> cases a₂ <;> first | decide | cases hzero

/-- Integrable 6-dimensional perfect `TextbookLieAlgebra Z3` on `K_3 / F_3` (`sl_2(F_3) ⋉ Z_0(1)`). -/
def k3Jump0_textbookLie : TextbookLieAlgebra Z3 (GraphLieElem Z3 K3Graph) :=
  deformed_isTextbookLie (k3JumpCombo Z3.z1 Z3.z0 Z3.z0)
    (k3JumpCombo_isCocycle Z3.z1 Z3.z0 Z3.z0)
    ((k3JumpCombo_quadric_iff Z3.z1 Z3.z0 Z3.z0).mpr rfl)

/-- Every basis element of `k3Jump0_textbookLie` is a single bracket in `[g, g]` (perfectness!). -/
theorem k3Jump0_perfect :
    let A := k3Jump0_textbookLie
    let v0 : GraphLieElem Z3 K3Graph := GraphLieElem.vBasis ⟨0, by decide⟩
    let v1 : GraphLieElem Z3 K3Graph := GraphLieElem.vBasis ⟨1, by decide⟩
    let v2 : GraphLieElem Z3 K3Graph := GraphLieElem.vBasis ⟨2, by decide⟩
    let e01 : GraphLieElem Z3 K3Graph := GraphLieElem.eBasis ⟨(⟨0, by decide⟩, ⟨1, by decide⟩), by decide⟩
    let e02 : GraphLieElem Z3 K3Graph := GraphLieElem.eBasis ⟨(⟨0, by decide⟩, ⟨2, by decide⟩), by decide⟩
    let e12 : GraphLieElem Z3 K3Graph := GraphLieElem.eBasis ⟨(⟨1, by decide⟩, ⟨2, by decide⟩), by decide⟩
    A.smul Z3.z2 (A.bracket v0 e02) = v0 ∧
    A.smul Z3.z2 (A.bracket v1 e02) = v1 ∧
    A.bracket v2 e02 = v2 ∧
    A.bracket v0 v1 = e01 ∧
    A.bracket v0 v2 = e02 ∧
    A.bracket v1 v2 = e12 := by
  have heq : ∀ x y : GraphLieElem Z3 K3Graph,
      (forallFin fun i => decide (x.vPart i = y.vPart i)) = true →
      (forallList K3Graph.allEdgesList fun e => decide (x.ePart e = y.ePart e)) = true →
      x = y := by
    intro x y hv he
    ext i
    · exact of_decide_eq_true (forallFin_sound hv i)
    · exact of_decide_eq_true (forallList_sound K3Graph.allEdgesList he i (K3Graph.mem_allEdgesList i))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact heq _ _ (by decide) (by decide)

/-- Explicit Levi splitting of `k3Jump0_textbookLie` (`K_3 / F_3`):
    `h = e_02`, `e = v_2`, `f = 2 v_0` satisfy `[h, e] = 2 e`, `[h, f] = f`, `[e, f] = h`
    (isomorphic to `sl_2(F_3)`), while `ker(κ) = span{v_1, e_01, e_12}` is an abelian ideal. -/
theorem k3Jump0_levi_split :
    let A := k3Jump0_textbookLie
    let v0 : GraphLieElem Z3 K3Graph := GraphLieElem.vBasis ⟨0, by decide⟩
    let v1 : GraphLieElem Z3 K3Graph := GraphLieElem.vBasis ⟨1, by decide⟩
    let v2 : GraphLieElem Z3 K3Graph := GraphLieElem.vBasis ⟨2, by decide⟩
    let e01 : GraphLieElem Z3 K3Graph := GraphLieElem.eBasis ⟨(⟨0, by decide⟩, ⟨1, by decide⟩), by decide⟩
    let e02 : GraphLieElem Z3 K3Graph := GraphLieElem.eBasis ⟨(⟨0, by decide⟩, ⟨2, by decide⟩), by decide⟩
    let e12 : GraphLieElem Z3 K3Graph := GraphLieElem.eBasis ⟨(⟨1, by decide⟩, ⟨2, by decide⟩), by decide⟩
    let h := e02
    let e := v2
    let f := A.smul Z3.z2 v0
    A.bracket h e = A.smul Z3.z2 e ∧
    A.bracket h f = f ∧
    A.bracket e f = h ∧
    A.bracket v1 e01 = A.zero ∧
    A.bracket v1 e12 = A.zero ∧
    A.bracket e01 e12 = A.zero := by
  have heq : ∀ x y : GraphLieElem Z3 K3Graph,
      (forallFin fun i => decide (x.vPart i = y.vPart i)) = true →
      (forallList K3Graph.allEdgesList fun e => decide (x.ePart e = y.ePart e)) = true →
      x = y := by
    intro x y hv he
    ext i
    · exact of_decide_eq_true (forallFin_sound hv i)
    · exact of_decide_eq_true (forallList_sound K3Graph.allEdgesList he i (K3Graph.mem_allEdgesList i))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact heq _ _ (by decide) (by decide)

/-! ### 5. Exhibit 3: `K_3` Simultaneous 3-Torsion Primary + `char ≠ 5` Order-3 Massey Witness -/

/-- Minimal 2-entry weight-(-1) cocycle on `K_3` over ANY field `K`:
    `α(v_0, v_1) = v_2`, `β(v_2, e_{02}) = e_{01}`. -/
def k3Phi1 {K : Type u} [CommField K] : WeightNegOneCochain K K3Graph where
  alpha a b w :=
    if a.val = 0 ∧ b.val = 1 ∧ w.val = 2 then 1
    else if a.val = 1 ∧ b.val = 0 ∧ w.val = 2 then -1
    else 0
  alpha_self := by
    intro a w; match a with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => simp
  alpha_antisymm := by
    intro a b w
    match a, b, w with
    | ⟨0, _⟩, ⟨1, _⟩, ⟨2, _⟩ => simp
    | ⟨1, _⟩, ⟨0, _⟩, ⟨2, _⟩ => simp [CommField.neg_neg]
    | ⟨0, _⟩, ⟨0, _⟩, _ | ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩, _
    | ⟨1, _⟩, ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨1, _⟩, _ | ⟨1, _⟩, ⟨2, _⟩, _
    | ⟨2, _⟩, ⟨0, _⟩, _ | ⟨2, _⟩, ⟨1, _⟩, _ | ⟨2, _⟩, ⟨2, _⟩, _ => simp [CommField.neg_zero]
  beta a e e' :=
    if a.val = 2 ∧ e.val.1.val = 0 ∧ e.val.2.val = 2 ∧ e'.val.1.val = 0 ∧ e'.val.2.val = 1
    then 1 else 0

theorem k3Phi1_isCocycle {K : Type u} [CommField K] :
    IsWeightNegOneCocycle K3Graph (k3Phi1 (K := K)) := by
  intro a b c e'
  have he' : e' = ⟨(⟨0, by decide⟩, ⟨1, by decide⟩), by decide⟩ ∨
             e' = ⟨(⟨0, by decide⟩, ⟨2, by decide⟩), by decide⟩ ∨
             e' = ⟨(⟨1, by decide⟩, ⟨2, by decide⟩), by decide⟩ := by
    rcases e' with ⟨⟨u, v⟩, huv, _⟩
    match u, v, huv with
    | ⟨0, _⟩, ⟨1, _⟩, _ => exact Or.inl rfl
    | ⟨0, _⟩, ⟨2, _⟩, _ => exact Or.inr (Or.inl rfl)
    | ⟨1, _⟩, ⟨2, _⟩, _ => exact Or.inr (Or.inr rfl)
    | ⟨0, _⟩, ⟨0, _⟩, h | ⟨1, _⟩, ⟨0, _⟩, h | ⟨1, _⟩, ⟨1, _⟩, h
    | ⟨2, _⟩, ⟨0, _⟩, h | ⟨2, _⟩, ⟨1, _⟩, h | ⟨2, _⟩, ⟨2, _⟩, h => simp at h
  rcases he' with rfl | rfl | rfl <;>
    match a, b, c with
    | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨0, _⟩, ⟨2, _⟩
    | ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨1, _⟩, ⟨2, _⟩
    | ⟨0, _⟩, ⟨2, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨2, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩, ⟨2, _⟩
    | ⟨1, _⟩, ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨0, _⟩, ⟨2, _⟩
    | ⟨1, _⟩, ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨1, _⟩, ⟨2, _⟩
    | ⟨1, _⟩, ⟨2, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨2, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩, ⟨2, _⟩
    | ⟨2, _⟩, ⟨0, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨0, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨0, _⟩, ⟨2, _⟩
    | ⟨2, _⟩, ⟨1, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨1, _⟩, ⟨2, _⟩
    | ⟨2, _⟩, ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩, ⟨2, _⟩ =>
      simp [brVAlpha, signedBeta, k3Phi1, K3Graph,
            CommField.zero_add, CommField.add_zero, CommField.sub_zero,
            CommField.sub_self, CommField.neg_zero,
            CommField.add_neg_cancel, CommField.neg_add_cancel]

/-- The 5-entry integral primitive `φ₂_Z` on `K_3` satisfying `d²_{-2}(φ₂_Z) = 3 · Sq(φ₁)`
    over EVERY commutative field `K` (hence `Sq(φ₁)` becomes a coboundary whenever `char K ≠ 3`). -/
def k3Phi2Z {K : Type u} [CommField K] : WeightNegTwoCochain K K3Graph where
  gamma b e w :=
    match b.val, e.val.1.val, e.val.2.val, w.val with
    | 0, 0, 2, 0 => 1
    | 1, 0, 2, 1 => 1
    | 2, 0, 1, 1 => 1
    | 2, 0, 2, 2 => -1
    | _, _, _, _ => 0
  eta e₁ e₂ e' :=
    match e₁.val.1.val, e₁.val.2.val, e₂.val.1.val, e₂.val.2.val, e'.val.1.val, e'.val.2.val with
    | 0, 1, 0, 2, 0, 1 => -1
    | 0, 2, 0, 1, 0, 1 => 1
    | _, _, _, _, _, _ => 0
  eta_self := by
    intro e e'
    rcases e with ⟨⟨x, y⟩, hxy, _⟩
    match x, y, hxy with
    | ⟨0, _⟩, ⟨1, _⟩, _ | ⟨0, _⟩, ⟨2, _⟩, _ | ⟨1, _⟩, ⟨2, _⟩, _ => rfl
    | ⟨0, _⟩, ⟨0, _⟩, h | ⟨1, _⟩, ⟨0, _⟩, h | ⟨1, _⟩, ⟨1, _⟩, h
    | ⟨2, _⟩, ⟨0, _⟩, h | ⟨2, _⟩, ⟨1, _⟩, h | ⟨2, _⟩, ⟨2, _⟩, h => simp at h
  eta_antisymm := by
    intro e₁ e₂ e'
    rcases e₁ with ⟨⟨x₁, y₁⟩, h1, _⟩
    rcases e₂ with ⟨⟨x₂, y₂⟩, h2, _⟩
    rcases e' with ⟨⟨x₃, y₃⟩, h3, _⟩
    have hE : ∀ (x y : Fin 3), x.val < y.val →
        (x.val = 0 ∧ y.val = 1) ∨ (x.val = 0 ∧ y.val = 2) ∨ (x.val = 1 ∧ y.val = 2) := by
      intro x y hlt
      match x, y, hlt with
      | ⟨0, _⟩, ⟨1, _⟩, _ => exact Or.inl ⟨rfl, rfl⟩
      | ⟨0, _⟩, ⟨2, _⟩, _ => exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      | ⟨1, _⟩, ⟨2, _⟩, _ => exact Or.inr (Or.inr ⟨rfl, rfl⟩)
      | ⟨0, _⟩, ⟨0, _⟩, h | ⟨1, _⟩, ⟨0, _⟩, h | ⟨1, _⟩, ⟨1, _⟩, h
      | ⟨2, _⟩, ⟨0, _⟩, h | ⟨2, _⟩, ⟨1, _⟩, h | ⟨2, _⟩, ⟨2, _⟩, h => simp at h
    rcases hE x₁ y₁ h1 with ⟨p1, q1⟩ | ⟨p1, q1⟩ | ⟨p1, q1⟩ <;>
    rcases hE x₂ y₂ h2 with ⟨p2, q2⟩ | ⟨p2, q2⟩ | ⟨p2, q2⟩ <;>
    rcases hE x₃ y₃ h3 with ⟨p3, q3⟩ | ⟨p3, q3⟩ | ⟨p3, q3⟩ <;>
    simp [p1, q1, p2, q2, p3, q3, CommField.neg_zero, CommField.neg_neg]

private theorem k3_adj_eq (u v : Fin 3) : K3Graph.adj u v = (u != v) := rfl

private theorem k3_fin3_cases (x : Fin 3) :
    x = ⟨0, by decide⟩ ∨ x = ⟨1, by decide⟩ ∨ x = ⟨2, by decide⟩ := by
  match x with
  | ⟨0, _⟩ => exact Or.inl rfl
  | ⟨1, _⟩ => exact Or.inr (Or.inl rfl)
  | ⟨2, _⟩ => exact Or.inr (Or.inr rfl)

private theorem k3_edge_cases (e : K3Graph.Edge) :
    e = ⟨(⟨0, by decide⟩, ⟨1, by decide⟩), by decide⟩ ∨
    e = ⟨(⟨0, by decide⟩, ⟨2, by decide⟩), by decide⟩ ∨
    e = ⟨(⟨1, by decide⟩, ⟨2, by decide⟩), by decide⟩ := by
  rcases e with ⟨⟨u, v⟩, huv, _⟩
  match u, v, huv with
  | ⟨0, _⟩, ⟨1, _⟩, _ => exact Or.inl rfl
  | ⟨0, _⟩, ⟨2, _⟩, _ => exact Or.inr (Or.inl rfl)
  | ⟨1, _⟩, ⟨2, _⟩, _ => exact Or.inr (Or.inr rfl)
  | ⟨0, _⟩, ⟨0, _⟩, h | ⟨1, _⟩, ⟨0, _⟩, h | ⟨1, _⟩, ⟨1, _⟩, h
  | ⟨2, _⟩, ⟨0, _⟩, h | ⟨2, _⟩, ⟨1, _⟩, h | ⟨2, _⟩, ⟨2, _⟩, h => simp at h

private theorem k3Phi1_torsion_lift_vvv {K : Type u} [CommField K] (a b c w : Fin 3) :
    (d2NegTwo K3Graph (k3Phi2Z (K := K))).vvv a b c w =
    ((1 : K) + 1 + 1) * (sqNegOne K3Graph (k3Phi1 (K := K))).vvv a b c w := by
  have hsq0 : (sqNegOne K3Graph (k3Phi1 (K := K))).vvv a b c w = 0 := by
    dsimp only [sqNegOne]
    have hterm : ∀ x y z : Fin 3,
        finSum (fun u : Fin 3 => (k3Phi1 (K := K)).alpha x y u * (k3Phi1 (K := K)).alpha u z w) = 0 := by
      intro x y z
      apply finSum_eq_zero
      intro u
      rcases k3_fin3_cases u with rfl | rfl | rfl
      · have : (k3Phi1 (K := K)).alpha x y ⟨0, by decide⟩ = 0 := by simp [k3Phi1]
        rw [this, CommField.zero_mul]
      · have : (k3Phi1 (K := K)).alpha x y ⟨1, by decide⟩ = 0 := by simp [k3Phi1]
        rw [this, CommField.zero_mul]
      · have : (k3Phi1 (K := K)).alpha ⟨2, by decide⟩ z w = 0 := by simp [k3Phi1]
        rw [this, CommField.mul_zero]
    rw [hterm a b c, hterm b c a, hterm c a b, CommField.zero_add, CommField.zero_add]
  rw [hsq0, CommField.mul_zero]
  rcases k3_fin3_cases a with rfl | rfl | rfl <;>
  rcases k3_fin3_cases b with rfl | rfl | rfl <;>
  rcases k3_fin3_cases c with rfl | rfl | rfl <;>
    first
    | (simp [d2NegTwo, signedGamma, k3_adj_eq,
             CommField.zero_add, CommField.add_zero, CommField.add_neg_cancel, CommField.neg_add_cancel]; done)
    | (rcases k3_fin3_cases w with rfl | rfl | rfl <;>
       simp [d2NegTwo, signedGamma, k3Phi2Z, k3_adj_eq,
             CommField.zero_add, CommField.add_zero, CommField.neg_zero,
             CommField.add_neg_cancel, CommField.neg_add_cancel])

private theorem k3Phi1_torsion_lift_vve {K : Type u} [CommField K] (a b : Fin 3) (e e' : K3Graph.Edge) :
    (d2NegTwo K3Graph (k3Phi2Z (K := K))).vve a b e e' =
    ((1 : K) + 1 + 1) * (sqNegOne K3Graph (k3Phi1 (K := K))).vve a b e e' := by
  have hK3_edges : K3Graph.allEdgesList =
      [⟨(⟨0, by decide⟩, ⟨1, by decide⟩), by decide⟩,
       ⟨(⟨0, by decide⟩, ⟨2, by decide⟩), by decide⟩,
       ⟨(⟨1, by decide⟩, ⟨2, by decide⟩), by decide⟩] := by decide
  have hneg3 : (-(1 : K)) + -(1 : K) + -(1 : K) = ((1 : K) + 1 + 1) * -(1 : K) := by
    rw [CommField.mul_neg, CommField.mul_one, CommField.neg_add, CommField.neg_add]
  rcases k3_edge_cases e with rfl | rfl | rfl <;>
  rcases k3_edge_cases e' with rfl | rfl | rfl <;>
  rcases k3_fin3_cases a with rfl | rfl | rfl <;>
  rcases k3_fin3_cases b with rfl | rfl | rfl <;>
    (dsimp only [d2NegTwo, sqNegOne]; unfold edgeSum; rw [hK3_edges];
     simp [brVGamma, signedEta, k3Phi2Z, k3Phi1, k3_adj_eq, finSum, listSum, hneg3,
           CommField.zero_add, CommField.add_zero, CommField.mul_zero,
           CommField.mul_one, CommField.neg_zero, CommField.neg_neg,
           CommField.add_neg_cancel, CommField.neg_add_cancel, CommField.sub_eq_add_neg])

/-- Exact 3-torsion primary lift identity `d²_{-2}(φ₂_Z) = 3 · Sq(φ₁)` on `K_3` over EVERY field `K`. -/
theorem k3Phi1_torsion_lift {K : Type u} [CommField K] :
    let three : K := (1 : K) + 1 + 1
    (∀ a b c w, (d2NegTwo K3Graph (k3Phi2Z (K := K))).vvv a b c w =
      three * (sqNegOne K3Graph (k3Phi1 (K := K))).vvv a b c w) ∧
    (∀ a b e e', (d2NegTwo K3Graph (k3Phi2Z (K := K))).vve a b e e' =
      three * (sqNegOne K3Graph (k3Phi1 (K := K))).vve a b e e') :=
  ⟨k3Phi1_torsion_lift_vvv, k3Phi1_torsion_lift_vve⟩

/-- Mod-3 primary obstruction on `K_3` for `k3Phi1` under ANY `[CharThree K]`:
    the 6-term dual functional `λ₃` kills `d²_{-2}(ψ)` identically in char 3 and pairs to `1 ≠ 0`
    with `Sq(k3Phi1)`. -/
theorem k3Phi1_obstructed_charThree {K : Type u} [CharThree K] :
    ¬ IsCoboundaryNegTwo K3Graph (sqNegOne K3Graph (k3Phi1 (K := K))) := by
  rintro ⟨ψ, hvvv, hvve⟩
  let v0 : Fin 3 := ⟨0, by decide⟩
  let v1 : Fin 3 := ⟨1, by decide⟩
  let v2 : Fin 3 := ⟨2, by decide⟩
  let e01 : K3Graph.Edge := ⟨(v0, v1), by decide⟩
  let e02 : K3Graph.Edge := ⟨(v0, v2), by decide⟩
  let e12 : K3Graph.Edge := ⟨(v1, v2), by decide⟩
  -- 6-term dual functional (coefficients [2, 1, 1, 2, 1, 1] ≡ [-1, 1, 1, -1, 1, 1] mod 3):
  let d0 := (d2NegTwo K3Graph ψ).vvv v0 v1 v2 v1
  let d1 := (d2NegTwo K3Graph ψ).vve v0 v1 e02 e01
  let d2 := (d2NegTwo K3Graph ψ).vve v0 v2 e01 e01
  let d3 := (d2NegTwo K3Graph ψ).vve v0 v2 e02 e02
  let d4 := (d2NegTwo K3Graph ψ).vve v0 v2 e12 e12
  let d5 := (d2NegTwo K3Graph ψ).vve v1 v2 e02 e12
  -- Verify (-d0) + d1 + d2 + (-d3) + d4 + d5 = 0 in CharThree!
  -- First evaluate each term in terms of ψ.gamma and ψ.eta:
  have hd0 : d0 = ψ.gamma v2 e01 v1 + ψ.gamma v0 e12 v1 - ψ.gamma v1 e02 v1 := by
    simp [d0, d2NegTwo, signedGamma, k3_adj_eq, v0, v1, v2, e01, e02, e12, CommField.sub_eq_add_neg]
  have hd1 : d1 = ψ.gamma v1 e02 v1 + ψ.gamma v0 e02 v0 - ψ.eta e01 e02 e01 := by
    simp [d1, d2NegTwo, brVGamma, signedEta, k3_adj_eq, v0, v1, v2, e01, e02,
          CommField.neg_zero, CommField.add_zero, CommField.zero_add,
          CommField.sub_eq_add_neg, CommField.neg_neg]
  have hd2 : d2 = ψ.gamma v2 e01 v1 - ψ.eta e02 e01 e01 := by
    simp [d2, d2NegTwo, brVGamma, signedEta, k3_adj_eq, v0, v1, v2, e01, e02, CommField.sub_zero]
  have hK3_edges : K3Graph.allEdgesList = [e01, e02, e12] := by decide
  have hd3 : d3 = ψ.gamma v2 e02 v2 + ψ.gamma v0 e02 v0 := by
    have hself := ψ.eta_self e02 e02
    simp [d3, d2NegTwo, brVGamma, signedEta, k3_adj_eq, v0, v2, e02,
          CommField.neg_zero, CommField.add_zero, CommField.zero_add,
          CommField.sub_eq_add_neg, CommField.neg_neg]
    change ψ.gamma v2 e02 v2 + ψ.gamma v0 e02 v0 + -(ψ.eta e02 e02 e02) = _
    rw [hself, CommField.neg_zero, CommField.add_zero]; rfl
  have hs0 : d0 = 0 := by
    dsimp only [d0]; rw [hvvv]
    simp [sqNegOne, k3Phi1, finSum, v0, v1, v2, CommField.zero_mul, CommField.mul_zero, CommField.zero_add]
  have hs1 : d1 = 1 := by
    dsimp only [d1]; rw [hvve]; unfold sqNegOne edgeSum; rw [hK3_edges]
    simp [k3Phi1, finSum, listSum, v0, v1, v2, e01, e02, e12,
          CommField.mul_zero, CommField.one_mul,
          CommField.zero_add, CommField.add_zero, CommField.sub_zero]
  have hs2 : d2 = 0 := by
    dsimp only [d2]; rw [hvve]; unfold sqNegOne edgeSum; rw [hK3_edges]
    simp [k3Phi1, finSum, listSum, v0, v1, v2, e01, e02, e12,
          CommField.zero_mul, CommField.mul_zero, CommField.add_zero, CommField.sub_zero]
  have hs3 : d3 = 0 := by
    dsimp only [d3]; rw [hvve]; unfold sqNegOne edgeSum; rw [hK3_edges]
    simp [k3Phi1, finSum, listSum, v0, v1, v2, e01, e02, e12,
          CommField.mul_zero, CommField.add_zero, CommField.sub_zero]
  have hs4 : d4 = 0 := by
    dsimp only [d4]; rw [hvve]; unfold sqNegOne edgeSum; rw [hK3_edges]
    simp [k3Phi1, finSum, listSum, v0, v1, v2, e01, e02, e12,
          CommField.mul_zero, CommField.add_zero, CommField.sub_zero]
  have hs5 : d5 = 0 := by
    dsimp only [d5]; rw [hvve]; unfold sqNegOne edgeSum; rw [hK3_edges]
    simp [k3Phi1, finSum, listSum, v0, v1, v2, e01, e02, e12,
          CommField.mul_zero, CommField.add_zero, CommField.sub_zero]
  have hd4' : d4 = ψ.gamma v0 e12 v1 - ψ.eta e02 e12 e12 := by
    simp [d4, d2NegTwo, brVGamma, signedEta, k3_adj_eq, v0, v1, v2, e02, e12,
          CommField.sub_zero, CommField.zero_sub, CommField.neg_neg]
  have hd5' : d5 = ψ.gamma v2 e02 v2 + ψ.gamma v1 e02 v1 - ψ.eta e12 e02 e12 := by
    simp [d5, d2NegTwo, brVGamma, signedEta, k3_adj_eq, v0, v1, v2, e02, e12,
          CommField.neg_zero, CommField.add_zero, CommField.zero_add,
          CommField.sub_eq_add_neg, CommField.neg_neg]
  -- Now in CharThree: (-d0) + d1 + d2 + (-d3) + d4 + d5 = 3 * ψ.gamma v1 e02 v1 = 0!
  -- Wait: check EVERY variable in (-d0) + d1 + d2 + (-d3) + d4 + d5:
  --   γ(2,e01,1): -1 (d0) + 1 (d2) = 0
  --   γ(0,e12,1): -1 (d0) + 1 (d4) = 0
  --   γ(1,e02,1): +1 (d0) + 1 (d1) + 1 (d5) = 3 * γ(1,e02,1) = 0 in CharThree!
  --   γ(0,e02,0): +1 (d1) - 1 (d3) = 0
  --   γ(2,e02,2): -1 (d3) + 1 (d5) = 0
  --   η(e01,e02,e01): -1 (d1) + 1 (d2, via antisymm) = 0
  --   η(e02,e12,e12): -1 (d4) + 1 (d5, via antisymm) = 0
  have hval : (-d0) + d1 + d2 + (-d3) + d4 + d5 = 1 := by
    rw [hs0, hs1, hs2, hs3, hs4, hs5, CommField.neg_zero, CommField.zero_add,
        CommField.add_zero, CommField.add_zero, CommField.add_zero, CommField.add_zero]
  have h3zero : ∀ x : K, x + x + x = 0 := fun x => by
    calc x + x + x = (1 : K) * x + 1 * x + 1 * x := by rw [CommField.one_mul]
      _ = ((1 : K) + 1 + 1) * x := by rw [CommField.right_distrib, CommField.right_distrib]
      _ = 0 * x := by rw [CharThree.three_eq_zero]
      _ = 0 := CommField.zero_mul x
  have hzero : (-d0) + d1 + d2 + (-d3) + d4 + d5 = 0 := by
    let g1 := ψ.gamma v2 e01 v1
    let g2 := ψ.gamma v0 e12 v1
    let g3 := ψ.gamma v1 e02 v1
    let g4 := ψ.gamma v0 e02 v0
    let g5 := ψ.gamma v2 e02 v2
    let eA := ψ.eta e01 e02 e01
    let eB := ψ.eta e02 e12 e12
    have he2 : ψ.eta e02 e01 e01 = -eA := ψ.eta_antisymm e01 e02 e01
    have he5 : ψ.eta e12 e02 e12 = -eB := ψ.eta_antisymm e02 e12 e12
    rw [hd0, hd1, hd2, hd3, hd4', hd5', he2, he5]
    change (-(g1 + g2 - g3)) + (g3 + g4 - eA) + (g1 - -eA) + (-(g5 + g4)) + (g2 - eB) + (g5 + g3 - -eB) = 0
    simp only [CommField.sub_eq_add_neg, CommField.neg_add, CommField.neg_neg]
    -- Group matching pairs cleanly:
    have hc1 : (-g1 + -g2 + g3) + (g3 + g4 + -eA) + (g1 + eA) = -g2 + (g3 + g3) + g4 := by
      have p1 : (-g1 + -g2 + g3) + (g3 + g4 + -eA) = (-g1 + -eA) + (-g2 + (g3 + g3) + g4) := by
        calc (-g1 + -g2 + g3) + (g3 + g4 + -eA)
            = (-g1 + (-g2 + g3)) + ((g3 + g4) + -eA) := by rw [CommField.add_assoc (-g1)]
          _ = (-g1 + -eA) + ((-g2 + g3) + (g3 + g4)) := by
              rw [CommField.add_comm (g3 + g4) (-eA), CommField.add_add_add_comm]
          _ = (-g1 + -eA) + (-g2 + (g3 + g3) + g4) := by
              congr 1
              rw [CommField.add_assoc (-g2) g3 (g3 + g4), ← CommField.add_assoc g3 g3 g4,
                  ← CommField.add_assoc (-g2) (g3 + g3) g4]
      rw [p1, CommField.add_comm (-g1 + -eA), CommField.add_assoc,
          CommField.add_add_add_comm (-g1) (-eA) g1 eA,
          CommField.neg_add_cancel, CommField.neg_add_cancel, CommField.zero_add, CommField.add_zero]
    have hc2 : (-g5 + -g4) + (g2 + -eB) + (g5 + g3 + eB) = -g4 + g2 + g3 := by
      have p1 : (-g5 + -g4) + (g2 + -eB) = (-g5 + -eB) + (-g4 + g2) := by
        rw [CommField.add_comm g2 (-eB), CommField.add_add_add_comm]
      rw [p1, CommField.add_comm (-g5 + -eB), CommField.add_assoc]
      have p2 : (-g5 + -eB) + (g5 + g3 + eB) = g3 := by
        calc (-g5 + -eB) + (g5 + g3 + eB)
            = (-g5 + -eB) + ((g5 + eB) + g3) := by
              congr 1; rw [CommField.add_assoc g5 g3 eB, CommField.add_comm g3 eB, ← CommField.add_assoc]
          _ = ((-g5 + -eB) + (g5 + eB)) + g3 := (CommField.add_assoc _ _ _).symm
          _ = ((-g5 + g5) + (-eB + eB)) + g3 := by rw [CommField.add_add_add_comm]
          _ = g3 := by rw [CommField.neg_add_cancel, CommField.neg_add_cancel, CommField.zero_add, CommField.zero_add]
      rw [p2]
    calc (-g1 + -g2 + g3) + (g3 + g4 + -eA) + (g1 + eA) + (-g5 + -g4) + (g2 + -eB) + (g5 + g3 + eB)
        = ((-g1 + -g2 + g3) + (g3 + g4 + -eA) + (g1 + eA)) + ((-g5 + -g4) + (g2 + -eB) + (g5 + g3 + eB)) := by
          rw [CommField.add_assoc _ (-g5 + -g4) (g2 + -eB),
              CommField.add_assoc _ ((-g5 + -g4) + (g2 + -eB)) (g5 + g3 + eB)]
      _ = (-g2 + (g3 + g3) + g4) + (-g4 + g2 + g3) := by rw [hc1, hc2]
      _ = (g3 + g3 + g3) + ((-g2 + g2) + (g4 + -g4)) := by
          calc (-g2 + (g3 + g3) + g4) + (-g4 + g2 + g3)
              = ((-g2 + g4) + (g3 + g3)) + ((g2 + -g4) + g3) := by
                congr 1
                · rw [CommField.add_assoc (-g2), CommField.add_comm (g3 + g3) g4, ← CommField.add_assoc]
                · rw [CommField.add_comm (-g4) g2]
            _ = ((-g2 + g4) + (g2 + -g4)) + ((g3 + g3) + g3) := CommField.add_add_add_comm _ _ _ _
            _ = (g3 + g3 + g3) + ((-g2 + g2) + (g4 + -g4)) := by
                rw [CommField.add_comm, CommField.add_add_add_comm (-g2) g4 g2 (-g4)]
      _ = 0 := by rw [h3zero g3, CommField.neg_add_cancel, CommField.add_neg_cancel, CommField.zero_add, CommField.zero_add]
  exact CommField.one_ne_zero (hval.symm.trans hzero)

/-- A weight-(-3) alternating 2-cochain `χ ∈ C^2_{-3}(n_G, n_G) = Hom(Λ^2 E, V)`. -/
structure WeightNegThreeCochain (K : Type u) [CommField K] {n : Nat} (G : SimpleGraph n) where
  chi : G.Edge → G.Edge → Fin n → K
  chi_self : ∀ e w, chi e e w = 0
  chi_antisymm : ∀ e₁ e₂ w, chi e₂ e₁ w = -(chi e₁ e₂ w)

/-- Weight-(-3) coboundary `(d²_{-3} χ)(v_a, v_b, e)_w = -χ([v_a, v_b]_0, e)_w`. -/
def d2NegThreeVVE {K : Type u} [CommField K] {n : Nat} (G : SimpleGraph n)
    (χ : WeightNegThreeCochain K G) (a b : Fin n) (e : G.Edge) (w : Fin n) : K :=
  if h1 : a.val < b.val ∧ G.adj a b = true then
    -(χ.chi ⟨(a, b), h1⟩ e w)
  else if h2 : b.val < a.val ∧ G.adj b a = true then
    χ.chi ⟨(b, a), h2⟩ e w
  else 0

/-- Exact Jacobi order-`t^3` Nijenhuis-Richardson cross-term `[φ, ψ]_NR(v_a, v_b, e)_w`. -/
def nrNegOneNegTwoVVE {K : Type u} [CommField K] {n : Nat} (G : SimpleGraph n)
    (φ : WeightNegOneCochain K G) (ψ : WeightNegTwoCochain K G)
    (a b : Fin n) (e : G.Edge) (w : Fin n) : K :=
  finSum (fun u => ψ.gamma b e u * φ.alpha u a w) -
  finSum (fun u => ψ.gamma a e u * φ.alpha u b w) +
  finSum (fun u => φ.alpha a b u * ψ.gamma u e w) -
  edgeSum G (fun em => φ.beta b e em * ψ.gamma a em w) +
  edgeSum G (fun em => φ.beta a e em * ψ.gamma b em w)

/-- Universal Order-3 Massey Obstruction for `k3Phi1` on `K_3` over EVERY field `K` of
    characteristic `≠ 5` (including `Q` and `F_2`!):
    for EVERY `ψ ∈ C^2_{-2}` with `d²_{-2}(ψ) = Sq(k3Phi1)` and EVERY `χ ∈ C^2_{-3}`,
    NEITHER `d²_{-3}(χ) = [k3Phi1, ψ]_NR` NOR `d²_{-3}(χ) = -[k3Phi1, ψ]_NR` can hold. -/
theorem k3Phi1_massey_obstructed {K : Type u} [FieldNotFive K]
    (ψ : WeightNegTwoCochain K K3Graph)
    (hstep2_vvv : ∀ a b c w, (d2NegTwo K3Graph ψ).vvv a b c w = (sqNegOne K3Graph (k3Phi1 (K := K))).vvv a b c w)
    (hstep2_vve : ∀ a b e e', (d2NegTwo K3Graph ψ).vve a b e e' = (sqNegOne K3Graph (k3Phi1 (K := K))).vve a b e e')
    (χ : WeightNegThreeCochain K K3Graph) :
    (¬ ∀ a b e w, d2NegThreeVVE K3Graph χ a b e w = nrNegOneNegTwoVVE K3Graph (k3Phi1 (K := K)) ψ a b e w) ∧
    (¬ ∀ a b e w, d2NegThreeVVE K3Graph χ a b e w = -(nrNegOneNegTwoVVE K3Graph (k3Phi1 (K := K)) ψ a b e w)) := by
  let v0 : Fin 3 := ⟨0, by decide⟩
  let v1 : Fin 3 := ⟨1, by decide⟩
  let v2 : Fin 3 := ⟨2, by decide⟩
  let e01 : K3Graph.Edge := ⟨(v0, v1), by decide⟩
  let e02 : K3Graph.Edge := ⟨(v0, v2), by decide⟩
  let e12 : K3Graph.Edge := ⟨(v1, v2), by decide⟩
  -- 3-term Massey dual functional kills d2NegThreeVVE(χ) identically!
  have hlam_d3 :
      d2NegThreeVVE K3Graph χ v0 v1 e01 v1 -
      d2NegThreeVVE K3Graph χ v0 v1 e02 v2 -
      d2NegThreeVVE K3Graph χ v0 v2 e01 v2 = 0 := by
    unfold d2NegThreeVVE
    have h1 : v0.val < v1.val ∧ K3Graph.adj v0 v1 = true := by decide
    have h2 : v0.val < v2.val ∧ K3Graph.adj v0 v2 = true := by decide
    rw [dite_true_eq h1, dite_true_eq h2]
    change -(χ.chi e01 e01 v1) - -(χ.chi e01 e02 v2) - -(χ.chi e02 e01 v2) = 0
    rw [χ.chi_self, CommField.neg_zero, χ.chi_antisymm e01 e02 v2, CommField.neg_neg,
        CommField.zero_sub, CommField.neg_neg, CommField.sub_eq_add_neg, CommField.add_neg_cancel]
  have hK3_edges : K3Graph.allEdgesList = [e01, e02, e12] := by decide
  have hnr1 : nrNegOneNegTwoVVE K3Graph (k3Phi1 (K := K)) ψ v0 v1 e01 v1 = ψ.gamma v2 e01 v1 := by
    unfold nrNegOneNegTwoVVE edgeSum; rw [hK3_edges]
    simp [k3Phi1, finSum, listSum, v0, v1, v2, e01, e02, e12,
          CommField.zero_mul, CommField.mul_zero, CommField.one_mul,
          CommField.zero_add, CommField.add_zero, CommField.sub_zero]
  have hnr2 : nrNegOneNegTwoVVE K3Graph (k3Phi1 (K := K)) ψ v0 v1 e02 v2 =
      -(ψ.gamma v1 e02 v1) - ψ.gamma v0 e02 v0 + ψ.gamma v2 e02 v2 := by
    unfold nrNegOneNegTwoVVE edgeSum; rw [hK3_edges]
    simp [k3Phi1, finSum, listSum, v0, v1, v2, e01, e02, e12,
          CommField.zero_mul, CommField.mul_zero, CommField.one_mul, CommField.mul_one,
          CommField.mul_neg, CommField.neg_zero, CommField.zero_add, CommField.add_zero,
          CommField.sub_eq_add_neg]
  have hnr3 : nrNegOneNegTwoVVE K3Graph (k3Phi1 (K := K)) ψ v0 v2 e01 v2 = -(ψ.gamma v2 e01 v1) := by
    unfold nrNegOneNegTwoVVE edgeSum; rw [hK3_edges]
    simp [k3Phi1, finSum, listSum, v0, v1, v2, e01, e02, e12,
          CommField.zero_mul, CommField.mul_zero, CommField.mul_one, CommField.mul_neg,
          CommField.zero_add, CommField.add_zero, CommField.sub_zero]
  -- Evaluate the 6 coboundary values of ψ from hstep2:
  let d0 := (d2NegTwo K3Graph ψ).vvv v0 v1 v2 v1
  let d1 := (d2NegTwo K3Graph ψ).vve v0 v1 e02 e01
  let d2 := (d2NegTwo K3Graph ψ).vve v0 v2 e01 e01
  let d3 := (d2NegTwo K3Graph ψ).vve v0 v2 e02 e02
  let d4 := (d2NegTwo K3Graph ψ).vve v0 v2 e12 e12
  let d5 := (d2NegTwo K3Graph ψ).vve v1 v2 e02 e12
  have hs0 : d0 = 0 := by
    dsimp only [d0]; rw [hstep2_vvv]
    simp [sqNegOne, k3Phi1, finSum, v0, v1, v2, CommField.zero_mul, CommField.mul_zero, CommField.zero_add]
  have hs1 : d1 = 1 := by
    dsimp only [d1]; rw [hstep2_vve]; unfold sqNegOne edgeSum; rw [hK3_edges]
    simp [k3Phi1, finSum, listSum, v0, v1, v2, e01, e02, e12,
          CommField.mul_zero, CommField.one_mul,
          CommField.zero_add, CommField.add_zero, CommField.sub_zero]
  have hs2 : d2 = 0 := by
    dsimp only [d2]; rw [hstep2_vve]; unfold sqNegOne edgeSum; rw [hK3_edges]
    simp [k3Phi1, finSum, listSum, v0, v1, v2, e01, e02, e12,
          CommField.zero_mul, CommField.mul_zero, CommField.add_zero, CommField.sub_zero]
  have hs3 : d3 = 0 := by
    dsimp only [d3]; rw [hstep2_vve]; unfold sqNegOne edgeSum; rw [hK3_edges]
    simp [k3Phi1, finSum, listSum, v0, v1, v2, e01, e02, e12,
          CommField.mul_zero, CommField.add_zero, CommField.sub_zero]
  have hs4 : d4 = 0 := by
    dsimp only [d4]; rw [hstep2_vve]; unfold sqNegOne edgeSum; rw [hK3_edges]
    simp [k3Phi1, finSum, listSum, v0, v1, v2, e01, e02, e12,
          CommField.mul_zero, CommField.add_zero, CommField.sub_zero]
  have hs5 : d5 = 0 := by
    dsimp only [d5]; rw [hstep2_vve]; unfold sqNegOne edgeSum; rw [hK3_edges]
    simp [k3Phi1, finSum, listSum, v0, v1, v2, e01, e02, e12,
          CommField.mul_zero, CommField.add_zero, CommField.sub_zero]
  -- Exact coordinate formulas for d0..d5:
  let g1 := ψ.gamma v2 e01 v1
  let g2 := ψ.gamma v0 e12 v1
  let g3 := ψ.gamma v1 e02 v1
  let g4 := ψ.gamma v0 e02 v0
  let g5 := ψ.gamma v2 e02 v2
  let eA := ψ.eta e01 e02 e01
  let eB := ψ.eta e02 e12 e12
  have eq0 : g1 + g2 - g3 = 0 := by
    have : d0 = g1 + g2 - g3 := by
      simp [d0, d2NegTwo, signedGamma, k3_adj_eq, v0, v1, v2, e01, e02, e12, g1, g2, g3, CommField.sub_eq_add_neg]
    exact this.symm.trans hs0
  have eq1 : g3 + g4 - eA = 1 := by
    have : d1 = g3 + g4 - eA := by
      simp [d1, d2NegTwo, brVGamma, signedEta, k3_adj_eq, v0, v1, v2, e01, e02, g3, g4, eA,
            CommField.neg_zero, CommField.add_zero, CommField.zero_add,
            CommField.sub_eq_add_neg, CommField.neg_neg]
    exact this.symm.trans hs1
  have eq2 : g1 + eA = 0 := by
    have hanti := ψ.eta_antisymm e01 e02 e01
    have : d2 = g1 + eA := by
      simp [d2, d2NegTwo, brVGamma, signedEta, k3_adj_eq, v0, v1, v2, e01, e02, g1, eA,
            CommField.neg_zero, CommField.add_zero, CommField.sub_eq_add_neg]
      change ψ.gamma v2 e01 v1 + -(ψ.eta e02 e01 e01) = _
      rw [hanti, CommField.neg_neg]; rfl
    exact this.symm.trans hs2
  have eq3 : g5 + g4 = 0 := by
    have hself := ψ.eta_self e02 e02
    have : d3 = g5 + g4 := by
      simp [d3, d2NegTwo, brVGamma, signedEta, k3_adj_eq, v0, v2, e02, g5, g4,
            CommField.neg_zero, CommField.add_zero, CommField.zero_add,
            CommField.sub_eq_add_neg, CommField.neg_neg]
      change ψ.gamma v2 e02 v2 + ψ.gamma v0 e02 v0 + -(ψ.eta e02 e02 e02) = _
      rw [hself, CommField.neg_zero, CommField.add_zero]; rfl
    exact this.symm.trans hs3
  have eq4 : g2 - eB = 0 := by
    have : d4 = g2 - eB := by
      simp [d4, d2NegTwo, brVGamma, signedEta, k3_adj_eq, v0, v1, v2, e02, e12, g2, eB,
            CommField.sub_zero, CommField.zero_sub, CommField.neg_neg]
    exact this.symm.trans hs4
  have eq5 : g5 + g3 + eB = 0 := by
    have hanti := ψ.eta_antisymm e02 e12 e12
    have : d5 = g5 + g3 + eB := by
      simp [d5, d2NegTwo, brVGamma, signedEta, k3_adj_eq, v0, v1, v2, e02, e12, g5, g3, eB,
            CommField.neg_zero, CommField.add_zero, CommField.zero_add,
            CommField.sub_eq_add_neg, CommField.neg_neg]
      change ψ.gamma v2 e02 v2 + ψ.gamma v1 e02 v1 + -(ψ.eta e12 e02 e12) = _
      rw [hanti, CommField.neg_neg]; rfl
    exact this.symm.trans hs5
  have heA : eA = -g1 := (CommField.neg_eq_of_add_eq_zero eq2).symm
  have hg5 : g5 = -g4 := (CommField.neg_eq_of_add_eq_zero (CommField.add_comm g5 g4 ▸ eq3)).symm
  have heB : eB = g2 := ((CommField.sub_eq_zero_iff g2 eB).mp eq4).symm
  have h14 : g1 + g4 + g3 = 1 := by
    rw [heA, CommField.sub_eq_add_neg, CommField.neg_neg] at eq1
    calc g1 + g4 + g3 = g3 + g4 + g1 := by
          rw [CommField.add_comm g1 g4, CommField.add_assoc g4 g1 g3, CommField.add_comm g1 g3,
              ← CommField.add_assoc, CommField.add_comm g4 g3]
      _ = 1 := eq1
  have hg2 : g2 = g4 - g3 := by
    rw [hg5, heB] at eq5
    have h := congrArg (fun t => t + g4 + (-g3)) eq5
    rw [CommField.zero_add] at h
    have hl : (-g4 + g3 + g2) + g4 + -g3 = g2 := by
      calc (-g4 + g3 + g2) + g4 + -g3
          = ((-g4 + g4) + (g3 + -g3)) + g2 := by
            rw [CommField.add_assoc (-g4 + g3) g2 g4, CommField.add_comm g2 g4,
                ← CommField.add_assoc (-g4 + g3) g4 g2,
                CommField.add_assoc (-g4) g3 g4, CommField.add_comm g3 g4, ← CommField.add_assoc (-g4) g4 g3,
                CommField.add_assoc ((-g4 + g4) + g3) g2 (-g3), CommField.add_comm g2 (-g3),
                ← CommField.add_assoc ((-g4 + g4) + g3) (-g3) g2,
                CommField.add_assoc (-g4 + g4) g3 (-g3)]
        _ = g2 := by rw [CommField.neg_add_cancel, CommField.add_neg_cancel, CommField.zero_add, CommField.zero_add]
    rw [hl, ← CommField.sub_eq_add_neg] at h
    exact h
  have hg14 : g1 + g4 = g3 + g3 := by
    rw [hg2, CommField.sub_eq_add_neg, CommField.sub_eq_add_neg] at eq0
    have h0 : (g1 + g4) - (g3 + g3) = 0 := by
      rw [CommField.sub_eq_add_neg, CommField.neg_add, ← CommField.add_assoc]
      rw [← CommField.add_assoc g1 g4 (-g3)] at eq0
      exact eq0
    exact (CommField.sub_eq_zero_iff _ _).mp h0
  have h3g3 : g3 + g3 + g3 = 1 := by
    rw [hg14] at h14; exact h14
  -- Now evaluate L := nr1 - nr2 - nr3 = g3 + g3 + g3 + g3 + g3 = 5 * g3!
  let L := nrNegOneNegTwoVVE K3Graph (k3Phi1 (K := K)) ψ v0 v1 e01 v1 -
           nrNegOneNegTwoVVE K3Graph (k3Phi1 (K := K)) ψ v0 v1 e02 v2 -
           nrNegOneNegTwoVVE K3Graph (k3Phi1 (K := K)) ψ v0 v2 e01 v2
  have hL : L = g3 + g3 + g3 + g3 + g3 := by
    change nrNegOneNegTwoVVE K3Graph (k3Phi1 (K := K)) ψ v0 v1 e01 v1 -
           nrNegOneNegTwoVVE K3Graph (k3Phi1 (K := K)) ψ v0 v1 e02 v2 -
           nrNegOneNegTwoVVE K3Graph (k3Phi1 (K := K)) ψ v0 v2 e01 v2 = g3 + g3 + g3 + g3 + g3
    rw [hnr1, hnr2, hnr3]
    change g1 - (-g3 - g4 + g5) - -g1 = g3 + g3 + g3 + g3 + g3
    rw [hg5]
    simp only [CommField.sub_eq_add_neg, CommField.neg_add, CommField.neg_neg]
    calc g1 + (g3 + g4 + g4) + g1
        = (g1 + g4) + (g1 + g4) + g3 := by
          calc g1 + (g3 + g4 + g4) + g1
              = (g1 + g1) + (g3 + (g4 + g4)) := by
                rw [CommField.add_comm (g1 + _) g1, ← CommField.add_assoc, CommField.add_assoc g3 g4 g4]
            _ = (g1 + g1) + ((g4 + g4) + g3) := by rw [CommField.add_comm g3 (g4 + g4)]
            _ = ((g1 + g1) + (g4 + g4)) + g3 := (CommField.add_assoc _ _ _).symm
            _ = (g1 + g4) + (g1 + g4) + g3 := by rw [CommField.add_add_add_comm g1 g1 g4 g4]
      _ = (g3 + g3) + (g3 + g3) + g3 := by rw [hg14]
      _ = g3 + g3 + g3 + g3 + g3 := by rw [← CommField.add_assoc (g3 + g3) g3 g3]
  have hL_ne : L ≠ 0 := by
    intro hL0
    have h3L : L + L + L = 0 := by rw [hL0, CommField.zero_add, CommField.zero_add]
    have h5 : L + L + L = (1 : K) + 1 + 1 + 1 + 1 := by
      have hmul : L = ((1 : K) + 1 + 1 + 1 + 1) * g3 := by
        rw [hL]
        simp only [CommField.right_distrib, CommField.one_mul]
      calc L + L + L = ((1 : K) + 1 + 1) * L := by
            simp only [CommField.right_distrib, CommField.one_mul]
        _ = ((1 : K) + 1 + 1) * (((1 : K) + 1 + 1 + 1 + 1) * g3) := by rw [hmul]
        _ = ((1 : K) + 1 + 1 + 1 + 1) * (((1 : K) + 1 + 1) * g3) := by
            rw [← CommField.mul_assoc, CommField.mul_comm ((1 : K) + 1 + 1), CommField.mul_assoc]
        _ = ((1 : K) + 1 + 1 + 1 + 1) * (g3 + g3 + g3) := by
            simp only [CommField.right_distrib, CommField.one_mul]
        _ = ((1 : K) + 1 + 1 + 1 + 1) * 1 := by rw [h3g3]
        _ = (1 : K) + 1 + 1 + 1 + 1 := CommField.mul_one _
    exact FieldNotFive.five_ne_zero (h5.symm.trans h3L)
  constructor
  · intro heq
    have h0 : L = 0 := by
      change nrNegOneNegTwoVVE K3Graph (k3Phi1 (K := K)) ψ v0 v1 e01 v1 -
             nrNegOneNegTwoVVE K3Graph (k3Phi1 (K := K)) ψ v0 v1 e02 v2 -
             nrNegOneNegTwoVVE K3Graph (k3Phi1 (K := K)) ψ v0 v2 e01 v2 = 0
      rw [← heq v0 v1 e01 v1, ← heq v0 v1 e02 v2, ← heq v0 v2 e01 v2]
      exact hlam_d3
    exact hL_ne h0
  · intro heq
    have h0 : -L = 0 := by
      change -(nrNegOneNegTwoVVE K3Graph (k3Phi1 (K := K)) ψ v0 v1 e01 v1 -
               nrNegOneNegTwoVVE K3Graph (k3Phi1 (K := K)) ψ v0 v1 e02 v2 -
               nrNegOneNegTwoVVE K3Graph (k3Phi1 (K := K)) ψ v0 v2 e01 v2) = 0
      have hneg :
          -(nrNegOneNegTwoVVE K3Graph (k3Phi1 (K := K)) ψ v0 v1 e01 v1 -
            nrNegOneNegTwoVVE K3Graph (k3Phi1 (K := K)) ψ v0 v1 e02 v2 -
            nrNegOneNegTwoVVE K3Graph (k3Phi1 (K := K)) ψ v0 v2 e01 v2) =
          d2NegThreeVVE K3Graph χ v0 v1 e01 v1 -
          d2NegThreeVVE K3Graph χ v0 v1 e02 v2 -
          d2NegThreeVVE K3Graph χ v0 v2 e01 v2 := by
        rw [heq v0 v1 e01 v1, heq v0 v1 e02 v2, heq v0 v2 e01 v2]
        simp only [CommField.sub_eq_add_neg, CommField.neg_add, CommField.neg_neg]
      rw [hneg]
      exact hlam_d3
    exact hL_ne ((CommField.neg_eq_zero_iff L).mp h0)

/-! ### 6. Exhibit 4: `G5_m7_23333 (D]w) / F_3` (12-Dim Perfect with `psl_3(F_3)` Quotient) -/

def G5Graph : SimpleGraph 5 where
  adj u v :=
    match u.val, v.val with
    | 0, 2 | 2, 0 | 0, 3 | 3, 0 | 0, 4 | 4, 0
    | 1, 2 | 2, 1 | 1, 3 | 3, 1 | 1, 4 | 4, 1
    | 2, 4 | 4, 2 => true
    | _, _ => false
  symm := by decide
  loopless := by decide

/-- Helper: map canonical edge of `G5Graph` to its index `0..6`
    (`0:(0,2), 1:(0,3), 2:(0,4), 3:(1,2), 4:(1,3), 5:(1,4), 6:(2,4)`). -/
def g5EdgeIdx (e : G5Graph.Edge) : Nat :=
  match e.val.1.val, e.val.2.val with
  | 0, 2 => 0
  | 0, 3 => 1
  | 0, 4 => 2
  | 1, 2 => 3
  | 1, 3 => 4
  | 1, 4 => 5
  | 2, 4 => 6
  | _, _ => 7

/-- The 52-entry `F_3` modular jump cocycle on char-0-rigid `G5_m7_23333` (`D]w`). -/
def g5JumpF3 : WeightNegTwoCochain Z3 G5Graph where
  gamma b e w :=
    match b.val, g5EdgeIdx e, w.val with
    | 0, 0, 0 => Z3.z2 | 0, 2, 0 => Z3.z2 | 0, 3, 0 => Z3.z2 | 0, 3, 1 => Z3.z1
    | 0, 5, 0 => Z3.z1 | 0, 5, 1 => Z3.z1
    | 1, 0, 0 => Z3.z2 | 1, 0, 1 => Z3.z1 | 1, 2, 0 => Z3.z1 | 1, 2, 1 => Z3.z1
    | 1, 3, 1 => Z3.z1 | 1, 5, 1 => Z3.z2
    | 2, 0, 2 => Z3.z1 | 2, 1, 3 => Z3.z2 | 2, 2, 2 => Z3.z2 | 2, 2, 4 => Z3.z2
    | 2, 3, 2 => Z3.z2 | 2, 4, 3 => Z3.z1 | 2, 5, 2 => Z3.z2 | 2, 5, 4 => Z3.z1
    | 3, 0, 3 => Z3.z2 | 3, 2, 3 => Z3.z2 | 3, 3, 3 => Z3.z1 | 3, 5, 3 => Z3.z2
    | 4, 0, 2 => Z3.z2 | 4, 0, 4 => Z3.z2 | 4, 1, 3 => Z3.z2 | 4, 2, 4 => Z3.z1
    | 4, 3, 2 => Z3.z2 | 4, 3, 4 => Z3.z1 | 4, 4, 3 => Z3.z2 | 4, 5, 4 => Z3.z1
    | _, _, _ => Z3.z0
  eta e₁ e₂ e' :=
    let i := g5EdgeIdx e₁
    let j := g5EdgeIdx e₂
    let k := g5EdgeIdx e'
    let raw (a b c : Nat) : Z3 :=
      match a, b, c with
      | 0, 1, 1 => Z3.z2 | 0, 2, 0 => Z3.z1 | 0, 2, 2 => Z3.z2
      | 0, 3, 0 => Z3.z1 | 0, 3, 3 => Z3.z1 | 0, 4, 1 => Z3.z1
      | 0, 5, 2 => Z3.z1 | 0, 5, 3 => Z3.z1
      | 1, 2, 1 => Z3.z1 | 1, 3, 4 => Z3.z1 | 1, 5, 4 => Z3.z1
      | 2, 3, 0 => Z3.z2 | 2, 3, 5 => Z3.z1 | 2, 4, 1 => Z3.z2
      | 2, 5, 2 => Z3.z2 | 2, 5, 5 => Z3.z1
      | 3, 4, 4 => Z3.z1 | 3, 5, 3 => Z3.z1 | 3, 5, 5 => Z3.z1
      | 4, 5, 4 => Z3.z1
      | _, _, _ => Z3.z0
    if i < j then raw i j k
    else if j < i then -(raw j i k)
    else Z3.z0
  eta_self := by
    intro e e'
    have hlt : ¬ (g5EdgeIdx e < g5EdgeIdx e) := Nat.lt_irrefl _
    simp [hlt]; rfl
  eta_antisymm := by
    intro e₁ e₂ e'
    by_cases h1 : g5EdgeIdx e₁ < g5EdgeIdx e₂
    · have h2 : ¬ (g5EdgeIdx e₂ < g5EdgeIdx e₁) := Nat.lt_asymm h1
      simp [h1, h2]
    · by_cases h2 : g5EdgeIdx e₂ < g5EdgeIdx e₁
      · simp [h1, h2, CommField.neg_neg]
      · simp [h1, h2]; rfl

theorem g5JumpF3_isCocycle : IsWeightNegTwoCocycle G5Graph g5JumpF3 :=
  checkCocycleNegTwo_sound G5Graph g5JumpF3 (by decide)

theorem g5JumpF3_sqZero : SqNegTwoZero G5Graph g5JumpF3 :=
  checkSqVEE_sound G5Graph g5JumpF3 g5JumpF3_isCocycle (by decide)

/-- Genuine 12-dimensional `TextbookLieAlgebra Z3` on char-0-rigid `G5_m7_23333 / F_3`. -/
def g5JumpF3_textbookLie : TextbookLieAlgebra Z3 (GraphLieElem Z3 G5Graph) :=
  deformed_isTextbookLie g5JumpF3 g5JumpF3_isCocycle g5JumpF3_sqZero

/-- Every one of the 12 basis elements of `g5JumpF3_textbookLie` lies in `[g, g]` (perfectness!). -/
theorem g5JumpF3_perfect :
    let A := g5JumpF3_textbookLie
    let v0 : GraphLieElem Z3 G5Graph := GraphLieElem.vBasis ⟨0, by decide⟩
    let v1 : GraphLieElem Z3 G5Graph := GraphLieElem.vBasis ⟨1, by decide⟩
    let v2 : GraphLieElem Z3 G5Graph := GraphLieElem.vBasis ⟨2, by decide⟩
    let v3 : GraphLieElem Z3 G5Graph := GraphLieElem.vBasis ⟨3, by decide⟩
    let v4 : GraphLieElem Z3 G5Graph := GraphLieElem.vBasis ⟨4, by decide⟩
    let e02 : GraphLieElem Z3 G5Graph := GraphLieElem.eBasis ⟨(⟨0, by decide⟩, ⟨2, by decide⟩), by decide⟩
    let e03 : GraphLieElem Z3 G5Graph := GraphLieElem.eBasis ⟨(⟨0, by decide⟩, ⟨3, by decide⟩), by decide⟩
    let e04 : GraphLieElem Z3 G5Graph := GraphLieElem.eBasis ⟨(⟨0, by decide⟩, ⟨4, by decide⟩), by decide⟩
    let e12 : GraphLieElem Z3 G5Graph := GraphLieElem.eBasis ⟨(⟨1, by decide⟩, ⟨2, by decide⟩), by decide⟩
    let e13 : GraphLieElem Z3 G5Graph := GraphLieElem.eBasis ⟨(⟨1, by decide⟩, ⟨3, by decide⟩), by decide⟩
    let e14 : GraphLieElem Z3 G5Graph := GraphLieElem.eBasis ⟨(⟨1, by decide⟩, ⟨4, by decide⟩), by decide⟩
    let e24 : GraphLieElem Z3 G5Graph := GraphLieElem.eBasis ⟨(⟨2, by decide⟩, ⟨4, by decide⟩), by decide⟩
    A.smul Z3.z2 (A.bracket v0 e02) = v0 ∧
    A.add (A.smul Z3.z2 (A.bracket v0 e02)) (A.bracket v0 e12) = v1 ∧
    A.bracket v2 e02 = v2 ∧
    A.smul Z3.z2 (A.bracket v2 e03) = v3 ∧
    A.add (A.smul Z3.z2 (A.bracket v2 e02)) (A.smul Z3.z2 (A.bracket v2 e04)) = v4 ∧
    A.bracket v0 v2 = e02 ∧ A.bracket v0 v3 = e03 ∧ A.bracket v0 v4 = e04 ∧
    A.bracket v1 v2 = e12 ∧ A.bracket v1 v3 = e13 ∧ A.bracket v1 v4 = e14 ∧
    A.bracket v2 v4 = e24 := by
  have heq : ∀ x y : GraphLieElem Z3 G5Graph,
      (forallFin fun i => decide (x.vPart i = y.vPart i)) = true →
      (forallList G5Graph.allEdgesList fun e => decide (x.ePart e = y.ePart e)) = true →
      x = y := by
    intro x y hv he
    ext i
    · exact of_decide_eq_true (forallFin_sound hv i)
    · exact of_decide_eq_true (forallList_sound G5Graph.allEdgesList he i (G5Graph.mem_allEdgesList i))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact heq _ _ (by decide) (by decide)

/-! ### 7. Exhibit 5: `G6_EhMg / F_2` (Leaf-Free 14-Dim Solvable Target) -/

def EhMgGraph : SimpleGraph 6 where
  adj u v :=
    match u.val, v.val with
    | 0, 1 | 1, 0 | 0, 5 | 5, 0 | 1, 2 | 2, 1
    | 2, 3 | 3, 2 | 2, 4 | 4, 2 | 2, 5 | 5, 2
    | 3, 4 | 4, 3 | 4, 5 | 5, 4 => true
    | _, _ => false
  symm := by decide
  loopless := by decide

/-- Map canonical edge of `EhMgGraph` to its index `0..7`:
    `0:(0,1), 1:(0,5), 2:(1,2), 3:(2,3), 4:(2,4), 5:(2,5), 6:(3,4), 7:(4,5)`. -/
def ehMgEdgeIdx (e : EhMgGraph.Edge) : Nat :=
  match e.val.1.val, e.val.2.val with
  | 0, 1 => 0 | 0, 5 => 1 | 1, 2 => 2 | 2, 3 => 3
  | 2, 4 => 4 | 2, 5 => 5 | 3, 4 => 6 | 4, 5 => 7
  | _, _ => 8

/-- The 7-entry `F_2` modular jump cocycle on leaf-free, char-0-rigid `G6_EhMg` (`δ = 2`). -/
def ehMgJumpF2 : WeightNegTwoCochain Z2 EhMgGraph where
  gamma b e w :=
    match b.val, ehMgEdgeIdx e, w.val with
    | 0, 5, 0 => Z2.z1 | 1, 5, 1 => Z2.z1 | 2, 1, 0 => Z2.z1 | 5, 2, 1 => Z2.z1
    | _, _, _ => Z2.z0
  eta e₁ e₂ e' :=
    let i := ehMgEdgeIdx e₁
    let j := ehMgEdgeIdx e₂
    let k := ehMgEdgeIdx e'
    let raw (a b c : Nat) : Z2 :=
      match a, b, c with
      | 1, 2, 0 => Z2.z1 | 1, 5, 1 => Z2.z1 | 2, 5, 2 => Z2.z1
      | _, _, _ => Z2.z0
    if i < j then raw i j k
    else if j < i then raw j i k
    else Z2.z0
  eta_self := by
    intro e e'
    have hlt : ¬ (ehMgEdgeIdx e < ehMgEdgeIdx e) := Nat.lt_irrefl _
    simp [hlt]; rfl
  eta_antisymm := by
    intro e₁ e₂ e'
    by_cases h1 : ehMgEdgeIdx e₁ < ehMgEdgeIdx e₂
    · have h2 : ¬ (ehMgEdgeIdx e₂ < ehMgEdgeIdx e₁) := Nat.lt_asymm h1
      simp [h1, h2]; rfl
    · by_cases h2 : ehMgEdgeIdx e₂ < ehMgEdgeIdx e₁
      · simp [h1, h2]; rfl
      · simp [h1, h2]; rfl

theorem ehMgJumpF2_isCocycle : IsWeightNegTwoCocycle EhMgGraph ehMgJumpF2 :=
  checkCocycleNegTwo_sound EhMgGraph ehMgJumpF2 (by decide)

theorem ehMgJumpF2_sqZero : SqNegTwoZero EhMgGraph ehMgJumpF2 :=
  checkSqVEE_sound EhMgGraph ehMgJumpF2 ehMgJumpF2_isCocycle (by decide)

/-- Genuine 14-dimensional `TextbookLieAlgebra Z2` on leaf-free, char-0-rigid `G6_EhMg / F_2`. -/
def ehMgJumpF2_textbookLie : TextbookLieAlgebra Z2 (GraphLieElem Z2 EhMgGraph) :=
  deformed_isTextbookLie ehMgJumpF2 ehMgJumpF2_isCocycle ehMgJumpF2_sqZero

/-! ### 8. Extended Goal E2: `k3Phi1` Characteristic-5 Rescue into `W(1; 1) ⊕ F_5` -/

/-- The 5-element finite field `F_5` (zero Mathlib). -/
inductive Z5 where
  | z0 | z1 | z2 | z3 | z4
  deriving DecidableEq, Repr

namespace Z5

def toNatVal : Z5 → Nat
  | .z0 => 0 | .z1 => 1 | .z2 => 2 | .z3 => 3 | .z4 => 4

def fromNat (k : Nat) : Z5 :=
  match k % 5 with
  | 0 => .z0 | 1 => .z1 | 2 => .z2 | 3 => .z3 | _ => .z4

def add (a b : Z5) : Z5 := fromNat (a.toNatVal + b.toNatVal)
def neg (a : Z5) : Z5 := fromNat (5 - a.toNatVal)
def sub (a b : Z5) : Z5 := fromNat (a.toNatVal + (5 - b.toNatVal))
def mul (a b : Z5) : Z5 := fromNat (a.toNatVal * b.toNatVal)
def inv : Z5 → Z5
  | .z0 => .z0 | .z1 => .z1 | .z2 => .z3 | .z3 => .z2 | .z4 => .z4

instance : Add Z5 := ⟨add⟩
instance : Neg Z5 := ⟨neg⟩
instance : Sub Z5 := ⟨sub⟩
instance : Mul Z5 := ⟨mul⟩
instance : Zero Z5 := ⟨.z0⟩
instance : One Z5 := ⟨.z1⟩

instance : CommField Z5 where
  inv := inv
  add_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  zero_add a := by cases a <;> rfl
  add_zero a := by cases a <;> rfl
  add_comm a b := by cases a <;> cases b <;> rfl
  neg_add_cancel a := by cases a <;> rfl
  sub_eq_add_neg a b := by cases a <;> cases b <;> rfl
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  mul_comm a b := by cases a <;> cases b <;> rfl
  left_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl
  right_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl
  one_ne_zero h := by cases h
  mul_inv_cancel a h := by cases a <;> first | exact absurd rfl h | rfl

end Z5

/-- Explicit 6-dimensional filtered Lie bracket `μ₀ + φ₁ + φ₂` on `K_3` over `F_5`
    integrating `k3Phi1` with 5-entry `φ₂` and `φ₃ = 0`.
    Basis indices: `0=v0, 1=v1, 2=v2, 3=e01, 4=e02, 5=e12`. -/
def k3WittF5Coeff (a b c : Fin 6) : Z5 :=
  match a.val, b.val, c.val with
  -- μ₀: [v0,v1]=e01, [v0,v2]=e02, [v1,v2]=e12
  | 0, 1, 3 => .z1 | 1, 0, 3 => .z4
  | 0, 2, 4 => .z1 | 2, 0, 4 => .z4
  | 1, 2, 5 => .z1 | 2, 1, 5 => .z4
  -- φ₁ = k3Phi1: α(v0,v1)=v2, β(v2,e02)=e01
  | 0, 1, 2 => .z1 | 1, 0, 2 => .z4
  | 2, 4, 3 => .z1 | 4, 2, 3 => .z4
  -- φ₂ (5 entries): γ(v0,e02)=4v0, γ(v0,e12)=2v1, γ(v1,e02)=2v1, γ(v2,e02)=v2, η(e02,e12)=2e12
  | 0, 4, 0 => .z4 | 4, 0, 0 => .z1
  | 0, 5, 1 => .z2 | 5, 0, 1 => .z3
  | 1, 4, 1 => .z2 | 4, 1, 1 => .z3
  | 2, 4, 2 => .z1 | 4, 2, 2 => .z4
  | 4, 5, 5 => .z2 | 5, 4, 5 => .z3
  | _, _, _ => .z0

/-- Bilinear bracket on `Fin 6 → Z5` induced by `k3WittF5Coeff`. -/
def k3WittF5Br (x y : Fin 6 → Z5) : Fin 6 → Z5 :=
  fun k => finSum (fun i : Fin 6 => finSum (fun j : Fin 6 => x i * y j * k3WittF5Coeff i j k))

private theorem k3WittF5Coeff_self (a c : Fin 6) : k3WittF5Coeff a a c = Z5.z0 := by
  revert a c; decide

private theorem k3WittF5Coeff_anti (a b c : Fin 6) : k3WittF5Coeff b a c = -(k3WittF5Coeff a b c) := by
  revert a b c; decide

private theorem k3WittF5Coeff_jacobi (a b c d : Fin 6) :
    finSum (fun u : Fin 6 => k3WittF5Coeff a b u * k3WittF5Coeff u c d) +
    finSum (fun u : Fin 6 => k3WittF5Coeff b c u * k3WittF5Coeff u a d) +
    finSum (fun u : Fin 6 => k3WittF5Coeff c a u * k3WittF5Coeff u b d) = Z5.z0 := by
  revert a b c d; decide

private theorem finSum_pair_antisymm_Z5 :
    {m : Nat} → (f : Fin m → Fin m → Z5) →
    (∀ i, f i i = 0) → (∀ i j, f j i = -(f i j)) →
    finSum (fun i => finSum (fun j => f i j)) = 0
  | 0, _, _, _ => rfl
  | _ + 1, f, hself, hanti => by
    simp only [finSum]
    rw [hself 0, CommField.zero_add]
    have hsplit :
        finSum (fun i => f i.succ 0 + finSum (fun j => f i.succ j.succ)) =
        finSum (fun i => f i.succ 0) + finSum (fun i => finSum (fun j => f i.succ j.succ)) :=
      finSum_add _ _
    rw [hsplit]
    have hih : finSum (fun i => finSum (fun j => f i.succ j.succ)) = 0 :=
      finSum_pair_antisymm_Z5 (fun i j => f i.succ j.succ) (fun i => hself i.succ)
        (fun i j => hanti i.succ j.succ)
    rw [hih, CommField.add_zero]
    have hneg : finSum (fun i => f i.succ 0) = -(finSum (fun j => f 0 j.succ)) := by
      rw [← finSum_neg]
      exact finSum_congr (fun i => hanti 0 i.succ)
    rw [hneg, CommField.add_neg_cancel]

private theorem finBr_jacobi_abstract {K : Type u} [CommField K] {m : Nat}
    (C : Fin m → Fin m → Fin m → K)
    (hJ : ∀ a b c d : Fin m,
      finSum (fun u : Fin m => C a b u * C u c d) +
      finSum (fun u : Fin m => C b c u * C u a d) +
      finSum (fun u : Fin m => C c a u * C u b d) = 0)
    (x y z : Fin m → K) (d : Fin m) :
    let br (u v : Fin m → K) (k : Fin m) : K :=
      finSum (fun i : Fin m => finSum (fun j : Fin m => u i * v j * C i j k))
    br (br x y) z d + br (br y z) x d + br (br z x) y d = 0 := by
  intro br
  have hexp : ∀ u v w : Fin m → K,
      br (br u v) w d =
      finSum (fun a : Fin m => finSum (fun b : Fin m => finSum (fun c : Fin m =>
        u a * v b * w c * finSum (fun i : Fin m => C a b i * C i c d)))) := by
    intro u v w
    change finSum (fun i : Fin m => finSum (fun j : Fin m =>
      (finSum (fun a : Fin m => finSum (fun b : Fin m => u a * v b * C a b i))) * w j * C i j d)) = _
    have hstep : ∀ i j : Fin m,
        (finSum (fun a : Fin m => finSum (fun b : Fin m => u a * v b * C a b i))) * w j * C i j d =
        finSum (fun a : Fin m => finSum (fun b : Fin m =>
          u a * v b * w j * (C a b i * C i j d))) := by
      intro i j
      rw [CommField.mul_assoc, ← finSum_mul_right]
      apply finSum_congr; intro a
      rw [← finSum_mul_right]
      apply finSum_congr; intro b
      calc (u a * v b * C a b i) * (w j * C i j d)
          = (u a * v b) * (C a b i * (w j * C i j d)) := CommField.mul_assoc _ _ _
        _ = (u a * v b) * (w j * (C a b i * C i j d)) := by
              congr 1; rw [← CommField.mul_assoc, CommField.mul_comm (C a b i) (w j), CommField.mul_assoc]
        _ = u a * v b * w j * (C a b i * C i j d) := (CommField.mul_assoc _ _ _).symm
    rw [finSum_congr (fun i => finSum_congr (fun j => hstep i j))]
    rw [finSum_swap]
    have hinner : ∀ c : Fin m,
        finSum (fun i : Fin m => finSum (fun a : Fin m => finSum (fun b : Fin m =>
          u a * v b * w c * (C a b i * C i c d)))) =
        finSum (fun a : Fin m => finSum (fun b : Fin m =>
          u a * v b * w c * finSum (fun i : Fin m => C a b i * C i c d))) := by
      intro c
      rw [finSum_swap]
      apply finSum_congr; intro a
      rw [finSum_swap]
      apply finSum_congr; intro b
      exact finSum_mul_left _ _
    rw [finSum_congr hinner]
    rw [finSum_swap]
    apply finSum_congr; intro a
    exact finSum_swap _
  have ht1 := hexp x y z
  have ht2 := hexp y z x
  have ht3 := hexp z x y
  have ht2' : br (br y z) x d =
      finSum (fun a : Fin m => finSum (fun b : Fin m => finSum (fun c : Fin m =>
        x a * y b * z c * finSum (fun i : Fin m => C b c i * C i a d)))) := by
    rw [ht2, finSum_congr (fun _ => finSum_swap _), finSum_swap]
    apply finSum_congr; intro a
    apply finSum_congr; intro b
    apply finSum_congr; intro c
    congr 1
    calc y b * z c * x a
        = x a * (y b * z c) := CommField.mul_comm _ _
      _ = x a * y b * z c := (CommField.mul_assoc _ _ _).symm
  have ht3' : br (br z x) y d =
      finSum (fun a : Fin m => finSum (fun b : Fin m => finSum (fun c : Fin m =>
        x a * y b * z c * finSum (fun i : Fin m => C c a i * C i b d)))) := by
    rw [ht3, finSum_swap, finSum_congr (fun _ => finSum_swap _)]
    apply finSum_congr; intro a
    apply finSum_congr; intro b
    apply finSum_congr; intro c
    congr 1
    calc z c * x a * y b
        = x a * z c * y b := by rw [CommField.mul_comm (z c) (x a)]
      _ = x a * (z c * y b) := CommField.mul_assoc _ _ _
      _ = x a * (y b * z c) := by rw [CommField.mul_comm (z c) (y b)]
      _ = x a * y b * z c := (CommField.mul_assoc _ _ _).symm
  rw [ht1, ht2', ht3', ← finSum_add, ← finSum_add]
  apply finSum_eq_zero; intro a
  rw [← finSum_add, ← finSum_add]
  apply finSum_eq_zero; intro b
  rw [← finSum_add, ← finSum_add]
  apply finSum_eq_zero; intro c
  rw [← CommField.left_distrib, ← CommField.left_distrib, hJ a b c d, CommField.mul_zero]

/-- `k3WittF5Br` defines a genuine 6-dimensional `TextbookLieAlgebra Z5 (Fin 6 → Z5)`
    integrating `k3Phi1` over `F_5` (with `φ₃ = 0`). -/
def k3WittF5_textbookLie : TextbookLieAlgebra Z5 (Fin 6 → Z5) where
  add x y i := x i + y i
  neg x i := -(x i)
  zero _ := Z5.z0
  smul c x i := c * x i
  bracket := k3WittF5Br
  add_assoc x y z := funext fun i => CommField.add_assoc (x i) (y i) (z i)
  zero_add x := funext fun i => CommField.zero_add (x i)
  add_comm x y := funext fun i => CommField.add_comm (x i) (y i)
  neg_add_cancel x := funext fun i => CommField.neg_add_cancel (x i)
  smul_add c x y := funext fun i => CommField.left_distrib c (x i) (y i)
  add_smul c d x := funext fun i => CommField.right_distrib c d (x i)
  mul_smul c d x := funext fun i => CommField.mul_assoc c d (x i)
  one_smul x := funext fun i => CommField.one_mul (x i)
  bracket_add_left x y z := by
    funext k; unfold k3WittF5Br
    rw [← finSum_add]; apply finSum_congr; intro i
    rw [← finSum_add]; apply finSum_congr; intro j
    rw [CommField.right_distrib, CommField.right_distrib]
  bracket_add_right x y z := by
    funext k; unfold k3WittF5Br
    rw [← finSum_add]; apply finSum_congr; intro i
    rw [← finSum_add]; apply finSum_congr; intro j
    rw [CommField.left_distrib, CommField.right_distrib]
  bracket_smul_left c x y := by
    funext k; unfold k3WittF5Br
    rw [← finSum_mul_left]; apply finSum_congr; intro i
    rw [← finSum_mul_left]; apply finSum_congr; intro j
    rw [CommField.mul_assoc, CommField.mul_assoc, ← CommField.mul_assoc (x i) (y j)]
  bracket_smul_right c x y := by
    funext k; unfold k3WittF5Br
    rw [← finSum_mul_left]; apply finSum_congr; intro i
    rw [← finSum_mul_left]; apply finSum_congr; intro j
    rw [← CommField.mul_assoc (x i) c (y j), CommField.mul_comm (x i) c,
        CommField.mul_assoc, CommField.mul_assoc, ← CommField.mul_assoc (x i) (y j)]
  bracket_self x := by
    funext k; unfold k3WittF5Br
    exact finSum_pair_antisymm_Z5 (fun i j => x i * x j * k3WittF5Coeff i j k)
      (fun a => by rw [k3WittF5Coeff_self]; exact CommField.mul_zero _)
      (fun a b => by
        rw [k3WittF5Coeff_anti, CommField.mul_neg, CommField.mul_comm (x b) (x a)])
  jacobi x y z := by
    funext d
    exact finBr_jacobi_abstract k3WittF5Coeff k3WittF5Coeff_jacobi x y z d

/-- Explicit isomorphism of `k3WittF5_textbookLie` with `W(1; 1) ⊕ F_5`:
    `e_{-1} = v0`, `e_0 = 4 e02`, `e_1 = 3(v2 + e01)`, `e_2 = 4 v1`, `e_3 = 3 e12`
    satisfy every Witt bracket `[e_i, e_j] = (j - i) e_{i+j}` (and `0` for `i + j ≥ 4`),
    while `z = e01` is central and linearly independent of `W(1; 1)`. -/
theorem k3WittF5_is_witt_direct_sum :
    let A := k3WittF5_textbookLie
    let eM1 : Fin 6 → Z5 := fun i => if i.val = 0 then .z1 else .z0
    let e0  : Fin 6 → Z5 := fun i => if i.val = 4 then .z4 else .z0
    let e1  : Fin 6 → Z5 := fun i => if i.val = 2 ∨ i.val = 3 then .z3 else .z0
    let e2  : Fin 6 → Z5 := fun i => if i.val = 1 then .z4 else .z0
    let e3  : Fin 6 → Z5 := fun i => if i.val = 5 then .z3 else .z0
    let z   : Fin 6 → Z5 := fun i => if i.val = 3 then .z1 else .z0
    A.bracket e0 eM1 = A.smul Z5.z4 eM1 ∧
    A.bracket e0 e1  = e1 ∧
    A.bracket e0 e2  = A.smul Z5.z2 e2 ∧
    A.bracket e0 e3  = A.smul Z5.z3 e3 ∧
    A.bracket eM1 e1 = A.smul Z5.z2 e0 ∧
    A.bracket eM1 e2 = A.smul Z5.z3 e1 ∧
    A.bracket eM1 e3 = A.smul Z5.z4 e2 ∧
    A.bracket e1 e2  = e3 ∧
    A.bracket e1 e3  = A.zero ∧
    A.bracket e2 e3  = A.zero ∧
    (∀ k : Fin 6, A.bracket z (fun i => if i = k then .z1 else .z0) = A.zero) := by
  have heq : ∀ x y : Fin 6 → Z5, (forallFin fun i => decide (x i = y i)) = true → x = y := by
    intro x y h; funext i; exact of_decide_eq_true (forallFin_sound h i)
  have hcen :
      (forallFin fun k : Fin 6 =>
        forallFin fun i : Fin 6 =>
          decide (k3WittF5_textbookLie.bracket (fun j => if j.val = 3 then .z1 else .z0)
            (fun j => if j = k then .z1 else .z0) i = k3WittF5_textbookLie.zero i)) = true := by
    decide
  refine ⟨heq _ _ (by decide), heq _ _ (by decide), heq _ _ (by decide), heq _ _ (by decide),
          heq _ _ (by decide), heq _ _ (by decide), heq _ _ (by decide), heq _ _ (by decide),
          heq _ _ (by decide), heq _ _ (by decide), ?_⟩
  intro k
  exact heq _ _ (forallFin_sound hcen k)

end GraphDeform
