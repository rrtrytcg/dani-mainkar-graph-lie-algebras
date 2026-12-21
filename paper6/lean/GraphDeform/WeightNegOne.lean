import GraphDeform.WeightNegTwo

/-!
# Theorem 3: Unconditional All-`n` Weight-(-1) Primary Obstruction Dichotomy

Proves unconditionally over EVERY commutative field `K` (arbitrary characteristic,
including char 2 and char 3) and for ALL `n`:
1. `K_2` (`n = 2`): every weight-(-1) cochain has `Sq(φ) ∈ B^3_{-2}` (`H^3_{-2}(n_{K_2}) = 0`).
2. `P_3` (`n = 3`): explicit 2-entry cross-term cocycle + 3-term dual functional
   pairing to `1 ≠ 0`.
3. Case A (`ν(G) ≥ 2`, two vertex-disjoint edges): explicit 2-entry pure-`β`
   cocycle + 1-term dual functional pairing to `1 ≠ 0`.
4. Case B (`G ≅ S_{n-1}`, star with `n ≥ 4`): explicit 2-entry pure-`β` cocycle
   + 2-term dual functional pairing to `±1 ≠ 0`.
5. Combinatorial dichotomy (`thm3_all_n_ge_four`): EVERY graph on `n ≥ 4` vertices
   with `δ(G) ≥ 1` has an obstructed weight-(-1) cocycle over EVERY field `K`.
-/

namespace GraphDeform

universe u

/-- A weight-(-1) alternating 2-cochain `φ = (α, β) ∈ C^2_{-1}(n_G, n_G)`. -/
structure WeightNegOneCochain (K : Type u) [CommField K] {n : Nat} (G : SimpleGraph n) where
  alpha : Fin n → Fin n → Fin n → K
  alpha_self : ∀ a w, alpha a a w = 0
  alpha_antisymm : ∀ a b w, alpha b a w = -(alpha a b w)
  beta : Fin n → G.Edge → G.Edge → K

/-- Signed evaluation of `β(v_c, [v_a, v_b]_0)` on edge `e'`. -/
def signedBeta {K : Type u} [CommField K] {n : Nat} {G : SimpleGraph n}
    (φ : WeightNegOneCochain K G) (c a b : Fin n) (e' : G.Edge) : K :=
  if h1 : a.val < b.val ∧ G.adj a b = true then
    φ.beta c ⟨(a, b), h1⟩ e'
  else if h2 : b.val < a.val ∧ G.adj b a = true then
    -(φ.beta c ⟨(b, a), h2⟩ e')
  else 0

/-- Coordinate `e'`-component of `[v_a, α(v_b, v_c)]_0`. -/
def brVAlpha {K : Type u} [CommField K] {n : Nat} {G : SimpleGraph n}
    (φ : WeightNegOneCochain K G) (a b c : Fin n) (e' : G.Edge) : K :=
  (if e'.val.1 = a then φ.alpha b c e'.val.2 else 0) -
  (if e'.val.2 = a then φ.alpha b c e'.val.1 else 0)

/-- Weight-(-1) CE cocycle condition `d^2(φ) = 0` in `C^3_{-1}(n_G, n_G)`. -/
def IsWeightNegOneCocycle {K : Type u} [CommField K] {n : Nat} (G : SimpleGraph n)
    (φ : WeightNegOneCochain K G) : Prop :=
  ∀ a b c : Fin n, ∀ e' : G.Edge,
    brVAlpha φ a b c e' + brVAlpha φ b c a e' + brVAlpha φ c a b e' +
    signedBeta φ c a b e' + signedBeta φ a b c e' + signedBeta φ b c a e' = 0

/-- Weight-(-2) 3-cochain `ω ∈ C^3_{-2}(n_G, n_G)` split into `V×V×V → V` and `V×V×E → E`. -/
structure Cochain3NegTwo (K : Type u) [CommField K] {n : Nat} (G : SimpleGraph n) where
  vvv : Fin n → Fin n → Fin n → Fin n → K
  vve : Fin n → Fin n → G.Edge → G.Edge → K

/-- Gerstenhaber square `Sq(φ) ∈ C^3_{-2}(n_G, n_G)` of a weight-(-1) cochain `φ`. -/
def sqNegOne {K : Type u} [CommField K] {n : Nat} (G : SimpleGraph n)
    (φ : WeightNegOneCochain K G) : Cochain3NegTwo K G where
  vvv a b c w :=
    finSum (fun u => φ.alpha a b u * φ.alpha u c w) +
    finSum (fun u => φ.alpha b c u * φ.alpha u a w) +
    finSum (fun u => φ.alpha c a u * φ.alpha u b w)
  vve a b e e' :=
    finSum (fun u => φ.alpha a b u * φ.beta u e e') +
    edgeSum G (fun em => φ.beta a e em * φ.beta b em e') -
    edgeSum G (fun em => φ.beta b e em * φ.beta a em e')

/-- Weight-(-2) CE coboundary `d^2_{-2}(ψ) ∈ C^3_{-2}(n_G, n_G)`. -/
def d2NegTwo {K : Type u} [CommField K] {n : Nat} (G : SimpleGraph n)
    (ψ : WeightNegTwoCochain K G) : Cochain3NegTwo K G where
  vvv a b c w :=
    signedGamma ψ c a b w + signedGamma ψ a b c w + signedGamma ψ b c a w
  vve a b e e' :=
    brVGamma ψ a b e e' - brVGamma ψ b a e e' - signedEta ψ a b e e'

/-- `ω ∈ B^3_{-2}(n_G, n_G)` iff `ω = d^2_{-2}(ψ)` for some weight-(-2) cochain `ψ`. -/
def IsCoboundaryNegTwo {K : Type u} [CommField K] {n : Nat} (G : SimpleGraph n)
    (ω : Cochain3NegTwo K G) : Prop :=
  ∃ ψ : WeightNegTwoCochain K G,
    (∀ a b c w, (d2NegTwo G ψ).vvv a b c w = ω.vvv a b c w) ∧
    (∀ a b e e', (d2NegTwo G ψ).vve a b e e' = ω.vve a b e e')

/-! ### Part 1: Boundary Case `K_2` (Unobstructed over EVERY field `K`) -/

def K2Graph : SimpleGraph 2 where
  adj u v := u != v
  symm := by decide
  loopless := by decide

/-- For `K_2`, `Sq(φ)` is ALWAYS a coboundary (`H^3_{-2}(n_{K_2}) = 0`) over EVERY field `K`:
    the explicit primitive `ψ` with `γ(v_1, e) = (sq.vve 0 1 e e) · v_1` satisfies `d^2(ψ) = Sq(φ)`. -/
theorem thm3_K2_unobstructed {K : Type u} [CommField K]
    (φ : WeightNegOneCochain K K2Graph) :
    IsCoboundaryNegTwo K2Graph (sqNegOne K2Graph φ) := by
  let v0 : Fin 2 := ⟨0, by decide⟩
  let v1 : Fin 2 := ⟨1, by decide⟩
  let e01 : K2Graph.Edge := ⟨(v0, v1), by decide⟩
  have hedge_unique : ∀ e : K2Graph.Edge, e = e01 := by
    rintro ⟨⟨a, b⟩, hab, _⟩
    apply Subtype.ext
    match a, b, hab with
    | ⟨0, _⟩, ⟨1, _⟩, _ => rfl
    | ⟨0, _⟩, ⟨0, _⟩, h => simp at h
    | ⟨1, _⟩, ⟨0, _⟩, h => simp at h
    | ⟨1, _⟩, ⟨1, _⟩, h => simp at h
  let c : K := (sqNegOne K2Graph φ).vve v0 v1 e01 e01
  let ψ : WeightNegTwoCochain K K2Graph := {
    gamma := fun b _ w => if b = v1 ∧ w = v1 then c else 0
    eta := fun _ _ _ => 0
    eta_self := fun _ _ => rfl
    eta_antisymm := fun _ _ _ => CommField.neg_zero.symm
  }
  refine ⟨ψ, ?_, ?_⟩
  · intro a b d w
    have hfin2_eq : ∀ x y z : Fin 2, x = y ∨ y = z ∨ x = z := by
      intro x y z
      match x, y, z with
      | ⟨0, _⟩, ⟨0, _⟩, _ => exact Or.inl rfl
      | ⟨1, _⟩, ⟨1, _⟩, _ => exact Or.inl rfl
      | ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩ => exact Or.inr (Or.inl rfl)
      | ⟨1, _⟩, ⟨0, _⟩, ⟨0, _⟩ => exact Or.inr (Or.inl rfl)
      | ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩ => exact Or.inr (Or.inr rfl)
      | ⟨1, _⟩, ⟨0, _⟩, ⟨1, _⟩ => exact Or.inr (Or.inr rfl)
    have hd_vvv : (d2NegTwo K2Graph ψ).vvv a b d w = 0 := by
      simp only [d2NegTwo]
      have hself : ∀ p q : Fin 2,
          signedGamma ψ q p p w + signedGamma ψ p p q w + signedGamma ψ p q p w = 0 := by
        intro p q
        have h0 : signedGamma ψ q p p w = 0 := by
          unfold signedGamma
          have hlt : ¬ (p.val < p.val ∧ K2Graph.adj p p = true) := fun h => Nat.lt_irrefl p.val h.1
          rw [dite_false_eq hlt, dite_false_eq hlt]
        rw [h0, CommField.zero_add, signedGamma_antisymm ψ p p q w, CommField.add_neg_cancel]
      rcases hfin2_eq a b d with rfl | rfl | rfl
      · exact hself a d
      · calc signedGamma ψ b a b w + signedGamma ψ a b b w + signedGamma ψ b b a w
            = signedGamma ψ a b b w + signedGamma ψ b b a w + signedGamma ψ b a b w := by
              rw [CommField.add_comm (signedGamma ψ b a b w), CommField.add_assoc,
                  CommField.add_comm (signedGamma ψ b a b w), ← CommField.add_assoc]
          _ = 0 := hself b a
      · calc signedGamma ψ a a b w + signedGamma ψ a b a w + signedGamma ψ b a a w
            = signedGamma ψ b a a w + signedGamma ψ a a b w + signedGamma ψ a b a w := by
              rw [CommField.add_comm _ (signedGamma ψ b a a w), ← CommField.add_assoc]
          _ = 0 := hself a b
    have hs_vvv : (sqNegOne K2Graph φ).vvv a b d w = 0 := by
      have hself : ∀ p q : Fin 2,
          finSum (fun u => φ.alpha p p u * φ.alpha u q w) +
          finSum (fun u => φ.alpha p q u * φ.alpha u p w) +
          finSum (fun u => φ.alpha q p u * φ.alpha u p w) = 0 := by
        intro p q
        have h1 : finSum (fun u => φ.alpha p p u * φ.alpha u q w) = 0 :=
          finSum_eq_zero (fun u => by rw [φ.alpha_self, CommField.zero_mul])
        have h23 : finSum (fun u => φ.alpha p q u * φ.alpha u p w) +
                   finSum (fun u => φ.alpha q p u * φ.alpha u p w) = 0 := by
          rw [← finSum_add]
          exact finSum_eq_zero (fun u => by
            rw [φ.alpha_antisymm p q u, CommField.neg_mul, CommField.add_neg_cancel])
        rw [h1, CommField.zero_add, h23]
      simp only [sqNegOne]
      rcases hfin2_eq a b d with rfl | rfl | rfl
      · exact hself a d
      · calc finSum (fun u => φ.alpha a b u * φ.alpha u b w) +
             finSum (fun u => φ.alpha b b u * φ.alpha u a w) +
             finSum (fun u => φ.alpha b a u * φ.alpha u b w)
            = finSum (fun u => φ.alpha b b u * φ.alpha u a w) +
              finSum (fun u => φ.alpha b a u * φ.alpha u b w) +
              finSum (fun u => φ.alpha a b u * φ.alpha u b w) := by
                rw [CommField.add_comm (finSum (fun u => φ.alpha a b u * φ.alpha u b w)),
                    CommField.add_assoc,
                    CommField.add_comm (finSum (fun u => φ.alpha a b u * φ.alpha u b w)),
                    ← CommField.add_assoc]
          _ = 0 := hself b a
      · calc finSum (fun u => φ.alpha a b u * φ.alpha u a w) +
             finSum (fun u => φ.alpha b a u * φ.alpha u a w) +
             finSum (fun u => φ.alpha a a u * φ.alpha u b w)
            = finSum (fun u => φ.alpha a a u * φ.alpha u b w) +
              finSum (fun u => φ.alpha a b u * φ.alpha u a w) +
              finSum (fun u => φ.alpha b a u * φ.alpha u a w) := by
                rw [CommField.add_comm _ (finSum (fun u => φ.alpha a a u * φ.alpha u b w)),
                    ← CommField.add_assoc]
          _ = 0 := hself a b
    exact hd_vvv.trans hs_vvv.symm
  · intro a b e e'
    rw [hedge_unique e, hedge_unique e']
    have hs_self : ∀ x : Fin 2, (sqNegOne K2Graph φ).vve x x e01 e01 = 0 := by
      intro x; simp only [sqNegOne]
      have hα : finSum (fun u => φ.alpha x x u * φ.beta u e01 e01) = 0 :=
        finSum_eq_zero (fun u => by rw [φ.alpha_self, CommField.zero_mul])
      rw [hα, CommField.zero_add, CommField.sub_self]
    have hs_anti : (sqNegOne K2Graph φ).vve v1 v0 e01 e01 = -c := by
      change (sqNegOne K2Graph φ).vve v1 v0 e01 e01 = -((sqNegOne K2Graph φ).vve v0 v1 e01 e01)
      simp only [sqNegOne]
      have hα : finSum (fun u => φ.alpha v1 v0 u * φ.beta u e01 e01) =
          -(finSum (fun u => φ.alpha v0 v1 u * φ.beta u e01 e01)) := by
        rw [← finSum_neg]
        apply finSum_congr; intro u
        rw [φ.alpha_antisymm v0 v1 u, CommField.neg_mul]
      rw [hα, CommField.sub_eq_add_neg, CommField.sub_eq_add_neg, CommField.neg_add,
          CommField.neg_add, CommField.neg_neg, CommField.add_assoc,
          CommField.add_comm (edgeSum K2Graph (fun em => φ.beta v1 e01 em * φ.beta v0 em e01)),
          ← CommField.add_assoc]
    match a, b with
    | ⟨0, _⟩, ⟨0, _⟩ =>
      rw [hs_self]
      unfold d2NegTwo brVGamma signedEta
      simp [ψ, e01, v0, v1, K2Graph, CommField.sub_self]
    | ⟨0, _⟩, ⟨1, _⟩ =>
      change (d2NegTwo K2Graph ψ).vve v0 v1 e01 e01 = c
      unfold d2NegTwo brVGamma signedEta
      simp [ψ, e01, v0, v1, K2Graph, CommField.sub_zero, CommField.sub_self]
    | ⟨1, _⟩, ⟨0, _⟩ =>
      change (d2NegTwo K2Graph ψ).vve v1 v0 e01 e01 = (sqNegOne K2Graph φ).vve v1 v0 e01 e01
      rw [hs_anti]
      unfold d2NegTwo brVGamma signedEta
      simp [ψ, e01, v0, v1, K2Graph, CommField.sub_zero, CommField.zero_sub, CommField.neg_zero]
    | ⟨1, _⟩, ⟨1, _⟩ =>
      rw [hs_self]
      unfold d2NegTwo brVGamma signedEta
      simp [ψ, e01, v0, v1, K2Graph, CommField.sub_self]

/-! ### Part 2: Boundary Case `P_3` (Obstructed over EVERY field `K`) -/

def P3Graph : SimpleGraph 3 where
  adj u v :=
    match u.val, v.val with
    | 0, 1 | 1, 0 | 1, 2 | 2, 1 => true
    | _, _ => false
  symm := by decide
  loopless := by decide

/-- Minimal 2-entry weight-(-1) cocycle on `P_3`: `α(v_0, v_2) = v_1`, `β(v_1, e_{01}) = e_{01}`. -/
def P3Witness {K : Type u} [CommField K] : WeightNegOneCochain K P3Graph where
  alpha a b w :=
    if a.val = 0 ∧ b.val = 2 ∧ w.val = 1 then 1
    else if a.val = 2 ∧ b.val = 0 ∧ w.val = 1 then -1
    else 0
  alpha_self := by
    intro a w
    match a with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => simp
  alpha_antisymm := by
    intro a b w
    match a, b, w with
    | ⟨0, _⟩, ⟨2, _⟩, ⟨1, _⟩ => simp
    | ⟨2, _⟩, ⟨0, _⟩, ⟨1, _⟩ => simp [CommField.neg_neg]
    | ⟨0, _⟩, ⟨0, _⟩, _ | ⟨0, _⟩, ⟨1, _⟩, _ | ⟨0, _⟩, ⟨2, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨2, _⟩, ⟨2, _⟩
    | ⟨1, _⟩, ⟨0, _⟩, _ | ⟨1, _⟩, ⟨1, _⟩, _ | ⟨1, _⟩, ⟨2, _⟩, _
    | ⟨2, _⟩, ⟨0, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨0, _⟩, ⟨2, _⟩ | ⟨2, _⟩, ⟨1, _⟩, _ | ⟨2, _⟩, ⟨2, _⟩, _ =>
      simp [CommField.neg_zero]
  beta a e e' :=
    if a.val = 1 ∧ e.val.1.val = 0 ∧ e.val.2.val = 1 ∧ e'.val.1.val = 0 ∧ e'.val.2.val = 1
    then 1 else 0

theorem P3Witness_isCocycle {K : Type u} [CommField K] :
    IsWeightNegOneCocycle P3Graph (P3Witness (K := K)) := by
  intro a b c e'
  -- Every edge e' of P_3 is either (0, 1) or (1, 2)
  have he' : e' = ⟨(⟨0, by decide⟩, ⟨1, by decide⟩), by decide⟩ ∨
             e' = ⟨(⟨1, by decide⟩, ⟨2, by decide⟩), by decide⟩ := by
    rcases e' with ⟨⟨u, v⟩, huv, hadj⟩
    match u, v, huv, hadj with
    | ⟨0, _⟩, ⟨1, _⟩, _, _ => exact Or.inl rfl
    | ⟨1, _⟩, ⟨2, _⟩, _, _ => exact Or.inr rfl
    | ⟨0, _⟩, ⟨0, _⟩, h, _ | ⟨1, _⟩, ⟨0, _⟩, h, _ | ⟨1, _⟩, ⟨1, _⟩, h, _
    | ⟨2, _⟩, ⟨0, _⟩, h, _ | ⟨2, _⟩, ⟨1, _⟩, h, _ | ⟨2, _⟩, ⟨2, _⟩, h, _ => simp at h
    | ⟨0, _⟩, ⟨2, _⟩, _, ha => cases ha
  -- Simplify by matching (a, b, c) ∈ Fin 3^3 and the 2 edges
  rcases he' with rfl | rfl <;>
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
      simp [brVAlpha, signedBeta, P3Witness, P3Graph,
            CommField.zero_add, CommField.add_zero, CommField.sub_zero, CommField.zero_sub,
            CommField.sub_self, CommField.neg_zero, CommField.neg_neg,
            CommField.add_neg_cancel, CommField.neg_add_cancel]

theorem thm3_P3_obstructed {K : Type u} [CommField K] :
    ∃ φ : WeightNegOneCochain K P3Graph,
      IsWeightNegOneCocycle P3Graph φ ∧ ¬ IsCoboundaryNegTwo P3Graph (sqNegOne P3Graph φ) := by
  refine ⟨P3Witness, P3Witness_isCocycle, ?_⟩
  rintro ⟨ψ, hvvv, hvve⟩
  let v0 : Fin 3 := ⟨0, by decide⟩
  let v1 : Fin 3 := ⟨1, by decide⟩
  let v2 : Fin 3 := ⟨2, by decide⟩
  let e01 : P3Graph.Edge := ⟨(v0, v1), by decide⟩
  let e12 : P3Graph.Edge := ⟨(v1, v2), by decide⟩
  have h1 := hvve v0 v2 e01 e01
  have h2 := hvve v0 v2 e12 e12
  have h3 := hvvv v0 v1 v2 v1
  have hd1 : (d2NegTwo P3Graph ψ).vve v0 v2 e01 e01 = ψ.gamma v2 e01 v1 := by
    simp [d2NegTwo, brVGamma, signedEta, P3Graph, v0, v1, v2, e01, CommField.sub_zero]
  have hd2 : (d2NegTwo P3Graph ψ).vve v0 v2 e12 e12 = ψ.gamma v0 e12 v1 := by
    simp [d2NegTwo, brVGamma, signedEta, P3Graph, v0, v1, v2, e12,
          CommField.sub_zero, CommField.zero_sub, CommField.neg_neg]
  have hd3 : (d2NegTwo P3Graph ψ).vvv v0 v1 v2 v1 = ψ.gamma v2 e01 v1 + ψ.gamma v0 e12 v1 := by
    simp [d2NegTwo, signedGamma, P3Graph, v0, v1, v2, e01, e12, CommField.add_zero]
  have hs1 : (sqNegOne P3Graph (P3Witness (K := K))).vve v0 v2 e01 e01 = 1 := by
    have ha : finSum (fun u : Fin 3 => (P3Witness (K := K)).alpha v0 v2 u * (P3Witness (K := K)).beta u e01 e01) = 1 := by
      simp [finSum, P3Witness, v0, v1, v2, e01, CommField.zero_mul, CommField.one_mul,
            CommField.zero_add, CommField.add_zero]
    have hb1 : edgeSum P3Graph (fun em => (P3Witness (K := K)).beta v0 e01 em * (P3Witness (K := K)).beta v2 em e01) = 0 :=
      edgeSum_eq_zero (fun em => by simp [P3Witness, v0, CommField.zero_mul])
    have hb2 : edgeSum P3Graph (fun em => (P3Witness (K := K)).beta v2 e01 em * (P3Witness (K := K)).beta v0 em e01) = 0 :=
      edgeSum_eq_zero (fun em => by simp [P3Witness, v2, CommField.zero_mul])
    simp only [sqNegOne]
    rw [ha, hb1, hb2, CommField.add_zero, CommField.sub_zero]
  have hs2 : (sqNegOne P3Graph (P3Witness (K := K))).vve v0 v2 e12 e12 = 0 := by
    have ha : finSum (fun u : Fin 3 => (P3Witness (K := K)).alpha v0 v2 u * (P3Witness (K := K)).beta u e12 e12) = 0 := by
      simp [finSum, P3Witness, v0, v2, e12, CommField.mul_zero, CommField.zero_add]
    have hb1 : edgeSum P3Graph (fun em => (P3Witness (K := K)).beta v0 e12 em * (P3Witness (K := K)).beta v2 em e12) = 0 :=
      edgeSum_eq_zero (fun em => by simp [P3Witness, v0, CommField.zero_mul])
    have hb2 : edgeSum P3Graph (fun em => (P3Witness (K := K)).beta v2 e12 em * (P3Witness (K := K)).beta v0 em e12) = 0 :=
      edgeSum_eq_zero (fun em => by simp [P3Witness, v2, CommField.zero_mul])
    simp only [sqNegOne]
    rw [ha, hb1, hb2, CommField.add_zero, CommField.sub_zero]
  have hs3 : (sqNegOne P3Graph (P3Witness (K := K))).vvv v0 v1 v2 v1 = 0 := by
    simp [sqNegOne, finSum, P3Witness, v0, v1, v2,
          CommField.zero_mul, CommField.mul_zero, CommField.zero_add, CommField.add_zero]
  rw [hd1, hs1] at h1
  rw [hd2, hs2] at h2
  rw [hd3, hs3] at h3
  rw [h1, h2, CommField.add_zero] at h3
  exact CommField.one_ne_zero h3

/-! ### Part 3: Case A (`ν(G) ≥ 2`, Two Vertex-Disjoint Edges) -/

section CaseA

variable {K : Type u} [CommField K] {n : Nat} (G : SimpleGraph n)

/-- Pure-`β` 2-entry witness for any graph with two vertex-disjoint edges `e₁ = (a, b)` and `e₂ = (c, d)`:
    `β(v_a, e₁) = e₁`, `β(v_b, e₁) = e₂`. -/
def caseAWitness (e₁ e₂ : G.Edge) : WeightNegOneCochain K G where
  alpha _ _ _ := 0
  alpha_self _ _ := rfl
  alpha_antisymm _ _ _ := CommField.neg_zero.symm
  beta v e e' :=
    if e = e₁ then
      (if v = e₁.val.1 ∧ e' = e₁ then 1 else 0) +
      (if v = e₁.val.2 ∧ e' = e₂ then 1 else 0)
    else 0

theorem caseAWitness_isCocycle (e₁ e₂ : G.Edge) :
    IsWeightNegOneCocycle G (caseAWitness (K := K) G e₁ e₂) := by
  intro x y z e'
  have hbr0 : ∀ p q r, brVAlpha (caseAWitness (K := K) G e₁ e₂) p q r e' = 0 := by
    intro p q r; simp [brVAlpha, caseAWitness, CommField.sub_self]
  rw [hbr0 x y z, hbr0 y z x, hbr0 z x y, CommField.zero_add, CommField.zero_add, CommField.zero_add]
  have hs_anti : ∀ c p q, signedBeta (caseAWitness (K := K) G e₁ e₂) c q p e' =
      -(signedBeta (caseAWitness (K := K) G e₁ e₂) c p q e') := by
    intro c p q; unfold signedBeta
    by_cases h1 : p.val < q.val ∧ G.adj p q = true
    · have h2 : ¬ (q.val < p.val ∧ G.adj q p = true) := fun h => Nat.lt_asymm h1.1 h.1
      rw [dite_true_eq h1, dite_false_eq h2, dite_true_eq h1]
    · by_cases h2 : q.val < p.val ∧ G.adj q p = true
      · rw [dite_true_eq h2, dite_false_eq h1, dite_true_eq h2, CommField.neg_neg]
      · rw [dite_false_eq h2, dite_false_eq h1, dite_false_eq h1, dite_false_eq h2, CommField.neg_zero]
  have hs_self : ∀ c p, signedBeta (caseAWitness (K := K) G e₁ e₂) c p p e' = 0 := by
    intro c p; unfold signedBeta
    have h : ¬ (p.val < p.val ∧ G.adj p p = true) := fun hp => Nat.lt_irrefl p.val hp.1
    rw [dite_false_eq h, dite_false_eq h]
  have hs_distinct : ∀ c p q, c ≠ p → c ≠ q →
      signedBeta (caseAWitness (K := K) G e₁ e₂) c p q e' = 0 := by
    intro c p q hcp hcq
    unfold signedBeta
    split
    · rename_i h1
      simp only [caseAWitness]
      by_cases he : (⟨(p, q), h1⟩ : G.Edge) = e₁
      · rw [← he]
        have h1' : ¬ (c = p ∧ e' = ⟨(p, q), h1⟩) := fun h => hcp h.1
        have h2' : ¬ (c = q ∧ e' = e₂) := fun h => hcq h.1
        rw [ite_true_eq rfl, ite_false_eq h1', ite_false_eq h2', CommField.zero_add]
      · rw [ite_false_eq he]
    · split
      · rename_i _ h2
        simp only [caseAWitness]
        by_cases he : (⟨(q, p), h2⟩ : G.Edge) = e₁
        · rw [← he]
          have h1' : ¬ (c = q ∧ e' = ⟨(q, p), h2⟩) := fun h => hcq h.1
          have h2' : ¬ (c = p ∧ e' = e₂) := fun h => hcp h.1
          rw [ite_true_eq rfl, ite_false_eq h1', ite_false_eq h2', CommField.zero_add, CommField.neg_zero]
        · rw [ite_false_eq he, CommField.neg_zero]
      · rfl
  by_cases hxy : x = y
  · subst hxy
    rw [hs_self, CommField.zero_add, hs_anti x x z, CommField.add_neg_cancel]
  · by_cases hyz : y = z
    · subst hyz
      rw [hs_self, CommField.add_zero, hs_anti y x y, CommField.add_neg_cancel]
    · by_cases hzx : z = x
      · subst hzx
        rw [hs_self, CommField.add_zero, hs_anti z z y, CommField.add_neg_cancel]
      · rw [hs_distinct z x y hzx (Ne.symm hyz),
            hs_distinct x y z hxy (Ne.symm hzx),
            hs_distinct y z x hyz (Ne.symm hxy),
            CommField.zero_add, CommField.zero_add]

/-- Theorem 3, Case A: Any graph `G` with two vertex-disjoint edges `e₁`, `e₂` admits an
    obstructed weight-(-1) cocycle over EVERY commutative field `K`, certified by the
    1-term dual functional `ω ↦ ω.vve e₁.1 e₁.2 e₁ e₂`. -/
theorem thm3_caseA_disjoint_edges (e₁ e₂ : G.Edge)
    (hd1 : e₁.val.1 ≠ e₂.val.1) (hd2 : e₁.val.1 ≠ e₂.val.2)
    (hd3 : e₁.val.2 ≠ e₂.val.1) (hd4 : e₁.val.2 ≠ e₂.val.2) :
    ∃ φ : WeightNegOneCochain K G,
      IsWeightNegOneCocycle G φ ∧ ¬ IsCoboundaryNegTwo G (sqNegOne G φ) := by
  have hene : e₁ ≠ e₂ := fun heq => hd1 (congrArg (fun e => e.val.1) heq)
  have ha_ne_b : e₁.val.1 ≠ e₁.val.2 := fun h => Nat.ne_of_lt e₁.property.1 (congrArg Fin.val h)
  refine ⟨caseAWitness G e₁ e₂, caseAWitness_isCocycle G e₁ e₂, ?_⟩
  rintro ⟨ψ, _, hvve⟩
  have h := hvve e₁.val.1 e₁.val.2 e₁ e₂
  have hlhs : (d2NegTwo G ψ).vve e₁.val.1 e₁.val.2 e₁ e₂ = 0 := by
    simp only [d2NegTwo, brVGamma, signedEta]
    rw [ite_false_eq (Ne.symm hd1), ite_false_eq (Ne.symm hd2),
        ite_false_eq (Ne.symm hd3), ite_false_eq (Ne.symm hd4),
        dite_true_eq e₁.property, ψ.eta_self,
        CommField.sub_self, CommField.sub_self]
  have hrhs : (sqNegOne G (caseAWitness (K := K) G e₁ e₂)).vve e₁.val.1 e₁.val.2 e₁ e₂ = 1 := by
    simp only [sqNegOne]
    have hα : finSum (fun u => (caseAWitness (K := K) G e₁ e₂).alpha e₁.val.1 e₁.val.2 u *
        (caseAWitness (K := K) G e₁ e₂).beta u e₁ e₂) = 0 :=
      finSum_eq_zero (fun u => by simp [caseAWitness, CommField.zero_mul])
    have hβ1 : edgeSum G (fun em => (caseAWitness (K := K) G e₁ e₂).beta e₁.val.1 e₁ em *
        (caseAWitness (K := K) G e₁ e₂).beta e₁.val.2 em e₂) = 1 := by
      refine Eq.trans ?_ (edgeSum_ite_eq e₁ (1 : K))
      apply edgeSum_congr; intro em
      by_cases hem : em = e₁
      · subst hem
        simp [caseAWitness, ha_ne_b, Ne.symm ha_ne_b,
              CommField.add_zero, CommField.zero_add, CommField.one_mul]
      · simp [caseAWitness, hem, CommField.mul_zero]
    have hβ2 : edgeSum G (fun em => (caseAWitness (K := K) G e₁ e₂).beta e₁.val.2 e₁ em *
        (caseAWitness (K := K) G e₁ e₂).beta e₁.val.1 em e₂) = 0 := by
      apply edgeSum_eq_zero; intro em
      by_cases hem : em = e₁
      · subst hem
        simp [caseAWitness, ha_ne_b, Ne.symm ha_ne_b, hene, Ne.symm hene,
              CommField.zero_add, CommField.mul_zero]
      · simp [caseAWitness, hem, CommField.mul_zero]
    rw [hα, hβ1, hβ2, CommField.zero_add, CommField.sub_zero]
  rw [hlhs, hrhs] at h
  exact CommField.one_ne_zero h.symm

end CaseA

/-! ### Part 4: Case B (Star `S_{n-1}` for `n ≥ 4`) -/

section CaseB

variable {K : Type u} [CommField K] {n : Nat} (G : SimpleGraph n)

/-- Pure-`β` 2-entry witness on a star centered at `h` with leaves `l₁, l₂, l₃`:
    `β(v_{l₁}, e₁) = e₁`, `β(v_{l₂}, e₂) = e₁` where `eᵢ = {h, lᵢ}`. -/
def caseBWitness (l₁ l₂ : Fin n) (e₁ e₂ : G.Edge) : WeightNegOneCochain K G where
  alpha _ _ _ := 0
  alpha_self _ _ := rfl
  alpha_antisymm _ _ _ := CommField.neg_zero.symm
  beta v e e' :=
    if e' = e₁ then
      (if v = l₁ ∧ e = e₁ then 1 else 0) +
      (if v = l₂ ∧ e = e₂ then 1 else 0)
    else 0

theorem caseBWitness_isCocycle {h l₁ l₂ : Fin n} (e₁ e₂ : G.Edge)
    (he1 : (e₁.val.1 = h ∧ e₁.val.2 = l₁) ∨ (e₁.val.1 = l₁ ∧ e₁.val.2 = h))
    (he2 : (e₂.val.1 = h ∧ e₂.val.2 = l₂) ∨ (e₂.val.1 = l₂ ∧ e₂.val.2 = h)) :
    IsWeightNegOneCocycle G (caseBWitness (K := K) G l₁ l₂ e₁ e₂) := by
  intro x y z e'
  have hbr0 : ∀ p q r, brVAlpha (caseBWitness (K := K) G l₁ l₂ e₁ e₂) p q r e' = 0 := by
    intro p q r; simp [brVAlpha, caseBWitness, CommField.sub_self]
  rw [hbr0 x y z, hbr0 y z x, hbr0 z x y, CommField.zero_add, CommField.zero_add, CommField.zero_add]
  have hs_anti : ∀ c p q, signedBeta (caseBWitness (K := K) G l₁ l₂ e₁ e₂) c q p e' =
      -(signedBeta (caseBWitness (K := K) G l₁ l₂ e₁ e₂) c p q e') := by
    intro c p q; unfold signedBeta
    by_cases h1 : p.val < q.val ∧ G.adj p q = true
    · have h2 : ¬ (q.val < p.val ∧ G.adj q p = true) := fun hp => Nat.lt_asymm h1.1 hp.1
      rw [dite_true_eq h1, dite_false_eq h2, dite_true_eq h1]
    · by_cases h2 : q.val < p.val ∧ G.adj q p = true
      · rw [dite_true_eq h2, dite_false_eq h1, dite_true_eq h2, CommField.neg_neg]
      · rw [dite_false_eq h2, dite_false_eq h1, dite_false_eq h1, dite_false_eq h2, CommField.neg_zero]
  have hs_self : ∀ c p, signedBeta (caseBWitness (K := K) G l₁ l₂ e₁ e₂) c p p e' = 0 := by
    intro c p; unfold signedBeta
    have h0 : ¬ (p.val < p.val ∧ G.adj p p = true) := fun hp => Nat.lt_irrefl p.val hp.1
    rw [dite_false_eq h0, dite_false_eq h0]
  have hs_distinct : ∀ c p q, c ≠ p → c ≠ q →
      signedBeta (caseBWitness (K := K) G l₁ l₂ e₁ e₂) c p q e' = 0 := by
    intro c p q hcp hcq
    have hbeta0 : ∀ (e : G.Edge), (e.val.1 = p ∧ e.val.2 = q) ∨ (e.val.1 = q ∧ e.val.2 = p) →
        (caseBWitness (K := K) G l₁ l₂ e₁ e₂).beta c e e' = 0 := by
      intro e hepq
      simp only [caseBWitness]
      by_cases he' : e' = e₁
      · rw [ite_true_eq he']
        have hn1 : ¬ (c = l₁ ∧ e = e₁) := by
          rintro ⟨rfl, rfl⟩
          rcases he1 with ⟨_, h1b⟩ | ⟨h1a, _⟩ <;> rcases hepq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hcq (h1b.symm.trans h2)
          · exact hcp (h1b.symm.trans h2)
          · exact hcp (h1a.symm.trans h1)
          · exact hcq (h1a.symm.trans h1)
        have hn2 : ¬ (c = l₂ ∧ e = e₂) := by
          rintro ⟨rfl, rfl⟩
          rcases he2 with ⟨_, h2b⟩ | ⟨h2a, _⟩ <;> rcases hepq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hcq (h2b.symm.trans h2)
          · exact hcp (h2b.symm.trans h2)
          · exact hcp (h2a.symm.trans h1)
          · exact hcq (h2a.symm.trans h1)
        rw [ite_false_eq hn1, ite_false_eq hn2, CommField.zero_add]
      · rw [ite_false_eq he']
    unfold signedBeta
    split
    · exact hbeta0 _ (Or.inl ⟨rfl, rfl⟩)
    · split
      · rw [hbeta0 _ (Or.inr ⟨rfl, rfl⟩), CommField.neg_zero]
      · rfl
  by_cases hxy : x = y
  · subst hxy
    rw [hs_self, CommField.zero_add, hs_anti x x z, CommField.add_neg_cancel]
  · by_cases hyz : y = z
    · subst hyz
      rw [hs_self, CommField.add_zero, hs_anti y x y, CommField.add_neg_cancel]
    · by_cases hzx : z = x
      · subst hzx
        rw [hs_self, CommField.add_zero, hs_anti z z y, CommField.add_neg_cancel]
      · rw [hs_distinct z x y hzx (Ne.symm hyz),
            hs_distinct x y z hxy (Ne.symm hzx),
            hs_distinct y z x hyz (Ne.symm hxy),
            CommField.zero_add, CommField.zero_add]

/-- Theorem 3, Case B: Any star `S_{n-1}` (`n ≥ 4`, center `h`, distinct leaves `l₁, l₂, l₃`)
    admits an obstructed weight-(-1) cocycle over EVERY commutative field `K`, certified by
    the 2-term dual functional `s₁ · ω.vve l₁ l₂ e₂ e₁ + s₃ · ω.vve l₂ l₃ e₂ e₃`. -/
theorem thm3_caseB_star (h l₁ l₂ l₃ : Fin n)
    (hl1h : l₁ ≠ h) (hl2h : l₂ ≠ h) (hl3h : l₃ ≠ h)
    (hl12 : l₁ ≠ l₂) (hl23 : l₂ ≠ l₃) (hl13 : l₁ ≠ l₃)
    (hh1 : G.adj h l₁ = true) (hh2 : G.adj h l₂ = true) (hh3 : G.adj h l₃ = true)
    (hn12 : G.adj l₁ l₂ = false) (hn23 : G.adj l₂ l₃ = false) :
    ∃ φ : WeightNegOneCochain K G,
      IsWeightNegOneCocycle G φ ∧ ¬ IsCoboundaryNegTwo G (sqNegOne G φ) := by
  let e₁ : G.Edge := edgeOf (G := G) hh1
  let e₂ : G.Edge := edgeOf (G := G) hh2
  let e₃ : G.Edge := edgeOf (G := G) hh3
  have he1 : (e₁.val.1 = h ∧ e₁.val.2 = l₁) ∨ (e₁.val.1 = l₁ ∧ e₁.val.2 = h) := edgeOf_mem hh1
  have he2 : (e₂.val.1 = h ∧ e₂.val.2 = l₂) ∨ (e₂.val.1 = l₂ ∧ e₂.val.2 = h) := edgeOf_mem hh2
  have he3 : (e₃.val.1 = h ∧ e₃.val.2 = l₃) ∨ (e₃.val.1 = l₃ ∧ e₃.val.2 = h) := edgeOf_mem hh3
  have he12 : e₁ ≠ e₂ := by
    intro heq
    rcases he1 with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;> rcases he2 with ⟨a2, b2⟩ | ⟨a2, b2⟩
    · exact hl12 (b1.symm.trans ((congrArg (fun e => e.val.2) heq).trans b2))
    · exact hl2h (a2.symm.trans ((congrArg (fun e => e.val.1) heq).symm.trans a1))
    · exact hl1h (a1.symm.trans ((congrArg (fun e => e.val.1) heq).trans a2))
    · exact hl12 (a1.symm.trans ((congrArg (fun e => e.val.1) heq).trans a2))
  have he31 : e₃ ≠ e₁ := by
    intro heq
    rcases he3 with ⟨a3, b3⟩ | ⟨a3, b3⟩ <;> rcases he1 with ⟨a1, b1⟩ | ⟨a1, b1⟩
    · exact hl13 (b1.symm.trans ((congrArg (fun e => e.val.2) heq).symm.trans b3))
    · exact hl1h (a1.symm.trans ((congrArg (fun e => e.val.1) heq).symm.trans a3))
    · exact hl3h (a3.symm.trans ((congrArg (fun e => e.val.1) heq).trans a1))
    · exact hl13 (a1.symm.trans ((congrArg (fun e => e.val.1) heq).symm.trans a3))
  refine ⟨caseBWitness G l₁ l₂ e₁ e₂, caseBWitness_isCocycle G e₁ e₂ he1 he2, ?_⟩
  rintro ⟨ψ, _, hvve⟩
  let s₁ : K := orientSign (K := K) (G := G) hh1
  let s₃ : K := orientSign (K := K) (G := G) hh3
  have hd1 : (d2NegTwo G ψ).vve l₁ l₂ e₂ e₁ = -(s₁ * ψ.gamma l₂ e₂ h) := by
    simp only [d2NegTwo]
    rw [signedEta_nonedge ψ hn12, CommField.sub_zero]
    have hbr2 : brVGamma ψ l₂ l₁ e₂ e₁ = 0 := by
      unfold brVGamma
      rcases he1 with ⟨a1, b1⟩ | ⟨a1, b1⟩
      · rw [a1, b1, ite_false_eq hl2h.symm, ite_false_eq hl12, CommField.sub_self]
      · rw [a1, b1, ite_false_eq hl12, ite_false_eq hl2h.symm, CommField.sub_self]
    rw [hbr2, CommField.sub_zero]
    unfold brVGamma s₁ e₁ edgeOf orientSign
    split
    · dsimp only; rw [ite_false_eq (Ne.symm hl1h), ite_true_eq rfl, CommField.zero_sub, CommField.one_mul]
    · dsimp only; rw [ite_true_eq rfl, ite_false_eq (Ne.symm hl1h), CommField.sub_zero,
          CommField.neg_one_mul, CommField.neg_neg]
  have hd3 : (d2NegTwo G ψ).vve l₂ l₃ e₂ e₃ = s₃ * ψ.gamma l₂ e₂ h := by
    simp only [d2NegTwo]
    rw [signedEta_nonedge ψ hn23, CommField.sub_zero]
    have hbr2 : brVGamma ψ l₂ l₃ e₂ e₃ = 0 := by
      unfold brVGamma
      rcases he3 with ⟨a3, b3⟩ | ⟨a3, b3⟩
      · rw [a3, b3, ite_false_eq hl2h.symm, ite_false_eq hl23.symm, CommField.sub_self]
      · rw [a3, b3, ite_false_eq hl23.symm, ite_false_eq hl2h.symm, CommField.sub_self]
    rw [hbr2, CommField.zero_sub]
    unfold brVGamma s₃ e₃ edgeOf orientSign
    split
    · dsimp only; rw [ite_false_eq (Ne.symm hl3h), ite_true_eq rfl, CommField.zero_sub,
          CommField.neg_neg, CommField.one_mul]
    · dsimp only; rw [ite_true_eq rfl, ite_false_eq (Ne.symm hl3h), CommField.sub_zero, CommField.neg_one_mul]
  have hs1 : (sqNegOne G (caseBWitness (K := K) G l₁ l₂ e₁ e₂)).vve l₁ l₂ e₂ e₁ = -1 := by
    simp only [sqNegOne]
    have hα : finSum (fun u => (caseBWitness (K := K) G l₁ l₂ e₁ e₂).alpha l₁ l₂ u *
        (caseBWitness (K := K) G l₁ l₂ e₁ e₂).beta u e₂ e₁) = 0 :=
      finSum_eq_zero (fun u => by simp [caseBWitness, CommField.zero_mul])
    have hβ1 : edgeSum G (fun em => (caseBWitness (K := K) G l₁ l₂ e₁ e₂).beta l₁ e₂ em *
        (caseBWitness (K := K) G l₁ l₂ e₁ e₂).beta l₂ em e₁) = 0 := by
      apply edgeSum_eq_zero; intro em
      simp [caseBWitness, hl12, he12.symm, CommField.zero_add, CommField.zero_mul]
    have hβ2 : edgeSum G (fun em => (caseBWitness (K := K) G l₁ l₂ e₁ e₂).beta l₂ e₂ em *
        (caseBWitness (K := K) G l₁ l₂ e₁ e₂).beta l₁ em e₁) = 1 := by
      refine Eq.trans ?_ (edgeSum_ite_eq e₁ (1 : K))
      apply edgeSum_congr; intro em
      by_cases hem : em = e₁
      · subst hem
        simp [caseBWitness, hl12, Ne.symm hl12,
              CommField.zero_add, CommField.add_zero, CommField.one_mul]
      · simp [caseBWitness, hem, CommField.zero_mul]
    rw [hα, hβ1, hβ2, CommField.zero_add, CommField.zero_sub]
  have hs3 : (sqNegOne G (caseBWitness (K := K) G l₁ l₂ e₁ e₂)).vve l₂ l₃ e₂ e₃ = 0 := by
    simp only [sqNegOne]
    have hα : finSum (fun u => (caseBWitness (K := K) G l₁ l₂ e₁ e₂).alpha l₂ l₃ u *
        (caseBWitness (K := K) G l₁ l₂ e₁ e₂).beta u e₂ e₃) = 0 :=
      finSum_eq_zero (fun u => by simp [caseBWitness, CommField.zero_mul])
    have hβ1 : edgeSum G (fun em => (caseBWitness (K := K) G l₁ l₂ e₁ e₂).beta l₂ e₂ em *
        (caseBWitness (K := K) G l₁ l₂ e₁ e₂).beta l₃ em e₃) = 0 :=
      edgeSum_eq_zero (fun em => by simp only [caseBWitness]; rw [ite_false_eq he31, CommField.mul_zero])
    have hβ2 : edgeSum G (fun em => (caseBWitness (K := K) G l₁ l₂ e₁ e₂).beta l₃ e₂ em *
        (caseBWitness (K := K) G l₁ l₂ e₁ e₂).beta l₂ em e₃) = 0 :=
      edgeSum_eq_zero (fun em => by simp only [caseBWitness]; rw [ite_false_eq he31, CommField.mul_zero])
    rw [hα, hβ1, hβ2, CommField.zero_add, CommField.sub_zero]
  have eq1 : -(s₁ * ψ.gamma l₂ e₂ h) = -1 := hd1.symm.trans ((hvve l₁ l₂ e₂ e₁).trans hs1)
  have eq3 : s₃ * ψ.gamma l₂ e₂ h = 0 := hd3.symm.trans ((hvve l₂ l₃ e₂ e₃).trans hs3)
  have hγ0 : ψ.gamma l₂ e₂ h = 0 :=
    CommField.eq_zero_of_mul_left_eq_zero (orientSign_ne_zero _) eq3
  rw [hγ0, CommField.mul_zero, CommField.neg_zero] at eq1
  exact CommField.one_ne_zero ((CommField.neg_eq_zero_iff 1).mp eq1.symm)

end CaseB

/-! ### Part 5: Combinatorial Dichotomy and Unconditional All-`n` Theorem 3 (`n ≥ 4`) -/

/-- Pure combinatorial dichotomy: every graph on `n ≥ 4` vertices with `δ(G) ≥ 1`
    either has two vertex-disjoint edges (`ν(G) ≥ 2`) OR is a star `S_{n-1}`. -/
theorem thm3_all_n_ge_four {n : Nat} (hn : n ≥ 4) (G : SimpleGraph n) (hδ : G.minDegGeOne)
    {K : Type u} [CommField K] :
    ∃ φ : WeightNegOneCochain K G,
      IsWeightNegOneCocycle G φ ∧ ¬ IsCoboundaryNegTwo G (sqNegOne G φ) := by
  by_cases hdisj : ∃ e₁ e₂ : G.Edge,
      e₁.val.1 ≠ e₂.val.1 ∧ e₁.val.1 ≠ e₂.val.2 ∧
      e₁.val.2 ≠ e₂.val.1 ∧ e₁.val.2 ≠ e₂.val.2
  · rcases hdisj with ⟨e₁, e₂, d1, d2, d3, d4⟩
    exact thm3_caseA_disjoint_edges G e₁ e₂ d1 d2 d3 d4
  · have hno_disj : ∀ a b c d : Fin n,
        G.adj a b = true → G.adj c d = true →
        a = c ∨ a = d ∨ b = c ∨ b = d := by
      intro a b c d hab hcd
      exact Classical.byContradiction fun h => by
        have hac : a ≠ c := fun e => h (Or.inl e)
        have had : a ≠ d := fun e => h (Or.inr (Or.inl e))
        have hbc : b ≠ c := fun e => h (Or.inr (Or.inr (Or.inl e)))
        have hbd : b ≠ d := fun e => h (Or.inr (Or.inr (Or.inr e)))
        apply hdisj
        refine ⟨edgeOf (G := G) hab, edgeOf (G := G) hcd, ?_⟩
        rcases edgeOf_mem (G := G) hab with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          rcases edgeOf_mem (G := G) hcd with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
          rw [h1, h2, h3, h4] <;> exact ⟨by assumption, by assumption, by assumption, by assumption⟩
    have h0lt : 0 < n := by omega
    let u : Fin n := ⟨0, h0lt⟩
    rcases hδ u with ⟨v, h0v⟩
    have huv : u ≠ v := G.ne_of_adj h0v
    have ⟨w₁, w₂, hw1u, hw1v, hw2u, hw2v, hw12⟩ :
        ∃ w₁ w₂ : Fin n, w₁ ≠ u ∧ w₁ ≠ v ∧ w₂ ≠ u ∧ w₂ ≠ v ∧ w₁ ≠ w₂ := by
      let c1 : Fin n := ⟨1, by omega⟩
      let c2 : Fin n := ⟨2, by omega⟩
      let c3 : Fin n := ⟨3, by omega⟩
      have h10 : c1 ≠ u := by intro h; have := congrArg Fin.val h; simp [c1, u] at this
      have h20 : c2 ≠ u := by intro h; have := congrArg Fin.val h; simp [c2, u] at this
      have h30 : c3 ≠ u := by intro h; have := congrArg Fin.val h; simp [c3, u] at this
      have h12 : c1 ≠ c2 := by intro h; have := congrArg Fin.val h; simp [c1, c2] at this
      have h13 : c1 ≠ c3 := by intro h; have := congrArg Fin.val h; simp [c1, c3] at this
      have h23 : c2 ≠ c3 := by intro h; have := congrArg Fin.val h; simp [c2, c3] at this
      by_cases hv1 : v = c1
      · exact ⟨c2, c3, h20, hv1 ▸ h12.symm, h30, hv1 ▸ h13.symm, h23⟩
      · by_cases hv2 : v = c2
        · exact ⟨c1, c3, h10, hv2 ▸ h12, h30, hv2 ▸ h23.symm, h13⟩
        · exact ⟨c1, c2, h10, Ne.symm hv1, h20, Ne.symm hv2, h12⟩
    rcases hδ w₁ with ⟨z₁, hw1z1⟩
    rcases hδ w₂ with ⟨z₂, hw2z2⟩
    have hz1 : z₁ = u ∨ z₁ = v := by
      rcases hno_disj w₁ z₁ u v hw1z1 h0v with h | h | h | h
      · exact absurd h hw1u
      · exact absurd h hw1v
      · exact Or.inl h
      · exact Or.inr h
    have hz2 : z₂ = u ∨ z₂ = v := by
      rcases hno_disj w₂ z₂ u v hw2z2 h0v with h | h | h | h
      · exact absurd h hw2u
      · exact absurd h hw2v
      · exact Or.inl h
      · exact Or.inr h
    have finish_star : ∀ (c v' : Fin n),
        c ≠ v' → w₁ ≠ c → w₂ ≠ c → w₁ ≠ v' → w₂ ≠ v' →
        G.adj c v' = true → G.adj c w₁ = true → G.adj c w₂ = true →
        ∃ φ : WeightNegOneCochain K G,
          IsWeightNegOneCocycle G φ ∧ ¬ IsCoboundaryNegTwo G (sqNegOne G φ) := by
      intro c v' hcv h1c h2c h1v h2v hcv_a hc1_a hc2_a
      have hn_v1 : G.adj v' w₁ = false := by
        cases h : G.adj v' w₁
        · rfl
        · exfalso
          rcases hno_disj v' w₁ c w₂ h hc2_a with e | e | e | e
          · exact hcv.symm e
          · exact h2v.symm e
          · exact h1c e
          · exact hw12 e
      have hn_12 : G.adj w₁ w₂ = false := by
        cases h : G.adj w₁ w₂
        · rfl
        · exfalso
          rcases hno_disj w₁ w₂ c v' h hcv_a with e | e | e | e
          · exact h1c e
          · exact h1v e
          · exact h2c e
          · exact h2v e
      exact thm3_caseB_star G c v' w₁ w₂ hcv.symm h1c h2c h1v.symm hw12 h2v.symm
        hcv_a hc1_a hc2_a hn_v1 hn_12
    rcases hz1 with hz1 | hz1 <;> rcases hz2 with hz2 | hz2
    · exact finish_star u v huv hw1u hw2u hw1v hw2v h0v
        (G.symm w₁ u ▸ hz1 ▸ hw1z1) (G.symm w₂ u ▸ hz2 ▸ hw2z2)
    · exfalso
      rcases hno_disj w₁ u w₂ v (hz1 ▸ hw1z1) (hz2 ▸ hw2z2) with e | e | e | e
      · exact hw12 e
      · exact hw1v e
      · exact hw2u.symm e
      · exact huv e
    · exfalso
      rcases hno_disj w₁ v w₂ u (hz1 ▸ hw1z1) (hz2 ▸ hw2z2) with e | e | e | e
      · exact hw12 e
      · exact hw1u e
      · exact hw2v.symm e
      · exact huv.symm e
    · exact finish_star v u huv.symm hw1v hw2v hw1u hw2u (G.symm u v ▸ h0v)
        (G.symm w₁ v ▸ hz1 ▸ hw1z1) (G.symm w₂ v ▸ hz2 ▸ hw2z2)

end GraphDeform
