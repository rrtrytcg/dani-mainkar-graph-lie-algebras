import GraphIntegralForms.Basic

/-!
# Dani–Mainkar Graph Lie Lattices, Integral Complement Duality, and Threshold Rigidity
# (Section 3: Proposition 3.1, Theorem 3.3, Lemma 3.4, Theorem 3.4)

Zero-dependency Lean 4.36.0 formalization (no Mathlib, 0 sorry).
-/

namespace GraphIntegralForms

/-- A finite simple undirected graph on vertex set `Fin n`. -/
structure SimpleGraph (n : Nat) where
  adj : Fin n → Fin n → Prop
  symm : ∀ {u v}, adj u v → adj v u
  loopless : ∀ u, ¬ adj u u
  decAdj : DecidableRel adj

attribute [instance] SimpleGraph.decAdj

namespace SimpleGraph

variable {n : Nat} (G : SimpleGraph n)

theorem ne_of_adj {u v : Fin n} (h : G.adj u v) : u ≠ v := by
  intro heq; subst heq; exact G.loopless u h

/-- Graph complement `Ḡ`. -/
def compl : SimpleGraph n where
  adj u v := u ≠ v ∧ ¬ G.adj u v
  symm h := ⟨h.1.symm, fun hadj => h.2 (G.symm hadj)⟩
  loopless _ h := h.1 rfl
  decAdj _ _ := inferInstance

theorem compl_compl_adj (u v : Fin n) : G.compl.compl.adj u v ↔ G.adj u v := by
  constructor
  · intro ⟨hne, hnot⟩
    by_cases h : G.adj u v
    · exact h
    · exact absurd ⟨hne, h⟩ hnot
  · intro h
    exact ⟨G.ne_of_adj h, fun ⟨_, hn⟩ => hn h⟩

/-- Add an isolated vertex (index `n`) to a graph on `Fin n`. -/
def addIsolated : SimpleGraph (n + 1) where
  adj u v :=
    if hu : u.val < n then
      if hv : v.val < n then G.adj ⟨u.val, hu⟩ ⟨v.val, hv⟩ else False
    else False
  symm := by
    intro u v h
    split at h
    · rename_i hu
      split at h
      · rename_i hv
        simp only [hv, hu, ↓reduceDIte]
        exact G.symm h
      · exact False.elim h
    · exact False.elim h
  loopless := by
    intro u h
    split at h
    · rename_i hu
      exact G.loopless ⟨u.val, hu⟩ h
    · exact False.elim h
  decAdj u v := by
    dsimp only
    split
    · split
      · exact G.decAdj _ _
      · exact instDecidableFalse
    · exact instDecidableFalse

/-- The unique graph on 1 vertex `K_1`. -/
def K1 : SimpleGraph 1 where
  adj _ _ := False
  symm h := h
  loopless _ h := h
  decAdj _ _ := instDecidableFalse

/-- Inductive characterization of threshold graphs: built from `K_1` by adding isolated
    vertices and taking graph complements (Chvátal–Hammer 1977). -/
inductive IsThreshold : {n : Nat} → SimpleGraph n → Prop
  | base : IsThreshold K1
  | addIso {n : Nat} {H : SimpleGraph n} : IsThreshold H → IsThreshold H.addIsolated
  | compl {n : Nat} {H : SimpleGraph n} : IsThreshold H → IsThreshold H.compl

/-! ### Proposition 3.1: Universal Flattening-SNF Triviality of `n_G(Z)` -/

/-- Ordered pair of vertices representing an undirected edge `{u, v}` with `u < v`. -/
abbrev EdgeIdx (n : Nat) := { p : Fin n × Fin n // p.1.val < p.2.val }

/-- The Dani–Mainkar structure-constant tensor `T_G` indexed by an edge list
    `edges : Fin m → EdgeIdx n` enumerating distinct edges of `G`. -/
def dmTensor {m : Nat} (edges : Fin m → EdgeIdx n) : Tensor3 Int n n m :=
  fun i j k =>
    let e := (edges k).val
    if i = e.1 ∧ j = e.2 then 1
    else if i = e.2 ∧ j = e.1 then -1
    else 0

/-- **Proposition 3.1 (Mode 3):** For every finite simple graph `G` (enumerated by `m` distinct
    oriented edges), `F_3(T_G)` has an explicit integer right inverse, hence `SNF(F_3) = (1^m)`. -/
theorem dm_F3_hasRightInverse {m : Nat} (edges : Fin m → EdgeIdx n)
    (hinj : ∀ k1 k2 : Fin m, edges k1 = edges k2 → k1 = k2) :
    HasMode3IntRightInv (dmTensor edges) := by
  refine ⟨fun i j k' =>
    let e := (edges k').val
    if i = e.1 ∧ j = e.2 then 1 else 0, ?_⟩
  intro k k'
  let ek' := (edges k').val
  have hterm : ∀ i j : Fin n,
      dmTensor edges i j k * (if i = ek'.1 ∧ j = ek'.2 then (1 : Int) else 0) =
      if i = ek'.1 then (if j = ek'.2 then dmTensor edges ek'.1 ek'.2 k else 0) else 0 := by
    intro i j
    by_cases hi : i = ek'.1
    · subst hi
      by_cases hj : j = ek'.2
      · subst hj; simp
      · simp [hj]
    · simp [hi]
  rw [intSum_congr (fun i => intSum_congr (fun j => hterm i j))]
  rw [intSum_congr (fun i => intSum_ite_const (i = ek'.1) (fun j => if j = ek'.2 then dmTensor edges ek'.1 ek'.2 k else 0))]
  rw [intSum_ite_eq ek'.1 (fun _ => intSum (fun j => if j = ek'.2 then dmTensor edges ek'.1 ek'.2 k else 0))]
  rw [intSum_ite_eq ek'.2 (fun _ => dmTensor edges ek'.1 ek'.2 k)]
  simp only [dmTensor, intId]
  by_cases hk : k = k'
  · subst hk; simp [ek']
  · have hne_e : (edges k).val ≠ ek' := fun h =>
      hk (hinj k k' (Subtype.ext h))
    have h1 : ¬ (ek'.1 = (edges k).val.1 ∧ ek'.2 = (edges k).val.2) := by
      intro ⟨h1, h2⟩; apply hne_e; exact Prod.ext h1.symm h2.symm
    have h2 : ¬ (ek'.1 = (edges k).val.2 ∧ ek'.2 = (edges k).val.1) := by
      intro ⟨ha, hb⟩
      have hlt1 : ek'.1.val < ek'.2.val := (edges k').property
      have hlt2 : (edges k).val.1.val < (edges k).val.2.val := (edges k).property
      rw [ha, hb] at hlt1; omega
    simp [hk, h1, h2]

/-- **Proposition 3.1 (Mode 1):** For every finite simple graph `G` with no isolated vertices,
    `F_1(T_G)` has an explicit integer right inverse, hence `SNF(F_1) = (1^n)`. -/
theorem dm_F1_hasRightInverse {m : Nat} (edges : Fin m → EdgeIdx n)
    (inc : Fin n → Fin m)
    (hinc : ∀ v : Fin n, (edges (inc v)).val.1 = v ∨ (edges (inc v)).val.2 = v) :
    HasMode1IntRightInv (dmTensor edges) := by
  let nb : Fin n → Fin n := fun v =>
    if (edges (inc v)).val.1 = v then (edges (inc v)).val.2 else (edges (inc v)).val.1
  let sgn : Fin n → Int := fun v =>
    if (edges (inc v)).val.1 = v then 1 else -1
  refine ⟨fun j k i' =>
    if j = nb i' ∧ k = inc i' then sgn i' else 0, ?_⟩
  intro i i'
  have hterm : ∀ j : Fin n, ∀ k : Fin m,
      dmTensor edges i j k * (if j = nb i' ∧ k = inc i' then sgn i' else 0) =
      if j = nb i' then (if k = inc i' then dmTensor edges i (nb i') (inc i') * sgn i' else 0) else 0 := by
    intro j k
    by_cases hj : j = nb i'
    · subst hj
      by_cases hk : k = inc i'
      · subst hk; simp
      · simp [hk]
    · simp [hj]
  rw [intSum_congr (fun j => intSum_congr (fun k => hterm j k))]
  rw [intSum_congr (fun j => intSum_ite_const (j = nb i') (fun k => if k = inc i' then dmTensor edges i (nb i') (inc i') * sgn i' else 0))]
  rw [intSum_ite_eq (nb i') (fun _ => intSum (fun k => if k = inc i' then dmTensor edges i (nb i') (inc i') * sgn i' else 0))]
  rw [intSum_ite_eq (inc i') (fun _ => dmTensor edges i (nb i') (inc i') * sgn i')]
  simp only [dmTensor, intId, nb, sgn]
  have hlt := (edges (inc i')).property
  rcases hinc i' with h1 | h2
  · simp only [h1, ↓reduceIte, Int.mul_one]
    by_cases hii' : i = i'
    · subst hii'; simp
    · have hne2 : ¬ (i = (edges (inc i')).val.2 ∧ (edges (inc i')).val.2 = i') := by
        intro ⟨_, heq⟩; omega
      simp [hii', hne2]
  · have hne1 : (edges (inc i')).val.1 ≠ i' := by
      intro heq; rw [heq] at hlt; rw [h2] at hlt; omega
    simp only [hne1, ↓reduceIte, h2]
    by_cases hii' : i = i'
    · subst hii'
      simp [hne1.symm]
    · simp [hii']

private theorem ite_true_of {c : Prop} [Decidable c] {α : Sort _} {a b : α} (h : c) :
    (if c then a else b) = a := by
  split
  · rfl
  · contradiction

private theorem ite_false_of {c : Prop} [Decidable c] {α : Sort _} {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by
  split
  · contradiction
  · rfl

private theorem dite_false_of {c : Prop} [Decidable c] {α : Sort _} {a : c → α} {b : ¬ c → α} (h : ¬ c) :
    (if hc : c then a hc else b hc) = b h := by
  split
  · contradiction
  · rfl

/-- **Proposition 3.1 (Mode 2):** By skew-symmetry, `F_2(T_G)` also has an integer right inverse. -/
theorem dm_F2_hasRightInverse {m : Nat} (edges : Fin m → EdgeIdx n)
    (inc : Fin n → Fin m)
    (hinc : ∀ v : Fin n, (edges (inc v)).val.1 = v ∨ (edges (inc v)).val.2 = v) :
    HasMode2IntRightInv (dmTensor edges) := by
  rcases dm_F1_hasRightInverse edges inc hinc with ⟨W, hW⟩
  refine ⟨fun i k j' => - W i k j', ?_⟩
  intro j j'
  have hskew : ∀ i : Fin n, ∀ k : Fin m, dmTensor edges i j k = - dmTensor edges j i k := by
    intro i k
    simp only [dmTensor]
    have hlt := (edges k).property
    by_cases h1 : i = (edges k).val.1 ∧ j = (edges k).val.2
    · have h2 : ¬ (j = (edges k).val.1 ∧ i = (edges k).val.2) := by
        intro ⟨ha, hb⟩; rw [h1.1] at hb; rw [h1.2] at ha; omega
      have h1' : j = (edges k).val.2 ∧ i = (edges k).val.1 := ⟨h1.2, h1.1⟩
      rw [ite_true_of h1, ite_false_of h2, ite_true_of h1']; rfl
    · by_cases h2 : i = (edges k).val.2 ∧ j = (edges k).val.1
      · have h2' : j = (edges k).val.1 ∧ i = (edges k).val.2 := ⟨h2.2, h2.1⟩
        rw [ite_false_of h1, ite_true_of h2, ite_true_of h2']
      · have h1' : ¬ (j = (edges k).val.1 ∧ i = (edges k).val.2) := fun ⟨a, b⟩ => h2 ⟨b, a⟩
        have h2' : ¬ (j = (edges k).val.2 ∧ i = (edges k).val.1) := fun ⟨a, b⟩ => h1 ⟨b, a⟩
        rw [ite_false_of h1, ite_false_of h2, ite_false_of h1', ite_false_of h2']; rfl
  have hcongr : ∀ i : Fin n, ∀ k : Fin m,
      dmTensor edges i j k * (- W i k j') = dmTensor edges j i k * W i k j' := by
    intro i k
    rw [hskew i k, Int.neg_mul, Int.mul_neg, Int.neg_neg]
  rw [intSum_congr (fun i => intSum_congr (fun k => hcongr i k))]
  exact hW j j'

/-! ### Theorems 3.3 & 3.4: Integral Complement Duality and Universal Threshold Rigidity -/

/-- Canonical unimodular pairing on `Λ^2 Z^n`: `2 ⟨A, B⟩ = ∑_{i, j} A_{ij} B_{ij}`. -/
def altPair2 {n : Nat} (A B : IntMat n n) : Int :=
  intSum (fun i => intSum (fun j => A i j * B i j))

theorem altPair2_comm {n : Nat} (A B : IntMat n n) : altPair2 A B = altPair2 B A := by
  simp only [altPair2]
  apply intSum_congr; intro i; apply intSum_congr; intro j; exact Int.mul_comm _ _

/-- Congruence action of `P ∈ M_n(Z)` on skew-symmetric matrices: `A ↦ P^T A P`. -/
def congAct {n : Nat} (P : IntMat n n) (A : IntMat n n) : IntMat n n :=
  intMatMul (intMatTrans P) (intMatMul A P)

theorem congAct_comp {n : Nat} (P Q A : IntMat n n) :
    congAct Q (congAct P A) = congAct (intMatMul P Q) A := by
  simp only [congAct, intMatTrans_mul]
  calc intMatMul (intMatTrans Q) (intMatMul (intMatMul (intMatTrans P) (intMatMul A P)) Q)
      = intMatMul (intMatTrans Q) (intMatMul (intMatTrans P) (intMatMul (intMatMul A P) Q)) := by
          rw [intMatMul_assoc (intMatTrans P)]
    _ = intMatMul (intMatMul (intMatTrans Q) (intMatTrans P)) (intMatMul (intMatMul A P) Q) := by
          rw [← intMatMul_assoc (intMatTrans Q)]
    _ = intMatMul (intMatMul (intMatTrans Q) (intMatTrans P)) (intMatMul A (intMatMul P Q)) := by
          rw [intMatMul_assoc A]

theorem congAct_id {n : Nat} (A : IntMat n n) : congAct (intId n) A = A := by
  simp only [congAct, intMatTrans_id, intMatMul_id_left, intMatMul_id_right]

theorem congAct_skew {n : Nat} (P A : IntMat n n) (hA : ∀ i j, A i j = - A j i) :
    ∀ i j, congAct P A i j = - congAct P A j i := by
  intro i j
  simp only [congAct, intMatMul, intMatTrans]
  have h1 : ∀ a, P a i * intSum (fun b => A a b * P b j) =
      intSum (fun b => P a i * (A a b * P b j)) := fun a => (intSum_mul_left _ _).symm
  have h2 : ∀ a, P a j * intSum (fun b => A a b * P b i) =
      intSum (fun b => P a j * (A a b * P b i)) := fun a => (intSum_mul_left _ _).symm
  rw [intSum_congr h1, intSum_congr h2, intSum_comm (fun a b => P a j * (A a b * P b i))]
  have hneg : ∀ x : Int, -x = (-1 : Int) * x := fun x => by omega
  rw [hneg, ← intSum_mul_left]
  apply intSum_congr; intro a
  rw [← intSum_mul_left]
  apply intSum_congr; intro b
  have hab := hA a b
  calc P a i * (A a b * P b j)
      = P a i * ((- A b a) * P b j) := by rw [hab]
    _ = (-1 : Int) * (P b j * (A b a * P a i)) := by
        rw [Int.neg_mul, Int.mul_neg, Int.neg_one_mul]
        congr 1
        calc P a i * (A b a * P b j)
            = (P a i * A b a) * P b j := (Int.mul_assoc _ _ _).symm
          _ = P b j * (P a i * A b a) := Int.mul_comm _ _
          _ = P b j * (A b a * P a i) := by rw [Int.mul_comm (P a i)]

/-- **Unimodular pairing adjointness:** `⟨P^T A P, B⟩ = ⟨A, P B P^T⟩`. -/
theorem altPair2_congAct {n : Nat} (P A B : IntMat n n) :
    altPair2 (congAct P A) B = altPair2 A (congAct (intMatTrans P) B) := by
  simp only [altPair2, congAct, intMatMul, intMatTrans]
  calc intSum (fun i => intSum (fun j => intSum (fun a => P a i * intSum (fun b => A a b * P b j)) * B i j))
      = intSum (fun i => intSum (fun j => intSum (fun a => intSum (fun b => (P a i * (A a b * P b j)) * B i j)))) := by
          apply intSum_congr; intro i; apply intSum_congr; intro j
          rw [← intSum_mul_right]
          apply intSum_congr; intro a
          rw [← intSum_mul_left, ← intSum_mul_right]
    _ = intSum (fun a => intSum (fun b => intSum (fun i => intSum (fun j => (P a i * (A a b * P b j)) * B i j)))) := by
          rw [intSum_congr (fun i => intSum_comm _)]
          rw [intSum_comm]
          apply intSum_congr; intro a
          rw [intSum_congr (fun i => intSum_comm _)]
          exact intSum_comm _
    _ = intSum (fun a => intSum (fun b => A a b * intSum (fun i => P a i * intSum (fun j => B i j * P b j)))) := by
          apply intSum_congr; intro a; apply intSum_congr; intro b
          rw [← intSum_mul_left]
          apply intSum_congr; intro i
          rw [← intSum_mul_left, ← intSum_mul_left]
          apply intSum_congr; intro j
          calc (P a i * (A a b * P b j)) * B i j
              = (A a b * (P a i * P b j)) * B i j := by
                  congr 1; rw [← Int.mul_assoc, Int.mul_comm (P a i) (A a b), Int.mul_assoc]
            _ = A a b * ((P a i * P b j) * B i j) := Int.mul_assoc _ _ _
            _ = A a b * (P a i * (P b j * B i j)) := by rw [Int.mul_assoc (P a i)]
            _ = A a b * (P a i * (B i j * P b j)) := by rw [Int.mul_comm (P b j) (B i j)]

/-- A saturated skew-symmetric sublattice of `Λ^2 Z^n`, modeled as a predicate closed under
    double annihilation (`U = (U^⊥)^⊥`). -/
structure SatSublattice (n : Nat) where
  mem : IntMat n n → Prop
  skew : ∀ A, mem A → ∀ i j, A i j = - A j i
  double_ann : ∀ A, (∀ i j, A i j = - A j i) →
    (∀ B, (∀ X, mem X → altPair2 X B = 0) → altPair2 A B = 0) → mem A

/-- Annihilator `U^⊥` of a saturated sublattice in `Λ^2 Z^n`. -/
def SatSublattice.ann {n : Nat} (U : SatSublattice n) : SatSublattice n where
  mem B := (∀ i j, B i j = - B j i) ∧ ∀ A, U.mem A → altPair2 A B = 0
  skew _ h := h.1
  double_ann := by
    intro B hskew hB
    refine ⟨hskew, fun A hA => ?_⟩
    rw [altPair2_comm]
    apply hB A
    intro X ⟨_, hX⟩
    rw [altPair2_comm]
    exact hX A hA

theorem SatSublattice.ann_ann {n : Nat} (U : SatSublattice n) :
    ∀ A, U.ann.ann.mem A ↔ U.mem A := by
  intro A
  constructor
  · intro ⟨hskew, hA⟩
    apply U.double_ann A hskew
    intro B hB
    let Bs : IntMat n n := fun i j => B i j - B j i
    have hBs_skew : ∀ i j, Bs i j = - Bs j i := by intro i j; simp only [Bs]; omega
    have hpair_twice : ∀ X : IntMat n n, (∀ i j, X i j = - X j i) →
        altPair2 X Bs = 2 * altPair2 X B := by
      intro X hX
      simp only [altPair2, Bs]
      have hsplit : ∀ i j, X i j * (B i j - B j i) = X i j * B i j + X j i * B j i := by
        intro i j
        have hxi := hX i j
        rw [Int.mul_sub]
        have hxj : X j i = - X i j := by omega
        rw [hxj, Int.neg_mul]; omega
      rw [intSum_congr (fun i => intSum_congr (fun j => hsplit i j))]
      rw [intSum_congr (fun i => intSum_add _ _), intSum_add]
      rw [intSum_comm (fun i j => X j i * B j i)]
      omega
    have hBs_ann : U.ann.mem Bs := by
      refine ⟨hBs_skew, fun X hX => ?_⟩
      rw [hpair_twice X (U.skew X hX), hB X hX, Int.mul_zero]
    have h0 := hA Bs hBs_ann
    rw [altPair2_comm, hpair_twice A hskew] at h0
    omega
  · intro hA
    refine ⟨U.skew A hA, fun B hB => ?_⟩
    rw [altPair2_comm]
    exact hB.2 A hA

/-- The canonical graph lattice `W_G ⊆ Λ^2 Z^n`: skew matrices supported on edges of `G`. -/
def graphLattice {n : Nat} (G : SimpleGraph n) : SatSublattice n where
  mem A := (∀ i j, A i j = - A j i) ∧ ∀ i j, ¬ G.adj i j → A i j = 0
  skew _ h := h.1
  double_ann := by
    intro A hskew hA
    refine ⟨hskew, fun i j hne => ?_⟩
    by_cases hij : i = j
    · subst hij; have := hskew i i; omega
    · let B : IntMat n n := fun a b =>
        if a = i ∧ b = j then 1 else if a = j ∧ b = i then -1 else 0
      have hB : ∀ X, ((∀ a b, X a b = - X b a) ∧ ∀ a b, ¬ G.adj a b → X a b = 0) →
          altPair2 X B = 0 := by
        intro X ⟨_, hX0⟩
        simp only [altPair2, B]
        have hterm : ∀ a b, X a b * (if a = i ∧ b = j then (1 : Int) else if a = j ∧ b = i then -1 else 0) = 0 := by
          intro a b
          by_cases h1 : a = i ∧ b = j
          · rw [h1.1, h1.2, hX0 i j hne, Int.zero_mul]
          · by_cases h2 : a = j ∧ b = i
            · have hne' : ¬ G.adj j i := fun h => hne (G.symm h)
              rw [h2.1, h2.2, hX0 j i hne', Int.zero_mul]
            · simp [h1, h2]
        rw [intSum_congr (fun a => intSum_congr (fun b => hterm a b))]
        rw [intSum_congr (fun _ => intSum_zero), intSum_zero]
      have h0 := hA B hB
      have hval : altPair2 A B = 2 * A i j := by
        simp only [altPair2, B]
        have hsplit : ∀ a b,
            A a b * (if a = i ∧ b = j then (1 : Int) else if a = j ∧ b = i then -1 else 0) =
            (if a = i then (if b = j then A i j else 0) else 0) +
            (if a = j then (if b = i then - A j i else 0) else 0) := by
          intro a b
          by_cases ha1 : a = i
          · subst ha1
            by_cases hb1 : b = j
            · subst hb1; simp [hij]
            · simp [hb1, hij]
          · by_cases ha2 : a = j
            · subst ha2
              by_cases hb2 : b = i
              · subst hb2; simp [ha1]
              · simp [ha1, hb2]
            · simp [ha1, ha2]
        rw [intSum_congr (fun a => intSum_congr (fun b => hsplit a b))]
        rw [intSum_congr (fun a => intSum_add _ _), intSum_add]
        rw [intSum_congr (fun a => intSum_ite_const (a = i) (fun b => if b = j then A i j else 0)),
            intSum_ite_eq i (fun _ => intSum (fun b => if b = j then A i j else 0)),
            intSum_ite_eq j (fun _ => A i j)]
        rw [intSum_congr (fun a => intSum_ite_const (a = j) (fun b => if b = i then - A j i else 0)),
            intSum_ite_eq j (fun _ => intSum (fun b => if b = i then - A j i else 0)),
            intSum_ite_eq i (fun _ => - A j i)]
        have hsk := hskew i j
        omega
      rw [hval] at h0
      omega

/-- **Theorem 3.3(a):** The annihilator of `W_G` is identically `W_{Ḡ}`. -/
theorem graphLattice_ann_eq_compl {n : Nat} (G : SimpleGraph n) :
    ∀ B, (graphLattice G).ann.mem B ↔ (graphLattice G.compl).mem B := by
  intro B
  constructor
  · intro ⟨hskew, hB⟩
    refine ⟨hskew, fun i j hnc => ?_⟩
    by_cases hij : i = j
    · subst hij; have := hskew i i; omega
    · have hadj : G.adj i j := by
        by_cases h : G.adj i j
        · exact h
        · exact absurd ⟨hij, h⟩ hnc
      let E : IntMat n n := fun a b =>
        if a = i ∧ b = j then 1 else if a = j ∧ b = i then -1 else 0
      have hE : (graphLattice G).mem E := by
        refine ⟨?_, ?_⟩
        · intro a b; simp only [E]
          by_cases h1 : a = i ∧ b = j
          · have h2 : ¬ (b = i ∧ a = j) := fun ⟨ha, _⟩ => hij (h1.2.symm.trans ha).symm
            have h1' : b = j ∧ a = i := ⟨h1.2, h1.1⟩
            rw [ite_true_of h1, ite_false_of h2, ite_true_of h1']; rfl
          · by_cases h2 : a = j ∧ b = i
            · have h2' : b = i ∧ a = j := ⟨h2.2, h2.1⟩
              rw [ite_false_of h1, ite_true_of h2, ite_true_of h2']
            · have h1' : ¬ (b = i ∧ a = j) := fun ⟨x, y⟩ => h2 ⟨y, x⟩
              have h2' : ¬ (b = j ∧ a = i) := fun ⟨x, y⟩ => h1 ⟨y, x⟩
              rw [ite_false_of h1, ite_false_of h2, ite_false_of h1', ite_false_of h2']; rfl
        · intro a b hna; simp only [E]
          have h1 : ¬ (a = i ∧ b = j) := fun ⟨ha, hb⟩ => hna (ha.symm ▸ hb.symm ▸ hadj)
          have h2 : ¬ (a = j ∧ b = i) := fun ⟨ha, hb⟩ => hna (ha.symm ▸ hb.symm ▸ G.symm hadj)
          simp [h1, h2]
      have h0 := hB E hE
      have hval : altPair2 E B = 2 * B i j := by
        simp only [altPair2, E]
        have hsplit : ∀ a b,
            (if a = i ∧ b = j then (1 : Int) else if a = j ∧ b = i then -1 else 0) * B a b =
            (if a = i then (if b = j then B i j else 0) else 0) +
            (if a = j then (if b = i then - B j i else 0) else 0) := by
          intro a b
          by_cases ha1 : a = i
          · subst ha1
            by_cases hb1 : b = j
            · subst hb1; simp [hij]
            · simp [hb1, hij]
          · by_cases ha2 : a = j
            · subst ha2
              by_cases hb2 : b = i
              · subst hb2; simp [ha1]
              · simp [ha1, hb2]
            · simp [ha1, ha2]
        rw [intSum_congr (fun a => intSum_congr (fun b => hsplit a b))]
        rw [intSum_congr (fun a => intSum_add _ _), intSum_add]
        rw [intSum_congr (fun a => intSum_ite_const (a = i) (fun b => if b = j then B i j else 0)),
            intSum_ite_eq i (fun _ => intSum (fun b => if b = j then B i j else 0)),
            intSum_ite_eq j (fun _ => B i j)]
        rw [intSum_congr (fun a => intSum_ite_const (a = j) (fun b => if b = i then - B j i else 0)),
            intSum_ite_eq j (fun _ => intSum (fun b => if b = i then - B j i else 0)),
            intSum_ite_eq i (fun _ => - B j i)]
        have hsk := hskew i j
        omega
      rw [hval] at h0
      omega
  · intro ⟨hskew, hB0⟩
    refine ⟨hskew, fun A hA => ?_⟩
    simp only [altPair2]
    have hzero : ∀ i j, A i j * B i j = 0 := by
      intro i j
      by_cases hadj : G.adj i j
      · have hnc : ¬ G.compl.adj i j := fun ⟨_, hn⟩ => hn hadj
        rw [hB0 i j hnc, Int.mul_zero]
      · rw [hA.2 i j hadj, Int.zero_mul]
    rw [intSum_congr (fun i => intSum_congr (fun j => hzero i j))]
    rw [intSum_congr (fun _ => intSum_zero), intSum_zero]

/-- Two saturated sublattices are `GL_n(Z)`-equivalent. -/
def GLZEquiv {n : Nat} (U V : SatSublattice n) : Prop :=
  ∃ P : GLZ n, ∀ A, U.mem A ↔ V.mem (congAct P.mat A)

/-- Two saturated sublattices are `GL_n(Q)`-equivalent (witnessed by integer matrices `P, Q`
    and `c ≠ 0` with `P Q = Q P = c I`). -/
def GLQEquiv {n : Nat} (U V : SatSublattice n) : Prop :=
  ∃ (c : Int) (P Q : IntMat n n), c ≠ 0 ∧
    intMatMul P Q = intMatScale c (intId n) ∧
    intMatMul Q P = intMatScale c (intId n) ∧
    (∀ A, U.mem A → V.mem (congAct P A)) ∧
    (∀ B, V.mem B → U.mem (congAct Q B))

/-- Mode-3 flattening-SNF rigidity of `n_G(Z)`. -/
def IsFlatteningRigid {n : Nat} (G : SimpleGraph n) : Prop :=
  ∀ U : SatSublattice n, GLQEquiv U (graphLattice G) → GLZEquiv U (graphLattice G)

/-- **Theorem 3.3(b):** Annihilator duality preserves `GL_n(Z)`-equivalence. -/
theorem glzEquiv_ann {n : Nat} {U V : SatSublattice n} (h : GLZEquiv U V) :
    GLZEquiv U.ann V.ann := by
  rcases h with ⟨P, hP⟩
  refine ⟨P.invTrans, fun B => ?_⟩
  constructor
  · intro ⟨hskew, hB⟩
    refine ⟨congAct_skew P.invTrans.mat B hskew, fun Y hY => ?_⟩
    have hY' : U.mem (congAct P.inv Y) := by
      rw [hP, congAct_comp, P.inv_mul, congAct_id]
      exact hY
    have hpair : altPair2 Y (congAct P.invTrans.mat B) = altPair2 (congAct P.inv Y) B := by
      simp only [GLZ.invTrans]
      rw [altPair2_congAct]
    rw [hpair]
    exact hB _ hY'
  · intro ⟨hskew', hB'⟩
    have hskew : ∀ i j, B i j = - B j i := by
      have h1 := congAct_skew P.invTrans.inv (congAct P.invTrans.mat B) hskew'
      rw [congAct_comp, P.invTrans.mul_inv, congAct_id] at h1
      exact h1
    refine ⟨hskew, fun X hX => ?_⟩
    have hPX : V.mem (congAct P.mat X) := (hP X).mp hX
    have h0 := hB' (congAct P.mat X) hPX
    have hpair : altPair2 (congAct P.mat X) (congAct P.invTrans.mat B) = altPair2 X B := by
      simp only [GLZ.invTrans]
      rw [altPair2_congAct, congAct_comp, ← intMatTrans_mul, P.mul_inv, intMatTrans_id, congAct_id]
    rw [hpair] at h0
    exact h0

/-- **Theorem 3.3(c):** Annihilator duality preserves `GL_n(Q)`-equivalence. -/
theorem glqEquiv_ann {n : Nat} {U V : SatSublattice n} (h : GLQEquiv U V) :
    GLQEquiv U.ann V.ann := by
  rcases h with ⟨c, P, Q, hc, hPQ, hQP, hUV, hVU⟩
  refine ⟨c, intMatTrans Q, intMatTrans P, hc, ?_, ?_, ?_, ?_⟩
  · rw [← intMatTrans_mul, hPQ, intMatTrans_scale, intMatTrans_id]
  · rw [← intMatTrans_mul, hQP, intMatTrans_scale, intMatTrans_id]
  · intro B ⟨hskew, hB⟩
    refine ⟨congAct_skew (intMatTrans Q) B hskew, fun Y hY => ?_⟩
    rw [altPair2_comm, altPair2_congAct, altPair2_comm]
    exact hB (congAct Q Y) (hVU Y hY)
  · intro A ⟨hskew, hA⟩
    refine ⟨congAct_skew (intMatTrans P) A hskew, fun X hX => ?_⟩
    rw [altPair2_comm, altPair2_congAct, altPair2_comm]
    exact hA (congAct P X) (hUV X hX)

/-- **Theorem 3.3 (Integral Complement Duality):** `n_G(Z)` is flattening-SNF rigid
    if and only if `n_{Ḡ}(Z)` is flattening-SNF rigid. -/
theorem flattening_rigid_compl_iff {n : Nat} (G : SimpleGraph n) :
    IsFlatteningRigid G ↔ IsFlatteningRigid G.compl := by
  have hone : ∀ (H : SimpleGraph n), IsFlatteningRigid H → IsFlatteningRigid H.compl := by
    intro H hH U hUQ
    have hUQ' : GLQEquiv U (graphLattice H).ann := by
      rcases hUQ with ⟨c, P, Q, hc, h1, h2, h3, h4⟩
      exact ⟨c, P, Q, hc, h1, h2,
        fun X hX => (graphLattice_ann_eq_compl H _).mpr (h3 X hX),
        fun Y hY => h4 Y ((graphLattice_ann_eq_compl H _).mp hY)⟩
    have hUannQ : GLQEquiv U.ann (graphLattice H) := by
      rcases glqEquiv_ann hUQ' with ⟨c, P, Q, hc, h1, h2, h3, h4⟩
      exact ⟨c, P, Q, hc, h1, h2,
        fun X hX => ((graphLattice H).ann_ann _).mp (h3 X hX),
        fun Y hY => h4 Y (((graphLattice H).ann_ann _).mpr hY)⟩
    have hUannZ : GLZEquiv U.ann (graphLattice H) := hH U.ann hUannQ
    rcases glzEquiv_ann hUannZ with ⟨P, hP⟩
    refine ⟨P, fun A => ?_⟩
    rw [← U.ann_ann A, hP A, graphLattice_ann_eq_compl H]
  constructor
  · exact hone G
  · intro hc
    have hcc := hone G.compl hc
    intro U hU
    have heq : ∀ X, (graphLattice G.compl.compl).mem X ↔ (graphLattice G).mem X := by
      intro X
      constructor
      · intro ⟨hsk, h0⟩
        exact ⟨hsk, fun i j hna => h0 i j (fun h => hna ((G.compl_compl_adj i j).mp h))⟩
      · intro ⟨hsk, h0⟩
        exact ⟨hsk, fun i j hna => h0 i j (fun h => hna ((G.compl_compl_adj i j).mpr h))⟩
    have hU' : GLQEquiv U (graphLattice G.compl.compl) := by
      rcases hU with ⟨c, P, Q, hc0, h1, h2, h3, h4⟩
      exact ⟨c, P, Q, hc0, h1, h2, fun X hX => (heq _).mpr (h3 X hX), fun Y hY => h4 Y ((heq _).mp hY)⟩
    rcases hcc U hU' with ⟨P, hP⟩
    exact ⟨P, fun A => (hP A).trans (heq _)⟩

/-- Base case: `K_1` is trivially flattening-SNF rigid. -/
theorem flattening_rigid_K1 : IsFlatteningRigid K1 := by
  intro U _
  refine ⟨GLZ.id 1, fun A => ?_⟩
  simp only [GLZ.id]
  rw [congAct_id]
  constructor
  · intro hA
    exact ⟨U.skew A hA, fun i j _ => by
      have hi : i = 0 := Fin.ext (by omega)
      have hj : j = 0 := Fin.ext (by omega)
      subst hi; subst hj; have := U.skew A hA 0 0; omega⟩
  · intro ⟨hsk, _⟩
    apply U.double_ann A hsk
    intro B _
    simp only [altPair2, intSum]
    have h0 : A 0 0 = 0 := by have := hsk 0 0; omega
    simp [h0]

/-! ### Zero-Dependency Extended Euclidean Algorithm, Bézout Completion, Lemma 3.4, & Theorem 3.4 -/

/-- Extended Euclidean algorithm on `Nat`: returns `(x, y)` with `a * x + b * y = gcd(a, b)`. -/
def extGcdNat : Nat → Nat → Int × Int
  | 0, _ => (0, 1)
  | a + 1, b =>
    let r := b % (a + 1)
    let q := b / (a + 1)
    let p := extGcdNat r (a + 1)
    (p.2 - (q : Int) * p.1, p.1)
termination_by a _ => a
decreasing_by exact Nat.mod_lt b (Nat.succ_pos a)

theorem extGcdNat_spec : ∀ (a b : Nat),
    (a : Int) * (extGcdNat a b).1 + (b : Int) * (extGcdNat a b).2 = (Nat.gcd a b : Int) := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro b
    cases a with
    | zero =>
      simp [extGcdNat]
    | succ a' =>
      unfold extGcdNat
      have hlt : b % (a' + 1) < a' + 1 := Nat.mod_lt b (Nat.succ_pos a')
      have hih := ih (b % (a' + 1)) hlt (a' + 1)
      have hdiv : (b : Int) = ((b / (a' + 1) : Nat) : Int) * ((a' + 1 : Nat) : Int) + ((b % (a' + 1) : Nat) : Int) := by
        have hnat : (b / (a' + 1)) * (a' + 1) + b % (a' + 1) = b := by
          rw [Nat.mul_comm]; exact Nat.div_add_mod b (a' + 1)
        omega
      have hgcd : Nat.gcd (a' + 1) b = Nat.gcd (b % (a' + 1)) (a' + 1) := by
        rw [Nat.gcd_rec]
      rw [hgcd, ← hih]
      let p := extGcdNat (b % (a' + 1)) (a' + 1)
      let q : Int := ((b / (a' + 1) : Nat) : Int)
      let r : Int := ((b % (a' + 1) : Nat) : Int)
      let m : Int := ((a' + 1 : Nat) : Int)
      show m * (p.2 - q * p.1) + (b : Int) * p.1 = r * p.1 + m * p.2
      calc m * (p.2 - q * p.1) + (b : Int) * p.1
          = m * p.2 - m * (q * p.1) + (q * m + r) * p.1 := by rw [Int.mul_sub, hdiv]
        _ = m * p.2 - (m * q) * p.1 + ((q * m) * p.1 + r * p.1) := by rw [Int.mul_assoc, Int.add_mul]
        _ = r * p.1 + m * p.2 := by rw [Int.mul_comm q m]; omega

/-- Signed extended Euclidean algorithm on `Int`: `a * x + b * y = Int.gcd a b`. -/
def extGcdInt (a b : Int) : Int × Int :=
  let p := extGcdNat a.natAbs b.natAbs
  let sx : Int := if a < 0 then -1 else 1
  let sy : Int := if b < 0 then -1 else 1
  (sx * p.1, sy * p.2)

theorem extGcdInt_spec (a b : Int) :
    a * (extGcdInt a b).1 + b * (extGcdInt a b).2 = (Int.gcd a b : Int) := by
  simp only [extGcdInt, Int.gcd]
  have ha : a * (if a < 0 then (-1 : Int) else 1) = (a.natAbs : Int) := by
    split <;> omega
  have hb : b * (if b < 0 then (-1 : Int) else 1) = (b.natAbs : Int) := by
    split <;> omega
  rw [← Int.mul_assoc, ha, ← Int.mul_assoc, hb]
  exact extGcdNat_spec a.natAbs b.natAbs

/-- `GL_2(Z)` matrix `M` sending `(a, b)` to `(0, gcd(a, b))` when `gcd(a, b) ≠ 0`. -/
def bezout2Last (a b : Int) (hg : (Int.gcd a b : Int) ≠ 0) :
    { M : GLZ 2 // M.mat ⟨0, by decide⟩ ⟨0, by decide⟩ * a + M.mat ⟨0, by decide⟩ ⟨1, by decide⟩ * b = 0 ∧
                 M.mat ⟨1, by decide⟩ ⟨0, by decide⟩ * a + M.mat ⟨1, by decide⟩ ⟨1, by decide⟩ * b = (Int.gcd a b : Int) } := by
  let g : Int := (Int.gcd a b : Int)
  let x : Int := (extGcdInt a b).1
  let y : Int := (extGcdInt a b).2
  let a' : Int := a / g
  let b' : Int := b / g
  have hbez : a * x + b * y = g := extGcdInt_spec a b
  have ha' : a' * g = a := Int.ediv_mul_cancel (Int.gcd_dvd_left a b)
  have hb' : b' * g = b := Int.ediv_mul_cancel (Int.gcd_dvd_right a b)
  have hdet : x * a' + y * b' = 1 := by
    have hmul : (x * a' + y * b') * g = 1 * g := by
      calc (x * a' + y * b') * g
          = x * (a' * g) + y * (b' * g) := by rw [Int.add_mul, Int.mul_assoc, Int.mul_assoc]
        _ = x * a + y * b := by rw [ha', hb']
        _ = a * x + b * y := by rw [Int.mul_comm x a, Int.mul_comm y b]
        _ = g := hbez
        _ = 1 * g := (Int.one_mul g).symm
    exact Int.eq_of_mul_eq_mul_right hg hmul
  let Mmat : IntMat 2 2 := fun i j =>
    match i.val, j.val with
    | 0, 0 => -b'
    | 0, 1 => a'
    | 1, 0 => x
    | 1, 1 => y
    | _, _ => 0
  let Minv : IntMat 2 2 := fun i j =>
    match i.val, j.val with
    | 0, 0 => -y
    | 0, 1 => a'
    | 1, 0 => x
    | 1, 1 => b'
    | _, _ => 0
  refine ⟨⟨Mmat, Minv, ?_, ?_⟩, ?_, ?_⟩
  · funext i j; rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
    match i, j with
    | 0, 0 =>
      simp only [intMatMul, intSum_two, Mmat, Minv, intId, ↓reduceIte]
      rw [Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.mul_comm b' y, Int.mul_comm a' x, Int.add_comm]
      exact hdet
    | 0, 1 =>
      simp only [intMatMul, intSum_two, Mmat, Minv, intId, Fin.mk.injEq, show (0 : Nat) ≠ 1 by omega, ↓reduceIte]
      rw [Int.neg_mul, Int.mul_comm b' a']; omega
    | 1, 0 =>
      simp only [intMatMul, intSum_two, Mmat, Minv, intId, Fin.mk.injEq, show (1 : Nat) ≠ 0 by omega, ↓reduceIte]
      rw [Int.mul_neg, Int.mul_comm y x]; omega
    | 1, 1 =>
      simp only [intMatMul, intSum_two, Mmat, Minv, intId, ↓reduceIte]
      exact hdet
    | _ + 2, _ | _, _ + 2 => omega
  · funext i j; rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
    match i, j with
    | 0, 0 =>
      simp only [intMatMul, intSum_two, Mmat, Minv, intId, ↓reduceIte]
      rw [Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.mul_comm a' x, Int.add_comm]
      exact hdet
    | 0, 1 =>
      simp only [intMatMul, intSum_two, Mmat, Minv, intId, Fin.mk.injEq, show (0 : Nat) ≠ 1 by omega, ↓reduceIte]
      rw [Int.neg_mul, Int.mul_comm y a']; omega
    | 1, 0 =>
      simp only [intMatMul, intSum_two, Mmat, Minv, intId, Fin.mk.injEq, show (1 : Nat) ≠ 0 by omega, ↓reduceIte]
      rw [Int.mul_neg, Int.mul_comm b' x]; omega
    | 1, 1 =>
      simp only [intMatMul, intSum_two, Mmat, Minv, intId, ↓reduceIte]
      rw [Int.mul_comm b' y]; exact hdet
    | _ + 2, _ | _, _ + 2 => omega
  · simp only [Mmat]
    calc (-b') * a + a' * b
        = (-b') * (a' * g) + a' * (b' * g) := by rw [ha', hb']
      _ = 0 := by rw [Int.neg_mul, ← Int.mul_assoc, ← Int.mul_assoc, Int.mul_comm b' a']; omega
  · simp only [Mmat]
    calc x * a + y * b = a * x + b * y := by rw [Int.mul_comm x a, Int.mul_comm y b]
      _ = g := hbez

/-- **Primitive-vector reduction in `GL_{n+1}(Z)`:** For every nonzero integer vector
    `v : Fin (n+1) → Int`, there exists `R : GLZ (n+1)` and `g ≠ 0` such that
    `R.inv * v = (0, ..., 0, g)`. -/
theorem exists_glz_last_col_scaled :
    ∀ {n : Nat} (v : Fin (n + 1) → Int), (∃ i, v i ≠ 0) →
      ∃ (R : GLZ (n + 1)) (g : Int), g ≠ 0 ∧
        (∀ i : Fin n, intSum (fun k => R.inv i.castSucc k * v k) = 0) ∧
        intSum (fun k => R.inv (Fin.last n) k * v k) = g
  | 0, v, ⟨i, hi⟩ => by
    have hi0 : i = 0 := Fin.ext (by omega)
    subst hi0
    refine ⟨GLZ.id 1, v 0, hi, fun j => j.elim0, ?_⟩
    simp [GLZ.id, intSum, intId, Fin.last]
  | n + 1, v, ⟨i0, hi0⟩ => by
    let vh : Fin (n + 1) → Int := fun j => v j.castSucc
    let b : Int := v (Fin.last (n + 1))
    by_cases hhead : ∃ j : Fin (n + 1), vh j ≠ 0
    · rcases exists_glz_last_col_scaled vh hhead with ⟨R1, g1, hg1, hR1_zero, hR1_last⟩
      have hgcd : (Int.gcd g1 b : Int) ≠ 0 := by
        intro h0
        have hnat : Int.gcd g1 b = 0 := Int.ofNat_eq_zero.mp h0
        have : g1 = 0 := by
          have hdvd : (Int.gcd g1 b : Int) ∣ g1 := Int.gcd_dvd_left g1 b
          rw [h0] at hdvd
          exact Int.zero_dvd.mp hdvd
        exact hg1 this
      rcases bezout2Last g1 b hgcd with ⟨M2, hM2_0, hM2_1⟩
      -- Note: `M2.mat` reduces `(g1, b)` to `(0, gcd(g1, b))`, so we place `M2.inv` as `.mat` and `M2.mat` as `.inv`!
      let M2_flip : GLZ 2 := ⟨M2.inv, M2.mat, M2.inv_mul, M2.mul_inv⟩
      let R : GLZ (n + 2) := (R1.ext1).mul (GLZ.last2 n M2_flip)
      refine ⟨R, (Int.gcd g1 b : Int), hgcd, ?_, ?_⟩
      · -- First show `R1.ext1.inv * v` equals `(0, ..., 0, g1, b)`
        have hv1 : ∀ r : Fin (n + 2),
            intSum (fun k => R1.ext1.inv r k * v k) =
            if hr : r.val < n then 0
            else if r.val = n then g1 else b := by
          intro r
          rw [intSum_snoc]
          simp only [GLZ.ext1]
          by_cases hr : r.val < n + 1
          · simp only [matExt1, hr, ↓reduceDIte, Fin.val_last, Nat.lt_irrefl, Int.zero_mul, Int.add_zero]
            have hcongr : ∀ k : Fin (n + 1),
                (if hk : k.castSucc.val < n + 1 then R1.inv ⟨r.val, hr⟩ ⟨k.castSucc.val, hk⟩ else 0) * v k.castSucc =
                R1.inv ⟨r.val, hr⟩ k * vh k := fun k => by
              simp only [Fin.val_castSucc, k.isLt, ↓reduceDIte]; rfl
            rw [intSum_congr hcongr]
            by_cases hrn : r.val < n
            · simp only [hrn, ↓reduceDIte]
              exact hR1_zero ⟨r.val, hrn⟩
            · have hreq : r.val = n := by omega
              have hfin : (⟨r.val, hr⟩ : Fin (n + 1)) = Fin.last n := Fin.ext hreq
              rw [dite_false_of hrn, ite_true_of hreq, hfin]
              exact hR1_last
          · have hrn : ¬ (r.val < n) := by omega
            have hrne : r.val ≠ n := by omega
            simp only [matExt1, hr, ↓reduceDIte, Fin.val_last, Nat.lt_irrefl, Int.one_mul, hrn, hrne, ↓reduceIte]
            rw [intSum_eq_zero (fun k => by simp only [Fin.val_castSucc, k.isLt, ↓reduceIte, Int.zero_mul]), Int.zero_add]
        have hstep : ∀ row : Fin (n + 2),
            intSum (fun k => R.inv row k * v k) =
            intSum (fun t => (GLZ.last2 n M2_flip).inv row t * intSum (fun k => R1.ext1.inv t k * v k)) := by
          intro row
          simp only [R, GLZ.mul, intMatMul]
          calc intSum (fun k => intSum (fun t => (GLZ.last2 n M2_flip).inv row t * R1.ext1.inv t k) * v k)
              = intSum (fun k => intSum (fun t => ((GLZ.last2 n M2_flip).inv row t * R1.ext1.inv t k) * v k)) := by
                  apply intSum_congr; intro k; rw [← intSum_mul_right]
            _ = intSum (fun t => intSum (fun k => ((GLZ.last2 n M2_flip).inv row t * R1.ext1.inv t k) * v k)) :=
                  intSum_comm _
            _ = intSum (fun t => (GLZ.last2 n M2_flip).inv row t * intSum (fun k => R1.ext1.inv t k * v k)) := by
                  apply intSum_congr; intro t; rw [← intSum_mul_left]
                  apply intSum_congr; intro k; exact Int.mul_assoc _ _ _
        intro i
        rw [hstep i.castSucc]
        rw [intSum_snoc, intSum_snoc]
        have hpref : intSum (fun t : Fin n =>
            (GLZ.last2 n M2_flip).inv i.castSucc t.castSucc.castSucc *
            intSum (fun k => R1.ext1.inv t.castSucc.castSucc k * v k)) = 0 :=
          intSum_eq_zero (fun t => by
            rw [hv1 t.castSucc.castSucc]
            simp only [Fin.val_castSucc, t.isLt, ↓reduceDIte, Int.mul_zero])
        rw [hpref, Int.zero_add]
        rw [hv1 (Fin.last n).castSucc, hv1 (Fin.last (n + 1))]
        simp only [Fin.val_castSucc, Fin.val_last, Nat.lt_irrefl, ↓reduceDIte, ↓reduceIte,
          show ¬(n + 1 < n) by omega, show n + 1 ≠ n by omega]
        by_cases hin : i.val < n
        · have hi1 : i.castSucc.val < n := hin
          have hne1 : i.castSucc ≠ (Fin.last n).castSucc := fun h => by
            have := congrArg Fin.val h; simp at this; omega
          have hne2 : i.castSucc ≠ Fin.last (n + 1) := fun h => by
            have := congrArg Fin.val h; simp at this; omega
          simp only [GLZ.last2, matLast2, hi1, hne1, hne2, ↓reduceDIte, ↓reduceIte,
            Int.zero_mul, Int.add_zero]
        · have hieq : i.val = n := by omega
          simp only [GLZ.last2, matLast2, M2_flip, Fin.val_castSucc, Fin.val_last,
            hieq, Nat.lt_irrefl, ↓reduceDIte, show ¬(n + 1 < n) by omega, Nat.sub_self,
            show n + 1 - n = 1 by omega]
          exact hM2_0
      · -- Last coordinate equals `gcd(g1, b)`
        have hv1 : ∀ r : Fin (n + 2),
            intSum (fun k => R1.ext1.inv r k * v k) =
            if hr : r.val < n then 0
            else if r.val = n then g1 else b := by
          intro r
          rw [intSum_snoc]
          simp only [GLZ.ext1]
          by_cases hr : r.val < n + 1
          · simp only [matExt1, hr, ↓reduceDIte, Fin.val_last, Nat.lt_irrefl, Int.zero_mul, Int.add_zero]
            have hcongr : ∀ k : Fin (n + 1),
                (if hk : k.castSucc.val < n + 1 then R1.inv ⟨r.val, hr⟩ ⟨k.castSucc.val, hk⟩ else 0) * v k.castSucc =
                R1.inv ⟨r.val, hr⟩ k * vh k := fun k => by
              simp only [Fin.val_castSucc, k.isLt, ↓reduceDIte]; rfl
            rw [intSum_congr hcongr]
            by_cases hrn : r.val < n
            · simp only [hrn, ↓reduceDIte]; exact hR1_zero ⟨r.val, hrn⟩
            · have hreq : r.val = n := by omega
              have hfin : (⟨r.val, hr⟩ : Fin (n + 1)) = Fin.last n := Fin.ext hreq
              rw [dite_false_of hrn, ite_true_of hreq, hfin]; exact hR1_last
          · have hrn : ¬ (r.val < n) := by omega
            have hrne : r.val ≠ n := by omega
            simp only [matExt1, hr, ↓reduceDIte, Fin.val_last, Nat.lt_irrefl, Int.one_mul, hrn, hrne, ↓reduceIte]
            rw [intSum_eq_zero (fun k => by simp only [Fin.val_castSucc, k.isLt, ↓reduceIte, Int.zero_mul]), Int.zero_add]
        have hstep :
            intSum (fun k => R.inv (Fin.last (n + 1)) k * v k) =
            intSum (fun t => (GLZ.last2 n M2_flip).inv (Fin.last (n + 1)) t * intSum (fun k => R1.ext1.inv t k * v k)) := by
          simp only [R, GLZ.mul, intMatMul]
          calc intSum (fun k => intSum (fun t => (GLZ.last2 n M2_flip).inv (Fin.last (n + 1)) t * R1.ext1.inv t k) * v k)
              = intSum (fun k => intSum (fun t => ((GLZ.last2 n M2_flip).inv (Fin.last (n + 1)) t * R1.ext1.inv t k) * v k)) := by
                  apply intSum_congr; intro k; rw [← intSum_mul_right]
            _ = intSum (fun t => intSum (fun k => ((GLZ.last2 n M2_flip).inv (Fin.last (n + 1)) t * R1.ext1.inv t k) * v k)) :=
                  intSum_comm _
            _ = intSum (fun t => (GLZ.last2 n M2_flip).inv (Fin.last (n + 1)) t * intSum (fun k => R1.ext1.inv t k * v k)) := by
                  apply intSum_congr; intro t; rw [← intSum_mul_left]
                  apply intSum_congr; intro k; exact Int.mul_assoc _ _ _
        rw [hstep, intSum_snoc, intSum_snoc]
        have hpref : intSum (fun t : Fin n =>
            (GLZ.last2 n M2_flip).inv (Fin.last (n + 1)) t.castSucc.castSucc *
            intSum (fun k => R1.ext1.inv t.castSucc.castSucc k * v k)) = 0 :=
          intSum_eq_zero (fun t => by
            rw [hv1 t.castSucc.castSucc]
            simp only [Fin.val_castSucc, t.isLt, ↓reduceDIte, Int.mul_zero])
        rw [hpref, Int.zero_add]
        rw [hv1 (Fin.last n).castSucc, hv1 (Fin.last (n + 1))]
        simp only [GLZ.last2, matLast2, M2_flip, Fin.val_castSucc, Fin.val_last,
          Nat.lt_irrefl, ↓reduceDIte, ↓reduceIte, show ¬(n + 1 < n) by omega,
          show n + 1 ≠ n by omega, Nat.sub_self, show n + 1 - n = 1 by omega]
        exact hM2_1
    · -- All coordinates of `vh` are 0, so `b ≠ 0` and `GLZ.id` works!
      have hvh0 : ∀ j : Fin (n + 1), v j.castSucc = 0 := by
        intro j; by_cases h : v j.castSucc = 0
        · exact h
        · exact absurd ⟨j, h⟩ hhead
      have hb : b ≠ 0 := by
        by_cases hi : i0.val < n + 1
        · exact absurd (hvh0 ⟨i0.val, hi⟩) hi0
        · have hlt := i0.isLt
          have heq : i0 = Fin.last (n + 1) := Fin.ext (by simp [Fin.last]; omega)
          rw [heq] at hi0; exact hi0
      refine ⟨GLZ.id (n + 2), b, hb, ?_, ?_⟩
      · intro i
        simp only [GLZ.id, intId]
        have hcongr : ∀ k : Fin (n + 2), (if i.castSucc = k then (1 : Int) else 0) * v k =
            if i.castSucc = k then v k else 0 := fun k => by by_cases h : i.castSucc = k <;> simp [h]
        rw [intSum_congr hcongr, intSum_ite_eq' i.castSucc]
        exact hvh0 i
      · simp only [GLZ.id, intId]
        have hcongr : ∀ k : Fin (n + 2), (if Fin.last (n + 1) = k then (1 : Int) else 0) * v k =
            if Fin.last (n + 1) = k then v k else 0 := fun k => by by_cases h : Fin.last (n + 1) = k <;> simp [h]
        rw [intSum_congr hcongr, intSum_ite_eq' (Fin.last (n + 1))]

/-- Restrict an `(n+1) × (n+1)` matrix to its top-left `n × n` block. -/
def matRestrict {n : Nat} (A : IntMat (n + 1) (n + 1)) : IntMat n n :=
  fun i j => A i.castSucc j.castSucc

/-- Embed an `n × n` matrix into `(n+1) × (n+1)` padded by zeros in the last row/col. -/
def matPad0 {n : Nat} (A : IntMat n n) : IntMat (n + 1) (n + 1) :=
  fun i j =>
    if hi : i.val < n then
      if hj : j.val < n then A ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else 0

theorem matPad0_castSucc {n : Nat} (A : IntMat n n) (i j : Fin n) :
    matPad0 A i.castSucc j.castSucc = A i j := by
  simp only [matPad0, Fin.val_castSucc, i.isLt, j.isLt, ↓reduceDIte]

theorem matPad0_last_row {n : Nat} (A : IntMat n n) (j : Fin (n + 1)) :
    matPad0 A (Fin.last n) j = 0 := by
  simp only [matPad0, Fin.val_last, Nat.lt_irrefl, ↓reduceDIte]

theorem matPad0_last_col {n : Nat} (A : IntMat n n) (i : Fin (n + 1)) :
    matPad0 A i (Fin.last n) = 0 := by
  simp only [matPad0, Fin.val_last, Nat.lt_irrefl, ↓reduceDIte]
  split <;> rfl

/-- **Lemma 3.4 (Isolated-vertex preservation):** Adding an isolated vertex preserves
    mode-3 flattening-SNF rigidity. -/
theorem flattening_rigid_addIsolated {n : Nat} (H : SimpleGraph n)
    (hH : IsFlatteningRigid H) : IsFlatteningRigid H.addIsolated := by
  intro U ⟨c, P, Q, hc, hPQ, hQP, hUW, hWU⟩
  let v : Fin (n + 1) → Int := fun k => P k (Fin.last n)
  have hv_ne : ∃ i, v i ≠ 0 := by
    apply Classical.byContradiction
    intro hall
    have hv0 : ∀ k, P k (Fin.last n) = 0 := fun k =>
      Classical.byContradiction (fun h => hall ⟨k, h⟩)
    have hdiag := congrFun (congrFun hQP (Fin.last n)) (Fin.last n)
    simp only [intMatMul, intMatScale, intId, ↓reduceIte, Int.mul_one] at hdiag
    rw [intSum_eq_zero (fun k => by rw [hv0 k, Int.mul_zero])] at hdiag
    exact hc hdiag.symm
  rcases exists_glz_last_col_scaled v hv_ne with ⟨R, g, hg, hRv_zero, hRv_last⟩
  -- Set `P' = R.inv * P` and `Q' = Q * R`. Notice `P' * Q' = c * I`, `Q' * P' = c * I`,
  -- and the last column of `P'` is `(0, ..., 0, g)`.
  let P' : IntMat (n + 1) (n + 1) := intMatMul R.inv P
  let Q' : IntMat (n + 1) (n + 1) := intMatMul Q R.mat
  have hP'Q' : intMatMul P' Q' = intMatScale c (intId (n + 1)) := by
    calc intMatMul (intMatMul R.inv P) (intMatMul Q R.mat)
        = intMatMul R.inv (intMatMul (intMatMul P Q) R.mat) := by
            rw [intMatMul_assoc, ← intMatMul_assoc P]
      _ = intMatMul R.inv (intMatMul (intMatScale c (intId (n + 1))) R.mat) := by rw [hPQ]
      _ = intMatScale c (intMatMul R.inv R.mat) := by
            funext i j; simp only [intMatMul, intMatScale, intId]
            rw [← intSum_mul_left]
            apply intSum_congr; intro t
            have hinner : intSum (fun s => (c * if t = s then 1 else 0) * R.mat s j) = c * R.mat t j := by
              have hcongr : ∀ s : Fin (n + 1), (c * if t = s then (1 : Int) else 0) * R.mat s j =
                  if t = s then c * R.mat s j else 0 := fun s => by by_cases h : t = s <;> simp [h]
              rw [intSum_congr hcongr, intSum_ite_eq' t]
            rw [hinner, ← Int.mul_assoc, Int.mul_comm (R.inv i t) c, Int.mul_assoc]
      _ = intMatScale c (intId (n + 1)) := by rw [R.inv_mul]
  have hQ'P' : intMatMul Q' P' = intMatScale c (intId (n + 1)) := by
    calc intMatMul (intMatMul Q R.mat) (intMatMul R.inv P)
        = intMatMul Q (intMatMul (intMatMul R.mat R.inv) P) := by
            rw [intMatMul_assoc, ← intMatMul_assoc R.mat]
      _ = intMatMul Q P := by rw [R.mul_inv, intMatMul_id_left]
      _ = intMatScale c (intId (n + 1)) := hQP
  have hP'_last : ∀ i : Fin n, P' i.castSucc (Fin.last n) = 0 := hRv_zero
  have hP'_diag : P' (Fin.last n) (Fin.last n) = g := hRv_last
  -- Deduce that the last column of `Q'` ALSO has zeros in the first `n` rows!
  have hQ'_last : ∀ i : Fin n, Q' i.castSucc (Fin.last n) = 0 := by
    intro i
    have h := congrFun (congrFun hQ'P' i.castSucc) (Fin.last n)
    simp only [intMatMul, intMatScale, intId] at h
    have hne : i.castSucc ≠ Fin.last n := fun heq => by
      have := congrArg Fin.val heq; simp at this; omega
    simp only [hne, ↓reduceIte, Int.mul_zero] at h
    rw [intSum_snoc] at h
    rw [intSum_eq_zero (fun k => by rw [hP'_last k, Int.mul_zero]), Int.zero_add,
        hP'_diag] at h
    rcases Int.mul_eq_zero.mp h with h0 | h0
    · exact h0
    · exact absurd h0 hg
  -- Define `U'` as the pushforward `congAct R.mat U` (last row/col vanish on `U'`!)
  have hU'_zero : ∀ A, U.mem A → ∀ j, congAct R.mat A (Fin.last n) j = 0 ∧ congAct R.mat A j (Fin.last n) = 0 := by
    intro A hA
    -- `congAct P' (congAct R.mat A) = congAct P A ∈ W_{H.addIsolated}`, so its last row/col are 0.
    -- Better: `B := congAct P A ∈ W_{H.addIsolated}`, so `congAct Q' B = congAct (P*Q*R) A = c^2 * congAct R A`!
    let B := congAct P A
    have hB : (graphLattice H.addIsolated).mem B := hUW A hA
    have hB0 : ∀ k, B (Fin.last n) k = 0 ∧ B k (Fin.last n) = 0 := fun k =>
      ⟨hB.2 (Fin.last n) k (by simp [addIsolated]), hB.2 k (Fin.last n) (by simp [addIsolated])⟩
    have hQB_eq : congAct Q' B = intMatScale (c * c) (congAct R.mat A) := by
      calc congAct Q' (congAct P A)
          = congAct (intMatMul P Q') A := congAct_comp P Q' A
        _ = congAct (intMatMul (intMatMul P Q) R.mat) A := by rw [← intMatMul_assoc]
        _ = congAct (intMatMul (intMatScale c (intId (n + 1))) R.mat) A := by rw [hPQ]
        _ = congAct (intMatScale c R.mat) A := by
              congr 1; funext i j; simp only [intMatMul, intMatScale, intId]
              have hcongr : ∀ t : Fin (n + 1), (c * if i = t then (1 : Int) else 0) * R.mat t j =
                  if i = t then c * R.mat t j else 0 := fun t => by by_cases h : i = t <;> simp [h]
              rw [intSum_congr hcongr, intSum_ite_eq' i]
        _ = intMatScale (c * c) (congAct R.mat A) := by
              funext i j; simp only [congAct, intMatScale, intMatTrans, intMatMul]
              rw [← intSum_mul_left]
              apply intSum_congr; intro a
              rw [← intSum_mul_left, ← intSum_mul_left, ← intSum_mul_left]
              apply intSum_congr; intro b
              calc (c * R.mat a i) * (A a b * (c * R.mat b j))
                  = c * (c * (R.mat a i * (A a b * R.mat b j))) := by
                      rw [Int.mul_assoc c (R.mat a i), ← Int.mul_assoc (R.mat a i),
                          Int.mul_comm (R.mat a i) (A a b), Int.mul_assoc (A a b),
                          ← Int.mul_assoc (R.mat a i) c, Int.mul_comm (R.mat a i) c,
                          Int.mul_assoc c, ← Int.mul_assoc (A a b) c, Int.mul_comm (A a b) c,
                          Int.mul_assoc c, ← Int.mul_assoc (A a b), Int.mul_comm (A a b) (R.mat a i),
                          Int.mul_assoc (R.mat a i)]
                _ = (c * c) * (R.mat a i * (A a b * R.mat b j)) := (Int.mul_assoc _ _ _).symm
    have hQB_last : ∀ j, congAct Q' B j (Fin.last n) = 0 := by
      intro j
      simp only [congAct, intMatMul, intMatTrans]
      exact intSum_eq_zero (fun a => by
        rw [intSum_snoc, intSum_eq_zero (fun b => by rw [hQ'_last b, Int.mul_zero]),
            Int.zero_add, (hB0 a).2, Int.zero_mul, Int.mul_zero])
    intro j
    have h1 := congrFun (congrFun hQB_eq j) (Fin.last n)
    rw [hQB_last j] at h1
    simp only [intMatScale] at h1
    have hcc : c * c ≠ 0 := Int.mul_ne_zero hc hc
    have hcol : congAct R.mat A j (Fin.last n) = 0 := by
      rcases Int.mul_eq_zero.mp h1.symm with h0 | h0
      · exact absurd h0 hcc
      · exact h0
    have hrow : congAct R.mat A (Fin.last n) j = 0 := by
      rw [congAct_skew R.mat A (U.skew A hA) (Fin.last n) j, hcol]; rfl
    exact ⟨hrow, hcol⟩
  -- Define the restricted saturated sublattice `U0 : SatSublattice n`
  let U0 : SatSublattice n := {
    mem := fun X => U.mem (congAct R.inv (matPad0 X))
    skew := fun X hX i j => by
      have h := congAct_skew R.mat (congAct R.inv (matPad0 X)) (U.skew _ hX) i.castSucc j.castSucc
      rw [congAct_comp, R.inv_mul, congAct_id, matPad0_castSucc, matPad0_castSucc] at h
      exact h
    double_ann := by
      intro X hXskew hXann
      have hpad_skew : ∀ i j, matPad0 X i j = - matPad0 X j i := by
        intro i j; simp only [matPad0]
        by_cases hi : i.val < n
        · by_cases hj : j.val < n
          · simp only [hi, hj, ↓reduceDIte]; exact hXskew ⟨i.val, hi⟩ ⟨j.val, hj⟩
          · simp [hi, hj]
        · by_cases hj : j.val < n <;> simp [hi, hj]
      apply U.double_ann (congAct R.inv (matPad0 X)) (congAct_skew R.inv _ hpad_skew)
      intro B hB
      -- `altPair2 (congAct R.inv (matPad0 X)) B = altPair2 (matPad0 X) (congAct (intMatTrans R.inv) B)`
      rw [altPair2_congAct]
      let B0 : IntMat n n := matRestrict (congAct (intMatTrans R.inv) B)
      have hpair_eq : ∀ Y : IntMat n n,
          altPair2 (matPad0 Y) (congAct (intMatTrans R.inv) B) = altPair2 Y B0 := by
        intro Y
        simp only [altPair2, B0, matRestrict]
        rw [intSum_snoc]
        have hlast : intSum (fun j => matPad0 Y (Fin.last n) j * congAct (intMatTrans R.inv) B (Fin.last n) j) = 0 :=
          intSum_eq_zero (fun j => by rw [matPad0_last_row, Int.zero_mul])
        rw [hlast, Int.add_zero]
        apply intSum_congr; intro i
        rw [intSum_snoc, matPad0_last_col, Int.zero_mul, Int.add_zero]
        apply intSum_congr; intro j
        rw [matPad0_castSucc]
      rw [hpair_eq X]
      apply hXann B0
      intro Y hY
      rw [← hpair_eq Y, ← altPair2_congAct]
      exact hB _ hY
  }
  -- Show `GLQEquiv U0 (graphLattice H)` via `(c, matRestrict P', matRestrict Q')`
  let P0 : IntMat n n := matRestrict P'
  let Q0 : IntMat n n := matRestrict Q'
  have hP0Q0 : intMatMul P0 Q0 = intMatScale c (intId n) := by
    funext i j
    have h := congrFun (congrFun hP'Q' i.castSucc) j.castSucc
    simp only [intMatMul, intMatScale, intId] at h ⊢
    rw [intSum_snoc] at h
    rw [hP'_last i, Int.zero_mul, Int.add_zero] at h
    have hiff : (i.castSucc = j.castSucc) ↔ (i = j) :=
      ⟨fun heq => Fin.ext (congrArg (fun x : Fin (n + 1) => x.val) heq), fun heq => heq ▸ rfl⟩
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte] at h ⊢; exact h
    · have hne : i.castSucc ≠ j.castSucc := fun heq => hij (hiff.mp heq)
      simp only [hij, hne, ↓reduceIte] at h ⊢; exact h
  have hQ0P0 : intMatMul Q0 P0 = intMatScale c (intId n) := by
    funext i j
    have h := congrFun (congrFun hQ'P' i.castSucc) j.castSucc
    simp only [intMatMul, intMatScale, intId] at h ⊢
    rw [intSum_snoc] at h
    rw [hQ'_last i, Int.zero_mul, Int.add_zero] at h
    have hiff : (i.castSucc = j.castSucc) ↔ (i = j) :=
      ⟨fun heq => Fin.ext (congrArg (fun x : Fin (n + 1) => x.val) heq), fun heq => heq ▸ rfl⟩
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte] at h ⊢; exact h
    · have hne : i.castSucc ≠ j.castSucc := fun heq => hij (hiff.mp heq)
      simp only [hij, hne, ↓reduceIte] at h ⊢; exact h
  have hcong_pad : ∀ (M : IntMat (n + 1) (n + 1)) (X : IntMat n n),
      (∀ i : Fin n, M i.castSucc (Fin.last n) = 0) →
      congAct M (matPad0 X) = matPad0 (congAct (matRestrict M) X) := by
    intro M X hMlast
    funext i j
    simp only [congAct, intMatMul, intMatTrans]
    rw [intSum_snoc]
    have hlast_a : M (Fin.last n) i * intSum (fun b => matPad0 X (Fin.last n) b * M b j) = 0 := by
      rw [intSum_eq_zero (fun b => by rw [matPad0_last_row, Int.zero_mul]), Int.mul_zero]
    rw [hlast_a, Int.add_zero]
    by_cases hi : i.val < n
    · by_cases hj : j.val < n
      · have hi_eq : i = (⟨i.val, hi⟩ : Fin n).castSucc := rfl
        have hj_eq : j = (⟨j.val, hj⟩ : Fin n).castSucc := rfl
        rw [hi_eq, hj_eq, matPad0_castSucc]
        simp only [intMatMul, intMatTrans, matRestrict]
        apply intSum_congr; intro a
        rw [intSum_snoc, matPad0_last_col, Int.zero_mul, Int.add_zero]
        congr 1; apply intSum_congr; intro b
        rw [matPad0_castSucc]
      · have hjlt := j.isLt
        have hjeq : j = Fin.last n := Fin.ext (by simp [Fin.last]; omega)
        subst hjeq
        rw [matPad0_last_col]
        exact intSum_eq_zero (fun a => by
          rw [intSum_snoc, intSum_eq_zero (fun b => by rw [hMlast b, Int.mul_zero]), Int.zero_add,
              matPad0_last_col, Int.zero_mul, Int.mul_zero])
    · have hilt := i.isLt
      have hieq : i = Fin.last n := Fin.ext (by simp [Fin.last]; omega)
      subst hieq
      rw [matPad0_last_row]
      exact intSum_eq_zero (fun a => by rw [hMlast a, Int.zero_mul])
  have hU0_Q : GLQEquiv U0 (graphLattice H) := by
    refine ⟨c, P0, Q0, hc, hP0Q0, hQ0P0, ?_, ?_⟩
    · intro X hX
      have hPX : (graphLattice H.addIsolated).mem (congAct P' (matPad0 X)) := by
        have := hUW _ hX
        rw [congAct_comp] at this
        exact this
      rw [hcong_pad P' X hP'_last] at hPX
      refine ⟨fun i j => ?_, fun i j hna => ?_⟩
      · have h := hPX.1 i.castSucc j.castSucc
        rw [matPad0_castSucc, matPad0_castSucc] at h; exact h
      · have h := hPX.2 i.castSucc j.castSucc (by simp [addIsolated, i.isLt, j.isLt, hna])
        rw [matPad0_castSucc] at h; exact h
    · intro Y hY
      have hYpad : (graphLattice H.addIsolated).mem (matPad0 Y) := by
        refine ⟨?_, ?_⟩
        · intro i j; simp only [matPad0]
          by_cases hi : i.val < n
          · by_cases hj : j.val < n
            · simp only [hi, hj, ↓reduceDIte]; exact hY.1 ⟨i.val, hi⟩ ⟨j.val, hj⟩
            · simp [hi, hj]
          · by_cases hj : j.val < n <;> simp [hi, hj]
        · intro i j hna; simp only [matPad0]
          by_cases hi : i.val < n
          · by_cases hj : j.val < n
            · simp only [hi, hj, ↓reduceDIte]
              apply hY.2
              intro hadj; apply hna; simp [addIsolated, hi, hj, hadj]
            · simp [hi, hj]
          · simp [hi]
      have hQ := hWU (matPad0 Y) hYpad
      have heq : congAct R.inv (matPad0 (congAct Q0 Y)) = congAct Q (matPad0 Y) := by
        rw [← hcong_pad Q' Y hQ'_last, congAct_comp]
        have hQR : intMatMul Q' R.inv = Q := by
          simp only [Q', intMatMul_assoc, R.mul_inv, intMatMul_id_right]
        rw [hQR]
      show U.mem (congAct R.inv (matPad0 (congAct Q0 Y)))
      rw [heq]
      exact hQ
  rcases hH U0 hU0_Q with ⟨R0, hR0⟩
  refine ⟨R.mul R0.ext1, fun A => ?_⟩
  have hext_last : ∀ i : Fin n, R0.ext1.mat i.castSucc (Fin.last n) = 0 := fun i => by
    simp [GLZ.ext1, matExt1, i.isLt]
  have hpad_rest : ∀ M : IntMat (n + 1) (n + 1),
      (∀ j, M (Fin.last n) j = 0 ∧ M j (Fin.last n) = 0) →
      matPad0 (matRestrict M) = M := by
    intro M hM0
    funext i j; simp only [matPad0, matRestrict]
    by_cases hi : i.val < n
    · by_cases hj : j.val < n
      · simp [hi, hj]
      · have hjlt := j.isLt
        have hjeq : j = Fin.last n := Fin.ext (by simp [Fin.last]; omega)
        subst hjeq; simp only [hi, Fin.val_last, Nat.lt_irrefl, ↓reduceDIte]; exact (hM0 i).2.symm
    · have hilt := i.isLt
      have hieq : i = Fin.last n := Fin.ext (by simp [Fin.last]; omega)
      subst hieq; simp only [Fin.val_last, Nat.lt_irrefl, ↓reduceDIte]; exact (hM0 j).1.symm
  constructor
  · intro hA
    have hA'0 := hU'_zero A hA
    let X0 := matRestrict (congAct R.mat A)
    have hpadX0 : matPad0 X0 = congAct R.mat A := hpad_rest _ hA'0
    have hX0 : U0.mem X0 := by
      show U.mem (congAct R.inv (matPad0 X0))
      rw [hpadX0, congAct_comp, R.mul_inv, congAct_id]
      exact hA
    have hRX0 : (graphLattice H).mem (congAct R0.mat X0) := (hR0 X0).mp hX0
    have heq : congAct (R.mul R0.ext1).mat A = matPad0 (congAct R0.mat X0) := by
      calc congAct (intMatMul R.mat R0.ext1.mat) A
          = congAct R0.ext1.mat (congAct R.mat A) := (congAct_comp _ _ _).symm
        _ = congAct R0.ext1.mat (matPad0 X0) := by rw [hpadX0]
        _ = matPad0 (congAct (matRestrict R0.ext1.mat) X0) := hcong_pad _ _ hext_last
        _ = matPad0 (congAct R0.mat X0) := by
              congr 2; funext i j; simp [matRestrict, GLZ.ext1, matExt1, i.isLt, j.isLt]
    rw [heq]
    refine ⟨?_, ?_⟩
    · intro i j; simp only [matPad0]
      by_cases hi : i.val < n
      · by_cases hj : j.val < n
        · simp only [hi, hj, ↓reduceDIte]; exact hRX0.1 ⟨i.val, hi⟩ ⟨j.val, hj⟩
        · simp [hi, hj]
      · by_cases hj : j.val < n <;> simp [hi, hj]
    · intro i j hna; simp only [matPad0]
      by_cases hi : i.val < n
      · by_cases hj : j.val < n
        · simp only [hi, hj, ↓reduceDIte]
          apply hRX0.2; intro hadj; apply hna; simp [addIsolated, hi, hj, hadj]
        · simp [hi, hj]
      · simp [hi]
  · intro hW
    let Y := matRestrict (congAct (R.mul R0.ext1).mat A)
    have hW0 : ∀ j, congAct (R.mul R0.ext1).mat A (Fin.last n) j = 0 ∧
                    congAct (R.mul R0.ext1).mat A j (Fin.last n) = 0 := fun j =>
      ⟨hW.2 (Fin.last n) j (by simp [addIsolated]), hW.2 j (Fin.last n) (by simp [addIsolated])⟩
    have hpadY : matPad0 Y = congAct (R.mul R0.ext1).mat A := hpad_rest _ hW0
    have hY_H : (graphLattice H).mem Y := by
      refine ⟨fun i j => hW.1 i.castSucc j.castSucc, fun i j hna =>
        hW.2 i.castSucc j.castSucc (by simp [addIsolated, i.isLt, j.isLt, hna])⟩
    let X := congAct R0.inv Y
    have hX_U0 : U0.mem X := by
      rw [hR0 X, congAct_comp, R0.inv_mul, congAct_id]
      exact hY_H
    have heqA : congAct R.inv (matPad0 X) = A := by
      have hext_inv_last : ∀ i : Fin n, R0.ext1.inv i.castSucc (Fin.last n) = 0 := fun i => by
        simp [GLZ.ext1, matExt1, i.isLt]
      have hpadX : matPad0 X = congAct R0.ext1.inv (matPad0 Y) := by
        have hrest : matRestrict R0.ext1.inv = R0.inv := by
          funext i j; simp only [matRestrict, GLZ.ext1, matExt1, Fin.val_castSucc, i.isLt, j.isLt, ↓reduceDIte]
        rw [hcong_pad R0.ext1.inv Y hext_inv_last, hrest]
      rw [hpadX, hpadY, congAct_comp, congAct_comp, ← intMatMul_assoc]
      have hid : intMatMul (intMatMul (R.mul R0.ext1).mat R0.ext1.inv) R.inv = intId (n + 1) := by
        calc intMatMul (intMatMul (intMatMul R.mat R0.ext1.mat) R0.ext1.inv) R.inv
            = intMatMul (intMatMul R.mat (intMatMul R0.ext1.mat R0.ext1.inv)) R.inv := by
                rw [intMatMul_assoc R.mat]
          _ = intMatMul R.mat R.inv := by rw [R0.ext1.mul_inv, intMatMul_id_right]
          _ = intId (n + 1) := R.mul_inv
      rw [hid, congAct_id]
    rw [← heqA]
    exact hX_U0

/-- **Theorem 3.4 (Universal Flattening-SNF Rigidity of All Threshold Graphs):**
    Every threshold graph `G` on any number of vertices `n ≥ 1` is flattening-SNF rigid. -/
theorem threshold_flattening_rigid {n : Nat} {G : SimpleGraph n} (h : IsThreshold G) :
    IsFlatteningRigid G := by
  induction h with
  | base => exact flattening_rigid_K1
  | addIso _ ih => exact flattening_rigid_addIsolated _ ih
  | compl _ ih => exact (flattening_rigid_compl_iff _).mp ih

end SimpleGraph
end GraphIntegralForms
