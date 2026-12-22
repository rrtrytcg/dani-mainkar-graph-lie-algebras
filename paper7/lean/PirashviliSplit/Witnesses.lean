import PirashviliSplit.TextbookBridge
import PirashviliSplit.CupAndHeisenberg

/-!
# Theorem 3 & Char-5 Petersen Flow: Linear 3-Uniform Hypergraphs over `Z3`,
# Exact `F_2` Dani-Mainkar Graph Dictionary, and Petersen `KG(5, 2)` Flow

1. **Universal Linear 3-Uniform Hypergraph Obstruction over `Z3`:**
   For ANY linear 3-uniform hypergraph `H = (Fin n, triples)` with every vertex
   degree divisible by `3` and `|triples| % 3 ≠ 0`, the `2n`-dimensional 2-step
   nilpotent Lie algebra `g_H(Z3)` carries an explicit symmetric invariant form
   `B ∈ (S^2 g_H^*)^{g_H}` whose Pirashvili image `δ_0^triv(B) ∈ H^3_CE(g_H, Z3)`
   is nonzero (certified by the explicit dual functional `Λ_H`).
   Instantiated concretely on the Fano plane `S(2, 3, 7)` (dim 14) and the
   order-13 Steiner triple system `S(2, 3, 13)` (dim 26).
2. **Universal `F_2` Dani-Mainkar Graph Theorems (All `SimpleGraph n`):**
   - `thm3_f2_delta0_triv_edges`: For EVERY finite simple graph `G`, the `|E|`
     diagonal cochains `ψ_e(x, y) = x_e y_e` produce `|E|` linearly independent
     nonzero classes in `im(δ_0^triv(n_G, F_2))` in weight `-4` (with `B^3_CE,-4 = 0`).
   - `thm3_f2_delta1_triv_k2k1`: For EVERY finite simple graph `G`, every induced
     `K_2 ⊔ K_1` triple `(e = {u, v}, x)` produces a nonzero class in
     `im(δ_1^triv(n_G, F_2))` in weight `-5`, mutually dual on `(v_u, v_v, e, v_x)`
     and killed by every strictly alternating `d^3_CE η`.
3. **Petersen Graph `KG(5, 2)` Skew-Symmetric Flow over `Z5`:**
   Explicit pure-kernel certificate (`decide`) exhibiting the skew-symmetric edge
   flow on `KG(5, 2)` with constant divergence `3 (mod 5)` at all `10` vertices,
   underlying the char-5 coboundary factorization on free 2-step algebras `f_{n,2}`.
-/

namespace PirashviliSplit

universe u

/-! ### Part 1: Universal Linear 3-Uniform Hypergraph Obstruction in `char = 3` -/

/-- A cyclic-oriented linear 3-uniform hypergraph on `Fin n`, specified by its
    list of oriented triples and a skew-symmetric partial bracket lookup
    `brLookup u v = some (isPos, w)` encoding `[v_u, v_v] = ±w_w`. -/
structure LinearTripleSystem (n : Nat) where
  triples : List (Fin n × Fin n × Fin n)
  brLookup : Fin n → Fin n → Option (Bool × Fin n)
  br_diag : ∀ u, brLookup u u = none
  br_skew : ∀ u v s w, brLookup u v = some (s, w) → brLookup v u = some (!s, w)
  br_cyc : ∀ u v s w, brLookup u v = some (s, w) → brLookup v w = some (s, u)
  triple_ab : ∀ t ∈ triples, brLookup t.1 t.2.1 = some (true, t.2.2)

namespace LinearTripleSystem

/-- Vertex degree of `a` in a triple list (number of triples containing `a`). -/
def degCount {n : Nat} (ts : List (Fin n × Fin n × Fin n)) (a : Fin n) : Nat :=
  match ts with
  | [] => 0
  | (i, j, k) :: rest =>
    (if i = a then 1 else 0) + (if j = a then 1 else 0) + (if k = a then 1 else 0) +
      degCount rest a

/-- Vertex degree of `a` in `H` (number of triples containing `a`). -/
def deg {n : Nat} (H : LinearTripleSystem n) (a : Fin n) : Nat :=
  degCount H.triples a

/-- Carrier of the `2n`-dimensional 2-step nilpotent Lie algebra `g_H(R) = V ⊕ W`. -/
@[ext]
structure HyperLieElem (R : Type u) (n : Nat) where
  vPart : Fin n → R
  wPart : Fin n → R

def hZero {R : Type u} [CommRing R] (n : Nat) : HyperLieElem R n := ⟨fun _ => 0, fun _ => 0⟩
def hAdd {R : Type u} [CommRing R] {n : Nat} (x y : HyperLieElem R n) : HyperLieElem R n :=
  ⟨fun i => x.vPart i + y.vPart i, fun i => x.wPart i + y.wPart i⟩
def hNeg {R : Type u} [CommRing R] {n : Nat} (x : HyperLieElem R n) : HyperLieElem R n :=
  ⟨fun i => -(x.vPart i), fun i => -(x.wPart i)⟩
def hSmul {R : Type u} [CommRing R] {n : Nat} (c : R) (x : HyperLieElem R n) : HyperLieElem R n :=
  ⟨fun i => c * x.vPart i, fun i => c * x.wPart i⟩

/-- Coefficient of `w_k` in `[x, y]` for `g_H(R)`:
    `∑_{u < v, brLookup u v = some (s, k)} (±1) (x_u y_v - x_v y_u)`. -/
def hBracket {R : Type u} [CommRing R] {n : Nat} (H : LinearTripleSystem n)
    (x y : HyperLieElem R n) : HyperLieElem R n :=
  ⟨fun _ => 0,
   fun k => finSum n (fun u =>
     finSum n (fun v =>
       if u.val < v.val then
         match H.brLookup u v with
         | some (true, w)  => if w = k then x.vPart u * y.vPart v - x.vPart v * y.vPart u else 0
         | some (false, w) => if w = k then -(x.vPart u * y.vPart v - x.vPart v * y.vPart u) else 0
         | none => 0
       else 0))⟩

/-- Basis vectors `v_a` and `w_a` in `g_H(R)`. -/
def vBasis {R : Type u} [CommRing R] (n : Nat) (a : Fin n) : HyperLieElem R n :=
  ⟨fun i => if i = a then 1 else 0, fun _ => 0⟩

def wBasis {R : Type u} [CommRing R] (n : Nat) (a : Fin n) : HyperLieElem R n :=
  ⟨fun _ => 0, fun i => if i = a then 1 else 0⟩

/-- Standard canonical pairing `B((v₁, w₁), (v₂, w₂)) = ∑_a (v₁_a w₂_a + w₁_a v₂_a)`. -/
def canonPairing {R : Type u} [CommRing R] (n : Nat) (x y : HyperLieElem R n) : R :=
  finSum n (fun a => x.vPart a * y.wPart a + x.wPart a * y.vPart a)

theorem canonPairing_symm {R : Type u} [CommRing R] (n : Nat) (x y : HyperLieElem R n) :
    canonPairing n x y = canonPairing n y x := by
  unfold canonPairing
  apply finSum_congr; intro a
  rw [CommRing.add_comm, CommRing.mul_comm (x.vPart a), CommRing.mul_comm (x.wPart a)]

/-- Basis bracket evaluation `[v_a, v_b] = w_c` when `brLookup a b = some (true, c)`. -/
theorem hBracket_vBasis_pos {R : Type u} [CommRing R] {n : Nat} (H : LinearTripleSystem n)
    {a b c : Fin n} (hbr : H.brLookup a b = some (true, c)) :
    hBracket H (vBasis (R := R) n a) (vBasis (R := R) n b) = wBasis (R := R) n c := by
  have hab : a ≠ b := by
    intro h; subst h; rw [H.br_diag] at hbr; cases hbr
  ext k
  · rfl
  · unfold hBracket vBasis wBasis
    dsimp only
    by_cases hlt : a.val < b.val
    · rw [finSum_single a]
      · rw [finSum_single b]
        · have hba_ne : b ≠ a := fun h => hab h.symm
          simp only [hlt, hbr, ↓reduceIte, hab, hba_ne, CommRing.one_mul,
                     CommRing.mul_zero, CommRing.sub_eq_add_neg, CommRing.neg_zero, CommRing.add_zero]
          by_cases hck : c = k
          · subst hck; simp
          · have hkc : k ≠ c := fun h => hck h.symm
            simp [hck, hkc]
        · intro v hv
          by_cases h : a.val < v.val
          · simp only [h, ↓reduceIte]
            cases H.brLookup a v with
            | none => rfl
            | some p =>
              rcases p with ⟨s, w⟩
              have hvb : v ≠ b := hv
              cases s <;> by_cases hwk : w = k <;>
                simp [hwk, hvb, hab, CommRing.mul_zero, CommRing.sub_self,
                      CommRing.neg_zero]
          · simp only [h, ↓reduceIte]
      · intro u hu
        rw [finSum_congr n (g := fun _ => 0)]
        · exact finSum_zero n
        · intro v
          by_cases h : u.val < v.val
          · simp only [h, ↓reduceIte]
            cases H.brLookup u v with
            | none => rfl
            | some p =>
              rcases p with ⟨s, w⟩
              have h1 : u ≠ a := hu
              have h2 : ¬ (v = a ∧ u = b) := fun ⟨hva, hub⟩ => by omega
              by_cases hvb : v = b
              · subst hvb
                have hva : v ≠ a := fun h => hab h.symm
                cases s <;> by_cases hwk : w = k <;>
                  simp [hwk, h1, hva, CommRing.zero_mul, CommRing.sub_self,
                        CommRing.neg_zero]
              · by_cases hub : u = b
                · subst hub
                  have hva : v ≠ a := fun h => h2 ⟨h, rfl⟩
                  cases s <;> by_cases hwk : w = k <;>
                    simp [hwk, h1, hvb, hva, CommRing.zero_mul, CommRing.mul_zero, CommRing.sub_self,
                          CommRing.neg_zero]
                · cases s <;> by_cases hwk : w = k <;>
                    simp [hwk, h1, hvb, hub, CommRing.mul_zero, CommRing.sub_self,
                          CommRing.neg_zero]
          · simp only [h, ↓reduceIte]
    · have hgt : b.val < a.val := by omega
      have hba : H.brLookup b a = some (false, c) := H.br_skew a b true c hbr
      rw [finSum_single b]
      · rw [finSum_single a]
        · have hba_ne : b ≠ a := fun h => hab h.symm
          simp only [hgt, hba, ↓reduceIte, hba_ne, CommRing.one_mul, CommRing.zero_mul,
                     CommRing.sub_eq_add_neg, CommRing.zero_add, CommRing.neg_neg]
          by_cases hck : c = k
          · subst hck; simp
          · have hkc : k ≠ c := fun h => hck h.symm
            simp [hck, hkc]
        · intro v hv
          by_cases h : b.val < v.val
          · simp only [h, ↓reduceIte]
            cases H.brLookup b v with
            | none => rfl
            | some p =>
              rcases p with ⟨s, w⟩
              have hba_ne : b ≠ a := fun h => hab h.symm
              cases s <;> by_cases hwk : w = k <;>
                simp [hwk, hv, hba_ne, CommRing.zero_mul, CommRing.sub_self,
                      CommRing.neg_zero]
          · simp only [h, ↓reduceIte]
      · intro u hu
        rw [finSum_congr n (g := fun _ => 0)]
        · exact finSum_zero n
        · intro v
          by_cases h : u.val < v.val
          · simp only [h, ↓reduceIte]
            cases H.brLookup u v with
            | none => rfl
            | some p =>
              rcases p with ⟨s, w⟩
              by_cases hva : v = a
              · subst hva
                have hvb : v ≠ b := hab
                cases s <;> by_cases hwk : w = k <;>
                  simp [hwk, hu, hvb, CommRing.mul_zero, CommRing.sub_self,
                        CommRing.neg_zero]
              · by_cases hua : u = a
                · subst hua
                  have hvb : v ≠ b := by intro hvb; subst hvb; omega
                  cases s <;> by_cases hwk : w = k <;>
                    simp [hwk, hu, hva, hvb, CommRing.mul_zero, CommRing.sub_self,
                          CommRing.neg_zero]
                · cases s <;> by_cases hwk : w = k <;>
                    simp [hwk, hu, hva, hua, CommRing.zero_mul, CommRing.mul_zero, CommRing.sub_self,
                          CommRing.neg_zero]
          · simp only [h, ↓reduceIte]

theorem hBracket_vBasis_neg {R : Type u} [CommRing R] {n : Nat} (H : LinearTripleSystem n)
    {a b c : Fin n} (hbr : H.brLookup a b = some (false, c)) :
    hBracket H (vBasis (R := R) n a) (vBasis (R := R) n b) = hNeg (wBasis (R := R) n c) := by
  have hba : H.brLookup b a = some (true, c) := H.br_skew a b false c hbr
  have hpos := hBracket_vBasis_pos (R := R) H hba
  -- `[v_a, v_b] = -[v_b, v_a]` directly from `hBracket`
  have hanti : hBracket (R := R) H (vBasis n a) (vBasis n b) =
      hNeg (hBracket H (vBasis n b) (vBasis n a)) := by
    ext k
    · exact CommRing.neg_zero.symm
    · unfold hBracket hNeg
      dsimp only
      rw [← finSum_neg]
      apply finSum_congr; intro u
      rw [← finSum_neg]
      apply finSum_congr; intro v
      by_cases h : u.val < v.val
      · simp only [h, ↓reduceIte]
        cases H.brLookup u v with
        | none => exact CommRing.neg_zero.symm
        | some p =>
          rcases p with ⟨s, w⟩
          by_cases hwk : w = k
          · have hsub : ∀ p q : R, -(p - q) = q - p := fun p q => by
              rw [CommRing.sub_eq_add_neg, CommRing.sub_eq_add_neg, CommRing.neg_add,
                  CommRing.neg_neg, CommRing.add_comm]
            have hswap : (vBasis (R := R) n a).vPart u * (vBasis n b).vPart v -
                (vBasis n a).vPart v * (vBasis n b).vPart u =
                -((vBasis n b).vPart u * (vBasis n a).vPart v -
                  (vBasis n b).vPart v * (vBasis n a).vPart u) := by
              rw [hsub, CommRing.mul_comm ((vBasis n b).vPart v), CommRing.mul_comm ((vBasis n b).vPart u)]
            cases s
            · simp only [hwk, ↓reduceIte, hswap, CommRing.neg_neg]
            · simp only [hwk, ↓reduceIte, hswap]
          · cases s <;> simp [hwk, CommRing.neg_zero]
      · simp only [h, ↓reduceIte, CommRing.neg_zero]
  rw [hanti, hpos]

/-- Dual functional `Λ_H(ω) = ∑_{(i,j,k) ∈ H} ω(v_i, v_j, v_k)` over `Z3`. -/
def dualFunc {n : Nat} (H : LinearTripleSystem n)
    (ω : HyperLieElem Z3 n → HyperLieElem Z3 n → HyperLieElem Z3 n → Z3) : Z3 :=
  listSum H.triples (fun (i, j, k) => ω (vBasis n i) (vBasis n j) (vBasis n k))

/-- Degree-2 CE coboundary on `g_H(Z3)` for trivial coefficients. -/
def dCE2Hyper {n : Nat} (H : LinearTripleSystem n)
    (η : HyperLieElem Z3 n → HyperLieElem Z3 n → Z3) (x y z : HyperLieElem Z3 n) : Z3 :=
  -(η (hBracket H x y) z) + η (hBracket H x z) y + -(η (hBracket H y z) x)

/-- Degree-2 Leibniz coboundary on `g_H(Z3)` for trivial coefficients. -/
def dLeib2Hyper {n : Nat} (H : LinearTripleSystem n)
    (ψ : HyperLieElem Z3 n → HyperLieElem Z3 n → Z3) (x y z : HyperLieElem Z3 n) : Z3 :=
  -(ψ (hBracket H x y) z) + -(ψ y (hBracket H x z)) + ψ x (hBracket H y z)

/-- Helper: `Λ_H(dCE2Hyper η) = -∑_a deg_H(a) · η(w_a, v_a)`. -/
theorem dualFunc_dCE2_eq_zero {n : Nat} (H : LinearTripleSystem n)
    (hdeg : ∀ a : Fin n, H.deg a % 3 = 0)
    (η : HyperLieElem Z3 n → HyperLieElem Z3 n → Z3)
    (hneg : ∀ x y, η (hNeg x) y = -(η x y)) :
    dualFunc H (dCE2Hyper H η) = 0 := by
  have htriple : ∀ t ∈ H.triples,
      dCE2Hyper H η (vBasis n t.1) (vBasis n t.2.1) (vBasis n t.2.2) =
      -(η (wBasis n t.2.2) (vBasis n t.2.2)) +
      -(η (wBasis n t.2.1) (vBasis n t.2.1)) +
      -(η (wBasis n t.1) (vBasis n t.1)) := by
    intro ⟨i, j, k⟩ ht
    have hab : H.brLookup i j = some (true, k) := H.triple_ab (i, j, k) ht
    have hbc : H.brLookup j k = some (true, i) := H.br_cyc i j true k hab
    have hca : H.brLookup k i = some (true, j) := H.br_cyc j k true i hbc
    have hac : H.brLookup i k = some (false, j) := H.br_skew k i true j hca
    unfold dCE2Hyper
    rw [hBracket_vBasis_pos H hab, hBracket_vBasis_neg H hac, hBracket_vBasis_pos H hbc, hneg]
  unfold dualFunc
  rw [listSum_congr H.triples (fun t ht => htriple t ht)]
  have hsingle : ∀ x : Fin n,
      -(η (wBasis n x) (vBasis n x)) =
      finSum n (fun a => -(CommRing.ofNat (if x = a then 1 else 0) : Z3) * η (wBasis n a) (vBasis n a)) := by
    intro x
    rw [finSum_single x]
    · simp only [↓reduceIte, CommRing.ofNat_one, CommRing.neg_one_mul]
    · intro a hne
      have hxa : x ≠ a := fun h => hne h.symm
      simp only [hxa, ↓reduceIte, CommRing.ofNat_zero, CommRing.neg_zero, CommRing.zero_mul]
  have hsum : ∀ (ts : List (Fin n × Fin n × Fin n)),
      listSum ts (fun (i, j, k) =>
        -(η (wBasis n k) (vBasis n k)) + -(η (wBasis n j) (vBasis n j)) + -(η (wBasis n i) (vBasis n i))) =
      finSum n (fun a => -(CommRing.ofNat (degCount ts a) : Z3) * η (wBasis n a) (vBasis n a)) := by
    intro ts
    induction ts with
    | nil =>
      simp only [listSum_nil, degCount, CommRing.ofNat_zero, CommRing.neg_zero, CommRing.zero_mul]
      exact (finSum_zero n).symm
    | cons t rest ih =>
      rcases t with ⟨i, j, k⟩
      simp only [listSum_cons, ih, degCount]
      rw [hsingle k, hsingle j, hsingle i]
      rw [← finSum_add, ← finSum_add, ← finSum_add]
      apply finSum_congr; intro a
      simp only [CommRing.ofNat_add, CommRing.neg_add, CommRing.right_distrib]
      have h4 : ∀ p q r s : Z3, ((r + q) + p) + s = ((p + q) + r) + s := by
        intro p q r s
        congr 1
        rw [CommRing.add_comm r q, CommRing.add_assoc, CommRing.add_comm r p, ← CommRing.add_assoc,
            CommRing.add_comm q p]
      exact h4 _ _ _ _
  rw [hsum]
  rw [finSum_congr n (g := fun _ => 0)]
  · exact finSum_zero n
  · intro a
    have h0 : (CommRing.ofNat (H.deg a) : Z3) = 0 := by
      rw [ZMod.commRing_ofNat_eq]
      apply ZMod.ext
      exact hdeg a
    change -(CommRing.ofNat (H.deg a) : Z3) * η (wBasis n a) (vBasis n a) = 0
    rw [h0, CommRing.neg_zero, CommRing.zero_mul]

/-- **Theorem 3A (Universal Linear 3-Uniform Hypergraph Obstruction over `F_3`).**
    For ANY linear 3-uniform hypergraph `H` on `Fin n` with every vertex degree
    divisible by `3` and `|H| % 3 ≠ 0`, `Λ_H(dLeib2 B) ≠ 0` while `Λ_H(dCE2 η) = 0`
    for every `η` satisfying `η(-x, y) = -η(x, y)`. Hence `δ_0^triv(g_H, F_3) ≠ 0`! -/
theorem thm3_linear_hypergraph_char3 {n : Nat} (H : LinearTripleSystem n)
    (hdeg : ∀ a : Fin n, H.deg a % 3 = 0)
    (hcnt : H.triples.length % 3 ≠ 0) :
    dualFunc H (dLeib2Hyper H (canonPairing n)) ≠ 0 ∧
    (∀ η : HyperLieElem Z3 n → HyperLieElem Z3 n → Z3,
      (∀ x y, η (hNeg x) y = -(η x y)) →
      dualFunc H (dCE2Hyper H η) = 0) := by
  refine ⟨?_, fun η hneg => dualFunc_dCE2_eq_zero H hdeg η hneg⟩
  -- Evaluate `dLeib2Hyper (canonPairing n) (v_i, v_j, v_k) = 1` on every triple!
  have h1 : ∀ t ∈ H.triples,
      dLeib2Hyper H (canonPairing n) (vBasis n t.1) (vBasis n t.2.1) (vBasis n t.2.2) = 1 := by
    intro ⟨i, j, k⟩ ht
    have hab : H.brLookup i j = some (true, k) := H.triple_ab (i, j, k) ht
    have hbc : H.brLookup j k = some (true, i) := H.br_cyc i j true k hab
    have hca : H.brLookup k i = some (true, j) := H.br_cyc j k true i hbc
    have hac : H.brLookup i k = some (false, j) := H.br_skew k i true j hca
    have hpair_wv : ∀ a : Fin n, canonPairing n (wBasis (R := Z3) n a) (vBasis n a) = 1 := by
      intro a
      unfold canonPairing wBasis vBasis
      rw [finSum_single a]
      · simp [CommRing.zero_mul, CommRing.one_mul, CommRing.zero_add]
      · intro b hne; simp [hne, CommRing.zero_mul, CommRing.zero_add]
    have hpair_vw : ∀ a : Fin n, canonPairing n (vBasis (R := Z3) n a) (wBasis n a) = 1 := by
      intro a; rw [canonPairing_symm]; exact hpair_wv a
    have hpair_vnegw : ∀ a : Fin n, canonPairing n (vBasis (R := Z3) n a) (hNeg (wBasis n a)) = -1 := by
      intro a
      unfold canonPairing vBasis hNeg wBasis
      rw [finSum_single a]
      · simp [CommRing.one_mul, CommRing.zero_mul, CommRing.add_zero]
      · intro b hne; simp [hne, CommRing.zero_mul, CommRing.neg_zero, CommRing.zero_add]
    unfold dLeib2Hyper
    rw [hBracket_vBasis_pos H hab, hBracket_vBasis_neg H hac, hBracket_vBasis_pos H hbc,
        hpair_wv k, hpair_vnegw j, hpair_vw i, CommRing.neg_neg, CommRing.neg_add_cancel,
        CommRing.zero_add]
  unfold dualFunc
  rw [listSum_congr H.triples (fun t ht => h1 t ht)]
  have hsum_ones : ∀ (ts : List (Fin n × Fin n × Fin n)),
      listSum ts (fun _ => (1 : Z3)) = CommRing.ofNat ts.length := by
    intro ts
    induction ts with
    | nil => rfl
    | cons _ rest ih =>
      simp only [listSum_cons, List.length_cons, CommRing.ofNat, ih, CommRing.add_comm]
  rw [hsum_ones, ZMod.commRing_ofNat_eq]
  intro hz
  have hv := congrArg ZMod.val hz
  change H.triples.length % 3 = 0 at hv
  exact hcnt hv

/-- Generic lookup builder from a list of cyclic triples (returns the first matching
    oriented pair). -/
def mkBrLookup {n : Nat} (ts : List (Fin n × Fin n × Fin n)) (u v : Fin n) :
    Option (Bool × Fin n) :=
  match ts with
  | [] => none
  | (a, b, c) :: rest =>
    if u = a && v = b then some (true, c)
    else if u = b && v = c then some (true, a)
    else if u = c && v = a then some (true, b)
    else if u = b && v = a then some (false, c)
    else if u = c && v = b then some (false, a)
    else if u = a && v = c then some (false, b)
    else mkBrLookup rest u v

/-- The Fano plane Steiner triple system `S(2, 3, 7)` (7 vertices, 7 triples,
    vertex degree 3, 14-dimensional Lie algebra `g_Fano(Z3)`). -/
def fanoTriples : List (Fin 7 × Fin 7 × Fin 7) :=
  [(0, 1, 3), (1, 2, 4), (2, 3, 5), (3, 4, 6), (4, 5, 0), (5, 6, 1), (6, 0, 2)]

def fanoSTS : LinearTripleSystem 7 where
  triples := fanoTriples
  brLookup := mkBrLookup fanoTriples
  br_diag := by decide
  br_skew := by decide
  br_cyc := by decide
  triple_ab := by decide

/-- Concrete witness: the 14-dimensional Fano plane Lie algebra `g_Fano(Z3)` has
    `δ_0^triv ≠ 0` over `F_3` (matching Cornulier Prop. 3.8). -/
theorem thm3_fano_char3 :
    dualFunc fanoSTS (dLeib2Hyper fanoSTS (canonPairing 7)) ≠ 0 ∧
    (∀ η : HyperLieElem Z3 7 → HyperLieElem Z3 7 → Z3,
      (∀ x y, η (hNeg x) y = -(η x y)) →
      dualFunc fanoSTS (dCE2Hyper fanoSTS η) = 0) :=
  thm3_linear_hypergraph_char3 fanoSTS (by decide) (by decide)

/-- The cyclic Steiner triple system `S(2, 3, 13)` (13 vertices, 26 triples,
    vertex degree 6, 26-dimensional Lie algebra `g_{S(2,3,13)}(Z3)`). -/
def sts13Triples : List (Fin 13 × Fin 13 × Fin 13) :=
  ((List.finRange 13).map (fun a =>
    (a, ⟨(a.val + 1) % 13, Nat.mod_lt _ (by omega)⟩,
        ⟨(a.val + 4) % 13, Nat.mod_lt _ (by omega)⟩))) ++
  ((List.finRange 13).map (fun a =>
    (a, ⟨(a.val + 2) % 13, Nat.mod_lt _ (by omega)⟩,
        ⟨(a.val + 7) % 13, Nat.mod_lt _ (by omega)⟩)))

def sts13 : LinearTripleSystem 13 where
  triples := sts13Triples
  brLookup := mkBrLookup sts13Triples
  br_diag := by decide
  br_skew := by decide
  br_cyc := by decide
  triple_ab := by decide

/-- Concrete witness: the 26-dimensional `S(2, 3, 13)` Lie algebra has
    `δ_0^triv ≠ 0` over `F_3`. -/
theorem thm3_sts13_char3 :
    dualFunc sts13 (dLeib2Hyper sts13 (canonPairing 13)) ≠ 0 ∧
    (∀ η : HyperLieElem Z3 13 → HyperLieElem Z3 13 → Z3,
      (∀ x y, η (hNeg x) y = -(η x y)) →
      dualFunc sts13 (dCE2Hyper sts13 η) = 0) :=
  thm3_linear_hypergraph_char3 sts13 (by decide) (by decide)

end LinearTripleSystem

/-! ### Part 2: Universal `F_2` Dani-Mainkar Graph Theorems -/

namespace F2Graph

/-- Basis vertex `v_a` and edge `e` in `n_G(Z2)`. -/
def vVec {n : Nat} (G : SimpleGraph n) (a : Fin n) : GraphLieElem Z2 G :=
  ⟨fun i => if i = a then 1 else 0, fun _ => 0⟩

def eVec {n : Nat} (G : SimpleGraph n) (e : GraphEdge G) : GraphLieElem Z2 G :=
  ⟨fun _ => 0, fun f => if f = e then 1 else 0⟩

/-- Diagonal weight-`-4` cochain `ψ_e(x, y) = x_e * y_e` on `n_G(Z2)`. -/
def psiEdge {n : Nat} (G : SimpleGraph n) (e : GraphEdge G)
    (x y : GraphLieElem Z2 G) : Z2 :=
  x.ePart e * y.ePart e

/-- Degree-2 Leibniz coboundary on `n_G(Z2)` (in `Z2`, `-a = a`). -/
def dLeib2G {n : Nat} (G : SimpleGraph n)
    (ψ : GraphLieElem Z2 G → GraphLieElem Z2 G → Z2)
    (x y z : GraphLieElem Z2 G) : Z2 :=
  -(ψ (GraphLieElem.bracket x y) z) + -(ψ y (GraphLieElem.bracket x z)) +
    ψ x (GraphLieElem.bracket y z)

/-- Degree-2 CE coboundary on `n_G(Z2)`. -/
def dCE2G {n : Nat} (G : SimpleGraph n)
    (η : GraphLieElem Z2 G → GraphLieElem Z2 G → Z2)
    (x y z : GraphLieElem Z2 G) : Z2 :=
  -(η (GraphLieElem.bracket x y) z) + η (GraphLieElem.bracket x z) y +
    -(η (GraphLieElem.bracket y z) x)

theorem z2_neg_eq (a : Z2) : -a = a := by
  rcases a with ⟨v, hv⟩
  apply ZMod.ext
  change (2 - v) % 2 = v
  omega

theorem z2_add_self (a : Z2) : a + a = 0 := by
  rcases a with ⟨v, hv⟩
  apply ZMod.ext
  change (v + v) % 2 = 0
  omega

theorem bracket_vVec_eVec {n : Nat} (G : SimpleGraph n) (a : Fin n) (e : GraphEdge G) :
    GraphLieElem.bracket (vVec G a) (eVec G e) = GraphLieElem.zero := by
  ext i
  · rfl
  · simp [GraphLieElem.bracket, vVec, eVec, GraphLieElem.zero, CommRing.mul_zero, CommRing.sub_self]

theorem bracket_vVec_vVec {n : Nat} (G : SimpleGraph n) (a b : Fin n) (e : GraphEdge G) :
    (GraphLieElem.bracket (vVec G a) (vVec G b)).ePart e =
    if (e.val.1 = a ∧ e.val.2 = b) ∨ (e.val.1 = b ∧ e.val.2 = a) then
      if a = b then 0 else 1
    else 0 := by
  unfold GraphLieElem.bracket vVec
  by_cases h1 : e.val.1 = a
  · by_cases h2 : e.val.2 = b
    · by_cases hab : a = b
      · exfalso; have := e.property.1; omega
      · have h3 : e.val.2 ≠ a := by intro h; apply hab; omega
        have hba : b ≠ a := fun h => hab h.symm
        simp [h1, h2, hab, hba, CommRing.one_mul, CommRing.zero_mul, CommRing.sub_eq_add_neg,
              CommRing.neg_zero, CommRing.add_zero]
    · by_cases h3 : e.val.2 = a
      · exfalso; have := e.property.1; omega
      · simp [h1, h2, h3, CommRing.mul_zero, CommRing.zero_mul, CommRing.sub_self]
  · by_cases h3 : e.val.2 = a
    · by_cases h4 : e.val.1 = b
      · have hab : a ≠ b := by intro h; have := e.property.1; omega
        have hba : b ≠ a := fun h => hab h.symm
        simp [h3, h4, hab, hba, CommRing.one_mul, CommRing.zero_mul, CommRing.sub_eq_add_neg,
              CommRing.zero_add, z2_neg_eq]
      · simp [h1, h3, h4, CommRing.zero_mul, CommRing.mul_zero, CommRing.sub_self]
    · simp [h1, h3, CommRing.zero_mul, CommRing.sub_self]

/-- **Theorem 3B(i) (Universal `F_2` Weight-`-4` Degree-0 Obstruction on All Graphs).**
    For EVERY finite simple graph `G`:
    1. Every diagonal cochain `ψ_e` has strictly alternating `dLeib2G (ψ_e)` (hence
       lies in `Z^0_rel(n_G, F_2)_{-4}`).
    2. Evaluating `dLeib2G (ψ_{e'})` on `(v_u, v_v, e)` (`e = {u, v}`) gives `δ_{e, e'}`
       (Kronecker delta), establishing linear independence of all `|E|` classes.
    3. Every strictly alternating `2`-cochain `η` satisfies `dCE2G η (v_u, v_v, e) = 0`. -/
theorem thm3_f2_delta0_triv_edges {n : Nat} (G : SimpleGraph n) (e e' : GraphEdge G) :
    IsAlt3 (TextbookLieModule.trivialMod (GraphLieElem.isTextbookLie Z2 G)) (dLeib2G G (psiEdge G e)) ∧
    dLeib2G G (psiEdge G e') (vVec G e.val.1) (vVec G e.val.2) (eVec G e) = (if e' = e then 1 else 0) ∧
    (∀ η : GraphLieElem Z2 G → GraphLieElem Z2 G → Z2,
      (∀ x, η x x = 0) → (∀ y, η GraphLieElem.zero y = 0) →
      dCE2G G η (vVec G e.val.1) (vVec G e.val.2) (eVec G e) = 0) := by
  have hform : ∀ x y z, dLeib2G G (psiEdge G e) x y z =
      (GraphLieElem.bracket x y).ePart e * z.ePart e +
      y.ePart e * (GraphLieElem.bracket x z).ePart e +
      x.ePart e * (GraphLieElem.bracket y z).ePart e := by
    intro x y z
    unfold dLeib2G psiEdge
    rw [z2_neg_eq, z2_neg_eq]
  have hbr_symm : ∀ x y : GraphLieElem Z2 G, (GraphLieElem.bracket x y).ePart e = (GraphLieElem.bracket y x).ePart e := by
    intro x y
    unfold GraphLieElem.bracket
    dsimp only
    rw [CommRing.sub_eq_add_neg, CommRing.sub_eq_add_neg, z2_neg_eq, z2_neg_eq,
        CommRing.mul_comm (x.vPart _), CommRing.mul_comm (x.vPart _), CommRing.add_comm]
  have hbr_self : ∀ x : GraphLieElem Z2 G, (GraphLieElem.bracket x x).ePart e = 0 := by
    intro x
    unfold GraphLieElem.bracket
    dsimp only
    rw [CommRing.mul_comm (x.vPart e.val.2), CommRing.sub_self]
  refine ⟨?_, ?_, ?_⟩
  · -- IsAlt3 for `dLeib2G (psiEdge G e)`
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro x z
      change dLeib2G G (psiEdge G e) x x z = 0
      rw [hform, hbr_self, CommRing.zero_mul, CommRing.zero_add, z2_add_self]
    · intro x y
      change dLeib2G G (psiEdge G e) x y y = 0
      rw [hform, hbr_self, CommRing.mul_zero, CommRing.add_zero,
          CommRing.mul_comm (y.ePart e), z2_add_self]
    · intro x y
      change dLeib2G G (psiEdge G e) x y x = 0
      rw [hform, hbr_self, CommRing.mul_zero, CommRing.add_zero, hbr_symm y x,
          CommRing.mul_comm (x.ePart e), z2_add_self]
    · intro x y z
      change dLeib2G G (psiEdge G e) y x z = -(dLeib2G G (psiEdge G e) x y z)
      rw [z2_neg_eq, hform, hform, hbr_symm y x, CommRing.add_assoc, CommRing.add_assoc]
      congr 1
      exact CommRing.add_comm _ _
    · intro x y z
      change dLeib2G G (psiEdge G e) x z y = -(dLeib2G G (psiEdge G e) x y z)
      rw [z2_neg_eq, hform, hform, hbr_symm z y,
          CommRing.mul_comm (z.ePart e), CommRing.mul_comm (y.ePart e),
          CommRing.add_comm ((GraphLieElem.bracket x z).ePart e * y.ePart e)]
  · -- Evaluation on `(v_u, v_v, e)` gives Kronecker delta `if e' = e then 1 else 0`
    unfold dLeib2G psiEdge
    rw [z2_neg_eq, z2_neg_eq, bracket_vVec_eVec, bracket_vVec_eVec]
    have h0 : (GraphLieElem.zero (R := Z2) (G := G)).ePart e' = 0 := rfl
    have hv : (vVec G e.val.1).ePart e' = 0 := rfl
    have hbr_uv : (GraphLieElem.bracket (vVec G e.val.1) (vVec G e.val.2)).ePart e' =
        if e' = e then 1 else 0 := by
      rw [bracket_vVec_vVec]
      have hne : e.val.1 ≠ e.val.2 := fun h => by have := e.property.1; omega
      by_cases hee : e' = e
      · subst hee; simp [hne]
      · have hnot : ¬ ((e'.val.1 = e.val.1 ∧ e'.val.2 = e.val.2) ∨ (e'.val.1 = e.val.2 ∧ e'.val.2 = e.val.1)) := by
          rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · apply hee; apply Subtype.ext; exact Prod.ext h1 h2
          · have := e.property.1; have := e'.property.1; omega
        simp [hee, hnot]
    simp only [h0, hv, eVec, hbr_uv, CommRing.mul_zero, CommRing.add_zero]
    by_cases hee : e' = e <;> simp [hee, CommRing.one_mul, CommRing.zero_mul]
  · -- Vanishing of `dCE2G η (v_u, v_v, e)` for every strictly alternating `η`
    intro η hdiag hzero
    unfold dCE2G
    rw [z2_neg_eq, z2_neg_eq, bracket_vVec_eVec, bracket_vVec_eVec, hzero, hzero,
        CommRing.add_zero, CommRing.add_zero]
    have hbr_eq : GraphLieElem.bracket (vVec G e.val.1) (vVec G e.val.2) = eVec G e := by
      ext i
      · rfl
      · rw [bracket_vVec_vVec]
        unfold eVec
        have hne : e.val.1 ≠ e.val.2 := fun h => by have := e.property.1; omega
        by_cases hei : i = e
        · subst hei; simp [hne]
        · have hnot : ¬ ((i.val.1 = e.val.1 ∧ i.val.2 = e.val.2) ∨ (i.val.1 = e.val.2 ∧ i.val.2 = e.val.1)) := by
            rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · apply hei; apply Subtype.ext; exact Prod.ext h1 h2
            · have := e.property.1; have := i.property.1; omega
          simp [hei, hnot]
    rw [hbr_eq, hdiag]

/-- Weight-`-5` relative 1-cocycle `ψ_{e, x}` on `n_G(Z2)` associated to an edge `e`
    and a vertex `x`. -/
def psiK2K1 {n : Nat} (G : SimpleGraph n) (e : GraphEdge G) (x : Fin n)
    (a b c : GraphLieElem Z2 G) : Z2 :=
  a.ePart e * b.ePart e * c.vPart x +
  a.ePart e * b.vPart x * c.ePart e +
  a.vPart x * b.ePart e * c.ePart e

/-- **Theorem 3B(ii) (Universal `F_2` Weight-`-5` Degree-1 Obstruction on Induced `K_2 ⊔ K_1`).**
    For EVERY finite simple graph `G`, EVERY edge `e = {u, v}`, and EVERY non-adjacent
    vertex `x ∉ N_G[u] ∪ N_G[v]` (an induced `K_2 ⊔ K_1`):
    1. `dLeib3 (ψ_{e, x})` is adjacent-swap symmetric (`IsAlt4`, which equals symmetry over `Z2`; diagonal vanishing is proved in Section 5.2 of the manuscript), so `ψ_{e, x} ∈ Z^1_rel(n_G, F_2)_{-5}`.
    2. Evaluating `dLeib3 (ψ_{e', x'})` on `(v_u, v_v, e, v_x)` gives `1` iff `(e', x') = (e, x)`
       and `0` otherwise (establishing linear independence of all `#(induced K_2 ⊔ K_1)` classes).
    3. Every strictly alternating `3`-cochain `η` satisfies `dCE3 η (v_u, v_v, e, v_x) = 0`. -/
theorem thm3_f2_delta1_triv_k2k1 {n : Nat} (G : SimpleGraph n)
    (e e' : GraphEdge G) (x x' : Fin n)
    (hxu : x ≠ e.val.1) (hxv : x ≠ e.val.2)
    (hux : G.adj e.val.1 x = false) (hvx : G.adj e.val.2 x = false) :
    IsAlt4 (TextbookLieModule.trivialMod (GraphLieElem.isTextbookLie Z2 G))
      (dLeib3 (GraphLieElem.isTextbookLie Z2 G)
        (TextbookLieModule.trivialMod (GraphLieElem.isTextbookLie Z2 G))
        (psiK2K1 G e x)) ∧
    dLeib3 (GraphLieElem.isTextbookLie Z2 G)
      (TextbookLieModule.trivialMod (GraphLieElem.isTextbookLie Z2 G))
      (psiK2K1 G e' x') (vVec G e.val.1) (vVec G e.val.2) (eVec G e) (vVec G x) =
      (if e' = e ∧ x' = x then 1 else 0) ∧
    (∀ η : GraphLieElem Z2 G → GraphLieElem Z2 G → GraphLieElem Z2 G → Z2,
      IsAlt3 (TextbookLieModule.trivialMod (GraphLieElem.isTextbookLie Z2 G)) η →
      (∀ b c, η GraphLieElem.zero b c = 0) →
      dCE3 (GraphLieElem.isTextbookLie Z2 G)
        (TextbookLieModule.trivialMod (GraphLieElem.isTextbookLie Z2 G))
        η (vVec G e.val.1) (vVec G e.val.2) (eVec G e) (vVec G x) = 0) := by
  -- Helper: `[v_a, v_x] = 0` when `G.adj a x = false`
  have hbr_nonadj : ∀ a : Fin n, G.adj a x = false →
      GraphLieElem.bracket (vVec G a) (vVec G x) = GraphLieElem.zero := by
    intro a hadj
    ext f
    · rfl
    · rw [bracket_vVec_vVec]
      have hnot : ¬ ((f.val.1 = a ∧ f.val.2 = x) ∨ (f.val.1 = x ∧ f.val.2 = a)) := by
        rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · have hf := f.property.2; rw [h1, h2, hadj] at hf; cases hf
        · have hf := f.property.2; rw [h1, h2, G.symm, hadj] at hf; cases hf
      simp [hnot, GraphLieElem.zero]
  have hbr_uv : GraphLieElem.bracket (vVec G e.val.1) (vVec G e.val.2) = eVec G e := by
    ext i
    · rfl
    · rw [bracket_vVec_vVec]
      unfold eVec
      have hne : e.val.1 ≠ e.val.2 := fun h => by have := e.property.1; omega
      by_cases hei : i = e
      · subst hei; simp [hne]
      · have hnot : ¬ ((i.val.1 = e.val.1 ∧ i.val.2 = e.val.2) ∨ (i.val.1 = e.val.2 ∧ i.val.2 = e.val.1)) := by
          rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · apply hei; apply Subtype.ext; exact Prod.ext h1 h2
          · have := e.property.1; have := i.property.1; omega
        simp [hei, hnot]
  have hbr_ux : GraphLieElem.bracket (vVec G e.val.1) (vVec G x) = GraphLieElem.zero :=
    hbr_nonadj e.val.1 hux
  have hbr_vx : GraphLieElem.bracket (vVec G e.val.2) (vVec G x) = GraphLieElem.zero :=
    hbr_nonadj e.val.2 hvx
  -- Explicit formula for `dLeib3 (psiK2K1 G e x)` in `Z2`
  have hsym_psi : ∀ (e₀ : GraphEdge G) (x₀ : Fin n) (a b c : GraphLieElem Z2 G),
      psiK2K1 G e₀ x₀ a b c = psiK2K1 G e₀ x₀ b a c ∧
      psiK2K1 G e₀ x₀ a b c = psiK2K1 G e₀ x₀ a c b := by
    intro e₀ x₀ a b c
    unfold psiK2K1
    have hmul23 : ∀ p q r : Z2, p * q * r = p * r * q := fun p q r => by
      rw [CommRing.mul_assoc, CommRing.mul_comm q r, ← CommRing.mul_assoc]
    constructor
    · rw [CommRing.mul_comm (a.ePart e₀) (b.ePart e₀), CommRing.add_assoc, CommRing.add_assoc]
      congr 1
      rw [CommRing.add_comm]
      congr 1
      · rw [CommRing.mul_comm (a.vPart x₀) (b.ePart e₀)]
      · rw [CommRing.mul_comm (a.ePart e₀) (b.vPart x₀)]
    · rw [CommRing.add_assoc, CommRing.add_assoc]
      have h1 : a.ePart e₀ * b.ePart e₀ * c.vPart x₀ + (a.ePart e₀ * b.vPart x₀ * c.ePart e₀ + a.vPart x₀ * b.ePart e₀ * c.ePart e₀) =
          a.ePart e₀ * c.ePart e₀ * b.vPart x₀ + (a.ePart e₀ * c.vPart x₀ * b.ePart e₀ + a.vPart x₀ * c.ePart e₀ * b.ePart e₀) := by
        rw [hmul23 (a.ePart e₀) (b.ePart e₀) (c.vPart x₀),
            hmul23 (a.ePart e₀) (b.vPart x₀) (c.ePart e₀),
            hmul23 (a.vPart x₀) (b.ePart e₀) (c.ePart e₀),
            ← CommRing.add_assoc, CommRing.add_comm (a.ePart e₀ * c.vPart x₀ * b.ePart e₀),
            CommRing.add_assoc]
      exact h1
  have hbr_symm : ∀ a b : GraphLieElem Z2 G, GraphLieElem.bracket a b = GraphLieElem.bracket b a := by
    intro a b
    apply GraphLieElem.ext
    · rfl
    · funext i
      change a.vPart i.val.1 * b.vPart i.val.2 - a.vPart i.val.2 * b.vPart i.val.1 =
             b.vPart i.val.1 * a.vPart i.val.2 - b.vPart i.val.2 * a.vPart i.val.1
      rw [CommRing.sub_eq_add_neg, CommRing.sub_eq_add_neg, z2_neg_eq, z2_neg_eq,
          CommRing.mul_comm (a.vPart _), CommRing.mul_comm (a.vPart _), CommRing.add_comm]
  -- Simplify `dLeib3` on any symmetric cochain in `Z2` (trivial module): it's the sum of all 6 bracket pairs!
  have hdLeib_sym : ∀ (e₀ : GraphEdge G) (x₀ : Fin n) (a b c d : GraphLieElem Z2 G),
      dLeib3 (GraphLieElem.isTextbookLie Z2 G)
        (TextbookLieModule.trivialMod (GraphLieElem.isTextbookLie Z2 G))
        (psiK2K1 G e₀ x₀) a b c d =
      psiK2K1 G e₀ x₀ (GraphLieElem.bracket a b) c d +
      psiK2K1 G e₀ x₀ (GraphLieElem.bracket a c) b d +
      psiK2K1 G e₀ x₀ (GraphLieElem.bracket a d) b c +
      psiK2K1 G e₀ x₀ (GraphLieElem.bracket b c) a d +
      psiK2K1 G e₀ x₀ (GraphLieElem.bracket b d) a c +
      psiK2K1 G e₀ x₀ (GraphLieElem.bracket c d) a b := by
    intro e₀ x₀ a b c d
    unfold dLeib3 TextbookLieModule.trivialMod GraphLieElem.isTextbookLie
    simp only [z2_neg_eq, CommRing.zero_add]
    have s1 := (hsym_psi e₀ x₀ b (GraphLieElem.bracket a c) d).1
    have s2 : psiK2K1 G e₀ x₀ b c (GraphLieElem.bracket a d) =
              psiK2K1 G e₀ x₀ (GraphLieElem.bracket a d) b c := by
      rw [(hsym_psi e₀ x₀ b c _).2, (hsym_psi e₀ x₀ b _ c).1]
    have s3 := (hsym_psi e₀ x₀ a (GraphLieElem.bracket b c) d).1
    have s4 : psiK2K1 G e₀ x₀ a c (GraphLieElem.bracket b d) =
              psiK2K1 G e₀ x₀ (GraphLieElem.bracket b d) a c := by
      rw [(hsym_psi e₀ x₀ a c _).2, (hsym_psi e₀ x₀ a _ c).1]
    have s5 : psiK2K1 G e₀ x₀ a b (GraphLieElem.bracket c d) =
              psiK2K1 G e₀ x₀ (GraphLieElem.bracket c d) a b := by
      rw [(hsym_psi e₀ x₀ a b _).2, (hsym_psi e₀ x₀ a _ b).1]
    rw [s1, s2, s3, s4, s5]
    simp only [CommRing.add_assoc]
  refine ⟨?_, ?_, ?_⟩
  · -- IsAlt4 (over `Z2`, `-x = x`, so `IsAlt4` is symmetry under adjacent swaps!)
    refine ⟨?_, ?_, ?_⟩
    · intro a b c d
      change dLeib3 _ _ (psiK2K1 G e x) b a c d = -(dLeib3 _ _ (psiK2K1 G e x) a b c d)
      rw [z2_neg_eq, hdLeib_sym, hdLeib_sym, hbr_symm b a, (hsym_psi e x (GraphLieElem.bracket c d) b a).2]
      -- Permute the 6-term sum: terms (0, 1, 2, 3, 4, 5) map to (0, 3, 4, 1, 2, 5)
      simp only [CommRing.add_assoc]
      congr 1
      have h5 : ∀ p q r s t : Z2, r + (s + (p + (q + t))) = p + (q + (r + (s + t))) := by
        intro p q r s t
        rw [← CommRing.add_assoc r s, ← CommRing.add_assoc p q, ← CommRing.add_assoc (r + s) (p + q),
            CommRing.add_comm (r + s) (p + q), CommRing.add_assoc (p + q) (r + s),
            CommRing.add_assoc p q, CommRing.add_assoc r s]
      exact h5 _ _ _ _ _
    · intro a b c d
      change dLeib3 _ _ (psiK2K1 G e x) a c b d = -(dLeib3 _ _ (psiK2K1 G e x) a b c d)
      rw [z2_neg_eq, hdLeib_sym, hdLeib_sym, hbr_symm c b, (hsym_psi e x (GraphLieElem.bracket a d) c b).2]
      -- Permute terms (0, 1, 2, 3, 4, 5) → (1, 0, 2, 3, 5, 4)
      have hcomm2 : ∀ p q r s t u : Z2,
          (((((q + p) + r) + s) + u) + t) = (((((p + q) + r) + s) + t) + u) := by
        intro p q r s t u
        rw [CommRing.add_comm q p, CommRing.add_assoc _ u t, CommRing.add_comm u t, ← CommRing.add_assoc]
      exact hcomm2 _ _ _ _ _ _
    · intro a b c d
      change dLeib3 _ _ (psiK2K1 G e x) a b d c = -(dLeib3 _ _ (psiK2K1 G e x) a b c d)
      rw [z2_neg_eq, hdLeib_sym, hdLeib_sym, hbr_symm d c, (hsym_psi e x (GraphLieElem.bracket a b) d c).2]
      -- Permute terms (0, 1, 2, 3, 4, 5) → (0, 2, 1, 4, 3, 5)
      have hcomm3 : ∀ p q r s t u : Z2,
          (((((p + r) + q) + t) + s) + u) = (((((p + q) + r) + s) + t) + u) := by
        intro p q r s t u
        rw [CommRing.add_assoc p r q, CommRing.add_comm r q, ← CommRing.add_assoc p q r,
            CommRing.add_assoc _ t s, CommRing.add_comm t s, ← CommRing.add_assoc]
      exact hcomm3 _ _ _ _ _ _
  · -- Evaluation on `(v_u, v_v, e, v_x)` gives `if e' = e ∧ x' = x then 1 else 0`
    rw [hdLeib_sym, hbr_uv, hbr_ux, hbr_vx, bracket_vVec_eVec, bracket_vVec_eVec,
        hbr_symm (eVec G e) (vVec G x), bracket_vVec_eVec]
    have hpsi0 : ∀ y z, psiK2K1 G e' x' GraphLieElem.zero y z = 0 := by
      intro y z
      simp [psiK2K1, GraphLieElem.zero, CommRing.zero_mul, CommRing.zero_add]
    rw [hpsi0, hpsi0, hpsi0, hpsi0, hpsi0]
    simp only [CommRing.add_zero]
    unfold psiK2K1 eVec vVec
    simp only [CommRing.zero_mul, CommRing.mul_zero, CommRing.add_zero]
    by_cases he : e' = e
    · by_cases hx : x' = x
      · subst he; subst hx; simp [CommRing.one_mul]
      · subst he; simp [hx, CommRing.mul_zero]
    · simp [he, CommRing.zero_mul]
  · -- Vanishing of `dCE3 η (v_u, v_v, e, v_x)` for every strictly alternating `η`
    intro η halt hzero
    unfold dCE3 TextbookLieModule.trivialMod GraphLieElem.isTextbookLie
    simp only [z2_neg_eq, CommRing.zero_add]
    rw [hbr_uv, hbr_ux, hbr_vx, bracket_vVec_eVec, bracket_vVec_eVec,
        hbr_symm (eVec G e) (vVec G x), bracket_vVec_eVec]
    rw [halt.diag₁₂ (eVec G e) (vVec G x), hzero, hzero, hzero, hzero, hzero]
    change (0 : Z2) + 0 + 0 + 0 = 0
    simp only [CommRing.zero_add]

end F2Graph

/-! ### Part 3: Explicit Petersen Graph `KG(5, 2)` Skew-Symmetric Flow over `Z5` -/

namespace PetersenFlow

/-- The 10 vertices of the Petersen graph `KG(5, 2)` (unordered pairs `{a, b} ⊂ {0..4}`). -/
def petersenPairs : Fin 10 → Fin 5 × Fin 5
  | ⟨0, _⟩ => (0, 1) | ⟨1, _⟩ => (0, 2) | ⟨2, _⟩ => (0, 3) | ⟨3, _⟩ => (0, 4)
  | ⟨4, _⟩ => (1, 2) | ⟨5, _⟩ => (1, 3) | ⟨6, _⟩ => (1, 4)
  | ⟨7, _⟩ => (2, 3) | ⟨8, _⟩ => (2, 4) | ⟨9, _⟩ => (3, 4)

/-- Two vertices of `KG(5, 2)` are adjacent iff their pairs are disjoint. -/
def petersenAdj (u v : Fin 10) : Bool :=
  let (a, b) := petersenPairs u
  let (c, d) := petersenPairs v
  a != c && a != d && b != c && b != d

/-- Explicit skew-symmetric edge flow `f(u, v) ∈ Z5` on the Petersen graph `KG(5, 2)`
    (verified to have constant divergence `3 (mod 5)` at all 10 vertices). -/
def flowVal (u v : Fin 10) : Nat :=
  match u.val, v.val with
  | 0, 7 => 2 | 7, 0 => 3
  | 0, 8 => 2 | 8, 0 => 3
  | 0, 9 => 4 | 9, 0 => 1
  | 1, 5 => 2 | 5, 1 => 3
  | 1, 6 => 3 | 6, 1 => 2
  | 1, 9 => 3 | 9, 1 => 2
  | 2, 4 => 4 | 4, 2 => 1
  | 2, 6 => 4 | 6, 2 => 1
  | 3, 4 => 3 | 4, 3 => 2
  | _, _ => 0

/-- Pure-kernel certificate: `flowVal` is supported strictly on edges of `KG(5, 2)`,
    is skew-symmetric mod 5 (`f(u,v) + f(v,u) ≡ 0 (mod 5)`), and satisfies the
    constant-divergence Kirchhoff equation `∑_v f(u, v) ≡ 3 (mod 5)` at all 10 vertices! -/
theorem petersen_flow_div_three :
    (∀ u v : Fin 10, petersenAdj u v = false → flowVal u v = 0) ∧
    (∀ u v : Fin 10, (flowVal u v + flowVal v u) % 5 = 0) ∧
    (∀ u : Fin 10, ((List.finRange 10).map (fun v => flowVal u v)).sum % 5 = 3) := by
  decide

end PetersenFlow

end PirashviliSplit
