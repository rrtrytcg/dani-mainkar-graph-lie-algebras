import PirashviliSplit.TextbookBridge

/-!
# Theorem 2: Universal `H^1_CE`-Cup Product and Prime-Dependent Heisenberg
# Volume-Form Obstructions

1. Defines general-degree trivial-coefficient Loday-Leibniz (`dLeibTriv`) and
   Chevalley-Eilenberg (`dCETriv`) coboundary operators and the `H^1_CE`-cup
   product `cupL λ ψ` for any Lie algebra `A : TextbookLieAlgebra R L` over
   any commutative ring `R`.
2. Proves unconditionally for EVERY degree `n : Nat`, EVERY commutative ring
   `R`, EVERY Lie algebra `L`, and EVERY `λ ∈ Z^1_CE(L, R)` (`λ([x, y]) = 0`)
   the exact Leibniz chain anticommutation identity:
       `dLeibTriv (n + 1) (cupL λ ψ) x = -(cupL λ (dLeibTriv n ψ) x)`.
   Thus `δ_{q+1}(λ ∪_L [ψ]) = -λ ∧ δ_q([ψ])` in Pirashvili's exact sequence.
3. Defines the `(2m + 1)`-dimensional Heisenberg Lie algebra `Heisenberg R m`
   for every `m ≥ 1`, proves it is a `TextbookLieAlgebra R`, defines the
   multilinear determinant/volume form `detMat` and the `2m`-cochain
   `psiHeis m = α_m ⊗ z^*`, and proves unconditionally for ALL `m ≥ 1` and
   ALL commutative rings `R` with `(m + 1 : R) = 0` and `(0 : R) ≠ 1`:
   - `dLeibTriv (2 * m) (psiHeis m) (basis m) = 1 ≠ 0` on the standard basis
     `basis m`, and
   - `dCETriv (2 * m - 1) η (basis m) = 0` for EVERY strictly alternating
     `2m`-cochain `η` (unimodularity).
   Full alternation of `dLeibTriv (2 * m) (psiHeis m)` on arbitrary tuples is
   proved deductively in Section 4 of the manuscript and cross-checked in
   `verify_pirashvili.py`. Hence `δ_{2m - 2}^triv(h_{2m+1}, F_p) ≠ 0` whenever
   `p ∣ (m + 1)`.
-/

namespace PirashviliSplit

universe u v

/-! ### Signs, Index Removals, and General-Degree Coboundaries -/

/-- Alternating sign `(-1)^k` in any commutative ring `R`. -/
def signPow {R : Type u} [CommRing R] (k : Nat) : R :=
  if k % 2 = 0 then 1 else -1

theorem signPow_zero {R : Type u} [CommRing R] : (signPow 0 : R) = 1 := rfl

theorem signPow_succ {R : Type u} [CommRing R] (k : Nat) :
    (signPow (k + 1) : R) = -(signPow k : R) := by
  unfold signPow
  by_cases h : k % 2 = 0
  · have h1 : (k + 1) % 2 ≠ 0 := by omega
    simp [h, h1]
  · have h1 : (k + 1) % 2 = 0 := by omega
    simp [h, h1, CommRing.neg_neg]

theorem signPow_add {R : Type u} [CommRing R] (a b : Nat) :
    (signPow (a + b) : R) = signPow a * signPow b := by
  induction b with
  | zero => rw [Nat.add_zero, signPow_zero, CommRing.mul_one]
  | succ k ih =>
    rw [Nat.add_succ, signPow_succ, signPow_succ, ih, CommRing.mul_neg]

theorem signPow_mul_self {R : Type u} [CommRing R] (k : Nat) :
    (signPow k : R) * signPow k = 1 := by
  unfold signPow
  by_cases h : k % 2 = 0
  · simp [h, CommRing.one_mul]
  · simp [h, CommRing.neg_mul, CommRing.mul_neg, CommRing.one_mul, CommRing.neg_neg]

theorem signPow_even {R : Type u} [CommRing R] (k : Nat) :
    (signPow (2 * k) : R) = 1 := by
  unfold signPow
  have h : (2 * k) % 2 = 0 := by omega
  simp [h]

/-- Delete entry `k : Fin (n + 1)` from a tuple `xs : Fin (n + 1) → α`. -/
def removeAt {α : Type v} {n : Nat} (k : Fin (n + 1)) (xs : Fin (n + 1) → α) : Fin n → α :=
  fun i => if h : i.val < k.val then xs ⟨i.val, by omega⟩ else xs ⟨i.val + 1, by omega⟩

/-- Replace entry `k : Fin n` in `xs : Fin n → α` by `y`. -/
def replaceAt {α : Type v} {n : Nat} (k : Fin n) (y : α) (xs : Fin n → α) : Fin n → α :=
  fun i => if i = k then y else xs i

/-- Prepend `y` to a tuple `xs : Fin n → α`. -/
def consAt {α : Type v} {n : Nat} (y : α) (xs : Fin n → α) : Fin (n + 1) → α :=
  fun i => if h : i.val = 0 then y else xs ⟨i.val - 1, by omega⟩

/-- Swap two entries `a, b : Fin n` in a tuple `xs`. -/
def swapAt {α : Type v} {n : Nat} (a b : Fin n) (xs : Fin n → α) : Fin n → α :=
  fun i => if i = a then xs b else if i = b then xs a else xs i

/-- General-degree Loday-Leibniz coboundary `d^n_Leib : CL^n(L, R) → CL^{n+1}(L, R)`
    for trivial coefficients `R`. -/
def dLeibTriv {R : Type u} [CommRing R] {L : Type v} (A : TextbookLieAlgebra R L)
    (n : Nat) (ψ : (Fin n → L) → R) (xs : Fin (n + 1) → L) : R :=
  finSum (n + 1) (fun i =>
    finSum (n + 1) (fun j =>
      if h : i.val < j.val then
        signPow (i.val + 1) *
          ψ (replaceAt ⟨j.val - 1, by omega⟩ (A.bracket (xs i) (xs j)) (removeAt i xs))
      else 0))

/-- General-degree Chevalley-Eilenberg coboundary `d^n_CE : C^n_CE(L, R) → C^{n+1}_CE(L, R)`
    for trivial coefficients `R`. -/
def dCETriv {R : Type u} [CommRing R] {L : Type v} (A : TextbookLieAlgebra R L)
    (n : Nat) (η : (Fin (n + 1) → L) → R) (xs : Fin (n + 2) → L) : R :=
  finSum (n + 2) (fun i =>
    finSum (n + 2) (fun j =>
      if h : i.val < j.val then
        signPow (i.val + j.val) *
          η (consAt (A.bracket (xs i) (xs j))
              (removeAt ⟨j.val - 1, by omega⟩ (removeAt i xs)))
      else 0))

/-- Universal `H^1_CE`-cup product `λ ∪_L ψ : CL^n(L, R) → CL^{n+1}(L, R)`. -/
def cupL {R : Type u} [CommRing R] {L : Type v} (n : Nat)
    (lam : L → R) (ψ : (Fin n → L) → R) (xs : Fin (n + 1) → L) : R :=
  finSum (n + 1) (fun r => signPow r.val * (lam (xs r) * ψ (removeAt r xs)))

/-! ### `finSum` Algebraic Helpers -/

theorem finSum_mul_left {R : Type u} [CommRing R] (c : R) (n : Nat) (f : Fin n → R) :
    finSum n (fun i => c * f i) = c * finSum n f :=
  listSum_mul_left c (List.finRange n) f

theorem finSum_mul_right {R : Type u} [CommRing R] (n : Nat) (f : Fin n → R) (c : R) :
    finSum n (fun i => f i * c) = finSum n f * c := by
  rw [CommRing.mul_comm, ← finSum_mul_left]
  apply finSum_congr; intro i; exact CommRing.mul_comm _ _

theorem finSum_comm {R : Type u} [CommRing R] (m n : Nat) (f : Fin m → Fin n → R) :
    finSum m (fun i => finSum n (fun j => f i j)) =
    finSum n (fun j => finSum m (fun i => f i j)) := by
  unfold finSum
  suffices ∀ (l₁ : List (Fin m)) (l₂ : List (Fin n)),
      listSum l₁ (fun i => listSum l₂ (fun j => f i j)) =
      listSum l₂ (fun j => listSum l₁ (fun i => f i j)) from
    this (List.finRange m) (List.finRange n)
  intro l₁ l₂
  induction l₁ with
  | nil =>
    simp only [listSum_nil]
    symm
    exact listSum_zero l₂
  | cons a as ih =>
    simp only [listSum_cons, ih, ← listSum_add]

theorem listSum_single {R : Type u} [CommRing R] [DecidableEq α]
    (l : List α) (a : α) (f : α → R) (hnd : l.Nodup) (hmem : a ∈ l)
    (hzero : ∀ x ∈ l, x ≠ a → f x = 0) :
    listSum l f = f a := by
  induction l with
  | nil => cases hmem
  | cons b bs ih =>
    simp only [List.nodup_cons] at hnd
    simp only [List.mem_cons] at hmem
    simp only [listSum_cons]
    rcases hmem with rfl | hmem_bs
    · have hbs : listSum bs f = 0 := by
        rw [listSum_congr bs (g := fun _ => 0)]
        · exact listSum_zero bs
        · intro x hx
          exact hzero x (List.mem_cons_of_mem _ hx) (fun heq => hnd.1 (heq ▸ hx))
      rw [hbs, CommRing.add_zero]
    · have hba : b ≠ a := fun heq => hnd.1 (heq ▸ hmem_bs)
      rw [hzero b (List.mem_cons_self ..) hba, CommRing.zero_add]
      exact ih hnd.2 hmem_bs (fun x hx => hzero x (List.mem_cons_of_mem _ hx))

theorem finSum_single {R : Type u} [CommRing R] {n : Nat} (a : Fin n) (f : Fin n → R)
    (hzero : ∀ i : Fin n, i ≠ a → f i = 0) :
    finSum n f = f a :=
  listSum_single (List.finRange n) a f (List.nodup_finRange n) (List.mem_finRange a)
    (fun x _ hne => hzero x hne)

theorem finSum_const {R : Type u} [CommRing R] (n : Nat) (c : R) :
    finSum n (fun _ => c) = CommRing.ofNat n * c := by
  have h : ∀ (k : Nat) (hk : k ≤ n), listSum ((List.finRange n).take k) (fun _ => c) = CommRing.ofNat k * c := by
    intro k hk
    induction k with
    | zero => simp [listSum_nil, CommRing.ofNat_zero, CommRing.zero_mul]
    | succ m ih =>
      have htake : (List.finRange n).take (m + 1) = (List.finRange n).take m ++ [⟨m, by omega⟩] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by simp; omega)]
        simp [List.getElem_finRange]
      rw [htake, listSum_append, ih (by omega), listSum_cons, listSum_nil, CommRing.add_zero]
      simp only [CommRing.ofNat, CommRing.right_distrib, CommRing.one_mul]
  have hfull := h n (Nat.le_refl n)
  rw [List.take_of_length_le (by simp)] at hfull
  exact hfull

/-- Reindex a `finSum (n + 1)` by splitting off a chosen index `s : Fin (n + 1)`
    (assuming `f s = 0`), collapsing the remaining `n` indices via `removeAt`. -/
theorem finSum_skip {R : Type u} [CommRing R] {n : Nat} (s : Fin (n + 1)) (f : Fin (n + 1) → R)
    (hs : f s = 0) :
    finSum (n + 1) f = finSum n (fun i => f (if i.val < s.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩)) := by
  have hgen : ∀ (k : Nat) (hk : k ≤ n + 1) (sval : Nat) (hsval : sval < n + 1),
      (∀ (h : sval < n + 1), f ⟨sval, h⟩ = 0) →
      listSum ((List.finRange (n + 1)).take k) f =
      listSum ((List.finRange n).take (if k ≤ sval then k else k - 1))
        (fun i => f (if i.val < sval then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩)) := by
    intro k hk sval hsval hfs
    induction k with
    | zero => simp [listSum_nil]
    | succ m ih =>
      have hm : m ≤ n + 1 := by omega
      have htake1 : (List.finRange (n + 1)).take (m + 1) =
          (List.finRange (n + 1)).take m ++ [⟨m, by omega⟩] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by simp; omega)]
        simp [List.getElem_finRange]
      rw [htake1, listSum_append, ih hm]
      by_cases hms : m < sval
      · have hle1 : m + 1 ≤ sval := by omega
        have hle0 : m ≤ sval := by omega
        have htake2 : (List.finRange n).take (m + 1) =
            (List.finRange n).take m ++ [⟨m, by omega⟩] := by
          rw [List.take_add_one, List.getElem?_eq_getElem (by simp; omega)]
          simp [List.getElem_finRange]
        simp only [hle1, hle0, ↓reduceIte, htake2, listSum_append, listSum_cons, listSum_nil, hms]
      · by_cases hmeq : m = sval
        · subst hmeq
          have hle1 : ¬ (m + 1 ≤ m) := by omega
          have hle0 : m ≤ m := Nat.le_refl m
          simp only [hle1, hle0, ↓reduceIte, Nat.add_sub_cancel, listSum_cons, listSum_nil,
                     hfs (by omega), CommRing.add_zero]
        · have hgt : sval < m := by omega
          have hle1 : ¬ (m + 1 ≤ sval) := by omega
          have hle0 : ¬ (m ≤ sval) := by omega
          have hsub : m + 1 - 1 = (m - 1) + 1 := by omega
          have htake2 : (List.finRange n).take ((m - 1) + 1) =
              (List.finRange n).take (m - 1) ++ [⟨m - 1, by omega⟩] := by
            rw [List.take_add_one, List.getElem?_eq_getElem (by simp; omega)]
            simp [List.getElem_finRange]
          have hnotlt : ¬ (m - 1 < sval) := by omega
          have hvaleq : (⟨m - 1 + 1, by omega⟩ : Fin (n + 1)) = ⟨m, by omega⟩ := Fin.ext (by dsimp; omega)
          simp only [hle1, hle0, ↓reduceIte, hsub, htake2, listSum_append, listSum_cons,
                     listSum_nil, hnotlt, hvaleq]
  have hfull := hgen (n + 1) (Nat.le_refl _) s.val s.isLt (fun h => by
    have : (⟨s.val, h⟩ : Fin (n + 1)) = s := Fin.ext rfl
    rw [this]; exact hs)
  have hnotle : ¬ (n + 1 ≤ s.val) := by omega
  simp only [hnotle, ↓reduceIte, Nat.add_sub_cancel] at hfull
  have ht1 : (List.finRange (n + 1)).take (n + 1) = List.finRange (n + 1) := by
    rw [List.take_of_length_le (by simp)]
  have ht2 : (List.finRange n).take n = List.finRange n := by
    rw [List.take_of_length_le (by simp)]
  rw [ht1, ht2] at hfull
  exact hfull

/-- Cancel a pair of opposite entries `f a = -f b` (`a ≠ b`) when all other entries vanish. -/
theorem finSum_pair_cancel {R : Type u} [CommRing R] {n : Nat} (a b : Fin n) (hab : a ≠ b)
    (f : Fin n → R) (hzero : ∀ i : Fin n, i ≠ a → i ≠ b → f i = 0)
    (hopp : f a + f b = 0) :
    finSum n f = 0 := by
  have hsplit : ∀ i : Fin n, f i = (if i = a then f a else 0) + (if i = b then f b else 0) := by
    intro i
    by_cases hia : i = a
    · subst hia; simp [hab, CommRing.add_zero]
    · by_cases hib : i = b
      · subst hib; simp [hia, CommRing.zero_add]
      · simp [hia, hib, hzero i hia hib, CommRing.zero_add]
  rw [finSum_congr n hsplit, finSum_add]
  rw [finSum_single a (fun i => if i = a then f a else 0) (fun i h => by simp [h]),
      finSum_single b (fun i => if i = b then f b else 0) (fun i h => by simp [h])]
  simp only [↓reduceIte]
  exact hopp

/-! ### Theorem 2A: Universal `H^1_CE`-Cup Product Anticommutation -/

/-- **Theorem 2A (Universal `H^1_CE`-Cup Product Anticommutation).**
    For every commutative ring `R`, every Lie algebra `A : TextbookLieAlgebra R L`,
    every degree `n : Nat`, every `λ ∈ Z^1_CE(L, R)` (`∀ x y, λ([x, y]) = 0`),
    and every `n`-cochain `ψ ∈ CL^n(L, R)`:
        `d^{n+1}_Leib(λ ∪_L ψ) = -(λ ∪_L d^n_Leib(ψ))`.
    Hence `δ_{q+1}(λ ∪_L [ψ]) = -λ ∧ δ_q([ψ])` in Pirashvili's exact sequence. -/
theorem thm2_cup_leibniz_anticomm {R : Type u} [CommRing R] {L : Type v}
    (A : TextbookLieAlgebra R L) (n : Nat)
    (lam : L → R) (hlam : ∀ x y, lam (A.bracket x y) = 0)
    (ψ : (Fin n → L) → R) (xs : Fin (n + 2) → L) :
    dLeibTriv A (n + 1) (cupL n lam ψ) xs =
    -(cupL (n + 1) lam (dLeibTriv A n ψ) xs) := by
  unfold dLeibTriv cupL
  let F : Fin (n + 2) → Fin (n + 2) → Fin (n + 2) → R := fun s i j =>
    if h : i.val < j.val ∧ s ≠ i ∧ s ≠ j then
      let i' : Fin (n + 1) :=
        if hs : s.val < i.val then ⟨i.val - 1, by have := i.isLt; omega⟩
        else ⟨i.val, by have := h.1; have := j.isLt; omega⟩;
      let j' : Fin (n + 1) :=
        if hs : s.val < j.val then ⟨j.val - 1, by have := j.isLt; omega⟩
        else ⟨j.val, by have := s.isLt; have : s.val ≠ j.val := fun e => h.2.2 (Fin.ext e); omega⟩;
      -(signPow s.val * (lam (xs s) * (signPow (i'.val + 1) *
        ψ (replaceAt ⟨j'.val - 1, by
            have := h.1; have := j'.isLt
            by_cases h1 : s.val < j.val <;> simp [j', h1] <;> omega⟩
             (A.bracket (xs i) (xs j)) (removeAt i' (removeAt s xs))))))
    else 0
  have hLHS :
      finSum (n + 2) (fun i =>
        finSum (n + 2) (fun j =>
          if h : i.val < j.val then
            signPow (i.val + 1) *
              finSum (n + 1) (fun r =>
                signPow r.val *
                  (lam (replaceAt ⟨j.val - 1, by omega⟩ (A.bracket (xs i) (xs j)) (removeAt i xs) r) *
                   ψ (removeAt r (replaceAt ⟨j.val - 1, by omega⟩ (A.bracket (xs i) (xs j)) (removeAt i xs)))))
          else 0)) =
      finSum (n + 2) (fun i => finSum (n + 2) (fun j => finSum (n + 2) (fun s => F s i j))) := by
    apply finSum_congr; intro i
    apply finSum_congr; intro j
    by_cases hij : i.val < j.val
    · simp only [hij, ↓reduceDIte]
      rw [← finSum_mul_left]
      have hFi : F i i j = 0 := by simp [F]
      rw [finSum_skip i (fun s => F s i j) hFi]
      apply finSum_congr; intro r
      by_cases hrj : r.val = j.val - 1
      · have hreq : r = ⟨j.val - 1, by omega⟩ := Fin.ext hrj
        have hri : ¬ (r.val < i.val) := by omega
        have hsr : (if r.val < i.val then (⟨r.val, by omega⟩ : Fin (n + 2)) else ⟨r.val + 1, by omega⟩) = j := by
          simp only [hri, ↓reduceIte]; exact Fin.ext (by dsimp; omega)
        rw [hsr]
        simp only [hreq, replaceAt, ↓reduceIte, hlam, CommRing.zero_mul, CommRing.mul_zero, F]
        rw [dite_eq_right_of_eq_false (eq_false (fun h => h.2.2 rfl))]
      · have hrne : r ≠ ⟨j.val - 1, by omega⟩ := fun h => hrj (congrArg Fin.val h)
        let s : Fin (n + 2) := if r.val < i.val then ⟨r.val, by omega⟩ else ⟨r.val + 1, by omega⟩
        have hsi : s ≠ i := by
          intro h; have hv := congrArg Fin.val h
          by_cases hri : r.val < i.val <;> simp [s, hri] at hv <;> omega
        have hsj : s ≠ j := by
          intro h; have hv := congrArg Fin.val h
          by_cases hri : r.val < i.val <;> simp [s, hri] at hv <;> omega
        have hcond : i.val < j.val ∧ s ≠ i ∧ s ≠ j := ⟨hij, hsi, hsj⟩
        change signPow (i.val + 1) *
            (signPow r.val *
              (lam (replaceAt ⟨j.val - 1, by omega⟩ (A.bracket (xs i) (xs j)) (removeAt i xs) r) *
               ψ (removeAt r (replaceAt ⟨j.val - 1, by omega⟩ (A.bracket (xs i) (xs j)) (removeAt i xs))))) =
          F s i j
        dsimp only [F]
        rw [dite_eq_left_of_eq_true (eq_true hcond)]
        have hxs_s : replaceAt ⟨j.val - 1, by omega⟩ (A.bracket (xs i) (xs j)) (removeAt i xs) r = xs s := by
          simp only [replaceAt, hrne, ↓reduceIte, removeAt, s]
          by_cases hri : r.val < i.val <;> simp [hri]
        rw [hxs_s]
        have htuple :
            removeAt r (replaceAt ⟨j.val - 1, by omega⟩ (A.bracket (xs i) (xs j)) (removeAt i xs)) =
            replaceAt
              ⟨(if hs : s.val < j.val then (⟨j.val - 1, by have := j.isLt; omega⟩ : Fin (n + 1))
                else ⟨j.val, by have := s.isLt; have : s.val ≠ j.val := fun e => hsj (Fin.ext e); omega⟩).val - 1,
                by by_cases h1 : s.val < j.val <;> simp [h1] <;> have := j.isLt <;> omega⟩
              (A.bracket (xs i) (xs j))
              (removeAt (if hs : s.val < i.val then ⟨i.val - 1, by have := i.isLt; omega⟩
                         else ⟨i.val, by have := j.isLt; omega⟩)
                (removeAt s xs)) := by
          funext k
          simp only [removeAt, replaceAt]
          by_cases hri : r.val < i.val
          · have hs_lt_i : s.val < i.val := by simp [s, hri]
            have hs_lt_j : s.val < j.val := by simp [s, hri]; omega
            simp only [hs_lt_i, hs_lt_j, ↓reduceDIte]
            by_cases hkr : k.val < r.val
            · have hk1 : (⟨k.val, by omega⟩ : Fin (n + 1)) ≠ ⟨j.val - 1, by omega⟩ := by
                intro h; have := congrArg Fin.val h; dsimp at this; omega
              have hk2 : k ≠ ⟨j.val - 1 - 1, by omega⟩ := by
                intro h; have := congrArg Fin.val h; dsimp at this; omega
              have hk3 : k.val < i.val := by omega
              have hk4 : k.val < i.val - 1 := by omega
              have hk5 : k.val < s.val := by simp [s, hri]; omega
              simp only [hkr, hk1, hk2, hk3, hk4, hk5, ↓reduceDIte, ↓reduceIte]
            · simp only [hkr, ↓reduceDIte]
              by_cases hkj : k.val + 1 = j.val - 1
              · have hk1 : (⟨k.val + 1, by omega⟩ : Fin (n + 1)) = ⟨j.val - 1, by omega⟩ := Fin.ext (by dsimp; omega)
                have hk2 : k = ⟨j.val - 1 - 1, by omega⟩ := Fin.ext (by dsimp; omega)
                rw [ite_eq_left_iff.mpr (fun h => absurd hk1 h), ite_eq_left_iff.mpr (fun h => absurd hk2 h)]
              · have hk1 : (⟨k.val + 1, by omega⟩ : Fin (n + 1)) ≠ ⟨j.val - 1, by omega⟩ := by
                  intro h; apply hkj; have := congrArg Fin.val h; dsimp at this; exact this
                have hk2 : k ≠ ⟨j.val - 1 - 1, by omega⟩ := by
                  intro h; apply hkj; have := congrArg Fin.val h; dsimp at this; omega
                simp only [hk1, hk2, ↓reduceIte]
                by_cases hki : k.val + 1 < i.val
                · have hk4 : k.val < i.val - 1 := by omega
                  have hk5 : ¬ (k.val < s.val) := by simp [s, hri]; omega
                  simp only [hki, hk4, hk5, ↓reduceDIte]
                · have hk4 : ¬ (k.val < i.val - 1) := by omega
                  have hk5 : ¬ (k.val + 1 < s.val) := by simp [s, hri]; omega
                  simp only [hki, hk4, hk5, ↓reduceDIte]
          · have hs_gt_i : ¬ (s.val < i.val) := by simp [s, hri]; omega
            simp only [hs_gt_i, ↓reduceDIte]
            by_cases hr_lt_j : r.val < j.val - 1
            · have hs_lt_j : s.val < j.val := by simp [s, hri]; omega
              simp only [hs_lt_j, ↓reduceDIte]
              by_cases hkr : k.val < r.val
              · have hk1 : (⟨k.val, by omega⟩ : Fin (n + 1)) ≠ ⟨j.val - 1, by omega⟩ := by
                  intro h; have := congrArg Fin.val h; dsimp at this; omega
                have hk2 : k ≠ ⟨j.val - 1 - 1, by omega⟩ := by
                  intro h; have := congrArg Fin.val h; dsimp at this; omega
                simp only [hkr, hk1, hk2, ↓reduceDIte, ↓reduceIte]
                by_cases hki : k.val < i.val
                · have hk5 : k.val < s.val := by simp [s, hri]; omega
                  simp only [hki, hk5, ↓reduceDIte]
                · have hk5 : k.val + 1 < s.val := by simp [s, hri]; omega
                  simp only [hki, hk5, ↓reduceDIte]
              · simp only [hkr, ↓reduceDIte]
                by_cases hkj : k.val + 1 = j.val - 1
                · have hk1 : (⟨k.val + 1, by omega⟩ : Fin (n + 1)) = ⟨j.val - 1, by omega⟩ := Fin.ext (by dsimp; omega)
                  have hk2 : k = ⟨j.val - 1 - 1, by omega⟩ := Fin.ext (by dsimp; omega)
                  rw [ite_eq_left_iff.mpr (fun h => absurd hk1 h), ite_eq_left_iff.mpr (fun h => absurd hk2 h)]
                · have hk1 : (⟨k.val + 1, by omega⟩ : Fin (n + 1)) ≠ ⟨j.val - 1, by omega⟩ := by
                    intro h; apply hkj; have := congrArg Fin.val h; dsimp at this; exact this
                  have hk2 : k ≠ ⟨j.val - 1 - 1, by omega⟩ := by
                    intro h; apply hkj; have := congrArg Fin.val h; dsimp at this; omega
                  have hk4 : ¬ (k.val + 1 < i.val) := by omega
                  have hk5 : ¬ (k.val < i.val) := by omega
                  have hk6 : ¬ (k.val + 1 < s.val) := by simp [s, hri]; omega
                  simp only [hk1, hk2, hk4, hk5, hk6, ↓reduceIte, ↓reduceDIte]
            · have hs_gt_j : ¬ (s.val < j.val) := by simp [s, hri]; omega
              simp only [hs_gt_j, ↓reduceDIte]
              by_cases hkr : k.val < r.val
              · simp only [hkr, ↓reduceDIte]
                by_cases hkj : k.val = j.val - 1
                · have hk1 : (⟨k.val, by omega⟩ : Fin (n + 1)) = ⟨j.val - 1, by omega⟩ := Fin.ext (by dsimp; omega)
                  have hk2 : k = ⟨j.val - 1, by omega⟩ := Fin.ext hkj
                  rw [ite_eq_left_iff.mpr (fun h => absurd hk1 h), ite_eq_left_iff.mpr (fun h => absurd hk2 h)]
                · have hk1 : (⟨k.val, by omega⟩ : Fin (n + 1)) ≠ ⟨j.val - 1, by omega⟩ := by
                    intro h; apply hkj; have := congrArg Fin.val h; dsimp at this; exact this
                  have hk2 : k ≠ ⟨j.val - 1, by omega⟩ := fun h => hkj (congrArg Fin.val h)
                  simp only [hk1, hk2, ↓reduceIte]
                  by_cases hki : k.val < i.val
                  · have hk5 : k.val < s.val := by simp [s, hri]; omega
                    simp only [hki, hk5, ↓reduceDIte]
                  · have hk5 : k.val + 1 < s.val := by simp [s, hri]; omega
                    simp only [hki, hk5, ↓reduceDIte]
              · have hk1 : (⟨k.val + 1, by omega⟩ : Fin (n + 1)) ≠ ⟨j.val - 1, by omega⟩ := by
                  intro h; have := congrArg Fin.val h; dsimp at this; omega
                have hk2 : k ≠ ⟨j.val - 1, by omega⟩ := by
                  intro h; have := congrArg Fin.val h; dsimp at this; omega
                have hk4 : ¬ (k.val + 1 < i.val) := by omega
                have hk5 : ¬ (k.val < i.val) := by omega
                have hk6 : ¬ (k.val + 1 < s.val) := by simp [s, hri]; omega
                simp only [hkr, hk1, hk2, hk4, hk5, hk6, ↓reduceDIte, ↓reduceIte]
        rw [htuple]
        have hsign : (signPow (i.val + 1) : R) * signPow r.val =
            -(signPow s.val * signPow ((if hs : s.val < i.val then (⟨i.val - 1, by have := i.isLt; omega⟩ : Fin (n + 1))
                else ⟨i.val, by have := j.isLt; omega⟩).val + 1)) := by
          by_cases hri : r.val < i.val
          · have hsval : s.val = r.val := by simp [s, hri]
            have hsi' : s.val < i.val := by omega
            have hi1 : i.val + 1 = (i.val - 1 + 1) + 1 := by omega
            rw [dite_eq_left_of_eq_true (eq_true hsi')]
            dsimp only
            rw [hsval, hi1, signPow_succ, CommRing.neg_mul, CommRing.mul_comm (signPow (i.val - 1 + 1))]
          · have hsval : s.val = r.val + 1 := by simp [s, hri]
            have hsi' : ¬ (s.val < i.val) := by omega
            rw [dite_eq_right_of_eq_false (eq_false hsi')]
            dsimp only
            rw [hsval, signPow_succ r.val, CommRing.neg_mul, CommRing.neg_neg, CommRing.mul_comm]
        rw [← CommRing.mul_assoc (signPow (i.val + 1)), hsign]
        rw [CommRing.neg_mul, CommRing.mul_assoc]
        congr 1; congr 1
        rw [← CommRing.mul_assoc, CommRing.mul_comm (signPow _ : R) (lam (xs s)), CommRing.mul_assoc]
    · simp only [hij, ↓reduceDIte]
      symm
      rw [finSum_congr (n + 2) (g := fun _ => 0)]
      · exact finSum_zero (n + 2)
      · intro s; simp [F, hij]
  have hRHS :
      -(finSum (n + 2) (fun s =>
        signPow s.val * (lam (xs s) *
          finSum (n + 1) (fun i' =>
            finSum (n + 1) (fun j' =>
              if h : i'.val < j'.val then
                signPow (i'.val + 1) *
                  ψ (replaceAt ⟨j'.val - 1, by omega⟩
                      (A.bracket (removeAt s xs i') (removeAt s xs j'))
                      (removeAt i' (removeAt s xs)))
              else 0))))) =
      finSum (n + 2) (fun s => finSum (n + 2) (fun i => finSum (n + 2) (fun j => F s i j))) := by
    rw [← finSum_neg]
    apply finSum_congr; intro s
    rw [← finSum_mul_left, ← finSum_mul_left, ← finSum_neg]
    have hFs_i : (finSum (n + 2) (fun j => F s s j)) = 0 := by
      rw [finSum_congr (n + 2) (g := fun _ => 0)]
      · exact finSum_zero (n + 2)
      · intro j; simp [F]
    rw [finSum_skip s (fun i => finSum (n + 2) (fun j => F s i j)) hFs_i]
    apply finSum_congr; intro i'
    rw [← finSum_mul_left, ← finSum_mul_left, ← finSum_neg]
    let i : Fin (n + 2) := if i'.val < s.val then ⟨i'.val, by omega⟩ else ⟨i'.val + 1, by omega⟩
    have hsi : s ≠ i := by
      intro h; have hv := congrArg Fin.val h
      by_cases h1 : i'.val < s.val <;> simp [i, h1] at hv <;> omega
    have hFs_j : F s i s = 0 := by simp [F]
    rw [finSum_skip s (fun j => F s i j) hFs_j]
    apply finSum_congr; intro j'
    let j : Fin (n + 2) := if j'.val < s.val then ⟨j'.val, by omega⟩ else ⟨j'.val + 1, by omega⟩
    have hsj : s ≠ j := by
      intro h; have hv := congrArg Fin.val h
      by_cases h1 : j'.val < s.val <;> simp [j, h1] at hv <;> omega
    have hij_iff : i'.val < j'.val ↔ i.val < j.val := by
      by_cases h1 : i'.val < s.val <;> by_cases h2 : j'.val < s.val <;>
        simp [i, j, h1, h2] <;> omega
    by_cases hlt : i'.val < j'.val
    · have hij : i.val < j.val := hij_iff.mp hlt
      have hcond : i.val < j.val ∧ s ≠ i ∧ s ≠ j := ⟨hij, hsi, hsj⟩
      have hi_back : (if hs : s.val < i.val then (⟨i.val - 1, by have := i.isLt; omega⟩ : Fin (n + 1))
                      else ⟨i.val, by have := j.isLt; omega⟩) = i' := by
        apply Fin.ext
        by_cases h1 : i'.val < s.val
        · have hnot : ¬ (s.val < i.val) := by dsimp [i]; rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]; dsimp; omega
          rw [dite_eq_right_of_eq_false (eq_false hnot)]; dsimp [i]; rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]
        · have hlt' : s.val < i.val := by dsimp [i]; rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]; dsimp; omega
          rw [dite_eq_left_of_eq_true (eq_true hlt')]; dsimp [i]; rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]
          exact Nat.add_sub_cancel _ 1
      have hj_back : (if hs : s.val < j.val then (⟨j.val - 1, by have := j.isLt; omega⟩ : Fin (n + 1))
                      else ⟨j.val, by have := s.isLt; have : s.val ≠ j.val := fun e => hsj (Fin.ext e); omega⟩) = j' := by
        apply Fin.ext
        by_cases h2 : j'.val < s.val
        · have hnot : ¬ (s.val < j.val) := by dsimp [j]; rw [ite_eq_left_of_eq_true _ _ (eq_true h2)]; dsimp; omega
          rw [dite_eq_right_of_eq_false (eq_false hnot)]; dsimp [j]; rw [ite_eq_left_of_eq_true _ _ (eq_true h2)]
        · have hlt' : s.val < j.val := by dsimp [j]; rw [ite_eq_right_of_eq_false _ _ (eq_false h2)]; dsimp; omega
          rw [dite_eq_left_of_eq_true (eq_true hlt')]; dsimp [j]; rw [ite_eq_right_of_eq_false _ _ (eq_false h2)]
          exact Nat.add_sub_cancel _ 1
      have hxi : removeAt s xs i' = xs i := by
        simp only [removeAt, i]
        by_cases h1 : i'.val < s.val <;> simp [h1]
      have hxj : removeAt s xs j' = xs j := by
        simp only [removeAt, j]
        by_cases h2 : j'.val < s.val <;> simp [h2]
      change -(signPow s.val * (lam (xs s) * (if h : i'.val < j'.val then _ else 0))) = F s i j
      dsimp only [F]
      rw [dite_eq_left_of_eq_true (eq_true hlt), dite_eq_left_of_eq_true (eq_true hcond),
          hxi, hxj, hi_back]
      congr 1; congr 1; congr 1; congr 1; congr 1; congr 1
      exact Fin.ext (by dsimp; rw [hj_back])
    · have hnotij : ¬ (i.val < j.val) := fun h => hlt (hij_iff.mpr h)
      change -(signPow s.val * (lam (xs s) * (if h : i'.val < j'.val then _ else 0))) = F s i j
      simp only [hlt, F, hnotij, false_and, ↓reduceDIte, CommRing.mul_zero, CommRing.neg_zero]
  rw [hLHS, hRHS]
  exact Eq.trans
    (finSum_congr (n + 2) (fun i => finSum_comm (n + 2) (n + 2) (fun j s => F s i j)))
    (finSum_comm (n + 2) (n + 2) (fun i s => finSum (n + 2) (fun j => F s i j)))

/-! ### Theorem 2B: All-`m` Heisenberg Lie Algebras & Volume-Form Obstruction -/

/-- Carrier of the `(2m + 1)`-dimensional Heisenberg Lie algebra `h_{2m+1}(R)`:
    coordinates `2r, 2r+1` (`0 ≤ r < m`) are symplectic pairs and `2m` is central `z`. -/
abbrev HeisVec (R : Type u) (m : Nat) := Fin (2 * m + 1) → R

namespace Heisenberg

variable {R : Type u} [CommRing R]

def zero (m : Nat) : HeisVec R m := fun _ => 0
def add {m : Nat} (x y : HeisVec R m) : HeisVec R m := fun i => x i + y i
def neg {m : Nat} (x : HeisVec R m) : HeisVec R m := fun i => -(x i)
def smul {m : Nat} (c : R) (x : HeisVec R m) : HeisVec R m := fun i => c * x i

/-- Symplectic pairing `Ω(x, y) = ∑_{r=0}^{m-1} (x_{2r} y_{2r+1} - x_{2r+1} y_{2r})`. -/
def sympForm {m : Nat} (x y : HeisVec R m) : R :=
  finSum m (fun r =>
    x ⟨2 * r.val, by omega⟩ * y ⟨2 * r.val + 1, by omega⟩ -
    x ⟨2 * r.val + 1, by omega⟩ * y ⟨2 * r.val, by omega⟩)

def bracket {m : Nat} (x y : HeisVec R m) : HeisVec R m :=
  fun i => if i.val = 2 * m then sympForm x y else 0

theorem sympForm_self {m : Nat} (x : HeisVec R m) : sympForm x x = 0 := by
  unfold sympForm
  rw [finSum_congr m (g := fun _ => 0)]
  · exact finSum_zero m
  · intro r
    rw [CommRing.mul_comm (x ⟨2 * r.val + 1, by omega⟩), CommRing.sub_self]

theorem sympForm_add_left {m : Nat} (x y z : HeisVec R m) :
    sympForm (add x y) z = sympForm x z + sympForm y z := by
  unfold sympForm add
  rw [← finSum_add]
  apply finSum_congr; intro r
  rw [CommRing.right_distrib, CommRing.right_distrib,
      CommRing.sub_eq_add_neg, CommRing.sub_eq_add_neg, CommRing.sub_eq_add_neg,
      CommRing.neg_add, CommRing.add_assoc, ← CommRing.add_assoc (y _ * z _),
      CommRing.add_comm (y _ * z _) (-(x _ * z _)), CommRing.add_assoc (-(x _ * z _)),
      ← CommRing.add_assoc]

theorem sympForm_add_right {m : Nat} (x y z : HeisVec R m) :
    sympForm x (add y z) = sympForm x y + sympForm x z := by
  unfold sympForm add
  rw [← finSum_add]
  apply finSum_congr; intro r
  rw [CommRing.left_distrib, CommRing.left_distrib,
      CommRing.sub_eq_add_neg, CommRing.sub_eq_add_neg, CommRing.sub_eq_add_neg,
      CommRing.neg_add, CommRing.add_assoc, ← CommRing.add_assoc (x _ * z _),
      CommRing.add_comm (x _ * z _) (-(x _ * y _)), CommRing.add_assoc (-(x _ * y _)),
      ← CommRing.add_assoc]

theorem sympForm_smul_left {m : Nat} (c : R) (x y : HeisVec R m) :
    sympForm (smul c x) y = c * sympForm x y := by
  unfold sympForm smul
  rw [← finSum_mul_left]
  apply finSum_congr; intro r
  rw [CommRing.sub_eq_add_neg, CommRing.sub_eq_add_neg, CommRing.left_distrib,
      CommRing.mul_neg, CommRing.mul_assoc, CommRing.mul_assoc]

theorem sympForm_smul_right {m : Nat} (c : R) (x y : HeisVec R m) :
    sympForm x (smul c y) = c * sympForm x y := by
  unfold sympForm smul
  rw [← finSum_mul_left]
  apply finSum_congr; intro r
  rw [CommRing.sub_eq_add_neg, CommRing.sub_eq_add_neg, CommRing.left_distrib, CommRing.mul_neg]
  have h1 : x ⟨2 * r.val, by omega⟩ * (c * y ⟨2 * r.val + 1, by omega⟩) =
      c * (x ⟨2 * r.val, by omega⟩ * y ⟨2 * r.val + 1, by omega⟩) := by
    rw [← CommRing.mul_assoc, CommRing.mul_comm (x _) c, CommRing.mul_assoc]
  have h2 : x ⟨2 * r.val + 1, by omega⟩ * (c * y ⟨2 * r.val, by omega⟩) =
      c * (x ⟨2 * r.val + 1, by omega⟩ * y ⟨2 * r.val, by omega⟩) := by
    rw [← CommRing.mul_assoc, CommRing.mul_comm (x _) c, CommRing.mul_assoc]
  rw [h1, h2]

theorem sympForm_bracket_left {m : Nat} (x y z : HeisVec R m) :
    sympForm (bracket x y) z = 0 := by
  unfold sympForm bracket
  rw [finSum_congr m (g := fun _ => 0)]
  · exact finSum_zero m
  · intro r
    have h1 : 2 * r.val ≠ 2 * m := by omega
    have h2 : 2 * r.val + 1 ≠ 2 * m := by omega
    simp only [h1, h2, ↓reduceIte, CommRing.zero_mul, CommRing.sub_self]

/-- Every Heisenberg algebra `h_{2m+1}(R)` is a `TextbookLieAlgebra R`. -/
def isTextbookLie (R : Type u) [CommRing R] (m : Nat) :
    TextbookLieAlgebra R (HeisVec R m) where
  add := add
  neg := neg
  zero := zero m
  smul := smul
  bracket := bracket
  add_assoc := fun x y z => funext fun i => CommRing.add_assoc (x i) (y i) (z i)
  zero_add := fun x => funext fun i => CommRing.zero_add (x i)
  add_comm := fun x y => funext fun i => CommRing.add_comm (x i) (y i)
  neg_add_cancel := fun x => funext fun i => CommRing.neg_add_cancel (x i)
  smul_add := fun c x y => funext fun i => CommRing.left_distrib c (x i) (y i)
  add_smul := fun c d x => funext fun i => CommRing.right_distrib c d (x i)
  mul_smul := fun c d x => funext fun i => CommRing.mul_assoc c d (x i)
  one_smul := fun x => funext fun i => CommRing.one_mul (x i)
  bracket_add_left := fun x y z => funext fun i => by
    unfold bracket
    by_cases hi : i.val = 2 * m
    · simp only [hi, ↓reduceIte, add, sympForm_add_left]
    · simp only [hi, ↓reduceIte, add, CommRing.zero_add]
  bracket_add_right := fun x y z => funext fun i => by
    unfold bracket
    by_cases hi : i.val = 2 * m
    · simp only [hi, ↓reduceIte, add, sympForm_add_right]
    · simp only [hi, ↓reduceIte, add, CommRing.zero_add]
  bracket_smul_left := fun c x y => funext fun i => by
    unfold bracket
    by_cases hi : i.val = 2 * m
    · simp only [hi, ↓reduceIte, smul, sympForm_smul_left]
    · simp only [hi, ↓reduceIte, smul, CommRing.mul_zero]
  bracket_smul_right := fun c x y => funext fun i => by
    unfold bracket
    by_cases hi : i.val = 2 * m
    · simp only [hi, ↓reduceIte, smul, sympForm_smul_right]
    · simp only [hi, ↓reduceIte, smul, CommRing.mul_zero]
  bracket_self := fun x => funext fun i => by
    unfold bracket zero
    by_cases hi : i.val = 2 * m
    · simp only [hi, ↓reduceIte, sympForm_self]
    · simp only [hi, ↓reduceIte]
  jacobi := fun x y z => funext fun i => by
    change (if i.val = 2 * m then sympForm (bracket x y) z else 0) +
           (if i.val = 2 * m then sympForm (bracket y z) x else 0) +
           (if i.val = 2 * m then sympForm (bracket z x) y else 0) = 0
    by_cases hi : i.val = 2 * m
    · simp only [hi, ↓reduceIte, sympForm_bracket_left, CommRing.zero_add]
    · simp only [hi, ↓reduceIte, CommRing.zero_add]

/-- Standard basis vector `e_a` of `h_{2m+1}(R)`. -/
def basis (m : Nat) (a : Fin (2 * m + 1)) : HeisVec R m :=
  fun i => if i = a then 1 else 0

/-- Central generator `z = e_{2m}`. -/
def zGen (m : Nat) : HeisVec R m := basis m ⟨2 * m, by omega⟩

/-- Exact basis-bracket table for `h_{2m+1}(R)` (`a < b`). -/
theorem bracket_basis_lt (m : Nat) (a b : Fin (2 * m + 1)) (hab : a.val < b.val) :
    bracket (R := R) (basis m a) (basis m b) =
    if a.val % 2 = 0 ∧ b.val = a.val + 1 then zGen m else zero m := by
  funext i
  unfold bracket zGen basis zero sympForm
  by_cases hi : i.val = 2 * m
  · have hieq : i = ⟨2 * m, by omega⟩ := Fin.ext hi
    simp only [hieq, ↓reduceIte]
    by_cases hpair : a.val % 2 = 0 ∧ b.val = a.val + 1
    · simp only [hpair, and_self, ↓reduceIte]
      let r0 : Fin m := ⟨a.val / 2, by omega⟩
      rw [finSum_single r0]
      · have h1 : (⟨2 * r0.val, by omega⟩ : Fin (2 * m + 1)) = a := Fin.ext (by dsimp [r0]; omega)
        have h2 : (⟨2 * r0.val + 1, by omega⟩ : Fin (2 * m + 1)) = b := Fin.ext (by dsimp [r0]; omega)
        have hba : b ≠ a := fun h => by have := congrArg Fin.val h; omega
        simp only [h1, h2, hba, ↓reduceIte, CommRing.one_mul, CommRing.zero_mul,
                   CommRing.sub_eq_add_neg, CommRing.neg_zero, CommRing.add_zero]
      · intro r hne
        have hne_val : r.val ≠ a.val / 2 := fun h => hne (Fin.ext h)
        have h1 : (⟨2 * r.val, by omega⟩ : Fin (2 * m + 1)) ≠ a := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        have h2 : (⟨2 * r.val + 1, by omega⟩ : Fin (2 * m + 1)) ≠ a := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        simp only [h1, h2, ↓reduceIte, CommRing.zero_mul, CommRing.sub_self]
    · simp only [hpair, ↓reduceIte]
      rw [finSum_congr m (g := fun _ => 0)]
      · exact finSum_zero m
      · intro r
        by_cases h1 : (⟨2 * r.val, by omega⟩ : Fin (2 * m + 1)) = a
        · have ha_even : a.val % 2 = 0 := by have := congrArg Fin.val h1; dsimp at this; omega
          have hb_ne : (⟨2 * r.val + 1, by omega⟩ : Fin (2 * m + 1)) ≠ b := by
            intro h; apply hpair
            exact ⟨ha_even, by have h1v := congrArg Fin.val h1; have h2v := congrArg Fin.val h; dsimp at h1v h2v; omega⟩
          have ha_ne2 : (⟨2 * r.val + 1, by omega⟩ : Fin (2 * m + 1)) ≠ a := by
            intro h; have h1v := congrArg Fin.val h1; have h2v := congrArg Fin.val h; dsimp at h1v h2v; omega
          simp only [h1, hb_ne, ha_ne2, ↓reduceIte, CommRing.mul_zero, CommRing.zero_mul, CommRing.sub_self]
        · by_cases h2 : (⟨2 * r.val + 1, by omega⟩ : Fin (2 * m + 1)) = a
          · have hb_ne : (⟨2 * r.val, by omega⟩ : Fin (2 * m + 1)) ≠ b := by
              intro h; have h1v := congrArg Fin.val h2; have h2v := congrArg Fin.val h; dsimp at h1v h2v; omega
            simp only [h1, h2, hb_ne, ↓reduceIte, CommRing.zero_mul, CommRing.mul_zero, CommRing.sub_self]
          · simp only [h1, h2, ↓reduceIte, CommRing.zero_mul, CommRing.sub_self]
  · have hine : i ≠ ⟨2 * m, by omega⟩ := fun h => hi (congrArg Fin.val h)
    by_cases hpair : a.val % 2 = 0 ∧ b.val = a.val + 1 <;> simp [hi, hine, hpair]

/-! ### Unimodularity: `dCETriv (2m - 1) η (basis m) = 0` for Every Alternating `η` -/

/-- A `k`-cochain `η` is strictly alternating if it vanishes on equal arguments and
    on a zero first argument. -/
structure IsAltN {R : Type u} [CommRing R] {L : Type v} (A : TextbookLieAlgebra R L)
    (k : Nat) (η : (Fin k → L) → R) : Prop where
  zero_first : ∀ (hk : 0 < k) (xs : Fin k → L), xs ⟨0, hk⟩ = A.zero → η xs = 0
  diag : ∀ (a b : Fin k) (xs : Fin k → L), a ≠ b → xs a = xs b → η xs = 0

/-- **Unimodularity Lemma (All `m ≥ 1`, All Commutative Rings `R`).**
    For every strictly alternating `2m`-cochain `η` on `h_{2m+1}(R)`,
    `(d^{2m}_CE η)(e_0, e_1, ..., e_{2m}) = 0`. -/
theorem heis_dCE_vol_zero (m : Nat) (hm : 1 ≤ m)
    (η : (Fin (2 * m) → HeisVec R m) → R)
    (halt : IsAltN (isTextbookLie R m) (2 * m) η) :
    dCETriv (isTextbookLie R m) (2 * m - 1)
      (fun xs => η (fun i => xs ⟨i.val, by omega⟩))
      (fun i => basis m ⟨i.val, by omega⟩) = 0 := by
  unfold dCETriv
  rw [finSum_congr (2 * m - 1 + 2) (g := fun _ => 0)]
  · exact finSum_zero _
  · intro i
    rw [finSum_congr (2 * m - 1 + 2) (g := fun _ => 0)]
    · exact finSum_zero _
    · intro j
      by_cases hij : i.val < j.val
      · simp only [hij, ↓reduceDIte]
        have hbr := bracket_basis_lt (R := R) m ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ hij
        change signPow (i.val + j.val) *
            η (fun k => consAt (bracket (basis m ⟨i.val, by omega⟩) (basis m ⟨j.val, by omega⟩))
              (removeAt ⟨j.val - 1, by omega⟩ (removeAt i (fun l => basis m ⟨l.val, by omega⟩)))
              ⟨k.val, by omega⟩) = 0
        rw [hbr]
        by_cases hpair : i.val % 2 = 0 ∧ j.val = i.val + 1
        · simp only [hpair, and_self, ↓reduceIte]
          have hzero : η (fun k => consAt (zGen m)
              (removeAt ⟨j.val - 1, by omega⟩ (removeAt i (fun l => basis m ⟨l.val, by omega⟩)))
              ⟨k.val, by omega⟩) = 0 := by
            apply halt.diag ⟨0, by omega⟩ ⟨2 * m - 1, by omega⟩
            · intro h; have := congrArg Fin.val h; dsimp at this; omega
            · simp only [consAt, ↓reduceDIte, show ¬ (2 * m - 1 = 0) by omega, removeAt]
              have hlt1 : ¬ (2 * m - 1 - 1 < j.val - 1) := by omega
              have hlt2 : ¬ (2 * m - 1 - 1 + 1 < i.val) := by omega
              simp only [hlt1, hlt2, ↓reduceDIte]
              unfold zGen
              congr 1; apply Fin.ext; dsimp; omega
          rw [show (⟨i.val + 1 - 1, by omega⟩ : Fin (2 * m - 1 + 1)) = ⟨j.val - 1, by omega⟩ from
              Fin.ext (by dsimp; omega)]
          rw [hzero, CommRing.mul_zero]
        · simp only [hpair, ↓reduceIte]
          have hzero : η (fun k => consAt (zero m)
              (removeAt ⟨j.val - 1, by omega⟩ (removeAt i (fun l => basis m ⟨l.val, by omega⟩)))
              ⟨k.val, by omega⟩) = 0 := by
            apply halt.zero_first (by omega)
            simp only [consAt, ↓reduceDIte]
            rfl
          rw [hzero, CommRing.mul_zero]
      · simp only [hij, ↓reduceDIte]

/-! ### Determinant Volume Form (`detMat`), Alternation, and `psiHeis m = α_m ⊗ z^*` -/

/-- Minor deleting row `i` and column `0`. -/
def minor0 {n : Nat} (i : Fin (n + 1)) (M : Fin (n + 1) → Fin (n + 1) → R) :
    Fin n → Fin n → R :=
  fun r c => M (if r.val < i.val then ⟨r.val, by omega⟩ else ⟨r.val + 1, by omega⟩)
               ⟨c.val + 1, by omega⟩

/-- Determinant of an `n × n` matrix over any commutative ring `R`, defined by
    Laplace expansion along column `0`. -/
def detMat : {n : Nat} → (Fin n → Fin n → R) → R
  | 0, _ => 1
  | n + 1, M =>
    finSum (n + 1) (fun i =>
      signPow i.val * (M i ⟨0, Nat.zero_lt_succ n⟩ * detMat (minor0 i M)))

theorem detMat_id (n : Nat) :
    detMat (R := R) (fun (i j : Fin n) => if i = j then (1 : R) else 0) = 1 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold detMat
    rw [finSum_single ⟨0, Nat.zero_lt_succ k⟩]
    · simp only [signPow_zero, ↓reduceIte, CommRing.one_mul]
      have hsub : minor0 ⟨0, Nat.zero_lt_succ k⟩
          (fun (i j : Fin (k + 1)) => if i = j then (1 : R) else 0) =
          (fun (r c : Fin k) => if r = c then (1 : R) else 0) := by
        funext r c
        unfold minor0
        have hnot : ¬ (r.val < 0) := Nat.not_lt_zero _
        simp only [hnot, ↓reduceIte]
        by_cases hrc : r = c
        · subst hrc; simp
        · have hne : (⟨r.val + 1, by omega⟩ : Fin (k + 1)) ≠ ⟨c.val + 1, by omega⟩ := by
            intro h; apply hrc; apply Fin.ext; have := congrArg Fin.val h; dsimp at this; omega
          simp [hrc, hne]
      rw [hsub, ih]
    · intro i hne
      simp only [hne, ↓reduceIte, CommRing.zero_mul, CommRing.mul_zero]

/-- Determinant vanishes if any row is identically zero. -/
theorem detMat_zero_row : ∀ {n : Nat} (M : Fin n → Fin n → R) (r0 : Fin n),
    (∀ j, M r0 j = 0) → detMat M = 0
  | 0, _, r0, _ => Fin.elim0 r0
  | k + 1, M, r0, hz => by
    unfold detMat
    rw [finSum_congr (k + 1) (g := fun _ => 0)]
    · exact finSum_zero (k + 1)
    · intro i
      by_cases hi : i = r0
      · subst hi; rw [hz _, CommRing.zero_mul, CommRing.mul_zero]
      · let r0' : Fin k := if hlt : r0.val < i.val then ⟨r0.val, by have := i.isLt; omega⟩ else ⟨r0.val - 1, by have := r0.isLt; omega⟩
        have hsub := detMat_zero_row (minor0 i M) r0' (fun c => by
          unfold minor0
          by_cases hlt : r0.val < i.val
          · have hlt' : r0'.val < i.val := by simp [r0', hlt]
            have heq : (⟨r0'.val, by omega⟩ : Fin (k + 1)) = r0 := Fin.ext (by simp [r0', hlt])
            simp only [hlt', ↓reduceIte, heq]; exact hz _
          · have hgt : i.val < r0.val := by
              have : r0.val ≠ i.val := fun h => hi (Fin.ext h.symm); omega
            have hlt' : ¬ (r0'.val < i.val) := by simp [r0', hlt]; omega
            have heq : (⟨r0'.val + 1, by omega⟩ : Fin (k + 1)) = r0 := Fin.ext (by dsimp [r0']; simp [hlt]; omega)
            simp only [hlt', ↓reduceIte, heq]; exact hz _)
        rw [hsub, CommRing.mul_zero, CommRing.mul_zero]

/-- Determinant vanishes if any column is identically zero. -/
theorem detMat_zero_col : ∀ {n : Nat} (M : Fin n → Fin n → R) (j0 : Fin n),
    (∀ i, M i j0 = 0) → detMat M = 0
  | 0, _, j0, _ => Fin.elim0 j0
  | k + 1, M, j0, hz => by
    unfold detMat
    rw [finSum_congr (k + 1) (g := fun _ => 0)]
    · exact finSum_zero (k + 1)
    · intro i
      by_cases hj : j0.val = 0
      · have hjeq : j0 = ⟨0, Nat.zero_lt_succ k⟩ := Fin.ext hj
        rw [← hjeq, hz i, CommRing.zero_mul, CommRing.mul_zero]
      · have hsub := detMat_zero_col (minor0 i M) ⟨j0.val - 1, by omega⟩ (fun r => by
          unfold minor0
          have : (⟨j0.val - 1 + 1, by omega⟩ : Fin (k + 1)) = j0 := Fin.ext (by dsimp; omega)
          rw [this]; exact hz _)
        rw [hsub, CommRing.mul_zero, CommRing.mul_zero]

/-- Swapping columns `0` and `1` negates `detMat` (over ANY commutative ring `R`). -/
theorem detMat_swap_01 {k : Nat} (M : Fin (k + 2) → Fin (k + 2) → R) :
    detMat (fun r c => M r (swapAt ⟨0, by omega⟩ ⟨1, by omega⟩ (fun x => x) c)) = -(detMat M) := by
  -- Expand both sides twice along columns `0` and `1` into double sums over `i ≠ j`!
  let M' : Fin (k + 2) → Fin (k + 2) → R :=
    fun r c => M r (swapAt ⟨0, by omega⟩ ⟨1, by omega⟩ (fun x => x) c)
  have hexp : ∀ (A : Fin (k + 2) → Fin (k + 2) → R),
      detMat A = finSum (k + 2) (fun i => finSum (k + 2) (fun j =>
        if h : i ≠ j then
          signPow (if j.val < i.val then i.val + j.val else i.val + j.val - 1) *
            (A i ⟨0, by omega⟩ * (A j ⟨1, by omega⟩ *
              detMat (minor0 (if hlt : j.val < i.val then ⟨j.val, by have := i.isLt; omega⟩ else ⟨j.val - 1, by have := j.isLt; omega⟩) (minor0 i A))))
        else 0)) := by
    intro A
    change finSum (k + 2) (fun i => signPow i.val * (A i ⟨0, by omega⟩ *
      finSum (k + 1) (fun j' => signPow j'.val * (minor0 i A j' ⟨0, by omega⟩ * detMat (minor0 j' (minor0 i A)))))) = _
    apply finSum_congr; intro i
    rw [← finSum_mul_left, ← finSum_mul_left]
    rw [finSum_skip i _ (by simp)]
    apply finSum_congr; intro j'
    let j : Fin (k + 2) := if j'.val < i.val then ⟨j'.val, by omega⟩ else ⟨j'.val + 1, by omega⟩
    have hij : i ≠ j := by
      intro h; have hv := congrArg Fin.val h
      by_cases hlt : j'.val < i.val <;> simp [j, hlt] at hv <;> omega
    change signPow i.val * (A i ⟨0, by omega⟩ *
        (signPow j'.val * (minor0 i A j' ⟨0, by omega⟩ * detMat (minor0 j' (minor0 i A))))) =
      if h : i ≠ j then _ else 0
    rw [dite_eq_left_of_eq_true (eq_true hij)]
    have hj_back : (if hlt : j.val < i.val then (⟨j.val, by have := i.isLt; omega⟩ : Fin (k + 1)) else ⟨j.val - 1, by have := j.isLt; omega⟩) = j' := by
      apply Fin.ext
      by_cases h1 : j'.val < i.val
      · have hlt' : j.val < i.val := by dsimp [j]; rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]; dsimp; omega
        rw [dite_eq_left_of_eq_true (eq_true hlt')]; dsimp [j]; rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]
      · have hnot : ¬ (j.val < i.val) := by dsimp [j]; rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]; dsimp; omega
        rw [dite_eq_right_of_eq_false (eq_false hnot)]; dsimp [j]; rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]
        exact Nat.add_sub_cancel _ 1
    have hA1 : minor0 i A j' ⟨0, by omega⟩ = A j ⟨1, by omega⟩ := by
      unfold minor0
      by_cases hlt : j'.val < i.val <;> simp [j, hlt]
    have hsgn : (signPow i.val : R) * signPow j'.val =
        signPow (if j.val < i.val then i.val + j.val else i.val + j.val - 1) := by
      rw [← signPow_add]
      congr 1
      by_cases hlt : j'.val < i.val <;> simp [j, hlt] <;> omega
    rw [hj_back, hA1]
    rw [← CommRing.mul_assoc (A i ⟨0, by omega⟩), CommRing.mul_comm (A i ⟨0, by omega⟩) (signPow j'.val),
        CommRing.mul_assoc (signPow j'.val), ← CommRing.mul_assoc (signPow i.val), hsgn]
  rw [hexp M', hexp M, ← finSum_neg, finSum_comm (k + 2) (k + 2)]
  apply finSum_congr; intro i
  rw [← finSum_neg]
  apply finSum_congr; intro j
  by_cases hij : i ≠ j
  · have hji : j ≠ i := fun h => hij h.symm
    rw [dite_eq_left_of_eq_true (eq_true hji), dite_eq_left_of_eq_true (eq_true hij)]
    have hM'0 : M' j ⟨0, by omega⟩ = M j ⟨1, by omega⟩ := by simp [M', swapAt]
    have hM'1 : M' i ⟨1, by omega⟩ = M i ⟨0, by omega⟩ := by simp [M', swapAt]
    have hmin : minor0 (if hlt : i.val < j.val then ⟨i.val, by have := j.isLt; omega⟩ else ⟨i.val - 1, by have := i.isLt; omega⟩) (minor0 j M') =
        minor0 (if hlt : j.val < i.val then ⟨j.val, by have := i.isLt; omega⟩ else ⟨j.val - 1, by have := j.isLt; omega⟩) (minor0 i M) := by
      funext r c
      unfold minor0 M' swapAt
      have hc0 : (⟨c.val + 1 + 1, by omega⟩ : Fin (k + 2)) ≠ ⟨0, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      have hc1 : (⟨c.val + 1 + 1, by omega⟩ : Fin (k + 2)) ≠ ⟨1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      simp only [hc0, hc1, ↓reduceIte]
      congr 1
      apply Fin.ext
      by_cases hlt : i.val < j.val
      · have hnot : ¬ (j.val < i.val) := by omega
        simp only [hlt, hnot, ↓reduceDIte]
        by_cases hr1 : r.val < i.val
        · have hr2 : r.val < j.val := by omega
          have hr3 : r.val < j.val - 1 := by omega
          simp [hr1, hr2, hr3]
        · by_cases hr3 : r.val < j.val - 1
          · have hr4 : r.val + 1 < j.val := by omega
            simp [hr1, hr3, hr4]
          · have hr4 : ¬ (r.val + 1 < j.val) := by omega
            have hr5 : ¬ (r.val + 1 < i.val) := by omega
            simp [hr1, hr3, hr4, hr5]
      · have hgt : j.val < i.val := by
          have : i.val ≠ j.val := fun h => hij (Fin.ext h); omega
        simp only [hlt, hgt, ↓reduceDIte]
        by_cases hr1 : r.val < j.val
        · have hr2 : r.val < i.val := by omega
          have hr3 : r.val < i.val - 1 := by omega
          simp [hr1, hr2, hr3]
        · by_cases hr3 : r.val < i.val - 1
          · have hr4 : r.val + 1 < i.val := by omega
            simp [hr1, hr3, hr4]
          · have hr4 : ¬ (r.val + 1 < i.val) := by omega
            have hr5 : ¬ (r.val + 1 < j.val) := by omega
            simp [hr1, hr3, hr4, hr5]
    have hsgn : (signPow (if i.val < j.val then j.val + i.val else j.val + i.val - 1) : R) =
        -(signPow (if j.val < i.val then i.val + j.val else i.val + j.val - 1)) := by
      by_cases hlt : i.val < j.val
      · have hnot : ¬ (j.val < i.val) := by omega
        have heq : j.val + i.val = (i.val + j.val - 1) + 1 := by omega
        simp only [hlt, hnot, ↓reduceIte, heq, signPow_succ]
      · have hgt : j.val < i.val := by
          have : i.val ≠ j.val := fun h => hij (Fin.ext h); omega
        have heq : i.val + j.val = (j.val + i.val - 1) + 1 := by omega
        simp only [hlt, hgt, ↓reduceIte, heq, signPow_succ, CommRing.neg_neg]
    rw [hM'0, hM'1, hmin, hsgn, CommRing.neg_mul]
    congr 1; congr 1
    rw [← CommRing.mul_assoc, CommRing.mul_comm (M j ⟨1, by omega⟩), CommRing.mul_assoc]
  · have hji : ¬ (j ≠ i) := fun h => hij h.symm
    simp only [hij, hji, ↓reduceDIte, CommRing.neg_zero]

/-- Equal columns `0` and `1` kill `detMat` in EVERY commutative ring (including `char = 2`!). -/
theorem detMat_eq_01 {k : Nat} (M : Fin (k + 2) → Fin (k + 2) → R)
    (heq : ∀ r, M r ⟨0, by omega⟩ = M r ⟨1, by omega⟩) :
    detMat M = 0 := by
  -- Use the double-expansion sum `∑_{i ≠ j} T(i, j)` where `T(j, i) = -T(i, j)`!
  -- Split into `∑_{i < j} (T(i, j) + T(j, i)) = 0`!
  let T : Fin (k + 2) → Fin (k + 2) → R := fun i j =>
    if h : i ≠ j then
      signPow (if j.val < i.val then i.val + j.val else i.val + j.val - 1) *
        (M i ⟨0, by omega⟩ * (M j ⟨1, by omega⟩ *
          detMat (minor0 (if hlt : j.val < i.val then ⟨j.val, by have := i.isLt; omega⟩ else ⟨j.val - 1, by have := j.isLt; omega⟩) (minor0 i M))))
    else 0
  have hT_anti : ∀ i j, T j i = -(T i j) := by
    intro i j
    by_cases hij : i ≠ j
    · have hji : j ≠ i := fun h => hij h.symm
      dsimp only [T]
      rw [dite_eq_left_of_eq_true (eq_true hji), dite_eq_left_of_eq_true (eq_true hij)]
      have hmin : minor0 (if hlt : i.val < j.val then ⟨i.val, by have := j.isLt; omega⟩ else ⟨i.val - 1, by have := i.isLt; omega⟩) (minor0 j M) =
          minor0 (if hlt : j.val < i.val then ⟨j.val, by have := i.isLt; omega⟩ else ⟨j.val - 1, by have := j.isLt; omega⟩) (minor0 i M) := by
        funext r c
        unfold minor0
        congr 1; apply Fin.ext
        by_cases hlt : i.val < j.val
        · have hnot : ¬ (j.val < i.val) := by omega
          simp only [hlt, hnot, ↓reduceDIte]
          by_cases hr1 : r.val < i.val
          · have hr2 : r.val < j.val := by omega
            have hr3 : r.val < j.val - 1 := by omega
            simp [hr1, hr2, hr3]
          · by_cases hr3 : r.val < j.val - 1
            · have hr4 : r.val + 1 < j.val := by omega
              simp [hr1, hr3, hr4]
            · have hr4 : ¬ (r.val + 1 < j.val) := by omega
              have hr5 : ¬ (r.val + 1 < i.val) := by omega
              simp [hr1, hr3, hr4, hr5]
        · have hgt : j.val < i.val := by
            have : i.val ≠ j.val := fun h => hij (Fin.ext h); omega
          simp only [hlt, hgt, ↓reduceDIte]
          by_cases hr1 : r.val < j.val
          · have hr2 : r.val < i.val := by omega
            have hr3 : r.val < i.val - 1 := by omega
            simp [hr1, hr2, hr3]
          · by_cases hr3 : r.val < i.val - 1
            · have hr4 : r.val + 1 < i.val := by omega
              simp [hr1, hr3, hr4]
            · have hr4 : ¬ (r.val + 1 < i.val) := by omega
              have hr5 : ¬ (r.val + 1 < j.val) := by omega
              simp [hr1, hr3, hr4, hr5]
      have hsgn : (signPow (if i.val < j.val then j.val + i.val else j.val + i.val - 1) : R) =
          -(signPow (if j.val < i.val then i.val + j.val else i.val + j.val - 1)) := by
        by_cases hlt : i.val < j.val
        · have hnot : ¬ (j.val < i.val) := by omega
          have heq' : j.val + i.val = (i.val + j.val - 1) + 1 := by omega
          simp only [hlt, hnot, ↓reduceIte, heq', signPow_succ]
        · have hgt : j.val < i.val := by
            have : i.val ≠ j.val := fun h => hij (Fin.ext h); omega
          have heq' : i.val + j.val = (j.val + i.val - 1) + 1 := by omega
          simp only [hlt, hgt, ↓reduceIte, heq', signPow_succ, CommRing.neg_neg]
      rw [hmin, hsgn, heq j, ← heq i, CommRing.neg_mul]
      congr 1; congr 1
      rw [← CommRing.mul_assoc, CommRing.mul_comm (M j ⟨1, by omega⟩), CommRing.mul_assoc]
    · have hji : ¬ (j ≠ i) := fun h => hij h.symm
      dsimp only [T]
      simp only [hij, hji, ↓reduceDIte, CommRing.neg_zero]
  have hdet : detMat M = finSum (k + 2) (fun i => finSum (k + 2) (fun j => T i j)) := by
    change finSum (k + 2) (fun i => signPow i.val * (M i ⟨0, by omega⟩ *
      finSum (k + 1) (fun j' => signPow j'.val * (minor0 i M j' ⟨0, by omega⟩ * detMat (minor0 j' (minor0 i M)))))) = _
    apply finSum_congr; intro i
    rw [← finSum_mul_left, ← finSum_mul_left]
    have hdiag : T i i = 0 := by simp [T]
    rw [finSum_skip i (fun j => T i j) hdiag]
    apply finSum_congr; intro j'
    let j : Fin (k + 2) := if j'.val < i.val then ⟨j'.val, by omega⟩ else ⟨j'.val + 1, by omega⟩
    have hij : i ≠ j := by
      intro h; have hv := congrArg Fin.val h
      by_cases hlt : j'.val < i.val <;> simp [j, hlt] at hv <;> omega
    change signPow i.val * (M i ⟨0, by omega⟩ *
        (signPow j'.val * (minor0 i M j' ⟨0, by omega⟩ * detMat (minor0 j' (minor0 i M))))) = T i j
    dsimp only [T]
    rw [dite_eq_left_of_eq_true (eq_true hij)]
    have hj_back : (if hlt : j.val < i.val then (⟨j.val, by have := i.isLt; omega⟩ : Fin (k + 1)) else ⟨j.val - 1, by have := j.isLt; omega⟩) = j' := by
      apply Fin.ext
      by_cases h1 : j'.val < i.val
      · have hlt' : j.val < i.val := by dsimp [j]; rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]; dsimp; omega
        rw [dite_eq_left_of_eq_true (eq_true hlt')]; dsimp [j]; rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]
      · have hnot : ¬ (j.val < i.val) := by dsimp [j]; rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]; dsimp; omega
        rw [dite_eq_right_of_eq_false (eq_false hnot)]; dsimp [j]; rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]
        exact Nat.add_sub_cancel _ 1
    have hM1 : minor0 i M j' ⟨0, by omega⟩ = M j ⟨1, by omega⟩ := by
      unfold minor0
      by_cases hlt : j'.val < i.val <;> simp [j, hlt]
    have hsgn : (signPow i.val : R) * signPow j'.val =
        signPow (if j.val < i.val then i.val + j.val else i.val + j.val - 1) := by
      rw [← signPow_add]
      congr 1
      by_cases hlt : j'.val < i.val <;> simp [j, hlt] <;> omega
    rw [hj_back, hM1]
    rw [← CommRing.mul_assoc (M i ⟨0, by omega⟩), CommRing.mul_comm (M i ⟨0, by omega⟩) (signPow j'.val),
        CommRing.mul_assoc (signPow j'.val), ← CommRing.mul_assoc (signPow i.val), hsgn]
  rw [hdet]
  have hsplit : ∀ i j, T i j =
      (if i.val < j.val then T i j else 0) + (if j.val < i.val then T i j else 0) := by
    intro i j
    by_cases h1 : i.val < j.val
    · have h2 : ¬ (j.val < i.val) := by omega
      simp [h1, h2, CommRing.add_zero]
    · by_cases h2 : j.val < i.val
      · simp [h1, h2, CommRing.zero_add]
      · have heq' : i = j := Fin.ext (by omega)
        subst heq'; simp [h1, T, CommRing.zero_add]
  have h1 : finSum (k + 2) (fun i => finSum (k + 2) (fun j => T i j)) =
      finSum (k + 2) (fun i => finSum (k + 2) (fun j => if i.val < j.val then T i j else 0)) +
      finSum (k + 2) (fun i => finSum (k + 2) (fun j => if j.val < i.val then T i j else 0)) := by
    rw [← finSum_add]
    apply finSum_congr; intro i
    rw [← finSum_add]
    apply finSum_congr; intro j
    exact hsplit i j
  rw [h1, finSum_comm (k + 2) (k + 2) (fun i j => if j.val < i.val then T i j else 0)]
  have hneg_sum : finSum (k + 2) (fun j => finSum (k + 2) (fun i => if j.val < i.val then T i j else 0)) =
      -(finSum (k + 2) (fun i => finSum (k + 2) (fun j => if i.val < j.val then T i j else 0))) := by
    rw [← finSum_neg]
    apply finSum_congr; intro i
    rw [← finSum_neg]
    apply finSum_congr; intro j
    by_cases hlt : i.val < j.val
    · simp only [hlt, ↓reduceIte]; exact hT_anti i j
    · simp only [hlt, ↓reduceIte, CommRing.neg_zero]
  rw [hneg_sum, CommRing.add_neg_cancel]

/-- Swapping adjacent columns `c` and `c + 1` negates `detMat`. -/
theorem detMat_swap_adj : ∀ {n : Nat} (M : Fin n → Fin n → R) (c : Nat) (hc : c + 1 < n),
    detMat (fun r j => M r (swapAt ⟨c, by omega⟩ ⟨c + 1, hc⟩ (fun x => x) j)) = -(detMat M)
  | 0, _, _, hc => by omega
  | 1, _, _, hc => by omega
  | k + 2, M, 0, _ => detMat_swap_01 M
  | k + 2, M, c + 1, hc => by
    unfold detMat
    rw [← finSum_neg]
    apply finSum_congr; intro i
    dsimp only
    have h0 : swapAt ⟨c + 1, by omega⟩ ⟨c + 1 + 1, hc⟩ (fun x => x) ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
      simp [swapAt]
    have hmin : minor0 i (fun r j => M r (swapAt ⟨c + 1, by omega⟩ ⟨c + 1 + 1, hc⟩ (fun x => x) j)) =
        (fun r j => minor0 i M r (swapAt ⟨c, by omega⟩ ⟨c + 1, by omega⟩ (fun x => x) j)) := by
      funext r j
      unfold minor0 swapAt
      by_cases hj1 : j = ⟨c, by omega⟩
      · subst hj1
        have h1 : (⟨c + 1, by omega⟩ : Fin (k + 2)) = ⟨c + 1, by omega⟩ := rfl
        simp [h1]
      · by_cases hj2 : j = ⟨c + 1, by omega⟩
        · subst hj2
          have h1 : (⟨c + 1 + 1, by omega⟩ : Fin (k + 2)) ≠ ⟨c + 1, by omega⟩ := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          simp [h1]
        · have h1 : (⟨j.val + 1, by omega⟩ : Fin (k + 2)) ≠ ⟨c + 1, by omega⟩ := by
            intro h; apply hj1; apply Fin.ext; have := congrArg Fin.val h; dsimp at this ⊢; omega
          have h2 : (⟨j.val + 1, by omega⟩ : Fin (k + 2)) ≠ ⟨c + 1 + 1, hc⟩ := by
            intro h; apply hj2; apply Fin.ext; have := congrArg Fin.val h; dsimp at this ⊢; omega
          simp [hj1, hj2, h1, h2]
    rw [h0, hmin, detMat_swap_adj (minor0 i M) c (by omega), CommRing.mul_neg, CommRing.mul_neg]

/-- Moving column `col` to position `0` (preserving relative order of other columns)
    multiplies `detMat` by `signPow col.val`. -/
theorem detMat_move_col_to_0 : ∀ {n : Nat} (col : Fin (n + 1)) (M : Fin (n + 1) → Fin (n + 1) → R),
    detMat (fun r c => M r (consAt col (removeAt col (fun x => x)) c)) =
    signPow col.val * detMat M := by
  intro n ⟨cv, hcv⟩
  induction cv with
  | zero =>
    intro M
    have heq : (fun r c => M r (consAt ⟨0, hcv⟩ (removeAt ⟨0, hcv⟩ (fun x => x)) c)) = M := by
      funext r ⟨c, hc⟩
      unfold consAt removeAt
      match c with
      | 0 => simp
      | c' + 1 =>
        have hnot : ¬ (c' < 0) := Nat.not_lt_zero _
        simp [hnot]
    rw [heq, signPow_zero, CommRing.one_mul]
  | succ k ih =>
    intro M
    let Msw : Fin (n + 1) → Fin (n + 1) → R :=
      fun r j => M r (swapAt ⟨k, by omega⟩ ⟨k + 1, hcv⟩ (fun x => x) j)
    have hmatch : (fun r c => M r (consAt ⟨k + 1, hcv⟩ (removeAt ⟨k + 1, hcv⟩ (fun x => x)) c)) =
        (fun r c => Msw r (consAt ⟨k, by omega⟩ (removeAt ⟨k, by omega⟩ (fun x => x)) c)) := by
      funext r c
      unfold Msw consAt removeAt swapAt
      by_cases hc0 : c.val = 0
      · simp [hc0]
      · simp only [hc0, ↓reduceDIte]
        by_cases hlt1 : c.val - 1 < k
        · have hlt2 : c.val - 1 < k + 1 := by omega
          have hne1 : (⟨c.val - 1, by omega⟩ : Fin (n + 1)) ≠ ⟨k, by omega⟩ := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          have hne2 : (⟨c.val - 1, by omega⟩ : Fin (n + 1)) ≠ ⟨k + 1, hcv⟩ := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          simp [hlt1, hlt2, hne1, hne2]
        · by_cases heq : c.val - 1 = k
          · have hlt2 : c.val - 1 < k + 1 := by omega
            have heq2 : (⟨c.val - 1 + 1, by omega⟩ : Fin (n + 1)) = ⟨k + 1, hcv⟩ := Fin.ext (by dsimp; omega)
            have heq3 : (⟨c.val - 1, by omega⟩ : Fin (n + 1)) = ⟨k, by omega⟩ := Fin.ext (by dsimp; omega)
            simp [hlt1, hlt2, heq2, heq3]
          · have hlt2 : ¬ (c.val - 1 < k + 1) := by omega
            have hne1 : (⟨c.val - 1 + 1, by omega⟩ : Fin (n + 1)) ≠ ⟨k, by omega⟩ := by
              intro h; have := congrArg Fin.val h; dsimp at this; omega
            have hne2 : (⟨c.val - 1 + 1, by omega⟩ : Fin (n + 1)) ≠ ⟨k + 1, hcv⟩ := by
              intro h; have := congrArg Fin.val h; dsimp at this; omega
            simp [hlt1, hlt2, hne1, hne2]
    rw [hmatch, ih (by omega) Msw, detMat_swap_adj M k hcv, CommRing.mul_neg, signPow_succ,
        CommRing.neg_mul]

/-- Equal columns `c₁ ≠ c₂` kill `detMat` in EVERY commutative ring `R`! -/
theorem detMat_eq_cols {n : Nat} (M : Fin n → Fin n → R) (c₁ c₂ : Fin n)
    (hne : c₁ ≠ c₂) (heq : ∀ r, M r c₁ = M r c₂) : detMat M = 0 := by
  match n with
  | 0 => exact Fin.elim0 c₁
  | 1 => exfalso; apply hne; apply Fin.ext; omega
  | k + 2 =>
    -- Move `c₁` to col `0`, then move `c₂'` to col `1` (inside minor0!), wait: even simpler,
    -- move `c₁` to col `0` (`M₁`), then move `c₂'` to col `0` (`M₂`) -> Wait: moving `c₂'` to col `1`!
    -- Actually, move `c₁` to col `0`, obtaining `M₁` with col `0` = `M · c₁` and col `j₂` (`j₂ ≥ 1`) = `M · c₂`.
    -- Then move col `j₂` in `M₁` left to col `1` using `detMat_swap_adj`!
    let M₁ : Fin (k + 2) → Fin (k + 2) → R :=
      fun r c => M r (consAt c₁ (removeAt c₁ (fun x => x)) c)
    have hM₁ : detMat M₁ = signPow c₁.val * detMat M := detMat_move_col_to_0 c₁ M
    -- Find index `j₂ ≥ 1` where `c₂` landed in `M₁`
    have hcol_eq_0 : ∀ (j : Nat) (hj : j + 1 < k + 2) (A : Fin (k + 2) → Fin (k + 2) → R),
        (∀ r, A r ⟨0, by omega⟩ = A r ⟨j + 1, hj⟩) → detMat A = 0 := by
      intro j
      induction j with
      | zero => intro _ A hA; exact detMat_eq_01 A hA
      | succ t iht =>
        intro hj A hA
        let Asw : Fin (k + 2) → Fin (k + 2) → R :=
          fun r c => A r (swapAt ⟨t + 1, by omega⟩ ⟨t + 2, hj⟩ (fun x => x) c)
        have h0 : detMat Asw = 0 := by
          apply iht (by omega) Asw
          intro r
          have hc0 : swapAt ⟨t + 1, by omega⟩ ⟨t + 2, hj⟩ (fun x => x) ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
            simp [swapAt]
          have hc1 : swapAt ⟨t + 1, by omega⟩ ⟨t + 2, hj⟩ (fun x => x) ⟨t + 1, by omega⟩ = ⟨t + 2, hj⟩ := by
            simp [swapAt]
          simp only [Asw, hc0, hc1]
          exact hA r
        have hsw := detMat_swap_adj A (t + 1) hj
        change detMat Asw = -(detMat A) at hsw
        rw [h0] at hsw
        have := congrArg (fun x => -x) hsw
        rw [CommRing.neg_zero, CommRing.neg_neg] at this
        exact this.symm
    let jval : Nat := if c₂.val < c₁.val then c₂.val else c₂.val - 1
    have hjlt : jval + 1 < k + 2 := by
      have : c₁.val ≠ c₂.val := fun h => hne (Fin.ext h)
      by_cases hlt : c₂.val < c₁.val <;> simp [jval, hlt] <;> omega
    have hM₁_zero : detMat M₁ = 0 := by
      apply hcol_eq_0 jval hjlt M₁
      intro r
      unfold M₁ consAt removeAt
      simp only [↓reduceDIte, show ¬ (jval + 1 = 0) by omega, Nat.add_sub_cancel]
      by_cases hlt : c₂.val < c₁.val
      · have hj1 : jval < c₁.val := by simp [jval, hlt]
        have hj2 : (⟨jval, by omega⟩ : Fin (k + 2)) = c₂ := Fin.ext (by simp [jval, hlt])
        simp only [hj1, ↓reduceDIte, hj2]
        exact heq r
      · have hgt : c₁.val < c₂.val := by
          have : c₁.val ≠ c₂.val := fun h => hne (Fin.ext h); omega
        have hj1 : ¬ (jval < c₁.val) := by simp [jval, hlt]; omega
        have hj2 : (⟨jval + 1, by omega⟩ : Fin (k + 2)) = c₂ := Fin.ext (by simp [jval, hlt]; omega)
        simp only [hj1, ↓reduceDIte, hj2]
        exact heq r
    have hm := congrArg (fun x => signPow c₁.val * x) hM₁
    rw [hM₁_zero, CommRing.mul_zero, ← CommRing.mul_assoc, signPow_mul_self, CommRing.one_mul] at hm
    exact hm.symm

/-- **Cofactor Collapse Lemma**: If column `col` of `M` is the unit vector `e_{row}`
    (i.e. `M r col = if r = row then 1 else 0`), then
        `detMat M = signPow (row.val + col.val) * detMat (delete row, delete col)`. -/
theorem detMat_unit_col {n : Nat} (row col : Fin (n + 1)) (M : Fin (n + 1) → Fin (n + 1) → R)
    (hcol : ∀ r, M r col = if r = row then 1 else 0) :
    detMat M = signPow (row.val + col.val) *
      detMat (fun (r c : Fin n) =>
        M (if r.val < row.val then ⟨r.val, by omega⟩ else ⟨r.val + 1, by omega⟩)
          (if c.val < col.val then ⟨c.val, by omega⟩ else ⟨c.val + 1, by omega⟩)) := by
  let M0 : Fin (n + 1) → Fin (n + 1) → R :=
    fun r c => M r (consAt col (removeAt col (fun x => x)) c)
  have hmove := detMat_move_col_to_0 col M
  change detMat M0 = signPow col.val * detMat M at hmove
  have hdet0 : detMat M0 = signPow row.val *
      detMat (fun (r c : Fin n) =>
        M (if r.val < row.val then ⟨r.val, by omega⟩ else ⟨r.val + 1, by omega⟩)
          (if c.val < col.val then ⟨c.val, by omega⟩ else ⟨c.val + 1, by omega⟩)) := by
    change finSum (n + 1) (fun i => signPow i.val * (M0 i ⟨0, Nat.zero_lt_succ n⟩ * detMat (minor0 i M0))) = _
    rw [finSum_single row]
    · have h0 : M0 row ⟨0, Nat.zero_lt_succ n⟩ = 1 := by
        simp [M0, consAt, hcol]
      rw [h0, CommRing.one_mul]
      congr 1
    · intro i hne
      have h0 : M0 i ⟨0, Nat.zero_lt_succ n⟩ = 0 := by
        simp [M0, consAt, hcol, hne]
      rw [h0, CommRing.zero_mul, CommRing.mul_zero]
  rw [hdet0] at hmove
  have hmul := congrArg (fun x => signPow col.val * x) hmove
  rw [← CommRing.mul_assoc (signPow col.val) (signPow col.val), signPow_mul_self,
      CommRing.one_mul, ← CommRing.mul_assoc, CommRing.mul_comm (signPow col.val),
      ← signPow_add] at hmul
  exact hmul.symm

/-- Row selector skipping the symplectic pair `(2r, 2r+1)` in `Fin (2m + 1)`. -/
def skipPair (m : Nat) (r : Fin m) (i : Fin (2 * m - 1)) : Fin (2 * m + 1) :=
  if i.val < 2 * r.val then ⟨i.val, by omega⟩ else ⟨i.val + 2, by omega⟩

/-- The `(2m)`-cochain `psiHeis m = α_m ⊗ z^*` on `h_{2m+1}(R)`. -/
def psiHeis (m : Nat) (hm : 1 ≤ m) (xs : Fin (2 * m) → HeisVec R m) : R :=
  (finSum m (fun r =>
    detMat (fun (row col : Fin (2 * m - 1)) =>
      xs ⟨col.val, by omega⟩ (skipPair m r row)))) *
  (xs ⟨2 * m - 1, by omega⟩ ⟨2 * m, by omega⟩)

/-- Helper: `detMat` is linear (additive + homogeneous) in every column `j`. -/
theorem detMat_add_col : ∀ {n : Nat} (j : Fin n) (M₁ M₂ : Fin n → Fin n → R),
    detMat (fun r c => if c = j then M₁ r j + M₂ r j else M₁ r c) =
    detMat M₁ + detMat (fun r c => if c = j then M₂ r j else M₁ r c)
  | 0, j, _, _ => Fin.elim0 j
  | k + 1, j, M₁, M₂ => by
    unfold detMat
    rw [← finSum_add]
    apply finSum_congr; intro i
    by_cases hj : j.val = 0
    · have hjeq : j = ⟨0, Nat.zero_lt_succ k⟩ := Fin.ext hj
      have hmin1 : minor0 i (fun r c => if c = j then M₁ r j + M₂ r j else M₁ r c) = minor0 i M₁ := by
        funext r c; unfold minor0
        have hc : (⟨c.val + 1, by omega⟩ : Fin (k + 1)) ≠ j := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        simp [hc]
      have hmin2 : minor0 i (fun r c => if c = j then M₂ r j else M₁ r c) = minor0 i M₁ := by
        funext r c; unfold minor0
        have hc : (⟨c.val + 1, by omega⟩ : Fin (k + 1)) ≠ j := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        simp [hc]
      rw [hmin1, hmin2, ← hjeq]
      simp only [↓reduceIte, CommRing.right_distrib, CommRing.left_distrib]
    · have h0ne : (⟨0, Nat.zero_lt_succ k⟩ : Fin (k + 1)) ≠ j := by
        intro h; apply hj; exact (congrArg Fin.val h).symm
      simp only [h0ne, ↓reduceIte]
      have hmin1 : minor0 i (fun r c => if c = j then M₁ r j + M₂ r j else M₁ r c) =
          (fun r c => if c = ⟨j.val - 1, by omega⟩
            then minor0 i M₁ r ⟨j.val - 1, by omega⟩ + minor0 i M₂ r ⟨j.val - 1, by omega⟩
            else minor0 i M₁ r c) := by
        funext r c; unfold minor0
        have hiff : (⟨c.val + 1, by omega⟩ : Fin (k + 1)) = j ↔ c = ⟨j.val - 1, by omega⟩ := by
          constructor <;> intro h <;> apply Fin.ext <;> have := congrArg Fin.val h <;> dsimp at this ⊢ <;> omega
        by_cases hc : c = ⟨j.val - 1, by omega⟩
        · have hc' : (⟨c.val + 1, by omega⟩ : Fin (k + 1)) = j := hiff.mpr hc
          have hj' : (⟨j.val - 1 + 1, by omega⟩ : Fin (k + 1)) = j := Fin.ext (by dsimp; omega)
          simp [hc, hj']
        · have hc' : (⟨c.val + 1, by omega⟩ : Fin (k + 1)) ≠ j := fun h => hc (hiff.mp h)
          simp [hc, hc']
      have hmin2 : minor0 i (fun r c => if c = j then M₂ r j else M₁ r c) =
          (fun r c => if c = ⟨j.val - 1, by omega⟩
            then minor0 i M₂ r ⟨j.val - 1, by omega⟩
            else minor0 i M₁ r c) := by
        funext r c; unfold minor0
        have hiff : (⟨c.val + 1, by omega⟩ : Fin (k + 1)) = j ↔ c = ⟨j.val - 1, by omega⟩ := by
          constructor <;> intro h <;> apply Fin.ext <;> have := congrArg Fin.val h <;> dsimp at this ⊢ <;> omega
        by_cases hc : c = ⟨j.val - 1, by omega⟩
        · have hc' : (⟨c.val + 1, by omega⟩ : Fin (k + 1)) = j := hiff.mpr hc
          have hj' : (⟨j.val - 1 + 1, by omega⟩ : Fin (k + 1)) = j := Fin.ext (by dsimp; omega)
          simp [hc, hj']
        · have hc' : (⟨c.val + 1, by omega⟩ : Fin (k + 1)) ≠ j := fun h => hc (hiff.mp h)
          simp [hc, hc']
      rw [hmin1, hmin2, detMat_add_col ⟨j.val - 1, by omega⟩ (minor0 i M₁) (minor0 i M₂),
          CommRing.left_distrib, CommRing.left_distrib]

theorem detMat_smul_col : ∀ {n : Nat} (j : Fin n) (s : R) (M : Fin n → Fin n → R),
    detMat (fun r c => if c = j then s * M r j else M r c) = s * detMat M
  | 0, j, _, _ => Fin.elim0 j
  | k + 1, j, s, M => by
    unfold detMat
    rw [← finSum_mul_left]
    apply finSum_congr; intro i
    by_cases hj : j.val = 0
    · have hjeq : j = ⟨0, Nat.zero_lt_succ k⟩ := Fin.ext hj
      have hmin : minor0 i (fun r c => if c = j then s * M r j else M r c) = minor0 i M := by
        funext r c; unfold minor0
        have hc : (⟨c.val + 1, by omega⟩ : Fin (k + 1)) ≠ j := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        simp [hc]
      rw [hmin, ← hjeq]
      simp only [↓reduceIte]
      rw [← CommRing.mul_assoc (signPow i.val), CommRing.mul_comm (signPow i.val) (s * _),
          CommRing.mul_assoc s, CommRing.mul_comm (M i j), CommRing.mul_assoc s,
          CommRing.mul_assoc (signPow i.val)]
    · have h0ne : (⟨0, Nat.zero_lt_succ k⟩ : Fin (k + 1)) ≠ j := by
        intro h; apply hj; exact (congrArg Fin.val h).symm
      simp only [h0ne, ↓reduceIte]
      have hmin : minor0 i (fun r c => if c = j then s * M r j else M r c) =
          (fun r c => if c = ⟨j.val - 1, by omega⟩ then s * minor0 i M r ⟨j.val - 1, by omega⟩
                      else minor0 i M r c) := by
        funext r c; unfold minor0
        have hiff : (⟨c.val + 1, by omega⟩ : Fin (k + 1)) = j ↔ c = ⟨j.val - 1, by omega⟩ := by
          constructor <;> intro h <;> apply Fin.ext <;> have := congrArg Fin.val h <;> dsimp at this ⊢ <;> omega
        by_cases hc : c = ⟨j.val - 1, by omega⟩
        · have hc' : (⟨c.val + 1, by omega⟩ : Fin (k + 1)) = j := hiff.mpr hc
          have hj' : (⟨j.val - 1 + 1, by omega⟩ : Fin (k + 1)) = j := Fin.ext (by dsimp; omega)
          simp [hc, hj']
        · have hc' : (⟨c.val + 1, by omega⟩ : Fin (k + 1)) ≠ j := fun h => hc (hiff.mp h)
          simp [hc, hc']
      rw [hmin, detMat_smul_col ⟨j.val - 1, by omega⟩ s (minor0 i M)]
      rw [← CommRing.mul_assoc (M i _), CommRing.mul_comm (M i _) s, CommRing.mul_assoc s,
          ← CommRing.mul_assoc (signPow i.val), CommRing.mul_comm (signPow i.val) s,
          CommRing.mul_assoc s]

theorem detMat_cast {a b : Nat} (h : a = b) (M : Fin a → Fin a → R) :
    detMat M = detMat (fun r c : Fin b => M ⟨r.val, by omega⟩ ⟨c.val, by omega⟩) := by
  subst h; rfl

/-- Standard-basis volume evaluation (Theorem 2B core, ALL `m ≥ 1`, ALL rings `R`
    with `CommRing.ofNat (m + 1) = 0`):
        `(d^{2m}_Leib (psiHeis m))(e_0, e_1, ..., e_{2m}) = 1`. -/
theorem heis_dLeib_psi_std (m : Nat) (hm : 1 ≤ m)
    (hchar : (CommRing.ofNat (m + 1) : R) = 0) :
    dLeibTriv (isTextbookLie R m) (2 * m) (psiHeis m hm) (basis m) = 1 := by
  unfold dLeibTriv
  have hinner : ∀ i : Fin (2 * m + 1),
      finSum (2 * m + 1) (fun j =>
        if h : i.val < j.val then
          signPow (i.val + 1) *
            psiHeis m hm (replaceAt ⟨j.val - 1, by omega⟩
              (bracket (basis m i) (basis m j)) (removeAt i (basis m)))
        else 0) =
      if i.val % 2 = 0 ∧ i.val < 2 * m then (-1 : R) else 0 := by
    intro i
    by_cases heven : i.val % 2 = 0 ∧ i.val < 2 * m
    · simp only [heven, and_self, ↓reduceIte]
      let j0 : Fin (2 * m + 1) := ⟨i.val + 1, by omega⟩
      rw [finSum_single j0]
      · have hij0 : i.val < j0.val := by simp [j0]
        have hpair : i.val % 2 = 0 ∧ j0.val = i.val + 1 := ⟨heven.1, rfl⟩
        rw [dite_eq_left_of_eq_true (eq_true hij0), bracket_basis_lt (R := R) m i j0 hij0,
            ite_eq_left_of_eq_true _ _ (eq_true hpair)]
        have hsgn : (signPow (i.val + 1) : R) = -1 := by
          have : i.val = 2 * (i.val / 2) := by omega
          rw [this, signPow_succ, signPow_even]
        rw [hsgn]
        unfold psiHeis
        have hlast : replaceAt ⟨j0.val - 1, by omega⟩ (zGen (R := R) m) (removeAt i (basis m))
            ⟨2 * m - 1, by omega⟩ ⟨2 * m, by omega⟩ = 1 := by
          have hne : (⟨2 * m - 1, by omega⟩ : Fin (2 * m)) ≠ ⟨j0.val - 1, by omega⟩ := by
            intro h; have := congrArg Fin.val h; dsimp [j0] at this; omega
          simp only [replaceAt, hne, ↓reduceIte, removeAt]
          have hnot : ¬ (2 * m - 1 < i.val) := by omega
          simp only [hnot, ↓reduceDIte, basis]
          have heq : (⟨2 * m - 1 + 1, by omega⟩ : Fin (2 * m + 1)) = ⟨2 * m, by omega⟩ := Fin.ext (by dsimp; omega)
          simp [heq]
        rw [hlast, CommRing.mul_one]
        let r0 : Fin m := ⟨i.val / 2, by omega⟩
        rw [finSum_single r0]
        · have hdet1 : detMat (R := R) (fun (row col : Fin (2 * m - 1)) =>
              replaceAt ⟨j0.val - 1, by omega⟩ (zGen m) (removeAt i (basis m))
                ⟨col.val, by omega⟩ (skipPair m r0 row)) = 1 := by
            rw [detMat_cast (show 2 * m - 1 = (2 * m - 2) + 1 by omega)]
            let n : Nat := 2 * m - 2
            have hcol_i : ∀ r : Fin (n + 1),
                replaceAt ⟨j0.val - 1, by omega⟩ (zGen (R := R) m) (removeAt i (basis m))
                  ⟨i.val, by omega⟩ (skipPair m r0 ⟨r.val, by omega⟩) =
                if r = ⟨n, by omega⟩ then 1 else 0 := by
              intro r
              have heq_j : (⟨i.val, by omega⟩ : Fin (2 * m)) = ⟨j0.val - 1, by omega⟩ :=
                Fin.ext (by dsimp [j0])
              simp only [replaceAt, heq_j, ↓reduceIte, zGen, basis, skipPair]
              by_cases hrn : r = ⟨n, by omega⟩
              · subst hrn
                have hnot : ¬ (n < 2 * r0.val) := by dsimp [n, r0]; omega
                have heq2m : (⟨n + 2, by omega⟩ : Fin (2 * m + 1)) = ⟨2 * m, by omega⟩ := Fin.ext (by dsimp [n]; omega)
                simp [hnot, heq2m]
              · have hrlt : r.val < n := by
                  have : r.val ≠ n := fun h => hrn (Fin.ext h); have := r.isLt; omega
                by_cases hlt : r.val < 2 * r0.val
                · have hne : (⟨r.val, by omega⟩ : Fin (2 * m + 1)) ≠ ⟨2 * m, by omega⟩ := by
                    intro h; have := congrArg Fin.val h; dsimp at this; omega
                  simp [hrn, hlt, hne]
                · have hne : (⟨r.val + 2, by omega⟩ : Fin (2 * m + 1)) ≠ ⟨2 * m, by omega⟩ := by
                    intro h; have := congrArg Fin.val h; dsimp at this; omega
                  simp [hrn, hlt, hne]
            have hunit := detMat_unit_col (R := R) ⟨n, by omega⟩ ⟨i.val, by omega⟩
              (fun r c => replaceAt ⟨j0.val - 1, by omega⟩ (zGen m) (removeAt i (basis m))
                ⟨c.val, by omega⟩ (skipPair m r0 ⟨r.val, by omega⟩)) hcol_i
            have his_id : (fun (r c : Fin n) =>
                replaceAt ⟨j0.val - 1, by omega⟩ (zGen (R := R) m) (removeAt i (basis m))
                  ⟨(if c.val < i.val then (⟨c.val, by omega⟩ : Fin (n + 1)) else ⟨c.val + 1, by omega⟩).val, by omega⟩
                  (skipPair m r0 ⟨(if r.val < n then (⟨r.val, by omega⟩ : Fin (n + 1)) else ⟨r.val + 1, by omega⟩).val, by omega⟩)) =
                (fun (r c : Fin n) => if r = c then (1 : R) else 0) := by
              funext r c
              have hrn : r.val < n := r.isLt
              simp only [hrn, ↓reduceIte, replaceAt, removeAt, skipPair]
              by_cases hci : c.val < i.val
              · have hne : (⟨c.val, by omega⟩ : Fin (2 * m)) ≠ ⟨j0.val - 1, by omega⟩ := by
                  intro h; have := congrArg Fin.val h; dsimp [j0] at this; omega
                simp only [hci, hne, ↓reduceIte, ↓reduceDIte]
                by_cases hrr : r.val < 2 * r0.val
                · simp only [hrr, ↓reduceIte]
                  by_cases hrc : r = c
                  · subst hrc; simp [basis]
                  · have hne' : (⟨r.val, by omega⟩ : Fin (2 * m + 1)) ≠ ⟨c.val, by omega⟩ := by
                      intro h; apply hrc; apply Fin.ext; have := congrArg Fin.val h; dsimp at this; exact this
                    simp [basis, hrc, hne']
                · have hne' : (⟨r.val + 2, by omega⟩ : Fin (2 * m + 1)) ≠ ⟨c.val, by omega⟩ := by
                    intro h; have := congrArg Fin.val h; dsimp [r0] at this hrr; omega
                  have hrc : r ≠ c := by intro h; subst h; simp [r0] at hrr; omega
                  simp [basis, hrr, hne', hrc]
              · have hne : (⟨c.val + 1, by omega⟩ : Fin (2 * m)) ≠ ⟨j0.val - 1, by omega⟩ := by
                  intro h; have := congrArg Fin.val h; dsimp [j0] at this; omega
                have hnot : ¬ (c.val + 1 < i.val) := by omega
                simp only [hci, hne, hnot, ↓reduceIte, ↓reduceDIte]
                by_cases hrr : r.val < 2 * r0.val
                · have hne' : (⟨r.val, by omega⟩ : Fin (2 * m + 1)) ≠ ⟨c.val + 1 + 1, by omega⟩ := by
                    intro h; have := congrArg Fin.val h; dsimp [r0] at this hrr; omega
                  have hrc : r ≠ c := by intro h; subst h; simp [r0] at hrr; omega
                  simp [basis, hrr, hne', hrc]
                · simp only [hrr, ↓reduceIte]
                  by_cases hrc : r = c
                  · subst hrc
                    have heq' : (⟨r.val + 2, by omega⟩ : Fin (2 * m + 1)) = ⟨r.val + 1 + 1, by omega⟩ :=
                      Fin.ext rfl
                    simp [basis, heq']
                  · have hne' : (⟨r.val + 2, by omega⟩ : Fin (2 * m + 1)) ≠ ⟨c.val + 1 + 1, by omega⟩ := by
                      intro h; apply hrc; apply Fin.ext; have := congrArg Fin.val h; dsimp at this; omega
                    simp [basis, hrc, hne']
            rw [his_id, detMat_id, CommRing.mul_one] at hunit
            have heven_sum : n + i.val = 2 * (m - 1 + i.val / 2) := by dsimp [n]; omega
            rw [heven_sum, signPow_even] at hunit
            exact hunit
          rw [hdet1, CommRing.mul_one]
        · intro r hrne
          have hr_val : r.val ≠ i.val / 2 := fun h => hrne (Fin.ext h)
          let row0 : Fin (2 * m - 1) :=
            if i.val < 2 * r.val then ⟨i.val, by omega⟩ else ⟨i.val - 2, by omega⟩
          apply detMat_zero_row _ row0
          intro col
          have hskip : skipPair m r row0 = i := by
            unfold skipPair
            apply Fin.ext
            by_cases hlt : i.val < 2 * r.val
            · simp [row0, hlt]
            · have hgt : 2 * r.val + 1 < i.val := by omega
              have hnot : ¬ (i.val - 2 < 2 * r.val) := by omega
              simp [row0, hlt, hnot]; omega
          rw [hskip]
          by_cases hcol : (⟨col.val, by omega⟩ : Fin (2 * m)) = ⟨j0.val - 1, by omega⟩
          · simp only [replaceAt, hcol, ↓reduceIte, zGen, basis]
            have hne : i ≠ ⟨2 * m, by omega⟩ := by intro h; have := congrArg Fin.val h; dsimp at this; omega
            simp [hne]
          · simp only [replaceAt, hcol, ↓reduceIte, removeAt]
            by_cases hlt : col.val < i.val
            · have hne : i ≠ ⟨col.val, by omega⟩ := by intro h; have := congrArg Fin.val h; dsimp at this; omega
              simp [hlt, basis, hne]
            · have hne : i ≠ ⟨col.val + 1, by omega⟩ := by intro h; have := congrArg Fin.val h; dsimp at this; omega
              simp [hlt, basis, hne]
      · intro j hjne
        by_cases hij : i.val < j.val
        · simp only [hij, ↓reduceDIte, bracket_basis_lt (R := R) m i j hij]
          have hnotpair : ¬ (i.val % 2 = 0 ∧ j.val = i.val + 1) := by
            rintro ⟨_, h⟩; apply hjne; exact Fin.ext h
          simp only [hnotpair, ↓reduceIte]
          unfold psiHeis
          by_cases hjlast : j.val - 1 = 2 * m - 1
          · have hlast : (⟨2 * m - 1, by omega⟩ : Fin (2 * m)) = ⟨j.val - 1, by omega⟩ := Fin.ext hjlast.symm
            simp [replaceAt, hlast, zero, CommRing.mul_zero]
          · have hzero_sum : finSum m (fun r =>
                detMat (R := R) (fun (row col : Fin (2 * m - 1)) =>
                  replaceAt ⟨j.val - 1, by omega⟩ (zero m) (removeAt i (basis m))
                    ⟨col.val, by omega⟩ (skipPair m r row))) = 0 := by
              rw [finSum_congr m (g := fun _ => 0)]
              · exact finSum_zero m
              · intro r
                apply detMat_zero_col _ ⟨j.val - 1, by omega⟩
                intro row
                simp [replaceAt, zero]
            rw [hzero_sum, CommRing.zero_mul, CommRing.mul_zero]
        · simp only [hij, ↓reduceDIte]
    · simp only [heven, ↓reduceIte]
      rw [finSum_congr (2 * m + 1) (g := fun _ => 0)]
      · exact finSum_zero (2 * m + 1)
      · intro j
        by_cases hij : i.val < j.val
        · simp only [hij, ↓reduceDIte, bracket_basis_lt (R := R) m i j hij]
          have hnotpair : ¬ (i.val % 2 = 0 ∧ j.val = i.val + 1) := by
            rintro ⟨h1, h2⟩; apply heven; exact ⟨h1, by omega⟩
          simp only [hnotpair, ↓reduceIte]
          unfold psiHeis
          by_cases hjlast : j.val - 1 = 2 * m - 1
          · have hlast : (⟨2 * m - 1, by omega⟩ : Fin (2 * m)) = ⟨j.val - 1, by omega⟩ := Fin.ext hjlast.symm
            simp [replaceAt, hlast, zero, CommRing.mul_zero]
          · have hzero_sum : finSum m (fun r =>
                detMat (R := R) (fun (row col : Fin (2 * m - 1)) =>
                  replaceAt ⟨j.val - 1, by omega⟩ (zero m) (removeAt i (basis m))
                    ⟨col.val, by omega⟩ (skipPair m r row))) = 0 := by
              rw [finSum_congr m (g := fun _ => 0)]
              · exact finSum_zero m
              · intro r
                apply detMat_zero_col _ ⟨j.val - 1, by omega⟩
                intro row
                simp [replaceAt, zero]
            rw [hzero_sum, CommRing.zero_mul, CommRing.mul_zero]
        · simp only [hij, ↓reduceDIte]
  change finSum (2 * m + 1) (fun i => finSum (2 * m + 1) (fun j =>
      if h : i.val < j.val then
        signPow (i.val + 1) *
          psiHeis m hm (replaceAt ⟨j.val - 1, by omega⟩
            (bracket (basis m i) (basis m j)) (removeAt i (basis m)))
      else 0)) = 1
  rw [finSum_congr (2 * m + 1) hinner]
  have hsum_even : ∀ (k : Nat) (hk : 2 * k ≤ 2 * m),
      listSum ((List.finRange (2 * m + 1)).take (2 * k))
        (fun i => if i.val % 2 = 0 ∧ i.val < 2 * m then (-1 : R) else 0) =
      -(CommRing.ofNat k : R) := by
    intro k
    induction k with
    | zero => intro _; simp [listSum_nil, CommRing.ofNat_zero, CommRing.neg_zero]
    | succ t iht =>
      intro ht
      have h1 : (List.finRange (2 * m + 1)).take (2 * (t + 1)) =
          (List.finRange (2 * m + 1)).take (2 * t) ++ [⟨2 * t, by omega⟩, ⟨2 * t + 1, by omega⟩] := by
        have ht1 : (List.finRange (2 * m + 1)).take (2 * t + 1) =
            (List.finRange (2 * m + 1)).take (2 * t) ++ [⟨2 * t, by omega⟩] := by
          rw [List.take_add_one, List.getElem?_eq_getElem (by simp; omega)]
          simp [List.getElem_finRange]
        have ht2 : (List.finRange (2 * m + 1)).take (2 * t + 2) =
            (List.finRange (2 * m + 1)).take (2 * t + 1) ++ [⟨2 * t + 1, by omega⟩] := by
          rw [List.take_add_one, List.getElem?_eq_getElem (by simp; omega)]
          simp [List.getElem_finRange]
        change (List.finRange (2 * m + 1)).take (2 * t + 2) = _
        rw [ht2, ht1, List.append_assoc]; rfl
      rw [h1, listSum_append, iht (by omega), listSum_cons, listSum_cons, listSum_nil, CommRing.add_zero]
      have hev : (2 * t) % 2 = 0 ∧ 2 * t < 2 * m := ⟨by omega, by omega⟩
      have hodd : ¬ ((2 * t + 1) % 2 = 0 ∧ 2 * t + 1 < 2 * m) := by omega
      simp only [hev, and_self, hodd, ↓reduceIte, CommRing.add_zero, CommRing.ofNat, CommRing.neg_add]
  have htake_full : List.finRange (2 * m + 1) =
      (List.finRange (2 * m + 1)).take (2 * m) ++ [⟨2 * m, by omega⟩] := by
    have := List.take_add_one (l := List.finRange (2 * m + 1)) (i := 2 * m)
    rw [List.take_of_length_le (by simp), List.getElem?_eq_getElem (by simp)] at this
    simp [List.getElem_finRange] at this
    exact this
  unfold finSum
  rw [htake_full, listSum_append, hsum_even m (Nat.le_refl _), listSum_cons, listSum_nil,
      CommRing.add_zero]
  have hnot : ¬ ((2 * m) % 2 = 0 ∧ 2 * m < 2 * m) := by omega
  simp only [hnot, ↓reduceIte, CommRing.add_zero]
  -- From `ofNat (m + 1) = ofNat m + 1 = 0`, conclude `-(ofNat m) = 1`!
  exact CommRing.neg_eq_of_add_eq_zero hchar

/-- **Theorem 2B (Heisenberg Volume-Form Obstruction, All `m ≥ 1`, All Rings `R`
    with `(m + 1 : R) = 0` and `(0 : R) ≠ 1`).**
    On `h_{2m+1}(R)` whenever `m + 1 = 0` in `R` (in particular over `F_p` for
    every prime `p ∣ (m + 1)`):
    1. `(d^{2m}_Leib (psiHeis m))(e_0, ..., e_{2m}) = 1 ≠ 0`, and
    2. `(d^{2m}_CE η)(e_0, ..., e_{2m}) = 0` for EVERY strictly alternating
       `2m`-cochain `η` (unimodularity).
    In particular, `d^{2m}_Leib(psiHeis m) ∉ im(d^{2m}_CE)`! -/
theorem thm2_heisenberg_nonexact (m : Nat) (hm : 1 ≤ m)
    (hchar : (CommRing.ofNat (m + 1) : R) = 0) (hne : (0 : R) ≠ 1) :
    dLeibTriv (isTextbookLie R m) (2 * m) (psiHeis m hm) (basis m) ≠ 0 ∧
    (∀ η : (Fin (2 * m) → HeisVec R m) → R,
      IsAltN (isTextbookLie R m) (2 * m) η →
      dCETriv (isTextbookLie R m) (2 * m - 1)
        (fun xs => η (fun i => xs ⟨i.val, by omega⟩))
        (fun i => basis m ⟨i.val, by omega⟩) = 0) :=
  ⟨by rw [heis_dLeib_psi_std m hm hchar]; exact fun h => hne h.symm,
   fun η halt => heis_dCE_vol_zero m hm η halt⟩

/-- Concrete prime-field instantiations for `m = 1` (`h_3 / F_2`),
    `m = 2` (`h_5 / F_3`), and `m = 4` (`h_9 / F_5`). -/
theorem heis_h3_Z2_nonexact :
    dLeibTriv (isTextbookLie Z2 1) 2 (psiHeis 1 (by omega)) (basis 1) ≠ 0 ∧
    (∀ η : (Fin 2 → HeisVec Z2 1) → Z2, IsAltN (isTextbookLie Z2 1) 2 η →
      dCETriv (isTextbookLie Z2 1) 1 (fun xs => η (fun i => xs ⟨i.val, by omega⟩))
        (fun i => basis 1 ⟨i.val, by omega⟩) = 0) :=
  thm2_heisenberg_nonexact 1 (by omega) (ZMod.char_eq_zero 2) (ZMod.zero_ne_one_of_gt_one (by omega))

theorem heis_h5_Z3_nonexact :
    dLeibTriv (isTextbookLie Z3 2) 4 (psiHeis 2 (by omega)) (basis 2) ≠ 0 ∧
    (∀ η : (Fin 4 → HeisVec Z3 2) → Z3, IsAltN (isTextbookLie Z3 2) 4 η →
      dCETriv (isTextbookLie Z3 2) 3 (fun xs => η (fun i => xs ⟨i.val, by omega⟩))
        (fun i => basis 2 ⟨i.val, by omega⟩) = 0) :=
  thm2_heisenberg_nonexact 2 (by omega) (ZMod.char_eq_zero 3) (ZMod.zero_ne_one_of_gt_one (by omega))

theorem heis_h9_Z5_nonexact :
    dLeibTriv (isTextbookLie Z5 4) 8 (psiHeis 4 (by omega)) (basis 4) ≠ 0 ∧
    (∀ η : (Fin 8 → HeisVec Z5 4) → Z5, IsAltN (isTextbookLie Z5 4) 8 η →
      dCETriv (isTextbookLie Z5 4) 7 (fun xs => η (fun i => xs ⟨i.val, by omega⟩))
        (fun i => basis 4 ⟨i.val, by omega⟩) = 0) :=
  thm2_heisenberg_nonexact 4 (by omega) (ZMod.char_eq_zero 5) (ZMod.zero_ne_one_of_gt_one (by omega))

end Heisenberg

end PirashviliSplit
