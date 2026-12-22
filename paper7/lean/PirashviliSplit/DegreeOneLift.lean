import PirashviliSplit.TextbookBridge

/-!
# Theorem 1: Universal Degree-1 Pirashvili Splitting for All 2-Step Nilpotent
# Lie Algebras and All Modules (`char ≠ 2, 3, 5`)

Proves unconditionally that for every commutative ring `R` in which `60` is
invertible (equivalently `2, 3, 5` are invertible — every field of
`char(k) ∉ {2, 3, 5}`), every 2-step nilpotent Lie algebra `L = V ⊕ W`
(`TwoStepSplit A`), every `L`-module `M` (`TextbookLieModule R A M`), and
every triadditive relative 1-cocycle `ψ : L → L → L → M` (meaning
`IsAlt4 Mod (dLeib3 A Mod ψ)`), the explicit degree-weighted antisymmetrizer
`Pi2 A S Mod ψ` lies in `C^3_CE(L, M)` and satisfies

  `dCE3 A Mod (Pi2 A S Mod ψ) x₀ x₁ x₂ x₃ = dLeib3 A Mod ψ x₀ x₁ x₂ x₃`.

The core combinatorial verification factors cleanly through an exact
`Z[S_4]` linear-combination reflection across all `16` homogeneous
`(V/W)^4` degree patterns, proved in the pure Lean 4 kernel with zero
Mathlib dependencies and zero `native_decide`.
-/

namespace PirashviliSplit

universe u v w

/-! ### Module-Valued Integer Linear Combinations & Soundness Reflection -/

namespace ModLin

variable {R : Type u} [CommRing R] {L : Type v} {A : TextbookLieAlgebra R L}
variable {M : Type w} (Mod : TextbookLieModule R A M)

/-- Scalar action of an integer `k : Int` on `M` via `CommRing.ofInt`. -/
def zsmul (k : Int) (m : M) : M := Mod.smul (CommRing.ofInt k) m

theorem zsmul_zero (m : M) : zsmul Mod 0 m = Mod.zero := by
  unfold zsmul
  rw [CommRing.ofInt_zero, Mod.zero_smul]

theorem zsmul_one (m : M) : zsmul Mod 1 m = m := by
  unfold zsmul
  rw [CommRing.ofInt_one, Mod.one_smul]

theorem zsmul_neg_one (m : M) : zsmul Mod (-1) m = Mod.neg m := by
  unfold zsmul
  rw [CommRing.ofInt_neg, CommRing.ofInt_one, Mod.neg_one_smul]

theorem zsmul_add (a b : Int) (m : M) :
    zsmul Mod (a + b) m = Mod.add (zsmul Mod a m) (zsmul Mod b m) := by
  unfold zsmul
  rw [CommRing.ofInt_add, Mod.add_smul]

theorem zsmul_mul (a b : Int) (m : M) :
    zsmul Mod (a * b) m = zsmul Mod a (zsmul Mod b m) := by
  unfold zsmul
  rw [CommRing.ofInt_mul, Mod.mul_smul]

theorem zsmul_neg (a : Int) (m : M) :
    zsmul Mod (-a) m = Mod.neg (zsmul Mod a m) := by
  unfold zsmul
  rw [CommRing.ofInt_neg, Mod.neg_smul]

theorem zsmul_mod_add (a : Int) (m₁ m₂ : M) :
    zsmul Mod a (Mod.add m₁ m₂) = Mod.add (zsmul Mod a m₁) (zsmul Mod a m₂) :=
  Mod.smul_add (CommRing.ofInt a) m₁ m₂

theorem zsmul_mod_neg (a : Int) (m : M) :
    zsmul Mod a (Mod.neg m) = Mod.neg (zsmul Mod a m) :=
  Mod.smul_neg (CommRing.ofInt a) m

theorem zsmul_mod_zero (a : Int) : zsmul Mod a Mod.zero = Mod.zero :=
  Mod.smul_zero (CommRing.ofInt a)

theorem act_zsmul (x : L) (k : Int) (m : M) :
    Mod.act x (zsmul Mod k m) = zsmul Mod k (Mod.act x m) :=
  Mod.act_smul_right (CommRing.ofInt k) x m

/-- Evaluate an integer linear combination `List (Int × α)` in `M`. -/
def eval {α : Type} (l : List (Int × α)) (val : α → M) : M :=
  match l with
  | [] => Mod.zero
  | (c, a) :: rest => Mod.add (zsmul Mod c (val a)) (eval rest val)

theorem eval_nil {α : Type} (val : α → M) : eval Mod [] val = Mod.zero := rfl

theorem eval_cons {α : Type} (c : Int) (a : α) (rest : List (Int × α)) (val : α → M) :
    eval Mod ((c, a) :: rest) val = Mod.add (zsmul Mod c (val a)) (eval Mod rest val) := rfl

theorem eval_append {α : Type} (l₁ l₂ : List (Int × α)) (val : α → M) :
    eval Mod (l₁ ++ l₂) val = Mod.add (eval Mod l₁ val) (eval Mod l₂ val) := by
  induction l₁ with
  | nil => exact (Mod.zero_add _).symm
  | cons p ps ih =>
    simp only [List.cons_append, eval, ih, Mod.add_assoc]

/-- Scale every coefficient in a linear combination by `k : Int`. -/
def scale {α : Type} (k : Int) (l : List (Int × α)) : List (Int × α) :=
  l.map (fun (c, a) => (k * c, a))

theorem scale_nil {α : Type} (k : Int) : scale (α := α) k [] = [] := rfl
theorem scale_cons {α : Type} (k c : Int) (a : α) (ps : List (Int × α)) :
    scale k ((c, a) :: ps) = (k * c, a) :: scale k ps := rfl

theorem eval_scale {α : Type} (k : Int) (l : List (Int × α)) (val : α → M) :
    eval Mod (scale k l) val = zsmul Mod k (eval Mod l val) := by
  induction l with
  | nil => simp only [scale_nil, eval, zsmul_mod_zero]
  | cons p ps ih =>
    rcases p with ⟨c, a⟩
    simp only [scale_cons, eval]
    rw [ih, zsmul_mul, zsmul_mod_add]

theorem eval_map {α β : Type} (l : List (Int × α)) (f : α → β) (val : β → M) :
    eval Mod (l.map (fun (c, a) => (c, f a))) val = eval Mod l (fun a => val (f a)) := by
  induction l with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨c, a⟩
    simp only [List.map_cons, eval, ih]

theorem act_eval {α : Type} (x : L) (l : List (Int × α)) (val : α → M) :
    Mod.act x (eval Mod l val) = eval Mod l (fun a => Mod.act x (val a)) := by
  induction l with
  | nil => exact Mod.act_zero_right x
  | cons p ps ih =>
    rcases p with ⟨c, a⟩
    simp only [eval, Mod.act_add_right, act_zsmul, ih]

theorem eval_congr {α : Type} (l : List (Int × α)) {v₁ v₂ : α → M}
    (h : ∀ p ∈ l, p.1 ≠ 0 → v₁ p.2 = v₂ p.2) :
    eval Mod l v₁ = eval Mod l v₂ := by
  induction l with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨c, a⟩
    simp only [eval]
    have hrest : eval Mod ps v₁ = eval Mod ps v₂ :=
      ih (fun q hq hc => h q (List.mem_cons_of_mem (c, a) hq) hc)
    rw [hrest]
    by_cases hc : c = 0
    · subst hc; rw [zsmul_zero, zsmul_zero]
    · rw [h (c, a) (List.mem_cons_self ..) hc]

/-- Total integer coefficient of atom `a` in `l`. -/
def coeff {α : Type} [DecidableEq α] (l : List (Int × α)) (a : α) : Int :=
  match l with
  | [] => 0
  | (c, b) :: rest => (if b = a then c else 0) + coeff rest a

/-- Remove all occurrences of `a` from `l`. -/
def eraseAtom {α : Type} [DecidableEq α] (l : List (Int × α)) (a : α) : List (Int × α) :=
  match l with
  | [] => []
  | (c, b) :: rest => if b = a then eraseAtom rest a else (c, b) :: eraseAtom rest a

theorem eraseAtom_length_le {α : Type} [DecidableEq α] (l : List (Int × α)) (a : α) :
    (eraseAtom l a).length ≤ l.length := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons p ps ih =>
    rcases p with ⟨c, b⟩
    simp only [eraseAtom, List.length_cons]
    by_cases h : b = a
    · simp only [h, ↓reduceIte]; omega
    · simp only [h, ↓reduceIte, List.length_cons]; omega

theorem coeff_eraseAtom_self {α : Type} [DecidableEq α] (l : List (Int × α)) (a : α) :
    coeff (eraseAtom l a) a = 0 := by
  induction l with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨c, b⟩
    simp only [eraseAtom]
    by_cases h : b = a
    · simp only [h, ↓reduceIte]; exact ih
    · simp only [h, ↓reduceIte, coeff, Int.zero_add]; exact ih

theorem eval_split_atom {α : Type} [DecidableEq α] (l : List (Int × α)) (a : α) (val : α → M) :
    eval Mod l val = Mod.add (zsmul Mod (coeff l a) (val a)) (eval Mod (eraseAtom l a) val) := by
  induction l with
  | nil =>
    simp only [eval, coeff, eraseAtom, zsmul_zero, Mod.zero_add]
  | cons p ps ih =>
    rcases p with ⟨c, b⟩
    simp only [eval, coeff, eraseAtom]
    by_cases h : b = a
    · subst h
      simp only [↓reduceIte]
      rw [ih, zsmul_add, Mod.add_assoc]
    · simp only [h, ↓reduceIte, eval]
      rw [Int.zero_add, ih]
      rw [← Mod.add_assoc, Mod.add_comm (zsmul Mod c (val b)) (zsmul Mod (coeff ps a) (val a)),
          Mod.add_assoc]

theorem coeff_eraseAtom_ne {α : Type} [DecidableEq α] (l : List (Int × α)) {a b : α}
    (hne : b ≠ a) : coeff (eraseAtom l a) b = coeff l b := by
  induction l with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨c, x⟩
    simp only [eraseAtom, coeff]
    by_cases hxa : x = a
    · subst hxa
      have hxb : x ≠ b := fun h => hne h.symm
      simp only [↓reduceIte, hxb, Int.zero_add]
      exact ih
    · simp only [hxa, ↓reduceIte, coeff, ih]

theorem eval_zero_of_all_zero {α : Type} [DecidableEq α]
    (l : List (Int × α)) (val : α → M)
    (hz : ∀ a ∈ l.map Prod.snd, coeff l a = 0) :
    eval Mod l val = Mod.zero := by
  suffices ∀ n (l : List (Int × α)), l.length ≤ n →
      (∀ a, coeff l a = 0) → eval Mod l val = Mod.zero by
    apply this l.length l (Nat.le_refl _)
    intro a
    by_cases hmem : a ∈ l.map Prod.snd
    · exact hz a hmem
    · clear hz
      induction l with
      | nil => rfl
      | cons p ps ih =>
        rcases p with ⟨c, b⟩
        simp only [List.map_cons, List.mem_cons] at hmem
        have hba : b ≠ a := fun h => hmem (Or.inl h.symm)
        have hnot : a ∉ ps.map Prod.snd := fun h => hmem (Or.inr h)
        simp only [coeff, hba, ↓reduceIte, Int.zero_add]
        exact ih hnot
  intro n
  induction n with
  | zero =>
    intro l hlen _
    cases l with
    | nil => rfl
    | cons _ _ => simp at hlen
  | succ k ih =>
    intro l hlen hall
    cases l with
    | nil => rfl
    | cons p ps =>
      rcases p with ⟨c, a⟩
      rw [eval_split_atom Mod ((c, a) :: ps) a val, hall a, zsmul_zero, Mod.zero_add]
      have hlen' : (eraseAtom ((c, a) :: ps) a).length ≤ k := by
        simp only [eraseAtom, ↓reduceIte]
        have h1 := eraseAtom_length_le ps a
        simp only [List.length_cons] at hlen
        omega
      apply ih _ hlen'
      intro b
      by_cases hba : b = a
      · subst hba
        exact coeff_eraseAtom_self ((c, b) :: ps) b
      · rw [coeff_eraseAtom_ne _ hba, hall b]

/-- Sum of a list of integers. -/
def intListSum : List Int → Int
  | [] => 0
  | x :: xs => x + intListSum xs

theorem coeff_append {α : Type} [DecidableEq α] (xs ys : List (Int × α)) (a : α) :
    coeff (xs ++ ys) a = coeff xs a + coeff ys a := by
  induction xs with
  | nil => simp [coeff]
  | cons p ps ih =>
    rcases p with ⟨c, b⟩
    simp only [List.cons_append, coeff, ih, Int.add_assoc]

theorem coeff_scale {α : Type} [DecidableEq α] (k : Int) (ys : List (Int × α)) (a : α) :
    coeff (scale k ys) a = k * coeff ys a := by
  induction ys with
  | nil => simp [scale, coeff]
  | cons p ps ih =>
    rcases p with ⟨c, b⟩
    simp only [scale_cons, coeff, ih, Int.mul_add]
    by_cases hba : b = a
    · subst hba; simp only [↓reduceIte]
    · simp only [hba, ↓reduceIte, Int.mul_zero]

theorem coeff_flatMap {α β : Type} [DecidableEq α] (xs : List β) (f : β → List (Int × α)) (a : α) :
    coeff (xs.flatMap f) a = intListSum (xs.map (fun x => coeff (f x) a)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.map_cons, intListSum, coeff_append, ih]

/-- Master soundness lemma: two linear combinations over any `DecidableEq` atom
    type evaluate identically in `M` whenever every appearing atom has the same
    total integer coefficient in both lists. -/
theorem eval_eq_of_coeff_eq {α : Type} [DecidableEq α]
    (l₁ l₂ : List (Int × α)) (val : α → M)
    (heq : ∀ a ∈ (l₁ ++ l₂).map Prod.snd, coeff l₁ a = coeff l₂ a) :
    eval Mod l₁ val = eval Mod l₂ val := by
  have hdiff : eval Mod (l₁ ++ scale (-1) l₂) val = Mod.zero := by
    apply eval_zero_of_all_zero
    intro a hmem
    rw [coeff_append, coeff_scale]
    have hmem' : a ∈ (l₁ ++ l₂).map Prod.snd := by
      simp only [List.map_append, List.mem_append] at hmem ⊢
      rcases hmem with h1 | h2
      · exact Or.inl h1
      · right
        simp only [scale, List.map_map] at h2
        simpa [Function.comp] using h2
    rw [heq a hmem']
    omega
  rw [eval_append, eval_scale, zsmul_neg_one] at hdiff
  have h3 : Mod.neg (Mod.neg (eval Mod l₁ val)) = Mod.neg (Mod.neg (eval Mod l₂ val)) :=
    congrArg Mod.neg (Mod.neg_eq_of_add_eq_zero hdiff)
  rw [Mod.neg_neg, Mod.neg_neg] at h3
  exact h3

end ModLin

/-! ### Explicit Degree-Weighted Antisymmetrizer `Pi2` -/

/-- Minimal 3-tuple and 4-tuple lookup functions without Mathlib. -/
def vec3 {α : Type u} (a₀ a₁ a₂ : α) : Fin 3 → α
  | ⟨0, _⟩ => a₀ | ⟨1, _⟩ => a₁ | ⟨2, _⟩ => a₂

def vec4 {α : Type u} (a₀ a₁ a₂ a₃ : α) : Fin 4 → α
  | ⟨0, _⟩ => a₀ | ⟨1, _⟩ => a₁ | ⟨2, _⟩ => a₂ | ⟨3, _⟩ => a₃

/-- The 6 permutations of `Fin 3` with signs. -/
def perms3 : List (Int × (Fin 3 × Fin 3 × Fin 3)) :=
  [ ( 1, (0, 1, 2)), (-1, (0, 2, 1)), (-1, (1, 0, 2)),
    ( 1, (1, 2, 0)), ( 1, (2, 0, 1)), (-1, (2, 1, 0)) ]

/-- The 24 permutations of `Fin 4` with signs. -/
def perms4 : List (Int × (Fin 4 × Fin 4 × Fin 4 × Fin 4)) :=
  [ ( 1, (0, 1, 2, 3)), (-1, (0, 1, 3, 2)), (-1, (0, 2, 1, 3)), ( 1, (0, 2, 3, 1)),
    ( 1, (0, 3, 1, 2)), (-1, (0, 3, 2, 1)), (-1, (1, 0, 2, 3)), ( 1, (1, 0, 3, 2)),
    ( 1, (1, 2, 0, 3)), (-1, (1, 2, 3, 0)), (-1, (1, 3, 0, 2)), ( 1, (1, 3, 2, 0)),
    ( 1, (2, 0, 1, 3)), (-1, (2, 0, 3, 1)), (-1, (2, 1, 0, 3)), ( 1, (2, 1, 3, 0)),
    ( 1, (2, 3, 0, 1)), (-1, (2, 3, 1, 0)), (-1, (3, 0, 1, 2)), ( 1, (3, 0, 2, 1)),
    ( 1, (3, 1, 0, 2)), (-1, (3, 1, 2, 0)), (-1, (3, 2, 0, 1)), ( 1, (3, 2, 1, 0)) ]

/-- Integer weight in `60 * Pi2` for a homogeneous triple of degrees
    `false = V (deg 1)`, `true = W (deg 2)`. -/
def pi2Weight60 : Bool → Bool → Bool → Int
  | false, false, false => 10
  | true,  false, false => 5
  | false, true,  false => 10
  | false, false, true  => 15
  | true,  true,  false => 6
  | true,  false, true  => 8
  | false, true,  true  => 16
  | true,  true,  true  => 10

/-- Component projection helper: `false` selects `projV`, `true` selects `projW`. -/
def projDeg {R : Type u} [CommRing R] {L : Type v} {A : TextbookLieAlgebra R L}
    (S : TwoStepSplit A) (b : Bool) (x : L) : L :=
  if b then S.projW x else S.projV x

/-- Homogeneous component of `60 * Pi2 ψ` for fixed `(b₀, b₁, b₂) : Bool³`. -/
def pi2Hom60 {R : Type u} [CommRing R] {L : Type v} {M : Type w}
    (A : TextbookLieAlgebra R L) (Mod : TextbookLieModule R A M)
    (ψ : L → L → L → M) (b₀ b₁ b₂ : Bool) (x₀ x₁ x₂ : L) : M :=
  let xs := vec3 x₀ x₁ x₂
  let bs := vec3 b₀ b₁ b₂
  ModLin.eval Mod
    (perms3.map (fun (s, (i, j, k)) =>
      (s * pi2Weight60 (bs i) (bs j) (bs k), (i, j, k))))
    (fun (i, j, k) => ψ (xs i) (xs j) (xs k))

/-- Full `60`-scaled lifting operator `Pi2_60 ψ : L → L → L → M`, summing over
    all `8` homogeneous `(V/W)^3` projections of `(x₀, x₁, x₂)`. -/
def Pi2_60 {R : Type u} [CommRing R] {L : Type v} {M : Type w}
    (A : TextbookLieAlgebra R L) (S : TwoStepSplit A) (Mod : TextbookLieModule R A M)
    (ψ : L → L → L → M) (x₀ x₁ x₂ : L) : M :=
  let allB : List (Bool × Bool × Bool) :=
    [(false, false, false), (false, false, true), (false, true, false), (false, true, true),
     (true, false, false), (true, false, true), (true, true, false), (true, true, true)]
  ModLin.eval Mod
    (allB.map (fun t => (1, t)))
    (fun (b₀, b₁, b₂) =>
      pi2Hom60 A Mod ψ b₀ b₁ b₂ (projDeg S b₀ x₀) (projDeg S b₁ x₁) (projDeg S b₂ x₂))

/-- The universal degree-1 lifting operator `Pi2 = (1/60) • Pi2_60`. -/
def Pi2 {R : Type u} [RingInv60 R] {L : Type v} {M : Type w}
    (A : TextbookLieAlgebra R L) (S : TwoStepSplit A) (Mod : TextbookLieModule R A M)
    (ψ : L → L → L → M) (x₀ x₁ x₂ : L) : M :=
  Mod.smul RingInv60.inv60 (Pi2_60 A S Mod ψ x₀ x₁ x₂)

/-! ### Proof that `Pi2 ψ` is Strictly Alternating (`IsAlt3 Mod (Pi2 ψ)`) -/

/-- Homogeneous `pi2Hom60` satisfies `diag₁₂`, `diag₂₃`, `diag₁₃`, `swap₁₂`, `swap₂₃`. -/
theorem pi2Hom60_swap12 {R : Type u} [CommRing R] {L : Type v} {M : Type w}
    (A : TextbookLieAlgebra R L) (Mod : TextbookLieModule R A M)
    (ψ : L → L → L → M) (b₀ b₁ b₂ : Bool) (x₀ x₁ x₂ : L) :
    pi2Hom60 A Mod ψ b₁ b₀ b₂ x₁ x₀ x₂ = Mod.neg (pi2Hom60 A Mod ψ b₀ b₁ b₂ x₀ x₁ x₂) := by
  unfold pi2Hom60
  dsimp only
  rw [← ModLin.zsmul_neg_one, ← ModLin.eval_scale]
  let sw : Fin 3 → Fin 3 := fun | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 2
  have hxs : ∀ i, vec3 x₁ x₀ x₂ i = vec3 x₀ x₁ x₂ (sw i) := by
    intro ⟨i, hi⟩; match i with | 0 => rfl | 1 => rfl | 2 => rfl
  rw [ModLin.eval_congr Mod _ (v₂ := fun p =>
        ψ (vec3 x₀ x₁ x₂ (sw p.1)) (vec3 x₀ x₁ x₂ (sw p.2.1)) (vec3 x₀ x₁ x₂ (sw p.2.2)))
      (fun _ _ _ => by rw [hxs, hxs, hxs])]
  have hmap := ModLin.eval_map Mod
    (perms3.map (fun (s, (i, j, k)) => (s * pi2Weight60 (vec3 b₁ b₀ b₂ i) (vec3 b₁ b₀ b₂ j) (vec3 b₁ b₀ b₂ k), (i, j, k))))
    (fun p : Fin 3 × Fin 3 × Fin 3 => (sw p.1, sw p.2.1, sw p.2.2))
    (fun p => ψ (vec3 x₀ x₁ x₂ p.1) (vec3 x₀ x₁ x₂ p.2.1) (vec3 x₀ x₁ x₂ p.2.2))
  rw [← hmap]
  apply ModLin.eval_eq_of_coeff_eq
  have hcheck : ∀ (b₀ b₁ b₂ : Bool),
      let bs₁ := vec3 b₁ b₀ b₂
      let bs₀ := vec3 b₀ b₁ b₂
      let l₁ := (perms3.map (fun (s, (i, j, k)) => (s * pi2Weight60 (bs₁ i) (bs₁ j) (bs₁ k), (i, j, k)))).map
                (fun (c, p) => (c, (sw p.1, sw p.2.1, sw p.2.2)))
      let l₂ := ModLin.scale (-1) (perms3.map (fun (s, (i, j, k)) => (s * pi2Weight60 (bs₀ i) (bs₀ j) (bs₀ k), (i, j, k))))
      ∀ a ∈ (l₁ ++ l₂).map Prod.snd, ModLin.coeff l₁ a = ModLin.coeff l₂ a := by
    decide
  exact hcheck b₀ b₁ b₂

theorem pi2Hom60_swap23 {R : Type u} [CommRing R] {L : Type v} {M : Type w}
    (A : TextbookLieAlgebra R L) (Mod : TextbookLieModule R A M)
    (ψ : L → L → L → M) (b₀ b₁ b₂ : Bool) (x₀ x₁ x₂ : L) :
    pi2Hom60 A Mod ψ b₀ b₂ b₁ x₀ x₂ x₁ = Mod.neg (pi2Hom60 A Mod ψ b₀ b₁ b₂ x₀ x₁ x₂) := by
  unfold pi2Hom60
  dsimp only
  rw [← ModLin.zsmul_neg_one, ← ModLin.eval_scale]
  let sw : Fin 3 → Fin 3 := fun | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 1
  have hxs : ∀ i, vec3 x₀ x₂ x₁ i = vec3 x₀ x₁ x₂ (sw i) := by
    intro ⟨i, hi⟩; match i with | 0 => rfl | 1 => rfl | 2 => rfl
  rw [ModLin.eval_congr Mod _ (v₂ := fun p =>
        ψ (vec3 x₀ x₁ x₂ (sw p.1)) (vec3 x₀ x₁ x₂ (sw p.2.1)) (vec3 x₀ x₁ x₂ (sw p.2.2)))
      (fun _ _ _ => by rw [hxs, hxs, hxs])]
  have hmap := ModLin.eval_map Mod
    (perms3.map (fun (s, (i, j, k)) => (s * pi2Weight60 (vec3 b₀ b₂ b₁ i) (vec3 b₀ b₂ b₁ j) (vec3 b₀ b₂ b₁ k), (i, j, k))))
    (fun p : Fin 3 × Fin 3 × Fin 3 => (sw p.1, sw p.2.1, sw p.2.2))
    (fun p => ψ (vec3 x₀ x₁ x₂ p.1) (vec3 x₀ x₁ x₂ p.2.1) (vec3 x₀ x₁ x₂ p.2.2))
  rw [← hmap]
  apply ModLin.eval_eq_of_coeff_eq
  have hcheck : ∀ (b₀ b₁ b₂ : Bool),
      let bs₁ := vec3 b₀ b₂ b₁
      let bs₀ := vec3 b₀ b₁ b₂
      let l₁ := (perms3.map (fun (s, (i, j, k)) => (s * pi2Weight60 (bs₁ i) (bs₁ j) (bs₁ k), (i, j, k)))).map
                (fun (c, p) => (c, (sw p.1, sw p.2.1, sw p.2.2)))
      let l₂ := ModLin.scale (-1) (perms3.map (fun (s, (i, j, k)) => (s * pi2Weight60 (bs₀ i) (bs₀ j) (bs₀ k), (i, j, k))))
      ∀ a ∈ (l₁ ++ l₂).map Prod.snd, ModLin.coeff l₁ a = ModLin.coeff l₂ a := by
    decide
  exact hcheck b₀ b₁ b₂

theorem pi2Hom60_diag12 {R : Type u} [CommRing R] {L : Type v} {M : Type w}
    (A : TextbookLieAlgebra R L) (Mod : TextbookLieModule R A M)
    (ψ : L → L → L → M) (b c : Bool) (x z : L) :
    pi2Hom60 A Mod ψ b b c x x z = Mod.zero := by
  unfold pi2Hom60
  dsimp only
  let collapse : Fin 3 → Bool := fun | ⟨0, _⟩ => false | ⟨1, _⟩ => false | ⟨2, _⟩ => true
  have hxs : ∀ i, vec3 x x z i = (if collapse i then z else x) := by
    intro ⟨i, hi⟩; match i with | 0 => rfl | 1 => rfl | 2 => rfl
  rw [ModLin.eval_congr Mod _ (v₂ := fun p =>
        ψ (if collapse p.1 then z else x) (if collapse p.2.1 then z else x) (if collapse p.2.2 then z else x))
      (fun _ _ _ => by rw [hxs, hxs, hxs])]
  have hmap := ModLin.eval_map Mod
    (perms3.map (fun (s, (i, j, k)) => (s * pi2Weight60 (vec3 b b c i) (vec3 b b c j) (vec3 b b c k), (i, j, k))))
    (fun p : Fin 3 × Fin 3 × Fin 3 => (collapse p.1, collapse p.2.1, collapse p.2.2))
    (fun p => ψ (if p.1 then z else x) (if p.2.1 then z else x) (if p.2.2 then z else x))
  rw [← hmap]
  apply ModLin.eval_zero_of_all_zero
  have hcheck : ∀ (b c : Bool),
      let bs := vec3 b b c
      let l := (perms3.map (fun (s, (i, j, k)) => (s * pi2Weight60 (bs i) (bs j) (bs k), (i, j, k)))).map
               (fun (co, p) => (co, (collapse p.1, collapse p.2.1, collapse p.2.2)))
      ∀ a ∈ l.map Prod.snd, ModLin.coeff l a = 0 := by
    decide
  exact hcheck b c

theorem pi2Hom60_diag23 {R : Type u} [CommRing R] {L : Type v} {M : Type w}
    (A : TextbookLieAlgebra R L) (Mod : TextbookLieModule R A M)
    (ψ : L → L → L → M) (b c : Bool) (x y : L) :
    pi2Hom60 A Mod ψ b c c x y y = Mod.zero := by
  unfold pi2Hom60
  dsimp only
  let collapse : Fin 3 → Bool := fun | ⟨0, _⟩ => false | ⟨1, _⟩ => true | ⟨2, _⟩ => true
  have hxs : ∀ i, vec3 x y y i = (if collapse i then y else x) := by
    intro ⟨i, hi⟩; match i with | 0 => rfl | 1 => rfl | 2 => rfl
  rw [ModLin.eval_congr Mod _ (v₂ := fun p =>
        ψ (if collapse p.1 then y else x) (if collapse p.2.1 then y else x) (if collapse p.2.2 then y else x))
      (fun _ _ _ => by rw [hxs, hxs, hxs])]
  have hmap := ModLin.eval_map Mod
    (perms3.map (fun (s, (i, j, k)) => (s * pi2Weight60 (vec3 b c c i) (vec3 b c c j) (vec3 b c c k), (i, j, k))))
    (fun p : Fin 3 × Fin 3 × Fin 3 => (collapse p.1, collapse p.2.1, collapse p.2.2))
    (fun p => ψ (if p.1 then y else x) (if p.2.1 then y else x) (if p.2.2 then y else x))
  rw [← hmap]
  apply ModLin.eval_zero_of_all_zero
  have hcheck : ∀ (b c : Bool),
      let bs := vec3 b c c
      let l := (perms3.map (fun (s, (i, j, k)) => (s * pi2Weight60 (bs i) (bs j) (bs k), (i, j, k)))).map
               (fun (co, p) => (co, (collapse p.1, collapse p.2.1, collapse p.2.2)))
      ∀ a ∈ l.map Prod.snd, ModLin.coeff l a = 0 := by
    decide
  exact hcheck b c

/-- `Pi2_60 ψ` is strictly alternating in all 3 arguments (`IsAlt3`). -/
theorem Pi2_60_isAlt3 {R : Type u} [CommRing R] {L : Type v} {M : Type w}
    (A : TextbookLieAlgebra R L) (S : TwoStepSplit A) (Mod : TextbookLieModule R A M)
    (ψ : L → L → L → M) :
    IsAlt3 Mod (Pi2_60 A S Mod ψ) := by
  have hswap12 : ∀ x₀ x₁ x₂, Pi2_60 A S Mod ψ x₁ x₀ x₂ = Mod.neg (Pi2_60 A S Mod ψ x₀ x₁ x₂) := by
    intro x₀ x₁ x₂
    unfold Pi2_60
    rw [← ModLin.zsmul_neg_one, ← ModLin.eval_scale]
    -- Each `(b₀, b₁, b₂)` term on LHS equals `-(b₁, b₀, b₂)` term on RHS!
    let f := fun (b₀, b₁, b₂) =>
      pi2Hom60 A Mod ψ b₀ b₁ b₂ (projDeg S b₀ x₀) (projDeg S b₁ x₁) (projDeg S b₂ x₂)
    have hterm : ∀ b₀ b₁ b₂,
        pi2Hom60 A Mod ψ b₀ b₁ b₂ (projDeg S b₀ x₁) (projDeg S b₁ x₀) (projDeg S b₂ x₂) =
        Mod.neg (f (b₁, b₀, b₂)) := fun b₀ b₁ b₂ =>
      pi2Hom60_swap12 A Mod ψ b₁ b₀ b₂ (projDeg S b₁ x₀) (projDeg S b₀ x₁) (projDeg S b₂ x₂)
    simp only [ModLin.eval, ModLin.scale, List.map, ModLin.zsmul_one, hterm]
    -- Convert both sides to `ModLin.eval` over `f` and check by `decide`!
    have hlhs :
        Mod.add (Mod.neg (f (false, false, false)))
          (Mod.add (Mod.neg (f (false, false, true)))
            (Mod.add (Mod.neg (f (true, false, false)))
              (Mod.add (Mod.neg (f (true, false, true)))
                (Mod.add (Mod.neg (f (false, true, false)))
                  (Mod.add (Mod.neg (f (false, true, true)))
                    (Mod.add (Mod.neg (f (true, true, false)))
                      (Mod.add (Mod.neg (f (true, true, true))) Mod.zero))))))) =
        ModLin.eval Mod
          [(-1, (false, false, false)), (-1, (false, false, true)), (-1, (true, false, false)),
           (-1, (true, false, true)), (-1, (false, true, false)), (-1, (false, true, true)),
           (-1, (true, true, false)), (-1, (true, true, true))] f := by
      simp only [ModLin.eval, ModLin.zsmul_neg_one]
    have hrhs :
        Mod.add (ModLin.zsmul Mod (-1 * 1) (f (false, false, false)))
          (Mod.add (ModLin.zsmul Mod (-1 * 1) (f (false, false, true)))
            (Mod.add (ModLin.zsmul Mod (-1 * 1) (f (false, true, false)))
              (Mod.add (ModLin.zsmul Mod (-1 * 1) (f (false, true, true)))
                (Mod.add (ModLin.zsmul Mod (-1 * 1) (f (true, false, false)))
                  (Mod.add (ModLin.zsmul Mod (-1 * 1) (f (true, false, true)))
                    (Mod.add (ModLin.zsmul Mod (-1 * 1) (f (true, true, false)))
                      (Mod.add (ModLin.zsmul Mod (-1 * 1) (f (true, true, true))) Mod.zero))))))) =
        ModLin.eval Mod
          [(-1, (false, false, false)), (-1, (false, false, true)), (-1, (false, true, false)),
           (-1, (false, true, true)), (-1, (true, false, false)), (-1, (true, false, true)),
           (-1, (true, true, false)), (-1, (true, true, true))] f := by
      simp only [ModLin.eval]
      rfl
    rw [hlhs, hrhs]
    apply ModLin.eval_eq_of_coeff_eq
    decide
  have hswap23 : ∀ x₀ x₁ x₂, Pi2_60 A S Mod ψ x₀ x₂ x₁ = Mod.neg (Pi2_60 A S Mod ψ x₀ x₁ x₂) := by
    intro x₀ x₁ x₂
    unfold Pi2_60
    rw [← ModLin.zsmul_neg_one, ← ModLin.eval_scale]
    let f := fun (b₀, b₁, b₂) =>
      pi2Hom60 A Mod ψ b₀ b₁ b₂ (projDeg S b₀ x₀) (projDeg S b₁ x₁) (projDeg S b₂ x₂)
    have hterm : ∀ b₀ b₁ b₂,
        pi2Hom60 A Mod ψ b₀ b₁ b₂ (projDeg S b₀ x₀) (projDeg S b₁ x₂) (projDeg S b₂ x₁) =
        Mod.neg (f (b₀, b₂, b₁)) := fun b₀ b₁ b₂ =>
      pi2Hom60_swap23 A Mod ψ b₀ b₂ b₁ (projDeg S b₀ x₀) (projDeg S b₂ x₁) (projDeg S b₁ x₂)
    simp only [ModLin.eval, ModLin.scale, List.map, ModLin.zsmul_one, hterm]
    have hlhs :
        Mod.add (Mod.neg (f (false, false, false)))
          (Mod.add (Mod.neg (f (false, true, false)))
            (Mod.add (Mod.neg (f (false, false, true)))
              (Mod.add (Mod.neg (f (false, true, true)))
                (Mod.add (Mod.neg (f (true, false, false)))
                  (Mod.add (Mod.neg (f (true, true, false)))
                    (Mod.add (Mod.neg (f (true, false, true)))
                      (Mod.add (Mod.neg (f (true, true, true))) Mod.zero))))))) =
        ModLin.eval Mod
          [(-1, (false, false, false)), (-1, (false, true, false)), (-1, (false, false, true)),
           (-1, (false, true, true)), (-1, (true, false, false)), (-1, (true, true, false)),
           (-1, (true, false, true)), (-1, (true, true, true))] f := by
      simp only [ModLin.eval, ModLin.zsmul_neg_one]
    have hrhs :
        Mod.add (ModLin.zsmul Mod (-1 * 1) (f (false, false, false)))
          (Mod.add (ModLin.zsmul Mod (-1 * 1) (f (false, false, true)))
            (Mod.add (ModLin.zsmul Mod (-1 * 1) (f (false, true, false)))
              (Mod.add (ModLin.zsmul Mod (-1 * 1) (f (false, true, true)))
                (Mod.add (ModLin.zsmul Mod (-1 * 1) (f (true, false, false)))
                  (Mod.add (ModLin.zsmul Mod (-1 * 1) (f (true, false, true)))
                    (Mod.add (ModLin.zsmul Mod (-1 * 1) (f (true, true, false)))
                      (Mod.add (ModLin.zsmul Mod (-1 * 1) (f (true, true, true))) Mod.zero))))))) =
        ModLin.eval Mod
          [(-1, (false, false, false)), (-1, (false, false, true)), (-1, (false, true, false)),
           (-1, (false, true, true)), (-1, (true, false, false)), (-1, (true, false, true)),
           (-1, (true, true, false)), (-1, (true, true, true))] f := by
      simp only [ModLin.eval]
      rfl
    rw [hlhs, hrhs]
    apply ModLin.eval_eq_of_coeff_eq
    decide
  have hdiag12 : ∀ x z, Pi2_60 A S Mod ψ x x z = Mod.zero := by
    intro x z
    unfold Pi2_60
    let f := fun (b₀, b₁, b₂) =>
      pi2Hom60 A Mod ψ b₀ b₁ b₂ (projDeg S b₀ x) (projDeg S b₁ x) (projDeg S b₂ z)
    have h00 : ∀ c, f (false, false, c) = Mod.zero := fun c =>
      pi2Hom60_diag12 A Mod ψ false c (projDeg S false x) (projDeg S c z)
    have h11 : ∀ c, f (true, true, c) = Mod.zero := fun c =>
      pi2Hom60_diag12 A Mod ψ true c (projDeg S true x) (projDeg S c z)
    have h01 : ∀ c, f (true, false, c) = Mod.neg (f (false, true, c)) := fun c =>
      pi2Hom60_swap12 A Mod ψ false true c (projDeg S false x) (projDeg S true x) (projDeg S c z)
    change Mod.add (ModLin.zsmul Mod 1 (f (false, false, false)))
      (Mod.add (ModLin.zsmul Mod 1 (f (false, false, true)))
        (Mod.add (ModLin.zsmul Mod 1 (f (false, true, false)))
          (Mod.add (ModLin.zsmul Mod 1 (f (false, true, true)))
            (Mod.add (ModLin.zsmul Mod 1 (f (true, false, false)))
              (Mod.add (ModLin.zsmul Mod 1 (f (true, false, true)))
                (Mod.add (ModLin.zsmul Mod 1 (f (true, true, false)))
                  (Mod.add (ModLin.zsmul Mod 1 (f (true, true, true))) Mod.zero))))))) = Mod.zero
    simp only [ModLin.zsmul_one, h00, h11, h01, Mod.zero_add, Mod.add_zero]
    have h1 : Mod.add (f (false, true, false))
                (Mod.add (f (false, true, true))
                  (Mod.add (Mod.neg (f (false, true, false))) (Mod.neg (f (false, true, true))))) =
              ModLin.eval Mod [(1, false), (1, true), (-1, false), (-1, true)]
                (fun c => f (false, true, c)) := by
      simp only [ModLin.eval, ModLin.zsmul_one, ModLin.zsmul_neg_one, Mod.add_zero]
    rw [h1]
    apply ModLin.eval_zero_of_all_zero
    decide
  have hdiag23 : ∀ x y, Pi2_60 A S Mod ψ x y y = Mod.zero := by
    intro x y
    rw [hswap12 y x y, hswap23 y y x, hdiag12 y x, Mod.neg_zero, Mod.neg_zero]
  have hdiag13 : ∀ x y, Pi2_60 A S Mod ψ x y x = Mod.zero := by
    intro x y
    have h := hswap23 x x y
    rw [hdiag12 x y, Mod.neg_zero] at h
    exact h
  exact ⟨hdiag12, hdiag23, hdiag13, hswap12, hswap23⟩

theorem Pi2_isAlt3 {R : Type u} [RingInv60 R] {L : Type v} {M : Type w}
    (A : TextbookLieAlgebra R L) (S : TwoStepSplit A) (Mod : TextbookLieModule R A M)
    (ψ : L → L → L → M) :
    IsAlt3 Mod (Pi2 A S Mod ψ) := by
  have h := Pi2_60_isAlt3 A S Mod ψ
  exact
    { diag₁₂ := fun x z => by unfold Pi2; rw [h.diag₁₂, Mod.smul_zero]
      diag₂₃ := fun x y => by unfold Pi2; rw [h.diag₂₃, Mod.smul_zero]
      diag₁₃ := fun x y => by unfold Pi2; rw [h.diag₁₃, Mod.smul_zero]
      swap₁₂ := fun x y z => by unfold Pi2; rw [h.swap₁₂, Mod.smul_neg]
      swap₂₃ := fun x y z => by unfold Pi2; rw [h.swap₂₃, Mod.smul_neg] }

/-! ### Exact 16-Pattern `Z[S_4]` Reflection Proving `120 · dCE3(Pi2) = 120 · dLeib3` -/

/-- Exact integer weights `120 * w` on `Bool^4` (`false = V`, `true = W`). -/
def avgWeight120 : Bool → Bool → Bool → Bool → Int
  -- 0W
  | false, false, false, false => 5
  -- 1W
  | true,  false, false, false => 2
  | false, true,  false, false => 4
  | false, false, true,  false => 6
  | false, false, false, true  => 8
  -- 2W
  | true,  true,  false, false => 2
  | true,  false, true,  false => 0
  | false, true,  false, true  => 4
  | true,  false, false, true  => 6
  | false, true,  true,  false => 8
  | false, false, true,  true  => 10
  -- 3W
  | true,  true,  true,  false => 0
  | true,  false, true,  true  => -4
  | true,  true,  false, true  => 12
  | false, true,  true,  true  => 12
  -- 4W
  | true,  true,  true,  true  => 5

/-- Atomic terms appearing in `dLeib3` and `dCE3 (Pi2_60)` on a homogeneous 4-tuple. -/
inductive Atom4 where
  | act (r a b c : Fin 4)
  | br (slot : Fin 3) (i j : Fin 4) (u v : Fin 4)
  deriving DecidableEq

/-- Canonicalize a bracket pair `(i, j)` to `(min, max)` with sign, zero if either is in `W`. -/
def brCanon (bs : Fin 4 → Bool) (i j : Fin 4) : Int × (Fin 4 × Fin 4) :=
  if bs i || bs j then (0, (0, 0))
  else if i.val < j.val then (1, (i, j))
  else if j.val < i.val then (-1, (j, i))
  else (0, (0, 0))

/-- Symbolic `dLeib3` on permutation `(p₀, p₁, p₂, p₃)` of `(0, 1, 2, 3)`. -/
def dLeib3Sym (bs : Fin 4 → Bool) (p₀ p₁ p₂ p₃ : Fin 4) : List (Int × Atom4) :=
  let a :=
    [ ( 1, Atom4.act p₀ p₁ p₂ p₃), (-1, Atom4.act p₁ p₀ p₂ p₃),
      ( 1, Atom4.act p₂ p₀ p₁ p₃), (-1, Atom4.act p₃ p₀ p₁ p₂) ]
  let b01 := let (s, (i, j)) := brCanon bs p₀ p₁; [(-s, Atom4.br 0 i j p₂ p₃)]
  let b02 := let (s, (i, j)) := brCanon bs p₀ p₂; [(-s, Atom4.br 1 i j p₁ p₃)]
  let b03 := let (s, (i, j)) := brCanon bs p₀ p₃; [(-s, Atom4.br 2 i j p₁ p₂)]
  let b12 := let (s, (i, j)) := brCanon bs p₁ p₂; [( s, Atom4.br 1 i j p₀ p₃)]
  let b13 := let (s, (i, j)) := brCanon bs p₁ p₃; [( s, Atom4.br 2 i j p₀ p₂)]
  let b23 := let (s, (i, j)) := brCanon bs p₂ p₃; [(-s, Atom4.br 2 i j p₀ p₁)]
  a ++ b01 ++ b02 ++ b03 ++ b12 ++ b13 ++ b23

/-- Symbolic `2 · dCE3(Pi2_60)` on `(0, 1, 2, 3)` with degree vector `bs`. -/
def dCE3Pi2Sym120 (bs : Fin 4 → Bool) : List (Int × Atom4) :=
  let actTerm (sgn : Int) (r a b c : Fin 4) : List (Int × Atom4) :=
    let xs := vec3 a b c
    perms3.map (fun (sp, (u, v, w)) =>
      (2 * sgn * sp * pi2Weight60 (bs (xs u)) (bs (xs v)) (bs (xs w)),
       Atom4.act r (xs u) (xs v) (xs w)))
  let brTerm (sgn : Int) (i j u v : Fin 4) : List (Int × Atom4) :=
    let (sb, (p, q)) := brCanon bs i j
    if sb == 0 then [] else
    -- `(B_{p,q}, u, v)` has degrees `(true, bs u, bs v)`
    let b3 := vec3 true (bs u) (bs v)
    perms3.map (fun (sp, (c0, c1, c2)) =>
      let w60 := pi2Weight60 (b3 c0) (b3 c1) (b3 c2)
      let atom : Atom4 :=
        if c0 == 0 then Atom4.br 0 p q (if c1 == 1 then u else v) (if c2 == 1 then u else v)
        else if c1 == 0 then Atom4.br 1 p q (if c0 == 1 then u else v) (if c2 == 1 then u else v)
        else Atom4.br 2 p q (if c0 == 1 then u else v) (if c1 == 1 then u else v)
      (2 * sgn * sb * sp * w60, atom))
  actTerm 1 0 1 2 3 ++ actTerm (-1) 1 0 2 3 ++ actTerm 1 2 0 1 3 ++ actTerm (-1) 3 0 1 2 ++
  brTerm (-1) 0 1 2 3 ++ brTerm 1 0 2 1 3 ++ brTerm (-1) 0 3 1 2 ++
  brTerm (-1) 1 2 0 3 ++ brTerm 1 1 3 0 2 ++ brTerm (-1) 2 3 0 1

/-- Symbolic `∑_{τ ∈ S₄} sgn(τ) · W₁₂₀(τ) · dLeib3(τ)` on `(0, 1, 2, 3)`. -/
def avgDLeib3Sym120 (bs : Fin 4 → Bool) : List (Int × Atom4) :=
  perms4.flatMap (fun (sp, (p0, p1, p2, p3)) =>
    let wt := avgWeight120 (bs p0) (bs p1) (bs p2) (bs p3)
    if wt == 0 then [] else ModLin.scale (sp * wt) (dLeib3Sym bs p0 p1 p2 p3))

/-- Pure-kernel check: all 16 `Bool^4` degree patterns have total weight `120`. -/
theorem avgWeight120_sum_eq_120 (d0 d1 d2 d3 : Bool) :
    let bs := vec4 d0 d1 d2 d3
    ModLin.intListSum (perms4.map (fun (_, (p0, p1, p2, p3)) => avgWeight120 (bs p0) (bs p1) (bs p2) (bs p3))) = 120 := by
  revert d0 d1 d2 d3
  decide

/-- Fast depth-34 coefficient evaluator for `avgDLeib3Sym120`. -/
def coeffAvg120 (bs : Fin 4 → Bool) (a : Atom4) : Int :=
  ModLin.intListSum (perms4.map (fun (sp, (p0, p1, p2, p3)) =>
    let wt := avgWeight120 (bs p0) (bs p1) (bs p2) (bs p3)
    if wt == 0 then 0 else (sp * wt) * ModLin.coeff (dLeib3Sym bs p0 p1 p2 p3) a))

theorem coeff_avgDLeib3Sym120 (bs : Fin 4 → Bool) (a : Atom4) :
    ModLin.coeff (avgDLeib3Sym120 bs) a = coeffAvg120 bs a := by
  unfold avgDLeib3Sym120 coeffAvg120
  rw [ModLin.coeff_flatMap]
  congr 1
  have hmap : ∀ (ps : List (Int × (Fin 4 × Fin 4 × Fin 4 × Fin 4))),
      ps.map (fun (sp, (p0, p1, p2, p3)) =>
        ModLin.coeff (let wt := avgWeight120 (bs p0) (bs p1) (bs p2) (bs p3)
          if wt == 0 then [] else ModLin.scale (sp * wt) (dLeib3Sym bs p0 p1 p2 p3)) a) =
      ps.map (fun (sp, (p0, p1, p2, p3)) =>
        let wt := avgWeight120 (bs p0) (bs p1) (bs p2) (bs p3)
        if wt == 0 then 0 else (sp * wt) * ModLin.coeff (dLeib3Sym bs p0 p1 p2 p3) a) := by
    intro ps
    induction ps with
    | nil => rfl
    | cons q qs ih =>
      rcases q with ⟨sp, ⟨p0, p1, p2, p3⟩⟩
      simp only [List.map_cons]
      rw [ih]
      congr 1
      cases hwt : (avgWeight120 (bs p0) (bs p1) (bs p2) (bs p3) == 0)
      · simp only [Bool.false_eq_true, ↓reduceIte, ModLin.coeff_scale]
      · simp only [↓reduceIte, ModLin.coeff]
  exact hmap perms4

/-- O(1) predicate characterizing the 60 canonical atoms. -/
def isCanonAtom4 : Atom4 → Bool
  | Atom4.act r a b c => r != a && r != b && r != c && a != b && a != c && b != c
  | Atom4.br _ i j u v => i.val < j.val && u != i && u != j && v != i && v != j && u != v

def actAtoms4 : List Atom4 :=
  perms4.map (fun (_, (p0, p1, p2, p3)) => Atom4.act p0 p1 p2 p3)

def brAtoms4 (s : Fin 3) : List Atom4 :=
  let brPairs : List (Fin 4 × Fin 4 × Fin 4 × Fin 4) :=
    [(0, 1, 2, 3), (0, 1, 3, 2), (0, 2, 1, 3), (0, 2, 3, 1),
     (0, 3, 1, 2), (0, 3, 2, 1), (1, 2, 0, 3), (1, 2, 3, 0),
     (1, 3, 0, 2), (1, 3, 2, 0), (2, 3, 0, 1), (2, 3, 1, 0)]
  brPairs.map (fun (i, j, u, v) => Atom4.br s i j u v)

/-- The exact 60 canonical atoms (24 action permutations + 36 bracket terms). -/
def allAtoms4 : List Atom4 :=
  actAtoms4 ++ brAtoms4 0 ++ brAtoms4 1 ++ brAtoms4 2

theorem isCanonAtom4_act_mem (r a b c : Fin 4) :
    isCanonAtom4 (Atom4.act r a b c) = true → Atom4.act r a b c ∈ actAtoms4 := by
  revert r a b c; decide

theorem isCanonAtom4_br_mem_slot (s : Fin 3) (i j u v : Fin 4) :
    isCanonAtom4 (Atom4.br s i j u v) = true → Atom4.br s i j u v ∈ brAtoms4 s := by
  have h0 : ∀ i j u v : Fin 4, isCanonAtom4 (Atom4.br 0 i j u v) = true → Atom4.br 0 i j u v ∈ brAtoms4 0 := by decide
  have h1 : ∀ i j u v : Fin 4, isCanonAtom4 (Atom4.br 1 i j u v) = true → Atom4.br 1 i j u v ∈ brAtoms4 1 := by decide
  have h2 : ∀ i j u v : Fin 4, isCanonAtom4 (Atom4.br 2 i j u v) = true → Atom4.br 2 i j u v ∈ brAtoms4 2 := by decide
  rcases s with ⟨sv, hs⟩
  match sv with
  | 0 => exact h0 i j u v
  | 1 => exact h1 i j u v
  | 2 => exact h2 i j u v

theorem isCanonAtom4_mem (a : Atom4) (h : isCanonAtom4 a = true) : a ∈ allAtoms4 := by
  unfold allAtoms4
  cases a with
  | act r a b c =>
    have hm := isCanonAtom4_act_mem r a b c h
    simp [hm]
  | br s i j u v =>
    have hm := isCanonAtom4_br_mem_slot s i j u v h
    rcases s with ⟨sv, hs⟩
    match sv with
    | 0 => simp [show (⟨0, hs⟩ : Fin 3) = 0 from rfl] at hm; simp [hm]
    | 1 => simp [show (⟨1, hs⟩ : Fin 3) = 1 from rfl] at hm; simp [hm]
    | 2 => simp [show (⟨2, hs⟩ : Fin 3) = 2 from rfl] at hm; simp [hm]

theorem actAtoms4_coeff_eq (d0 d1 d2 d3 : Bool) :
    let bs := vec4 d0 d1 d2 d3
    ∀ a ∈ actAtoms4, ModLin.coeff (dCE3Pi2Sym120 bs) a = coeffAvg120 bs a := by
  cases d0 <;> cases d1 <;> cases d2 <;> cases d3 <;> decide

theorem brAtoms4_coeff_eq_0 (d0 d1 d2 d3 : Bool) :
    let bs := vec4 d0 d1 d2 d3
    ∀ a ∈ brAtoms4 0, ModLin.coeff (dCE3Pi2Sym120 bs) a = coeffAvg120 bs a := by
  cases d0 <;> cases d1 <;> cases d2 <;> cases d3 <;> decide

theorem brAtoms4_coeff_eq_1 (d0 d1 d2 d3 : Bool) :
    let bs := vec4 d0 d1 d2 d3
    ∀ a ∈ brAtoms4 1, ModLin.coeff (dCE3Pi2Sym120 bs) a = coeffAvg120 bs a := by
  cases d0 <;> cases d1 <;> cases d2 <;> cases d3 <;> decide

theorem brAtoms4_coeff_eq_2 (d0 d1 d2 d3 : Bool) :
    let bs := vec4 d0 d1 d2 d3
    ∀ a ∈ brAtoms4 2, ModLin.coeff (dCE3Pi2Sym120 bs) a = coeffAvg120 bs a := by
  cases d0 <;> cases d1 <;> cases d2 <;> cases d3 <;> decide

theorem allAtoms4_coeff_eq (d0 d1 d2 d3 : Bool) :
    let bs := vec4 d0 d1 d2 d3
    ∀ a ∈ allAtoms4, ModLin.coeff (dCE3Pi2Sym120 bs) a = coeffAvg120 bs a := by
  dsimp only
  intro a ha
  unfold allAtoms4 at ha
  simp only [List.mem_append] at ha
  rcases ha with ((h | h) | h) | h
  · exact actAtoms4_coeff_eq d0 d1 d2 d3 a h
  · exact brAtoms4_coeff_eq_0 d0 d1 d2 d3 a h
  · exact brAtoms4_coeff_eq_1 d0 d1 d2 d3 a h
  · exact brAtoms4_coeff_eq_2 d0 d1 d2 d3 a h

theorem dCE3Pi2Sym120_atoms_canon (d0 d1 d2 d3 : Bool) :
    let bs := vec4 d0 d1 d2 d3
    ∀ p ∈ dCE3Pi2Sym120 bs, isCanonAtom4 p.2 = true := by
  cases d0 <;> cases d1 <;> cases d2 <;> cases d3 <;> decide

theorem dLeib3Sym_nonzero_atoms_canon (d0 d1 d2 d3 : Bool) :
    let bs := vec4 d0 d1 d2 d3
    ∀ q ∈ perms4, ∀ p ∈ dLeib3Sym bs q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2,
      p.1 ≠ 0 → isCanonAtom4 p.2 = true := by
  cases d0 <;> cases d1 <;> cases d2 <;> cases d3 <;> decide

/-- Pure-kernel check: across ALL `16` homogeneous `(V/W)^4` degree patterns,
    every atomic `M`-term has the exact same integer coefficient in
    `2 · dCE3(Pi2_60)` and `∑_{τ ∈ S₄} sgn(τ) · W₁₂₀(τ) · dLeib3(τ)`! -/
theorem symbolic_Z_S4_identity_all16 (d0 d1 d2 d3 : Bool) :
    let bs := vec4 d0 d1 d2 d3
    let l₁ := dCE3Pi2Sym120 bs
    let l₂ := avgDLeib3Sym120 bs
    ∀ a ∈ (l₁ ++ l₂).map Prod.snd, ModLin.coeff l₁ a = ModLin.coeff l₂ a := by
  dsimp only
  intro a _
  let bs := vec4 d0 d1 d2 d3
  rw [coeff_avgDLeib3Sym120]
  by_cases ha : a ∈ allAtoms4
  · exact allAtoms4_coeff_eq d0 d1 d2 d3 a ha
  · have h1 : ModLin.coeff (dCE3Pi2Sym120 bs) a = 0 := by
      have hmem := dCE3Pi2Sym120_atoms_canon d0 d1 d2 d3
      suffices ∀ l : List (Int × Atom4), (∀ p ∈ l, isCanonAtom4 p.2 = true) → ModLin.coeff l a = 0 from
        this _ hmem
      intro l hl
      induction l with
      | nil => rfl
      | cons p ps ih =>
        rcases p with ⟨c, b⟩
        have hb : b ≠ a := fun heq => ha (heq ▸ isCanonAtom4_mem b (hl (c, b) (List.mem_cons_self ..)))
        simp only [ModLin.coeff, hb, ↓reduceIte, Int.zero_add]
        exact ih (fun q hq => hl q (List.mem_cons_of_mem _ hq))
    have h2 : coeffAvg120 bs a = 0 := by
      have hmem := dLeib3Sym_nonzero_atoms_canon d0 d1 d2 d3
      have hzero_sym : ∀ q ∈ perms4, ModLin.coeff (dLeib3Sym bs q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) a = 0 := by
        intro q hq
        have hq' := hmem q hq
        suffices ∀ l : List (Int × Atom4), (∀ p ∈ l, p.1 ≠ 0 → isCanonAtom4 p.2 = true) → ModLin.coeff l a = 0 from
          this _ hq'
        intro l hl
        induction l with
        | nil => rfl
        | cons p ps ih =>
          rcases p with ⟨c, b⟩
          simp only [ModLin.coeff]
          have hterm : (if b = a then c else 0) = 0 := by
            by_cases hba : b = a
            · subst hba
              by_cases hc : c = 0
              · subst hc; simp
              · exfalso; exact ha (isCanonAtom4_mem b (hl (c, b) (List.mem_cons_self ..) hc))
            · simp [hba]
          rw [hterm, Int.zero_add]
          exact ih (fun r hr => hl r (List.mem_cons_of_mem _ hr))
      unfold coeffAvg120
      suffices ∀ ps : List (Int × (Fin 4 × Fin 4 × Fin 4 × Fin 4)), (∀ q ∈ ps, q ∈ perms4) →
          ModLin.intListSum (ps.map (fun (sp, (p0, p1, p2, p3)) =>
            let wt := avgWeight120 (bs p0) (bs p1) (bs p2) (bs p3)
            if wt == 0 then 0 else (sp * wt) * ModLin.coeff (dLeib3Sym bs p0 p1 p2 p3) a)) = 0 from
        this perms4 (fun _ h => h)
      intro ps hps
      induction ps with
      | nil => rfl
      | cons q qs ih =>
        rcases q with ⟨sp, ⟨p0, p1, p2, p3⟩⟩
        simp only [List.map_cons, ModLin.intListSum]
        rw [hzero_sym _ (hps _ (List.mem_cons_self ..)), Int.mul_zero]
        have hz0 : (if (avgWeight120 (bs p0) (bs p1) (bs p2) (bs p3) == 0) = true then (0 : Int) else 0) = 0 := by
          split <;> rfl
        rw [hz0, Int.zero_add]
        exact ih (fun r hr => hps r (List.mem_cons_of_mem _ hr))
    rw [h1, h2]

/-- Evaluate an `Atom4` in `M` for a concrete homogeneous 4-tuple `xs : Fin 4 → L`. -/
def evalAtom4 {R : Type u} [CommRing R] {L : Type v} {M : Type w}
    (A : TextbookLieAlgebra R L) (Mod : TextbookLieModule R A M)
    (ψ : L → L → L → M) (xs : Fin 4 → L) : Atom4 → M
  | Atom4.act r a b c => Mod.act (xs r) (ψ (xs a) (xs b) (xs c))
  | Atom4.br ⟨0, _⟩ i j u v => ψ (A.bracket (xs i) (xs j)) (xs u) (xs v)
  | Atom4.br ⟨1, _⟩ i j u v => ψ (xs u) (A.bracket (xs i) (xs j)) (xs v)
  | Atom4.br ⟨2, _⟩ i j u v => ψ (xs u) (xs v) (A.bracket (xs i) (xs j))

/-- A vector `x` is homogeneous of degree `b` (`false = V`, `true = W`). -/
def IsHom {R : Type u} [CommRing R] {L : Type v} {A : TextbookLieAlgebra R L}
    (S : TwoStepSplit A) (b : Bool) (x : L) : Prop :=
  projDeg S b x = x

theorem projDeg_isHom {R : Type u} [CommRing R] {L : Type v} {A : TextbookLieAlgebra R L}
    (S : TwoStepSplit A) (b : Bool) (x : L) : IsHom S b (projDeg S b x) := by
  cases b <;> simp [IsHom, projDeg, S.projV_idemp, S.projW_idemp]

theorem projDeg_other_zero {R : Type u} [CommRing R] {L : Type v} {A : TextbookLieAlgebra R L}
    (S : TwoStepSplit A) (b : Bool) {x : L} (hx : IsHom S b x) :
    projDeg S (!b) x = A.zero := by
  cases b
  · change S.projV x = x at hx
    change S.projW x = A.zero
    rw [← hx]
    exact S.projW_projV x
  · change S.projW x = x at hx
    change S.projV x = A.zero
    rw [← hx]
    exact S.projV_projW x

theorem bracket_hom_eq_zero_of_W {R : Type u} [CommRing R] {L : Type v}
    {A : TextbookLieAlgebra R L} (S : TwoStepSplit A) {b₁ b₂ : Bool} {x y : L}
    (hx : IsHom S b₁ x) (hy : IsHom S b₂ y) (h : (b₁ || b₂) = true) :
    A.bracket x y = A.zero := by
  cases b₁ <;> cases b₂
  · simp at h
  · simp only [IsHom, projDeg, ↓reduceIte] at hy
    rw [← hy, S.bracket_projW_right]
  · simp only [IsHom, projDeg, ↓reduceIte] at hx
    rw [← hx, S.bracket_projW_left]
  · simp only [IsHom, projDeg, ↓reduceIte] at hx
    rw [← hx, S.bracket_projW_left]

theorem triadd_zero_1 {R : Type u} [CommRing R] {L : Type v} {M : Type w}
    {A : TextbookLieAlgebra R L} {Mod : TextbookLieModule R A M}
    {ψ : L → L → L → M} (hψ : IsTriadditive A Mod ψ) (b c : L) :
    ψ A.zero b c = Mod.zero := by
  have h : Mod.add (ψ A.zero b c) (ψ A.zero b c) = Mod.add (ψ A.zero b c) Mod.zero := by
    rw [← hψ.add₁, A.zero_add, Mod.add_zero]
  exact Mod.add_left_cancel h

theorem triadd_zero_2 {R : Type u} [CommRing R] {L : Type v} {M : Type w}
    {A : TextbookLieAlgebra R L} {Mod : TextbookLieModule R A M}
    {ψ : L → L → L → M} (hψ : IsTriadditive A Mod ψ) (a c : L) :
    ψ a A.zero c = Mod.zero := by
  have h : Mod.add (ψ a A.zero c) (ψ a A.zero c) = Mod.add (ψ a A.zero c) Mod.zero := by
    rw [← hψ.add₂, A.zero_add, Mod.add_zero]
  exact Mod.add_left_cancel h

theorem triadd_zero_3 {R : Type u} [CommRing R] {L : Type v} {M : Type w}
    {A : TextbookLieAlgebra R L} {Mod : TextbookLieModule R A M}
    {ψ : L → L → L → M} (hψ : IsTriadditive A Mod ψ) (a b : L) :
    ψ a b A.zero = Mod.zero := by
  have h : Mod.add (ψ a b A.zero) (ψ a b A.zero) = Mod.add (ψ a b A.zero) Mod.zero := by
    rw [← hψ.add₃, A.zero_add, Mod.add_zero]
  exact Mod.add_left_cancel h

theorem triadd_neg_1 {R : Type u} [CommRing R] {L : Type v} {M : Type w}
    {A : TextbookLieAlgebra R L} {Mod : TextbookLieModule R A M}
    {ψ : L → L → L → M} (hψ : IsTriadditive A Mod ψ) (a b c : L) :
    ψ (A.neg a) b c = Mod.neg (ψ a b c) := by
  symm
  apply Mod.neg_eq_of_add_eq_zero
  rw [← hψ.add₁, A.add_neg_cancel, triadd_zero_1 hψ]

theorem triadd_neg_2 {R : Type u} [CommRing R] {L : Type v} {M : Type w}
    {A : TextbookLieAlgebra R L} {Mod : TextbookLieModule R A M}
    {ψ : L → L → L → M} (hψ : IsTriadditive A Mod ψ) (a b c : L) :
    ψ a (A.neg b) c = Mod.neg (ψ a b c) := by
  symm
  apply Mod.neg_eq_of_add_eq_zero
  rw [← hψ.add₂, A.add_neg_cancel, triadd_zero_2 hψ]

theorem triadd_neg_3 {R : Type u} [CommRing R] {L : Type v} {M : Type w}
    {A : TextbookLieAlgebra R L} {Mod : TextbookLieModule R A M}
    {ψ : L → L → L → M} (hψ : IsTriadditive A Mod ψ) (a b c : L) :
    ψ a b (A.neg c) = Mod.neg (ψ a b c) := by
  symm
  apply Mod.neg_eq_of_add_eq_zero
  rw [← hψ.add₃, A.add_neg_cancel, triadd_zero_3 hψ]

/-- Helper: if any entry of `vec3 a b c` is `A.zero`, then `pi2Hom60` vanishes. -/
theorem pi2Hom60_zero_of_zero {R : Type u} [CommRing R] {L : Type v} {M : Type w}
    (A : TextbookLieAlgebra R L) (Mod : TextbookLieModule R A M)
    (ψ : L → L → L → M) (hψ : IsTriadditive A Mod ψ)
    (b₀ b₁ b₂ : Bool) {x₀ x₁ x₂ : L}
    (hz : x₀ = A.zero ∨ x₁ = A.zero ∨ x₂ = A.zero) :
    pi2Hom60 A Mod ψ b₀ b₁ b₂ x₀ x₁ x₂ = Mod.zero := by
  unfold pi2Hom60
  have h0 : ∀ s : Int, ∀ t : Fin 3 × Fin 3 × Fin 3, (s, t) ∈ perms3 →
      ψ (vec3 x₀ x₁ x₂ t.1) (vec3 x₀ x₁ x₂ t.2.1) (vec3 x₀ x₁ x₂ t.2.2) = Mod.zero := by
    intro s ⟨i, j, k⟩ hmem
    simp only [perms3, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h | h | h | h | h <;>
      cases h <;>
      rcases hz with rfl | rfl | rfl <;>
      first | exact triadd_zero_1 hψ _ _ | exact triadd_zero_2 hψ _ _ | exact triadd_zero_3 hψ _ _
  -- Evaluate the 6-element list directly!
  simp only [perms3, List.map, ModLin.eval]
  have h1 := h0 1 (0, 1, 2) (by decide)
  have h2 := h0 (-1) (0, 2, 1) (by decide)
  have h3 := h0 (-1) (1, 0, 2) (by decide)
  have h4 := h0 1 (1, 2, 0) (by decide)
  have h5 := h0 1 (2, 0, 1) (by decide)
  have h6 := h0 (-1) (2, 1, 0) (by decide)
  rw [h1, h2, h3, h4, h5, h6]
  simp only [ModLin.zsmul_mod_zero, Mod.zero_add]

/-- On homogeneous inputs `(x₀, x₁, x₂)` of degrees `(d₀, d₁, d₂)`, `Pi2_60` collapses
    to the single homogeneous component `pi2Hom60`. -/
theorem Pi2_60_hom {R : Type u} [CommRing R] {L : Type v} {M : Type w}
    (A : TextbookLieAlgebra R L) (S : TwoStepSplit A) (Mod : TextbookLieModule R A M)
    (ψ : L → L → L → M) (hψ : IsTriadditive A Mod ψ)
    {d₀ d₁ d₂ : Bool} {x₀ x₁ x₂ : L}
    (h0 : IsHom S d₀ x₀) (h1 : IsHom S d₁ x₁) (h2 : IsHom S d₂ x₂) :
    Pi2_60 A S Mod ψ x₀ x₁ x₂ = pi2Hom60 A Mod ψ d₀ d₁ d₂ x₀ x₁ x₂ := by
  have hzero_term : ∀ b₀ b₁ b₂, (b₀ ≠ d₀ ∨ b₁ ≠ d₁ ∨ b₂ ≠ d₂) →
      pi2Hom60 A Mod ψ b₀ b₁ b₂ (projDeg S b₀ x₀) (projDeg S b₁ x₁) (projDeg S b₂ x₂) = Mod.zero := by
    intro b₀ b₁ b₂ hne
    apply pi2Hom60_zero_of_zero A Mod ψ hψ
    rcases hne with hb0 | hb1 | hb2
    · left
      have hnot : b₀ = !d₀ := by cases b₀ <;> cases d₀ <;> simp_all
      rw [hnot]; exact projDeg_other_zero S d₀ h0
    · right; left
      have hnot : b₁ = !d₁ := by cases b₁ <;> cases d₁ <;> simp_all
      rw [hnot]; exact projDeg_other_zero S d₁ h1
    · right; right
      have hnot : b₂ = !d₂ := by cases b₂ <;> cases d₂ <;> simp_all
      rw [hnot]; exact projDeg_other_zero S d₂ h2
  have hterm : ∀ b₀ b₁ b₂,
      pi2Hom60 A Mod ψ b₀ b₁ b₂ (projDeg S b₀ x₀) (projDeg S b₁ x₁) (projDeg S b₂ x₂) =
      if b₀ = d₀ ∧ b₁ = d₁ ∧ b₂ = d₂ then pi2Hom60 A Mod ψ d₀ d₁ d₂ x₀ x₁ x₂ else Mod.zero := by
    intro b₀ b₁ b₂
    by_cases heq : b₀ = d₀ ∧ b₁ = d₁ ∧ b₂ = d₂
    · rcases heq with ⟨rfl, rfl, rfl⟩
      simp only [and_self, ↓reduceIte]
      rw [h0, h1, h2]
    · simp only [heq, ↓reduceIte]
      apply hzero_term
      by_cases hb0 : b₀ = d₀
      · by_cases hb1 : b₁ = d₁
        · right; right; intro hb2; exact heq ⟨hb0, hb1, hb2⟩
        · right; left; exact hb1
      · left; exact hb0
  unfold Pi2_60
  simp only [List.map, ModLin.eval, ModLin.zsmul_one, hterm]
  cases d₀ <;> cases d₁ <;> cases d₂ <;>
    simp only [Bool.false_eq_true, Bool.true_eq_false, and_self, and_false, false_and, ↓reduceIte,
               Mod.zero_add, Mod.add_zero]

/-- Helper: `evalAtom4` on `dLeib3Sym` equals `dLeib3` for homogeneous inputs. -/
theorem eval_dLeib3Sym {R : Type u} [CommRing R] {L : Type v} {M : Type w}
    (A : TextbookLieAlgebra R L) (S : TwoStepSplit A) (Mod : TextbookLieModule R A M)
    (ψ : L → L → L → M) (hψ : IsTriadditive A Mod ψ)
    {d₀ d₁ d₂ d₃ : Bool} {x₀ x₁ x₂ x₃ : L}
    (h0 : IsHom S d₀ x₀) (h1 : IsHom S d₁ x₁) (h2 : IsHom S d₂ x₂) (h3 : IsHom S d₃ x₃)
    (p₀ p₁ p₂ p₃ : Fin 4) :
    ModLin.eval Mod (dLeib3Sym (vec4 d₀ d₁ d₂ d₃) p₀ p₁ p₂ p₃)
      (evalAtom4 A Mod ψ (vec4 x₀ x₁ x₂ x₃)) =
    dLeib3 A Mod ψ (vec4 x₀ x₁ x₂ x₃ p₀) (vec4 x₀ x₁ x₂ x₃ p₁)
      (vec4 x₀ x₁ x₂ x₃ p₂) (vec4 x₀ x₁ x₂ x₃ p₃) := by
  let bs := vec4 d₀ d₁ d₂ d₃
  let xs := vec4 x₀ x₁ x₂ x₃
  have hhom : ∀ i : Fin 4, IsHom S (bs i) (xs i) := by
    intro ⟨i, hi⟩; match i with | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | 3 => exact h3
  have hbr0 : ∀ i j u v : Fin 4,
      ModLin.zsmul Mod (-(brCanon bs i j).1)
        (ψ (A.bracket (xs (brCanon bs i j).2.1) (xs (brCanon bs i j).2.2)) (xs u) (xs v)) =
      Mod.neg (ψ (A.bracket (xs i) (xs j)) (xs u) (xs v)) := by
    intro i j u v
    unfold brCanon
    cases hW : (bs i || bs j)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hlt : i.val < j.val
      · simp only [hlt, ↓reduceIte, ModLin.zsmul_neg_one]
      · simp only [hlt, ↓reduceIte]
        by_cases hgt : j.val < i.val
        · simp only [hgt, ↓reduceIte, Int.neg_neg, ModLin.zsmul_one]
          rw [A.bracket_antisymm (xs i) (xs j), triadd_neg_1 hψ, Mod.neg_neg]
        · have heq : i = j := Fin.ext (by omega)
          subst heq
          simp only [hgt, ↓reduceIte, Int.neg_zero, ModLin.zsmul_zero, A.bracket_self,
                     triadd_zero_1 hψ, Mod.neg_zero]
    · simp only [↓reduceIte, Int.neg_zero, ModLin.zsmul_zero]
      rw [bracket_hom_eq_zero_of_W S (hhom i) (hhom j) hW, triadd_zero_1 hψ, Mod.neg_zero]
  have hbr1 : ∀ (sgn : Int) (i j u v : Fin 4),
      ModLin.zsmul Mod (sgn * (brCanon bs i j).1)
        (ψ (xs u) (A.bracket (xs (brCanon bs i j).2.1) (xs (brCanon bs i j).2.2)) (xs v)) =
      ModLin.zsmul Mod sgn (ψ (xs u) (A.bracket (xs i) (xs j)) (xs v)) := by
    intro sgn i j u v
    unfold brCanon
    cases hW : (bs i || bs j)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hlt : i.val < j.val
      · simp only [hlt, ↓reduceIte, Int.mul_one]
      · simp only [hlt, ↓reduceIte]
        by_cases hgt : j.val < i.val
        · simp only [hgt, ↓reduceIte]
          rw [ModLin.zsmul_mul, ModLin.zsmul_neg_one, A.bracket_antisymm (xs i) (xs j),
              triadd_neg_2 hψ, ModLin.zsmul_mod_neg]
        · have heq : i = j := Fin.ext (by omega)
          subst heq
          simp only [hgt, ↓reduceIte, Int.mul_zero, A.bracket_self,
                     triadd_zero_2 hψ, ModLin.zsmul_mod_zero]
    · simp only [↓reduceIte, Int.mul_zero, ModLin.zsmul_zero]
      rw [bracket_hom_eq_zero_of_W S (hhom i) (hhom j) hW, triadd_zero_2 hψ, ModLin.zsmul_mod_zero]
  have hbr2 : ∀ (sgn : Int) (i j u v : Fin 4),
      ModLin.zsmul Mod (sgn * (brCanon bs i j).1)
        (ψ (xs u) (xs v) (A.bracket (xs (brCanon bs i j).2.1) (xs (brCanon bs i j).2.2))) =
      ModLin.zsmul Mod sgn (ψ (xs u) (xs v) (A.bracket (xs i) (xs j))) := by
    intro sgn i j u v
    unfold brCanon
    cases hW : (bs i || bs j)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hlt : i.val < j.val
      · simp only [hlt, ↓reduceIte, Int.mul_one]
      · simp only [hlt, ↓reduceIte]
        by_cases hgt : j.val < i.val
        · simp only [hgt, ↓reduceIte]
          rw [ModLin.zsmul_mul, ModLin.zsmul_neg_one, A.bracket_antisymm (xs i) (xs j),
              triadd_neg_3 hψ, ModLin.zsmul_mod_neg]
        · have heq : i = j := Fin.ext (by omega)
          subst heq
          simp only [hgt, ↓reduceIte, Int.mul_zero, A.bracket_self,
                     triadd_zero_3 hψ, ModLin.zsmul_mod_zero]
    · simp only [↓reduceIte, Int.mul_zero, ModLin.zsmul_zero]
      rw [bracket_hom_eq_zero_of_W S (hhom i) (hhom j) hW, triadd_zero_3 hψ, ModLin.zsmul_mod_zero]
  unfold dLeib3Sym dLeib3
  simp only [ModLin.eval_append, ModLin.eval, evalAtom4, ModLin.zsmul_one, ModLin.zsmul_neg_one,
             Mod.add_zero]
  have hb01 := hbr0 p₀ p₁ p₂ p₃
  have hb02 := hbr1 (-1) p₀ p₂ p₁ p₃
  have hb03 := hbr2 (-1) p₀ p₃ p₁ p₂
  have hb12 := hbr1 1 p₁ p₂ p₀ p₃
  have hb13 := hbr2 1 p₁ p₃ p₀ p₂
  have hb23 := hbr2 (-1) p₂ p₃ p₀ p₁
  simp only [Int.one_mul, Int.neg_one_mul, ModLin.zsmul_one, ModLin.zsmul_neg_one] at hb02 hb03 hb12 hb13 hb23
  rw [hb01, hb02, hb03, hb12, hb13, hb23]
  simp only [Mod.add_assoc]
  rfl

/-- Helper: `evalAtom4` on `dCE3Pi2Sym120` equals `2 • dCE3(Pi2_60)` on homogeneous inputs. -/
theorem eval_dCE3Pi2Sym120 {R : Type u} [CommRing R] {L : Type v} {M : Type w}
    (A : TextbookLieAlgebra R L) (S : TwoStepSplit A) (Mod : TextbookLieModule R A M)
    (ψ : L → L → L → M) (hψ : IsTriadditive A Mod ψ)
    {d₀ d₁ d₂ d₃ : Bool} {x₀ x₁ x₂ x₃ : L}
    (h0 : IsHom S d₀ x₀) (h1 : IsHom S d₁ x₁) (h2 : IsHom S d₂ x₂) (h3 : IsHom S d₃ x₃) :
    ModLin.eval Mod (dCE3Pi2Sym120 (vec4 d₀ d₁ d₂ d₃)) (evalAtom4 A Mod ψ (vec4 x₀ x₁ x₂ x₃)) =
    ModLin.zsmul Mod 2 (dCE3 A Mod (Pi2_60 A S Mod ψ) x₀ x₁ x₂ x₃) := by
  let bs := vec4 d₀ d₁ d₂ d₃
  let xs := vec4 x₀ x₁ x₂ x₃
  have hhom : ∀ i : Fin 4, IsHom S (bs i) (xs i) := by
    intro ⟨i, hi⟩; match i with | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | 3 => exact h3
  have hact : ∀ (sgn : Int) (r a b c : Fin 4),
      ModLin.eval Mod
        (perms3.map (fun (sp, (u, v, w)) =>
          (2 * sgn * sp * pi2Weight60 (bs (vec3 a b c u)) (bs (vec3 a b c v)) (bs (vec3 a b c w)),
           Atom4.act r (vec3 a b c u) (vec3 a b c v) (vec3 a b c w))))
        (evalAtom4 A Mod ψ xs) =
      ModLin.zsmul Mod (2 * sgn) (Mod.act (xs r) (Pi2_60 A S Mod ψ (xs a) (xs b) (xs c))) := by
    intro sgn r a b c
    rw [Pi2_60_hom A S Mod ψ hψ (hhom a) (hhom b) (hhom c)]
    unfold pi2Hom60
    rw [ModLin.act_eval, ← ModLin.eval_scale]
    simp only [ModLin.scale, perms3, List.map, ModLin.eval, evalAtom4, vec3, Int.mul_assoc]
  have hbr : ∀ (sgn : Int) (i j u v : Fin 4), i.val < j.val →
      ModLin.eval Mod
        (let (sb, (p, q)) := brCanon bs i j
         if sb == 0 then [] else
         let b3 := vec3 true (bs u) (bs v)
         perms3.map (fun (sp, (c0, c1, c2)) =>
           let w60 := pi2Weight60 (b3 c0) (b3 c1) (b3 c2)
           let atom : Atom4 :=
             if c0 == 0 then Atom4.br 0 p q (if c1 == 1 then u else v) (if c2 == 1 then u else v)
             else if c1 == 0 then Atom4.br 1 p q (if c0 == 1 then u else v) (if c2 == 1 then u else v)
             else Atom4.br 2 p q (if c0 == 1 then u else v) (if c1 == 1 then u else v)
           (2 * sgn * sb * sp * w60, atom)))
        (evalAtom4 A Mod ψ xs) =
      ModLin.zsmul Mod (2 * sgn) (Pi2_60 A S Mod ψ (A.bracket (xs i) (xs j)) (xs u) (xs v)) := by
    intro sgn i j u v hij
    have hbrHom : IsHom S true (A.bracket (xs i) (xs j)) := S.bracket_in_W (xs i) (xs j)
    rw [Pi2_60_hom A S Mod ψ hψ hbrHom (hhom u) (hhom v)]
    unfold brCanon
    cases hW : (bs i || bs j)
    · simp only [Bool.false_eq_true, hij, ↓reduceIte]
      have h10 : ((1 : Int) == 0) = false := by decide
      simp only [h10, Bool.false_eq_true, ↓reduceIte]
      unfold pi2Hom60
      rw [← ModLin.eval_scale]
      simp only [ModLin.scale, perms3, List.map, ModLin.eval, evalAtom4, vec3,
                 Int.mul_one, Int.mul_assoc]
      rfl
    · simp only [↓reduceIte, beq_self_eq_true, ModLin.eval_nil]
      rw [bracket_hom_eq_zero_of_W S (hhom i) (hhom j) hW,
          pi2Hom60_zero_of_zero A Mod ψ hψ _ _ _ (Or.inl rfl), ModLin.zsmul_mod_zero]
  unfold dCE3Pi2Sym120 dCE3
  simp only [ModLin.eval_append]
  rw [hact 1 0 1 2 3, hact (-1) 1 0 2 3, hact 1 2 0 1 3, hact (-1) 3 0 1 2,
      hbr (-1) 0 1 2 3 (by decide), hbr 1 0 2 1 3 (by decide), hbr (-1) 0 3 1 2 (by decide),
      hbr (-1) 1 2 0 3 (by decide), hbr 1 1 3 0 2 (by decide), hbr (-1) 2 3 0 1 (by decide)]
  simp only [xs, vec4, ModLin.zsmul_mod_add, ModLin.zsmul_mod_neg, ModLin.zsmul_neg,
             Int.mul_one, Int.mul_neg, Mod.add_assoc]

/-- Helper: `IsAlt4` turns `dLeib3 ψ (p₀, p₁, p₂, p₃)` into `sgn(p) • dLeib3 ψ (0, 1, 2, 3)`
    for every permutation `(s, (p₀, p₁, p₂, p₃)) ∈ perms4`. -/
theorem isAlt4_perm4 {R : Type u} [CommRing R] {L : Type v} {M : Type w}
    {A : TextbookLieAlgebra R L} {Mod : TextbookLieModule R A M}
    {ω : L → L → L → L → M} (halt : IsAlt4 Mod ω) (x₀ x₁ x₂ x₃ : L) :
    ∀ s p₀ p₁ p₂ p₃, (s, (p₀, p₁, p₂, p₃)) ∈ perms4 →
      ω (vec4 x₀ x₁ x₂ x₃ p₀) (vec4 x₀ x₁ x₂ x₃ p₁) (vec4 x₀ x₁ x₂ x₃ p₂) (vec4 x₀ x₁ x₂ x₃ p₃) =
      ModLin.zsmul Mod s (ω x₀ x₁ x₂ x₃) := by
  have s12 := halt.swap₁₂
  have s23 := halt.swap₂₃
  have s34 := halt.swap₃₄
  intro s p₀ p₁ p₂ p₃ hmem
  simp only [perms4, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h |
                   h | h | h | h | h | h | h | h | h | h | h | h <;>
    cases h <;>
    simp only [vec4, ModLin.zsmul_one, ModLin.zsmul_neg_one]
  · rw [s34]
  · rw [s23]
  · rw [s34, s23, Mod.neg_neg]
  · rw [s23, s34, Mod.neg_neg]
  · rw [s23, s34, s23, Mod.neg_neg]
  · rw [s12]
  · rw [s12, s34, Mod.neg_neg]
  · rw [s23, s12, Mod.neg_neg]
  · rw [s34, s23, s12, Mod.neg_neg]
  · rw [s23, s12, s34, Mod.neg_neg]
  · rw [s23, s34, s23, s12, Mod.neg_neg, Mod.neg_neg]
  · rw [s12, s23, Mod.neg_neg]
  · rw [s12, s34, s23, Mod.neg_neg]
  · rw [s12, s23, s12, Mod.neg_neg]
  · rw [s12, s34, s23, s12, Mod.neg_neg, Mod.neg_neg]
  · rw [s23, s12, s34, s23, Mod.neg_neg, Mod.neg_neg]
  · rw [s23, s12, s34, s23, s12, Mod.neg_neg, Mod.neg_neg]
  · rw [s12, s23, s34, Mod.neg_neg]
  · rw [s12, s23, s34, s23, Mod.neg_neg, Mod.neg_neg]
  · rw [s12, s23, s12, s34, Mod.neg_neg, Mod.neg_neg]
  · rw [s12, s23, s34, s23, s12, Mod.neg_neg, Mod.neg_neg]
  · rw [s12, s23, s12, s34, s23, Mod.neg_neg, Mod.neg_neg]
  · rw [s12, s23, s12, s34, s23, s12, Mod.neg_neg, Mod.neg_neg, Mod.neg_neg]

/-- Helper: `evalAtom4` on `avgDLeib3Sym120` equals `120 • dLeib3 ψ x₀ x₁ x₂ x₃`
    whenever `dLeib3 ψ` is alternating. -/
theorem eval_avgDLeib3Sym120 {R : Type u} [CommRing R] {L : Type v} {M : Type w}
    (A : TextbookLieAlgebra R L) (S : TwoStepSplit A) (Mod : TextbookLieModule R A M)
    (ψ : L → L → L → M) (hψ : IsTriadditive A Mod ψ)
    (hrel : IsAlt4 Mod (dLeib3 A Mod ψ))
    {d₀ d₁ d₂ d₃ : Bool} {x₀ x₁ x₂ x₃ : L}
    (h0 : IsHom S d₀ x₀) (h1 : IsHom S d₁ x₁) (h2 : IsHom S d₂ x₂) (h3 : IsHom S d₃ x₃) :
    ModLin.eval Mod (avgDLeib3Sym120 (vec4 d₀ d₁ d₂ d₃)) (evalAtom4 A Mod ψ (vec4 x₀ x₁ x₂ x₃)) =
    ModLin.zsmul Mod 120 (dLeib3 A Mod ψ x₀ x₁ x₂ x₃) := by
  let bs := vec4 d₀ d₁ d₂ d₃
  let xs := vec4 x₀ x₁ x₂ x₃
  let m0 := dLeib3 A Mod ψ x₀ x₁ x₂ x₃
  have hflat : ∀ (ps : List (Int × (Fin 4 × Fin 4 × Fin 4 × Fin 4))),
      (∀ q ∈ ps, q ∈ perms4) →
      ModLin.eval Mod
        (ps.flatMap (fun (sp, (p0, p1, p2, p3)) =>
          let wt := avgWeight120 (bs p0) (bs p1) (bs p2) (bs p3)
          if wt == 0 then [] else ModLin.scale (sp * wt) (dLeib3Sym bs p0 p1 p2 p3)))
        (evalAtom4 A Mod ψ xs) =
      ModLin.zsmul Mod
        (ModLin.intListSum (ps.map (fun (_, (p0, p1, p2, p3)) => avgWeight120 (bs p0) (bs p1) (bs p2) (bs p3))))
        m0 := by
    intro ps hsub
    induction ps with
    | nil => simp only [List.flatMap_nil, List.map_nil, ModLin.intListSum, ModLin.eval_nil, ModLin.zsmul_zero]
    | cons q qs ih =>
      rcases q with ⟨sp, ⟨p0, p1, p2, p3⟩⟩
      have hq : (sp, (p0, p1, p2, p3)) ∈ perms4 := hsub _ (List.mem_cons_self ..)
      have hqs : ∀ q' ∈ qs, q' ∈ perms4 := fun q' h' => hsub q' (List.mem_cons_of_mem _ h')
      simp only [List.flatMap_cons, List.map_cons, ModLin.intListSum, ModLin.eval_append, ih hqs,
                 ModLin.zsmul_add]
      congr 1
      cases hbeq : (avgWeight120 (bs p0) (bs p1) (bs p2) (bs p3) == 0)
      · simp only [Bool.false_eq_true, ↓reduceIte, ModLin.eval_scale]
        rw [eval_dLeib3Sym A S Mod ψ hψ h0 h1 h2 h3 p0 p1 p2 p3,
            isAlt4_perm4 hrel x₀ x₁ x₂ x₃ sp p0 p1 p2 p3 hq,
            ← ModLin.zsmul_mul]
        have hsp2 : sp * sp = 1 := by
          simp only [perms4, List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with h | h | h | h | h | h | h | h | h | h | h | h |
                         h | h | h | h | h | h | h | h | h | h | h | h <;> cases h <;> decide
        have hmul : sp * avgWeight120 (bs p0) (bs p1) (bs p2) (bs p3) * sp =
            avgWeight120 (bs p0) (bs p1) (bs p2) (bs p3) := by
          rw [Int.mul_comm (sp * avgWeight120 (bs p0) (bs p1) (bs p2) (bs p3)) sp,
              ← Int.mul_assoc, hsp2, Int.one_mul]
        rw [hmul]
      · have hwt : avgWeight120 (bs p0) (bs p1) (bs p2) (bs p3) = 0 := beq_iff_eq.mp hbeq
        simp only [↓reduceIte, ModLin.eval_nil, hwt, ModLin.zsmul_zero]
  unfold avgDLeib3Sym120
  rw [hflat perms4 (fun _ h => h), avgWeight120_sum_eq_120 d₀ d₁ d₂ d₃]

/-- Core homogeneous coboundary identity: `2 · dCE3(Pi2_60 ψ) = 120 · dLeib3(ψ)` on
    every homogeneous 4-tuple `(x₀, x₁, x₂, x₃)` over ANY commutative ring `R`! -/
theorem dCE3_Pi2_60_hom {R : Type u} [CommRing R] {L : Type v} {M : Type w}
    (A : TextbookLieAlgebra R L) (S : TwoStepSplit A) (Mod : TextbookLieModule R A M)
    (ψ : L → L → L → M) (hψ : IsTriadditive A Mod ψ)
    (hrel : IsAlt4 Mod (dLeib3 A Mod ψ))
    {d₀ d₁ d₂ d₃ : Bool} {x₀ x₁ x₂ x₃ : L}
    (h0 : IsHom S d₀ x₀) (h1 : IsHom S d₁ x₁) (h2 : IsHom S d₂ x₂) (h3 : IsHom S d₃ x₃) :
    ModLin.zsmul Mod 2 (dCE3 A Mod (Pi2_60 A S Mod ψ) x₀ x₁ x₂ x₃) =
    ModLin.zsmul Mod 120 (dLeib3 A Mod ψ x₀ x₁ x₂ x₃) := by
  rw [← eval_dCE3Pi2Sym120 A S Mod ψ hψ h0 h1 h2 h3,
      ← eval_avgDLeib3Sym120 A S Mod ψ hψ hrel h0 h1 h2 h3]
  exact ModLin.eval_eq_of_coeff_eq Mod _ _ _ (symbolic_Z_S4_identity_all16 d₀ d₁ d₂ d₃)

/-- Additivity of `Pi2_60` in each argument (inherited from `IsTriadditive ψ` and `projV/W_add`). -/
theorem Pi2_60_triadditive {R : Type u} [CommRing R] {L : Type v} {M : Type w}
    (A : TextbookLieAlgebra R L) (S : TwoStepSplit A) (Mod : TextbookLieModule R A M)
    (ψ : L → L → L → M) (hψ : IsTriadditive A Mod ψ) :
    IsTriadditive A Mod (Pi2_60 A S Mod ψ) := by
  have hproj_add : ∀ b x y, projDeg S b (A.add x y) = A.add (projDeg S b x) (projDeg S b y) := by
    intro b x y; cases b <;> simp [projDeg, S.projV_add, S.projW_add]
  have hhom_add1 : ∀ b₀ b₁ b₂ x y b c,
      pi2Hom60 A Mod ψ b₀ b₁ b₂ (A.add x y) b c =
      Mod.add (pi2Hom60 A Mod ψ b₀ b₁ b₂ x b c) (pi2Hom60 A Mod ψ b₀ b₁ b₂ y b c) := by
    intro b₀ b₁ b₂ x y b c
    unfold pi2Hom60
    simp only [perms3, List.map, ModLin.eval, vec3, hψ.add₁, hψ.add₂, hψ.add₃, ModLin.zsmul_mod_add,
               Mod.add_zero]
    -- Rearrange finite sum of 6 `add`s via `ModLin.eval`? Even simpler: helper for 6 terms!
    have h6 : ∀ a₁ a₂ a₃ a₄ a₅ a₆ d₁ d₂ d₃ d₄ d₅ d₆ : M,
        Mod.add (Mod.add a₁ d₁) (Mod.add (Mod.add a₂ d₂) (Mod.add (Mod.add a₃ d₃)
          (Mod.add (Mod.add a₄ d₄) (Mod.add (Mod.add a₅ d₅) (Mod.add a₆ d₆))))) =
        Mod.add (Mod.add a₁ (Mod.add a₂ (Mod.add a₃ (Mod.add a₄ (Mod.add a₅ a₆)))))
                (Mod.add d₁ (Mod.add d₂ (Mod.add d₃ (Mod.add d₄ (Mod.add d₅ d₆))))) := by
      intro a₁ a₂ a₃ a₄ a₅ a₆ d₁ d₂ d₃ d₄ d₅ d₆
      have hswap : ∀ p q r s : M,
          Mod.add (Mod.add p q) (Mod.add r s) = Mod.add (Mod.add p r) (Mod.add q s) := by
        intro p q r s
        rw [Mod.add_assoc, ← Mod.add_assoc q r s, Mod.add_comm q r, Mod.add_assoc r q s, ← Mod.add_assoc]
      rw [hswap a₅ d₅ a₆ d₆, hswap a₄ d₄, hswap a₃ d₃, hswap a₂ d₂, hswap a₁ d₁]
    exact h6 _ _ _ _ _ _ _ _ _ _ _ _
  have hadd1 : ∀ x y b c, Pi2_60 A S Mod ψ (A.add x y) b c =
      Mod.add (Pi2_60 A S Mod ψ x b c) (Pi2_60 A S Mod ψ y b c) := by
    intro x y b c
    unfold Pi2_60
    simp only [List.map, ModLin.eval, ModLin.zsmul_one, hproj_add, hhom_add1, Mod.add_zero]
    have h8 : ∀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ d₁ d₂ d₃ d₄ d₅ d₆ d₇ d₈ : M,
        Mod.add (Mod.add a₁ d₁) (Mod.add (Mod.add a₂ d₂) (Mod.add (Mod.add a₃ d₃)
          (Mod.add (Mod.add a₄ d₄) (Mod.add (Mod.add a₅ d₅) (Mod.add (Mod.add a₆ d₆)
            (Mod.add (Mod.add a₇ d₇) (Mod.add a₈ d₈))))))) =
        Mod.add (Mod.add a₁ (Mod.add a₂ (Mod.add a₃ (Mod.add a₄ (Mod.add a₅ (Mod.add a₆ (Mod.add a₇ a₈)))))))
                (Mod.add d₁ (Mod.add d₂ (Mod.add d₃ (Mod.add d₄ (Mod.add d₅ (Mod.add d₆ (Mod.add d₇ d₈))))))) := by
      intro a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ d₁ d₂ d₃ d₄ d₅ d₆ d₇ d₈
      have hswap : ∀ p q r s : M,
          Mod.add (Mod.add p q) (Mod.add r s) = Mod.add (Mod.add p r) (Mod.add q s) := by
        intro p q r s
        rw [Mod.add_assoc, ← Mod.add_assoc q r s, Mod.add_comm q r, Mod.add_assoc r q s, ← Mod.add_assoc]
      rw [hswap a₇ d₇ a₈ d₈, hswap a₆ d₆, hswap a₅ d₅, hswap a₄ d₄, hswap a₃ d₃, hswap a₂ d₂, hswap a₁ d₁]
    exact h8 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  have halt := Pi2_60_isAlt3 A S Mod ψ
  have hadd2 : ∀ a x y c, Pi2_60 A S Mod ψ a (A.add x y) c =
      Mod.add (Pi2_60 A S Mod ψ a x c) (Pi2_60 A S Mod ψ a y c) := by
    intro a x y c
    rw [← Mod.neg_neg (Pi2_60 A S Mod ψ a (A.add x y) c), ← halt.swap₁₂, hadd1,
        Mod.neg_add, halt.swap₁₂ x a c, halt.swap₁₂ y a c]
  have hadd3 : ∀ a b x y, Pi2_60 A S Mod ψ a b (A.add x y) =
      Mod.add (Pi2_60 A S Mod ψ a b x) (Pi2_60 A S Mod ψ a b y) := by
    intro a b x y
    rw [← Mod.neg_neg (Pi2_60 A S Mod ψ a b (A.add x y)), ← halt.swap₂₃, hadd2,
        Mod.neg_add, halt.swap₂₃ a x b, halt.swap₂₃ a y b]
  exact ⟨hadd1, hadd2, hadd3⟩

/-- Additivity of `dLeib3` and `dCE3` in each of the 4 arguments. -/
theorem dLeib3_add {R : Type u} [CommRing R] {L : Type v} {M : Type w}
    (A : TextbookLieAlgebra R L) (Mod : TextbookLieModule R A M)
    (ψ : L → L → L → M) (hψ : IsTriadditive A Mod ψ) :
    (∀ x y a b c, dLeib3 A Mod ψ (A.add x y) a b c = Mod.add (dLeib3 A Mod ψ x a b c) (dLeib3 A Mod ψ y a b c)) ∧
    (∀ a x y b c, dLeib3 A Mod ψ a (A.add x y) b c = Mod.add (dLeib3 A Mod ψ a x b c) (dLeib3 A Mod ψ a y b c)) ∧
    (∀ a b x y c, dLeib3 A Mod ψ a b (A.add x y) c = Mod.add (dLeib3 A Mod ψ a b x c) (dLeib3 A Mod ψ a b y c)) ∧
    (∀ a b c x y, dLeib3 A Mod ψ a b c (A.add x y) = Mod.add (dLeib3 A Mod ψ a b c x) (dLeib3 A Mod ψ a b c y)) := by
  have hswap : ∀ p q r s : M,
      Mod.add (Mod.add p q) (Mod.add r s) = Mod.add (Mod.add p r) (Mod.add q s) := by
    intro p q r s
    rw [Mod.add_assoc, ← Mod.add_assoc q r s, Mod.add_comm q r, Mod.add_assoc r q s, ← Mod.add_assoc]
  have htree : ∀ a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ c₁ c₂ c₃ d₁ d₂ d₃ e₁ e₂ e₃ f₁ f₂ f₃ : M,
      Mod.add (Mod.add (Mod.add (Mod.add a₁ b₁) (Mod.add a₂ b₂)) (Mod.add (Mod.add a₃ b₃) (Mod.add a₄ b₄)))
        (Mod.add (Mod.add (Mod.add (Mod.add c₁ d₁) (Mod.add c₂ d₂)) (Mod.add c₃ d₃))
          (Mod.add (Mod.add (Mod.add e₁ f₁) (Mod.add e₂ f₂)) (Mod.add e₃ f₃))) =
      Mod.add (Mod.add (Mod.add (Mod.add a₁ a₂) (Mod.add a₃ a₄))
          (Mod.add (Mod.add (Mod.add c₁ c₂) c₃) (Mod.add (Mod.add e₁ e₂) e₃)))
        (Mod.add (Mod.add (Mod.add b₁ b₂) (Mod.add b₃ b₄))
          (Mod.add (Mod.add (Mod.add d₁ d₂) d₃) (Mod.add (Mod.add f₁ f₂) f₃))) := by
    intro a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ c₁ c₂ c₃ d₁ d₂ d₃ e₁ e₂ e₃ f₁ f₂ f₃
    rw [hswap a₁ b₁ a₂ b₂, hswap a₃ b₃ a₄ b₄, hswap (Mod.add a₁ a₂) (Mod.add b₁ b₂),
        hswap c₁ d₁ c₂ d₂, hswap (Mod.add c₁ c₂) (Mod.add d₁ d₂),
        hswap e₁ f₁ e₂ f₂, hswap (Mod.add e₁ e₂) (Mod.add f₁ f₂),
        hswap (Mod.add (Mod.add c₁ c₂) c₃) (Mod.add (Mod.add d₁ d₂) d₃),
        hswap (Mod.add (Mod.add a₁ a₂) (Mod.add a₃ a₄)) (Mod.add (Mod.add b₁ b₂) (Mod.add b₃ b₄))]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y a b c
    unfold dLeib3
    simp only [Mod.act_add_left, Mod.act_add_right, A.bracket_add_left,
               hψ.add₁, hψ.add₂, hψ.add₃, Mod.neg_add]
    exact htree _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  · intro a x y b c
    unfold dLeib3
    simp only [Mod.act_add_left, Mod.act_add_right, A.bracket_add_left, A.bracket_add_right,
               hψ.add₁, hψ.add₂, hψ.add₃, Mod.neg_add]
    exact htree _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  · intro a b x y c
    unfold dLeib3
    simp only [Mod.act_add_left, Mod.act_add_right, A.bracket_add_left, A.bracket_add_right,
               hψ.add₂, hψ.add₃, Mod.neg_add]
    exact htree _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  · intro a b c x y
    unfold dLeib3
    simp only [Mod.act_add_left, Mod.act_add_right, A.bracket_add_right,
               hψ.add₃, Mod.neg_add]
    exact htree _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

theorem dCE3_add {R : Type u} [CommRing R] {L : Type v} {M : Type w}
    (A : TextbookLieAlgebra R L) (Mod : TextbookLieModule R A M)
    (η : L → L → L → M) (hη : IsTriadditive A Mod η) :
    (∀ x y a b c, dCE3 A Mod η (A.add x y) a b c = Mod.add (dCE3 A Mod η x a b c) (dCE3 A Mod η y a b c)) ∧
    (∀ a x y b c, dCE3 A Mod η a (A.add x y) b c = Mod.add (dCE3 A Mod η a x b c) (dCE3 A Mod η a y b c)) ∧
    (∀ a b x y c, dCE3 A Mod η a b (A.add x y) c = Mod.add (dCE3 A Mod η a b x c) (dCE3 A Mod η a b y c)) ∧
    (∀ a b c x y, dCE3 A Mod η a b c (A.add x y) = Mod.add (dCE3 A Mod η a b c x) (dCE3 A Mod η a b c y)) := by
  have hswap : ∀ p q r s : M,
      Mod.add (Mod.add p q) (Mod.add r s) = Mod.add (Mod.add p r) (Mod.add q s) := by
    intro p q r s
    rw [Mod.add_assoc, ← Mod.add_assoc q r s, Mod.add_comm q r, Mod.add_assoc r q s, ← Mod.add_assoc]
  have htree : ∀ a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ c₁ c₂ c₃ d₁ d₂ d₃ e₁ e₂ e₃ f₁ f₂ f₃ : M,
      Mod.add (Mod.add (Mod.add (Mod.add a₁ b₁) (Mod.add a₂ b₂)) (Mod.add (Mod.add a₃ b₃) (Mod.add a₄ b₄)))
        (Mod.add (Mod.add (Mod.add (Mod.add c₁ d₁) (Mod.add c₂ d₂)) (Mod.add c₃ d₃))
          (Mod.add (Mod.add (Mod.add e₁ f₁) (Mod.add e₂ f₂)) (Mod.add e₃ f₃))) =
      Mod.add (Mod.add (Mod.add (Mod.add a₁ a₂) (Mod.add a₃ a₄))
          (Mod.add (Mod.add (Mod.add c₁ c₂) c₃) (Mod.add (Mod.add e₁ e₂) e₃)))
        (Mod.add (Mod.add (Mod.add b₁ b₂) (Mod.add b₃ b₄))
          (Mod.add (Mod.add (Mod.add d₁ d₂) d₃) (Mod.add (Mod.add f₁ f₂) f₃))) := by
    intro a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ c₁ c₂ c₃ d₁ d₂ d₃ e₁ e₂ e₃ f₁ f₂ f₃
    rw [hswap a₁ b₁ a₂ b₂, hswap a₃ b₃ a₄ b₄, hswap (Mod.add a₁ a₂) (Mod.add b₁ b₂),
        hswap c₁ d₁ c₂ d₂, hswap (Mod.add c₁ c₂) (Mod.add d₁ d₂),
        hswap e₁ f₁ e₂ f₂, hswap (Mod.add e₁ e₂) (Mod.add f₁ f₂),
        hswap (Mod.add (Mod.add c₁ c₂) c₃) (Mod.add (Mod.add d₁ d₂) d₃),
        hswap (Mod.add (Mod.add a₁ a₂) (Mod.add a₃ a₄)) (Mod.add (Mod.add b₁ b₂) (Mod.add b₃ b₄))]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y a b c
    unfold dCE3
    simp only [Mod.act_add_left, Mod.act_add_right, A.bracket_add_left,
               hη.add₁, hη.add₂, Mod.neg_add]
    exact htree _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  · intro a x y b c
    unfold dCE3
    simp only [Mod.act_add_left, Mod.act_add_right, A.bracket_add_left, A.bracket_add_right,
               hη.add₁, hη.add₂, hη.add₃, Mod.neg_add]
    exact htree _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  · intro a b x y c
    unfold dCE3
    simp only [Mod.act_add_left, Mod.act_add_right, A.bracket_add_left, A.bracket_add_right,
               hη.add₁, hη.add₂, hη.add₃, Mod.neg_add]
    exact htree _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  · intro a b c x y
    unfold dCE3
    simp only [Mod.act_add_left, Mod.act_add_right, A.bracket_add_right,
               hη.add₁, hη.add₃, Mod.neg_add]
    exact htree _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

/-- Full integral identity over ANY commutative ring `R`:
    `2 · dCE3(Pi2_60 ψ) = 120 · dLeib3(ψ)` on ALL inputs `(x₀, x₁, x₂, x₃) ∈ L⁴`! -/
theorem dCE3_Pi2_60_eq_120_dLeib3 {R : Type u} [CommRing R] {L : Type v} {M : Type w}
    (A : TextbookLieAlgebra R L) (S : TwoStepSplit A) (Mod : TextbookLieModule R A M)
    (ψ : L → L → L → M) (hψ : IsTriadditive A Mod ψ)
    (hrel : IsAlt4 Mod (dLeib3 A Mod ψ)) (x₀ x₁ x₂ x₃ : L) :
    ModLin.zsmul Mod 2 (dCE3 A Mod (Pi2_60 A S Mod ψ) x₀ x₁ x₂ x₃) =
    ModLin.zsmul Mod 120 (dLeib3 A Mod ψ x₀ x₁ x₂ x₃) := by
  have hL := dLeib3_add A Mod ψ hψ
  have hC := dCE3_add A Mod (Pi2_60 A S Mod ψ) (Pi2_60_triadditive A S Mod ψ hψ)
  have hpV : ∀ z : L, IsHom S false (S.projV z) := fun z => projDeg_isHom S false z
  have hpW : ∀ z : L, IsHom S true (S.projW z) := fun z => projDeg_isHom S true z
  -- Expand each argument via `x = projV x + projW x`!
  have hstep3 : ∀ {d₀ d₁ d₂ : Bool} {y₀ y₁ y₂ : L},
      IsHom S d₀ y₀ → IsHom S d₁ y₁ → IsHom S d₂ y₂ → ∀ z₃,
      ModLin.zsmul Mod 2 (dCE3 A Mod (Pi2_60 A S Mod ψ) y₀ y₁ y₂ z₃) =
      ModLin.zsmul Mod 120 (dLeib3 A Mod ψ y₀ y₁ y₂ z₃) := by
    intro d₀ d₁ d₂ y₀ y₁ y₂ h0 h1 h2 z₃
    rw [← S.decomp z₃, hC.2.2.2, hL.2.2.2, ModLin.zsmul_mod_add, ModLin.zsmul_mod_add]
    rw [dCE3_Pi2_60_hom A S Mod ψ hψ hrel h0 h1 h2 (hpV z₃),
        dCE3_Pi2_60_hom A S Mod ψ hψ hrel h0 h1 h2 (hpW z₃)]
  have hstep2 : ∀ {d₀ d₁ : Bool} {y₀ y₁ : L},
      IsHom S d₀ y₀ → IsHom S d₁ y₁ → ∀ z₂ z₃,
      ModLin.zsmul Mod 2 (dCE3 A Mod (Pi2_60 A S Mod ψ) y₀ y₁ z₂ z₃) =
      ModLin.zsmul Mod 120 (dLeib3 A Mod ψ y₀ y₁ z₂ z₃) := by
    intro d₀ d₁ y₀ y₁ h0 h1 z₂ z₃
    rw [← S.decomp z₂, hC.2.2.1, hL.2.2.1, ModLin.zsmul_mod_add, ModLin.zsmul_mod_add]
    rw [hstep3 h0 h1 (hpV z₂) z₃, hstep3 h0 h1 (hpW z₂) z₃]
  have hstep1 : ∀ {d₀ : Bool} {y₀ : L},
      IsHom S d₀ y₀ → ∀ z₁ z₂ z₃,
      ModLin.zsmul Mod 2 (dCE3 A Mod (Pi2_60 A S Mod ψ) y₀ z₁ z₂ z₃) =
      ModLin.zsmul Mod 120 (dLeib3 A Mod ψ y₀ z₁ z₂ z₃) := by
    intro d₀ y₀ h0 z₁ z₂ z₃
    rw [← S.decomp z₁, hC.2.1, hL.2.1, ModLin.zsmul_mod_add, ModLin.zsmul_mod_add]
    rw [hstep2 h0 (hpV z₁) z₂ z₃, hstep2 h0 (hpW z₁) z₂ z₃]
  rw [← S.decomp x₀, hC.1, hL.1, ModLin.zsmul_mod_add, ModLin.zsmul_mod_add]
  rw [hstep1 (hpV x₀) x₁ x₂ x₃, hstep1 (hpW x₀) x₁ x₂ x₃]

/-- `dCE3` commutes with scalar multiplication on the cochain. -/
theorem dCE3_smul {R : Type u} [CommRing R] {L : Type v} {M : Type w}
    (A : TextbookLieAlgebra R L) (Mod : TextbookLieModule R A M)
    (c : R) (η : L → L → L → M) (x₀ x₁ x₂ x₃ : L) :
    dCE3 A Mod (fun a b d => Mod.smul c (η a b d)) x₀ x₁ x₂ x₃ =
    Mod.smul c (dCE3 A Mod η x₀ x₁ x₂ x₃) := by
  unfold dCE3
  simp only [Mod.act_smul_right, Mod.smul_add, Mod.smul_neg]

/-! ### HEADLINE THEOREM 1 -/

/-- **Theorem 1 (Universal Degree-1 Pirashvili Splitting for 2-Step Nilpotent Lie
    Algebras, All Modules, `char ≠ 2, 3, 5`).**
    Over any commutative ring `R` in which `60` is invertible (equivalently
    `2, 3, 5` are invertible), for any 2-step nilpotent Lie algebra `L = V ⊕ W`
    (`TwoStepSplit A`), any `L`-module `M`, and any triadditive relative 1-cocycle
    `ψ ∈ Z^1_rel(L, M)` (i.e., `IsAlt4 Mod (dLeib3 A Mod ψ)`), the explicit
    degree-weighted antisymmetrizer `η := Pi2 A S Mod ψ` satisfies `η ∈ C^3_CE(L, M)`
    and `d^3_CE(η) = d^3_Leib(ψ)`. Hence `δ_1 : H^1_rel(L, M) → H^4_CE(L, M)`
    vanishes identically. -/
theorem thm1_universal_degree_one_splitting
    {R : Type u} [RingInv60 R] {L : Type v} {M : Type w}
    (A : TextbookLieAlgebra R L) (S : TwoStepSplit A) (Mod : TextbookLieModule R A M)
    (ψ : L → L → L → M) (hψ : IsTriadditive A Mod ψ)
    (hrel : IsAlt4 Mod (dLeib3 A Mod ψ)) :
    IsAlt3 Mod (Pi2 A S Mod ψ) ∧
    (∀ x₀ x₁ x₂ x₃, dCE3 A Mod (Pi2 A S Mod ψ) x₀ x₁ x₂ x₃ = dLeib3 A Mod ψ x₀ x₁ x₂ x₃) := by
  refine ⟨Pi2_isAlt3 A S Mod ψ, ?_⟩
  intro x₀ x₁ x₂ x₃
  have h120 := dCE3_Pi2_60_eq_120_dLeib3 A S Mod ψ hψ hrel x₀ x₁ x₂ x₃
  -- Build `inv2 := 30 * inv60` so `2 * inv2 = 1` and `120 * (inv2 * inv60) = 1`!
  let inv2 : R := CommRing.ofNat 30 * RingInv60.inv60
  have h2inv2 : CommRing.ofNat 2 * inv2 = 1 := by
    change CommRing.ofNat 2 * (CommRing.ofNat 30 * RingInv60.inv60) = 1
    rw [← CommRing.mul_assoc, ← CommRing.ofNat_mul]
    exact RingInv60.sixty_mul_inv60
  have h120inv : (inv2 * RingInv60.inv60) * CommRing.ofNat 120 = 1 := by
    have hmul : CommRing.ofNat 120 = (CommRing.ofNat 2 : R) * CommRing.ofNat 60 := by
      rw [← CommRing.ofNat_mul]
    rw [hmul, CommRing.mul_comm (inv2 * RingInv60.inv60), CommRing.mul_assoc,
        ← CommRing.mul_assoc (CommRing.ofNat 60 : R) inv2,
        CommRing.mul_comm (CommRing.ofNat 60 : R) inv2,
        CommRing.mul_assoc inv2, RingInv60.sixty_mul_inv60, CommRing.mul_one, h2inv2]
  have hstep : Mod.smul (inv2 * RingInv60.inv60)
        (ModLin.zsmul Mod 2 (dCE3 A Mod (Pi2_60 A S Mod ψ) x₀ x₁ x₂ x₃)) =
      Mod.smul (inv2 * RingInv60.inv60)
        (ModLin.zsmul Mod 120 (dLeib3 A Mod ψ x₀ x₁ x₂ x₃)) :=
    congrArg (Mod.smul (inv2 * RingInv60.inv60)) h120
  unfold ModLin.zsmul at hstep
  change Mod.smul (inv2 * RingInv60.inv60)
        (Mod.smul (CommRing.ofNat 2) (dCE3 A Mod (Pi2_60 A S Mod ψ) x₀ x₁ x₂ x₃)) =
      Mod.smul (inv2 * RingInv60.inv60)
        (Mod.smul (CommRing.ofNat 120) (dLeib3 A Mod ψ x₀ x₁ x₂ x₃)) at hstep
  rw [← Mod.mul_smul, ← Mod.mul_smul, h120inv, Mod.one_smul] at hstep
  have hlhs_c : (inv2 * RingInv60.inv60) * CommRing.ofNat 2 = RingInv60.inv60 := by
    rw [CommRing.mul_comm inv2, CommRing.mul_assoc, CommRing.mul_comm inv2, h2inv2, CommRing.mul_one]
  rw [hlhs_c] at hstep
  unfold Pi2
  rw [dCE3_smul, hstep]

/-! ### Non-Vacuity Asymmetric Witness: `P_3` over `Z7` (Adjoint Module) -/

/-- Path graph `P_3` on 3 vertices (`0-1-2`). -/
def pathP3 : SimpleGraph 3 where
  adj
    | ⟨0, _⟩, ⟨1, _⟩ => true | ⟨1, _⟩, ⟨0, _⟩ => true
    | ⟨1, _⟩, ⟨2, _⟩ => true | ⟨2, _⟩, ⟨1, _⟩ => true
    | _, _ => false
  loopless := by decide
  symm := by decide

/-- Non-vacuity check: `thm1_universal_degree_one_splitting` instantiates cleanly
    on the asymmetric 5-dimensional Dani-Mainkar Lie algebra `n_{P_3}(Z7)` with
    its adjoint module `n_{P_3}(Z7)`. -/
theorem nonvacuity_P3_adjoint_Z7
    (ψ : GraphLieElem Z7 pathP3 → GraphLieElem Z7 pathP3 → GraphLieElem Z7 pathP3 → GraphLieElem Z7 pathP3)
    (hψ : IsTriadditive (GraphLieElem.isTextbookLie Z7 pathP3)
            (TextbookLieModule.adjointMod (GraphLieElem.isTextbookLie Z7 pathP3)) ψ)
    (hrel : IsAlt4 (TextbookLieModule.adjointMod (GraphLieElem.isTextbookLie Z7 pathP3))
            (dLeib3 (GraphLieElem.isTextbookLie Z7 pathP3)
              (TextbookLieModule.adjointMod (GraphLieElem.isTextbookLie Z7 pathP3)) ψ)) :
    IsAlt3 (TextbookLieModule.adjointMod (GraphLieElem.isTextbookLie Z7 pathP3))
      (Pi2 (GraphLieElem.isTextbookLie Z7 pathP3) (GraphLieElem.twoStepSplit Z7 pathP3)
        (TextbookLieModule.adjointMod (GraphLieElem.isTextbookLie Z7 pathP3)) ψ) ∧
    (∀ x₀ x₁ x₂ x₃,
      dCE3 (GraphLieElem.isTextbookLie Z7 pathP3)
        (TextbookLieModule.adjointMod (GraphLieElem.isTextbookLie Z7 pathP3))
        (Pi2 (GraphLieElem.isTextbookLie Z7 pathP3) (GraphLieElem.twoStepSplit Z7 pathP3)
          (TextbookLieModule.adjointMod (GraphLieElem.isTextbookLie Z7 pathP3)) ψ)
        x₀ x₁ x₂ x₃ =
      dLeib3 (GraphLieElem.isTextbookLie Z7 pathP3)
        (TextbookLieModule.adjointMod (GraphLieElem.isTextbookLie Z7 pathP3)) ψ x₀ x₁ x₂ x₃) :=
  thm1_universal_degree_one_splitting
    (GraphLieElem.isTextbookLie Z7 pathP3)
    (GraphLieElem.twoStepSplit Z7 pathP3)
    (TextbookLieModule.adjointMod (GraphLieElem.isTextbookLie Z7 pathP3))
    ψ hψ hrel

end PirashviliSplit

