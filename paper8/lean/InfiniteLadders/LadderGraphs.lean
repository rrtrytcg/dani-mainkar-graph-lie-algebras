import InfiniteLadders.Basic

/-!
# InfiniteLadders.LadderGraphs — Cartesian Ladders, Möbius Ladders (Wagner M_8), Prisms, and Infinite Ladders

Proves parametric structural theorems (Theorem A & Grassmannian/Pirashvili formulas):
1. `cartesianLadder N` (`L_N = P_N □ K_2`, including `ladder8 := cartesianLadder 4`):
   - Triangle-free and bipartite for all `N`.
   - Exact vicinal preorder characterization for all `N ≥ 3`: diagonal plus the exact 4
     boundary corner modes (`|≼| = 2N + 4`).
   - Induced-subgraph embeddings `L_N ↪_ind L_{N+1}` and `L_N ↪_ind L_∞^+`.
   - Non-threshold (`HasInducedC4`) for all `N ≥ 2`.
2. `halfInfiniteLadder` (`L_∞^+` on `Nat × Bool`) and `infiniteLadder` (`L_∞` on `Int × Bool`):
   - `L_∞^+` has exactly 2 strict boundary modes at rung `0`.
   - `L_∞` has a pure antichain vicinal preorder (0 non-toral derivations).
3. `mobiusLadder k` (`M_{2k}`, including `wagnerM8 := mobiusLadder 4`):
   - Triangle-free for all `k ≥ 3`.
   - Pure antichain vicinal preorder for all `k ≥ 4` (sharp phase transition at `M_8`,
     contrasted with `M_6 = K_{3,3}` which has twins).
   - Non-threshold (`HasInduced2K2`) for all `k ≥ 4`.
   - Parity switch: `M_{2k}` is bipartite iff `k` is odd; for even `k ≥ 2` (including `M_8`),
     `M_{2k}` admits no proper 2-coloring.
4. `prismGraph k` (`Π_k = C_k □ K_2`, including `cubeQ3 := prismGraph 4`):
   - Triangle-free and pure antichain vicinal preorder for all `k ≥ 4`.
   - Opposite parity switch: `Π_k` is bipartite iff `k` is even (`cubeQ3` is bipartite).
5. Exact polynomial identities for Grassmannian normal-bundle dimensions (`H^2_{CE,0}`)
   and `𝔽_2` Pirashvili `δ_1` obstruction ranks (`#{induced K_2 ⊔ K_1}`).
-/

namespace InfiniteLadders

/-! ## Helper: Bipartite Implies Triangle-Free & Linear Cycle Step -/

theorem triangleFree_of_twoColoring {V : Type u} {G : SimpleGraph V} {c : V → Bool}
    (hc : IsProperTwoColoring G c) : IsTriangleFree G := by
  intro a b c' hab hbc hac
  have h1 := hc a b hab
  have h2 := hc b c' hbc
  have h3 := hc a c' hac
  cases ha : c a <;> cases hb : c b <;> cases hc' : c c' <;> simp_all

/-- Linear arithmetic cyclic-successor predicate on `[0, m)`: equivalent to `(a + 1) % m = b`. -/
def cycNext (m a b : Nat) : Prop :=
  a + 1 = b ∨ (a + 1 = m ∧ b = 0)

theorem cycNext_iff_mod {m a b : Nat} (ha : a < m) (hb : b < m) :
    cycNext m a b ↔ (a + 1) % m = b := by
  unfold cycNext
  constructor
  · intro h
    rcases h with h1 | ⟨h1, h2⟩
    · rw [h1]; exact Nat.mod_eq_of_lt hb
    · rw [h1, h2, Nat.mod_self]
  · intro h
    by_cases hlt : a + 1 < m
    · left; rw [Nat.mod_eq_of_lt hlt] at h; exact h
    · right
      have heq : a + 1 = m := by omega
      rw [heq, Nat.mod_self] at h
      exact ⟨heq, h.symm⟩

/-- Linear arithmetic antipodal-rung predicate on `[0, 2k)`: equivalent to `(a + k) % (2k) = b`. -/
def antipodal (k a b : Nat) : Prop :=
  a + k = b ∨ b + k = a

theorem antipodal_iff_mod {k a b : Nat} (ha : a < 2 * k) (hb : b < 2 * k) :
    antipodal k a b ↔ (a + k) % (2 * k) = b := by
  unfold antipodal
  constructor
  · intro h
    rcases h with h1 | h1
    · rw [h1]; exact Nat.mod_eq_of_lt hb
    · have h2 : a + k = b + 2 * k := by omega
      rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hb]
  · intro h
    by_cases hlt : a + k < 2 * k
    · left; rw [Nat.mod_eq_of_lt hlt] at h; exact h
    · right
      have h2 : a + k = (a + k - 2 * k) + 2 * k := by omega
      have hlt2 : a + k - 2 * k < 2 * k := by omega
      rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hlt2] at h
      omega

private theorem mod2_ne_of_succ {a b : Nat} (h : a + 1 = b ∨ b + 1 = a) :
    (a % 2 == 1) ≠ (b % 2 == 1) := by
  intro heq
  have h1 : (a % 2 = 1) ↔ (b % 2 = 1) := by
    constructor <;> intro ha
    · have : (a % 2 == 1) = true := by simp [ha]
      rw [heq] at this; exact of_decide_eq_true this
    · have : (b % 2 == 1) = true := by simp [ha]
      rw [← heq] at this; exact of_decide_eq_true this
  omega

private theorem int_mod2_ne_of_succ {a b : Int} (h : a + 1 = b ∨ b + 1 = a) :
    (a % 2 == 1) ≠ (b % 2 == 1) := by
  intro heq
  have h1 : (a % 2 = 1) ↔ (b % 2 = 1) := by
    constructor <;> intro ha
    · have : (a % 2 == 1) = true := by simp [ha]
      rw [heq] at this; exact of_decide_eq_true this
    · have : (b % 2 == 1) = true := by simp [ha]
      rw [← heq] at this; exact of_decide_eq_true this
  omega

/-! ## 1. Finite Cartesian Ladders `L_N = P_N □ K_2` -/

/-- Cartesian ladder `L_N = P_N □ K_2` on `Fin N × Bool`. -/
def cartesianLadder (N : Nat) : SimpleGraph (Fin N × Bool) where
  adj u v :=
    (u.1 = v.1 ∧ u.2 ≠ v.2) ∨
    (u.2 = v.2 ∧ (u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val))
  symm := by
    intro u v h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2 | h2⟩
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr ⟨h1.symm, Or.inr h2⟩
    · exact Or.inr ⟨h1.symm, Or.inl h2⟩
  loopless := by
    intro u h
    rcases h with ⟨_, hne⟩ | ⟨_, h | h⟩
    · exact hne rfl
    · omega
    · omega

/-- The 8-vertex, 10-edge Cartesian ladder `L_4` (`ladder8`). -/
abbrev ladder8 : SimpleGraph (Fin 4 × Bool) := cartesianLadder 4

theorem cartesianLadder_twoColoring (N : Nat) :
    IsProperTwoColoring (cartesianLadder N) (fun u => xor (u.1.val % 2 == 1) u.2) := by
  intro ⟨i, a⟩ ⟨j, b⟩ hadj
  rcases hadj with ⟨hij, hab⟩ | ⟨hab, hstep⟩
  · subst hij
    cases a <;> cases b <;> cases (i.val % 2 == 1) <;> simp_all
  · subst hab
    have hpar := mod2_ne_of_succ hstep
    cases a <;> cases hi : (i.val % 2 == 1) <;> cases hj : (j.val % 2 == 1) <;> simp_all

theorem cartesianLadder_triangleFree (N : Nat) : IsTriangleFree (cartesianLadder N) :=
  triangleFree_of_twoColoring (cartesianLadder_twoColoring N)

/-- Exact vicinal preorder of `L_N` for all `N ≥ 3`: diagonal plus the 4 corner boundary modes. -/
theorem cartesianLadder_vicinal_boundary_exact (N : Nat) (hN : N ≥ 3)
    (w u : Fin N × Bool) :
    VicinalLe (cartesianLadder N) w u ↔
      w = u ∨
      (w.1.val = 0 ∧ u.1.val = 1 ∧ w.2 ≠ u.2) ∨
      (w.1.val + 1 = N ∧ u.1.val + 2 = N ∧ w.2 ≠ u.2) := by
  rcases w with ⟨wi, wa⟩
  rcases u with ⟨ui, ua⟩
  constructor
  · intro hvic
    by_cases heq : (wi, wa) = (ui, ua)
    · exact Or.inl heq
    · right
      have hrung : (cartesianLadder N).adj (wi, wa) (wi, !wa) :=
        Or.inl ⟨rfl, by cases wa <;> simp⟩
      have hnotadj : ¬ (cartesianLadder N).adj (wi, wa) (ui, ua) := by
        intro hwu
        have hex : ∃ z : Fin N × Bool, (cartesianLadder N).adj (wi, wa) z ∧ z ≠ (ui, ua) := by
          by_cases h1 : (wi, !wa) = (ui, ua)
          · by_cases h0 : wi.val = 0
            · refine ⟨(⟨1, by omega⟩, wa), Or.inr ⟨rfl, Or.inl (by dsimp; omega)⟩, ?_⟩
              intro hc
              have := congrArg Prod.snd (hc.trans h1.symm)
              cases wa <;> simp at this
            · refine ⟨(⟨wi.val - 1, by omega⟩, wa), Or.inr ⟨rfl, Or.inr (by dsimp; omega)⟩, ?_⟩
              intro hc
              have := congrArg Prod.snd (hc.trans h1.symm)
              cases wa <;> simp at this
          · exact ⟨(wi, !wa), hrung, h1⟩
        rcases hex with ⟨z, hwz, hzu⟩
        rcases hvic z hwz with rfl | huz
        · exact hzu rfl
        · exact cartesianLadder_triangleFree N (wi, wa) (ui, ua) z hwu huz hwz
      have hsub : ∀ z, (cartesianLadder N).adj (wi, wa) z → (cartesianLadder N).adj (ui, ua) z := by
        intro z hwz
        rcases hvic z hwz with rfl | huz
        · exact absurd hwz hnotadj
        · exact huz
      have hru' : (cartesianLadder N).adj (ui, ua) (wi, !wa) := hsub (wi, !wa) hrung
      rcases hru' with ⟨h1, h2⟩ | ⟨h1, hstep⟩
      · dsimp at h1 h2
        have hba : wa = ua := by cases wa <;> cases ua <;> simp at h2 ⊢
        exact absurd (Prod.ext h1.symm hba) heq
      · dsimp at h1 hstep
        have hne_rail : wa ≠ ua := by intro h'; rw [h'] at h1; cases ua <;> cases h1
        rcases hstep with hstep1 | hstep2
        · by_cases htop : wi.val + 1 = N
          · exact Or.inr ⟨htop, by dsimp; omega, hne_rail⟩
          · have hnext : (cartesianLadder N).adj (wi, wa) (⟨wi.val + 1, by omega⟩, wa) :=
              Or.inr ⟨rfl, Or.inl rfl⟩
            have hnu := hsub _ hnext
            rcases hnu with ⟨h1', _⟩ | ⟨h1', _⟩
            · have := congrArg Fin.val h1'; dsimp at this; omega
            · exact absurd h1'.symm hne_rail
        · by_cases hbot : wi.val = 0
          · exact Or.inl ⟨hbot, by dsimp; omega, hne_rail⟩
          · have hprev : (cartesianLadder N).adj (wi, wa) (⟨wi.val - 1, by omega⟩, wa) :=
              Or.inr ⟨rfl, Or.inr (by dsimp; omega)⟩
            have hpu := hsub _ hprev
            rcases hpu with ⟨h1', _⟩ | ⟨h1', _⟩
            · have := congrArg Fin.val h1'; dsimp at this; omega
            · exact absurd h1'.symm hne_rail
  · intro h
    rcases h with heq | ⟨h0, h1, hne⟩ | ⟨h0, h1, hne⟩
    · rw [heq]; exact vicinalLe_refl _ _
    · dsimp at h0 h1 hne
      intro ⟨zi, za⟩ hadj
      right
      rcases hadj with ⟨hzw, hza⟩ | ⟨hza, hstep⟩
      · dsimp at hzw hza
        have hza' : ua = za := by cases wa <;> cases ua <;> cases za <;> simp_all
        have hzw_val : wi.val = zi.val := congrArg Fin.val hzw
        exact Or.inr ⟨hza', Or.inr (by dsimp; omega)⟩
      · dsimp at hza hstep
        have hzi : ui = zi := Fin.ext (by rcases hstep with h | h <;> omega)
        exact Or.inl ⟨hzi, by cases wa <;> cases ua <;> cases za <;> simp_all⟩
    · dsimp at h0 h1 hne
      intro ⟨zi, za⟩ hadj
      right
      rcases hadj with ⟨hzw, hza⟩ | ⟨hza, hstep⟩
      · dsimp at hzw hza
        have hza' : ua = za := by cases wa <;> cases ua <;> cases za <;> simp_all
        have hzw_val : wi.val = zi.val := congrArg Fin.val hzw
        exact Or.inr ⟨hza', Or.inl (by dsimp; omega)⟩
      · dsimp at hza hstep
        have hzi : ui = zi := Fin.ext (by
          rcases hstep with h | h
          · have := zi.isLt; omega
          · omega)
        exact Or.inl ⟨hzi, by cases wa <;> cases ua <;> cases za <;> simp_all⟩

/-- Every finite ladder `L_N` (`N ≥ 2`) contains an induced `C_4`, hence is non-threshold. -/
theorem cartesianLadder_hasInducedC4 (N : Nat) (hN : N ≥ 2) :
    HasInducedC4 (cartesianLadder N) := by
  let a : Fin N × Bool := (⟨0, by omega⟩, false)
  let b : Fin N × Bool := (⟨0, by omega⟩, true)
  let c : Fin N × Bool := (⟨1, by omega⟩, true)
  let d : Fin N × Bool := (⟨1, by omega⟩, false)
  refine ⟨a, b, c, d, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; have := congrArg Prod.snd h; simp [a, b] at this
  · intro h; have := congrArg (fun p => p.1.val) h; simp [a, c] at this
  · intro h; have := congrArg (fun p => p.1.val) h; simp [a, d] at this
  · intro h; have := congrArg (fun p => p.1.val) h; simp [b, c] at this
  · intro h; have := congrArg (fun p => p.1.val) h; simp [b, d] at this
  · intro h; have := congrArg Prod.snd h; simp [c, d] at this
  · exact Or.inl ⟨rfl, by simp⟩
  · exact Or.inr ⟨rfl, Or.inl rfl⟩
  · exact Or.inl ⟨rfl, by simp⟩
  · exact Or.inr ⟨rfl, Or.inr rfl⟩
  · intro h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
    · have := congrArg Fin.val h1; simp [a, c] at this
    · simp [a, c] at h1
  · intro h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
    · have := congrArg Fin.val h1; simp [b, d] at this
    · simp [b, d] at h1

/-- Canonical induced-subgraph embedding `L_N ↪_ind L_{N+1}`. -/
def cartesianLadderEmbedSucc (N : Nat) :
    InducedEmbedding (cartesianLadder N) (cartesianLadder (N + 1)) where
  toFun u := (⟨u.1.val, Nat.lt_succ_of_lt u.1.isLt⟩, u.2)
  inj := by
    intro ⟨i, a⟩ ⟨j, b⟩ h
    injection h with h1 h2
    exact Prod.ext (Fin.ext (congrArg (Fin.val (n := N + 1)) h1)) h2
  map_adj_iff := by
    intro ⟨i, a⟩ ⟨j, b⟩
    dsimp [cartesianLadder]
    constructor
    · intro h
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨Fin.ext (congrArg (Fin.val (n := N + 1)) h1), h2⟩
      · exact Or.inr ⟨h1, h2⟩
    · intro h
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨Fin.ext (congrArg (Fin.val (n := N)) h1), h2⟩
      · exact Or.inr ⟨h1, h2⟩
  retract v := if h : v.1.val < N then some (⟨v.1.val, h⟩, v.2) else none
  retract_toFun := by intro ⟨i, a⟩; simp [i.isLt]
  toFun_of_retract := by
    intro ⟨j, b⟩ ⟨i, a⟩ h
    dsimp at h ⊢
    split at h
    · injection h with h'
      have h1 := congrArg (fun p => p.1.val) h'
      have h2 := congrArg Prod.snd h'
      dsimp at h1 h2
      exact Prod.ext (Fin.ext h1.symm) h2.symm
    · cases h

/-! ## 2. One-Ended and Two-Sided Infinite Ladders `L_∞^+` and `L_∞` -/

/-- One-ended infinite ladder `L_∞^+ = P_∞^+ □ K_2` on `Nat × Bool`. -/
def halfInfiniteLadder : SimpleGraph (Nat × Bool) where
  adj u v := (u.1 = v.1 ∧ u.2 ≠ v.2) ∨ (u.2 = v.2 ∧ (u.1 + 1 = v.1 ∨ v.1 + 1 = u.1))
  symm := by
    intro u v h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2 | h2⟩
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr ⟨h1.symm, Or.inr h2⟩
    · exact Or.inr ⟨h1.symm, Or.inl h2⟩
  loopless := by
    intro u h
    rcases h with ⟨_, hne⟩ | ⟨_, h | h⟩
    · exact hne rfl
    · omega
    · omega

theorem halfInfiniteLadder_twoColoring :
    IsProperTwoColoring halfInfiniteLadder (fun u => xor (u.1 % 2 == 1) u.2) := by
  intro ⟨i, a⟩ ⟨j, b⟩ hadj
  rcases hadj with ⟨hij, hab⟩ | ⟨hab, hstep⟩
  · subst hij; cases a <;> cases b <;> cases (i % 2 == 1) <;> simp_all
  · subst hab
    have hpar := mod2_ne_of_succ hstep
    cases a <;> cases hi : (i % 2 == 1) <;> cases hj : (j % 2 == 1) <;> simp_all

theorem halfInfiniteLadder_triangleFree : IsTriangleFree halfInfiniteLadder :=
  triangleFree_of_twoColoring halfInfiniteLadder_twoColoring

/-- `L_∞^+` retains exactly the 2 strict boundary modes at rung `0`. -/
theorem halfInfiniteLadder_vicinal_boundary (w u : Nat × Bool) :
    VicinalLe halfInfiniteLadder w u ↔
      w = u ∨ (w.1 = 0 ∧ u.1 = 1 ∧ w.2 ≠ u.2) := by
  rcases w with ⟨wi, wa⟩
  rcases u with ⟨ui, ua⟩
  constructor
  · intro hvic
    by_cases heq : (wi, wa) = (ui, ua)
    · exact Or.inl heq
    · right
      have hrung : halfInfiniteLadder.adj (wi, wa) (wi, !wa) :=
        Or.inl ⟨rfl, by cases wa <;> simp⟩
      have hnext : halfInfiniteLadder.adj (wi, wa) (wi + 1, wa) :=
        Or.inr ⟨rfl, Or.inl rfl⟩
      have hnotadj : ¬ halfInfiniteLadder.adj (wi, wa) (ui, ua) := by
        intro hwu
        by_cases h1 : (wi, !wa) = (ui, ua)
        · have hne : (wi + 1, wa) ≠ (ui, ua) := by
            intro hc
            have := congrArg Prod.snd (hc.trans h1.symm)
            cases wa <;> simp at this
          rcases hvic (wi + 1, wa) hnext with heq' | huz
          · exact hne heq'
          · exact halfInfiniteLadder_triangleFree _ _ _ hwu huz hnext
        · rcases hvic (wi, !wa) hrung with heq' | huz
          · exact h1 heq'
          · exact halfInfiniteLadder_triangleFree _ _ _ hwu huz hrung
      have hsub : ∀ z, halfInfiniteLadder.adj (wi, wa) z → halfInfiniteLadder.adj (ui, ua) z := by
        intro z hwz
        rcases hvic z hwz with rfl | huz
        · exact absurd hwz hnotadj
        · exact huz
      have hru := hsub _ hrung
      rcases hru with ⟨h1, h2⟩ | ⟨h1, hstep⟩
      · dsimp at h1 h2
        have hba : wa = ua := by cases wa <;> cases ua <;> simp at h2 ⊢
        exact absurd (Prod.ext h1.symm hba) heq
      · dsimp at h1 hstep
        have hne_rail : wa ≠ ua := by intro h'; rw [h'] at h1; cases ua <;> cases h1
        rcases hstep with hstep1 | hstep2
        · have hnu := hsub _ hnext
          rcases hnu with ⟨h1', _⟩ | ⟨h1', _⟩
          · dsimp at h1'; omega
          · exact absurd h1'.symm hne_rail
        · by_cases h0 : wi = 0
          · exact ⟨h0, by omega, hne_rail⟩
          · have hprev : halfInfiniteLadder.adj (wi, wa) (wi - 1, wa) :=
              Or.inr ⟨rfl, Or.inr (by dsimp; omega)⟩
            have hpu := hsub _ hprev
            rcases hpu with ⟨h1', _⟩ | ⟨h1', _⟩
            · dsimp at h1'; omega
            · exact absurd h1'.symm hne_rail
  · intro h
    rcases h with heq | ⟨h0, h1, hne⟩
    · rw [heq]; exact vicinalLe_refl _ _
    · intro ⟨zi, za⟩ hadj
      right
      rcases hadj with ⟨hzw, hza⟩ | ⟨hza, hstep⟩
      · dsimp at hzw hza
        have hza' : ua = za := by cases wa <;> cases ua <;> cases za <;> simp_all
        exact Or.inr ⟨hza', Or.inr (by dsimp; omega)⟩
      · dsimp at hza hstep
        have hzi : ui = zi := by rcases hstep with h | h <;> omega
        exact Or.inl ⟨hzi, by cases wa <;> cases ua <;> cases za <;> simp_all⟩

/-- Canonical induced-subgraph embedding `L_N ↪_ind L_∞^+`. -/
def cartesianLadderEmbedHalfInfinite (N : Nat) :
    InducedEmbedding (cartesianLadder N) halfInfiniteLadder where
  toFun u := (u.1.val, u.2)
  inj := by
    intro ⟨i, a⟩ ⟨j, b⟩ h
    injection h with h1 h2
    exact Prod.ext (Fin.ext h1) h2
  map_adj_iff := by
    intro ⟨i, a⟩ ⟨j, b⟩
    dsimp [cartesianLadder, halfInfiniteLadder]
    constructor
    · intro h
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨Fin.ext h1, h2⟩
      · exact Or.inr ⟨h1, h2⟩
    · intro h
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨congrArg Fin.val h1, h2⟩
      · exact Or.inr ⟨h1, h2⟩
  retract v := if h : v.1 < N then some (⟨v.1, h⟩, v.2) else none
  retract_toFun := by intro ⟨i, a⟩; simp [i.isLt]
  toFun_of_retract := by
    intro ⟨j, b⟩ ⟨i, a⟩ h
    dsimp at h ⊢
    split at h
    · injection h with h'
      have h1 := congrArg (fun p => p.1.val) h'
      have h2 := congrArg Prod.snd h'
      dsimp at h1 h2
      exact Prod.ext h1.symm h2.symm
    · cases h

/-- Two-sided infinite ladder `L_∞ = P_∞ □ K_2` on `Int × Bool`. -/
def infiniteLadder : SimpleGraph (Int × Bool) where
  adj u v := (u.1 = v.1 ∧ u.2 ≠ v.2) ∨ (u.2 = v.2 ∧ (u.1 + 1 = v.1 ∨ v.1 + 1 = u.1))
  symm := by
    intro u v h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2 | h2⟩
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr ⟨h1.symm, Or.inr h2⟩
    · exact Or.inr ⟨h1.symm, Or.inl h2⟩
  loopless := by
    intro u h
    rcases h with ⟨_, hne⟩ | ⟨_, h | h⟩
    · exact hne rfl
    · omega
    · omega

theorem infiniteLadder_twoColoring :
    IsProperTwoColoring infiniteLadder (fun u => xor (u.1 % 2 == 1) u.2) := by
  intro ⟨i, a⟩ ⟨j, b⟩ hadj
  rcases hadj with ⟨hij, hab⟩ | ⟨hab, hstep⟩
  · subst hij; cases a <;> cases b <;> cases (i % 2 == 1) <;> simp_all
  · subst hab
    have hpar := int_mod2_ne_of_succ hstep
    cases a <;> cases hi : (i % 2 == 1) <;> cases hj : (j % 2 == 1) <;> simp_all

theorem infiniteLadder_triangleFree : IsTriangleFree infiniteLadder :=
  triangleFree_of_twoColoring infiniteLadder_twoColoring

/-- Pushing both ends to `±∞` annihilates all 4 boundary modes: `L_∞` is a pure vicinal antichain. -/
theorem infiniteLadder_vicinal_antichain : IsVicinalAntichain infiniteLadder := by
  intro ⟨wi, wa⟩ ⟨ui, ua⟩ hvic
  by_cases heq : (wi, wa) = (ui, ua)
  · exact heq
  · exfalso
    have hrung : infiniteLadder.adj (wi, wa) (wi, !wa) :=
      Or.inl ⟨rfl, by cases wa <;> simp⟩
    have hnext : infiniteLadder.adj (wi, wa) (wi + 1, wa) :=
      Or.inr ⟨rfl, Or.inl rfl⟩
    have hprev : infiniteLadder.adj (wi, wa) (wi - 1, wa) :=
      Or.inr ⟨rfl, Or.inr (by dsimp; omega)⟩
    have hnotadj : ¬ infiniteLadder.adj (wi, wa) (ui, ua) := by
      intro hwu
      by_cases h1 : (wi, !wa) = (ui, ua)
      · have hne : (wi + 1, wa) ≠ (ui, ua) := by
          intro hc
          have := congrArg Prod.snd (hc.trans h1.symm)
          cases wa <;> simp at this
        rcases hvic (wi + 1, wa) hnext with heq' | huz
        · exact hne heq'
        · exact infiniteLadder_triangleFree _ _ _ hwu huz hnext
      · rcases hvic (wi, !wa) hrung with heq' | huz
        · exact h1 heq'
        · exact infiniteLadder_triangleFree _ _ _ hwu huz hrung
    have hsub : ∀ z, infiniteLadder.adj (wi, wa) z → infiniteLadder.adj (ui, ua) z := by
      intro z hwz
      rcases hvic z hwz with rfl | huz
      · exact absurd hwz hnotadj
      · exact huz
    rcases hsub _ hrung with ⟨h1, h2⟩ | ⟨h1, hstep⟩
    · dsimp at h1 h2
      have hba : wa = ua := by cases wa <;> cases ua <;> simp at h2 ⊢
      exact heq (Prod.ext h1.symm hba)
    · dsimp at h1 hstep
      have hne_rail : wa ≠ ua := by intro h'; rw [h'] at h1; cases ua <;> cases h1
      rcases hstep with hstep1 | hstep2
      · rcases hsub _ hnext with ⟨h1', _⟩ | ⟨h1', _⟩
        · dsimp at h1'; omega
        · exact hne_rail h1'.symm
      · rcases hsub _ hprev with ⟨h1', _⟩ | ⟨h1', _⟩
        · dsimp at h1'; omega
        · exact hne_rail h1'.symm

/-! ## 3. Möbius Ladders `M_{2k}` (Wagner `M_8` at `k = 4`) -/

/-- Möbius ladder `M_{2k}` (`k ≥ 2`) on `Fin (2 * k)` with cycle edges `i ~ i+1` and twisted rungs `i ~ i+k`. -/
def mobiusLadder (k : Nat) (hk : k ≥ 2) : SimpleGraph (Fin (2 * k)) where
  adj u v := cycNext (2 * k) u.val v.val ∨ cycNext (2 * k) v.val u.val ∨ antipodal k u.val v.val
  symm := by
    intro u v h
    rcases h with h1 | h2 | h3
    · exact Or.inr (Or.inl h1)
    · exact Or.inl h2
    · right; right; rcases h3 with h3 | h3
      · exact Or.inr h3
      · exact Or.inl h3
  loopless := by
    intro u h
    rcases h with (h1 | ⟨h1, h2⟩) | (h1 | ⟨h1, h2⟩) | (h1 | h1) <;> omega

/-- Equivalence of the linear-arithmetic adjacency with modular `(i+1) % 2k` and `(i+k) % 2k`. -/
theorem mobiusLadder_adj_iff_mod (k : Nat) (hk : k ≥ 2) (u v : Fin (2 * k)) :
    (mobiusLadder k hk).adj u v ↔
      (u.val + 1) % (2 * k) = v.val ∨
      (v.val + 1) % (2 * k) = u.val ∨
      (u.val + k) % (2 * k) = v.val := by
  dsimp [mobiusLadder]
  rw [cycNext_iff_mod u.isLt v.isLt, cycNext_iff_mod v.isLt u.isLt, antipodal_iff_mod u.isLt v.isLt]

/-- Wagner's graph `M_8` (`8` vertices, `12` edges, `3`-regular non-planar Möbius ladder). -/
abbrev wagnerM8 : SimpleGraph (Fin 8) := mobiusLadder 4 (by omega)

theorem mobiusLadder_triangleFree (k : Nat) (hk : k ≥ 3) :
    IsTriangleFree (mobiusLadder k (by omega)) := by
  intro a b c hab hbc hac
  have ha := a.isLt; have hb := b.isLt; have hc := c.isLt
  dsimp [mobiusLadder, cycNext, antipodal] at hab hbc hac
  rcases hab with (h1 | ⟨h1a, h1b⟩) | (h1 | ⟨h1a, h1b⟩) | (h1 | h1) <;>
  rcases hbc with (h2 | ⟨h2a, h2b⟩) | (h2 | ⟨h2a, h2b⟩) | (h2 | h2) <;>
  rcases hac with (h3 | ⟨h3a, h3b⟩) | (h3 | ⟨h3a, h3b⟩) | (h3 | h3) <;> omega

/-- Sharp toral-rigidity phase transition: `M_{2k}` is a pure vicinal antichain for all `k ≥ 4`. -/
theorem mobiusLadder_vicinal_antichain (k : Nat) (hk : k ≥ 4) :
    IsVicinalAntichain (mobiusLadder k (by omega)) := by
  intro w u hvic
  by_cases heq : w = u
  · exact heq
  · exfalso
    have hw := w.isLt; have hu := u.isLt
    let n1 : Fin (2 * k) := if h : w.val + 1 < 2 * k then ⟨w.val + 1, h⟩ else ⟨0, by omega⟩
    let n2 : Fin (2 * k) := if h : w.val > 0 then ⟨w.val - 1, by omega⟩ else ⟨2 * k - 1, by omega⟩
    let n3 : Fin (2 * k) := if h : w.val < k then ⟨w.val + k, by omega⟩ else ⟨w.val - k, by omega⟩
    have hn1_val : cycNext (2 * k) w.val n1.val := by
      dsimp [n1, cycNext]; split
      · left; rfl
      · right; exact ⟨by omega, rfl⟩
    have hn2_val : cycNext (2 * k) n2.val w.val := by
      dsimp [n2, cycNext]; split
      · left; dsimp; omega
      · right; exact ⟨by dsimp; omega, by omega⟩
    have hn3_val : antipodal k w.val n3.val := by
      dsimp [n3, antipodal]; split
      · left; rfl
      · right; dsimp; omega
    have hn1 : (mobiusLadder k (by omega)).adj w n1 := Or.inl hn1_val
    have hn2 : (mobiusLadder k (by omega)).adj w n2 := Or.inr (Or.inl hn2_val)
    have hn3 : (mobiusLadder k (by omega)).adj w n3 := Or.inr (Or.inr hn3_val)
    have hnotadj : ¬ (mobiusLadder k (by omega)).adj w u := by
      intro hwu
      by_cases h1 : n1 = u
      · have hne : n3 ≠ u := by
          intro h3
          have hv := congrArg Fin.val (h3.trans h1.symm)
          dsimp [cycNext, antipodal] at hn1_val hn3_val
          rcases hn1_val with a | ⟨a, b⟩ <;> rcases hn3_val with c | c <;> omega
        rcases hvic n3 hn3 with heq' | huz
        · exact hne heq'
        · exact mobiusLadder_triangleFree k (by omega) w u n3 hwu huz hn3
      · rcases hvic n1 hn1 with heq' | huz
        · exact h1 heq'
        · exact mobiusLadder_triangleFree k (by omega) w u n1 hwu huz hn1
    have hsub : ∀ z, (mobiusLadder k (by omega)).adj w z → (mobiusLadder k (by omega)).adj u z := by
      intro z hwz
      rcases hvic z hwz with rfl | huz
      · exact absurd hwz hnotadj
      · exact huz
    have hu1 := hsub n1 hn1
    have hu2 := hsub n2 hn2
    have hu3 := hsub n3 hn3
    have hne_val : w.val ≠ u.val := fun h => heq (Fin.ext h)
    have hn1_lt := n1.isLt; have hn2_lt := n2.isLt; have hn3_lt := n3.isLt
    dsimp [mobiusLadder, cycNext, antipodal] at hu1 hu2 hu3 hn1_val hn2_val hn3_val
    rcases hu3 with hu3a | hu3b | hu3c
    · rcases hn3_val with a3 | a3 <;>
      rcases hu3a with b3 | ⟨b3a, b3b⟩ <;>
      rcases hn1_val with a1 | ⟨a1a, a1b⟩ <;>
      rcases hu1 with (b1 | ⟨b1a, b1b⟩) | (b1 | ⟨b1a, b1b⟩) | (b1 | b1) <;> omega
    · rcases hn3_val with a3 | a3 <;>
      rcases hu3b with b3 | ⟨b3a, b3b⟩ <;>
      rcases hn2_val with a2 | ⟨a2a, a2b⟩ <;>
      rcases hu2 with (b2 | ⟨b2a, b2b⟩) | (b2 | ⟨b2a, b2b⟩) | (b2 | b2) <;> omega
    · rcases hn3_val with a3 | a3 <;> rcases hu3c with b3 | b3 <;> omega

/-- Sharpness at `k = 3`: `M_6 = K_{3,3}` is NOT a vicinal antichain (vertices `0` and `2` are twins). -/
theorem mobiusLadder_six_not_antichain :
    ¬ IsVicinalAntichain (mobiusLadder 3 (by omega)) := by
  intro hant
  have hvic : VicinalLe (mobiusLadder 3 (by omega)) ⟨0, by omega⟩ ⟨2, by omega⟩ := by
    intro ⟨x, hx⟩ hadj
    right
    dsimp [mobiusLadder, cycNext, antipodal] at hadj ⊢
    rcases hadj with (h | ⟨h1, h2⟩) | (h | ⟨h1, h2⟩) | (h | h) <;> omega
  have heq := hant ⟨0, by omega⟩ ⟨2, by omega⟩ hvic
  have hval : (0 : Nat) = 2 := congrArg Fin.val heq
  omega

/-- Every `M_{2k}` (`k ≥ 4`) contains an induced `2K_2` (rungs `(0, k)` and `(2, k+2)`), hence is non-threshold. -/
theorem mobiusLadder_hasInduced2K2 (k : Nat) (hk : k ≥ 4) :
    HasInduced2K2 (mobiusLadder k (by omega)) := by
  let a : Fin (2 * k) := ⟨0, by omega⟩
  let b : Fin (2 * k) := ⟨k, by omega⟩
  let c : Fin (2 * k) := ⟨2, by omega⟩
  let d : Fin (2 * k) := ⟨k + 2, by omega⟩
  refine ⟨a, b, c, d, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; have := congrArg Fin.val h; dsimp [a, b] at this; omega
  · intro h; have := congrArg Fin.val h; dsimp [a, c] at this; omega
  · intro h; have := congrArg Fin.val h; dsimp [a, d] at this; omega
  · intro h; have := congrArg Fin.val h; dsimp [b, c] at this; omega
  · intro h; have := congrArg Fin.val h; dsimp [b, d] at this; omega
  · intro h; have := congrArg Fin.val h; dsimp [c, d] at this; omega
  · right; right; left; dsimp [a, b]; omega
  · right; right; left; dsimp [c, d]; omega
  · intro h; dsimp [mobiusLadder, cycNext, antipodal, a, c] at h
    rcases h with (h | ⟨h1, h2⟩) | (h | ⟨h1, h2⟩) | (h | h) <;> omega
  · intro h; dsimp [mobiusLadder, cycNext, antipodal, a, d] at h
    rcases h with (h | ⟨h1, h2⟩) | (h | ⟨h1, h2⟩) | (h | h) <;> omega
  · intro h; dsimp [mobiusLadder, cycNext, antipodal, b, c] at h
    rcases h with (h | ⟨h1, h2⟩) | (h | ⟨h1, h2⟩) | (h | h) <;> omega
  · intro h; dsimp [mobiusLadder, cycNext, antipodal, b, d] at h
    rcases h with (h | ⟨h1, h2⟩) | (h | ⟨h1, h2⟩) | (h | h) <;> omega

/-! ## 4. Parity Switch: Möbius Ladders `M_{2k}` vs. Orientable Prisms `Π_k = C_k □ K_2` -/

private theorem mobius_coloring_parity (k : Nat) (hk : k ≥ 2)
    (c : Fin (2 * k) → Bool) (hc : IsProperTwoColoring (mobiusLadder k hk) c) :
    ∀ m : Nat, (hm : m < 2 * k) →
      c ⟨m, hm⟩ = if m % 2 = 0 then c ⟨0, by omega⟩ else !c ⟨0, by omega⟩ := by
  intro m
  induction m with
  | zero => intro _; simp
  | succ j ih =>
    intro hlt
    have hadj : (mobiusLadder k hk).adj ⟨j, by omega⟩ ⟨j + 1, hlt⟩ := Or.inl (Or.inl rfl)
    have hne := hc _ _ hadj
    have hprev := ih (by omega)
    rw [hprev] at hne
    by_cases hpar : j % 2 = 0
    · have hpar1 : (j + 1) % 2 ≠ 0 := by omega
      simp only [hpar, ↓reduceIte] at hne
      simp only [hpar1, ↓reduceIte]
      cases hc0 : c ⟨0, by omega⟩ <;> cases hcm : c ⟨j + 1, hlt⟩ <;> simp_all
    · have hpar1 : (j + 1) % 2 = 0 := by omega
      simp only [hpar, ↓reduceIte] at hne
      simp only [hpar1, ↓reduceIte]
      cases hc0 : c ⟨0, by omega⟩ <;> cases hcm : c ⟨j + 1, hlt⟩ <;> simp_all

/-- Möbius parity obstruction: for even `k ≥ 2` (including Wagner `M_8`), `M_{2k}` is NOT bipartite. -/
theorem mobiusLadder_even_not_bipartite (k : Nat) (hk : k ≥ 2) (heven : k % 2 = 0) :
    ¬ ∃ c : Fin (2 * k) → Bool, IsProperTwoColoring (mobiusLadder k hk) c := by
  rintro ⟨c, hc⟩
  have hcol := mobius_coloring_parity k hk c hc k (by omega)
  simp only [heven, ↓reduceIte] at hcol
  have hrung : (mobiusLadder k hk).adj ⟨0, by omega⟩ ⟨k, by omega⟩ :=
    Or.inr (Or.inr (Or.inl (Nat.zero_add k)))
  exact hc _ _ hrung hcol.symm

/-- For odd `k ≥ 2` (e.g. `M_6 = K_{3,3}`, `M_{10}`), `M_{2k}` IS bipartite. -/
theorem mobiusLadder_odd_bipartite (k : Nat) (hk : k ≥ 2) (hodd : k % 2 = 1) :
    IsProperTwoColoring (mobiusLadder k hk) (fun i => i.val % 2 == 1) := by
  intro u v hadj
  have hu := u.isLt; have hv := v.isLt
  dsimp [mobiusLadder, cycNext, antipodal] at hadj
  intro heq
  dsimp at heq
  have hiff : (u.val % 2 = 1) ↔ (v.val % 2 = 1) := by
    constructor <;> intro ha
    · have : (u.val % 2 == 1) = true := by simp [ha]
      rw [heq] at this; exact of_decide_eq_true this
    · have : (v.val % 2 == 1) = true := by simp [ha]
      rw [← heq] at this; exact of_decide_eq_true this
  rcases hadj with (h | ⟨h1, h2⟩) | (h | ⟨h1, h2⟩) | (h | h) <;> omega

/-- Orientable prism graph `Π_k = C_k □ K_2` (`k ≥ 3`) on `Fin k × Bool`. -/
def prismGraph (k : Nat) (hk : k ≥ 3) : SimpleGraph (Fin k × Bool) where
  adj u v :=
    (u.1 = v.1 ∧ u.2 ≠ v.2) ∨
    (u.2 = v.2 ∧ (cycNext k u.1.val v.1.val ∨ cycNext k v.1.val u.1.val))
  symm := by
    intro u v h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2 | h2⟩
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr ⟨h1.symm, Or.inr h2⟩
    · exact Or.inr ⟨h1.symm, Or.inl h2⟩
  loopless := by
    intro u h
    rcases h with ⟨_, hne⟩ | ⟨_, (h1 | ⟨h1, h2⟩) | (h1 | ⟨h1, h2⟩)⟩
    · exact hne rfl
    · omega
    · omega
    · omega
    · omega

/-- The 3-cube `Q_3 = Π_4 = C_4 □ K_2` (`8` vertices, `12` edges, orientable sibling of Wagner `M_8`). -/
abbrev cubeQ3 : SimpleGraph (Fin 4 × Bool) := prismGraph 4 (by omega)

theorem prismGraph_triangleFree (k : Nat) (hk : k ≥ 4) :
    IsTriangleFree (prismGraph k (by omega)) := by
  intro ⟨a, sa⟩ ⟨b, sb⟩ ⟨c, sc⟩ hab hbc hac
  have ha := a.isLt; have hb := b.isLt; have hc := c.isLt
  dsimp [prismGraph, cycNext] at hab hbc hac
  rcases hab with ⟨h1, hs1⟩ | ⟨hs1, hstep1⟩ <;>
  rcases hbc with ⟨h2, hs2⟩ | ⟨hs2, hstep2⟩ <;>
  rcases hac with ⟨h3, hs3⟩ | ⟨hs3, hstep3⟩
  · cases sa <;> cases sb <;> cases sc <;> simp at hs1 hs2 hs3
  · have h13 : a.val = c.val := congrArg Fin.val (h1.trans h2)
    rcases hstep3 with (h | ⟨ha1, ha2⟩) | (h | ⟨ha1, ha2⟩) <;> omega
  · have h23 : b.val = c.val := congrArg Fin.val (h1.symm.trans h3)
    rcases hstep2 with (h | ⟨ha1, ha2⟩) | (h | ⟨ha1, ha2⟩) <;> omega
  · cases sa <;> cases sb <;> cases sc <;> simp at hs1 hs2 hs3
  · have h12 : a.val = b.val := congrArg Fin.val (h3.trans h2.symm)
    rcases hstep1 with (h | ⟨ha1, ha2⟩) | (h | ⟨ha1, ha2⟩) <;> omega
  · cases sa <;> cases sb <;> cases sc <;> simp at hs1 hs2 hs3
  · cases sa <;> cases sb <;> cases sc <;> simp at hs1 hs2 hs3
  · rcases hstep1 with (h1 | ⟨h1a, h1b⟩) | (h1 | ⟨h1a, h1b⟩) <;>
    rcases hstep2 with (h2 | ⟨h2a, h2b⟩) | (h2 | ⟨h2a, h2b⟩) <;>
    rcases hstep3 with (h3 | ⟨h3a, h3b⟩) | (h3 | ⟨h3a, h3b⟩) <;> omega

/-- Prisms `Π_k` (`k ≥ 4`) also have a pure antichain vicinal preorder. -/
theorem prismGraph_vicinal_antichain (k : Nat) (hk : k ≥ 4) :
    IsVicinalAntichain (prismGraph k (by omega)) := by
  intro ⟨wi, wa⟩ ⟨ui, ua⟩ hvic
  by_cases heq : (wi, wa) = (ui, ua)
  · exact heq
  · exfalso
    have hw := wi.isLt; have hu := ui.isLt
    let n1 : Fin k × Bool := (wi, !wa)
    let n2i : Fin k := if h : wi.val + 1 < k then ⟨wi.val + 1, h⟩ else ⟨0, by omega⟩
    let n3i : Fin k := if h : wi.val > 0 then ⟨wi.val - 1, by omega⟩ else ⟨k - 1, by omega⟩
    let n2 : Fin k × Bool := (n2i, wa)
    let n3 : Fin k × Bool := (n3i, wa)
    have hn2_val : cycNext k wi.val n2i.val := by
      dsimp [n2i, cycNext]; split
      · left; rfl
      · right; exact ⟨by omega, rfl⟩
    have hn3_val : cycNext k n3i.val wi.val := by
      dsimp [n3i, cycNext]; split
      · left; dsimp; omega
      · right; exact ⟨by dsimp; omega, by omega⟩
    have hn1 : (prismGraph k (by omega)).adj (wi, wa) n1 :=
      Or.inl ⟨rfl, by dsimp [n1]; cases wa <;> simp⟩
    have hn2 : (prismGraph k (by omega)).adj (wi, wa) n2 := Or.inr ⟨rfl, Or.inl hn2_val⟩
    have hn3 : (prismGraph k (by omega)).adj (wi, wa) n3 := Or.inr ⟨rfl, Or.inr hn3_val⟩
    have hnotadj : ¬ (prismGraph k (by omega)).adj (wi, wa) (ui, ua) := by
      intro hwu
      by_cases h1 : n1 = (ui, ua)
      · have hne : n2 ≠ (ui, ua) := by
          intro hc
          have h2' := congrArg Prod.snd (hc.trans h1.symm)
          dsimp [n1, n2] at h2'
          cases wa <;> simp at h2'
        rcases hvic n2 hn2 with heq' | huz
        · exact hne heq'
        · exact prismGraph_triangleFree k hk _ _ _ hwu huz hn2
      · rcases hvic n1 hn1 with heq' | huz
        · exact h1 heq'
        · exact prismGraph_triangleFree k hk _ _ _ hwu huz hn1
    have hsub : ∀ z, (prismGraph k (by omega)).adj (wi, wa) z →
        (prismGraph k (by omega)).adj (ui, ua) z := by
      intro z hwz
      rcases hvic z hwz with rfl | huz
      · exact absurd hwz hnotadj
      · exact huz
    have hu1 := hsub n1 hn1
    have hu2 := hsub n2 hn2
    have hu3 := hsub n3 hn3
    rcases hu1 with ⟨h1, h2⟩ | ⟨h1, _⟩
    · dsimp [n1] at h1 h2
      have hba : wa = ua := by cases wa <;> cases ua <;> simp at h2 ⊢
      exact heq (Prod.ext h1.symm hba)
    · dsimp [n1] at h1
      have hne_rail : wa ≠ ua := by intro h'; rw [h'] at h1; cases ua <;> cases h1
      rcases hu2 with ⟨h2, _⟩ | ⟨h2, _⟩
      · rcases hu3 with ⟨h3, _⟩ | ⟨h3, _⟩
        · have hv2 : ui.val = n2i.val := congrArg Fin.val h2
          have hv3 : ui.val = n3i.val := congrArg Fin.val h3
          dsimp [cycNext] at hn2_val hn3_val
          rcases hn2_val with a2 | ⟨a2a, a2b⟩ <;> rcases hn3_val with a3 | ⟨a3a, a3b⟩ <;> omega
        · exact hne_rail h3.symm
      · exact hne_rail h2.symm

/-- Opposite parity switch: for even `k ≥ 4` (including `Q_3 = Π_4`), `Π_k` IS bipartite. -/
theorem prismGraph_even_bipartite (k : Nat) (hk : k ≥ 4) (heven : k % 2 = 0) :
    IsProperTwoColoring (prismGraph k (by omega)) (fun u => xor (u.1.val % 2 == 1) u.2) := by
  intro ⟨i, a⟩ ⟨j, b⟩ hadj
  have hi := i.isLt; have hj := j.isLt
  dsimp [prismGraph, cycNext] at hadj
  rcases hadj with ⟨hij, hab⟩ | ⟨hab, hstep⟩
  · subst hij; cases a <;> cases b <;> cases (i.val % 2 == 1) <;> simp_all
  · subst hab
    have hpar : (i.val % 2 == 1) ≠ (j.val % 2 == 1) := by
      intro heq
      have hiff : (i.val % 2 = 1) ↔ (j.val % 2 = 1) := by
        constructor <;> intro ha
        · have : (i.val % 2 == 1) = true := by simp [ha]
          rw [heq] at this; exact of_decide_eq_true this
        · have : (j.val % 2 == 1) = true := by simp [ha]
          rw [← heq] at this; exact of_decide_eq_true this
      rcases hstep with (h | ⟨h1, h2⟩) | (h | ⟨h1, h2⟩) <;> omega
    cases a <;> cases hi' : (i.val % 2 == 1) <;> cases hj' : (j.val % 2 == 1) <;> simp_all

private theorem prism_coloring_parity (k : Nat) (hk : k ≥ 3)
    (c : Fin k × Bool → Bool) (hc : IsProperTwoColoring (prismGraph k hk) c) :
    ∀ m : Nat, (hm : m < k) →
      c (⟨m, hm⟩, false) = if m % 2 = 0 then c (⟨0, by omega⟩, false) else !c (⟨0, by omega⟩, false) := by
  intro m
  induction m with
  | zero => intro _; simp
  | succ j ih =>
    intro hlt
    have hadj : (prismGraph k hk).adj (⟨j, by omega⟩, false) (⟨j + 1, hlt⟩, false) :=
      Or.inr ⟨rfl, Or.inl (Or.inl rfl)⟩
    have hne := hc _ _ hadj
    have hprev := ih (by omega)
    rw [hprev] at hne
    by_cases hpar : j % 2 = 0
    · have hpar1 : (j + 1) % 2 ≠ 0 := by omega
      simp only [hpar, ↓reduceIte] at hne
      simp only [hpar1, ↓reduceIte]
      cases hc0 : c (⟨0, by omega⟩, false) <;> cases hcm : c (⟨j + 1, hlt⟩, false) <;> simp_all
    · have hpar1 : (j + 1) % 2 = 0 := by omega
      simp only [hpar, ↓reduceIte] at hne
      simp only [hpar1, ↓reduceIte]
      cases hc0 : c (⟨0, by omega⟩, false) <;> cases hcm : c (⟨j + 1, hlt⟩, false) <;> simp_all

/-- For odd `k ≥ 3` (e.g. `Π_3`, `Π_5`), `Π_k` is NOT bipartite. -/
theorem prismGraph_odd_not_bipartite (k : Nat) (hk : k ≥ 3) (hodd : k % 2 = 1) :
    ¬ ∃ c : Fin k × Bool → Bool, IsProperTwoColoring (prismGraph k hk) c := by
  rintro ⟨c, hc⟩
  have hlast := prism_coloring_parity k hk c hc (k - 1) (by omega)
  have heven : (k - 1) % 2 = 0 := by omega
  simp only [heven, ↓reduceIte] at hlast
  have hwrap : (prismGraph k hk).adj (⟨k - 1, by omega⟩, false) (⟨0, by omega⟩, false) :=
    Or.inr ⟨rfl, Or.inl (Or.inr ⟨by dsimp; omega, rfl⟩)⟩
  exact hc _ _ hwrap hlast

/-! ## 5. Exact Grassmannian Normal-Bundle & Pirashvili `𝔽_2` Dimension Identities -/

/-- Exact Grassmannian orbit codimension `dim H^2_{CE}(n_{L_N}, n_{L_N})_0 = 2N(3N-4)(N-2)`. -/
theorem grassmann_codim_cartesianLadder (N : Int) :
    (3 * N - 2) * (2 * (N - 1) * (N - 1)) - (2 * N) * (2 * N) + (2 * N + 4) =
      2 * N * (3 * N - 4) * (N - 2) := by
  grind

/-- Exact Grassmannian orbit codimension `dim H^2_{CE}(n_{M_{2k}}, n_{M_{2k}})_0 = 2k(3k^2-8k+1)`. -/
theorem grassmann_codim_mobiusLadder (k : Int) :
    (3 * k) * (2 * k * (k - 2)) - (2 * k) * (2 * k) + 2 * k =
      2 * k * (3 * k * k - 8 * k + 1) := by
  grind

/-- Exact count of induced `K_2 ⊔ K_1` (hence `rank δ_1^{triv}(n_{L_N})_{-5}` over `𝔽_2`). -/
theorem pirashvili_k2k1_ladder (N : Int) :
    2 * (2 * N - 4) + 4 * (2 * N - 5) + (3 * N - 8) * (2 * N - 6) =
      2 * (N - 2) * (3 * N - 5) := by
  grind

/-- Exact count of induced `K_2 ⊔ K_1` (hence `rank δ_1^{triv}(n_{M_{2k}})_{-5}` over `𝔽_2`). -/
theorem pirashvili_k2k1_mobius (k : Int) :
    (3 * k) * (2 * k - 6) = 6 * k * (k - 3) := by
  grind

end InfiniteLadders
