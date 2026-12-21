import GraphDeform.WeightNegTwo

/-!
# Step 4/5 Structural Regimes and Characteristic-2 Disjointness (All `n`, Arbitrary Characteristic)

Zero-dependency Lean 4.36.0 formalization (Extended Goal E1) of:
1. Characteristic-2 Disjointness Lemmas (`local_hub_f2_block_disjoint` and
   `bipartite_block_disjointness`, Lemma 3.7(i)–(ii)).
2. Universal-Clique / Local-Hub `Bil_sym(U)` explicit cocycle, `Sq = 0`, and
   `TextbookLieAlgebra` (`bilsymCochain_textbookLie`).
3. Bipartite Universal-Core KKT explicit cocycle, `Sq = 0`, and
   `TextbookLieAlgebra` (`bipartiteCoreCochain_textbookLie`), valid over ANY
   commutative field `K` (including characteristic 2).
4. House-Bridge `sl_2` explicit cocycle, `Sq = 0`, and `TextbookLieAlgebra`
   (`houseBridgeCochain_textbookLie`), valid over ANY commutative field `K`.
-/

namespace GraphDeform

universe u

/-! ### Part 1: Characteristic-2 Bipartite-Block Disjointness Lemmas -/

section F2Disjointness

variable {n : Nat} {G : SimpleGraph n}

/-- An F_2-bipartite-block pair `(x, y, Q)`: `{x, y} ∈ E`, `Q` is a connected component
    of `G - {x, y}` contained in `N_G[x] △ N_G[y]`, with `Q_y = Q ∩ N_G(y)` and
    `Q_x = Q ∩ N_G(x)` both nonempty independent sets. -/
structure IsF2BipartiteBlock (G : SimpleGraph n) (x y : Fin n) (Q : Fin n → Prop) : Prop where
  hadj : G.adj x y = true
  not_x : ¬ Q x
  not_y : ¬ Q y
  closed : ∀ u v, Q u → v ≠ x → v ≠ y → G.adj u v = true → Q v
  connected : ∀ u v, Q u → Q v → G.ReachableAvoid (fun w => w = x ∨ w = y) u v
  in_symdiff : ∀ u, Q u → (G.adj u x = true ∧ G.adj u y = false) ∨ (G.adj u y = true ∧ G.adj u x = false)
  qy_nonempty : ∃ a, Q a ∧ G.adj a y = true
  qx_nonempty : ∃ b, Q b ∧ G.adj b x = true
  qy_indep : ∀ a₁ a₂, Q a₁ → G.adj a₁ y = true → Q a₂ → G.adj a₂ y = true → G.adj a₁ a₂ = false
  qx_indep : ∀ b₁ b₂, Q b₁ → G.adj b₁ x = true → Q b₂ → G.adj b₂ x = true → G.adj b₁ b₂ = false

/-- Helper: every vertex in `Q_x` has a neighbor in `Q_y` when `δ(G) ≥ 2`. -/
theorem IsF2BipartiteBlock.exists_qy_nbr {x y : Fin n} {Q : Fin n → Prop}
    (hB : IsF2BipartiteBlock G x y Q) (hdeg : G.minDegGeTwo)
    {b : Fin n} (hb : Q b) (hbx : G.adj b x = true) :
    ∃ a, Q a ∧ G.adj a y = true ∧ G.adj b a = true := by
  have hby : G.adj b y = false := by
    rcases hB.in_symdiff b hb with ⟨_, h⟩ | ⟨_, h⟩
    · exact h
    · rw [hbx] at h; cases h
  rcases hdeg b with ⟨u₁, u₂, hne12, hbu1, hbu2⟩
  have pick : ∀ u, G.adj b u = true → u ≠ x → Q u ∧ G.adj u y = true := by
    intro u hbu hux
    have huy : u ≠ y := fun h => by subst h; rw [hby] at hbu; cases hbu
    have huQ : Q u := hB.closed b u hb hux huy hbu
    refine ⟨huQ, ?_⟩
    rcases hB.in_symdiff u huQ with ⟨hux_a, _⟩ | ⟨huy_a, _⟩
    · exfalso; have := hB.qx_indep b u hb hbx huQ hux_a; rw [hbu] at this; cases this
    · exact huy_a
  by_cases h1 : u₁ = x
  · have h2 : u₂ ≠ x := fun h => hne12 (h1.trans h.symm)
    rcases pick u₂ hbu2 h2 with ⟨hQ, hy⟩
    exact ⟨u₂, hQ, hy, hbu2⟩
  · rcases pick u₁ hbu1 h1 with ⟨hQ, hy⟩
    exact ⟨u₁, hQ, hy, hbu1⟩

/-- Symmetric helper: every vertex in `Q_y` has a neighbor in `Q_x` when `δ(G) ≥ 2`. -/
theorem IsF2BipartiteBlock.exists_qx_nbr {x y : Fin n} {Q : Fin n → Prop}
    (hB : IsF2BipartiteBlock G x y Q) (hdeg : G.minDegGeTwo)
    {a : Fin n} (ha : Q a) (hay : G.adj a y = true) :
    ∃ b, Q b ∧ G.adj b x = true ∧ G.adj a b = true := by
  have hax : G.adj a x = false := by
    rcases hB.in_symdiff a ha with ⟨_, h⟩ | ⟨_, h⟩
    · rw [hay] at h; cases h
    · exact h
  rcases hdeg a with ⟨u₁, u₂, hne12, hau1, hau2⟩
  have pick : ∀ u, G.adj a u = true → u ≠ y → Q u ∧ G.adj u x = true := by
    intro u hau huy
    have hux : u ≠ x := fun h => by subst h; rw [hax] at hau; cases hau
    have huQ : Q u := hB.closed a u ha hux huy hau
    refine ⟨huQ, ?_⟩
    rcases hB.in_symdiff u huQ with ⟨hux_a, _⟩ | ⟨huy_a, _⟩
    · exact hux_a
    · exfalso; have := hB.qy_indep a u ha hay huQ huy_a; rw [hau] at this; cases this
  by_cases h1 : u₁ = y
  · have h2 : u₂ ≠ y := fun h => hne12 (h1.trans h.symm)
    rcases pick u₂ hau2 h2 with ⟨hQ, hx⟩
    exact ⟨u₂, hQ, hx, hau2⟩
  · rcases pick u₁ hau1 h1 with ⟨hQ, hx⟩
    exact ⟨u₁, hQ, hx, hau1⟩

/-- Lemma 3.7(i) (Local-hub vs. F_2-block disjointness):
    For any local hub `(z, Q')` and any F_2-bipartite-block `(x, y, Q)` in a graph
    with `δ(G) ≥ 2`, we have `z ∉ Q` and `Q' ∩ (Q ∪ {x, y}) = ∅`. -/
theorem local_hub_f2_block_disjoint (hdeg : G.minDegGeTwo)
    {z x y : Fin n} {Q' Q : Fin n → Prop}
    (hH : G.IsLocalHub z Q') (hB : IsF2BipartiteBlock G x y Q) :
    ¬ Q z ∧ ∀ u, Q' u → ¬ (Q u ∨ u = x ∨ u = y) := by
  have hxy : x ≠ y := G.ne_of_adj hB.hadj
  -- First prove ¬ Q z
  have hz_not_Q : ¬ Q z := by
    intro hzQ
    rcases hH.nonempty with ⟨u, huQ'⟩
    have hzu : G.adj z u = true := hH.in_nbhd u huQ'
    rcases hB.in_symdiff z hzQ with ⟨hzx, hzy⟩ | ⟨hzy, hzx⟩
    · -- z ∈ Q_x: every neighbor u of z lies in {x} ∪ Q_y, hence is adjacent to y,
      -- while y ≠ z and ¬ G.adj z y, so y ∈ Q' ⊆ N_G(z), contradiction!
      have hzy_ne : y ≠ z := fun h => hB.not_y (h ▸ hzQ)
      have huy : G.adj u y = true := by
        by_cases hux : u = x
        · exact hux ▸ hB.hadj
        · have huy_ne : u ≠ y := fun h => by subst h; rw [hzy] at hzu; cases hzu
          have huQ : Q u := hB.closed z u hzQ hux huy_ne hzu
          rcases hB.in_symdiff u huQ with ⟨hux_a, _⟩ | ⟨huy_a, _⟩
          · exfalso; have := hB.qx_indep z u hzQ hzx huQ hux_a; rw [hzu] at this; cases this
          · exact huy_a
      have hyQ' : Q' y := hH.closed u y huQ' hzy_ne huy
      have hzy_a : G.adj z y = true := hH.in_nbhd y hyQ'
      rw [hzy] at hzy_a; cases hzy_a
    · -- Symmetric: z ∈ Q_y, every neighbor u of z is adjacent to x, forcing x ∈ Q' ⊆ N_G(z)
      have hzx_ne : x ≠ z := fun h => hB.not_x (h ▸ hzQ)
      have hux : G.adj u x = true := by
        by_cases huy : u = y
        · exact huy ▸ (G.symm x y ▸ hB.hadj)
        · have hux_ne : u ≠ x := fun h => by subst h; rw [hzx] at hzu; cases hzu
          have huQ : Q u := hB.closed z u hzQ hux_ne huy hzu
          rcases hB.in_symdiff u huQ with ⟨hux_a, _⟩ | ⟨huy_a, _⟩
          · exact hux_a
          · exfalso; have := hB.qy_indep z u hzQ hzy huQ huy_a; rw [hzu] at this; cases this
      have hxQ' : Q' x := hH.closed u x huQ' hzx_ne hux
      have hzx_a : G.adj z x = true := hH.in_nbhd x hxQ'
      rw [hzx] at hzx_a; cases hzx_a
  refine ⟨hz_not_Q, ?_⟩
  intro u huQ' huS
  by_cases hzx : z = x
  · subst hzx
    have hu_adj_z : G.adj z u = true := hH.in_nbhd u huQ'
    rcases huS with huQ | rfl | rfl
    · rcases hB.in_symdiff u huQ with ⟨hux_a, _⟩ | ⟨_, hux_no⟩
      · rcases hB.exists_qy_nbr hdeg huQ hux_a with ⟨a, haQ, _, hua⟩
        have haz : a ≠ z := fun h => hB.not_x (h ▸ haQ)
        have haQ' : Q' a := hH.closed u a huQ' haz hua
        have haz_a : G.adj z a = true := hH.in_nbhd a haQ'
        rcases hB.in_symdiff a haQ with ⟨_, hay_no⟩ | ⟨_, hax_no⟩
        · rcases hB.exists_qy_nbr hdeg huQ hux_a with ⟨_, _, _, _⟩
          -- actually a has G.adj a y = true from exists_qy_nbr!
          have := hB.qx_indep u a huQ hux_a haQ (G.symm z a ▸ haz_a)
          rw [hua] at this; cases this
        · rw [G.symm z a] at haz_a; rw [hax_no] at haz_a; cases haz_a
      · rw [G.symm z u] at hu_adj_z; rw [hux_no] at hu_adj_z; cases hu_adj_z
    · exfalso; rw [G.loopless] at hu_adj_z; cases hu_adj_z
    · rcases hB.qy_nonempty with ⟨a, haQ, hay⟩
      have haz : a ≠ z := fun h => hB.not_x (h ▸ haQ)
      have haQ' : Q' a := hH.closed u a huQ' haz (G.symm a u ▸ hay)
      have hza : G.adj z a = true := hH.in_nbhd a haQ'
      rcases hB.in_symdiff a haQ with ⟨_, hay_no⟩ | ⟨_, hax_no⟩
      · rw [hay] at hay_no; cases hay_no
      · rw [G.symm z a] at hza; rw [hax_no] at hza; cases hza
  · by_cases hzy : z = y
    · subst hzy
      have hu_adj_z : G.adj z u = true := hH.in_nbhd u huQ'
      rcases huS with huQ | rfl | rfl
      · rcases hB.in_symdiff u huQ with ⟨_, huy_no⟩ | ⟨huy_a, _⟩
        · rw [G.symm z u] at hu_adj_z; rw [huy_no] at hu_adj_z; cases hu_adj_z
        · rcases hB.exists_qx_nbr hdeg huQ huy_a with ⟨b, hbQ, hbx, hub⟩
          have hbz : b ≠ z := fun h => hB.not_y (h ▸ hbQ)
          have hbQ' : Q' b := hH.closed u b huQ' hbz hub
          have hzb : G.adj z b = true := hH.in_nbhd b hbQ'
          rcases hB.in_symdiff b hbQ with ⟨_, hby_no⟩ | ⟨_, hbx_no⟩
          · rw [G.symm z b] at hzb; rw [hby_no] at hzb; cases hzb
          · rw [hbx] at hbx_no; cases hbx_no
      · rcases hB.qx_nonempty with ⟨b, hbQ, hbx⟩
        have hbz : b ≠ z := fun h => hB.not_y (h ▸ hbQ)
        have hbQ' : Q' b := hH.closed u b huQ' hbz (G.symm b u ▸ hbx)
        have hzb : G.adj z b = true := hH.in_nbhd b hbQ'
        rcases hB.in_symdiff b hbQ with ⟨_, hby_no⟩ | ⟨_, hbx_no⟩
        · rw [G.symm z b] at hzb; rw [hby_no] at hzb; cases hzb
        · rw [hbx] at hbx_no; cases hbx_no
      · exfalso; rw [G.loopless] at hu_adj_z; cases hu_adj_z
    · -- z ∉ {x, y} and z ∉ Q: since Q ∪ {x, y} is connected in G - z,
      -- Q ∪ {x, y} ⊆ Q' ⊆ N_G(z), so z is adjacent to x, y, and some a ∈ Q,
      -- forcing z ∈ Q, contradiction!
      have hQ_to_xy : ∀ v, Q v → Q' v → Q' x ∧ Q' y := by
        intro v hvQ hvQ'
        rcases hB.in_symdiff v hvQ with ⟨hvx, _⟩ | ⟨hvy, _⟩
        · have hxQ' : Q' x := hH.closed v x hvQ' (Ne.symm hzx) hvx
          exact ⟨hxQ', hH.closed x y hxQ' (Ne.symm hzy) hB.hadj⟩
        · have hyQ' : Q' y := hH.closed v y hvQ' (Ne.symm hzy) hvy
          exact ⟨hH.closed y x hyQ' (Ne.symm hzx) (G.symm x y ▸ hB.hadj), hyQ'⟩
      have hxyQ' : Q' x ∧ Q' y := by
        rcases huS with huQ | hux | huy
        · exact hQ_to_xy u huQ huQ'
        · subst hux; exact ⟨huQ', hH.closed u y huQ' (Ne.symm hzy) hB.hadj⟩
        · subst huy; exact ⟨hH.closed u x huQ' (Ne.symm hzx) (G.symm x u ▸ hB.hadj), huQ'⟩
      rcases hB.qx_nonempty with ⟨b, hbQ, hbx⟩
      have hbz : b ≠ z := fun h => hz_not_Q (h ▸ hbQ)
      have hbQ' : Q' b := hH.closed x b hxyQ'.1 hbz (G.symm b x ▸ hbx)
      have hzb : G.adj z b = true := hH.in_nbhd b hbQ'
      exact hz_not_Q (hB.closed b z hbQ hzx hzy (G.symm z b ▸ hzb))

/-- Lemma 3.7(ii) (Bipartite-block disjointness):
    If `(x₁, y₁, Q₁)` and `(x₂, y₂, Q₂)` are two F_2-bipartite-blocks with `Q₁ ∩ Q₂ ≠ ∅`,
    then `Q₁ ∪ {x₁, y₁} = Q₂ ∪ {x₂, y₂}` pointwise. -/
theorem bipartite_block_disjointness (hdeg : G.minDegGeTwo)
    {x₁ y₁ x₂ y₂ : Fin n} {Q₁ Q₂ : Fin n → Prop}
    (hB₁ : IsF2BipartiteBlock G x₁ y₁ Q₁) (hB₂ : IsF2BipartiteBlock G x₂ y₂ Q₂)
    {u₀ : Fin n} (hu₁ : Q₁ u₀) (hu₂ : Q₂ u₀) :
    ∀ w : Fin n, (Q₁ w ∨ w = x₁ ∨ w = y₁) ↔ (Q₂ w ∨ w = x₂ ∨ w = y₂) := by
  -- Helper (one direction): Q₁ ∪ {x₁, y₁} ⊆ Q₂ ∪ {x₂, y₂}
  have hsub : ∀ {a₁ b₁ a₂ b₂ : Fin n} {R₁ R₂ : Fin n → Prop},
      IsF2BipartiteBlock G a₁ b₁ R₁ → IsF2BipartiteBlock G a₂ b₂ R₂ →
      (∃ u, R₁ u ∧ R₂ u) →
      ∀ w, (R₁ w ∨ w = a₁ ∨ w = b₁) → (R₂ w ∨ w = a₂ ∨ w = b₂) := by
    intro a₁ b₁ a₂ b₂ R₁ R₂ h1 h2 ⟨u, hu1, hu2⟩
    -- Step A: prove {a₂, b₂} ⊆ R₁ ∪ {a₁, b₁} (and symmetrically {a₁, b₁} ⊆ R₂ ∪ {a₂, b₂})
    have hbdry : ∀ {p₁ q₁ p₂ q₂ : Fin n} {P₁ P₂ : Fin n → Prop},
        IsF2BipartiteBlock G p₁ q₁ P₁ → IsF2BipartiteBlock G p₂ q₂ P₂ →
        ∀ z, P₁ z → P₂ z → (P₁ p₂ ∨ p₂ = p₁ ∨ p₂ = q₁) ∧ (P₁ q₂ ∨ q₂ = p₁ ∨ q₂ = q₁) := by
      intro p₁ q₁ p₂ q₂ P₁ P₂ hp1 hp2 z hz1 hz2
      -- First get whichever endpoint of {p₂, q₂} is adjacent to z into P₁ ∪ {p₁, q₁}, then the other!
      have get_other : ∀ {eA eB : Fin n},
          IsF2BipartiteBlock G eA eB P₂ → P₂ z → G.adj z eA = true →
          (P₁ eA ∨ eA = p₁ ∨ eA = q₁) → (P₁ eB ∨ eB = p₁ ∨ eB = q₁) := by
        intro eA eB hp2' hz2' hzeA heA_in
        rcases heA_in with heA_P1 | heAp | heAq
        · -- eA ∈ P₁ and adj eA eB, so eB ∈ P₁ ∪ {p₁, q₁}
          by_cases h1p : eB = p₁
          · exact Or.inr (Or.inl h1p)
          · by_cases h1q : eB = q₁
            · exact Or.inr (Or.inr h1q)
            · exact Or.inl (hp1.closed eA eB heA_P1 h1p h1q hp2'.hadj)
        · -- eA = p₁: z ∈ P₁ is adj to p₁, so z ∈ P₁_x; pick nbr v ∈ P₁_y of z!
          subst heAp
          by_cases heB_in : P₁ eB ∨ eB = eA ∨ eB = q₁
          · exact heB_in
          · exfalso
            rcases hp1.exists_qy_nbr hdeg hz1 hzeA with ⟨v, hvP1, _, hzv⟩
            have hvp : v ≠ eA := fun h => hp1.not_x (h ▸ hvP1)
            have hveB : v ≠ eB := fun h => heB_in (Or.inl (h ▸ hvP1))
            have hvP2 : P₂ v := hp2'.closed z v hz2' hvp hveB hzv
            have hv_not_p1 : G.adj v eA = false := by
              rcases hp1.in_symdiff v hvP1 with ⟨hvp1, _⟩ | ⟨_, hvp1⟩
              · exfalso; have := hp1.qx_indep z v hz1 hzeA hvP1 hvp1; rw [hzv] at this; cases this
              · exact hvp1
            rcases hp2'.in_symdiff v hvP2 with ⟨hvp1_t, _⟩ | ⟨hveB_t, _⟩
            · rw [hv_not_p1] at hvp1_t; cases hvp1_t
            · have h1p : eB ≠ eA := fun h => heB_in (Or.inr (Or.inl h))
              have h1q : eB ≠ q₁ := fun h => heB_in (Or.inr (Or.inr h))
              exact heB_in (Or.inl (hp1.closed v eB hvP1 h1p h1q hveB_t))
        · -- eA = q₁: symmetric!
          subst heAq
          by_cases heB_in : P₁ eB ∨ eB = p₁ ∨ eB = eA
          · exact heB_in
          · exfalso
            rcases hp1.exists_qx_nbr hdeg hz1 hzeA with ⟨v, hvP1, _, hzv⟩
            have hvq : v ≠ eA := fun h => hp1.not_y (h ▸ hvP1)
            have hveB : v ≠ eB := fun h => heB_in (Or.inl (h ▸ hvP1))
            have hvP2 : P₂ v := hp2'.closed z v hz2' hvq hveB hzv
            have hv_not_q1 : G.adj v eA = false := by
              rcases hp1.in_symdiff v hvP1 with ⟨_, hvq1⟩ | ⟨hvq1, _⟩
              · exact hvq1
              · exfalso; have := hp1.qy_indep z v hz1 hzeA hvP1 hvq1; rw [hzv] at this; cases this
            rcases hp2'.in_symdiff v hvP2 with ⟨hvq1_t, _⟩ | ⟨hveB_t, _⟩
            · rw [hv_not_q1] at hvq1_t; cases hvq1_t
            · have h1p : eB ≠ p₁ := fun h => heB_in (Or.inr (Or.inl h))
              have h1q : eB ≠ eA := fun h => heB_in (Or.inr (Or.inr h))
              exact heB_in (Or.inl (hp1.closed v eB hvP1 h1p h1q hveB_t))
      -- Helper to flip (p₂, q₂) in IsF2BipartiteBlock
      have flip2 : IsF2BipartiteBlock G q₂ p₂ P₂ := {
        hadj := G.symm p₂ q₂ ▸ hp2.hadj
        not_x := hp2.not_y
        not_y := hp2.not_x
        closed := fun a b ha hb1 hb2 hab => hp2.closed a b ha hb2 hb1 hab
        connected := fun a b ha hb => by
          have hr := hp2.connected a b ha hb
          clear ha hb
          induction hr with
          | refl h => exact SimpleGraph.ReachableAvoid.refl (fun h' => h (h'.elim Or.inr Or.inl))
          | step _ hadj hnot ih =>
            exact SimpleGraph.ReachableAvoid.step ih hadj (fun h => hnot (h.elim Or.inr Or.inl))
        in_symdiff := fun a ha => (hp2.in_symdiff a ha).elim Or.inr Or.inl
        qy_nonempty := hp2.qx_nonempty
        qx_nonempty := hp2.qy_nonempty
        qy_indep := hp2.qx_indep
        qx_indep := hp2.qy_indep
      }
      rcases hp2.in_symdiff z hz2 with ⟨hzp2, _⟩ | ⟨hzq2, _⟩
      · have hp2_in : P₁ p₂ ∨ p₂ = p₁ ∨ p₂ = q₁ := by
          by_cases h1p : p₂ = p₁
          · exact Or.inr (Or.inl h1p)
          · by_cases h1q : p₂ = q₁
            · exact Or.inr (Or.inr h1q)
            · exact Or.inl (hp1.closed z p₂ hz1 h1p h1q hzp2)
        exact ⟨hp2_in, get_other hp2 hz2 hzp2 hp2_in⟩
      · have hq2_in : P₁ q₂ ∨ q₂ = p₁ ∨ q₂ = q₁ := by
          by_cases h1p : q₂ = p₁
          · exact Or.inr (Or.inl h1p)
          · by_cases h1q : q₂ = q₁
            · exact Or.inr (Or.inr h1q)
            · exact Or.inl (hp1.closed z q₂ hz1 h1p h1q hzq2)
        exact ⟨get_other flip2 hz2 hzq2 hq2_in, hq2_in⟩
    have ⟨ha1_in, hb1_in⟩ := hbdry h2 h1 u hu2 hu1
    have hmem_of_adj_R2 : ∀ {p q : Fin n}, R₂ p → G.adj p q = true → (R₂ q ∨ q = a₂ ∨ q = b₂) := by
      intro p q hp hpq
      by_cases hqa : q = a₂
      · exact Or.inr (Or.inl hqa)
      · by_cases hqb : q = b₂
        · exact Or.inr (Or.inr hqb)
        · exact Or.inl (h2.closed p q hp hqa hqb hpq)
    -- Helper: if {a₁, b₁} = {a₂, b₂}, then R₁ ⊆ R₂ since u ∈ R₁ ∩ R₂
    have hsame_edge : ∀ {c₁ d₁ : Fin n},
        ((a₁ = c₁ ∧ b₁ = d₁) ∨ (a₁ = d₁ ∧ b₁ = c₁)) →
        (∀ x y, R₂ x → y ≠ c₁ → y ≠ d₁ → G.adj x y = true → R₂ y) →
        ∀ z, R₁ z → R₂ z := by
      intro c₁ d₁ heq hcl z hz
      have hr := h1.connected u z hu1 hz
      clear hz
      induction hr with
      | refl _ => exact hu2
      | step _ hadj hnot ih =>
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hcl _ _ ih (fun h => hnot (Or.inl h)) (fun h => hnot (Or.inr h)) hadj
        · exact hcl _ _ ih (fun h => hnot (Or.inr h)) (fun h => hnot (Or.inl h)) hadj
    -- Now prove every w ∈ R₁ ∪ {a₁, b₁} lies in R₂ ∪ {a₂, b₂}
    intro w hw
    rcases hw with hw1 | rfl | rfl
    · -- w ∈ R₁: either adj to a₁ or adj to b₁
      rcases h1.in_symdiff w hw1 with ⟨hwa1, _⟩ | ⟨hwb1, _⟩
      · rcases ha1_in with ha1_R2 | ha1_a2 | ha1_b2
        · exact hmem_of_adj_R2 ha1_R2 (G.symm w a₁ ▸ hwa1)
        · rcases hb1_in with hb1_R2 | hb1_a2 | hb1_b2
          · rcases h1.exists_qy_nbr hdeg hw1 hwa1 with ⟨v, hv1, hvb1, hwv⟩
            have hv_in : R₂ v ∨ v = a₂ ∨ v = b₂ := hmem_of_adj_R2 hb1_R2 (G.symm v b₁ ▸ hvb1)
            rcases hv_in with hv_R2 | hva2 | hvb2
            · exact hmem_of_adj_R2 hv_R2 (G.symm w v ▸ hwv)
            · exact absurd (hva2.trans ha1_a2.symm ▸ hv1) h1.not_x
            · exfalso
              rcases h1.in_symdiff v hv1 with ⟨_, hvb_no⟩ | ⟨_, hva_no⟩
              · rw [hvb1] at hvb_no; cases hvb_no
              · rw [ha1_a2, hvb2, G.symm b₂ a₂, h2.hadj] at hva_no; cases hva_no
          · exfalso; exact G.ne_of_adj h1.hadj (ha1_a2.trans hb1_a2.symm)
          · exact Or.inl (hsame_edge (Or.inl ⟨ha1_a2, hb1_b2⟩) h2.closed w hw1)
        · rcases hb1_in with hb1_R2 | hb1_a2 | hb1_b2
          · rcases h1.exists_qy_nbr hdeg hw1 hwa1 with ⟨v, hv1, hvb1, hwv⟩
            have hv_in : R₂ v ∨ v = a₂ ∨ v = b₂ := hmem_of_adj_R2 hb1_R2 (G.symm v b₁ ▸ hvb1)
            rcases hv_in with hv_R2 | hva2 | hvb2
            · exact hmem_of_adj_R2 hv_R2 (G.symm w v ▸ hwv)
            · exfalso
              rcases h1.in_symdiff v hv1 with ⟨_, hvb_no⟩ | ⟨_, hva_no⟩
              · rw [hvb1] at hvb_no; cases hvb_no
              · rw [ha1_b2, hva2, h2.hadj] at hva_no; cases hva_no
            · exact absurd (hvb2.trans ha1_b2.symm ▸ hv1) h1.not_x
          · exact Or.inl (hsame_edge (Or.inr ⟨ha1_b2, hb1_a2⟩) h2.closed w hw1)
          · exfalso; exact G.ne_of_adj h1.hadj (ha1_b2.trans hb1_b2.symm)
      · -- Symmetric: w ∈ R₁_y (adj to b₁)
        rcases hb1_in with hb1_R2 | hb1_a2 | hb1_b2
        · exact hmem_of_adj_R2 hb1_R2 (G.symm w b₁ ▸ hwb1)
        · rcases ha1_in with ha1_R2 | ha1_a2 | ha1_b2
          · rcases h1.exists_qx_nbr hdeg hw1 hwb1 with ⟨v, hv1, hva1, hwv⟩
            have hv_in : R₂ v ∨ v = a₂ ∨ v = b₂ := hmem_of_adj_R2 ha1_R2 (G.symm v a₁ ▸ hva1)
            rcases hv_in with hv_R2 | hva2 | hvb2
            · exact hmem_of_adj_R2 hv_R2 (G.symm w v ▸ hwv)
            · exact absurd (hva2.trans hb1_a2.symm ▸ hv1) h1.not_y
            · exfalso
              rcases h1.in_symdiff v hv1 with ⟨_, hvb_no⟩ | ⟨_, hva_no⟩
              · rw [hb1_a2, hvb2, G.symm b₂ a₂, h2.hadj] at hvb_no; cases hvb_no
              · rw [hva1] at hva_no; cases hva_no
          · exfalso; exact G.ne_of_adj h1.hadj (ha1_a2.trans hb1_a2.symm)
          · exact Or.inl (hsame_edge (Or.inr ⟨ha1_b2, hb1_a2⟩) h2.closed w hw1)
        · rcases ha1_in with ha1_R2 | ha1_a2 | ha1_b2
          · rcases h1.exists_qx_nbr hdeg hw1 hwb1 with ⟨v, hv1, hva1, hwv⟩
            have hv_in : R₂ v ∨ v = a₂ ∨ v = b₂ := hmem_of_adj_R2 ha1_R2 (G.symm v a₁ ▸ hva1)
            rcases hv_in with hv_R2 | hva2 | hvb2
            · exact hmem_of_adj_R2 hv_R2 (G.symm w v ▸ hwv)
            · exfalso
              rcases h1.in_symdiff v hv1 with ⟨_, hvb_no⟩ | ⟨_, hva_no⟩
              · rw [hb1_b2, hva2, h2.hadj] at hvb_no; cases hvb_no
              · rw [hva1] at hva_no; cases hva_no
            · exact absurd (hvb2.trans hb1_b2.symm ▸ hv1) h1.not_y
          · exact Or.inl (hsame_edge (Or.inl ⟨ha1_a2, hb1_b2⟩) h2.closed w hw1)
          · exfalso; exact G.ne_of_adj h1.hadj (ha1_b2.trans hb1_b2.symm)
    · exact ha1_in
    · exact hb1_in
  intro w
  exact ⟨hsub hB₁ hB₂ ⟨u₀, hu₁, hu₂⟩ w, hsub hB₂ hB₁ ⟨u₀, hu₂, hu₁⟩ w⟩

end F2Disjointness

/-! ### Part 2: Universal-Clique `Bil_sym(U)` Explicit Lie Algebra (All `n`, Arbitrary Field) -/

section BilSymRegime

variable {K : Type u} [CommField K] {n : Nat} (G : SimpleGraph n)

/-- Helper: `edgeSum G (fun e => brVVCoord G a b e * f e)` evaluates `f` on `[v_a, v_b]`. -/
theorem edgeSum_brVVCoord_mul (a b : Fin n) (f : G.Edge → K) :
    edgeSum G (fun e => brVVCoord (K := K) G a b e * f e) =
    if h1 : a.val < b.val ∧ G.adj a b = true then f ⟨(a, b), h1⟩
    else if h2 : b.val < a.val ∧ G.adj b a = true then -(f ⟨(b, a), h2⟩)
    else 0 := by
  by_cases h1 : a.val < b.val ∧ G.adj a b = true
  · rw [dite_true_eq h1]
    let e0 : G.Edge := ⟨(a, b), h1⟩
    refine Eq.trans ?_ (edgeSum_ite_eq e0 (f e0))
    apply edgeSum_congr; intro e
    by_cases he : e = e0
    · subst he
      have hne : a ≠ b := Fin.ne_of_lt h1.1
      simp [brVVCoord, e0, hne, Ne.symm hne, CommField.sub_zero, CommField.one_mul]
    · have hp1 : ¬ (e.val.1 = a ∧ e.val.2 = b) := fun ⟨p, q⟩ => he (Subtype.ext (Prod.ext p q))
      have hp2 : ¬ (e.val.2 = a ∧ e.val.1 = b) := fun ⟨p, q⟩ => by
        have hlt := e.property.1; rw [p, q] at hlt; exact Nat.lt_asymm h1.1 hlt
      simp [brVVCoord, he, hp1, hp2, CommField.sub_self, CommField.zero_mul]
  · rw [dite_false_eq h1]
    by_cases h2 : b.val < a.val ∧ G.adj b a = true
    · rw [dite_true_eq h2]
      let e0 : G.Edge := ⟨(b, a), h2⟩
      refine Eq.trans ?_ (edgeSum_ite_eq e0 (-(f e0)))
      apply edgeSum_congr; intro e
      by_cases he : e = e0
      · subst he
        have hne : b ≠ a := Fin.ne_of_lt h2.1
        simp [brVVCoord, e0, hne, Ne.symm hne, CommField.zero_sub, CommField.neg_one_mul]
      · have hp1 : ¬ (e.val.1 = a ∧ e.val.2 = b) := fun ⟨p, q⟩ => by
          have hlt := e.property.1; rw [p, q] at hlt; exact Nat.lt_asymm h2.1 hlt
        have hp2 : ¬ (e.val.2 = a ∧ e.val.1 = b) := fun ⟨p, q⟩ => he (Subtype.ext (Prod.ext q p))
        simp [brVVCoord, he, hp1, hp2, CommField.sub_self, CommField.zero_mul]
    · rw [dite_false_eq h2]
      apply edgeSum_eq_zero; intro e
      have hp1 : ¬ (e.val.1 = a ∧ e.val.2 = b) := fun ⟨p, q⟩ => h1 ⟨p ▸ q ▸ e.property.1, p ▸ q ▸ e.property.2⟩
      have hp2 : ¬ (e.val.2 = a ∧ e.val.1 = b) := fun ⟨p, q⟩ => h2 ⟨p ▸ q ▸ e.property.1, p ▸ q ▸ e.property.2⟩
      simp [brVVCoord, hp1, hp2, CommField.sub_self, CommField.zero_mul]

/-- Universal-clique `Bil_sym(U)` weight-(-2) cochain for any symmetric bilinear form `B`
    supported on universal vertices of `G`. -/
def bilsymCochain (B : Fin n → Fin n → K) (hBsym : ∀ u v, B v u = B u v) :
    WeightNegTwoCochain K G where
  gamma z e w :=
    (if w = e.val.1 then B e.val.2 z else 0) -
    (if w = e.val.2 then B e.val.1 z else 0)
  eta e₁ e₂ e' :=
    B e₁.val.2 e₂.val.2 * brVVCoord G e₁.val.1 e₂.val.1 e' -
    B e₁.val.2 e₂.val.1 * brVVCoord G e₁.val.1 e₂.val.2 e' -
    B e₁.val.1 e₂.val.2 * brVVCoord G e₁.val.2 e₂.val.1 e' +
    B e₁.val.1 e₂.val.1 * brVVCoord G e₁.val.2 e₂.val.2 e'
  eta_self := by
    intro e e'
    have h1 : brVVCoord (K := K) G e.val.1 e.val.1 e' = 0 := by
      unfold brVVCoord
      by_cases ha : e'.val.1 = e.val.1 <;> by_cases hb : e'.val.2 = e.val.1 <;>
        simp [ha, hb, CommField.sub_self]
    have h2 : brVVCoord (K := K) G e.val.2 e.val.2 e' = 0 := by
      unfold brVVCoord
      by_cases ha : e'.val.1 = e.val.2 <;> by_cases hb : e'.val.2 = e.val.2 <;>
        simp [ha, hb, CommField.sub_self]
    rw [h1, h2, CommField.mul_zero, CommField.mul_zero,
        brVVCoord_antisymm e.val.1 e.val.2 e', hBsym e.val.1 e.val.2,
        CommField.mul_neg, CommField.zero_sub, CommField.sub_self, CommField.add_zero]
  eta_antisymm := by
    intro e₁ e₂ e'
    rw [brVVCoord_antisymm e₁.val.1 e₂.val.1 e',
        brVVCoord_antisymm e₁.val.1 e₂.val.2 e',
        brVVCoord_antisymm e₁.val.2 e₂.val.1 e',
        brVVCoord_antisymm e₁.val.2 e₂.val.2 e',
        hBsym e₁.val.2 e₂.val.2, hBsym e₁.val.2 e₂.val.1,
        hBsym e₁.val.1 e₂.val.2, hBsym e₁.val.1 e₂.val.1]
    simp only [CommField.mul_neg, CommField.sub_eq_add_neg, CommField.neg_add, CommField.neg_neg]
    let t1 := B e₁.val.2 e₂.val.2 * brVVCoord (K := K) G e₁.val.1 e₂.val.1 e'
    let t2 := B e₁.val.2 e₂.val.1 * brVVCoord (K := K) G e₁.val.1 e₂.val.2 e'
    let t3 := B e₁.val.1 e₂.val.2 * brVVCoord (K := K) G e₁.val.2 e₂.val.1 e'
    let t4 := B e₁.val.1 e₂.val.1 * brVVCoord (K := K) G e₁.val.2 e₂.val.2 e'
    change -t1 + t3 + t2 + -t4 = -t1 + t2 + t3 + -t4
    rw [CommField.add_assoc (-t1) t3 t2, CommField.add_comm t3 t2, ← CommField.add_assoc (-t1) t2 t3]

/-- Helper: `brVVCoord G u v e'` when `B` vanishes unless `u, v ∈ U`. -/
theorem bilsym_signedGamma (B : Fin n → Fin n → K) (hBsym : ∀ u v, B v u = B u v)
    (hBsupp : ∀ u v, B u v ≠ 0 → G.IsUniversal u ∧ G.IsUniversal v)
    (z a b w : Fin n) :
    signedGamma (bilsymCochain G B hBsym) z a b w =
    (if w = a then B b z else 0) - (if w = b then B a z else 0) := by
  by_cases hab : a = b
  · subst hab
    unfold signedGamma
    have h1 : ¬ (a.val < a.val ∧ G.adj a a = true) := fun h => Nat.lt_irrefl _ h.1
    rw [dite_false_eq h1, dite_false_eq h1, CommField.sub_self]
  · by_cases h1 : a.val < b.val ∧ G.adj a b = true
    · unfold signedGamma; rw [dite_true_eq h1]; rfl
    · by_cases h2 : b.val < a.val ∧ G.adj b a = true
      · unfold signedGamma; rw [dite_false_eq h1, dite_true_eq h2]
        simp only [bilsymCochain, CommField.neg_sub]
      · -- Non-edge {a, b} with a ≠ b: neither a nor b is universal!
        have hno : G.adj a b = false := by
          cases had : G.adj a b
          · rfl
          · exfalso
            rcases Nat.lt_or_gt_of_ne (fun h => hab (Fin.ext h)) with hlt | hgt
            · exact h1 ⟨hlt, had⟩
            · exact h2 ⟨hgt, G.symm a b ▸ had⟩
        have hBa : B a z = 0 := Classical.byContradiction fun hne => by
          have haU := (hBsupp a z hne).1
          have := haU b (Ne.symm hab); rw [hno] at this; cases this
        have hBb : B b z = 0 := Classical.byContradiction fun hne => by
          have hbU := (hBsupp b z hne).1
          have := hbU a hab; rw [G.symm b a, hno] at this; cases this
        unfold signedGamma
        rw [dite_false_eq h1, dite_false_eq h2, hBa, hBb]
        simp [CommField.sub_self]

theorem bilsymCochain_isCocycle (B : Fin n → Fin n → K) (hBsym : ∀ u v, B v u = B u v)
    (hBsupp : ∀ u v, B u v ≠ 0 → G.IsUniversal u ∧ G.IsUniversal v) :
    IsWeightNegTwoCocycle G (bilsymCochain G B hBsym) := by
  constructor
  · intro a b c w
    rw [bilsym_signedGamma G B hBsym hBsupp c a b w,
        bilsym_signedGamma G B hBsym hBsupp a b c w,
        bilsym_signedGamma G B hBsym hBsupp b c a w,
        hBsym b c, hBsym c a, hBsym a b]
    let p1 : K := if w = a then B b c else 0
    let p2 : K := if w = b then B c a else 0
    let p3 : K := if w = c then B a b else 0
    change (p1 - p2) + (p2 - p3) + (p3 - p1) = 0
    simp only [CommField.sub_eq_add_neg]
    rw [CommField.add_assoc p1 (-p2) (p2 + -p3), ← CommField.add_assoc (-p2) p2 (-p3),
        CommField.neg_add_cancel, CommField.zero_add,
        CommField.add_assoc p1 (-p3) (p3 + -p1), ← CommField.add_assoc (-p3) p3 (-p1),
        CommField.neg_add_cancel, CommField.zero_add, CommField.add_neg_cancel]
  · intro a b e e'
    rw [brVGamma_eq_finSum, brVGamma_eq_finSum]
    have heval : ∀ x y : Fin n,
        finSum (fun w => (bilsymCochain G B hBsym).gamma y e w * brVVCoord G x w e') =
        B e.val.2 y * brVVCoord G x e.val.1 e' - B e.val.1 y * brVVCoord G x e.val.2 e' := by
      intro x y
      simp only [bilsymCochain, CommField.sub_mul]
      rw [finSum_sub]
      congr 1
      · refine Eq.trans ?_ (finSum_ite_eq e.val.1 (B e.val.2 y * brVVCoord G x e.val.1 e'))
        apply finSum_congr; intro w
        by_cases hw : w = e.val.1
        · subst hw; simp
        · simp [hw, CommField.zero_mul]
      · refine Eq.trans ?_ (finSum_ite_eq e.val.2 (B e.val.1 y * brVVCoord G x e.val.2 e'))
        apply finSum_congr; intro w
        by_cases hw : w = e.val.2
        · subst hw; simp
        · simp [hw, CommField.zero_mul]
    rw [heval a b, heval b a]
    by_cases hab : a = b
    · subst hab
      unfold signedEta
      have h1 : ¬ (a.val < a.val ∧ G.adj a a = true) := fun h => Nat.lt_irrefl _ h.1
      rw [dite_false_eq h1, dite_false_eq h1, CommField.sub_self]
    · by_cases h1 : a.val < b.val ∧ G.adj a b = true
      · unfold signedEta; rw [dite_true_eq h1]
        simp only [bilsymCochain, hBsym b e.val.2, hBsym b e.val.1, hBsym a e.val.2, hBsym a e.val.1,
                   CommField.sub_eq_add_neg, CommField.neg_add, CommField.neg_neg]
        rw [CommField.add_assoc]
      · by_cases h2 : b.val < a.val ∧ G.adj b a = true
        · unfold signedEta; rw [dite_false_eq h1, dite_true_eq h2]
          simp only [bilsymCochain, hBsym a e.val.2, hBsym a e.val.1, hBsym b e.val.2, hBsym b e.val.1,
                     CommField.sub_eq_add_neg, CommField.neg_add, CommField.neg_neg]
          let t1 := B b e.val.2 * brVVCoord (K := K) G a e.val.1 e'
          let t2 := B b e.val.1 * brVVCoord (K := K) G a e.val.2 e'
          let t3 := B a e.val.2 * brVVCoord (K := K) G b e.val.1 e'
          let t4 := B a e.val.1 * brVVCoord (K := K) G b e.val.2 e'
          change -t3 + t4 + t1 + -t2 = (t1 + -t2) + (-t3 + t4)
          rw [CommField.add_assoc (-t3 + t4) t1 (-t2), CommField.add_comm (-t3 + t4) (t1 + -t2)]
        · -- Non-edge {a, b} with a ≠ b: neither a nor b is universal!
          have hno : G.adj a b = false := by
            cases had : G.adj a b
            · rfl
            · exfalso
              rcases Nat.lt_or_gt_of_ne (fun h => hab (Fin.ext h)) with hlt | hgt
              · exact h1 ⟨hlt, had⟩
              · exact h2 ⟨hgt, G.symm a b ▸ had⟩
          have hBa : ∀ z, B z a = 0 := fun z => Classical.byContradiction fun hne => by
            have haU := (hBsupp z a hne).2
            have := haU b (Ne.symm hab); rw [hno] at this; cases this
          have hBb : ∀ z, B z b = 0 := fun z => Classical.byContradiction fun hne => by
            have hbU := (hBsupp z b hne).2
            have := hbU a hab; rw [G.symm b a, hno] at this; cases this
          unfold signedEta
          rw [dite_false_eq h1, dite_false_eq h2, hBb e.val.2, hBb e.val.1, hBa e.val.2, hBa e.val.1]
          simp [CommField.zero_mul, CommField.sub_self]

theorem bilsymCochain_sqZero (B : Fin n → Fin n → K) (hBsym : ∀ u v, B v u = B u v)
    (hBsupp : ∀ u v, B u v ≠ 0 → G.IsUniversal u ∧ G.IsUniversal v) :
    SqNegTwoZero G (bilsymCochain G B hBsym) := by
  apply step1_vRep_reduction _ (bilsymCochain_isCocycle G B hBsym hBsupp)
  intro a w e₁ e₂
  -- Helper: evaluate ∑_u γ(a, ea, u) * γ(u, eb, w)
  have hcomp : ∀ ea eb : G.Edge,
      finSum (fun u => (bilsymCochain G B hBsym).gamma a ea u * (bilsymCochain G B hBsym).gamma u eb w) =
      (if w = eb.val.1 then B ea.val.2 a * B eb.val.2 ea.val.1 - B ea.val.1 a * B eb.val.2 ea.val.2 else 0) -
      (if w = eb.val.2 then B ea.val.2 a * B eb.val.1 ea.val.1 - B ea.val.1 a * B eb.val.1 ea.val.2 else 0) := by
    intro ea eb
    have h1 : finSum (fun u => (bilsymCochain G B hBsym).gamma a ea u * (bilsymCochain G B hBsym).gamma u eb w) =
        B ea.val.2 a * (bilsymCochain G B hBsym).gamma ea.val.1 eb w -
        B ea.val.1 a * (bilsymCochain G B hBsym).gamma ea.val.2 eb w := by
      simp only [bilsymCochain, CommField.sub_mul]
      rw [finSum_sub]
      congr 1
      · refine Eq.trans ?_ (finSum_ite_eq ea.val.1 _)
        apply finSum_congr; intro u
        by_cases hu : u = ea.val.1 <;> simp [hu, CommField.zero_mul]
      · refine Eq.trans ?_ (finSum_ite_eq ea.val.2 _)
        apply finSum_congr; intro u
        by_cases hu : u = ea.val.2 <;> simp [hu, CommField.zero_mul]
    rw [h1]
    have hne : eb.val.1 ≠ eb.val.2 := Fin.ne_of_lt eb.property.1
    simp only [bilsymCochain]
    by_cases hw1 : w = eb.val.1
    · subst hw1
      simp only [ite_true, hne, ite_false, CommField.sub_zero]
    · by_cases hw2 : w = eb.val.2
      · subst hw2
        simp only [Ne.symm hne, ite_false, ite_true, CommField.sub_eq_add_neg, CommField.zero_add,
                   CommField.mul_neg, CommField.neg_add, CommField.neg_neg]
      · simp only [hw1, hw2, ite_false, CommField.sub_self, CommField.mul_zero]
  -- Helper: evaluate edgeSum em (brVVCoord p q em * gamma a em w)
  have hedge : ∀ p q : Fin n,
      edgeSum G (fun em => brVVCoord (K := K) G p q em * (bilsymCochain G B hBsym).gamma a em w) =
      (if w = p then B q a else 0) - (if w = q then B p a else 0) := by
    intro p q
    rw [edgeSum_brVVCoord_mul]
    exact bilsym_signedGamma G B hBsym hBsupp a p q w
  -- Evaluate edgeSum em (eta e₁ e₂ em * gamma a em w)
  have heta : edgeSum G (fun em => (bilsymCochain G B hBsym).eta e₁ e₂ em * (bilsymCochain G B hBsym).gamma a em w) =
      B e₁.val.2 e₂.val.2 * ((if w = e₁.val.1 then B e₂.val.1 a else 0) - (if w = e₂.val.1 then B e₁.val.1 a else 0)) -
      B e₁.val.2 e₂.val.1 * ((if w = e₁.val.1 then B e₂.val.2 a else 0) - (if w = e₂.val.2 then B e₁.val.1 a else 0)) -
      B e₁.val.1 e₂.val.2 * ((if w = e₁.val.2 then B e₂.val.1 a else 0) - (if w = e₂.val.1 then B e₁.val.2 a else 0)) +
      B e₁.val.1 e₂.val.1 * ((if w = e₁.val.2 then B e₂.val.2 a else 0) - (if w = e₂.val.2 then B e₁.val.2 a else 0)) := by
    have hsplit : ∀ em, (bilsymCochain G B hBsym).eta e₁ e₂ em * (bilsymCochain G B hBsym).gamma a em w =
        B e₁.val.2 e₂.val.2 * (brVVCoord G e₁.val.1 e₂.val.1 em * (bilsymCochain G B hBsym).gamma a em w) -
        B e₁.val.2 e₂.val.1 * (brVVCoord G e₁.val.1 e₂.val.2 em * (bilsymCochain G B hBsym).gamma a em w) -
        B e₁.val.1 e₂.val.2 * (brVVCoord G e₁.val.2 e₂.val.1 em * (bilsymCochain G B hBsym).gamma a em w) +
        B e₁.val.1 e₂.val.1 * (brVVCoord G e₁.val.2 e₂.val.2 em * (bilsymCochain G B hBsym).gamma a em w) := by
      intro em
      change (B e₁.val.2 e₂.val.2 * brVVCoord G e₁.val.1 e₂.val.1 em -
              B e₁.val.2 e₂.val.1 * brVVCoord G e₁.val.1 e₂.val.2 em -
              B e₁.val.1 e₂.val.2 * brVVCoord G e₁.val.2 e₂.val.1 em +
              B e₁.val.1 e₂.val.1 * brVVCoord G e₁.val.2 e₂.val.2 em) *
              (bilsymCochain G B hBsym).gamma a em w = _
      simp only [CommField.right_distrib, CommField.sub_mul, CommField.mul_assoc]
    rw [edgeSum_congr hsplit, edgeSum_add, edgeSum_sub, edgeSum_sub,
        edgeSum_mul_left, edgeSum_mul_left, edgeSum_mul_left, edgeSum_mul_left,
        hedge, hedge, hedge, hedge]
  rw [hcomp e₁ e₂, hcomp e₂ e₁, heta]
  -- Split into 4 independent δ_{w, v} indicators for v ∈ {e₁.1, e₁.2, e₂.1, e₂.2}
  have hite_mul : ∀ (p : Prop) [Decidable p] (c x : K),
      c * (if p then x else 0) = if p then c * x else 0 := by
    intro p _ c x; by_cases hp : p <;> simp [hp, CommField.mul_zero]
  have hite_neg : ∀ (p : Prop) [Decidable p] (x : K),
      -(if p then x else 0) = if p then -x else 0 := by
    intro p _ x; by_cases hp : p <;> simp [hp, CommField.neg_zero]
  have hite_add : ∀ (p : Prop) [Decidable p] (x y : K),
      (if p then x else 0) + (if p then y else 0) = if p then x + y else 0 := by
    intro p _ x y; by_cases hp : p <;> simp [hp, CommField.add_zero]
  -- Prove each of the 4 indicator blocks cancels to 0 by pulling out `if w = v then ... else 0`
  let x1 : K := if w = e₂.val.1 then B e₁.val.2 a * B e₂.val.2 e₁.val.1 - B e₁.val.1 a * B e₂.val.2 e₁.val.2 else 0
  let x2 : K := if w = e₂.val.2 then B e₁.val.2 a * B e₂.val.1 e₁.val.1 - B e₁.val.1 a * B e₂.val.1 e₁.val.2 else 0
  let x3 : K := if w = e₁.val.1 then B e₂.val.2 a * B e₁.val.2 e₂.val.1 - B e₂.val.1 a * B e₁.val.2 e₂.val.2 else 0
  let x4 : K := if w = e₁.val.2 then B e₂.val.2 a * B e₁.val.1 e₂.val.1 - B e₂.val.1 a * B e₁.val.1 e₂.val.2 else 0
  have heta' :
      B e₁.val.2 e₂.val.2 * ((if w = e₁.val.1 then B e₂.val.1 a else 0) - (if w = e₂.val.1 then B e₁.val.1 a else 0)) -
      B e₁.val.2 e₂.val.1 * ((if w = e₁.val.1 then B e₂.val.2 a else 0) - (if w = e₂.val.2 then B e₁.val.1 a else 0)) -
      B e₁.val.1 e₂.val.2 * ((if w = e₁.val.2 then B e₂.val.1 a else 0) - (if w = e₂.val.1 then B e₁.val.2 a else 0)) +
      B e₁.val.1 e₂.val.1 * ((if w = e₁.val.2 then B e₂.val.2 a else 0) - (if w = e₂.val.2 then B e₁.val.2 a else 0)) =
      (x1 - x2) - (x3 - x4) := by
    rw [CommField.mul_sub, CommField.mul_sub, CommField.mul_sub, CommField.mul_sub]
    simp only [hite_mul, CommField.sub_eq_add_neg, CommField.neg_add, CommField.neg_neg, hite_neg]
    let a1 := if w = e₁.val.1 then B e₁.val.2 e₂.val.2 * B e₂.val.1 a else 0
    let a2 := if w = e₂.val.1 then -(B e₁.val.2 e₂.val.2 * B e₁.val.1 a) else 0
    let b1 := if w = e₁.val.1 then -(B e₁.val.2 e₂.val.1 * B e₂.val.2 a) else 0
    let b2 := if w = e₂.val.2 then B e₁.val.2 e₂.val.1 * B e₁.val.1 a else 0
    let c1 := if w = e₁.val.2 then -(B e₁.val.1 e₂.val.2 * B e₂.val.1 a) else 0
    let c2 := if w = e₂.val.1 then B e₁.val.1 e₂.val.2 * B e₁.val.2 a else 0
    let d1 := if w = e₁.val.2 then B e₁.val.1 e₂.val.1 * B e₂.val.2 a else 0
    let d2 := if w = e₂.val.2 then -(B e₁.val.1 e₂.val.1 * B e₁.val.2 a) else 0
    have hx1 : c2 + a2 = x1 := by
      dsimp only [c2, a2, x1]
      rw [hite_add]; congr 1
      rw [CommField.sub_eq_add_neg, CommField.mul_comm (B e₁.val.1 e₂.val.2), hBsym e₁.val.1 e₂.val.2,
          CommField.mul_comm (B e₁.val.2 e₂.val.2), hBsym e₁.val.2 e₂.val.2]
    have hx2 : d2 + b2 = -x2 := by
      dsimp only [d2, b2, x2]
      rw [hite_add, hite_neg]; congr 1
      rw [CommField.sub_eq_add_neg, CommField.neg_add, CommField.neg_neg,
          CommField.mul_comm (B e₁.val.1 e₂.val.1), hBsym e₁.val.1 e₂.val.1,
          CommField.mul_comm (B e₁.val.2 e₂.val.1), hBsym e₁.val.2 e₂.val.1]
    have hx3 : b1 + a1 = -x3 := by
      dsimp only [b1, a1, x3]
      rw [hite_add, hite_neg]; congr 1
      rw [CommField.sub_eq_add_neg, CommField.neg_add, CommField.neg_neg,
          CommField.mul_comm (B e₁.val.2 e₂.val.1), CommField.mul_comm (B e₁.val.2 e₂.val.2)]
    have hx4 : d1 + c1 = x4 := by
      dsimp only [d1, c1, x4]
      rw [hite_add]; congr 1
      rw [CommField.sub_eq_add_neg,
          CommField.mul_comm (B e₁.val.1 e₂.val.1), CommField.mul_comm (B e₁.val.1 e₂.val.2)]
    change ((a1 + a2) + (b1 + b2)) + (c1 + c2) + (d1 + d2) = (x1 + -x2) + (-x3 + x4)
    rw [← hx1, ← hx2, ← hx3, ← hx4]
    calc ((a1 + a2) + (b1 + b2)) + (c1 + c2) + (d1 + d2)
        = ((a1 + b1) + (a2 + b2)) + ((c1 + d1) + (c2 + d2)) := by
            rw [CommField.add_add_add_comm a1 a2 b1 b2,
                CommField.add_assoc ((a1 + b1) + (a2 + b2)) (c1 + c2) (d1 + d2),
                CommField.add_add_add_comm c1 c2 d1 d2]
      _ = ((a1 + b1) + (c1 + d1)) + ((a2 + b2) + (c2 + d2)) :=
            CommField.add_add_add_comm _ _ _ _
      _ = ((c2 + a2) + (d2 + b2)) + ((b1 + a1) + (d1 + c1)) := by
            rw [CommField.add_comm ((a1 + b1) + (c1 + d1)) ((a2 + b2) + (c2 + d2))]
            congr 1
            · rw [CommField.add_comm (a2 + b2) (c2 + d2), CommField.add_add_add_comm c2 d2 a2 b2]
            · rw [CommField.add_comm a1 b1, CommField.add_comm c1 d1]
  rw [heta']
  exact CommField.sub_self _

/-- Universal-clique `Bil_sym(U)` linear deformation is a `TextbookLieAlgebra` over any field `K`. -/
def bilsymCochain_textbookLie (B : Fin n → Fin n → K) (hBsym : ∀ u v, B v u = B u v)
    (hBsupp : ∀ u v, B u v ≠ 0 → G.IsUniversal u ∧ G.IsUniversal v) :
    TextbookLieAlgebra K (GraphLieElem K G) :=
  deformed_isTextbookLie (bilsymCochain G B hBsym)
    (bilsymCochain_isCocycle G B hBsym hBsupp)
    (bilsymCochain_sqZero G B hBsym hBsupp)

end BilSymRegime

/-! ### Part 3: Bipartite Universal-Core KKT Explicit Lie Algebra (All `n`, Arbitrary Field) -/

section BipartiteCoreRegime

variable {K : Type u} [CommField K] {n : Nat} (G : SimpleGraph n)

/-- Oriented raw `γ` for the bipartite universal-core KKT regime:
    `part u = false` (`V_0`), `part v = true` (`V_1`), `M` supported on `V_0^u × V_1^u`. -/
def bipGammaRaw (part : Fin n → Bool) (M : Fin n → Fin n → K) (p q z w : Fin n) : K :=
  if part p = false ∧ part q = true then
    if part z = false then (if w = z then M p q else 0) + (if w = p then M z q else 0)
    else -((if w = z then M p q else 0) + (if w = q then M p z else 0))
  else if part p = true ∧ part q = false then
    if part z = false then -((if w = z then M q p else 0) + (if w = q then M z p else 0))
    else (if w = z then M q p else 0) + (if w = p then M q z else 0)
  else 0

theorem bipGammaRaw_antisymm (part : Fin n → Bool) (M : Fin n → Fin n → K) (p q z w : Fin n) :
    bipGammaRaw part M q p z w = -(bipGammaRaw part M p q z w) := by
  unfold bipGammaRaw
  cases hp : part p <;> cases hq : part q <;> cases hz : part z <;>
    simp [CommField.neg_zero, CommField.neg_neg]

/-- Oriented raw `η` for the bipartite universal-core KKT regime:
    `η([v_{u_1}, v_{v_1}], [v_{u_2}, v_{v_2}]) = M(u_1, v_2)[v_{u_2}, v_{v_1}] - M(u_2, v_1)[v_{u_1}, v_{v_2}]`. -/
def bipEtaRaw (part : Fin n → Bool) (M : Fin n → Fin n → K)
    (p₁ q₁ p₂ q₂ : Fin n) (e' : G.Edge) : K :=
  if part p₁ = false ∧ part q₁ = true then
    if part p₂ = false ∧ part q₂ = true then
      M p₁ q₂ * brVVCoord G p₂ q₁ e' - M p₂ q₁ * brVVCoord G p₁ q₂ e'
    else if part p₂ = true ∧ part q₂ = false then
      -(M p₁ p₂ * brVVCoord G q₂ q₁ e' - M q₂ q₁ * brVVCoord G p₁ p₂ e')
    else 0
  else if part p₁ = true ∧ part q₁ = false then
    if part p₂ = false ∧ part q₂ = true then
      -(M q₁ q₂ * brVVCoord G p₂ p₁ e' - M p₂ p₁ * brVVCoord G q₁ q₂ e')
    else if part p₂ = true ∧ part q₂ = false then
      M q₁ p₂ * brVVCoord G q₂ p₁ e' - M q₂ p₁ * brVVCoord G q₁ p₂ e'
    else 0
  else 0

theorem bipEtaRaw_self (part : Fin n → Bool) (M : Fin n → Fin n → K) (p q : Fin n) (e' : G.Edge) :
    bipEtaRaw G part M p q p q e' = 0 := by
  unfold bipEtaRaw
  cases hp : part p <;> cases hq : part q <;> simp [CommField.sub_self]

theorem bipEtaRaw_antisymm (part : Fin n → Bool) (M : Fin n → Fin n → K)
    (p₁ q₁ p₂ q₂ : Fin n) (e' : G.Edge) :
    bipEtaRaw G part M p₂ q₂ p₁ q₁ e' = -(bipEtaRaw G part M p₁ q₁ p₂ q₂ e') := by
  unfold bipEtaRaw
  cases hp1 : part p₁ <;> cases hq1 : part q₁ <;> cases hp2 : part p₂ <;> cases hq2 : part q₂ <;>
    simp [CommField.neg_zero, CommField.neg_sub]

/-- Bipartite universal-core KKT weight-(-2) cochain, valid over EVERY commutative field `K`. -/
def bipartiteCoreCochain (part : Fin n → Bool) (M : Fin n → Fin n → K) :
    WeightNegTwoCochain K G where
  gamma z e w := bipGammaRaw part M e.val.1 e.val.2 z w
  eta e₁ e₂ e' := bipEtaRaw G part M e₁.val.1 e₁.val.2 e₂.val.1 e₂.val.2 e'
  eta_self e e' := bipEtaRaw_self G part M e.val.1 e.val.2 e'
  eta_antisymm e₁ e₂ e' := bipEtaRaw_antisymm G part M e₁.val.1 e₁.val.2 e₂.val.1 e₂.val.2 e'

/-- Helper: when `M` is supported on `V_0^u × V_1^u`, `bipGammaRaw` vanishes on every non-edge. -/
theorem bipGammaRaw_nonedge (part : Fin n → Bool) (M : Fin n → Fin n → K)
    (hMsupp : ∀ u v, M u v ≠ 0 →
      part u = false ∧ part v = true ∧
      (∀ w, part w = true → G.adj u w = true) ∧
      (∀ w, part w = false → G.adj w v = true))
    {p q : Fin n} (hno : G.adj p q = false) (z w : Fin n) :
    bipGammaRaw part M p q z w = 0 := by
  have hM0 : ∀ a b, part a = false → part b = true → G.adj a b = false →
      (∀ r, M a r = 0) ∧ (∀ r, M r b = 0) := by
    intro a b ha hb hnab
    refine ⟨fun r => Classical.byContradiction fun hne => ?_,
            fun r => Classical.byContradiction fun hne => ?_⟩
    · have := (hMsupp a r hne).2.2.1 b hb; rw [hnab] at this; cases this
    · have := (hMsupp r b hne).2.2.2 a ha; rw [hnab] at this; cases this
  unfold bipGammaRaw
  cases hp : part p <;> cases hq : part q <;> cases hz : part z
  · simp
  · simp
  · have ⟨h1, h2⟩ := hM0 p q hp hq hno
    simp [h1 q, h2 z, CommField.add_zero]
  · have ⟨h1, h2⟩ := hM0 p q hp hq hno
    simp [h1 q, h1 z, CommField.add_zero, CommField.neg_zero]
  · have ⟨h1, h2⟩ := hM0 q p hq hp (G.symm p q ▸ hno)
    simp [h1 p, h2 z, CommField.add_zero, CommField.neg_zero]
  · have ⟨h1, h2⟩ := hM0 q p hq hp (G.symm p q ▸ hno)
    simp [h1 p, h1 z, CommField.add_zero]
  · simp
  · simp

theorem bipartiteCore_signedGamma (part : Fin n → Bool) (M : Fin n → Fin n → K)
    (hMsupp : ∀ u v, M u v ≠ 0 →
      part u = false ∧ part v = true ∧
      (∀ w, part w = true → G.adj u w = true) ∧
      (∀ w, part w = false → G.adj w v = true))
    (z a b w : Fin n) :
    signedGamma (bipartiteCoreCochain G part M) z a b w = bipGammaRaw part M a b z w := by
  by_cases h1 : a.val < b.val ∧ G.adj a b = true
  · unfold signedGamma; rw [dite_true_eq h1]; rfl
  · by_cases h2 : b.val < a.val ∧ G.adj b a = true
    · unfold signedGamma; rw [dite_false_eq h1, dite_true_eq h2]
      change -(bipGammaRaw part M b a z w) = bipGammaRaw part M a b z w
      rw [bipGammaRaw_antisymm, CommField.neg_neg]
    · unfold signedGamma; rw [dite_false_eq h1, dite_false_eq h2]
      have hno : G.adj a b = false := by
        cases had : G.adj a b
        · rfl
        · exfalso
          by_cases hab : a = b
          · subst hab; rw [G.loopless] at had; cases had
          · rcases Nat.lt_or_gt_of_ne (fun h => hab (Fin.ext h)) with hlt | hgt
            · exact h1 ⟨hlt, had⟩
            · exact h2 ⟨hgt, G.symm a b ▸ had⟩
      exact (bipGammaRaw_nonedge G part M hMsupp hno z w).symm

theorem bipartiteCoreCochain_isCocycle (part : Fin n → Bool) (M : Fin n → Fin n → K)
    (hpart : ∀ u v, G.adj u v = true → part u ≠ part v)
    (hMsupp : ∀ u v, M u v ≠ 0 →
      part u = false ∧ part v = true ∧
      (∀ w, part w = true → G.adj u w = true) ∧
      (∀ w, part w = false → G.adj w v = true)) :
    IsWeightNegTwoCocycle G (bipartiteCoreCochain G part M) := by
  constructor
  · intro a b c w
    rw [bipartiteCore_signedGamma G part M hMsupp c a b w,
        bipartiteCore_signedGamma G part M hMsupp a b c w,
        bipartiteCore_signedGamma G part M hMsupp b c a w]
    unfold bipGammaRaw
    cases ha : part a <;> cases hb : part b <;> cases hc : part c <;>
      simp only [Bool.false_eq_true, Bool.true_eq_false, and_self, and_false, false_and,
                 ite_true, ite_false, CommField.add_zero, CommField.zero_add]
    · rw [CommField.add_comm (if w = b then M a c else 0), CommField.add_neg_cancel]
    · rw [CommField.add_comm (if w = c then M a b else 0), CommField.add_neg_cancel]
    · rw [CommField.add_comm (if w = b then M a c else 0), CommField.neg_add_cancel]
    · rw [CommField.add_comm (if w = b then M c a else 0), CommField.neg_add_cancel]
    · rw [CommField.add_comm (if w = c then M b a else 0), CommField.add_neg_cancel]
    · rw [CommField.add_comm (if w = b then M c a else 0), CommField.add_neg_cancel]
  · intro a b e e'
    rw [brVGamma_eq_finSum, brVGamma_eq_finSum]
    -- Helper: compute ∑_w bipGammaRaw(p, q, y, w) * brVVCoord(x, w, e')
    have hbr_same : ∀ u v : Fin n, part u = part v → brVVCoord (K := K) G u v e' = 0 := by
      intro u v hsame
      unfold brVVCoord
      have h1 : ¬ (e'.val.1 = u ∧ e'.val.2 = v) := fun ⟨p, q⟩ =>
        hpart e'.val.1 e'.val.2 e'.property.2 (p ▸ q ▸ hsame)
      have h2 : ¬ (e'.val.2 = u ∧ e'.val.1 = v) := fun ⟨p, q⟩ =>
        hpart e'.val.1 e'.val.2 e'.property.2 (p ▸ q ▸ hsame.symm)
      rw [ite_false_eq h1, ite_false_eq h2, CommField.sub_self]
    have hsum_v : ∀ (p q x y : Fin n),
        finSum (fun w => bipGammaRaw part M p q y w * brVVCoord G x w e') =
        if part p = false ∧ part q = true then
          if part y = false then M p q * brVVCoord G x y e' + M y q * brVVCoord G x p e'
          else -(M p q * brVVCoord G x y e' + M p y * brVVCoord G x q e')
        else if part p = true ∧ part q = false then
          if part y = false then -(M q p * brVVCoord G x y e' + M y p * brVVCoord G x q e')
          else M q p * brVVCoord G x y e' + M q y * brVVCoord G x p e'
        else 0 := by
      intro p q x y
      have hite_fin : ∀ (u : Fin n) (c : K),
          finSum (fun w => (if w = u then c else 0) * brVVCoord G x w e') = c * brVVCoord G x u e' := by
        intro u c
        refine Eq.trans ?_ (finSum_ite_eq u (c * brVVCoord G x u e'))
        apply finSum_congr; intro w
        by_cases hw : w = u <;> simp [hw, CommField.zero_mul]
      unfold bipGammaRaw
      cases hp : part p <;> cases hq : part q <;> cases hy : part y
      · simp [CommField.zero_mul, finSum_zero]
      · simp [CommField.zero_mul, finSum_zero]
      · simp only [and_self, ite_true, CommField.right_distrib]
        rw [finSum_add, hite_fin, hite_fin]
      · simp only [Bool.true_eq_false, and_self, ite_true, ite_false,
                   CommField.neg_mul, CommField.right_distrib]
        rw [finSum_neg, finSum_add, hite_fin, hite_fin]
      · simp only [Bool.true_eq_false, Bool.false_eq_true, and_self,
                   ite_true, ite_false, CommField.neg_mul, CommField.right_distrib]
        rw [finSum_neg, finSum_add, hite_fin, hite_fin]
      · simp only [Bool.true_eq_false, Bool.false_eq_true, and_self,
                   ite_true, ite_false, CommField.right_distrib]
        rw [finSum_add, hite_fin, hite_fin]
      · simp [CommField.zero_mul, finSum_zero]
      · simp [CommField.zero_mul, finSum_zero]
    change signedEta (bipartiteCoreCochain G part M) a b e e' =
      finSum (fun w => bipGammaRaw part M e.val.1 e.val.2 b w * brVVCoord G a w e') -
      finSum (fun w => bipGammaRaw part M e.val.1 e.val.2 a w * brVVCoord G b w e')
    rw [hsum_v, hsum_v]
    -- Show signedEta = bipEtaRaw a b e.1 e.2 e' (using M = 0 on non-edges!)
    have heta_eq : signedEta (bipartiteCoreCochain G part M) a b e e' =
        bipEtaRaw G part M a b e.val.1 e.val.2 e' := by
      by_cases h1 : a.val < b.val ∧ G.adj a b = true
      · unfold signedEta; rw [dite_true_eq h1]; rfl
      · by_cases h2 : b.val < a.val ∧ G.adj b a = true
        · unfold signedEta; rw [dite_false_eq h1, dite_true_eq h2]
          change -(bipEtaRaw G part M b a e.val.1 e.val.2 e') = bipEtaRaw G part M a b e.val.1 e.val.2 e'
          unfold bipEtaRaw
          cases ha : part a <;> cases hb : part b <;> cases he1 : part e.val.1 <;> cases he2 : part e.val.2 <;>
            simp [CommField.neg_zero, CommField.neg_neg]
        · unfold signedEta; rw [dite_false_eq h1, dite_false_eq h2]
          have hno : G.adj a b = false := by
            cases had : G.adj a b
            · rfl
            · exfalso
              by_cases hab : a = b
              · subst hab; rw [G.loopless] at had; cases had
              · rcases Nat.lt_or_gt_of_ne (fun h => hab (Fin.ext h)) with hlt | hgt
                · exact h1 ⟨hlt, had⟩
                · exact h2 ⟨hgt, G.symm a b ▸ had⟩
          have hM0 : ∀ u v, part u = false → part v = true → G.adj u v = false →
              (∀ r, M u r = 0) ∧ (∀ r, M r v = 0) := by
            intro u v hu hv hnuv
            refine ⟨fun r => Classical.byContradiction fun hne => ?_,
                    fun r => Classical.byContradiction fun hne => ?_⟩
            · have := (hMsupp u r hne).2.2.1 v hv; rw [hnuv] at this; cases this
            · have := (hMsupp r v hne).2.2.2 u hu; rw [hnuv] at this; cases this
          unfold bipEtaRaw
          cases ha : part a <;> cases hb : part b <;> cases he1 : part e.val.1 <;> cases he2 : part e.val.2 <;>
            simp only [Bool.false_eq_true, Bool.true_eq_false, and_self, and_false, false_and,
                       ite_true, ite_false]
          · have ⟨hMa, hMb⟩ := hM0 a b ha hb hno
            rw [hMa e.val.2, hMb e.val.1]; simp [CommField.zero_mul, CommField.sub_self]
          · have ⟨hMa, hMb⟩ := hM0 a b ha hb hno
            rw [hMa e.val.1, hMb e.val.2]; simp [CommField.zero_mul, CommField.sub_self, CommField.neg_zero]
          · have ⟨hMb, hMa⟩ := hM0 b a hb ha (G.symm a b ▸ hno)
            rw [hMb e.val.2, hMa e.val.1]; simp [CommField.zero_mul, CommField.sub_self, CommField.neg_zero]
          · have ⟨hMb, hMa⟩ := hM0 b a hb ha (G.symm a b ▸ hno)
            rw [hMb e.val.1, hMa e.val.2]; simp [CommField.zero_mul, CommField.sub_self]
    rw [heta_eq]
    unfold bipEtaRaw
    cases ha : part a <;> cases hb : part b <;> cases he1 : part e.val.1 <;> cases he2 : part e.val.2 <;>
      simp only [Bool.false_eq_true, Bool.true_eq_false, and_self, and_false, false_and,
                 ite_true, ite_false, CommField.sub_self]
    · rw [hbr_same a b (ha.trans hb.symm), hbr_same a e.val.1 (ha.trans he1.symm),
          hbr_same b a (hb.trans ha.symm), hbr_same b e.val.1 (hb.trans he1.symm)]
      simp [CommField.mul_zero, CommField.add_zero, CommField.sub_self]
    · rw [hbr_same a b (ha.trans hb.symm), hbr_same a e.val.2 (ha.trans he2.symm),
          hbr_same b a (hb.trans ha.symm), hbr_same b e.val.2 (hb.trans he2.symm)]
      simp [CommField.mul_zero, CommField.add_zero, CommField.neg_zero, CommField.sub_self]
    · rw [brVVCoord_antisymm b e.val.1 e', brVVCoord_antisymm b a e',
          CommField.mul_neg, CommField.mul_neg]
      simp only [CommField.sub_eq_add_neg, CommField.neg_add, CommField.neg_neg]
      let p := M e.val.1 e.val.2 * brVVCoord (K := K) G b a e'
      let q := M e.val.1 b * brVVCoord (K := K) G a e.val.2 e'
      let r := M a e.val.2 * brVVCoord (K := K) G b e.val.1 e'
      change -r + -q = (p + -q) + (-p + -r)
      rw [CommField.add_add_add_comm p (-q) (-p) (-r), CommField.add_neg_cancel, CommField.zero_add,
          CommField.add_comm (-q) (-r)]
    · rw [brVVCoord_antisymm b e.val.2 e', brVVCoord_antisymm b a e',
          CommField.mul_neg, CommField.mul_neg]
      simp only [CommField.sub_eq_add_neg, CommField.neg_add, CommField.neg_neg]
      let p := M e.val.2 e.val.1 * brVVCoord (K := K) G b a e'
      let q := M e.val.2 b * brVVCoord (K := K) G a e.val.1 e'
      let r := M a e.val.1 * brVVCoord (K := K) G b e.val.2 e'
      change r + q = (-p + q) + (p + r)
      rw [CommField.add_add_add_comm (-p) q p r, CommField.neg_add_cancel, CommField.zero_add,
          CommField.add_comm q r]
    · rw [brVVCoord_antisymm a e.val.1 e', brVVCoord_antisymm a b e',
          CommField.mul_neg, CommField.mul_neg]
      simp only [CommField.sub_eq_add_neg, CommField.neg_add, CommField.neg_neg]
      let p := M e.val.1 e.val.2 * brVVCoord (K := K) G a b e'
      let q := M b e.val.2 * brVVCoord (K := K) G a e.val.1 e'
      let r := M e.val.1 a * brVVCoord (K := K) G b e.val.2 e'
      change q + r = (p + q) + (-p + r)
      rw [CommField.add_add_add_comm p q (-p) r, CommField.add_neg_cancel, CommField.zero_add]
    · rw [brVVCoord_antisymm a e.val.2 e', brVVCoord_antisymm a b e',
          CommField.mul_neg, CommField.mul_neg]
      simp only [CommField.sub_eq_add_neg, CommField.neg_add, CommField.neg_neg]
      let p := M e.val.2 e.val.1 * brVVCoord (K := K) G a b e'
      let q := M b e.val.1 * brVVCoord (K := K) G a e.val.2 e'
      let r := M e.val.2 a * brVVCoord (K := K) G b e.val.1 e'
      change -q + -r = (-p + -q) + (p + -r)
      rw [CommField.add_add_add_comm (-p) (-q) p (-r), CommField.neg_add_cancel, CommField.zero_add]
    · rw [hbr_same a b (ha.trans hb.symm), hbr_same a e.val.2 (ha.trans he2.symm),
          hbr_same b a (hb.trans ha.symm), hbr_same b e.val.2 (hb.trans he2.symm)]
      simp [CommField.mul_zero, CommField.add_zero, CommField.neg_zero, CommField.sub_self]
    · rw [hbr_same a b (ha.trans hb.symm), hbr_same a e.val.1 (ha.trans he1.symm),
          hbr_same b a (hb.trans ha.symm), hbr_same b e.val.1 (hb.trans he1.symm)]
      simp [CommField.mul_zero, CommField.add_zero, CommField.sub_self]

theorem bipartiteCoreCochain_sqZero (part : Fin n → Bool) (M : Fin n → Fin n → K)
    (hpart : ∀ u v, G.adj u v = true → part u ≠ part v)
    (hMsupp : ∀ u v, M u v ≠ 0 →
      part u = false ∧ part v = true ∧
      (∀ w, part w = true → G.adj u w = true) ∧
      (∀ w, part w = false → G.adj w v = true)) :
    SqNegTwoZero G (bipartiteCoreCochain G part M) := by
  apply step1_vRep_reduction _ (bipartiteCoreCochain_isCocycle G part M hpart hMsupp)
  intro a w e₁ e₂
  -- Helper: evaluate edgeSum em (brVVCoord p q em * gamma a em w) = bipGammaRaw p q a w
  have hedge : ∀ p q : Fin n,
      edgeSum G (fun em => brVVCoord (K := K) G p q em * (bipartiteCoreCochain G part M).gamma a em w) =
      bipGammaRaw part M p q a w := by
    intro p q
    rw [edgeSum_brVVCoord_mul]
    exact bipartiteCore_signedGamma G part M hMsupp a p q w
  -- Core computation for oriented pairs (u₁, v₁) and (u₂, v₂) with uᵢ ∈ V_0, vᵢ ∈ V_1
  have hcore : ∀ u₁ v₁ u₂ v₂ : Fin n,
      part u₁ = false → part v₁ = true → part u₂ = false → part v₂ = true →
      finSum (fun u => bipGammaRaw part M u₁ v₁ a u * bipGammaRaw part M u₂ v₂ u w) -
      finSum (fun u => bipGammaRaw part M u₂ v₂ a u * bipGammaRaw part M u₁ v₁ u w) -
      (M u₁ v₂ * bipGammaRaw part M u₂ v₁ a w - M u₂ v₁ * bipGammaRaw part M u₁ v₂ a w) = 0 := by
    intro u₁ v₁ u₂ v₂ hu1 hv1 hu2 hv2
    have hcomp_v0 : ∀ x₁ y₁ x₂ y₂ : Fin n,
        part x₁ = false → part y₁ = true → part x₂ = false → part y₂ = true → part a = false →
        finSum (fun u => bipGammaRaw part M x₁ y₁ a u * bipGammaRaw part M x₂ y₂ u w) =
        M x₁ y₁ * ((if w = a then M x₂ y₂ else 0) + (if w = x₂ then M a y₂ else 0)) +
        M a y₁ * ((if w = x₁ then M x₂ y₂ else 0) + (if w = x₂ then M x₁ y₂ else 0)) := by
      intro x₁ y₁ x₂ y₂ hx1 hy1 hx2 hy2 ha0
      have h1 : finSum (fun u => bipGammaRaw part M x₁ y₁ a u * bipGammaRaw part M x₂ y₂ u w) =
          M x₁ y₁ * bipGammaRaw part M x₂ y₂ a w + M a y₁ * bipGammaRaw part M x₂ y₂ x₁ w := by
        have hcongr : ∀ u, bipGammaRaw part M x₁ y₁ a u * bipGammaRaw part M x₂ y₂ u w =
            (if u = a then M x₁ y₁ * bipGammaRaw part M x₂ y₂ a w else 0) +
            (if u = x₁ then M a y₁ * bipGammaRaw part M x₂ y₂ x₁ w else 0) := by
          intro u
          have hlhs : bipGammaRaw part M x₁ y₁ a u =
              (if u = a then M x₁ y₁ else 0) + (if u = x₁ then M a y₁ else 0) := by
            unfold bipGammaRaw; simp [hx1, hy1, ha0]
          rw [hlhs, CommField.right_distrib]
          congr 1
          · by_cases hu : u = a
            · subst hu; simp
            · simp [hu, CommField.zero_mul]
          · by_cases hu : u = x₁
            · subst hu; simp
            · simp [hu, CommField.zero_mul]
        rw [finSum_congr hcongr, finSum_add, finSum_ite_eq, finSum_ite_eq]
      rw [h1]
      unfold bipGammaRaw
      simp [hx2, hy2, ha0, hx1]
    have hcomp_v1 : ∀ x₁ y₁ x₂ y₂ : Fin n,
        part x₁ = false → part y₁ = true → part x₂ = false → part y₂ = true → part a = true →
        finSum (fun u => bipGammaRaw part M x₁ y₁ a u * bipGammaRaw part M x₂ y₂ u w) =
        M x₁ y₁ * ((if w = a then M x₂ y₂ else 0) + (if w = y₂ then M x₂ a else 0)) +
        M x₁ a * ((if w = y₁ then M x₂ y₂ else 0) + (if w = y₂ then M x₂ y₁ else 0)) := by
      intro x₁ y₁ x₂ y₂ hx1 hy1 hx2 hy2 ha1
      have h1 : finSum (fun u => bipGammaRaw part M x₁ y₁ a u * bipGammaRaw part M x₂ y₂ u w) =
          -(M x₁ y₁ * bipGammaRaw part M x₂ y₂ a w + M x₁ a * bipGammaRaw part M x₂ y₂ y₁ w) := by
        have hcongr : ∀ u, bipGammaRaw part M x₁ y₁ a u * bipGammaRaw part M x₂ y₂ u w =
            -((if u = a then M x₁ y₁ * bipGammaRaw part M x₂ y₂ a w else 0) +
              (if u = y₁ then M x₁ a * bipGammaRaw part M x₂ y₂ y₁ w else 0)) := by
          intro u
          have hlhs : bipGammaRaw part M x₁ y₁ a u =
              -((if u = a then M x₁ y₁ else 0) + (if u = y₁ then M x₁ a else 0)) := by
            unfold bipGammaRaw; simp [hx1, hy1, ha1]
          rw [hlhs, CommField.neg_mul, CommField.right_distrib]
          congr 1; congr 1
          · by_cases hu : u = a
            · subst hu; simp
            · simp [hu, CommField.zero_mul]
          · by_cases hu : u = y₁
            · subst hu; simp
            · simp [hu, CommField.zero_mul]
        rw [finSum_congr hcongr, finSum_neg, finSum_add, finSum_ite_eq, finSum_ite_eq]
      rw [h1]
      have hg1 : bipGammaRaw part M x₂ y₂ a w =
          -((if w = a then M x₂ y₂ else 0) + (if w = y₂ then M x₂ a else 0)) := by
        unfold bipGammaRaw; simp [hx2, hy2, ha1]
      have hg2 : bipGammaRaw part M x₂ y₂ y₁ w =
          -((if w = y₁ then M x₂ y₂ else 0) + (if w = y₂ then M x₂ y₁ else 0)) := by
        unfold bipGammaRaw; simp [hx2, hy2, hy1]
      rw [hg1, hg2, CommField.mul_neg, CommField.mul_neg, CommField.neg_add, CommField.neg_neg, CommField.neg_neg]
    have hite_mul : ∀ (p : Prop) [Decidable p] (c x : K),
        c * (if p then x else 0) = if p then c * x else 0 := by
      intro p _ c x; by_cases hp : p <;> simp [hp, CommField.mul_zero]
    cases ha : part a
    · rw [hcomp_v0 u₁ v₁ u₂ v₂ hu1 hv1 hu2 hv2 ha, hcomp_v0 u₂ v₂ u₁ v₁ hu2 hv2 hu1 hv1 ha]
      unfold bipGammaRaw
      simp only [hu1, hv1, hu2, hv2, ha, and_self, ite_true, CommField.left_distrib, hite_mul]
      -- Simplify LHS and RHS to exact matching sums of 5 indicators
      let t_a := if w = a then M u₁ v₁ * M u₂ v₂ else 0
      let t_a' := if w = a then M u₂ v₂ * M u₁ v₁ else 0
      let t_u2_1 := if w = u₂ then M u₁ v₁ * M a v₂ else 0
      let t_u1_1 := if w = u₁ then M a v₁ * M u₂ v₂ else 0
      let t_u2_2 := if w = u₂ then M a v₁ * M u₁ v₂ else 0
      let t_u1_2 := if w = u₁ then M u₂ v₂ * M a v₁ else 0
      let t_u2_3 := if w = u₂ then M a v₂ * M u₁ v₁ else 0
      let t_u1_3 := if w = u₁ then M a v₂ * M u₂ v₁ else 0
      let s_a := if w = a then M u₁ v₂ * M u₂ v₁ else 0
      let s_a' := if w = a then M u₂ v₁ * M u₁ v₂ else 0
      let s_u2 := if w = u₂ then M u₁ v₂ * M a v₁ else 0
      let s_u1 := if w = u₁ then M u₂ v₁ * M a v₂ else 0
      have hta : t_a' = t_a := by dsimp [t_a, t_a']; rw [CommField.mul_comm]
      have htu2 : t_u2_3 = t_u2_1 := by dsimp [t_u2_3, t_u2_1]; rw [CommField.mul_comm]
      have htu1 : t_u1_2 = t_u1_1 := by dsimp [t_u1_2, t_u1_1]; rw [CommField.mul_comm]
      have hsa : s_a' = s_a := by dsimp [s_a, s_a']; rw [CommField.mul_comm]
      have hsu2 : s_u2 = t_u2_2 := by dsimp [s_u2, t_u2_2]; rw [CommField.mul_comm]
      have hsu1 : s_u1 = t_u1_3 := by dsimp [s_u1, t_u1_3]; rw [CommField.mul_comm]
      change ((t_a + t_u2_1) + (t_u1_1 + t_u2_2)) - ((t_a' + t_u1_2) + (t_u2_3 + t_u1_3)) -
             ((s_a + s_u2) - (s_a' + s_u1)) = 0
      rw [hta, htu2, htu1, hsa, hsu2, hsu1]
      have hdiff1 : ((t_a + t_u2_1) + (t_u1_1 + t_u2_2)) - ((t_a + t_u1_1) + (t_u2_1 + t_u1_3)) =
          t_u2_2 - t_u1_3 := by
        simp only [CommField.sub_eq_add_neg, CommField.neg_add]
        calc ((t_a + t_u2_1) + (t_u1_1 + t_u2_2)) + ((-t_a + -t_u1_1) + (-t_u2_1 + -t_u1_3))
            = ((t_a + t_u1_1) + (t_u2_1 + t_u2_2)) + ((-t_a + -t_u1_1) + (-t_u2_1 + -t_u1_3)) := by
                congr 1; exact CommField.add_add_add_comm t_a t_u2_1 t_u1_1 t_u2_2
          _ = ((t_a + t_u1_1) + (-t_a + -t_u1_1)) + ((t_u2_1 + t_u2_2) + (-t_u2_1 + -t_u1_3)) :=
                CommField.add_add_add_comm _ _ _ _
          _ = 0 + (0 + (t_u2_2 + -t_u1_3)) := by
                congr 1
                · rw [CommField.add_add_add_comm, CommField.add_neg_cancel, CommField.add_neg_cancel, CommField.add_zero]
                · rw [CommField.add_add_add_comm, CommField.add_neg_cancel]
          _ = t_u2_2 + -t_u1_3 := by rw [CommField.zero_add, CommField.zero_add]
      have hdiff2 : (s_a + t_u2_2) - (s_a + t_u1_3) = t_u2_2 - t_u1_3 := by
        simp only [CommField.sub_eq_add_neg, CommField.neg_add]
        rw [CommField.add_add_add_comm, CommField.add_neg_cancel, CommField.zero_add]
      rw [hdiff1, hdiff2, CommField.sub_self]
    · rw [hcomp_v1 u₁ v₁ u₂ v₂ hu1 hv1 hu2 hv2 ha, hcomp_v1 u₂ v₂ u₁ v₁ hu2 hv2 hu1 hv1 ha]
      unfold bipGammaRaw
      simp only [hu1, hv1, hu2, hv2, ha, Bool.true_eq_false, and_self, ite_true, ite_false,
                 CommField.mul_neg, CommField.left_distrib, hite_mul]
      let t_a := if w = a then M u₁ v₁ * M u₂ v₂ else 0
      let t_a' := if w = a then M u₂ v₂ * M u₁ v₁ else 0
      let t_v2_1 := if w = v₂ then M u₁ v₁ * M u₂ a else 0
      let t_v1_1 := if w = v₁ then M u₁ a * M u₂ v₂ else 0
      let t_v2_2 := if w = v₂ then M u₁ a * M u₂ v₁ else 0
      let t_v1_2 := if w = v₁ then M u₂ v₂ * M u₁ a else 0
      let t_v2_3 := if w = v₂ then M u₂ a * M u₁ v₁ else 0
      let t_v1_3 := if w = v₁ then M u₂ a * M u₁ v₂ else 0
      let s_a := if w = a then M u₁ v₂ * M u₂ v₁ else 0
      let s_a' := if w = a then M u₂ v₁ * M u₁ v₂ else 0
      let s_v1 := if w = v₁ then M u₁ v₂ * M u₂ a else 0
      let s_v2 := if w = v₂ then M u₂ v₁ * M u₁ a else 0
      have hta : t_a' = t_a := by dsimp [t_a, t_a']; rw [CommField.mul_comm]
      have htv2 : t_v2_3 = t_v2_1 := by dsimp [t_v2_3, t_v2_1]; rw [CommField.mul_comm]
      have htv1 : t_v1_2 = t_v1_1 := by dsimp [t_v1_2, t_v1_1]; rw [CommField.mul_comm]
      have hsa : s_a' = s_a := by dsimp [s_a, s_a']; rw [CommField.mul_comm]
      have hsv1 : s_v1 = t_v1_3 := by dsimp [s_v1, t_v1_3]; rw [CommField.mul_comm]
      have hsv2 : s_v2 = t_v2_2 := by dsimp [s_v2, t_v2_2]; rw [CommField.mul_comm]
      change ((t_a + t_v2_1) + (t_v1_1 + t_v2_2)) - ((t_a' + t_v1_2) + (t_v2_3 + t_v1_3)) -
             (-(s_a + s_v1) - -(s_a' + s_v2)) = 0
      rw [hta, htv2, htv1, hsa, hsv1, hsv2]
      have hdiff1 : ((t_a + t_v2_1) + (t_v1_1 + t_v2_2)) - ((t_a + t_v1_1) + (t_v2_1 + t_v1_3)) =
          t_v2_2 - t_v1_3 := by
        simp only [CommField.sub_eq_add_neg, CommField.neg_add]
        calc ((t_a + t_v2_1) + (t_v1_1 + t_v2_2)) + ((-t_a + -t_v1_1) + (-t_v2_1 + -t_v1_3))
            = ((t_a + t_v1_1) + (t_v2_1 + t_v2_2)) + ((-t_a + -t_v1_1) + (-t_v2_1 + -t_v1_3)) := by
                congr 1; exact CommField.add_add_add_comm t_a t_v2_1 t_v1_1 t_v2_2
          _ = ((t_a + t_v1_1) + (-t_a + -t_v1_1)) + ((t_v2_1 + t_v2_2) + (-t_v2_1 + -t_v1_3)) :=
                CommField.add_add_add_comm _ _ _ _
          _ = 0 + (0 + (t_v2_2 + -t_v1_3)) := by
                congr 1
                · rw [CommField.add_add_add_comm, CommField.add_neg_cancel, CommField.add_neg_cancel, CommField.add_zero]
                · rw [CommField.add_add_add_comm, CommField.add_neg_cancel]
          _ = t_v2_2 + -t_v1_3 := by rw [CommField.zero_add, CommField.zero_add]
      have hdiff2 : -(s_a + t_v1_3) - -(s_a + t_v2_2) = t_v2_2 - t_v1_3 := by
        simp only [CommField.sub_eq_add_neg, CommField.neg_add, CommField.neg_neg]
        rw [CommField.add_add_add_comm, CommField.neg_add_cancel, CommField.zero_add, CommField.add_comm]
      rw [hdiff1, hdiff2, CommField.sub_self]
  -- Reduce arbitrary orientations of edges e₁, e₂ to `hcore`
  change finSum (fun u => bipGammaRaw part M e₁.val.1 e₁.val.2 a u * bipGammaRaw part M e₂.val.1 e₂.val.2 u w) -
         finSum (fun u => bipGammaRaw part M e₂.val.1 e₂.val.2 a u * bipGammaRaw part M e₁.val.1 e₁.val.2 u w) -
         edgeSum G (fun em => bipEtaRaw G part M e₁.val.1 e₁.val.2 e₂.val.1 e₂.val.2 em *
           (bipartiteCoreCochain G part M).gamma a em w) = 0
  have he1_ne := hpart e₁.val.1 e₁.val.2 e₁.property.2
  have he2_ne := hpart e₂.val.1 e₂.val.2 e₂.property.2
  cases hp1 : part e₁.val.1 <;> cases hq1 : part e₁.val.2 <;>
    cases hp2 : part e₂.val.1 <;> cases hq2 : part e₂.val.2
  all_goals first
    | (exfalso; exact he1_ne (hp1.trans hq1.symm))
    | (exfalso; exact he2_ne (hp2.trans hq2.symm))
    | skip
  · -- (false, true) and (false, true)
    have heta : edgeSum G (fun em => bipEtaRaw G part M e₁.val.1 e₁.val.2 e₂.val.1 e₂.val.2 em *
        (bipartiteCoreCochain G part M).gamma a em w) =
        M e₁.val.1 e₂.val.2 * bipGammaRaw part M e₂.val.1 e₁.val.2 a w -
        M e₂.val.1 e₁.val.2 * bipGammaRaw part M e₁.val.1 e₂.val.2 a w := by
      unfold bipEtaRaw
      simp only [hp1, hq1, hp2, hq2, and_self, ite_true, CommField.sub_mul]
      rw [edgeSum_sub]
      simp only [CommField.mul_assoc, edgeSum_mul_left, hedge]
    rw [heta]; exact hcore e₁.val.1 e₁.val.2 e₂.val.1 e₂.val.2 hp1 hq1 hp2 hq2
  · -- (false, true) and (true, false): negate e₂
    have heta : edgeSum G (fun em => bipEtaRaw G part M e₁.val.1 e₁.val.2 e₂.val.1 e₂.val.2 em *
        (bipartiteCoreCochain G part M).gamma a em w) =
        -(M e₁.val.1 e₂.val.1 * bipGammaRaw part M e₂.val.2 e₁.val.2 a w -
          M e₂.val.2 e₁.val.2 * bipGammaRaw part M e₁.val.1 e₂.val.1 a w) := by
      unfold bipEtaRaw
      simp only [hp1, hq1, hp2, hq2, Bool.true_eq_false, Bool.false_eq_true, and_self,
                 ite_true, ite_false, CommField.neg_mul, CommField.sub_mul]
      rw [edgeSum_neg, edgeSum_sub]
      simp only [CommField.mul_assoc, edgeSum_mul_left, hedge]
    rw [heta]
    have hswap1 : finSum (fun u => bipGammaRaw part M e₁.val.1 e₁.val.2 a u * bipGammaRaw part M e₂.val.1 e₂.val.2 u w) =
        -(finSum (fun u => bipGammaRaw part M e₁.val.1 e₁.val.2 a u * bipGammaRaw part M e₂.val.2 e₂.val.1 u w)) := by
      rw [← finSum_neg]; apply finSum_congr; intro u
      rw [bipGammaRaw_antisymm part M e₂.val.2 e₂.val.1 u w, CommField.mul_neg]
    have hswap2 : finSum (fun u => bipGammaRaw part M e₂.val.1 e₂.val.2 a u * bipGammaRaw part M e₁.val.1 e₁.val.2 u w) =
        -(finSum (fun u => bipGammaRaw part M e₂.val.2 e₂.val.1 a u * bipGammaRaw part M e₁.val.1 e₁.val.2 u w)) := by
      rw [← finSum_neg]; apply finSum_congr; intro u
      rw [bipGammaRaw_antisymm part M e₂.val.2 e₂.val.1 a u, CommField.neg_mul]
    rw [hswap1, hswap2]
    have hc := hcore e₁.val.1 e₁.val.2 e₂.val.2 e₂.val.1 hp1 hq1 hq2 hp2
    have := congrArg (- ·) hc
    simpa only [CommField.neg_zero, CommField.sub_eq_add_neg, CommField.neg_add, CommField.neg_neg] using this
  · -- (true, false) and (false, true): negate e₁
    have heta : edgeSum G (fun em => bipEtaRaw G part M e₁.val.1 e₁.val.2 e₂.val.1 e₂.val.2 em *
        (bipartiteCoreCochain G part M).gamma a em w) =
        -(M e₁.val.2 e₂.val.2 * bipGammaRaw part M e₂.val.1 e₁.val.1 a w -
          M e₂.val.1 e₁.val.1 * bipGammaRaw part M e₁.val.2 e₂.val.2 a w) := by
      unfold bipEtaRaw
      simp only [hp1, hq1, hp2, hq2, Bool.true_eq_false, Bool.false_eq_true, and_self,
                 ite_true, ite_false, CommField.neg_mul, CommField.sub_mul]
      rw [edgeSum_neg, edgeSum_sub]
      simp only [CommField.mul_assoc, edgeSum_mul_left, hedge]
    rw [heta]
    have hswap1 : finSum (fun u => bipGammaRaw part M e₁.val.1 e₁.val.2 a u * bipGammaRaw part M e₂.val.1 e₂.val.2 u w) =
        -(finSum (fun u => bipGammaRaw part M e₁.val.2 e₁.val.1 a u * bipGammaRaw part M e₂.val.1 e₂.val.2 u w)) := by
      rw [← finSum_neg]; apply finSum_congr; intro u
      rw [bipGammaRaw_antisymm part M e₁.val.2 e₁.val.1 a u, CommField.neg_mul]
    have hswap2 : finSum (fun u => bipGammaRaw part M e₂.val.1 e₂.val.2 a u * bipGammaRaw part M e₁.val.1 e₁.val.2 u w) =
        -(finSum (fun u => bipGammaRaw part M e₂.val.1 e₂.val.2 a u * bipGammaRaw part M e₁.val.2 e₁.val.1 u w)) := by
      rw [← finSum_neg]; apply finSum_congr; intro u
      rw [bipGammaRaw_antisymm part M e₁.val.2 e₁.val.1 u w, CommField.mul_neg]
    rw [hswap1, hswap2]
    have hc := hcore e₁.val.2 e₁.val.1 e₂.val.1 e₂.val.2 hq1 hp1 hp2 hq2
    have := congrArg (- ·) hc
    simpa only [CommField.neg_zero, CommField.sub_eq_add_neg, CommField.neg_add, CommField.neg_neg] using this
  · -- (true, false) and (true, false): negate both e₁ and e₂ (signs cancel!)
    have heta : edgeSum G (fun em => bipEtaRaw G part M e₁.val.1 e₁.val.2 e₂.val.1 e₂.val.2 em *
        (bipartiteCoreCochain G part M).gamma a em w) =
        M e₁.val.2 e₂.val.1 * bipGammaRaw part M e₂.val.2 e₁.val.1 a w -
        M e₂.val.2 e₁.val.1 * bipGammaRaw part M e₁.val.2 e₂.val.1 a w := by
      unfold bipEtaRaw
      simp only [hp1, hq1, hp2, hq2, Bool.true_eq_false, Bool.false_eq_true, and_self,
                 ite_true, ite_false, CommField.sub_mul]
      rw [edgeSum_sub]
      simp only [CommField.mul_assoc, edgeSum_mul_left, hedge]
    rw [heta]
    have hswap1 : finSum (fun u => bipGammaRaw part M e₁.val.1 e₁.val.2 a u * bipGammaRaw part M e₂.val.1 e₂.val.2 u w) =
        finSum (fun u => bipGammaRaw part M e₁.val.2 e₁.val.1 a u * bipGammaRaw part M e₂.val.2 e₂.val.1 u w) := by
      apply finSum_congr; intro u
      rw [bipGammaRaw_antisymm part M e₁.val.2 e₁.val.1 a u,
          bipGammaRaw_antisymm part M e₂.val.2 e₂.val.1 u w,
          CommField.neg_mul, CommField.mul_neg, CommField.neg_neg]
    have hswap2 : finSum (fun u => bipGammaRaw part M e₂.val.1 e₂.val.2 a u * bipGammaRaw part M e₁.val.1 e₁.val.2 u w) =
        finSum (fun u => bipGammaRaw part M e₂.val.2 e₂.val.1 a u * bipGammaRaw part M e₁.val.2 e₁.val.1 u w) := by
      apply finSum_congr; intro u
      rw [bipGammaRaw_antisymm part M e₂.val.2 e₂.val.1 a u,
          bipGammaRaw_antisymm part M e₁.val.2 e₁.val.1 u w,
          CommField.neg_mul, CommField.mul_neg, CommField.neg_neg]
    rw [hswap1, hswap2]
    exact hcore e₁.val.2 e₁.val.1 e₂.val.2 e₂.val.1 hq1 hp1 hq2 hp2

/-- Bipartite universal-core KKT linear deformation is a `TextbookLieAlgebra` over ANY field `K`. -/
def bipartiteCoreCochain_textbookLie (part : Fin n → Bool) (M : Fin n → Fin n → K)
    (hpart : ∀ u v, G.adj u v = true → part u ≠ part v)
    (hMsupp : ∀ u v, M u v ≠ 0 →
      part u = false ∧ part v = true ∧
      (∀ w, part w = true → G.adj u w = true) ∧
      (∀ w, part w = false → G.adj w v = true)) :
    TextbookLieAlgebra K (GraphLieElem K G) :=
  deformed_isTextbookLie (bipartiteCoreCochain G part M)
    (bipartiteCoreCochain_isCocycle G part M hpart hMsupp)
    (bipartiteCoreCochain_sqZero G part M hpart hMsupp)

end BipartiteCoreRegime

/-! ### Part 4: House-Bridge `sl_2` Explicit Lie Algebra (All `n`, Arbitrary Field) -/

section HouseBridgeRegime

variable {K : Type u} [CommField K] {n : Nat}

/-- The 5-part vertex partition induced by a house-bridge edge `{x, y}`. -/
inductive HBPart where
  | X | Y | T | My | Mx
  deriving DecidableEq

/-- Classify every vertex `u` relative to a house-bridge edge `{x, y}`. -/
def hbPart (G : SimpleGraph n) (x y u : Fin n) : HBPart :=
  if u = x then .X
  else if u = y then .Y
  else if G.adj u x = true ∧ G.adj u y = true then .T
  else if G.adj u y = true then .My
  else .Mx

/-- Structural predicate for a house-bridge edge `{x, y}` in `G` (Definition 3.1(ii)). -/
structure IsHouseBridge (G : SimpleGraph n) (x y : Fin n) : Prop where
  hadj : G.adj x y = true
  no_outside : ∀ u, u ≠ x → u ≠ y → G.adj u x = true ∨ G.adj u y = true
  my_indep : ∀ a₁ a₂, hbPart G x y a₁ = .My → hbPart G x y a₂ = .My → G.adj a₁ a₂ = false
  mx_indep : ∀ b₁ b₂, hbPart G x y b₁ = .Mx → hbPart G x y b₂ = .Mx → G.adj b₁ b₂ = false
  t_closed : ∀ t u, hbPart G x y t = .T → G.adj t u = true →
    hbPart G x y u ≠ .My ∧ hbPart G x y u ≠ .Mx

theorem IsHouseBridge.ne_xy {G : SimpleGraph n} {x y : Fin n} (hHB : IsHouseBridge G x y) : x ≠ y :=
  G.ne_of_adj hHB.hadj

theorem IsHouseBridge.hbPart_x {G : SimpleGraph n} {x y : Fin n} (_hHB : IsHouseBridge G x y) :
    hbPart G x y x = .X := by
  unfold hbPart; simp

theorem IsHouseBridge.hbPart_y {G : SimpleGraph n} {x y : Fin n} (hHB : IsHouseBridge G x y) :
    hbPart G x y y = .Y := by
  unfold hbPart; simp [Ne.symm hHB.ne_xy]

theorem IsHouseBridge.eq_x_of_X {G : SimpleGraph n} {x y u : Fin n} (_hHB : IsHouseBridge G x y)
    (h : hbPart G x y u = .X) : u = x := by
  unfold hbPart at h
  by_cases h1 : u = x
  · exact h1
  · simp only [h1, ite_false] at h
    split at h <;> try cases h
    split at h <;> try cases h
    split at h <;> cases h

theorem IsHouseBridge.eq_y_of_Y {G : SimpleGraph n} {x y u : Fin n} (_hHB : IsHouseBridge G x y)
    (h : hbPart G x y u = .Y) : u = y := by
  unfold hbPart at h
  by_cases h1 : u = x
  · simp [h1] at h
  · simp only [h1, ite_false] at h
    by_cases h2 : u = y
    · exact h2
    · simp only [h2, ite_false] at h
      split at h <;> try cases h
      split at h <;> cases h

theorem IsHouseBridge.adj_of_T {G : SimpleGraph n} {x y u : Fin n} (_hHB : IsHouseBridge G x y)
    (h : hbPart G x y u = .T) : G.adj u x = true ∧ G.adj u y = true := by
  unfold hbPart at h
  split at h; · cases h
  split at h; · cases h
  split at h
  · assumption
  · split at h <;> cases h

theorem IsHouseBridge.adj_of_My {G : SimpleGraph n} {x y u : Fin n} (_hHB : IsHouseBridge G x y)
    (h : hbPart G x y u = .My) : G.adj u y = true ∧ G.adj u x = false := by
  unfold hbPart at h
  split at h; · cases h
  split at h; · cases h
  rename_i hnx hny
  split at h; · cases h
  rename_i hnt
  split at h
  · rename_i huy
    refine ⟨huy, ?_⟩
    cases hux : G.adj u x
    · rfl
    · exact absurd ⟨hux, huy⟩ hnt
  · cases h

theorem IsHouseBridge.adj_of_Mx {G : SimpleGraph n} {x y u : Fin n} (hHB : IsHouseBridge G x y)
    (h : hbPart G x y u = .Mx) : G.adj u x = true ∧ G.adj u y = false := by
  unfold hbPart at h
  split at h; · cases h
  split at h; · cases h
  rename_i hnx hny
  split at h; · cases h
  split at h; · cases h
  rename_i hny_a
  have huy_f : G.adj u y = false := by cases ha : G.adj u y <;> simp_all
  rcases hHB.no_outside u hnx hny with hux | huy
  · exact ⟨hux, huy_f⟩
  · exact absurd huy hny_a

/-- Diagonal eigenvalues `(2, -2, 0, 1, -1)` of `D_{[v_x, v_y]}` on `(X, Y, T, My, Mx)`. -/
def hbDiag : HBPart → K
  | .X  => 1 + 1
  | .Y  => -(1 + 1)
  | .T  => 0
  | .My => 1
  | .Mx => -1

/-- Raw skew-symmetric `γ(v_z, [v_p, v_q])_w` for the house-bridge `sl_2` cocycle (eq. (3.7)). -/
def hbGammaRaw (G : SimpleGraph n) (x y p q z w : Fin n) : K :=
  match hbPart G x y p, hbPart G x y q with
  | .X, .Y  => if w = z then hbDiag (hbPart G x y z) else 0
  | .Y, .X  => -(if w = z then hbDiag (hbPart G x y z) else 0)
  | .X, .Mx => if z = y ∧ w = q then -1 else 0
  | .Mx, .X => if z = y ∧ w = p then 1 else 0
  | .Y, .My => if z = x ∧ w = q then -1 else 0
  | .My, .Y => if z = x ∧ w = p then 1 else 0
  | .X, .T  => if z = y ∧ w = q then -(1 + 1) else 0
  | .T, .X  => if z = y ∧ w = p then (1 + 1) else 0
  | .Y, .T  => if z = x ∧ w = q then -(1 + 1) else 0
  | .T, .Y  => if z = x ∧ w = p then (1 + 1) else 0
  | _, _    => 0

theorem hbGammaRaw_antisymm (G : SimpleGraph n) (x y p q z w : Fin n) :
    hbGammaRaw (K := K) G x y q p z w = -(hbGammaRaw (K := K) G x y p q z w) := by
  have hite : ∀ (P : Prop) [Decidable P] (v : K), (if P then -v else 0) = -(if P then v else 0) := by
    intro P _ v; by_cases hP : P <;> simp [hP, CommField.neg_zero]
  have hite' : ∀ (P : Prop) [Decidable P] (v : K), (if P then v else 0) = -(if P then -v else 0) := by
    intro P _ v; by_cases hP : P <;> simp [hP, CommField.neg_zero, CommField.neg_neg]
  unfold hbGammaRaw
  cases hbPart G x y p <;> cases hbPart G x y q <;>
    first | rfl | exact CommField.neg_zero.symm | exact (CommField.neg_neg _).symm
          | exact hite _ _ | exact hite' _ _

theorem hbGammaRaw_nonedge (G : SimpleGraph n) {x y : Fin n} (hHB : IsHouseBridge G x y)
    {p q : Fin n} (hno : G.adj p q = false) (z w : Fin n) :
    hbGammaRaw (K := K) G x y p q z w = 0 := by
  unfold hbGammaRaw
  cases hp : hbPart G x y p <;> cases hq : hbPart G x y q <;> try rfl
  · exfalso; rw [hHB.eq_x_of_X hp, hHB.eq_y_of_Y hq, hHB.hadj] at hno; cases hno
  · exfalso; rw [hHB.eq_x_of_X hp, G.symm x q, (hHB.adj_of_T hq).1] at hno; cases hno
  · exfalso; rw [hHB.eq_x_of_X hp, G.symm x q, (hHB.adj_of_Mx hq).1] at hno; cases hno
  · exfalso; rw [hHB.eq_y_of_Y hp, hHB.eq_x_of_X hq, G.symm y x, hHB.hadj] at hno; cases hno
  · exfalso; rw [hHB.eq_y_of_Y hp, G.symm y q, (hHB.adj_of_T hq).2] at hno; cases hno
  · exfalso; rw [hHB.eq_y_of_Y hp, G.symm y q, (hHB.adj_of_My hq).1] at hno; cases hno
  · exfalso; rw [hHB.eq_x_of_X hq, (hHB.adj_of_T hp).1] at hno; cases hno
  · exfalso; rw [hHB.eq_y_of_Y hq, (hHB.adj_of_T hp).2] at hno; cases hno
  · exfalso; rw [hHB.eq_y_of_Y hq, (hHB.adj_of_My hp).1] at hno; cases hno
  · exfalso; rw [hHB.eq_x_of_X hq, (hHB.adj_of_Mx hp).1] at hno; cases hno

/-- Explicit closed-form `η` for the house-bridge `sl_2` cocycle. -/
def hbEtaRaw (G : SimpleGraph n) (x y p₁ q₁ p₂ q₂ : Fin n) (e' : G.Edge) : K :=
  match hbPart G x y p₁, hbPart G x y q₁, hbPart G x y p₂, hbPart G x y q₂ with
  | .X, .Y, .X, .Mx => -(brVVCoord G p₂ q₂ e')
  | .X, .Y, .Mx, .X => brVVCoord G q₂ p₂ e'
  | .Y, .X, .X, .Mx => brVVCoord G p₂ q₂ e'
  | .Y, .X, .Mx, .X => -(brVVCoord G q₂ p₂ e')
  | .X, .Mx, .X, .Y => brVVCoord G p₁ q₁ e'
  | .Mx, .X, .X, .Y => -(brVVCoord G q₁ p₁ e')
  | .X, .Mx, .Y, .X => -(brVVCoord G p₁ q₁ e')
  | .Mx, .X, .Y, .X => brVVCoord G q₁ p₁ e'
  | .X, .Y, .Y, .My => brVVCoord G p₂ q₂ e'
  | .X, .Y, .My, .Y => -(brVVCoord G q₂ p₂ e')
  | .Y, .X, .Y, .My => -(brVVCoord G p₂ q₂ e')
  | .Y, .X, .My, .Y => brVVCoord G q₂ p₂ e'
  | .Y, .My, .X, .Y => -(brVVCoord G p₁ q₁ e')
  | .My, .Y, .X, .Y => brVVCoord G q₁ p₁ e'
  | .Y, .My, .Y, .X => brVVCoord G p₁ q₁ e'
  | .My, .Y, .Y, .X => -(brVVCoord G q₁ p₁ e')
  | .X, .Y, .X, .T  => -((1 + 1) * brVVCoord G p₂ q₂ e')
  | .X, .Y, .T, .X  => (1 + 1) * brVVCoord G q₂ p₂ e'
  | .Y, .X, .X, .T  => (1 + 1) * brVVCoord G p₂ q₂ e'
  | .Y, .X, .T, .X  => -((1 + 1) * brVVCoord G q₂ p₂ e')
  | .X, .T, .X, .Y  => (1 + 1) * brVVCoord G p₁ q₁ e'
  | .T, .X, .X, .Y  => -((1 + 1) * brVVCoord G q₁ p₁ e')
  | .X, .T, .Y, .X  => -((1 + 1) * brVVCoord G p₁ q₁ e')
  | .T, .X, .Y, .X  => (1 + 1) * brVVCoord G q₁ p₁ e'
  | .X, .Y, .Y, .T  => (1 + 1) * brVVCoord G p₂ q₂ e'
  | .X, .Y, .T, .Y  => -((1 + 1) * brVVCoord G q₂ p₂ e')
  | .Y, .X, .Y, .T  => -((1 + 1) * brVVCoord G p₂ q₂ e')
  | .Y, .X, .T, .Y  => (1 + 1) * brVVCoord G q₂ p₂ e'
  | .Y, .T, .X, .Y  => -((1 + 1) * brVVCoord G p₁ q₁ e')
  | .T, .Y, .X, .Y  => (1 + 1) * brVVCoord G q₁ p₁ e'
  | .Y, .T, .Y, .X  => (1 + 1) * brVVCoord G p₁ q₁ e'
  | .T, .Y, .Y, .X  => -((1 + 1) * brVVCoord G q₁ p₁ e')
  | .X, .Mx, .Y, .My => -(brVVCoord G q₂ q₁ e')
  | .X, .Mx, .My, .Y => brVVCoord G p₂ q₁ e'
  | .Mx, .X, .Y, .My => brVVCoord G q₂ p₁ e'
  | .Mx, .X, .My, .Y => -(brVVCoord G p₂ p₁ e')
  | .Y, .My, .X, .Mx => brVVCoord G q₁ q₂ e'
  | .My, .Y, .X, .Mx => -(brVVCoord G p₁ q₂ e')
  | .Y, .My, .Mx, .X => -(brVVCoord G q₁ p₂ e')
  | .My, .Y, .Mx, .X => brVVCoord G p₁ p₂ e'
  | .X, .T, .Y, .T  => (1 + 1) * brVVCoord G q₁ q₂ e'
  | .X, .T, .T, .Y  => -((1 + 1) * brVVCoord G q₁ p₂ e')
  | .T, .X, .Y, .T  => -((1 + 1) * brVVCoord G p₁ q₂ e')
  | .T, .X, .T, .Y  => (1 + 1) * brVVCoord G p₁ p₂ e'
  | .Y, .T, .X, .T  => -((1 + 1) * brVVCoord G q₂ q₁ e')
  | .Y, .T, .T, .X  => (1 + 1) * brVVCoord G p₂ q₁ e'
  | .T, .Y, .X, .T  => (1 + 1) * brVVCoord G q₂ p₁ e'
  | .T, .Y, .T, .X  => -((1 + 1) * brVVCoord G p₂ p₁ e')
  | _, _, _, _      => 0

theorem hbEtaRaw_self (G : SimpleGraph n) (x y p q : Fin n) (e' : G.Edge) :
    hbEtaRaw (K := K) G x y p q p q e' = 0 := by
  unfold hbEtaRaw
  cases hbPart G x y p <;> cases hbPart G x y q <;> rfl

theorem hbEtaRaw_antisymm (G : SimpleGraph n) (x y p₁ q₁ p₂ q₂ : Fin n) (e' : G.Edge) :
    hbEtaRaw (K := K) G x y p₂ q₂ p₁ q₁ e' = -(hbEtaRaw (K := K) G x y p₁ q₁ p₂ q₂ e') := by
  unfold hbEtaRaw
  cases hbPart G x y p₁ <;> cases hbPart G x y q₁ <;>
    cases hbPart G x y p₂ <;> cases hbPart G x y q₂ <;>
    first | rfl | exact CommField.neg_zero.symm | exact (CommField.neg_neg _).symm

theorem hbEtaRaw_swap_left (G : SimpleGraph n) (x y p₁ q₁ p₂ q₂ : Fin n) (e' : G.Edge) :
    hbEtaRaw (K := K) G x y q₁ p₁ p₂ q₂ e' = -(hbEtaRaw (K := K) G x y p₁ q₁ p₂ q₂ e') := by
  unfold hbEtaRaw
  cases hbPart G x y p₁ <;> cases hbPart G x y q₁ <;>
    cases hbPart G x y p₂ <;> cases hbPart G x y q₂ <;>
    first | rfl | exact CommField.neg_zero.symm | exact (CommField.neg_neg _).symm

theorem hbEtaRaw_swap_right (G : SimpleGraph n) (x y p₁ q₁ p₂ q₂ : Fin n) (e' : G.Edge) :
    hbEtaRaw (K := K) G x y p₁ q₁ q₂ p₂ e' = -(hbEtaRaw (K := K) G x y p₁ q₁ p₂ q₂ e') := by
  rw [hbEtaRaw_antisymm, hbEtaRaw_swap_left, hbEtaRaw_antisymm, CommField.neg_neg]

/-- Closed-form evaluation of `finSum (fun w => hbGammaRaw x y p q z w * f w)`. -/
theorem hbGammaRaw_finSum (G : SimpleGraph n) (x y p q z : Fin n) (f : Fin n → K) :
    finSum (fun w => hbGammaRaw (K := K) G x y p q z w * f w) =
    match hbPart G x y p, hbPart G x y q with
    | .X, .Y  => hbDiag (hbPart G x y z) * f z
    | .Y, .X  => -(hbDiag (hbPart G x y z) * f z)
    | .X, .Mx => if z = y then -(f q) else 0
    | .Mx, .X => if z = y then f p else 0
    | .Y, .My => if z = x then -(f q) else 0
    | .My, .Y => if z = x then f p else 0
    | .X, .T  => if z = y then -((1 + 1) * f q) else 0
    | .T, .X  => if z = y then (1 + 1) * f p else 0
    | .Y, .T  => if z = x then -((1 + 1) * f q) else 0
    | .T, .Y  => if z = x then (1 + 1) * f p else 0
    | _, _    => 0 := by
  have h1 : ∀ (u : Fin n) (c : K),
      finSum (fun w => (if w = u then c else 0) * f w) = c * f u := by
    intro u c
    refine Eq.trans ?_ (finSum_ite_eq u (c * f u))
    apply finSum_congr; intro w
    by_cases hw : w = u <;> simp [hw, CommField.zero_mul]
  have h2 : ∀ (cond : Prop) [Decidable cond] (u : Fin n) (c : K),
      finSum (fun w => (if cond ∧ w = u then c else 0) * f w) = if cond then c * f u else 0 := by
    intro cond _ u c
    by_cases hc : cond
    · simp only [hc, true_and, ite_true]; exact h1 u c
    · simp only [hc, false_and, ite_false, CommField.zero_mul, finSum_zero]
  unfold hbGammaRaw
  cases hbPart G x y p <;> cases hbPart G x y q
  all_goals first
    | (simp [CommField.zero_mul, finSum_zero]; done)
    | exact h1 z _
    | (rw [finSum_congr (fun w => CommField.neg_mul _ _), finSum_neg, h1 z _]; done)
    | (rw [h2]; try simp only [CommField.one_mul, CommField.neg_mul]; done)

/-- House-bridge `sl_2` weight-(-2) cochain, valid over EVERY commutative field `K`. -/
def houseBridgeCochain (G : SimpleGraph n) {x y : Fin n} (_hHB : IsHouseBridge G x y) :
    WeightNegTwoCochain K G where
  gamma z e w := hbGammaRaw (K := K) G x y e.val.1 e.val.2 z w
  eta e₁ e₂ e' := hbEtaRaw (K := K) G x y e₁.val.1 e₁.val.2 e₂.val.1 e₂.val.2 e'
  eta_self e e' := hbEtaRaw_self G x y e.val.1 e.val.2 e'
  eta_antisymm e₁ e₂ e' := hbEtaRaw_antisymm G x y e₁.val.1 e₁.val.2 e₂.val.1 e₂.val.2 e'

theorem houseBridge_signedGamma (G : SimpleGraph n) {x y : Fin n} (hHB : IsHouseBridge G x y)
    (z a b w : Fin n) :
    signedGamma (houseBridgeCochain (K := K) G hHB) z a b w = hbGammaRaw G x y a b z w := by
  by_cases h1 : a.val < b.val ∧ G.adj a b = true
  · unfold signedGamma; rw [dite_true_eq h1]; rfl
  · by_cases h2 : b.val < a.val ∧ G.adj b a = true
    · unfold signedGamma; rw [dite_false_eq h1, dite_true_eq h2]
      change -(hbGammaRaw G x y b a z w) = hbGammaRaw G x y a b z w
      rw [hbGammaRaw_antisymm, CommField.neg_neg]
    · unfold signedGamma; rw [dite_false_eq h1, dite_false_eq h2]
      have hno : G.adj a b = false := by
        cases had : G.adj a b
        · rfl
        · exfalso
          by_cases hab : a = b
          · subst hab; rw [G.loopless] at had; cases had
          · rcases Nat.lt_or_gt_of_ne (fun h => hab (Fin.ext h)) with hlt | hgt
            · exact h1 ⟨hlt, had⟩
            · exact h2 ⟨hgt, G.symm a b ▸ had⟩
      exact (hbGammaRaw_nonedge G hHB hno z w).symm

/-- Helper for `eq_vve`: `hbEtaRaw` matches the derivation formula `[v_a, D_{[v_p, v_q]}(v_b)] - [v_b, D_{[v_p, v_q]}(v_a)]`
    for ALL vertices `a, b, p, q`. Uses antisymmetry in `(p, q)` to check only 5 canonical `(p, q)` cases! -/
private theorem hbEtaRaw_eq_deriv (G : SimpleGraph n) {x y : Fin n} (hHB : IsHouseBridge G x y)
    (a b p q : Fin n) (e' : G.Edge) :
    hbEtaRaw (K := K) G x y a b p q e' =
    finSum (fun w => hbGammaRaw (K := K) G x y p q b w * brVVCoord G a w e') -
    finSum (fun w => hbGammaRaw (K := K) G x y p q a w * brVVCoord G b w e') := by
  have hbr0 : ∀ u v : Fin n, G.adj u v = false → brVVCoord (K := K) G u v e' = 0 := by
    intro u v hno
    unfold brVVCoord
    have h1 : ¬ (e'.val.1 = u ∧ e'.val.2 = v) := fun ⟨p1, p2⟩ => by
      have := e'.property.2; rw [p1, p2, hno] at this; cases this
    have h2 : ¬ (e'.val.2 = u ∧ e'.val.1 = v) := fun ⟨p1, p2⟩ => by
      have := e'.property.2; rw [p1, p2, G.symm v u, hno] at this; cases this
    rw [ite_false_eq h1, ite_false_eq h2, CommField.sub_self]
  have hbr_self : ∀ u : Fin n, brVVCoord (K := K) G u u e' = 0 := fun u => hbr0 u u (G.loopless u)
  have hbr_x_My : ∀ u, hbPart G x y u = .My → brVVCoord (K := K) G x u e' = 0 := fun u hu =>
    hbr0 x u (G.symm u x ▸ (hHB.adj_of_My hu).2)
  have hbr_y_Mx : ∀ u, hbPart G x y u = .Mx → brVVCoord (K := K) G y u e' = 0 := fun u hu =>
    hbr0 y u (G.symm u y ▸ (hHB.adj_of_Mx hu).2)
  have hbr_My_My : ∀ u v, hbPart G x y u = .My → hbPart G x y v = .My → brVVCoord (K := K) G u v e' = 0 :=
    fun u v hu hv => hbr0 u v (hHB.my_indep u v hu hv)
  have hbr_Mx_Mx : ∀ u v, hbPart G x y u = .Mx → hbPart G x y v = .Mx → brVVCoord (K := K) G u v e' = 0 :=
    fun u v hu hv => hbr0 u v (hHB.mx_indep u v hu hv)
  have hbr_T_My : ∀ t u, hbPart G x y t = .T → hbPart G x y u = .My → brVVCoord (K := K) G t u e' = 0 := by
    intro t u ht hu; apply hbr0; cases h : G.adj t u
    · rfl
    · exact absurd hu (hHB.t_closed t u ht h).1
  have hbr_T_Mx : ∀ t u, hbPart G x y t = .T → hbPart G x y u = .Mx → brVVCoord (K := K) G t u e' = 0 := by
    intro t u ht hu; apply hbr0; cases h : G.adj t u
    · rfl
    · exact absurd hu (hHB.t_closed t u ht h).2
  have hne_xy : x ≠ y := hHB.ne_xy
  have hne_yx : y ≠ x := Ne.symm hne_xy
  have hne_x : ∀ u, hbPart G x y u ≠ .X → u ≠ x := fun u h heq => h (heq ▸ hHB.hbPart_x)
  have hne_y : ∀ u, hbPart G x y u ≠ .Y → u ≠ y := fun u h heq => h (heq ▸ hHB.hbPart_y)
  -- Helper: proving the identity for (p, q) immediately proves it for (q, p)
  have hflip : ∀ u v : Fin n,
      (hbEtaRaw (K := K) G x y a b u v e' =
       finSum (fun w => hbGammaRaw (K := K) G x y u v b w * brVVCoord G a w e') -
       finSum (fun w => hbGammaRaw (K := K) G x y u v a w * brVVCoord G b w e')) →
      (hbEtaRaw (K := K) G x y a b v u e' =
       finSum (fun w => hbGammaRaw (K := K) G x y v u b w * brVVCoord G a w e') -
       finSum (fun w => hbGammaRaw (K := K) G x y v u a w * brVVCoord G b w e')) := by
    intro u v h
    rw [hbEtaRaw_swap_right, h]
    have hs1 : finSum (fun w => hbGammaRaw (K := K) G x y v u b w * brVVCoord G a w e') =
        -(finSum (fun w => hbGammaRaw (K := K) G x y u v b w * brVVCoord G a w e')) := by
      rw [← finSum_neg]; apply finSum_congr; intro w; rw [hbGammaRaw_antisymm, CommField.neg_mul]
    have hs2 : finSum (fun w => hbGammaRaw (K := K) G x y v u a w * brVVCoord G b w e') =
        -(finSum (fun w => hbGammaRaw (K := K) G x y u v a w * brVVCoord G b w e')) := by
      rw [← finSum_neg]; apply finSum_congr; intro w; rw [hbGammaRaw_antisymm, CommField.neg_mul]
    rw [hs1, hs2, CommField.sub_eq_add_neg, CommField.sub_eq_add_neg, CommField.neg_add]
  -- Case 1: (p, q) = (X, Y)
  have hXY : ∀ u v : Fin n, hbPart G x y u = .X → hbPart G x y v = .Y →
      hbEtaRaw (K := K) G x y a b u v e' =
      finSum (fun w => hbGammaRaw (K := K) G x y u v b w * brVVCoord G a w e') -
      finSum (fun w => hbGammaRaw (K := K) G x y u v a w * brVVCoord G b w e') := by
    intro u v hu hv
    rw [hbGammaRaw_finSum, hbGammaRaw_finSum]
    unfold hbEtaRaw
    simp only [hu, hv]
    have h2m1 : ∀ c : K, (1 + 1) * c - c = c := fun c => by
      rw [CommField.right_distrib, CommField.one_mul, CommField.sub_eq_add_neg,
          CommField.add_assoc, CommField.add_neg_cancel, CommField.add_zero]
    have hneg2p1 : ∀ c : K, -((1 + 1) * c) + c = -c := fun c => by
      rw [CommField.right_distrib, CommField.one_mul, CommField.neg_add,
          CommField.add_assoc, CommField.neg_add_cancel, CommField.add_zero]
    have h1m2 : ∀ c : K, c - (1 + 1) * c = -c := fun c => by
      rw [CommField.right_distrib, CommField.one_mul, CommField.sub_eq_add_neg, CommField.neg_add,
          ← CommField.add_assoc, CommField.add_neg_cancel, CommField.zero_add]
    have hm1p2 : ∀ c : K, -c + (1 + 1) * c = c := fun c => by
      rw [CommField.right_distrib, CommField.one_mul, ← CommField.add_assoc,
          CommField.neg_add_cancel, CommField.zero_add]
    have hsub_neg : ∀ r s : K, r - -s = r + s := fun r s => by
      rw [CommField.sub_eq_add_neg, CommField.neg_neg]
    rw [brVVCoord_antisymm a b e']
    cases ha : hbPart G x y a <;> cases hb : hbPart G x y b
    all_goals simp only [hbDiag, CommField.zero_mul, CommField.one_mul,
                         CommField.mul_neg, CommField.neg_mul,
                         CommField.sub_zero, CommField.zero_sub, CommField.sub_self,
                         CommField.zero_add,
                         hsub_neg, CommField.neg_neg, CommField.neg_zero,
                         h2m1, hneg2p1, h1m2, hm1p2]
    all_goals first
      | rfl
      | (rw [hHB.eq_x_of_X ha, hHB.eq_x_of_X hb, hbr_self]; try simp [CommField.mul_zero, CommField.add_zero]; done)
      | (rw [hHB.eq_y_of_Y ha, hHB.eq_y_of_Y hb, hbr_self]; try simp [CommField.mul_zero, CommField.neg_zero, CommField.sub_self]; done)
      | (rw [hHB.eq_x_of_X ha, hbr_x_My b hb]; try simp [CommField.mul_zero, CommField.add_zero]; done)
      | (rw [hHB.eq_x_of_X hb, brVVCoord_antisymm x a e', hbr_x_My a ha]; try simp [CommField.mul_zero, CommField.neg_zero, CommField.add_zero]; done)
      | (rw [hHB.eq_y_of_Y ha, hbr_y_Mx b hb]; try simp [CommField.mul_zero, CommField.neg_zero, CommField.sub_self]; done)
      | (rw [hHB.eq_y_of_Y hb, brVVCoord_antisymm y a e', hbr_y_Mx a ha]; try simp [CommField.mul_zero, CommField.neg_zero, CommField.sub_self]; done)
      | (rw [hbr_T_My a b ha hb]; try simp [CommField.neg_zero]; done)
      | (rw [brVVCoord_antisymm b a e', hbr_T_My b a hb ha]; try simp [CommField.neg_zero]; done)
      | (rw [hbr_T_Mx a b ha hb]; try simp [CommField.neg_zero]; done)
      | (rw [brVVCoord_antisymm b a e', hbr_T_Mx b a hb ha]; try simp [CommField.neg_zero]; done)
      | (rw [hbr_My_My a b ha hb]; try simp [CommField.add_zero]; done)
      | (rw [hbr_Mx_Mx a b ha hb]; try simp [CommField.neg_zero, CommField.sub_self]; done)
      | (rw [brVVCoord_antisymm a b e', CommField.mul_neg]; try rw [CommField.neg_neg]; done)
      | (rw [brVVCoord_antisymm a b e']; try rw [CommField.neg_neg]; done)
  -- Case 2: (p, q) = (X, Mx)
  have hXMx : ∀ u v : Fin n, hbPart G x y u = .X → hbPart G x y v = .Mx →
      hbEtaRaw (K := K) G x y a b u v e' =
      finSum (fun w => hbGammaRaw (K := K) G x y u v b w * brVVCoord G a w e') -
      finSum (fun w => hbGammaRaw (K := K) G x y u v a w * brVVCoord G b w e') := by
    intro u v hu hv
    have hu_eq : u = x := hHB.eq_x_of_X hu
    rw [hbGammaRaw_finSum, hbGammaRaw_finSum]
    unfold hbEtaRaw; simp only [hu, hv]; rw [hu_eq]
    cases ha : hbPart G x y a <;> cases hb : hbPart G x y b
    all_goals
      try (have := hHB.eq_x_of_X ha; rw [this])
      try (have := hHB.eq_y_of_Y ha; rw [this])
      try (have := hHB.eq_x_of_X hb; rw [this])
      try (have := hHB.eq_y_of_Y hb; rw [this])
    all_goals
      try (have := hne_y a (by rw [ha]; decide); simp only [this, ite_false])
      try (have := hne_y b (by rw [hb]; decide); simp only [this, ite_false])
    all_goals try simp only [hne_xy, ite_true, ite_false, CommField.sub_zero, CommField.zero_sub,
                             CommField.sub_self, CommField.neg_neg]
    all_goals first
      | rfl
      | (rw [hbr_y_Mx v hv, CommField.neg_zero]; done)
      | (rw [brVVCoord_antisymm v a e', CommField.neg_neg]; done)
      | (rw [brVVCoord_antisymm v b e']; done)
      | (rw [hbr_T_Mx a v ha hv, CommField.neg_zero]; done)
      | (rw [hbr_T_Mx b v hb hv]; done)
      | (rw [hbr_Mx_Mx a v ha hv, CommField.neg_zero]; done)
      | (rw [hbr_Mx_Mx b v hb hv]; done)
  -- Case 3: (p, q) = (Y, My)
  have hYMy : ∀ u v : Fin n, hbPart G x y u = .Y → hbPart G x y v = .My →
      hbEtaRaw (K := K) G x y a b u v e' =
      finSum (fun w => hbGammaRaw (K := K) G x y u v b w * brVVCoord G a w e') -
      finSum (fun w => hbGammaRaw (K := K) G x y u v a w * brVVCoord G b w e') := by
    intro u v hu hv
    have hu_eq : u = y := hHB.eq_y_of_Y hu
    rw [hbGammaRaw_finSum, hbGammaRaw_finSum]
    unfold hbEtaRaw; simp only [hu, hv]; rw [hu_eq]
    cases ha : hbPart G x y a <;> cases hb : hbPart G x y b
    all_goals
      try (have := hHB.eq_x_of_X ha; rw [this])
      try (have := hHB.eq_y_of_Y ha; rw [this])
      try (have := hHB.eq_x_of_X hb; rw [this])
      try (have := hHB.eq_y_of_Y hb; rw [this])
    all_goals
      try (have := hne_x a (by rw [ha]; decide); simp only [this, ite_false])
      try (have := hne_x b (by rw [hb]; decide); simp only [this, ite_false])
    all_goals try simp only [hne_yx, ite_true, ite_false, CommField.sub_zero, CommField.zero_sub,
                             CommField.sub_self, CommField.neg_neg]
    all_goals first
      | rfl
      | (rw [hbr_x_My v hv, CommField.neg_zero]; done)
      | (rw [brVVCoord_antisymm v a e', CommField.neg_neg]; done)
      | (rw [brVVCoord_antisymm v b e']; done)
      | (rw [hbr_T_My a v ha hv, CommField.neg_zero]; done)
      | (rw [hbr_T_My b v hb hv]; done)
      | (rw [hbr_My_My a v ha hv, CommField.neg_zero]; done)
      | (rw [hbr_My_My b v hb hv]; done)
  -- Case 4: (p, q) = (X, T)
  have hXT : ∀ u v : Fin n, hbPart G x y u = .X → hbPart G x y v = .T →
      hbEtaRaw (K := K) G x y a b u v e' =
      finSum (fun w => hbGammaRaw (K := K) G x y u v b w * brVVCoord G a w e') -
      finSum (fun w => hbGammaRaw (K := K) G x y u v a w * brVVCoord G b w e') := by
    intro u v hu hv
    have hu_eq : u = x := hHB.eq_x_of_X hu
    rw [hbGammaRaw_finSum, hbGammaRaw_finSum]
    unfold hbEtaRaw; simp only [hu, hv]; rw [hu_eq]
    cases ha : hbPart G x y a <;> cases hb : hbPart G x y b
    all_goals
      try (have := hHB.eq_x_of_X ha; rw [this])
      try (have := hHB.eq_y_of_Y ha; rw [this])
      try (have := hHB.eq_x_of_X hb; rw [this])
      try (have := hHB.eq_y_of_Y hb; rw [this])
    all_goals
      try (have := hne_y a (by rw [ha]; decide); simp only [this, ite_false])
      try (have := hne_y b (by rw [hb]; decide); simp only [this, ite_false])
    all_goals try simp only [hne_xy, ite_true, ite_false, CommField.sub_zero, CommField.zero_sub,
                             CommField.sub_self, CommField.neg_neg]
    all_goals
      try rw [brVVCoord_antisymm v a e']
      try rw [brVVCoord_antisymm v b e']
      try rw [hbr_T_My v a hv ha]
      try rw [hbr_T_My v b hv hb]
      try rw [hbr_T_Mx v a hv ha]
      try rw [hbr_T_Mx v b hv hb]
      try simp only [CommField.mul_neg, CommField.neg_neg, CommField.mul_zero, CommField.neg_zero]
  -- Case 5: (p, q) = (Y, T)
  have hYT : ∀ u v : Fin n, hbPart G x y u = .Y → hbPart G x y v = .T →
      hbEtaRaw (K := K) G x y a b u v e' =
      finSum (fun w => hbGammaRaw (K := K) G x y u v b w * brVVCoord G a w e') -
      finSum (fun w => hbGammaRaw (K := K) G x y u v a w * brVVCoord G b w e') := by
    intro u v hu hv
    have hu_eq : u = y := hHB.eq_y_of_Y hu
    rw [hbGammaRaw_finSum, hbGammaRaw_finSum]
    unfold hbEtaRaw; simp only [hu, hv]; rw [hu_eq]
    cases ha : hbPart G x y a <;> cases hb : hbPart G x y b
    all_goals
      try (have := hHB.eq_x_of_X ha; rw [this])
      try (have := hHB.eq_y_of_Y ha; rw [this])
      try (have := hHB.eq_x_of_X hb; rw [this])
      try (have := hHB.eq_y_of_Y hb; rw [this])
    all_goals
      try (have := hne_x a (by rw [ha]; decide); simp only [this, ite_false])
      try (have := hne_x b (by rw [hb]; decide); simp only [this, ite_false])
    all_goals try simp only [hne_yx, ite_true, ite_false, CommField.sub_zero, CommField.zero_sub,
                             CommField.sub_self, CommField.neg_neg]
    all_goals
      try rw [brVVCoord_antisymm v a e']
      try rw [brVVCoord_antisymm v b e']
      try rw [hbr_T_My v a hv ha]
      try rw [hbr_T_My v b hv hb]
      try rw [hbr_T_Mx v a hv ha]
      try rw [hbr_T_Mx v b hv hb]
      try simp only [CommField.mul_zero, CommField.neg_zero]
  -- Dispatch all 25 `(hbPart p, hbPart q)` cases in one step!
  cases hp : hbPart G x y p <;> cases hq : hbPart G x y q
  · rw [hbGammaRaw_finSum, hbGammaRaw_finSum]; unfold hbEtaRaw; simp [hp, hq, CommField.sub_self]
  · exact hXY p q hp hq
  · exact hXT p q hp hq
  · rw [hbGammaRaw_finSum, hbGammaRaw_finSum]; unfold hbEtaRaw; simp [hp, hq, CommField.sub_self]
  · exact hXMx p q hp hq
  · exact hflip q p (hXY q p hq hp)
  · rw [hbGammaRaw_finSum, hbGammaRaw_finSum]; unfold hbEtaRaw; simp [hp, hq, CommField.sub_self]
  · exact hYT p q hp hq
  · exact hYMy p q hp hq
  · rw [hbGammaRaw_finSum, hbGammaRaw_finSum]; unfold hbEtaRaw; simp [hp, hq, CommField.sub_self]
  · exact hflip q p (hXT q p hq hp)
  · exact hflip q p (hYT q p hq hp)
  · rw [hbGammaRaw_finSum, hbGammaRaw_finSum]; unfold hbEtaRaw; simp [hp, hq, CommField.sub_self]
  · rw [hbGammaRaw_finSum, hbGammaRaw_finSum]; unfold hbEtaRaw; simp [hp, hq, CommField.sub_self]
  · rw [hbGammaRaw_finSum, hbGammaRaw_finSum]; unfold hbEtaRaw; simp [hp, hq, CommField.sub_self]
  · rw [hbGammaRaw_finSum, hbGammaRaw_finSum]; unfold hbEtaRaw; simp [hp, hq, CommField.sub_self]
  · exact hflip q p (hYMy q p hq hp)
  · rw [hbGammaRaw_finSum, hbGammaRaw_finSum]; unfold hbEtaRaw; simp [hp, hq, CommField.sub_self]
  · rw [hbGammaRaw_finSum, hbGammaRaw_finSum]; unfold hbEtaRaw; simp [hp, hq, CommField.sub_self]
  · rw [hbGammaRaw_finSum, hbGammaRaw_finSum]; unfold hbEtaRaw; simp [hp, hq, CommField.sub_self]
  · exact hflip q p (hXMx q p hq hp)
  · rw [hbGammaRaw_finSum, hbGammaRaw_finSum]; unfold hbEtaRaw; simp [hp, hq, CommField.sub_self]
  · rw [hbGammaRaw_finSum, hbGammaRaw_finSum]; unfold hbEtaRaw; simp [hp, hq, CommField.sub_self]
  · rw [hbGammaRaw_finSum, hbGammaRaw_finSum]; unfold hbEtaRaw; simp [hp, hq, CommField.sub_self]
  · rw [hbGammaRaw_finSum, hbGammaRaw_finSum]; unfold hbEtaRaw; simp [hp, hq, CommField.sub_self]

theorem houseBridgeCochain_isCocycle (G : SimpleGraph n) {x y : Fin n} (hHB : IsHouseBridge G x y) :
    IsWeightNegTwoCocycle G (houseBridgeCochain (K := K) G hHB) := by
  constructor
  · intro a b c w
    rw [houseBridge_signedGamma G hHB c a b w,
        houseBridge_signedGamma G hHB a b c w,
        houseBridge_signedGamma G hHB b c a w]
    have hne_xy : x ≠ y := hHB.ne_xy
    have hne_yx : y ≠ x := Ne.symm hne_xy
    have hne_x : ∀ u, hbPart G x y u ≠ .X → u ≠ x := fun u h heq => h (heq ▸ hHB.hbPart_x)
    have hne_y : ∀ u, hbPart G x y u ≠ .Y → u ≠ y := fun u h heq => h (heq ▸ hHB.hbPart_y)
    have hcancel : ∀ (P : Prop) [Decidable P] (v : K), (if P then v else 0) + (if P then -v else 0) = 0 := by
      intro P _ v; by_cases hP : P <;> simp [hP, CommField.add_zero, CommField.add_neg_cancel]
    have hcancel' : ∀ (P : Prop) [Decidable P] (v : K), (if P then -v else 0) + (if P then v else 0) = 0 := by
      intro P _ v; by_cases hP : P <;> simp [hP, CommField.add_zero, CommField.neg_add_cancel]
    have hcancel2 : ∀ (P : Prop) [Decidable P] (v : K), -(if P then v else 0) + (if P then v else 0) = 0 := fun P _ v =>
      CommField.neg_add_cancel _
    have hcancel2' : ∀ (P : Prop) [Decidable P] (v : K), (if P then v else 0) + -(if P then v else 0) = 0 := fun P _ v =>
      CommField.add_neg_cancel _
    unfold hbGammaRaw
    cases ha : hbPart G x y a <;> cases hb : hbPart G x y b <;> cases hc : hbPart G x y c
    all_goals
      try (have := hHB.eq_x_of_X ha; subst this)
      try (have := hHB.eq_y_of_Y ha; subst this)
      try (have := hHB.eq_x_of_X hb; subst this)
      try (have := hHB.eq_y_of_Y hb; subst this)
      try (have := hHB.eq_x_of_X hc; subst this)
      try (have := hHB.eq_y_of_Y hc; subst this)
    all_goals
      try (have := hne_x a (by rw [ha]; decide); simp only [this, false_and, ite_false])
      try (have := hne_y a (by rw [ha]; decide); simp only [this, false_and, ite_false])
      try (have := hne_x b (by rw [hb]; decide); simp only [this, false_and, ite_false])
      try (have := hne_y b (by rw [hb]; decide); simp only [this, false_and, ite_false])
      try (have := hne_x c (by rw [hc]; decide); simp only [this, false_and, ite_false])
      try (have := hne_y c (by rw [hc]; decide); simp only [this, false_and, ite_false])
    all_goals
      try simp only [hbDiag, ite_self, true_and,
                     CommField.add_zero, CommField.zero_add, CommField.neg_zero]
    all_goals first
      | rfl
      | exact hcancel _ _ | exact hcancel' _ _ | exact hcancel2 _ _ | exact hcancel2' _ _
  · intro a b e e'
    rw [brVGamma_eq_finSum, brVGamma_eq_finSum]
    change signedEta (houseBridgeCochain (K := K) G hHB) a b e e' =
      finSum (fun w => hbGammaRaw G x y e.val.1 e.val.2 b w * brVVCoord G a w e') -
      finSum (fun w => hbGammaRaw G x y e.val.1 e.val.2 a w * brVVCoord G b w e')
    rw [← hbEtaRaw_eq_deriv G hHB a b e.val.1 e.val.2 e']
    by_cases h1 : a.val < b.val ∧ G.adj a b = true
    · unfold signedEta; rw [dite_true_eq h1]; rfl
    · by_cases h2 : b.val < a.val ∧ G.adj b a = true
      · unfold signedEta; rw [dite_false_eq h1, dite_true_eq h2]
        change -(hbEtaRaw G x y b a e.val.1 e.val.2 e') = hbEtaRaw G x y a b e.val.1 e.val.2 e'
        rw [hbEtaRaw_swap_left, CommField.neg_neg]
      · unfold signedEta; rw [dite_false_eq h1, dite_false_eq h2]
        have hno : G.adj a b = false := by
          cases had : G.adj a b
          · rfl
          · exfalso
            by_cases hab : a = b
            · subst hab; rw [G.loopless] at had; cases had
            · rcases Nat.lt_or_gt_of_ne (fun h => hab (Fin.ext h)) with hlt | hgt
              · exact h1 ⟨hlt, had⟩
              · exact h2 ⟨hgt, G.symm a b ▸ had⟩
        symm; unfold hbEtaRaw
        cases ha : hbPart G x y a <;> cases hb : hbPart G x y b <;>
          cases he1 : hbPart G x y e.val.1 <;> cases he2 : hbPart G x y e.val.2 <;>
          try rfl
        all_goals exfalso
        all_goals first
          | (rw [hHB.eq_x_of_X ha, hHB.eq_y_of_Y hb, hHB.hadj] at hno; cases hno)
          | (rw [hHB.eq_y_of_Y ha, hHB.eq_x_of_X hb, G.symm y x, hHB.hadj] at hno; cases hno)
          | (rw [hHB.eq_x_of_X ha, G.symm x b, (hHB.adj_of_Mx hb).1] at hno; cases hno)
          | (rw [hHB.eq_x_of_X hb, (hHB.adj_of_Mx ha).1] at hno; cases hno)
          | (rw [hHB.eq_y_of_Y ha, G.symm y b, (hHB.adj_of_My hb).1] at hno; cases hno)
          | (rw [hHB.eq_y_of_Y hb, (hHB.adj_of_My ha).1] at hno; cases hno)
          | (rw [hHB.eq_x_of_X ha, G.symm x b, (hHB.adj_of_T hb).1] at hno; cases hno)
          | (rw [hHB.eq_x_of_X hb, (hHB.adj_of_T ha).1] at hno; cases hno)
          | (rw [hHB.eq_y_of_Y ha, G.symm y b, (hHB.adj_of_T hb).2] at hno; cases hno)
          | (rw [hHB.eq_y_of_Y hb, (hHB.adj_of_T ha).2] at hno; cases hno)

theorem houseBridgeCochain_sqZero (G : SimpleGraph n) {x y : Fin n} (hHB : IsHouseBridge G x y) :
    SqNegTwoZero G (houseBridgeCochain (K := K) G hHB) := by
  apply step1_vRep_reduction _ (houseBridgeCochain_isCocycle G hHB)
  intro a w e₁ e₂
  have hedge : ∀ p q : Fin n,
      edgeSum G (fun em => brVVCoord (K := K) G p q em * (houseBridgeCochain G hHB).gamma a em w) =
      hbGammaRaw G x y p q a w := by
    intro p q
    rw [edgeSum_brVVCoord_mul]
    exact houseBridge_signedGamma G hHB a p q w
  -- Prove the Sq_VEE equation for arbitrary pairs (p₁, q₁), (p₂, q₂)
  suffices hgen : ∀ p₁ q₁ p₂ q₂ : Fin n,
      finSum (fun u => hbGammaRaw (K := K) G x y p₁ q₁ a u * hbGammaRaw G x y p₂ q₂ u w) -
      finSum (fun u => hbGammaRaw (K := K) G x y p₂ q₂ a u * hbGammaRaw G x y p₁ q₁ u w) -
      edgeSum G (fun em => hbEtaRaw (K := K) G x y p₁ q₁ p₂ q₂ em * (houseBridgeCochain G hHB).gamma a em w) = 0 by
    exact hgen e₁.val.1 e₁.val.2 e₂.val.1 e₂.val.2
  have hflipL : ∀ p₁ q₁ p₂ q₂ : Fin n,
      (finSum (fun u => hbGammaRaw (K := K) G x y p₁ q₁ a u * hbGammaRaw G x y p₂ q₂ u w) -
       finSum (fun u => hbGammaRaw (K := K) G x y p₂ q₂ a u * hbGammaRaw G x y p₁ q₁ u w) -
       edgeSum G (fun em => hbEtaRaw (K := K) G x y p₁ q₁ p₂ q₂ em * (houseBridgeCochain G hHB).gamma a em w) = 0) →
      (finSum (fun u => hbGammaRaw (K := K) G x y q₁ p₁ a u * hbGammaRaw G x y p₂ q₂ u w) -
       finSum (fun u => hbGammaRaw (K := K) G x y p₂ q₂ a u * hbGammaRaw G x y q₁ p₁ u w) -
       edgeSum G (fun em => hbEtaRaw (K := K) G x y q₁ p₁ p₂ q₂ em * (houseBridgeCochain G hHB).gamma a em w) = 0) := by
    intro p₁ q₁ p₂ q₂ h
    have s1 : finSum (fun u => hbGammaRaw (K := K) G x y q₁ p₁ a u * hbGammaRaw G x y p₂ q₂ u w) =
        -(finSum (fun u => hbGammaRaw (K := K) G x y p₁ q₁ a u * hbGammaRaw G x y p₂ q₂ u w)) := by
      rw [← finSum_neg]; apply finSum_congr; intro u; rw [hbGammaRaw_antisymm, CommField.neg_mul]
    have s2 : finSum (fun u => hbGammaRaw (K := K) G x y p₂ q₂ a u * hbGammaRaw G x y q₁ p₁ u w) =
        -(finSum (fun u => hbGammaRaw (K := K) G x y p₂ q₂ a u * hbGammaRaw G x y p₁ q₁ u w)) := by
      rw [← finSum_neg]; apply finSum_congr; intro u; rw [hbGammaRaw_antisymm G x y p₁ q₁ u w, CommField.mul_neg]
    have s3 : edgeSum G (fun em => hbEtaRaw (K := K) G x y q₁ p₁ p₂ q₂ em * (houseBridgeCochain G hHB).gamma a em w) =
        -(edgeSum G (fun em => hbEtaRaw (K := K) G x y p₁ q₁ p₂ q₂ em * (houseBridgeCochain G hHB).gamma a em w)) := by
      rw [← edgeSum_neg]; apply edgeSum_congr; intro em; rw [hbEtaRaw_swap_left, CommField.neg_mul]
    rw [s1, s2, s3]
    have := congrArg (- ·) h
    simpa only [CommField.neg_zero, CommField.sub_eq_add_neg, CommField.neg_add, CommField.neg_neg] using this
  have hflipR : ∀ p₁ q₁ p₂ q₂ : Fin n,
      (finSum (fun u => hbGammaRaw (K := K) G x y p₁ q₁ a u * hbGammaRaw G x y p₂ q₂ u w) -
       finSum (fun u => hbGammaRaw (K := K) G x y p₂ q₂ a u * hbGammaRaw G x y p₁ q₁ u w) -
       edgeSum G (fun em => hbEtaRaw (K := K) G x y p₁ q₁ p₂ q₂ em * (houseBridgeCochain G hHB).gamma a em w) = 0) →
      (finSum (fun u => hbGammaRaw (K := K) G x y p₁ q₁ a u * hbGammaRaw G x y q₂ p₂ u w) -
       finSum (fun u => hbGammaRaw (K := K) G x y q₂ p₂ a u * hbGammaRaw G x y p₁ q₁ u w) -
       edgeSum G (fun em => hbEtaRaw (K := K) G x y p₁ q₁ q₂ p₂ em * (houseBridgeCochain G hHB).gamma a em w) = 0) := by
    intro p₁ q₁ p₂ q₂ h
    have s1 : finSum (fun u => hbGammaRaw (K := K) G x y p₁ q₁ a u * hbGammaRaw G x y q₂ p₂ u w) =
        -(finSum (fun u => hbGammaRaw (K := K) G x y p₁ q₁ a u * hbGammaRaw G x y p₂ q₂ u w)) := by
      rw [← finSum_neg]; apply finSum_congr; intro u; rw [hbGammaRaw_antisymm G x y p₂ q₂ u w, CommField.mul_neg]
    have s2 : finSum (fun u => hbGammaRaw (K := K) G x y q₂ p₂ a u * hbGammaRaw G x y p₁ q₁ u w) =
        -(finSum (fun u => hbGammaRaw (K := K) G x y p₂ q₂ a u * hbGammaRaw G x y p₁ q₁ u w)) := by
      rw [← finSum_neg]; apply finSum_congr; intro u; rw [hbGammaRaw_antisymm, CommField.neg_mul]
    have s3 : edgeSum G (fun em => hbEtaRaw (K := K) G x y p₁ q₁ q₂ p₂ em * (houseBridgeCochain G hHB).gamma a em w) =
        -(edgeSum G (fun em => hbEtaRaw (K := K) G x y p₁ q₁ p₂ q₂ em * (houseBridgeCochain G hHB).gamma a em w)) := by
      rw [← edgeSum_neg]; apply edgeSum_congr; intro em; rw [hbEtaRaw_swap_right, CommField.neg_mul]
    rw [s1, s2, s3]
    have := congrArg (- ·) h
    simpa only [CommField.neg_zero, CommField.sub_eq_add_neg, CommField.neg_add, CommField.neg_neg] using this
  have hswap : ∀ p₁ q₁ p₂ q₂ : Fin n,
      (finSum (fun u => hbGammaRaw (K := K) G x y p₁ q₁ a u * hbGammaRaw G x y p₂ q₂ u w) -
       finSum (fun u => hbGammaRaw (K := K) G x y p₂ q₂ a u * hbGammaRaw G x y p₁ q₁ u w) -
       edgeSum G (fun em => hbEtaRaw (K := K) G x y p₁ q₁ p₂ q₂ em * (houseBridgeCochain G hHB).gamma a em w) = 0) →
      (finSum (fun u => hbGammaRaw (K := K) G x y p₂ q₂ a u * hbGammaRaw G x y p₁ q₁ u w) -
       finSum (fun u => hbGammaRaw (K := K) G x y p₁ q₁ a u * hbGammaRaw G x y p₂ q₂ u w) -
       edgeSum G (fun em => hbEtaRaw (K := K) G x y p₂ q₂ p₁ q₁ em * (houseBridgeCochain G hHB).gamma a em w) = 0) := by
    intro p₁ q₁ p₂ q₂ h
    have s3 : edgeSum G (fun em => hbEtaRaw (K := K) G x y p₂ q₂ p₁ q₁ em * (houseBridgeCochain G hHB).gamma a em w) =
        -(edgeSum G (fun em => hbEtaRaw (K := K) G x y p₁ q₁ p₂ q₂ em * (houseBridgeCochain G hHB).gamma a em w)) := by
      rw [← edgeSum_neg]; apply edgeSum_congr; intro em; rw [hbEtaRaw_antisymm, CommField.neg_mul]
    rw [s3]
    have := congrArg (- ·) h
    simpa only [CommField.neg_zero, CommField.sub_eq_add_neg, CommField.neg_add, CommField.neg_neg,
                CommField.add_comm] using this
  -- Note: there are only 5 canonical active edge types:
  --   (X, Y), (X, Mx), (Y, My), (X, T), (Y, T)!
  -- First, any two non-XY active edges have D1 D2 = D2 D1 = 0 AND D_{eta(e1, e2)} = 0!
  have hne_x : ∀ u, hbPart G x y u ≠ .X → u ≠ x := fun u h heq => h (heq ▸ hHB.hbPart_x)
  have hne_y : ∀ u, hbPart G x y u ≠ .Y → u ≠ y := fun u h heq => h (heq ▸ hHB.hbPart_y)
  have h0_edge : ∀ p q : Fin n,
      (hbPart G x y p = .My ∨ hbPart G x y p = .Mx ∨ hbPart G x y p = .T) →
      (hbPart G x y q = .My ∨ hbPart G x y q = .Mx ∨ hbPart G x y q = .T) →
      hbGammaRaw (K := K) G x y p q a w = 0 := by
    intro p q hp hq; unfold hbGammaRaw
    rcases hp with h | h | h <;> rcases hq with h' | h' | h' <;> simp [h, h']
  have h_off : ∀ p₁ q₁ p₂ q₂ : Fin n,
      ((hbPart G x y p₁ = .X ∧ hbPart G x y q₁ = .Mx) ∨
       (hbPart G x y p₁ = .Y ∧ hbPart G x y q₁ = .My) ∨
       (hbPart G x y p₁ = .X ∧ hbPart G x y q₁ = .T) ∨
       (hbPart G x y p₁ = .Y ∧ hbPart G x y q₁ = .T)) →
      ((hbPart G x y p₂ = .X ∧ hbPart G x y q₂ = .Mx) ∨
       (hbPart G x y p₂ = .Y ∧ hbPart G x y q₂ = .My) ∨
       (hbPart G x y p₂ = .X ∧ hbPart G x y q₂ = .T) ∨
       (hbPart G x y p₂ = .Y ∧ hbPart G x y q₂ = .T)) →
      finSum (fun u => hbGammaRaw (K := K) G x y p₁ q₁ a u * hbGammaRaw G x y p₂ q₂ u w) -
      finSum (fun u => hbGammaRaw (K := K) G x y p₂ q₂ a u * hbGammaRaw G x y p₁ q₁ u w) -
      edgeSum G (fun em => hbEtaRaw (K := K) G x y p₁ q₁ p₂ q₂ em * (houseBridgeCochain G hHB).gamma a em w) = 0 := by
    intro p₁ q₁ p₂ q₂ h1 h2
    have hcomp0 : ∀ u₁ v₁ u₂ v₂ : Fin n,
        ((hbPart G x y u₁ = .X ∧ hbPart G x y v₁ = .Mx) ∨
         (hbPart G x y u₁ = .Y ∧ hbPart G x y v₁ = .My) ∨
         (hbPart G x y u₁ = .X ∧ hbPart G x y v₁ = .T) ∨
         (hbPart G x y u₁ = .Y ∧ hbPart G x y v₁ = .T)) →
        ((hbPart G x y u₂ = .X ∧ hbPart G x y v₂ = .Mx) ∨
         (hbPart G x y u₂ = .Y ∧ hbPart G x y v₂ = .My) ∨
         (hbPart G x y u₂ = .X ∧ hbPart G x y v₂ = .T) ∨
         (hbPart G x y u₂ = .Y ∧ hbPart G x y v₂ = .T)) →
        finSum (fun u => hbGammaRaw (K := K) G x y u₁ v₁ a u * hbGammaRaw G x y u₂ v₂ u w) = 0 := by
      intro u₁ v₁ u₂ v₂ ha hb
      rw [hbGammaRaw_finSum]
      have hv1_ne_x : v₁ ≠ x := hne_x v₁ (by rcases ha with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;> decide)
      have hv1_ne_y : v₁ ≠ y := hne_y v₁ (by rcases ha with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;> decide)
      rcases ha with ⟨hp1, hq1⟩ | ⟨hp1, hq1⟩ | ⟨hp1, hq1⟩ | ⟨hp1, hq1⟩ <;>
        rcases hb with ⟨hp2, hq2⟩ | ⟨hp2, hq2⟩ | ⟨hp2, hq2⟩ | ⟨hp2, hq2⟩ <;>
        simp [hbGammaRaw, hp1, hq1, hp2, hq2, hv1_ne_x, hv1_ne_y, CommField.mul_zero, CommField.neg_zero]
    rw [hcomp0 p₁ q₁ p₂ q₂ h1 h2, hcomp0 p₂ q₂ p₁ q₁ h2 h1, CommField.sub_self, CommField.zero_sub]
    suffices h0 : edgeSum G (fun em => hbEtaRaw (K := K) G x y p₁ q₁ p₂ q₂ em * (houseBridgeCochain G hHB).gamma a em w) = 0 by
      rw [h0, CommField.neg_zero]
    rcases h1 with ⟨hp1, hq1⟩ | ⟨hp1, hq1⟩ | ⟨hp1, hq1⟩ | ⟨hp1, hq1⟩ <;>
      rcases h2 with ⟨hp2, hq2⟩ | ⟨hp2, hq2⟩ | ⟨hp2, hq2⟩ | ⟨hp2, hq2⟩ <;>
      simp only [hbEtaRaw, hp1, hq1, hp2, hq2, CommField.zero_mul, edgeSum_zero,
                 CommField.neg_mul, edgeSum_neg, CommField.mul_assoc, edgeSum_mul_left, hedge]
    all_goals first
      | rfl
      | (rw [h0_edge q₂ q₁ (by simp [hq2]) (by simp [hq1])]; try simp [CommField.mul_zero, CommField.neg_zero]; done)
      | (rw [h0_edge q₁ q₂ (by simp [hq1]) (by simp [hq2])]; try simp [CommField.mul_zero]; done)
  -- Second, (X, Y) against the 4 off-diagonal active types (X, Mx), (Y, My), (X, T), (Y, T)!
  have h_xy_off : ∀ p₁ q₁ p₂ q₂ : Fin n,
      hbPart G x y p₁ = .X → hbPart G x y q₁ = .Y →
      ((hbPart G x y p₂ = .X ∧ hbPart G x y q₂ = .Mx) ∨
       (hbPart G x y p₂ = .Y ∧ hbPart G x y q₂ = .My) ∨
       (hbPart G x y p₂ = .X ∧ hbPart G x y q₂ = .T) ∨
       (hbPart G x y p₂ = .Y ∧ hbPart G x y q₂ = .T)) →
      finSum (fun u => hbGammaRaw (K := K) G x y p₁ q₁ a u * hbGammaRaw G x y p₂ q₂ u w) -
      finSum (fun u => hbGammaRaw (K := K) G x y p₂ q₂ a u * hbGammaRaw G x y p₁ q₁ u w) -
      edgeSum G (fun em => hbEtaRaw (K := K) G x y p₁ q₁ p₂ q₂ em * (houseBridgeCochain G hHB).gamma a em w) = 0 := by
    intro p₁ q₁ p₂ q₂ hp1 hq1 h2
    rw [hbGammaRaw_finSum, hbGammaRaw_finSum]
    have h2m1 : (1 + 1 : K) - 1 = 1 := by
      rw [CommField.sub_eq_add_neg, CommField.add_assoc, CommField.add_neg_cancel, CommField.add_zero]
    rcases h2 with ⟨hp2, hq2⟩ | ⟨hp2, hq2⟩ | ⟨hp2, hq2⟩ | ⟨hp2, hq2⟩
    · have heta : edgeSum G (fun em => hbEtaRaw (K := K) G x y p₁ q₁ p₂ q₂ em * (houseBridgeCochain G hHB).gamma a em w) =
          -(hbGammaRaw G x y p₂ q₂ a w) := by
        simp only [hbEtaRaw, hp1, hq1, hp2, hq2, CommField.neg_mul, edgeSum_neg, hedge]
      rw [heta]; unfold hbGammaRaw; simp only [hp1, hq1, hp2, hq2]
      by_cases ha : a = y
      · subst ha; rw [hHB.hbPart_y]; simp only [hbDiag, ite_true, true_and]
        by_cases hw : w = q₂
        · rw [hw, ite_true_eq rfl]
          simp only [CommField.mul_neg, CommField.mul_one, CommField.neg_neg, h2m1, CommField.sub_self]
        · simp [hw, CommField.mul_zero, CommField.neg_zero, CommField.sub_self]
      · simp [ha, CommField.mul_zero, CommField.neg_zero, CommField.sub_self]
    · have heta : edgeSum G (fun em => hbEtaRaw (K := K) G x y p₁ q₁ p₂ q₂ em * (houseBridgeCochain G hHB).gamma a em w) =
          hbGammaRaw G x y p₂ q₂ a w := by
        simp only [hbEtaRaw, hp1, hq1, hp2, hq2, hedge]
      rw [heta]; unfold hbGammaRaw; simp only [hp1, hq1, hp2, hq2]
      by_cases ha : a = x
      · subst ha; rw [hHB.hbPart_x]; simp only [hbDiag, ite_true, true_and]
        by_cases hw : w = q₂
        · rw [hw, ite_true_eq rfl]
          simp only [ite_true, CommField.mul_neg, CommField.mul_one, CommField.neg_neg,
                     CommField.sub_eq_add_neg, CommField.neg_add, CommField.add_assoc]
          rw [← CommField.add_assoc (-1) 1 1, CommField.neg_add_cancel, CommField.zero_add,
              CommField.neg_add_cancel]
        · simp [hw, CommField.mul_zero, CommField.neg_zero, CommField.sub_self]
      · simp [ha, CommField.mul_zero, CommField.sub_self]
    · have heta : edgeSum G (fun em => hbEtaRaw (K := K) G x y p₁ q₁ p₂ q₂ em * (houseBridgeCochain G hHB).gamma a em w) =
          -((1 + 1) * hbGammaRaw G x y p₂ q₂ a w) := by
        simp only [hbEtaRaw, hp1, hq1, hp2, hq2, CommField.neg_mul, edgeSum_neg,
                   CommField.mul_assoc, edgeSum_mul_left, hedge]
      rw [heta]; unfold hbGammaRaw; simp only [hp1, hq1, hp2, hq2]
      by_cases ha : a = y
      · subst ha; rw [hHB.hbPart_y]; simp only [hbDiag, ite_true, true_and]
        by_cases hw : w = q₂
        · rw [hw, ite_true_eq rfl]
          simp [CommField.mul_zero, CommField.neg_mul, CommField.mul_neg, CommField.neg_neg,
                CommField.neg_zero, CommField.sub_zero, CommField.sub_self]
        · simp [hw, CommField.mul_zero, CommField.neg_zero, CommField.sub_self]
      · simp [ha, CommField.mul_zero, CommField.neg_zero, CommField.sub_self]
    · have heta : edgeSum G (fun em => hbEtaRaw (K := K) G x y p₁ q₁ p₂ q₂ em * (houseBridgeCochain G hHB).gamma a em w) =
          (1 + 1) * hbGammaRaw G x y p₂ q₂ a w := by
        simp only [hbEtaRaw, hp1, hq1, hp2, hq2, CommField.mul_assoc, edgeSum_mul_left, hedge]
      rw [heta]; unfold hbGammaRaw; simp only [hp1, hq1, hp2, hq2]
      by_cases ha : a = x
      · subst ha; rw [hHB.hbPart_x]; simp only [hbDiag, ite_true, true_and]
        by_cases hw : w = q₂
        · rw [hw, ite_true_eq rfl]
          simp [CommField.mul_zero, CommField.mul_neg, CommField.neg_zero, CommField.sub_zero, CommField.sub_self]
        · simp [hw, CommField.mul_zero, CommField.neg_zero, CommField.sub_self]
      · simp [ha, CommField.mul_zero, CommField.sub_self]
  -- Third, (X, Y) against (X, Y) is trivially 0 (same operator, eta = 0)!
  have h_xy_xy : ∀ p₁ q₁ p₂ q₂ : Fin n,
      hbPart G x y p₁ = .X → hbPart G x y q₁ = .Y →
      hbPart G x y p₂ = .X → hbPart G x y q₂ = .Y →
      finSum (fun u => hbGammaRaw (K := K) G x y p₁ q₁ a u * hbGammaRaw G x y p₂ q₂ u w) -
      finSum (fun u => hbGammaRaw (K := K) G x y p₂ q₂ a u * hbGammaRaw G x y p₁ q₁ u w) -
      edgeSum G (fun em => hbEtaRaw (K := K) G x y p₁ q₁ p₂ q₂ em * (houseBridgeCochain G hHB).gamma a em w) = 0 := by
    intro p₁ q₁ p₂ q₂ hp1 hq1 hp2 hq2
    rw [hbGammaRaw_finSum, hbGammaRaw_finSum]
    simp only [hbEtaRaw, hp1, hq1, hp2, hq2, CommField.zero_mul, edgeSum_zero, CommField.sub_zero]
    unfold hbGammaRaw; simp only [hp1, hq1, hp2, hq2, CommField.sub_self]
  -- Fourth, any inactive pair has hbGammaRaw = 0 and hbEtaRaw = 0!
  have h_inactL : ∀ p₁ q₁ p₂ q₂ : Fin n,
      (∀ z w', hbGammaRaw (K := K) G x y p₁ q₁ z w' = 0) →
      (∀ e', hbEtaRaw (K := K) G x y p₁ q₁ p₂ q₂ e' = 0) →
      finSum (fun u => hbGammaRaw (K := K) G x y p₁ q₁ a u * hbGammaRaw G x y p₂ q₂ u w) -
      finSum (fun u => hbGammaRaw (K := K) G x y p₂ q₂ a u * hbGammaRaw G x y p₁ q₁ u w) -
      edgeSum G (fun em => hbEtaRaw (K := K) G x y p₁ q₁ p₂ q₂ em * (houseBridgeCochain G hHB).gamma a em w) = 0 := by
    intro p₁ q₁ p₂ q₂ hg he
    simp [hg, he, CommField.zero_mul, CommField.mul_zero, finSum_zero, edgeSum_zero, CommField.sub_self]
  -- Classify any pair (p, q) as active (canonical or flipped) vs inactive!
  have hclass : ∀ p q : Fin n,
      ((hbPart G x y p = .X ∧ hbPart G x y q = .Y) ∨
       (hbPart G x y p = .X ∧ hbPart G x y q = .Mx) ∨
       (hbPart G x y p = .Y ∧ hbPart G x y q = .My) ∨
       (hbPart G x y p = .X ∧ hbPart G x y q = .T) ∨
       (hbPart G x y p = .Y ∧ hbPart G x y q = .T)) ∨
      ((hbPart G x y q = .X ∧ hbPart G x y p = .Y) ∨
       (hbPart G x y q = .X ∧ hbPart G x y p = .Mx) ∨
       (hbPart G x y q = .Y ∧ hbPart G x y p = .My) ∨
       (hbPart G x y q = .X ∧ hbPart G x y p = .T) ∨
       (hbPart G x y q = .Y ∧ hbPart G x y p = .T)) ∨
      ((∀ z w', hbGammaRaw (K := K) G x y p q z w' = 0) ∧
       (∀ r s e', hbEtaRaw (K := K) G x y p q r s e' = 0)) := by
    intro p q
    cases hp : hbPart G x y p <;> cases hq : hbPart G x y q
    all_goals first
      | (left; simp only [and_self, true_or, or_true]; done)
      | (right; left; simp only [and_self, true_or, or_true]; done)
      | (right; right; refine ⟨fun z w' => by unfold hbGammaRaw; simp [hp, hq],
           fun r s e' => by unfold hbEtaRaw; cases hbPart G x y r <;> cases hbPart G x y s <;> simp [hp, hq]⟩; done)
  -- Dispatch canon vs canon!
  have hcanon : ∀ p₁ q₁ p₂ q₂ : Fin n,
      ((hbPart G x y p₁ = .X ∧ hbPart G x y q₁ = .Y) ∨
       (hbPart G x y p₁ = .X ∧ hbPart G x y q₁ = .Mx) ∨
       (hbPart G x y p₁ = .Y ∧ hbPart G x y q₁ = .My) ∨
       (hbPart G x y p₁ = .X ∧ hbPart G x y q₁ = .T) ∨
       (hbPart G x y p₁ = .Y ∧ hbPart G x y q₁ = .T)) →
      ((hbPart G x y p₂ = .X ∧ hbPart G x y q₂ = .Y) ∨
       (hbPart G x y p₂ = .X ∧ hbPart G x y q₂ = .Mx) ∨
       (hbPart G x y p₂ = .Y ∧ hbPart G x y q₂ = .My) ∨
       (hbPart G x y p₂ = .X ∧ hbPart G x y q₂ = .T) ∨
       (hbPart G x y p₂ = .Y ∧ hbPart G x y q₂ = .T)) →
      finSum (fun u => hbGammaRaw (K := K) G x y p₁ q₁ a u * hbGammaRaw G x y p₂ q₂ u w) -
      finSum (fun u => hbGammaRaw (K := K) G x y p₂ q₂ a u * hbGammaRaw G x y p₁ q₁ u w) -
      edgeSum G (fun em => hbEtaRaw (K := K) G x y p₁ q₁ p₂ q₂ em * (houseBridgeCochain G hHB).gamma a em w) = 0 := by
    intro p₁ q₁ p₂ q₂ h1 h2
    rcases h1 with ⟨hp1, hq1⟩ | h1_off
    · rcases h2 with ⟨hp2, hq2⟩ | h2_off
      · exact h_xy_xy p₁ q₁ p₂ q₂ hp1 hq1 hp2 hq2
      · exact h_xy_off p₁ q₁ p₂ q₂ hp1 hq1 h2_off
    · rcases h2 with ⟨hp2, hq2⟩ | h2_off
      · exact hswap p₂ q₂ p₁ q₁ (h_xy_off p₂ q₂ p₁ q₁ hp2 hq2 h1_off)
      · exact h_off p₁ q₁ p₂ q₂ h1_off h2_off
  intro p₁ q₁ p₂ q₂
  rcases hclass p₁ q₁ with c1 | c1 | ⟨hg1, he1⟩
  · rcases hclass p₂ q₂ with c2 | c2 | ⟨hg2, he2⟩
    · exact hcanon p₁ q₁ p₂ q₂ c1 c2
    · exact hflipR p₁ q₁ q₂ p₂ (hcanon p₁ q₁ q₂ p₂ c1 c2)
    · exact hswap p₂ q₂ p₁ q₁ (h_inactL p₂ q₂ p₁ q₁ hg2 (he2 p₁ q₁))
  · rcases hclass p₂ q₂ with c2 | c2 | ⟨hg2, he2⟩
    · exact hflipL q₁ p₁ p₂ q₂ (hcanon q₁ p₁ p₂ q₂ c1 c2)
    · exact hflipL q₁ p₁ p₂ q₂ (hflipR q₁ p₁ q₂ p₂ (hcanon q₁ p₁ q₂ p₂ c1 c2))
    · exact hswap p₂ q₂ p₁ q₁ (h_inactL p₂ q₂ p₁ q₁ hg2 (he2 p₁ q₁))
  · exact h_inactL p₁ q₁ p₂ q₂ hg1 (he1 p₂ q₂)

/-- House-bridge `sl_2` linear deformation is a `TextbookLieAlgebra` over ANY field `K`. -/
def houseBridgeCochain_textbookLie (G : SimpleGraph n) {x y : Fin n} (hHB : IsHouseBridge G x y) :
    TextbookLieAlgebra K (GraphLieElem K G) :=
  deformed_isTextbookLie (houseBridgeCochain G hHB)
    (houseBridgeCochain_isCocycle G hHB)
    (houseBridgeCochain_sqZero G hHB)

end HouseBridgeRegime

end GraphDeform
