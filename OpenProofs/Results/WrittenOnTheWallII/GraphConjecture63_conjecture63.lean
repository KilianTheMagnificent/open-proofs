import FormalConjectures.WrittenOnTheWallII.GraphConjecture63

/-!
# `WrittenOnTheWallII.GraphConjecture63.conjecture63`

Upstream: `WrittenOnTheWallII.GraphConjecture63.conjecture63` (category research solved), `FormalConjectures/WrittenOnTheWallII/GraphConjecture63.lean` line 48.
Proof idea: Construct the 20-vertex lexicographic product `C_5[K_4]` on `Fin 5 × Fin 4`, where
`(i, a)` and `(j, b)` are adjacent iff `(i = j ∧ a ≠ b)` or `i, j` are cyclically adjacent mod 5.
- Every pair of distinct nonadjacent vertices lies in blocks at cyclic distance 2 and has a common
  neighbor in the intervening block, so distances are `0` (self), `1` (11 neighbors), or `2`
  (8 non-neighbors). Thus `Even (dist v w) ↔ ¬ Adj v w`, giving `distEven v = 9` for every vertex
  and `minDistEven = 9`.
- `{(0, 0), (1, 0), (2, 0), (3, 0)}` induces a 4-vertex path `P_4`, which is 2-colorable, so
  `b ≥ 4`.
- For any acyclic induced subgraph `S`, every pair of adjacent blocks `{i, i + 1} × Fin 4` forms a
  clique, so `|B_i| + |B_{i+1}| ≤ 2` (else 3 vertices form a triangle). Summing around the 5-cycle
  forces `|S| ≤ 5`, with `|S| = 5` only if every block `B_i` is nonempty, which yields a 5-cycle.
  Hence `largestInducedForestSize ≤ 4`.
Therefore `⌈(minDistEven + b + 1) / 3⌉ ≥ ⌈14 / 3⌉ = 5 > 4 ≥ largestInducedForestSize`.
-/

open SimpleGraph
open WrittenOnTheWallII.GraphConjecture63

namespace OpenProofs.WrittenOnTheWallII.GraphConjecture63

def c5k4_adj (u v : Fin 5 × Fin 4) : Prop :=
  (u.1 = v.1 ∧ u.2 ≠ v.2) ∨
  (u.1.val + 1) % 5 = v.1.val ∨
  (v.1.val + 1) % 5 = u.1.val

instance instDecidableRelC5K4Adj : DecidableRel c5k4_adj := fun u v => by
  unfold c5k4_adj
  infer_instance

def c5k4_G : SimpleGraph (Fin 5 × Fin 4) where
  Adj := c5k4_adj
  symm := ⟨fun _ _ h => by
    rcases h with ⟨h1, h2⟩ | h | h
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)⟩
  loopless := ⟨fun u h => by
    rcases h with ⟨_, hne⟩ | h | h
    · exact hne rfl
    · have := u.1.isLt
      omega
    · have := u.1.isLt
      omega⟩

instance instDecidableRelC5K4GAdj : DecidableRel c5k4_G.Adj :=
  inferInstanceAs (DecidableRel c5k4_adj)

theorem c5k4_G_connected : c5k4_G.Connected :=
  SimpleGraph.Connected.mk fun u v => by
    have hreach0 : ∀ w : Fin 5 × Fin 4, c5k4_G.Reachable w (0, 0) := by
      rintro ⟨i, j⟩
      fin_cases i
      · by_cases hj : j = 0
        · subst hj
          exact SimpleGraph.Reachable.refl _
        · exact SimpleGraph.Adj.reachable (show c5k4_G.Adj (0, j) (0, 0) from Or.inl ⟨rfl, hj⟩)
      · exact SimpleGraph.Adj.reachable
          (show c5k4_G.Adj (1, j) (0, 0) from Or.inr (Or.inr (by dsimp)))
      · exact (SimpleGraph.Adj.reachable
            (show c5k4_G.Adj (2, j) (1, 0) from Or.inr (Or.inr (by dsimp)))).trans
          (SimpleGraph.Adj.reachable
            (show c5k4_G.Adj (1, 0) (0, 0) from Or.inr (Or.inr (by dsimp))))
      · exact (SimpleGraph.Adj.reachable
            (show c5k4_G.Adj (3, j) (4, 0) from Or.inr (Or.inl (by dsimp)))).trans
          (SimpleGraph.Adj.reachable
            (show c5k4_G.Adj (4, 0) (0, 0) from Or.inr (Or.inl (by dsimp))))
      · exact SimpleGraph.Adj.reachable
          (show c5k4_G.Adj (4, j) (0, 0) from Or.inr (Or.inl (by dsimp)))
    exact (hreach0 u).trans (hreach0 v).symm

private lemma c5k4_exists_mid :
    ∀ i j : Fin 5, i ≠ j → (i.val + 1) % 5 ≠ j.val → (j.val + 1) % 5 ≠ i.val →
      ∃ k : Fin 5,
        ((i.val + 1) % 5 = k.val ∨ (k.val + 1) % 5 = i.val) ∧
        ((k.val + 1) % 5 = j.val ∨ (j.val + 1) % 5 = k.val) := by
  decide

private lemma c5k4_even_dist_iff (v w : Fin 5 × Fin 4) :
    Even (c5k4_G.dist v w) ↔ ¬ c5k4_adj v w := by
  by_cases hvw : v = w
  · subst hvw
    rw [SimpleGraph.dist_self]
    exact ⟨fun _ => c5k4_G.loopless.irrefl v, fun _ => ⟨0, rfl⟩⟩
  · by_cases hadj : c5k4_adj v w
    · have hpos : 0 < c5k4_G.dist v w := c5k4_G_connected.pos_dist_of_ne hvw
      have hle1 : c5k4_G.dist v w ≤ 1 := by
        have := SimpleGraph.dist_le (SimpleGraph.Walk.cons (show c5k4_G.Adj v w from hadj) .nil)
        simpa using this
      have hdist1 : c5k4_G.dist v w = 1 := by omega
      rw [hdist1]
      exact ⟨fun h => absurd h (by decide), fun h => absurd hadj h⟩
    · have hgt1 : 1 < c5k4_G.dist v w :=
        c5k4_G_connected.one_lt_dist_of_ne_of_not_adj hvw hadj
      have h1 : v.1 ≠ w.1 := by
        intro h1
        have h2 : v.2 ≠ w.2 := fun h2 => hvw (Prod.ext h1 h2)
        exact hadj (Or.inl ⟨h1, h2⟩)
      have h2 : (v.1.val + 1) % 5 ≠ w.1.val := fun h => hadj (Or.inr (Or.inl h))
      have h3 : (w.1.val + 1) % 5 ≠ v.1.val := fun h => hadj (Or.inr (Or.inr h))
      obtain ⟨k, hk1, hk2⟩ := c5k4_exists_mid v.1 w.1 h1 h2 h3
      have ha1 : c5k4_G.Adj v (k, 0) := Or.inr hk1
      have ha2 : c5k4_G.Adj (k, 0) w := Or.inr hk2
      have hle2 : c5k4_G.dist v w ≤ 2 := by
        have := SimpleGraph.dist_le (SimpleGraph.Walk.cons ha1 (SimpleGraph.Walk.cons ha2 .nil))
        simpa using this
      have hdist2 : c5k4_G.dist v w = 2 := by omega
      rw [hdist2]
      exact ⟨fun _ => hadj, fun _ => by decide⟩

theorem c5k4_distEven (v : Fin 5 × Fin 4) : c5k4_G.distEven v = 9 := by
  change (Finset.univ.filter fun w => Even (c5k4_G.dist v w)).card = 9
  have heq : (Finset.univ.filter fun w => Even (c5k4_G.dist v w)) =
      (Finset.univ.filter fun w => ¬ c5k4_adj v w) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact c5k4_even_dist_iff v w
  rw [heq]
  have hcard : ∀ u : Fin 5 × Fin 4,
      (Finset.univ.filter fun w : Fin 5 × Fin 4 => ¬ c5k4_adj u w).card = 9 := by
    decide
  exact hcard v

theorem c5k4_minDistEven (h : (Finset.univ.image (c5k4_G.distEven ·)).Nonempty) :
    (Finset.univ.image (c5k4_G.distEven ·)).min' h = 9 := by
  apply le_antisymm
  · exact Finset.min'_le _ 9
      (Finset.mem_image.mpr ⟨(0, 0), Finset.mem_univ _, c5k4_distEven (0, 0)⟩)
  · refine Finset.le_min' _ _ _ fun n hn => ?_
    rcases Finset.mem_image.mp hn with ⟨v, _, rfl⟩
    rw [c5k4_distEven v]

private lemma c5k4_b_ge : (4 : ℝ) ≤ c5k4_G.b := by
  change (4 : ℝ) ≤ (c5k4_G.largestInducedBipartiteSubgraphSize : ℝ)
  suffices h : 4 ≤ c5k4_G.largestInducedBipartiteSubgraphSize by
    have h' : ((4 : ℕ) : ℝ) ≤ (c5k4_G.largestInducedBipartiteSubgraphSize : ℝ) :=
      Nat.cast_le.mpr h
    rw [Nat.cast_ofNat] at h'
    exact h'
  change 4 ≤ sSup { n | ∃ s : Finset (Fin 5 × Fin 4), (c5k4_G.induce s).IsBipartite ∧ s.card = n }
  let S : Finset (Fin 5 × Fin 4) := {((0 : Fin 5), (0 : Fin 4)), (1, 0), (2, 0), (3, 0)}
  have hScard : S.card = 4 := by decide
  refine le_csSup ⟨20, ?_⟩ ⟨S, ?_, hScard⟩
  · rintro n ⟨s, _, rfl⟩
    exact s.card_le_univ
  · rw [induce_isBipartite_iff_exists_coloring]
    refine ⟨fun v => if v.1.val % 2 = 0 then 0 else 1, ?_⟩
    decide

private lemma c5k4_not_acyclic_of_triangle {β : Type*} {H : SimpleGraph β}
    {a b c : β} (hab : H.Adj a b) (hbc : H.Adj b c) (hca : H.Adj c a) :
    ¬ H.IsAcyclic := by
  intro hacyc
  let w : H.Walk a a := .cons hab (.cons hbc (.cons hca .nil))
  refine hacyc w ⟨⟨⟨?_⟩, ?_⟩, ?_⟩
  · simp [w, hab.ne, hbc.ne, hca.ne, hab.ne.symm, hbc.ne.symm, hca.ne.symm, Sym2.eq_iff]
  · simp [w]
  · simp [w, hab.ne, hbc.ne, hca.ne, hab.ne.symm, hbc.ne.symm, hca.ne.symm]

private lemma c5k4_not_acyclic_of_five_cycle {β : Type*} {H : SimpleGraph β}
    {a b c d e : β}
    (hab : H.Adj a b) (hbc : H.Adj b c) (hcd : H.Adj c d)
    (hde : H.Adj d e) (hea : H.Adj e a)
    (hac : a ≠ c) (had : a ≠ d) (hbd : b ≠ d) (hbe : b ≠ e) (hce : c ≠ e) :
    ¬ H.IsAcyclic := by
  intro hacyc
  let w : H.Walk a a := .cons hab (.cons hbc (.cons hcd (.cons hde (.cons hea .nil))))
  refine hacyc w ⟨⟨⟨?_⟩, ?_⟩, ?_⟩
  · simp [w, hab.ne, hbc.ne, hcd.ne, hde.ne, hea.ne, hac, had, hbd, hbe, hce,
      hab.ne.symm, hbc.ne.symm, hcd.ne.symm, hde.ne.symm, hea.ne.symm,
      hac.symm, had.symm, hbd.symm, hbe.symm, hce.symm, Sym2.eq_iff]
  · simp [w]
  · simp [w, hab.ne, hbc.ne, hcd.ne, hde.ne, hea.ne, hac, had, hbd, hbe, hce,
      hab.ne.symm, hbc.ne.symm, hcd.ne.symm, hde.ne.symm, hea.ne.symm,
      hac.symm, had.symm, hbd.symm, hbe.symm, hce.symm]

theorem c5k4_acyclic_card_le (S : Finset (Fin 5 × Fin 4))
    (hS : (c5k4_G.induce S).IsAcyclic) : S.card ≤ 4 := by
  let B : Fin 5 → Finset (Fin 5 × Fin 4) := fun i => S.filter fun v => v.1 = i
  have hS_sub : S ⊆ B 0 ∪ B 1 ∪ B 2 ∪ B 3 ∪ B 4 := by
    intro v hv
    simp only [B, Finset.mem_union, Finset.mem_filter]
    rcases v with ⟨i, j⟩
    fin_cases i
    · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨hv, rfl⟩)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hv, rfl⟩)))
    · exact Or.inl (Or.inl (Or.inr ⟨hv, rfl⟩))
    · exact Or.inl (Or.inr ⟨hv, rfl⟩)
    · exact Or.inr ⟨hv, rfl⟩
  have hS_le : S.card ≤ (B 0).card + (B 1).card + (B 2).card + (B 3).card + (B 4).card := by
    have h0 := Finset.card_le_card hS_sub
    have h1 := Finset.card_union_le (B 0 ∪ B 1 ∪ B 2 ∪ B 3) (B 4)
    have h2 := Finset.card_union_le (B 0 ∪ B 1 ∪ B 2) (B 3)
    have h3 := Finset.card_union_le (B 0 ∪ B 1) (B 2)
    have h4 := Finset.card_union_le (B 0) (B 1)
    omega
  have hadj_le2 : ∀ i j : Fin 5, (i.val + 1) % 5 = j.val → (B i).card + (B j).card ≤ 2 := by
    intro i j hij
    have hij_ne : i ≠ j := by
      intro h
      subst h
      have := i.isLt
      omega
    have hdisj : Disjoint (B i) (B j) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact hij_ne ((Finset.mem_filter.mp hx1).2.symm.trans (Finset.mem_filter.mp hx2).2)
    let U : Finset (Fin 5 × Fin 4) := B i ∪ B j
    have hU_card : U.card = (B i).card + (B j).card := Finset.card_union_of_disjoint hdisj
    have hU_sub : U ⊆ S := by
      intro x hx
      rcases Finset.mem_union.mp hx with h | h
      · exact (Finset.mem_filter.mp h).1
      · exact (Finset.mem_filter.mp h).1
    have hU_adj : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → c5k4_adj x y := by
      intro x hx y hy hxy
      have hx_cases : x.1 = i ∨ x.1 = j := by
        rcases Finset.mem_union.mp hx with h | h
        · exact Or.inl (Finset.mem_filter.mp h).2
        · exact Or.inr (Finset.mem_filter.mp h).2
      have hy_cases : y.1 = i ∨ y.1 = j := by
        rcases Finset.mem_union.mp hy with h | h
        · exact Or.inl (Finset.mem_filter.mp h).2
        · exact Or.inr (Finset.mem_filter.mp h).2
      rcases hx_cases with hxi | hxj <;> rcases hy_cases with hyi | hyj
      · exact Or.inl ⟨hxi.trans hyi.symm, fun h2 => hxy (Prod.ext (hxi.trans hyi.symm) h2)⟩
      · exact Or.inr (Or.inl (by rw [hxi, hyj]; exact hij))
      · exact Or.inr (Or.inr (by rw [hxj, hyi]; exact hij))
      · exact Or.inl ⟨hxj.trans hyj.symm, fun h2 => hxy (Prod.ext (hxj.trans hyj.symm) h2)⟩
    by_contra hgt
    have hU3 : 3 ≤ U.card := by omega
    obtain ⟨x₁, hx₁⟩ := Finset.card_pos.mp (by omega : 0 < U.card)
    have hU1_pos : 0 < (U.erase x₁).card := by
      rw [Finset.card_erase_of_mem hx₁]
      omega
    obtain ⟨x₂, hx₂_e⟩ := Finset.card_pos.mp hU1_pos
    have hx₂_ne1 : x₂ ≠ x₁ := (Finset.mem_erase.mp hx₂_e).1
    have hx₂ : x₂ ∈ U := (Finset.mem_erase.mp hx₂_e).2
    have hU2_pos : 0 < ((U.erase x₁).erase x₂).card := by
      rw [Finset.card_erase_of_mem hx₂_e, Finset.card_erase_of_mem hx₁]
      omega
    obtain ⟨x₃, hx₃_e2⟩ := Finset.card_pos.mp hU2_pos
    have hx₃_ne2 : x₃ ≠ x₂ := (Finset.mem_erase.mp hx₃_e2).1
    have hx₃_e1 : x₃ ∈ U.erase x₁ := (Finset.mem_erase.mp hx₃_e2).2
    have hx₃_ne1 : x₃ ≠ x₁ := (Finset.mem_erase.mp hx₃_e1).1
    have hx₃ : x₃ ∈ U := (Finset.mem_erase.mp hx₃_e1).2
    have he12 : (c5k4_G.induce S).Adj ⟨x₁, Finset.mem_coe.mpr (hU_sub hx₁)⟩
        ⟨x₂, Finset.mem_coe.mpr (hU_sub hx₂)⟩ := hU_adj x₁ hx₁ x₂ hx₂ hx₂_ne1.symm
    have he23 : (c5k4_G.induce S).Adj ⟨x₂, Finset.mem_coe.mpr (hU_sub hx₂)⟩
        ⟨x₃, Finset.mem_coe.mpr (hU_sub hx₃)⟩ := hU_adj x₂ hx₂ x₃ hx₃ hx₃_ne2.symm
    have he31 : (c5k4_G.induce S).Adj ⟨x₃, Finset.mem_coe.mpr (hU_sub hx₃)⟩
        ⟨x₁, Finset.mem_coe.mpr (hU_sub hx₁)⟩ := hU_adj x₃ hx₃ x₁ hx₁ hx₃_ne1
    exact c5k4_not_acyclic_of_triangle he12 he23 he31 hS
  have h01 : (B 0).card + (B 1).card ≤ 2 := hadj_le2 0 1 (by decide)
  have h12 : (B 1).card + (B 2).card ≤ 2 := hadj_le2 1 2 (by decide)
  have h23 : (B 2).card + (B 3).card ≤ 2 := hadj_le2 2 3 (by decide)
  have h34 : (B 3).card + (B 4).card ≤ 2 := hadj_le2 3 4 (by decide)
  have h40 : (B 4).card + (B 0).card ≤ 2 := hadj_le2 4 0 (by decide)
  by_contra hgt
  obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (by omega : 0 < (B 0).card)
  obtain ⟨v₁, hv₁⟩ := Finset.card_pos.mp (by omega : 0 < (B 1).card)
  obtain ⟨v₂, hv₂⟩ := Finset.card_pos.mp (by omega : 0 < (B 2).card)
  obtain ⟨v₃, hv₃⟩ := Finset.card_pos.mp (by omega : 0 < (B 3).card)
  obtain ⟨v₄, hv₄⟩ := Finset.card_pos.mp (by omega : 0 < (B 4).card)
  rcases Finset.mem_filter.mp hv₀ with ⟨hv₀S, hv₀i⟩
  rcases Finset.mem_filter.mp hv₁ with ⟨hv₁S, hv₁i⟩
  rcases Finset.mem_filter.mp hv₂ with ⟨hv₂S, hv₂i⟩
  rcases Finset.mem_filter.mp hv₃ with ⟨hv₃S, hv₃i⟩
  rcases Finset.mem_filter.mp hv₄ with ⟨hv₄S, hv₄i⟩
  have he01 : (c5k4_G.induce S).Adj ⟨v₀, Finset.mem_coe.mpr hv₀S⟩ ⟨v₁, Finset.mem_coe.mpr hv₁S⟩ := by
    change c5k4_adj v₀ v₁
    exact Or.inr (Or.inl (by rw [hv₀i, hv₁i]; decide))
  have he12 : (c5k4_G.induce S).Adj ⟨v₁, Finset.mem_coe.mpr hv₁S⟩ ⟨v₂, Finset.mem_coe.mpr hv₂S⟩ := by
    change c5k4_adj v₁ v₂
    exact Or.inr (Or.inl (by rw [hv₁i, hv₂i]; decide))
  have he23 : (c5k4_G.induce S).Adj ⟨v₂, Finset.mem_coe.mpr hv₂S⟩ ⟨v₃, Finset.mem_coe.mpr hv₃S⟩ := by
    change c5k4_adj v₂ v₃
    exact Or.inr (Or.inl (by rw [hv₂i, hv₃i]; decide))
  have he34 : (c5k4_G.induce S).Adj ⟨v₃, Finset.mem_coe.mpr hv₃S⟩ ⟨v₄, Finset.mem_coe.mpr hv₄S⟩ := by
    change c5k4_adj v₃ v₄
    exact Or.inr (Or.inl (by rw [hv₃i, hv₄i]; decide))
  have he40 : (c5k4_G.induce S).Adj ⟨v₄, Finset.mem_coe.mpr hv₄S⟩ ⟨v₀, Finset.mem_coe.mpr hv₀S⟩ := by
    change c5k4_adj v₄ v₀
    exact Or.inr (Or.inl (by rw [hv₄i, hv₀i]; decide))
  have hne02 : (⟨v₀, Finset.mem_coe.mpr hv₀S⟩ : ↥(S : Set (Fin 5 × Fin 4))) ≠
      ⟨v₂, Finset.mem_coe.mpr hv₂S⟩ := by
    intro h
    have hi : v₀.1 = v₂.1 := congrArg (fun x => x.1.1) h
    rw [hv₀i, hv₂i] at hi
    exact absurd hi (by decide)
  have hne03 : (⟨v₀, Finset.mem_coe.mpr hv₀S⟩ : ↥(S : Set (Fin 5 × Fin 4))) ≠
      ⟨v₃, Finset.mem_coe.mpr hv₃S⟩ := by
    intro h
    have hi : v₀.1 = v₃.1 := congrArg (fun x => x.1.1) h
    rw [hv₀i, hv₃i] at hi
    exact absurd hi (by decide)
  have hne13 : (⟨v₁, Finset.mem_coe.mpr hv₁S⟩ : ↥(S : Set (Fin 5 × Fin 4))) ≠
      ⟨v₃, Finset.mem_coe.mpr hv₃S⟩ := by
    intro h
    have hi : v₁.1 = v₃.1 := congrArg (fun x => x.1.1) h
    rw [hv₁i, hv₃i] at hi
    exact absurd hi (by decide)
  have hne14 : (⟨v₁, Finset.mem_coe.mpr hv₁S⟩ : ↥(S : Set (Fin 5 × Fin 4))) ≠
      ⟨v₄, Finset.mem_coe.mpr hv₄S⟩ := by
    intro h
    have hi : v₁.1 = v₄.1 := congrArg (fun x => x.1.1) h
    rw [hv₁i, hv₄i] at hi
    exact absurd hi (by decide)
  have hne24 : (⟨v₂, Finset.mem_coe.mpr hv₂S⟩ : ↥(S : Set (Fin 5 × Fin 4))) ≠
      ⟨v₄, Finset.mem_coe.mpr hv₄S⟩ := by
    intro h
    have hi : v₂.1 = v₄.1 := congrArg (fun x => x.1.1) h
    rw [hv₂i, hv₄i] at hi
    exact absurd hi (by decide)
  exact c5k4_not_acyclic_of_five_cycle he01 he12 he23 he34 he40
    hne02 hne03 hne13 hne14 hne24 hS

theorem c5k4_forest_le : c5k4_G.largestInducedForestSize ≤ 4 := by
  change sSup { n | ∃ s : Finset (Fin 5 × Fin 4), (c5k4_G.induce s).IsAcyclic ∧ s.card = n } ≤ 4
  apply csSup_le
  · refine ⟨0, ∅, ?_, rfl⟩
    intro v
    exact absurd (Finset.mem_coe.mp v.2) (Finset.notMem_empty _)
  · rintro n ⟨S, hS, rfl⟩
    exact c5k4_acyclic_card_le S hS

theorem conjecture63 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] [Nontrivial α]
      (G : SimpleGraph α) (_h : G.Connected),
      let minDistEven := (Finset.univ.image (G.distEven ·)).min' (by simp)
      ⌈((minDistEven : ℝ) + G.b + 1) / 3⌉ ≤ (G.largestInducedForestSize : ℝ) := by
  intro hall
  have hbound := hall (Fin 5 × Fin 4) c5k4_G c5k4_G_connected
  clear hall
  dsimp only at hbound
  rw [c5k4_minDistEven] at hbound
  have hb : (4 : ℝ) ≤ c5k4_G.b := c5k4_b_ge
  have hf : c5k4_G.largestInducedForestSize ≤ 4 := c5k4_forest_le
  let x : ℝ := (((9 : ℕ) : ℝ) + c5k4_G.b + 1) / 3
  change (⌈x⌉ : ℝ) ≤ (c5k4_G.largestInducedForestSize : ℝ) at hbound
  have hx : (4 : ℝ) < x := by
    dsimp only [x]
    rw [Nat.cast_ofNat]
    linarith only [hb]
  have hceil : (5 : ℤ) ≤ ⌈x⌉ := by
    have hlt : (4 : ℤ) < ⌈x⌉ := Int.lt_ceil.mpr (by rw [Int.cast_ofNat]; exact hx)
    omega
  have hceilR : (5 : ℝ) ≤ (⌈x⌉ : ℝ) := by
    have h : ((5 : ℤ) : ℝ) ≤ (⌈x⌉ : ℝ) := Int.cast_le.mpr hceil
    rw [Int.cast_ofNat] at h
    exact h
  have hfR : (c5k4_G.largestInducedForestSize : ℝ) ≤ 4 := by
    have h : (c5k4_G.largestInducedForestSize : ℝ) ≤ ((4 : ℕ) : ℝ) := Nat.cast_le.mpr hf
    rw [Nat.cast_ofNat] at h
    exact h
  linarith only [hbound, hceilR, hfR]

end OpenProofs.WrittenOnTheWallII.GraphConjecture63
