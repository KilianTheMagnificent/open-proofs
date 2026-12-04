import FormalConjectures.WrittenOnTheWallII.GraphConjecture327

/-!
# `WrittenOnTheWallII.GraphConjecture327.conjecture327`

Upstream: `WrittenOnTheWallII.GraphConjecture327.conjecture327` (category research solved), `FormalConjectures/WrittenOnTheWallII/GraphConjecture327.lean` line 69.
Proof idea: Construct the 12-vertex connected counterexample `wow327_G` on `Fin 12` representing
`u = 0`, `v = 1`, `a_0..a_4 = 2..6`, `b_0..b_4 = 7..11`, with edges `(u, v)`, `(u, a_i)`, `(v, b_i)`,
and cross edges `(2, 10), (3, 10), (4, 7), (5, 7), (6, 10), (6, 11)`.
- `{0, 1}` dominates all vertices and no vertex is universal, so `dominationNumber = 2`.
- `{0, 7, 8, 9, 10, 11}` is an independent dominating set of size 6. Conversely, any independent
  dominating set `D` has `|D| ≥ 6`: if `0 ∈ D` then `1, 2..6 ∉ D` forcing `7..11 ∈ D`; if `1 ∈ D`
  then `0, 7..11 ∉ D` forcing `2..6 ∈ D`; if `0, 1 ∉ D` then leaves `8, 9 ∈ D`, some `a ∈ 2..6`
  lies in `D` to dominate `0`, and analyzing the two disjoint cross-edge components `{4, 5, 7}` and
  `{2, 3, 6, 10, 11}` yields `|D| ≥ 2 + 2 + 2 = 6` (if `a ∈ {4, 5}`) or `|D| ≥ 2 + 1 + 3 = 6`
  (if `a ∈ {2, 3, 6}`). Thus `indepDominationNumber = 6 = 3 * dominationNumber`.
- Both `{0, 1}` (size 2) and `{1, 7, 10}` (size 3) are minimal total dominating sets, so
  `wow327_G` is not well totally dominated.
-/

open SimpleGraph
open WrittenOnTheWallII.GraphConjecture327

namespace OpenProofs.WrittenOnTheWallII.GraphConjecture327

private def wow327_dir (u v : Fin 12) : Prop :=
  (u.val = 0 ∧ 1 ≤ v.val ∧ v.val ≤ 6) ∨
  (u.val = 1 ∧ 7 ≤ v.val) ∨
  (u.val = 2 ∧ v.val = 10) ∨
  (u.val = 3 ∧ v.val = 10) ∨
  (u.val = 4 ∧ v.val = 7) ∨
  (u.val = 5 ∧ v.val = 7) ∨
  (u.val = 6 ∧ (v.val = 10 ∨ v.val = 11))

private instance : DecidableRel wow327_dir := fun u v => by
  unfold wow327_dir
  infer_instance

private def wow327_adj (u v : Fin 12) : Prop :=
  wow327_dir u v ∨ wow327_dir v u

private instance : DecidableRel wow327_adj := fun u v => by
  unfold wow327_adj
  infer_instance

private def wow327_G : SimpleGraph (Fin 12) where
  Adj := wow327_adj
  symm := ⟨fun _ _ h => by
    rcases h with h | h
    · exact Or.inr h
    · exact Or.inl h⟩
  loopless := ⟨fun u h => by
    have hdir : ∀ x : Fin 12, ¬ wow327_dir x x := by decide
    rcases h with h | h <;> exact hdir u h⟩

private instance : DecidableRel wow327_G.Adj := inferInstanceAs (DecidableRel wow327_adj)

private lemma wow327_G_connected : wow327_G.Connected :=
  SimpleGraph.Connected.mk fun u v => by
    have hreach0 : ∀ w : Fin 12, wow327_G.Reachable w (0 : Fin 12) := by
      intro w
      by_cases hw0 : w = 0
      · subst hw0
        exact SimpleGraph.Reachable.refl _
      · by_cases hw6 : w.val ≤ 6
        · have hadj : wow327_G.Adj w (0 : Fin 12) :=
            Or.inr (Or.inl ⟨rfl, by have : w.val ≠ 0 := fun h => hw0 (Fin.ext h); omega, hw6⟩)
          exact hadj.reachable
        · have h1 : wow327_G.Adj w (1 : Fin 12) :=
            Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩))
          have h2 : wow327_G.Adj (1 : Fin 12) (0 : Fin 12) :=
            Or.inr (Or.inl ⟨rfl, by decide, by decide⟩)
          exact h1.reachable.trans h2.reachable
    exact (hreach0 u).trans (hreach0 v).symm

private lemma wow327_dominationNumber : wow327_G.dominationNumber = 2 := by
  change sInf {n | ∃ D : Finset (Fin 12), wow327_G.IsNDominatingSet n D} = 2
  apply le_antisymm
  · refine Nat.sInf_le ⟨{(0 : Fin 12), 1}, ?_, by decide⟩
    have hdom : ∀ v : Fin 12, v ∈ ({(0 : Fin 12), 1} : Finset (Fin 12)) ∨
        ∃ w ∈ ({(0 : Fin 12), 1} : Finset (Fin 12)), wow327_adj v w := by decide
    intro v
    rcases hdom v with hv | ⟨w, hw, hvw⟩
    · exact Or.inl (Finset.mem_coe.mpr hv)
    · exact Or.inr ⟨w, Finset.mem_coe.mpr hw, hvw⟩
  · refine le_csInf ⟨2, {(0 : Fin 12), 1}, ?_, by decide⟩ ?_
    · have hdom : ∀ v : Fin 12, v ∈ ({(0 : Fin 12), 1} : Finset (Fin 12)) ∨
          ∃ w ∈ ({(0 : Fin 12), 1} : Finset (Fin 12)), wow327_adj v w := by decide
      intro v
      rcases hdom v with hv | ⟨w, hw, hvw⟩
      · exact Or.inl (Finset.mem_coe.mpr hv)
      · exact Or.inr ⟨w, Finset.mem_coe.mpr hw, hvw⟩
    · rintro n ⟨D, hD_dom, rfl⟩
      by_contra hlt
      have hcard : D.card ≤ 1 := by omega
      rcases D.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
      · rcases hD_dom 0 with h | ⟨w, hw, _⟩
        · exact Finset.notMem_empty 0 (Finset.mem_coe.mp h)
        · exact Finset.notMem_empty w (Finset.mem_coe.mp hw)
      · have hDx : ∀ w ∈ D, w = x := fun w hw => Finset.card_le_one_iff.mp hcard hw hx
        have hnouniv : ∀ a : Fin 12, ∃ b : Fin 12, b ≠ a ∧ ¬ wow327_adj b a := by decide
        obtain ⟨y, hyx, hna⟩ := hnouniv x
        rcases hD_dom y with hy | ⟨w, hw, hyw⟩
        · exact hyx (hDx y (Finset.mem_coe.mp hy))
        · rw [hDx w (Finset.mem_coe.mp hw)] at hyw
          exact hna hyw

private lemma wow327_indepDom_card_ge (D : Finset (Fin 12))
    (hind : wow327_G.IsIndepSet (D : Set (Fin 12)))
    (hdom : wow327_G.IsDominating (D : Set (Fin 12))) : 6 ≤ D.card := by
  have hind' : ∀ a ∈ D, ∀ b ∈ D, a ≠ b → ¬ wow327_adj a b := fun a ha b hb hne =>
    hind (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb) hne
  have hdom' : ∀ v : Fin 12, v ∈ D ∨ ∃ w ∈ D, wow327_adj v w := by
    intro v
    rcases hdom v with hv | ⟨w, hw, hvw⟩
    · exact Or.inl (Finset.mem_coe.mp hv)
    · exact Or.inr ⟨w, Finset.mem_coe.mp hw, hvw⟩
  by_cases h0 : (0 : Fin 12) ∈ D
  · have hno16 : ∀ w : Fin 12, 1 ≤ w.val → w.val ≤ 6 → w ∉ D := by
      intro w h1 h6 hw
      exact hind' 0 h0 w hw (fun h => by rw [← h] at h1; exact absurd h1 (by decide))
        (Or.inl (Or.inl ⟨rfl, h1, h6⟩))
    have hsub : ({(0 : Fin 12), 7, 8, 9, 10, 11} : Finset (Fin 12)) ⊆ D := by
      intro v hv
      have hnb : ∀ b : Fin 12, 7 ≤ b.val → ∀ w : Fin 12, wow327_adj b w →
          1 ≤ w.val ∧ w.val ≤ 6 := by decide
      have hv_cases : v = 0 ∨ 7 ≤ v.val := by
        revert v hv; decide
      rcases hv_cases with rfl | hv7
      · exact h0
      · rcases hdom' v with hvD | ⟨w, hwD, hvw⟩
        · exact hvD
        · have ⟨h1, h6⟩ := hnb v hv7 w hvw
          exact absurd hwD (hno16 w h1 h6)
    exact (by decide : 6 ≤ ({(0 : Fin 12), 7, 8, 9, 10, 11} : Finset (Fin 12)).card).trans
      (Finset.card_le_card hsub)
  · by_cases h1 : (1 : Fin 12) ∈ D
    · have hno7 : ∀ w : Fin 12, 7 ≤ w.val → w ∉ D := by
        intro w h7 hw
        exact hind' 1 h1 w hw (fun h => by rw [← h] at h7; exact absurd h7 (by decide))
          (Or.inl (Or.inr (Or.inl ⟨rfl, h7⟩)))
      have hsub : ({(1 : Fin 12), 2, 3, 4, 5, 6} : Finset (Fin 12)) ⊆ D := by
        intro v hv
        have hnb : ∀ a : Fin 12, 2 ≤ a.val → a.val ≤ 6 → ∀ w : Fin 12, wow327_adj a w →
            w = 0 ∨ 7 ≤ w.val := by decide
        have hv_cases : v = 1 ∨ (2 ≤ v.val ∧ v.val ≤ 6) := by
          revert v hv; decide
        rcases hv_cases with rfl | ⟨hv2, hv6⟩
        · exact h1
        · rcases hdom' v with hvD | ⟨w, hwD, hvw⟩
          · exact hvD
          · rcases hnb v hv2 hv6 w hvw with rfl | hw7
            · exact absurd hwD h0
            · exact absurd hwD (hno7 w hw7)
      exact (by decide : 6 ≤ ({(1 : Fin 12), 2, 3, 4, 5, 6} : Finset (Fin 12)).card).trans
        (Finset.card_le_card hsub)
    · have hnb0 : ∀ w : Fin 12, wow327_adj 0 w →
          w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 ∨ w = 5 ∨ w = 6 := by decide
      have hnb2 : ∀ w : Fin 12, wow327_adj 2 w → w = 0 ∨ w = 10 := by decide
      have hnb3 : ∀ w : Fin 12, wow327_adj 3 w → w = 0 ∨ w = 10 := by decide
      have hnb4 : ∀ w : Fin 12, wow327_adj 4 w → w = 0 ∨ w = 7 := by decide
      have hnb5 : ∀ w : Fin 12, wow327_adj 5 w → w = 0 ∨ w = 7 := by decide
      have hnb7 : ∀ w : Fin 12, wow327_adj 7 w → w = 1 ∨ w = 4 ∨ w = 5 := by decide
      have hnb8 : ∀ w : Fin 12, wow327_adj 8 w → w = 1 := by decide
      have hnb9 : ∀ w : Fin 12, wow327_adj 9 w → w = 1 := by decide
      have hnb11 : ∀ w : Fin 12, wow327_adj 11 w → w = 1 ∨ w = 6 := by decide
      have h8 : (8 : Fin 12) ∈ D := by
        rcases hdom' 8 with h | ⟨w, hw, h8w⟩
        · exact h
        · rw [hnb8 w h8w] at hw; exact absurd hw h1
      have h9 : (9 : Fin 12) ∈ D := by
        rcases hdom' 9 with h | ⟨w, hw, h9w⟩
        · exact h
        · rw [hnb9 w h9w] at hw; exact absurd hw h1
      let S₀ : Finset (Fin 12) := {8, 9}
      let S₁ : Finset (Fin 12) := {4, 5, 7}
      let S₂ : Finset (Fin 12) := {2, 3, 6, 10, 11}
      let D₀ : Finset (Fin 12) := D ∩ S₀
      let D₁ : Finset (Fin 12) := D ∩ S₁
      let D₂ : Finset (Fin 12) := D ∩ S₂
      have hdisj01 : Disjoint D₀ D₁ :=
        Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right (by decide)
      have hdisj02 : Disjoint D₀ D₂ :=
        Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right (by decide)
      have hdisj12 : Disjoint D₁ D₂ :=
        Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right (by decide)
      have hsum_le : D₀.card + D₁.card + D₂.card ≤ D.card := by
        have hunion_card : (D₀ ∪ D₁ ∪ D₂).card = D₀.card + D₁.card + D₂.card := by
          rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj02, hdisj12⟩),
            Finset.card_union_of_disjoint hdisj01]
        rw [← hunion_card]
        refine Finset.card_le_card ?_
        exact Finset.union_subset
          (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
          Finset.inter_subset_left
      have hD0 : 2 ≤ D₀.card := by
        have hsub : ({(8 : Fin 12), 9} : Finset (Fin 12)) ⊆ D₀ := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨h8, by decide⟩
          · exact Finset.mem_inter.mpr ⟨h9, by decide⟩
        exact (by decide : 2 ≤ ({(8 : Fin 12), 9} : Finset (Fin 12)).card).trans
          (Finset.card_le_card hsub)
      have hD1_ge1 : 1 ≤ D₁.card := by
        rcases hdom' 7 with h7 | ⟨w, hw, h7w⟩
        · exact Finset.card_pos.mpr ⟨7, Finset.mem_inter.mpr ⟨h7, by decide⟩⟩
        · rcases hnb7 w h7w with rfl | rfl | rfl
          · exact absurd hw h1
          · exact Finset.card_pos.mpr ⟨4, Finset.mem_inter.mpr ⟨hw, by decide⟩⟩
          · exact Finset.card_pos.mpr ⟨5, Finset.mem_inter.mpr ⟨hw, by decide⟩⟩
      have hD1_of_not7 : (7 : Fin 12) ∉ D → 2 ≤ D₁.card := by
        intro h7
        have h4 : (4 : Fin 12) ∈ D := by
          rcases hdom' 4 with h | ⟨w, hw, h4w⟩
          · exact h
          · rcases hnb4 w h4w with rfl | rfl
            · exact absurd hw h0
            · exact absurd hw h7
        have h5 : (5 : Fin 12) ∈ D := by
          rcases hdom' 5 with h | ⟨w, hw, h5w⟩
          · exact h
          · rcases hnb5 w h5w with rfl | rfl
            · exact absurd hw h0
            · exact absurd hw h7
        have hsub : ({(4 : Fin 12), 5} : Finset (Fin 12)) ⊆ D₁ := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨h4, by decide⟩
          · exact Finset.mem_inter.mpr ⟨h5, by decide⟩
        exact (by decide : 2 ≤ ({(4 : Fin 12), 5} : Finset (Fin 12)).card).trans
          (Finset.card_le_card hsub)
      have hD2_of_not10 : (10 : Fin 12) ∉ D → 3 ≤ D₂.card := by
        intro h10
        have h2 : (2 : Fin 12) ∈ D := by
          rcases hdom' 2 with h | ⟨w, hw, h2w⟩
          · exact h
          · rcases hnb2 w h2w with rfl | rfl
            · exact absurd hw h0
            · exact absurd hw h10
        have h3 : (3 : Fin 12) ∈ D := by
          rcases hdom' 3 with h | ⟨w, hw, h3w⟩
          · exact h
          · rcases hnb3 w h3w with rfl | rfl
            · exact absurd hw h0
            · exact absurd hw h10
        have h6or11 : (6 : Fin 12) ∈ D ∨ (11 : Fin 12) ∈ D := by
          rcases hdom' 11 with h | ⟨w, hw, h11w⟩
          · exact Or.inr h
          · rcases hnb11 w h11w with rfl | rfl
            · exact absurd hw h1
            · exact Or.inl hw
        rcases h6or11 with h6 | h11
        · have hsub : ({(2 : Fin 12), 3, 6} : Finset (Fin 12)) ⊆ D₂ := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl
            · exact Finset.mem_inter.mpr ⟨h2, by decide⟩
            · exact Finset.mem_inter.mpr ⟨h3, by decide⟩
            · exact Finset.mem_inter.mpr ⟨h6, by decide⟩
          exact (by decide : 3 ≤ ({(2 : Fin 12), 3, 6} : Finset (Fin 12)).card).trans
            (Finset.card_le_card hsub)
        · have hsub : ({(2 : Fin 12), 3, 11} : Finset (Fin 12)) ⊆ D₂ := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl
            · exact Finset.mem_inter.mpr ⟨h2, by decide⟩
            · exact Finset.mem_inter.mpr ⟨h3, by decide⟩
            · exact Finset.mem_inter.mpr ⟨h11, by decide⟩
          exact (by decide : 3 ≤ ({(2 : Fin 12), 3, 11} : Finset (Fin 12)).card).trans
            (Finset.card_le_card hsub)
      have hD2_ge2 : 2 ≤ D₂.card := by
        by_cases h10 : (10 : Fin 12) ∈ D
        · have h6 : (6 : Fin 12) ∉ D := fun h6 =>
            hind' 6 h6 10 h10 (by decide) (by decide)
          have h11 : (11 : Fin 12) ∈ D := by
            rcases hdom' 11 with h | ⟨w, hw, h11w⟩
            · exact h
            · rcases hnb11 w h11w with rfl | rfl
              · exact absurd hw h1
              · exact absurd hw h6
          have hsub : ({(10 : Fin 12), 11} : Finset (Fin 12)) ⊆ D₂ := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact Finset.mem_inter.mpr ⟨h10, by decide⟩
            · exact Finset.mem_inter.mpr ⟨h11, by decide⟩
          exact (by decide : 2 ≤ ({(10 : Fin 12), 11} : Finset (Fin 12)).card).trans
            (Finset.card_le_card hsub)
        · have := hD2_of_not10 h10
          omega
      rcases hdom' 0 with h | ⟨a, ha, h0a⟩
      · exact absurd h h0
      · rcases hnb0 a h0a with rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd ha h1
        · have h10 : (10 : Fin 12) ∉ D := fun h10 => hind' 2 ha 10 h10 (by decide) (by decide)
          have := hD2_of_not10 h10
          omega
        · have h10 : (10 : Fin 12) ∉ D := fun h10 => hind' 3 ha 10 h10 (by decide) (by decide)
          have := hD2_of_not10 h10
          omega
        · have h7 : (7 : Fin 12) ∉ D := fun h7 => hind' 4 ha 7 h7 (by decide) (by decide)
          have := hD1_of_not7 h7
          omega
        · have h7 : (7 : Fin 12) ∉ D := fun h7 => hind' 5 ha 7 h7 (by decide) (by decide)
          have := hD1_of_not7 h7
          omega
        · have h10 : (10 : Fin 12) ∉ D := fun h10 => hind' 6 ha 10 h10 (by decide) (by decide)
          have := hD2_of_not10 h10
          omega

private lemma wow327_indepDominationNumber : wow327_G.indepDominationNumber = 6 := by
  change sInf {n | ∃ D : Finset (Fin 12), wow327_G.IsNIndepDominatingSet n D} = 6
  let D6 : Finset (Fin 12) := {0, 7, 8, 9, 10, 11}
  have hD6 : wow327_G.IsNIndepDominatingSet 6 D6 := by
    refine ⟨?_, ?_, by decide⟩
    · have hind : ∀ a ∈ D6, ∀ b ∈ D6, a ≠ b → ¬ wow327_adj a b := by decide
      intro a ha b hb hne
      exact hind a (Finset.mem_coe.mp ha) b (Finset.mem_coe.mp hb) hne
    · have hdom : ∀ v : Fin 12, v ∈ D6 ∨ ∃ w ∈ D6, wow327_adj v w := by decide
      intro v
      rcases hdom v with hv | ⟨w, hw, hvw⟩
      · exact Or.inl (Finset.mem_coe.mpr hv)
      · exact Or.inr ⟨w, Finset.mem_coe.mpr hw, hvw⟩
  apply le_antisymm
  · exact Nat.sInf_le ⟨D6, hD6⟩
  · refine le_csInf ⟨6, D6, hD6⟩ ?_
    rintro n ⟨D, hind, hdom, rfl⟩
    exact wow327_indepDom_card_ge D hind hdom

private lemma wow327_minimal_of_erase (S : Finset (Fin 12))
    (hdom : ∀ v : Fin 12, ∃ w ∈ S, wow327_adj v w)
    (herase : ∀ x ∈ S, ¬ ∀ v : Fin 12, ∃ w ∈ S.erase x, wow327_adj v w) :
    IsMinimalTotalDominatingSet wow327_G S := by
  refine ⟨hdom, fun T hT hTdom => ?_⟩
  obtain ⟨x, hxS, hxT⟩ := Finset.exists_of_ssubset hT
  refine herase x hxS fun v => ?_
  obtain ⟨w, hwT, hvw⟩ := hTdom v
  exact ⟨w, Finset.mem_erase.mpr ⟨fun h => hxT (h ▸ hwT), hT.subset hwT⟩, hvw⟩

variable {α : Type*} [Fintype α] [DecidableEq α]

theorem conjecture327 :
    ¬ ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (_hG : G.Connected)
      (_h : 3 * G.dominationNumber = G.indepDominationNumber),
      IsWellTotallyDominated G := by
  intro hall
  have hcond : 3 * wow327_G.dominationNumber = wow327_G.indepDominationNumber := by
    rw [wow327_dominationNumber, wow327_indepDominationNumber]
  have hwtd : IsWellTotallyDominated wow327_G :=
    hall (Fin 12) wow327_G wow327_G_connected hcond
  clear hall
  have hS1 : IsMinimalTotalDominatingSet wow327_G {(0 : Fin 12), 1} :=
    wow327_minimal_of_erase {(0 : Fin 12), 1} (by decide) (by decide)
  have hS2 : IsMinimalTotalDominatingSet wow327_G {(1 : Fin 12), 7, 10} :=
    wow327_minimal_of_erase {(1 : Fin 12), 7, 10} (by decide) (by decide)
  have heq : ({(0 : Fin 12), 1} : Finset (Fin 12)).card =
      ({(1 : Fin 12), 7, 10} : Finset (Fin 12)).card := hwtd _ _ hS1 hS2
  exact absurd heq (by decide)

end OpenProofs.WrittenOnTheWallII.GraphConjecture327
