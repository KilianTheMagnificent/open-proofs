import FormalConjectures.WrittenOnTheWallII.GraphConjecture430a

/-!
# `WrittenOnTheWallII.GraphConjecture430a.conjecture430a`

Upstream: `WrittenOnTheWallII.GraphConjecture430a.conjecture430a` (category research solved), `FormalConjectures/WrittenOnTheWallII/GraphConjecture430a.lean` line 64.
Proof idea: Construct the nonuniform clique blow-up `wow430a_G` of `P_7` on `Fin 53` with blob
orders `(1, 4, 12, 19, 12, 4, 1)`: blob `0 = {0}`, `1 = {1..4}`, `2 = {5..16}`, `3 = {17..35}`,
`4 = {36..47}`, `5 = {48..51}`, `6 = {52}`, with distinct vertices adjacent iff their blob indices
differ by at most `1`.
- Every walk changes the blob index by at most `1` per step, while representatives
  `0, 1, 5, 17, 36, 48, 52` inductively realize `edist u v ≤ max(1, |blob u - blob v|)`. Hence
  `wow430a_G` is connected, vertices in blob `3` have eccentricity `3`, and all other vertices
  have eccentricity at least `4`, giving `radius = 3` and `centerFinset ⊆ {v | blob v = 3}`.
- Every vertex in `setNeighborhood wow430a_G (centerFinset wow430a_G)` has blob in `{2, 3, 4}`.
  Any independent set inside it either meets blob `3` (which dominates all other vertices in
  blobs `2, 3, 4`, forcing size `≤ 1`) or maps injectively via `blob` into `{2, 4}` (each blob is
  a clique), giving `indepNum ≤ 2`.
- `{0, 17, 52}` is an independent dominating set of size `3`, while any dominating set must
  contain distinct vertices with blob `≤ 1` (dominating `0`), blob `∈ {2, 3, 4}` (dominating `17`),
  and blob `≥ 5` (dominating `52`), so `indepDominationNumber ≥ 3`.
- The closed neighborhood sizes `deg(v) + 1` on the seven blobs are `5, 17, 35, 43, 35, 17, 5`, so
  `caroWei = 1/5 + 4/17 + 12/35 + 19/43 + 12/35 + 4/17 + 1/5 = 51123/25585 < 2`, whence
  `⌊caroWei - 1⌋ ≤ 0`.
The claimed inequality therefore yields `3 ≤ 2 + 2 * 0 = 2`, contradiction.
-/

open SimpleGraph
open WrittenOnTheWallII.GraphConjecture430a

namespace OpenProofs.WrittenOnTheWallII.GraphConjecture430a

private def wow430a_blob (v : Fin 53) : ℕ :=
  if v.val < 1 then 0
  else if v.val < 5 then 1
  else if v.val < 17 then 2
  else if v.val < 36 then 3
  else if v.val < 48 then 4
  else if v.val < 52 then 5
  else 6

private lemma wow430a_blob_le_six (v : Fin 53) : wow430a_blob v ≤ 6 := by
  unfold wow430a_blob
  split_ifs <;> omega

private def wow430a_rep (k : Fin 7) : Fin 53 :=
  if k.val = 0 then 0
  else if k.val = 1 then 1
  else if k.val = 2 then 5
  else if k.val = 3 then 17
  else if k.val = 4 then 36
  else if k.val = 5 then 48
  else 52

private lemma wow430a_blob_rep : ∀ k : Fin 7, wow430a_blob (wow430a_rep k) = k.val := by
  decide

private def wow430a_adj (u v : Fin 53) : Prop :=
  u ≠ v ∧ wow430a_blob u ≤ wow430a_blob v + 1 ∧ wow430a_blob v ≤ wow430a_blob u + 1

private instance : DecidableRel wow430a_adj := fun u v => by
  unfold wow430a_adj
  infer_instance

private def wow430a_G : SimpleGraph (Fin 53) where
  Adj := wow430a_adj
  symm := ⟨fun _ _ ⟨hne, h1, h2⟩ => ⟨hne.symm, h2, h1⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

private instance : DecidableRel wow430a_G.Adj := inferInstanceAs (DecidableRel wow430a_adj)

private lemma wow430a_walk_blob_bound :
    ∀ {u v : Fin 53} (p : wow430a_G.Walk u v),
      wow430a_blob u ≤ wow430a_blob v + p.length ∧
      wow430a_blob v ≤ wow430a_blob u + p.length := by
  intro u v p
  induction p with
  | nil => exact ⟨by omega, by omega⟩
  | @cons a b c hab q ih =>
    have h1 : wow430a_blob a ≤ wow430a_blob b + 1 := hab.2.1
    have h2 : wow430a_blob b ≤ wow430a_blob a + 1 := hab.2.2
    have hl : (SimpleGraph.Walk.cons hab q).length = q.length + 1 := rfl
    rw [hl]
    omega

private lemma wow430a_le_edist {u v : Fin 53} {k : ℕ}
    (h : wow430a_blob v + k ≤ wow430a_blob u ∨ wow430a_blob u + k ≤ wow430a_blob v) :
    (k : ℕ∞) ≤ wow430a_G.edist u v := by
  rw [SimpleGraph.edist_eq_sInf]
  apply le_sInf
  rintro _ ⟨p, rfl⟩
  have hb := wow430a_walk_blob_bound p
  exact Nat.cast_le.mpr (by omega)

private lemma wow430a_edist_le_of_le :
    ∀ (d : ℕ) (u v : Fin 53), 1 ≤ d →
      wow430a_blob u ≤ wow430a_blob v + d →
      wow430a_blob v ≤ wow430a_blob u + d →
      wow430a_G.edist u v ≤ (d : ℕ∞) := by
  intro d
  induction d with
  | zero => intro _ _ hd; omega
  | succ k ih =>
    intro u v _ h1 h2
    cases k with
    | zero =>
      by_cases huv : u = v
      · subst huv
        rw [SimpleGraph.edist_self]
        decide
      · have hadj : wow430a_G.Adj u v := ⟨huv, h1, h2⟩
        exact SimpleGraph.edist_le (SimpleGraph.Walk.cons hadj .nil)
    | succ k' =>
      by_cases hle : wow430a_blob u ≤ wow430a_blob v + (k' + 1) ∧
          wow430a_blob v ≤ wow430a_blob u + (k' + 1)
      · exact (ih u v (by omega) hle.1 hle.2).trans (Nat.cast_le.mpr (by omega))
      · by_cases hlt : wow430a_blob u < wow430a_blob v
        · have hbv : wow430a_blob v ≤ 6 := wow430a_blob_le_six v
          let w : Fin 53 := wow430a_rep ⟨wow430a_blob u + 1, by omega⟩
          have hbw : wow430a_blob w = wow430a_blob u + 1 :=
            wow430a_blob_rep ⟨wow430a_blob u + 1, by omega⟩
          have huw : u ≠ w := fun h => by rw [h] at hbw; omega
          have hadj : wow430a_G.Adj u w := ⟨huw, by omega, by omega⟩
          have hd1 : wow430a_G.edist u w ≤ ((1 : ℕ) : ℕ∞) :=
            SimpleGraph.edist_le (SimpleGraph.Walk.cons hadj .nil)
          have hd2 : wow430a_G.edist w v ≤ ((k' + 1 : ℕ) : ℕ∞) :=
            ih w v (by omega) (by omega) (by omega)
          calc wow430a_G.edist u v
              ≤ wow430a_G.edist u w + wow430a_G.edist w v := wow430a_G.edist_triangle
            _ ≤ ((1 : ℕ) : ℕ∞) + ((k' + 1 : ℕ) : ℕ∞) := add_le_add hd1 hd2
            _ = ((k' + 1 + 1 : ℕ) : ℕ∞) := by
                rw [← Nat.cast_add, add_comm 1 (k' + 1)]
        · have hbu : wow430a_blob u ≤ 6 := wow430a_blob_le_six u
          let w : Fin 53 := wow430a_rep ⟨wow430a_blob v + 1, by omega⟩
          have hbw : wow430a_blob w = wow430a_blob v + 1 :=
            wow430a_blob_rep ⟨wow430a_blob v + 1, by omega⟩
          have hvw : v ≠ w := fun h => by rw [h] at hbw; omega
          have hadj : wow430a_G.Adj v w := ⟨hvw, by omega, by omega⟩
          have hd1 : wow430a_G.edist v w ≤ ((1 : ℕ) : ℕ∞) :=
            SimpleGraph.edist_le (SimpleGraph.Walk.cons hadj .nil)
          have hd2 : wow430a_G.edist w u ≤ ((k' + 1 : ℕ) : ℕ∞) :=
            ih w u (by omega) (by omega) (by omega)
          rw [SimpleGraph.edist_comm]
          calc wow430a_G.edist v u
              ≤ wow430a_G.edist v w + wow430a_G.edist w u := wow430a_G.edist_triangle
            _ ≤ ((1 : ℕ) : ℕ∞) + ((k' + 1 : ℕ) : ℕ∞) := add_le_add hd1 hd2
            _ = ((k' + 1 + 1 : ℕ) : ℕ∞) := by
                rw [← Nat.cast_add, add_comm 1 (k' + 1)]

private lemma wow430a_G_connected : wow430a_G.Connected :=
  SimpleGraph.Connected.mk fun u v =>
    SimpleGraph.reachable_of_edist_ne_top fun htop => by
      have hbu := wow430a_blob_le_six u
      have hbv := wow430a_blob_le_six v
      have h := wow430a_edist_le_of_le 6 u v (by omega) (by omega) (by omega)
      rw [htop] at h
      exact absurd h (by decide)

private lemma wow430a_eccent_three {u : Fin 53} (hu : wow430a_blob u = 3) :
    wow430a_G.eccent u = 3 := by
  apply le_antisymm
  · rw [SimpleGraph.eccent_le_iff]
    intro v
    have hbv := wow430a_blob_le_six v
    have h := wow430a_edist_le_of_le 3 u v (by omega) (by omega) (by omega)
    rw [Nat.cast_ofNat] at h
    exact h
  · have h0 : wow430a_blob (0 : Fin 53) = 0 := by decide
    have hle : ((3 : ℕ) : ℕ∞) ≤ wow430a_G.edist u (0 : Fin 53) :=
      wow430a_le_edist (Or.inl (by omega))
    rw [Nat.cast_ofNat] at hle
    exact hle.trans SimpleGraph.edist_le_eccent

private lemma wow430a_eccent_ge_four {u : Fin 53} (hu : wow430a_blob u ≠ 3) :
    (4 : ℕ∞) ≤ wow430a_G.eccent u := by
  by_cases hlt : wow430a_blob u < 3
  · have h52 : wow430a_blob (52 : Fin 53) = 6 := by decide
    have hle : ((4 : ℕ) : ℕ∞) ≤ wow430a_G.edist u (52 : Fin 53) :=
      wow430a_le_edist (Or.inr (by omega))
    rw [Nat.cast_ofNat] at hle
    exact hle.trans SimpleGraph.edist_le_eccent
  · have h0 : wow430a_blob (0 : Fin 53) = 0 := by decide
    have hle : ((4 : ℕ) : ℕ∞) ≤ wow430a_G.edist u (0 : Fin 53) :=
      wow430a_le_edist (Or.inl (by omega))
    rw [Nat.cast_ofNat] at hle
    exact hle.trans SimpleGraph.edist_le_eccent

private lemma wow430a_radius : wow430a_G.radius = 3 := by
  apply le_antisymm
  · have h17 : wow430a_blob (17 : Fin 53) = 3 := by decide
    exact SimpleGraph.radius_le_eccent.trans (wow430a_eccent_three h17).le
  · obtain ⟨w, hw⟩ := wow430a_G.exists_eccent_eq_radius
    rw [← hw]
    by_cases h3 : wow430a_blob w = 3
    · exact (wow430a_eccent_three h3).ge
    · exact (by decide : (3 : ℕ∞) ≤ 4).trans (wow430a_eccent_ge_four h3)

private lemma wow430a_mem_center {v : Fin 53}
    (hv : v ∈ centerFinset wow430a_G) : wow430a_blob v = 3 := by
  dsimp only [centerFinset] at hv
  have heq : wow430a_G.eccent v = wow430a_G.radius := (Finset.mem_filter.mp hv).2
  rw [wow430a_radius] at heq
  by_contra hne
  have h4 := wow430a_eccent_ge_four hne
  rw [heq] at h4
  exact absurd h4 (by decide)

private lemma wow430a_mem_setNeighborhood_blob {v : Fin 53}
    (hv : v ∈ setNeighborhood wow430a_G (centerFinset wow430a_G)) :
    wow430a_blob v = 2 ∨ wow430a_blob v = 3 ∨ wow430a_blob v = 4 := by
  dsimp only [setNeighborhood] at hv
  rw [@Finset.mem_filter] at hv
  obtain ⟨u, hu, hadj⟩ := hv.2
  have hbu : wow430a_blob u = 3 := wow430a_mem_center hu
  have h1 : wow430a_blob u ≤ wow430a_blob v + 1 := hadj.2.1
  have h2 : wow430a_blob v ≤ wow430a_blob u + 1 := hadj.2.2
  omega

private lemma wow430a_centerNbr_indepNum_le :
    (wow430a_G.induce
      (setNeighborhood wow430a_G (centerFinset wow430a_G) : Set (Fin 53))).indepNum ≤ 2 := by
  let N : Set (Fin 53) := (setNeighborhood wow430a_G (centerFinset wow430a_G) : Set (Fin 53))
  obtain ⟨s, hs⟩ := (wow430a_G.induce N).exists_isNIndepSet_indepNum
  rw [← hs.card_eq]
  have hind : (wow430a_G.induce N).IsIndepSet (s : Set ↥N) := hs.isIndepSet
  by_cases h3 : ∃ x ∈ s, wow430a_blob x.1 = 3
  · obtain ⟨x, hx, hbx⟩ := h3
    have hle1 : s.card ≤ 1 := Finset.card_le_one_iff.mpr fun {a b} ha hb => by
      have hax : a = x := by
        by_contra hne
        have hba := wow430a_mem_setNeighborhood_blob (Finset.mem_coe.mp a.2)
        have hadj : wow430a_adj a.1 x.1 :=
          ⟨fun e => hne (Subtype.ext e), by omega, by omega⟩
        exact hind (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hx) hne hadj
      have hbx' : b = x := by
        by_contra hne
        have hbb := wow430a_mem_setNeighborhood_blob (Finset.mem_coe.mp b.2)
        have hadj : wow430a_adj b.1 x.1 :=
          ⟨fun e => hne (Subtype.ext e), by omega, by omega⟩
        exact hind (Finset.mem_coe.mpr hb) (Finset.mem_coe.mpr hx) hne hadj
      exact hax.trans hbx'.symm
    omega
  · have hle2 : s.card ≤ ({2, 4} : Finset ℕ).card :=
      Finset.card_le_card_of_injOn (fun x : ↥N => wow430a_blob x.1)
        (fun x hx => by
          have hmem : x ∈ s := Finset.mem_coe.mp hx
          have hbx := wow430a_mem_setNeighborhood_blob (Finset.mem_coe.mp x.2)
          have hne3 : wow430a_blob x.1 ≠ 3 := fun e => h3 ⟨x, hmem, e⟩
          simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
          omega)
        (fun a ha b hb heq => by
          dsimp only at heq
          by_contra hne
          have hadj : wow430a_adj a.1 b.1 :=
            ⟨fun e => hne (Subtype.ext e), by omega, by omega⟩
          exact hind ha hb hne hadj)
    have hc2 : ({2, 4} : Finset ℕ).card = 2 := by decide
    omega

private lemma wow430a_indepDominationNumber_ge :
    3 ≤ wow430a_G.indepDominationNumber := by
  change 3 ≤ sInf {n | ∃ D : Finset (Fin 53), wow430a_G.IsNIndepDominatingSet n D}
  apply le_csInf
  · let D₀ : Finset (Fin 53) := {0, 17, 52}
    refine ⟨3, D₀, ⟨?_, ?_, by decide⟩⟩
    · have hall : ∀ a ∈ D₀, ∀ b ∈ D₀, a ≠ b → ¬ wow430a_adj a b := by decide
      intro a ha b hb hne
      exact hall a (Finset.mem_coe.mp ha) b (Finset.mem_coe.mp hb) hne
    · intro v
      have hbv := wow430a_blob_le_six v
      by_cases h1 : wow430a_blob v ≤ 1
      · by_cases hv : v = 0
        · exact Or.inl (by subst hv; simp [D₀])
        · have hb0 : wow430a_blob (0 : Fin 53) = 0 := by decide
          exact Or.inr ⟨0, by simp [D₀], ⟨hv, by omega, by omega⟩⟩
      · by_cases h4 : wow430a_blob v ≤ 4
        · by_cases hv : v = 17
          · exact Or.inl (by subst hv; simp [D₀])
          · have hb17 : wow430a_blob (17 : Fin 53) = 3 := by decide
            exact Or.inr ⟨17, by simp [D₀], ⟨hv, by omega, by omega⟩⟩
        · by_cases hv : v = 52
          · exact Or.inl (by subst hv; simp [D₀])
          · have hb52 : wow430a_blob (52 : Fin 53) = 6 := by decide
            exact Or.inr ⟨52, by simp [D₀], ⟨hv, by omega, by omega⟩⟩
  · rintro n ⟨D, hD⟩
    rw [← hD.card_eq]
    have hdom := hD.isDominating
    have h0 : ∃ a ∈ D, wow430a_blob a ≤ 1 := by
      have hb0 : wow430a_blob (0 : Fin 53) = 0 := by decide
      rcases hdom 0 with h | ⟨a, ha, hadj⟩
      · exact ⟨0, Finset.mem_coe.mp h, by omega⟩
      · exact ⟨a, Finset.mem_coe.mp ha, by have := hadj.2.2; omega⟩
    have h52 : ∃ b ∈ D, 5 ≤ wow430a_blob b := by
      have hb52 : wow430a_blob (52 : Fin 53) = 6 := by decide
      rcases hdom 52 with h | ⟨b, hb, hadj⟩
      · exact ⟨52, Finset.mem_coe.mp h, by omega⟩
      · exact ⟨b, Finset.mem_coe.mp hb, by have := hadj.2.1; omega⟩
    have h17 : ∃ c ∈ D, 2 ≤ wow430a_blob c ∧ wow430a_blob c ≤ 4 := by
      have hb17 : wow430a_blob (17 : Fin 53) = 3 := by decide
      rcases hdom 17 with h | ⟨c, hc, hadj⟩
      · exact ⟨17, Finset.mem_coe.mp h, by omega, by omega⟩
      · exact ⟨c, Finset.mem_coe.mp hc, by have := hadj.2.1; omega, by have := hadj.2.2; omega⟩
    obtain ⟨a, ha, hba⟩ := h0
    obtain ⟨b, hb, hbb⟩ := h52
    obtain ⟨c, hc, hbc1, hbc2⟩ := h17
    have hab : a ≠ b := fun h => by subst h; omega
    have hac : a ≠ c := fun h => by subst h; omega
    have hbc : b ≠ c := fun h => by subst h; omega
    have hsub : ({a, b, c} : Finset (Fin 53)) ⊆ D := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hcard3 : ({a, b, c} : Finset (Fin 53)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hbc]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hab, hac⟩
    exact hcard3 ▸ Finset.card_le_card hsub

private lemma wow430a_card_interval (a b : ℕ) (hb : b ≤ 53) :
    (Finset.univ.filter fun w : Fin 53 => a ≤ w.val ∧ w.val < b).card = b - a := by
  have hbij : (Finset.univ.filter fun w : Fin 53 => a ≤ w.val ∧ w.val < b).card =
      (Finset.Ico a b).card :=
    Finset.card_bij (fun w _ => w.val)
      (fun _ hw => Finset.mem_Ico.mpr (Finset.mem_filter.mp hw).2)
      (fun _ _ _ _ h => Fin.ext h)
      (fun n hn => by
        have h := Finset.mem_Ico.mp hn
        exact ⟨⟨n, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩)
  rw [hbij, Nat.card_Ico]

private def wow430a_deg1 (v : Fin 53) : ℕ :=
  if v.val < 1 then 5
  else if v.val < 5 then 17
  else if v.val < 17 then 35
  else if v.val < 36 then 43
  else if v.val < 48 then 35
  else if v.val < 52 then 17
  else 5

private lemma wow430a_degree_add_one (v : Fin 53) :
    wow430a_G.degree v + 1 = wow430a_deg1 v := by
  let cN : Finset (Fin 53) := Finset.univ.filter fun w : Fin 53 =>
    wow430a_blob v ≤ wow430a_blob w + 1 ∧ wow430a_blob w ≤ wow430a_blob v + 1
  have hvcN : v ∈ cN := Finset.mem_filter.mpr ⟨Finset.mem_univ v, by omega, by omega⟩
  have hnbr : wow430a_G.neighborFinset v = cN.erase v := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase, cN,
      Finset.mem_filter, Finset.mem_univ, true_and]
    change wow430a_adj v w ↔ w ≠ v ∧
      (wow430a_blob v ≤ wow430a_blob w + 1 ∧ wow430a_blob w ≤ wow430a_blob v + 1)
    unfold wow430a_adj
    exact ⟨fun ⟨hne, h⟩ => ⟨hne.symm, h⟩, fun ⟨hne, h⟩ => ⟨hne.symm, h⟩⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnbr,
    Finset.card_erase_of_mem hvcN, Nat.sub_add_cancel (Finset.card_pos.mpr ⟨v, hvcN⟩)]
  have hint : ∀ a b : ℕ, b ≤ 53 →
      (∀ w : Fin 53,
        (wow430a_blob v ≤ wow430a_blob w + 1 ∧ wow430a_blob w ≤ wow430a_blob v + 1) ↔
        (a ≤ w.val ∧ w.val < b)) →
      cN.card = b - a := by
    intro a b hb hiff
    have heq : cN = Finset.univ.filter fun w : Fin 53 => a ≤ w.val ∧ w.val < b := by
      ext w
      simp only [cN, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hiff w
    rw [heq, wow430a_card_interval a b hb]
  unfold wow430a_deg1
  split_ifs with h0 h1 h2 h3 h4 h5
  · have hbv : wow430a_blob v = 0 := by unfold wow430a_blob; rw [if_pos h0]
    exact hint 0 5 (by omega) fun w => by
      rw [hbv]; unfold wow430a_blob; split_ifs <;> omega
  · have hbv : wow430a_blob v = 1 := by unfold wow430a_blob; rw [if_neg h0, if_pos h1]
    exact hint 0 17 (by omega) fun w => by
      rw [hbv]; unfold wow430a_blob; split_ifs <;> omega
  · have hbv : wow430a_blob v = 2 := by
      unfold wow430a_blob; rw [if_neg h0, if_neg h1, if_pos h2]
    exact hint 1 36 (by omega) fun w => by
      rw [hbv]; unfold wow430a_blob; split_ifs <;> omega
  · have hbv : wow430a_blob v = 3 := by
      unfold wow430a_blob; rw [if_neg h0, if_neg h1, if_neg h2, if_pos h3]
    exact hint 5 48 (by omega) fun w => by
      rw [hbv]; unfold wow430a_blob; split_ifs <;> omega
  · have hbv : wow430a_blob v = 4 := by
      unfold wow430a_blob; rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_pos h4]
    exact hint 17 52 (by omega) fun w => by
      rw [hbv]; unfold wow430a_blob; split_ifs <;> omega
  · have hbv : wow430a_blob v = 5 := by
      unfold wow430a_blob; rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_pos h5]
    exact hint 36 53 (by omega) fun w => by
      rw [hbv]; have := w.isLt; unfold wow430a_blob; split_ifs <;> omega
  · have hbv : wow430a_blob v = 6 := by
      unfold wow430a_blob; rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5]
    exact hint 48 53 (by omega) fun w => by
      rw [hbv]; have := w.isLt; unfold wow430a_blob; split_ifs <;> omega

private lemma wow430a_sum_split (f : Fin 53 → ℚ) (a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) :
    ∑ w ∈ Finset.univ.filter (fun w : Fin 53 => a ≤ w.val ∧ w.val < c), f w =
    ∑ w ∈ Finset.univ.filter (fun w : Fin 53 => a ≤ w.val ∧ w.val < b), f w +
    ∑ w ∈ Finset.univ.filter (fun w : Fin 53 => b ≤ w.val ∧ w.val < c), f w := by
  rw [← Finset.sum_union]
  · congr 1
    ext w
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  · rw [Finset.disjoint_left]
    intro w h1 h2
    have := (Finset.mem_filter.mp h1).2
    have := (Finset.mem_filter.mp h2).2
    omega

private lemma wow430a_sum_const (f : Fin 53 → ℚ) (a b : ℕ) (q : ℚ) (hb : b ≤ 53)
    (hf : ∀ w : Fin 53, a ≤ w.val → w.val < b → f w = q) :
    ∑ w ∈ Finset.univ.filter (fun w : Fin 53 => a ≤ w.val ∧ w.val < b), f w =
    ((b - a : ℕ) : ℚ) * q := by
  rw [Finset.sum_congr rfl (fun w hw =>
        hf w (Finset.mem_filter.mp hw).2.1 (Finset.mem_filter.mp hw).2.2),
    Finset.sum_const, wow430a_card_interval a b hb, nsmul_eq_mul]

private lemma wow430a_caroWei_lt_two : caroWei wow430a_G < 2 := by
  change ∑ v : Fin 53, (1 : ℚ) / ((wow430a_G.degree v + 1 : ℕ) : ℚ) < 2
  let f : Fin 53 → ℚ := fun v => (1 : ℚ) / ((wow430a_deg1 v : ℕ) : ℚ)
  have hf_eq : ∑ v : Fin 53, (1 : ℚ) / ((wow430a_G.degree v + 1 : ℕ) : ℚ) =
      ∑ v ∈ Finset.univ.filter (fun w : Fin 53 => 0 ≤ w.val ∧ w.val < 53), f v := by
    have huniv : (Finset.univ : Finset (Fin 53)) =
        Finset.univ.filter (fun w : Fin 53 => 0 ≤ w.val ∧ w.val < 53) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, true_iff]
      exact ⟨Nat.zero_le _, w.isLt⟩
    rw [← huniv]
    exact Finset.sum_congr rfl fun v _ => by
      dsimp only [f]
      rw [wow430a_degree_add_one v]
  rw [hf_eq,
    wow430a_sum_split f 0 1 53 (by omega) (by omega),
    wow430a_sum_split f 1 5 53 (by omega) (by omega),
    wow430a_sum_split f 5 17 53 (by omega) (by omega),
    wow430a_sum_split f 17 36 53 (by omega) (by omega),
    wow430a_sum_split f 36 48 53 (by omega) (by omega),
    wow430a_sum_split f 48 52 53 (by omega) (by omega)]
  rw [wow430a_sum_const f 0 1 (1 / 5) (by omega) (fun w _ h => by
        dsimp only [f, wow430a_deg1]; rw [if_pos h]; norm_num),
    wow430a_sum_const f 1 5 (1 / 17) (by omega) (fun w h1 h2 => by
        dsimp only [f, wow430a_deg1]; rw [if_neg (by omega), if_pos h2]; norm_num),
    wow430a_sum_const f 5 17 (1 / 35) (by omega) (fun w h1 h2 => by
        dsimp only [f, wow430a_deg1]
        rw [if_neg (by omega), if_neg (by omega), if_pos h2]; norm_num),
    wow430a_sum_const f 17 36 (1 / 43) (by omega) (fun w h1 h2 => by
        dsimp only [f, wow430a_deg1]
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h2]; norm_num),
    wow430a_sum_const f 36 48 (1 / 35) (by omega) (fun w h1 h2 => by
        dsimp only [f, wow430a_deg1]
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_pos h2]; norm_num),
    wow430a_sum_const f 48 52 (1 / 17) (by omega) (fun w h1 h2 => by
        dsimp only [f, wow430a_deg1]
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_pos h2]; norm_num),
    wow430a_sum_const f 52 53 (1 / 5) (by omega) (fun w h1 _ => by
        dsimp only [f, wow430a_deg1]
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_neg (by omega)]; norm_num)]
  norm_num

theorem conjecture430a :
    ¬ ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → 3 < Fintype.card V →
        (G.indepDominationNumber : ℤ) ≤
          ((G.induce
            (setNeighborhood G (centerFinset G) : Set V)).indepNum : ℤ) +
            2 * ⌊caroWei G - 1⌋ := by
  intro hall
  have hcard : 3 < Fintype.card (Fin 53) := by
    rw [Fintype.card_fin]
    omega
  have hbound := hall (Fin 53) wow430a_G wow430a_G_connected hcard
  clear hall
  have hi : (3 : ℤ) ≤ (wow430a_G.indepDominationNumber : ℤ) := by
    have h : ((3 : ℕ) : ℤ) ≤ (wow430a_G.indepDominationNumber : ℤ) :=
      Nat.cast_le.mpr wow430a_indepDominationNumber_ge
    rw [Nat.cast_ofNat] at h
    exact h
  have ha : ((wow430a_G.induce
      (setNeighborhood wow430a_G (centerFinset wow430a_G) : Set (Fin 53))).indepNum : ℤ) ≤ 2 := by
    have h : ((wow430a_G.induce
        (setNeighborhood wow430a_G (centerFinset wow430a_G) : Set (Fin 53))).indepNum : ℤ) ≤
        ((2 : ℕ) : ℤ) :=
      Nat.cast_le.mpr wow430a_centerNbr_indepNum_le
    rw [Nat.cast_ofNat] at h
    exact h
  have hcw : caroWei wow430a_G - 1 < ((1 : ℤ) : ℚ) := by
    have hlt : caroWei wow430a_G < 2 := wow430a_caroWei_lt_two
    rw [Int.cast_one]
    linarith only [hlt]
  have hfl : ⌊caroWei wow430a_G - 1⌋ < (1 : ℤ) := Int.floor_lt.mpr hcw
  have hfl0 : ⌊caroWei wow430a_G - 1⌋ ≤ 0 := by omega
  linarith only [hbound, hi, ha, hfl0]

end OpenProofs.WrittenOnTheWallII.GraphConjecture430a
