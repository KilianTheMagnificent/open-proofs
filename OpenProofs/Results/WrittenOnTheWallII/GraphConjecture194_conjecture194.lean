import FormalConjectures.WrittenOnTheWallII.GraphConjecture194

/-!
# `WrittenOnTheWallII.GraphConjecture194.conjecture194`

Upstream: `WrittenOnTheWallII.GraphConjecture194.conjecture194` (category research solved), `FormalConjectures/WrittenOnTheWallII/GraphConjecture194.lean` line 57.
Proof idea: Construct the 18-vertex connected graph `wow194_G` on `Fin 18` consisting of a clique
`K = {0..10}`, an independent set `M = {11..14}` complete to `K`, and three pendant leaves
`15, 16, 17` attached to `11, 12, 14` respectively.
- Any independent set `s` has `|s| ≤ 4`: if `s ∩ K ≠ ∅`, `s` meets `K` in at most 1 vertex,
  misses all of `M`, and meets `{15, 16, 17}` in at most 3 vertices; if `s ∩ K = ∅`, `s` takes
  at most 1 vertex from each of the four sets `{11, 15}`, `{12, 16}`, `{13}`, `{14, 17}`. Thus
  `wow194_G.indepNum ≤ 4`.
- Explicit neighborhood independent sets (`M` of size 4 for each `v ∈ K`; `{0, 15}`, `{0, 16}`,
  `{0}`, `{0, 17}` for `11..14`; `{11}`, `{12}`, `{14}` for `15..17`) sum to `54`, giving
  `averageIndepNeighbors wow194_G ≥ 54 / 18 = 3`, so `indepNum ≤ 4 ≤ 1 + averageIndepNeighbors`.
- Every vertex of degree at most 1 in a Hamiltonian path must be one of its two endpoints, so the
  three distinct leaves `15, 16, 17` rule out any Hamiltonian path.
-/

open SimpleGraph
open WrittenOnTheWallII.GraphConjecture194

namespace OpenProofs.WrittenOnTheWallII.GraphConjecture194

theorem wow194_eq_endpoints_of_isPath_of_deg_le_one {β : Type*} {G : SimpleGraph β}
    {x : β} (huniq : ∀ y z, G.Adj x y → G.Adj x z → y = z)
    {a b : β} (p : G.Walk a b) (hp : p.IsPath) (hx : x ∈ p.support) :
    x = a ∨ x = b := by
  induction p with
  | nil =>
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
    exact Or.inl hx
  | @cons u v w huv q ih =>
    by_cases hxu : x = u
    · exact Or.inl hxu
    · right
      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
      have hxq : x ∈ q.support := hx.resolve_left hxu
      obtain ⟨hq_path, hu_notMem⟩ := (SimpleGraph.Walk.cons_isPath_iff huv q).mp hp
      rcases ih hq_path hxq with rfl | hxw
      · cases q with
        | nil => rfl
        | @cons _ d _ hxd r =>
          have hud : u = d := huniq u d huv.symm hxd
          subst hud
          rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hu_notMem
          exact absurd (Or.inr r.start_mem_support) hu_notMem
      · exact hxw

theorem wow194_not_exists_hamiltonian_of_three_leaves {β : Type*} [DecidableEq β]
    {G : SimpleGraph β} {x₁ x₂ x₃ : β}
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃)
    (hu₁ : ∀ y z, G.Adj x₁ y → G.Adj x₁ z → y = z)
    (hu₂ : ∀ y z, G.Adj x₂ y → G.Adj x₂ z → y = z)
    (hu₃ : ∀ y z, G.Adj x₃ y → G.Adj x₃ z → y = z) :
    ¬ ∃ a b : β, ∃ p : G.Walk a b, p.IsHamiltonian := by
  rintro ⟨a, b, p, hp⟩
  have hp_path : p.IsPath := hp.isPath
  have h1 := wow194_eq_endpoints_of_isPath_of_deg_le_one hu₁ p hp_path (hp.mem_support x₁)
  have h2 := wow194_eq_endpoints_of_isPath_of_deg_le_one hu₂ p hp_path (hp.mem_support x₂)
  have h3 := wow194_eq_endpoints_of_isPath_of_deg_le_one hu₃ p hp_path (hp.mem_support x₃)
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3
  · exact h12 (h1.trans h2.symm)
  · exact h12 (h1.trans h2.symm)
  · exact h13 (h1.trans h3.symm)
  · exact h23 (h2.trans h3.symm)
  · exact h23 (h2.trans h3.symm)
  · exact h13 (h1.trans h3.symm)
  · exact h12 (h1.trans h2.symm)
  · exact h12 (h1.trans h2.symm)

theorem wow194_indepNeighborsCard_ge {β : Type*} [Fintype β] [DecidableEq β]
    (G : SimpleGraph β) (v : β) (s : Finset β)
    (hsub : ∀ w ∈ s, G.Adj v w)
    (hind : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → ¬ G.Adj a b) :
    s.card ≤ indepNeighborsCard G v := by
  change s.card ≤ (G.induce (G.neighborSet v)).indepNum
  let t : Finset ↥(G.neighborSet v) :=
    s.attach.image fun x => ⟨x.1, hsub x.1 x.2⟩
  have ht_card : t.card = s.card := by
    rw [Finset.card_image_of_injective, Finset.card_attach]
    intro x y hxy
    exact Subtype.ext (congrArg (fun z : ↥(G.neighborSet v) => z.1) hxy)
  have ht_indep : (G.induce (G.neighborSet v)).IsIndepSet (t : Set _) := by
    intro a ha b hb hne
    rcases Finset.mem_image.mp (Finset.mem_coe.mp ha) with ⟨x, _, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hb) with ⟨y, _, rfl⟩
    have hxy : x.1 ≠ y.1 := fun h => hne (Subtype.ext h)
    exact hind x.1 x.2 y.1 y.2 hxy
  have hle := SimpleGraph.IsIndepSet.card_le_indepNum ht_indep
  rw [ht_card] at hle
  exact hle

private def wow194_dir (u v : Fin 18) : Prop :=
  (u.val < 11 ∧ v.val < 11 ∧ u.val < v.val) ∨
  (u.val < 11 ∧ 11 ≤ v.val ∧ v.val ≤ 14) ∨
  (u.val = 11 ∧ v.val = 15) ∨
  (u.val = 12 ∧ v.val = 16) ∨
  (u.val = 14 ∧ v.val = 17)

private instance : DecidableRel wow194_dir := fun u v => by
  unfold wow194_dir
  infer_instance

private def wow194_adj (u v : Fin 18) : Prop :=
  wow194_dir u v ∨ wow194_dir v u

private instance : DecidableRel wow194_adj := fun u v => by
  unfold wow194_adj
  infer_instance

private def wow194_G : SimpleGraph (Fin 18) where
  Adj := wow194_adj
  symm := ⟨fun _ _ h => by
    rcases h with h | h
    · exact Or.inr h
    · exact Or.inl h⟩
  loopless := ⟨fun u h => by
    have hdir : ∀ x : Fin 18, ¬ wow194_dir x x := by decide
    rcases h with h | h <;> exact hdir u h⟩

private instance : DecidableRel wow194_G.Adj := inferInstanceAs (DecidableRel wow194_adj)

private lemma wow194_G_connected : wow194_G.Connected :=
  SimpleGraph.Connected.mk fun u v => by
    have h0 : ∀ w : Fin 18, 1 ≤ w.val → w.val ≤ 14 → wow194_adj w 0 := by decide
    have hreach0 : ∀ w : Fin 18, wow194_G.Reachable w (0 : Fin 18) := by
      intro w
      by_cases hw0 : w = 0
      · subst hw0
        exact SimpleGraph.Reachable.refl _
      · by_cases hw14 : w.val ≤ 14
        · have hpos : 1 ≤ w.val := by
            have hne : w.val ≠ 0 := fun h => hw0 (Fin.ext h)
            omega
          exact SimpleGraph.Adj.reachable (show wow194_G.Adj w 0 from h0 w hpos hw14)
        · have hw_cases : w = 15 ∨ w = 16 ∨ w = 17 := by
            have := w.isLt
            have hval : w.val = 15 ∨ w.val = 16 ∨ w.val = 17 := by omega
            rcases hval with h | h | h
            · exact Or.inl (Fin.ext h)
            · exact Or.inr (Or.inl (Fin.ext h))
            · exact Or.inr (Or.inr (Fin.ext h))
          rcases hw_cases with rfl | rfl | rfl
          · exact (SimpleGraph.Adj.reachable (show wow194_G.Adj 15 11 from by decide)).trans
              (SimpleGraph.Adj.reachable (show wow194_G.Adj 11 0 from by decide))
          · exact (SimpleGraph.Adj.reachable (show wow194_G.Adj 16 12 from by decide)).trans
              (SimpleGraph.Adj.reachable (show wow194_G.Adj 12 0 from by decide))
          · exact (SimpleGraph.Adj.reachable (show wow194_G.Adj 17 14 from by decide)).trans
              (SimpleGraph.Adj.reachable (show wow194_G.Adj 14 0 from by decide))
    exact (hreach0 u).trans (hreach0 v).symm

private lemma wow194_indepNum_le : wow194_G.indepNum ≤ 4 := by
  change sSup {n | ∃ s, wow194_G.IsNIndepSet n s} ≤ 4
  apply csSup_le
  · exact ⟨0, ∅, ⟨by simp [SimpleGraph.IsIndepSet], rfl⟩⟩
  · rintro n ⟨s, hs⟩
    rw [← hs.card_eq]
    have hind : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → ¬ wow194_adj a b := fun a ha b hb hne =>
      hs.isIndepSet (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb) hne
    let K : Finset (Fin 18) := s.filter fun v => v.val < 11
    rcases K.eq_empty_or_nonempty with hK_empty | ⟨k, hk⟩
    · have hpair : ∀ a b : Fin 18, wow194_adj a b → (s ∩ {a, b}).card ≤ 1 := by
        intro a b hab
        refine Finset.card_le_one_iff.mpr fun {x y} hx hy => ?_
        by_contra hne
        rcases Finset.mem_inter.mp hx with ⟨hxs, hxab⟩
        rcases Finset.mem_inter.mp hy with ⟨hys, hyab⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxab hyab
        rcases hxab with rfl | rfl <;> rcases hyab with rfl | rfl
        · exact hne rfl
        · exact hind _ hxs _ hys hne hab
        · exact hind _ hxs _ hys hne (wow194_G.symm.symm _ _ hab)
        · exact hne rfl
      have hsub : s ⊆ (s ∩ {(11 : Fin 18), 15}) ∪ (s ∩ {12, 16}) ∪ (s ∩ {13}) ∪ (s ∩ {14, 17}) := by
        intro v hv
        have hv11 : 11 ≤ v.val := by
          by_contra hlt
          have hvK : v ∈ K := Finset.mem_filter.mpr ⟨hv, by omega⟩
          rw [hK_empty] at hvK
          exact Finset.notMem_empty v hvK
        have hv_lt : v.val < 18 := v.isLt
        have hval : v = 11 ∨ v = 12 ∨ v = 13 ∨ v = 14 ∨ v = 15 ∨ v = 16 ∨ v = 17 := by
          have : v.val = 11 ∨ v.val = 12 ∨ v.val = 13 ∨ v.val = 14 ∨
              v.val = 15 ∨ v.val = 16 ∨ v.val = 17 := by omega
          rcases this with h | h | h | h | h | h | h
          · exact Or.inl (Fin.ext h)
          · exact Or.inr (Or.inl (Fin.ext h))
          · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
          · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h)))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Fin.ext h))))))
        rcases hval with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [hv]
      have h1 := hpair 11 15 (by decide)
      have h2 := hpair 12 16 (by decide)
      have h3 : (s ∩ {(13 : Fin 18)}).card ≤ 1 :=
        (Finset.card_le_card Finset.inter_subset_right).trans (by decide)
      have h4 := hpair 14 17 (by decide)
      have hu0 := Finset.card_le_card hsub
      have hu1 := Finset.card_union_le
        ((s ∩ {(11 : Fin 18), 15}) ∪ (s ∩ {12, 16}) ∪ (s ∩ {13})) (s ∩ {14, 17})
      have hu2 := Finset.card_union_le
        ((s ∩ {(11 : Fin 18), 15}) ∪ (s ∩ {12, 16})) (s ∩ {13})
      have hu3 := Finset.card_union_le (s ∩ {(11 : Fin 18), 15}) (s ∩ {12, 16})
      omega
    · rcases Finset.mem_filter.mp hk with ⟨hks, hk11⟩
      have hK_le1 : K.card ≤ 1 := by
        refine Finset.card_le_one_iff.mpr fun {x y} hx hy => ?_
        by_contra hne
        rcases Finset.mem_filter.mp hx with ⟨hxs, hx11⟩
        rcases Finset.mem_filter.mp hy with ⟨hys, hy11⟩
        have hval : x.val ≠ y.val := fun h => hne (Fin.ext h)
        rcases lt_or_gt_of_ne hval with hlt | hgt
        · exact hind x hxs y hys hne (Or.inl (Or.inl ⟨hx11, hy11, hlt⟩))
        · exact hind x hxs y hys hne (Or.inr (Or.inl ⟨hy11, hx11, hgt⟩))
      have hsub : s ⊆ K ∪ Finset.univ.filter fun v : Fin 18 => 15 ≤ v.val := by
        intro v hv
        by_cases hv11 : v.val < 11
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv, hv11⟩)
        · by_cases hv14 : v.val ≤ 14
          · exfalso
            have hne : k ≠ v := fun h => by rw [← h] at hv11; omega
            exact hind k hks v hv hne (Or.inl (Or.inr (Or.inl ⟨hk11, by omega, hv14⟩)))
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ v, by omega⟩)
      have hL_card : (Finset.univ.filter fun v : Fin 18 => 15 ≤ v.val).card = 3 := by decide
      have hu := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      omega

private def wow194_witness (v : Fin 18) : Finset (Fin 18) :=
  if v.val < 11 then {11, 12, 13, 14}
  else if v.val = 11 then {0, 15}
  else if v.val = 12 then {0, 16}
  else if v.val = 13 then {0}
  else if v.val = 14 then {0, 17}
  else if v.val = 15 then {11}
  else if v.val = 16 then {12}
  else {14}

private lemma wow194_l_avg_ge : (3 : ℝ) ≤ averageIndepNeighbors wow194_G := by
  change (3 : ℝ) ≤ (∑ v ∈ Finset.univ, (indepNeighborsCard wow194_G v : ℝ)) /
      (Fintype.card (Fin 18) : ℝ)
  have hcard18 : (Fintype.card (Fin 18) : ℝ) = 18 := by
    rw [Fintype.card_fin]
    norm_num
  rw [hcard18]
  have hw_sub : ∀ v : Fin 18, ∀ w ∈ wow194_witness v, wow194_adj v w := by decide
  have hw_ind : ∀ v : Fin 18, ∀ a ∈ wow194_witness v, ∀ b ∈ wow194_witness v,
      a ≠ b → ¬ wow194_adj a b := by decide
  have hw_sum : ∑ v : Fin 18, (wow194_witness v).card = 54 := by decide
  have hsum_nat : 54 ≤ ∑ v : Fin 18, indepNeighborsCard wow194_G v := by
    rw [← hw_sum]
    exact Finset.sum_le_sum fun v _ =>
      wow194_indepNeighborsCard_ge wow194_G v (wow194_witness v) (hw_sub v) (hw_ind v)
  have hsum_real : (54 : ℝ) ≤ ∑ v ∈ (Finset.univ : Finset (Fin 18)),
      (indepNeighborsCard wow194_G v : ℝ) := by
    rw [← Nat.cast_sum]
    have h : ((54 : ℕ) : ℝ) ≤ ((∑ v : Fin 18, indepNeighborsCard wow194_G v : ℕ) : ℝ) :=
      Nat.cast_le.mpr hsum_nat
    rw [Nat.cast_ofNat] at h
    exact h
  linarith only [hsum_real]

theorem conjecture194 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] [Nontrivial α]
      (G : SimpleGraph α) (_h : G.Connected),
      (G.indepNum : ℝ) ≤ 1 + averageIndepNeighbors G →
      ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := by
  intro hall
  have hindR : (wow194_G.indepNum : ℝ) ≤ 4 := by
    have h : (wow194_G.indepNum : ℝ) ≤ ((4 : ℕ) : ℝ) := Nat.cast_le.mpr wow194_indepNum_le
    rw [Nat.cast_ofNat] at h
    exact h
  have hl : (3 : ℝ) ≤ averageIndepNeighbors wow194_G := wow194_l_avg_ge
  have hhyp : (wow194_G.indepNum : ℝ) ≤ 1 + averageIndepNeighbors wow194_G := by
    linarith only [hindR, hl]
  have hham := hall (Fin 18) wow194_G wow194_G_connected hhyp
  clear hall
  have hu₁ : ∀ y z : Fin 18, wow194_G.Adj 15 y → wow194_G.Adj 15 z → y = z := by decide
  have hu₂ : ∀ y z : Fin 18, wow194_G.Adj 16 y → wow194_G.Adj 16 z → y = z := by decide
  have hu₃ : ∀ y z : Fin 18, wow194_G.Adj 17 y → wow194_G.Adj 17 z → y = z := by decide
  exact wow194_not_exists_hamiltonian_of_three_leaves
    (x₁ := (15 : Fin 18)) (x₂ := (16 : Fin 18)) (x₃ := (17 : Fin 18))
    (by decide) (by decide) (by decide) hu₁ hu₂ hu₃ hham

end OpenProofs.WrittenOnTheWallII.GraphConjecture194
