import FormalConjectures.ErdosProblems.«151»

/-! A large independent set or a large neighborhood avoids every maximal nontrivial clique. -/

namespace OpenProofs.Lib.CliqueTransversals
open Erdos151 SimpleGraph

lemma ctr_complement {n : ℕ} (G : SimpleGraph (Fin n)) (U : Finset (Fin n))
    (hU : ∀ s, IsBigMaximalClique G s → ¬ s ⊆ U) :
    IsCliqueTransversal G Uᶜ := by
  classical
  intro s hs
  by_contra h
  apply hU s hs
  intro v hv
  by_contra hn
  exact h ⟨v, hv, Finset.mem_compl.mpr hn⟩

lemma ctr_independent_complement {n : ℕ} (G : SimpleGraph (Fin n)) (U : Finset (Fin n))
    (hU : G.IsIndepSet (U : Set (Fin n))) : IsCliqueTransversal G Uᶜ := by
  apply ctr_complement
  intro s hs hsub
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by have := hs.2; omega : 1 < s.card)
  exact hU (hsub ha) (hsub hb) hab (hs.1.1 ha hb hab)

lemma ctr_neighborhood_complement {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) :
    IsCliqueTransversal G (G.neighborFinset v)ᶜ := by
  classical
  apply ctr_complement
  intro s hs hsub
  have hcl : G.IsClique (↑(insert v s) : Set (Fin n)) := by
    rw [Finset.coe_insert]
    apply hs.1.1.insert
    intro b hb _
    exact (G.mem_neighborFinset v b).mp (hsub hb)
  have hv : v ∈ s := (hs.1.2 hcl (Finset.subset_insert v s)) (Finset.mem_insert_self _ _)
  exact G.notMem_neighborFinset_self v (hsub hv)

lemma ctr_maximum_dominates {n : ℕ} (G : SimpleGraph (Fin n)) (I : Finset (Fin n))
    (hI : G.IsMaximumIndepSet I) (v : Fin n) :
    ∃ i ∈ I, v = i ∨ G.Adj i v := by
  classical
  by_contra h
  have hv : v ∉ I := fun hi => h ⟨v, hi, Or.inl rfl⟩
  have hnon (i : Fin n) (hi : i ∈ I) : ¬ G.Adj i v :=
    fun ha => h ⟨i, hi, Or.inr ha⟩
  have hins : G.IsIndepSet (↑(insert v I) : Set (Fin n)) := by
    intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_insert] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact (hab rfl).elim
    · exact fun hadj => hnon b hb hadj.symm
    · exact hnon a ha
    · exact hI.isIndepSet ha hb hab
  have hh := hI.maximum (insert v I) hins
  rw [Finset.card_insert_of_notMem hv] at hh
  omega

lemma ctr_large_set {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (∃ I : Finset (Fin n), G.IsIndepSet (I : Set (Fin n)) ∧ Nat.sqrt n ≤ I.card) ∨
      (∃ v : Fin n, Nat.sqrt n ≤ (G.neighborFinset v).card) := by
  classical
  by_cases hn : ∃ v : Fin n, Nat.sqrt n ≤ (G.neighborFinset v).card
  · exact Or.inr hn
  push Not at hn
  obtain ⟨I, hI⟩ := G.maximumIndepSet_exists
  left
  refine ⟨I, hI.isIndepSet, ?_⟩
  let N : Fin n → Finset (Fin n) := fun v => insert v (G.neighborFinset v)
  have hcover : Finset.univ ⊆ I.biUnion N := by
    intro v _
    obtain ⟨i, hi, hvi⟩ := ctr_maximum_dominates G I hI v
    apply Finset.mem_biUnion.mpr
    refine ⟨i, hi, ?_⟩
    rcases hvi with rfl | ha
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem ((G.mem_neighborFinset i v).mpr ha)
  have hnum : n ≤ I.card * Nat.sqrt n := by
    calc
      n = (Finset.univ : Finset (Fin n)).card := by simp
      _ ≤ (I.biUnion N).card := Finset.card_le_card hcover
      _ ≤ ∑ i ∈ I, (N i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ I, Nat.sqrt n := by
        apply Finset.sum_le_sum
        intro i _
        dsimp [N]
        rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self i)]
        exact hn i
      _ = I.card * Nat.sqrt n := by simp
  have hsqrt := Nat.sqrt_le n
  by_contra h
  have hlt : I.card < Nat.sqrt n := Nat.lt_of_not_ge h
  have hr : 0 < Nat.sqrt n := lt_of_le_of_lt (Nat.zero_le _) hlt
  have hh := Nat.mul_lt_mul_of_pos_right hlt hr
  omega

lemma ctr_bound_of_complement {n : ℕ} (G : SimpleGraph (Fin n)) (U : Finset (Fin n))
    (hU : IsCliqueTransversal G Uᶜ) (hc : Nat.sqrt n ≤ U.card) :
    cliqueTransversalNumber G ≤ n - Nat.sqrt n := by
  have hle : cliqueTransversalNumber G ≤ (Uᶜ).card := Nat.sInf_le ⟨Uᶜ, hU, rfl⟩
  have he : (Uᶜ).card = n - U.card := by
    simpa only [Fintype.card_fin] using Finset.card_compl U
  rw [he] at hle
  exact hle.trans (Nat.sub_le_sub_left hc n)

lemma ctr_sqrt_bound (n : ℕ) (G : SimpleGraph (Fin n)) :
    cliqueTransversalNumber G ≤ n - Nat.sqrt n := by
  classical
  rcases ctr_large_set G with ⟨I, hI, hc⟩ | ⟨v, hv⟩
  · exact ctr_bound_of_complement G I (ctr_independent_complement G I hI) hc
  · exact ctr_bound_of_complement G _ (ctr_neighborhood_complement G v) hv

end OpenProofs.Lib.CliqueTransversals
