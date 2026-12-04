import FormalConjectures.Paper.BollobasEldridgeCatlinConjecture

/-!
# `BollobasEldridgeCatlinConjecture.bollobas_eldridge_catlin_conjecture.variants.sauer_spencer`

Upstream: `BollobasEldridgeCatlinConjecture.bollobas_eldridge_catlin_conjecture.variants.sauer_spencer` (category research solved), `FormalConjectures/Paper/BollobasEldridgeCatlinConjecture.lean` line 70.
Proof idea: Following Sauer and Spencer (1978), pick a permutation `σ : Equiv.Perm V` minimizing the number of colliding ordered pairs `(u, v)` with `G₁.Adj u v` and `G₂.Adj (σ u) (σ v)`. If some colliding pair `(x, y)` exists, then the two sets `B₁` and `B₂` of vertices `z` that would create a new collision when swapping `x` and `z` each have size at most `G₁.maxDegree * G₂.maxDegree`, and both contain `x` via the witness `y`, so `insert y (B₁ ∪ B₂)` has size at most `2 * G₁.maxDegree * G₂.maxDegree < Fintype.card V`. Picking `z ∉ insert y (B₁ ∪ B₂)` and replacing `σ` by `σ * Equiv.swap x z` destroys the collision `(x, y)` without creating any new ones, strictly reducing the collision count and contradicting minimality.
-/

open SimpleGraph
open BollobasEldridgeCatlinConjecture

namespace OpenProofs.BollobasEldridgeCatlinConjecture

variable {V : Type*}

theorem bollobas_eldridge_catlin_conjecture.variants.sauer_spencer
    {V : Type} [Fintype V] [DecidableEq V] (G₁ G₂ : SimpleGraph V)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (h : 2 * G₁.maxDegree * G₂.maxDegree < Fintype.card V) : Packs G₁ G₂ := by
  let bad : Equiv.Perm V → Finset (V × V) := fun σ =>
    Finset.univ.filter (fun p => G₁.Adj p.1 p.2 ∧ G₂.Adj (σ p.1) (σ p.2))
  obtain ⟨σ, _, hσ_min⟩ :=
    Finset.exists_min_image (Finset.univ : Finset (Equiv.Perm V))
      (fun τ => (bad τ).card) ⟨1, Finset.mem_univ 1⟩
  refine ⟨σ, fun x y hxy₁ hxy₂ => ?_⟩
  have hxy : x ≠ y := G₁.ne_of_adj hxy₁
  let B₁ : Finset V :=
    (G₁.neighborFinset x).biUnion (fun u => (G₂.neighborFinset (σ u)).map σ.symm.toEmbedding)
  let B₂ : Finset V :=
    (G₂.neighborFinset (σ x)).biUnion (fun w => G₁.neighborFinset (σ.symm w))
  have hmem_B₁ : ∀ u z, G₁.Adj x u → G₂.Adj (σ u) (σ z) → z ∈ B₁ := by
    intro u z hxu huz
    refine Finset.mem_biUnion.mpr ⟨u, (mem_neighborFinset G₁ x u).mpr hxu, ?_⟩
    refine Finset.mem_map.mpr ⟨σ z, (mem_neighborFinset G₂ (σ u) (σ z)).mpr huz, by simp⟩
  have hmem_B₂ : ∀ v z, G₂.Adj (σ x) (σ v) → G₁.Adj v z → z ∈ B₂ := by
    intro v z hxv hvz
    refine Finset.mem_biUnion.mpr ⟨σ v, (mem_neighborFinset G₂ (σ x) (σ v)).mpr hxv, ?_⟩
    simpa [mem_neighborFinset] using hvz
  have hB₁_card : B₁.card ≤ G₁.maxDegree * G₂.maxDegree := by
    calc B₁.card
      _ ≤ ∑ u ∈ G₁.neighborFinset x, ((G₂.neighborFinset (σ u)).map σ.symm.toEmbedding).card :=
          Finset.card_biUnion_le
      _ = ∑ u ∈ G₁.neighborFinset x, G₂.degree (σ u) := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.card_map, card_neighborFinset_eq_degree]
      _ ≤ ∑ _u ∈ G₁.neighborFinset x, G₂.maxDegree :=
          Finset.sum_le_sum fun u _ => G₂.degree_le_maxDegree (σ u)
      _ = G₁.degree x * G₂.maxDegree := by
          rw [Finset.sum_const, smul_eq_mul, card_neighborFinset_eq_degree]
      _ ≤ G₁.maxDegree * G₂.maxDegree :=
          Nat.mul_le_mul_right _ (G₁.degree_le_maxDegree x)
  have hB₂_card : B₂.card ≤ G₁.maxDegree * G₂.maxDegree := by
    calc B₂.card
      _ ≤ ∑ w ∈ G₂.neighborFinset (σ x), (G₁.neighborFinset (σ.symm w)).card :=
          Finset.card_biUnion_le
      _ = ∑ w ∈ G₂.neighborFinset (σ x), G₁.degree (σ.symm w) :=
          Finset.sum_congr rfl fun w _ => card_neighborFinset_eq_degree G₁ (σ.symm w)
      _ ≤ ∑ _w ∈ G₂.neighborFinset (σ x), G₁.maxDegree :=
          Finset.sum_le_sum fun w _ => G₁.degree_le_maxDegree (σ.symm w)
      _ = G₂.degree (σ x) * G₁.maxDegree := by
          rw [Finset.sum_const, smul_eq_mul, card_neighborFinset_eq_degree]
      _ ≤ G₂.maxDegree * G₁.maxDegree :=
          Nat.mul_le_mul_right _ (G₂.degree_le_maxDegree (σ x))
      _ = G₁.maxDegree * G₂.maxDegree := Nat.mul_comm _ _
  have hx_inter : x ∈ B₁ ∩ B₂ :=
    Finset.mem_inter.mpr ⟨hmem_B₁ y x hxy₁ hxy₂.symm, hmem_B₂ y x hxy₂ hxy₁.symm⟩
  have hinter : 1 ≤ (B₁ ∩ B₂).card := Finset.one_le_card.mpr ⟨x, hx_inter⟩
  have hunion_add := Finset.card_union_add_card_inter B₁ B₂
  have hins_le : (insert y (B₁ ∪ B₂)).card ≤ (B₁ ∪ B₂).card + 1 := Finset.card_insert_le y (B₁ ∪ B₂)
  have h2 : 2 * G₁.maxDegree * G₂.maxDegree =
      G₁.maxDegree * G₂.maxDegree + G₁.maxDegree * G₂.maxDegree := by
    rw [two_mul, Nat.add_mul]
  have hcard_lt : (insert y (B₁ ∪ B₂)).card < (Finset.univ : Finset V).card := by
    rw [Finset.card_univ]
    omega
  have hz_exists : ∃ z : V, z ∉ insert y (B₁ ∪ B₂) := by
    by_contra h_all
    push Not at h_all
    have hsub : (Finset.univ : Finset V) ⊆ insert y (B₁ ∪ B₂) := fun z _ => h_all z
    exact absurd (Finset.card_le_card hsub) (not_le.mpr hcard_lt)
  obtain ⟨z, hz⟩ := hz_exists
  have hzy : z ≠ y := fun heq => hz (heq ▸ Finset.mem_insert_self y (B₁ ∪ B₂))
  have hzB₁ : z ∉ B₁ := fun h1 =>
    hz (Finset.mem_insert_of_mem (Finset.mem_union_left B₂ h1))
  have hzB₂ : z ∉ B₂ := fun h2 =>
    hz (Finset.mem_insert_of_mem (Finset.mem_union_right B₁ h2))
  let σ' : Equiv.Perm V := σ * Equiv.swap x z
  have hσ'_x : σ' x = σ z := by simp [σ']
  have hσ'_z : σ' z = σ x := by simp [σ']
  have hσ'_other : ∀ w, w ≠ x → w ≠ z → σ' w = σ w := by
    intro w hwx hwz
    simp [σ', Equiv.swap_apply_of_ne_of_ne hwx hwz]
  have hxy_in : (x, y) ∈ bad σ := by
    simp [bad, hxy₁, hxy₂]
  have hxy_not_in : (x, y) ∉ bad σ' := by
    simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and, not_and]
    intro _ h₂
    rw [hσ'_x, hσ'_other y hxy.symm hzy.symm] at h₂
    exact hzB₁ (hmem_B₁ y z hxy₁ h₂.symm)
  have hsub : bad σ' ⊆ bad σ := by
    intro ⟨a, b⟩ hab
    simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and] at hab ⊢
    rcases hab with ⟨hab₁, hab₂⟩
    refine ⟨hab₁, ?_⟩
    by_cases hax : a = x
    · subst a
      by_cases hbx : b = x
      · exact False.elim (hab₁.ne hbx.symm)
      · by_cases hbz : b = z
        · subst b
          rw [hσ'_x, hσ'_z] at hab₂
          exact hab₂.symm
        · rw [hσ'_x, hσ'_other b hbx hbz] at hab₂
          exact False.elim (hzB₁ (hmem_B₁ b z hab₁ hab₂.symm))
    · by_cases haz : a = z
      · subst a
        by_cases hbx : b = x
        · subst b
          rw [hσ'_z, hσ'_x] at hab₂
          exact hab₂.symm
        · by_cases hbz : b = z
          · exact False.elim (hab₁.ne hbz.symm)
          · rw [hσ'_z, hσ'_other b hbx hbz] at hab₂
            exact False.elim (hzB₂ (hmem_B₂ b z hab₂ hab₁.symm))
      · by_cases hbx : b = x
        · subst b
          rw [hσ'_other a hax haz, hσ'_x] at hab₂
          exact False.elim (hzB₁ (hmem_B₁ a z hab₁.symm hab₂))
        · by_cases hbz : b = z
          · subst b
            rw [hσ'_other a hax haz, hσ'_z] at hab₂
            exact False.elim (hzB₂ (hmem_B₂ a z hab₂.symm hab₁))
          · rwa [hσ'_other a hax haz, hσ'_other b hbx hbz] at hab₂
  have hssub : bad σ' ⊂ bad σ :=
    Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => hxy_not_in (heq ▸ hxy_in)⟩
  exact absurd (hσ_min σ' (Finset.mem_univ σ')) (not_le.mpr (Finset.card_lt_card hssub))

end OpenProofs.BollobasEldridgeCatlinConjecture
