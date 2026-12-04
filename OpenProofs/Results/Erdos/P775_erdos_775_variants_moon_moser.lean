import FormalConjectures.ErdosProblems.«775»

/-!
# `Erdos775.erdos_775.variants.moon_moser`

Upstream: `Erdos775.erdos_775.variants.moon_moser` (category research solved), `FormalConjectures/ErdosProblems/775.lean` line 77.
Proof idea: Moon–Moser (1965) upper bound with `C = 3`. For `n ≥ 1`, let `M` be a clique of `G`
of maximum size `m`, and set `r = n - m = |Mᶜ|`. First, every maximal clique has size in
`{0, ..., m}`, so `|cliqueSizes G| ≤ m + 1`. Second, every maximal clique `S` is uniquely
determined by `S \ M ⊆ Mᶜ` (a vertex `v ∈ M` lies in `S` iff `v` is adjacent to every vertex of
`S \ M`, since `M` is a clique and `S` is maximal), so `|cliqueSizes G| ≤ 2 ^ r`. If
`2 * 2 ^ r ≤ n`, then `|cliqueSizes G| ≤ n / 2 ≤ n - log₂ n + 3` (using `n ≤ 2 ^ (n / 2 + 2)`);
otherwise `n ≤ 2 ^ (r + 1)`, so `log₂ n ≤ r + 1` and `|cliqueSizes G| ≤ m + 1 = n - r + 1 ≤ n - log₂ n + 2`.
-/

open Filter
open Erdos775

namespace OpenProofs.Erdos775

private lemma e775m_ncard_le_of_subset_finset {n : ℕ} (G : SimpleGraph (Fin n))
    (B : Finset ℕ)
    (hB : ∀ S : Finset (Fin n), Maximal (fun T : Finset (Fin n) => G.IsClique (T : Set (Fin n))) S →
      S.card ∈ B) :
    (SimpleGraph.cliqueSizes G).ncard ≤ B.card := by
  have hsub : SimpleGraph.cliqueSizes G ⊆ (B : Set ℕ) := fun _ ⟨S, hS, hcard⟩ =>
    Finset.mem_coe.mpr (hcard ▸ hB S hS)
  exact (Set.ncard_le_ncard hsub B.finite_toSet).trans (Set.ncard_coe_finset B).le

private lemma e775m_logb2_le_of_le_pow {n k : ℕ} (hn : 0 < n) (hle : n ≤ 2 ^ k) :
    Real.logb 2 (n : ℝ) ≤ (k : ℝ) := by
  rw [Real.logb, div_le_iff₀ (Real.log_pos (by norm_num))]
  have hreal : (n : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast hle
  calc Real.log (n : ℝ) ≤ Real.log ((2 : ℝ) ^ k) := Real.log_le_log (by positivity) hreal
    _ = (k : ℝ) * Real.log 2 := Real.log_pow 2 k

private lemma e775m_le_pow_half (n : ℕ) : n ≤ 2 ^ (n / 2 + 2) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n < 4
    · interval_cases n <;> norm_num
    · have h1 := ih (n - 2) (by omega)
      have hdiv : n / 2 + 2 = ((n - 2) / 2 + 2) + 1 := by omega
      rw [hdiv, pow_succ]
      omega

private lemma e775m_bound_exists (n : ℕ) (G : SimpleGraph (Fin n)) :
    ∃ B : Finset ℕ,
      (∀ S : Finset (Fin n), Maximal (fun T : Finset (Fin n) => G.IsClique (T : Set (Fin n))) S →
        S.card ∈ B) ∧
      (B.card : ℝ) ≤ (n : ℝ) - Real.logb 2 (n : ℝ) + 3 := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · refine ⟨{0}, fun S _ => Finset.mem_singleton.mpr (by
      have := Finset.card_le_univ S
      rw [Fintype.card_fin] at this
      omega), ?_⟩
    simp [Real.logb]
  let cliques : Finset (Finset (Fin n)) :=
    Finset.univ.filter fun S => G.IsClique (S : Set (Fin n))
  have hcl_ne : cliques.Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
  obtain ⟨M, hM_mem, hM_max⟩ := Finset.exists_max_image cliques Finset.card hcl_ne
  have hM : G.IsClique (M : Set (Fin n)) := (Finset.mem_filter.mp hM_mem).2
  set m : ℕ := M.card
  have hm_le : m ≤ n := (Finset.card_le_univ M).trans (Fintype.card_fin n).le
  set r : ℕ := n - m
  by_cases hpow : 2 * 2 ^ r ≤ n
  · let maxCliques : Finset (Finset (Fin n)) :=
      Finset.univ.filter fun S =>
        Maximal (fun T : Finset (Fin n) => G.IsClique (T : Set (Fin n))) S
    refine ⟨maxCliques.image Finset.card, fun S hS =>
      Finset.mem_image_of_mem Finset.card (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩), ?_⟩
    have hmem_M_iff : ∀ S : Finset (Fin n),
        Maximal (fun T : Finset (Fin n) => G.IsClique (T : Set (Fin n))) S →
        ∀ v ∈ M, (v ∈ S ↔ ∀ u ∈ S \ M, G.Adj v u) := by
      intro S hS v hvM
      constructor
      · intro hvS u hu
        have huS : u ∈ S := (Finset.mem_sdiff.mp hu).1
        have huM : u ∉ M := (Finset.mem_sdiff.mp hu).2
        exact hS.1 hvS huS (fun h => huM (h ▸ hvM))
      · intro hadj
        have hins : G.IsClique ((insert v S : Finset (Fin n)) : Set (Fin n)) := by
          intro x hx y hy hxy
          rw [Finset.mem_coe, Finset.mem_insert] at hx hy
          rcases hx with rfl | hxS <;> rcases hy with rfl | hyS
          · exact absurd rfl hxy
          · by_cases hyM : y ∈ M
            · exact hM hvM hyM hxy
            · exact hadj y (Finset.mem_sdiff.mpr ⟨hyS, hyM⟩)
          · by_cases hxM : x ∈ M
            · exact hM hxM hvM hxy
            · exact (hadj x (Finset.mem_sdiff.mpr ⟨hxS, hxM⟩)).symm
          · exact hS.1 hxS hyS hxy
        exact hS.2 hins (Finset.subset_insert v S) (Finset.mem_insert_self v S)
    have hdiff_inj : Set.InjOn (fun S : Finset (Fin n) => S \ M)
        (maxCliques : Set (Finset (Fin n))) := by
      intro S₁ hS₁ S₂ hS₂ heq
      dsimp only at heq
      have h1 := (Finset.mem_filter.mp hS₁).2
      have h2 := (Finset.mem_filter.mp hS₂).2
      ext v
      by_cases hvM : v ∈ M
      · rw [hmem_M_iff S₁ h1 v hvM, hmem_M_iff S₂ h2 v hvM, heq]
      · constructor <;> intro hv
        · exact (Finset.mem_sdiff.mp (heq ▸ Finset.mem_sdiff.mpr ⟨hv, hvM⟩)).1
        · exact (Finset.mem_sdiff.mp (heq.symm ▸ Finset.mem_sdiff.mpr ⟨hv, hvM⟩)).1
    have hcard_le : (maxCliques.image Finset.card).card ≤ 2 ^ r := by
      calc (maxCliques.image Finset.card).card ≤ maxCliques.card := Finset.card_image_le
        _ = (maxCliques.image (· \ M)).card := (Finset.card_image_of_injOn hdiff_inj).symm
        _ ≤ Mᶜ.powerset.card := Finset.card_le_card fun T hT => by
            obtain ⟨S, _, rfl⟩ := Finset.mem_image.mp hT
            exact Finset.mem_powerset.mpr fun x hx =>
              Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2
        _ = 2 ^ Mᶜ.card := Finset.card_powerset _
        _ = 2 ^ r := by rw [Finset.card_compl, Fintype.card_fin]
    have hlog : Real.logb 2 (n : ℝ) ≤ ((n / 2 + 2 : ℕ) : ℝ) :=
      e775m_logb2_le_of_le_pow hn_pos (e775m_le_pow_half n)
    have hhalf : ((n / 2 : ℕ) : ℝ) * 2 ≤ (n : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self n 2
    have hpowR : 2 * ((2 ^ r : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hpow
    have hcardR : ((maxCliques.image Finset.card).card : ℝ) ≤ ((2 ^ r : ℕ) : ℝ) := by
      exact_mod_cast hcard_le
    push_cast at hlog
    linarith
  · refine ⟨Finset.Icc 0 m, fun S hS => Finset.mem_Icc.mpr ⟨Nat.zero_le _,
      hM_max S (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS.1⟩)⟩, ?_⟩
    have hcard : (Finset.Icc 0 m).card = m + 1 := by simp [Nat.card_Icc]
    rw [hcard]
    have hn_le : n ≤ 2 ^ (r + 1) := by rw [pow_succ']; omega
    have hlog : Real.logb 2 (n : ℝ) ≤ ((r + 1 : ℕ) : ℝ) :=
      e775m_logb2_le_of_le_pow hn_pos hn_le
    have hmr : (m : ℝ) + (r : ℝ) = (n : ℝ) := by exact_mod_cast show m + r = n by omega
    push_cast at hlog ⊢
    linarith

theorem erdos_775.variants.moon_moser :
    ∃ C : ℝ, ∀ n : ℕ, ∀ G : SimpleGraph (Fin n),
      ((SimpleGraph.cliqueSizes G).ncard : ℝ) ≤ (n : ℝ) - Real.logb 2 (n : ℝ) + C :=
  ⟨3, fun n G =>
    let ⟨B, hB, hle⟩ := e775m_bound_exists n G
    le_trans (Nat.cast_le.mpr (e775m_ncard_le_of_subset_finset G B hB)) hle⟩

end OpenProofs.Erdos775
