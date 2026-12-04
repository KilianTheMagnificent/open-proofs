import FormalConjectures.ErdosProblems.«33»

/-!
# `Erdos33.erdos_33.variants.one_mem_lowerBounds`

Upstream: `Erdos33.erdos_33.variants.one_mem_lowerBounds` (category research solved), `FormalConjectures/ErdosProblems/33.lean` line 57.
Proof idea: Uniform lower bound `25 / 24 > 1` on `limsup |A ∩ [1, N]| / √N` for every additive
complement `A` of the squares via the 3-4-5 Pythagorean split. If `limsup < 25 / 24`, then
`|A ∩ [0, x]| ≤ (25 / 24) √x + (M₀ + 1)` for all `x : ℕ`. Taking `M = 25 K^2` (`K = 6 M₀ + 20`),
every `k ∈ {0, ..., M}` is `a + n^2` with `n ≤ 5 K` and `a ∈ A ∩ [0, M - n^2]`, so
`25 K^2 + 1 ≤ ∑_{n=0}^{5K} |A ∩ [0, 25 K^2 - n^2]|`. Bounding `√(25 K^2 - n^2)` by `5 K` on
`n ≤ 3 K` and by `4 K` on `3 K < n ≤ 5 K` gives `≤ (23 * 25 / 24) K^2 + O(M₀ K)`, contradicting
`23 * 25 / 24 = 575 / 24 < 25`.
-/

open Set
open scoped goldenRatio
open Erdos33

namespace OpenProofs.Erdos33

variable {α : Type} [AddCommMonoid α]

theorem erdos_33.variants.one_mem_lowerBounds :
    1 < ⨅ A : {A : Set ℕ | AdditiveBasisCondition A}, Filter.atTop.limsup (fun N =>
      (A.1 ∩ Icc 1 N).ncard / (√N : EReal)) := by
  classical
  let c : ℝ := 25 / 24
  have hc_gt : (1 : EReal) < (c : EReal) :=
    EReal.coe_lt_coe_iff.mpr (by dsimp only [c]; norm_num)
  refine lt_of_lt_of_le hc_gt (le_iInf fun ⟨A, hA⟩ => ?_)
  by_contra hlt
  push Not at hlt
  rw [Filter.limsup_eq, sInf_lt_iff] at hlt
  obtain ⟨b, hb_ev, hb_lt⟩ := hlt
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hb_ev
  let M₀ : ℕ := max N₀ 1
  have hbound_large : ∀ N ≥ M₀, ((A ∩ Icc 1 N).ncard : ℝ) ≤ c * √(N : ℝ) := by
    intro N hN
    have h1 : ((A ∩ Icc 1 N).ncard : EReal) / (√(N : ℝ) : EReal) < (c : EReal) :=
      lt_of_le_of_lt (hN₀ N (le_trans (le_max_left _ _) hN)) hb_lt
    rw [← EReal.coe_coe_eq_natCast, ← EReal.coe_div, EReal.coe_lt_coe_iff] at h1
    have hsq : 0 < √(N : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < N by omega))
    exact ((div_lt_iff₀ hsq).mp h1).le
  let cnt : ℕ → ℕ := fun x => ((Finset.range (x + 1)).filter (· ∈ A)).card
  have hbound_all : ∀ x : ℕ, (cnt x : ℝ) ≤ c * √(x : ℝ) + ((M₀ : ℝ) + 1) := by
    intro x
    by_cases hx : M₀ ≤ x
    · have hsub : (Finset.range (x + 1)).filter (· ∈ A) ⊆
          insert 0 ((Finset.Icc 1 x).filter (· ∈ A)) := by
        intro a ha
        rw [Finset.mem_filter, Finset.mem_range] at ha
        rcases eq_or_ne a 0 with rfl | hne
        · exact Finset.mem_insert_self 0 _
        · exact Finset.mem_insert_of_mem
            (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ha.2⟩)
      have heq_set : A ∩ Icc 1 x = ((Finset.Icc 1 x).filter (· ∈ A) : Set ℕ) := by
        ext a
        simp only [Set.mem_inter_iff, Set.mem_Icc, Finset.mem_coe, Finset.mem_filter,
          Finset.mem_Icc]
        tauto
      have hcard : cnt x ≤ (A ∩ Icc 1 x).ncard + 1 := by
        rw [heq_set, Set.ncard_coe_finset]
        exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
      have hR : (cnt x : ℝ) ≤ ((A ∩ Icc 1 x).ncard : ℝ) + 1 := by exact_mod_cast hcard
      linarith [hbound_large x hx, (Nat.cast_nonneg M₀ : (0 : ℝ) ≤ M₀)]
    · have hcard : cnt x ≤ x + 1 :=
        (Finset.card_filter_le _ _).trans_eq (Finset.card_range (x + 1))
      have hR : (cnt x : ℝ) ≤ (M₀ : ℝ) + 1 := by exact_mod_cast (hcard.trans (by omega))
      have hnn : 0 ≤ c * √(x : ℝ) := by positivity
      linarith
  let K : ℕ := 6 * M₀ + 20
  let M : ℕ := 25 * K ^ 2
  let S : Finset (Σ _ : ℕ, ℕ) :=
    (Finset.range (5 * K + 1)).sigma fun n => (Finset.range (M - n ^ 2 + 1)).filter (· ∈ A)
  have hcov : Finset.range (M + 1) ⊆ S.image fun p => p.2 + p.1 ^ 2 := by
    intro k hk
    rw [Finset.mem_range] at hk
    obtain ⟨n, a, haA, rfl⟩ := hA k
    refine Finset.mem_image.mpr ⟨⟨n, a⟩, ?_, rfl⟩
    rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Finset.mem_range]
    dsimp only [M] at hk ⊢
    have hn_le : n ≤ 5 * K := by nlinarith
    exact ⟨by omega, by omega, haA⟩
  have hM_le : M + 1 ≤ ∑ n ∈ Finset.range (5 * K + 1), cnt (M - n ^ 2) := by
    calc M + 1 = (Finset.range (M + 1)).card := (Finset.card_range _).symm
      _ ≤ (S.image fun p => p.2 + p.1 ^ 2).card := Finset.card_le_card hcov
      _ ≤ S.card := Finset.card_image_le
      _ = ∑ n ∈ Finset.range (5 * K + 1), cnt (M - n ^ 2) := Finset.card_sigma _ _
  have hpart : Finset.range (5 * K + 1) =
      Finset.range (3 * K + 1) ∪ Finset.Ico (3 * K + 1) (5 * K + 1) := by
    ext n; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range (3 * K + 1)) (Finset.Ico (3 * K + 1) (5 * K + 1)) := by
    rw [Finset.disjoint_left]
    intro n h1 h2
    rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega
  have hsum1 : ∑ n ∈ Finset.range (3 * K + 1), (cnt (M - n ^ 2) : ℝ) ≤
      (3 * (K : ℝ) + 1) * (c * (5 * (K : ℝ)) + ((M₀ : ℝ) + 1)) := by
    calc ∑ n ∈ Finset.range (3 * K + 1), (cnt (M - n ^ 2) : ℝ)
        ≤ ∑ _n ∈ Finset.range (3 * K + 1), (c * (5 * (K : ℝ)) + ((M₀ : ℝ) + 1)) := by
          refine Finset.sum_le_sum fun n _ => ?_
          have hsq : √((M - n ^ 2 : ℕ) : ℝ) ≤ 5 * (K : ℝ) := by
            rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 5 * (K : ℝ))]
            refine Real.sqrt_le_sqrt ?_
            have hle : M - n ^ 2 ≤ 25 * K ^ 2 := Nat.sub_le _ _
            have hleR : ((M - n ^ 2 : ℕ) : ℝ) ≤ 25 * (K : ℝ) ^ 2 := by exact_mod_cast hle
            linarith
          have hb := hbound_all (M - n ^ 2)
          have hc_nn : 0 ≤ c := by positivity
          nlinarith
      _ = (3 * (K : ℝ) + 1) * (c * (5 * (K : ℝ)) + ((M₀ : ℝ) + 1)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  have hsum2 : ∑ n ∈ Finset.Ico (3 * K + 1) (5 * K + 1), (cnt (M - n ^ 2) : ℝ) ≤
      (2 * (K : ℝ)) * (c * (4 * (K : ℝ)) + ((M₀ : ℝ) + 1)) := by
    calc ∑ n ∈ Finset.Ico (3 * K + 1) (5 * K + 1), (cnt (M - n ^ 2) : ℝ)
        ≤ ∑ _n ∈ Finset.Ico (3 * K + 1) (5 * K + 1), (c * (4 * (K : ℝ)) + ((M₀ : ℝ) + 1)) := by
          refine Finset.sum_le_sum fun n hn => ?_
          rw [Finset.mem_Ico] at hn
          have hsq : √((M - n ^ 2 : ℕ) : ℝ) ≤ 4 * (K : ℝ) := by
            rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 4 * (K : ℝ))]
            refine Real.sqrt_le_sqrt ?_
            have hle : M - n ^ 2 ≤ 16 * K ^ 2 := by
              have h9 : 9 * K ^ 2 ≤ n ^ 2 := by nlinarith
              dsimp only [M]; omega
            have hleR : ((M - n ^ 2 : ℕ) : ℝ) ≤ 16 * (K : ℝ) ^ 2 := by exact_mod_cast hle
            linarith
          have hb := hbound_all (M - n ^ 2)
          have hc_nn : 0 ≤ c := by positivity
          nlinarith
      _ = (2 * (K : ℝ)) * (c * (4 * (K : ℝ)) + ((M₀ : ℝ) + 1)) := by
          rw [Finset.sum_const, Nat.card_Ico, show 5 * K + 1 - (3 * K + 1) = 2 * K by omega,
            nsmul_eq_mul]
          push_cast; ring
  have hM_leR : 25 * (K : ℝ) ^ 2 + 1 ≤
      ∑ n ∈ Finset.range (5 * K + 1), (cnt (M - n ^ 2) : ℝ) := by
    have := (Nat.cast_le (α := ℝ)).mpr hM_le
    rw [Nat.cast_sum] at this
    dsimp only [M] at this
    push_cast at this
    exact this
  rw [hpart, Finset.sum_union hdisj] at hM_leR
  have hKR : (K : ℝ) = 6 * (M₀ : ℝ) + 20 := by dsimp only [K]; push_cast; ring
  have hM₀_nn : (0 : ℝ) ≤ (M₀ : ℝ) := Nat.cast_nonneg M₀
  dsimp only [c] at hsum1 hsum2
  nlinarith only [hM_leR, hsum1, hsum2, hKR, hM₀_nn]

end OpenProofs.Erdos33
