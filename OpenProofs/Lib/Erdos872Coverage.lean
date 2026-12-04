import Mathlib
import OpenProofs.Lib.Erdos872Cones
import OpenProofs.Lib.Erdos872Primes

/-!
# Canonical Cone Coverage Theorem for Erdős Problem #872

Combines the descending-prime canonical root set (`OpenProofs.Lib.Erdos872Cones`) with the
elementary prime/CRT/Markov bounds (`OpenProofs.Lib.Erdos872Primes`) to prove that for every
`K ≥ 2` and `ε > 0`, all but at most `ε * n` integers in `{2, ..., n}` are covered by
`canonicalRoots n K` for sufficiently large `n`.
-/

namespace OpenProofs.Lib.Erdos872Coverage

open Finset OpenProofs.Lib.Erdos872Cones OpenProofs.Lib.Erdos872Primes

open Classical in
private theorem coverage_missed_bands (Qm : ℕ → ℕ) (Hm : ℕ → ℕ → Prop)
    (c_hit : ℝ) (hc : c_hit ≤ 1) (hQm_pos : ∀ m, 0 < Qm m)
    (hQm_coprime : ∀ i j, i < j → Nat.Coprime (Qm i) (Qm j))
    (hHm_per : ∀ m, Periodic (Qm m) (Hm m))
    (hHm_good_card : ∀ m, (((range (Qm m)).filter (Hm m)).card : ℝ) ≥ c_hit * (Qm m : ℝ))
    (k : ℕ) :
    let Qk := ∏ m ∈ range k, Qm m
    Periodic Qk (fun x => ∀ m < k, ¬ Hm m x) ∧ 0 < Qk ∧
    (((range Qk).filter (fun x => ∀ m < k, ¬ Hm m x)).card : ℝ) ≤
      (1 - c_hit) ^ k * (Qk : ℝ) := by
  classical
  induction k with
  | zero => exact ⟨fun _ => by simp, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨hper_k, hpos_k, hcard_k⟩ := ih
    set Qk := ∏ m ∈ range k, Qm m
    have hcop_k : Nat.Coprime Qk (Qm k) := Nat.Coprime.prod_left fun m hm => hQm_coprime m k (mem_range.mp hm)
    have hpred_eq : (fun x => ∀ m < k + 1, ¬ Hm m x) = (fun x => (∀ m < k, ¬ Hm m x) ∧ ¬ Hm k x) := by
      funext x; exact propext ⟨fun h => ⟨fun m hm => h m (by omega), h k (Nat.lt_succ_self k)⟩,
        fun ⟨h1, h2⟩ m hm => by rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl; exact h1 m hlt; exact h2⟩
    have hper_notk : Periodic (Qm k) (fun x => ¬ Hm k x) := fun x => not_congr (hHm_per k x)
    have hper_succ : Periodic (Qk * Qm k) (fun x => ∀ m < k + 1, ¬ Hm m x) := by
      rw [hpred_eq]; intro x
      have hmul : ∀ (M : ℕ) (P : ℕ → Prop), Periodic M P → ∀ t, P (x + t * M) ↔ P x := by
        intro M P hP t; induction t with
        | zero => simp
        | succ t iht => rw [Nat.succ_mul, show x + (t * M + M) = (x + t * M) + M by omega]; exact (hP _).trans iht
      exact and_congr (by rw [Nat.mul_comm Qk (Qm k)]; exact hmul Qk _ hper_k (Qm k)) (hmul (Qm k) _ hper_notk Qk)
    have hfail_k : (((range (Qm k)).filter (fun x => ¬ Hm k x)).card : ℝ) ≤ (1 - c_hit) * (Qm k : ℝ) := by
      have hcomp := Finset.card_filter_add_card_filter_not (s := range (Qm k)) (p := Hm k)
      rw [card_range] at hcomp
      have hcomp_r : (((range (Qm k)).filter (Hm k)).card : ℝ) +
          (((range (Qm k)).filter (fun x => ¬ Hm k x)).card : ℝ) = (Qm k : ℝ) := by exact_mod_cast hcomp
      linarith only [hcomp_r, hHm_good_card k]
    rw [Finset.prod_range_succ]
    refine ⟨hper_succ, mul_pos hpos_k (hQm_pos k), ?_⟩
    simp only [hpred_eq]
    rw [card_filter_range_mul_of_coprime hpos_k (hQm_pos k) hcop_k hper_k hper_notk]
    simp only [Nat.cast_mul, pow_succ]
    calc (((range Qk).filter (fun x => ∀ m < k, ¬ Hm m x)).card : ℝ) *
          (((range (Qm k)).filter (fun x => ¬ Hm k x)).card : ℝ)
        ≤ ((1 - c_hit) ^ k * (Qk : ℝ)) * ((1 - c_hit) * (Qm k : ℝ)) :=
          mul_le_mul hcard_k hfail_k (Nat.cast_nonneg _) (mul_nonneg (pow_nonneg (sub_nonneg.mpr hc) _) (Nat.cast_nonneg _))
      _ = (1 - c_hit) ^ k * (1 - c_hit) * ((Qk : ℝ) * (Qm k : ℝ)) := by ring

private theorem coverage_root_of_smooth_bounds {K n x zm : ℕ} {δ : ℝ}
    (hK : 0 < K) (hx2 : 2 ≤ x) (hxn : x ≤ n) (hδ_pos : 0 < δ)
    (hx_ge : δ * (n : ℝ) ≤ (x : ℝ)) (hsz_real : (smoothPart zm x : ℝ) ≤ δ * (zm : ℝ))
    (hsz_ge_K : K ≤ smoothPart zm x) (hex_p_gt : ∃ p ∈ descPrimes x, zm < p) :
    ∃ r ∈ canonicalRoots n K, r ∣ x := by
  classical
  set l := descPrimes x; set l₁ := l.filter (fun p => decide (zm < p))
  have hl_split : l = l₁ ++ l.filter (fun p => decide (¬ zm < p)) := list_split_gt (descPrimes_pairwise x)
  have hl₁_len_pos : 0 < l₁.length := by
    obtain ⟨p, hp, hgt⟩ := hex_p_gt
    exact List.length_pos_of_mem (List.mem_filter.mpr ⟨hp, decide_eq_true hgt⟩)
  have hl₁_take : l.take l₁.length = l₁ := by
    conv_lhs => arg 2; rw [hl_split]
    exact List.take_left
  have hl₁_prod : l₁.prod = roughPart zm x := prod_filter_gt_eq_roughPart (by omega)
  have hlen : l₁.length ≤ l.length := List.length_filter_le _ _
  have hidx_lt : l₁.length - 1 < l.length := by omega
  have hlast_gt : zm < l[l₁.length - 1]'hidx_lt := by
    have hi : l₁.length - 1 < (l.take l₁.length).length := by rw [hl₁_take]; omega
    have hmem : l[l₁.length - 1] ∈ l.take l₁.length := by
      simpa only [List.getElem_take] using (List.getElem_mem hi)
    rw [hl₁_take] at hmem
    exact of_decide_eq_true (List.mem_filter.mp hmem).2
  have hprod_le : (l.take ((l₁.length - 1) + 1)).prod ≤ n / K := by
    rw [show l₁.length - 1 + 1 = l₁.length by omega, hl₁_take, hl₁_prod, Nat.le_div_iff_mul_le (by omega : 0 < K)]
    calc roughPart zm x * K ≤ roughPart zm x * smoothPart zm x := Nat.mul_le_mul_left _ hsz_ge_K
      _ = smoothPart zm x * roughPart zm x := mul_comm _ _
      _ = x := smoothPart_mul_roughPart (by omega)
      _ ≤ n := hxn
  have hprod_gt : n < (l.take ((l₁.length - 1) + 1)).prod * l[l₁.length - 1]'hidx_lt := by
    rw [show l₁.length - 1 + 1 = l₁.length by omega, hl₁_take, hl₁_prod]
    have hspos : (0 : ℝ) < (smoothPart zm x : ℝ) := by exact_mod_cast smoothPart_pos zm x
    have hsr : ((roughPart zm x : ℕ) : ℝ) * (smoothPart zm x : ℝ) = (x : ℝ) := by
      have := smoothPart_mul_roughPart (w := zm) (x := x) (by omega); rw [mul_comm] at this; exact_mod_cast this
    have hlast_r : (zm : ℝ) + 1 ≤ (l[l₁.length - 1]'hidx_lt : ℝ) := by exact_mod_cast hlast_gt
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hreal : (n : ℝ) * (smoothPart zm x : ℝ) <
        ((roughPart zm x : ℝ) * (l[l₁.length - 1]'hidx_lt : ℝ)) * (smoothPart zm x : ℝ) := by
      calc (n : ℝ) * (smoothPart zm x : ℝ) ≤ (n : ℝ) * (δ * (zm : ℝ)) := mul_le_mul_of_nonneg_left hsz_real hn_pos.le
        _ < (δ * (n : ℝ)) * ((zm : ℝ) + 1) := by linarith only [mul_pos hδ_pos hn_pos]
        _ ≤ (x : ℝ) * (l[l₁.length - 1]'hidx_lt : ℝ) := mul_le_mul hx_ge hlast_r (by positivity) (Nat.cast_nonneg x)
        _ = ((roughPart zm x : ℝ) * (l[l₁.length - 1]'hidx_lt : ℝ)) * (smoothPart zm x : ℝ) := by rw [← hsr]; ring
    exact_mod_cast lt_of_mul_lt_mul_right hreal hspos.le
  exact exists_canonicalRoot_dvd hx2 hidx_lt hprod_le hprod_gt

set_option maxHeartbeats 2000000 in
/-- Main Coverage Theorem: for every `K ≥ 2` and `ε > 0`, for all sufficiently large `n`,
at most `ε * n` integers in `{2, ..., n}` fail to be divisible by a canonical root in
`canonicalRoots n K`. -/
theorem exists_canonicalRoots_coverage (K : ℕ) (hK : 2 ≤ K) (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀,
      (((Icc 2 n).filter (fun x => ∀ r ∈ canonicalRoots n K, ¬ r ∣ x)).card : ℝ) ≤ ε * (n : ℝ) := by
  classical
  set δ := min (ε / 5) (1 / 5)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ_le_eps : δ ≤ ε / 5 := min_le_left _ _
  set c_hit := Real.exp (-48) / 4
  have hc_pos : 0 < c_hit := by positivity
  have hc_lt1 : c_hit < 1 := by dsimp only [c_hit]; linarith [Real.exp_le_one_iff.mpr (by norm_num : (-48 : ℝ) ≤ 0)]
  obtain ⟨L, hLpow⟩ := exists_pow_lt_of_lt_one hδ_pos (by linarith : 1 - c_hit < 1)
  set A := Nat.ceil ((4 : ℝ) * (L : ℝ) / δ) + 1
  have hA_ge1 : 1 ≤ A := by omega
  have hA_bound : (4 : ℝ) * (L : ℝ) / (A : ℝ) ≤ δ := by
    have h1 : (4 : ℝ) * (L : ℝ) / δ ≤ (A : ℝ) := by
      have := Nat.le_ceil ((4 : ℝ) * (L : ℝ) / δ)
      have h2 : (Nat.ceil ((4 : ℝ) * (L : ℝ) / δ) : ℝ) ≤ (A : ℝ) := Nat.cast_le.mpr (Nat.le_succ _)
      linarith
    rw [div_le_iff₀ (by exact_mod_cast (by omega : 0 < A) : (0 : ℝ) < (A : ℝ))]
    linarith [(div_le_iff₀ hδ_pos).mp h1]
  set Dinv := Nat.ceil (1 / δ) + 1
  have hDinv_bound : 1 / (Dinv : ℝ) ≤ δ := by
    have h1 : 1 / δ ≤ (Dinv : ℝ) := by
      have := Nat.le_ceil (1 / δ)
      have h2 : (Nat.ceil (1 / δ) : ℝ) ≤ (Dinv : ℝ) := by exact_mod_cast Nat.le_succ _
      linarith
    rw [div_le_iff₀ (by exact_mod_cast (by omega : 0 < Dinv) : (0 : ℝ) < (Dinv : ℝ))]
    linarith [(div_le_iff₀ hδ_pos).mp h1]
  obtain ⟨w₀, hw₀_gt, hw₀_prod⟩ := exists_prod_one_sub_inv_le (K - 1) (δ / 2) (by linarith)
  have hw₀_ge2 : 2 ≤ w₀ := by omega
  let stepB : ℕ → ℕ := fun w => max (w + 2) (w ^ A * Dinv + 2)
  let stepW : ℕ → ℕ := fun w =>
    Classical.choose (exists_prod_one_sub_inv_le ((stepB w) ^ 12) (1 / 2) (by norm_num))
  let Wseq : ℕ → ℕ := fun m => Nat.rec w₀ (fun _ prev => stepW prev) m
  have hW_ge2 : ∀ m, 2 ≤ Wseq m := by
    intro m; induction m with
    | zero => exact hw₀_ge2
    | succ m _ =>
      have hgt := (Classical.choose_spec (exists_prod_one_sub_inv_le ((stepB (Wseq m)) ^ 12) (1 / 2) (by norm_num))).1
      have hB2 : 2 ≤ stepB (Wseq m) := le_trans (by omega : 2 ≤ Wseq m + 2) (le_max_left _ _)
      have hB12 : 2 ≤ (stepB (Wseq m)) ^ 12 := le_trans hB2 (Nat.le_self_pow (by omega) _)
      exact hB12.trans hgt.le
  have hW_mono : ∀ m, Wseq m < stepB (Wseq m) ∧ stepB (Wseq m) < (stepB (Wseq m)) ^ 12 ∧
      (stepB (Wseq m)) ^ 12 < Wseq (m + 1) := by
    intro m
    have hB_gt : Wseq m < stepB (Wseq m) := lt_of_lt_of_le (by omega : Wseq m < Wseq m + 2) (le_max_left _ _)
    have hB2 : 2 ≤ stepB (Wseq m) := le_trans (by omega : 2 ≤ Wseq m + 2) (le_max_left _ _)
    have hB12 : stepB (Wseq m) < (stepB (Wseq m)) ^ 12 := by
      calc stepB (Wseq m) = stepB (Wseq m) ^ 1 := (pow_one _).symm
        _ < stepB (Wseq m) ^ 12 := Nat.pow_lt_pow_right (by omega) (by omega)
    have hw_gt := (Classical.choose_spec (exists_prod_one_sub_inv_le ((stepB (Wseq m)) ^ 12) (1 / 2) (by norm_num))).1
    exact ⟨hB_gt, hB12, hw_gt⟩
  have hW_le_of_le : ∀ {i j}, i ≤ j → Wseq i ≤ Wseq j := by
    intro i j hij
    induction hij with
    | refl => exact le_rfl
    | @step k _ ih => obtain ⟨h1, h2, h3⟩ := hW_mono k; exact ih.trans (h1.trans (h2.trans h3)).le
  let Plow : ℕ → ℕ := fun m =>
    ∏ p ∈ (Ioc (Wseq m) (stepB (Wseq m))).filter Nat.Prime, p ^ (Nat.log p ((stepB (Wseq m)) ^ 8) + 1)
  let Pmid : ℕ → ℕ := fun m => ∏ p ∈ (Ioc (stepB (Wseq m)) ((stepB (Wseq m)) ^ 12)).filter Nat.Prime, p
  let Phi : ℕ → ℕ := fun m => ∏ p ∈ (Ioc ((stepB (Wseq m)) ^ 12) (Wseq (m + 1))).filter Nat.Prime, p
  let Qm : ℕ → ℕ := fun m => Plow m * Pmid m * Phi m
  let Hm : ℕ → ℕ → Prop := fun m x =>
    Nat.gcd x (Plow m) < (stepB (Wseq m)) ^ 8 ∧ Nat.Coprime x (Pmid m) ∧ ¬ Nat.Coprime x (Phi m)
  have hPlow_pos : ∀ m, 0 < Plow m := fun m => Finset.prod_pos fun p hp => pow_pos (mem_filter.mp hp).2.pos _
  have hPmid_pos : ∀ m, 0 < Pmid m := fun m => Finset.prod_pos fun p hp => (mem_filter.mp hp).2.pos
  have hPhi_pos : ∀ m, 0 < Phi m := fun m => Finset.prod_pos fun p hp => (mem_filter.mp hp).2.pos
  have hQm_pos : ∀ m, 0 < Qm m := fun m => mul_pos (mul_pos (hPlow_pos m) (hPmid_pos m)) (hPhi_pos m)
  have hQm_prime_band : ∀ m p, p.Prime → p ∣ Qm m → Wseq m < p ∧ p ≤ Wseq (m + 1) := by
    intro m p hpr hd; obtain ⟨h1, h2, h3⟩ := hW_mono m
    rcases hpr.dvd_mul.mp hd with hd12 | hd3
    · rcases hpr.dvd_mul.mp hd12 with hd1 | hd2
      · obtain ⟨q, hq, hdq⟩ := (prime_dvd_finset_prod_iff hpr).mp hd1
        have hqp := (Nat.prime_dvd_prime_iff_eq hpr (mem_filter.mp hq).2).mp (hpr.dvd_of_dvd_pow hdq)
        subst hqp; have := mem_Ioc.mp (mem_filter.mp hq).1; omega
      · obtain ⟨q, hq, hdq⟩ := (prime_dvd_finset_prod_iff hpr).mp hd2
        have hqp := (Nat.prime_dvd_prime_iff_eq hpr (mem_filter.mp hq).2).mp hdq
        subst hqp; have := mem_Ioc.mp (mem_filter.mp hq).1; omega
    · obtain ⟨q, hq, hdq⟩ := (prime_dvd_finset_prod_iff hpr).mp hd3
      have hqp := (Nat.prime_dvd_prime_iff_eq hpr (mem_filter.mp hq).2).mp hdq
      subst hqp; have := mem_Ioc.mp (mem_filter.mp hq).1; omega
  have hQm_coprime : ∀ m₁ m₂, m₁ < m₂ → Nat.Coprime (Qm m₁) (Qm m₂) := by
    intro m₁ m₂ hlt; rw [Nat.coprime_iff_gcd_eq_one]; by_contra hne
    set p := (Nat.gcd (Qm m₁) (Qm m₂)).minFac; have hpr := Nat.minFac_prime hne
    have hb1 := hQm_prime_band m₁ p hpr (dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left _ _))
    have hb2 := hQm_prime_band m₂ p hpr (dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right _ _))
    exact (not_lt_of_ge (hb1.2.trans (hW_le_of_le (Nat.succ_le_of_lt hlt)))) hb2.1
  have hHm_per : ∀ m, Periodic (Qm m) (Hm m) := fun m x => by
    have h1 := gcd_add_of_dvd (x := x) (dvd_trans (dvd_mul_right (Plow m) (Pmid m)) (dvd_mul_right _ (Phi m)))
    have h2 := gcd_add_of_dvd (x := x) (dvd_trans (dvd_mul_left (Pmid m) (Plow m)) (dvd_mul_right _ (Phi m)))
    have h3 := gcd_add_of_dvd (x := x) (dvd_mul_left (Phi m) (Plow m * Pmid m))
    simp only [Hm, Qm, Nat.Coprime, h1, h2, h3]
  have hHm_good_card : ∀ m, (((range (Qm m)).filter (Hm m)).card : ℝ) ≥ c_hit * (Qm m : ℝ) := by
    intro m; obtain ⟨h1, h2, h3⟩ := hW_mono m
    have hcop12 : Nat.Coprime (Plow m) (Pmid m) := by
      rw [Nat.coprime_iff_gcd_eq_one]; by_contra hne
      set p := (Nat.gcd (Plow m) (Pmid m)).minFac; have hpr := Nat.minFac_prime hne
      obtain ⟨q1, hq1, hd1⟩ := (prime_dvd_finset_prod_iff hpr).mp (dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left _ _))
      obtain ⟨q2, hq2, hd2⟩ := (prime_dvd_finset_prod_iff hpr).mp (dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right _ _))
      have hp1 := (Nat.prime_dvd_prime_iff_eq hpr (mem_filter.mp hq1).2).mp (hpr.dvd_of_dvd_pow hd1)
      have hp2 := (Nat.prime_dvd_prime_iff_eq hpr (mem_filter.mp hq2).2).mp hd2
      have := (mem_Ioc.mp (mem_filter.mp hq1).1).2; have := (mem_Ioc.mp (mem_filter.mp hq2).1).1; omega
    have hcop12_3 : Nat.Coprime (Plow m * Pmid m) (Phi m) := by
      rw [Nat.coprime_iff_gcd_eq_one]; by_contra hne
      set p := (Nat.gcd (Plow m * Pmid m) (Phi m)).minFac; have hpr := Nat.minFac_prime hne
      obtain ⟨q3, hq3, hd3⟩ := (prime_dvd_finset_prod_iff hpr).mp (dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right _ _))
      have hp3 := (Nat.prime_dvd_prime_iff_eq hpr (mem_filter.mp hq3).2).mp hd3
      have hgt12 := (mem_Ioc.mp (mem_filter.mp hq3).1).1
      rcases hpr.dvd_mul.mp (dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left _ _)) with hd1 | hd2
      · obtain ⟨q1, hq1, hd1'⟩ := (prime_dvd_finset_prod_iff hpr).mp hd1
        have hp1 := (Nat.prime_dvd_prime_iff_eq hpr (mem_filter.mp hq1).2).mp (hpr.dvd_of_dvd_pow hd1')
        have := (mem_Ioc.mp (mem_filter.mp hq1).1).2; omega
      · obtain ⟨q2, hq2, hd2'⟩ := (prime_dvd_finset_prod_iff hpr).mp hd2
        have hp2 := (Nat.prime_dvd_prime_iff_eq hpr (mem_filter.mp hq2).2).mp hd2'
        have := (mem_Ioc.mp (mem_filter.mp hq2).1).2; omega
    have hper1 : Periodic (Plow m) (fun x => Nat.gcd x (Plow m) < (stepB (Wseq m)) ^ 8) := fun x => by
      simp only [gcd_add_of_dvd dvd_rfl]
    have hper2 : Periodic (Pmid m) (fun x => Nat.Coprime x (Pmid m)) := fun x => by
      simp only [Nat.Coprime, gcd_add_of_dvd dvd_rfl]
    have hper3 : Periodic (Phi m) (fun x => ¬ Nat.Coprime x (Phi m)) := fun x => by
      simp only [Nat.Coprime, gcd_add_of_dvd dvd_rfl]
    have hper12 : Periodic (Plow m * Pmid m)
        (fun x => Nat.gcd x (Plow m) < (stepB (Wseq m)) ^ 8 ∧ Nat.Coprime x (Pmid m)) := fun x => by
      simp only [Nat.Coprime, gcd_add_of_dvd (dvd_mul_right (Plow m) (Pmid m)),
        gcd_add_of_dvd (dvd_mul_left (Pmid m) (Plow m))]
    have hcard_eq : ((range (Qm m)).filter (Hm m)).card =
        ((range (Plow m)).filter (fun x => Nat.gcd x (Plow m) < (stepB (Wseq m)) ^ 8)).card *
        ((range (Pmid m)).filter (fun x => Nat.Coprime x (Pmid m))).card *
        ((range (Phi m)).filter (fun x => ¬ Nat.Coprime x (Phi m))).card := by
      have hpred : Hm m = (fun x => (Nat.gcd x (Plow m) < (stepB (Wseq m)) ^ 8 ∧ Nat.Coprime x (Pmid m)) ∧
          ¬ Nat.Coprime x (Phi m)) := by funext x; exact propext and_assoc.symm
      simp only [hpred, Qm]
      rw [card_filter_range_mul_of_coprime (mul_pos (hPlow_pos m) (hPmid_pos m)) (hPhi_pos m) hcop12_3 hper12 hper3,
        card_filter_range_mul_of_coprime (hPlow_pos m) (hPmid_pos m) hcop12 hper1 hper2]
    have hB2 : 2 ≤ stepB (Wseq m) := le_trans (by omega : 2 ≤ Wseq m + 2) (le_max_left _ _)
    have hc1 := card_low_good_ge (Wseq m) (stepB (Wseq m)) hB2
    have hc2 : Real.exp (-48) * (Pmid m : ℝ) ≤
        (((range (Pmid m)).filter (fun x => Nat.Coprime x (Pmid m))).card : ℝ) := by
      rw [card_coprime_prod_primes _ (fun p hp => (mem_filter.mp hp).2)]
      have hrat : ((∏ p ∈ (Ioc (stepB (Wseq m)) ((stepB (Wseq m)) ^ 12)).filter Nat.Prime, (p - 1) : ℕ) : ℝ) =
          (Pmid m : ℝ) * ∏ p ∈ (Ioc (stepB (Wseq m)) ((stepB (Wseq m)) ^ 12)).filter Nat.Prime, (1 - 1 / (p : ℝ)) := by
        unfold Pmid; push_cast [Nat.cast_prod]; rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun p hp => ?_
        have hpne : (p : ℝ) ≠ 0 := by exact_mod_cast (mem_filter.mp hp).2.ne_zero
        rw [Nat.cast_sub (mem_filter.mp hp).2.one_lt.le, Nat.cast_one]; field_simp
      rw [hrat, mul_comm (Real.exp (-48))]; exact mul_le_mul_of_nonneg_left (prod_one_sub_inv_ge _ hB2) (Nat.cast_nonneg _)
    have hc3 : (Phi m : ℝ) / 2 ≤
        (((range (Phi m)).filter (fun x => ¬ Nat.Coprime x (Phi m))).card : ℝ) := by
      have hcomp := Finset.card_filter_add_card_filter_not (s := range (Phi m)) (p := fun x => Nat.Coprime x (Phi m))
      rw [card_range, card_coprime_prod_primes _ (fun p hp => (mem_filter.mp hp).2)] at hcomp
      have hrat : ((∏ p ∈ (Ioc ((stepB (Wseq m)) ^ 12) (Wseq (m + 1))).filter Nat.Prime, (p - 1) : ℕ) : ℝ) =
          (Phi m : ℝ) * ∏ p ∈ (Ioc ((stepB (Wseq m)) ^ 12) (Wseq (m + 1))).filter Nat.Prime, (1 - 1 / (p : ℝ)) := by
        unfold Phi; push_cast [Nat.cast_prod]; rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun p hp => ?_
        have hpne : (p : ℝ) ≠ 0 := by exact_mod_cast (mem_filter.mp hp).2.ne_zero
        rw [Nat.cast_sub (mem_filter.mp hp).2.one_lt.le, Nat.cast_one]; field_simp
      have hspec := (Classical.choose_spec (exists_prod_one_sub_inv_le ((stepB (Wseq m)) ^ 12) (1 / 2) (by norm_num))).2
      have hcop_le : ((∏ p ∈ (Ioc ((stepB (Wseq m)) ^ 12) (Wseq (m + 1))).filter Nat.Prime, (p - 1) : ℕ) : ℝ) ≤
          (Phi m : ℝ) / 2 := by
        rw [hrat, div_eq_mul_inv]
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        have hs : (∏ p ∈ (Ioc ((stepB (Wseq m)) ^ 12) (Wseq (m + 1))).filter Nat.Prime, (1 - 1 / (p : ℝ))) ≤ 1 / 2 := hspec
        rwa [one_div (2 : ℝ)] at hs
      have hcomp_r : ((∏ p ∈ (Ioc ((stepB (Wseq m)) ^ 12) (Wseq (m + 1))).filter Nat.Prime, (p - 1) : ℕ) : ℝ) +
          (((range (Phi m)).filter (fun x => ¬ Nat.Coprime x (Phi m))).card : ℝ) = (Phi m : ℝ) := by exact_mod_cast hcomp
      linarith only [hcomp_r, hcop_le]
    have hcard_r : (((range (Qm m)).filter (Hm m)).card : ℝ) =
        (((range (Plow m)).filter (fun x => Nat.gcd x (Plow m) < (stepB (Wseq m)) ^ 8)).card : ℝ) *
        (((range (Pmid m)).filter (fun x => Nat.Coprime x (Pmid m))).card : ℝ) *
        (((range (Phi m)).filter (fun x => ¬ Nat.Coprime x (Phi m))).card : ℝ) := by exact_mod_cast hcard_eq
    rw [hcard_r]
    have hQm_r : (Qm m : ℝ) = (Plow m : ℝ) * (Pmid m : ℝ) * (Phi m : ℝ) := by unfold Qm; push_cast; ring
    rw [hQm_r]
    have hmul123 := mul_le_mul (mul_le_mul hc1 hc2 (by positivity) (by positivity)) hc3 (by positivity) (by positivity)
    calc c_hit * ((Plow m : ℝ) * (Pmid m : ℝ) * (Phi m : ℝ))
        = ((Plow m : ℝ) / 2) * (Real.exp (-48) * (Pmid m : ℝ)) * ((Phi m : ℝ) / 2) := by unfold c_hit; ring
      _ ≤ _ := hmul123
  obtain ⟨hQ_per, hQ_pos, hQ_card⟩ := coverage_missed_bands Qm Hm c_hit hc_lt1.le
    hQm_pos hQm_coprime hHm_per (fun m => by
      convert! hHm_good_card m using 0
      congr!) L
  set QL := ∏ m ∈ range L, Qm m
  set P0 := ∏ p ∈ (Ioc (K - 1) w₀).filter Nat.Prime, p
  have hP0_pos : 0 < P0 := Finset.prod_pos fun p hp => (mem_filter.mp hp).2.pos
  set N₀ := Nat.ceil ((2 * (P0 : ℝ) + (QL : ℝ)) / δ) + 10
  refine ⟨N₀, fun n hn => ?_⟩
  set B1 := (Icc 2 n).filter (fun x : ℕ => (x : ℝ) < δ * (n : ℝ))
  set B2 := (Icc 1 n).filter (fun x => Nat.Coprime x P0)
  set B3 := (range L).biUnion (fun m => (Icc 1 n).filter (fun x => (Wseq m) ^ A < smoothPart (Wseq m) x))
  set B4 := (Icc 1 n).filter (fun x => ∀ m < L, ¬ Hm m x)
  have huncov_sub : (Icc 2 n).filter (fun x => ∀ r ∈ canonicalRoots n K, ¬ r ∣ x) ⊆ B1 ∪ B2 ∪ B3 ∪ B4 := by
    intro x hx; obtain ⟨hxIcc, hno⟩ := mem_filter.mp hx; obtain ⟨hx2, hxn⟩ := mem_Icc.mp hxIcc
    by_contra hnot; simp only [mem_union, not_or] at hnot
    obtain ⟨⟨⟨hnot1, hnot2⟩, hnot3⟩, hnot4⟩ := hnot
    have hx_ge : δ * (n : ℝ) ≤ (x : ℝ) := by by_contra hlt; exact hnot1 (mem_filter.mpr ⟨hxIcc, lt_of_not_ge hlt⟩)
    have hnot_cop0 : ¬ Nat.Coprime x P0 := fun hc => hnot2 (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hxn⟩, hc⟩)
    have hs0_ge_K : K ≤ smoothPart w₀ x := by
      set p := (Nat.gcd x P0).minFac; have hpr := Nat.minFac_prime hnot_cop0
      obtain ⟨q, hq, hdq⟩ := (prime_dvd_finset_prod_iff hpr).mp (dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right _ _))
      have hpq := (Nat.prime_dvd_prime_iff_eq hpr (mem_filter.mp hq).2).mp hdq; subst q
      have hIoc := mem_Ioc.mp (mem_filter.mp hq).1
      have hp_dvd_x : p ∣ x := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left _ _)
      have hp_dvd_s : p ∣ smoothPart w₀ x :=
        dvd_trans (dvd_pow_self p (hpr.factorization_pos_of_dvd (by omega) hp_dvd_x).ne')
          (Finset.dvd_prod_of_mem _ (mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpr, hp_dvd_x, by omega⟩, hIoc.2⟩))
      exact le_trans (by omega : K ≤ p) (Nat.le_of_dvd (smoothPart_pos w₀ x) hp_dvd_s)
    have hgood_smooth : ∀ m < L, smoothPart (Wseq m) x ≤ (Wseq m) ^ A := fun m hm => by
      by_contra hgt; push Not at hgt
      exact hnot3 (mem_biUnion.mpr ⟨m, mem_range.mpr hm, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hxn⟩, hgt⟩⟩)
    have hex_m : ∃ m < L, Hm m x := by
      by_contra hall; push Not at hall; exact hnot4 (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hxn⟩, hall⟩)
    obtain ⟨m, hmL, hlow, hmid, hhi⟩ := hex_m
    set Bm := stepB (Wseq m); set zm := Bm ^ 12
    have hsz_eq := smoothPart_split_of_coprime (hW_mono m).1.le (hW_mono m).2.1.le hmid
    have hsz_le : smoothPart zm x ≤ (Wseq m) ^ A * Bm ^ 8 := by
      rw [hsz_eq]; exact Nat.mul_le_mul (hgood_smooth m hmL) (by rw [bandPart_eq_gcd_of_lt (by omega) hlow]; exact hlow.le)
    have hsz_real : (smoothPart zm x : ℝ) ≤ δ * (zm : ℝ) := by
      have hBm_ge : (Wseq m) ^ A * Dinv ≤ Bm := le_trans (Nat.le_add_right _ 2) (le_max_right _ _)
      have hB2 : 2 ≤ Bm := le_trans (by omega : 2 ≤ Wseq m + 2) (le_max_left _ _)
      have hnat_mul : (Wseq m) ^ A * Bm ^ 8 * Dinv ≤ zm := by
        calc (Wseq m) ^ A * Bm ^ 8 * Dinv = ((Wseq m) ^ A * Dinv) * Bm ^ 8 := by ring
          _ ≤ Bm ^ 4 * Bm ^ 8 := Nat.mul_le_mul_right _ (le_trans hBm_ge (Nat.le_self_pow (by omega) Bm))
          _ = Bm ^ 12 := by ring
      calc (smoothPart zm x : ℝ)
          ≤ (((Wseq m) ^ A * Bm ^ 8 : ℕ) : ℝ) := by exact_mod_cast hsz_le
        _ ≤ (zm : ℝ) / (Dinv : ℝ) := by
            rw [le_div_iff₀ (by exact_mod_cast (by omega : 0 < Dinv))]; exact_mod_cast hnat_mul
        _ = (1 / (Dinv : ℝ)) * (zm : ℝ) := by ring
        _ ≤ δ * (zm : ℝ) := mul_le_mul_of_nonneg_right hDinv_bound (Nat.cast_nonneg _)
    have hsz_ge_K : K ≤ smoothPart zm x :=
      le_trans hs0_ge_K (Nat.le_of_dvd (smoothPart_pos zm x)
        (smoothPart_dvd_of_le (le_trans (hW_le_of_le (Nat.zero_le m)) (le_trans (hW_mono m).1.le (hW_mono m).2.1.le))))
    have hex_p_gt : ∃ p ∈ descPrimes x, zm < p := by
      set p := (Nat.gcd x (Phi m)).minFac; have hpr := Nat.minFac_prime hhi
      obtain ⟨q, hq, hdq⟩ := (prime_dvd_finset_prod_iff hpr).mp (dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right _ _))
      have hpq := (Nat.prime_dvd_prime_iff_eq hpr (mem_filter.mp hq).2).mp hdq; subst q
      have hp_dvd_x : p ∣ x := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left _ _)
      have hcnt : 0 < (descPrimes x).count p := by
        have h1 := factorization_list_prod_primes (descPrimes x) (fun r hr => descPrimes_prime hr) p
        rw [descPrimes_prod (by omega)] at h1; rw [← h1]
        exact hpr.factorization_pos_of_dvd (by omega) hp_dvd_x
      exact ⟨p, List.count_pos_iff.mp hcnt, (mem_Ioc.mp (mem_filter.mp hq).1).1⟩
    obtain ⟨r, hr, hrx⟩ := coverage_root_of_smooth_bounds (by omega) hx2 hxn hδ_pos hx_ge hsz_real hsz_ge_K hex_p_gt
    exact hno r hr hrx
  have hB1 : (B1.card : ℝ) ≤ δ * (n : ℝ) := by
    have hsub : B1 ⊆ Icc 1 (Nat.floor (δ * (n : ℝ))) := fun x hx => by
      obtain ⟨hIcc, hlt⟩ := mem_filter.mp hx
      exact mem_Icc.mpr ⟨by have := (mem_Icc.mp hIcc).1; omega, Nat.le_floor hlt.le⟩
    calc (B1.card : ℝ) ≤ ((Icc 1 (Nat.floor (δ * (n : ℝ)))).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
      _ = (Nat.floor (δ * (n : ℝ)) : ℝ) := by rw [Nat.card_Icc]; simp
      _ ≤ δ * (n : ℝ) := Nat.floor_le (by positivity)
  have hB2 : (B2.card : ℝ) ≤ (δ / 2) * (n : ℝ) + (P0 : ℝ) := by
    have hper0 : Periodic P0 (fun x => Nat.Coprime x P0) := fun x => by simp only [Nat.Coprime, gcd_add_of_dvd dvd_rfl]
    have h1 := card_filter_Icc_le_of_periodic (n := n) hP0_pos hper0
    rw [card_coprime_prod_primes _ (fun p hp => (mem_filter.mp hp).2)] at h1
    have hrat : ((∏ p ∈ (Ioc (K - 1) w₀).filter Nat.Prime, (p - 1) : ℕ) : ℝ) =
        (P0 : ℝ) * ∏ p ∈ (Ioc (K - 1) w₀).filter Nat.Prime, (1 - 1 / (p : ℝ)) := by
      unfold P0; push_cast [Nat.cast_prod]; rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hpne : (p : ℝ) ≠ 0 := by exact_mod_cast (mem_filter.mp hp).2.ne_zero
      rw [Nat.cast_sub (mem_filter.mp hp).2.one_lt.le, Nat.cast_one]; field_simp
    have hcop_le : ((∏ p ∈ (Ioc (K - 1) w₀).filter Nat.Prime, (p - 1) : ℕ) : ℝ) ≤ (δ / 2) * (P0 : ℝ) := by
      rw [hrat, mul_comm (δ / 2)]; exact mul_le_mul_of_nonneg_left hw₀_prod (Nat.cast_nonneg _)
    have hdiv_le : ((n / P0 : ℕ) : ℝ) * (P0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.div_mul_le_self n P0
    calc (B2.card : ℝ)
        ≤ (((n / P0 : ℕ) : ℝ) + 1) * ((∏ p ∈ (Ioc (K - 1) w₀).filter Nat.Prime, (p - 1) : ℕ) : ℝ) := by
          have : (B2.card : ℝ) ≤ (((n / P0 + 1) * ∏ p ∈ (Ioc (K - 1) w₀).filter Nat.Prime, (p - 1) : ℕ) : ℝ) := by exact_mod_cast h1
          simpa [Nat.cast_mul, Nat.cast_add] using this
      _ ≤ (((n / P0 : ℕ) : ℝ) + 1) * ((δ / 2) * (P0 : ℝ)) := mul_le_mul_of_nonneg_left hcop_le (by positivity)
      _ = (δ / 2) * (((n / P0 : ℕ) : ℝ) * (P0 : ℝ)) + (δ / 2) * (P0 : ℝ) := by ring
      _ ≤ (δ / 2) * (n : ℝ) + (P0 : ℝ) := by
          apply add_le_add (mul_le_mul_of_nonneg_left hdiv_le (by positivity))
          exact mul_le_of_le_one_left (Nat.cast_nonneg _) (by linarith only [min_le_right (ε / 5) (1 / 5)] : δ / 2 ≤ 1)
  have hB3 : (B3.card : ℝ) ≤ δ * (n : ℝ) := by
    have h1 : (B3.card : ℝ) ≤ ∑ m ∈ range L,
        (((Icc 1 n).filter (fun x => (Wseq m) ^ A < smoothPart (Wseq m) x)).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    calc (B3.card : ℝ)
        ≤ ∑ m ∈ range L, ((4 : ℝ) / (A : ℝ) * (n : ℝ)) :=
          le_trans h1 (Finset.sum_le_sum fun m _ => card_bad_smoothPart_le (Wseq m) A n (hW_ge2 m) hA_ge1)
      _ = (4 : ℝ) * (L : ℝ) / (A : ℝ) * (n : ℝ) := by simp; ring
      _ ≤ δ * (n : ℝ) := mul_le_mul_of_nonneg_right hA_bound (Nat.cast_nonneg n)
  have hB4 : (B4.card : ℝ) ≤ δ * (n : ℝ) + (QL : ℝ) := by
    have h1 := card_filter_Icc_le_of_periodic (n := n) hQ_pos hQ_per
    have hQ_le : (((range QL).filter (fun x => ∀ m < L, ¬ Hm m x)).card : ℝ) ≤ δ * (QL : ℝ) := by
      apply le_trans _ (mul_le_mul_of_nonneg_right hLpow.le (Nat.cast_nonneg _))
      convert! hQ_card using 0
      congr!
    have hdiv_le : ((n / QL : ℕ) : ℝ) * (QL : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.div_mul_le_self n QL
    calc (B4.card : ℝ)
        ≤ (((n / QL : ℕ) : ℝ) + 1) * (((range QL).filter (fun x => ∀ m < L, ¬ Hm m x)).card : ℝ) := by
          have : (B4.card : ℝ) ≤ (((n / QL + 1) * ((range QL).filter (fun x => ∀ m < L, ¬ Hm m x)).card : ℕ) : ℝ) := by exact_mod_cast h1
          simpa [Nat.cast_mul, Nat.cast_add] using this
      _ ≤ (((n / QL : ℕ) : ℝ) + 1) * (δ * (QL : ℝ)) := mul_le_mul_of_nonneg_left hQ_le (by positivity)
      _ = δ * (((n / QL : ℕ) : ℝ) * (QL : ℝ)) + δ * (QL : ℝ) := by ring
      _ ≤ δ * (n : ℝ) + (QL : ℝ) := by
          apply add_le_add (mul_le_mul_of_nonneg_left hdiv_le hδ_pos.le)
          exact mul_le_of_le_one_left (Nat.cast_nonneg _) (by linarith only [min_le_right (ε / 5) (1 / 5)] : δ ≤ 1)
  have htail : (P0 : ℝ) + (QL : ℝ) ≤ (3 / 2) * δ * (n : ℝ) := by
    have hn_ge : (2 * (P0 : ℝ) + (QL : ℝ)) / δ ≤ (n : ℝ) := by
      have := Nat.le_ceil ((2 * (P0 : ℝ) + (QL : ℝ)) / δ)
      have h2 : (Nat.ceil ((2 * (P0 : ℝ) + (QL : ℝ)) / δ) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil ((2 * (P0 : ℝ) + (QL : ℝ)) / δ) ≤ n)
      linarith
    linarith only [(div_le_iff₀ hδ_pos).mp hn_ge, (Nat.cast_nonneg P0 : (0 : ℝ) ≤ P0), mul_nonneg hδ_pos.le (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hcard_union : (((Icc 2 n).filter (fun x => ∀ r ∈ canonicalRoots n K, ¬ r ∣ x)).card : ℝ) ≤
      (B1.card : ℝ) + (B2.card : ℝ) + (B3.card : ℝ) + (B4.card : ℝ) := by
    have hnat : ((Icc 2 n).filter (fun x => ∀ r ∈ canonicalRoots n K, ¬ r ∣ x)).card ≤
        B1.card + B2.card + B3.card + B4.card :=
      le_trans (Finset.card_le_card huncov_sub)
        (le_trans (Finset.card_union_le _ _) (by linarith [Finset.card_union_le (B1 ∪ B2) B3, Finset.card_union_le B1 B2]))
    exact_mod_cast hnat
  linarith only [hcard_union, hB1, hB2, hB3, hB4, htail, mul_le_mul_of_nonneg_right hδ_le_eps (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

end OpenProofs.Lib.Erdos872Coverage
