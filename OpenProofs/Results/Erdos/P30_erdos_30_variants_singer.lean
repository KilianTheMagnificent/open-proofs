import FormalConjectures.ErdosProblems.«30»
import OpenProofs.Lib.PrimeNumberTheorem

/-!
# `Erdos30.erdos_30.variants.singer`

Upstream: `Erdos30.erdos_30.variants.singer` (category research solved), `FormalConjectures/ErdosProblems/30.lean` line 123.
Proof idea: First, Bose's 1942 finite-field construction gives a Sidon set of size `p` inside
`{1, …, p^2}` for every prime `p`: take a multiplicative generator `g` of `(GaloisField p 2)ˣ`
(which has order `p^2 - 1` and cannot lie in `ZMod p`) and define `e c ∈ {1, …, p^2 - 1}` so that
`g ^ (e c - 1) = g + c` for each `c : ZMod p`. Expanding `(g + a)(g + b) = (g + c)(g + d)` using
`ZMod p`-linear independence of `{1, g}` yields `a + b = c + d` and `a * b = c * d`, hence
`{a, b} = {c, d}`. Thus `p ≤ h (p^2)`. Second, the verified Prime Number Theorem
(`Chebyshev.psi x / x → 1`) together with `Chebyshev.psi_sub_theta_le` implies
`Chebyshev.theta x / x → 1`, so for every `ε ∈ (0, 1)` and sufficiently large `N` there exists a
prime `p ∈ [(1 - ε) √N, √N]`, giving `(1 - ε) √N ≤ p ≤ h (p^2) ≤ h N`.
-/

open Filter
open scoped Asymptotics Pointwise Topology
open Erdos30

namespace OpenProofs.Erdos30

private lemma e30Singer_h_mono {M N : ℕ} (hMN : M ≤ N) : h M ≤ h N := by
  unfold h Finset.maxSidonSubsetCard
  refine Finset.sup_mono ?_
  intro B hB
  simp only [Finset.mem_filter, Finset.mem_powerset] at hB ⊢
  exact ⟨hB.1.trans (Finset.Icc_subset_Icc_right hMN), hB.2⟩

private lemma e30Singer_bose_card (p : ℕ) (hp : p.Prime) : p ≤ h (p ^ 2) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let K := GaloisField p 2
  letI : Fintype K := Fintype.ofFinite K
  have hcardK_nat : Nat.card K = p ^ 2 := GaloisField.card p 2 (by norm_num)
  have hcardK : Fintype.card K = p ^ 2 := by
    rw [← Nat.card_eq_fintype_card]
    exact hcardK_nat
  have hcardUnits : Fintype.card Kˣ = p ^ 2 - 1 := by
    rw [Fintype.card_units, hcardK]
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hord : orderOf g = p ^ 2 - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, hcardUnits]
  have hp2 : 2 ≤ p := hp.two_le
  have hord_pos : 0 < orderOf g := by
    rw [hord]
    have : 4 ≤ p ^ 2 := by nlinarith
    omega
  have hg_not_base : ∀ c : ZMod p, (g : K) ≠ algebraMap (ZMod p) K c := by
    intro c hc
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [map_zero] at hc
      exact g.ne_zero hc
    have hpowc : c ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hc0
    have hpowg : g ^ (p - 1) = 1 := by
      apply Units.ext
      push_cast
      rw [hc, ← map_pow, hpowc, map_one]
    have hdvd : orderOf g ∣ p - 1 := orderOf_dvd_of_pow_eq_one hpowg
    have hle : orderOf g ≤ p - 1 := Nat.le_of_dvd (by omega) hdvd
    rw [hord] at hle
    have hsq_gt : p < p ^ 2 := by nlinarith
    omega
  have hadd_ne : ∀ c : ZMod p, (g : K) + algebraMap (ZMod p) K c ≠ 0 := by
    intro c h0
    apply hg_not_base (-c)
    rw [map_neg]
    exact eq_neg_of_add_eq_zero_left h0
  have hex_exp : ∀ c : ZMod p, ∃ m : ℕ, m < p ^ 2 - 1 ∧
      (g : K) ^ m = (g : K) + algebraMap (ZMod p) K c := by
    intro c
    let u : Kˣ := Units.mk0 ((g : K) + algebraMap (ZMod p) K c) (hadd_ne c)
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hg u)
    have hord_int : (0 : ℤ) < (orderOf g : ℤ) := by exact_mod_cast hord_pos
    let r : ℤ := k % (orderOf g : ℤ)
    have hr0 : 0 ≤ r := Int.emod_nonneg k hord_int.ne'
    have hrlt : r < (orderOf g : ℤ) := Int.emod_lt_of_pos k hord_int
    refine ⟨r.toNat, ?_, ?_⟩
    · rw [← hord]
      omega
    · have hk_eq : k = (orderOf g : ℤ) * (k / (orderOf g : ℤ)) + r :=
        (Int.mul_ediv_add_emod k (orderOf g : ℤ)).symm
      have hu_eq : g ^ r.toNat = u := by
        have h1 : g ^ k = g ^ r := by
          rw [hk_eq, zpow_add, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow, one_mul]
        have h2 : g ^ (r.toNat : ℤ) = g ^ r := by rw [Int.toNat_of_nonneg hr0]
        rw [← zpow_natCast, h2, ← h1, hk]
      have hval := congrArg Units.val hu_eq
      simpa [u] using hval
  choose e he_lt he_pow using hex_exp
  let f : ZMod p → ℕ := fun c => e c + 1
  have hf_inj : Function.Injective f := by
    intro a b hab
    have heab : e a = e b := by
      dsimp only [f] at hab
      omega
    have hK : (g : K) + algebraMap (ZMod p) K a = (g : K) + algebraMap (ZMod p) K b := by
      rw [← he_pow a, ← he_pow b, heab]
    have hmap : algebraMap (ZMod p) K a = algebraMap (ZMod p) K b := add_left_cancel hK
    exact (algebraMap (ZMod p) K).injective hmap
  let B : Finset ℕ := Finset.univ.image f
  have hB_sub : B ⊆ Finset.Icc 1 (p ^ 2) := by
    intro x hx
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hx
    have hlt := he_lt c
    simp only [Finset.mem_Icc, f]
    omega
  have hB_card : B.card = p := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, ZMod.card]
  have hB_sidon : IsSidon (B : Set ℕ) := by
    intro i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ hsum
    simp only [B, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hi₁ hj₁ hi₂ hj₂
    obtain ⟨a, rfl⟩ := hi₁
    obtain ⟨c, rfl⟩ := hj₁
    obtain ⟨b, rfl⟩ := hi₂
    obtain ⟨d, rfl⟩ := hj₂
    have he_eq : e a + e b = e c + e d := by
      dsimp only [f] at hsum
      omega
    have hmulK : ((g : K) + algebraMap (ZMod p) K a) * ((g : K) + algebraMap (ZMod p) K b) =
        ((g : K) + algebraMap (ZMod p) K c) * ((g : K) + algebraMap (ZMod p) K d) := by
      rw [← he_pow a, ← he_pow b, ← he_pow c, ← he_pow d, ← pow_add, ← pow_add, he_eq]
    have hlin : algebraMap (ZMod p) K (a + b - (c + d)) * (g : K) +
        algebraMap (ZMod p) K (a * b - c * d) = 0 := by
      simp only [map_sub, map_add, map_mul]
      linear_combination hmulK
    have hsum_eq : a + b = c + d := by
      by_contra hne
      have hsub_ne : a + b - (c + d) ≠ 0 := sub_ne_zero.mpr hne
      have hmap_ne : algebraMap (ZMod p) K (a + b - (c + d)) ≠ 0 :=
        (map_ne_zero (algebraMap (ZMod p) K)).mpr hsub_ne
      apply hg_not_base (-(a * b - c * d) / (a + b - (c + d)))
      rw [map_div₀, map_neg]
      apply mul_left_cancel₀ hmap_ne
      rw [mul_div_cancel₀ _ hmap_ne]
      exact eq_neg_of_add_eq_zero_left hlin
    have hprod_eq : a * b = c * d := by
      rw [hsum_eq, sub_self, map_zero, zero_mul, zero_add] at hlin
      exact sub_eq_zero.mp ((algebraMap (ZMod p) K).injective (by simpa using hlin))
    have hpoly : (a - c) * (a - d) = 0 := by
      linear_combination a * hsum_eq - hprod_eq
    rcases mul_eq_zero.mp hpoly with hac | had
    · have ha : a = c := sub_eq_zero.mp hac
      have hb : b = d := by
        rw [ha] at hsum_eq
        exact add_left_cancel hsum_eq
      exact Or.inl ⟨congrArg f ha, congrArg f hb⟩
    · have ha : a = d := sub_eq_zero.mp had
      have hb : b = c := by
        rw [ha] at hsum_eq
        rw [add_comm c d] at hsum_eq
        exact add_left_cancel hsum_eq
      exact Or.inr ⟨congrArg f ha, congrArg f hb⟩
  calc
    p = B.card := hB_card.symm
    _ ≤ h (p ^ 2) := by
      unfold h Finset.maxSidonSubsetCard
      exact Finset.le_sup (f := Finset.card)
        (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hB_sub, hB_sidon⟩)

private lemma e30Singer_tendsto_theta_div_self :
    Tendsto (fun x : ℝ => Chebyshev.theta x / x) atTop (𝓝 1) := by
  have hpsi := OpenProofs.Lib.PrimeNumberTheorem.tendsto_psi_div_self
  have hlog : Tendsto (fun x : ℝ => 2 * Real.log x / Real.sqrt x) atTop (𝓝 0) := by
    have h1 : (fun x : ℝ => Real.log x) =o[atTop] (fun x : ℝ => x ^ ((1 : ℝ) / 2)) :=
      isLittleO_log_rpow_atTop (by norm_num)
    have h2 : Tendsto (fun x : ℝ => Real.log x / x ^ ((1 : ℝ) / 2)) atTop (𝓝 0) :=
      h1.tendsto_div_nhds_zero
    have h3 : Tendsto (fun x : ℝ => 2 * (Real.log x / x ^ ((1 : ℝ) / 2))) atTop (𝓝 (2 * 0)) :=
      h2.const_mul 2
    rw [mul_zero] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [Real.sqrt_eq_rpow]
    ring
  have hdiff : Tendsto (fun x : ℝ => (Chebyshev.psi x - Chebyshev.theta x) / x) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ hlog
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      exact div_nonneg (sub_nonneg.mpr (Chebyshev.theta_le_psi x)) hx.le
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
      have hle := Chebyshev.psi_sub_theta_le hx
      have hdiv := div_le_div_of_nonneg_right hle hx0.le
      refine hdiv.trans_eq ?_
      have hs0 : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx0).ne'
      field_simp [hs0, hx0.ne']
      rw [Real.sq_sqrt hx0.le, mul_comm]
  have hsub := hpsi.sub hdiff
  rw [sub_zero] at hsub
  refine hsub.congr fun x => ?_
  ring

private lemma e30Singer_exists_prime_in_interval {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∀ᶠ x : ℝ in atTop, ∃ p : ℕ, p.Prime ∧ (1 - ε) * x ≤ (p : ℝ) ∧ (p : ℝ) ≤ x := by
  have hth := e30Singer_tendsto_theta_div_self
  have hδ_pos : 0 < ε / 4 := by linarith
  have hhi : ∀ᶠ x : ℝ in atTop, Chebyshev.theta x / x < 1 + ε / 4 :=
    hth.eventually (Iio_mem_nhds (by linarith))
  have hlo : ∀ᶠ x : ℝ in atTop, 1 - ε / 4 < Chebyshev.theta x / x :=
    hth.eventually (Ioi_mem_nhds (by linarith))
  have hscale : Tendsto (fun x : ℝ => (1 - ε) * x) atTop atTop :=
    Tendsto.const_mul_atTop (by linarith) tendsto_id
  have hhi_scaled : ∀ᶠ x : ℝ in atTop,
      Chebyshev.theta ((1 - ε) * x) / ((1 - ε) * x) < 1 + ε / 4 :=
    hscale.eventually hhi
  filter_upwards [eventually_gt_atTop (0 : ℝ), hlo, hhi_scaled] with x hx0 hxlo hxhi
  have h1ε : 0 < 1 - ε := by linarith
  have hsx : 0 < (1 - ε) * x := mul_pos h1ε hx0
  have hlt1 : Chebyshev.theta ((1 - ε) * x) < (1 + ε / 4) * ((1 - ε) * x) :=
    (div_lt_iff₀ hsx).mp hxhi
  have hlt2 : (1 - ε / 4) * x < Chebyshev.theta x := (lt_div_iff₀ hx0).mp hxlo
  have hgap : (1 + ε / 4) * ((1 - ε) * x) < (1 - ε / 4) * x := by
    have hcoeff : (1 + ε / 4) * (1 - ε) < 1 - ε / 4 := by nlinarith
    nlinarith
  have hth_lt : Chebyshev.theta ((1 - ε) * x) < Chebyshev.theta x :=
    lt_trans hlt1 (lt_trans hgap hlt2)
  have hsub_fin : (Finset.Ioc 0 ⌊(1 - ε) * x⌋₊).filter Nat.Prime ⊆
      (Finset.Ioc 0 ⌊x⌋₊).filter Nat.Prime := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hp ⊢
    refine ⟨⟨hp.1.1, hp.1.2.trans (Nat.floor_mono (by nlinarith))⟩, hp.2⟩
  have hne_fin : (Finset.Ioc 0 ⌊(1 - ε) * x⌋₊).filter Nat.Prime ≠
      (Finset.Ioc 0 ⌊x⌋₊).filter Nat.Prime := by
    intro heq
    unfold Chebyshev.theta at hth_lt
    rw [heq] at hth_lt
    exact lt_irrefl _ hth_lt
  obtain ⟨p, hp_in, hp_not⟩ :
      ∃ p ∈ (Finset.Ioc 0 ⌊x⌋₊).filter Nat.Prime,
        p ∉ (Finset.Ioc 0 ⌊(1 - ε) * x⌋₊).filter Nat.Prime := by
    by_contra hno
    push Not at hno
    exact hne_fin (Finset.Subset.antisymm hsub_fin hno)
  simp only [Finset.mem_filter, Finset.mem_Ioc] at hp_in hp_not
  have hp_prime : p.Prime := hp_in.2
  have hp_le : (p : ℝ) ≤ x := (Nat.le_floor_iff hx0.le).mp hp_in.1.2
  have hp_gt_floor : ⌊(1 - ε) * x⌋₊ < p := by
    by_contra hle
    exact hp_not ⟨⟨hp_in.1.1, not_lt.mp hle⟩, hp_prime⟩
  have hp_ge : (1 - ε) * x ≤ (p : ℝ) := (Nat.lt_of_floor_lt hp_gt_floor).le
  exact ⟨p, hp_prime, hp_ge, hp_le⟩

theorem erdos_30.variants.singer :
    ∀ ε > (0 : ℝ), ∀ᶠ N : ℕ in atTop, (1 - ε) * (N : ℝ).sqrt ≤ h N := by
  intro ε hε
  by_cases hε1 : 1 ≤ ε
  · refine Filter.eventually_atTop.mpr ⟨0, fun N _ => ?_⟩
    have hnonpos : (1 - ε) * (N : ℝ).sqrt ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.sqrt_nonneg _)
    exact hnonpos.trans (Nat.cast_nonneg _)
  · push Not at hε1
    have hsqrt_top : Tendsto (fun N : ℕ => (N : ℝ).sqrt) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    have hev := hsqrt_top.eventually (e30Singer_exists_prime_in_interval hε hε1)
    filter_upwards [hev] with N ⟨p, hp, hlo, hhi⟩
    have hp2_le : p ^ 2 ≤ N := by
      have hsq : ((p : ℝ) ^ 2) ≤ (N : ℝ) := by
        calc
          (p : ℝ) ^ 2 ≤ ((N : ℝ).sqrt) ^ 2 := by nlinarith [Real.sqrt_nonneg (N : ℝ)]
          _ = (N : ℝ) := Real.sq_sqrt (Nat.cast_nonneg N)
      exact_mod_cast hsq
    have hle : p ≤ h N := (e30Singer_bose_card p hp).trans (e30Singer_h_mono hp2_le)
    exact hlo.trans (by exact_mod_cast hle)

end OpenProofs.Erdos30
