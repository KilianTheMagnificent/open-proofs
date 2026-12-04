import FormalConjectures.ErdosProblems.«675»

/-!
# `Erdos675.erdos_675.variants.squarefree`

Upstream: `Erdos675.erdos_675.variants.squarefree` (category research solved), `FormalConjectures/ErdosProblems/675.lean` line 135.
Proof idea: Given `n ≥ 1`, set `M = ∏_{p ≤ 2n, p prime} p²` and `K = 16 n² M + 4 n + 2`, and
search for `t = k * M` with `k ∈ [1, K]`. Every non-squarefree `a ∈ [1, n]` is divisible by `p²`
for some prime `p ≤ n ≤ 2n`, hence `p² ∣ M` and `a + k * M` stays non-squarefree. Conversely, if
`a` is squarefree and `a + k * M` is not, then `p² ∣ a + k * M` for some prime `p > 2n` with
`p ≤ √(n + K * M)`. Since `gcd(p², M) = 1`, the map `k ↦ k / p²` is injective on such `k ∈ [1, K]`,
leaving at most `K / p² + 1` bad `k` per `(a, p)`. Extending over all integers `m ∈ (2n, √(n + K M)]`
and telescoping `1 / m² ≤ 1 / (m - 1) - 1 / m` gives `#bad ≤ K / 2 + n * √(n + K M) < K`.
-/

open Asymptotics Filter
open Erdos675

namespace OpenProofs.Erdos675

private lemma erdos675_exists_prime_sq_dvd {m : ℕ} (hns : ¬ Squarefree m) :
    ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ m := by
  unfold Squarefree at hns
  push Not at hns
  obtain ⟨x, hx_dvd, hx_nu⟩ := hns
  have hx1 : x ≠ 1 := fun h => hx_nu (h ▸ isUnit_one)
  have hp : x.minFac.Prime := Nat.minFac_prime hx1
  have hpd : x.minFac ∣ x := Nat.minFac_dvd x
  exact ⟨x.minFac, hp, by rw [sq]; exact (mul_dvd_mul hpd hpd).trans hx_dvd⟩

private lemma erdos675_not_squarefree_of_prime_sq_dvd {m p : ℕ}
    (hp : p.Prime) (hd : p ^ 2 ∣ m) : ¬ Squarefree m := by
  intro hsq
  have hu : IsUnit p := hsq p (by rwa [← sq])
  exact hp.ne_one (Nat.isUnit_iff.mp hu)

private lemma erdos675_telescope_inv {b : ℕ} (hb : 1 ≤ b) :
    ∀ R : ℕ, b ≤ R →
      ∑ m ∈ Finset.Icc (b + 1) R, (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ)) =
        1 / (b : ℝ) - 1 / (R : ℝ) := by
  intro R
  induction R with
  | zero => intro h; omega
  | succ R ih =>
    intro hR
    rcases eq_or_lt_of_le hR with heq | hlt
    · rw [← heq, Finset.Icc_eq_empty (by omega), Finset.sum_empty, sub_self]
    · rw [Finset.sum_Icc_succ_top (by omega), ih (by omega), Nat.add_sub_cancel]
      ring

private lemma erdos675_bad_card_le {K M a p : ℕ} (hp : p.Prime) (hcop : (p ^ 2).Coprime M) :
    ((Finset.Icc 1 K).filter (fun k => p ^ 2 ∣ a + k * M)).card ≤ K / p ^ 2 + 1 := by
  let B := (Finset.Icc 1 K).filter (fun k => p ^ 2 ∣ a + k * M)
  have hp2_pos : 0 < p ^ 2 := by nlinarith [hp.two_le]
  have hinj : Set.InjOn (fun k => k / p ^ 2) (B : Set ℕ) := by
    intro k₁ hk₁ k₂ hk₂ hdiv
    have hstep : ∀ x y : ℕ, x ∈ B → y ∈ B → x ≤ y → x / p ^ 2 = y / p ^ 2 → x = y := by
      intro x y hx hy hxy hq
      have hdx : p ^ 2 ∣ a + x * M := (Finset.mem_filter.mp hx).2
      have hdy : p ^ 2 ∣ a + y * M := (Finset.mem_filter.mp hy).2
      rcases hdx with ⟨c₁, hc₁⟩
      rcases hdy with ⟨c₂, hc₂⟩
      have hmul_le : x * M ≤ y * M := Nat.mul_le_mul_right M hxy
      have hc_le : c₁ ≤ c₂ := by nlinarith
      have hd_mul : p ^ 2 ∣ (y - x) * M := by
        refine ⟨c₂ - c₁, ?_⟩
        rw [Nat.sub_mul, Nat.mul_sub]
        omega
      have hd_sub : p ^ 2 ∣ y - x := hcop.dvd_of_dvd_mul_right hd_mul
      have hlt : y - x < p ^ 2 := by
        have hx' : p ^ 2 * (y / p ^ 2) ≤ x := by
          have := Nat.div_add_mod x (p ^ 2)
          rw [hq] at this
          exact Nat.le.intro this
        have hy' := Nat.div_add_mod y (p ^ 2)
        have hrm := Nat.mod_lt y hp2_pos
        omega
      have hzero : y - x = 0 := Nat.eq_zero_of_dvd_of_lt hd_sub hlt
      omega
    rcases le_total k₁ k₂ with h | h
    · exact hstep k₁ k₂ (Finset.mem_coe.mp hk₁) (Finset.mem_coe.mp hk₂) h hdiv
    · exact (hstep k₂ k₁ (Finset.mem_coe.mp hk₂) (Finset.mem_coe.mp hk₁) h hdiv.symm).symm
  have hsub : B.image (fun k => k / p ^ 2) ⊆ Finset.range (K / p ^ 2 + 1) := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨k, hk, rfl⟩
    have hkK : k ≤ K := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).2
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hkK))
  calc B.card
      = (B.image (fun k => k / p ^ 2)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range (K / p ^ 2 + 1)).card := Finset.card_le_card hsub
    _ = K / p ^ 2 + 1 := Finset.card_range _

private lemma erdos675_exists_shift (n : ℕ) :
    ∃ t : ℕ, 1 ≤ t ∧ ∀ a : ℕ, 1 ≤ a → a ≤ n → (Squarefree a ↔ Squarefree (a + t)) := by
  by_cases hn0 : n = 0
  · exact ⟨1, le_rfl, fun _ h1 h2 => by omega⟩
  have hn1 : 1 ≤ n := by omega
  let smallPrimes : Finset ℕ := (Finset.Icc 1 (2 * n)).filter Nat.Prime
  let M : ℕ := ∏ p ∈ smallPrimes, p ^ 2
  have hM_pos : 0 < M := Finset.prod_pos fun p hp => by
    have := (Finset.mem_filter.mp hp).2.pos
    positivity
  have hdvd_M : ∀ p : ℕ, p.Prime → p ≤ 2 * n → p ^ 2 ∣ M := fun p hp hple =>
    Finset.dvd_prod_of_mem (fun q => q ^ 2)
      (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.pos, hple⟩, hp⟩)
  let K : ℕ := 16 * n ^ 2 * M + 4 * n + 2
  let R : ℕ := Nat.sqrt (n + K * M)
  let bigPrimes : Finset ℕ := (Finset.Icc (2 * n + 1) R).filter Nat.Prime
  let bad : Finset ℕ :=
    (Finset.Icc 1 n).biUnion fun a =>
      bigPrimes.biUnion fun p =>
        (Finset.Icc 1 K).filter (fun k => p ^ 2 ∣ a + k * M)
  have hbad_real_le : (bad.card : ℝ) ≤ (K : ℝ) / 2 + (n : ℝ) * (R : ℝ) := by
    have hinner : ∀ a ∈ Finset.Icc 1 n,
        ((bigPrimes.biUnion fun p =>
          (Finset.Icc 1 K).filter (fun k => p ^ 2 ∣ a + k * M)).card : ℝ) ≤
          (K : ℝ) / (2 * (n : ℝ)) + (R : ℝ) := by
      intro a _
      have h1 : (bigPrimes.biUnion fun p =>
          (Finset.Icc 1 K).filter (fun k => p ^ 2 ∣ a + k * M)).card ≤
          ∑ p ∈ bigPrimes, ((Finset.Icc 1 K).filter (fun k => p ^ 2 ∣ a + k * M)).card :=
        Finset.card_biUnion_le
      have h2 : ∑ p ∈ bigPrimes, ((Finset.Icc 1 K).filter (fun k => p ^ 2 ∣ a + k * M)).card ≤
          ∑ p ∈ bigPrimes, (K / p ^ 2 + 1) := by
        refine Finset.sum_le_sum fun p hp => ?_
        obtain ⟨hp_icc, hp_prime⟩ := Finset.mem_filter.mp hp
        have hp_gt : 2 * n < p := by have := (Finset.mem_Icc.mp hp_icc).1; omega
        have hcop : (p ^ 2).Coprime M := by
          refine Nat.Coprime.prod_right fun q hq => ?_
          obtain ⟨hq_icc, hq_prime⟩ := Finset.mem_filter.mp hq
          have hq_le : q ≤ 2 * n := (Finset.mem_Icc.mp hq_icc).2
          exact (((Nat.coprime_primes hp_prime hq_prime).mpr (by omega)).pow_left 2).pow_right 2
        exact erdos675_bad_card_le hp_prime hcop
      have h3 : ∑ p ∈ bigPrimes, (K / p ^ 2 + 1) ≤
          ∑ m ∈ Finset.Icc (2 * n + 1) R, (K / m ^ 2 + 1) :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      have hnat_le := (h1.trans h2).trans h3
      have hcast : ((bigPrimes.biUnion fun p =>
          (Finset.Icc 1 K).filter (fun k => p ^ 2 ∣ a + k * M)).card : ℝ) ≤
          ∑ m ∈ Finset.Icc (2 * n + 1) R, (((K / m ^ 2 : ℕ) : ℝ) + 1) := by
        have hr := (Nat.cast_le (α := ℝ)).mpr hnat_le
        rw [Nat.cast_sum] at hr
        refine hr.trans_eq (Finset.sum_congr rfl fun m _ => ?_)
        rw [Nat.cast_add, Nat.cast_one]
      have hterm : ∀ m ∈ Finset.Icc (2 * n + 1) R,
          ((K / m ^ 2 : ℕ) : ℝ) ≤ (K : ℝ) * (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ)) := by
        intro m hm
        have hm2 : 2 ≤ m := by have := (Finset.mem_Icc.mp hm).1; omega
        have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
        have hdiv : ((K / m ^ 2 : ℕ) : ℝ) ≤ (K : ℝ) / (m : ℝ) ^ 2 := by
          rw [le_div_iff₀ (by positivity)]
          have hl := (Nat.cast_le (α := ℝ)).mpr (Nat.div_mul_le_self K (m ^ 2))
          rw [Nat.cast_mul, Nat.cast_pow] at hl
          exact hl
        have hinv : 1 / (m : ℝ) ^ 2 ≤ 1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ) := by
          have hm_sub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega), Nat.cast_one]
          have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
            have : (2 : ℝ) ≤ (m : ℝ) := (Nat.cast_le (α := ℝ)).mpr hm2
            linarith
          rw [hm_sub, div_sub_div _ _ hm1_pos.ne' hm_pos.ne',
            div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        calc ((K / m ^ 2 : ℕ) : ℝ)
            ≤ (K : ℝ) / (m : ℝ) ^ 2 := hdiv
          _ = (K : ℝ) * (1 / (m : ℝ) ^ 2) := by ring
          _ ≤ (K : ℝ) * (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ)) :=
              mul_le_mul_of_nonneg_left hinv (Nat.cast_nonneg K)
      have hteles : ∑ m ∈ Finset.Icc (2 * n + 1) R,
          (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ)) ≤ 1 / (2 * (n : ℝ)) := by
        by_cases hR : 2 * n ≤ R
        · rw [erdos675_telescope_inv (by omega) R hR, Nat.cast_mul, Nat.cast_ofNat]
          have : (0 : ℝ) ≤ 1 / (R : ℝ) := by positivity
          linarith
        · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
          positivity
      have hones : (∑ _m ∈ Finset.Icc (2 * n + 1) R, (1 : ℝ)) ≤ (R : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc]
        exact (Nat.cast_le (α := ℝ)).mpr (by omega)
      calc ((bigPrimes.biUnion fun p =>
              (Finset.Icc 1 K).filter (fun k => p ^ 2 ∣ a + k * M)).card : ℝ)
          ≤ ∑ m ∈ Finset.Icc (2 * n + 1) R, (((K / m ^ 2 : ℕ) : ℝ) + 1) := hcast
        _ = (∑ m ∈ Finset.Icc (2 * n + 1) R, ((K / m ^ 2 : ℕ) : ℝ)) +
            ∑ _m ∈ Finset.Icc (2 * n + 1) R, (1 : ℝ) := Finset.sum_add_distrib
        _ ≤ (∑ m ∈ Finset.Icc (2 * n + 1) R,
              (K : ℝ) * (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ))) + (R : ℝ) :=
            add_le_add (Finset.sum_le_sum hterm) hones
        _ = (K : ℝ) * (∑ m ∈ Finset.Icc (2 * n + 1) R,
              (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ))) + (R : ℝ) := by
            rw [← Finset.mul_sum]
        _ ≤ (K : ℝ) * (1 / (2 * (n : ℝ))) + (R : ℝ) :=
            add_le_add (mul_le_mul_of_nonneg_left hteles (Nat.cast_nonneg K)) le_rfl
        _ = (K : ℝ) / (2 * (n : ℝ)) + (R : ℝ) := by ring
    have houter : bad.card ≤ ∑ a ∈ Finset.Icc 1 n,
        (bigPrimes.biUnion fun p =>
          (Finset.Icc 1 K).filter (fun k => p ^ 2 ∣ a + k * M)).card :=
      Finset.card_biUnion_le
    have houter_r : (bad.card : ℝ) ≤ ∑ a ∈ Finset.Icc 1 n,
        ((bigPrimes.biUnion fun p =>
          (Finset.Icc 1 K).filter (fun k => p ^ 2 ∣ a + k * M)).card : ℝ) := by
      have hr := (Nat.cast_le (α := ℝ)).mpr houter
      rwa [Nat.cast_sum] at hr
    have hsum_r := houter_r.trans (Finset.sum_le_sum hinner)
    rw [Finset.sum_const, Nat.card_Icc, show n + 1 - 1 = n by omega, nsmul_eq_mul] at hsum_r
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    calc (bad.card : ℝ)
        ≤ (n : ℝ) * ((K : ℝ) / (2 * (n : ℝ)) + (R : ℝ)) := hsum_r
      _ = (K : ℝ) / 2 + (n : ℝ) * (R : ℝ) := by field_simp
  have h2nR_lt_K : 2 * n * R < K := by
    have hR2 : R ^ 2 ≤ n + K * M := by rw [sq]; exact Nat.sqrt_le _
    have hsq_lt : (2 * n * R) ^ 2 < K ^ 2 := by
      have hK_ge : 4 * n ≤ K := by dsimp only [K]; omega
      have h1 : 4 * n ^ 3 < 12 * n ^ 2 * M * K := by
        have hM1 : 1 ≤ M := hM_pos
        have ha : 4 * n ^ 2 * (4 * n) ≤ 4 * n ^ 2 * K := Nat.mul_le_mul_left _ hK_ge
        have hb : 12 * n ^ 2 * 1 * K ≤ 12 * n ^ 2 * M * K :=
          Nat.mul_le_mul_right K (Nat.mul_le_mul_left _ hM1)
        have hpos3 : 0 < n ^ 3 := by positivity
        nlinarith
      have h2 : 16 * n ^ 2 * M * K < K ^ 2 := by
        have hK_pos : 0 < K := by dsimp only [K]; omega
        have hlt : 16 * n ^ 2 * M < K := by dsimp only [K]; omega
        rw [sq K]
        exact Nat.mul_lt_mul_of_pos_right hlt hK_pos
      have h3 : (2 * n * R) ^ 2 = 4 * n ^ 2 * R ^ 2 := by ring
      have h4 : 4 * n ^ 2 * R ^ 2 ≤ 4 * n ^ 2 * (n + K * M) := Nat.mul_le_mul_left _ hR2
      have h5 : 4 * n ^ 2 * (n + K * M) = 4 * n ^ 3 + 4 * n ^ 2 * M * K := by ring
      have h6 : 12 * n ^ 2 * M * K + 4 * n ^ 2 * M * K = 16 * n ^ 2 * M * K := by ring
      omega
    nlinarith
  have hbad_lt : bad.card < K := by
    have h2r : (2 : ℝ) * (n : ℝ) * (R : ℝ) < (K : ℝ) := by
      have h := (Nat.cast_lt (α := ℝ)).mpr h2nR_lt_K
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat] at h
      exact h
    exact (Nat.cast_lt (α := ℝ)).mp (by linarith)
  have hdiff_ne : (Finset.Icc 1 K \ bad).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
    have hle := Finset.card_le_card hemp
    rw [Nat.card_Icc] at hle
    omega
  obtain ⟨k, hk_diff⟩ := hdiff_ne
  obtain ⟨hk_icc, hk_nbad⟩ := Finset.mem_sdiff.mp hk_diff
  obtain ⟨hk1, hkK⟩ := Finset.mem_Icc.mp hk_icc
  refine ⟨k * M, Nat.mul_pos hk1 hM_pos, fun a ha1 han => ⟨?_, ?_⟩⟩
  · intro hsq_a
    by_contra hnsq
    obtain ⟨p, hp, hpd⟩ := erdos675_exists_prime_sq_dvd hnsq
    by_cases hple : p ≤ 2 * n
    · have hpM : p ^ 2 ∣ k * M := dvd_mul_of_dvd_right (hdvd_M p hp hple) k
      rcases hpd with ⟨c₁, hc₁⟩
      rcases hpM with ⟨c₂, hc₂⟩
      have hpa : p ^ 2 ∣ a := ⟨c₁ - c₂, by rw [Nat.mul_sub]; omega⟩
      exact erdos675_not_squarefree_of_prime_sq_dvd hp hpa hsq_a
    · have hp_le_sq : p ^ 2 ≤ n + K * M := by
        have h1 : p ^ 2 ≤ a + k * M := Nat.le_of_dvd (by omega) hpd
        have h2 : k * M ≤ K * M := Nat.mul_le_mul_right M hkK
        omega
      have hp_le_R : p ≤ R := Nat.le_sqrt.mpr (by rw [← sq]; exact hp_le_sq)
      apply hk_nbad
      refine Finset.mem_biUnion.mpr ⟨a, Finset.mem_Icc.mpr ⟨ha1, han⟩, ?_⟩
      refine Finset.mem_biUnion.mpr ⟨p,
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hp_le_R⟩, hp⟩, ?_⟩
      exact Finset.mem_filter.mpr ⟨hk_icc, hpd⟩
  · intro hsq_at
    by_contra hnsq_a
    obtain ⟨p, hp, hpa⟩ := erdos675_exists_prime_sq_dvd hnsq_a
    have hple : p ≤ 2 * n := by
      have h1 : p ^ 2 ≤ a := Nat.le_of_dvd (by omega) hpa
      have h2 : p ≤ p ^ 2 := by nlinarith [hp.two_le]
      omega
    have hpM : p ^ 2 ∣ k * M := dvd_mul_of_dvd_right (hdvd_M p hp hple) k
    exact erdos675_not_squarefree_of_prime_sq_dvd hp (dvd_add hpa hpM) hsq_at

theorem erdos_675.variants.squarefree : HasTranslationProperty {m : ℕ | Squarefree m} :=
  fun n => erdos675_exists_shift n

end OpenProofs.Erdos675
