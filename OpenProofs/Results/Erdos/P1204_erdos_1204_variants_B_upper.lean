import FormalConjectures.ErdosProblems.«1204»
import OpenProofs.Results.Erdos.P1204_erdos_1204_variants_A_upper

/-!
# `Erdos1204.erdos_1204.variants.B_upper`

Upstream: `Erdos1204.erdos_1204.variants.B_upper` (category research solved), `FormalConjectures/ErdosProblems/1204.lean` line 110.
Proof idea: Given `ε > 0`, pick `η = min (1 / 2) (ε / 2)` and a fixed number of buckets
`M = ⌈4 / ε⌉ + 1` so `(1 + η) * (1 / 2 + 1 / M) ≤ 1 / 2 + ε`. By
`OpenProofs.Erdos1204.erdos1204_eventually_primes_Ioc_ge` applied uniformly over `j ∈ {1, …, M}`,
for all sufficiently large `k` every interval `(k, ⌊(1 + η) * (j / M) * k * log k⌋]` holds at
least `(j / M) * k + 1` primes. Taking `S` to be the `k` smallest primes `> k` (admissible by
`OpenProofs.Erdos1204.erdos1204_isAdmissible_primes_gt`), the `i`-th smallest element (`0 ≤ i < k`)
falls into bucket `j = ⌊i * M / k⌋ + 1` and satisfies `f i ≤ (1 + η) * (i + k / M) * log k`.
Summing over `i < k` bounds `minSum k ≤ (1 / 2 + ε) * k^2 * log k`, so `B k ≤ (1 / 2 + ε) * k * log k`.
-/

open Filter Asymptotics
open Erdos1204

namespace OpenProofs.Erdos1204

private lemma erdos1204_two_mul_sum_range_le (k : ℕ) :
    2 * ∑ r ∈ Finset.range k, r ≤ k * k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.mul_add]
    nlinarith

private lemma erdos1204_orderEmb_le_of_subset {P Q : Finset ℕ} {B : ℕ}
    (hQP : Q ⊆ P) (hQB : ∀ q ∈ Q, q ≤ B) (i : Fin P.card) (hi : i.1 + 1 ≤ Q.card) :
    P.orderEmbOfFin rfl i ≤ B := by
  let e : Fin P.card ↪o ℕ := P.orderEmbOfFin rfl
  have himg : (Finset.univ : Finset (Fin P.card)).image (fun j => e j) = P := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.orderEmbOfFin_mem P rfl j
    · rw [Finset.card_image_of_injective _ e.injective, Finset.card_univ, Fintype.card_fin]
  by_contra hgt
  have hlt : B < e i := by dsimp only [e]; omega
  let low : Finset (Fin P.card) := Finset.univ.filter fun j => j.1 < i.1
  have hQsub : Q ⊆ low.image (fun j => e j) := by
    intro q hq
    have hqP : q ∈ (Finset.univ : Finset (Fin P.card)).image (fun j => e j) :=
      himg.symm ▸ hQP hq
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hqP
    refine Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩, rfl⟩
    by_contra hge
    have hij : i ≤ j := show i.1 ≤ j.1 by omega
    have heij : e i ≤ e j := e.monotone hij
    have hqB : e j ≤ B := hQB (e j) hq
    omega
  have hlow_card : low.card ≤ i.1 := by
    have hsub : low.image Fin.val ⊆ Finset.range i.1 := by
      intro r hr
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hr
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
    calc low.card = (low.image Fin.val).card :=
          (Finset.card_image_of_injective _ Fin.val_injective).symm
      _ ≤ (Finset.range i.1).card := Finset.card_le_card hsub
      _ = i.1 := Finset.card_range i.1
  have hQle : Q.card ≤ i.1 :=
    (Finset.card_le_card hQsub).trans (Finset.card_image_le.trans hlow_card)
  omega

theorem erdos_1204.variants.B_upper :
    ∀ ε > (0 : ℝ), ∀ᶠ k : ℕ in atTop, B k ≤ (1 / 2 + ε) * k * Real.log k := by
  intro ε hε
  let η : ℝ := min (1 / 2) (ε / 2)
  have hη_pos : 0 < η := lt_min (by norm_num) (half_pos hε)
  have hη_half : η ≤ 1 / 2 := min_le_left _ _
  have hη_eps : η ≤ ε / 2 := min_le_right _ _
  let M : ℕ := ⌈4 / ε⌉₊ + 1
  have hM_ge1 : 1 ≤ M := Nat.succ_le_succ (Nat.zero_le _)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hinvM : (M : ℝ)⁻¹ < ε / 4 := by
    have h4 : 4 < ε * (M : ℝ) := by
      have hceil : 4 ≤ (⌈4 / ε⌉₊ : ℝ) * ε := (div_le_iff₀ hε).mp (Nat.le_ceil (4 / ε))
      dsimp only [M]
      push_cast
      linarith
    rw [inv_lt_iff_one_lt_mul₀ hM_pos]
    linarith
  have hcoeff : (1 + η) * (1 / 2 + (M : ℝ)⁻¹) ≤ 1 / 2 + ε := by
    have hinv_nn : 0 ≤ (M : ℝ)⁻¹ := inv_nonneg.mpr hM_pos.le
    nlinarith
  have hall : ∀ᶠ k : ℕ in atTop, ∀ j ∈ Finset.Icc 1 M,
      ((j : ℝ) / (M : ℝ)) * (k : ℝ) + 1 ≤
        (((Finset.Ioc k ⌊(1 + η) * ((j : ℝ) / (M : ℝ)) * (k : ℝ) * Real.log k⌋₊).filter
          Nat.Prime).card : ℝ) := by
    refine (Filter.eventually_all_finset (Finset.Icc 1 M)).mpr fun j hj => ?_
    have hj_pos : (0 : ℝ) < (j : ℝ) := by
      exact_mod_cast (show 0 < j by have := (Finset.mem_Icc.mp hj).1; omega)
    exact OpenProofs.Erdos1204.erdos1204_eventually_primes_Ioc_ge
      (div_pos hj_pos hM_pos) hη_pos
  filter_upwards [eventually_ge_atTop 2, hall] with k hk2 hbuckets
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hlog_pos : 0 < Real.log (k : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < k by omega))
  let X : ℕ → ℕ := fun j => ⌊(1 + η) * ((j : ℝ) / (M : ℝ)) * (k : ℝ) * Real.log k⌋₊
  let P : Finset ℕ := (Finset.Ioc k (X M)).filter Nat.Prime
  have hkP : k ≤ P.card := by
    have hM := hbuckets M (Finset.mem_Icc.mpr ⟨hM_ge1, le_rfl⟩)
    rw [div_self hM_pos.ne', one_mul] at hM
    have hle : (k : ℝ) ≤ (P.card : ℝ) := by
      change (k : ℝ) ≤ (((Finset.Ioc k (X M)).filter Nat.Prime).card : ℝ)
      dsimp only [X]
      rw [div_self hM_pos.ne', mul_one]
      rw [mul_one] at hM
      linarith
    exact Nat.cast_le.mp hle
  let e : Fin P.card ↪o ℕ := P.orderEmbOfFin rfl
  let f : Fin k → ℕ := fun i => e ⟨i.1, lt_of_lt_of_le i.2 hkP⟩
  have hf_inj : Function.Injective f := fun a b hab =>
    Fin.ext (congrArg (fun x : Fin P.card => x.val) (e.injective hab))
  let S : Finset ℕ := Finset.univ.image f
  have hS_card : S.card = k := by
    dsimp only [S]
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
  have hS_prime : ∀ a ∈ S, a.Prime ∧ k < a := by
    intro a ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    have hfP : f i ∈ P := Finset.orderEmbOfFin_mem P rfl ⟨i.1, lt_of_lt_of_le i.2 hkP⟩
    obtain ⟨hmem, hp⟩ := Finset.mem_filter.mp hfP
    exact ⟨hp, (Finset.mem_Ioc.mp hmem).1⟩
  have hminSum_le : minSum k ≤ ∑ i : Fin k, f i := by
    have hsum_eq : ∑ a ∈ S, a = ∑ i : Fin k, f i := by
      dsimp only [S]
      exact Finset.sum_image (f := id) fun a _ b _ hab => hf_inj hab
    rw [← hsum_eq]
    exact Nat.sInf_le ⟨S, hS_card,
      OpenProofs.Erdos1204.erdos1204_isAdmissible_primes_gt hS_card hS_prime, rfl⟩
  have hminSum_R : (minSum k : ℝ) ≤ ∑ i : Fin k, (f i : ℝ) := by
    have hc := (Nat.cast_le (α := ℝ)).mpr hminSum_le
    push_cast at hc
    exact hc
  have hfi_bound : ∀ i : Fin k,
      (f i : ℝ) ≤ (1 + η) * ((i.1 : ℝ) + (k : ℝ) * (M : ℝ)⁻¹) * Real.log (k : ℝ) := by
    intro i
    let j : ℕ := i.1 * M / k + 1
    have hj_le : j ≤ M := by
      have hdiv_lt : i.1 * M / k < M := by
        by_contra hge
        have h1 : M * k ≤ (i.1 * M / k) * k := Nat.mul_le_mul_right k (by omega)
        have h2 : (i.1 * M / k) * k ≤ i.1 * M := Nat.div_mul_le_self (i.1 * M) k
        have h3 : (i.1 + 1) * M ≤ k * M := Nat.mul_le_mul_right M i.2
        have h4 : i.1 * M + M = (i.1 + 1) * M := by ring
        have h5 : M * k = k * M := Nat.mul_comm M k
        omega
      omega
    have hj_mem : j ∈ Finset.Icc 1 M :=
      Finset.mem_Icc.mpr ⟨Nat.succ_le_succ (Nat.zero_le _), hj_le⟩
    let Q : Finset ℕ := (Finset.Ioc k (X j)).filter Nat.Prime
    have hXj_le : X j ≤ X M := by
      apply Nat.floor_mono
      have hjMR : (j : ℝ) / (M : ℝ) ≤ (M : ℝ) / (M : ℝ) :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr hj_le) hM_pos.le
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hjMR (by positivity)) hk_pos.le) hlog_pos.le
    have hQP : Q ⊆ P := by
      intro q hq
      obtain ⟨hmem, hp⟩ := Finset.mem_filter.mp hq
      obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hmem
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨h1, h2.trans hXj_le⟩, hp⟩
    have hiQ : i.1 + 1 ≤ Q.card := by
      have hij_lt : i.1 * M < j * k := by
        have hdm : k * (i.1 * M / k) + i.1 * M % k = i.1 * M := Nat.div_add_mod (i.1 * M) k
        have hmod : i.1 * M % k < k := Nat.mod_lt (i.1 * M) (by omega)
        have hmul : j * k = k * (i.1 * M / k) + k := by dsimp only [j]; ring
        omega
      have hij_R : (i.1 : ℝ) * (M : ℝ) < (j : ℝ) * (k : ℝ) := by
        have hc := (Nat.cast_lt (α := ℝ)).mpr hij_lt
        push_cast at hc
        exact hc
      have hdiv_lt : (i.1 : ℝ) < ((j : ℝ) / (M : ℝ)) * (k : ℝ) := by
        rw [div_mul_eq_mul_div, lt_div_iff₀ hM_pos]
        exact hij_R
      have hQ_ge := hbuckets j hj_mem
      have hleR : ((i.1 + 1 : ℕ) : ℝ) ≤ (Q.card : ℝ) := by
        push_cast
        change (i.1 : ℝ) + 1 ≤ (((Finset.Ioc k (X j)).filter Nat.Prime).card : ℝ)
        linarith
      exact Nat.cast_le.mp hleR
    have hfi_le : f i ≤ X j :=
      erdos1204_orderEmb_le_of_subset hQP
        (fun q hq => (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).2)
        ⟨i.1, lt_of_lt_of_le i.2 hkP⟩ hiQ
    have h1 : (f i : ℝ) ≤ (X j : ℝ) := Nat.cast_le.mpr hfi_le
    have h2 : (X j : ℝ) ≤ (1 + η) * ((j : ℝ) / (M : ℝ)) * (k : ℝ) * Real.log (k : ℝ) :=
      Nat.floor_le (by positivity)
    have hjk : ((j : ℝ) / (M : ℝ)) * (k : ℝ) ≤ (i.1 : ℝ) + (k : ℝ) * (M : ℝ)⁻¹ := by
      have hdiv_nat : (i.1 * M / k) * k ≤ i.1 * M := Nat.div_mul_le_self (i.1 * M) k
      have hdiv_R : ((i.1 * M / k : ℕ) : ℝ) * (k : ℝ) ≤ (i.1 : ℝ) * (M : ℝ) := by
        have hc := (Nat.cast_le (α := ℝ)).mpr hdiv_nat
        push_cast at hc
        exact hc
      have hj_eq : (j : ℝ) = ((i.1 * M / k : ℕ) : ℝ) + 1 := by
        dsimp only [j]; push_cast; rfl
      rw [hj_eq, div_mul_eq_mul_div, div_le_iff₀ hM_pos]
      have hrhs : ((i.1 : ℝ) + (k : ℝ) * (M : ℝ)⁻¹) * (M : ℝ) =
          (i.1 : ℝ) * (M : ℝ) + (k : ℝ) := by
        rw [add_mul, mul_assoc, inv_mul_cancel₀ hM_pos.ne', mul_one]
      linarith
    rw [mul_assoc (1 + η) ((j : ℝ) / (M : ℝ)) (k : ℝ)] at h2
    have hstep := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hjk (show 0 ≤ 1 + η by positivity)) hlog_pos.le
    linarith
  have hsum_i : ∑ i : Fin k, (i.1 : ℝ) ≤ (1 / 2 : ℝ) * (k : ℝ) ^ 2 := by
    have hnat : 2 * ∑ r ∈ Finset.range k, r ≤ k * k := erdos1204_two_mul_sum_range_le k
    have hR : 2 * ∑ r ∈ Finset.range k, (r : ℝ) ≤ (k : ℝ) * (k : ℝ) := by
      have hc := (Nat.cast_le (α := ℝ)).mpr hnat
      push_cast at hc
      exact hc
    rw [Fin.sum_univ_eq_sum_range (fun r : ℕ => (r : ℝ)) k]
    linarith [show (k : ℝ) ^ 2 = (k : ℝ) * (k : ℝ) by ring]
  have hsum_le : ∑ i : Fin k, (f i : ℝ) ≤
      ((1 + η) * (1 / 2 + (M : ℝ)⁻¹)) * (k : ℝ) ^ 2 * Real.log (k : ℝ) := by
    calc ∑ i : Fin k, (f i : ℝ)
        ≤ ∑ i : Fin k, ((1 + η) * ((i.1 : ℝ) + (k : ℝ) * (M : ℝ)⁻¹) * Real.log (k : ℝ)) :=
          Finset.sum_le_sum fun i _ => hfi_bound i
      _ = (1 + η) * (∑ i : Fin k, ((i.1 : ℝ) + (k : ℝ) * (M : ℝ)⁻¹)) * Real.log (k : ℝ) := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ = (1 + η) * ((∑ i : Fin k, (i.1 : ℝ)) + (k : ℝ) * ((k : ℝ) * (M : ℝ)⁻¹)) *
            Real.log (k : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
      _ ≤ (1 + η) * ((1 / 2 : ℝ) * (k : ℝ) ^ 2 + (k : ℝ) ^ 2 * (M : ℝ)⁻¹) *
            Real.log (k : ℝ) := by
          have hinner : (∑ i : Fin k, (i.1 : ℝ)) + (k : ℝ) * ((k : ℝ) * (M : ℝ)⁻¹) ≤
              (1 / 2 : ℝ) * (k : ℝ) ^ 2 + (k : ℝ) ^ 2 * (M : ℝ)⁻¹ := by
            linarith [show (k : ℝ) * ((k : ℝ) * (M : ℝ)⁻¹) = (k : ℝ) ^ 2 * (M : ℝ)⁻¹ by ring]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hinner (by positivity)) hlog_pos.le
      _ = ((1 + η) * (1 / 2 + (M : ℝ)⁻¹)) * (k : ℝ) ^ 2 * Real.log (k : ℝ) := by ring
  have hB_num : (minSum k : ℝ) ≤ (1 / 2 + ε) * (k : ℝ) ^ 2 * Real.log (k : ℝ) := by
    have hcoeff_mul : ((1 + η) * (1 / 2 + (M : ℝ)⁻¹)) * ((k : ℝ) ^ 2 * Real.log (k : ℝ)) ≤
        (1 / 2 + ε) * ((k : ℝ) ^ 2 * Real.log (k : ℝ)) :=
      mul_le_mul_of_nonneg_right hcoeff (by positivity)
    calc (minSum k : ℝ)
        ≤ ∑ i : Fin k, (f i : ℝ) := hminSum_R
      _ ≤ ((1 + η) * (1 / 2 + (M : ℝ)⁻¹)) * (k : ℝ) ^ 2 * Real.log (k : ℝ) := hsum_le
      _ ≤ (1 / 2 + ε) * (k : ℝ) ^ 2 * Real.log (k : ℝ) := by
          rw [mul_assoc _ ((k : ℝ) ^ 2), mul_assoc _ ((k : ℝ) ^ 2)]
          exact hcoeff_mul
  rw [B, div_le_iff₀ hk_pos]
  linarith [show (1 / 2 + ε) * (k : ℝ) * Real.log (k : ℝ) * (k : ℝ) =
      (1 / 2 + ε) * (k : ℝ) ^ 2 * Real.log (k : ℝ) by ring]

end OpenProofs.Erdos1204
