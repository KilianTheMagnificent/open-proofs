import FormalConjectures.ErdosProblems.«675»
import Mathlib.NumberTheory.Bertrand

/-!
# Proof of Erdős Problem 675, Part (ii) (`erdos_675.parts.ii`)

Constructs a partition of the primes into `P` and `Q = Primes \ P` such that both `P` and `Q`
contain at least `⌊|B_j| / 2⌋` primes in every dyadic prime block `B_j = [2^j, 2^(j+1)) ∩ Primes`
for `j ≥ 20` (hence both have `≫ x / log x` primes `≤ x`), and `composedOf P` has the translation
property `HasTranslationProperty (composedOf P)`.
-/

open Erdos675 Finset Nat Filter Asymptotics

namespace OpenProofs.Erdos675

/- ## Section 1: Pure-`ℕ` dyadic Chebyshev prime-counting lower bound -/

private def dyadicPrimes (j : ℕ) : Finset ℕ :=
  (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime

private lemma not_prime_two_pow {k : ℕ} (hk : 2 ≤ k) : ¬ (2 ^ k).Prime := by
  intro hp
  have h2 : 2 ∣ 2 ^ k := dvd_pow_self 2 (by omega)
  rcases hp.eq_one_or_self_of_dvd 2 h2 with h | h
  · omega
  · have h4 : 4 ≤ 2 ^ k := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    omega

private lemma mem_dyadicPrimes_log {j p : ℕ} (hp : p ∈ dyadicPrimes j) : Nat.log 2 p = j := by
  rw [dyadicPrimes, Finset.mem_filter, Finset.mem_Ico] at hp
  have hp_pos : p ≠ 0 := hp.2.ne_zero
  have hle : j ≤ Nat.log 2 p := (Nat.le_log_iff_pow_le (by norm_num) hp_pos).2 hp.1.1
  have hlt : Nat.log 2 p < j + 1 := (Nat.log_lt_iff_lt_pow (by norm_num) hp_pos).2 hp.1.2
  omega

private lemma dyadicPrimes_disjoint {j₁ j₂ p : ℕ} (h1 : p ∈ dyadicPrimes j₁)
    (h2 : p ∈ dyadicPrimes j₂) : j₁ = j₂ := by
  rw [← mem_dyadicPrimes_log h1, ← mem_dyadicPrimes_log h2]

private lemma sqrt_two_pow_succ_le (j : ℕ) : Nat.sqrt (2 ^ (j + 1)) ≤ 2 ^ ((j + 2) / 2) := by
  have h1 : 2 ^ (j + 1) ≤ 2 ^ ((j + 2) / 2) * 2 ^ ((j + 2) / 2) := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  exact (Nat.sqrt_le_sqrt h1).trans (by rw [Nat.sqrt_eq])

private lemma quad_le_two_pow : ∀ j : ℕ, 20 ≤ j → 1024 * (j + 1) ^ 2 ≤ 2 ^ j := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [_root_.pow_succ' 2 k]
    have hstep : 1024 * (k + 1 + 1) ^ 2 ≤ 2 * (1024 * (k + 1) ^ 2) := by nlinarith
    omega

private lemma cheb_alg_ineq (j : ℕ) (hj : 20 ≤ j) :
    6 * j + 6 * (j + 1) * 2 ^ ((j + 2) / 2) ≤ 2 ^ j := by
  have hq : 1024 * (j + 1) ^ 2 ≤ 2 ^ j := quad_le_two_pow j hj
  set s := 2 ^ ((j + 2) / 2)
  have hs2 : s ^ 2 ≤ 4 * 2 ^ j := by
    calc s ^ 2 = 2 ^ (2 * ((j + 2) / 2)) := by rw [← pow_mul, mul_comm]
      _ ≤ 2 ^ (j + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 4 * 2 ^ j := by rw [pow_add]; ring
  have hsq : (12 * (j + 1) * s) ^ 2 ≤ (2 ^ j) ^ 2 := by
    calc (12 * (j + 1) * s) ^ 2 = 144 * (j + 1) ^ 2 * s ^ 2 := by ring
      _ ≤ 144 * (j + 1) ^ 2 * (4 * 2 ^ j) := Nat.mul_le_mul_left _ hs2
      _ = 576 * (j + 1) ^ 2 * 2 ^ j := by ring
      _ ≤ 1024 * (j + 1) ^ 2 * 2 ^ j := by nlinarith
      _ ≤ 2 ^ j * 2 ^ j := Nat.mul_le_mul_right _ hq
      _ = (2 ^ j) ^ 2 := by ring
  have hlin : 12 * (j + 1) * s ≤ 2 ^ j := by nlinarith
  have hs_ge : 1 ≤ s := Nat.one_le_pow _ _ (by norm_num)
  nlinarith

private lemma dyadicPrimes_card_lower (j : ℕ) (hj : 20 ≤ j) :
    2 ^ j < 4 * j * (dyadicPrimes j).card ∧ 2 * j ≤ (dyadicPrimes j).card := by
  set n := 2 ^ j
  have hn_ge : 512 ≤ n := by
    calc 512 = 2 ^ 9 := by norm_num
      _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2n : 2 * n = 2 ^ (j + 1) := by rw [pow_succ']
  have hlb : 4 ^ n < n * Nat.centralBinom n :=
    Nat.four_pow_lt_mul_centralBinom n (by omega)
  let S := (Finset.range (2 * n + 1)).filter Nat.Prime
  let f : ℕ → ℕ := fun p => p ^ (Nat.centralBinom n).factorization p
  let Slo := S.filter (fun p => p ≤ Nat.sqrt (2 * n))
  let Smid := S.filter (fun p => Nat.sqrt (2 * n) < p ∧ p ≤ 2 * n / 3)
  let Shi := dyadicPrimes j
  have hsqrt_lt_n : Nat.sqrt (2 * n) < n := by
    by_contra hle
    push Not at hle
    have hsq := Nat.sqrt_le (2 * n)
    have : n * n ≤ Nat.sqrt (2 * n) * Nat.sqrt (2 * n) := Nat.mul_le_mul hle hle
    nlinarith
  have hsub_all : Slo ∪ (Smid ∪ Shi) ⊆ Finset.range (2 * n + 1) := by
    intro p hp
    simp only [Finset.mem_union] at hp
    rcases hp with h | h | h
    · exact (Finset.mem_filter.1 (Finset.mem_filter.1 h).1).1
    · exact (Finset.mem_filter.1 (Finset.mem_filter.1 h).1).1
    · simp only [Shi, dyadicPrimes, Finset.mem_filter, Finset.mem_Ico] at h
      rw [Finset.mem_range, ← h2n] at *
      omega
  have hcb_eq : Nat.centralBinom n = ∏ p ∈ Slo ∪ (Smid ∪ Shi), f p := by
    rw [← Nat.prod_pow_factorization_centralBinom n]
    symm
    apply Finset.prod_subset hsub_all
    intro p hp hnot
    by_cases hpr : p.Prime
    · have hpS : p ∈ S := Finset.mem_filter.2 ⟨hp, hpr⟩
      have hnot1 : p ∉ Slo := fun h => hnot (Finset.mem_union_left _ h)
      have hnot2 : p ∉ Smid := fun h => hnot (Finset.mem_union_right _ (Finset.mem_union_left _ h))
      have hnot3 : p ∉ Shi := fun h => hnot (Finset.mem_union_right _ (Finset.mem_union_right _ h))
      have hgt_sqrt : Nat.sqrt (2 * n) < p := by
        by_contra hle; exact hnot1 (Finset.mem_filter.2 ⟨hpS, by omega⟩)
      have hgt_mid : 2 * n / 3 < p := by
        by_contra hle; exact hnot2 (Finset.mem_filter.2 ⟨hpS, hgt_sqrt, by omega⟩)
      have hle_n : p ≤ n := by
        by_contra hgt_n
        have hp_le : p ≤ 2 * n := by rw [Finset.mem_range] at hp; omega
        have hp_ne : p ≠ 2 * n := by
          intro heq
          rw [heq, h2n] at hpr
          exact not_prime_two_pow (by omega : 2 ≤ j + 1) hpr
        exact hnot3 (Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨by omega, by rw [← h2n]; omega⟩, hpr⟩)
      have hfac0 : (Nat.centralBinom n).factorization p = 0 :=
        Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul (by omega) hle_n (by omega)
      simp only [f, hfac0, pow_zero]
    · simp only [f, Nat.factorization_eq_zero_of_not_prime _ hpr, pow_zero]
  have hdisj1 : Disjoint Smid Shi := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := (Finset.mem_filter.1 hp1).2.2
    have h2 := (Finset.mem_Ico.1 (Finset.mem_filter.1 hp2).1).1
    omega
  have hdisj2 : Disjoint Slo (Smid ∪ Shi) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := (Finset.mem_filter.1 hp1).2
    rcases Finset.mem_union.1 hp2 with h2 | h2
    · have := (Finset.mem_filter.1 h2).2.1; omega
    · have := (Finset.mem_Ico.1 (Finset.mem_filter.1 h2).1).1; omega
  have hprod_split :
      Nat.centralBinom n = (∏ p ∈ Slo, f p) * ((∏ p ∈ Smid, f p) * (∏ p ∈ Shi, f p)) := by
    rw [hcb_eq, Finset.prod_union hdisj2, Finset.prod_union hdisj1]
  have hlo_le : ∏ p ∈ Slo, f p ≤ (2 * n) ^ Nat.sqrt (2 * n) := by
    calc ∏ p ∈ Slo, f p ≤ ∏ _p ∈ Slo, (2 * n) :=
          Finset.prod_le_prod' fun p _ => Nat.pow_factorization_choose_le (by omega)
      _ = (2 * n) ^ Slo.card := Finset.prod_const _
      _ ≤ (2 * n) ^ Nat.sqrt (2 * n) := by
          apply Nat.pow_le_pow_right (by omega)
          have hsub : Slo ⊆ Finset.Icc 1 (Nat.sqrt (2 * n)) := by
            intro p hp
            rw [Finset.mem_Icc]
            exact ⟨(Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).2.one_lt.le,
              (Finset.mem_filter.1 hp).2⟩
          exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
  have hmid_le : ∏ p ∈ Smid, f p ≤ 4 ^ (2 * n / 3) := by
    refine le_trans ?_ (primorial_le_four_pow (2 * n / 3))
    have h1 : ∏ p ∈ Smid, f p ≤ ∏ p ∈ Smid, p := by
      apply Finset.prod_le_prod'
      intro p hp
      have hp_pr : p.Prime := (Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).2
      have hgt : Nat.sqrt (2 * n) < p := (Finset.mem_filter.1 hp).2.1
      have hfac1 : (Nat.centralBinom n).factorization p ≤ 1 :=
        Nat.factorization_choose_le_one (Nat.sqrt_lt'.1 hgt)
      calc f p = p ^ (Nat.centralBinom n).factorization p := rfl
        _ ≤ p ^ 1 := Nat.pow_le_pow_right hp_pr.pos hfac1
        _ = p := pow_one p
    refine h1.trans ?_
    rw [primorial]
    apply Finset.prod_le_prod_of_subset_of_one_le'
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by have := (Finset.mem_filter.1 hp).2.2; omega,
        (Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).2⟩
    · intro p hp _
      exact (Finset.mem_filter.1 hp).2.one_lt.le
  have hhi_le : ∏ p ∈ Shi, f p ≤ (2 * n) ^ Shi.card := by
    calc ∏ p ∈ Shi, f p ≤ ∏ _p ∈ Shi, (2 * n) :=
          Finset.prod_le_prod' fun p _ => Nat.pow_factorization_choose_le (by omega)
      _ = (2 * n) ^ Shi.card := Finset.prod_const _
  have h2pow_lt :
      2 ^ (2 * n) <
        2 ^ (j + (j + 1) * 2 ^ ((j + 2) / 2) + 2 * (2 * n / 3) + (j + 1) * Shi.card) := by
    have h4n : 2 ^ (2 * n) = 4 ^ n := by rw [pow_mul]; norm_num
    have h4mid : 4 ^ (2 * n / 3) = 2 ^ (2 * (2 * n / 3)) := by rw [pow_mul]; norm_num
    have hlo2 : (2 * n) ^ Nat.sqrt (2 * n) ≤ 2 ^ ((j + 1) * 2 ^ ((j + 2) / 2)) := by
      rw [h2n, ← pow_mul]
      exact Nat.pow_le_pow_right (by norm_num)
        (Nat.mul_le_mul_left (j + 1) (sqrt_two_pow_succ_le j))
    have hhi2 : (2 * n) ^ Shi.card = 2 ^ ((j + 1) * Shi.card) := by rw [h2n, ← pow_mul]
    calc 2 ^ (2 * n) = 4 ^ n := h4n
      _ < n * Nat.centralBinom n := hlb
      _ = 2 ^ j * ((∏ p ∈ Slo, f p) * ((∏ p ∈ Smid, f p) * (∏ p ∈ Shi, f p))) := by
            rw [hprod_split]
      _ ≤ 2 ^ j * ((2 * n) ^ Nat.sqrt (2 * n) * (4 ^ (2 * n / 3) * (2 * n) ^ Shi.card)) := by
            gcongr
      _ ≤ 2 ^ j * (2 ^ ((j + 1) * 2 ^ ((j + 2) / 2)) *
            (2 ^ (2 * (2 * n / 3)) * 2 ^ ((j + 1) * Shi.card))) := by
            rw [h4mid, hhi2]; gcongr
      _ = 2 ^ (j + (j + 1) * 2 ^ ((j + 2) / 2) + 2 * (2 * n / 3) + (j + 1) * Shi.card) := by
            simp only [← pow_add, add_assoc]
  have hexp : 2 * n < j + (j + 1) * 2 ^ ((j + 2) / 2) + 2 * (2 * n / 3) + (j + 1) * Shi.card :=
    (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 h2pow_lt
  have halg : 6 * j + 6 * (j + 1) * 2 ^ ((j + 2) / 2) ≤ n := cheb_alg_ineq j hj
  have h1 : n < 4 * j * Shi.card := by
    have h3 : 3 * (2 * n / 3) ≤ 2 * n := Nat.mul_div_le (2 * n) 3
    have hmain : n < 2 * (j + 1) * Shi.card := by nlinarith
    nlinarith
  have h2 : 2 * j ≤ Shi.card := by
    have hq : 1024 * (j + 1) ^ 2 ≤ n := quad_le_two_pow j hj
    nlinarith
  exact ⟨h1, h2⟩

/- ## Section 2: Deterministic non-recursive scale tower -/

private def stepE (x : ℕ) : ℕ := 2 * 2 ^ x + 2 * x + 12

private def eSeq (n : ℕ) : ℕ := stepE^[n] 20

private def fSeq (n : ℕ) : ℕ := 2 * eSeq n + 10

private lemma eSeq_zero : eSeq 0 = 20 := rfl

private lemma eSeq_succ (n : ℕ) : eSeq (n + 1) = 2 * 2 ^ eSeq n + fSeq n + 2 := by
  simp only [eSeq, Function.iterate_succ_apply', stepE, fSeq]
  omega

private lemma eSeq_ge_add (n : ℕ) : 20 + n ≤ eSeq n := by
  induction n with
  | zero => simp [eSeq_zero]
  | succ k ih =>
    rw [eSeq_succ]
    have h1 : 1 ≤ 2 ^ eSeq k := Nat.one_le_pow _ _ (by norm_num)
    simp only [fSeq]
    omega

private lemma eSeq_ge_20 (n : ℕ) : 20 ≤ eSeq n := by
  have := eSeq_ge_add n; omega

private lemma eSeq_lt_fSeq (n : ℕ) : eSeq n < fSeq n := by
  simp only [fSeq]; omega

private lemma fSeq_lt_eSeq_succ (n : ℕ) : fSeq n < eSeq (n + 1) := by
  rw [eSeq_succ]; omega

private lemma eSeq_strictMono : StrictMono eSeq :=
  strictMono_nat_of_lt_succ fun n => (eSeq_lt_fSeq n).trans (fSeq_lt_eSeq_succ n)

private lemma thousand_mul_le_two_pow_eSeq (n : ℕ) : 1000 * n ≤ 2 ^ eSeq n := by
  have h1 : ∀ m : ℕ, 1000 * m ≤ 2 ^ (20 + m) := by
    intro m
    induction m with
    | zero => norm_num
    | succ k ih =>
      rw [show 20 + (k + 1) = (20 + k) + 1 by omega, pow_succ]
      have : 1000 ≤ 2 ^ (20 + k) := by
        calc 1000 ≤ 2 ^ 20 := by norm_num
          _ ≤ 2 ^ (20 + k) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
  exact (h1 n).trans (Nat.pow_le_pow_right (by norm_num) (eSeq_ge_add n))

private lemma exists_stage (j : ℕ) : ∃ n, j < eSeq (n + 1) :=
  ⟨j, by have := eSeq_ge_add (j + 1); omega⟩

private noncomputable def stageOf (j : ℕ) : ℕ := Nat.find (exists_stage j)

private lemma stageOf_spec {j : ℕ} (hj : 20 ≤ j) :
    eSeq (stageOf j) ≤ j ∧ j < eSeq (stageOf j + 1) := by
  refine ⟨?_, Nat.find_spec (exists_stage j)⟩
  rcases Nat.eq_zero_or_pos (stageOf j) with h0 | hpos
  · rw [h0, eSeq_zero]; exact hj
  · have hlt : stageOf j - 1 < stageOf j := by omega
    have hnot := Nat.find_min (exists_stage j) hlt
    rw [show stageOf j - 1 + 1 = stageOf j by omega] at hnot
    omega

private lemma stageOf_eq_of_mem {j n : ℕ} (h1 : eSeq n ≤ j) (h2 : j < eSeq (n + 1)) :
    stageOf j = n := by
  have hj20 : 20 ≤ j := (eSeq_ge_20 n).trans h1
  obtain ⟨hs1, hs2⟩ := stageOf_spec hj20
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : eSeq (stageOf j + 1) ≤ eSeq n := eSeq_strictMono.monotone (by omega)
    omega
  · have : eSeq (n + 1) ≤ eSeq (stageOf j) := eSeq_strictMono.monotone (by omega)
    omega

/- ## Section 3: Stage-`n` shift `kStar n` and dyadic hit bounds -/

private def hit (n k p : ℕ) : Prop :=
  ∃ a ∈ Finset.Icc 1 n, p ∣ a + k * primorial (2 ^ eSeq n)

private noncomputable local instance instDecidableHit (n k p : ℕ) : Decidable (hit n k p) :=
  Classical.propDecidable _

private lemma hit_count_le (n j p : ℕ) (hj1 : eSeq n ≤ j) (hj2 : j < fSeq n)
    (hp : p ∈ dyadicPrimes j) :
    2 ^ j * ((Finset.Icc 1 (2 ^ fSeq n)).filter (fun k => hit n k p)).card ≤
      2 * n * 2 ^ fSeq n := by
  set X := 2 ^ eSeq n
  set Y := 2 ^ fSeq n
  set D := primorial X
  have hp_pr : p.Prime := (Finset.mem_filter.1 hp).2
  have hp_lo : 2 ^ j ≤ p := (Finset.mem_Ico.1 (Finset.mem_filter.1 hp).1).1
  have hp_hi : p < 2 ^ (j + 1) := (Finset.mem_Ico.1 (Finset.mem_filter.1 hp).1).2
  have hp_gt_X : X < p := by
    have hge : X ≤ p := (Nat.pow_le_pow_right (by norm_num) hj1).trans hp_lo
    have hne : p ≠ X := by
      intro heq
      rw [heq] at hp_pr
      exact not_prime_two_pow (by have := eSeq_ge_20 n; omega) hp_pr
    omega
  have hp_ndvd_D : ¬ p ∣ D := by
    rw [hp_pr.dvd_primorial_iff]
    omega
  have hp_le_Y : p ≤ Y :=
    hp_hi.le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hsub : (Finset.Icc 1 Y).filter (fun k => hit n k p) ⊆
      (Finset.Icc 1 n).biUnion (fun a => (Finset.Icc 1 Y).filter (fun k => p ∣ a + k * D)) := by
    intro k hk
    rw [Finset.mem_filter] at hk
    obtain ⟨a, ha, hdvd⟩ := hk.2
    exact Finset.mem_biUnion.2 ⟨a, ha, Finset.mem_filter.2 ⟨hk.1, hdvd⟩⟩
  have hcard_sum :
      ((Finset.Icc 1 Y).filter (fun k => hit n k p)).card ≤
        ∑ a ∈ Finset.Icc 1 n, ((Finset.Icc 1 Y).filter (fun k => p ∣ a + k * D)).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hsingle : ∀ a ∈ Finset.Icc 1 n,
      p * ((Finset.Icc 1 Y).filter (fun k => p ∣ a + k * D)).card ≤ 2 * Y := by
    intro a _
    set Sa := (Finset.Icc 1 Y).filter (fun k => p ∣ a + k * D)
    have hinj : Set.InjOn (fun k => k / p) (Sa : Set ℕ) := by
      intro k₁ hk₁ k₂ hk₂ hdiv
      have hd₁ : p ∣ a + k₁ * D := (Finset.mem_filter.1 hk₁).2
      have hd₂ : p ∣ a + k₂ * D := (Finset.mem_filter.1 hk₂).2
      have haux : ∀ u v, u ≤ v → u / p = v / p → p ∣ a + u * D → p ∣ a + v * D → u = v := by
        intro u v huv hdv hdu hdv'
        have heq : a + v * D = (a + u * D) + (v - u) * D := by
          have hv : v = u + (v - u) := by omega
          conv_lhs => rw [hv]
          ring
        have hd_mul : p ∣ (v - u) * D := (Nat.dvd_add_right hdu).1 (heq ▸ hdv')
        have hd_sub : p ∣ v - u := (hp_pr.dvd_mul.1 hd_mul).resolve_right hp_ndvd_D
        have hu1 := Nat.div_add_mod u p
        have hu2 := Nat.mod_lt u hp_pr.pos
        have hv1 := Nat.div_add_mod v p
        have hv2 := Nat.mod_lt v hp_pr.pos
        have hlt : v - u < p := by rw [hdv] at hu1; omega
        obtain ⟨q, hq⟩ := hd_sub
        rcases Nat.eq_zero_or_pos q with rfl | hqpos
        · omega
        · have : p ≤ p * q := Nat.le_mul_of_pos_right p hqpos
          omega
      rcases le_total k₁ k₂ with hle | hle
      · exact haux k₁ k₂ hle hdiv hd₁ hd₂
      · exact (haux k₂ k₁ hle hdiv.symm hd₂ hd₁).symm
    have hmaps : ∀ k ∈ Sa, k / p ∈ Finset.range (Y / p + 1) := by
      intro k hk
      rw [Finset.mem_range]
      have hkY : k ≤ Y := (Finset.mem_Icc.1 (Finset.mem_filter.1 hk).1).2
      exact Nat.lt_succ_of_le (Nat.div_le_div_right hkY)
    have hSa_le : Sa.card ≤ Y / p + 1 := by
      calc Sa.card ≤ (Finset.range (Y / p + 1)).card :=
            Finset.card_le_card_of_injOn (fun k => k / p) hmaps hinj
        _ = Y / p + 1 := Finset.card_range _
    have hdiv_ge1 : 1 ≤ Y / p := (Nat.le_div_iff_mul_le hp_pr.pos).2 (by omega)
    have hpmul : p * (Y / p) ≤ Y := Nat.mul_div_le Y p
    nlinarith
  have hmul_p : p * ((Finset.Icc 1 Y).filter (fun k => hit n k p)).card ≤ 2 * n * Y := by
    calc p * ((Finset.Icc 1 Y).filter (fun k => hit n k p)).card
        ≤ p * ∑ a ∈ Finset.Icc 1 n, ((Finset.Icc 1 Y).filter (fun k => p ∣ a + k * D)).card :=
            Nat.mul_le_mul_left p hcard_sum
      _ = ∑ a ∈ Finset.Icc 1 n, p * ((Finset.Icc 1 Y).filter (fun k => p ∣ a + k * D)).card :=
            Finset.mul_sum _ _ _
      _ ≤ ∑ _a ∈ Finset.Icc 1 n, (2 * Y) := Finset.sum_le_sum hsingle
      _ = n * (2 * Y) := by rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul]; simp
      _ = 2 * n * Y := by ring
  exact (Nat.mul_le_mul_right _ hp_lo).trans hmul_p

private lemma geom_pow_sum_lt (e d : ℕ) :
    ∑ j ∈ Finset.Ico e (e + d), 2 ^ (e + d - j) < 2 * 2 ^ d := by
  induction d generalizing e with
  | zero => simp
  | succ d ih =>
    have hmem : e ∉ Finset.Ico (e + 1) (e + 1 + d) := by simp
    have hico : Finset.Ico e (e + (d + 1)) = insert e (Finset.Ico (e + 1) (e + 1 + d)) := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hico, Finset.sum_insert hmem]
    have hcongr : ∑ j ∈ Finset.Ico (e + 1) (e + 1 + d), 2 ^ (e + (d + 1) - j) =
        ∑ j ∈ Finset.Ico (e + 1) (e + 1 + d), 2 ^ (e + 1 + d - j) := by
      apply Finset.sum_congr rfl; intro j _; congr 1; omega
    rw [hcongr, show e + (d + 1) - e = d + 1 by omega]
    have hlt := ih (e + 1)
    rw [pow_succ] at *
    omega

private lemma exists_good_k (n : ℕ) :
    ∃ k ∈ Finset.Icc 1 (2 ^ fSeq n),
      ∀ j ∈ Finset.Ico (eSeq n) (fSeq n),
        4 * ((dyadicPrimes j).filter (hit n k)).card < (dyadicPrimes j).card := by
  set e := eSeq n
  set f := fSeq n
  set Y := 2 ^ f
  have hef : e ≤ f := (eSeq_lt_fSeq n).le
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by positivity
  let Φ : ℕ → ℝ := fun k =>
    ∑ j ∈ Finset.Ico e f, (((dyadicPrimes j).filter (hit n k)).card : ℝ) / ((dyadicPrimes j).card : ℝ)
  have hsum_lt : ∑ k ∈ Finset.Icc 1 Y, Φ k < (Y : ℝ) / 4 := by
    have hswap : ∑ k ∈ Finset.Icc 1 Y, Φ k =
        ∑ j ∈ Finset.Ico e f,
          ((∑ p ∈ dyadicPrimes j, ((Finset.Icc 1 Y).filter (fun k => hit n k p)).card : ℕ) : ℝ) /
            ((dyadicPrimes j).card : ℝ) := by
      simp only [Φ]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.sum_div, ← Nat.cast_sum]
      refine congrArg (fun m : ℕ => (m : ℝ) / ((dyadicPrimes j).card : ℝ)) ?_
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    rw [hswap]
    have hterm : ∀ j ∈ Finset.Ico e f,
        ((∑ p ∈ dyadicPrimes j, ((Finset.Icc 1 Y).filter (fun k => hit n k p)).card : ℕ) : ℝ) /
          ((dyadicPrimes j).card : ℝ) ≤ (2 * n * 2 ^ (f - j) : ℕ) := by
      intro j hj
      have hj1 : e ≤ j := (Finset.mem_Ico.1 hj).1
      have hj2 : j < f := (Finset.mem_Ico.1 hj).2
      have hj20 : 20 ≤ j := (eSeq_ge_20 n).trans hj1
      have hBpos : 0 < (dyadicPrimes j).card := by
        have := (dyadicPrimes_card_lower j hj20).2; omega
      have hBposR : (0 : ℝ) < ((dyadicPrimes j).card : ℝ) := Nat.cast_pos.2 hBpos
      rw [div_le_iff₀ hBposR]
      have hnat :
          ∑ p ∈ dyadicPrimes j, ((Finset.Icc 1 Y).filter (fun k => hit n k p)).card ≤
            (2 * n * 2 ^ (f - j)) * (dyadicPrimes j).card := by
        calc ∑ p ∈ dyadicPrimes j, ((Finset.Icc 1 Y).filter (fun k => hit n k p)).card
            ≤ ∑ _p ∈ dyadicPrimes j, (2 * n * 2 ^ (f - j)) := by
              apply Finset.sum_le_sum
              intro p hp
              have hle := hit_count_le n j p hj1 hj2 hp
              have hYeq : 2 * n * Y = 2 ^ j * (2 * n * 2 ^ (f - j)) := by
                have hf_eq : j + (f - j) = f := by omega
                calc 2 * n * Y = 2 * n * 2 ^ (j + (f - j)) := by rw [hf_eq]
                  _ = 2 * n * (2 ^ j * 2 ^ (f - j)) := by rw [pow_add]
                  _ = 2 ^ j * (2 * n * 2 ^ (f - j)) := by ring
              rw [hYeq] at hle
              exact Nat.le_of_mul_le_mul_left hle (pow_pos (by norm_num) j)
          _ = (dyadicPrimes j).card * (2 * n * 2 ^ (f - j)) := by
              rw [Finset.sum_const, smul_eq_mul]
          _ = (2 * n * 2 ^ (f - j)) * (dyadicPrimes j).card := by ring
      rw [← Nat.cast_mul]
      exact Nat.cast_le.mpr hnat
    have hgeom : ∑ j ∈ Finset.Ico e f, (2 * n * 2 ^ (f - j)) < Y / 4 ∨
        4 * ∑ j ∈ Finset.Ico e f, (2 * n * 2 ^ (f - j)) < Y := by
      right
      have hg : ∑ j ∈ Finset.Ico e f, 2 ^ (f - j) < 2 * 2 ^ (f - e) := by
        have hfe : f = e + (f - e) := by omega
        conv_lhs => rw [hfe]
        exact geom_pow_sum_lt e (f - e)
      have hsum_eq : ∑ j ∈ Finset.Ico e f, (2 * n * 2 ^ (f - j)) =
          (2 * n) * ∑ j ∈ Finset.Ico e f, 2 ^ (f - j) := (Finset.mul_sum _ _ _).symm
      rw [hsum_eq]
      have h1000 := thousand_mul_le_two_pow_eSeq n
      have hYsplit : Y = 2 ^ e * 2 ^ (f - e) := by
        rw [← pow_add, show e + (f - e) = f by omega]
      rcases Nat.eq_zero_or_pos n with hn0 | hnpos
      · rw [hn0]; simp only [mul_zero, zero_mul]; exact pow_pos (by norm_num) f
      · calc 4 * (2 * n * ∑ j ∈ Finset.Ico e f, 2 ^ (f - j))
            < 4 * (2 * n * (2 * 2 ^ (f - e))) := by
              exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left hg (by omega)) (by norm_num)
          _ = 16 * n * 2 ^ (f - e) := by ring
          _ ≤ 1000 * n * 2 ^ (f - e) := Nat.mul_le_mul_right _ (by omega)
          _ ≤ 2 ^ e * 2 ^ (f - e) := Nat.mul_le_mul_right _ h1000
          _ = Y := hYsplit.symm
    have h4lt : 4 * ∑ j ∈ Finset.Ico e f, (2 * n * 2 ^ (f - j)) < Y := by
      rcases hgeom with h | h
      · have : 4 * (Y / 4) ≤ Y := Nat.mul_div_le Y 4; omega
      · exact h
    have hstep1 : ∑ j ∈ Finset.Ico e f,
        ((∑ p ∈ dyadicPrimes j, ((Finset.Icc 1 Y).filter (fun k => hit n k p)).card : ℕ) : ℝ) /
          ((dyadicPrimes j).card : ℝ) ≤
        ((∑ j ∈ Finset.Ico e f, (2 * n * 2 ^ (f - j)) : ℕ) : ℝ) := by
      rw [Nat.cast_sum]
      exact Finset.sum_le_sum hterm
    have hstep2 : ((∑ j ∈ Finset.Ico e f, (2 * n * 2 ^ (f - j)) : ℕ) : ℝ) < (Y : ℝ) / 4 := by
      have h4R : (4 : ℝ) * ((∑ j ∈ Finset.Ico e f, (2 * n * 2 ^ (f - j)) : ℕ) : ℝ) < (Y : ℝ) := by
        exact_mod_cast h4lt
      linarith
    exact hstep1.trans_lt hstep2
  by_contra hno
  push Not at hno
  have hge : ∀ k ∈ Finset.Icc 1 Y, (1 / 4 : ℝ) ≤ Φ k := by
    intro k hk
    obtain ⟨j, hj, hcard⟩ := hno k hk
    have hj20 : 20 ≤ j := (eSeq_ge_20 n).trans (Finset.mem_Ico.1 hj).1
    have hBpos : (0 : ℝ) < ((dyadicPrimes j).card : ℝ) :=
      Nat.cast_pos.2 (by have := (dyadicPrimes_card_lower j hj20).2; omega)
    have hterm_ge : (1 / 4 : ℝ) ≤
        (((dyadicPrimes j).filter (hit n k)).card : ℝ) / ((dyadicPrimes j).card : ℝ) := by
      rw [le_div_iff₀ hBpos]
      have hcardR : ((dyadicPrimes j).card : ℝ) ≤
          4 * (((dyadicPrimes j).filter (hit n k)).card : ℝ) := by exact_mod_cast hcard
      linarith
    exact hterm_ge.trans (Finset.single_le_sum
      (f := fun i => (((dyadicPrimes i).filter (hit n k)).card : ℝ) / ((dyadicPrimes i).card : ℝ))
      (fun i _ => by positivity) hj)
  have hsum_ge : (Y : ℝ) / 4 ≤ ∑ k ∈ Finset.Icc 1 Y, Φ k := by
    calc (Y : ℝ) / 4 = ∑ _k ∈ Finset.Icc 1 Y, (1 / 4 : ℝ) := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; simp; ring
      _ ≤ ∑ k ∈ Finset.Icc 1 Y, Φ k := Finset.sum_le_sum hge
  linarith

private noncomputable def kStar (n : ℕ) : ℕ := (exists_good_k n).choose

private lemma kStar_mem (n : ℕ) : kStar n ∈ Finset.Icc 1 (2 ^ fSeq n) :=
  (exists_good_k n).choose_spec.1

private lemma kStar_low_bound (n j : ℕ) (hj1 : eSeq n ≤ j) (hj2 : j < fSeq n) :
    4 * ((dyadicPrimes j).filter (hit n (kStar n))).card < (dyadicPrimes j).card :=
  (exists_good_k n).choose_spec.2 j (Finset.mem_Ico.2 ⟨hj1, hj2⟩)

private lemma add_t_lt_eSeq_succ (n a : ℕ) (ha : a ≤ n) :
    a + kStar n * primorial (2 ^ eSeq n) < 2 ^ eSeq (n + 1) := by
  set e := eSeq n
  set X := 2 ^ e
  set f := fSeq n
  have hk_le : kStar n ≤ 2 ^ f := (Finset.mem_Icc.1 (kStar_mem n)).2
  have hD_le : primorial X ≤ 2 ^ (2 * X) := by
    calc primorial X ≤ 4 ^ X := primorial_le_four_pow X
      _ = 2 ^ (2 * X) := by rw [pow_mul]; norm_num
  have ha_le : a ≤ 2 ^ f * 2 ^ (2 * X) := by
    have h1 : a ≤ X := ha.trans ((Nat.le_mul_of_pos_left n (by norm_num : 0 < 1000)).trans
      (thousand_mul_le_two_pow_eSeq n))
    have h2 : X ≤ 2 ^ f := Nat.pow_le_pow_right (by norm_num) (eSeq_lt_fSeq n).le
    exact h1.trans (h2.trans (Nat.le_mul_of_pos_right _ (pow_pos (by norm_num) _)))
  have hmul : kStar n * primorial X ≤ 2 ^ f * 2 ^ (2 * X) := Nat.mul_le_mul hk_le hD_le
  have hle : a + kStar n * primorial X ≤ 2 ^ (2 * X + f + 1) := by
    calc a + kStar n * primorial X ≤ 2 ^ f * 2 ^ (2 * X) + 2 ^ f * 2 ^ (2 * X) := by omega
      _ = 2 * (2 ^ (2 * X) * 2 ^ f) := by ring
      _ = 2 ^ (2 * X + f + 1) := by rw [← pow_add, ← pow_succ']
  rw [eSeq_succ]
  exact hle.trans_lt (Nat.pow_lt_pow_right (by norm_num) (by dsimp only [X, e, f]; omega))

private lemma mul_two_pow_le_mul_two_pow {f j : ℕ} (hf : 1 ≤ f) (hfj : f ≤ j) :
    j * 2 ^ f ≤ f * 2 ^ j := by
  induction j, hfj using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    rw [pow_succ]
    have : (k + 1) * 2 ^ f ≤ 2 * (k * 2 ^ f) := by
      have : k + 1 ≤ 2 * k := by omega
      nlinarith [pow_pos (by norm_num : 0 < 2) f]
    nlinarith

private lemma kStar_high_bound (n j : ℕ) (hj1 : fSeq n ≤ j) (_hj2 : j < eSeq (n + 1)) :
    4 * ((dyadicPrimes j).filter (hit n (kStar n))).card < (dyadicPrimes j).card := by
  set e := eSeq n
  set X := 2 ^ e
  set f := fSeq n
  set t := kStar n * primorial X
  have he20 : 20 ≤ e := eSeq_ge_20 n
  have hf_pos : 1 ≤ f := by simp only [f, fSeq]; omega
  have hj20 : 20 ≤ j := he20.trans ((eSeq_lt_fSeq n).le.trans hj1)
  have hsub : (dyadicPrimes j).filter (hit n (kStar n)) ⊆
      (Finset.Icc 1 n).biUnion (fun a => (dyadicPrimes j).filter (fun p => p ∣ a + t)) := by
    intro p hp
    rw [Finset.mem_filter] at hp
    obtain ⟨a, ha, hdvd⟩ := hp.2
    exact Finset.mem_biUnion.2 ⟨a, ha, Finset.mem_filter.2 ⟨hp.1, hdvd⟩⟩
  have hsingle : ∀ a ∈ Finset.Icc 1 n,
      f * ((dyadicPrimes j).filter (fun p => p ∣ a + t)).card ≤ 3 * X := by
    intro a ha
    set Ga := (dyadicPrimes j).filter (fun p => p ∣ a + t)
    have hprod_dvd : (∏ p ∈ Ga, p) ∣ a + t :=
      Finset.prod_primes_dvd (a + t)
        (fun p hp => (Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).2.prime)
        (fun p hp => (Finset.mem_filter.1 hp).2)
    have hat_pos : 0 < a + t := by have := (Finset.mem_Icc.1 ha).1; omega
    have hprod_le : ∏ p ∈ Ga, p ≤ a + t := Nat.le_of_dvd hat_pos hprod_dvd
    have hpow_le : 2 ^ (f * Ga.card) ≤ ∏ p ∈ Ga, p := by
      rw [pow_mul, ← Finset.prod_const]
      apply Finset.prod_le_prod'
      intro p hp
      have hp_lo : 2 ^ j ≤ p := (Finset.mem_Ico.1 (Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).1).1
      exact (Nat.pow_le_pow_right (by norm_num) hj1).trans hp_lo
    have hlt : 2 ^ (f * Ga.card) < 2 ^ (2 * X + f + 2) := by
      have hlt2 := add_t_lt_eSeq_succ n a (Finset.mem_Icc.1 ha).2
      rw [eSeq_succ] at hlt2
      exact (hpow_le.trans hprod_le).trans_lt hlt2
    have hexp : f * Ga.card < 2 * X + f + 2 :=
      (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 hlt
    have hfX : f + 2 ≤ X := by
      have hq : 1024 * (e + 1) ^ 2 ≤ X := quad_le_two_pow e he20
      simp only [f, fSeq]
      nlinarith
    omega
  have hcard_f : f * ((dyadicPrimes j).filter (hit n (kStar n))).card ≤ 3 * n * X := by
    calc f * ((dyadicPrimes j).filter (hit n (kStar n))).card
        ≤ f * (∑ a ∈ Finset.Icc 1 n, ((dyadicPrimes j).filter (fun p => p ∣ a + t)).card) :=
            Nat.mul_le_mul_left f ((Finset.card_le_card hsub).trans Finset.card_biUnion_le)
      _ = ∑ a ∈ Finset.Icc 1 n, f * ((dyadicPrimes j).filter (fun p => p ∣ a + t)).card :=
            Finset.mul_sum _ _ _
      _ ≤ ∑ _a ∈ Finset.Icc 1 n, (3 * X) := Finset.sum_le_sum hsingle
      _ = 3 * n * X := by rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul]; simp; ring
  have hcheb : 2 ^ j < 4 * j * (dyadicPrimes j).card := (dyadicPrimes_card_lower j hj20).1
  have hmono : j * 2 ^ f ≤ f * 2 ^ j := mul_two_pow_le_mul_two_pow hf_pos hj1
  have h4fB : 2 ^ f < 4 * f * (dyadicPrimes j).card := by
    have h1 : j * 2 ^ f < j * (4 * f * (dyadicPrimes j).card) := by
      calc j * 2 ^ f ≤ f * 2 ^ j := hmono
        _ < f * (4 * j * (dyadicPrimes j).card) := Nat.mul_lt_mul_of_pos_left hcheb hf_pos
        _ = j * (4 * f * (dyadicPrimes j).card) := by ring
    exact Nat.lt_of_mul_lt_mul_left h1
  have h2f_eq : 2 ^ f = 1024 * X ^ 2 := by
    change 2 ^ (2 * e + 10) = 1024 * (2 ^ e) ^ 2
    rw [pow_add, mul_comm 2 e, pow_mul]
    ring
  have h1000 : 1000 * n ≤ X := thousand_mul_le_two_pow_eSeq n
  have hstrict : 4 * f * (4 * ((dyadicPrimes j).filter (hit n (kStar n))).card) <
      4 * f * (dyadicPrimes j).card := by
    have h1 : 4 * f * (4 * ((dyadicPrimes j).filter (hit n (kStar n))).card) ≤ 48 * n * X := by
      nlinarith
    have h2 : 48 * n * X < 1024 * X ^ 2 := by
      have hXpos : 0 < X := pow_pos (by norm_num) e
      nlinarith
    omega
  exact Nat.lt_of_mul_lt_mul_left hstrict

private lemma kStar_bound (n j : ℕ) (h1 : eSeq n ≤ j) (h2 : j < eSeq (n + 1)) :
    4 * ((dyadicPrimes j).filter (hit n (kStar n))).card < (dyadicPrimes j).card := by
  by_cases hj : j < fSeq n
  · exact kStar_low_bound n j h1 hj
  · exact kStar_high_bound n j (by omega) h2

/- ## Section 4: Balanced prime partition `primePartP675` and main theorem -/

private lemma exists_QBlock (j : ℕ) (hj : 20 ≤ j) :
    ∃ Q : Finset ℕ,
      Q ⊆ (dyadicPrimes j).filter (fun p => ¬ hit (stageOf j) (kStar (stageOf j)) p) ∧
      Q.card = (dyadicPrimes j).card / 2 := by
  set n := stageOf j
  obtain ⟨h1, h2⟩ := stageOf_spec hj
  have hhit := kStar_bound n j h1 h2
  have hge : (dyadicPrimes j).card / 2 ≤
      ((dyadicPrimes j).filter (fun p => ¬ hit n (kStar n) p)).card := by
    have hsum := Finset.card_filter_add_card_filter_not (s := dyadicPrimes j)
      (p := hit n (kStar n))
    omega
  exact Finset.exists_subset_card_eq hge

private noncomputable def QBlock (j : ℕ) : Finset ℕ :=
  if h : 20 ≤ j then (exists_QBlock j h).choose else ∅

private lemma QBlock_subset_filter {j : ℕ} (hj : 20 ≤ j) :
    QBlock j ⊆ (dyadicPrimes j).filter (fun p => ¬ hit (stageOf j) (kStar (stageOf j)) p) := by
  rw [QBlock, dif_pos hj]
  exact (exists_QBlock j hj).choose_spec.1

private lemma QBlock_subset_dyadic {j : ℕ} (hj : 20 ≤ j) : QBlock j ⊆ dyadicPrimes j :=
  (QBlock_subset_filter hj).trans (Finset.filter_subset _ _)

private lemma QBlock_card {j : ℕ} (hj : 20 ≤ j) : (QBlock j).card = (dyadicPrimes j).card / 2 := by
  rw [QBlock, dif_pos hj]
  exact (exists_QBlock j hj).choose_spec.2

private def primePartP675 : Set ℕ :=
  { p : ℕ | p.Prime ∧ ∀ j ≥ 20, p ∉ QBlock j }

private lemma two_mul_log_two_gt_one : (1 : ℝ) < 2 * Real.log 2 := by
  have hexp : Real.exp 1 < (2 : ℝ) ^ (2 : ℕ) := by
    have h := Real.exp_one_lt_d9
    norm_num at *
    linarith
  have hlog : (1 : ℝ) < Real.log ((2 : ℝ) ^ (2 : ℕ)) :=
    (Real.lt_log_iff_exp_lt (by norm_num)).2 hexp
  rw [Real.log_pow] at hlog
  simpa using hlog

private lemma isBigO_of_dyadic_blocks (S : Set ℕ)
    (hS : ∀ j ≥ 20, ∃ T : Finset ℕ, (T : Set ℕ) ⊆ S ∧ (∀ p ∈ T, p < 2 ^ (j + 1)) ∧
      (dyadicPrimes j).card / 2 ≤ T.card) :
    (fun x : ℕ ↦ (x : ℝ) / Real.log x) =O[atTop] (fun x ↦ ((S ∩ Set.Iic x).ncard : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨96, Filter.eventually_atTop.2 ⟨2 ^ 21, fun x hx => ?_⟩⟩
  have hx_pos : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have hlog_ge : 21 ≤ Nat.log 2 x := (Nat.le_log_iff_pow_le (by norm_num) hx_pos.ne').2 hx
  set j := Nat.log 2 x - 1
  have hj20 : 20 ≤ j := by omega
  have hj1_eq : j + 1 = Nat.log 2 x := by omega
  have hpow_le : 2 ^ (j + 1) ≤ x := by
    rw [hj1_eq]
    exact Nat.pow_log_le_self 2 hx_pos.ne'
  have hlt_pow : x < 2 ^ (j + 2) := by
    rw [show j + 2 = Nat.log 2 x + 1 by omega]
    exact Nat.lt_pow_succ_log_self (by norm_num) x
  obtain ⟨T, hTS, hTlt, hTcard⟩ := hS j hj20
  have hT_sub : (T : Set ℕ) ⊆ S ∩ Set.Iic x := by
    intro p hp
    exact ⟨hTS hp, (hTlt p hp).le.trans hpow_le⟩
  have hT_le_ncard : T.card ≤ (S ∩ Set.Iic x).ncard := by
    rw [← Set.ncard_coe_finset T]
    exact Set.ncard_le_ncard hT_sub ((Set.finite_Iic x).subset Set.inter_subset_right)
  obtain ⟨hcheb1, hcheb2⟩ := dyadicPrimes_card_lower j hj20
  have hB3 : (dyadicPrimes j).card ≤ 3 * ((dyadicPrimes j).card / 2) := by omega
  have hx_lt_nat : x < 48 * j * (S ∩ Set.Iic x).ncard := by
    have h1 : 2 ^ j < 12 * j * T.card := by nlinarith
    have h2 : 2 ^ (j + 2) = 4 * 2 ^ j := by rw [pow_add]; ring
    have h3 : x < 48 * j * T.card := by nlinarith
    exact h3.trans_le (Nat.mul_le_mul_left _ hT_le_ncard)
  have hlogx_pos : (0 : ℝ) < Real.log (x : ℝ) := by
    apply Real.log_pos
    have : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (show 2 ≤ x by omega)
    linarith
  have hj_le_2log : (j : ℝ) ≤ 2 * Real.log (x : ℝ) := by
    have h2j_le_x : ((2 : ℝ) ^ j) ≤ (x : ℝ) := by
      have : 2 ^ j ≤ x := (Nat.pow_le_pow_right (by norm_num) (by omega : j ≤ j + 1)).trans hpow_le
      exact_mod_cast this
    have hlog_le : Real.log ((2 : ℝ) ^ j) ≤ Real.log (x : ℝ) :=
      Real.log_le_log (by positivity) h2j_le_x
    rw [Real.log_pow] at hlog_le
    nlinarith [two_mul_log_two_gt_one]
  have hxR : (x : ℝ) ≤ 96 * Real.log (x : ℝ) * ((S ∩ Set.Iic x).ncard : ℝ) := by
    have hx_lt_R : (x : ℝ) < 48 * (j : ℝ) * ((S ∩ Set.Iic x).ncard : ℝ) := by
      exact_mod_cast hx_lt_nat
    have hnc_nn : (0 : ℝ) ≤ ((S ∩ Set.Iic x).ncard : ℝ) := Nat.cast_nonneg _
    nlinarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (Nat.cast_nonneg x) hlogx_pos.le),
    abs_of_nonneg (Nat.cast_nonneg _), div_le_iff₀ hlogx_pos]
  linarith

theorem erdos_675.parts.ii :
    ∃ P : Set ℕ, P ⊆ {p : ℕ | p.Prime} ∧
      (fun x : ℕ ↦ (x : ℝ) / Real.log x) =O[atTop] (fun x ↦ ((P ∩ Set.Iic x).ncard : ℝ)) ∧
      (fun x : ℕ ↦ (x : ℝ) / Real.log x) =O[atTop]
        (fun x ↦ ((({p : ℕ | p.Prime} \ P) ∩ Set.Iic x).ncard : ℝ)) ∧
      HasTranslationProperty (composedOf P) := by
  refine ⟨primePartP675, fun _ hp => hp.1, ?_, ?_, ?_⟩
  · apply isBigO_of_dyadic_blocks primePartP675
    intro j hj
    refine ⟨dyadicPrimes j \ QBlock j, ?_, ?_, ?_⟩
    · intro p hp
      rw [Finset.mem_coe, Finset.mem_sdiff] at hp
      refine ⟨(Finset.mem_filter.1 hp.1).2, fun j' hj' hmem => ?_⟩
      have hjeq : j = j' := dyadicPrimes_disjoint hp.1 (QBlock_subset_dyadic hj' hmem)
      exact hp.2 (hjeq ▸ hmem)
    · intro p hp
      exact (Finset.mem_Ico.1 (Finset.mem_filter.1 (Finset.mem_sdiff.1 hp).1).1).2
    · rw [Finset.card_sdiff_of_subset (QBlock_subset_dyadic hj), QBlock_card hj]
      omega
  · apply isBigO_of_dyadic_blocks ({p : ℕ | p.Prime} \ primePartP675)
    intro j hj
    refine ⟨QBlock j, ?_, ?_, ?_⟩
    · intro p hp
      rw [Finset.mem_coe] at hp
      have hdy := QBlock_subset_dyadic hj hp
      exact ⟨(Finset.mem_filter.1 hdy).2, fun hP => hP.2 j hj hp⟩
    · intro p hp
      exact (Finset.mem_Ico.1 (Finset.mem_filter.1 (QBlock_subset_dyadic hj hp)).1).2
    · rw [QBlock_card hj]
  · intro n
    set D := primorial (2 ^ eSeq n)
    set t := kStar n * D
    have hk1 : 1 ≤ kStar n := (Finset.mem_Icc.1 (kStar_mem n)).1
    have hD1 : 1 ≤ D := primorial_pos _
    have ht1 : 1 ≤ t := Nat.mul_le_mul hk1 hD1
    refine ⟨t, ht1, fun a ha1 han => ?_⟩
    have ha_lt_X : a < 2 ^ eSeq n := by
      have h1000 := thousand_mul_le_two_pow_eSeq n
      have hpos : 0 < 2 ^ eSeq n := pow_pos (by norm_num) _
      omega
    constructor
    · intro haP
      refine ⟨by omega, fun p hp hdvd => ?_⟩
      by_cases hlt : p < 2 ^ eSeq n
      · have hpD : p ∣ D := hp.dvd_primorial_iff.2 hlt.le
        have hpt : p ∣ t := dvd_mul_of_dvd_right hpD (kStar n)
        have hpa : p ∣ a := (Nat.dvd_add_left hpt).1 hdvd
        exact haP.2 p hp hpa
      · push Not at hlt
        have hp_lt_next : p < 2 ^ eSeq (n + 1) :=
          (Nat.le_of_dvd (by omega) hdvd).trans_lt (add_t_lt_eSeq_succ n a han)
        set j := Nat.log 2 p
        have hj1 : eSeq n ≤ j := (Nat.le_log_iff_pow_le (by norm_num) hp.ne_zero).2 hlt
        have hj2 : j < eSeq (n + 1) := (Nat.log_lt_iff_lt_pow (by norm_num) hp.ne_zero).2 hp_lt_next
        have hstage : stageOf j = n := stageOf_eq_of_mem hj1 hj2
        have hp_dy : p ∈ dyadicPrimes j := by
          rw [dyadicPrimes, Finset.mem_filter, Finset.mem_Ico]
          exact ⟨⟨Nat.pow_log_le_self 2 hp.ne_zero,
            Nat.lt_pow_succ_log_self (by norm_num) p⟩, hp⟩
        have hphit : hit n (kStar n) p := ⟨a, Finset.mem_Icc.2 ⟨ha1, han⟩, hdvd⟩
        refine ⟨hp, fun j' hj' hmem => ?_⟩
        have hjeq : j = j' := dyadicPrimes_disjoint hp_dy (QBlock_subset_dyadic hj' hmem)
        subst hjeq
        have hnot := (Finset.mem_filter.1 (QBlock_subset_filter hj' hmem)).2
        rw [hstage] at hnot
        exact hnot hphit
    · intro hatP
      refine ⟨by omega, fun p hp hdvd => ?_⟩
      have hp_lt_X : p < 2 ^ eSeq n := (Nat.le_of_dvd (by omega) hdvd).trans_lt ha_lt_X
      have hpD : p ∣ D := hp.dvd_primorial_iff.2 hp_lt_X.le
      have hpt : p ∣ t := dvd_mul_of_dvd_right hpD (kStar n)
      exact hatP.2 p hp (dvd_add hdvd hpt)

end OpenProofs.Erdos675
