import FormalConjectures.ErdosProblems.«1049»
import Mathlib.NumberTheory.Bertrand

/-!
# `Erdos1049.erdos_1049.variants.geq_2_integer`

Upstream: `Erdos1049.erdos_1049.variants.geq_2_integer` (category research solved), `FormalConjectures/ErdosProblems/1049.lean` line 52.
Proof idea: Following Erdős (1948), we rewrite the Lambert series for an integer `t ≥ 2` via
`Erdos1049.lambert_series_eq_num_divisor_sum` as `α = ∑_{n ≥ 1} τ(n) / t^n`. Assuming `α = a / b`
is rational with `b ≥ 1`, we choose `s` large enough relative to `t` and `b` and construct
`K = s(s+1)/2` distinct primes `p_i > R` by iterated Bertrand's postulate (`p_i ≤ 2^(i+1) R`),
setting `M = ∏ p_i^t`. Assigning `r` distinct primes to each `r ∈ [1, s]`, the Chinese remainder
theorem gives `N₀ < M` so that for every `N = N₀ + j M` (`1 ≤ j ≤ M`) and `1 ≤ r ≤ s`, each
assigned prime divides `N + r` to exact exponent `t - 1`, forcing `t^r ∣ τ(N + r)`. Consequently
`b t^N α` splits into an integer plus the positive tail `b ∑_{r > s} τ(N + r) / t^r`. For
`s < r ≤ R`, every `N + r` is coprime to `M`, so averaging `τ(N₀ + j M + r)` over `1 ≤ j ≤ M`
via divisors `≤ 2 M` and the dyadic harmonic bound yields a `j` whose middle sum `s < r ≤ R` is
`< 1 / (2 b)`. Since `R` is large relative to `log₂ M`, the far tail `r > R` is also `< 1 / (2 b)`,
giving a positive integer strictly less than `1`, a contradiction.
-/

open ArithmeticFunction Filter
open Erdos1049

namespace OpenProofs.Erdos1049

private lemma nat_le_two_mul_three_halves_pow (n : ℕ) :
    (n : ℝ) ≤ 2 * ((3 : ℝ) / 2) ^ n := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    have h1 : (1 : ℝ) ≤ ((3 : ℝ) / 2) ^ k := one_le_pow₀ (by norm_num)
    push_cast
    rw [pow_succ]
    linarith

private lemma sum_add_tsum_nat_add_real {f : ℕ → ℝ} (hf : Summable f) (k : ℕ) :
    (∑ i ∈ Finset.range k, f i) + (∑' i : ℕ, f (i + k)) = ∑' i : ℕ, f i := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, add_assoc]
    have hm : Summable (fun i : ℕ => f (i + m)) :=
      hf.comp_injective (fun a b h => by omega)
    have hstep : f m + ∑' i : ℕ, f (i + (m + 1)) = ∑' i : ℕ, f (i + m) := by
      have h0 := hm.tsum_eq_zero_add
      simp only [zero_add] at h0
      rw [h0]
      congr 1
      apply tsum_congr
      intro i
      congr 1
      omega
    rw [hstep, ih]

private lemma exists_nat_eq_sum {ι : Type*} [DecidableEq ι] (S : Finset ι) (F : ι → ℝ)
    (h : ∀ i ∈ S, ∃ m : ℕ, F i = (m : ℝ)) :
    ∃ M : ℕ, ∑ i ∈ S, F i = (M : ℝ) := by
  induction S using Finset.induction with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha ih =>
    obtain ⟨ma, hma⟩ := h a (Finset.mem_insert_self a s)
    obtain ⟨ms, hms⟩ := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    refine ⟨ma + ms, ?_⟩
    rw [Finset.sum_insert ha, hma, hms, Nat.cast_add]

private lemma harmonic_pow_two_le (n : ℕ) :
    ∑ d ∈ Finset.Icc (1 : ℕ) (2 ^ n), (1 : ℝ) / (d : ℝ) ≤ (n : ℝ) + 1 := by
  induction n with
  | zero =>
    simp
  | succ k ih =>
    have h2k_pos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
    have hsplit : Finset.Icc (1 : ℕ) (2 ^ (k + 1)) =
        Finset.Icc (1 : ℕ) (2 ^ k) ∪ Finset.Icc (2 ^ k + 1) (2 ^ (k + 1)) := by
      ext d
      simp only [Finset.mem_Icc, Finset.mem_union]
      rw [pow_succ]
      omega
    have hdisj : Disjoint (Finset.Icc (1 : ℕ) (2 ^ k)) (Finset.Icc (2 ^ k + 1) (2 ^ (k + 1))) := by
      rw [Finset.disjoint_left]
      intro d hd1 hd2
      simp only [Finset.mem_Icc] at hd1 hd2
      omega
    rw [hsplit, Finset.sum_union hdisj]
    have htail : ∑ d ∈ Finset.Icc (2 ^ k + 1 : ℕ) (2 ^ (k + 1)), (1 : ℝ) / (d : ℝ) ≤ 1 := by
      have hle : ∑ d ∈ Finset.Icc (2 ^ k + 1 : ℕ) (2 ^ (k + 1)), (1 : ℝ) / (d : ℝ) ≤
          ∑ _d ∈ Finset.Icc (2 ^ k + 1 : ℕ) (2 ^ (k + 1)), (1 : ℝ) / ((2 ^ k : ℕ) : ℝ) := by
        apply Finset.sum_le_sum
        intro d hd
        simp only [Finset.mem_Icc] at hd
        apply one_div_le_one_div_of_le
        · positivity
        · exact_mod_cast (show 2 ^ k ≤ d by omega)
      have hcard : (Finset.Icc (2 ^ k + 1 : ℕ) (2 ^ (k + 1))).card = 2 ^ k := by
        rw [Nat.card_Icc, pow_succ]
        omega
      calc ∑ d ∈ Finset.Icc (2 ^ k + 1 : ℕ) (2 ^ (k + 1)), (1 : ℝ) / (d : ℝ)
          ≤ ∑ _d ∈ Finset.Icc (2 ^ k + 1 : ℕ) (2 ^ (k + 1)), (1 : ℝ) / ((2 ^ k : ℕ) : ℝ) := hle
        _ = ((2 ^ k : ℕ) : ℝ) * ((1 : ℝ) / ((2 ^ k : ℕ) : ℝ)) := by
            rw [Finset.sum_const, hcard, nsmul_eq_mul]
        _ = 1 := by
            have hne : ((2 ^ k : ℕ) : ℝ) ≠ 0 := by positivity
            field_simp [hne]
    push_cast
    linarith

private lemma sum_geom_half_le_two (m : ℕ) :
    ∑ k ∈ Finset.range m, ((1 : ℝ) / 2) ^ k ≤ 2 := by
  have h : ∑ k ∈ Finset.range m, ((1 : ℝ) / 2) ^ k = 2 - 2 * ((1 : ℝ) / 2) ^ m := by
    induction m with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  rw [h]
  have hnn : 0 ≤ ((1 : ℝ) / 2) ^ m := by positivity
  linarith

private lemma exists_bertrand_primes (R : ℕ) (hR : 1 ≤ R) (K : ℕ) :
    ∃ p : ℕ → ℕ,
      (∀ i < K, Nat.Prime (p i)) ∧
      (∀ i < K, R < p i) ∧
      (∀ i < K, p i ≤ 2 ^ (i + 1) * R) ∧
      (∀ i j, i < j → j < K → p i < p j) := by
  induction K with
  | zero =>
    exact ⟨fun _ => 2, by simp, by simp, by simp, fun _ _ _ h => by omega⟩
  | succ k ih =>
    obtain ⟨p, hp_prime, hp_gt, hp_le, hp_mono⟩ := ih
    let B : ℕ := if k = 0 then R else p (k - 1)
    have hB_ge : R ≤ B := by
      dsimp only [B]
      split_ifs with hk
      · exact le_rfl
      · exact (hp_gt (k - 1) (by omega)).le
    have hB_le : B ≤ 2 ^ k * R := by
      dsimp only [B]
      split_ifs with hk
      · subst hk; simp
      · have h1 := hp_le (k - 1) (by omega)
        rwa [Nat.sub_add_cancel (by omega)] at h1
    have hB_ne : B ≠ 0 := by omega
    obtain ⟨q, hq_prime, hq_gt, hq_le⟩ := Nat.exists_prime_lt_and_le_two_mul B hB_ne
    refine ⟨fun i => if i = k then q else p i, ?_, ?_, ?_, ?_⟩
    · intro i hi
      by_cases hik : i = k
      · simp [hik, hq_prime]
      · simp [hik, hp_prime i (by omega)]
    · intro i hi
      by_cases hik : i = k
      · simp only [hik, ite_true]
        omega
      · simp only [hik, ite_false]
        exact hp_gt i (by omega)
    · intro i hi
      by_cases hik : i = k
      · simp only [hik, ite_true]
        calc q ≤ 2 * B := hq_le
          _ ≤ 2 * (2 ^ k * R) := Nat.mul_le_mul_left 2 hB_le
          _ = 2 ^ (k + 1) * R := by rw [pow_succ']; ring
      · simp only [hik, ite_false]
        exact hp_le i (by omega)
    · intro i j hij hj
      by_cases hjk : j = k
      · have hik : i ≠ k := by omega
        have hi_lt : i < k := by omega
        simp only [hik, hjk, ite_false, ite_true]
        have hk0 : k ≠ 0 := by omega
        have hB_eq : B = p (k - 1) := by simp [B, hk0]
        by_cases hi_last : i = k - 1
        · subst hi_last; omega
        · have := hp_mono i (k - 1) (by omega) (by omega)
          omega
      · have hik : i ≠ k := by omega
        simp only [hik, hjk, ite_false]
        exact hp_mono i j hij (by omega)

private lemma exists_crt_range (K : ℕ) (m res : ℕ → ℕ)
    (hm_pos : ∀ i < K, 0 < m i)
    (hcop : ∀ i < K, ∀ j < K, i ≠ j → Nat.Coprime (m i) (m j)) :
    ∃ x < ∏ i ∈ Finset.range K, m i, ∀ i < K, x ≡ res i [MOD m i] := by
  induction K with
  | zero =>
    exact ⟨0, by simp, fun _ h => by omega⟩
  | succ k ih =>
    obtain ⟨x₀, hx₀_lt, hx₀_mod⟩ := ih
      (fun i hi => hm_pos i (by omega))
      (fun i hi j hj hij => hcop i (by omega) j (by omega) hij)
    let M_k := ∏ i ∈ Finset.range k, m i
    have hMk_pos : 0 < M_k := Finset.prod_pos (fun i hi =>
      hm_pos i (Nat.lt_succ_of_lt (Finset.mem_range.1 hi)))
    have hmk_pos : 0 < m k := hm_pos k (by omega)
    have hcop_mk : Nat.Coprime M_k (m k) := by
      refine Nat.Coprime.prod_left fun i hi => ?_
      have hik : i < k := Finset.mem_range.1 hi
      exact hcop i (by omega) k (by omega) (by omega)
    let c := Nat.chineseRemainder hcop_mk x₀ (res k)
    let x := c.val % (M_k * m k)
    refine ⟨x, ?_, ?_⟩
    · rw [Finset.prod_range_succ]
      exact Nat.mod_lt c.val (Nat.mul_pos hMk_pos hmk_pos)
    · intro i hi
      have hx_mod_prod : x ≡ c.val [MOD M_k * m k] := Nat.mod_modEq c.val (M_k * m k)
      by_cases hik : i = k
      · subst hik
        exact (hx_mod_prod.of_dvd (dvd_mul_left (m i) M_k)).trans c.property.2
      · have hi_lt : i < k := by omega
        have hdvd1 : m i ∣ M_k := Finset.dvd_prod_of_mem m (Finset.mem_range.2 hi_lt)
        have hdvd2 : m i ∣ M_k * m k := dvd_mul_of_dvd_left hdvd1 (m k)
        exact ((hx_mod_prod.of_dvd hdvd2).trans (c.property.1.of_dvd hdvd1)).trans (hx₀_mod i hi_lt)

private def triIdx (r l : ℕ) : ℕ := r * (r - 1) / 2 + l

private lemma triIdx_lt {s r l : ℕ} (hr1 : 1 ≤ r) (hrs : r ≤ s) (hl : l < r) :
    triIdx r l < s * (s + 1) / 2 := by
  dsimp only [triIdx]
  have heven : 2 ∣ r * (r - 1) := by
    rcases Nat.even_or_odd r with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (k + k - 1), by ring⟩
    · exact ⟨(2 * k + 1) * k, by simp; ring⟩
  have h1 : 2 * (r * (r - 1) / 2 + r) = r * (r + 1) := by
    have hdiv := Nat.mul_div_cancel' heven
    zify [hr1] at hdiv ⊢
    linarith
  have h2 : r * (r - 1) / 2 + r = r * (r + 1) / 2 := by omega
  have h3 : r * (r + 1) ≤ s * (s + 1) := Nat.mul_le_mul hrs (by omega)
  have h4 : r * (r + 1) / 2 ≤ s * (s + 1) / 2 := Nat.div_le_div_right h3
  omega

private lemma triIdx_inj {r₁ l₁ r₂ l₂ : ℕ} (hr₁ : 1 ≤ r₁) (hl₁ : l₁ < r₁)
    (hr₂ : 1 ≤ r₂) (hl₂ : l₂ < r₂) (h : triIdx r₁ l₁ = triIdx r₂ l₂) :
    r₁ = r₂ ∧ l₁ = l₂ := by
  have hstep : ∀ a b la lb, 1 ≤ a → la < a → a < b → triIdx a la < triIdx b lb := by
    intro a b la lb ha hla hab
    have hlt := triIdx_lt ha (show a ≤ b - 1 by omega) hla
    have heq : (b - 1) * (b - 1 + 1) = b * (b - 1) := by
      rw [Nat.sub_add_cancel (by omega), mul_comm]
    rw [heq] at hlt
    dsimp only [triIdx] at hlt ⊢
    omega
  rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
  · exact absurd h (ne_of_lt (hstep r₁ r₂ l₁ l₂ hr₁ hl₁ hlt))
  · dsimp only [triIdx] at h
    exact ⟨rfl, by omega⟩
  · exact absurd h.symm (ne_of_lt (hstep r₂ r₁ l₂ l₁ hr₂ hl₂ hgt))

private lemma triIdx_surj (s : ℕ) :
    ∀ i < s * (s + 1) / 2, ∃ r ∈ Finset.Icc 1 s, ∃ l < r, triIdx r l = i := by
  induction s with
  | zero => intro i hi; simp at hi
  | succ k ih =>
    intro i hi
    have heven : 2 ∣ k * (k + 1) := by
      rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · exact ⟨m * (2 * m + 1), by ring⟩
      · exact ⟨(2 * m + 1) * (m + 1), by ring⟩
    have hsum : (k + 1) * (k + 1 + 1) / 2 = k * (k + 1) / 2 + (k + 1) := by
      have hdiv := Nat.mul_div_cancel' heven
      have : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by ring
      omega
    rw [hsum] at hi
    by_cases hilt : i < k * (k + 1) / 2
    · obtain ⟨r, hr, l, hl, heq⟩ := ih i hilt
      exact ⟨r, Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 hr).1, by have := (Finset.mem_Icc.1 hr).2; omega⟩,
        l, hl, heq⟩
    · refine ⟨k + 1, Finset.mem_Icc.2 ⟨by omega, le_rfl⟩, i - k * (k + 1) / 2, by omega, ?_⟩
      dsimp only [triIdx]
      rw [Nat.add_sub_cancel, mul_comm (k + 1) k]
      omega

private lemma card_divisors_le_two_mul_coprime_lo {m M L : ℕ} (hm : 0 < m)
    (hcop : Nat.Coprime m M) (hL : m < L * L) :
    m.divisors.card ≤ 2 * ((Finset.Icc 1 L).filter (fun d => d ∣ m ∧ Nat.Coprime d M)).card := by
  let D := (Finset.Icc 1 L).filter (fun d => d ∣ m ∧ Nat.Coprime d M)
  have hsub : m.divisors ⊆ D ∪ D.image (fun d => m / d) := by
    intro d hd
    rw [Nat.mem_divisors] at hd
    obtain ⟨hdvd, _⟩ := hd
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdvd hm
    have hd_cop : Nat.Coprime d M := hcop.coprime_dvd_left hdvd
    by_cases hdL : d ≤ L
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hd_pos, hdL⟩, hdvd, hd_cop⟩)
    · refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨m / d, ?_, ?_⟩)
      · have hq_dvd : m / d ∣ m := Nat.div_dvd_of_dvd hdvd
        have hmul : d * (m / d) = m := Nat.mul_div_cancel' hdvd
        have hq_pos : 0 < m / d := Nat.pos_of_dvd_of_pos hq_dvd hm
        have hq_le : m / d ≤ L := by
          by_contra hgt
          push Not at hgt
          have h1 : L * L < d * (m / d) := by
            have : (L + 1) * (L + 1) ≤ d * (m / d) := Nat.mul_le_mul (by omega) (by omega)
            nlinarith
          omega
        exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hq_pos, hq_le⟩, hq_dvd, hcop.coprime_dvd_left hq_dvd⟩
      · exact Nat.div_div_self hdvd hm.ne'
  calc m.divisors.card
      ≤ (D ∪ D.image (fun d => m / d)).card := Finset.card_le_card hsub
    _ ≤ D.card + (D.image (fun d => m / d)).card := Finset.card_union_le _ _
    _ ≤ D.card + D.card := Nat.add_le_add_left Finset.card_image_le _
    _ = 2 * D.card := by ring

private lemma count_j_dvd_linear {M N₀ r d : ℕ} (hd : 0 < d) (hcop : Nat.Coprime d M) :
    ((Finset.Icc 1 M).filter (fun j => d ∣ N₀ + j * M + r)).card ≤ M / d + 1 := by
  let S := (Finset.Icc 1 M).filter (fun j => d ∣ N₀ + j * M + r)
  have hmaps : ∀ j ∈ S, j / d ∈ Finset.range (M / d + 1) := by
    intro j hj
    have hjM : j ≤ M := (Finset.mem_Icc.1 (Finset.mem_filter.1 hj).1).2
    exact Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right hjM))
  have hinj : Set.InjOn (fun j => j / d) S := by
    intro j₁ hj₁ j₂ hj₂ hdiv
    have h1 : d ∣ N₀ + j₁ * M + r := (Finset.mem_filter.1 hj₁).2
    have h2 : d ∣ N₀ + j₂ * M + r := (Finset.mem_filter.1 hj₂).2
    have haux : ∀ a b, a ≤ b → d ∣ N₀ + a * M + r → d ∣ N₀ + b * M + r → a / d = b / d → a = b := by
      intro a b hab ha hb hq
      have hdiff : (N₀ + b * M + r) - (N₀ + a * M + r) = (b - a) * M := by
        have hmul : a * M ≤ b * M := Nat.mul_le_mul_right M hab
        rw [Nat.sub_mul]
        omega
      have hdvd_mul : d ∣ (b - a) * M := by
        rw [← hdiff]
        exact Nat.dvd_sub hb ha
      have hdvd_sub : d ∣ b - a := hcop.dvd_of_dvd_mul_right hdvd_mul
      have hlt_d : b - a < d := by
        have ha_eq := Nat.div_add_mod a d
        have hb_eq := Nat.div_add_mod b d
        have hb_mod := Nat.mod_lt b hd
        rw [hq] at ha_eq
        omega
      have hzero : b - a = 0 := by
        rcases hdvd_sub with ⟨k, hk⟩
        rcases Nat.eq_zero_or_pos k with rfl | hkpos
        · simp at hk; exact hk
        · have : d ≤ d * k := Nat.le_mul_of_pos_right d hkpos
          omega
      omega
    rcases le_total j₁ j₂ with hle | hle
    · exact haux j₁ j₂ hle h1 h2 hdiv
    · exact (haux j₂ j₁ hle h2 h1 hdiv.symm).symm
  calc S.card
      = (S.image (fun j => j / d)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range (M / d + 1)).card := Finset.card_le_card (by
        intro y hy
        rcases Finset.mem_image.1 hy with ⟨j, hj, rfl⟩
        exact hmaps j hj)
    _ = M / d + 1 := Finset.card_range _

private lemma exists_pow_four_lt_two_pow (C : ℕ) :
    ∃ s : ℕ, 2 ≤ s ∧ C * s ^ 4 < 2 ^ s := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = 625 * C + 1 := ⟨625 * C + 1, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : ℕ, s = 5 * m := ⟨5 * m, rfl⟩
  refine ⟨s, by omega, ?_⟩
  have hm_lt : m < 2 ^ m := Nat.lt_two_pow_self
  have hm5_le : m ^ 5 ≤ (2 ^ m) ^ 5 := Nat.pow_le_pow_left hm_lt.le 5
  have hm_pos : 0 < m ^ 4 := Nat.pow_pos (by omega)
  have h1 : C * s ^ 4 = (625 * C) * m ^ 4 := by rw [hs]; ring
  have h2 : (625 * C) * m ^ 4 < m * m ^ 4 := Nat.mul_lt_mul_of_pos_right (by omega) hm_pos
  have h3 : m * m ^ 4 = m ^ 5 := by ring
  have h4 : (2 ^ m) ^ 5 = 2 ^ s := by rw [← pow_mul, hs]; congr 1; ring
  omega

private lemma exists_large_s (b t₀ : ℕ) :
    ∃ s : ℕ, 2 ≤ s ∧
      let K := s * (s + 1) / 2
      let E := t₀ * K * (K + s)
      let R := 4 * E + 20 + b + s + 1
      R ≤ 2 ^ s ∧ 8 * b * (E + 4) < 2 ^ s := by
  obtain ⟨C, hC⟩ : ∃ C : ℕ, C = 16 * b * t₀ + 32 * b + 8 * t₀ + 30 := ⟨_, rfl⟩
  obtain ⟨s, hs2, hpow_gt⟩ := exists_pow_four_lt_two_pow C
  refine ⟨s, hs2, ?_⟩
  dsimp only
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = s * (s + 1) / 2 := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : ℕ, E = t₀ * K * (K + s) := ⟨_, rfl⟩
  rw [← hK, ← hE]
  have hs1 : 1 ≤ s := by omega
  have hK_le : K ≤ s ^ 2 := by
    have h1 : s * (s + 1) ≤ 2 * s ^ 2 := by nlinarith
    have h2 : s * (s + 1) / 2 ≤ (2 * s ^ 2) / 2 := Nat.div_le_div_right h1
    rw [hK]
    simpa using h2
  have hKs_le : K + s ≤ 2 * s ^ 2 := by nlinarith
  have hE_le : E ≤ 2 * t₀ * s ^ 4 := by
    calc E = t₀ * K * (K + s) := hE
      _ ≤ t₀ * s ^ 2 * (2 * s ^ 2) := Nat.mul_le_mul (Nat.mul_le_mul_left t₀ hK_le) hKs_le
      _ = 2 * t₀ * s ^ 4 := by ring
  have hs4_ge : s ≤ s ^ 4 := by
    have : s ^ 1 ≤ s ^ 4 := Nat.pow_le_pow_right hs1 (by omega)
    simpa using this
  have h1_le_s4 : 1 ≤ s ^ 4 := Nat.one_le_pow 4 s hs1
  constructor
  · have hR_le : 4 * E + 20 + b + s + 1 ≤ C * s ^ 4 := by
      have hb_le : b ≤ b * s ^ 4 := Nat.le_mul_of_pos_right b (by omega)
      have hC_ge : 8 * t₀ + b + 22 ≤ C := by omega
      calc 4 * E + 20 + b + s + 1
          ≤ 4 * (2 * t₀ * s ^ 4) + 20 * s ^ 4 + b * s ^ 4 + s ^ 4 + 1 * s ^ 4 := by omega
        _ = (8 * t₀ + b + 22) * s ^ 4 := by ring
        _ ≤ C * s ^ 4 := Nat.mul_le_mul_right (s ^ 4) hC_ge
    omega
  · have hB_le : 8 * b * (E + 4) ≤ C * s ^ 4 := by
      have hC_ge : 16 * b * t₀ + 32 * b ≤ C := by omega
      calc 8 * b * (E + 4)
          ≤ 8 * b * (2 * t₀ * s ^ 4 + 4 * s ^ 4) := Nat.mul_le_mul_left (8 * b) (by omega)
        _ = (16 * b * t₀ + 32 * b) * s ^ 4 := by ring
        _ ≤ C * s ^ 4 := Nat.mul_le_mul_right (s ^ 4) hC_ge
    omega

private lemma far_tail_lt {t₀ b M E R N s : ℕ}
    (ht₀ : 2 ≤ t₀) (hb : 1 ≤ b) (hM_le : M ≤ 2 ^ E) (hNR : N + R + 1 ≤ 3 * M ^ 2)
    (hsR : s ≤ R) (hR_ge : 2 * E + b + 4 ≤ R)
    (htail_sum : Summable (fun k : ℕ =>
      (((N + s + 1 + k).divisors.card : ℕ) : ℝ) / (t₀ : ℝ) ^ (s + 1 + k))) :
    (b : ℝ) * ∑' k : ℕ,
      (((N + s + 1 + (k + (R - s))).divisors.card : ℕ) : ℝ) / (t₀ : ℝ) ^ (s + 1 + (k + (R - s))) <
      1 / 2 := by
  let tailFun : ℕ → ℝ := fun k =>
    (((N + s + 1 + k).divisors.card : ℕ) : ℝ) / (t₀ : ℝ) ^ (s + 1 + k)
  let bound : ℕ → ℝ := fun k =>
    (3 * (M : ℝ) ^ 2) / (2 : ℝ) ^ R * ((1 : ℝ) / 2) ^ (k + 1) +
      (1 : ℝ) / (2 : ℝ) ^ R * ((3 : ℝ) / 4) ^ k
  have hfar_sum : Summable (fun k : ℕ => tailFun (k + (R - s))) :=
    htail_sum.comp_injective (fun a b h => by omega)
  have hb1_sum : Summable (fun k : ℕ =>
      (3 * (M : ℝ) ^ 2) / (2 : ℝ) ^ R * ((1 : ℝ) / 2) ^ (k + 1)) := by
    have hg : Summable (fun k : ℕ => ((1 : ℝ) / 2) ^ k) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    exact (hg.comp_injective (fun a b h => by omega)).mul_left _
  have hb2_sum : Summable (fun k : ℕ => (1 : ℝ) / (2 : ℝ) ^ R * ((3 : ℝ) / 4) ^ k) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hbound_sum : Summable bound := hb1_sum.add hb2_sum
  have hle_pt : ∀ k : ℕ, tailFun (k + (R - s)) ≤ bound k := by
    intro k
    dsimp only [tailFun, bound]
    have hidx1 : s + 1 + (k + (R - s)) = R + 1 + k := by omega
    have hidx2 : N + s + 1 + (k + (R - s)) = N + R + 1 + k := by omega
    rw [hidx1, hidx2]
    have hnum_nat : (N + R + 1 + k).divisors.card ≤ 3 * M ^ 2 + k := by
      have h1 : (N + R + 1 + k).divisors.card ≤ N + R + 1 + k := Nat.card_divisors_le_self _
      omega
    have hnum_R : (((N + R + 1 + k).divisors.card : ℕ) : ℝ) ≤ 3 * (M : ℝ) ^ 2 + (k : ℝ) := by
      exact_mod_cast hnum_nat
    have hden_le : (2 : ℝ) ^ (R + 1 + k) ≤ (t₀ : ℝ) ^ (R + 1 + k) :=
      pow_le_pow_left₀ (by norm_num) (by exact_mod_cast ht₀) _
    have hk_le : (k : ℝ) ≤ 2 * ((3 : ℝ) / 2) ^ k := nat_le_two_mul_three_halves_pow k
    calc (((N + R + 1 + k).divisors.card : ℕ) : ℝ) / (t₀ : ℝ) ^ (R + 1 + k)
        ≤ (3 * (M : ℝ) ^ 2 + (k : ℝ)) / (t₀ : ℝ) ^ (R + 1 + k) :=
          div_le_div_of_nonneg_right hnum_R (by positivity)
      _ ≤ (3 * (M : ℝ) ^ 2 + (k : ℝ)) / (2 : ℝ) ^ (R + 1 + k) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le
      _ = (3 * (M : ℝ) ^ 2) / (2 : ℝ) ^ (R + 1 + k) + (k : ℝ) / (2 : ℝ) ^ (R + 1 + k) :=
          add_div _ _ _
      _ ≤ (3 * (M : ℝ) ^ 2) / (2 : ℝ) ^ (R + 1 + k) +
            (2 * ((3 : ℝ) / 2) ^ k) / (2 : ℝ) ^ (R + 1 + k) := by
          gcongr
      _ = (3 * (M : ℝ) ^ 2) / (2 : ℝ) ^ R * ((1 : ℝ) / 2) ^ (k + 1) +
            (1 : ℝ) / (2 : ℝ) ^ R * ((3 : ℝ) / 4) ^ k := by
          have hpow1 : (2 : ℝ) ^ (R + 1 + k) = (2 : ℝ) ^ R * (2 : ℝ) ^ (k + 1) := by
            rw [← pow_add]; congr 1; omega
          have hpow2 : (2 : ℝ) ^ (R + 1 + k) = (2 : ℝ) ^ R * 2 * (2 : ℝ) ^ k := by
            rw [hpow1, pow_succ']; ring
          congr 1
          · rw [hpow1, one_div_pow]; ring
          · rw [hpow2, show ((3 : ℝ) / 4) ^ k = ((3 : ℝ) / 2) ^ k / (2 : ℝ) ^ k by
              rw [← div_pow]; norm_num]
            field_simp
  have htsum_bound : ∑' k : ℕ, bound k = (3 * (M : ℝ) ^ 2 + 4) / (2 : ℝ) ^ R := by
    change ∑' k : ℕ, ((3 * (M : ℝ) ^ 2) / (2 : ℝ) ^ R * ((1 : ℝ) / 2) ^ (k + 1) +
      (1 : ℝ) / (2 : ℝ) ^ R * ((3 : ℝ) / 4) ^ k) = _
    rw [hb1_sum.tsum_add hb2_sum, tsum_mul_left, tsum_mul_left]
    have hs1 : ∑' k : ℕ, ((1 : ℝ) / 2) ^ (k + 1) = 1 := by
      have h : ∀ k : ℕ, ((1 : ℝ) / 2) ^ (k + 1) = ((1 : ℝ) / 2) * ((1 : ℝ) / 2) ^ k :=
        fun k => pow_succ' _ k
      simp_rw [h]
      rw [tsum_mul_left, tsum_geometric_two]
      norm_num
    have hs2 : ∑' k : ℕ, ((3 : ℝ) / 4) ^ k = 4 := by
      rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num
    rw [hs1, hs2]
    ring
  have hfar_le : ∑' k : ℕ, tailFun (k + (R - s)) ≤ (3 * (M : ℝ) ^ 2 + 4) / (2 : ℝ) ^ R :=
    le_trans (hfar_sum.tsum_le_tsum hle_pt hbound_sum) htsum_bound.le
  have hnum_lt : 2 * b * (3 * M ^ 2 + 4) < 2 ^ R := by
    have hM2 : M ^ 2 ≤ 2 ^ (2 * E) := by
      calc M ^ 2 ≤ (2 ^ E) ^ 2 := Nat.pow_le_pow_left hM_le 2
        _ = 2 ^ (2 * E) := by rw [← pow_mul, mul_comm]
    have h1 : 3 * M ^ 2 + 4 ≤ 2 ^ (2 * E + 3) := by
      have h2E_ge : 1 ≤ 2 ^ (2 * E) := Nat.one_le_pow _ 2 (by omega)
      have : 2 ^ (2 * E + 3) = 8 * 2 ^ (2 * E) := by rw [pow_add]; ring
      omega
    have hb_lt : b < 2 ^ b := Nat.lt_two_pow_self
    have h2 : 2 * b * (3 * M ^ 2 + 4) < 2 * 2 ^ b * 2 ^ (2 * E + 3) := by
      have hpos : 0 < 3 * M ^ 2 + 4 := by omega
      calc 2 * b * (3 * M ^ 2 + 4)
          < 2 * 2 ^ b * (3 * M ^ 2 + 4) := Nat.mul_lt_mul_of_pos_right (by omega) hpos
        _ ≤ 2 * 2 ^ b * 2 ^ (2 * E + 3) := Nat.mul_le_mul_left _ h1
    have h3 : 2 * 2 ^ b * 2 ^ (2 * E + 3) = 2 ^ (2 * E + b + 4) := by
      rw [← pow_succ', ← pow_add]
      congr 1
      omega
    have h4 : 2 ^ (2 * E + b + 4) ≤ 2 ^ R := Nat.pow_le_pow_right (by omega) hR_ge
    omega
  have hnum_ltR : 2 * (b : ℝ) * (3 * (M : ℝ) ^ 2 + 4) < (2 : ℝ) ^ R := by
    exact_mod_cast hnum_lt
  have hb_posR : (0 : ℝ) < (b : ℝ) := by positivity
  calc (b : ℝ) * ∑' k : ℕ, tailFun (k + (R - s))
      ≤ (b : ℝ) * ((3 * (M : ℝ) ^ 2 + 4) / (2 : ℝ) ^ R) :=
        mul_le_mul_of_nonneg_left hfar_le hb_posR.le
    _ < 1 / 2 := by
        rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
        linarith

theorem erdos_1049.variants.geq_2_integer :
     ∀ t : ℤ, t ≥ 2 → Irrational (∑' n : ℕ+, 1 / ((t : ℝ) ^ (n : ℕ) - 1)) := by
  intro t ht
  set t₀ : ℕ := t.toNat with ht₀_def
  have ht₀_ge : 2 ≤ t₀ := by omega
  have ht_cast : (t : ℝ) = (t₀ : ℝ) := by
    have : (t₀ : ℤ) = t := Int.toNat_of_nonneg (by omega)
    exact_mod_cast this.symm
  have ht₀_pos : (0 : ℝ) < (t₀ : ℝ) := by positivity
  have hlambert : ∑' n : ℕ+, 1 / ((t : ℝ) ^ (n : ℕ) - 1) =
      ∑' n : ℕ+, ((n : ℕ).divisors.card : ℝ) / ((t₀ : ℝ) ^ (n : ℕ)) := by
    have h := Erdos1049.lambert_series_eq_num_divisor_sum (t : ℚ)
    simpa [ht_cast] using h
  rw [hlambert]
  rintro ⟨q, hq⟩
  set b : ℕ := q.den
  have hb_pos : 1 ≤ b := q.den_pos
  have hb_posR : (0 : ℝ) < (b : ℝ) := by positivity
  -- Rewrite the `ℕ+` series as an `ℕ` series `f` with `f 0 = 0`
  let f : ℕ → ℝ := fun n => (n.divisors.card : ℝ) / (t₀ : ℝ) ^ n
  have hf_nn : ∀ n : ℕ, 0 ≤ f n := fun n => by dsimp only [f]; positivity
  have hf_le_geom : ∀ n : ℕ, f n ≤ 2 * ((3 : ℝ) / 4) ^ n := by
    intro n
    have htau : (n.divisors.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.card_divisors_le_self n
    have ht2 : (2 : ℝ) ^ n ≤ (t₀ : ℝ) ^ n :=
      pow_le_pow_left₀ (by norm_num) (by exact_mod_cast ht₀_ge) n
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    calc f n = (n.divisors.card : ℝ) / (t₀ : ℝ) ^ n := rfl
      _ ≤ (n : ℝ) / (t₀ : ℝ) ^ n := div_le_div_of_nonneg_right htau (by positivity)
      _ ≤ (n : ℝ) / (2 : ℝ) ^ n := div_le_div_of_nonneg_left (Nat.cast_nonneg n) h2pos ht2
      _ ≤ (2 * ((3 : ℝ) / 2) ^ n) / (2 : ℝ) ^ n :=
          div_le_div_of_nonneg_right (nat_le_two_mul_three_halves_pow n) h2pos.le
      _ = 2 * ((3 : ℝ) / 4) ^ n := by
          rw [mul_div_assoc, ← div_pow]
          norm_num
  have hgeom_sum : Summable (fun n : ℕ => 2 * ((3 : ℝ) / 4) ^ n) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 2
  have hf_sum : Summable f := Summable.of_nonneg_of_le hf_nn hf_le_geom hgeom_sum
  have htsum_eq : ∑' n : ℕ+, ((n : ℕ).divisors.card : ℝ) / ((t₀ : ℝ) ^ (n : ℕ)) = ∑' n : ℕ, f n := by
    let e : ℕ ≃ ℕ+ :=
      { toFun := fun n => ⟨n + 1, Nat.succ_pos n⟩
        invFun := fun n => (n : ℕ) - 1
        left_inv := fun n => Nat.add_sub_cancel n 1
        right_inv := fun n => Subtype.ext (Nat.sub_add_cancel n.pos) }
    rw [← e.tsum_eq]
    have h0 : f 0 = 0 := by simp [f]
    rw [hf_sum.tsum_eq_zero_add, h0, zero_add]
    rfl
  rw [htsum_eq] at hq
  -- Step 1: Choose parameters `s, K, E, R`
  obtain ⟨s, hs2, hR_le_2s, hB_lt_2s⟩ := exists_large_s b t₀
  set K := s * (s + 1) / 2
  set E := t₀ * K * (K + s)
  set R := 4 * E + 20 + b + s + 1
  have hK_pos : 1 ≤ K := by
    have : 2 * 3 ≤ s * (s + 1) := by nlinarith
    omega
  have hR_pos : 1 ≤ R := by omega
  have hs_lt_R : s < R := by omega
  -- Step 2: Construct `K` Bertrand primes `p 0 < ... < p (K - 1)` above `R`
  obtain ⟨p, hp_prime, hp_gt, hp_le, hp_mono⟩ := exists_bertrand_primes R hR_pos K
  have hp_inj : ∀ i < K, ∀ j < K, p i = p j → i = j := by
    intro i hi j hj heq
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact absurd heq (ne_of_lt (hp_mono i j hlt hj))
    · rfl
    · exact absurd heq.symm (ne_of_lt (hp_mono j i hgt hi))
  set M := ∏ i ∈ Finset.range K, (p i) ^ t₀
  have hM_gt_R : R < M := by
    have h0K : 0 ∈ Finset.range K := Finset.mem_range.2 (by omega)
    have hp0_gt : R < p 0 := hp_gt 0 (by omega)
    have hp0_pow : p 0 ≤ (p 0) ^ t₀ := Nat.le_self_pow (by omega) (p 0)
    have hdvd : (p 0) ^ t₀ ∣ M := Finset.dvd_prod_of_mem (fun i => (p i) ^ t₀) h0K
    have hM_pos : 0 < M := Finset.prod_pos (fun i hi =>
      pow_pos (hp_prime i (Finset.mem_range.1 hi)).pos t₀)
    have hle : (p 0) ^ t₀ ≤ M := Nat.le_of_dvd hM_pos hdvd
    omega
  have hM_pos : 1 ≤ M := by omega
  have hM_le_2E : M ≤ 2 ^ E := by
    have hterm : ∀ i ∈ Finset.range K, (p i) ^ t₀ ≤ 2 ^ (t₀ * (K + s)) := by
      intro i hi
      have hiK : i < K := Finset.mem_range.1 hi
      have hpi : p i ≤ 2 ^ (K + s) := by
        calc p i ≤ 2 ^ (i + 1) * R := hp_le i hiK
          _ ≤ 2 ^ K * 2 ^ s := Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by omega)) hR_le_2s
          _ = 2 ^ (K + s) := (pow_add 2 K s).symm
      calc (p i) ^ t₀ ≤ (2 ^ (K + s)) ^ t₀ := Nat.pow_le_pow_left hpi t₀
        _ = 2 ^ (t₀ * (K + s)) := by rw [← pow_mul, mul_comm]
    calc M = ∏ i ∈ Finset.range K, (p i) ^ t₀ := rfl
      _ ≤ ∏ _i ∈ Finset.range K, 2 ^ (t₀ * (K + s)) := Finset.prod_le_prod' hterm
      _ = (2 ^ (t₀ * (K + s))) ^ K := by rw [Finset.prod_const, Finset.card_range]
      _ = 2 ^ E := by rw [← pow_mul]; congr 1; dsimp only [E]; ring
  -- Step 3: Build CRT residue `N₀ < M`
  let row : ℕ → ℕ := fun i =>
    if h : i < K then Classical.choose (triIdx_surj s i h) else 0
  have hrow_spec : ∀ i (hi : i < K), row i ∈ Finset.Icc 1 s ∧ ∃ l < row i, triIdx (row i) l = i := by
    intro i hi
    dsimp only [row]
    rw [dif_pos hi]
    exact Classical.choose_spec (triIdx_surj s i hi)
  have hrow_triIdx : ∀ r ∈ Finset.Icc 1 s, ∀ l < r, row (triIdx r l) = r := by
    intro r hr l hl
    have hr1 : 1 ≤ r := (Finset.mem_Icc.1 hr).1
    have hrs : r ≤ s := (Finset.mem_Icc.1 hr).2
    have hiK : triIdx r l < K := triIdx_lt hr1 hrs hl
    obtain ⟨hr', l', hl', heq⟩ := hrow_spec (triIdx r l) hiK
    exact (triIdx_inj (Finset.mem_Icc.1 hr').1 hl' hr1 hl heq).1
  let res : ℕ → ℕ := fun i => (p i) ^ (t₀ - 1) + (p i) ^ t₀ - row i
  obtain ⟨N₀, hN₀_lt, hN₀_mod⟩ := exists_crt_range K (fun i => (p i) ^ t₀) res
    (fun i hi => pow_pos (hp_prime i hi).pos t₀)
    (fun i hi j hj hij => by
      apply Nat.Coprime.pow
      exact (Nat.coprime_primes (hp_prime i hi) (hp_prime j hj)).2
        (fun heq => hij (hp_inj i hi j hj heq)))
  have hN₀_add_mod : ∀ i < K, N₀ + row i ≡ (p i) ^ (t₀ - 1) [MOD (p i) ^ t₀] := by
    intro i hi
    have hrow_le : row i ≤ s := (Finset.mem_Icc.1 (hrow_spec i hi).1).2
    have hpi_gt : R < p i := hp_gt i hi
    have hpi_pow : p i ≤ (p i) ^ t₀ := Nat.le_self_pow (by omega) (p i)
    have hrow_lt : row i < (p i) ^ t₀ := by omega
    have h1 : N₀ + row i ≡ res i + row i [MOD (p i) ^ t₀] := (hN₀_mod i hi).add_right (row i)
    have h2 : res i + row i = (p i) ^ (t₀ - 1) + (p i) ^ t₀ := by
      dsimp only [res]
      omega
    rw [h2] at h1
    exact h1.trans (by
      rw [Nat.ModEq]
      simp)
  -- Step 4: For every `j ∈ Icc 1 M` and `s < r ≤ R`, `N₀ + j * M + r` is coprime to `M`
  have hcop_mid : ∀ j ∈ Finset.Icc 1 M, ∀ r, s < r → r ≤ R → Nat.Coprime (N₀ + j * M + r) M := by
    intro j _ r hsr hrR
    refine Nat.Coprime.prod_right fun i hi => ?_
    have hiK : i < K := Finset.mem_range.1 hi
    refine Nat.Coprime.pow_right t₀ ?_
    rw [Nat.coprime_comm, (hp_prime i hiK).coprime_iff_not_dvd]
    intro hdvd_r
    have hr'_mem : row i ∈ Finset.Icc 1 s := (hrow_spec i hiK).1
    have hr'_ge : 1 ≤ row i := (Finset.mem_Icc.1 hr'_mem).1
    have hr'_le : row i ≤ s := (Finset.mem_Icc.1 hr'_mem).2
    have hpi_dvd_M : p i ∣ M :=
      dvd_trans (dvd_pow_self (p i) (by omega))
        (Finset.dvd_prod_of_mem (fun k => (p k) ^ t₀) hi)
    have hpi_dvd_pow : p i ∣ (p i) ^ (t₀ - 1) := dvd_pow_self (p i) (by omega)
    have hpi_dvd_pow' : p i ∣ (p i) ^ t₀ := dvd_pow_self (p i) (by omega)
    have hmod_pi : N₀ + row i ≡ 0 [MOD p i] := by
      have h1 := (hN₀_add_mod i hiK).of_dvd hpi_dvd_pow'
      exact h1.trans (Nat.modEq_zero_iff_dvd.2 hpi_dvd_pow)
    have hpi_dvd_N₀r' : p i ∣ N₀ + row i := Nat.modEq_zero_iff_dvd.1 hmod_pi
    have hpi_dvd_Nr' : p i ∣ N₀ + j * M + row i := by
      have : N₀ + j * M + row i = (N₀ + row i) + j * M := by ring
      rw [this]
      exact dvd_add hpi_dvd_N₀r' (dvd_mul_of_dvd_right hpi_dvd_M j)
    have hdiff : (N₀ + j * M + r) - (N₀ + j * M + row i) = r - row i := by omega
    have hpi_dvd_diff : p i ∣ r - row i := by
      rw [← hdiff]
      exact Nat.dvd_sub hdvd_r hpi_dvd_Nr'
    have hle_diff : p i ≤ r - row i := Nat.le_of_dvd (by omega) hpi_dvd_diff
    have hpi_gt : R < p i := hp_gt i hiK
    omega
  -- Step 5: Average middle sum over `j ∈ Icc 1 M` and pick a good `j`
  let L : ℕ := 2 * M
  have hL_le : L ≤ 2 ^ (E + 1) := by
    dsimp only [L]
    rw [pow_succ']
    omega
  have havg_r : ∀ r, s < r → r ≤ R →
      ∑ j ∈ Finset.Icc 1 M, (((N₀ + j * M + r).divisors.card : ℕ) : ℝ) ≤
        2 * ((E : ℝ) + 4) * (M : ℝ) := by
    intro r hsr hrR
    have hterm_le : ∀ j ∈ Finset.Icc 1 M,
        (N₀ + j * M + r).divisors.card ≤
          2 * ((Finset.Icc 1 L).filter (fun d => d ∣ N₀ + j * M + r ∧ Nat.Coprime d M)).card := by
      intro j hj
      have hj1 : 1 ≤ j := (Finset.mem_Icc.1 hj).1
      have hjM : j ≤ M := (Finset.mem_Icc.1 hj).2
      have hpos : 0 < N₀ + j * M + r := by omega
      have hlt_L2 : N₀ + j * M + r < L * L := by
        dsimp only [L]
        have hN₀_ltM : N₀ < M := hN₀_lt
        have h1 : j * M ≤ M * M := Nat.mul_le_mul_right M hjM
        have h2 : N₀ + j * M + r < M + M * M + M := by omega
        nlinarith only [hM_pos, h2]
      exact card_divisors_le_two_mul_coprime_lo hpos (hcop_mid j hj r hsr hrR) hlt_L2
    have hsum_nat :
        ∑ j ∈ Finset.Icc 1 M, (N₀ + j * M + r).divisors.card ≤
          2 * ∑ d ∈ (Finset.Icc 1 L).filter (fun d => Nat.Coprime d M), (M / d + 1) := by
      calc ∑ j ∈ Finset.Icc 1 M, (N₀ + j * M + r).divisors.card
          ≤ ∑ j ∈ Finset.Icc 1 M,
              2 * ((Finset.Icc 1 L).filter (fun d => d ∣ N₀ + j * M + r ∧ Nat.Coprime d M)).card :=
            Finset.sum_le_sum hterm_le
        _ = 2 * ∑ j ∈ Finset.Icc 1 M,
              ((Finset.Icc 1 L).filter (fun d => d ∣ N₀ + j * M + r ∧ Nat.Coprime d M)).card :=
            (Finset.mul_sum _ _ _).symm
        _ = 2 * ∑ j ∈ Finset.Icc 1 M,
              ∑ d ∈ (Finset.Icc 1 L).filter (fun d => Nat.Coprime d M),
                if d ∣ N₀ + j * M + r then 1 else 0 := by
            congr 1
            apply Finset.sum_congr rfl
            intro j _
            rw [Finset.card_filter, Finset.sum_filter]
            apply Finset.sum_congr rfl
            intro d _
            by_cases hc : Nat.Coprime d M <;> by_cases hd : d ∣ N₀ + j * M + r <;> simp [hc, hd]
        _ = 2 * ∑ d ∈ (Finset.Icc 1 L).filter (fun d => Nat.Coprime d M),
              ∑ j ∈ Finset.Icc 1 M, if d ∣ N₀ + j * M + r then 1 else 0 := by
            rw [Finset.sum_comm]
        _ = 2 * ∑ d ∈ (Finset.Icc 1 L).filter (fun d => Nat.Coprime d M),
              ((Finset.Icc 1 M).filter (fun j => d ∣ N₀ + j * M + r)).card := by
            congr 1
            apply Finset.sum_congr rfl
            intro d _
            rw [Finset.card_filter]
        _ ≤ 2 * ∑ d ∈ (Finset.Icc 1 L).filter (fun d => Nat.Coprime d M), (M / d + 1) := by
            apply Nat.mul_le_mul_left
            apply Finset.sum_le_sum
            intro d hd
            have hd1 : 1 ≤ d := (Finset.mem_Icc.1 (Finset.mem_filter.1 hd).1).1
            have hcop_d : Nat.Coprime d M := (Finset.mem_filter.1 hd).2
            exact count_j_dvd_linear (by omega) hcop_d
    have hsum_nat2 :
        ∑ d ∈ (Finset.Icc 1 L).filter (fun d => Nat.Coprime d M), (M / d + 1) ≤
          ∑ d ∈ Finset.Icc 1 L, (M / d + 1) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
    have hsum_R :
        (∑ j ∈ Finset.Icc 1 M, (((N₀ + j * M + r).divisors.card : ℕ) : ℝ)) ≤
          2 * ∑ d ∈ Finset.Icc 1 L, (((M / d + 1 : ℕ) : ℝ)) := by
      exact_mod_cast le_trans hsum_nat (Nat.mul_le_mul_left 2 hsum_nat2)
    have hdiv_le : ∑ d ∈ Finset.Icc 1 L, (((M / d + 1 : ℕ) : ℝ)) ≤
        (M : ℝ) * (∑ d ∈ Finset.Icc 1 L, (1 : ℝ) / (d : ℝ)) + (L : ℝ) := by
      have hstep : ∑ d ∈ Finset.Icc 1 L, (((M / d + 1 : ℕ) : ℝ)) ≤
          ∑ d ∈ Finset.Icc 1 L, ((M : ℝ) * ((1 : ℝ) / (d : ℝ)) + 1) := by
        apply Finset.sum_le_sum
        intro d hd
        have hd1 : 1 ≤ d := (Finset.mem_Icc.1 hd).1
        have hdpos : (0 : ℝ) < (d : ℝ) := by positivity
        push_cast
        have hq : ((M / d : ℕ) : ℝ) ≤ (M : ℝ) / (d : ℝ) := by
          rw [le_div_iff₀ hdpos]
          exact_mod_cast Nat.div_mul_le_self M d
        rw [mul_one_div]
        linarith
      calc ∑ d ∈ Finset.Icc 1 L, (((M / d + 1 : ℕ) : ℝ))
          ≤ ∑ d ∈ Finset.Icc 1 L, ((M : ℝ) * ((1 : ℝ) / (d : ℝ)) + 1) := hstep
        _ = (∑ d ∈ Finset.Icc 1 L, (M : ℝ) * ((1 : ℝ) / (d : ℝ))) +
              ∑ _d ∈ Finset.Icc 1 L, (1 : ℝ) := Finset.sum_add_distrib
        _ = (M : ℝ) * (∑ d ∈ Finset.Icc 1 L, (1 : ℝ) / (d : ℝ)) + (L : ℝ) := by
            rw [← Finset.mul_sum, Finset.sum_const, Nat.card_Icc]
            simp
    have hharm_L : ∑ d ∈ Finset.Icc 1 L, (1 : ℝ) / (d : ℝ) ≤ (E : ℝ) + 2 := by
      have hsub : Finset.Icc (1 : ℕ) L ⊆ Finset.Icc (1 : ℕ) (2 ^ (E + 1)) :=
        Finset.Icc_subset_Icc_right hL_le
      calc ∑ d ∈ Finset.Icc (1 : ℕ) L, (1 : ℝ) / (d : ℝ)
          ≤ ∑ d ∈ Finset.Icc (1 : ℕ) (2 ^ (E + 1)), (1 : ℝ) / (d : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        _ ≤ ((E + 1 : ℕ) : ℝ) + 1 := harmonic_pow_two_le (E + 1)
        _ = (E : ℝ) + 2 := by push_cast; ring
    have hL_cast : (L : ℝ) = 2 * (M : ℝ) := by dsimp only [L]; push_cast; ring
    have hM_nn : (0 : ℝ) ≤ (M : ℝ) := by positivity
    calc ∑ j ∈ Finset.Icc 1 M, (((N₀ + j * M + r).divisors.card : ℕ) : ℝ)
        ≤ 2 * ∑ d ∈ Finset.Icc 1 L, (((M / d + 1 : ℕ) : ℝ)) := hsum_R
      _ ≤ 2 * ((M : ℝ) * (∑ d ∈ Finset.Icc 1 L, (1 : ℝ) / (d : ℝ)) + (L : ℝ)) := by linarith
      _ ≤ 2 * ((M : ℝ) * ((E : ℝ) + 2) + 2 * (M : ℝ)) := by
          rw [hL_cast]
          nlinarith
      _ = 2 * ((E : ℝ) + 4) * (M : ℝ) := by ring
  let midSum : ℕ → ℝ := fun j =>
    ∑ k ∈ Finset.range (R - s),
      (((N₀ + j * M + (s + 1 + k)).divisors.card : ℕ) : ℝ) / (t₀ : ℝ) ^ (s + 1 + k)
  have hsum_mid : ∑ j ∈ Finset.Icc 1 M, midSum j <
      ∑ _j ∈ Finset.Icc 1 M, (1 : ℝ) / (4 * (b : ℝ)) := by
    have h1 : ∑ j ∈ Finset.Icc 1 M, midSum j ≤
        2 * ((E : ℝ) + 4) * (M : ℝ) *
          ∑ k ∈ Finset.range (R - s), (1 : ℝ) / (t₀ : ℝ) ^ (s + 1 + k) := by
      calc ∑ j ∈ Finset.Icc 1 M, midSum j
          = ∑ k ∈ Finset.range (R - s),
              ∑ j ∈ Finset.Icc 1 M,
                (((N₀ + j * M + (s + 1 + k)).divisors.card : ℕ) : ℝ) / (t₀ : ℝ) ^ (s + 1 + k) :=
            Finset.sum_comm
        _ = ∑ k ∈ Finset.range (R - s),
              (∑ j ∈ Finset.Icc 1 M, (((N₀ + j * M + (s + 1 + k)).divisors.card : ℕ) : ℝ)) /
                (t₀ : ℝ) ^ (s + 1 + k) := by
            apply Finset.sum_congr rfl
            intro k _
            rw [Finset.sum_div]
        _ ≤ ∑ k ∈ Finset.range (R - s),
              (2 * ((E : ℝ) + 4) * (M : ℝ)) / (t₀ : ℝ) ^ (s + 1 + k) := by
            apply Finset.sum_le_sum
            intro k hk
            have hk_lt : k < R - s := Finset.mem_range.1 hk
            exact div_le_div_of_nonneg_right (havg_r (s + 1 + k) (by omega) (by omega)) (by positivity)
        _ = 2 * ((E : ℝ) + 4) * (M : ℝ) *
              ∑ k ∈ Finset.range (R - s), (1 : ℝ) / (t₀ : ℝ) ^ (s + 1 + k) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro k _
            rw [mul_one_div]
    have h2 : ∑ k ∈ Finset.range (R - s), (1 : ℝ) / (t₀ : ℝ) ^ (s + 1 + k) ≤
        (1 : ℝ) / (2 : ℝ) ^ s := by
      calc ∑ k ∈ Finset.range (R - s), (1 : ℝ) / (t₀ : ℝ) ^ (s + 1 + k)
          ≤ ∑ k ∈ Finset.range (R - s), (1 : ℝ) / (2 : ℝ) ^ (s + 1 + k) := by
            apply Finset.sum_le_sum
            intro k _
            apply one_div_le_one_div_of_le (by positivity)
            exact pow_le_pow_left₀ (by norm_num) (by exact_mod_cast ht₀_ge) _
        _ = ((1 : ℝ) / 2) ^ (s + 1) * ∑ k ∈ Finset.range (R - s), ((1 : ℝ) / 2) ^ k := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro k _
            rw [← pow_add, one_div_pow]
        _ ≤ ((1 : ℝ) / 2) ^ (s + 1) * 2 :=
            mul_le_mul_of_nonneg_left (sum_geom_half_le_two (R - s)) (by positivity)
        _ = (1 : ℝ) / (2 : ℝ) ^ s := by
            rw [pow_succ, one_div_pow]
            ring
    have h3 : 2 * ((E : ℝ) + 4) / (2 : ℝ) ^ s < 1 / (4 * (b : ℝ)) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have hB_R : (8 * b * (E + 4) : ℝ) < (2 ^ s : ℝ) := by exact_mod_cast hB_lt_2s
      push_cast at hB_R
      linarith
    have hM_posR : (0 : ℝ) < (M : ℝ) := by positivity
    have hrhs : ∑ _j ∈ Finset.Icc 1 M, (1 : ℝ) / (4 * (b : ℝ)) =
        (M : ℝ) * (1 / (4 * (b : ℝ))) := by
      rw [Finset.sum_const, Nat.card_Icc]
      simp [nsmul_eq_mul]
    rw [hrhs]
    calc ∑ j ∈ Finset.Icc 1 M, midSum j
        ≤ 2 * ((E : ℝ) + 4) * (M : ℝ) *
            ∑ k ∈ Finset.range (R - s), (1 : ℝ) / (t₀ : ℝ) ^ (s + 1 + k) := h1
      _ ≤ 2 * ((E : ℝ) + 4) * (M : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ s) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (M : ℝ) * (2 * ((E : ℝ) + 4) / (2 : ℝ) ^ s) := by ring
      _ < (M : ℝ) * (1 / (4 * (b : ℝ))) := mul_lt_mul_of_pos_left h3 hM_posR
  have hex_j : ∃ j ∈ Finset.Icc 1 M, midSum j < 1 / (4 * (b : ℝ)) := by
    by_contra hall
    push Not at hall
    linarith [Finset.sum_le_sum hall]
  obtain ⟨j, hj_mem, hmid_lt⟩ := hex_j
  have hj1 : 1 ≤ j := (Finset.mem_Icc.1 hj_mem).1
  have hjM : j ≤ M := (Finset.mem_Icc.1 hj_mem).2
  set N := N₀ + j * M
  -- Step 6: Divisibility `t₀ ^ r ∣ τ (N + r)` for `1 ≤ r ≤ s`
  have hdvd_tau : ∀ r ∈ Finset.Icc 1 s, t₀ ^ r ∣ (N + r).divisors.card := by
    intro r hr
    have hr1 : 1 ≤ r := (Finset.mem_Icc.1 hr).1
    have hrs : r ≤ s := (Finset.mem_Icc.1 hr).2
    have hNr_ne : N + r ≠ 0 := by omega
    let S_r : Finset ℕ := (Finset.range r).image (fun l => p (triIdx r l))
    have hSr_card : S_r.card = r := by
      rw [Finset.card_image_of_injOn]
      · exact Finset.card_range r
      · intro l₁ hl₁ l₂ hl₂ heq
        have hl₁' : l₁ < r := Finset.mem_range.1 hl₁
        have hl₂' : l₂ < r := Finset.mem_range.1 hl₂
        have hidx := hp_inj (triIdx r l₁) (triIdx_lt hr1 hrs hl₁')
          (triIdx r l₂) (triIdx_lt hr1 hrs hl₂') heq
        exact (triIdx_inj hr1 hl₁' hr1 hl₂' hidx).2
    have hSr_fact : ∀ q ∈ S_r, q ∈ (N + r).primeFactors ∧ (N + r).factorization q = t₀ - 1 := by
      intro q hq
      rcases Finset.mem_image.1 hq with ⟨l, hl, rfl⟩
      have hl' : l < r := Finset.mem_range.1 hl
      set i := triIdx r l
      have hiK : i < K := triIdx_lt hr1 hrs hl'
      have hqp : Nat.Prime (p i) := hp_prime i hiK
      have hrow_i : row i = r := hrow_triIdx r hr l hl'
      have hpi_pow_dvd_M : (p i) ^ t₀ ∣ M :=
        Finset.dvd_prod_of_mem (fun k => (p k) ^ t₀) (Finset.mem_range.2 hiK)
      have hmod_Nr : N + r ≡ (p i) ^ (t₀ - 1) [MOD (p i) ^ t₀] := by
        have h1 : N + r = (N₀ + row i) + j * M := by rw [hrow_i]; dsimp only [N]; ring
        rw [h1]
        have h2 : j * M ≡ 0 [MOD (p i) ^ t₀] :=
          Nat.modEq_zero_iff_dvd.2 (dvd_mul_of_dvd_right hpi_pow_dvd_M j)
        simpa using (hN₀_add_mod i hiK).add h2
      have hpow_le_dvd : (p i) ^ (t₀ - 1) ∣ N + r := by
        have hd1 : (p i) ^ (t₀ - 1) ∣ (p i) ^ t₀ := Nat.pow_dvd_pow (p i) (by omega)
        exact Nat.modEq_zero_iff_dvd.1 ((hmod_Nr.of_dvd hd1).trans (Nat.modEq_zero_iff_dvd.2 dvd_rfl))
      have hpow_not_dvd : ¬ (p i) ^ t₀ ∣ N + r := by
        intro hdvd_full
        have h0 : (p i) ^ (t₀ - 1) ≡ 0 [MOD (p i) ^ t₀] :=
          hmod_Nr.symm.trans (Nat.modEq_zero_iff_dvd.2 hdvd_full)
        have hdvd_bad : (p i) ^ t₀ ∣ (p i) ^ (t₀ - 1) := Nat.modEq_zero_iff_dvd.1 h0
        have hle_bad : (p i) ^ t₀ ≤ (p i) ^ (t₀ - 1) :=
          Nat.le_of_dvd (pow_pos hqp.pos _) hdvd_bad
        have hlt_pow : (p i) ^ (t₀ - 1) < (p i) ^ t₀ :=
          Nat.pow_lt_pow_right hqp.one_lt (by omega)
        omega
      have hle_fact : t₀ - 1 ≤ (N + r).factorization (p i) :=
        (hqp.pow_dvd_iff_le_factorization hNr_ne).1 hpow_le_dvd
      have hlt_fact : ¬ t₀ ≤ (N + r).factorization (p i) := by
        intro hge
        exact hpow_not_dvd ((hqp.pow_dvd_iff_le_factorization hNr_ne).2 hge)
      have hfact_eq : (N + r).factorization (p i) = t₀ - 1 := by omega
      have hpi_dvd : p i ∣ N + r := dvd_trans (dvd_pow_self (p i) (by omega)) hpow_le_dvd
      exact ⟨Nat.mem_primeFactors.2 ⟨hqp, hpi_dvd, hNr_ne⟩, hfact_eq⟩
    rw [Nat.card_divisors hNr_ne]
    have hsub : S_r ⊆ (N + r).primeFactors := fun q hq => (hSr_fact q hq).1
    have hprod_eq : ∏ q ∈ S_r, ((N + r).factorization q + 1) = t₀ ^ r := by
      calc ∏ q ∈ S_r, ((N + r).factorization q + 1)
          = ∏ _q ∈ S_r, t₀ := by
            apply Finset.prod_congr rfl
            intro q hq
            have := (hSr_fact q hq).2
            omega
        _ = t₀ ^ S_r.card := Finset.prod_const t₀
        _ = t₀ ^ r := by rw [hSr_card]
    rw [← hprod_eq]
    exact Finset.prod_dvd_prod_of_subset S_r (N + r).primeFactors _ hsub
  -- Step 7: Split `b * t₀^N * ∑' n, f n` into integer part + tail `T`
  let tailFun : ℕ → ℝ := fun k =>
    (((N + s + 1 + k).divisors.card : ℕ) : ℝ) / (t₀ : ℝ) ^ (s + 1 + k)
  have htail_eq : ∀ k : ℕ, (t₀ : ℝ) ^ N * f (k + (N + s + 1)) = tailFun k := by
    intro k
    dsimp only [f, tailFun]
    have hidx : k + (N + s + 1) = N + s + 1 + k := by omega
    have hpow : (t₀ : ℝ) ^ (N + s + 1 + k) = (t₀ : ℝ) ^ N * (t₀ : ℝ) ^ (s + 1 + k) := by
      rw [← pow_add]; congr 1; omega
    have hne : (t₀ : ℝ) ^ N ≠ 0 := by positivity
    rw [hidx, hpow, mul_div_assoc', mul_div_mul_left _ _ hne]
  have htail_sum : Summable tailFun := by
    have h1 : Summable (fun k : ℕ => f (k + (N + s + 1))) :=
      hf_sum.comp_injective (fun a b h => by omega)
    exact (h1.mul_left ((t₀ : ℝ) ^ N)).congr htail_eq
  -- Integer parts
  have hpart1 : ∃ M₁ : ℕ, ∑ i ∈ Finset.range (N + 1), (t₀ : ℝ) ^ N * f i = (M₁ : ℝ) := by
    apply exists_nat_eq_sum
    intro i hi
    have hiN : i ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    refine ⟨i.divisors.card * t₀ ^ (N - i), ?_⟩
    dsimp only [f]
    have hpow : (t₀ : ℝ) ^ N = (t₀ : ℝ) ^ i * (t₀ : ℝ) ^ (N - i) := by
      rw [← pow_add, Nat.add_sub_cancel' hiN]
    have hne : (t₀ : ℝ) ^ i ≠ 0 := by positivity
    rw [hpow, mul_comm ((t₀ : ℝ) ^ i), mul_assoc, mul_div_assoc', mul_comm ((t₀ : ℝ) ^ i),
      mul_div_cancel_right₀ _ hne, Nat.cast_mul, Nat.cast_pow, mul_comm]
  have hpart2 : ∃ M₂ : ℕ, ∑ r ∈ Finset.range s, (t₀ : ℝ) ^ N * f (N + 1 + r) = (M₂ : ℝ) := by
    apply exists_nat_eq_sum
    intro r hr
    have hrs : r < s := Finset.mem_range.1 hr
    obtain ⟨c, hc⟩ := hdvd_tau (r + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
    refine ⟨c, ?_⟩
    dsimp only [f]
    have hidx : N + 1 + r = N + (r + 1) := by omega
    have hpow : (t₀ : ℝ) ^ (N + (r + 1)) = (t₀ : ℝ) ^ N * (t₀ : ℝ) ^ (r + 1) := pow_add _ _ _
    have hne : (t₀ : ℝ) ^ N * (t₀ : ℝ) ^ (r + 1) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ ht₀_pos.ne') (pow_ne_zero _ ht₀_pos.ne')
    rw [hidx, hc, hpow, Nat.cast_mul, Nat.cast_pow, mul_div_assoc',
      ← mul_assoc, mul_comm ((t₀ : ℝ) ^ N * (t₀ : ℝ) ^ (r + 1)), mul_div_cancel_right₀ _ hne]
  obtain ⟨M₁, hM₁⟩ := hpart1
  obtain ⟨M₂, hM₂⟩ := hpart2
  let T : ℝ := (b : ℝ) * ∑' k : ℕ, tailFun k
  have hT_int : ∃ z : ℤ, T = (z : ℝ) := by
    have hsplit : (∑ i ∈ Finset.range (N + s + 1), f i) +
        (∑' k : ℕ, f (k + (N + s + 1))) = (q : ℝ) := by
      rw [sum_add_tsum_nat_add_real hf_sum (N + s + 1), hq]
    have hsplit2 : ∑ i ∈ Finset.range (N + s + 1), f i =
        (∑ i ∈ Finset.range (N + 1), f i) + ∑ r ∈ Finset.range s, f (N + 1 + r) := by
      have hidx : N + s + 1 = (N + 1) + s := by omega
      rw [hidx, Finset.sum_range_add]
    have hmul : (b : ℝ) * ((t₀ : ℝ) ^ N * (q : ℝ)) =
        (b : ℝ) * (M₁ : ℝ) + (b : ℝ) * (M₂ : ℝ) + T := by
      have htsum_mul : (t₀ : ℝ) ^ N * ∑' k : ℕ, f (k + (N + s + 1)) = ∑' k : ℕ, tailFun k := by
        rw [← tsum_mul_left]
        exact tsum_congr htail_eq
      calc (b : ℝ) * ((t₀ : ℝ) ^ N * (q : ℝ))
          = (b : ℝ) * ((t₀ : ℝ) ^ N * ((∑ i ∈ Finset.range (N + 1), f i) +
              (∑ r ∈ Finset.range s, f (N + 1 + r)) + ∑' k : ℕ, f (k + (N + s + 1)))) := by
            rw [← hsplit, hsplit2]
        _ = (b : ℝ) * (∑ i ∈ Finset.range (N + 1), (t₀ : ℝ) ^ N * f i) +
              (b : ℝ) * (∑ r ∈ Finset.range s, (t₀ : ℝ) ^ N * f (N + 1 + r)) +
              (b : ℝ) * ((t₀ : ℝ) ^ N * ∑' k : ℕ, f (k + (N + s + 1))) := by
            rw [← Finset.mul_sum, ← Finset.mul_sum]
            ring
        _ = (b : ℝ) * (M₁ : ℝ) + (b : ℝ) * (M₂ : ℝ) + T := by
            rw [hM₁, hM₂, htsum_mul]
    have hbq : (b : ℝ) * (q : ℝ) = (q.num : ℝ) := by
      rw [Rat.cast_def]
      have hbne : (b : ℝ) ≠ 0 := by positivity
      dsimp only [b]
      field_simp [hbne]
    refine ⟨q.num * (t₀ : ℤ) ^ N - (b : ℤ) * (M₁ : ℤ) - (b : ℤ) * (M₂ : ℤ), ?_⟩
    push_cast
    have hlhs : (b : ℝ) * ((t₀ : ℝ) ^ N * (q : ℝ)) = (q.num : ℝ) * (t₀ : ℝ) ^ N := by
      calc (b : ℝ) * ((t₀ : ℝ) ^ N * (q : ℝ))
          = ((b : ℝ) * (q : ℝ)) * (t₀ : ℝ) ^ N := by ring
        _ = (q.num : ℝ) * (t₀ : ℝ) ^ N := by rw [hbq]
    linarith
  -- Step 8: `0 < T`
  have hT_pos : 0 < T := by
    dsimp only [T]
    apply mul_pos hb_posR
    rw [htail_sum.tsum_eq_zero_add]
    have h0_pos : 0 < tailFun 0 := by
      dsimp only [tailFun]
      have hd : 0 < (N + s + 1 + 0).divisors.card :=
        Finset.card_pos.2 ⟨1, Nat.one_mem_divisors.2 (by omega)⟩
      exact div_pos (by exact_mod_cast hd) (pow_pos ht₀_pos _)
    have hrest_nn : 0 ≤ ∑' k : ℕ, tailFun (k + 1) :=
      tsum_nonneg (fun k => div_nonneg (Nat.cast_nonneg _) (pow_nonneg ht₀_pos.le _))
    exact add_pos_of_pos_of_nonneg h0_pos hrest_nn
  -- Step 9: Split `tailFun` at `R - s` and prove `T < 1`
  have htail_split : (∑ k ∈ Finset.range (R - s), tailFun k) +
      (∑' k : ℕ, tailFun (k + (R - s))) = ∑' k : ℕ, tailFun k :=
    sum_add_tsum_nat_add_real htail_sum (R - s)
  have hmid_eq : ∑ k ∈ Finset.range (R - s), tailFun k = midSum j := by
    apply Finset.sum_congr rfl
    intro k _
    dsimp only [tailFun, midSum]
    have harg : N + s + 1 + k = N₀ + j * M + (s + 1 + k) := by dsimp only [N]; omega
    rw [harg]
  have hNR_le : N + R + 1 ≤ 3 * M ^ 2 := by
    have hN₀_ltM : N₀ < M := hN₀_lt
    have h1 : j * M ≤ M * M := Nat.mul_le_mul_right M hjM
    have h2 : N + R + 1 < M + M * M + M + 1 := by dsimp only [N]; omega
    have hM2 : 2 ≤ M := by omega
    have h3 : 2 * M + 1 ≤ 2 * M ^ 2 := by nlinarith only [hM2]
    nlinarith only [h2, h3]
  have hfar_lt : (b : ℝ) * ∑' k : ℕ, tailFun (k + (R - s)) < 1 / 2 :=
    far_tail_lt ht₀_ge hb_pos hM_le_2E hNR_le hs_lt_R.le (by dsimp only [R]; omega) htail_sum
  have hmid_lt' : (b : ℝ) * midSum j < 1 / 4 := by
    have := mul_lt_mul_of_pos_left hmid_lt hb_posR
    have hbne : (b : ℝ) ≠ 0 := hb_posR.ne'
    have heq : (b : ℝ) * (1 / (4 * (b : ℝ))) = 1 / 4 := by
      rw [mul_one_div, mul_comm 4, div_mul_eq_div_div, div_self hbne]
    linarith only [this, heq]
  have hT_lt : T < 1 := by
    dsimp only [T]
    rw [← htail_split, hmid_eq, mul_add]
    linarith only [hmid_lt', hfar_lt]
  obtain ⟨z, hz⟩ := hT_int
  rw [hz] at hT_pos hT_lt
  have hz1 : (0 : ℤ) < z := by exact_mod_cast hT_pos
  have hz2 : z < (1 : ℤ) := by exact_mod_cast hT_lt
  omega

end OpenProofs.Erdos1049
