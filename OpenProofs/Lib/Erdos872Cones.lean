import Mathlib

/-!
# Canonical Descending-Prime Cones for Erdős Problem #872

Given `n, K : ℕ`, an integer `r ∈ [2, n / K]` is a *canonical root* (`IsCanonicalRoot n K r`) if
its prime factors written in non-increasing order `p₀ ≥ p₁ ≥ ... ≥ p_{t-1}` satisfy:
1. `n < r * p_{t-1}`, and
2. `(p₀ * ... * p_j) * p_j ≤ n` for every proper prefix `j + 1 < t`.

Main results:
- `lcm_gt_of_mem_canonicalRoots`: distinct canonical roots `r₁, r₂` satisfy `n < Nat.lcm r₁ r₂`.
- `cone_incomparable`: cones `r₁ · {1..n/r₁}` and `r₂ · {1..n/r₂}` have no divisibility edges
  between them and are pairwise disjoint.
- `div_le_sqrt_of_mem_canonicalRoots`: every canonical root satisfies `n / r ≤ Nat.sqrt n`.
- `exists_canonicalRoot_dvd`: any integer `x ∈ [2, n]` with a descending-prime prefix `l₁`
  with `l₁.prod ≤ n / K` and `n < l₁.prod * l₁[l₁.length - 1]` is divisible by a canonical root.
-/

namespace OpenProofs.Lib.Erdos872Cones

open Finset

/-- Prime factors of `r` in non-increasing order. -/
def descPrimes (r : ℕ) : List ℕ :=
  r.primeFactorsList.reverse

lemma descPrimes_prod {r : ℕ} (hr : r ≠ 0) : (descPrimes r).prod = r := by
  simp [descPrimes, List.prod_reverse, Nat.prod_primeFactorsList hr]

lemma descPrimes_prime {r p : ℕ} (hp : p ∈ descPrimes r) : p.Prime :=
  Nat.prime_of_mem_primeFactorsList (List.mem_reverse.mp hp)

lemma descPrimes_pairwise (r : ℕ) : (descPrimes r).Pairwise (· ≥ ·) := by
  exact List.pairwise_reverse.mpr (Nat.primeFactorsList_sorted r).pairwise

lemma descPrimes_ne_nil {r : ℕ} (hr : 2 ≤ r) : descPrimes r ≠ [] := by
  intro h
  have hp := descPrimes_prod (by omega : r ≠ 0)
  rw [h, List.prod_nil] at hp
  omega

lemma factorization_list_prod_primes (l : List ℕ) (hl : ∀ p ∈ l, p.Prime) (q : ℕ) :
    l.prod.factorization q = l.count q := by
  exact Nat.primeFactorsList_count_eq.symm.trans
    ((Nat.primeFactorsList_unique rfl hl).symm.count_eq q)

lemma descPrimes_eq_of_prod {l : List ℕ} (hp : ∀ p ∈ l, p.Prime)
    (hs : l.Pairwise (· ≥ ·)) : descPrimes l.prod = l := by
  apply List.Perm.eq_of_pairwise' (descPrimes_pairwise _) hs
  exact (List.reverse_perm _).trans (Nat.primeFactorsList_unique rfl hp).symm

/-- Predicate defining canonical roots `r ∈ [2, n / K]`. -/
def IsCanonicalRoot (n K r : ℕ) : Prop :=
  2 ≤ r ∧ r ≤ n / K ∧
    let l := descPrimes r
    ∃ hlen : 0 < l.length,
      n < r * l[l.length - 1]'(by omega) ∧
      ∀ j (hj : j + 1 < l.length),
        (l.take (j + 1)).prod * l[j]'(by omega) ≤ n

/-- Finite set of canonical roots in `[2, n / K]`. -/
noncomputable def canonicalRoots (n K : ℕ) : Finset ℕ :=
  open scoped Classical in
  (Finset.Icc 2 (n / K)).filter (IsCanonicalRoot n K)

lemma mem_canonicalRoots {n K r : ℕ} :
    r ∈ canonicalRoots n K ↔ IsCanonicalRoot n K r := by
  classical
  simp only [canonicalRoots, Finset.mem_filter, Finset.mem_Icc, and_iff_right_iff_imp]
  exact fun h => ⟨h.1, h.2.1⟩

private lemma exists_first_diff :
    ∀ {l₁ l₂ : List ℕ},
      l₁ ≠ l₂ → ¬ (l₁ <+: l₂) → ¬ (l₂ <+: l₁) →
      ∃ i, ∃ h₁ : i < l₁.length, ∃ h₂ : i < l₂.length,
        l₁.take i = l₂.take i ∧ l₁[i]'h₁ ≠ l₂[i]'h₂
  | [], _, _, hpre, _ => absurd (List.nil_prefix) hpre
  | _, [], _, _, hpre => absurd (List.nil_prefix) hpre
  | a :: t₁, b :: t₂, hne, hpre₁, hpre₂ => by
    by_cases hab : a = b
    · subst hab
      have htne : t₁ ≠ t₂ := fun h => hne (by simp [h])
      have hp1 : ¬ (t₁ <+: t₂) := fun h => hpre₁ (List.cons_prefix_cons.mpr ⟨rfl, h⟩)
      have hp2 : ¬ (t₂ <+: t₁) := fun h => hpre₂ (List.cons_prefix_cons.mpr ⟨rfl, h⟩)
      obtain ⟨i, hi1, hi2, htake, hdiff⟩ := exists_first_diff htne hp1 hp2
      exact ⟨i + 1, Nat.succ_lt_succ hi1, Nat.succ_lt_succ hi2,
        by simp [htake], by simpa using hdiff⟩
    · exact ⟨0, Nat.zero_lt_succ _, Nat.zero_lt_succ _, by simp, by simpa using hab⟩

private lemma count_zero_of_lt_pairwise {l : List ℕ} {p : ℕ} (h : ∀ q ∈ l, q < p) :
    l.count p = 0 :=
  List.count_eq_zero.mpr (fun hp => Nat.lt_irrefl p (h p hp))

private lemma lcm_gt_aux {n K r₁ r₂ : ℕ}
    (h₁ : IsCanonicalRoot n K r₁) (h₂ : IsCanonicalRoot n K r₂)
    {i : ℕ} (hi₁ : i < (descPrimes r₁).length) (hi₂ : i < (descPrimes r₂).length)
    (htake : (descPrimes r₁).take i = (descPrimes r₂).take i)
    (hlt : (descPrimes r₂)[i]'hi₂ < (descPrimes r₁)[i]'hi₁) :
    n < Nat.lcm r₁ r₂ := by
  have hr1 := h₁.1
  have hr2 := h₂.1
  set p := (descPrimes r₁)[i]'hi₁
  have hp_prime : p.Prime := descPrimes_prime (List.getElem_mem hi₁)
  have hr₁0 : r₁ ≠ 0 := by omega
  have hr₂0 : r₂ ≠ 0 := by omega
  have hlcm0 : Nat.lcm r₁ r₂ ≠ 0 := Nat.lcm_ne_zero hr₁0 hr₂0
  have hcount₂ : (descPrimes r₂).count p = ((descPrimes r₂).take i).count p := by
    have hsplit : (descPrimes r₂) = (descPrimes r₂).take i ++ (descPrimes r₂).drop i := (List.take_append_drop i (descPrimes r₂)).symm
    conv_lhs => rw [hsplit]
    rw [List.count_append]
    have hdrop0 : ((descPrimes r₂).drop i).count p = 0 := by
      apply count_zero_of_lt_pairwise
      intro q hq
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hq
      rw [List.getElem_drop]
      have hge : (descPrimes r₂)[i + k]'(by rw [List.length_drop] at hk; omega) ≤ (descPrimes r₂)[i]'hi₂ := by
        by_cases hk0 : k = 0
        · subst hk0; simp
        · have hpw := List.pairwise_iff_getElem.mp (descPrimes_pairwise r₂)
          exact hpw i (i + k) hi₂ (by rw [List.length_drop] at hk; omega) (by omega)
      exact lt_of_le_of_lt hge hlt
    omega
  have hcount₁ : ((descPrimes r₁).take i).count p + 1 ≤ (descPrimes r₁).count p := by
    have hsplit : (descPrimes r₁) = (descPrimes r₁).take i ++ (p :: (descPrimes r₁).drop (i + 1)) := by
      have := (List.take_append_drop i (descPrimes r₁)).symm
      rw [List.drop_eq_getElem_cons hi₁] at this
      exact this
    conv_rhs => rw [hsplit]
    rw [List.count_append, List.count_cons_self]
    omega
  have hfac₁ : r₁.factorization p = (descPrimes r₁).count p := by
    have := factorization_list_prod_primes (descPrimes r₁) (fun q hq => descPrimes_prime hq) p
    rwa [descPrimes_prod hr₁0] at this
  have hfac₂ : r₂.factorization p = (descPrimes r₂).count p := by
    have := factorization_list_prod_primes (descPrimes r₂) (fun q hq => descPrimes_prime hq) p
    rwa [descPrimes_prod hr₂0] at this
  have hfac_lt : r₂.factorization p + 1 ≤ r₁.factorization p := by
    rw [hfac₁, hfac₂, hcount₂, ← htake]; exact hcount₁
  have hdvd : p * r₂ ∣ Nat.lcm r₁ r₂ := by
    rw [← Nat.factorization_le_iff_dvd (mul_ne_zero hp_prime.ne_zero hr₂0) hlcm0]
    intro q
    rw [Nat.factorization_mul hp_prime.ne_zero hr₂0, Finsupp.add_apply,
      hp_prime.factorization, Finsupp.single_apply]
    have hle₁ := (Nat.factorization_le_iff_dvd hr₁0 hlcm0).mpr (Nat.dvd_lcm_left r₁ r₂) q
    have hle₂ := (Nat.factorization_le_iff_dvd hr₂0 hlcm0).mpr (Nat.dvd_lcm_right r₁ r₂) q
    by_cases hqp : p = q
    · subst hqp; simp only [ite_true]; omega
    · simp only [hqp, ite_false, zero_add]; exact hle₂
  have hlast_le : (descPrimes r₂)[(descPrimes r₂).length - 1]'(by omega) ≤ (descPrimes r₂)[i]'hi₂ := by
    by_cases hlast : i = (descPrimes r₂).length - 1
    · subst hlast; exact le_rfl
    · exact (List.pairwise_iff_getElem.mp (descPrimes_pairwise r₂))
        i ((descPrimes r₂).length - 1) hi₂ (by omega) (by omega)
  obtain ⟨_, hgt₂, _⟩ := h₂.2.2
  have hmul_lt : r₂ * (descPrimes r₂)[(descPrimes r₂).length - 1]'(by omega) < p * r₂ := by
    have : (descPrimes r₂)[(descPrimes r₂).length - 1]'(by omega) < p := lt_of_le_of_lt hlast_le hlt
    calc r₂ * (descPrimes r₂)[(descPrimes r₂).length - 1]'(by omega) < r₂ * p := Nat.mul_lt_mul_of_pos_left this (by omega)
      _ = p * r₂ := mul_comm _ _
  exact lt_of_lt_of_le (lt_trans hgt₂ hmul_lt) (Nat.le_of_dvd (Nat.pos_of_ne_zero hlcm0) hdvd)

/-- Distinct canonical roots have `lcm > n`. -/
lemma lcm_gt_of_mem_canonicalRoots {n K r₁ r₂ : ℕ}
    (h₁ : r₁ ∈ canonicalRoots n K) (h₂ : r₂ ∈ canonicalRoots n K) (hne : r₁ ≠ r₂) :
    n < Nat.lcm r₁ r₂ := by
  have hc₁ := mem_canonicalRoots.mp h₁
  have hc₂ := mem_canonicalRoots.mp h₂
  have hr1 := hc₁.1
  have hr2 := hc₂.1
  have hlne : (descPrimes r₁) ≠ (descPrimes r₂) := by
    intro heq
    have hp₁ := descPrimes_prod (by omega : r₁ ≠ 0)
    have hp₂ := descPrimes_prod (by omega : r₂ ≠ 0)
    exact hne (hp₁.symm.trans (by rw [show descPrimes r₁ = descPrimes r₂ from heq, hp₂]))
  have hnot_pre₁ : ¬ ((descPrimes r₁) <+: (descPrimes r₂)) := by
    intro hpre
    have hlt_len : (descPrimes r₁).length < (descPrimes r₂).length := by
      rcases lt_or_eq_of_le hpre.length_le with h | h
      · exact h
      · exact absurd (List.IsPrefix.eq_of_length hpre h) hlne
    obtain ⟨hlen₁, hgt₁, _⟩ := hc₁.2.2
    obtain ⟨_, _, hle₂⟩ := hc₂.2.2
    have htake : (descPrimes r₂).take (descPrimes r₁).length = (descPrimes r₁) := by
      obtain ⟨t, ht⟩ := hpre
      rw [← ht, List.take_left]
    have hidx : (descPrimes r₂)[(descPrimes r₁).length - 1]'(by omega) = (descPrimes r₁)[(descPrimes r₁).length - 1]'(by omega) := by
      obtain ⟨t, ht⟩ := hpre
      simp [← ht, List.getElem_append_left (by omega : (descPrimes r₁).length - 1 < (descPrimes r₁).length)]
    have hbound := hle₂ ((descPrimes r₁).length - 1) (by omega)
    simp only [show (descPrimes r₁).length - 1 + 1 = (descPrimes r₁).length by omega, htake, hidx,
      descPrimes_prod (by omega : r₁ ≠ 0)] at hbound
    omega
  have hnot_pre₂ : ¬ ((descPrimes r₂) <+: (descPrimes r₁)) := by
    intro hpre
    have hlt_len : (descPrimes r₂).length < (descPrimes r₁).length := by
      rcases lt_or_eq_of_le hpre.length_le with h | h
      · exact h
      · exact absurd (List.IsPrefix.eq_of_length hpre h).symm hlne
    obtain ⟨hlen₂, hgt₂, _⟩ := hc₂.2.2
    obtain ⟨_, _, hle₁⟩ := hc₁.2.2
    have htake : (descPrimes r₁).take (descPrimes r₂).length = (descPrimes r₂) := by
      obtain ⟨t, ht⟩ := hpre
      rw [← ht, List.take_left]
    have hidx : (descPrimes r₁)[(descPrimes r₂).length - 1]'(by omega) = (descPrimes r₂)[(descPrimes r₂).length - 1]'(by omega) := by
      obtain ⟨t, ht⟩ := hpre
      simp [← ht, List.getElem_append_left (by omega : (descPrimes r₂).length - 1 < (descPrimes r₂).length)]
    have hbound := hle₁ ((descPrimes r₂).length - 1) (by omega)
    simp only [show (descPrimes r₂).length - 1 + 1 = (descPrimes r₂).length by omega, htake, hidx,
      descPrimes_prod (by omega : r₂ ≠ 0)] at hbound
    omega
  obtain ⟨i, hi₁, hi₂, htake, hdiff⟩ := exists_first_diff hlne hnot_pre₁ hnot_pre₂
  rcases lt_or_gt_of_ne hdiff with hlt | hgt
  · rw [Nat.lcm_comm]
    exact lcm_gt_aux hc₂ hc₁ hi₂ hi₁ htake.symm hlt
  · exact lcm_gt_aux hc₁ hc₂ hi₁ hi₂ htake hgt

lemma div_le_sqrt_of_mem_canonicalRoots {n K r : ℕ} (hr : r ∈ canonicalRoots n K) :
    n / r ≤ Nat.sqrt n := by
  have hc := mem_canonicalRoots.mp hr
  have hr2 := hc.1
  obtain ⟨hlen, hgt, _⟩ := hc.2.2
  have hp_dvd : (descPrimes r)[(descPrimes r).length - 1]'(by omega) ∣ r := by
    have hmem := List.getElem_mem (by omega : (descPrimes r).length - 1 < (descPrimes r).length)
    have hd := List.dvd_prod hmem
    rwa [descPrimes_prod (by omega : r ≠ 0)] at hd
  have hp_le : (descPrimes r)[(descPrimes r).length - 1]'(by omega) ≤ r :=
    Nat.le_of_dvd (by omega) hp_dvd
  have hr2 : n < r * r := lt_of_lt_of_le hgt (Nat.mul_le_mul_left r hp_le)
  have hq_lt : n / r < r := (Nat.div_lt_iff_lt_mul (by omega)).mpr hr2
  rw [Nat.le_sqrt]
  exact le_trans (Nat.mul_le_mul_left (n / r) (le_of_lt hq_lt)) (Nat.div_mul_le_self n r)

lemma K_le_div_of_mem_canonicalRoots {n K r : ℕ} (_hK : 0 < K) (hr : r ∈ canonicalRoots n K) :
    K ≤ n / r := by
  have hc := mem_canonicalRoots.mp hr
  have hr2 := hc.1
  have h1 : r * K ≤ n := by
    calc r * K ≤ (n / K) * K := Nat.mul_le_mul_right K hc.2.1
      _ ≤ n := Nat.div_mul_le_self n K
  exact (Nat.le_div_iff_mul_le (by omega : 0 < r)).mpr (by rw [mul_comm]; exact h1)

/-- The cone `r · {1, ..., n / r}` of multiples of `r` up to `n`. -/
def cone (n r : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (n / r)).image (fun m => r * m)

lemma mem_cone_iff {n r x : ℕ} (hr : 0 < r) :
    x ∈ cone n r ↔ r ∣ x ∧ 1 ≤ x ∧ x ≤ n := by
  simp only [cone, Finset.mem_image, Finset.mem_Icc]
  constructor
  · rintro ⟨m, ⟨hm1, hmq⟩, rfl⟩
    refine ⟨dvd_mul_right r m, by nlinarith, ?_⟩
    exact le_trans (Nat.mul_le_mul_left r hmq) (Nat.mul_div_le n r)
  · rintro ⟨⟨m, rfl⟩, hx1, hxn⟩
    refine ⟨m, ⟨?_, ?_⟩, rfl⟩
    · by_contra hm0; push Not at hm0; interval_cases m; simp at hx1
    · exact (Nat.le_div_iff_mul_le hr).mpr (by rw [mul_comm]; exact hxn)

lemma cone_subset_Icc {n r : ℕ} (hr : 2 ≤ r) : cone n r ⊆ Finset.Icc 2 n := by
  intro x hx
  obtain ⟨⟨m, rfl⟩, hx1, hxn⟩ := (mem_cone_iff (by omega)).mp hx
  have hm1 : 1 ≤ m := by
    by_contra hm0; push Not at hm0; interval_cases m; simp at hx1
  exact Finset.mem_Icc.mpr ⟨by nlinarith, hxn⟩

lemma mem_cone_self {n K r : ℕ} (hK : 1 ≤ K) (hr : r ∈ canonicalRoots n K) :
    r ∈ cone n r := by
  have hc := mem_canonicalRoots.mp hr
  have hq : 1 ≤ n / r := le_trans hK (K_le_div_of_mem_canonicalRoots (by omega) hr)
  exact Finset.mem_image.mpr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hq⟩, by simp⟩

lemma cone_card {n r : ℕ} (hr : 0 < r) : (cone n r).card = n / r := by
  rw [cone, Finset.card_image_of_injective _ (mul_right_injective₀ (by omega : r ≠ 0)),
    Nat.card_Icc, Nat.add_sub_cancel]

/-- Distinct canonical cones have no divisibility relations between them. -/
lemma cone_incomparable {n K r₁ r₂ a b : ℕ}
    (h₁ : r₁ ∈ canonicalRoots n K) (h₂ : r₂ ∈ canonicalRoots n K) (hne : r₁ ≠ r₂)
    (ha : a ∈ cone n r₁) (hb : b ∈ cone n r₂) : ¬ (a ∣ b) := by
  intro hdvd
  have hc₁ := mem_canonicalRoots.mp h₁
  have hc₂ := mem_canonicalRoots.mp h₂
  have hr1 := hc₁.1
  have hr2 := hc₂.1
  obtain ⟨hr₁a, _, _⟩ := (mem_cone_iff (by omega)).mp ha
  obtain ⟨hr₂b, hb1, hbn⟩ := (mem_cone_iff (by omega)).mp hb
  have hlcm_dvd : Nat.lcm r₁ r₂ ∣ b := Nat.lcm_dvd (dvd_trans hr₁a hdvd) hr₂b
  have hlcm_le : Nat.lcm r₁ r₂ ≤ b := Nat.le_of_dvd (by omega) hlcm_dvd
  have hgt := lcm_gt_of_mem_canonicalRoots h₁ h₂ hne
  omega

lemma cone_disjoint {n K r₁ r₂ : ℕ}
    (h₁ : r₁ ∈ canonicalRoots n K) (h₂ : r₂ ∈ canonicalRoots n K) (hne : r₁ ≠ r₂) :
    Disjoint (cone n r₁) (cone n r₂) :=
  Finset.disjoint_left.mpr fun _ ha hb => cone_incomparable h₁ h₂ hne ha hb dvd_rfl

lemma sum_div_canonicalRoots_le {n K : ℕ} :
    ∑ r ∈ canonicalRoots n K, (n / r) ≤ n := by
  have hdisj : ((canonicalRoots n K : Set ℕ).PairwiseDisjoint (cone n)) := fun r₁ h₁ r₂ h₂ hne =>
    cone_disjoint h₁ h₂ hne
  have hcard : ((canonicalRoots n K).biUnion (cone n)).card =
      ∑ r ∈ canonicalRoots n K, (n / r) := by
    rw [Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hc := mem_canonicalRoots.mp hr
    exact cone_card (by have := hc.1; omega)
  have hsub : (canonicalRoots n K).biUnion (cone n) ⊆ Finset.Icc 2 n := by
    intro x hx
    obtain ⟨r, hr, hxr⟩ := Finset.mem_biUnion.mp hx
    exact cone_subset_Icc (mem_canonicalRoots.mp hr).1 hxr
  calc ∑ r ∈ canonicalRoots n K, (n / r)
      = ((canonicalRoots n K).biUnion (cone n)).card := hcard.symm
    _ ≤ (Finset.Icc 2 n).card := Finset.card_le_card hsub
    _ ≤ n := by rw [Nat.card_Icc]; omega

lemma card_canonicalRoots_mul_K_le {n K : ℕ} (hK : 0 < K) :
    (canonicalRoots n K).card * K ≤ n := by
  calc (canonicalRoots n K).card * K
      = ∑ _r ∈ canonicalRoots n K, K := by simp
    _ ≤ ∑ r ∈ canonicalRoots n K, (n / r) :=
        Finset.sum_le_sum fun r hr => K_le_div_of_mem_canonicalRoots hK hr
    _ ≤ n := sum_div_canonicalRoots_le

/-- If `x ∈ [2, n]` has a descending-prime prefix `l₁` of `descPrimes x` with
`l₁.prod ≤ n / K` and `n < l₁.prod * l₁[l₁.length - 1]`, then some canonical root divides `x`. -/
lemma exists_canonicalRoot_dvd {n K x m : ℕ} (hx : 2 ≤ x)
    (hm : m < (descPrimes x).length)
    (hprod : ((descPrimes x).take (m + 1)).prod ≤ n / K)
    (hgt : n < ((descPrimes x).take (m + 1)).prod * (descPrimes x)[m]'hm) :
    ∃ r ∈ canonicalRoots n K, r ∣ x := by
  classical
  set l := descPrimes x
  have hex : ∃ j, ∃ hj : j < l.length, n < (l.take (j + 1)).prod * l[j]'hj := ⟨m, hm, hgt⟩
  set t := Nat.find hex
  obtain ⟨ht_lt, ht_gt⟩ := Nat.find_spec hex
  have ht_le_m : t ≤ m := Nat.find_min' hex ⟨hm, hgt⟩
  set l₀ := l.take (t + 1)
  have hl₀_len : l₀.length = t + 1 := by simp [l₀]; omega
  have hl₀_prime : ∀ p ∈ l₀, p.Prime := fun p hp =>
    descPrimes_prime (List.mem_of_mem_take hp)
  have hl₀_pw : l₀.Pairwise (· ≥ ·) := (descPrimes_pairwise x).sublist (List.take_sublist _ _)
  set r := l₀.prod
  have hr_desc : descPrimes r = l₀ := descPrimes_eq_of_prod hl₀_prime hl₀_pw
  have hr_ge2 : 2 ≤ r := by
    have h0 : 0 < l₀.length := by omega
    have hp0 : l₀[0]'h0 ∈ l₀ := List.getElem_mem h0
    have hprime0 : (l₀[0]'h0).Prime := hl₀_prime _ hp0
    have hne0 : r ≠ 0 := by
      intro hzero
      exact (hl₀_prime 0 (List.prod_eq_zero_iff.mp hzero)).ne_zero rfl
    exact le_trans hprime0.two_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hne0) (List.dvd_prod hp0))
  have hr_dvd_m : r ∣ (l.take (m + 1)).prod := by
    have hsub : l₀ <+: l.take (m + 1) := by
      have : l₀ = (l.take (m + 1)).take (t + 1) := by
        simp [l₀, List.take_take, Nat.min_eq_left (Nat.succ_le_succ ht_le_m)]
      rw [this]
      exact List.take_prefix _ _
    obtain ⟨u, hu⟩ := hsub
    rw [← hu, List.prod_append]
    exact dvd_mul_right _ _
  have hm_prod_pos : 0 < (l.take (m + 1)).prod := by
    apply Nat.pos_of_ne_zero
    intro hzero
    exact (descPrimes_prime (List.mem_of_mem_take (List.prod_eq_zero_iff.mp hzero))).ne_zero rfl
  have hr_le : r ≤ n / K := le_trans (Nat.le_of_dvd hm_prod_pos hr_dvd_m) hprod
  have hr_dvd_x : r ∣ x := by
    obtain ⟨u, hu⟩ := List.take_prefix (t + 1) l
    have hxp := descPrimes_prod (by omega : x ≠ 0)
    rw [← hxp, show descPrimes x = l from rfl, ← hu, List.prod_append]
    exact dvd_mul_right _ _
  refine ⟨r, mem_canonicalRoots.mpr ⟨hr_ge2, hr_le, ?_⟩, hr_dvd_x⟩
  refine ⟨by rw [hr_desc, hl₀_len]; omega, ?_, ?_⟩
  · have hlast : (descPrimes r)[(descPrimes r).length - 1]'(by rw [hr_desc, hl₀_len]; omega) =
        l[t]'ht_lt := by
      simp only [hr_desc, hl₀_len, Nat.add_sub_cancel]
      exact List.getElem_take
    rw [hlast]
    exact ht_gt
  · intro j hj
    have hj_lt_t : j < t := by rw [hr_desc, hl₀_len] at hj; omega
    have hnot := Nat.find_min hex hj_lt_t
    push Not at hnot
    have hbound := hnot (by omega)
    have htake_eq : (descPrimes r).take (j + 1) = l.take (j + 1) := by
      simp [hr_desc, l₀, List.take_take, Nat.min_eq_left (by omega : j + 1 ≤ t + 1)]
    have hget_eq : (descPrimes r)[j]'(by omega) = l[j]'(by omega) := by
      simp [hr_desc, l₀, List.getElem_take]
    rw [htake_eq, hget_eq]
    exact hbound

end OpenProofs.Lib.Erdos872Cones
