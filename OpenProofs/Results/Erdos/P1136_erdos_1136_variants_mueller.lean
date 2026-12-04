import FormalConjectures.ErdosProblems.«1136»
import OpenProofs.Results.Erdos.P1136_erdos_1136_variants_multiples_of_three

/-!
# `Erdos1136.erdos_1136.variants.mueller`

Upstream: `Erdos1136.erdos_1136.variants.mueller` (category research solved), `FormalConjectures/ErdosProblems/1136.lean` line 70.
Proof idea: Elements of `muellerSet` have the form `2 ^ i * (4 * u + 3)`. For `a = 2 ^ i * (4 * u + 3)`
and `b = 2 ^ j * (4 * v + 3)` with `i ≤ j`, factoring out `2 ^ (i + 1)` (when `i = j`) or `2 ^ i`
(when `i < j`) leaves an odd factor `≥ 3`, so `a + b` cannot be a power of `2`. For density `1 / 2`,
the residue classes `x ≡ r₀ * 2 ^ i [MOD 2 ^ (i + 2)]` (`r₀ ∈ {1, 3}`) are pairwise disjoint and
yield `|T ∩ [0, N)| ≥ N * (1 / 2 - 2 ^ (-(K + 1))) - K` for every `K`. Applying this to both
`muellerSet` (`r₀ = 3`) and the disjoint complementary set (`r₀ = 1`) yields
`|partialDensity N - 1 / 2| ≤ 1 / 2 ^ (K + 1) + K / N → 0`.
-/

open Erdos1136 Finset Filter
open scoped Topology

namespace OpenProofs.Erdos1136

private lemma erdos1136_mod_decomp {x i r₀ : ℕ} (hr₀ : r₀ < 4)
    (h : x ≡ r₀ * 2 ^ i [MOD 2 ^ (i + 2)]) :
    ∃ u : ℕ, x = 2 ^ i * (4 * u + r₀) := by
  have hpow : 2 ^ (i + 2) = 2 ^ i * 4 := by rw [pow_add]; ring
  have hlt : r₀ * 2 ^ i < 2 ^ (i + 2) := by
    rw [hpow]
    have hpos : 0 < 2 ^ i := by positivity
    nlinarith
  have hmod : x % 2 ^ (i + 2) = r₀ * 2 ^ i := Eq.trans h (Nat.mod_eq_of_lt hlt)
  refine ⟨x / 2 ^ (i + 2), ?_⟩
  have hdm := Nat.div_add_mod x (2 ^ (i + 2))
  rw [hmod] at hdm
  calc x = 2 ^ (i + 2) * (x / 2 ^ (i + 2)) + r₀ * 2 ^ i := hdm.symm
    _ = (2 ^ i * 4) * (x / 2 ^ (i + 2)) + r₀ * 2 ^ i := by rw [hpow]
    _ = 2 ^ i * (4 * (x / 2 ^ (i + 2)) + r₀) := by ring

private lemma erdos1136_pow_two_mul_odd_ne {s m k : ℕ} (hm_ge : 2 ≤ m) (hm_odd : m % 2 = 1) :
    2 ^ s * m ≠ 2 ^ k := by
  intro heq
  by_cases hks : k ≤ s
  · have h1 : 2 ^ k ≤ 2 ^ s := Nat.pow_le_pow_right (by omega) hks
    have h2 : 2 ^ s * 2 ≤ 2 ^ s * m := Nat.mul_le_mul_left _ hm_ge
    have hpos : 0 < 2 ^ s := by positivity
    omega
  · have hmul : 2 ^ s * m = 2 ^ s * 2 ^ (k - s) := by
      rw [← pow_add, show s + (k - s) = k by omega]
      exact heq
    have hm_eq : m = 2 ^ (k - s) := Nat.eq_of_mul_eq_mul_left (by positivity) hmul
    obtain ⟨t, ht⟩ : 2 ∣ 2 ^ (k - s) := dvd_pow_self 2 (by omega)
    omega

private lemma erdos1136_pow_odd_eq_imp {i j p q : ℕ} (hp : p % 2 = 1) (hq : q % 2 = 1)
    (heq : 2 ^ i * p = 2 ^ j * q) : i = j ∧ p = q := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · exfalso
    have hmul : 2 ^ i * p = 2 ^ i * (2 ^ (j - i) * q) := by
      rw [← mul_assoc, ← pow_add, show i + (j - i) = j by omega]; exact heq
    have hp_eq : p = 2 ^ (j - i) * q := Nat.eq_of_mul_eq_mul_left (by positivity) hmul
    obtain ⟨t, ht⟩ : 2 ∣ 2 ^ (j - i) := dvd_pow_self 2 (by omega)
    rw [ht, mul_assoc] at hp_eq
    omega
  · exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (by positivity) heq⟩
  · exfalso
    have hmul : 2 ^ j * (2 ^ (i - j) * p) = 2 ^ j * q := by
      rw [← mul_assoc, ← pow_add, show j + (i - j) = i by omega]; exact heq
    have hq_eq : 2 ^ (i - j) * p = q := Nat.eq_of_mul_eq_mul_left (by positivity) hmul
    obtain ⟨t, ht⟩ : 2 ∣ 2 ^ (i - j) := dvd_pow_self 2 (by omega)
    rw [ht, mul_assoc] at hq_eq
    omega

private lemma erdos1136_geom_sum (K : ℕ) :
    ∑ i ∈ Finset.range K, (1 : ℝ) / (2 : ℝ) ^ (i + 2) = 1 / 2 - 1 / (2 : ℝ) ^ (K + 1) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih]
    have hpos : (2 : ℝ) ^ (K + 1) ≠ 0 := by positivity
    rw [show K + 1 + 1 = (K + 1) + 1 by omega, pow_succ]
    field_simp
    ring

private lemma erdos1136_class_union_lower (r₀ : ℕ) (hr₀_lt : r₀ < 4) (hr₀_odd : r₀ % 2 = 1)
    (K N : ℕ) :
    let T : Set ℕ := {x | ∃ i : ℕ, x ≡ r₀ * 2 ^ i [MOD 2 ^ (i + 2)]}
    open scoped Classical in
    (N : ℝ) * (1 / 2 - 1 / (2 : ℝ) ^ (K + 1)) - (K : ℝ) ≤
      (((Finset.range N).filter (fun x => x ∈ T)).card : ℝ) := by
  classical
  intro T
  let Ci : ℕ → Finset ℕ := fun i =>
    (Finset.range N).filter (fun x => x ≡ r₀ * 2 ^ i [MOD 2 ^ (i + 2)])
  have hdisj : Set.PairwiseDisjoint (Finset.range K : Set ℕ) Ci := by
    intro i _ j _ hij
    change Disjoint (Ci i) (Ci j)
    rw [Finset.disjoint_left]
    intro x hxi hxj
    obtain ⟨u, hu⟩ := erdos1136_mod_decomp hr₀_lt (Finset.mem_filter.mp hxi).2
    obtain ⟨v, hv⟩ := erdos1136_mod_decomp hr₀_lt (Finset.mem_filter.mp hxj).2
    have h := erdos1136_pow_odd_eq_imp (i := i) (j := j) (p := 4 * u + r₀) (q := 4 * v + r₀)
      (by omega) (by omega) (hu.symm.trans hv)
    exact hij h.1
  have hsub : (Finset.range K).biUnion Ci ⊆ (Finset.range N).filter (fun x => x ∈ T) := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨i, _, hxi⟩
    rcases Finset.mem_filter.mp hxi with ⟨hxN, hmod⟩
    exact Finset.mem_filter.mpr ⟨hxN, ⟨i, hmod⟩⟩
  have hcard_ge : ∑ i ∈ Finset.range K, (Ci i).card ≤
      ((Finset.range N).filter (fun x => x ∈ T)).card := by
    rw [← Finset.card_biUnion hdisj]
    exact Finset.card_le_card hsub
  have hterm : ∀ i : ℕ, (N : ℝ) * (1 / (2 : ℝ) ^ (i + 2)) - 1 ≤ ((Ci i).card : ℝ) := by
    intro i
    have hq : 0 < 2 ^ (i + 2) := by positivity
    have hr : r₀ * 2 ^ i < 2 ^ (i + 2) := by
      rw [pow_add, show (2 : ℕ) ^ 2 = 4 by rfl]
      have : 0 < 2 ^ i := by positivity
      nlinarith
    have hlo := (erdos1136_mod_card_bounds hq hr N).1
    have hdm := Nat.div_add_mod N (2 ^ (i + 2))
    have hrm := Nat.mod_lt N hq
    have hNle : N ≤ 2 ^ (i + 2) * ((Ci i).card + 1) := by
      have : 2 ^ (i + 2) * (N / 2 ^ (i + 2)) ≤ 2 ^ (i + 2) * (Ci i).card :=
        Nat.mul_le_mul_left _ hlo
      rw [mul_add, mul_one]
      omega
    have hNleR : (N : ℝ) ≤ (2 : ℝ) ^ (i + 2) * (((Ci i).card : ℝ) + 1) := by
      exact_mod_cast hNle
    have hqR : (0 : ℝ) < (2 : ℝ) ^ (i + 2) := by positivity
    have hdiv : (N : ℝ) / (2 : ℝ) ^ (i + 2) ≤ ((Ci i).card : ℝ) + 1 :=
      (div_le_iff₀' hqR).mpr hNleR
    rw [mul_one_div]
    linarith
  calc (N : ℝ) * (1 / 2 - 1 / (2 : ℝ) ^ (K + 1)) - (K : ℝ)
      = (N : ℝ) * (∑ i ∈ Finset.range K, (1 : ℝ) / (2 : ℝ) ^ (i + 2)) - (K : ℝ) := by
          rw [erdos1136_geom_sum]
    _ = ∑ i ∈ Finset.range K, ((N : ℝ) * (1 / (2 : ℝ) ^ (i + 2)) - 1) := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
            nsmul_eq_mul, mul_one]
    _ ≤ ∑ i ∈ Finset.range K, ((Ci i).card : ℝ) := Finset.sum_le_sum fun i _ => hterm i
    _ = ((∑ i ∈ Finset.range K, (Ci i).card : ℕ) : ℝ) := (Nat.cast_sum _ _).symm
    _ ≤ (((Finset.range N).filter (fun x => x ∈ T)).card : ℝ) := Nat.cast_le.mpr hcard_ge

theorem erdos_1136.variants.mueller :
    AvoidsPowersOfTwo muellerSet ∧ muellerSet.HasDensity (1 / 2) := by
  constructor
  · have hsym : ∀ {a b i j k : ℕ}, i ≤ j →
        a ≡ 3 * 2 ^ i [MOD 2 ^ (i + 2)] → b ≡ 3 * 2 ^ j [MOD 2 ^ (j + 2)] →
        a + b ≠ 2 ^ k := by
      intro a b i j k hij ha hb
      obtain ⟨u, rfl⟩ := erdos1136_mod_decomp (by omega) ha
      obtain ⟨v, rfl⟩ := erdos1136_mod_decomp (by omega) hb
      rcases eq_or_lt_of_le hij with rfl | hlt
      · have heq : 2 ^ i * (4 * u + 3) + 2 ^ i * (4 * v + 3) =
            2 ^ (i + 1) * (2 * (u + v) + 3) := by rw [pow_succ]; ring
        rw [heq]
        exact erdos1136_pow_two_mul_odd_ne (by omega) (by omega)
      · have heq : 2 ^ i * (4 * u + 3) + 2 ^ j * (4 * v + 3) =
            2 ^ i * ((4 * u + 3) + 2 ^ (j - i) * (4 * v + 3)) := by
          have hp : 2 ^ j = 2 ^ i * 2 ^ (j - i) := by
            rw [← pow_add, show i + (j - i) = j by omega]
          rw [hp]; ring
        rw [heq]
        obtain ⟨t, ht⟩ : 2 ∣ 2 ^ (j - i) := dvd_pow_self 2 (by omega)
        exact erdos1136_pow_two_mul_odd_ne (by omega) (by rw [ht, mul_assoc]; omega)
    rintro a ⟨i, ha⟩ b ⟨j, hb⟩ k
    rcases le_total i j with hij | hji
    · exact hsym hij ha hb
    · rw [add_comm]; exact hsym hji hb ha
  · classical
    let antiSet : Set ℕ := {x | ∃ i : ℕ, x ≡ 1 * 2 ^ i [MOD 2 ^ (i + 2)]}
    have hpow_gt : ∀ t : ℕ, t < 2 ^ t := by
      intro t
      induction t with
      | zero => norm_num
      | succ t ih => rw [pow_succ]; omega
    rw [Set.HasDensity, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_gt (2 / ε)
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * (K : ℝ) / ε)
    refine ⟨max N₀ 1, fun N hN => ?_⟩
    have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hloM := erdos1136_class_union_lower 3 (by omega) (by omega) K N
    have hloA := erdos1136_class_union_lower 1 (by omega) (by omega) K N
    let FM := (Finset.range N).filter (fun x => x ∈ muellerSet)
    let FA := (Finset.range N).filter (fun x => x ∈ antiSet)
    have hdisj : Disjoint FM FA := by
      rw [Finset.disjoint_left]
      intro x hxM hxA
      obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hxM).2
      obtain ⟨j, hj⟩ := (Finset.mem_filter.mp hxA).2
      obtain ⟨u, hu⟩ := erdos1136_mod_decomp (by omega) hi
      obtain ⟨v, hv⟩ := erdos1136_mod_decomp (by omega) hj
      have h := erdos1136_pow_odd_eq_imp (i := i) (j := j) (p := 4 * u + 3) (q := 4 * v + 1)
        (by omega) (by omega) (hu.symm.trans hv)
      omega
    have hsum_le : (FM.card : ℝ) + (FA.card : ℝ) ≤ (N : ℝ) := by
      have hnat : FM.card + FA.card ≤ N := by
        rw [← Finset.card_union_of_disjoint hdisj, ← Finset.card_range N]
        exact Finset.card_le_card
          (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      exact_mod_cast hnat
    have hM_lo : 1 / 2 - 1 / (2 : ℝ) ^ (K + 1) - (K : ℝ) / (N : ℝ) ≤ (FM.card : ℝ) / (N : ℝ) := by
      rw [le_div_iff₀ hNpos]
      have h1 : (N : ℝ) * (1 / 2 - 1 / (2 : ℝ) ^ (K + 1)) - (K : ℝ) ≤ (FM.card : ℝ) := hloM
      have h2 : (K : ℝ) / (N : ℝ) * (N : ℝ) = (K : ℝ) := div_mul_cancel₀ _ hNpos.ne'
      linarith
    have hM_hi : (FM.card : ℝ) / (N : ℝ) ≤ 1 / 2 + 1 / (2 : ℝ) ^ (K + 1) + (K : ℝ) / (N : ℝ) := by
      rw [div_le_iff₀ hNpos]
      have h1 : (N : ℝ) * (1 / 2 - 1 / (2 : ℝ) ^ (K + 1)) - (K : ℝ) ≤ (FA.card : ℝ) := hloA
      have h2 : (K : ℝ) / (N : ℝ) * (N : ℝ) = (K : ℝ) := div_mul_cancel₀ _ hNpos.ne'
      linarith
    have hterm1 : 1 / (2 : ℝ) ^ (K + 1) < ε / 2 := by
      have h2p : ((K + 1 : ℕ) : ℝ) < (2 : ℝ) ^ (K + 1) := by exact_mod_cast hpow_gt (K + 1)
      have hKlt : 2 / ε < (2 : ℝ) ^ (K + 1) := by push_cast at h2p; linarith
      have hmul : 2 < (2 : ℝ) ^ (K + 1) * ε := (div_lt_iff₀ hε).mp hKlt
      rw [div_lt_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (K + 1)) (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hterm2 : (K : ℝ) / (N : ℝ) < ε / 2 := by
      have hNlt : 2 * (K : ℝ) / ε < (N : ℝ) :=
        lt_of_lt_of_le hN₀ (Nat.cast_le.mpr (le_trans (le_max_left _ _) hN))
      have hmul : 2 * (K : ℝ) < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hNlt
      rw [div_lt_div_iff₀ hNpos (by norm_num : (0 : ℝ) < 2)]
      linarith
    rw [erdos1136_partialDensity_eq, Real.dist_eq]
    change |(FM.card : ℝ) / (N : ℝ) - 1 / 2| < ε
    rw [abs_lt]
    constructor <;> linarith

end OpenProofs.Erdos1136
