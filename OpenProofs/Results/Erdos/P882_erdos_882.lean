import FormalConjectures.ErdosProblems.«882»
import OpenProofs.Results.Erdos.P882_erdos_882_variants_lower_bound

/-!
# `Erdos882.erdos_882`

Upstream: `Erdos882.erdos_882` (category research solved), `FormalConjectures/ErdosProblems/882.lean` line 64.
Proof idea: Squeeze `(maxAntichainCard n : ℝ) / Real.logb 2 n` to `1`. For the lower bound,
set `m = Nat.log 2 n`; then `Erdos882.A m ⊆ Finset.Icc 1 n` has size `m` and is a subset-sum
antichain by `OpenProofs.Erdos882.erdos_882.variants.lower_bound`, giving
`Real.logb 2 n - 1 ≤ maxAntichainCard n`. For the upper bound, any subset-sum antichain
`A ⊆ Finset.Icc 1 n` of size `k` has `2 ^ k - 1` distinct nonempty subset sums in `[1, k * n]`,
so `2 ^ k ≤ (k + 1) * n`; bootstrapping with `(k + 1) ^ 2 ≤ 2 ^ k` for `k ≥ 6` yields
`k ≤ 2 * Real.logb 2 n + 6` and then `k ≤ Real.logb 2 n + Real.logb 2 (2 * Real.logb 2 n + 7)`.
Dividing by `Real.logb 2 n` and applying `tendsto_of_tendsto_of_tendsto_of_le_of_le'` finishes.
-/

open Finset
open Erdos882

namespace OpenProofs.Erdos882

private def p882_main_cardSet (n : ℕ) : Set ℕ :=
  {k | ∃ A ⊆ Finset.Icc 1 n, IsSubsetSumAntichain A ∧ A.card = k}

private lemma p882_main_cardSet_bddAbove (n : ℕ) : BddAbove (p882_main_cardSet n) := by
  refine ⟨n, ?_⟩
  rintro k ⟨A, hA, _, rfl⟩
  have hle : A.card ≤ (Finset.Icc 1 n).card := Finset.card_le_card hA
  rw [Nat.card_Icc] at hle
  omega

private lemma p882_main_cardSet_nonempty (n : ℕ) : (p882_main_cardSet n).Nonempty := by
  refine ⟨0, ∅, Finset.empty_subset _, ?_, Finset.card_empty⟩
  change ∀ S₁ ⊆ ∅, ∀ S₂ ⊆ ∅, S₁.Nonempty → S₂.Nonempty → S₁ ≠ S₂ →
    ¬ (∑ a ∈ S₁, a) ∣ (∑ a ∈ S₂, a)
  intro S₁ hS₁ _ _ hS₁ne
  obtain ⟨x, hx⟩ := hS₁ne
  have hmem := hS₁ hx
  simp at hmem

private lemma p882_main_maxAntichainCard_mem (n : ℕ) :
    maxAntichainCard n ∈ p882_main_cardSet n := by
  change sSup (p882_main_cardSet n) ∈ p882_main_cardSet n
  exact Nat.sSup_mem (p882_main_cardSet_nonempty n) (p882_main_cardSet_bddAbove n)

private lemma p882_main_lower_bound (n : ℕ) (hn : 1 ≤ n) :
    Real.logb 2 (n : ℝ) - 1 ≤ (maxAntichainCard n : ℝ) := by
  set m : ℕ := Nat.log 2 n
  have hpow_le : 2 ^ m ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hsub : Erdos882.A m ⊆ Finset.Icc 1 n := by
    intro a ha
    have ha' := Erdos882.A_subset_Icc m ha
    rw [Finset.mem_Icc] at ha' ⊢
    omega
  have hmem : m ∈ p882_main_cardSet n :=
    ⟨Erdos882.A m, hsub, OpenProofs.Erdos882.erdos_882.variants.lower_bound m, Erdos882.card_A m⟩
  have hm_le : m ≤ maxAntichainCard n := by
    change m ≤ sSup (p882_main_cardSet n)
    exact le_csSup (p882_main_cardSet_bddAbove n) hmem
  have hn_lt : n < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by omega) n
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_lt_real : (n : ℝ) < (2 : ℝ) ^ (m + 1) := by exact_mod_cast hn_lt
  have hlog_lt : Real.logb 2 (n : ℝ) < (m : ℝ) + 1 := by
    have h1 : Real.logb 2 (n : ℝ) < Real.logb 2 ((2 : ℝ) ^ (m + 1)) :=
      Real.logb_lt_logb (by norm_num) hn_pos hn_lt_real
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h1
    push_cast at h1
    exact h1
  have hm_le_real : (m : ℝ) ≤ (maxAntichainCard n : ℝ) := by exact_mod_cast hm_le
  linarith

private lemma p882_main_two_pow_le {n : ℕ} (hn : 1 ≤ n) {A : Finset ℕ}
    (hAsub : A ⊆ Finset.Icc 1 n) (hAanti : IsSubsetSumAntichain A) :
    2 ^ A.card ≤ (A.card + 1) * n := by
  have hanti : ∀ S₁ ⊆ A, ∀ S₂ ⊆ A, S₁.Nonempty → S₂.Nonempty → S₁ ≠ S₂ →
      ¬ (∑ a ∈ S₁, a) ∣ (∑ a ∈ S₂, a) := hAanti
  set P : Finset (Finset ℕ) := A.powerset.erase ∅
  have hPcard : P.card = 2 ^ A.card - 1 := by
    rw [Finset.card_erase_of_mem (Finset.empty_mem_powerset A), Finset.card_powerset]
  have hmaps : Set.MapsTo (fun S : Finset ℕ => ∑ a ∈ S, a) (P : Set (Finset ℕ))
      (Finset.Icc 1 (A.card * n) : Set ℕ) := by
    intro S hS
    have hSm : S ∈ A.powerset.erase ∅ := Finset.mem_coe.mp hS
    have hSne : S ≠ ∅ := (Finset.mem_erase.mp hSm).1
    have hSA : S ⊆ A := Finset.mem_powerset.mp (Finset.mem_erase.mp hSm).2
    have hSnonempty : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hSne
    rw [Finset.mem_coe, Finset.mem_Icc]
    dsimp only
    constructor
    · obtain ⟨a₀, ha₀⟩ := hSnonempty
      have ha₀_ge : 1 ≤ a₀ := (Finset.mem_Icc.mp (hAsub (hSA ha₀))).1
      exact le_trans ha₀_ge (Finset.single_le_sum (f := fun a : ℕ => a) (fun _ _ => Nat.zero_le _) ha₀)
    · calc ∑ a ∈ S, a
          ≤ ∑ _a ∈ S, n := Finset.sum_le_sum fun a ha => (Finset.mem_Icc.mp (hAsub (hSA ha))).2
        _ = S.card * n := by simp [Finset.sum_const, smul_eq_mul]
        _ ≤ A.card * n := Nat.mul_le_mul_right n (Finset.card_le_card hSA)
  have hinj : Set.InjOn (fun S : Finset ℕ => ∑ a ∈ S, a) (P : Set (Finset ℕ)) := by
    intro S₁ hS₁ S₂ hS₂ hsum
    dsimp only at hsum
    by_contra hne
    have hS₁m : S₁ ∈ A.powerset.erase ∅ := Finset.mem_coe.mp hS₁
    have hS₂m : S₂ ∈ A.powerset.erase ∅ := Finset.mem_coe.mp hS₂
    have hS₁sub : S₁ ⊆ A := Finset.mem_powerset.mp (Finset.mem_erase.mp hS₁m).2
    have hS₂sub : S₂ ⊆ A := Finset.mem_powerset.mp (Finset.mem_erase.mp hS₂m).2
    have hS₁ne : S₁.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hS₁m).1
    have hS₂ne : S₂.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hS₂m).1
    exact hanti S₁ hS₁sub S₂ hS₂sub hS₁ne hS₂ne hne (by rw [hsum])
  have hle : P.card ≤ (Finset.Icc 1 (A.card * n)).card :=
    Finset.card_le_card_of_injOn (fun S : Finset ℕ => ∑ a ∈ S, a) hmaps hinj
  rw [hPcard, Nat.card_Icc] at hle
  have hpow_pos : 1 ≤ 2 ^ A.card := Nat.one_le_two_pow
  have hmul : A.card * n + 1 ≤ (A.card + 1) * n := by
    rw [add_mul, one_mul]
    omega
  omega

private lemma p882_main_sq_le_two_pow (k : ℕ) (hk : 6 ≤ k) : (k + 1) ^ 2 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    rw [hpow]
    nlinarith

private lemma p882_main_upper_bound (n : ℕ) (hn : 1 ≤ n) :
    (maxAntichainCard n : ℝ) ≤
      Real.logb 2 (n : ℝ) + Real.logb 2 (2 * Real.logb 2 (n : ℝ) + 7) := by
  obtain ⟨A, hAsub, hAanti, hAcard⟩ := p882_main_maxAntichainCard_mem n
  set k : ℕ := maxAntichainCard n
  have hpow_k : 2 ^ k ≤ (k + 1) * n := by
    rw [← hAcard]
    exact p882_main_two_pow_le hn hAsub hAanti
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog_nonneg : 0 ≤ Real.logb 2 (n : ℝ) :=
    Real.logb_nonneg (by norm_num) hn_ge1
  have hk_coarse : (k : ℝ) ≤ 2 * Real.logb 2 (n : ℝ) + 6 := by
    by_cases hk6 : 6 ≤ k
    · have hsq : (k + 1) ^ 2 ≤ 2 ^ k := p882_main_sq_le_two_pow k hk6
      have h2k : 2 ^ k ≤ n ^ 2 := by
        have h1 : 2 ^ k * 2 ^ k ≤ ((k + 1) * n) * ((k + 1) * n) :=
          Nat.mul_le_mul hpow_k hpow_k
        have h2 : ((k + 1) * n) * ((k + 1) * n) = (k + 1) ^ 2 * n ^ 2 := by ring
        have h3 : (k + 1) ^ 2 * n ^ 2 ≤ 2 ^ k * n ^ 2 := Nat.mul_le_mul_right (n ^ 2) hsq
        have h4 : 2 ^ k * 2 ^ k ≤ 2 ^ k * n ^ 2 := le_trans (h2 ▸ h1) h3
        exact Nat.le_of_mul_le_mul_left h4 (Nat.pow_pos (by omega))
      have h2k_real : (2 : ℝ) ^ k ≤ (n : ℝ) ^ 2 := by exact_mod_cast h2k
      have hlog_le : Real.logb 2 ((2 : ℝ) ^ k) ≤ Real.logb 2 ((n : ℝ) ^ 2) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) h2k_real
      rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog_le
      push_cast at hlog_le
      linarith
    · have hk_lt : (k : ℝ) ≤ 6 := by exact_mod_cast (show k ≤ 6 by omega)
      linarith
  have hpow_real : (2 : ℝ) ^ k ≤ ((k : ℝ) + 1) * (n : ℝ) := by exact_mod_cast hpow_k
  have hpow_bound : (2 : ℝ) ^ k ≤ (2 * Real.logb 2 (n : ℝ) + 7) * (n : ℝ) := by
    have h1 : ((k : ℝ) + 1) * (n : ℝ) ≤ (2 * Real.logb 2 (n : ℝ) + 7) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hn_pos)
    exact le_trans hpow_real h1
  have hlog_final : Real.logb 2 ((2 : ℝ) ^ k) ≤
      Real.logb 2 ((2 * Real.logb 2 (n : ℝ) + 7) * (n : ℝ)) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) hpow_bound
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one,
    Real.logb_mul (by linarith) (ne_of_gt hn_pos)] at hlog_final
  linarith

theorem erdos_882 :
    Filter.Tendsto (fun n : ℕ => (maxAntichainCard n : ℝ) / Real.logb 2 n)
      Filter.atTop (nhds 1) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_atTop : Filter.Tendsto (fun n : ℕ => Real.logb 2 (n : ℝ))
      Filter.atTop Filter.atTop := by
    have h1 : Filter.Tendsto (fun x : ℝ => Real.log x / Real.log 2) Filter.atTop Filter.atTop :=
      Real.tendsto_log_atTop.atTop_div_const hlog2_pos
    exact h1.comp tendsto_natCast_atTop_atTop
  have hlower_lim : Filter.Tendsto (fun n : ℕ => 1 - 1 / Real.logb 2 (n : ℝ))
      Filter.atTop (nhds 1) := by
    have h0 : Filter.Tendsto (fun n : ℕ => 1 / Real.logb 2 (n : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hlog_atTop
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
  have hupper_lim : Filter.Tendsto
      (fun n : ℕ => 1 + Real.logb 2 (2 * Real.logb 2 (n : ℝ) + 7) / Real.logb 2 (n : ℝ))
      Filter.atTop (nhds 1) := by
    have haux : Filter.Tendsto (fun x : ℝ => Real.logb 2 (2 * x + 7) / x)
        Filter.atTop (nhds 0) := by
      have hu : Filter.Tendsto (fun x : ℝ => 2 * x + 7) Filter.atTop Filter.atTop :=
        (Filter.tendsto_id.const_mul_atTop (by norm_num)).atTop_add tendsto_const_nhds
      have hdiv : Filter.Tendsto (fun u : ℝ => Real.log u ^ 1 / ((1 / 2 : ℝ) * u + (-7 / 2 : ℝ)))
          Filter.atTop (nhds 0) :=
        Real.tendsto_pow_log_div_mul_add_atTop (1 / 2) (-7 / 2) 1 (by norm_num)
      have hcomp : Filter.Tendsto (fun x : ℝ => Real.log (2 * x + 7) / x)
          Filter.atTop (nhds 0) := by
        refine (hdiv.comp hu).congr fun x => ?_
        simp only [Function.comp_apply, pow_one]
        congr 1
        ring
      have hscale : Filter.Tendsto (fun x : ℝ => (Real.log (2 * x + 7) / x) / Real.log 2)
          Filter.atTop (nhds 0) := by
        simpa using hcomp.div_const (Real.log 2)
      refine hscale.congr fun x => ?_
      rw [Real.logb, div_right_comm]
    have h0 : Filter.Tendsto
        (fun n : ℕ => Real.logb 2 (2 * Real.logb 2 (n : ℝ) + 7) / Real.logb 2 (n : ℝ))
        Filter.atTop (nhds 0) := haux.comp hlog_atTop
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower_lim hupper_lim ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hlog_pos : 0 < Real.logb 2 (n : ℝ) := by
      have h1 : Real.logb 2 (2 : ℝ) ≤ Real.logb 2 (n : ℝ) :=
        Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hn)
      rw [Real.logb_self_eq_one (by norm_num)] at h1
      linarith
    have hlow := p882_main_lower_bound n (by omega)
    have hdiv := div_le_div_of_nonneg_right hlow (le_of_lt hlog_pos)
    rw [sub_div, div_self (ne_of_gt hlog_pos)] at hdiv
    exact hdiv
  · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hlog_pos : 0 < Real.logb 2 (n : ℝ) := by
      have h1 : Real.logb 2 (2 : ℝ) ≤ Real.logb 2 (n : ℝ) :=
        Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hn)
      rw [Real.logb_self_eq_one (by norm_num)] at h1
      linarith
    have hup := p882_main_upper_bound n (by omega)
    have hdiv := div_le_div_of_nonneg_right hup (le_of_lt hlog_pos)
    rw [add_div, div_self (ne_of_gt hlog_pos)] at hdiv
    exact hdiv

end OpenProofs.Erdos882
