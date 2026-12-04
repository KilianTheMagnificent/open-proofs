import FormalConjectures.ErdosProblems.«441»

/-!
# `Erdos441.erdos_441.variants.erdos_upper_bound`

Upstream: `Erdos441.erdos_441.variants.erdos_upper_bound` (category research solved), `FormalConjectures/ErdosProblems/441.lean` line 113.
Proof idea: Following Erdős (1951), let `A ⊆ {1, …, N}` satisfy `lcm(a, b) ≤ N` for all `a, b ∈ A`,
and split `A` at `m = ⌊√N⌋`. The lower part `A ∩ [1, m]` has at most `m ≤ √N` elements. For any
two consecutive elements `a < b` of the upper part `A ∩ (m, N]`, we have
`gcd(a, b) ∣ (b - a)` so `a * b = gcd(a, b) * lcm(a, b) ≤ (b - a) * N`, giving
`1 / N ≤ 1 / a - 1 / b`. Summing this inequality over all adjacent pairs in the sorted upper part
telescopes to `(|A_hi| - 1) / N ≤ 1 / a_min < 1 / √N`, hence `|A_hi| ≤ √N + 1` and
`|A| ≤ 2 √N + 1 = √(4 N) + 1`.
-/

open Filter Asymptotics
open Erdos441

namespace OpenProofs.Erdos441

private lemma e441_card_le {N : ℕ} (hN : 1 ≤ N) (A : Finset ℕ)
    (hsub : A ⊆ Finset.Icc 1 N) (hlcm : ∀ a ∈ A, ∀ b ∈ A, Nat.lcm a b ≤ N) :
    (A.card : ℝ) ≤ √(4 * (N : ℝ)) + 2 := by
  let m := Nat.sqrt N
  let A_lo := A.filter (· ≤ m)
  let A_hi := A.filter (fun a => m < a)
  have hsplit : A_lo.card + A_hi.card = A.card := by
    have h1 := Finset.card_filter_add_card_filter_not (s := A) (p := (· ≤ m))
    have heq : A.filter (fun a => ¬ a ≤ m) = A_hi := by
      ext a; simp only [A_hi, Finset.mem_filter, not_le]
    rwa [heq] at h1
  have hlo_card : A_lo.card ≤ m := by
    have hlo_sub : A_lo ⊆ Finset.Icc 1 m := by
      intro a ha
      rw [Finset.mem_filter] at ha
      have haIcc := Finset.mem_Icc.mp (hsub ha.1)
      exact Finset.mem_Icc.mpr ⟨haIcc.1, ha.2⟩
    exact (Finset.card_le_card hlo_sub).trans (by simp)
  have hm_le : (m : ℝ) ≤ √(N : ℝ) := by
    rw [Real.le_sqrt (Nat.cast_nonneg m) (Nat.cast_nonneg N)]
    have : m ^ 2 ≤ N := by simpa [sq] using Nat.sqrt_le N
    exact_mod_cast this
  have hsqrt4 : √(4 * (N : ℝ)) = 2 * √(N : ℝ) := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hsqrt4]
  have hhi_card : (A_hi.card : ℝ) ≤ √(N : ℝ) + 1 := by
    by_cases h1 : A_hi.card ≤ 1
    · have h1R : (A_hi.card : ℝ) ≤ 1 := by exact_mod_cast h1
      linarith [Real.sqrt_nonneg (N : ℝ)]
    · push Not at h1
      let e : Fin A_hi.card ↪o ℕ := A_hi.orderEmbOfFin rfl
      have he_mem : ∀ i : Fin A_hi.card, e i ∈ A_hi := fun i => Finset.orderEmbOfFin_mem A_hi rfl i
      have he_gt_m : ∀ i : Fin A_hi.card, m < e i := fun i => (Finset.mem_filter.mp (he_mem i)).2
      have he_in_A : ∀ i : Fin A_hi.card, e i ∈ A := fun i => (Finset.mem_filter.mp (he_mem i)).1
      have he_pos : ∀ i : Fin A_hi.card, 0 < e i := fun i => by
        have := (Finset.mem_Icc.mp (hsub (he_in_A i))).1
        omega
      have hstep : ∀ i : ℕ, (hi : i + 1 < A_hi.card) →
          (1 : ℝ) / (N : ℝ) ≤
            1 / (e ⟨i, by omega⟩ : ℝ) - 1 / (e ⟨i + 1, hi⟩ : ℝ) := by
        intro i hi
        set a := e ⟨i, by omega⟩
        set b := e ⟨i + 1, hi⟩
        have hab : a < b := e.strictMono (show (⟨i, by omega⟩ : Fin A_hi.card) < ⟨i + 1, hi⟩ by
          simp [Fin.lt_def])
        have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast he_pos ⟨i, by omega⟩
        have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast he_pos ⟨i + 1, hi⟩
        have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
        have hgcd_le : Nat.gcd a b ≤ b - a := by
          have hdvd : Nat.gcd a b ∣ b - a :=
            Nat.dvd_sub (Nat.gcd_dvd_right a b) (Nat.gcd_dvd_left a b)
          exact Nat.le_of_dvd (by omega) hdvd
        have hlcm_le : Nat.lcm a b ≤ N := hlcm a (he_in_A ⟨i, by omega⟩) b (he_in_A ⟨i + 1, hi⟩)
        have hmul_nat : a * b ≤ (b - a) * N := by
          rw [← Nat.gcd_mul_lcm a b]
          exact Nat.mul_le_mul hgcd_le hlcm_le
        have hmul_real : (a : ℝ) * (b : ℝ) ≤ ((b : ℝ) - (a : ℝ)) * (N : ℝ) := by
          have h1R : ((a * b : ℕ) : ℝ) ≤ (((b - a) * N : ℕ) : ℝ) := by exact_mod_cast hmul_nat
          rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hab.le] at h1R
          exact h1R
        have hsub : 1 / (a : ℝ) - 1 / (b : ℝ) = ((b : ℝ) - (a : ℝ)) / ((a : ℝ) * (b : ℝ)) := by
          field_simp [ha_pos.ne', hb_pos.ne']
        rw [hsub, div_le_div_iff₀ hN_pos (mul_pos ha_pos hb_pos)]
        linarith
      have htele : ∀ k : ℕ, (hk : k < A_hi.card) →
          (k : ℝ) / (N : ℝ) ≤ 1 / (e ⟨0, by omega⟩ : ℝ) - 1 / (e ⟨k, hk⟩ : ℝ) := by
        intro k
        induction k with
        | zero => intro _; simp
        | succ j ih =>
          intro hj
          have hprev := ih (by omega)
          have hst := hstep j hj
          have hcast : ((j + 1 : ℕ) : ℝ) / (N : ℝ) = (j : ℝ) / (N : ℝ) + 1 / (N : ℝ) := by
            push_cast; ring
          linarith
      have hlast := htele (A_hi.card - 1) (by omega)
      have ha0_gt_sqrt : √(N : ℝ) < (e ⟨0, by omega⟩ : ℝ) := by
        have h1 : N < (m + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt N
        have h2 : m + 1 ≤ e ⟨0, by omega⟩ := he_gt_m ⟨0, by omega⟩
        have h3 : N < (e ⟨0, by omega⟩) ^ 2 := lt_of_lt_of_le h1 (Nat.pow_le_pow_left h2 2)
        rw [Real.sqrt_lt' (by exact_mod_cast he_pos ⟨0, by omega⟩)]
        exact_mod_cast h3
      have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      have hsqrt_pos : (0 : ℝ) < √(N : ℝ) := Real.sqrt_pos.mpr hN_pos
      have hinv_le : 1 / (e ⟨0, by omega⟩ : ℝ) ≤ 1 / √(N : ℝ) :=
        one_div_le_one_div_of_le hsqrt_pos ha0_gt_sqrt.le
      have hpos_last : (0 : ℝ) ≤ 1 / (e ⟨A_hi.card - 1, by omega⟩ : ℝ) := by positivity
      have hcomb : ((A_hi.card - 1 : ℕ) : ℝ) / (N : ℝ) ≤ 1 / √(N : ℝ) := by linarith
      have hmul := mul_le_mul_of_nonneg_right hcomb hN_pos.le
      have hL : ((A_hi.card - 1 : ℕ) : ℝ) / (N : ℝ) * (N : ℝ) = (A_hi.card : ℝ) - 1 := by
        rw [div_mul_cancel₀ _ hN_pos.ne', Nat.cast_sub (by omega : 1 ≤ A_hi.card), Nat.cast_one]
      have hR : 1 / √(N : ℝ) * (N : ℝ) = √(N : ℝ) := by
        field_simp [hsqrt_pos.ne']
        exact (Real.sq_sqrt hN_pos.le).symm
      linarith
  have hcardR : (A.card : ℝ) = (A_lo.card : ℝ) + (A_hi.card : ℝ) := by exact_mod_cast hsplit.symm
  have hloR : (A_lo.card : ℝ) ≤ (m : ℝ) := by exact_mod_cast hlo_card
  linarith

theorem erdos_441.variants.erdos_upper_bound :
    ∃ C : ℝ, ∀ N : ℕ, (g N : ℝ) ≤ √(4 * N) + C := by
  refine ⟨2, fun N => ?_⟩
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hg0 : g 0 = 0 := by
      unfold g
      have hS : {k | ∃ A : Finset ℕ,
          A ⊆ Finset.Icc 1 0 ∧ (∀ a ∈ A, ∀ b ∈ A, Nat.lcm a b ≤ 0) ∧ A.card = k} = {0} := by
        ext k
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
        constructor
        · rintro ⟨A, hsub, _, rfl⟩
          have hA : A = ∅ := Finset.subset_empty.mp (by simpa using hsub)
          simp [hA]
        · rintro rfl
          exact ⟨∅, Finset.empty_subset _, by simp, rfl⟩
      rw [hS]
      simp
    rw [hg0]
    norm_num
  · let S : Set ℕ := {k | ∃ A : Finset ℕ,
      A ⊆ Finset.Icc 1 N ∧ (∀ a ∈ A, ∀ b ∈ A, Nat.lcm a b ≤ N) ∧ A.card = k}
    have hSne : S.Nonempty := ⟨0, ⟨∅, Finset.empty_subset _, by simp, rfl⟩⟩
    have hSbdd : BddAbove S := by
      refine ⟨N, ?_⟩
      rintro k ⟨A, hsub, _, rfl⟩
      exact (Finset.card_le_card hsub).trans (by simp)
    have hmem : g N ∈ S := Nat.sSup_mem hSne hSbdd
    obtain ⟨A, hsub, hlcm, hcard⟩ := hmem
    rw [← hcard]
    exact e441_card_le hN A hsub hlcm

end OpenProofs.Erdos441
