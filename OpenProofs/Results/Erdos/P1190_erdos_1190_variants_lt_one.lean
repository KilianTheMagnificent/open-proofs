import FormalConjectures.ErdosProblems.«1190»

/-!
# `Erdos1190.erdos_1190.variants.lt_one`

Upstream: `Erdos1190.erdos_1190.variants.lt_one` (category research solved), `FormalConjectures/ErdosProblems/1190.lean` line 71.
Proof idea: Finite Mirsky–Newman (1950) roots-of-unity proof. For nonempty `S` with all moduli
`n ≥ 2` and common multiple `L = ∏ n ∈ S, n > 0`, the residue classes
`C n = {r n + j * n | j < L / n} ⊆ range L` (`r n = a n mod n`) are pairwise disjoint of sizes
`L / n`, giving `∑ n ∈ S, L / n ≤ L` and `∑ n ∈ S, 1 / n ≤ 1`. If equality held, the `C n` would
partition `range L`. Evaluating `∑ k ∈ range L, ζ ^ k` at the primitive `N`-th root of unity
`ζ = exp (2 π i / N)` where `N = S.max'` gives `0` on the left (since `ζ ≠ 1` and `ζ ^ L = 1`),
while on the right every `n < N` contributes `0` (since `ζ ^ n ≠ 1` and `(ζ ^ n) ^ (L / n) = 1`)
and the unique maximal modulus `N` contributes `ζ ^ r N * (L / N) ≠ 0`, a contradiction.
-/

open Filter Real
open scoped Topology
open Erdos1190

namespace OpenProofs.Erdos1190

theorem erdos_1190.variants.lt_one (m : ℕ) (hm : 1 ≤ m) (S : Finset ℕ) (a : ℕ → ℤ)
    (hS : ∀ n ∈ S, m < n)
    (hdisj : ∀ n ∈ S, ∀ n' ∈ S, n ≠ n' → ¬ ∃ x : ℤ, x ≡ a n [ZMOD n] ∧ x ≡ a n' [ZMOD n']) :
    (∑ n ∈ S, (n : ℝ)⁻¹) < 1 := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · simp
  have hn_ge2 : ∀ n ∈ S, 2 ≤ n := fun n hn => by have := hS n hn; omega
  let N : ℕ := S.max' hSne
  have hN_mem : N ∈ S := Finset.max'_mem S hSne
  have hN_ge2 : 2 ≤ N := hn_ge2 N hN_mem
  let L : ℕ := ∏ n ∈ S, n
  have hL_pos : 0 < L := Finset.prod_pos fun n hn => by have := hn_ge2 n hn; omega
  have hdvdL : ∀ n ∈ S, n ∣ L := fun n hn => Finset.dvd_prod_of_mem id hn
  let r : ℕ → ℕ := fun n => (a n % (n : ℤ)).toNat
  have hr_lt : ∀ n ∈ S, r n < n := fun n hn => by
    have hnZ : (0 : ℤ) < (n : ℤ) := by have := hn_ge2 n hn; omega
    have hnn : 0 ≤ a n % (n : ℤ) := Int.emod_nonneg _ hnZ.ne'
    have hlt : a n % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos _ hnZ
    dsimp only [r]
    omega
  have hr_mod : ∀ n ∈ S, (r n : ℤ) ≡ a n [ZMOD n] := fun n hn => by
    have hnZ : (0 : ℤ) < (n : ℤ) := by have := hn_ge2 n hn; omega
    have hnn : 0 ≤ a n % (n : ℤ) := Int.emod_nonneg _ hnZ.ne'
    dsimp only [r]
    rw [Int.ModEq, Int.toNat_of_nonneg hnn, Int.emod_emod]
  let C : ℕ → Finset ℕ := fun n => (Finset.range (L / n)).image fun j => r n + j * n
  have hC_sub : ∀ n ∈ S, C n ⊆ Finset.range L := fun n hn k hk => by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
    rw [Finset.mem_range] at hj ⊢
    have hmul : (L / n) * n = L := Nat.div_mul_cancel (hdvdL n hn)
    have h1 : (j + 1) * n ≤ L := by
      calc (j + 1) * n ≤ (L / n) * n := Nat.mul_le_mul_right n hj
        _ = L := hmul
    have hr := hr_lt n hn
    nlinarith
  have hC_inj : ∀ n ∈ S, Function.Injective fun j => r n + j * n := fun n hn j₁ j₂ h =>
    Nat.eq_of_mul_eq_mul_right (by have := hn_ge2 n hn; omega) (Nat.add_left_cancel h)
  have hC_card : ∀ n ∈ S, (C n).card = L / n := fun n hn => by
    rw [Finset.card_image_of_injective _ (hC_inj n hn), Finset.card_range]
  have hC_mod : ∀ n ∈ S, ∀ k ∈ C n, (k : ℤ) ≡ a n [ZMOD n] := fun n hn k hk => by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hk
    rw [Int.ModEq,
      show ((r n + j * n : ℕ) : ℤ) = (r n : ℤ) + (j : ℤ) * (n : ℤ) by push_cast; ring,
      Int.add_mul_emod_self_right]
    exact hr_mod n hn
  have hC_disj : (S : Set ℕ).PairwiseDisjoint C := by
    intro n hn n' hn' hne
    change Disjoint (C n) (C n')
    rw [Finset.disjoint_left]
    intro k hk hk'
    exact hdisj n hn n' hn' hne ⟨(k : ℤ), hC_mod n hn k hk, hC_mod n' hn' k hk'⟩
  have hsum_card : (S.biUnion C).card = ∑ n ∈ S, L / n := by
    rw [Finset.card_biUnion hC_disj]
    exact Finset.sum_congr rfl fun n hn => hC_card n hn
  have hbi_sub : S.biUnion C ⊆ Finset.range L := Finset.biUnion_subset.mpr hC_sub
  have hcard_le : ∑ n ∈ S, L / n ≤ L := by
    rw [← hsum_card]
    exact (Finset.card_le_card hbi_sub).trans_eq (Finset.card_range L)
  have hcard_lt : ∑ n ∈ S, L / n < L := by
    by_contra hge
    have hcard_eq : ∑ n ∈ S, L / n = L := by omega
    have hcover : S.biUnion C = Finset.range L :=
      Finset.eq_of_subset_of_card_le hbi_sub (by rw [hsum_card, Finset.card_range, hcard_eq])
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (((1 : ℕ) : ℂ) / ((N : ℕ) : ℂ)))
    have hprim : IsPrimitiveRoot ζ N :=
      Complex.isPrimitiveRoot_exp_of_coprime 1 N (by omega) (Nat.coprime_one_left N)
    have hζN : ζ ^ N = 1 := hprim.pow_eq_one
    have hζL : ζ ^ L = 1 := by
      obtain ⟨q, hq⟩ := hdvdL N hN_mem
      rw [hq, pow_mul, hζN, one_pow]
    have hgeom_zero : ∀ (x : ℂ) (K : ℕ), x ≠ 1 → x ^ K = 1 →
        ∑ j ∈ Finset.range K, x ^ j = 0 := fun x K hx1 hxK => by
      have h := geom_sum_mul x K
      rw [hxK, sub_self] at h
      exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hx1)
    have hζ_ne1 : ζ ≠ 1 := fun h1 => by
      have hd : N ∣ 1 := hprim.dvd_of_pow_eq_one 1 (by simpa using h1)
      have := Nat.le_of_dvd zero_lt_one hd
      omega
    have hLHS : ∑ k ∈ Finset.range L, ζ ^ k = 0 := hgeom_zero ζ L hζ_ne1 hζL
    have hterm : ∀ n ∈ S,
        ∑ k ∈ C n, ζ ^ k = ζ ^ r n * ∑ j ∈ Finset.range (L / n), (ζ ^ n) ^ j := fun n hn => by
      dsimp only [C]
      rw [Finset.sum_image (fun _ _ _ _ h => hC_inj n hn h), Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_add, mul_comm j n, pow_mul]
    have hsum_eq : ∑ k ∈ Finset.range L, ζ ^ k = ζ ^ r N * ((L / N : ℕ) : ℂ) := by
      rw [← hcover, Finset.sum_biUnion hC_disj, Finset.sum_eq_single N]
      · rw [hterm N hN_mem, hζN]
        simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      · intro n hn hne
        rw [hterm n hn]
        have hn_pos : 0 < n := by have := hn_ge2 n hn; omega
        have hn_lt : n < N := lt_of_le_of_ne (Finset.le_max' S n hn) hne
        have hζn_ne1 : ζ ^ n ≠ 1 := fun h1 => by
          have := Nat.le_of_dvd hn_pos (hprim.dvd_of_pow_eq_one n h1)
          omega
        have hζn_pow : (ζ ^ n) ^ (L / n) = 1 := by
          rw [← pow_mul, Nat.mul_div_cancel' (hdvdL n hn), hζL]
        rw [hgeom_zero (ζ ^ n) (L / n) hζn_ne1 hζn_pow, mul_zero]
      · intro h; exact absurd hN_mem h
    rw [hLHS] at hsum_eq
    have hζ_ne0 : ζ ≠ 0 := Complex.exp_ne_zero _
    have hLN_pos : 0 < L / N := Nat.div_pos (Nat.le_of_dvd hL_pos (hdvdL N hN_mem)) (by omega)
    exact mul_ne_zero (pow_ne_zero _ hζ_ne0) (Nat.cast_ne_zero.mpr hLN_pos.ne') hsum_eq.symm
  have hmul_sum : (L : ℝ) * ∑ n ∈ S, (n : ℝ)⁻¹ = ((∑ n ∈ S, L / n : ℕ) : ℝ) := by
    rw [Finset.mul_sum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by have := hn_ge2 n hn; omega)
    have hd : ((L / n : ℕ) : ℝ) * (n : ℝ) = (L : ℝ) := by
      exact_mod_cast Nat.div_mul_cancel (hdvdL n hn)
    calc (L : ℝ) * (n : ℝ)⁻¹ = ((L / n : ℕ) : ℝ) * (n : ℝ) * (n : ℝ)⁻¹ := by rw [hd]
      _ = ((L / n : ℕ) : ℝ) := mul_inv_cancel_right₀ hn_pos.ne' _
  have hL_posR : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
  have hltR : (L : ℝ) * ∑ n ∈ S, (n : ℝ)⁻¹ < (L : ℝ) * 1 := by
    rw [hmul_sum, mul_one]; exact_mod_cast hcard_lt
  exact lt_of_mul_lt_mul_left hltR hL_posR.le

end OpenProofs.Erdos1190
