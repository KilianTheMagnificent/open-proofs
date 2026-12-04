import FormalConjectures.ErdosProblems.«423»

/-!
# `Erdos423.erdos_423.variants.infinite_complement`

Upstream: `Erdos423.erdos_423.variants.infinite_complement` (category research solved), `FormalConjectures/ErdosProblems/423.lean` line 138.
Proof idea: Suppose for contradiction that the complement of `Set.range a` is finite. Then every
integer from some `M > a 0` onward lies in `Set.range a`, and strict monotonicity of `a` from index
`1` onward forces `a n = n + C` for all `n ≥ N₀` (for some `N₀ ≥ 1` and `C : ℕ`). Choose a large
odd power of two `2^(2s + 1)` occurring as `a k = k + C` with `k ≥ max N₀ 3`, so `2^(2s + 1)` is a
consecutive block sum `∑_{l=i}^j a l` with `1 ≤ i < j`. We rule out all three index regimes:
(1) `N₀ ≤ i`: the sum of `≥ 2` consecutive positive integers `l + C` has twice-sum equal to a
product of two factors `≥ 2` of opposite parity, impossible for a power of two;
(2) `j < N₀`: the sum is bounded by `∑_{l < N₀} a l < 2^(2s + 1)`;
(3) `i < N₀ ≤ j`: splitting at `N₀` and multiplying by `8` yields
`(2(j + C) + 1)^2 - (2^(s + 2))^2 = K`, where `K = 4(N₀ + C)(N₀ + C - 1) - 8 S_i + 1` is odd
(hence nonzero) and bounded in magnitude independently of `s` and `i`, contradicting `s` large.
-/

open Finset BigOperators Filter Asymptotics
open Erdos423

namespace OpenProofs.Erdos423

private lemma hof423_two_mul_sum_Icc_add (i j C : ℕ) (hij : i ≤ j) :
    2 * ∑ l ∈ Finset.Icc i j, (l + C) = (j + 1 - i) * (i + j + 2 * C) := by
  induction j, hij using Nat.le_induction with
  | base =>
    simp only [Finset.Icc_self, Finset.sum_singleton]
    rw [show i + 1 - i = 1 by omega]
    ring
  | succ k hik ih =>
    rw [Finset.sum_Icc_succ_top (by omega : i ≤ k + 1), mul_add, ih]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hik
    rw [show i + d + 1 - i = d + 1 by omega, show i + d + 1 + 1 - i = d + 2 by omega]
    ring

private lemma hof423_eq_one_of_odd_dvd_two_pow {d n : ℕ} (hd : d ∣ 2 ^ n) (hodd : d % 2 = 1) :
    d = 1 := by
  obtain ⟨e, -, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hd
  rcases e with _ | e
  · rfl
  · rw [pow_succ'] at hodd
    omega

private lemma hof423_sum_Icc_split (f : ℕ → ℕ) {i N j : ℕ} (hi : i < N) (hj : N ≤ j) :
    ∑ l ∈ Finset.Icc i j, f l =
      (∑ l ∈ Finset.Icc i (N - 1), f l) + ∑ l ∈ Finset.Icc N j, f l := by
  have hdisj : Disjoint (Finset.Icc i (N - 1)) (Finset.Icc N j) := by
    rw [Finset.disjoint_left]
    intro l hl1 hl2
    rw [Finset.mem_Icc] at hl1 hl2
    omega
  have hunion : Finset.Icc i (N - 1) ∪ Finset.Icc N j = Finset.Icc i j := by
    ext l
    simp only [Finset.mem_union, Finset.mem_Icc]
    omega
  rw [← hunion, Finset.sum_union hdisj]

private lemma hof423_case3_contradiction
    {u v Y S_i B_sum B : ℤ}
    (hfac : (u - v) * (u + v) = 4 * (Y * (Y - 1)) - 8 * S_i + 1)
    (hu_pos : 0 < u) (hv_pos : 0 < v)
    (hY_ge : 1 ≤ Y) (hSi_nonneg : 0 ≤ S_i) (hSi_le : S_i ≤ B_sum)
    (hB_eq : B = 4 * (Y * Y) + 8 * B_sum + 1)
    (hv_gt : B < v) : False := by
  set K : ℤ := 4 * (Y * (Y - 1)) - 8 * S_i + 1
  have hK_ne : K ≠ 0 := by omega
  have hY_nonneg : 0 ≤ Y * (Y - 1) := mul_nonneg (by omega) (by omega)
  have hY_le : Y * (Y - 1) ≤ Y * Y := mul_le_mul_of_nonneg_left (by omega) (by omega)
  have hK_le : K ≤ B := by omega
  have hnegK_le : -K ≤ B := by omega
  have huv_ne : u - v ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hfac
    exact hK_ne hfac.symm
  rcases lt_or_gt_of_ne huv_ne with hlt | hgt
  · have h1 : (u - v) * (u + v) ≤ (-1) * (u + v) :=
      mul_le_mul_of_nonneg_right (by omega) (by omega)
    omega
  · have h1 : 1 * (u + v) ≤ (u - v) * (u + v) :=
      mul_le_mul_of_nonneg_right (by omega) (by omega)
    omega

theorem erdos_423.variants.infinite_complement :
    ∀ a : ℕ → ℕ, IsHofstadterSeq a → Set.Infinite (Set.range a)ᶜ := by
  intro a ha
  by_contra hfin
  rw [Set.not_infinite] at hfin
  obtain ⟨b, hb⟩ := hfin.bddAbove
  set M := max (b + 1) (a 0 + 1)
  have hrange : ∀ x, M ≤ x → x ∈ Set.range a := by
    intro x hx
    by_contra hnot
    have hle : x ≤ b := hb hnot
    omega
  have hpos_of_ge : ∀ {k}, M ≤ a k → 1 ≤ k := by
    intro k hk
    by_contra h0
    have hk0 : k = 0 := by omega
    subst hk0
    omega
  obtain ⟨N₀, hN₀_eq⟩ := hrange M le_rfl
  have hN₀ : 1 ≤ N₀ := hpos_of_ge (by omega)
  have h_lin : ∀ t : ℕ, a (N₀ + t) = M + t := by
    intro t
    induction t with
    | zero => simpa using hN₀_eq
    | succ t ih =>
      rw [show N₀ + (t + 1) = N₀ + t + 1 by omega]
      have hlt : a (N₀ + t) < a (N₀ + t + 1) :=
        (IsHofstadterSeq.lt_iff_lt ha (by omega) (by omega)).2 (by omega)
      obtain ⟨k, hk⟩ := hrange (M + t + 1) (by omega)
      have hk1 : 1 ≤ k := hpos_of_ge (by omega)
      have hlt_k : N₀ + t < k :=
        (IsHofstadterSeq.lt_iff_lt ha (by omega) hk1).1 (by omega)
      have hle_ak : a (N₀ + t + 1) ≤ a k := by
        rcases eq_or_lt_of_le (show N₀ + t + 1 ≤ k by omega) with rfl | hlt'
        · exact le_rfl
        · exact ((IsHofstadterSeq.lt_iff_lt ha (by omega) hk1).2 hlt').le
      omega
  have hN₀_le_M : N₀ ≤ M := by
    simpa [hN₀_eq] using IsHofstadterSeq.le_apply ha N₀ hN₀
  set C := M - N₀
  have ha_ge : ∀ n, N₀ ≤ n → a n = n + C := by
    intro n hn
    have h := h_lin (n - N₀)
    rw [show N₀ + (n - N₀) = n by omega] at h
    omega
  set B_sum := ∑ l ∈ Finset.range N₀, a l
  set B := 4 * (N₀ + C) * (N₀ + C) + 8 * B_sum + 1
  set s := B + N₀ + C + 3
  set k := 2 ^ (2 * s + 1) - C
  have hpow_big : 2 * s + 1 < 2 ^ (2 * s + 1) := Nat.lt_two_pow_self
  have hpow_s2 : s + 2 < 2 ^ (s + 2) := Nat.lt_two_pow_self
  have hk3 : 3 ≤ k := by omega
  have hkN₀ : N₀ ≤ k := by omega
  have hak : a k = 2 ^ (2 * s + 1) := by
    rw [ha_ge k hkN₀]
    omega
  obtain ⟨⟨i, j, hi1, hij, -, hsum⟩, -, -⟩ := ha.2.2 k hk3
  rw [hak] at hsum
  rcases le_or_gt N₀ i with hiN | hiN
  · have hsum' : ∑ l ∈ Finset.Icc i j, a l = ∑ l ∈ Finset.Icc i j, (l + C) := by
      refine Finset.sum_congr rfl fun l hl => ?_
      rw [Finset.mem_Icc] at hl
      exact ha_ge l (by omega)
    rw [hsum'] at hsum
    have hmul : (j + 1 - i) * (i + j + 2 * C) = 2 ^ (2 * s + 2) := by
      have h2 := hof423_two_mul_sum_Icc_add i j C (by omega)
      rw [← hsum] at h2
      rw [show 2 * s + 2 = (2 * s + 1) + 1 by omega, pow_succ']
      omega
    rcases (show (j + 1 - i) % 2 = 1 ∨ (i + j + 2 * C) % 2 = 1 by omega) with hodd | hodd
    · have h1 := hof423_eq_one_of_odd_dvd_two_pow ⟨i + j + 2 * C, hmul.symm⟩ hodd
      omega
    · have h1 := hof423_eq_one_of_odd_dvd_two_pow ⟨j + 1 - i, by rw [mul_comm, hmul]⟩ hodd
      omega
  · rcases lt_or_ge j N₀ with hjN | hjN
    · have hsub : Finset.Icc i j ⊆ Finset.range N₀ := by
        intro l hl
        rw [Finset.mem_Icc] at hl
        rw [Finset.mem_range]
        omega
      have hle : ∑ l ∈ Finset.Icc i j, a l ≤ B_sum := Finset.sum_le_sum_of_subset hsub
      omega
    · rw [hof423_sum_Icc_split a hiN hjN] at hsum
      have htail : ∑ l ∈ Finset.Icc N₀ j, a l = ∑ l ∈ Finset.Icc N₀ j, (l + C) := by
        refine Finset.sum_congr rfl fun l hl => ?_
        rw [Finset.mem_Icc] at hl
        exact ha_ge l hl.1
      rw [htail] at hsum
      set S_i := ∑ l ∈ Finset.Icc i (N₀ - 1), a l
      have hSi_le : S_i ≤ B_sum := by
        refine Finset.sum_le_sum_of_subset fun l hl => ?_
        rw [Finset.mem_Icc] at hl
        rw [Finset.mem_range]
        omega
      have h2tail : 2 * ∑ l ∈ Finset.Icc N₀ j, (l + C) = (j + 1 - N₀) * (N₀ + j + 2 * C) :=
        hof423_two_mul_sum_Icc_add N₀ j C hjN
      have h2tail_z : (2 : ℤ) * (∑ l ∈ Finset.Icc N₀ j, (l + C) : ℤ) =
          ((j : ℤ) + 1 - N₀) * ((N₀ : ℤ) + j + 2 * C) := by
        have hcast : ((2 * ∑ l ∈ Finset.Icc N₀ j, (l + C) : ℕ) : ℤ) =
            (((j + 1 - N₀) * (N₀ + j + 2 * C) : ℕ) : ℤ) := congrArg Nat.cast h2tail
        push_cast [Nat.cast_sub (by omega : N₀ ≤ j + 1)] at hcast
        exact hcast
      have hsum_z : (2 : ℤ) ^ (2 * s + 1) =
          (S_i : ℤ) + (∑ l ∈ Finset.Icc N₀ j, (l + C) : ℤ) := by
        have hcast : ((2 ^ (2 * s + 1) : ℕ) : ℤ) =
            ((S_i + ∑ l ∈ Finset.Icc N₀ j, (l + C) : ℕ) : ℤ) := congrArg Nat.cast hsum
        push_cast at hcast
        exact hcast
      set u : ℤ := 2 * ((j : ℤ) + C) + 1
      set v : ℤ := (2 : ℤ) ^ (s + 2)
      set Y : ℤ := (N₀ : ℤ) + C
      have hpow_eq : (8 : ℤ) * (2 : ℤ) ^ (2 * s + 1) = v ^ 2 := by
        dsimp only [v]
        rw [show 2 * s + 1 = s + s + 1 by omega, pow_succ, pow_add, pow_add]
        ring
      have hfac : (u - v) * (u + v) = 4 * (Y * (Y - 1)) - 8 * (S_i : ℤ) + 1 := by
        have hsq : u ^ 2 - (8 : ℤ) * ((S_i : ℤ) + (∑ l ∈ Finset.Icc N₀ j, (l + C) : ℤ)) =
            4 * (Y * (Y - 1)) - 8 * (S_i : ℤ) + 1 := by
          dsimp only [u, Y]
          linear_combination -4 * h2tail_z
        rw [← hsum_z, hpow_eq] at hsq
        linear_combination hsq
      have hB_z : (B : ℤ) = 4 * (Y * Y) + 8 * (B_sum : ℤ) + 1 := by
        dsimp only [B, Y]
        push_cast
        ring
      exact hof423_case3_contradiction hfac
        (by dsimp only [u]; omega)
        (by positivity)
        (by dsimp only [Y]; omega)
        (Int.natCast_nonneg S_i)
        (Int.ofNat_le.2 hSi_le)
        hB_z
        (by dsimp only [v]; exact_mod_cast (show B < 2 ^ (s + 2) by omega))

end OpenProofs.Erdos423
