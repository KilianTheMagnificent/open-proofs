import FormalConjectures.ErdosProblems.«241»
import OpenProofs.Results.Erdos.P44_erdos_44_variants_empty_start

/-!
# `Erdos241.erdos_241.variants.lower_bound`

Upstream: `Erdos241.erdos_241.variants.lower_bound` (category research solved), `FormalConjectures/ErdosProblems/241.lean` line 73.
Proof idea: Apply the Bose–Chowla (`r = 3`) construction `OpenProofs.Erdos44.boseChowla_exists`
together with short-interval primes `OpenProofs.Erdos44.exists_prime_in_ratio` at `x = N^{1/3}`:
for any `δ ∈ (0, 1)` and large `N`, pick a prime `p ∈ [(1 - δ) N^{1/3}, N^{1/3}]`, yielding
`A ⊆ {1, ..., p^3 - 1} ⊆ {1, ..., N}` of size `p` with distinct 3-fold multiset sums, so
`f N 3 ≥ p ≥ (1 - δ) N^{1/3}`. Setting `ε N = min (f N 3 / N^{1/3} - 1) 0` directly gives
`ε =o(1)` and `(1 + ε N) N^{1/3} ≤ f N 3` for all `N ≥ 1`.
-/

open Filter Finset
open scoped Asymptotics
open Erdos241

namespace OpenProofs.Erdos241

theorem erdos_241.variants.lower_bound :
    ∃ ε : ℕ → ℝ, ε =o[atTop] (fun _ ↦ (1 : ℝ)) ∧
    ∀ᶠ N in atTop, (1 + ε N) * (N : ℝ) ^ ((1 : ℝ) / 3) ≤ (f N 3 : ℝ) := by
  let ε : ℕ → ℝ := fun N => min ((f N 3 : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 3) - 1) 0
  refine ⟨ε, ?_, ?_⟩
  · rw [Asymptotics.isLittleO_iff]
    intro c hc
    let δ : ℝ := min c (1 / 2)
    have hδ0 : 0 < δ := lt_min hc (by norm_num)
    have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    obtain ⟨X, hX⟩ := eventually_atTop.mp (OpenProofs.Erdos44.exists_prime_in_ratio hδ0 hδ1)
    let K : ℕ := ⌈max X 1⌉₊
    refine eventually_atTop.mpr ⟨K ^ 3, fun N hN => ?_⟩
    have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := (le_max_right X 1).trans (Nat.le_ceil _)
    have hN_pos : (0 : ℝ) < (N : ℝ) := by
      have : (1 : ℝ) ≤ (K : ℝ) ^ 3 := one_le_pow₀ hK_ge1
      have hle : (K : ℝ) ^ 3 ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    let x : ℝ := (N : ℝ) ^ ((1 : ℝ) / 3)
    have hx_pos : 0 < x := Real.rpow_pos_of_pos hN_pos _
    have hx3 : x ^ 3 = (N : ℝ) := by
      dsimp only [x]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]
      norm_num
    have hx_ge : X ≤ x := by
      have hle : (K : ℝ) ^ 3 ≤ x ^ 3 := by rw [hx3]; exact_mod_cast hN
      have hKx : (K : ℝ) ≤ x := by
        by_contra hlt; push Not at hlt
        have hsq : x ^ 2 < (K : ℝ) ^ 2 := by nlinarith only [hlt, hx_pos]
        have : x ^ 3 < (K : ℝ) ^ 3 := by
          calc x ^ 3 = x ^ 2 * x := by ring
            _ < (K : ℝ) ^ 2 * x := mul_lt_mul_of_pos_right hsq hx_pos
            _ < (K : ℝ) ^ 2 * (K : ℝ) := mul_lt_mul_of_pos_left hlt (by positivity)
            _ = (K : ℝ) ^ 3 := by ring
        linarith
      exact (le_max_left X 1).trans ((Nat.le_ceil _).trans hKx)
    obtain ⟨p, hp, hp_lo, hp_hi⟩ := hX x hx_ge
    have hp3_le : p ^ 3 ≤ N := by
      have h1 : ((p ^ 3 : ℕ) : ℝ) ≤ (N : ℝ) := by
        push_cast; rw [← hx3]
        exact pow_le_pow_left₀ (Nat.cast_nonneg p) hp_hi 3
      exact_mod_cast h1
    obtain ⟨A, hAsub, hAcard, hAuniq⟩ := OpenProofs.Erdos44.boseChowla_exists hp (r := 3) (by omega)
    have hf_ge : p ≤ f N 3 := by
      classical
      rw [← hAcard]
      unfold f
      exact Finset.le_sup (f := Finset.card)
        (Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr (hAsub.trans (Finset.Icc_subset_Icc_right (by omega))), hAuniq⟩)
    have hf_geR : (1 - δ) * x ≤ (f N 3 : ℝ) := hp_lo.trans (by exact_mod_cast hf_ge)
    have hratio : -δ ≤ (f N 3 : ℝ) / x - 1 := by
      have := (le_div_iff₀ hx_pos).mpr hf_geR; linarith
    have hε_lo : -δ ≤ ε N := le_min hratio (by linarith)
    have hε_hi : ε N ≤ 0 := min_le_right _ _
    rw [Real.norm_eq_abs, abs_of_nonpos hε_hi, norm_one, mul_one]
    have hδc : δ ≤ c := min_le_left _ _
    linarith
  · refine eventually_atTop.mpr ⟨1, fun N hN => ?_⟩
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hx_pos : 0 < (N : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hN_pos _
    have hle : 1 + ε N ≤ (f N 3 : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 3) := by
      have : ε N ≤ (f N 3 : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 3) - 1 := min_le_left _ _
      linarith
    calc (1 + ε N) * (N : ℝ) ^ ((1 : ℝ) / 3)
        ≤ ((f N 3 : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 3)) * (N : ℝ) ^ ((1 : ℝ) / 3) :=
          mul_le_mul_of_nonneg_right hle hx_pos.le
      _ = (f N 3 : ℝ) := div_mul_cancel₀ _ hx_pos.ne'

end OpenProofs.Erdos241
