import FormalConjectures.ErdosProblems.«987»
import OpenProofs.Results.Erdos.P987_erdos_987_variants_sqrt_lower_bound

/-!
# `Erdos987.erdos_987.parts.i`

Upstream: `Erdos987.erdos_987.parts.i` (category research solved), `FormalConjectures/ErdosProblems/987.lean` line 73.
Proof idea: Immediate corollary of `OpenProofs.Erdos987.erdos_987.variants.sqrt_lower_bound`,
which gives `c > 0` such that `c * √k ≤ A x k` for infinitely many `k`. Since `c * √k → ∞`, for
every real `M` we have `(M : EReal) ≤ A x k` frequently in `atTop`, so
`(M : EReal) ≤ atTop.limsup (fun k => A x k)` for all `M : ℝ`, forcing the `limsup` to equal `⊤`.
-/

open Filter Finset Asymptotics
open scoped ExponentialSum
open Erdos987

namespace OpenProofs.Erdos987

theorem erdos_987.parts.i :
    ∀ (x : ℕ → ℝ) (_ : ∀ j : ℕ, x j ∈ Set.Ioo (0 : ℝ) 1),
      atTop.limsup (fun k : ℕ => A x k) = ⊤ := by
  intro x hx
  obtain ⟨c, hc, hfreq⟩ := OpenProofs.Erdos987.erdos_987.variants.sqrt_lower_bound x hx
  have hge : ∀ M : ℝ, (M : EReal) ≤ atTop.limsup (fun k : ℕ => A x k) := by
    intro M
    refine Filter.le_limsup_of_frequently_le' ?_
    let M' : ℝ := max M 0
    obtain ⟨K, hK⟩ := exists_nat_ge ((M' / c) ^ 2)
    have hev : ∀ᶠ k : ℕ in atTop, (M : EReal) ≤ ((c * Real.sqrt (k : ℝ) : ℝ) : EReal) := by
      rw [Filter.eventually_atTop]
      refine ⟨K, fun k hk => ?_⟩
      have hK_le : ((M' / c) ^ 2) ≤ (k : ℝ) := hK.trans (Nat.cast_le.mpr hk)
      have hM'_nonneg : 0 ≤ M' / c := div_nonneg (le_max_right M 0) hc.le
      have hsq : M' / c ≤ Real.sqrt (k : ℝ) := by
        rw [← Real.sqrt_sq hM'_nonneg]
        exact Real.sqrt_le_sqrt hK_le
      have hmul : M' ≤ c * Real.sqrt (k : ℝ) := by
        have h1 := (div_le_iff₀ hc).mp hsq
        linarith
      have hM_le : M ≤ c * Real.sqrt (k : ℝ) := (le_max_left M 0).trans hmul
      exact EReal.coe_le_coe_iff.mpr hM_le
    exact (hfreq.and_eventually hev).mono fun k ⟨h1, h2⟩ => h2.trans h1
  by_contra hne
  have hbot : atTop.limsup (fun k : ℕ => A x k) ≠ ⊥ := by
    intro h0
    have hle := hge 0
    rw [h0] at hle
    exact EReal.coe_ne_bot 0 (le_bot_iff.mp hle)
  set L : ℝ := (atTop.limsup (fun k : ℕ => A x k)).toReal
  have hcoe : (L : EReal) = atTop.limsup (fun k : ℕ => A x k) :=
    EReal.coe_toReal hne hbot
  have hle : ((L + 1 : ℝ) : EReal) ≤ atTop.limsup (fun k : ℕ => A x k) := hge (L + 1)
  rw [← hcoe, EReal.coe_le_coe_iff] at hle
  linarith

end OpenProofs.Erdos987
