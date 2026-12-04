import FormalConjectures.ErdosProblems.«1204»
import OpenProofs.Lib.PrimeNumberTheorem

/-!
# `Erdos1204.erdos_1204.variants.A_upper`

Upstream: `Erdos1204.erdos_1204.variants.A_upper` (category research solved), `FormalConjectures/ErdosProblems/1204.lean` line 102.
Proof idea: Any `k`-element set `S` of primes strictly greater than `k` is admissible: primes
`p ≤ k` do not divide any `q ∈ S` (so `S` misses `0 mod p`), while primes `p > k` have `|S| = k < p`
(so `S` misses some residue class mod `p`). Using `OpenProofs.Lib.PrimeNumberTheorem.eventually_le_psi`
together with `Chebyshev.psi_le_primeCounting_mul_log'` and Chebyshev's upper bound
`Chebyshev.eventually_primeCounting_le`, we prove that for any fixed `t > 0` and `η > 0`, eventually
the interval `(k, ⌊(1 + η) * t * k * log k⌋]` contains at least `t * k + 1` primes. Setting
`t = 1` and `η = ε` yields a `k`-element admissible set of primes in `(k, (1 + ε) * k * log k]`.
-/

open Filter Asymptotics
open Erdos1204

namespace OpenProofs.Erdos1204

/-- Any `k`-element set of primes strictly greater than `k` is admissible. -/
theorem erdos1204_isAdmissible_primes_gt {k : ℕ} {S : Finset ℕ} (hcard : S.card = k)
    (hprime : ∀ a ∈ S, a.Prime ∧ k < a) : IsAdmissible S := by
  intro p hp
  have : NeZero p := ⟨hp.ne_zero⟩
  by_cases hpk : p ≤ k
  · refine ⟨0, fun a ha heq => ?_⟩
    have hdvd : p ∣ a := (ZMod.natCast_eq_zero_iff a p).mp heq
    have hpa : p = a := (Nat.prime_dvd_prime_iff_eq hp (hprime a ha).1).mp hdvd
    have hka : k < a := (hprime a ha).2
    omega
  · let img : Finset (ZMod p) := S.image fun a : ℕ => (a : ZMod p)
    have hlt : img.card < (Finset.univ : Finset (ZMod p)).card := by
      rw [Finset.card_univ, ZMod.card p]
      exact lt_of_le_of_lt Finset.card_image_le (by omega)
    have hex : ∃ r : ZMod p, r ∉ img := by
      by_contra hall
      push Not at hall
      exact not_le_of_gt hlt (Finset.card_le_card fun r _ => hall r)
    obtain ⟨r, hr⟩ := hex
    exact ⟨r, fun a ha heq => hr (Finset.mem_image.mpr ⟨a, ha, heq⟩)⟩

private lemma erdos1204_card_primes_Ioc {k m : ℕ} (hkm : k ≤ m) :
    ((Finset.Ioc k m).filter Nat.Prime).card + Nat.primeCounting k = Nat.primeCounting m := by
  rw [← Nat.primesLE_card_eq_primeCounting, ← Nat.primesLE_card_eq_primeCounting,
    Nat.primesLE_eq_filter_Ioc_zero, Nat.primesLE_eq_filter_Ioc_zero]
  have hdisj : Disjoint ((Finset.Ioc k m).filter Nat.Prime) ((Finset.Ioc 0 k).filter Nat.Prime) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hp1 hp2
    omega
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1
  ext p
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · rintro (⟨⟨_, hpm⟩, hp⟩ | ⟨⟨h0p, hpk⟩, hp⟩)
    · exact ⟨⟨hp.pos, hpm⟩, hp⟩
    · exact ⟨⟨h0p, hpk.trans hkm⟩, hp⟩
  · rintro ⟨⟨h0p, hpm⟩, hp⟩
    rcases le_or_gt p k with hpk | hkp
    · exact Or.inr ⟨⟨h0p, hpk⟩, hp⟩
    · exact Or.inl ⟨⟨hkp, hpm⟩, hp⟩

/-- By PNT, for any fixed `t > 0` and `η > 0`, eventually the interval
`(k, ⌊(1 + η) * t * k * log k⌋]` contains at least `t * k + 1` primes. -/
theorem erdos1204_eventually_primes_Ioc_ge {t η : ℝ} (ht : 0 < t) (hη : 0 < η) :
    ∀ᶠ k : ℕ in atTop,
      t * (k : ℝ) + 1 ≤
        (((Finset.Ioc k ⌊(1 + η) * t * (k : ℝ) * Real.log k⌋₊).filter Nat.Prime).card : ℝ) := by
  let δ : ℝ := η / (8 * (1 + η))
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hδ_lt : δ < 1 / 8 := by
    dsimp only [δ]
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hδ_ineq : (1 + 2 * δ) * (1 + δ) ≤ (1 - δ) * (1 + η) := by
    have h8 : δ * (8 * (1 + η)) = η := div_mul_cancel₀ η (by linarith)
    nlinarith
  let c : ℝ := (1 + η) * t
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  let X : ℕ → ℝ := fun k => c * (k : ℝ) * Real.log k
  have hlog_tend : Tendsto (fun k : ℕ => Real.log (k : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hge : ∀ᶠ k : ℕ in atTop, (k : ℝ) ≤ X k := by
    filter_upwards [hlog_tend.eventually_ge_atTop c⁻¹] with k hk
    dsimp only [X]
    have h1 : 1 ≤ c * Real.log k := by
      calc (1 : ℝ) = c * c⁻¹ := (mul_inv_cancel₀ hc_pos.ne').symm
        _ ≤ c * Real.log k := mul_le_mul_of_nonneg_left hk hc_pos.le
    calc (k : ℝ) = 1 * (k : ℝ) := (one_mul _).symm
      _ ≤ (c * Real.log k) * (k : ℝ) := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg k)
      _ = c * (k : ℝ) * Real.log k := by ring
  have hX_tend : Tendsto X atTop atTop :=
    tendsto_atTop_mono' atTop hge tendsto_natCast_atTop_atTop
  have hpsi := hX_tend.eventually (OpenProofs.Lib.PrimeNumberTheorem.eventually_le_psi hδ_pos)
  have hpi_up := tendsto_natCast_atTop_atTop.eventually
    (Chebyshev.eventually_primeCounting_le (show (0 : ℝ) < 1 by norm_num))
  let L₀ : ℝ := max 1 (max ((Real.log 4 + 1) / (δ * t))
    (2 * (Real.log c - Real.log (δ / 2)) / δ))
  filter_upwards [eventually_ge_atTop 2,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (1 / (δ * t)),
    hlog_tend.eventually_ge_atTop L₀, hpsi, hpi_up, hge]
    with k hk2 hk_big hlogL hpsi_k hpi_k hk_le_X
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hlog_pos : 0 < Real.log (k : ℝ) :=
    lt_of_lt_of_le one_pos ((le_max_left _ _).trans hlogL)
  have hlogX : Real.log (X k) ≤ (1 + δ) * Real.log (k : ℝ) := by
    have hlogX_eq : Real.log (X k) =
        Real.log c + Real.log (k : ℝ) + Real.log (Real.log (k : ℝ)) := by
      dsimp only [X]
      rw [Real.log_mul (mul_ne_zero hc_pos.ne' hk_pos.ne') hlog_pos.ne',
        Real.log_mul hc_pos.ne' hk_pos.ne']
    have hloglog : Real.log (Real.log (k : ℝ)) ≤
        (δ / 2) * Real.log (k : ℝ) - Real.log (δ / 2) := by
      have hsub := Real.log_le_sub_one_of_pos (show 0 < (δ / 2) * Real.log (k : ℝ) by positivity)
      rw [Real.log_mul (by positivity) hlog_pos.ne'] at hsub
      linarith
    have hL4 : 2 * (Real.log c - Real.log (δ / 2)) / δ ≤ Real.log (k : ℝ) :=
      (le_max_right _ _).trans ((le_max_right _ _).trans hlogL)
    have hconst : Real.log c - Real.log (δ / 2) ≤ (δ / 2) * Real.log (k : ℝ) := by
      have hmul := (div_le_iff₀ hδ_pos).mp hL4
      linarith
    linarith
  have hpi_X : (1 + 2 * δ) * t * (k : ℝ) ≤ (Nat.primeCounting ⌊X k⌋₊ : ℝ) := by
    have hpsi_le : Chebyshev.psi (X k) ≤ (Nat.primeCounting ⌊X k⌋₊ : ℝ) * Real.log (X k) :=
      Chebyshev.psi_le_primeCounting_mul_log' (X k)
    have hmul1 : (1 - δ) * X k ≤
        (Nat.primeCounting ⌊X k⌋₊ : ℝ) * ((1 + δ) * Real.log (k : ℝ)) :=
      calc (1 - δ) * X k
          ≤ Chebyshev.psi (X k) := hpsi_k
        _ ≤ (Nat.primeCounting ⌊X k⌋₊ : ℝ) * Real.log (X k) := hpsi_le
        _ ≤ (Nat.primeCounting ⌊X k⌋₊ : ℝ) * ((1 + δ) * Real.log (k : ℝ)) :=
            mul_le_mul_of_nonneg_left hlogX (Nat.cast_nonneg _)
    have hmul2 : ((1 - δ) * c * (k : ℝ)) * Real.log (k : ℝ) ≤
        ((Nat.primeCounting ⌊X k⌋₊ : ℝ) * (1 + δ)) * Real.log (k : ℝ) := by
      dsimp only [X] at hmul1
      linarith
    have hmul3 : (1 - δ) * c * (k : ℝ) ≤ (Nat.primeCounting ⌊X k⌋₊ : ℝ) * (1 + δ) :=
      le_of_mul_le_mul_right hmul2 hlog_pos
    have hmul4 : ((1 + 2 * δ) * t * (k : ℝ)) * (1 + δ) ≤
        (Nat.primeCounting ⌊X k⌋₊ : ℝ) * (1 + δ) := by
      have hstep := mul_le_mul_of_nonneg_right hδ_ineq (show 0 ≤ t * (k : ℝ) by positivity)
      dsimp only [c] at hmul3
      linarith
    exact le_of_mul_le_mul_right hmul4 (by linarith : (0 : ℝ) < 1 + δ)
  have hpi_k_le : (Nat.primeCounting k : ℝ) ≤ δ * t * (k : ℝ) := by
    rw [Nat.floor_natCast] at hpi_k
    have hL3 : (Real.log 4 + 1) / (δ * t) ≤ Real.log (k : ℝ) :=
      (le_max_left _ _).trans ((le_max_right _ _).trans hlogL)
    have h41 : Real.log 4 + 1 ≤ δ * t * Real.log (k : ℝ) := by
      have := (div_le_iff₀ (show 0 < δ * t by positivity)).mp hL3
      linarith
    have hdiv : (Real.log 4 + 1) * (k : ℝ) / Real.log (k : ℝ) ≤ δ * t * (k : ℝ) := by
      rw [div_le_iff₀ hlog_pos]
      have := mul_le_mul_of_nonneg_right h41 hk_pos.le
      linarith
    exact hpi_k.trans hdiv
  have h1_le : 1 ≤ δ * t * (k : ℝ) := by
    have := (div_le_iff₀ (show 0 < δ * t by positivity)).mp hk_big
    linarith
  have hcard_eq : (((Finset.Ioc k ⌊X k⌋₊).filter Nat.Prime).card : ℝ) +
      (Nat.primeCounting k : ℝ) = (Nat.primeCounting ⌊X k⌋₊ : ℝ) := by
    have hc := congrArg (Nat.cast (R := ℝ)) (erdos1204_card_primes_Ioc (Nat.le_floor hk_le_X))
    push_cast at hc
    exact hc
  change t * (k : ℝ) + 1 ≤ (((Finset.Ioc k ⌊X k⌋₊).filter Nat.Prime).card : ℝ)
  linarith

theorem erdos_1204.variants.A_upper :
    ∀ ε > (0 : ℝ), ∀ᶠ k : ℕ in atTop, (A k : ℝ) ≤ (1 + ε) * k * Real.log k := by
  intro ε hε
  filter_upwards [eventually_ge_atTop 2,
    erdos1204_eventually_primes_Ioc_ge one_pos hε] with k hk2 hcard
  rw [mul_one, one_mul] at hcard
  let m : ℕ := ⌊(1 + ε) * (k : ℝ) * Real.log k⌋₊
  have hm_ge : k ≤ ((Finset.Ioc k m).filter Nat.Prime).card := by
    have hle : (k : ℝ) ≤ (((Finset.Ioc k m).filter Nat.Prime).card : ℝ) := by linarith
    exact Nat.cast_le.mp hle
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hm_ge
  have hSprime : ∀ a ∈ S, a.Prime ∧ k < a := by
    intro a ha
    obtain ⟨hmem, hp⟩ := Finset.mem_filter.mp (hSsub ha)
    exact ⟨hp, (Finset.mem_Ioc.mp hmem).1⟩
  have hSle : ∀ a ∈ S, a ≤ m := fun a ha =>
    (Finset.mem_Ioc.mp (Finset.mem_filter.mp (hSsub ha)).1).2
  have hA_le : A k ≤ m :=
    _root_.Erdos1204.A_le hScard (erdos1204_isAdmissible_primes_gt hScard hSprime) hSle
  have hlog_nn : 0 ≤ Real.log (k : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ k by omega))
  exact (Nat.cast_le.mpr hA_le).trans (Nat.floor_le (by positivity))

end OpenProofs.Erdos1204
