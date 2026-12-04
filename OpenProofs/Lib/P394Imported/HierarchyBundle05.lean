import OpenProofs.Lib.P394Imported.HierarchyBundle04
import Mathlib.Data.Nat.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! MIT-licensed consecutive-product hierarchy; dependency-ordered source sections.
See the import provenance and license. -/

/- Source unit: DenominatorEulerLower.lean -/
section
/- Adapted from Will Blair, MIT License, commit4f915a323443bfb1709a6805a013812016dca88a.
   Original path: starfleet/erdos-394/Research/DenominatorEulerLower.lean.
   Local namespace and imports isolated; see README.md and LICENSE. -/

/-!
# Euler-product form of the global denominator lower bound
-/

open Nat Finset

namespace OpenProofs.Lib.P394Imported

/-- The floor-normalized contribution of one selected subset has exactly the
expected `1/(K^|T| ∏T)` scale, with an explicit absolute constant. -/
theorem selected_main_term_lower
    (T : Finset ℕ) (K C0 X : ℕ)
    (hK : 0 < K) (hC0 : 0 < C0)
    (hprime : ∀ p ∈ T, p.Prime)
    (hhorizon : 2 * (C0 * K ^ (T.card + 1)) ≤ primeProduct T)
    (hX : 64 * primeProduct T ≤ X) :
    (Real.log 2 * (X : ℝ) ^ 2 /
        (524288 * (C0 : ℝ) * (K : ℝ) * Real.log X)) *
        (∏ p ∈ T, (1 / ((K : ℝ) * (p : ℝ)))) ≤
      ((selectedHorizon K C0 T : ℕ) : ℝ) / 4 *
        (Real.log 2 * (selectedPrimeBase X T : ℝ) ^ 2 /
          (16 * Real.log (selectedPrimeBase X T))) := by
  let q := primeProduct T
  let Y := selectedHorizon K C0 T
  let N := selectedPrimeBase X T
  have hqposNat : 0 < q := by
    dsimp [q, primeProduct]
    exact Finset.prod_pos fun p hp ↦ (hprime p hp).pos
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hqposNat
  have hYlower : (q : ℝ) /
      (2 * ((C0 * K ^ (T.card + 1) : ℕ) : ℝ)) ≤ (Y : ℝ) := by
    dsimp [q, Y, selectedHorizon]
    exact horizon_floor_lower K C0 (primeProduct T) T.card hK hC0 hhorizon
  have hNlower : (X : ℝ) / (64 * (q : ℝ)) ≤ (N : ℝ) := by
    dsimp [q, N, selectedPrimeBase]
    exact primeBase_floor_lower X (primeProduct T) hqposNat hX
  have hNtwo : 2 ≤ N := by
    dsimp [N, selectedPrimeBase]
    apply (Nat.le_div_iff_mul_le (by positivity : 0 < 32 * primeProduct T)).2
    nlinarith
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlogN : 0 < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hNXnat : N ≤ X := by
    dsimp [N, selectedPrimeBase]
    exact Nat.div_le_self X (32 * primeProduct T)
  have hXtwo : 2 ≤ X := hNtwo.trans hNXnat
  have hlogX : 0 < Real.log (X : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hlogle : Real.log (N : ℝ) ≤ Real.log (X : ℝ) := by
    exact Real.strictMonoOn_log.monotoneOn hNpos
      (show (0 : ℝ) < X by exact_mod_cast (show 0 < X by omega))
      (by exact_mod_cast hNXnat)
  have hN2 : ((X : ℝ) / (64 * (q : ℝ))) ^ 2 ≤ (N : ℝ) ^ 2 := by
    exact pow_le_pow_left₀ (by positivity) hNlower 2
  have hY0 : 0 ≤ (Y : ℝ) := by positivity
  have hleftY0 : 0 ≤ (q : ℝ) /
      (2 * ((C0 * K ^ (T.card + 1) : ℕ) : ℝ)) := by positivity
  have hYN : ((q : ℝ) /
        (2 * ((C0 * K ^ (T.card + 1) : ℕ) : ℝ))) *
        ((X : ℝ) / (64 * (q : ℝ))) ^ 2 ≤
      (Y : ℝ) * (N : ℝ) ^ 2 :=
    mul_le_mul hYlower hN2 (by positivity) hY0
  have hYN0 : 0 ≤ (Y : ℝ) * (N : ℝ) ^ 2 := by positivity
  have hdiv : (((q : ℝ) /
        (2 * ((C0 * K ^ (T.card + 1) : ℕ) : ℝ))) *
        ((X : ℝ) / (64 * (q : ℝ))) ^ 2) / Real.log X ≤
      ((Y : ℝ) * (N : ℝ) ^ 2) / Real.log N := by
    calc
      (((q : ℝ) /
          (2 * ((C0 * K ^ (T.card + 1) : ℕ) : ℝ))) *
          ((X : ℝ) / (64 * (q : ℝ))) ^ 2) / Real.log X ≤
        ((Y : ℝ) * (N : ℝ) ^ 2) / Real.log X :=
          div_le_div_of_nonneg_right hYN hlogX.le
      _ ≤ ((Y : ℝ) * (N : ℝ) ^ 2) / Real.log N :=
        div_le_div_of_nonneg_left hYN0 hlogN hlogle
  have hscale : 0 ≤ Real.log 2 / 64 := by positivity
  have hscaled := mul_le_mul_of_nonneg_left hdiv hscale
  have hprod := prod_inv_K_prime_eq K T hK hprime
  dsimp [q, Y, N] at hscaled
  calc
    (Real.log 2 * (X : ℝ) ^ 2 /
        (524288 * (C0 : ℝ) * (K : ℝ) * Real.log X)) *
        (∏ p ∈ T, (1 / ((K : ℝ) * (p : ℝ)))) =
      Real.log 2 / 64 *
        (((primeProduct T : ℝ) /
          (2 * ((C0 * K ^ (T.card + 1) : ℕ) : ℝ))) *
          ((X : ℝ) / (64 * (primeProduct T : ℝ))) ^ 2 /
            Real.log X) := by
      rw [hprod]
      push_cast
      field_simp [show (K : ℝ) ≠ 0 by exact_mod_cast hK.ne',
        show (C0 : ℝ) ≠ 0 by exact_mod_cast hC0.ne',
        show (primeProduct T : ℝ) ≠ 0 by exact_mod_cast hqposNat.ne',
        hlogX.ne']
      ring
    _ ≤ Real.log 2 / 64 *
        (((selectedHorizon K C0 T : ℕ) : ℝ) *
          (selectedPrimeBase X T : ℝ) ^ 2 /
            Real.log (selectedPrimeBase X T)) := hscaled
    _ = ((selectedHorizon K C0 T : ℕ) : ℝ) / 4 *
        (Real.log 2 * (selectedPrimeBase X T : ℝ) ^ 2 /
          (16 * Real.log (selectedPrimeBase X T))) := by ring

/-- Once the injective selected-subset sum is available, floor bounds and
cardinality truncation convert it to a clean full Euler-product lower bound. -/
theorem denominatorEulerProduct_lower_of_selected_sum
    (P : Finset ℕ) (K C0 X S : ℕ)
    (hK : 0 < K) (hC0 : 0 < C0) (hXlog : 1 < X)
    (hprime : ∀ p ∈ P, p.Prime)
    (hhorizon : ∀ T ∈ denominatorSelectedSubsets P S,
      2 * (C0 * K ^ (T.card + 1)) ≤ primeProduct T)
    (hX : ∀ T ∈ denominatorSelectedSubsets P S,
      64 * primeProduct T ≤ X)
    (hcut : 4 * (∑ p ∈ P, (1 / ((K : ℝ) * (p : ℝ)))) ≤
      (S + 1 : ℝ))
    (hE4 : 4 ≤ ∏ p ∈ P, (1 + 1 / ((K : ℝ) * (p : ℝ))))
    (hselected :
      (∑ T ∈ denominatorSelectedSubsets P S,
        ((selectedHorizon K C0 T : ℕ) : ℝ) / 4 *
          (Real.log 2 * (selectedPrimeBase X T : ℝ) ^ 2 /
            (16 * Real.log (selectedPrimeBase X T)))) ≤
        ∑ n ∈ Finset.Icc 1 X, (t K n : ℝ)) :
    (Real.log 2 * (X : ℝ) ^ 2 /
        (1048576 * (C0 : ℝ) * (K : ℝ) * Real.log X)) *
      (∏ p ∈ P, (1 + 1 / ((K : ℝ) * (p : ℝ)))) ≤
        ∑ n ∈ Finset.Icc 1 X, (t K n : ℝ) := by
  let A : ℝ := Real.log 2 * (X : ℝ) ^ 2 /
    (524288 * (C0 : ℝ) * (K : ℝ) * Real.log X)
  let E : ℝ := ∏ p ∈ P, (1 + 1 / ((K : ℝ) * (p : ℝ)))
  let B : ℝ := ∑ T ∈ denominatorSelectedSubsets P S,
    ∏ p ∈ T, (1 / ((K : ℝ) * (p : ℝ)))
  have hlogX : 0 < Real.log (X : ℝ) :=
    Real.log_pos (by exact_mod_cast hXlog)
  have hA0 : 0 ≤ A := by dsimp [A]; positivity
  have hx0 : ∀ p ∈ P, 0 ≤ (1 / ((K : ℝ) * (p : ℝ))) := by
    intro p hp
    positivity
  have htrunc := two_mul_euler_le_four_mul_nonemptyBoundedSubsetWeight
    P S (fun p ↦ 1 / ((K : ℝ) * (p : ℝ))) hx0 hcut hE4
  have hEB : E / 2 ≤ B := by
    dsimp [E, B, denominatorSelectedSubsets] at htrunc ⊢
    nlinarith
  have hAB : (A / 2) * E ≤ A * B := by
    calc
      (A / 2) * E = A * (E / 2) := by ring
      _ ≤ A * B := mul_le_mul_of_nonneg_left hEB hA0
  have hterm : ∀ T ∈ denominatorSelectedSubsets P S,
      A * (∏ p ∈ T, (1 / ((K : ℝ) * (p : ℝ)))) ≤
        ((selectedHorizon K C0 T : ℕ) : ℝ) / 4 *
          (Real.log 2 * (selectedPrimeBase X T : ℝ) ^ 2 /
            (16 * Real.log (selectedPrimeBase X T))) := by
    intro T hT
    dsimp [A]
    exact selected_main_term_lower T K C0 X hK hC0
      (fun p hp ↦ hprime p
        ((mem_denominatorSelectedSubsets_iff.mp hT).1 hp))
      (hhorizon T hT) (hX T hT)
  have hsum : A * B ≤
      ∑ T ∈ denominatorSelectedSubsets P S,
        ((selectedHorizon K C0 T : ℕ) : ℝ) / 4 *
          (Real.log 2 * (selectedPrimeBase X T : ℝ) ^ 2 /
            (16 * Real.log (selectedPrimeBase X T))) := by
    dsimp [B]
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hterm
  calc
    (Real.log 2 * (X : ℝ) ^ 2 /
        (1048576 * (C0 : ℝ) * (K : ℝ) * Real.log X)) *
      (∏ p ∈ P, (1 + 1 / ((K : ℝ) * (p : ℝ)))) =
        (A / 2) * E := by dsimp [A, E]; ring
    _ ≤ A * B := hAB
    _ ≤ _ := hsum.trans hselected

end OpenProofs.Lib.P394Imported
end

/- Source unit: GeneralEulerInterval.lean -/
section
/- Adapted from Will Blair, MIT License, commit4f915a323443bfb1709a6805a013812016dca88a.
   Original path: starfleet/erdos-394/Research/GeneralEulerInterval.lean.
   Local namespace and imports isolated; see README.md and LICENSE. -/

/-!
# Sharp Euler comparisons on a moving prime interval
-/

open Nat Finset

namespace OpenProofs.Lib.P394Imported

/-- If the Euler density up to the lower endpoint has any positive lower
bound `C`, F-080 gives a sharp upper bound for the density on `(z,y]`. -/
theorem primeInterval_euler_le_inv_mul_log
    {z y : ℕ} (hz : 0 < z) (hzy : z ≤ y) {C : ℝ} (hC : 0 < C)
    (hlower : C ≤ localEulerProduct z.primesLE (fun p ↦ 1 / (p : ℝ))) :
    localEulerProduct (primeInterval z y) (fun p ↦ 1 / (p : ℝ)) ≤
      1 / (C * Real.log (y + 1 : ℕ)) := by
  have hy : 0 < y := hz.trans_le hzy
  have hsub : z.primesLE ⊆ y.primesLE := Nat.primesLE_mono hzy
  have hsplit := localEulerProduct_mul_sdiff
    y.primesLE z.primesLE hsub (fun p ↦ 1 / (p : ℝ))
  have hinterval : y.primesLE \ z.primesLE = primeInterval z y := rfl
  rw [hinterval] at hsplit
  have hyEuler := primeEuler_le_inv_log_add_one hy
  have hlogpos : 0 < Real.log (y + 1 : ℕ) :=
    Real.log_pos (by exact_mod_cast (show 1 < y + 1 by omega))
  have hVint0 : 0 ≤ localEulerProduct (primeInterval z y)
      (fun p ↦ 1 / (p : ℝ)) := by
    apply localEulerProduct_nonneg
    · intro p hp; positivity
    · intro p hp
      have hpprime := (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1).2
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hpprime.pos
      exact (div_le_one hp0).2 (by exact_mod_cast hpprime.one_le)
  have hmul : C * localEulerProduct (primeInterval z y)
      (fun p ↦ 1 / (p : ℝ)) ≤ 1 / Real.log (y + 1 : ℕ) := by
    calc
      C * localEulerProduct (primeInterval z y) (fun p ↦ 1 / (p : ℝ)) ≤
        localEulerProduct z.primesLE (fun p ↦ 1 / (p : ℝ)) *
          localEulerProduct (primeInterval z y) (fun p ↦ 1 / (p : ℝ)) :=
        mul_le_mul_of_nonneg_right hlower hVint0
      _ = localEulerProduct y.primesLE (fun p ↦ 1 / (p : ℝ)) := hsplit
      _ ≤ 1 / Real.log (y + 1 : ℕ) := hyEuler
  rw [le_div_iff₀ (mul_pos hC hlogpos)]
  calc
    localEulerProduct (primeInterval z y) (fun p ↦ 1 / (p : ℝ)) *
        (C * Real.log (y + 1 : ℕ)) =
      (C * localEulerProduct (primeInterval z y) (fun p ↦ 1 / (p : ℝ))) *
        Real.log (y + 1 : ℕ) := by ring
    _ ≤ (1 / Real.log (y + 1 : ℕ)) * Real.log (y + 1 : ℕ) :=
      mul_le_mul_of_nonneg_right hmul hlogpos.le
    _ = 1 := by field_simp

/-- Powered sharp numerator decay on `(z,y]`. -/
theorem primeInterval_combinedEuler_pow_le
    (K : ℕ) (hK : 0 < K) {z y : ℕ} (hz : 0 < z) (hzy : z ≤ y)
    {C : ℝ} (hC : 0 < C)
    (hlower : C ≤ localEulerProduct z.primesLE (fun p ↦ 1 / (p : ℝ))) :
    (localEulerProduct (primeInterval z y) (fun p ↦ 1 / (p : ℝ)) *
      ∏ p ∈ primeInterval z y, (1 + (1 / (p : ℝ)) / (K : ℝ))) ^ K ≤
      (1 / (C * Real.log (y + 1 : ℕ))) ^ (K - 1) := by
  have hbase := combinedEulerProduct_pow_le K hK (primeInterval z y)
    (fun p ↦ 1 / (p : ℝ)) (fun p hp ↦ by positivity) (fun p hp ↦ by
      have hpprime := (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1).2
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hpprime.pos
      exact (div_le_one hp0).2 (by exact_mod_cast hpprime.one_le))
  apply hbase.trans
  apply pow_le_pow_left₀
  · apply localEulerProduct_nonneg
    · intro p hp; positivity
    · intro p hp
      have hpprime := (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1).2
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hpprime.pos
      exact (div_le_one hp0).2 (by exact_mod_cast hpprime.one_le)
  · exact primeInterval_euler_le_inv_mul_log hz hzy hC hlower

/-- Powered denominator growth on `(z,y]`, with exponent `2/(2K+1)`. -/
theorem one_le_primeInterval_denominatorEuler_bound
    (K : ℕ) (hK : 0 < K) {z y : ℕ}
    (hzlarge : 2 * (2 * K + 1) ≤ z) (hzy : z ≤ y)
    {C : ℝ} (hC : 0 < C)
    (hlower : C ≤ localEulerProduct z.primesLE (fun p ↦ 1 / (p : ℝ))) :
    1 ≤ (1 / (C * Real.log (y + 1 : ℕ))) ^ 2 *
      (∏ p ∈ primeInterval z y,
        (1 + (1 / (p : ℝ)) / (K : ℝ))) ^ (2 * K + 1) := by
  have hz : 0 < z := by omega
  let V := localEulerProduct (primeInterval z y) (fun p ↦ 1 / (p : ℝ))
  let E := ∏ p ∈ primeInterval z y, (1 + (1 / (p : ℝ)) / (K : ℝ))
  have hlocal := one_le_denominatorEulerProduct K hK (primeInterval z y)
    (fun p ↦ 1 / (p : ℝ)) (fun p hp ↦ by positivity) (fun p hp ↦ by
      have hpprime := (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1).2
      have hpz : z < p := by
        exact lt_of_not_ge (fun h ↦ (Finset.mem_sdiff.mp hp).2
          (Nat.mem_primesLE.mpr ⟨h, hpprime⟩))
      have hpR : (0 : ℝ) < p := by exact_mod_cast hpprime.pos
      rw [show 2 * (2 * K + 1 : ℕ) * (1 / (p : ℝ)) =
          ((2 * (2 * K + 1 : ℕ) : ℕ) : ℝ) / p by push_cast; ring]
      exact (div_le_one hpR).2 (by exact_mod_cast hzlarge.trans hpz.le))
  have hVle : V ≤ 1 / (C * Real.log (y + 1 : ℕ)) := by
    dsimp [V]
    exact primeInterval_euler_le_inv_mul_log hz hzy hC hlower
  have hV0 : 0 ≤ V := by
    dsimp [V]
    apply localEulerProduct_nonneg
    · intro p hp; positivity
    · intro p hp
      have hpprime := (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1).2
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hpprime.pos
      exact (div_le_one hp0).2 (by exact_mod_cast hpprime.one_le)
  have hE0 : 0 ≤ E := by dsimp [E]; positivity
  have hpowV : V ^ 2 ≤ (1 / (C * Real.log (y + 1 : ℕ))) ^ 2 :=
    pow_le_pow_left₀ hV0 hVle 2
  exact hlocal.trans (mul_le_mul_of_nonneg_right hpowV (pow_nonneg hE0 _))

end OpenProofs.Lib.P394Imported
end

/- Source unit: EulerGapAlgebra.lean -/
section
/- Adapted from Will Blair, MIT License, commit4f915a323443bfb1709a6805a013812016dca88a.
   Original path: starfleet/erdos-394/Research/EulerGapAlgebra.lean.
   Local namespace and imports isolated; see README.md and LICENSE. -/

/-!
# Exact powered algebra for the hierarchy exponent gap
-/

open Nat Finset

namespace OpenProofs.Lib.P394Imported

/-- Combining the sharp numerator power and denominator power gains leaves
exactly one extra power of the common Euler-density bound. -/
theorem hierarchy_euler_ratio_pow_le
    (K : ℕ) (A B E : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hE : 0 < E)
    (hnum : A ^ (K + 1) ≤ B ^ K)
    (hden : 1 ≤ B ^ 2 * E ^ (2 * K + 1)) :
    (A / E) ^ ((K + 1) * (2 * K + 1)) ≤
      B ^ ((K + 1) * (2 * K + 1) + 1) := by
  let a := K + 1
  let b := 2 * K + 1
  have ha : 0 < a := by dsimp [a]; omega
  have hb : 0 < b := by dsimp [b]; omega
  have hEpow : 0 < E ^ b := pow_pos hE b
  have hinv : (1 / E) ^ b ≤ B ^ 2 := by
    rw [one_div_pow]
    calc
      1 / E ^ b ≤ (B ^ 2 * E ^ b) / E ^ b :=
        div_le_div_of_nonneg_right hden hEpow.le
      _ = B ^ 2 := by field_simp
  have hnum' : A ^ a ≤ B ^ K := by simpa [a] using hnum
  have hnumPow : (A ^ a) ^ b ≤ (B ^ K) ^ b := by
    exact pow_le_pow_left₀ (pow_nonneg hA a) hnum' b
  have hinvPow : ((1 / E) ^ b) ^ a ≤ (B ^ 2) ^ a := by
    exact pow_le_pow_left₀ (by positivity) hinv a
  have hmul := mul_le_mul hnumPow hinvPow (by positivity) (by positivity)
  have hinvReorder : ((E⁻¹) ^ b) ^ a = (E⁻¹) ^ (a * b) := by
    rw [← pow_mul]
    congr 1
    exact Nat.mul_comm b a
  calc
    (A / E) ^ ((K + 1) * (2 * K + 1)) =
        (A ^ a) ^ b * ((1 / E) ^ b) ^ a := by
      change (A / E) ^ (a * b) =
        (A ^ a) ^ b * ((1 / E) ^ b) ^ a
      simp only [one_div]
      rw [div_eq_mul_inv, mul_pow, pow_mul A a b, ← hinvReorder]
    _ ≤ (B ^ K) ^ b * (B ^ 2) ^ a := hmul
    _ = B ^ ((K + 1) * (2 * K + 1) + 1) := by
      rw [← pow_mul, ← pow_mul, ← pow_add]
      congr 1
      dsimp [a, b]
      ring

/-- Prime-interval specialization: the ratio of the `(K+1)`-block numerator
Euler factor to the `K`-block denominator Euler factor has an extra powered
saving in the interval-density upper bound. -/
theorem primeInterval_hierarchy_euler_ratio_pow_le
    (K : ℕ) (hK : 0 < K) {z y : ℕ}
    (hzlarge : 2 * (2 * K + 1) ≤ z) (hzy : z ≤ y)
    {C : ℝ} (hC : 0 < C)
    (hlower : C ≤ localEulerProduct z.primesLE (fun p ↦ 1 / (p : ℝ))) :
    let V := localEulerProduct (primeInterval z y) (fun p ↦ 1 / (p : ℝ))
    let A := V * ∏ p ∈ primeInterval z y,
      (1 + (1 / (p : ℝ)) / ((K + 1 : ℕ) : ℝ))
    let E := ∏ p ∈ primeInterval z y,
      (1 + (1 / (p : ℝ)) / (K : ℝ))
    let B := 1 / (C * Real.log (y + 1 : ℕ))
    (A / E) ^ ((K + 1) * (2 * K + 1)) ≤
      B ^ ((K + 1) * (2 * K + 1) + 1) := by
  dsimp only
  let V := localEulerProduct (primeInterval z y) (fun p ↦ 1 / (p : ℝ))
  let A := V * ∏ p ∈ primeInterval z y,
    (1 + (1 / (p : ℝ)) / ((K + 1 : ℕ) : ℝ))
  let E := ∏ p ∈ primeInterval z y,
    (1 + (1 / (p : ℝ)) / (K : ℝ))
  let B := 1 / (C * Real.log (y + 1 : ℕ))
  have hz : 0 < z := by omega
  have hy : 0 < y := hz.trans_le hzy
  have hlogy : 0 < Real.log (y + 1 : ℕ) :=
    Real.log_pos (by exact_mod_cast (show 1 < y + 1 by omega))
  have hA0 : 0 ≤ A := by
    dsimp [A, V]
    apply mul_nonneg
    · apply localEulerProduct_nonneg
      · intro p hp; positivity
      · intro p hp
        have hpprime := (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1).2
        have hp0 : (0 : ℝ) < p := by exact_mod_cast hpprime.pos
        exact (div_le_one hp0).2 (by exact_mod_cast hpprime.one_le)
    · positivity
  have hB0 : 0 ≤ B := by dsimp [B]; positivity
  have hEpos : 0 < E := by dsimp [E]; positivity
  have hnum : A ^ (K + 1) ≤ B ^ K := by
    dsimp [A, B, V]
    exact primeInterval_combinedEuler_pow_le (K + 1) (by omega)
      (by omega) hzy hC hlower
  have hden : 1 ≤ B ^ 2 * E ^ (2 * K + 1) := by
    dsimp [B, E]
    exact one_le_primeInterval_denominatorEuler_bound K hK
      hzlarge hzy hC hlower
  exact hierarchy_euler_ratio_pow_le K A B E hA0 hB0 hEpos hnum hden

end OpenProofs.Lib.P394Imported
end

/- Source unit: EndpointEulerLower.lean -/
section
/- Adapted from Will Blair, MIT License, commit4f915a323443bfb1709a6805a013812016dca88a.
   Original path: starfleet/erdos-394/Research/EndpointEulerLower.lean.
   Local namespace and imports isolated; see README.md and LICENSE. -/

/-!
# A polynomial lower bound for the Euler density at a geometric endpoint
-/

open Nat Finset Filter

namespace OpenProofs.Lib.P394Imported

lemma primeEulerProduct_pos (N : ℕ) :
    0 < localEulerProduct N.primesLE (fun p : ℕ ↦ 1 / (p : ℝ)) := by
  unfold localEulerProduct
  apply Finset.prod_pos
  intro p hp
  have hpprime := (Nat.mem_primesLE.mp hp).2
  have hpR : (1 : ℝ) < p := by exact_mod_cast hpprime.one_lt
  exact sub_pos.mpr ((div_lt_one (show (0 : ℝ) < p by positivity)).2 hpR)

/-- From one fixed geometric endpoint onward, the full prime Euler density has
a fixed positive constant times `exp(-24(1+log J))` as a lower bound. -/
theorem exists_geometric_endpoint_primeEuler_lower :
    ∃ J0 : ℕ, ∃ c : ℝ, 0 < J0 ∧ 0 < c ∧
      ∀ J : ℕ, J0 ≤ J →
        c * Real.exp (-24 * (1 + Real.log J)) ≤
          localEulerProduct (16 ^ J).primesLE (fun p : ℕ ↦ 1 / (p : ℝ)) := by
  obtain ⟨J0, hJ0, hinterval⟩ := exists_geometric_localEulerProduct_lower
  let c := localEulerProduct (16 ^ J0).primesLE (fun p : ℕ ↦ 1 / (p : ℝ))
  refine ⟨J0, c, hJ0, ?_, ?_⟩
  · dsimp [c]
    exact primeEulerProduct_pos (16 ^ J0)
  · intro J hJ
    have hpow : 16 ^ J0 ≤ 16 ^ J := Nat.pow_le_pow_right (by omega) hJ
    have hsplit := localEulerProduct_mul_sdiff
      (16 ^ J).primesLE (16 ^ J0).primesLE (Nat.primesLE_mono hpow)
      (fun p : ℕ ↦ 1 / (p : ℝ))
    have hlow := hinterval J hJ
    have hc0 : 0 ≤ c := (primeEulerProduct_pos (16 ^ J0)).le
    have hmul := mul_le_mul_of_nonneg_left hlow hc0
    dsimp [c] at hmul ⊢
    rw [← hsplit]
    exact hmul

/-- The exponential expression in the preceding endpoint bound is exactly a
constant times the reciprocal twenty-fourth power. -/
theorem exp_neg_twentyfour_one_add_log_eq (x : ℝ) (hx : 0 < x) :
    Real.exp (-24 * (1 + Real.log x)) =
      Real.exp (-24) / x ^ (24 : ℕ) := by
  have hden : Real.exp ((24 : ℝ) * Real.log x) = x ^ (24 : ℕ) := by
    calc
      Real.exp ((24 : ℝ) * Real.log x) =
          (Real.exp (Real.log x)) ^ (24 : ℕ) := by
        simpa using Real.exp_nat_mul (Real.log x) 24
      _ = x ^ (24 : ℕ) := by rw [Real.exp_log hx]
  rw [show -24 * (1 + Real.log x) =
      (-24 : ℝ) - (24 : ℝ) * Real.log x by ring,
    Real.exp_sub, hden]

end OpenProofs.Lib.P394Imported
end

/- Source unit: HierarchyParameters.lean -/
section
/- Adapted from Will Blair, MIT License, commit4f915a323443bfb1709a6805a013812016dca88a.
   Original path: starfleet/erdos-394/Research/HierarchyParameters.lean.
   Local namespace and imports isolated; see README.md and LICENSE. -/

/-!
# Sparse polynomial grid for the adjacent-block hierarchy
-/

open Nat Finset Filter Asymptotics
open scoped Topology

namespace OpenProofs.Lib.P394Imported

/-- Integer degree in the exact powered Euler gap. -/
def hierarchyGapDegree (K : ℕ) : ℕ := (K + 1) * (2 * K + 1)

/-- A deliberately generous polynomial scale, leaving room for every endpoint
and finite-sieve loss. -/
def hierarchyScaleDegree (K : ℕ) : ℕ :=
  1000 * (hierarchyGapDegree K + 1)

/-- Exponent of the global power-of-sixteen cutoff. -/
def hierarchyGlobalExponent (K j : ℕ) : ℕ :=
  j ^ hierarchyScaleDegree K

/-- Exponent of the lower medium-prime endpoint. -/
def hierarchyLowerExponent (_K j : ℕ) : ℕ := j ^ 2

/-- Exponent of the upper medium-prime endpoint. -/
def hierarchyUpperExponent (K j : ℕ) : ℕ :=
  j ^ (hierarchyScaleDegree K - 4)

/-- Global cutoff and medium-prime endpoints. -/
def hierarchyX (K j : ℕ) : ℕ := 16 ^ hierarchyGlobalExponent K j
def hierarchyZ (K j : ℕ) : ℕ := 16 ^ hierarchyLowerExponent K j
def hierarchyY (K j : ℕ) : ℕ := 16 ^ hierarchyUpperExponent K j

/-- Root-box auxiliary height, shifted-bad dilution, and common truncation
order. -/
def hierarchyRootHeight (_K j : ℕ) : ℕ := 16 ^ j
def hierarchyDilution (_K j : ℕ) : ℕ := j ^ 60
noncomputable def hierarchyOrder (K j : ℕ) : ℕ :=
  geometricBrunOrder (hierarchyUpperExponent K j)

lemma hierarchyGapDegree_pos (K : ℕ) : 0 < hierarchyGapDegree K := by
  unfold hierarchyGapDegree
  positivity

lemma hierarchyScaleDegree_ge_thousand (K : ℕ) :
    1000 ≤ hierarchyScaleDegree K := by
  unfold hierarchyScaleDegree
  have h := hierarchyGapDegree_pos K
  nlinarith

lemma hierarchyScaleDegree_sub_four_pos (K : ℕ) :
    0 < hierarchyScaleDegree K - 4 := by
  have h := hierarchyScaleDegree_ge_thousand K
  omega

lemma hierarchyOrder_even (K j : ℕ) : Even (hierarchyOrder K j) :=
  geometricBrunOrder_even _

lemma hierarchyLower_le_upper_exponent (K : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    hierarchyLowerExponent K j ≤ hierarchyUpperExponent K j := by
  unfold hierarchyLowerExponent hierarchyUpperExponent
  apply Nat.pow_le_pow_right hj
  have h := hierarchyScaleDegree_ge_thousand K
  omega

lemma hierarchyZ_le_Y (K : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    hierarchyZ K j ≤ hierarchyY K j := by
  unfold hierarchyZ hierarchyY
  exact Nat.pow_le_pow_right (by omega)
    (hierarchyLower_le_upper_exponent K hj)

lemma hierarchyUpper_lt_global_exponent (K : ℕ) {j : ℕ} (hj : 2 ≤ j) :
    hierarchyUpperExponent K j < hierarchyGlobalExponent K j := by
  unfold hierarchyUpperExponent hierarchyGlobalExponent
  apply Nat.pow_lt_pow_right hj
  have h := hierarchyScaleDegree_ge_thousand K
  omega

set_option maxRecDepth 10000 in
/-- Although the upper endpoint exponent has enormous fixed degree, its
logarithmic Brun order is eventually below the grid variable itself. -/
theorem eventually_hierarchyOrder_le (K : ℕ) :
    ∀ᶠ j : ℕ in atTop, hierarchyOrder K j ≤ j := by
  let D := hierarchyScaleDegree K
  have hD1000 : 1000 ≤ D := hierarchyScaleDegree_ge_thousand K
  have hDposR : (0 : ℝ) < D := by positivity
  have heps : (0 : ℝ) < 1 / (1000 * (D : ℝ)) := by positivity
  have hsmallR := Real.isLittleO_log_id_atTop.bound heps
  have hsmall := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hsmallR
  filter_upwards [eventually_ge_atTop 1000, hsmall] with j hj hlog
  have hjpos : (0 : ℝ) < j := by positivity
  have hlog0 : 0 ≤ Real.log (j : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ j by omega))
  simp only [id_eq, Real.norm_eq_abs, abs_of_nonneg hjpos.le,
    abs_of_nonneg hlog0] at hlog
  have hlogJ : Real.log (hierarchyUpperExponent K j : ℕ) =
      (D - 4 : ℕ) * Real.log (j : ℝ) := by
    dsimp [hierarchyUpperExponent, D]
    rw [Nat.cast_pow, Real.log_pow]
  have harg0 : 0 ≤ 100 *
      (1 + Real.log (hierarchyUpperExponent K j : ℕ)) := by
    have : 0 ≤ Real.log (hierarchyUpperExponent K j : ℕ) :=
      Real.log_nonneg (by exact_mod_cast
        (show 1 ≤ hierarchyUpperExponent K j by
          unfold hierarchyUpperExponent
          exact Nat.one_le_pow _ _ (by omega)))
    positivity
  have hceil := Nat.ceil_lt_add_one harg0
  have hRcast : (hierarchyOrder K j : ℝ) <
      200 * (1 + Real.log (hierarchyUpperExponent K j : ℕ)) + 2 := by
    unfold hierarchyOrder geometricBrunOrder
    push_cast
    nlinarith
  have hDsub : ((D - 4 : ℕ) : ℝ) ≤ (D : ℝ) := by exact_mod_cast Nat.sub_le D 4
  have hlogBound : (D : ℝ) * Real.log j ≤ (j : ℝ) / 1000 := by
    have := mul_le_mul_of_nonneg_left hlog hDposR.le
    field_simp at this ⊢
    nlinarith
  have hRj : (hierarchyOrder K j : ℝ) ≤ (j : ℝ) := by
    rw [hlogJ] at hRcast
    have hsublog : ((D - 4 : ℕ) : ℝ) * Real.log j ≤
        (D : ℝ) * Real.log j :=
      mul_le_mul_of_nonneg_right hDsub hlog0
    have hjR : (1000 : ℝ) ≤ j := by exact_mod_cast hj
    nlinarith
  exact_mod_cast hRj

end OpenProofs.Lib.P394Imported
end

/- Source unit: DenseHierarchyParameters.lean -/
section
/- Adapted from Will Blair, MIT License, commit4f915a323443bfb1709a6805a013812016dca88a.
   Original path: starfleet/erdos-394/Research/DenseHierarchyParameters.lean.
   Local namespace and imports isolated; see README.md and LICENSE. -/

/-!
# Dense power-of-sixteen parameters for the hierarchy
-/

open Nat Finset Filter Asymptotics
open scoped Topology

namespace OpenProofs.Lib.P394Imported

/-- Binary logarithmic scale attached to the dense grid exponent. -/
def denseHierarchyLog (N : ℕ) : ℕ := Nat.log 2 N

/-- Medium-prime exponents and the corresponding arithmetic parameters. -/
def denseLowerExponent (N : ℕ) : ℕ := denseHierarchyLog N ^ 2
def denseUpperExponent (N : ℕ) : ℕ :=
  N / denseHierarchyLog N ^ 4
def denseHierarchyX (N : ℕ) : ℕ := 16 ^ N
def denseHierarchyZ (N : ℕ) : ℕ := 16 ^ denseLowerExponent N
def denseHierarchyY (N : ℕ) : ℕ := 16 ^ denseUpperExponent N
def denseRootHeight (N : ℕ) : ℕ := 16 ^ denseHierarchyLog N
def denseDilution (N : ℕ) : ℕ := denseHierarchyLog N ^ 60
noncomputable def denseHierarchyOrder (N : ℕ) : ℕ :=
  geometricBrunOrder (denseUpperExponent N)

lemma denseHierarchyOrder_even (N : ℕ) : Even (denseHierarchyOrder N) :=
  geometricBrunOrder_even _

/-- Binary logarithm tends to infinity. -/
theorem tendsto_denseHierarchyLog_atTop :
    Tendsto denseHierarchyLog atTop atTop := by
  apply Filter.tendsto_atTop.mpr
  intro b
  filter_upwards [eventually_ge_atTop (2 ^ b)] with N hN
  unfold denseHierarchyLog
  exact Nat.le_log_of_pow_le (by norm_num) hN

/-- Every fixed polynomial is eventually dominated by `2^h`. -/
theorem eventually_nat_pow_le_two_pow (a : ℕ) :
    ∀ᶠ h : ℕ in atTop, h ^ a ≤ 2 ^ h := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsmallR := (isLittleO_pow_exp_pos_mul_atTop a hlog2).bound
    (by norm_num : (0 : ℝ) < 1)
  have hsmall := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hsmallR
  filter_upwards [hsmall] with h hh
  simp only [Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ h ^ a),
    one_mul, abs_of_pos (Real.exp_pos _)] at hh
  have hexp : Real.exp (Real.log 2 * (h : ℝ)) = ((2 ^ h : ℕ) : ℝ) := by
    rw [mul_comm]
    calc
      Real.exp ((h : ℝ) * Real.log 2) =
          (Real.exp (Real.log 2)) ^ h := Real.exp_nat_mul _ _
      _ = (2 : ℝ) ^ h := by rw [Real.exp_log (by norm_num)]
      _ = ((2 ^ h : ℕ) : ℝ) := by norm_num
  rw [hexp] at hh
  exact_mod_cast hh

/-- Along the dense exponent `N`, every fixed power of its binary logarithm
is eventually at most `N`. -/
theorem eventually_denseLog_pow_le (a : ℕ) :
    ∀ᶠ N : ℕ in atTop, denseHierarchyLog N ^ a ≤ N := by
  have hpoly := tendsto_denseHierarchyLog_atTop.eventually
    (eventually_nat_pow_le_two_pow a)
  filter_upwards [eventually_gt_atTop 0, hpoly] with N hN hpow
  exact hpow.trans (Nat.pow_log_le_self 2 hN.ne')

/-- The lower medium-prime exponent lies below the upper one eventually. -/
theorem eventually_denseLower_le_upper :
    ∀ᶠ N : ℕ in atTop,
      denseLowerExponent N ≤ denseUpperExponent N := by
  have h6 := eventually_denseLog_pow_le 6
  have hpos := tendsto_denseHierarchyLog_atTop.eventually (eventually_ge_atTop 1)
  filter_upwards [h6, hpos] with N hN hlog
  unfold denseLowerExponent denseUpperExponent
  apply (Nat.le_div_iff_mul_le (pow_pos hlog 4)).2
  simpa [pow_succ, pow_two, mul_assoc, mul_left_comm, mul_comm] using hN

/-- The upper endpoint exponent tends to infinity. -/
theorem tendsto_denseUpperExponent_atTop :
    Tendsto denseUpperExponent atTop atTop := by
  apply Filter.tendsto_atTop.mpr
  intro b
  have hloglarge := tendsto_denseHierarchyLog_atTop.eventually
    (eventually_ge_atTop (max b 2))
  have h5 := tendsto_denseHierarchyLog_atTop.eventually
    (eventually_nat_pow_le_two_pow 5)
  filter_upwards [eventually_gt_atTop 0, hloglarge, h5] with N hN hlog hpow
  let h := denseHierarchyLog N
  have hhpos : 0 < h := by dsimp [h]; omega
  have htwo : 2 * h ^ 4 ≤ h ^ 5 := by
    have : 2 ≤ h := by dsimp [h]; omega
    calc
      2 * h ^ 4 ≤ h * h ^ 4 := Nat.mul_le_mul_right _ this
      _ = h ^ 5 := by ring
  have hNlower : 2 * h ^ 4 ≤ N := by
    apply htwo.trans
    exact hpow.trans (Nat.pow_log_le_self 2 hN.ne')
  have hbpow : b * h ^ 4 ≤ N := by
    calc
      b * h ^ 4 ≤ h * h ^ 4 := Nat.mul_le_mul_right _ (by dsimp [h]; omega)
      _ = h ^ 5 := by ring
      _ ≤ N := hpow.trans (Nat.pow_log_le_self 2 hN.ne')
  have hbdiv : b ≤ N / h ^ 4 :=
    (Nat.le_div_iff_mul_le (pow_pos hhpos 4)).2 hbpow
  simpa [denseUpperExponent, h] using hbdiv

set_option maxRecDepth 10000 in
/-- Eventually the geometric Brun order at the upper endpoint is at most one
thousand times the binary logarithm. -/
theorem eventually_denseHierarchyOrder_le :
    ∀ᶠ N : ℕ in atTop,
      denseHierarchyOrder N ≤ 1000 * denseHierarchyLog N := by
  have hloglarge := tendsto_denseHierarchyLog_atTop.eventually
    (eventually_ge_atTop 2)
  have hupperpos := tendsto_denseUpperExponent_atTop.eventually
    (eventually_ge_atTop 2)
  filter_upwards [eventually_gt_atTop 0, hloglarge, hupperpos] with N hN hh hJy
  let h := denseHierarchyLog N
  let Jy := denseUpperExponent N
  have hhpos : (0 : ℝ) < h := by positivity
  have hJypos : (0 : ℝ) < Jy := by positivity
  have hJyN : Jy ≤ N := by
    dsimp [Jy, denseUpperExponent]
    exact Nat.div_le_self _ _
  have hNpow : N < 2 ^ (h + 1) := by
    dsimp [h, denseHierarchyLog]
    exact Nat.lt_pow_succ_log_self (by norm_num) N
  have hlogJyN : Real.log (Jy : ℝ) ≤ Real.log (N : ℝ) :=
    Real.log_le_log hJypos (by exact_mod_cast hJyN)
  have hlogNpow : Real.log (N : ℝ) < Real.log ((2 ^ (h + 1) : ℕ) : ℝ) :=
    Real.strictMonoOn_log
      (show (0 : ℝ) < N by exact_mod_cast hN)
      (show (0 : ℝ) < (2 ^ (h + 1) : ℕ) by positivity)
      (by exact_mod_cast hNpow)
  have hlogpow : Real.log (((2 ^ (h + 1) : ℕ) : ℝ)) =
      (h + 1 : ℕ) * Real.log 2 := by
    norm_num only [Nat.cast_pow, Nat.cast_ofNat]
    rw [Real.log_pow]
  have hlog2le : Real.log 2 < 1 := Real.log_two_lt_d9.trans (by norm_num)
  have hlogJy : Real.log (Jy : ℝ) < (h + 1 : ℕ) := by
    rw [hlogpow] at hlogNpow
    have hcast : (0 : ℝ) ≤ (h + 1 : ℕ) := by positivity
    nlinarith [mul_lt_mul_of_pos_left hlog2le (show (0 : ℝ) < (h + 1 : ℕ) by positivity)]
  have harg0 : 0 ≤ 100 * (1 + Real.log Jy) := by
    have hJy1 : 1 ≤ Jy := by dsimp [Jy]; omega
    have : 0 ≤ Real.log (Jy : ℝ) := Real.log_nonneg (by exact_mod_cast hJy1)
    positivity
  have hceil := Nat.ceil_lt_add_one harg0
  have hRcast : (denseHierarchyOrder N : ℝ) <
      200 * (1 + Real.log Jy) + 2 := by
    unfold denseHierarchyOrder geometricBrunOrder
    push_cast
    nlinarith
  have hfinal : (denseHierarchyOrder N : ℝ) ≤ 1000 * (h : ℝ) := by
    have hh2 : (2 : ℝ) ≤ h := by exact_mod_cast hh
    push_cast at hlogJy
    nlinarith
  exact_mod_cast hfinal

end OpenProofs.Lib.P394Imported
end

/- Source unit: HierarchyNumerator.lean -/
section
/- Adapted from Will Blair, MIT License, commit4f915a323443bfb1709a6805a013812016dca88a.
   Original path: starfleet/erdos-394/Research/HierarchyNumerator.lean.
   Local namespace and imports isolated; see README.md and LICENSE. -/

/-!
# Numerator estimate on the sparse hierarchy grid
-/

open Nat Finset Filter Asymptotics
open scoped Topology

namespace OpenProofs.Lib.P394Imported

/-- Elementary exponential domination used in the parameter audit. -/
theorem hierarchy_self_le_two_pow : ∀ n : ℕ, n ≤ 2 ^ n
  | 0 => by simp
  | n + 1 => by
      rw [pow_succ]
      have ih := hierarchy_self_le_two_pow n
      have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
      omega

/-- A fixed natural constant is eventually at most `2^j`. -/
theorem eventually_const_le_two_pow (C : ℕ) :
    ∀ᶠ j : ℕ in atTop, C ≤ 2 ^ j :=
  (tendsto_pow_atTop_atTop_of_one_lt (r := (2 : ℕ)) (by norm_num)).eventually
    (eventually_ge_atTop C)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
/-- F-074 specialized to the sparse polynomial grid. The factorial tail is
absorbed into a second copy of the Euler main term. -/
theorem eventually_hierarchy_numerator_bound (K : ℕ) (hK : 2 ≤ K) :
    ∀ᶠ j : ℕ in atTop,
      let L := K + 1
      let X := hierarchyX K j
      let z := hierarchyZ K j
      let y := hierarchyY K j
      let Z := hierarchyRootHeight K j
      let R := hierarchyOrder K j
      let P := primeInterval z y
      let V := localEulerProduct P (fun p ↦ 1 / (p : ℝ))
      let E := ∏ p ∈ P, (1 + 1 / ((L : ℝ) * (p : ℝ)))
      let W := generalRootMeanFactor L R
      (∑ n ∈ Finset.Icc 1 X, (t L n : ℝ)) ≤
        (X : ℝ) ^ 2 / (z : ℝ) +
        2 * (X : ℝ) ^ 2 * V * (W * E) +
        2 * (X : ℝ) * (((R + 1) * y ^ R : ℕ) : ℝ) *
          (W * ((y ^ R : ℕ) : ℝ) * ((y ^ R + 1 : ℕ) : ℝ)) := by
  obtain ⟨Jmin, hJmin, hbrun⟩ := exists_geometric_primeInterval_brun_tail
  let L := K + 1
  have hL : 1 < L := by dsimp [L]; omega
  have horder := eventually_hierarchyOrder_le K
  have hLtwo := eventually_const_le_two_pow L
  have hCtwo := eventually_const_le_two_pow (8 * (L * L - 1))
  filter_upwards [eventually_ge_atTop (max (max Jmin (L * L)) 4),
    horder, hLtwo, hCtwo] with j hj hRj hL2 hC2
  let X := hierarchyX K j
  let z := hierarchyZ K j
  let y := hierarchyY K j
  let Z := hierarchyRootHeight K j
  let R := hierarchyOrder K j
  let P := primeInterval z y
  let V := localEulerProduct P (fun p ↦ 1 / (p : ℝ))
  let E := ∏ p ∈ P, (1 + 1 / ((L : ℝ) * (p : ℝ)))
  let W := generalRootMeanFactor L R
  have hj4 : 4 ≤ j := (le_max_right (max Jmin (L * L)) 4).trans hj
  have hjJmin : Jmin ≤ j :=
    (le_max_left Jmin (L * L)).trans
      ((le_max_left (max Jmin (L * L)) 4).trans hj)
  have hjL2 : L * L ≤ j :=
    (le_max_right Jmin (L * L)).trans
      ((le_max_left (max Jmin (L * L)) 4).trans hj)
  have hj1 : 1 ≤ j := by omega
  have hJzmin : Jmin ≤ hierarchyLowerExponent K j := by
    calc
      Jmin ≤ j := hjJmin
      _ ≤ j ^ 2 := Nat.le_pow (by omega)
      _ = hierarchyLowerExponent K j := rfl
  have hJzy : hierarchyLowerExponent K j ≤ hierarchyUpperExponent K j :=
    hierarchyLower_le_upper_exponent K hj1
  have hzpos : 0 < z := by simp [z, hierarchyZ]
  have hypos : 0 < y := by simp [y, hierarchyY]
  have hzy : z ≤ y := by simpa [z, y] using hierarchyZ_le_Y K hj1
  have hprime : ∀ p ∈ P, p.Prime := by
    intro p hp
    exact prime_of_mem_primeInterval hp
  have hPinterval : ∀ p ∈ P, z < p ∧ p ≤ y := by
    intro p hp
    exact mem_primeInterval_bounds hp
  have hPcard : P.card ≤ y := card_primeInterval_le hypos
  have htail :
      (∑ p ∈ P, (1 / (p : ℝ))) ^ (R + 1) /
          ((R + 1).factorial : ℝ) ≤ V := by
    dsimp [P, R, V, z, y]
    exact hbrun (hierarchyLowerExponent K j)
      (hierarchyUpperExponent K j) hJzmin hJzy
  have h2j : 2 * j ≤ 2 ^ (j * j) := by
    calc
      2 * j ≤ 2 * 2 ^ j := Nat.mul_le_mul_left 2 (hierarchy_self_le_two_pow j)
      _ = 2 ^ (j + 1) := by rw [pow_succ]; ring
      _ ≤ 2 ^ (j * j) := Nat.pow_le_pow_right (by omega) (by nlinarith)
  have h4j : 4 * j ≤ 2 ^ (j * j) := by
    calc
      4 * j ≤ 4 * 2 ^ j := Nat.mul_le_mul_left 4 (hierarchy_self_le_two_pow j)
      _ = 2 ^ (j + 2) := by
        rw [pow_add]
        norm_num
        ring
      _ ≤ 2 ^ (j * j) := Nat.pow_le_pow_right (by omega) (by nlinarith)
  have hLpow : L ^ R ≤ 2 ^ (j * j) := by
    calc
      L ^ R ≤ (2 ^ j) ^ R := Nat.pow_le_pow_left hL2 R
      _ = 2 ^ (j * R) := (pow_mul 2 j R).symm
      _ ≤ 2 ^ (j * j) := Nat.pow_le_pow_right (by omega)
        (Nat.mul_le_mul_left j hRj)
  have hLsmall : L ≤ 2 ^ (j * j) := by
    exact hL2.trans (Nat.pow_le_pow_right (by omega) (by nlinarith : j ≤ j * j))
  have hfourPow : 4 ^ (j * j) ≤ 16 ^ (j * j) :=
    Nat.pow_le_pow_left (by norm_num) (j * j)
  have hareaZ : 2 * R * L ^ R ≤ z := by
    calc
      2 * R * L ^ R ≤ (2 * j) * 2 ^ (j * j) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 2 hRj) hLpow
      _ ≤ 2 ^ (j * j) * 2 ^ (j * j) :=
        Nat.mul_le_mul_right _ h2j
      _ = 4 ^ (j * j) := by rw [← Nat.mul_pow]
      _ ≤ 16 ^ (j * j) := hfourPow
      _ = z := by simp [z, hierarchyZ, hierarchyLowerExponent, pow_two]
  have hratZ : 4 * R * L ≤ z := by
    calc
      4 * R * L ≤ (4 * j) * 2 ^ (j * j) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 4 hRj) hLsmall
      _ ≤ 2 ^ (j * j) * 2 ^ (j * j) :=
        Nat.mul_le_mul_right _ h4j
      _ = 4 ^ (j * j) := by rw [← Nat.mul_pow]
      _ ≤ 16 ^ (j * j) := hfourPow
      _ = z := by simp [z, hierarchyZ, hierarchyLowerExponent, pow_two]
  have hZsizeNat : 8 * R * (L * L - 1) ≤ Z := by
    calc
      8 * R * (L * L - 1) = R * (8 * (L * L - 1)) := by ring
      _ ≤ j * 2 ^ j := Nat.mul_le_mul hRj hC2
      _ ≤ 2 ^ j * 2 ^ j :=
        Nat.mul_le_mul_right _ (hierarchy_self_le_two_pow j)
      _ = 4 ^ j := by rw [← Nat.mul_pow]
      _ ≤ 16 ^ j := Nat.pow_le_pow_left (by norm_num) j
      _ = Z := rfl
  have hZpow : Z ^ (L * L) ≤ z := by
    calc
      Z ^ (L * L) = 16 ^ (j * (L * L)) := by
        dsimp [Z, hierarchyRootHeight]
        rw [← pow_mul]
      _ ≤ 16 ^ (j * j) := Nat.pow_le_pow_right (by omega)
        (Nat.mul_le_mul_left j hjL2)
      _ = z := by simp [z, hierarchyZ, hierarchyLowerExponent, pow_two]
  have hZle : Z ≤ z := by
    calc
      Z = 16 ^ j := rfl
      _ ≤ 16 ^ (j * j) := Nat.pow_le_pow_right (by omega) (by nlinarith)
      _ = z := by simp [z, hierarchyZ, hierarchyLowerExponent, pow_two]
  have hZ2le : Z * Z ≤ z := by
    calc
      Z * Z = 16 ^ (2 * j) := by
        dsimp [Z, hierarchyRootHeight]
        rw [← pow_add]
        congr 1
        omega
      _ ≤ 16 ^ (j * j) := Nat.pow_le_pow_right (by omega) (by nlinarith)
      _ = z := by simp [z, hierarchyZ, hierarchyLowerExponent, pow_two]
  have hLz : L * L < z := by
    have hL2pow : L * L ≤ 2 ^ (j * j) := by
      exact (hjL2.trans (hierarchy_self_le_two_pow j)).trans
        (Nat.pow_le_pow_right (by omega) (by nlinarith : j ≤ j * j))
    have hpstrict : 2 ^ (j * j) < 16 ^ (j * j) :=
      Nat.pow_lt_pow_left (by norm_num) (by positivity)
    exact hL2pow.trans_lt (hpstrict.trans_eq
      (by simp [z, hierarchyZ, hierarchyLowerExponent, pow_two]))
  have hLleSq : L ≤ L * L := by nlinarith [show 1 ≤ L by omega]
  have hfinite := finite_general_card_medium_sieve_bound
    L Z P R X R y z hL (by
      dsimp [Z, hierarchyRootHeight]
      exact Nat.one_le_pow j 16 (by norm_num)) hprime
    hzpos.ne' hzy hPinterval
    (fun p hp ↦ (hLleSq.trans_lt hLz).trans (hPinterval p hp).1)
    (fun p hp ↦ hLz.trans (hPinterval p hp).1)
    (fun p hp ↦ hZpow.trans (hPinterval p hp).1.le)
    (fun p hp ↦ hZle.trans (hPinterval p hp).1.le)
    (fun p hp ↦ hZ2le.trans (hPinterval p hp).1.le)
    (fun p hp ↦ by
      have ht : 2 * R * L ^ R < p := hareaZ.trans_lt (hPinterval p hp).1
      omega)
    (fun p hp ↦ by
      have ht : 4 * R * L < p := hratZ.trans_lt (hPinterval p hp).1
      omega)
    hZsizeNat (by omega) hPcard (hierarchyOrder_even K j) htail
  have hV0 : 0 ≤ V := by
    dsimp [V]
    apply localEulerProduct_nonneg P (fun p ↦ 1 / (p : ℝ))
    · intro p hp; positivity
    · intro p hp
      have hp0 : (0 : ℝ) < p := by exact_mod_cast (hprime p hp).pos
      exact (div_le_one hp0).2 (by exact_mod_cast (hprime p hp).one_le)
  have hE1 : 1 ≤ E := by
    dsimp [E]
    apply Finset.one_le_prod
    intro p hp
    have : 0 ≤ 1 / ((L : ℝ) * (p : ℝ)) := by positivity
    linarith
  have hW2 : 2 ≤ W := by
    dsimp [W, generalRootMeanFactor]
    have hn : 0 ≤ (R : ℝ) *
        (2 + ((((80 : ℝ) * ((L * L - 1 : ℕ) : ℝ) +
          160 * (L : ℝ)) + 2) + 88) * ((L : ℝ) + 1)) := by positivity
    linarith
  have htailAbsorb : (X : ℝ) ^ 2 *
      ((∑ p ∈ P, (1 / (p : ℝ))) ^ (R + 1) /
        ((R + 1).factorial : ℝ)) ≤
      (X : ℝ) ^ 2 * V * (W * E) := by
    have hVE : V ≤ V * (W * E) := by
      have hW0 : 0 ≤ W := generalRootMeanFactor_nonneg L R
      have hW1 : 1 ≤ W := by linarith
      have hWE : 1 ≤ W * E := by
        calc
          1 ≤ W := hW1
          _ = W * 1 := by ring
          _ ≤ W * E := mul_le_mul_of_nonneg_left hE1 hW0
      calc
        V = V * 1 := by ring
        _ ≤ V * (W * E) := mul_le_mul_of_nonneg_left hWE hV0
    have hs := mul_le_mul_of_nonneg_left (htail.trans hVE)
      (show 0 ≤ (X : ℝ) ^ 2 by positivity)
    simpa only [mul_assoc] using hs
  dsimp [L, X, z, y, Z, R, P, V, E, W] at hfinite ⊢
  linarith

end OpenProofs.Lib.P394Imported
end

/- Source unit: DenseHierarchyNumerator.lean -/
section
/- Adapted from Will Blair, MIT License, commit4f915a323443bfb1709a6805a013812016dca88a.
   Original path: starfleet/erdos-394/Research/DenseHierarchyNumerator.lean.
   Local namespace and imports isolated; see README.md and LICENSE. -/

/-!
# Numerator bound on the dense hierarchy grid
-/

open Nat Finset Filter Asymptotics
open scoped Topology

namespace OpenProofs.Lib.P394Imported

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
/-- F-074 specialized to the dense hierarchy parameters, uniformly in the
summatory cutoff `X`. -/
theorem eventually_dense_hierarchy_numerator_bound_uniform (K : ℕ) (hK : 2 ≤ K) :
    ∀ᶠ N : ℕ in atTop, ∀ X : ℕ,
      let L := K + 1
      let z := denseHierarchyZ N
      let y := denseHierarchyY N
      let Z := denseRootHeight N
      let R := denseHierarchyOrder N
      let P := primeInterval z y
      let V := localEulerProduct P (fun p ↦ 1 / (p : ℝ))
      let E := ∏ p ∈ P, (1 + 1 / ((L : ℝ) * (p : ℝ)))
      let W := generalRootMeanFactor L R
      (∑ n ∈ Finset.Icc 1 X, (t L n : ℝ)) ≤
        (X : ℝ) ^ 2 / (z : ℝ) +
        2 * (X : ℝ) ^ 2 * V * (W * E) +
        2 * (X : ℝ) * (((R + 1) * y ^ R : ℕ) : ℝ) *
          (W * ((y ^ R : ℕ) : ℝ) * ((y ^ R + 1 : ℕ) : ℝ)) := by
  obtain ⟨Jmin, hJmin, hbrun⟩ := exists_geometric_primeInterval_brun_tail
  let L := K + 1
  have hL : 1 < L := by dsimp [L]; omega
  have horder := eventually_denseHierarchyOrder_le
  have hlowup := eventually_denseLower_le_upper
  have hJyTop := tendsto_denseUpperExponent_atTop.eventually
    (eventually_ge_atTop Jmin)
  have hhlarge := tendsto_denseHierarchyLog_atTop.eventually
    (eventually_ge_atTop (max (max Jmin (L * L)) 4))
  have hbase := tendsto_denseHierarchyLog_atTop.eventually
    (eventually_const_le_two_pow (L ^ 1000))
  have hcoef := tendsto_denseHierarchyLog_atTop.eventually
    (eventually_const_le_two_pow 2000)
  have hzcoef := tendsto_denseHierarchyLog_atTop.eventually
    (eventually_const_le_two_pow (8000 * (L * L - 1)))
  filter_upwards [eventually_gt_atTop 0, horder, hlowup, hJyTop,
    hhlarge, hbase, hcoef, hzcoef] with N hN hR hzyExp hJyMin
      hh hbase2 hcoef2 hzcoef2
  intro X
  let h := denseHierarchyLog N
  let z := denseHierarchyZ N
  let y := denseHierarchyY N
  let Z := denseRootHeight N
  let R := denseHierarchyOrder N
  let P := primeInterval z y
  let V := localEulerProduct P (fun p ↦ 1 / (p : ℝ))
  let E := ∏ p ∈ P, (1 + 1 / ((L : ℝ) * (p : ℝ)))
  let W := generalRootMeanFactor L R
  have hh4 : 4 ≤ h := (le_max_right (max Jmin (L * L)) 4).trans hh
  have hhL2 : L * L ≤ h :=
    (le_max_right Jmin (L * L)).trans
      ((le_max_left (max Jmin (L * L)) 4).trans hh)
  have hJzMin : Jmin ≤ denseLowerExponent N := by
    calc
      Jmin ≤ h := (le_max_left Jmin (L * L)).trans
        ((le_max_left (max Jmin (L * L)) 4).trans hh)
      _ ≤ h ^ 2 := Nat.le_pow (by omega)
      _ = denseLowerExponent N := rfl
  have hRbound : R ≤ 1000 * h := by simpa [R, h] using hR
  have hzpos : 0 < z := by simp [z, denseHierarchyZ]
  have hypos : 0 < y := by simp [y, denseHierarchyY]
  have hzy : z ≤ y := by
    dsimp [z, y, denseHierarchyZ, denseHierarchyY]
    exact Nat.pow_le_pow_right (by omega) hzyExp
  have hprime : ∀ p ∈ P, p.Prime := by
    intro p hp
    exact prime_of_mem_primeInterval hp
  have hPinterval : ∀ p ∈ P, z < p ∧ p ≤ y := by
    intro p hp
    exact mem_primeInterval_bounds hp
  have hPcard : P.card ≤ y := card_primeInterval_le hypos
  have htail :
      (∑ p ∈ P, (1 / (p : ℝ))) ^ (R + 1) /
          ((R + 1).factorial : ℝ) ≤ V := by
    dsimp [P, R, V, z, y, denseHierarchyZ, denseHierarchyY]
    exact hbrun (denseLowerExponent N) (denseUpperExponent N)
      hJzMin hzyExp
  have hLpow : L ^ R ≤ 2 ^ (h * h) := by
    calc
      L ^ R ≤ L ^ (1000 * h) := Nat.pow_le_pow_right (by omega) hRbound
      _ = (L ^ 1000) ^ h := by rw [← pow_mul]
      _ ≤ (2 ^ h) ^ h := Nat.pow_le_pow_left hbase2 h
      _ = 2 ^ (h * h) := (pow_mul 2 h h).symm
  have h2R : 2 * R ≤ 2 ^ (h * h) := by
    calc
      2 * R ≤ 2000 * h := by nlinarith
      _ ≤ 2 ^ h * 2 ^ h := Nat.mul_le_mul hcoef2 (hierarchy_self_le_two_pow h)
      _ = 4 ^ h := by rw [← Nat.mul_pow]
      _ = 2 ^ (2 * h) := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, pow_mul]
      _ ≤ 2 ^ (h * h) := Nat.pow_le_pow_right (by omega) (by nlinarith)
  have hfourSq : 4 ^ (h * h) ≤ 16 ^ (h * h) :=
    Nat.pow_le_pow_left (by norm_num) (h * h)
  have hareaZ : 2 * R * L ^ R ≤ z := by
    calc
      2 * R * L ^ R ≤ 2 ^ (h * h) * 2 ^ (h * h) :=
        Nat.mul_le_mul h2R hLpow
      _ = 4 ^ (h * h) := by rw [← Nat.mul_pow]
      _ ≤ 16 ^ (h * h) := hfourSq
      _ = z := by simp [z, denseHierarchyZ, denseLowerExponent, h, pow_two]
  have hLsmall : L ≤ 2 ^ (h * h) := by
    calc
      L ≤ L * L := by nlinarith [show 1 ≤ L by omega]
      _ ≤ h := hhL2
      _ ≤ 2 ^ h := hierarchy_self_le_two_pow h
      _ ≤ 2 ^ (h * h) := Nat.pow_le_pow_right (by omega) (by nlinarith)
  have h4R : 4 * R ≤ 2 ^ (h * h) := by
    calc
      4 * R ≤ 4000 * h := by nlinarith
      _ = 2 * (2000 * h) := by ring
      _ ≤ 2 * (2 ^ h * 2 ^ h) :=
        Nat.mul_le_mul_left 2
          (Nat.mul_le_mul hcoef2 (hierarchy_self_le_two_pow h))
      _ = 2 ^ (1 + h + h) := by
        rw [pow_add, pow_add]
        norm_num
        ring
      _ ≤ 2 ^ (h * h) := Nat.pow_le_pow_right (by omega) (by nlinarith)
  have hratZ : 4 * R * L ≤ z := by
    calc
      4 * R * L ≤ 2 ^ (h * h) * 2 ^ (h * h) :=
        Nat.mul_le_mul h4R hLsmall
      _ = 4 ^ (h * h) := by rw [← Nat.mul_pow]
      _ ≤ 16 ^ (h * h) := hfourSq
      _ = z := by simp [z, denseHierarchyZ, denseLowerExponent, h, pow_two]
  have hZsize : 8 * R * (L * L - 1) ≤ Z := by
    calc
      8 * R * (L * L - 1) ≤
          h * (8000 * (L * L - 1)) := by nlinarith
      _ ≤ 2 ^ h * 2 ^ h := Nat.mul_le_mul (hierarchy_self_le_two_pow h) hzcoef2
      _ = 4 ^ h := by rw [← Nat.mul_pow]
      _ ≤ 16 ^ h := Nat.pow_le_pow_left (by norm_num) h
      _ = Z := rfl
  have hZpow : Z ^ (L * L) ≤ z := by
    calc
      Z ^ (L * L) = 16 ^ (h * (L * L)) := by
        dsimp [Z, denseRootHeight]
        rw [← pow_mul]
      _ ≤ 16 ^ (h * h) := Nat.pow_le_pow_right (by omega)
        (Nat.mul_le_mul_left h hhL2)
      _ = z := by simp [z, denseHierarchyZ, denseLowerExponent, h, pow_two]
  have hZle : Z ≤ z := by
    calc
      Z = 16 ^ h := rfl
      _ ≤ 16 ^ (h * h) := Nat.pow_le_pow_right (by omega) (by nlinarith)
      _ = z := by simp [z, denseHierarchyZ, denseLowerExponent, h, pow_two]
  have hZ2le : Z * Z ≤ z := by
    calc
      Z * Z = 16 ^ (2 * h) := by
        dsimp [Z, denseRootHeight]
        rw [← pow_add]
        congr 1
        omega
      _ ≤ 16 ^ (h * h) := Nat.pow_le_pow_right (by omega) (by nlinarith)
      _ = z := by simp [z, denseHierarchyZ, denseLowerExponent, h, pow_two]
  have hLz : L * L < z := by
    have hpowpos : 0 < h * h := by positivity
    calc
      L * L ≤ h := hhL2
      _ ≤ 2 ^ (h * h) := (hierarchy_self_le_two_pow h).trans
        (Nat.pow_le_pow_right (by omega) (by nlinarith))
      _ < 16 ^ (h * h) := Nat.pow_lt_pow_left (by norm_num) hpowpos.ne'
      _ = z := by simp [z, denseHierarchyZ, denseLowerExponent, h, pow_two]
  have hLleSq : L ≤ L * L := by nlinarith [show 1 ≤ L by omega]
  have hfinite := finite_general_card_medium_sieve_bound
    L Z P R X R y z hL (by
      dsimp [Z, denseRootHeight]
      exact Nat.one_le_pow h 16 (by norm_num)) hprime
    hzpos.ne' hzy hPinterval
    (fun p hp ↦ (hLleSq.trans_lt hLz).trans (hPinterval p hp).1)
    (fun p hp ↦ hLz.trans (hPinterval p hp).1)
    (fun p hp ↦ hZpow.trans (hPinterval p hp).1.le)
    (fun p hp ↦ hZle.trans (hPinterval p hp).1.le)
    (fun p hp ↦ hZ2le.trans (hPinterval p hp).1.le)
    (fun p hp ↦ by
      have ht : 2 * R * L ^ R < p := hareaZ.trans_lt (hPinterval p hp).1
      omega)
    (fun p hp ↦ by
      have ht : 4 * R * L < p := hratZ.trans_lt (hPinterval p hp).1
      omega)
    hZsize (by omega) hPcard (denseHierarchyOrder_even N) htail
  have hV0 : 0 ≤ V := by
    dsimp [V]
    apply localEulerProduct_nonneg P (fun p ↦ 1 / (p : ℝ))
    · intro p hp; positivity
    · intro p hp
      have hp0 : (0 : ℝ) < p := by exact_mod_cast (hprime p hp).pos
      exact (div_le_one hp0).2 (by exact_mod_cast (hprime p hp).one_le)
  have hE1 : 1 ≤ E := by
    dsimp [E]
    apply Finset.one_le_prod
    intro p hp
    have : 0 ≤ 1 / ((L : ℝ) * (p : ℝ)) := by positivity
    linarith
  have hW0 : 0 ≤ W := generalRootMeanFactor_nonneg L R
  have hW2 : 2 ≤ W := by
    dsimp [W, generalRootMeanFactor]
    have hn : 0 ≤ (R : ℝ) *
        (2 + ((((80 : ℝ) * ((L * L - 1 : ℕ) : ℝ) +
          160 * (L : ℝ)) + 2) + 88) * ((L : ℝ) + 1)) := by positivity
    linarith
  have htailAbsorb : (X : ℝ) ^ 2 *
      ((∑ p ∈ P, (1 / (p : ℝ))) ^ (R + 1) /
        ((R + 1).factorial : ℝ)) ≤
      (X : ℝ) ^ 2 * V * (W * E) := by
    have hW1 : 1 ≤ W := by linarith
    have hWE : 1 ≤ W * E := by
      calc
        1 ≤ W := hW1
        _ = W * 1 := by ring
        _ ≤ W * E := mul_le_mul_of_nonneg_left hE1 hW0
    have hVE : V ≤ V * (W * E) := by
      calc
        V = V * 1 := by ring
        _ ≤ V * (W * E) := mul_le_mul_of_nonneg_left hWE hV0
    have hs := mul_le_mul_of_nonneg_left (htail.trans hVE)
      (show 0 ≤ (X : ℝ) ^ 2 by positivity)
    simpa only [mul_assoc] using hs
  dsimp [L, z, y, Z, R, P, V, E, W] at hfinite ⊢
  linarith

/-- Dense-grid specialization of the uniform numerator bound. -/
theorem eventually_dense_hierarchy_numerator_bound (K : ℕ) (hK : 2 ≤ K) :
    ∀ᶠ N : ℕ in atTop,
      let L := K + 1
      let X := denseHierarchyX N
      let z := denseHierarchyZ N
      let y := denseHierarchyY N
      let Z := denseRootHeight N
      let R := denseHierarchyOrder N
      let P := primeInterval z y
      let V := localEulerProduct P (fun p ↦ 1 / (p : ℝ))
      let E := ∏ p ∈ P, (1 + 1 / ((L : ℝ) * (p : ℝ)))
      let W := generalRootMeanFactor L R
      (∑ n ∈ Finset.Icc 1 X, (t L n : ℝ)) ≤
        (X : ℝ) ^ 2 / (z : ℝ) +
        2 * (X : ℝ) ^ 2 * V * (W * E) +
        2 * (X : ℝ) * (((R + 1) * y ^ R : ℕ) : ℝ) *
          (W * ((y ^ R : ℕ) : ℝ) * ((y ^ R + 1 : ℕ) : ℝ)) := by
  filter_upwards [eventually_dense_hierarchy_numerator_bound_uniform K hK]
    with N hN
  exact hN (denseHierarchyX N)

end OpenProofs.Lib.P394Imported
end

/- Source unit: DenseEulerBounds.lean -/
section
/- Adapted from Will Blair, MIT License, commit4f915a323443bfb1709a6805a013812016dca88a.
   Original path: starfleet/erdos-394/Research/DenseEulerBounds.lean.
   Local namespace and imports isolated; see README.md and LICENSE. -/

/-!
# Euler bounds on the dense hierarchy interval
-/

open Nat Finset Filter Asymptotics
open scoped Topology

namespace OpenProofs.Lib.P394Imported

set_option maxRecDepth 10000 in
/-- The medium-prime Euler density on the dense hierarchy interval is at most
`h^100/N`.  The intentionally generous exponent absorbs the fixed endpoint
constant and all floor losses. -/
theorem eventually_dense_primeInterval_euler_scaled :
    ∀ᶠ N : ℕ in atTop,
      (N : ℝ) * localEulerProduct
          (primeInterval (denseHierarchyZ N) (denseHierarchyY N))
          (fun p ↦ 1 / (p : ℝ)) ≤
        (denseHierarchyLog N : ℝ) ^ (100 : ℕ) := by
  obtain ⟨J0, c, hJ0, hc, hendpoint⟩ :=
    exists_geometric_endpoint_primeEuler_lower
  let A : ℝ := c * Real.exp (-24)
  have hA : 0 < A := mul_pos hc (Real.exp_pos _)
  let B : ℕ := ⌈1 / A⌉₊ + 1
  have hhlarge := tendsto_denseHierarchyLog_atTop.eventually
    (eventually_ge_atTop (max (max B 2) J0))
  have h5 := eventually_denseLog_pow_le 5
  have hzy := eventually_denseLower_le_upper
  filter_upwards [eventually_gt_atTop 0, hhlarge, h5, hzy] with N hN hh hpow hJzy
  let h := denseHierarchyLog N
  let Jz := denseLowerExponent N
  let Jy := denseUpperExponent N
  let z := denseHierarchyZ N
  let y := denseHierarchyY N
  let V := localEulerProduct (primeInterval z y) (fun p ↦ 1 / (p : ℝ))
  have hh2 : 2 ≤ h := (le_max_right B 2).trans
    ((le_max_left (max B 2) J0).trans hh)
  have hhB : B ≤ h := (le_max_left B 2).trans
    ((le_max_left (max B 2) J0).trans hh)
  have hJz0 : J0 ≤ Jz := by
    calc
      J0 ≤ h := (le_max_right (max B 2) J0).trans hh
      _ ≤ h ^ 2 := Nat.le_pow (by omega)
      _ = Jz := rfl
  have hhpos : 0 < h := by omega
  have htwoh4 : 2 * h ^ 4 ≤ N := by
    calc
      2 * h ^ 4 ≤ h ^ 5 := by
        calc
          2 * h ^ 4 ≤ h * h ^ 4 := Nat.mul_le_mul_right _ hh2
          _ = h ^ 5 := by ring
      _ ≤ N := hpow
  have hJypos : 0 < Jy := by
    dsimp [Jy, denseUpperExponent]
    apply Nat.div_pos
    · exact (show h ^ 4 ≤ N by omega)
    · exact pow_pos hhpos 4
  have hNle : (N : ℝ) ≤ 2 * (Jy : ℝ) * (h : ℝ) ^ 4 := by
    have hf := half_real_div_le_cast_nat_div
      (a := N) (d := h ^ 4) (pow_pos hhpos 4) htwoh4
    dsimp [Jy, denseUpperExponent]
    push_cast at hf ⊢
    have hd : (0 : ℝ) < (h : ℝ) ^ 4 := by positivity
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (h : ℝ) ^ 4)] at hf
    nlinarith
  have hzpos : 0 < z := by simp [z, denseHierarchyZ]
  have hzyNat : z ≤ y := by
    dsimp [z, y, denseHierarchyZ, denseHierarchyY]
    exact Nat.pow_le_pow_right (by omega) hJzy
  have hJzpos : (0 : ℝ) < Jz := by
    exact_mod_cast (show 0 < Jz by dsimp [Jz, denseLowerExponent]; positivity)
  have hCeq : c * Real.exp (-24 * (1 + Real.log (Jz : ℝ))) =
      A / (h : ℝ) ^ (48 : ℕ) := by
    rw [exp_neg_twentyfour_one_add_log_eq (Jz : ℝ) hJzpos]
    dsimp [A, Jz, denseLowerExponent]
    push_cast
    rw [show ((h : ℝ) ^ 2) ^ (24 : ℕ) = (h : ℝ) ^ (48 : ℕ) by ring]
    ring
  have hCpos : 0 < A / (h : ℝ) ^ (48 : ℕ) := by positivity
  have hlow : A / (h : ℝ) ^ (48 : ℕ) ≤
      localEulerProduct z.primesLE (fun p ↦ 1 / (p : ℝ)) := by
    rw [← hCeq]
    dsimp [z, denseHierarchyZ, Jz]
    exact hendpoint (denseLowerExponent N) hJz0
  have hVupper : V ≤
      1 / ((A / (h : ℝ) ^ (48 : ℕ)) * Real.log (y + 1 : ℕ)) := by
    dsimp [V]
    exact primeInterval_euler_le_inv_mul_log hzpos hzyNat hCpos hlow
  have hV0 : 0 ≤ V := by
    dsimp [V]
    apply localEulerProduct_nonneg
    · intro p hp; positivity
    · intro p hp
      have hpprime := (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1).2
      have hpR : (0 : ℝ) < p := by exact_mod_cast hpprime.pos
      exact (div_le_one hpR).2 (by exact_mod_cast hpprime.one_le)
  have hlog16 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
    norm_num
  have hlog16two : (2 : ℝ) < Real.log 16 := by
    rw [hlog16]
    nlinarith [Real.log_two_gt_d9]
  have hlogy : Real.log (y : ℝ) = (Jy : ℕ) * Real.log 16 := by
    dsimp [y, denseHierarchyY]
    norm_num only [Nat.cast_pow, Nat.cast_ofNat]
    rw [Real.log_pow]
  have hypos : 0 < y := by simp [y, denseHierarchyY]
  have hlogmono : Real.log (y : ℝ) ≤ Real.log ((y + 1 : ℕ) : ℝ) := by
    exact Real.strictMonoOn_log.monotoneOn
      (show (0 : ℝ) < y by exact_mod_cast hypos)
      (show (0 : ℝ) < (y + 1 : ℕ) by exact_mod_cast (by omega : 0 < y + 1))
      (by exact_mod_cast (Nat.le_add_right y 1))
  have hloglower : 2 * (Jy : ℝ) ≤ Real.log ((y + 1 : ℕ) : ℝ) := by
    rw [hlogy] at hlogmono
    have hJy0 : (0 : ℝ) ≤ Jy := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hlog16two.le hJy0]
  have hlogpos : 0 < Real.log ((y + 1 : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < y + 1 by omega))
  have hmulV : V * ((A / (h : ℝ) ^ (48 : ℕ)) *
      Real.log ((y + 1 : ℕ) : ℝ)) ≤ 1 := by
    have hdenpos : 0 < (A / (h : ℝ) ^ (48 : ℕ)) *
        Real.log ((y + 1 : ℕ) : ℝ) := mul_pos hCpos hlogpos
    calc
      V * ((A / (h : ℝ) ^ (48 : ℕ)) * Real.log ((y + 1 : ℕ) : ℝ)) ≤
          (1 / ((A / (h : ℝ) ^ (48 : ℕ)) *
            Real.log ((y + 1 : ℕ) : ℝ))) *
            ((A / (h : ℝ) ^ (48 : ℕ)) *
              Real.log ((y + 1 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_right hVupper hdenpos.le
      _ = 1 := by field_simp [hdenpos.ne']
  have hcore : 2 * A * (Jy : ℝ) * V ≤ (h : ℝ) ^ (48 : ℕ) := by
    have hdenmono :
        V * ((A / (h : ℝ) ^ (48 : ℕ)) * (2 * (Jy : ℝ))) ≤
          V * ((A / (h : ℝ) ^ (48 : ℕ)) *
            Real.log ((y + 1 : ℕ) : ℝ)) := by
      gcongr
    have hle := hdenmono.trans hmulV
    have hhpow : (0 : ℝ) < (h : ℝ) ^ (48 : ℕ) := by positivity
    calc
      2 * A * (Jy : ℝ) * V =
          (V * ((A / (h : ℝ) ^ (48 : ℕ)) * (2 * (Jy : ℝ)))) *
            (h : ℝ) ^ (48 : ℕ) := by
        field_simp [hhpow.ne']
      _ ≤ 1 * (h : ℝ) ^ (48 : ℕ) :=
        mul_le_mul_of_nonneg_right hle hhpow.le
      _ = (h : ℝ) ^ (48 : ℕ) := one_mul _
  have hBinv : 1 / A ≤ (B : ℝ) := by
    dsimp [B]
    have := Nat.le_ceil (1 / A)
    push_cast
    linarith
  have hBpow : (B : ℝ) ≤ (h : ℝ) ^ (48 : ℕ) := by
    have hBh : (B : ℝ) ≤ h := by exact_mod_cast hhB
    have hhpow : (h : ℝ) ≤ (h : ℝ) ^ (48 : ℕ) := by
      exact_mod_cast (Nat.le_pow (by omega : 0 < 48) : h ≤ h ^ 48)
    exact hBh.trans hhpow
  have hinvA : 1 / A ≤ (h : ℝ) ^ (48 : ℕ) := hBinv.trans hBpow
  have hresult : (N : ℝ) * V ≤ (h : ℝ) ^ (100 : ℕ) := by
    have hNV : (N : ℝ) * V ≤
        (2 * (Jy : ℝ) * (h : ℝ) ^ 4) * V :=
      mul_le_mul_of_nonneg_right hNle hV0
    have hscale : 0 ≤ (h : ℝ) ^ 4 / A := by positivity
    have hcorescaled := mul_le_mul_of_nonneg_right hcore hscale
    have hmid : (2 * (Jy : ℝ) * (h : ℝ) ^ 4) * V ≤
        (h : ℝ) ^ (52 : ℕ) / A := by
      calc
        (2 * (Jy : ℝ) * (h : ℝ) ^ 4) * V =
            (2 * A * (Jy : ℝ) * V) * ((h : ℝ) ^ 4 / A) := by
          field_simp [hA.ne']
        _ ≤ (h : ℝ) ^ 48 * ((h : ℝ) ^ 4 / A) := hcorescaled
        _ = (h : ℝ) ^ 52 / A := by ring
    calc
      (N : ℝ) * V ≤ (h : ℝ) ^ 52 / A := hNV.trans hmid
      _ = (h : ℝ) ^ 52 * (1 / A) := by ring
      _ ≤ (h : ℝ) ^ 52 * (h : ℝ) ^ 48 :=
        mul_le_mul_of_nonneg_left hinvA (by positivity)
      _ = (h : ℝ) ^ 100 := by ring
  simpa [h, V, z, y] using hresult

set_option maxRecDepth 10000 in
/-- The dense hierarchy order is large enough for the weighted-subset
truncation used by the denominator Euler product. -/
theorem eventually_dense_denominator_truncation (K : ℕ) (hK : 2 ≤ K) :
    ∀ᶠ N : ℕ in atTop,
      4 * (∑ p ∈ primeInterval (denseHierarchyZ N) (denseHierarchyY N),
        (1 / ((K : ℝ) * (p : ℝ)))) ≤
          (denseHierarchyOrder N + 1 : ℝ) := by
  obtain ⟨Jmin, hJmin, hbounds⟩ :=
    exists_geometric_interval_primeReciprocal_bounds
  have hJz := tendsto_denseHierarchyLog_atTop.eventually
    (eventually_ge_atTop (max Jmin 2))
  have hzy := eventually_denseLower_le_upper
  filter_upwards [hJz, hzy] with N hh hzyN
  let h := denseHierarchyLog N
  let Jz := denseLowerExponent N
  let Jy := denseUpperExponent N
  let P := primeInterval (denseHierarchyZ N) (denseHierarchyY N)
  have hJzmin : Jmin ≤ Jz := by
    calc
      Jmin ≤ h := (le_max_left Jmin 2).trans hh
      _ ≤ h ^ 2 := Nat.le_pow (by omega)
      _ = Jz := rfl
  have hrecip := (hbounds Jz Jy hJzmin hzyN).2
  have hsum : (∑ p ∈ P, (1 / (p : ℝ))) ≤
      12 * (1 + Real.log Jy) := by
    rw [sum_primeInterval_one_div]
    · exact hrecip
    · exact Nat.pow_le_pow_right (by omega) hzyN
  have hweighted : (∑ p ∈ P, (1 / ((K : ℝ) * (p : ℝ)))) =
      (1 / (K : ℝ)) * ∑ p ∈ P, (1 / (p : ℝ)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    field_simp
  have hsum0 : 0 ≤ (∑ p ∈ P, (1 / (p : ℝ))) := by positivity
  have hKhalf : (1 / (K : ℝ)) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hK)
  have hweighted2 : 4 * (∑ p ∈ P, (1 / ((K : ℝ) * (p : ℝ)))) ≤
      2 * (∑ p ∈ P, (1 / (p : ℝ))) := by
    rw [hweighted]
    nlinarith [mul_le_mul_of_nonneg_right hKhalf hsum0]
  have harg0 : 0 ≤ 100 * (1 + Real.log Jy) := by
    have hJynat : 2 ≤ Jy := by
      have : 2 ≤ Jz := by
        calc
          2 ≤ h := (le_max_right Jmin 2).trans hh
          _ ≤ h ^ 2 := Nat.le_pow (by omega)
          _ = Jz := rfl
      exact this.trans hzyN
    have hJypos : (0 : ℝ) < Jy := by exact_mod_cast (show 0 < Jy by omega)
    have : 0 ≤ Real.log (Jy : ℝ) := Real.log_nonneg (by
      exact_mod_cast (show 1 ≤ Jy by omega))
    positivity
  have hceil := Nat.le_ceil (100 * (1 + Real.log Jy))
  have hRlower : 200 * (1 + Real.log Jy) ≤
      (denseHierarchyOrder N : ℝ) := by
    unfold denseHierarchyOrder geometricBrunOrder
    push_cast
    nlinarith
  calc
    4 * (∑ p ∈ primeInterval (denseHierarchyZ N) (denseHierarchyY N),
        1 / ((K : ℝ) * (p : ℝ))) ≤
      2 * (∑ p ∈ P, (1 / (p : ℝ))) := hweighted2
    _ ≤ 24 * (1 + Real.log Jy) := by nlinarith
    _ ≤ (denseHierarchyOrder N : ℝ) := by nlinarith
    _ ≤ (denseHierarchyOrder N : ℝ) + 1 := by linarith

set_option maxRecDepth 10000 in
/-- The denominator Euler product on the dense hierarchy interval eventually
exceeds four. -/
theorem eventually_four_le_dense_denominatorEuler (K : ℕ) (hK : 2 ≤ K) :
    ∀ᶠ N : ℕ in atTop,
      4 ≤ ∏ p ∈ primeInterval (denseHierarchyZ N) (denseHierarchyY N),
        (1 + 1 / ((K : ℝ) * (p : ℝ))) := by
  let r := 2 * K + 1
  let Cnat := 2 * 4 ^ r
  have hscaled := eventually_dense_primeInterval_euler_scaled
  have h102 := eventually_denseLog_pow_le 102
  have hhlarge := tendsto_denseHierarchyLog_atTop.eventually
    (eventually_ge_atTop (max Cnat (2 * (2 * K + 1))))
  filter_upwards [eventually_gt_atTop 0, hscaled, h102, hhlarge] with
      N hN hscaledN hpow hh
  let h := denseHierarchyLog N
  let z := denseHierarchyZ N
  let y := denseHierarchyY N
  let P := primeInterval z y
  let V := localEulerProduct P (fun p ↦ 1 / (p : ℝ))
  let E := ∏ p ∈ P, (1 + (1 / (p : ℝ)) / (K : ℝ))
  have hhC : Cnat ≤ h := (le_max_left Cnat (2 * (2 * K + 1))).trans hh
  have hhz : 2 * (2 * K + 1) ≤ z := by
    calc
      2 * (2 * K + 1) ≤ h :=
        (le_max_right Cnat (2 * (2 * K + 1))).trans hh
      _ ≤ 16 ^ (h ^ 2) :=
        (hierarchy_self_le_two_pow h).trans <| by
          calc
            2 ^ h ≤ 16 ^ h := Nat.pow_le_pow_left (by norm_num) h
            _ ≤ 16 ^ (h ^ 2) := Nat.pow_le_pow_right (by omega)
              (Nat.le_pow (by omega))
      _ = z := by simp [z, denseHierarchyZ, denseLowerExponent, h, pow_two]
  have hCscale : (Cnat : ℝ) * (h : ℝ) ^ (100 : ℕ) ≤ (N : ℝ) := by
    have hC2 : Cnat ≤ h ^ 2 := hhC.trans
      (Nat.le_pow (by omega : 0 < 2))
    have hnat : Cnat * h ^ 100 ≤ N := by
      calc
        Cnat * h ^ 100 ≤ h ^ 2 * h ^ 100 := Nat.mul_le_mul_right _ hC2
        _ = h ^ 102 := by ring
        _ ≤ N := hpow
    exact_mod_cast hnat
  have hV0 : 0 ≤ V := by
    dsimp [V, P]
    apply localEulerProduct_nonneg
    · intro p hp; positivity
    · intro p hp
      have hpprime := (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1).2
      have hpR : (0 : ℝ) < p := by exact_mod_cast hpprime.pos
      exact (div_le_one hpR).2 (by exact_mod_cast hpprime.one_le)
  have hVsmall : V ≤ 1 / (Cnat : ℝ) := by
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    have hscaled' : (N : ℝ) * V ≤ (h : ℝ) ^ (100 : ℕ) := by
      simpa [V, P, z, y, h] using hscaledN
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < (Cnat : ℝ))]
    have := mul_le_mul_of_nonneg_left hscaled'
      (show (0 : ℝ) ≤ Cnat by positivity)
    calc
      V * (Cnat : ℝ) ≤ ((N : ℝ) * V) * (Cnat : ℝ) / (N : ℝ) := by
        field_simp [hNpos.ne']
        rfl
      _ ≤ ((h : ℝ) ^ 100) * (Cnat : ℝ) / (N : ℝ) := by gcongr
      _ ≤ 1 := (div_le_one hNpos).2 (by nlinarith [hCscale])
  have hprime : ∀ p ∈ P, p.Prime := by
    intro p hp
    exact prime_of_mem_primeInterval hp
  have hsmall : ∀ p ∈ P,
      2 * (2 * K + 1 : ℕ) * (1 / (p : ℝ)) ≤ 1 := by
    intro p hp
    have hpz := (mem_primeInterval_bounds hp).1
    have hpR : (0 : ℝ) < p := by exact_mod_cast (hprime p hp).pos
    rw [show 2 * (2 * K + 1 : ℕ) * (1 / (p : ℝ)) =
      ((2 * (2 * K + 1 : ℕ) : ℕ) : ℝ) / p by push_cast; ring]
    exact (div_le_one hpR).2 (by exact_mod_cast hhz.trans hpz.le)
  have hone := one_le_denominatorEulerProduct K (by omega) P
    (fun p ↦ 1 / (p : ℝ)) (fun p hp ↦ by positivity) hsmall
  have hE0 : 0 ≤ E := by dsimp [E]; positivity
  have hEeq : E = ∏ p ∈ P, (1 + 1 / ((K : ℝ) * (p : ℝ))) := by
    dsimp [E]
    apply Finset.prod_congr rfl
    intro p hp
    congr 1
    field_simp
  by_contra hnot
  have hE4target : (∏ p ∈ P, (1 + 1 / ((K : ℝ) * (p : ℝ)))) < 4 :=
    lt_of_not_ge (by simpa [P, z, y] using hnot)
  have hE4 : E < 4 := by rw [hEeq]; exact hE4target
  have hrpos : r ≠ 0 := by dsimp [r]; omega
  have hEpow : E ^ r < (4 : ℝ) ^ r :=
    pow_lt_pow_left₀ hE4 hE0 hrpos
  have hVpow : V ^ 2 ≤ (1 / (Cnat : ℝ)) ^ 2 :=
    pow_le_pow_left₀ hV0 hVsmall 2
  have hCeq : (Cnat : ℝ) = 2 * (4 : ℝ) ^ r := by
    dsimp [Cnat]
    push_cast
    ring
  have hQ : 1 ≤ (4 : ℝ) ^ r := one_le_pow₀ (by norm_num)
  have hprodlt : V ^ 2 * E ^ r < 1 := by
    calc
      V ^ 2 * E ^ r ≤ (1 / (Cnat : ℝ)) ^ 2 * E ^ r :=
        mul_le_mul_of_nonneg_right hVpow (pow_nonneg hE0 _)
      _ < (1 / (Cnat : ℝ)) ^ 2 * (4 : ℝ) ^ r :=
        mul_lt_mul_of_pos_left hEpow (by positivity)
      _ ≤ 1 / 4 := by
        rw [hCeq]
        have hQpos : 0 < (4 : ℝ) ^ r := by positivity
        field_simp [hQpos.ne']
        nlinarith
      _ < 1 := by norm_num
  exact (not_lt_of_ge (by simpa [V, E, P, r] using hone)) hprodlt

end OpenProofs.Lib.P394Imported
end

/- Source unit: DenseHierarchyDenominator.lean -/
section
/- Adapted from Will Blair, MIT License, commit4f915a323443bfb1709a6805a013812016dca88a.
   Original path: starfleet/erdos-394/Research/DenseHierarchyDenominator.lean.
   Local namespace and imports isolated; see README.md and LICENSE. -/

/-!
# Denominator lower bound on the dense hierarchy grid
-/

open Nat Finset Filter Asymptotics
open scoped Topology

namespace OpenProofs.Lib.P394Imported

/-- A deliberately generous polynomial dilution for the moving denominator
construction. -/
def denseDenominatorDilution (N : ℕ) : ℕ := denseHierarchyLog N ^ 1000

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
/-- F-090 specialized to the dense hierarchy, uniformly for cutoffs in the
next dense-grid interval. -/
theorem eventually_dense_hierarchy_denominator_bound_uniform
    (K : ℕ) (hK : 2 ≤ K) :
    ∀ᶠ N : ℕ in atTop, ∀ X : ℕ,
      denseHierarchyX N ≤ X → X ≤ denseHierarchyX (N + 1) →
      let P := primeInterval (denseHierarchyZ N) (denseHierarchyY N)
      let E := ∏ p ∈ P, (1 + 1 / ((K : ℝ) * (p : ℝ)))
      (Real.log 2 * (X : ℝ) ^ 2 /
          (1048576 * (denseDenominatorDilution N : ℝ) *
            (K : ℝ) * Real.log X)) * E ≤
        ∑ n ∈ Finset.Icc 1 X, (t K n : ℝ) := by
  obtain ⟨Jmin, hJmin, hbrun⟩ := exists_geometric_primeInterval_brun_tail
  have hrecipAll := eventually_primeReciprocal_block_lower
  rw [eventually_atTop] at hrecipAll
  obtain ⟨B0, hrecipB0⟩ := hrecipAll
  have horder := eventually_denseHierarchyOrder_le
  have hzy := eventually_denseLower_le_upper
  have hJyMin := tendsto_denseUpperExponent_atTop.eventually
    (eventually_ge_atTop (max Jmin B0))
  have hhFixed := tendsto_denseHierarchyLog_atTop.eventually
    (eventually_ge_atTop (max Jmin B0))
  have hscaled := eventually_dense_primeInterval_euler_scaled
  have hcut := eventually_dense_denominator_truncation K hK
  have hE4 := eventually_four_le_dense_denominatorEuler K hK
  have hhlarge := tendsto_denseHierarchyLog_atTop.eventually
    (eventually_ge_atTop (max (max (max 262144 6000) (K + 2)) 4))
  have hpoly1000 := tendsto_denseHierarchyLog_atTop.eventually
    (eventually_nat_pow_le_two_pow 1000)
  have hKsmall := tendsto_denseHierarchyLog_atTop.eventually
    (eventually_const_le_two_pow K)
  have hKbase := tendsto_denseHierarchyLog_atTop.eventually
    (eventually_const_le_two_pow (K ^ 1000))
  have hN3 := eventually_nat_pow_le_two_pow 3
  have hNlarge : ∀ᶠ N : ℕ in atTop, 2097152 * 1001 ≤ N :=
    eventually_ge_atTop _
  filter_upwards [eventually_gt_atTop 0, horder, hzy, hJyMin, hhFixed,
    hscaled, hcut, hE4, hhlarge, hpoly1000, hKsmall, hKbase,
    hN3, hNlarge] with N hN hR hzyN hJyMinN hhFixedN hscaledN hcutN hE4N
      hh hpoly hKtwo hK1000 hNpow hNcoef
  intro X hXlower hXupper
  let h := denseHierarchyLog N
  let Jz := denseLowerExponent N
  let Jy := denseUpperExponent N
  let z := denseHierarchyZ N
  let y := denseHierarchyY N
  let R := denseHierarchyOrder N
  let C0 := denseDenominatorDilution N
  let P := primeInterval z y
  let V := localEulerProduct P (fun p ↦ 1 / (p : ℝ))
  let E := ∏ p ∈ P, (1 + 1 / ((K : ℝ) * (p : ℝ)))
  have hh262 : 262144 ≤ h :=
    (le_max_left 262144 6000).trans
      ((le_max_left (max 262144 6000) (K + 2)).trans
        ((le_max_left (max (max 262144 6000) (K + 2)) 4).trans hh))
  have hh6000 : 6000 ≤ h :=
    (le_max_right 262144 6000).trans
      ((le_max_left (max 262144 6000) (K + 2)).trans
        ((le_max_left (max (max 262144 6000) (K + 2)) 4).trans hh))
  have hhK : K + 2 ≤ h :=
    (le_max_right (max 262144 6000) (K + 2)).trans
      ((le_max_left (max (max 262144 6000) (K + 2)) 4).trans hh)
  have hh4 : 4 ≤ h :=
    (le_max_right (max (max 262144 6000) (K + 2)) 4).trans hh
  have hhpos : 0 < h := by omega
  have hRbound : R ≤ 1000 * h := by simpa [R, h] using hR
  have hRone : R + 1 ≤ 1001 * h := by nlinarith
  have hJzMin : Jmin ≤ Jz := by
    calc
      Jmin ≤ h := (le_max_left Jmin B0).trans hhFixedN
      _ ≤ h ^ 2 := Nat.le_pow (by omega)
      _ = Jz := rfl
  have hzyNat : z ≤ y := by
    dsimp [z, y, denseHierarchyZ, denseHierarchyY]
    exact Nat.pow_le_pow_right (by omega) hzyN
  have hzpos : 0 < z := by simp [z, denseHierarchyZ]
  have hypos : 0 < y := by simp [y, denseHierarchyY]
  have hXpos : 0 < X := (by simp [denseHierarchyX] : 0 < denseHierarchyX N).trans_le hXlower
  have hC0pos : 0 < C0 := by
    dsimp [C0, denseDenominatorDilution]
    exact pow_pos hhpos 1000
  have hprime : ∀ p ∈ P, p.Prime := by
    intro p hp
    exact prime_of_mem_primeInterval hp
  have hPbounds : ∀ p ∈ P, z < p ∧ p ≤ y := by
    intro p hp
    exact mem_primeInterval_bounds hp
  have hKlarge : ∀ p ∈ P, K < p := by
    intro p hp
    have hpz := (hPbounds p hp).1
    have hKz : K < z := by
      calc
        K < h := by omega
        _ ≤ 16 ^ (h ^ 2) :=
          (hierarchy_self_le_two_pow h).trans <| by
            calc
              2 ^ h ≤ 16 ^ h := Nat.pow_le_pow_left (by norm_num) h
              _ ≤ 16 ^ (h ^ 2) := Nat.pow_le_pow_right (by omega)
                (Nat.le_pow (by omega))
        _ = z := by simp [z, denseHierarchyZ, denseLowerExponent, h, pow_two]
    exact hKz.trans hpz
  have htail :
      (∑ p ∈ P, (1 / (p : ℝ))) ^ (R + 1) /
          ((R + 1).factorial : ℝ) ≤ V := by
    dsimp [P, V, R, z, y, denseHierarchyZ, denseHierarchyY]
    exact hbrun Jz Jy hJzMin hzyN
  have hReven : Even R := by
    dsimp [R]
    exact denseHierarchyOrder_even N
  have hC02 : C0 ≤ 2 ^ (h * h) := by
    calc
      C0 = h ^ 1000 := rfl
      _ ≤ 2 ^ h := hpoly
      _ ≤ 2 ^ (h * h) := Nat.pow_le_pow_right (by omega) (by nlinarith)
  have htwo2 : 2 ≤ 2 ^ (h * h) := by
    exact (show 2 = 2 ^ 1 by norm_num) ▸
      Nat.pow_le_pow_right (by omega) (by nlinarith)
  have hKpow : K ^ (R + 1) ≤ 2 ^ (2 * (h * h)) := by
    calc
      K ^ (R + 1) ≤ K ^ (1000 * h + 1) :=
        Nat.pow_le_pow_right (by omega) (by nlinarith)
      _ = K * (K ^ 1000) ^ h := by
        rw [pow_add, ← pow_mul]
        ring
      _ ≤ 2 ^ h * (2 ^ h) ^ h :=
        Nat.mul_le_mul hKtwo (Nat.pow_le_pow_left hK1000 h)
      _ = 2 ^ (h + h * h) := by rw [← pow_mul, ← pow_add]
      _ ≤ 2 ^ (2 * (h * h)) := Nat.pow_le_pow_right (by omega) (by nlinarith)
  have hcanonicalHorizon : ∀ T ∈ denominatorSelectedSubsets P R,
      2 * (C0 * K ^ (T.card + 1)) ≤ primeProduct T := by
    intro T hT
    have hmem := mem_denominatorSelectedSubsets_iff.mp hT
    have hcard : T.card ≤ R := hmem.2.1
    have hcardpos : 0 < T.card := Finset.card_pos.mpr
      (Finset.nonempty_iff_ne_empty.mpr hmem.2.2)
    have hqLower : z ≤ primeProduct T := by
      calc
        z ≤ z ^ T.card := Nat.le_pow hcardpos
        _ ≤ primeProduct T := pow_card_le_primeProduct_of_le z T (fun p hp ↦
          (hPbounds p (hmem.1 hp)).1.le)
    have hKcard : K ^ (T.card + 1) ≤ 2 ^ (2 * (h * h)) :=
      (Nat.pow_le_pow_right (by omega) (Nat.add_le_add_right hcard 1)).trans hKpow
    calc
      2 * (C0 * K ^ (T.card + 1)) ≤
          2 ^ (h * h) * (2 ^ (h * h) * 2 ^ (2 * (h * h))) :=
        Nat.mul_le_mul htwo2 (Nat.mul_le_mul hC02 hKcard)
      _ = 2 ^ (4 * (h * h)) := by
        rw [← pow_add, ← pow_add]
        congr 1
        ring
      _ = 16 ^ (h * h) := by
        rw [show (16 : ℕ) = 2 ^ 4 by norm_num, pow_mul]
      _ = z := by simp [z, denseHierarchyZ, denseLowerExponent, h, pow_two]
      _ ≤ primeProduct T := hqLower
  have htwoRexp : 2 * (Jy * (R + 1)) ≤ N := by
    have hcoeff : 2 * (R + 1) ≤ h ^ 4 := by
      calc
        2 * (R + 1) ≤ 2002 * h := by nlinarith
        _ ≤ h * h := by nlinarith
        _ ≤ h ^ 4 := by
          simpa [pow_two] using
            (Nat.pow_le_pow_right (n := h) hhpos (by omega : 2 ≤ 4))
    have hdivmul : Jy * h ^ 4 ≤ N := by
      dsimp [Jy, denseUpperExponent]
      exact Nat.div_mul_le_self N (h ^ 4)
    calc
      2 * (Jy * (R + 1)) = Jy * (2 * (R + 1)) := by ring
      _ ≤ Jy * h ^ 4 := Nat.mul_le_mul_left Jy hcoeff
      _ ≤ N := hdivmul
  have hwideExponent : 2 + Jy * (R + 1) ≤ N := by omega
  have hwide : 64 * y ^ (R + 1) ≤ X := by
    calc
      64 * y ^ (R + 1) ≤ 16 ^ 2 * (16 ^ Jy) ^ (R + 1) := by
        dsimp [y, denseHierarchyY, Jy]
        exact Nat.mul_le_mul (by norm_num) le_rfl
      _ = 16 ^ (2 + Jy * (R + 1)) := by rw [← pow_mul, ← pow_add]
      _ ≤ 16 ^ N := Nat.pow_le_pow_right (by omega) hwideExponent
      _ = denseHierarchyX N := rfl
      _ ≤ X := hXlower
  have hylarg : max B0 (2 * K) ≤ y := by
    have hJyB : max B0 (2 * K) ≤ Jy := by
      have hB : B0 ≤ Jy := (le_max_right Jmin B0).trans hJyMinN
      have h2K : 2 * K ≤ Jy := by
        calc
          2 * K ≤ h * h := by nlinarith
          _ = Jz := by simp [Jz, denseLowerExponent, h, pow_two]
          _ ≤ Jy := hzyN
      exact max_le hB h2K
    exact hJyB.trans <| by
      calc
        Jy ≤ 2 ^ Jy := hierarchy_self_le_two_pow Jy
        _ ≤ 16 ^ Jy := Nat.pow_le_pow_left (by norm_num) Jy
        _ = y := rfl
  have hqUpper : ∀ T ∈ denominatorSelectedSubsets P R,
      primeProduct T ≤ y ^ R := by
    intro T hT
    have hmem := mem_denominatorSelectedSubsets_iff.mp hT
    calc
      primeProduct T ≤ y ^ T.card :=
        primeProduct_le_pow_card T (fun p hp ↦ (hPbounds p (hmem.1 hp)).2)
      _ ≤ y ^ R := Nat.pow_le_pow_right (by omega) hmem.2.1
  have hcanonicalX : ∀ T ∈ denominatorSelectedSubsets P R,
      64 * primeProduct T ≤ X := by
    intro T hT
    calc
      64 * primeProduct T ≤ 64 * y ^ R := Nat.mul_le_mul_left 64 (hqUpper T hT)
      _ ≤ 64 * y ^ (R + 1) := Nat.mul_le_mul_left 64
        (Nat.pow_le_pow_right (by omega) (Nat.le_succ R))
      _ ≤ X := hwide
  have hbaseAbove : ∀ T ∈ denominatorSelectedSubsets P R,
      y < selectedPrimeBase X T := by
    intro T hT
    have hqpos : 0 < primeProduct T := by
      unfold primeProduct
      exact Finset.prod_pos fun p hp ↦ (hprime p
        ((mem_denominatorSelectedSubsets_iff.mp hT).1 hp)).pos
    have hq := hqUpper T hT
    have hmul : (y + 1) * (32 * primeProduct T) ≤ X := by
      calc
        (y + 1) * (32 * primeProduct T) ≤ (2 * y) * (32 * y ^ R) := by
          apply Nat.mul_le_mul
          · omega
          · exact Nat.mul_le_mul_left 32 hq
        _ = 64 * y ^ (R + 1) := by rw [pow_succ]; ring
        _ ≤ X := hwide
    have hbase : y + 1 ≤ X / (32 * primeProduct T) :=
      (Nat.le_div_iff_mul_le (by positivity)).2 hmul
    dsimp [selectedPrimeBase]
    omega
  have hheight : ∀ T ∈ denominatorSelectedSubsets P R,
      2 * K ≤ selectedHorizon K C0 T * selectedPrimeBase X T := by
    intro T hT
    have hhor := hcanonicalHorizon T hT
    have hdenpos : 0 < C0 * K ^ (T.card + 1) := by positivity
    have hYtwo : 2 ≤ selectedHorizon K C0 T := by
      dsimp [selectedHorizon]
      exact (Nat.le_div_iff_mul_le hdenpos).2 hhor
    have hNtwoK : 2 * K ≤ selectedPrimeBase X T := by
      calc
        2 * K ≤ y := (le_max_right B0 (2 * K)).trans hylarg
        _ ≤ selectedPrimeBase X T := (hbaseAbove T hT).le
    exact hNtwoK.trans (Nat.le_mul_of_pos_left _ (by omega :
      0 < selectedHorizon K C0 T))
  have hrecip : ∀ T ∈ denominatorSelectedSubsets P R,
      Real.log 2 / (16 * Real.log (selectedPrimeBase X T)) ≤
        primeReciprocalSum (16 * selectedPrimeBase X T) -
          primeReciprocalSum (selectedPrimeBase X T) := by
    intro T hT
    apply hrecipB0
    exact (le_max_left B0 (2 * K)).trans (hylarg.trans_lt (hbaseAbove T hT)).le
  have hV0 : 0 ≤ V := by
    dsimp [V, P]
    apply localEulerProduct_nonneg
    · intro p hp; positivity
    · intro p hp
      have hpprime := (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1).2
      have hpR : (0 : ℝ) < p := by exact_mod_cast hpprime.pos
      exact (div_le_one hpR).2 (by exact_mod_cast hpprime.one_le)
  have hscaled' : (N : ℝ) * V ≤ (h : ℝ) ^ (100 : ℕ) := by
    simpa [V, P, z, y, h] using hscaledN
  have hCbigNat : 2 * 131072 * h ^ 100 ≤ C0 := by
    have hcoef900 : 2 * 131072 ≤ h ^ 900 := by
      calc
        2 * 131072 ≤ h := by omega
        _ ≤ h ^ 900 := Nat.le_pow (by omega)
    calc
      2 * 131072 * h ^ 100 ≤ h ^ 900 * h ^ 100 :=
        Nat.mul_le_mul_right _ hcoef900
      _ = h ^ 1000 := by ring
      _ = C0 := rfl
  have hCbig : (131072 : ℝ) * (h : ℝ) ^ (100 : ℕ) ≤
      Real.log 2 * (C0 : ℝ) := by
    have hc : (2 : ℝ) * 131072 * (h : ℝ) ^ (100 : ℕ) ≤ C0 := by
      exact_mod_cast hCbigNat
    nlinarith [Real.log_two_gt_d9,
      show (0 : ℝ) ≤ (h : ℝ) ^ (100 : ℕ) by positivity]
  have hsixR : 6 * R ≤ h ^ 4 := by
    calc
      6 * R ≤ 6000 * h := by nlinarith
      _ ≤ h * h := by nlinarith
      _ ≤ h ^ 4 := by
        simpa [pow_two] using
          (Nat.pow_le_pow_right (n := h) hhpos (by omega : 2 ≤ 4))
  have hthreeExp : 3 * R * Jy ≤ N / 2 := by
    apply (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).2
    calc
      3 * R * Jy * 2 = Jy * (6 * R) := by ring
      _ ≤ Jy * h ^ 4 := Nat.mul_le_mul_left Jy hsixR
      _ ≤ N := by
        dsimp [Jy, denseUpperExponent]
        exact Nat.div_mul_le_self N (h ^ 4)
  have hpolyN : 2097152 * N * (R + 1) ≤ 2 ^ N := by
    have hRN : R + 1 ≤ 1001 * N := by
      exact hRone.trans (Nat.mul_le_mul_left 1001 (Nat.log_le_self 2 N))
    calc
      2097152 * N * (R + 1) ≤ 2097152 * N * (1001 * N) :=
        Nat.mul_le_mul_left (2097152 * N) hRN
      _ = (2097152 * 1001) * N ^ 2 := by ring
      _ ≤ N * N ^ 2 := Nat.mul_le_mul_right _ hNcoef
      _ = N ^ 3 := by ring
      _ ≤ 2 ^ N := hNpow
  have htwoN_le : 2 ^ N ≤ 16 ^ (N / 2) := by
    rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_mul]
    apply Nat.pow_le_pow_right (by omega)
    omega
  have hhuge : 2097152 * N * (R + 1) * y ^ (3 * R) ≤ X := by
    calc
      2097152 * N * (R + 1) * y ^ (3 * R) ≤
          2 ^ N * 16 ^ (N / 2) := by
        apply Nat.mul_le_mul hpolyN
        dsimp [y, denseHierarchyY]
        rw [← pow_mul]
        apply Nat.pow_le_pow_right (by omega)
        simpa [mul_comm] using hthreeExp
      _ ≤ 16 ^ (N / 2) * 16 ^ (N / 2) :=
        Nat.mul_le_mul_right _ htwoN_le
      _ = 16 ^ (2 * (N / 2)) := by rw [← pow_add]; congr 1 <;> omega
      _ ≤ 16 ^ N := Nat.pow_le_pow_right (by omega) (by omega)
      _ = denseHierarchyX N := rfl
      _ ≤ X := hXlower
  have hbad : ∀ T ∈ denominatorSelectedSubsets P R, 2 *
      ((((16 * selectedPrimeBase X T : ℕ) : ℝ) ^ 2 /
          (C0 : ℝ)) * V +
        ((primeProduct T : ℝ) / (C0 : ℝ)) *
          ((truncatedSubsets (P \ T) R).card : ℝ) *
            (2 * ((16 * selectedPrimeBase X T : ℕ) : ℝ))) ≤
      Real.log 2 * (selectedPrimeBase X T : ℝ) ^ 2 /
        (16 * Real.log (selectedPrimeBase X T)) := by
    intro T hT
    let q := primeProduct T
    let B := selectedPrimeBase X T
    let A := (truncatedSubsets (P \ T) R).card
    have hmem := mem_denominatorSelectedSubsets_iff.mp hT
    have hqposNat : 0 < q := by
      dsimp [q, primeProduct]
      exact Finset.prod_pos fun p hp ↦ (hprime p (hmem.1 hp)).pos
    have hqpos : (0 : ℝ) < q := by exact_mod_cast hqposNat
    have hBabove : y < B := hbaseAbove T hT
    have hBposNat : 0 < B := by omega
    have hBpos : (0 : ℝ) < B := by exact_mod_cast hBposNat
    have hBlog : 0 < Real.log (B : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < B by omega))
    have hBX : B ≤ X := by
      dsimp [B, selectedPrimeBase]
      exact Nat.div_le_self X (32 * primeProduct T)
    have hBnext : B ≤ denseHierarchyX (N + 1) := hBX.trans hXupper
    have hlogBnext : Real.log (B : ℝ) ≤
        Real.log (denseHierarchyX (N + 1) : ℝ) :=
      Real.strictMonoOn_log.monotoneOn hBpos
        (show (0 : ℝ) < denseHierarchyX (N + 1) by
          dsimp [denseHierarchyX]
          positivity)
        (by exact_mod_cast hBnext)
    have hlog16 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
      norm_num
    have hlogNext : Real.log (denseHierarchyX (N + 1) : ℝ) =
        (N + 1 : ℕ) * Real.log 16 := by
      dsimp [denseHierarchyX]
      norm_num only [Nat.cast_pow, Nat.cast_ofNat]
      rw [Real.log_pow]
    have hlogB8N : Real.log (B : ℝ) ≤ 8 * (N : ℝ) := by
      rw [hlogNext, hlog16] at hlogBnext
      have hlog2lt : Real.log 2 < 1 := Real.log_two_lt_d9.trans (by norm_num)
      have hN1nat : N + 1 ≤ 2 * N := by omega
      have hN1 : ((N + 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hN1nat
      have hN1pos : (0 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by positivity
      calc
        Real.log (B : ℝ) ≤ ((N + 1 : ℕ) : ℝ) * (4 * Real.log 2) := hlogBnext
        _ ≤ ((N + 1 : ℕ) : ℝ) * 4 :=
          mul_le_mul_of_nonneg_left (by nlinarith : 4 * Real.log 2 ≤ (4 : ℝ)) hN1pos
        _ ≤ (2 * (N : ℝ)) * 4 := mul_le_mul_of_nonneg_right hN1 (by norm_num)
        _ = 8 * (N : ℝ) := by ring
    have hVlog : V * Real.log (B : ℝ) ≤ 8 * (h : ℝ) ^ (100 : ℕ) := by
      have hlogmul := mul_le_mul_of_nonneg_left hlogB8N hV0
      have hNV8 : 8 * ((N : ℝ) * V) ≤ 8 * (h : ℝ) ^ (100 : ℕ) :=
        mul_le_mul_of_nonneg_left hscaled' (by norm_num)
      nlinarith
    have hfirstScale : 16384 * V * Real.log (B : ℝ) ≤
        Real.log 2 * (C0 : ℝ) := by
      nlinarith [mul_le_mul_of_nonneg_left hVlog (by norm_num : (0 : ℝ) ≤ 16384)]
    have hfirst : 4 * ((((16 * B : ℕ) : ℝ) ^ 2 / (C0 : ℝ)) * V) ≤
        Real.log 2 * (B : ℝ) ^ 2 / (16 * Real.log B) := by
      have hC0R : (0 : ℝ) < C0 := by exact_mod_cast hC0pos
      have hdenR : (0 : ℝ) < 16 * Real.log (B : ℝ) := by positivity
      rw [show 4 * ((((16 * B : ℕ) : ℝ) ^ 2 / (C0 : ℝ)) * V) =
        (1024 * (B : ℝ) ^ 2 * V) / (C0 : ℝ) by push_cast; ring]
      rw [div_le_div_iff₀ hC0R hdenR]
      have hs := mul_le_mul_of_nonneg_right hfirstScale
        (show 0 ≤ (B : ℝ) ^ 2 by positivity)
      nlinarith
    have hAupperNat : A ≤ (R + 1) * y ^ R := by
      dsimp [A]
      apply card_truncatedSubsets_le (P \ T) R y (by omega)
      exact (Finset.card_le_card (Finset.sdiff_subset)).trans
        (card_primeInterval_le hypos)
    have hqUpperT : q ≤ y ^ R := by simpa [q] using hqUpper T hT
    have hq2A : q ^ 2 * A ≤ (R + 1) * y ^ (3 * R) := by
      calc
        q ^ 2 * A ≤ (y ^ R) ^ 2 * ((R + 1) * y ^ R) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left hqUpperT 2) hAupperNat
        _ = (R + 1) * y ^ (3 * R) := by ring
    have hlargeSuff : (131072 : ℝ) * (q : ℝ) ^ 2 * (A : ℝ) *
        Real.log (B : ℝ) ≤ Real.log 2 * (C0 : ℝ) * (X : ℝ) := by
      have hleftNat : 2097152 * N * (q ^ 2 * A) ≤ X := by
        calc
          2097152 * N * (q ^ 2 * A) ≤
              2097152 * N * ((R + 1) * y ^ (3 * R)) :=
            Nat.mul_le_mul_left (2097152 * N) hq2A
          _ = 2097152 * N * (R + 1) * y ^ (3 * R) := by ring
          _ ≤ X := hhuge
      have hleftR : (2097152 : ℝ) * (N : ℝ) *
          ((q : ℝ) ^ 2 * (A : ℝ)) ≤ (X : ℝ) := by exact_mod_cast hleftNat
      have hlognonneg : 0 ≤ Real.log (B : ℝ) := hBlog.le
      have htemp := mul_le_mul_of_nonneg_left hlogB8N
        (show 0 ≤ (131072 : ℝ) * (q : ℝ) ^ 2 * (A : ℝ) by positivity)
      have hhalfX : (131072 : ℝ) * (q : ℝ) ^ 2 * (A : ℝ) *
          Real.log (B : ℝ) ≤ (X : ℝ) / 2 := by
        nlinarith
      have hC01 : (1 : ℝ) ≤ C0 := by exact_mod_cast (show 1 ≤ C0 by omega)
      have hlog2half : (1 / 2 : ℝ) < Real.log 2 :=
        (by norm_num : (1 / 2 : ℝ) < 0.6931471803).trans Real.log_two_gt_d9
      have hright : (X : ℝ) / 2 ≤ Real.log 2 * (C0 : ℝ) * X := by
        have hXR : (0 : ℝ) ≤ X := by positivity
        have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
        have hcoeff : (1 / 2 : ℝ) ≤ Real.log 2 * (C0 : ℝ) := by
          have hm := mul_le_mul_of_nonneg_left hC01 hlog2pos.le
          nlinarith
        nlinarith [mul_le_mul_of_nonneg_right hcoeff hXR]
      exact hhalfX.trans hright
    have hNlower : (X : ℝ) / (64 * (q : ℝ)) ≤ (B : ℝ) := by
      dsimp [q, B]
      exact primeBase_floor_lower X (primeProduct T) hqposNat
        (hcanonicalX T hT)
    have hsecondScale : 2048 * (q : ℝ) * (A : ℝ) * Real.log (B : ℝ) ≤
        Real.log 2 * (C0 : ℝ) * (B : ℝ) := by
      have hdenq : (0 : ℝ) < 64 * (q : ℝ) := by positivity
      have hsdiv := div_le_div_of_nonneg_right hlargeSuff hdenq.le
      have hcoefnonneg : 0 ≤ Real.log 2 * (C0 : ℝ) := by positivity
      have hrightLower := mul_le_mul_of_nonneg_left hNlower hcoefnonneg
      calc
        2048 * (q : ℝ) * (A : ℝ) * Real.log (B : ℝ) =
            ((131072 : ℝ) * (q : ℝ) ^ 2 * (A : ℝ) *
              Real.log (B : ℝ)) / (64 * (q : ℝ)) := by
          field_simp [hqpos.ne']
          ring
        _ ≤ (Real.log 2 * (C0 : ℝ) * (X : ℝ)) /
            (64 * (q : ℝ)) := hsdiv
        _ = (Real.log 2 * (C0 : ℝ)) *
            ((X : ℝ) / (64 * (q : ℝ))) := by ring
        _ ≤ (Real.log 2 * (C0 : ℝ)) * (B : ℝ) := hrightLower
    have hsecond : 4 * (((q : ℝ) / (C0 : ℝ)) * (A : ℝ) *
          (2 * ((16 * B : ℕ) : ℝ))) ≤
        Real.log 2 * (B : ℝ) ^ 2 / (16 * Real.log B) := by
      have hC0R : (0 : ℝ) < C0 := by exact_mod_cast hC0pos
      have hdenR : (0 : ℝ) < 16 * Real.log (B : ℝ) := by positivity
      rw [show 4 * (((q : ℝ) / (C0 : ℝ)) * (A : ℝ) *
          (2 * ((16 * B : ℕ) : ℝ))) =
        (128 * (q : ℝ) * (A : ℝ) * (B : ℝ)) / (C0 : ℝ) by push_cast; ring]
      rw [div_le_div_iff₀ hC0R hdenR]
      have hs := mul_le_mul_of_nonneg_right hsecondScale
        (show 0 ≤ (B : ℝ) by positivity)
      nlinarith
    dsimp [q, B, A] at hfirst hsecond ⊢
    nlinarith
  have hselected := sum_canonical_selected_main_le_full_tSum
    P K C0 X R y R (by omega) hC0pos hprime hKlarge
    (fun p hp ↦ (hPbounds p hp).2) hReven htail hbaseAbove hheight hrecip hbad
  have hXlog : 1 < X :=
    (one_lt_pow₀ (by norm_num) hN.ne' : 1 < denseHierarchyX N).trans_le hXlower
  have hden := denominatorEulerProduct_lower_of_selected_sum
    P K C0 X R (by omega) hC0pos hXlog hprime
    hcanonicalHorizon hcanonicalX hcutN hE4N hselected
  simpa [P, E, C0] using hden

/-- Dense-grid specialization of the uniform denominator bound. -/
theorem eventually_dense_hierarchy_denominator_bound (K : ℕ) (hK : 2 ≤ K) :
    ∀ᶠ N : ℕ in atTop,
      let X := denseHierarchyX N
      let P := primeInterval (denseHierarchyZ N) (denseHierarchyY N)
      let E := ∏ p ∈ P, (1 + 1 / ((K : ℝ) * (p : ℝ)))
      (Real.log 2 * (X : ℝ) ^ 2 /
          (1048576 * (denseDenominatorDilution N : ℝ) *
            (K : ℝ) * Real.log X)) * E ≤
        ∑ n ∈ Finset.Icc 1 X, (t K n : ℝ) := by
  filter_upwards [eventually_dense_hierarchy_denominator_bound_uniform K hK]
    with N hN
  exact hN (denseHierarchyX N) le_rfl
    (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ N))

end OpenProofs.Lib.P394Imported
end

/- Source unit: DenseHierarchyComparison.lean -/
section
/- Adapted from Will Blair, MIT License, commit4f915a323443bfb1709a6805a013812016dca88a.
   Original path: starfleet/erdos-394/Research/DenseHierarchyComparison.lean.
   Local namespace and imports isolated; see README.md and LICENSE. -/

/-!
# Adjacent hierarchy comparison on the dense grid
-/

open Nat Finset Filter Asymptotics
open scoped Topology

namespace OpenProofs.Lib.P394Imported

/-- An integer coefficient dominating the explicit real root-box coefficient. -/
def denseRootCoefficient (L : ℕ) : ℕ :=
  2 + (((80 * (L * L - 1) + 160 * L) + 2 + 88) * (L + 1))

lemma generalRootMeanFactor_eq_denseRootCoefficient (L r : ℕ) :
    generalRootMeanFactor L r = 2 + (r : ℝ) * denseRootCoefficient L := by
  unfold generalRootMeanFactor denseRootCoefficient
  push_cast
  ring

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
/-- Uniformly between consecutive dense-grid points, the adjacent numerator
is eventually at most `3/h` times the denominator, where `h=⌊log₂N⌋`. -/
theorem eventually_dense_adjacent_three_mul_bound_uniform
    (K : ℕ) (hK : 2 ≤ K) :
    ∀ᶠ N : ℕ in atTop, ∀ X : ℕ,
      denseHierarchyX N ≤ X → X ≤ denseHierarchyX (N + 1) →
      (denseHierarchyLog N : ℝ) *
          (∑ n ∈ Finset.Icc 1 X, (t (K + 1) n : ℝ)) ≤
        3 * (∑ n ∈ Finset.Icc 1 X, (t K n : ℝ)) := by
  let L := K + 1
  let M := (K + 1) * (2 * K + 1)
  let Dexp := 1105 * M + 100
  let Fcoef := 4 * 1048576 * K
  let H0 := max (max (max (1001 + 2) (2 * (2 * K + 1)))
    (Fcoef + 2)) (1000 * denseRootCoefficient L + 4)
  have hnumEv := eventually_dense_hierarchy_numerator_bound_uniform K hK
  have hdenEv := eventually_dense_hierarchy_denominator_bound_uniform K hK
  have horder := eventually_denseHierarchyOrder_le
  have hscaled := eventually_dense_primeInterval_euler_scaled
  have hE4 := eventually_four_le_dense_denominatorEuler K hK
  have hzy := eventually_denseLower_le_upper
  have hhlarge := tendsto_denseHierarchyLog_atTop.eventually
    (eventually_ge_atTop H0)
  have hD := eventually_denseLog_pow_le Dexp
  have hpoly1003 := tendsto_denseHierarchyLog_atTop.eventually
    (eventually_nat_pow_le_two_pow 1003)
  have hN1009 := eventually_nat_pow_le_two_pow 1009
  filter_upwards [eventually_gt_atTop 0, hnumEv, hdenEv, horder, hscaled,
    hE4, hzy, hhlarge, hD, hpoly1003, hN1009] with
      N hN hnumAll hdenAll hR hscaledN hE4N hzyN hh hDpow hpoly hNpoly
  intro X hXlower hXupper
  have hnum := hnumAll X
  have hden := hdenAll X hXlower hXupper
  let h := denseHierarchyLog N
  let z := denseHierarchyZ N
  let y := denseHierarchyY N
  let R := denseHierarchyOrder N
  let C0 := denseDenominatorDilution N
  let P := primeInterval z y
  let V := localEulerProduct P (fun p ↦ 1 / (p : ℝ))
  let Eplus := ∏ p ∈ P, (1 + 1 / (((K + 1 : ℕ) : ℝ) * (p : ℝ)))
  let Eden := ∏ p ∈ P, (1 + 1 / ((K : ℝ) * (p : ℝ)))
  let W := generalRootMeanFactor (K + 1) R
  let Dmain := (Real.log 2 * (X : ℝ) ^ 2 /
      (1048576 * (C0 : ℝ) * (K : ℝ) * Real.log X)) * Eden
  let U1 := (X : ℝ) ^ 2 / (z : ℝ)
  let U2 := 2 * (X : ℝ) ^ 2 * V * (W * Eplus)
  let U3 := 2 * (X : ℝ) * (((R + 1) * y ^ R : ℕ) : ℝ) *
      (W * ((y ^ R : ℕ) : ℝ) * ((y ^ R + 1 : ℕ) : ℝ))
  have hhpos : 0 < h := by
    have : 1001 + 2 ≤ h :=
      (le_max_left (1001 + 2) (2 * (2 * K + 1))).trans
        ((le_max_left (max (1001 + 2) (2 * (2 * K + 1))) (Fcoef + 2)).trans
          ((le_max_left (max (max (1001 + 2) (2 * (2 * K + 1)))
            (Fcoef + 2)) (1000 * denseRootCoefficient L + 4)).trans hh))
    omega
  have hRbound : R ≤ 1000 * h := by simpa [R, h] using hR
  have hWbound : W ≤ (h : ℝ) ^ 2 := by
    have hcoeff : 1000 * denseRootCoefficient L + 4 ≤ h :=
      (le_max_right (max (max (1001 + 2) (2 * (2 * K + 1)))
        (Fcoef + 2)) (1000 * denseRootCoefficient L + 4)).trans hh
    dsimp [W]
    rw [generalRootMeanFactor_eq_denseRootCoefficient]
    change 2 + (R : ℝ) * (denseRootCoefficient L : ℝ) ≤ (h : ℝ) ^ 2
    have hRreal : (R : ℝ) ≤ 1000 * (h : ℝ) := by exact_mod_cast hRbound
    have hc0 : (0 : ℝ) ≤ denseRootCoefficient L := by positivity
    have hhR : (0 : ℝ) ≤ h := by positivity
    have hcoeffR : (1000 : ℝ) * denseRootCoefficient L + 4 ≤ h := by
      exact_mod_cast hcoeff
    have hRc := mul_le_mul_of_nonneg_right hRreal hc0
    have hch := mul_le_mul_of_nonneg_right hcoeffR hhR
    nlinarith
  have hW0 : 0 ≤ W := generalRootMeanFactor_nonneg _ _
  have hXposNat : 0 < X :=
    (by simp [denseHierarchyX] : 0 < denseHierarchyX N).trans_le hXlower
  have hlogXpos : 0 < Real.log (X : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < X by
      have : 1 < denseHierarchyX N := one_lt_pow₀ (by norm_num) hN.ne'
      omega))
  have hlogXbound : Real.log (X : ℝ) ≤ (h : ℝ) * (N : ℝ) := by
    have hnextpos : (0 : ℝ) < denseHierarchyX (N + 1) := by
      dsimp [denseHierarchyX]
      positivity
    have hlogle : Real.log (X : ℝ) ≤
        Real.log (denseHierarchyX (N + 1) : ℝ) :=
      Real.strictMonoOn_log.monotoneOn
        (show (0 : ℝ) < X by exact_mod_cast hXposNat) hnextpos
        (by exact_mod_cast hXupper)
    have hlognext : Real.log (denseHierarchyX (N + 1) : ℝ) =
        ((N + 1 : ℕ) : ℝ) * Real.log 16 := by
      dsimp [denseHierarchyX]
      norm_num only [Nat.cast_pow, Nat.cast_ofNat]
      rw [Real.log_pow]
    have hlog16lt : Real.log (16 : ℝ) < 4 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
      have hlt : Real.log 2 < (1 : ℝ) :=
        Real.log_two_lt_d9.trans (by norm_num)
      simpa using mul_lt_mul_of_pos_left hlt (show (0 : ℝ) < 4 by norm_num)
    have hN1nat : N + 1 ≤ 2 * N := by omega
    have hN1 : (((N + 1 : ℕ) : ℝ)) ≤ 2 * (N : ℝ) := by exact_mod_cast hN1nat
    have hN1pos : (0 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by positivity
    have h8h : (8 : ℝ) ≤ h := by exact_mod_cast (show 8 ≤ h by omega)
    rw [hlognext] at hlogle
    calc
      Real.log (X : ℝ) ≤ ((N + 1 : ℕ) : ℝ) * Real.log 16 := hlogle
      _ ≤ ((N + 1 : ℕ) : ℝ) * 4 :=
        mul_le_mul_of_nonneg_left hlog16lt.le hN1pos
      _ ≤ (2 * (N : ℝ)) * 4 := mul_le_mul_of_nonneg_right hN1 (by norm_num)
      _ = 8 * (N : ℝ) := by ring
      _ ≤ (h : ℝ) * (N : ℝ) := mul_le_mul_of_nonneg_right h8h (by positivity)
  have hC0eq : C0 = h ^ 1000 := rfl
  have hFbound : (2 * 1048576 * K : ℝ) / Real.log 2 ≤ (h : ℝ) := by
    have hF : Fcoef + 2 ≤ h :=
      (le_max_right (max (1001 + 2) (2 * (2 * K + 1)))
        (Fcoef + 2)).trans
          ((le_max_left (max (max (1001 + 2) (2 * (2 * K + 1)))
            (Fcoef + 2)) (1000 * denseRootCoefficient L + 4)).trans hh)
    have hlog2half : (1 / 2 : ℝ) < Real.log 2 :=
      (by norm_num : (1 / 2 : ℝ) < 0.6931471803).trans Real.log_two_gt_d9
    have hKR : (0 : ℝ) ≤ K := by positivity
    have hcast : (Fcoef : ℝ) ≤ h := by exact_mod_cast (show Fcoef ≤ h by omega)
    dsimp [Fcoef] at hcast
    push_cast at hcast
    rw [div_le_iff₀ (Real.log_pos (by norm_num))]
    have hhalf : (2 * 1048576 * (K : ℝ)) ≤ (h : ℝ) / 2 := by
      calc
        2 * 1048576 * (K : ℝ) = (4194304 * (K : ℝ)) / 2 := by ring
        _ ≤ (h : ℝ) / 2 := div_le_div_of_nonneg_right hcast (by norm_num)
    have hhmul : (h : ℝ) / 2 ≤ (h : ℝ) * Real.log 2 := by
      have hh0 : (0 : ℝ) ≤ h := by positivity
      calc
        (h : ℝ) / 2 = (h : ℝ) * (1 / 2) := by ring
        _ ≤ (h : ℝ) * Real.log 2 :=
          mul_le_mul_of_nonneg_left hlog2half.le hh0
    exact hhalf.trans hhmul
  have hV0 : 0 ≤ V := by
    dsimp [V, P]
    apply localEulerProduct_nonneg
    · intro p hp; positivity
    · intro p hp
      have hpprime := (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1).2
      have hpR : (0 : ℝ) < p := by exact_mod_cast hpprime.pos
      exact (div_le_one hpR).2 (by exact_mod_cast hpprime.one_le)
  have hscaled' : (N : ℝ) * V ≤ (h : ℝ) ^ (100 : ℕ) := by
    simpa [V, P, z, y, h] using hscaledN
  have hEden4 : 4 ≤ Eden := by simpa [Eden, P, z, y] using hE4N
  have hEdenPos : 0 < Eden := lt_of_lt_of_le (by norm_num) hEden4
  have hEplus0 : 0 ≤ Eplus := by dsimp [Eplus]; positivity
  have hA0 : 0 ≤ V * Eplus := mul_nonneg hV0 hEplus0
  have hzlarge : 2 * (2 * K + 1) ≤ z := by
    have hfixed : 2 * (2 * K + 1) ≤ h :=
      (le_max_right (1001 + 2) (2 * (2 * K + 1))).trans
        ((le_max_left (max (1001 + 2) (2 * (2 * K + 1))) (Fcoef + 2)).trans
          ((le_max_left (max (max (1001 + 2) (2 * (2 * K + 1)))
            (Fcoef + 2)) (1000 * denseRootCoefficient L + 4)).trans hh))
    calc
      2 * (2 * K + 1) ≤ h := hfixed
      _ ≤ 16 ^ (h ^ 2) :=
        (hierarchy_self_le_two_pow h).trans <| by
          calc
            2 ^ h ≤ 16 ^ h := Nat.pow_le_pow_left (by norm_num) h
            _ ≤ 16 ^ (h ^ 2) := Nat.pow_le_pow_right (by omega)
              (Nat.le_pow (by omega))
      _ = z := by simp [z, denseHierarchyZ, denseLowerExponent, h, pow_two]
  have hprime : ∀ p ∈ P, p.Prime := by
    intro p hp; exact prime_of_mem_primeInterval hp
  have hsmall : ∀ p ∈ P,
      2 * (2 * K + 1 : ℕ) * (1 / (p : ℝ)) ≤ 1 := by
    intro p hp
    have hpz := (mem_primeInterval_bounds hp).1
    have hpR : (0 : ℝ) < p := by exact_mod_cast (hprime p hp).pos
    rw [show 2 * (2 * K + 1 : ℕ) * (1 / (p : ℝ)) =
      ((2 * (2 * K + 1 : ℕ) : ℕ) : ℝ) / p by push_cast; ring]
    exact (div_le_one hpR).2 (by exact_mod_cast hzlarge.trans hpz.le)
  have hnumPower : (V * Eplus) ^ (K + 1) ≤ V ^ K := by
    have hraw := combinedEulerProduct_pow_le (K + 1) (by omega) P
      (fun p ↦ 1 / (p : ℝ)) (fun p hp ↦ by positivity) (fun p hp ↦ by
        have hpR : (0 : ℝ) < p := by exact_mod_cast (hprime p hp).pos
        exact (div_le_one hpR).2 (by exact_mod_cast (hprime p hp).one_le))
    have hEeq : (∏ p ∈ P, (1 + (1 / (p : ℝ)) / ((K + 1 : ℕ) : ℝ))) =
        Eplus := by
      dsimp [Eplus]
      apply Finset.prod_congr rfl
      intro p hp
      congr 1
      field_simp
    change (V * (∏ p ∈ P,
      (1 + (1 / (p : ℝ)) / ((K + 1 : ℕ) : ℝ)))) ^ (K + 1) ≤ V ^ K at hraw
    rw [hEeq] at hraw
    exact hraw
  have hdenPower : 1 ≤ V ^ 2 * Eden ^ (2 * K + 1) := by
    have hraw := one_le_denominatorEulerProduct K (by omega) P
      (fun p ↦ 1 / (p : ℝ)) (fun p hp ↦ by positivity) hsmall
    have hEeq : (∏ p ∈ P, (1 + (1 / (p : ℝ)) / (K : ℝ))) = Eden := by
      dsimp [Eden]
      apply Finset.prod_congr rfl
      intro p hp
      congr 1
      field_simp
    change 1 ≤ V ^ 2 *
      (∏ p ∈ P, (1 + (1 / (p : ℝ)) / (K : ℝ))) ^ (2 * K + 1) at hraw
    rw [hEeq] at hraw
    exact hraw
  have hratioPower : ((V * Eplus) / Eden) ^ M ≤ V ^ (M + 1) := by
    dsimp [M]
    exact hierarchy_euler_ratio_pow_le K (V * Eplus) V Eden
      hA0 hV0 hEdenPos hnumPower hdenPower
  have hMpos : M ≠ 0 := by
    dsimp [M]
    exact Nat.mul_ne_zero (by omega) (by omega)
  have hQ2 : ((2 * 1048576 * (K : ℝ) / Real.log 2) *
      (C0 : ℝ) * Real.log X * (h : ℝ) * W *
        ((V * Eplus) / Eden)) ≤
      (N : ℝ) * (h : ℝ) ^ (1005 : ℕ) * ((V * Eplus) / Eden) := by
    have hratio0 : 0 ≤ (V * Eplus) / Eden := div_nonneg hA0 hEdenPos.le
    have hC0R : (C0 : ℝ) = (h : ℝ) ^ (1000 : ℕ) := by
      exact_mod_cast hC0eq
    rw [hC0R]
    calc
      (2 * 1048576 * (K : ℝ) / Real.log 2) * (h : ℝ) ^ 1000 *
          Real.log X * (h : ℝ) * W * ((V * Eplus) / Eden) ≤
        (h : ℝ) * (h : ℝ) ^ 1000 * ((h : ℝ) * (N : ℝ)) *
          (h : ℝ) * ((h : ℝ) ^ 2) * ((V * Eplus) / Eden) := by
            gcongr
      _ = (N : ℝ) * (h : ℝ) ^ 1005 * ((V * Eplus) / Eden) := by ring
  have hQ2nonneg : 0 ≤ ((2 * 1048576 * (K : ℝ) / Real.log 2) *
      (C0 : ℝ) * Real.log X * (h : ℝ) * W *
        ((V * Eplus) / Eden)) := by positivity
  have hQ2pow : (((2 * 1048576 * (K : ℝ) / Real.log 2) *
      (C0 : ℝ) * Real.log X * (h : ℝ) * W *
        ((V * Eplus) / Eden)) ^ M) ≤ 1 := by
    let Q := (2 * 1048576 * (K : ℝ) / Real.log 2) *
      (C0 : ℝ) * Real.log X * (h : ℝ) * W * ((V * Eplus) / Eden)
    have hpowQ := pow_le_pow_left₀ hQ2nonneg hQ2 M
    have hNVpow : ((N : ℝ) * V) ^ (M + 1) ≤
        ((h : ℝ) ^ 100) ^ (M + 1) :=
      pow_le_pow_left₀ (mul_nonneg (by positivity) hV0) hscaled' (M + 1)
    have hbound : (N : ℝ) * Q ^ M ≤ (h : ℝ) ^ Dexp := by
      calc
        (N : ℝ) * Q ^ M ≤ (N : ℝ) *
            ((N : ℝ) * (h : ℝ) ^ 1005 * ((V * Eplus) / Eden)) ^ M :=
          mul_le_mul_of_nonneg_left hpowQ (by positivity)
        _ = (h : ℝ) ^ (1005 * M) * (N : ℝ) ^ (M + 1) *
            (((V * Eplus) / Eden) ^ M) := by ring
        _ ≤ (h : ℝ) ^ (1005 * M) * (N : ℝ) ^ (M + 1) *
            (V ^ (M + 1)) := by gcongr
        _ = (h : ℝ) ^ (1005 * M) * (((N : ℝ) * V) ^ (M + 1)) := by ring
        _ ≤ (h : ℝ) ^ (1005 * M) * (((h : ℝ) ^ 100) ^ (M + 1)) := by
          gcongr
        _ = (h : ℝ) ^ Dexp := by dsimp [Dexp]; ring
    have hDR : (h : ℝ) ^ Dexp ≤ (N : ℝ) := by exact_mod_cast hDpow
    have hNposR : (0 : ℝ) < N := by exact_mod_cast hN
    have hQN : (N : ℝ) * Q ^ M ≤ (N : ℝ) := hbound.trans hDR
    have : Q ^ M ≤ 1 := by nlinarith [mul_pos hNposR (show 0 < (1 : ℝ) by norm_num)]
    simpa [Q]
  have hQ2le : ((2 * 1048576 * (K : ℝ) / Real.log 2) *
      (C0 : ℝ) * Real.log X * (h : ℝ) * W *
        ((V * Eplus) / Eden)) ≤ 1 := by
    exact (pow_le_pow_iff_left₀ hQ2nonneg zero_le_one hMpos).mp (by simpa using hQ2pow)
  have hzposNat : 0 < z := by simp [z, denseHierarchyZ]
  have hC0posNat : 0 < C0 := by
    rw [hC0eq]
    exact pow_pos hhpos 1000
  have hDmainPos : 0 < Dmain := by
    dsimp [Dmain]
    positivity
  have hterm2 : (h : ℝ) * U2 ≤ Dmain := by
    let Q := (2 * 1048576 * (K : ℝ) / Real.log 2) *
      (C0 : ℝ) * Real.log X * (h : ℝ) * W * ((V * Eplus) / Eden)
    have hQ : Q ≤ 1 := by simpa [Q] using hQ2le
    have heq : (h : ℝ) * U2 = Q * Dmain := by
      dsimp [Q, U2, Dmain]
      field_simp [show (Real.log 2) ≠ 0 by positivity,
        show (C0 : ℝ) ≠ 0 by exact_mod_cast hC0posNat.ne',
        show (K : ℝ) ≠ 0 by exact_mod_cast (show 0 < K by omega).ne',
        hlogXpos.ne', hEdenPos.ne']
    rw [heq]
    exact (mul_le_mul_of_nonneg_right hQ hDmainPos.le).trans_eq (one_mul _)
  have hNupper : N ≤ 2 ^ (h + 1) := by
    exact (Nat.lt_pow_succ_log_self (by norm_num) N).le
  have hsmall1Nat : N * h ^ 1003 ≤ z := by
    calc
      N * h ^ 1003 ≤ 2 ^ (h + 1) * 2 ^ h := Nat.mul_le_mul hNupper hpoly
      _ = 2 ^ (2 * h + 1) := by
        rw [← pow_add]
        congr 1
        omega
      _ ≤ 2 ^ (4 * (h * h)) := Nat.pow_le_pow_right (by omega) (by nlinarith)
      _ = 16 ^ (h * h) := by
        rw [show (16 : ℕ) = 2 ^ 4 by norm_num, pow_mul]
      _ = z := by simp [z, denseHierarchyZ, denseLowerExponent, h, pow_two]
  have hQ1coef : (1048576 * (K : ℝ) / Real.log 2) ≤ (h : ℝ) := by
    have hnonneg : (0 : ℝ) ≤ 1048576 * (K : ℝ) / Real.log 2 := by positivity
    calc
      1048576 * (K : ℝ) / Real.log 2 ≤
          2 * (1048576 * (K : ℝ) / Real.log 2) := by nlinarith
      _ = 2 * 1048576 * (K : ℝ) / Real.log 2 := by ring
      _ ≤ (h : ℝ) := hFbound
  have hQ1num : (1048576 * (K : ℝ) / Real.log 2) *
      (C0 : ℝ) * Real.log X * (h : ℝ) ≤ (z : ℝ) := by
    have hC0R : (C0 : ℝ) = (h : ℝ) ^ (1000 : ℕ) := by exact_mod_cast hC0eq
    rw [hC0R]
    calc
      (1048576 * (K : ℝ) / Real.log 2) * (h : ℝ) ^ 1000 *
          Real.log X * (h : ℝ) ≤
        (h : ℝ) * (h : ℝ) ^ 1000 * ((h : ℝ) * (N : ℝ)) * (h : ℝ) := by
          gcongr
      _ = (N : ℝ) * (h : ℝ) ^ 1003 := by ring
      _ ≤ (z : ℝ) := by exact_mod_cast hsmall1Nat
  have hterm1 : (h : ℝ) * U1 ≤ Dmain := by
    let Q := ((1048576 * (K : ℝ) / Real.log 2) *
      (C0 : ℝ) * Real.log X * (h : ℝ)) / ((z : ℝ) * Eden)
    have hdenQ : (0 : ℝ) < (z : ℝ) * Eden := by positivity
    have hQ : Q ≤ 1 := by
      dsimp [Q]
      rw [div_le_one hdenQ]
      exact hQ1num.trans (by
        calc
          (z : ℝ) ≤ (z : ℝ) * 4 := by nlinarith
          _ ≤ (z : ℝ) * Eden := mul_le_mul_of_nonneg_left hEden4 (by positivity))
    have heq : (h : ℝ) * U1 = Q * Dmain := by
      dsimp [Q, U1, Dmain]
      field_simp [show (Real.log 2) ≠ 0 by positivity,
        show (C0 : ℝ) ≠ 0 by exact_mod_cast hC0posNat.ne',
        show (K : ℝ) ≠ 0 by exact_mod_cast (show 0 < K by omega).ne',
        hlogXpos.ne', show (z : ℝ) ≠ 0 by exact_mod_cast hzposNat.ne',
        hEdenPos.ne']
    rw [heq]
    exact (mul_le_mul_of_nonneg_right hQ hDmainPos.le).trans_eq (one_mul _)
  have hh6000 : 6000 ≤ h := by
    have hF : Fcoef + 2 ≤ h :=
      (le_max_right (max (1001 + 2) (2 * (2 * K + 1)))
        (Fcoef + 2)).trans
          ((le_max_left (max (max (1001 + 2) (2 * (2 * K + 1)))
            (Fcoef + 2)) (1000 * denseRootCoefficient L + 4)).trans hh)
    dsimp [Fcoef] at hF
    omega
  have hRoneSq : R + 1 ≤ h ^ 2 := by
    calc
      R + 1 ≤ 1001 * h := by nlinarith
      _ ≤ h * h := by nlinarith
      _ = h ^ 2 := by ring
  let Jy := denseUpperExponent N
  have hsixR : 6 * R ≤ h ^ 4 := by
    calc
      6 * R ≤ 6000 * h := by nlinarith
      _ ≤ h * h := by nlinarith
      _ ≤ h ^ 4 := by
        simpa [pow_two] using
          (Nat.pow_le_pow_right (n := h) hhpos (by omega : 2 ≤ 4))
  have hthreeExp : 3 * R * Jy ≤ N / 2 := by
    apply (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).2
    calc
      3 * R * Jy * 2 = Jy * (6 * R) := by ring
      _ ≤ Jy * h ^ 4 := Nat.mul_le_mul_left Jy hsixR
      _ ≤ N := by
        dsimp [Jy, denseUpperExponent]
        exact Nat.div_mul_le_self N (h ^ 4)
  have hpolyDisc : N * h ^ 1008 ≤ 2 ^ N := by
    have hhN : h ≤ N := Nat.log_le_self 2 N
    calc
      N * h ^ 1008 ≤ N * N ^ 1008 :=
        Nat.mul_le_mul_left N (Nat.pow_le_pow_left hhN 1008)
      _ = N ^ 1009 := by ring
      _ ≤ 2 ^ N := hNpoly
  have htwoNle : 2 ^ N ≤ 16 ^ (N / 2) := by
    rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_mul]
    apply Nat.pow_le_pow_right (by omega)
    have hNlarge : 6000 ≤ N := hh6000.trans (Nat.log_le_self 2 N)
    omega
  have hhugeDisc : N * h ^ 1008 * y ^ (3 * R) ≤ X := by
    calc
      N * h ^ 1008 * y ^ (3 * R) ≤ 2 ^ N * 16 ^ (N / 2) := by
        apply Nat.mul_le_mul hpolyDisc
        dsimp [y, denseHierarchyY, Jy]
        rw [← pow_mul]
        exact Nat.pow_le_pow_right (by omega) (by simpa [mul_comm] using hthreeExp)
      _ ≤ 16 ^ (N / 2) * 16 ^ (N / 2) :=
        Nat.mul_le_mul_right _ htwoNle
      _ = 16 ^ (2 * (N / 2)) := by rw [← pow_add]; congr 1 <;> omega
      _ ≤ 16 ^ N := Nat.pow_le_pow_right (by omega) (by omega)
      _ = denseHierarchyX N := rfl
      _ ≤ X := hXlower
  have hyRpos : 0 < y ^ R := pow_pos (by simp [y, denseHierarchyY]) R
  have hyone : y ^ R + 1 ≤ h * y ^ R := by
    calc
      y ^ R + 1 ≤ 2 * y ^ R := by omega
      _ ≤ h * y ^ R := Nat.mul_le_mul_right _ (by omega)
  have hdiscNum : (2 * 1048576 * (K : ℝ) / Real.log 2) *
      (C0 : ℝ) * Real.log X * (h : ℝ) *
      (((R + 1) * y ^ R : ℕ) : ℝ) * W * ((y ^ R : ℕ) : ℝ) *
        ((y ^ R + 1 : ℕ) : ℝ) ≤ (X : ℝ) := by
    have hC0R : (C0 : ℝ) = (h : ℝ) ^ (1000 : ℕ) := by exact_mod_cast hC0eq
    have hfirstCast : (((R + 1) * y ^ R : ℕ) : ℝ) ≤
        (h : ℝ) ^ 2 * (y ^ R : ℕ) := by
      push_cast
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hRoneSq)
        (by positivity)
    have hlastCast : ((y ^ R + 1 : ℕ) : ℝ) ≤
        (h : ℝ) * (y ^ R : ℕ) := by exact_mod_cast hyone
    rw [hC0R]
    calc
      (2 * 1048576 * (K : ℝ) / Real.log 2) * (h : ℝ) ^ 1000 *
          Real.log X * (h : ℝ) * (((R + 1) * y ^ R : ℕ) : ℝ) * W *
          ((y ^ R : ℕ) : ℝ) * ((y ^ R + 1 : ℕ) : ℝ) ≤
        (h : ℝ) * (h : ℝ) ^ 1000 * ((h : ℝ) * (N : ℝ)) *
          (h : ℝ) * ((h : ℝ) ^ 2 * (y ^ R : ℕ)) * ((h : ℝ) ^ 2) *
          ((y ^ R : ℕ) : ℝ) * ((h : ℝ) * (y ^ R : ℕ)) := by
            gcongr
      _ = (N : ℝ) * (h : ℝ) ^ 1008 * ((y ^ (3 * R) : ℕ) : ℝ) := by
        push_cast
        ring
      _ ≤ (X : ℝ) := by exact_mod_cast hhugeDisc
  have hterm3 : (h : ℝ) * U3 ≤ Dmain := by
    let Q := ((2 * 1048576 * (K : ℝ) / Real.log 2) *
      (C0 : ℝ) * Real.log X * (h : ℝ) *
      (((R + 1) * y ^ R : ℕ) : ℝ) * W * ((y ^ R : ℕ) : ℝ) *
        ((y ^ R + 1 : ℕ) : ℝ)) / ((X : ℝ) * Eden)
    have hdenQ : (0 : ℝ) < (X : ℝ) * Eden := by positivity
    have hQ : Q ≤ 1 := by
      dsimp [Q]
      rw [div_le_one hdenQ]
      exact hdiscNum.trans (by
        calc
          (X : ℝ) ≤ (X : ℝ) * 4 := by nlinarith
          _ ≤ (X : ℝ) * Eden := mul_le_mul_of_nonneg_left hEden4 (by positivity))
    have heq : (h : ℝ) * U3 = Q * Dmain := by
      dsimp [Q, U3, Dmain]
      field_simp [show (Real.log 2) ≠ 0 by positivity,
        show (C0 : ℝ) ≠ 0 by exact_mod_cast hC0posNat.ne',
        show (K : ℝ) ≠ 0 by exact_mod_cast (show 0 < K by omega).ne',
        hlogXpos.ne', show (X : ℝ) ≠ 0 by exact_mod_cast hXposNat.ne',
        hEdenPos.ne']
    rw [heq]
    exact (mul_le_mul_of_nonneg_right hQ hDmainPos.le).trans_eq (one_mul _)
  have hnum' : (∑ n ∈ Finset.Icc 1 X, (t (K + 1) n : ℝ)) ≤ U1 + U2 + U3 := by
    simpa [L, z, y, R, P, V, Eplus, W, U1, U2, U3] using hnum
  have hden' : Dmain ≤ ∑ n ∈ Finset.Icc 1 X, (t K n : ℝ) := by
    simpa [P, Eden, C0, Dmain] using hden
  have hhsum := mul_le_mul_of_nonneg_left hnum' (show (0 : ℝ) ≤ h by positivity)
  calc
    (h : ℝ) * (∑ n ∈ Finset.Icc 1 X, (t (K + 1) n : ℝ)) ≤
        (h : ℝ) * (U1 + U2 + U3) := hhsum
    _ = (h : ℝ) * U1 + (h : ℝ) * U2 + (h : ℝ) * U3 := by ring
    _ ≤ Dmain + Dmain + Dmain := add_le_add (add_le_add hterm1 hterm2) hterm3
    _ = 3 * Dmain := by ring
    _ ≤ 3 * (∑ n ∈ Finset.Icc 1 X, (t K n : ℝ)) :=
      mul_le_mul_of_nonneg_left hden' (by norm_num)

/-- Dense-grid specialization of the uniform adjacent comparison. -/
theorem eventually_dense_adjacent_three_mul_bound (K : ℕ) (hK : 2 ≤ K) :
    ∀ᶠ N : ℕ in atTop,
      (denseHierarchyLog N : ℝ) *
          (∑ n ∈ Finset.Icc 1 (denseHierarchyX N), (t (K + 1) n : ℝ)) ≤
        3 * (∑ n ∈ Finset.Icc 1 (denseHierarchyX N), (t K n : ℝ)) := by
  filter_upwards [eventually_dense_adjacent_three_mul_bound_uniform K hK]
    with N hN
  exact hN (denseHierarchyX N) le_rfl
    (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ N))

end OpenProofs.Lib.P394Imported
end

/- Source unit: DenseHierarchyLittleO.lean -/
section
/- Adapted from Will Blair, MIT License, commit4f915a323443bfb1709a6805a013812016dca88a.
   Original path: starfleet/erdos-394/Research/DenseHierarchyLittleO.lean.
   Local namespace and imports isolated; see README.md and LICENSE. -/

/-!
# All-cutoff adjacent little-o theorem
-/

open Nat Finset Filter Asymptotics
open scoped Topology

namespace OpenProofs.Lib.P394Imported

/-- The uniform dense-grid comparison implies the required little-o relation
for real cutoffs. -/
theorem dense_adjacent_isLittleO (K : ℕ) (hK : 2 ≤ K) :
    (fun x : ℝ ↦ Tsum (K + 1) x) =o[atTop]
      (fun x : ℝ ↦ Tsum K x) := by
  have hcomp := eventually_dense_adjacent_three_mul_bound_uniform K hK
  rw [eventually_atTop] at hcomp
  obtain ⟨N0, hcomp⟩ := hcomp
  apply Asymptotics.IsLittleO.of_bound
  intro c hc
  obtain ⟨H : ℕ, hH⟩ := exists_nat_gt (3 / c)
  have hHpos : 0 < H := by
    have hthree : (0 : ℝ) < 3 / c := by positivity
    exact_mod_cast hthree.trans hH
  have hthreecH : (3 : ℝ) ≤ c * (H : ℝ) := by
    have := (div_lt_iff₀ hc).mp hH
    nlinarith
  let A := max N0 (2 ^ H)
  filter_upwards [eventually_ge_atTop (((16 ^ A : ℕ) : ℝ))] with x hx
  let X := ⌊x⌋₊
  let N := Nat.log 16 X
  let h := denseHierarchyLog N
  have hAX : 16 ^ A ≤ X := by
    dsimp [X]
    exact Nat.le_floor hx
  have hXpos : 0 < X := (pow_pos (by norm_num) A).trans_le hAX
  have hAN : A ≤ N := by
    dsimp [N]
    exact Nat.le_log_of_pow_le (by norm_num) hAX
  have hN0 : N0 ≤ N := (le_max_left N0 (2 ^ H)).trans hAN
  have hHN : 2 ^ H ≤ N := (le_max_right N0 (2 ^ H)).trans hAN
  have hHh : H ≤ h := by
    dsimp [h, denseHierarchyLog]
    exact Nat.le_log_of_pow_le (by norm_num) hHN
  have hhpos : 0 < h := hHpos.trans_le hHh
  have hgridLower : denseHierarchyX N ≤ X := by
    dsimp [denseHierarchyX, N]
    exact Nat.pow_log_le_self 16 hXpos.ne'
  have hgridUpper : X ≤ denseHierarchyX (N + 1) := by
    dsimp [denseHierarchyX, N]
    exact (Nat.lt_pow_succ_log_self (by norm_num) X).le
  have hfinite := hcomp N hN0 X hgridLower hgridUpper
  let F : ℝ := ∑ n ∈ Finset.Icc 1 X, (t (K + 1) n : ℝ)
  let G : ℝ := ∑ n ∈ Finset.Icc 1 X, (t K n : ℝ)
  have hF0 : 0 ≤ F := by dsimp [F]; positivity
  have hG0 : 0 ≤ G := by dsimp [G]; positivity
  have hfinite' : (h : ℝ) * F ≤ 3 * G := by
    simpa [h, F, G] using hfinite
  have hscale : (3 : ℝ) ≤ c * (h : ℝ) := by
    have hcast : (H : ℝ) ≤ h := by exact_mod_cast hHh
    exact hthreecH.trans (mul_le_mul_of_nonneg_left hcast hc.le)
  have hright : 3 * G ≤ (c * (h : ℝ)) * G :=
    mul_le_mul_of_nonneg_right hscale hG0
  have hmul : (h : ℝ) * F ≤ (h : ℝ) * (c * G) := by
    calc
      (h : ℝ) * F ≤ 3 * G := hfinite'
      _ ≤ (c * (h : ℝ)) * G := hright
      _ = (h : ℝ) * (c * G) := by ring
  have hFG : F ≤ c * G :=
    le_of_mul_le_mul_left hmul (show (0 : ℝ) < h by exact_mod_cast hhpos)
  dsimp [Tsum]
  change ‖F‖ ≤ c * ‖G‖
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hF0, abs_of_nonneg hG0]
  exact hFG

/-- The affirmative second assertion of Erdős Problem 394. -/
theorem erdos394_second_target_proved : SecondQuestion := by
  intro K hK
  exact dense_adjacent_isLittleO K hK

end OpenProofs.Lib.P394Imported
end
