import FormalConjectures.ErdosProblems.«886»

/-!
# `Erdos886.erdos_886.variants.rosenfeld_infinite`

Upstream: `Erdos886.erdos_886.variants.rosenfeld_infinite` (category research solved), `FormalConjectures/ErdosProblems/886.lean` line 59.
Proof idea: For each natural number `m` (representing `t = m + 10`), consider the strictly
increasing polynomial family `n(m) = (t^2 - 1)(t^2 - 4)(t^2 - 9)(t^2 - 16)`. It has four
explicit, strictly ordered divisors `d4 < d3 < d2 < d1` given by `(t-3)(t-2)(t+1)(t+4)`,
`(t^2-9)(t^2-4)`, `(t^2-9)(t^2-1)`, and `(t^2-4)(t^2-1)`. Direct polynomial identities show
`n(m) < d4^2`, `(t^4 - 16 t^2)^2 ≤ n(m)`, and `(t^2 - 10)^4 ≤ n(m)`, which place all four
divisors strictly inside `(n(m)^(1/2), n(m)^(1/2) + 16 n(m)^(1/4))`. Since `n` is strictly
monotone, there are infinitely many such integers.
-/

open Nat Filter
open Erdos886

namespace OpenProofs.Erdos886

private def rosenfeldN (m : ℕ) : ℕ :=
  (m + 6) * (m + 7) * (m + 8) * (m + 9) * (m + 11) * (m + 12) * (m + 13) * (m + 14)

private def rosenfeldD4 (m : ℕ) : ℕ :=
  (m + 7) * (m + 8) * (m + 11) * (m + 14)

private def rosenfeldD3 (m : ℕ) : ℕ :=
  (m + 7) * (m + 8) * (m + 12) * (m + 13)

private def rosenfeldD2 (m : ℕ) : ℕ :=
  (m + 7) * (m + 9) * (m + 11) * (m + 13)

private def rosenfeldD1 (m : ℕ) : ℕ :=
  (m + 8) * (m + 9) * (m + 11) * (m + 12)

private lemma rosenfeldN_strictMono : StrictMono rosenfeldN := by
  intro a b hab
  unfold rosenfeldN
  gcongr

private lemma rosenfeldD4_lt_D3 (m : ℕ) : rosenfeldD4 m < rosenfeldD3 m := by
  have h : rosenfeldD3 m = rosenfeldD4 m + (2 * m ^ 2 + 30 * m + 112) := by
    unfold rosenfeldD3 rosenfeldD4
    ring
  omega

private lemma rosenfeldD3_lt_D2 (m : ℕ) : rosenfeldD3 m < rosenfeldD2 m := by
  have h : rosenfeldD2 m = rosenfeldD3 m + (3 * m ^ 2 + 60 * m + 273) := by
    unfold rosenfeldD2 rosenfeldD3
    ring
  omega

private lemma rosenfeldD2_lt_D1 (m : ℕ) : rosenfeldD2 m < rosenfeldD1 m := by
  have h : rosenfeldD1 m = rosenfeldD2 m + (5 * m ^ 2 + 100 * m + 495) := by
    unfold rosenfeldD1 rosenfeldD2
    ring
  omega

private lemma rosenfeldN_lower_bound (m : ℕ) :
    (rosenfeldN m : ℝ) ^ (1 / 2 : ℝ) < (rosenfeldD4 m : ℝ) := by
  have hlt_nat : rosenfeldN m < rosenfeldD4 m ^ 2 := by
    let c := (m + 6) * (m + 9) * (m + 12) * (m + 13)
    have hmul : rosenfeldN m = rosenfeldD4 m * c := by
      dsimp [rosenfeldN, rosenfeldD4, c]
      ring
    have hdiff : rosenfeldD4 m = c + (20 * m + 200) := by
      dsimp [rosenfeldD4, c]
      ring
    have hpos : 0 < rosenfeldD4 m := by
      unfold rosenfeldD4
      positivity
    rw [hmul, sq]
    exact Nat.mul_lt_mul_of_pos_left (by omega) hpos
  have hlt : (rosenfeldN m : ℝ) < (rosenfeldD4 m : ℝ) ^ (2 : ℝ) := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact_mod_cast hlt_nat
  have hstep := Real.rpow_lt_rpow (Nat.cast_nonneg _) hlt (by norm_num : (0 : ℝ) < 1 / 2)
  rw [← Real.rpow_mul (Nat.cast_nonneg _)] at hstep
  simpa using hstep

private lemma rosenfeldN_upper_bound (m : ℕ) :
    (rosenfeldD1 m : ℝ) <
      (rosenfeldN m : ℝ) ^ (1 / 2 : ℝ) + 16 * (rosenfeldN m : ℝ) ^ ((1 / 2 : ℝ) - (1 / 4 : ℝ)) := by
  set t : ℝ := (m : ℝ) + 10
  have ht : (10 : ℝ) ≤ t := by
    have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith
  have ht2 : (100 : ℝ) ≤ t ^ 2 := by nlinarith
  have hn_eq : (rosenfeldN m : ℝ) =
      t ^ 8 - 30 * t ^ 6 + 273 * t ^ 4 - 820 * t ^ 2 + 576 := by
    unfold rosenfeldN
    push_cast
    dsimp [t]
    ring
  have hd1_eq : (rosenfeldD1 m : ℝ) = t ^ 4 - 5 * t ^ 2 + 4 := by
    unfold rosenfeldD1
    push_cast
    dsimp [t]
    ring
  have h_half : t ^ 4 - 16 * t ^ 2 ≤ (rosenfeldN m : ℝ) ^ (1 / 2 : ℝ) := by
    have ha_nonneg : 0 ≤ t ^ 4 - 16 * t ^ 2 := by nlinarith
    have hsq : (t ^ 4 - 16 * t ^ 2) ^ (2 : ℝ) ≤ (rosenfeldN m : ℝ) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, hn_eq]
      have hdiff : (t ^ 8 - 30 * t ^ 6 + 273 * t ^ 4 - 820 * t ^ 2 + 576) -
          (t ^ 4 - 16 * t ^ 2) ^ 2 =
          2 * t ^ 6 + t ^ 2 * (17 * t ^ 2 - 820) + 576 := by ring
      have hpos : 0 ≤ 2 * t ^ 6 + t ^ 2 * (17 * t ^ 2 - 820) + 576 := by
        have h1 : 0 ≤ t ^ 6 := by positivity
        have h2 : 0 ≤ t ^ 2 * (17 * t ^ 2 - 820) := by nlinarith
        linarith
      linarith
    have hstep := Real.rpow_le_rpow (by positivity) hsq (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [← Real.rpow_mul ha_nonneg] at hstep
    simpa using hstep
  have h_quarter : t ^ 2 - 10 ≤ (rosenfeldN m : ℝ) ^ (1 / 4 : ℝ) := by
    have hb_nonneg : 0 ≤ t ^ 2 - 10 := by linarith
    have hpow : (t ^ 2 - 10) ^ (4 : ℝ) ≤ (rosenfeldN m : ℝ) := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, hn_eq]
      have hdiff : (t ^ 8 - 30 * t ^ 6 + 273 * t ^ 4 - 820 * t ^ 2 + 576) -
          (t ^ 2 - 10) ^ 4 =
          t ^ 4 * (10 * t ^ 2 - 327) + (3180 * t ^ 2 - 9424) := by ring
      have hpos : 0 ≤ t ^ 4 * (10 * t ^ 2 - 327) + (3180 * t ^ 2 - 9424) := by
        have h1 : 0 ≤ t ^ 4 * (10 * t ^ 2 - 327) := by
          have : 0 ≤ t ^ 4 := by positivity
          nlinarith
        linarith
      linarith
    have hstep := Real.rpow_le_rpow (by positivity) hpow (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.rpow_mul hb_nonneg] at hstep
    simpa using hstep
  have hexp : (1 / 2 : ℝ) - (1 / 4 : ℝ) = (1 / 4 : ℝ) := by norm_num
  rw [hexp, hd1_eq]
  linarith

private lemma rosenfeldN_mem (m : ℕ) :
    4 ≤ (Erdos886Divisors (rosenfeldN m) (1 / 4) 16).card := by
  have h43 := rosenfeldD4_lt_D3 m
  have h32 := rosenfeldD3_lt_D2 m
  have h21 := rosenfeldD2_lt_D1 m
  have hlo := rosenfeldN_lower_bound m
  have hhi := rosenfeldN_upper_bound m
  have hn_ne : rosenfeldN m ≠ 0 := by
    unfold rosenfeldN
    positivity
  let S : Finset ℕ := {rosenfeldD4 m, rosenfeldD3 m, rosenfeldD2 m, rosenfeldD1 m}
  have hcard : S.card = 4 := by
    dsimp [S]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp; omega
    · simp; omega
    · simp; omega
  have hsub : S ⊆ Erdos886Divisors (rosenfeldN m) (1 / 4) 16 := by
    intro d hd
    have hbounds : rosenfeldD4 m ≤ d ∧ d ≤ rosenfeldD1 m ∧ d ∣ rosenfeldN m := by
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl | rfl
      · refine ⟨le_rfl, by omega, ⟨(m + 6) * (m + 9) * (m + 12) * (m + 13), ?_⟩⟩
        unfold rosenfeldN rosenfeldD4; ring
      · refine ⟨by omega, by omega, ⟨(m + 6) * (m + 9) * (m + 11) * (m + 14), ?_⟩⟩
        unfold rosenfeldN rosenfeldD3; ring
      · refine ⟨by omega, by omega, ⟨(m + 6) * (m + 8) * (m + 12) * (m + 14), ?_⟩⟩
        unfold rosenfeldN rosenfeldD2; ring
      · refine ⟨by omega, le_rfl, ⟨(m + 6) * (m + 7) * (m + 13) * (m + 14), ?_⟩⟩
        unfold rosenfeldN rosenfeldD1; ring
    change d ∈ (divisors (rosenfeldN m)).filter (fun (d : ℕ) =>
      (rosenfeldN m : ℝ) ^ (1 / 2 : ℝ) < (d : ℝ) ∧
      (d : ℝ) < (rosenfeldN m : ℝ) ^ (1 / 2 : ℝ) + 16 * (rosenfeldN m : ℝ) ^ (1 / 2 - (1 / 4 : ℝ)))
    rw [Finset.mem_filter]
    refine ⟨Nat.mem_divisors.mpr ⟨hbounds.2.2, hn_ne⟩, ?_, ?_⟩
    · exact lt_of_lt_of_le hlo (Nat.cast_le.mpr hbounds.1)
    · exact lt_of_le_of_lt (Nat.cast_le.mpr hbounds.2.1) hhi
  calc
    4 = S.card := hcard.symm
    _ ≤ (Erdos886Divisors (rosenfeldN m) (1 / 4) 16).card := Finset.card_le_card hsub

theorem erdos_886.variants.rosenfeld_infinite :
    Set.Infinite {n | 4 ≤ (Erdos886Divisors n (1/4) 16).card} := by
  exact Set.infinite_of_injective_forall_mem rosenfeldN_strictMono.injective rosenfeldN_mem

end OpenProofs.Erdos886
