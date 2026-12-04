import FormalConjectures.ErdosProblems.«886»

/-!
# `Erdos886.erdos_886.variants.rosenfeld_bound`

Upstream: `Erdos886.erdos_886.variants.rosenfeld_bound` (category research solved), `FormalConjectures/ErdosProblems/886.lean` line 69.
Proof idea: For every `n ≥ 1`, let `D` be the set of divisors `d` of `n` in
`[n^(1/2), n^(1/2) + C * n^(1/4)]`. Map each `d ∈ D` to the natural number `f d = d + n / d`.
Since `d ≥ n^(1/2)`, `f` is strictly increasing (hence injective) on `D`. Moreover,
`(f d - 2 * n^(1/2)) * d = (d - n^(1/2))^2 ∈ [0, C^2 * n^(1/2)] ⊆ [0, C^2 * d]`,
so every value `f d` lies in the real interval `[2 * n^(1/2), 2 * n^(1/2) + C^2]`.
Any finite set of natural numbers inside an interval of length `C^2` has cardinality at most `1 + C^2`.
-/

open Nat Filter
open Erdos886

namespace OpenProofs.Erdos886

theorem erdos_886.variants.rosenfeld_bound :
    ∀ C > 0, ∀ᶠ (n : ℕ) in atTop,
    ((divisors n).filter (fun (d : ℕ) =>
      (n : ℝ) ^ (1 / 2 : ℝ) ≤ (d : ℝ) ∧ (d : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) + C * (n : ℝ) ^ (1 / 4 : ℝ))).card
      ≤ 1 + C ^ 2 := by
  intro C hC
  refine Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩
  set s : ℝ := (n : ℝ) ^ (1 / 2 : ℝ)
  set q : ℝ := (n : ℝ) ^ (1 / 4 : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hs_pos : 0 < s := Real.rpow_pos_of_pos hn_pos _
  have hs_sq : s ^ 2 = (n : ℝ) := by
    rw [show s ^ 2 = ((n : ℝ) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) by norm_cast]
    rw [← Real.rpow_mul hn_pos.le]
    norm_num
  have hq_sq : q ^ 2 = s := by
    rw [show q ^ 2 = ((n : ℝ) ^ (1 / 4 : ℝ)) ^ (2 : ℝ) by norm_cast]
    rw [← Real.rpow_mul hn_pos.le]
    norm_num
    rfl
  set D : Finset ℕ := (divisors n).filter (fun (d : ℕ) => s ≤ (d : ℝ) ∧ (d : ℝ) ≤ s + C * q)
  set f : ℕ → ℕ := fun d => d + n / d
  set S : Finset ℕ := D.image f
  have hmul : ∀ d ∈ D, (d : ℝ) * ((n / d : ℕ) : ℝ) = (n : ℝ) := by
    intro d hd
    have hdvd : d ∣ n := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1
    exact_mod_cast Nat.mul_div_cancel' hdvd
  have hinj : Set.InjOn f (D : Set ℕ) := by
    intro d₁ hd₁ d₂ hd₂ hfeq
    have hd₁' : d₁ ∈ D := hd₁
    have hd₂' : d₂ ∈ D := hd₂
    have hs1 : s ≤ (d₁ : ℝ) := (Finset.mem_filter.mp hd₁').2.1
    have hs2 : s ≤ (d₂ : ℝ) := (Finset.mem_filter.mp hd₂').2.1
    have hm1 : (d₁ : ℝ) * ((n / d₁ : ℕ) : ℝ) = (n : ℝ) := hmul d₁ hd₁'
    have hm2 : (d₂ : ℝ) * ((n / d₂ : ℕ) : ℝ) = (n : ℝ) := hmul d₂ hd₂'
    have hfeqR : (d₁ : ℝ) + ((n / d₁ : ℕ) : ℝ) = (d₂ : ℝ) + ((n / d₂ : ℕ) : ℝ) := by
      exact_mod_cast hfeq
    have hprod : ((d₂ : ℝ) - (d₁ : ℝ)) * ((d₁ : ℝ) * (d₂ : ℝ) - (n : ℝ)) = 0 := by
      have h1 : ((d₁ : ℝ) + ((n / d₁ : ℕ) : ℝ)) * ((d₁ : ℝ) * (d₂ : ℝ)) =
          ((d₂ : ℝ) + ((n / d₂ : ℕ) : ℝ)) * ((d₁ : ℝ) * (d₂ : ℝ)) := by
        rw [hfeqR]
      nlinarith
    rcases lt_trichotomy d₁ d₂ with hlt | heq | hgt
    · have hltR : (d₁ : ℝ) < (d₂ : ℝ) := by exact_mod_cast hlt
      have hdn : (n : ℝ) < (d₁ : ℝ) * (d₂ : ℝ) := by nlinarith [hs_sq, hs_pos]
      nlinarith
    · exact heq
    · have hgtR : (d₂ : ℝ) < (d₁ : ℝ) := by exact_mod_cast hgt
      have hdn : (n : ℝ) < (d₁ : ℝ) * (d₂ : ℝ) := by nlinarith [hs_sq, hs_pos]
      nlinarith
  have hcard_eq : D.card = S.card := (Finset.card_image_of_injOn hinj).symm
  have hbounds : ∀ x ∈ S, 2 * s ≤ (x : ℝ) ∧ (x : ℝ) ≤ 2 * s + C ^ 2 := by
    intro x hx
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
    have hds : s ≤ (d : ℝ) := (Finset.mem_filter.mp hd).2.1
    have hdu : (d : ℝ) ≤ s + C * q := (Finset.mem_filter.mp hd).2.2
    have hmd : (d : ℝ) * ((n / d : ℕ) : ℝ) = (n : ℝ) := hmul d hd
    have hfx : (f d : ℝ) = (d : ℝ) + ((n / d : ℕ) : ℝ) := by exact_mod_cast rfl
    have hid : ((f d : ℝ) - 2 * s) * (d : ℝ) = ((d : ℝ) - s) ^ 2 := by
      nlinarith
    have hsq_le : ((d : ℝ) - s) ^ 2 ≤ C ^ 2 * s := by
      have h1 : 0 ≤ (d : ℝ) - s := by linarith
      have h2 : (d : ℝ) - s ≤ C * q := by linarith
      have h3 : ((d : ℝ) - s) ^ 2 ≤ (C * q) ^ 2 := by nlinarith
      nlinarith
    constructor
    · nlinarith [sq_nonneg ((d : ℝ) - s)]
    · nlinarith [sq_nonneg C]
  rw [hcard_eq]
  rcases S.eq_empty_or_nonempty with hS | hS
  · simp only [hS, Finset.card_empty, Nat.cast_zero]
    positivity
  · set a := S.min' hS
    set b := S.max' hS
    have ha_mem : a ∈ S := Finset.min'_mem S hS
    have hb_mem : b ∈ S := Finset.max'_mem S hS
    have hab : a ≤ b := Finset.min'_le S b hb_mem
    have hsub : S ⊆ Finset.Icc a b := by
      intro x hx
      exact Finset.mem_Icc.mpr ⟨Finset.min'_le S x hx, Finset.le_max' S x hx⟩
    have hcard_le : S.card ≤ b + 1 - a := by
      calc S.card ≤ (Finset.Icc a b).card := Finset.card_le_card hsub
        _ = b + 1 - a := Nat.card_Icc a b
    have hcard_leR : (S.card : ℝ) ≤ (b : ℝ) - (a : ℝ) + 1 := by
      have h1 : (S.card : ℝ) ≤ ((b + 1 - a : ℕ) : ℝ) := by exact_mod_cast hcard_le
      have h2 : ((b + 1 - a : ℕ) : ℝ) = (b : ℝ) + 1 - (a : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
      linarith
    have ha_lo : 2 * s ≤ (a : ℝ) := (hbounds a ha_mem).1
    have hb_hi : (b : ℝ) ≤ 2 * s + C ^ 2 := (hbounds b hb_mem).2
    linarith

end OpenProofs.Erdos886
