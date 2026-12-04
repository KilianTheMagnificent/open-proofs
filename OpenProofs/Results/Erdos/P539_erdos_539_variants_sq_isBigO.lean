import FormalConjectures.ErdosProblems.«539»

/-!
# `Erdos539.erdos_539.variants.sq_isBigO`

Upstream: `Erdos539.erdos_539.variants.sq_isBigO` (category research solved), `FormalConjectures/ErdosProblems/539.lean` line 82.
Proof idea: Given `A : Finset ℕ` of size `n ≥ 2`, let `A' = A.erase 0` (size `≥ n - 1 ≥ 1`) and
fix `b₀ ∈ A'`. Writing `Q = {a / gcd(a, b) | a, b ∈ A}`, the map
`a ↦ (a / gcd(a, b₀), b₀ / gcd(a, b₀))` sends `A'` into `Q ×ˢ Q` and is injective (since `b₀ ≠ 0`,
`b₀ / d` determines `d = gcd(a, b₀)`, and `d` and `a / d` determine `a`). Hence
`n - 1 ≤ #A' ≤ #Q²`, giving `Nat.sqrt (n - 1) ≤ cofactorThreshold n` and `√n ≤ 2 * cofactorThreshold n`
for all `n ≥ 2`.
-/

open Filter
open scoped Asymptotics Finset
open Erdos539

namespace OpenProofs.Erdos539

private lemma e539s_le_threshold {n m : ℕ}
    (hm : ∀ A : Finset ℕ, #A = n → m ≤ #((A ×ˢ A).image fun (a, b) ↦ a / a.gcd b)) :
    m ≤ cofactorThreshold n := by
  have hbdd : BddAbove {k | IsCofactorLowerBound n k} := by
    refine ⟨n * n, fun k hk => ?_⟩
    refine (hk (Finset.range n) (Finset.card_range n)).trans (Finset.card_image_le.trans ?_)
    rw [Finset.card_product, Finset.card_range]
  exact le_csSup hbdd hm

private lemma e539s_card_lb {n : ℕ} (hn : 2 ≤ n) (A : Finset ℕ) (hA : #A = n) :
    Nat.sqrt (n - 1) ≤ #((A ×ˢ A).image fun (a, b) ↦ a / a.gcd b) := by
  let A' : Finset ℕ := A.erase 0
  have hA'_ge : n - 1 ≤ #A' := by
    by_cases h0 : 0 ∈ A
    · rw [show #A' = #A - 1 from Finset.card_erase_of_mem h0, hA]
    · rw [show A' = A from Finset.erase_eq_of_notMem h0, hA]; omega
  have hA'_ne : A'.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨b₀, hb₀'⟩ := hA'_ne
  have hb₀_ne : b₀ ≠ 0 := (Finset.mem_erase.mp hb₀').1
  have hb₀ : b₀ ∈ A := (Finset.mem_erase.mp hb₀').2
  let Q : Finset ℕ := (A ×ˢ A).image fun (a, b) ↦ a / a.gcd b
  let φ : ℕ → ℕ × ℕ := fun a => (a / a.gcd b₀, b₀ / a.gcd b₀)
  have hφ_sub : A'.image φ ⊆ Q ×ˢ Q := by
    intro p hp
    obtain ⟨a, ha', rfl⟩ := Finset.mem_image.mp hp
    have ha : a ∈ A := (Finset.mem_erase.mp ha').2
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨(a, b₀), Finset.mem_product.mpr ⟨ha, hb₀⟩, rfl⟩
    · refine Finset.mem_image.mpr ⟨(b₀, a), Finset.mem_product.mpr ⟨hb₀, ha⟩, ?_⟩
      dsimp only [φ]
      rw [Nat.gcd_comm]
  have hφ_inj : Set.InjOn φ (A' : Set ℕ) := by
    intro a₁ _ a₂ _ heq
    dsimp only [φ] at heq
    have hq1 : a₁ / a₁.gcd b₀ = a₂ / a₂.gcd b₀ := (Prod.mk.inj heq).1
    have hq2 : b₀ / a₁.gcd b₀ = b₀ / a₂.gcd b₀ := (Prod.mk.inj heq).2
    have hm1 : a₁.gcd b₀ * (b₀ / a₁.gcd b₀) = b₀ := Nat.mul_div_cancel' (Nat.gcd_dvd_right a₁ b₀)
    have hm2 : a₂.gcd b₀ * (b₀ / a₂.gcd b₀) = b₀ := Nat.mul_div_cancel' (Nat.gcd_dvd_right a₂ b₀)
    have hq2_pos : 0 < b₀ / a₁.gcd b₀ :=
      Nat.pos_of_ne_zero fun hz => hb₀_ne (by rw [← hm1, hz, mul_zero])
    have hd_eq : a₁.gcd b₀ = a₂.gcd b₀ :=
      Nat.eq_of_mul_eq_mul_right hq2_pos (by rw [hm1, hq2, hm2])
    calc a₁ = a₁.gcd b₀ * (a₁ / a₁.gcd b₀) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left a₁ b₀)).symm
      _ = a₂.gcd b₀ * (a₂ / a₂.gcd b₀) := by rw [hq1, hd_eq]
      _ = a₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_left a₂ b₀)
  have hsq : n - 1 ≤ #Q * #Q :=
    calc n - 1 ≤ #A' := hA'_ge
      _ = #(A'.image φ) := (Finset.card_image_of_injOn hφ_inj).symm
      _ ≤ #(Q ×ˢ Q) := Finset.card_le_card hφ_sub
      _ = #Q * #Q := Finset.card_product Q Q
  by_contra hlt
  push Not at hlt
  have hs := Nat.sqrt_le (n - 1)
  nlinarith

private lemma e539s_sqrt_le {n t : ℕ} (hn : 2 ≤ n) (ht : Nat.sqrt (n - 1) ≤ t) :
    ‖√(n : ℝ)‖ ≤ 2 * ‖(t : ℝ)‖ := by
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have hlt := Nat.lt_succ_sqrt (n - 1)
  rw [Nat.succ_eq_add_one] at hlt
  have hn1 : 1 ≤ n - 1 := by omega
  have hle_sq : n ≤ (Nat.sqrt (n - 1) + 1) * (Nat.sqrt (n - 1) + 1) := by omega
  have hs1 : 1 ≤ Nat.sqrt (n - 1) := by nlinarith
  have hn_le : n ≤ 4 * (t * t) := by nlinarith
  have hnR : (n : ℝ) ≤ 4 * ((t : ℝ) * (t : ℝ)) := by exact_mod_cast hn_le
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg n), Real.sqrt_nonneg (n : ℝ),
    Nat.cast_nonneg (α := ℝ) t]

theorem erdos_539.variants.sq_isBigO :
    (fun n : ℕ ↦ √n) =O[atTop] fun n ↦ (cofactorThreshold n : ℝ) :=
  Asymptotics.isBigO_iff.mpr ⟨2, Filter.eventually_atTop.mpr ⟨2, fun _n hn =>
    e539s_sqrt_le hn (e539s_le_threshold (e539s_card_lb hn))⟩⟩

end OpenProofs.Erdos539
