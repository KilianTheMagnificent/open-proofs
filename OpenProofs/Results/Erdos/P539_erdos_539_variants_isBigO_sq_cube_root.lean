import FormalConjectures.ErdosProblems.«539»

/-!
# `Erdos539.erdos_539.variants.isBigO_sq_cube_root`

Upstream: `Erdos539.erdos_539.variants.isBigO_sq_cube_root` (category research solved), `FormalConjectures/ErdosProblems/539.lean` line 108.
Proof idea: Granville–Roesler (1999) upper bound `h(n) ≤ 24 * n ^ (2 / 3)` for `n ≥ 1`. Pick the
least `k` with `n ≤ k³` (so `k ≥ 1` and `k³ ≤ 8 n`, hence `k² ≤ 4 n ^ (2 / 3)`). Embed
`range (k²) ×ˢ range k` into `ℕ` via `(i, r) ↦ 2^i * 3^(k² + r - i)` (injective by unique
`2, 3`-power factorization) and take an `n`-element subset `A`. Every cofactor `a / gcd(a, b)` for
`a, b ∈ A` has the form `2^x * 3^y` with `x = i₁ - i₂` and `y = (k² + r₁ - i₁) - (k² + r₂ - i₂)`.
Either `x = 0` (`y ≤ k² + k`), `y = 0` (`x ≤ k²`), or `x, y ≥ 1` in which case
`x + y = r₁ - r₂ < k` (`x, y < k`). Thus `#Q ≤ (k² + k + 1) + (k² + 1) + k² ≤ 6 k² ≤ 24 n^(2/3)`.
-/

open Filter
open scoped Asymptotics Finset
open Erdos539

namespace OpenProofs.Erdos539

private lemma e539u_threshold_le {n M : ℕ} (A : Finset ℕ) (hA : #A = n)
    (hQ : #((A ×ˢ A).image fun (a, b) ↦ a / a.gcd b) ≤ M) :
    cofactorThreshold n ≤ M :=
  csSup_le ⟨0, fun _ _ => Nat.zero_le _⟩ fun _ hm => (hm A hA).trans hQ

private lemma e539u_pow23_inj {a₁ b₁ a₂ b₂ : ℕ}
    (h : 2 ^ a₁ * 3 ^ b₁ = 2 ^ a₂ * 3 ^ b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have hle : ∀ x₁ y₁ x₂ y₂ : ℕ, 2 ^ x₁ * 3 ^ y₁ = 2 ^ x₂ * 3 ^ y₂ → x₁ ≤ x₂ := by
    intro x₁ y₁ x₂ y₂ heq
    by_contra hgt
    push Not at hgt
    have hsplit : 2 ^ x₁ = 2 ^ x₂ * 2 ^ (x₁ - x₂) := by
      rw [← pow_add, show x₂ + (x₁ - x₂) = x₁ by omega]
    rw [hsplit, mul_assoc] at heq
    have hcancel := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ x₂) heq
    have hdvd2 : 2 ∣ 3 ^ y₂ := by
      rw [← hcancel]
      exact dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
    have hcop : Nat.Coprime 2 (3 ^ y₂) := (by decide : Nat.Coprime 2 3).pow_right y₂
    have h1 : 2 ∣ 1 := by
      have := Nat.dvd_gcd (dvd_refl 2) hdvd2
      rwa [hcop.gcd_eq_one] at this
    omega
  have ha : a₁ = a₂ := le_antisymm (hle a₁ b₁ a₂ b₂ h) (hle a₂ b₂ a₁ b₁ h.symm)
  subst ha
  have hb : 3 ^ b₁ = 3 ^ b₂ := Nat.eq_of_mul_eq_mul_left (by positivity) h
  exact ⟨rfl, Nat.pow_right_injective (by decide) hb⟩

private lemma e539u_cofactor_23 (a₁ b₁ a₂ b₂ : ℕ) :
    (2 ^ a₁ * 3 ^ b₁) / (2 ^ a₁ * 3 ^ b₁).gcd (2 ^ a₂ * 3 ^ b₂) =
      2 ^ (a₁ - a₂) * 3 ^ (b₁ - b₂) := by
  let d : ℕ := 2 ^ min a₁ a₂ * 3 ^ min b₁ b₂
  have h1 : 2 ^ a₁ * 3 ^ b₁ = d * (2 ^ (a₁ - a₂) * 3 ^ (b₁ - b₂)) := by
    dsimp only [d]
    calc 2 ^ a₁ * 3 ^ b₁
        = 2 ^ (min a₁ a₂ + (a₁ - a₂)) * 3 ^ (min b₁ b₂ + (b₁ - b₂)) := by
          rw [show min a₁ a₂ + (a₁ - a₂) = a₁ by omega,
            show min b₁ b₂ + (b₁ - b₂) = b₁ by omega]
      _ = (2 ^ min a₁ a₂ * 2 ^ (a₁ - a₂)) * (3 ^ min b₁ b₂ * 3 ^ (b₁ - b₂)) := by
          rw [pow_add, pow_add]
      _ = (2 ^ min a₁ a₂ * 3 ^ min b₁ b₂) * (2 ^ (a₁ - a₂) * 3 ^ (b₁ - b₂)) := by ring
  have h2 : 2 ^ a₂ * 3 ^ b₂ = d * (2 ^ (a₂ - a₁) * 3 ^ (b₂ - b₁)) := by
    dsimp only [d]
    calc 2 ^ a₂ * 3 ^ b₂
        = 2 ^ (min a₁ a₂ + (a₂ - a₁)) * 3 ^ (min b₁ b₂ + (b₂ - b₁)) := by
          rw [show min a₁ a₂ + (a₂ - a₁) = a₂ by omega,
            show min b₁ b₂ + (b₂ - b₁) = b₂ by omega]
      _ = (2 ^ min a₁ a₂ * 2 ^ (a₂ - a₁)) * (3 ^ min b₁ b₂ * 3 ^ (b₂ - b₁)) := by
          rw [pow_add, pow_add]
      _ = (2 ^ min a₁ a₂ * 3 ^ min b₁ b₂) * (2 ^ (a₂ - a₁) * 3 ^ (b₂ - b₁)) := by ring
  have hcop : (2 ^ (a₁ - a₂) * 3 ^ (b₁ - b₂)).gcd (2 ^ (a₂ - a₁) * 3 ^ (b₂ - b₁)) = 1 := by
    rcases le_total a₁ a₂ with ha | ha <;> rcases le_total b₁ b₂ with hb | hb
    · rw [Nat.sub_eq_zero_of_le ha, Nat.sub_eq_zero_of_le hb]; simp
    · rw [Nat.sub_eq_zero_of_le ha, Nat.sub_eq_zero_of_le hb, pow_zero, pow_zero,
        one_mul, mul_one]
      exact ((by decide : Nat.Coprime 3 2).pow _ _).gcd_eq_one
    · rw [Nat.sub_eq_zero_of_le ha, Nat.sub_eq_zero_of_le hb, pow_zero, pow_zero,
        one_mul, mul_one]
      exact ((by decide : Nat.Coprime 2 3).pow _ _).gcd_eq_one
    · rw [Nat.sub_eq_zero_of_le ha, Nat.sub_eq_zero_of_le hb]; simp
  rw [h1, h2, Nat.gcd_mul_left, hcop, mul_one]
  exact Nat.mul_div_cancel_left _ (by dsimp only [d]; positivity)

private lemma e539u_exists_set {n : ℕ} (hn : 1 ≤ n) :
    ∃ A : Finset ℕ, #A = n ∧
      ∃ M : ℕ, #((A ×ˢ A).image fun (a, b) ↦ a / a.gcd b) ≤ M ∧
        (M : ℝ) ≤ 24 * (n : ℝ) ^ ((2 : ℝ) / 3) := by
  have hex : ∃ k : ℕ, n ≤ k ^ 3 :=
    ⟨n, by rw [pow_succ, pow_succ, pow_one]; nlinarith [Nat.mul_le_mul_left n hn]⟩
  let k : ℕ := Nat.find hex
  have hk_ge : n ≤ k ^ 3 := Nat.find_spec hex
  have hk1 : 1 ≤ k := by
    by_contra h0
    have : k = 0 := by omega
    rw [this] at hk_ge; omega
  have hk3_le : k ^ 3 ≤ 8 * n := by
    by_cases hk2 : k = 1
    · rw [hk2]; omega
    · have hprev : ¬ n ≤ (k - 1) ^ 3 := Nat.find_min hex (by omega)
      have hlt : (k - 1) ^ 3 < n := by omega
      have : k ≤ 2 * (k - 1) := by omega
      have hpow : k ^ 3 ≤ (2 * (k - 1)) ^ 3 := Nat.pow_le_pow_left this 3
      linarith [show (2 * (k - 1)) ^ 3 = 8 * (k - 1) ^ 3 by ring]
  let idx : Finset (ℕ × ℕ) := Finset.range (k ^ 2) ×ˢ Finset.range k
  let φ : ℕ × ℕ → ℕ := fun p => 2 ^ p.1 * 3 ^ (k ^ 2 + p.2 - p.1)
  have hφ_inj : Set.InjOn φ (idx : Set (ℕ × ℕ)) := by
    intro p hp q hq heq
    have hp1 : p.1 < k ^ 2 := Finset.mem_range.mp (Finset.mem_product.mp hp).1
    have hq1 : q.1 < k ^ 2 := Finset.mem_range.mp (Finset.mem_product.mp hq).1
    obtain ⟨h1, h2⟩ := e539u_pow23_inj heq
    exact Prod.ext h1 (by omega)
  let G : Finset ℕ := idx.image φ
  have hG_card : #G = k ^ 3 := by
    rw [Finset.card_image_of_injOn hφ_inj, Finset.card_product, Finset.card_range,
      Finset.card_range]
    ring
  obtain ⟨A, hA_sub, hA_card⟩ := Finset.exists_subset_card_eq (show n ≤ #G by omega)
  let Q₁ : Finset ℕ := (Finset.range (k ^ 2 + k + 1)).image fun y => 3 ^ y
  let Q₂ : Finset ℕ := (Finset.range (k ^ 2 + 1)).image fun x => 2 ^ x
  let Q₃ : Finset ℕ := (Finset.range k ×ˢ Finset.range k).image fun p => 2 ^ p.1 * 3 ^ p.2
  have hQ_sub : ((A ×ˢ A).image fun (a, b) ↦ a / a.gcd b) ⊆ Q₁ ∪ Q₂ ∪ Q₃ := by
    intro q hq
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hq
    have haG : a ∈ G := hA_sub (Finset.mem_product.mp hab).1
    have hbG : b ∈ G := hA_sub (Finset.mem_product.mp hab).2
    obtain ⟨⟨i₁, r₁⟩, h1, rfl⟩ := Finset.mem_image.mp haG
    obtain ⟨⟨i₂, r₂⟩, h2, rfl⟩ := Finset.mem_image.mp hbG
    have hi1 : i₁ < k ^ 2 := Finset.mem_range.mp (Finset.mem_product.mp h1).1
    have hr1 : r₁ < k := Finset.mem_range.mp (Finset.mem_product.mp h1).2
    have hi2 : i₂ < k ^ 2 := Finset.mem_range.mp (Finset.mem_product.mp h2).1
    have hr2 : r₂ < k := Finset.mem_range.mp (Finset.mem_product.mp h2).2
    dsimp only [φ]
    rw [e539u_cofactor_23]
    set x := i₁ - i₂
    set y := (k ^ 2 + r₁ - i₁) - (k ^ 2 + r₂ - i₂)
    by_cases hx0 : x = 0
    · rw [hx0, pow_zero, one_mul]
      exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨y, Finset.mem_range.mpr (by omega), rfl⟩))
    · by_cases hy0 : y = 0
      · rw [hy0, pow_zero, mul_one]
        exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨x, Finset.mem_range.mpr (by omega), rfl⟩))
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨(x, y), Finset.mem_product.mpr
            ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, rfl⟩)
  have hQ_card : #((A ×ˢ A).image fun (a, b) ↦ a / a.gcd b) ≤ 6 * k ^ 2 := by
    have h1 : #Q₁ ≤ k ^ 2 + k + 1 := Finset.card_image_le.trans (Finset.card_range _).le
    have h2 : #Q₂ ≤ k ^ 2 + 1 := Finset.card_image_le.trans (Finset.card_range _).le
    have h3 : #Q₃ ≤ k ^ 2 := Finset.card_image_le.trans (by
      rw [Finset.card_product, Finset.card_range, sq])
    have hu := (Finset.card_le_card hQ_sub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    nlinarith
  refine ⟨A, hA_card, 6 * k ^ 2, hQ_card, ?_⟩
  have hk2_le : ((k ^ 2 : ℕ) : ℝ) ≤ 4 * (n : ℝ) ^ ((2 : ℝ) / 3) := by
    refine le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity) ?_
    have hrpow3 : ((n : ℝ) ^ ((2 : ℝ) / 3)) ^ (3 : ℕ) = (n : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n),
        show ((2 : ℝ) / 3) * (3 : ℕ) = (2 : ℝ) by norm_num, Real.rpow_two]
    rw [mul_pow, hrpow3]
    have hk3R : (k : ℝ) ^ 3 ≤ 8 * (n : ℝ) := by exact_mod_cast hk3_le
    push_cast
    have hpow_eq : ((k : ℝ) ^ 2) ^ 3 = ((k : ℝ) ^ 3) ^ 2 := by ring
    rw [hpow_eq]
    nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) k) 3, Nat.cast_nonneg (α := ℝ) n]
  push_cast at hk2_le ⊢
  linarith

private lemma e539u_norm_bound {n t M : ℕ} (ht : t ≤ M)
    (hM : (M : ℝ) ≤ 24 * (n : ℝ) ^ ((2 : ℝ) / 3)) :
    ‖(t : ℝ)‖ ≤ 24 * ‖(n : ℝ) ^ ((2 : ℝ) / 3)‖ := by
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
  exact le_trans (by exact_mod_cast ht) hM

theorem erdos_539.variants.isBigO_sq_cube_root :
    (fun n ↦ (cofactorThreshold n : ℝ)) =O[atTop] fun n ↦ (n : ℝ) ^ ((2 : ℝ) / 3) :=
  Asymptotics.isBigO_iff.mpr ⟨24, Filter.eventually_atTop.mpr ⟨1, fun _n hn =>
    let ⟨A, hA, _M, hQ, hM⟩ := e539u_exists_set hn
    e539u_norm_bound (e539u_threshold_le A hA hQ) hM⟩⟩

end OpenProofs.Erdos539
