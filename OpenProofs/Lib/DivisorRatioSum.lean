/-
Copyright (c) 2026 OpenAI.
Licensed under Apache 2.0.
The two ordered-divisor endpoint lemmas adapt the credited refinement port.
The ratio-excess estimates and upstream bridge are new project proofs.
-/
import FormalConjectures.ErdosProblems.«1099»
import OpenProofs.Lib.DivisorEnergy
/-! A quadratic relative-gap bound controls the excess ratio sum. -/
namespace OpenProofs.Lib.DivisorRatioSum
open OpenProofs.Lib.DivisorEnergy
open scoped BigOperators

theorem ratio_excess_le_square {r : ℝ} (hr : 1 ≤ r) : r-1-Real.log r ≤ (r-1)^2 := by
  have hp : 0 < r := by linarith
  have hl := Real.one_sub_inv_le_log_of_pos hp
  have hi : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr
  have he : r-2+r⁻¹ = (r-1)^2*r⁻¹ := by field_simp; ring
  have hm := mul_le_mul_of_nonneg_left hi (sq_nonneg (r-1))
  nlinarith

theorem ratio_sum_le_energy {m : ℕ} (x : Fin (m+1) → ℝ)
    (hpos : ∀ i, 0 < x i) (hmono : Monotone x) :
    (∑ i : Fin m, x ⟨i.val+1,by omega⟩ / x ⟨i.val,by omega⟩) - (m:ℝ) -
      (Real.log (x ⟨m,by omega⟩) - Real.log (x ⟨0,by omega⟩)) ≤
    ∑ i : Fin m, (x ⟨i.val+1,by omega⟩ / x ⟨i.val,by omega⟩ - 1)^2 := by
  have hpoint : ∀ i : Fin m,
      x ⟨i.val+1,by omega⟩ / x ⟨i.val,by omega⟩ - 1 -
        (Real.log (x ⟨i.val+1,by omega⟩) - Real.log (x ⟨i.val,by omega⟩)) ≤
      (x ⟨i.val+1,by omega⟩ / x ⟨i.val,by omega⟩ - 1)^2 := by
    intro i
    rw [← Real.log_div (hpos _).ne' (hpos _).ne']
    apply ratio_excess_le_square
    exact (one_le_div (hpos _)).mpr (hmono (by simp))
  have hs := Finset.sum_le_sum (fun (i : Fin m) (_ : i ∈ Finset.univ) => hpoint i)
  have ht := sum_fin_consecutive_sub (fun i => Real.log (x i))
  simpa only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one,ht] using hs

theorem divisor_first {n : ℕ} (hn : n ≠ 0) :
    orderedDivisor n ⟨0,Finset.card_pos.mpr (Nat.nonempty_divisors.mpr hn)⟩ = 1 := by
  rw [orderedDivisor, Finset.orderEmbOfFin_zero rfl (Finset.card_pos.mpr (Nat.nonempty_divisors.mpr hn))]
  apply (Finset.min'_eq_iff _ _ _).2
  exact ⟨Nat.one_mem_divisors.mpr hn,fun _ hd => Nat.pos_of_mem_divisors hd⟩

theorem divisor_last {n : ℕ} (hn : n ≠ 0) :
    orderedDivisor n ⟨n.divisors.card-1,by
      have := Finset.card_pos.mpr (Nat.nonempty_divisors.mpr hn); omega⟩ = n := by
  rw [orderedDivisor, Finset.orderEmbOfFin_last rfl (Finset.card_pos.mpr (Nat.nonempty_divisors.mpr hn))]
  apply (Finset.max'_eq_iff _ _ _).2
  exact ⟨Nat.mem_divisors_self n hn,fun _ hd => Nat.divisor_le hd⟩

theorem excess_le_h2 (n : ℕ) :
    (∑ i : Fin (n.divisors.card-1),
      (Nat.nth (fun d => d ∣ n) (i+1) : ℝ) / Nat.nth (fun d => d ∣ n) i) -
      n.divisors.card - Real.log n ≤ Erdos1099.h 2 n := by
  by_cases hn : n = 0
  · subst n
    have hs (f : Fin ((0:ℕ).divisors.card-1) → ℝ) : (∑ i, f i) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      have hi := i.isLt
      norm_num at hi
    simp only [Erdos1099.h,hs]
    norm_num
  have hcpos := Finset.card_pos.mpr (Nat.nonempty_divisors.mpr hn)
  let m := n.divisors.card-1
  have hc : m+1 = n.divisors.card := by dsimp [m]; omega
  let x : Fin (m+1) → ℝ := fun i => (orderedDivisor n ⟨i.val,by omega⟩ : ℕ)
  have hpos : ∀ i, 0 < x i := by
    intro i
    change (0:ℝ) < (orderedDivisor n ⟨i.val,by omega⟩ : ℕ)
    exact_mod_cast orderedDivisor_pos n ⟨i.val,by omega⟩
  have hmono : Monotone x := by
    intro i j hij
    change ((orderedDivisor n ⟨i.val,by omega⟩ : ℕ):ℝ) ≤ (orderedDivisor n ⟨j.val,by omega⟩ : ℕ)
    exact_mod_cast (orderedDivisor n).monotone (show (⟨i.val,by omega⟩ : Fin n.divisors.card) ≤ (⟨j.val,by omega⟩ : Fin n.divisors.card) from hij)
  have h0 : x ⟨0,by omega⟩ = 1 := by
    dsimp [x]
    rw [divisor_first hn]
    norm_num
  have hlast : x ⟨m,by omega⟩ = (n:ℝ) := by
    dsimp [x,m]
    rw [divisor_last hn]
  have hs := ratio_sum_le_energy x hpos hmono
  rw [h0,hlast,Real.log_one,sub_zero] at hs
  have he : (∑ i : Fin (n.divisors.card-1),
      (Nat.nth (fun d => d ∣ n) (i+1) : ℝ) / Nat.nth (fun d => d ∣ n) i) =
      ∑ i : Fin m, x ⟨i.val+1,by omega⟩ / x ⟨i.val,by omega⟩ := by
    apply Finset.sum_congr rfl
    intro i _
    rw [nth_divisor_eq_ordered hn (by omega),nth_divisor_eq_ordered hn (by omega)]
  have henergy : (∑ i : Fin m,
      (x ⟨i.val+1,by omega⟩ / x ⟨i.val,by omega⟩ - 1)^2) = Erdos1099.h 2 n := by
    rw [← hAlpha_eq_upstream]
    unfold hAlpha
    apply Finset.sum_congr rfl
    intro i _
    dsimp [x]
    rw [Real.rpow_two]
  have hcard : (n.divisors.card:ℝ) = (m:ℝ)+1 := by exact_mod_cast hc.symm
  rw [he,← henergy,hcard]
  linarith

end OpenProofs.Lib.DivisorRatioSum
