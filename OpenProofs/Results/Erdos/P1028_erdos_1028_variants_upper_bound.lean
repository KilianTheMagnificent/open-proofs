import FormalConjectures.ErdosProblems.«1028»
import OpenProofs.Lib.DiscrepancySigns

/-!
# `Erdos1028.erdos_1028.variants.upper_bound`

Upstream: `Erdos1028.erdos_1028.variants.upper_bound` (category research solved), `FormalConjectures/ErdosProblems/1028.lean` line 77.
Proof idea: independent fair signs and Hoeffding bounds make the probability of any induced edge sum exceeding 2*n*sqrt(n) less than one. A suitable coloring therefore exists. Converting it to integer signs on the natural interval bounds H by the ceiling of that threshold, hence by 3*n^(3/2) for positive n.
-/

open Finset Filter Asymptotics
open Erdos1028

namespace OpenProofs.Erdos1028

theorem op_graph_integer_signs {α : Type*} [Fintype α] [LinearOrder α]
    (hn : 0 < Fintype.card α) :
    ∃ g : α → α → ℤ, (∀ i j, g i j = 1 ∨ g i j = -1) ∧
      ∀ X : Finset α, (|∑ i ∈ X, ∑ j ∈ X.filter (fun j => i < j), g i j| : ℝ) <
        2 * (Fintype.card α : ℝ) * Real.sqrt (Fintype.card α : ℝ) := by
  classical
  obtain ⟨f, hf, hbound⟩ := OpenProofs.Lib.DiscrepancySigns.graph_signs (α := α) hn
  let g (i j : α) : ℤ := if f i j = 1 then 1 else -1
  have hcast : ∀ i j, (g i j : ℝ) = f i j := by
    intro i j
    rcases hf i j with h | h <;> norm_num [g, h]
  refine ⟨g, ?_, ?_⟩
  · intro i j
    dsimp [g]
    split <;> simp
  · intro X
    simpa only [Int.cast_abs, Int.cast_sum, hcast] using hbound X

theorem op_extend_coloring (G : Finset ℕ) (g : G → G → ℤ)
    (hg : ∀ i j, g i j = 1 ∨ g i j = -1) :
    ∃ f : ℕ → ℕ → ℤ, (∀ i j, f i j = 1 ∨ f i j = -1) ∧
      ∀ X : Finset ℕ, X ⊆ G →
        imbalance f X = |∑ i ∈ X.subtype (· ∈ G),
          ∑ j ∈ (X.subtype (· ∈ G)).filter (fun j => i < j), g i j| := by
  classical
  let f (i j : ℕ) : ℤ := if hi : i ∈ G then if hj : j ∈ G then g ⟨i, hi⟩ ⟨j, hj⟩ else 1 else 1
  refine ⟨f, ?_, ?_⟩
  · intro i j
    dsimp [f]
    split
    · split
      · exact hg _ _
      · exact Or.inl rfl
    · exact Or.inl rfl
  · intro X hX
    let Y := X.subtype (· ∈ G)
    have hmap : Y.map (Function.Embedding.subtype (· ∈ G)) = X :=
      subtype_map_of_mem (fun i hi => hX hi)
    unfold imbalance
    congr 1
    conv_lhs => rw [← hmap, sum_map]
    apply sum_congr rfl
    intro i hi
    rw [filter_map, sum_map]
    apply sum_congr rfl
    intro j hj
    simp only [Function.Embedding.subtype_apply, f, dif_pos i.property, dif_pos j.property]

theorem op_upper_witness (n : ℕ) (hn : 0 < n) :
    ∃ f : ℕ → ℕ → ℤ, (∀ i j, f i j = 1 ∨ f i j = -1) ∧
      ∀ X ⊆ Icc 1 n, (imbalance f X : ℝ) < 2 * (n : ℝ) * Real.sqrt (n : ℝ) := by
  have hcard : Fintype.card (Icc 1 n) = n := by simp
  obtain ⟨g, hg, hbound⟩ := op_graph_integer_signs (α := Icc 1 n) (by simpa [hcard] using hn)
  obtain ⟨f, hf, hsum⟩ := op_extend_coloring (Icc 1 n) g hg
  refine ⟨f, hf, ?_⟩
  intro X hX
  rw [hsum X hX]
  simpa only [hcard, Int.cast_abs, Int.cast_sum] using hbound (X.subtype (· ∈ Icc 1 n))


theorem op_H_le_ceil (n : ℕ) (hn : 0 < n) :
    H n ≤ ⌈2 * (n : ℝ) * Real.sqrt (n : ℝ)⌉₊ := by
  obtain ⟨f, hf, hbound⟩ := op_upper_witness n hn
  apply csInf_le' (s := {m : ℕ | ∃ f : ℕ → ℕ → ℤ,
    (∀ i j, f i j = 1 ∨ f i j = -1) ∧
      ∀ X ⊆ Icc 1 n, imbalance f X ≤ (m : ℤ)})
  refine ⟨f, hf, ?_⟩
  intro X hX
  have h := (hbound X hX).le.trans (Nat.le_ceil (2 * (n : ℝ) * Real.sqrt (n : ℝ)))
  exact_mod_cast h

theorem op_upper_asymptotic :
    (fun n => (H n : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ)) := by
  apply IsBigO.of_bound 3
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hceil := Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * (n : ℝ) * Real.sqrt (n : ℝ))
  have hH : (H n : ℝ) ≤ (⌈2 * (n : ℝ) * Real.sqrt (n : ℝ)⌉₊ : ℝ) := by
    exact_mod_cast op_H_le_ceil n (by omega)
  have hp : (n : ℝ) ^ (3 / 2 : ℝ) = (n : ℝ) * Real.sqrt (n : ℝ) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
      Real.rpow_add hnpos, Real.rpow_one, ← Real.sqrt_eq_rpow]
  have hsqrt : 1 ≤ Real.sqrt (n : ℝ) := Real.one_le_sqrt.mpr hnR
  have hbase : 1 ≤ (n : ℝ) * Real.sqrt (n : ℝ) := by nlinarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _),
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _), hp]
  nlinarith



theorem erdos_1028.variants.upper_bound :
    (fun n => (H n : ℝ)) ≪ (fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ)) := by
  exact op_upper_asymptotic

end OpenProofs.Erdos1028
