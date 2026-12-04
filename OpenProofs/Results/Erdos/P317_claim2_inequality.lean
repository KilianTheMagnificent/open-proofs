import FormalConjectures.ErdosProblems.«317»

/-!
# `Erdos317.claim2_inequality`

Upstream: `Erdos317.claim2_inequality` (category textbook), `FormalConjectures/ErdosProblems/317.lean` line 60.
Proof idea: Let `L = (Icc 1 n).lcm id`. If `L = 0` then `1 / (L : ℚ) = 0 ≤ lhs`. Otherwise `L > 0`,
and for every `k : Fin n`, `(k : ℕ) + 1 ∈ Icc 1 n` divides `L` while `δ k ∈ {-1, 0, 1}` is an
integer. Clearing denominators shows `(L : ℚ) * ∑ k, δ k / (k + 1)` is a nonzero integer, so its
absolute value is at least `1`, giving `lhs ≥ 1 / L`.
-/

open Finset
open Filter
open Erdos317

namespace OpenProofs.Erdos317

private lemma op_term_int {n : ℕ} (L : ℕ) (hL : L = (Icc 1 n).lcm id)
    (δ : Fin n → ℚ) (hδ : δ '' Set.univ ⊆ {-1, 0, 1}) (k : Fin n) :
    ∃ z : ℤ, (L : ℚ) * (δ k / ((k : ℕ) + 1)) = z := by
  have hmem : δ k ∈ ({-1, 0, 1} : Set ℚ) := hδ ⟨k, Set.mem_univ k, rfl⟩
  have hint : ∃ c : ℤ, δ k = c := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with h | h | h
    · exact ⟨-1, by simpa using h⟩
    · exact ⟨0, by simpa using h⟩
    · exact ⟨1, by simpa using h⟩
  obtain ⟨c, hc⟩ := hint
  have hk_mem : (k : ℕ) + 1 ∈ Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hdvd : (k : ℕ) + 1 ∣ L := by
    rw [hL]
    exact Finset.dvd_lcm hk_mem
  obtain ⟨q, hq⟩ := hdvd
  refine ⟨c * (q : ℤ), ?_⟩
  have hk0 : (((k : ℕ) : ℚ) + 1) ≠ 0 := by positivity
  rw [hc, hq]
  push_cast
  field_simp [hk0]

theorem claim2_inequality : ∀ᶠ n in atTop,
    ∀ δ : (Fin n) → ℚ, δ '' Set.univ ⊆ {-1,0,1} →
    letI lhs := |∑ k, ((δ k : ℚ) / (k + 1))|
    lhs ≠ 0 → lhs ≥ 1 / (Icc 1 n).lcm id := by
  refine Filter.eventually_atTop.mpr ⟨1, fun n hn δ hδ hlhs => ?_⟩
  set lhs : ℚ := |∑ k : Fin n, ((δ k : ℚ) / (k + 1))|
  set L : ℕ := (Icc 1 n).lcm id with hLdef
  rcases Nat.eq_zero_or_pos L with hL0 | hLpos
  · simp [lhs, hL0]
  · have hsum_int : ∃ M : ℤ, (L : ℚ) * (∑ k : Fin n, (δ k / ((k : ℕ) + 1))) = M := by
      rw [Finset.mul_sum]
      choose f hf using op_term_int L hLdef δ hδ
      refine ⟨∑ k : Fin n, f k, ?_⟩
      push_cast
      exact Finset.sum_congr rfl fun k _ => hf k
    obtain ⟨M, hM⟩ := hsum_int
    have hL_rat_pos : (0 : ℚ) < L := by exact_mod_cast hLpos
    have hProd : (L : ℚ) * lhs = |(M : ℚ)| := by
      calc
        (L : ℚ) * lhs = |(L : ℚ)| * |∑ k : Fin n, (δ k / ((k : ℕ) + 1))| := by
          rw [abs_of_pos hL_rat_pos]
        _ = |(L : ℚ) * ∑ k : Fin n, (δ k / ((k : ℕ) + 1))| := (abs_mul _ _).symm
        _ = |(M : ℚ)| := by rw [hM]
    have hM_ne : M ≠ 0 := by
      intro hM0
      have h0 : (L : ℚ) * lhs = 0 := by simp [hProd, hM0]
      rcases mul_eq_zero.mp h0 with hLz | hlhsz
      · exact hL_rat_pos.ne' hLz
      · exact hlhs hlhsz
    have hM_ge_one : (1 : ℚ) ≤ |(M : ℚ)| := by
      have h1 : (1 : ℤ) ≤ |M| := Int.one_le_abs hM_ne
      exact_mod_cast h1
    have h_ge : (1 : ℚ) ≤ (L : ℚ) * lhs := by linarith [hProd, hM_ge_one]
    rw [ge_iff_le, div_le_iff₀ hL_rat_pos]
    linarith

end OpenProofs.Erdos317
