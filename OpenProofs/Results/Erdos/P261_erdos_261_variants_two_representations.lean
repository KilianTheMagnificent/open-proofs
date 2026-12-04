import FormalConjectures.ErdosProblems.«261»

/-!
# `Erdos261.erdos_261.variants.two_representations`

Upstream: `Erdos261.erdos_261.variants.two_representations` (category research solved), `FormalConjectures/ErdosProblems/261.lean` line 110.
Proof idea: Take `x = 7 / 4` and the two distinct strictly increasing sequences of positive
integers `a₁` (omitting `4`) and `a₂` (omitting `5` and `6`). Both share the tail `7, 8, 9, ...`,
whose series converges in `ℚ` to `1 / 8` by telescoping `∑_{i < j} (7 + i) / 2^(7 + i) = 1 / 8 - (8 + j) / 2^(6 + j)`
and bounding `(8 + j) / 2^(6 + j) ≤ 1 / (j + 2)`. Adding the finite prefixes (`13 / 8` in both cases)
yields two distinct infinite representations of `7 / 4`, giving cardinality at least `2`.
-/

open scoped Cardinal
open Erdos261

namespace OpenProofs.Erdos261

private lemma op261_two_rep_telescope (j : ℕ) :
    ∑ i ∈ Finset.range j, ((6 + 1 + i : ℕ) : ℚ) / (2 : ℚ) ^ (6 + 1 + i) =
      (1 / 8 : ℚ) - ((6 : ℚ) + j + 2) / (2 : ℚ) ^ (6 + j) := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : (2 : ℚ) ^ (6 + 1 + j) = 2 ^ (6 + j) * 2 := by
      rw [← pow_succ]; congr 1; omega
    have h2 : (2 : ℚ) ^ (6 + (j + 1)) = 2 ^ (6 + j) * 2 := by
      rw [← pow_succ, Nat.add_assoc]
    rw [h1, h2]
    push_cast
    field_simp
    ring

private lemma op261_two_rep_nat_bound (j : ℕ) : (j + 8) * (j + 2) ≤ 2 ^ (6 + j) := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    have hp : 2 ^ (6 + (j + 1)) = 2 * 2 ^ (6 + j) := by
      rw [← Nat.add_assoc, pow_succ]
      ring
    nlinarith

private lemma op261_two_rep_tail_hasSum :
    HasSum (fun k : ℕ => ((6 + 1 + k : ℕ) : ℚ) / (2 : ℚ) ^ (6 + 1 + k)) (1 / 8 : ℚ) := by
  change Filter.Tendsto (fun s : Finset ℕ => ∑ b ∈ s, ((6 + 1 + b : ℕ) : ℚ) / (2 : ℚ) ^ (6 + 1 + b))
    Filter.atTop (nhds (1 / 8 : ℚ))
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨Finset.range N, fun s hs => ?_⟩
  have hf_nonneg : ∀ k : ℕ, (0 : ℚ) ≤ ((6 + 1 + k : ℕ) : ℚ) / (2 : ℚ) ^ (6 + 1 + k) :=
    fun k => by positivity
  have hs_sub : s ⊆ Finset.range (s.sup id + 1) := by
    intro x hx
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (Finset.le_sup (f := id) hx)
  have hlo : ∑ i ∈ Finset.range N, ((6 + 1 + i : ℕ) : ℚ) / (2 : ℚ) ^ (6 + 1 + i) ≤
      ∑ i ∈ s, ((6 + 1 + i : ℕ) : ℚ) / (2 : ℚ) ^ (6 + 1 + i) :=
    Finset.sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => hf_nonneg i)
  have hhi : ∑ i ∈ s, ((6 + 1 + i : ℕ) : ℚ) / (2 : ℚ) ^ (6 + 1 + i) ≤
      ∑ i ∈ Finset.range (s.sup id + 1), ((6 + 1 + i : ℕ) : ℚ) / (2 : ℚ) ^ (6 + 1 + i) :=
    Finset.sum_le_sum_of_subset_of_nonneg hs_sub (fun i _ _ => hf_nonneg i)
  rw [op261_two_rep_telescope N] at hlo
  rw [op261_two_rep_telescope (s.sup id + 1)] at hhi
  have hrem_nonneg : (0 : ℚ) ≤ ((6 : ℚ) + (s.sup id + 1 : ℕ) + 2) / (2 : ℚ) ^ (6 + (s.sup id + 1)) := by
    positivity
  have hs_le : ∑ i ∈ s, ((6 + 1 + i : ℕ) : ℚ) / (2 : ℚ) ^ (6 + 1 + i) ≤ (1 / 8 : ℚ) := by
    linarith
  have hdiff_le : (1 / 8 : ℚ) - ∑ i ∈ s, ((6 + 1 + i : ℕ) : ℚ) / (2 : ℚ) ^ (6 + 1 + i) ≤
      ((6 : ℚ) + N + 2) / (2 : ℚ) ^ (6 + N) := by
    linarith
  rw [dist_comm, Rat.dist_eq]
  have hcast_nonneg : (0 : ℝ) ≤ ((1 / 8 : ℚ) : ℝ) -
      ((∑ i ∈ s, ((6 + 1 + i : ℕ) : ℚ) / (2 : ℚ) ^ (6 + 1 + i) : ℚ) : ℝ) := by
    have h0 : (0 : ℚ) ≤ (1 / 8 : ℚ) - ∑ i ∈ s, ((6 + 1 + i : ℕ) : ℚ) / (2 : ℚ) ^ (6 + 1 + i) := by
      linarith
    have h0r : (0 : ℝ) ≤ (((1 / 8 : ℚ) - ∑ i ∈ s, ((6 + 1 + i : ℕ) : ℚ) / (2 : ℚ) ^ (6 + 1 + i) : ℚ) : ℝ) := by
      exact_mod_cast h0
    simpa [Rat.cast_sub] using h0r
  have hcast_le : ((1 / 8 : ℚ) : ℝ) -
      ((∑ i ∈ s, ((6 + 1 + i : ℕ) : ℚ) / (2 : ℚ) ^ (6 + 1 + i) : ℚ) : ℝ) ≤
      (((6 : ℚ) + N + 2) / (2 : ℚ) ^ (6 + N) : ℚ) := by
    have hr : (((1 / 8 : ℚ) - ∑ i ∈ s, ((6 + 1 + i : ℕ) : ℚ) / (2 : ℚ) ^ (6 + 1 + i) : ℚ) : ℝ) ≤
        ((((6 : ℚ) + N + 2) / (2 : ℚ) ^ (6 + N) : ℚ) : ℝ) := by
      exact_mod_cast hdiff_le
    simpa [Rat.cast_sub] using hr
  rw [abs_of_nonneg hcast_nonneg]
  have hnb : ((N + 8 : ℕ) : ℝ) * ((N + 2 : ℕ) : ℝ) ≤ ((2 ^ (6 + N) : ℕ) : ℝ) := by
    exact_mod_cast op261_two_rep_nat_bound N
  push_cast at hnb
  have htail_le : ((((6 : ℚ) + N + 2) / (2 : ℚ) ^ (6 + N) : ℚ) : ℝ) ≤ 1 / ((N : ℝ) + 2) := by
    push_cast
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hinv : 1 / ((N : ℝ) + 2) < ε := by
    rw [div_lt_iff₀ (by positivity)]
    have h1 : 1 < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
    nlinarith
  linarith

private def op261_seq1 (k : ℕ) : ℕ := if k < 3 then k + 1 else k + 2

private def op261_seq2 (k : ℕ) : ℕ := if k < 4 then k + 1 else k + 3

private lemma op261_seq1_rep : Erdos261InfiniteRepresentation (7 / 4) op261_seq1 := by
  have hhas : HasSum (fun k : ℕ => (op261_seq1 k : ℚ) / (2 : ℚ) ^ (op261_seq1 k)) (7 / 4 : ℚ) := by
    rw [← hasSum_nat_add_iff' 5]
    have htail : (fun k : ℕ => (op261_seq1 (k + 5) : ℚ) / (2 : ℚ) ^ (op261_seq1 (k + 5))) =
        (fun k : ℕ => ((6 + 1 + k : ℕ) : ℚ) / (2 : ℚ) ^ (6 + 1 + k)) := by
      funext k
      have hk : op261_seq1 (k + 5) = 6 + 1 + k := by
        dsimp only [op261_seq1]
        split_ifs <;> omega
      rw [hk]
    rw [htail]
    have hval : (7 / 4 : ℚ) - ∑ i ∈ Finset.range 5,
        (op261_seq1 i : ℚ) / (2 : ℚ) ^ (op261_seq1 i) = 1 / 8 := by
      norm_num [Finset.sum_range_succ, op261_seq1]
    rw [hval]
    exact op261_two_rep_tail_hasSum
  refine ⟨?_, ?_, hhas.summable, hhas.tsum_eq.symm⟩
  · intro i j hij
    dsimp only [op261_seq1]
    split_ifs <;> omega
  · intro k
    dsimp only [op261_seq1, Pi.one_apply]
    split_ifs <;> omega

private lemma op261_seq2_rep : Erdos261InfiniteRepresentation (7 / 4) op261_seq2 := by
  have hhas : HasSum (fun k : ℕ => (op261_seq2 k : ℚ) / (2 : ℚ) ^ (op261_seq2 k)) (7 / 4 : ℚ) := by
    rw [← hasSum_nat_add_iff' 4]
    have htail : (fun k : ℕ => (op261_seq2 (k + 4) : ℚ) / (2 : ℚ) ^ (op261_seq2 (k + 4))) =
        (fun k : ℕ => ((6 + 1 + k : ℕ) : ℚ) / (2 : ℚ) ^ (6 + 1 + k)) := by
      funext k
      have hk : op261_seq2 (k + 4) = 6 + 1 + k := by
        dsimp only [op261_seq2]
        split_ifs <;> omega
      rw [hk]
    rw [htail]
    have hval : (7 / 4 : ℚ) - ∑ i ∈ Finset.range 4,
        (op261_seq2 i : ℚ) / (2 : ℚ) ^ (op261_seq2 i) = 1 / 8 := by
      norm_num [Finset.sum_range_succ, op261_seq2]
    rw [hval]
    exact op261_two_rep_tail_hasSum
  refine ⟨?_, ?_, hhas.summable, hhas.tsum_eq.symm⟩
  · intro i j hij
    dsimp only [op261_seq2]
    split_ifs <;> omega
  · intro k
    dsimp only [op261_seq2, Pi.one_apply]
    split_ifs <;> omega

theorem erdos_261.variants.two_representations : ∃ x : ℚ,
    2 ≤ #{a : ℕ → ℕ | Erdos261InfiniteRepresentation x a} := by
  refine ⟨7 / 4, ?_⟩
  have hne : op261_seq1 ≠ op261_seq2 := by
    intro h
    have h3 := congr_fun h 3
    norm_num [op261_seq1, op261_seq2] at h3
  let f : Fin 2 → {a : ℕ → ℕ | Erdos261InfiniteRepresentation (7 / 4) a} :=
    fun i => if i = 0 then ⟨op261_seq1, op261_seq1_rep⟩ else ⟨op261_seq2, op261_seq2_rep⟩
  have hf : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exfalso
      exact hne (congr_arg Subtype.val hij)
    · exfalso
      exact hne (congr_arg Subtype.val hij).symm
    · rfl
  have hcard := Cardinal.mk_le_of_injective hf
  simpa using hcard

end OpenProofs.Erdos261
