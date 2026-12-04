import FormalConjectures.ErdosProblems.«882»

/-!
# `Erdos882.erdos_882.variants.sandor`

Upstream: `Erdos882.erdos_882.variants.sandor` (category research solved), `FormalConjectures/ErdosProblems/882.lean` line 141.
Proof idea: Pull back distinct nonempty subsets `S₁, S₂` of the image of `Finset.range m` under the
injective map `i ↦ 2 ^ i + m * 2 ^ m` to distinct nonempty index sets `I₁, I₂ ⊆ Finset.range m`, so
each subset sum equals `b_t + I_t.card * (m * 2 ^ m)` with `b_t = ∑ i ∈ I_t, 2 ^ i ∈ [1, 2 ^ m - 1]`.
If the first sum divides the second with quotient `q ≥ 1`, then `q = 1` forces `I₁.card = I₂.card`
and `b₁ = b₂`, contradicting `I₁ ≠ I₂` by uniqueness of binary expansions. For `q ≥ 2`, comparing
`I₂.card` and `q * I₁.card` rules out `I₂.card < q * I₁.card` via `b₂ < m * 2 ^ m`, rules out
`q * I₁.card < I₂.card` via `q < m` and `q * b₁ < m * 2 ^ m`, and in the remaining case
`I₂.card = q * I₁.card` gives `b₂ = q * b₁`, where taking binary popcounts (`Nat.bitIndices.length`)
yields `I₂.card ≤ q.bitIndices.length * I₁.card < q * I₁.card = I₂.card`, a contradiction.
-/

open Finset
open Erdos882

namespace OpenProofs.Erdos882

private lemma p882_sandor_bitIndices_length_add_le (x y : ℕ) :
    (x + y).bitIndices.length ≤ x.bitIndices.length + y.bitIndices.length := by
  induction h : x + y using Nat.strong_induction_on generalizing x y with
  | _ n ih =>
    by_cases hn : n = 0
    · subst hn
      have hx : x = 0 := by omega
      have hy : y = 0 := by omega
      subst hx; subst hy; simp
    · have hxdiv : 2 * (x / 2) + x % 2 = x := Nat.div_add_mod x 2
      have hydiv : 2 * (y / 2) + y % 2 = y := Nat.div_add_mod y 2
      rcases Nat.mod_two_eq_zero_or_one x with hxm | hxm <;>
        rcases Nat.mod_two_eq_zero_or_one y with hym | hym
      · have hx : x = 2 * (x / 2) := by omega
        have hy : y = 2 * (y / 2) := by omega
        have hxy : n = 2 * (x / 2 + y / 2) := by omega
        rw [hxy, Nat.bitIndices_two_mul, List.length_map]
        conv_rhs => rw [hx, hy]
        rw [Nat.bitIndices_two_mul, Nat.bitIndices_two_mul, List.length_map, List.length_map]
        exact ih (x / 2 + y / 2) (by omega) (x / 2) (y / 2) rfl
      · have hx : x = 2 * (x / 2) := by omega
        have hy : y = 2 * (y / 2) + 1 := by omega
        have hxy : n = 2 * (x / 2 + y / 2) + 1 := by omega
        rw [hxy, Nat.bitIndices_two_mul_add_one, List.length_cons, List.length_map]
        conv_rhs => rw [hx, hy]
        rw [Nat.bitIndices_two_mul, Nat.bitIndices_two_mul_add_one,
          List.length_cons, List.length_map, List.length_map]
        have hrec := ih (x / 2 + y / 2) (by omega) (x / 2) (y / 2) rfl
        omega
      · have hx : x = 2 * (x / 2) + 1 := by omega
        have hy : y = 2 * (y / 2) := by omega
        have hxy : n = 2 * (x / 2 + y / 2) + 1 := by omega
        rw [hxy, Nat.bitIndices_two_mul_add_one, List.length_cons, List.length_map]
        conv_rhs => rw [hx, hy]
        rw [Nat.bitIndices_two_mul_add_one, Nat.bitIndices_two_mul,
          List.length_cons, List.length_map, List.length_map]
        have hrec := ih (x / 2 + y / 2) (by omega) (x / 2) (y / 2) rfl
        omega
      · have hx : x = 2 * (x / 2) + 1 := by omega
        have hy : y = 2 * (y / 2) + 1 := by omega
        have hxy : n = 2 * (x / 2 + y / 2 + 1) := by omega
        rw [hxy, Nat.bitIndices_two_mul, List.length_map]
        conv_rhs => rw [hx, hy]
        rw [Nat.bitIndices_two_mul_add_one, Nat.bitIndices_two_mul_add_one,
          List.length_cons, List.length_cons, List.length_map, List.length_map]
        have hrec1 := ih (x / 2 + y / 2 + 1) (by omega) (x / 2 + y / 2) 1 rfl
        have hrec2 := ih (x / 2 + y / 2) (by omega) (x / 2) (y / 2) rfl
        simp only [Nat.bitIndices_one, List.length_cons, List.length_nil] at hrec1
        omega

private lemma p882_sandor_bitIndices_length_mul_le (q x : ℕ) :
    (q * x).bitIndices.length ≤ q.bitIndices.length * x.bitIndices.length := by
  induction q using Nat.binaryRec with
  | zero => simp
  | bit b q ih =>
    cases b
    · rw [Nat.bit_false, Nat.bitIndices_two_mul, List.length_map, mul_assoc,
        Nat.bitIndices_two_mul, List.length_map]
      exact ih
    · rw [Nat.bit_true, Nat.bitIndices_two_mul_add_one, List.length_cons, List.length_map]
      have hmul : (2 * q + 1) * x = 2 * (q * x) + x := by ring
      rw [hmul]
      have h1 := p882_sandor_bitIndices_length_add_le (2 * (q * x)) x
      rw [Nat.bitIndices_two_mul, List.length_map] at h1
      have h2 : (q.bitIndices.length + 1) * x.bitIndices.length =
          q.bitIndices.length * x.bitIndices.length + x.bitIndices.length := by ring
      omega

private lemma p882_sandor_bitIndices_length_lt {q : ℕ} (hq : 2 ≤ q) :
    q.bitIndices.length < q := by
  induction q, hq using Nat.le_induction with
  | base =>
    have h2 : (2 : ℕ) = 2 * 1 := rfl
    rw [h2, Nat.bitIndices_two_mul, List.length_map, Nat.bitIndices_one]
    decide
  | succ n _ ih =>
    have h := p882_sandor_bitIndices_length_add_le n 1
    simp only [Nat.bitIndices_one, List.length_cons, List.length_nil] at h
    omega

private lemma p882_sandor_bitIndices_length_sum_two_pow (I : Finset ℕ) :
    (∑ i ∈ I, 2 ^ i).bitIndices.length = I.card := by
  have h := List.toFinset_card_of_nodup (Nat.bitIndices_nodup (n := ∑ i ∈ I, 2 ^ i))
  rw [Finset.toFinset_bitIndices_sum_two_pow] at h
  exact h.symm

private lemma p882_sandor_sum_two_pow_inj {I₁ I₂ : Finset ℕ}
    (h : ∑ i ∈ I₁, 2 ^ i = ∑ i ∈ I₂, 2 ^ i) : I₁ = I₂ := by
  have h1 := congrArg (fun n : ℕ => n.bitIndices.toFinset) h
  simpa [Finset.toFinset_bitIndices_sum_two_pow] using h1

private lemma p882_sandor_sum_range_two_pow_lt (m : ℕ) :
    (∑ i ∈ Finset.range m, 2 ^ i) < 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
    omega

theorem erdos_882.variants.sandor (m : ℕ) (hm : 1 ≤ m) :
    IsSubsetSumAntichain ((Finset.range m).image (fun i => 2 ^ i + m * 2 ^ m)) := by
  change ∀ S₁ ⊆ (Finset.range m).image (fun i : ℕ => 2 ^ i + m * 2 ^ m),
    ∀ S₂ ⊆ (Finset.range m).image (fun i : ℕ => 2 ^ i + m * 2 ^ m),
    S₁.Nonempty → S₂.Nonempty → S₁ ≠ S₂ →
    ¬ (∑ a ∈ S₁, a) ∣ (∑ a ∈ S₂, a)
  intro S₁ hS₁ S₂ hS₂ hS₁ne hS₂ne hne hdiv
  let f : ℕ → ℕ := fun i => 2 ^ i + m * 2 ^ m
  have hf_inj : Function.Injective f := by
    intro i j hij
    have heq : 2 ^ i = 2 ^ j := by dsimp only [f] at hij; omega
    exact Nat.pow_right_injective le_rfl heq
  let I₁ : Finset ℕ := (Finset.range m).filter (fun i => f i ∈ S₁)
  let I₂ : Finset ℕ := (Finset.range m).filter (fun i => f i ∈ S₂)
  have hI₁sub : I₁ ⊆ Finset.range m := Finset.filter_subset _ _
  have hI₂sub : I₂ ⊆ Finset.range m := Finset.filter_subset _ _
  have hI₁img : I₁.image f = S₁ := by
    ext a
    simp only [I₁, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨i, ⟨_, hiS⟩, rfl⟩
      exact hiS
    · intro ha
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (hS₁ ha)
      exact ⟨i, ⟨hi, ha⟩, rfl⟩
  have hI₂img : I₂.image f = S₂ := by
    ext a
    simp only [I₂, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨i, ⟨_, hiS⟩, rfl⟩
      exact hiS
    · intro ha
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (hS₂ ha)
      exact ⟨i, ⟨hi, ha⟩, rfl⟩
  have hI₁ne : I₁.Nonempty := by
    obtain ⟨a, ha⟩ := hS₁ne
    rw [← hI₁img] at ha
    obtain ⟨i, hi, _⟩ := Finset.mem_image.mp ha
    exact ⟨i, hi⟩
  have hI₂ne : I₂.Nonempty := by
    obtain ⟨a, ha⟩ := hS₂ne
    rw [← hI₂img] at ha
    obtain ⟨i, hi, _⟩ := Finset.mem_image.mp ha
    exact ⟨i, hi⟩
  have hIne : I₁ ≠ I₂ := fun h => hne (by rw [← hI₁img, ← hI₂img, h])
  set b₁ : ℕ := ∑ i ∈ I₁, 2 ^ i
  set b₂ : ℕ := ∑ i ∈ I₂, 2 ^ i
  set M : ℕ := m * 2 ^ m
  have hS₁sum : ∑ a ∈ S₁, a = b₁ + I₁.card * M := by
    rw [← hI₁img, Finset.sum_image (fun i _ j _ hij => hf_inj hij)]
    simp only [f, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, b₁, M]
  have hS₂sum : ∑ a ∈ S₂, a = b₂ + I₂.card * M := by
    rw [← hI₂img, Finset.sum_image (fun i _ j _ hij => hf_inj hij)]
    simp only [f, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, b₂, M]
  have hb₁_pos : 1 ≤ b₁ := by
    obtain ⟨i₀, hi₀⟩ := hI₁ne
    exact le_trans Nat.one_le_two_pow
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi₀)
  have hb₂_pos : 1 ≤ b₂ := by
    obtain ⟨i₀, hi₀⟩ := hI₂ne
    exact le_trans Nat.one_le_two_pow
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi₀)
  have hb₁_lt : b₁ < 2 ^ m :=
    lt_of_le_of_lt (Finset.sum_le_sum_of_subset hI₁sub) (p882_sandor_sum_range_two_pow_lt m)
  have hb₂_lt : b₂ < 2 ^ m :=
    lt_of_le_of_lt (Finset.sum_le_sum_of_subset hI₂sub) (p882_sandor_sum_range_two_pow_lt m)
  have hpow_le_M : 2 ^ m ≤ M := Nat.le_mul_of_pos_left (2 ^ m) hm
  have hb₁_lt_M : b₁ < M := lt_of_lt_of_le hb₁_lt hpow_le_M
  have hb₂_lt_M : b₂ < M := lt_of_lt_of_le hb₂_lt hpow_le_M
  have hI₁card_pos : 1 ≤ I₁.card := Finset.Nonempty.card_pos hI₁ne
  have hI₂card_le : I₂.card ≤ m := by
    simpa [Finset.card_range] using Finset.card_le_card hI₂sub
  obtain ⟨q, hq⟩ := hdiv
  rw [hS₁sum, hS₂sum] at hq
  have hq_eq : b₂ + I₂.card * M = q * b₁ + (q * I₁.card) * M := by
    calc b₂ + I₂.card * M
        = (b₁ + I₁.card * M) * q := hq
      _ = q * b₁ + (q * I₁.card) * M := by ring
  have hq_pos : 1 ≤ q := by
    by_contra hq0
    have hq_zero : q = 0 := by omega
    subst hq_zero
    simp only [zero_mul, add_zero] at hq_eq
    omega
  by_cases hq1 : q = 1
  · subst hq1
    simp only [one_mul] at hq_eq
    have hcard_eq : I₁.card = I₂.card := by
      by_contra hne_c
      rcases Nat.lt_or_gt_of_ne hne_c with hlt | hgt
      · have hstep : (I₁.card + 1) * M ≤ I₂.card * M := Nat.mul_le_mul_right M hlt
        rw [add_mul, one_mul] at hstep
        omega
      · have hstep : (I₂.card + 1) * M ≤ I₁.card * M := Nat.mul_le_mul_right M hgt
        rw [add_mul, one_mul] at hstep
        omega
    have hb_eq : b₁ = b₂ := by rw [hcard_eq] at hq_eq; omega
    exact hIne (p882_sandor_sum_two_pow_inj hb_eq)
  · have hq2 : 2 ≤ q := by omega
    rcases Nat.lt_trichotomy I₂.card (q * I₁.card) with hlt | heq | hgt
    · have hstep : (I₂.card + 1) * M ≤ (q * I₁.card) * M := Nat.mul_le_mul_right M hlt
      rw [add_mul, one_mul] at hstep
      omega
    · have hb_eq : b₂ = q * b₁ := by rw [heq] at hq_eq; omega
      have hpc_le : I₂.card ≤ q.bitIndices.length * I₁.card := by
        have h := p882_sandor_bitIndices_length_mul_le q b₁
        rw [← hb_eq, p882_sandor_bitIndices_length_sum_two_pow,
          p882_sandor_bitIndices_length_sum_two_pow] at h
        exact h
      have hpc_lt : q.bitIndices.length * I₁.card < q * I₁.card :=
        Nat.mul_lt_mul_of_pos_right (p882_sandor_bitIndices_length_lt hq2) hI₁card_pos
      omega
    · have hq_le_mul : q ≤ q * I₁.card := Nat.le_mul_of_pos_right q hI₁card_pos
      have hq_lt_m : q < m := by omega
      have hqb₁_lt_M : q * b₁ < M := by
        calc q * b₁ ≤ q * 2 ^ m := Nat.mul_le_mul_left q (le_of_lt hb₁_lt)
          _ < m * 2 ^ m := Nat.mul_lt_mul_of_pos_right hq_lt_m (Nat.two_pow_pos m)
      have hstep : (q * I₁.card + 1) * M ≤ I₂.card * M := Nat.mul_le_mul_right M hgt
      rw [add_mul, one_mul] at hstep
      omega

end OpenProofs.Erdos882
