import FormalConjectures.ErdosProblems.«494»

/-!
# `Erdos494.erdos_494.variants.k_eq_2_card_not_pow_two`

Upstream: `Erdos494.erdos_494.variants.k_eq_2_card_not_pow_two` (category research solved), `FormalConjectures/ErdosProblems/494.lean` line 58.
Proof idea: Following Selfridge and Straus, we track the power sums `p_m(A) = ∑ a ∈ A, a ^ m`.
Expanding `∑ a ∈ A, ∑ b ∈ A, (a + b) ^ m` via the binomial theorem and subtracting the diagonal
terms `(2a) ^ m` expresses `2 * ∑ s ∈ A_2, s ^ m + 2 * (2 ^ (m - 1) - |A|) * p_m(A)` in terms of
strictly lower power sums. Since `|A| ≠ 2 ^ l` for all `l`, the coefficient `2 * (2 ^ (m - 1) - |A|)`
never vanishes in `ℂ`, so strong induction yields `p_m(A) = p_m(B)` for all `m`. Evaluating Lagrange
interpolating polynomials `∏ y ∈ (A ∪ B).erase x₀, (X - C y)` then forces `A = B`.
-/

open Filter
open Erdos494

namespace OpenProofs.Erdos494

private def powerSum (A : Finset ℂ) (m : ℕ) : ℂ :=
  ∑ a ∈ A, a ^ m

private lemma sum_offDiag_eq_two_mul_sum_powersetCard_two (A : Finset ℂ) (f : ℂ → ℂ) :
    ∑ x ∈ A.offDiag, f (x.1 + x.2) =
      2 * ∑ s ∈ A.powersetCard 2, f (s.sum id) := by
  have hmaps : ∀ x ∈ A.offDiag, ({x.1, x.2} : Finset ℂ) ∈ A.powersetCard 2 := by
    intro x hx
    rw [Finset.mem_offDiag] at hx
    rw [Finset.mem_powersetCard]
    refine ⟨?_, Finset.card_pair hx.2.2⟩
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hx.1
    · exact hx.2.1
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [Finset.mem_powersetCard] at hs
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs.2
  have ha : a ∈ A := hs.1 (by simp)
  have hb : b ∈ A := hs.1 (by simp)
  have hfib :
      (A.offDiag.filter fun x => ({x.1, x.2} : Finset ℂ) = {a, b}) = {(a, b), (b, a)} := by
    ext ⟨u, v⟩
    simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq]
    constructor
    · rintro ⟨⟨_, _, huv⟩, heq⟩
      have hu : u ∈ ({a, b} : Finset ℂ) := by rw [← heq]; simp
      have hv : v ∈ ({a, b} : Finset ℂ) := by rw [← heq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact (huv rfl).elim
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact (huv rfl).elim
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨⟨ha, hb, hab⟩, rfl⟩
      · exact ⟨⟨hb, ha, hab.symm⟩, Finset.pair_comm _ _⟩
  rw [hfib, Finset.sum_pair (by simp [hab]), Finset.sum_pair hab]
  simp only [id_eq, add_comm b a]
  ring

private lemma sum_double_eq_sum_offDiag_add_diag (A : Finset ℂ) (f : ℂ → ℂ) :
    ∑ a ∈ A, ∑ b ∈ A, f (a + b) =
      (∑ x ∈ A.offDiag, f (x.1 + x.2)) + ∑ a ∈ A, f (a + a) := by
  have hprod : ∑ a ∈ A, ∑ b ∈ A, f (a + b) = ∑ x ∈ A ×ˢ A, f (x.1 + x.2) :=
    (Finset.sum_product (s := A) (t := A) (f := fun x : ℂ × ℂ => f (x.1 + x.2))).symm
  rw [hprod]
  have h1 : A.offDiag = (A ×ˢ A).filter (fun x : ℂ × ℂ => x.1 ≠ x.2) := by
    ext ⟨a, b⟩
    simp [Finset.mem_offDiag, and_assoc]
  have h2 : ∑ x ∈ (A ×ˢ A).filter (fun x : ℂ × ℂ => ¬ x.1 ≠ x.2), f (x.1 + x.2) =
      ∑ a ∈ A, f (a + a) := by
    refine Finset.sum_bij (fun x _ => x.1) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_product, not_not] at hx
      exact hx.1.1
    · intro x₁ hx₁ x₂ hx₂ h
      simp only [Finset.mem_filter, Finset.mem_product, not_not] at hx₁ hx₂
      exact Prod.ext h (hx₁.2.symm.trans (h.trans hx₂.2))
    · intro a ha
      exact ⟨(a, a), by simp [ha], rfl⟩
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_product, not_not] at hx
      rw [hx.2]
  rw [h1, ← h2, Finset.sum_filter_add_sum_filter_not]

private lemma two_mul_sumMultiset_pow_add (A : Finset ℂ) (m : ℕ) :
    2 * ((sumMultiset A 2).map (· ^ m)).sum + 2 ^ m * powerSum A m =
      ∑ j ∈ Finset.range (m + 1), (m.choose j : ℂ) * powerSum A j * powerSum A (m - j) := by
  have hms : ((sumMultiset A 2).map (· ^ m)).sum = ∑ s ∈ A.powersetCard 2, (s.sum id) ^ m := by
    unfold sumMultiset
    rw [Multiset.map_map]
    rfl
  have hdiag : ∑ a ∈ A, (a + a) ^ m = 2 ^ m * powerSum A m := by
    unfold powerSum
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← two_mul, mul_pow]
  have hbin : ∑ a ∈ A, ∑ b ∈ A, (a + b) ^ m =
      ∑ j ∈ Finset.range (m + 1), (m.choose j : ℂ) * powerSum A j * powerSum A (m - j) := by
    calc ∑ a ∈ A, ∑ b ∈ A, (a + b) ^ m
        = ∑ a ∈ A, ∑ b ∈ A, ∑ j ∈ Finset.range (m + 1),
            a ^ j * b ^ (m - j) * (m.choose j : ℂ) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => add_pow a b m
      _ = ∑ a ∈ A, ∑ j ∈ Finset.range (m + 1), ∑ b ∈ A,
            a ^ j * b ^ (m - j) * (m.choose j : ℂ) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ j ∈ Finset.range (m + 1), ∑ a ∈ A, ∑ b ∈ A,
            a ^ j * b ^ (m - j) * (m.choose j : ℂ) := by
          exact Finset.sum_comm
      _ = ∑ j ∈ Finset.range (m + 1), (m.choose j : ℂ) * powerSum A j * powerSum A (m - j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          unfold powerSum
          have hmul : (∑ a ∈ A, a ^ j) * (∑ b ∈ A, b ^ (m - j)) =
              ∑ a ∈ A, ∑ b ∈ A, a ^ j * b ^ (m - j) := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun a _ => Finset.mul_sum A _ _
          rw [mul_assoc, hmul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          ring
  rw [hms, ← sum_offDiag_eq_two_mul_sum_powersetCard_two A (· ^ m), ← hdiag,
    ← sum_double_eq_sum_offDiag_add_diag A (· ^ m), hbin]

private lemma two_mul_sumMultiset_pow_succ (A : Finset ℂ) (n : ℕ) :
    2 * ((sumMultiset A 2).map (· ^ (n + 1))).sum +
        2 * ((2 ^ n : ℂ) - (A.card : ℂ)) * powerSum A (n + 1) =
      ∑ k ∈ Finset.range n,
        ((n + 1).choose (k + 1) : ℂ) * powerSum A (k + 1) * powerSum A (n - k) := by
  have h := two_mul_sumMultiset_pow_add A (n + 1)
  have h0 : powerSum A 0 = (A.card : ℂ) := by
    simp [powerSum]
  rw [Finset.sum_range_succ, Finset.sum_range_succ'] at h
  simp only [Nat.choose_self, Nat.choose_zero_right, Nat.sub_self, Nat.sub_zero,
    Nat.succ_sub_succ_eq_sub, Nat.cast_one, one_mul, h0] at h
  have hpow : (2 : ℂ) ^ (n + 1) = 2 * (2 : ℂ) ^ n := pow_succ' 2 n
  linear_combination h - hpow * powerSum A (n + 1)

private lemma powerSum_eq_of_sumMultiset_eq {card : ℕ} (hcard : ∀ l : ℕ, card ≠ 2 ^ l)
    {A B : Finset ℂ} (hA : A.card = card) (hB : B.card = card)
    (hsum : sumMultiset A 2 = sumMultiset B 2) :
    ∀ m : ℕ, powerSum A m = powerSum B m := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero =>
      simp [powerSum, hA, hB]
    | succ n =>
      have hAe := two_mul_sumMultiset_pow_succ A n
      have hBe := two_mul_sumMultiset_pow_succ B n
      have hmid :
          ∑ k ∈ Finset.range n,
            ((n + 1).choose (k + 1) : ℂ) * powerSum A (k + 1) * powerSum A (n - k) =
          ∑ k ∈ Finset.range n,
            ((n + 1).choose (k + 1) : ℂ) * powerSum B (k + 1) * powerSum B (n - k) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.mem_range] at hk
        rw [ih (k + 1) (by omega), ih (n - k) (by omega)]
      rw [hsum, hA] at hAe
      rw [hB] at hBe
      have heq :
          2 * ((2 ^ n : ℂ) - (card : ℂ)) * powerSum A (n + 1) =
          2 * ((2 ^ n : ℂ) - (card : ℂ)) * powerSum B (n + 1) := by
        linear_combination hAe - hBe + hmid
      have hne : (2 : ℂ) * ((2 ^ n : ℂ) - (card : ℂ)) ≠ 0 := by
        apply mul_ne_zero two_ne_zero
        rw [sub_ne_zero]
        intro hcast
        apply hcard n
        have hcast' : ((2 ^ n : ℕ) : ℂ) = (card : ℂ) := by simpa using hcast
        exact (Nat.cast_inj.mp hcast').symm
      exact mul_left_cancel₀ hne heq

private lemma eq_of_powerSum_eq {A B : Finset ℂ} (h : ∀ m : ℕ, powerSum A m = powerSum B m) :
    A = B := by
  have hpoly : ∀ (S : Finset ℂ) (f : Polynomial ℂ),
      ∑ x ∈ S, f.eval x = ∑ i ∈ Finset.range (f.natDegree + 1), f.coeff i * powerSum S i := by
    intro S f
    calc ∑ x ∈ S, f.eval x
        = ∑ x ∈ S, ∑ i ∈ Finset.range (f.natDegree + 1), f.coeff i * x ^ i := by
          refine Finset.sum_congr rfl fun x _ => Polynomial.eval_eq_sum_range x
      _ = ∑ i ∈ Finset.range (f.natDegree + 1), ∑ x ∈ S, f.coeff i * x ^ i := Finset.sum_comm
      _ = ∑ i ∈ Finset.range (f.natDegree + 1), f.coeff i * powerSum S i := by
          refine Finset.sum_congr rfl fun i _ => by rw [powerSum, Finset.mul_sum]
  have heval : ∀ f : Polynomial ℂ, ∑ a ∈ A, f.eval a = ∑ b ∈ B, f.eval b := by
    intro f
    rw [hpoly A f, hpoly B f]
    exact Finset.sum_congr rfl fun i _ => by rw [h i]
  ext x₀
  let f : Polynomial ℂ := ∏ y ∈ (A ∪ B).erase x₀, (Polynomial.X - Polynomial.C y)
  have hf_zero : ∀ y ∈ (A ∪ B).erase x₀, f.eval y = 0 := by
    intro y hy
    simp only [f, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact Finset.prod_eq_zero hy (sub_self y)
  have hf_ne : f.eval x₀ ≠ 0 := by
    simp only [f, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    rw [Finset.prod_ne_zero_iff]
    intro y hy
    exact sub_ne_zero.mpr (Finset.ne_of_mem_erase hy).symm
  have hsum_ite : ∀ S : Finset ℂ, S ⊆ A ∪ B →
      ∑ x ∈ S, f.eval x = if x₀ ∈ S then f.eval x₀ else 0 := by
    intro S hS
    by_cases hx : x₀ ∈ S
    · rw [if_pos hx]
      refine Finset.sum_eq_single x₀ ?_ (fun h => (h hx).elim)
      intro y hy hyne
      exact hf_zero y (Finset.mem_erase.mpr ⟨hyne, hS hy⟩)
    · rw [if_neg hx]
      refine Finset.sum_eq_zero fun y hy => ?_
      have hyne : y ≠ x₀ := fun heq => hx (heq ▸ hy)
      exact hf_zero y (Finset.mem_erase.mpr ⟨hyne, hS hy⟩)
  have hEq := heval f
  rw [hsum_ite A Finset.subset_union_left, hsum_ite B Finset.subset_union_right] at hEq
  by_cases hA : x₀ ∈ A <;> by_cases hB : x₀ ∈ B <;> simp [hA, hB, hf_ne, hf_ne.symm] at hEq ⊢

theorem erdos_494.variants.k_eq_2_card_not_pow_two :
    ∀ card : ℕ, (∀ l : ℕ, card ≠ 2 ^ l) → Erdos494Unique 2 card := by
  intro card hcard A B hA hB hsum
  exact eq_of_powerSum_eq (powerSum_eq_of_sumMultiset_eq hcard hA hB hsum)

end OpenProofs.Erdos494
