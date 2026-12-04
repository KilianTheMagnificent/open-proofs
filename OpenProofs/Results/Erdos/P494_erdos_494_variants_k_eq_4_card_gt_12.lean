import FormalConjectures.ErdosProblems.«494»

/-!
# `Erdos494.erdos_494.variants.k_eq_4_card_gt_12`

Upstream: `Erdos494.erdos_494.variants.k_eq_4_card_gt_12` (category research solved), `FormalConjectures/ErdosProblems/494.lean` line 95.
Proof idea: Following Selfridge and Straus, we show that for `k = 4` and `card > 12`, the power
sums `p_m(A) = ∑ a ∈ A, a ^ m` are uniquely determined by `sumMultiset A 4` and `|A| = card`.
Using the general-`k` telescoping recurrence expressing `S(A, 4, t + 1)` as
`coeffInt card 3 t * p_{t + 1}(A)` plus lower-degree terms, it suffices to prove
`coeffInt card 3 t ≠ 0` for all `card > 12` and `t : ℕ`. Clearing the denominator `6` gives the
Diophantine equation `card * ((card - 1) * (card - 2) - 3 * 2 ^ t * (card - 1) + 6 * 3 ^ t) =
3 * 2 ^ (2 * t + 1)`, forcing `card = 2 ^ a` or `card = 3 * 2 ^ a` with `a ≤ 2 * t + 1`.
For `card = 24`, direct computation rules out `t < 12` and `4 ^ t > 2024 + 24 * 3 ^ t` rules out
`t ≥ 12`. Otherwise `a ≥ 4`; small `t < 4` is checked directly, while for `t ≥ 4`, reducing the
quotient by `card` mod `16` and using `16 ∤ (2 + 6 * 3 ^ t)` forces `a ≥ 2 * t - 2`, where
`card ≥ 4 * 2 ^ t` makes the leading cubic term strictly exceed the right-hand side. Strong
induction then gives `p_m(A) = p_m(B)` for all `m`, and Lagrange interpolation forces `A = B`.
-/

open Filter
open Erdos494

namespace OpenProofs.Erdos494

private def pSum4 (A : Finset ℂ) (m : ℕ) : ℂ :=
  ∑ a ∈ A, a ^ m

private def subsetPowSum4 (A : Finset ℂ) (r m : ℕ) : ℂ :=
  ∑ s ∈ A.powersetCard r, (s.sum id) ^ m

private def coeffInt4 (card n m : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (n + 1),
    (-1 : ℤ) ^ i * ((i + 1 : ℕ) : ℤ) ^ m * (card.choose (n - i) : ℤ)

private def poly4 (c t : ℕ) : ℤ :=
  (c : ℤ) * (((c : ℤ) - 1) * ((c : ℤ) - 2) - 3 * (2 : ℤ) ^ t * ((c : ℤ) - 1) + 6 * (3 : ℤ) ^ t)
    - 3 * (2 : ℤ) ^ (2 * t + 1)

private lemma subsetPowSum4_eq_sumMultiset_pow (A : Finset ℂ) (r m : ℕ) :
    subsetPowSum4 A r m = ((sumMultiset A r).map (· ^ m)).sum := by
  unfold subsetPowSum4 sumMultiset
  rw [Multiset.map_map]
  rfl

private lemma subsetPowSum4_zero_right (A : Finset ℂ) (r : ℕ) :
    subsetPowSum4 A r 0 = (A.card.choose r : ℂ) := by
  simp [subsetPowSum4]

private lemma subsetPowSum4_zero_left (A : Finset ℂ) (m : ℕ) :
    subsetPowSum4 A 0 m = (0 : ℂ) ^ m := by
  simp [subsetPowSum4]

private lemma sum_powersetCard_succ_eq4 {A : Finset ℂ} {a : ℂ} (ha : a ∈ A)
    (j : ℕ) (f : ℂ → ℂ) (c : ℂ) :
    ∑ t ∈ A.powersetCard (j + 1), f (c + t.sum id) =
      (∑ t ∈ (A.erase a).powersetCard (j + 1), f (c + t.sum id)) +
      (∑ u ∈ (A.erase a).powersetCard j, f (c + a + u.sum id)) := by
  rw [← Finset.sum_filter_add_sum_filter_not (A.powersetCard (j + 1)) (fun t => a ∉ t)]
  congr 1
  · congr 1
    ext t
    simp only [Finset.mem_filter, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨htsub, htcard⟩, hat⟩
      refine ⟨?_, htcard⟩
      intro x hx
      exact Finset.mem_erase.mpr ⟨fun hxa => hat (hxa ▸ hx), htsub hx⟩
    · rintro ⟨htsub, htcard⟩
      refine ⟨⟨htsub.trans (Finset.erase_subset a A), htcard⟩, ?_⟩
      intro hat
      exact (Finset.mem_erase.mp (htsub hat)).1 rfl
  · refine Finset.sum_bij (fun t _ => t.erase a) ?_ ?_ ?_ ?_
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_powersetCard, not_not] at ht
      refine Finset.mem_powersetCard.mpr ⟨Finset.erase_subset_erase a ht.1.1, ?_⟩
      rw [Finset.card_erase_of_mem ht.2, ht.1.2, Nat.add_sub_cancel]
    · intro t₁ ht₁ t₂ ht₂ heq
      simp only [Finset.mem_filter, Finset.mem_powersetCard, not_not] at ht₁ ht₂
      rw [← Finset.insert_erase ht₁.2, ← Finset.insert_erase ht₂.2, heq]
    · intro u hu
      rw [Finset.mem_powersetCard] at hu
      have hau : a ∉ u := fun h => (Finset.mem_erase.mp (hu.1 h)).1 rfl
      refine ⟨insert a u, ?_, Finset.erase_insert hau⟩
      simp only [Finset.mem_filter, Finset.mem_powersetCard, not_not]
      refine ⟨⟨Finset.insert_subset ha (hu.1.trans (Finset.erase_subset a A)), ?_⟩,
        Finset.mem_insert_self a u⟩
      rw [Finset.card_insert_of_notMem hau, hu.2]
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_powersetCard, not_not] at ht
      rw [← Finset.add_sum_erase t id ht.2, id_eq, add_assoc]

private lemma sum_erase_powersetCard_eq_alternating4 {A : Finset ℂ} {a : ℂ} (ha : a ∈ A)
    (f : ℂ → ℂ) :
    ∀ (n : ℕ) (c : ℂ),
      ∑ t ∈ (A.erase a).powersetCard n, f (c + t.sum id) =
        ∑ i ∈ Finset.range (n + 1),
          (-1 : ℂ) ^ i * ∑ t ∈ A.powersetCard (n - i), f (c + (i : ℂ) * a + t.sum id) := by
  intro n
  induction n with
  | zero =>
    intro c
    simp
  | succ n ih =>
    intro c
    rw [Finset.sum_range_succ']
    simp only [pow_zero, one_mul, Nat.sub_zero, Nat.cast_zero, zero_mul, add_zero,
      Nat.succ_sub_succ_eq_sub]
    have hshift :
        ∑ i ∈ Finset.range (n + 1),
          (-1 : ℂ) ^ (i + 1) *
            ∑ t ∈ A.powersetCard (n - i), f (c + ((i + 1 : ℕ) : ℂ) * a + t.sum id) =
          -(∑ t ∈ (A.erase a).powersetCard n, f (c + a + t.sum id)) := by
      rw [ih (c + a), ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hpow : (-1 : ℂ) ^ (i + 1) = -((-1 : ℂ) ^ i) := by rw [pow_succ]; ring
      rw [hpow, neg_mul]
      congr 1
      congr 1
      refine Finset.sum_congr rfl fun t _ => ?_
      have harg : c + ((i + 1 : ℕ) : ℂ) * a + t.sum id = c + a + (i : ℂ) * a + t.sum id := by
        push_cast
        ring
      rw [harg]
    rw [hshift, sum_powersetCard_succ_eq4 ha n f c]
    ring

private lemma subsetPowSum4_succ_succ_eq_sum_erase (A : Finset ℂ) (n m : ℕ) :
    subsetPowSum4 A (n + 1) (m + 1) =
      ∑ a ∈ A, a * ∑ t ∈ (A.erase a).powersetCard n, (a + t.sum id) ^ m := by
  unfold subsetPowSum4
  have h1 :
      ∑ s ∈ A.powersetCard (n + 1), (s.sum id) ^ (m + 1) =
        ∑ s ∈ A.powersetCard (n + 1), ∑ a ∈ s, a * (a + (s.erase a).sum id) ^ m := by
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [pow_succ', Finset.sum_mul]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [id_eq, ← Finset.add_sum_erase s id ha, id_eq]
  have h2 :
      ∑ a ∈ A, a * ∑ t ∈ (A.erase a).powersetCard n, (a + t.sum id) ^ m =
        ∑ a ∈ A, ∑ t ∈ (A.erase a).powersetCard n, a * (a + t.sum id) ^ m := by
    refine Finset.sum_congr rfl fun a _ => Finset.mul_sum _ _ _
  rw [h1, h2, Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ => (⟨p.2, p.1.erase p.2⟩ : Σ _ : ℂ, Finset ℂ)) ?_ ?_ ?_ ?_
  · intro ⟨s, a⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_powersetCard] at hp ⊢
    refine ⟨hp.1.1 hp.2, Finset.erase_subset_erase a hp.1.1, ?_⟩
    rw [Finset.card_erase_of_mem hp.2, hp.1.2, Nat.add_sub_cancel]
  · intro ⟨s₁, a₁⟩ hp₁ ⟨s₂, a₂⟩ hp₂ heq
    simp only [Finset.mem_sigma, Finset.mem_powersetCard] at hp₁ hp₂
    simp only [Sigma.mk.injEq, heq_eq_eq] at heq
    rcases heq with ⟨rfl, hs⟩
    have hseq : s₁ = s₂ := by
      rw [← Finset.insert_erase hp₁.2, ← Finset.insert_erase hp₂.2, hs]
    subst hseq
    rfl
  · intro ⟨a, t⟩ hq
    simp only [Finset.mem_sigma, Finset.mem_powersetCard] at hq
    have hat : a ∉ t := fun h => (Finset.mem_erase.mp (hq.2.1 h)).1 rfl
    refine ⟨⟨insert a t, a⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_powersetCard]
      refine ⟨⟨Finset.insert_subset hq.1 (hq.2.1.trans (Finset.erase_subset a A)), ?_⟩,
        Finset.mem_insert_self a t⟩
      rw [Finset.card_insert_of_notMem hat, hq.2.2]
    · simp only [Sigma.mk.injEq, heq_eq_eq, true_and]
      exact Finset.erase_insert hat
  · intro ⟨s, a⟩ _
    rfl

private lemma subsetPowSum4_succ_succ_rec (A : Finset ℂ) (n m : ℕ) :
    subsetPowSum4 A (n + 1) (m + 1) =
      ∑ d ∈ Finset.range (m + 1),
        (m.choose d : ℂ) * pSum4 A (m - d + 1) *
          ∑ i ∈ Finset.range (n + 1),
            (-1 : ℂ) ^ i * ((i + 1 : ℕ) : ℂ) ^ (m - d) * subsetPowSum4 A (n - i) d := by
  rw [subsetPowSum4_succ_succ_eq_sum_erase]
  have hexpand :
      ∑ a ∈ A, a * ∑ t ∈ (A.erase a).powersetCard n, (a + t.sum id) ^ m =
        ∑ a ∈ A, ∑ i ∈ Finset.range (n + 1), ∑ d ∈ Finset.range (m + 1),
          ((m.choose d : ℂ) * a ^ (m - d + 1)) *
            ((-1 : ℂ) ^ i * ((i + 1 : ℕ) : ℂ) ^ (m - d) * subsetPowSum4 A (n - i) d) := by
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [sum_erase_powersetCard_eq_alternating4 ha (· ^ m) n a, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hinner :
        ∑ t ∈ A.powersetCard (n - i), (a + (i : ℂ) * a + t.sum id) ^ m =
          ∑ d ∈ Finset.range (m + 1),
            subsetPowSum4 A (n - i) d * (((i + 1 : ℕ) : ℂ) * a) ^ (m - d) * (m.choose d : ℂ) := by
      calc ∑ t ∈ A.powersetCard (n - i), (a + (i : ℂ) * a + t.sum id) ^ m
          = ∑ t ∈ A.powersetCard (n - i),
              ∑ d ∈ Finset.range (m + 1),
                (t.sum id) ^ d * (((i + 1 : ℕ) : ℂ) * a) ^ (m - d) * (m.choose d : ℂ) := by
            refine Finset.sum_congr rfl fun t _ => ?_
            have hbase : a + (i : ℂ) * a + t.sum id = t.sum id + ((i + 1 : ℕ) : ℂ) * a := by
              push_cast
              ring
            rw [hbase, add_pow]
        _ = ∑ d ∈ Finset.range (m + 1),
              ∑ t ∈ A.powersetCard (n - i),
                (t.sum id) ^ d * (((i + 1 : ℕ) : ℂ) * a) ^ (m - d) * (m.choose d : ℂ) :=
            Finset.sum_comm
        _ = ∑ d ∈ Finset.range (m + 1),
              subsetPowSum4 A (n - i) d * (((i + 1 : ℕ) : ℂ) * a) ^ (m - d) * (m.choose d : ℂ) := by
            refine Finset.sum_congr rfl fun d _ => ?_
            unfold subsetPowSum4
            rw [Finset.sum_mul, Finset.sum_mul]
    rw [hinner, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [mul_pow, pow_succ]
    ring
  rw [hexpand]
  calc ∑ a ∈ A, ∑ i ∈ Finset.range (n + 1), ∑ d ∈ Finset.range (m + 1),
        ((m.choose d : ℂ) * a ^ (m - d + 1)) *
          ((-1 : ℂ) ^ i * ((i + 1 : ℕ) : ℂ) ^ (m - d) * subsetPowSum4 A (n - i) d)
      = ∑ a ∈ A, ∑ d ∈ Finset.range (m + 1), ∑ i ∈ Finset.range (n + 1),
          ((m.choose d : ℂ) * a ^ (m - d + 1)) *
            ((-1 : ℂ) ^ i * ((i + 1 : ℕ) : ℂ) ^ (m - d) * subsetPowSum4 A (n - i) d) := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ d ∈ Finset.range (m + 1), ∑ a ∈ A, ∑ i ∈ Finset.range (n + 1),
          ((m.choose d : ℂ) * a ^ (m - d + 1)) *
            ((-1 : ℂ) ^ i * ((i + 1 : ℕ) : ℂ) ^ (m - d) * subsetPowSum4 A (n - i) d) :=
        Finset.sum_comm
    _ = ∑ d ∈ Finset.range (m + 1),
          (m.choose d : ℂ) * pSum4 A (m - d + 1) *
            ∑ i ∈ Finset.range (n + 1),
              (-1 : ℂ) ^ i * ((i + 1 : ℕ) : ℂ) ^ (m - d) * subsetPowSum4 A (n - i) d := by
        refine Finset.sum_congr rfl fun d _ => ?_
        unfold pSum4
        rw [Finset.mul_sum (s := A), Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        exact (Finset.mul_sum _ _ _).symm

private lemma subsetPowSum4_succ_succ_split (A : Finset ℂ) (n m : ℕ) :
    subsetPowSum4 A (n + 1) (m + 1) =
      (coeffInt4 A.card n m : ℂ) * pSum4 A (m + 1) +
        ∑ d ∈ Finset.range m,
          (m.choose (d + 1) : ℂ) * pSum4 A (m - d) *
            ∑ i ∈ Finset.range (n + 1),
              (-1 : ℂ) ^ i * ((i + 1 : ℕ) : ℂ) ^ (m - (d + 1)) *
                subsetPowSum4 A (n - i) (d + 1) := by
  rw [subsetPowSum4_succ_succ_rec, Finset.sum_range_succ', add_comm]
  congr 1
  · simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero,
      subsetPowSum4_zero_right]
    rw [mul_comm]
    congr 1
    unfold coeffInt4
    push_cast
    rfl
  · refine Finset.sum_congr rfl fun d hd => ?_
    rw [Finset.mem_range] at hd
    have hsub : m - (d + 1) + 1 = m - d := by omega
    rw [hsub]

private lemma subsetPowSum4_eq_of_pSum4_eq {A B : Finset ℂ} (hcard : A.card = B.card) :
    ∀ d : ℕ, (∀ t ≤ d, pSum4 A t = pSum4 B t) → ∀ j : ℕ, subsetPowSum4 A j d = subsetPowSum4 B j d := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hp j
    cases d with
    | zero =>
      rw [subsetPowSum4_zero_right, subsetPowSum4_zero_right, hcard]
    | succ m =>
      cases j with
      | zero =>
        rw [subsetPowSum4_zero_left, subsetPowSum4_zero_left]
      | succ n =>
        rw [subsetPowSum4_succ_succ_rec A n m, subsetPowSum4_succ_succ_rec B n m]
        refine Finset.sum_congr rfl fun d' hd' => ?_
        rw [Finset.mem_range] at hd'
        have hps : pSum4 A (m - d' + 1) = pSum4 B (m - d' + 1) := hp (m - d' + 1) (by omega)
        rw [hps]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        have hsub := ih d' (by omega) (fun t ht => hp t (by omega)) (n - i)
        rw [hsub]

private lemma six_mul_coeffInt4_three {c : ℕ} (hc : 2 ≤ c) (t : ℕ) :
    6 * coeffInt4 c 3 t = poly4 c t := by
  have h3n : 6 * c.choose 3 = (c - 2) * ((c - 1) * c) := by
    have h := Nat.descFactorial_eq_factorial_mul_choose c 3
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.factorial,
      Nat.sub_zero, mul_one] at h
    linarith
  have h2n : 2 * c.choose 2 = (c - 1) * c := by
    have h := Nat.descFactorial_eq_factorial_mul_choose c 2
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.factorial,
      Nat.sub_zero, mul_one] at h
    linarith
  have h3z : 6 * (c.choose 3 : ℤ) = (c : ℤ) * ((c : ℤ) - 1) * ((c : ℤ) - 2) := by
    have h : (6 * c.choose 3 : ℤ) = ((c - 2 : ℕ) : ℤ) * (((c - 1 : ℕ) : ℤ) * (c : ℤ)) := by
      exact_mod_cast h3n
    rw [Nat.cast_sub hc, Nat.cast_sub (by omega : 1 ≤ c)] at h
    push_cast at h
    linarith
  have h2z : 2 * (c.choose 2 : ℤ) = (c : ℤ) * ((c : ℤ) - 1) := by
    have h : (2 * c.choose 2 : ℤ) = ((c - 1 : ℕ) : ℤ) * (c : ℤ) := by
      exact_mod_cast h2n
    rw [Nat.cast_sub (by omega : 1 ≤ c)] at h
    push_cast at h
    linarith
  have h4z : (6 : ℤ) * (4 : ℤ) ^ t = 3 * (2 : ℤ) ^ (2 * t + 1) := by
    rw [show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_mul, pow_succ]
    ring
  unfold coeffInt4 poly4
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.cast_one]
  norm_num
  linear_combination h3z - 3 * (2 : ℤ) ^ t * h2z - h4z

private lemma dvd_three_mul_two_pow {c k : ℕ} (h : c ∣ 3 * 2 ^ k) :
    (∃ a ≤ k, c = 2 ^ a) ∨ (∃ a ≤ k, c = 3 * 2 ^ a) := by
  rcases Nat.dvd_mul.mp h with ⟨m, n, hm, hn, hmn⟩
  rcases (Nat.dvd_prime Nat.prime_three).mp hm with rfl | rfl
  · rcases (Nat.dvd_prime_pow Nat.prime_two).mp hn with ⟨a, ha, rfl⟩
    left
    exact ⟨a, ha, by rw [← hmn, one_mul]⟩
  · rcases (Nat.dvd_prime_pow Nat.prime_two).mp hn with ⟨a, ha, rfl⟩
    right
    exact ⟨a, ha, hmn.symm⟩

private lemma three_pow_mod_eight (t : ℕ) : 3 ^ t % 8 = 1 ∨ 3 ^ t % 8 = 3 := by
  induction t with
  | zero => left; rfl
  | succ t ih =>
    rw [pow_succ, Nat.mul_mod]
    rcases ih with h | h <;> rw [h] <;> decide

private lemma not_dvd_sixteen_two_add_six_mul_three_pow (t : ℕ) :
    ¬ ((16 : ℤ) ∣ 2 + 6 * (3 : ℤ) ^ t) := by
  have hmod := three_pow_mod_eight t
  have hdiv : 3 ^ t = 8 * (3 ^ t / 8) + 3 ^ t % 8 := (Nat.div_add_mod (3 ^ t) 8).symm
  have hz : (3 : ℤ) ^ t = 8 * ((3 ^ t / 8 : ℕ) : ℤ) + ((3 ^ t % 8 : ℕ) : ℤ) := by
    exact_mod_cast hdiv
  rintro ⟨q, hq⟩
  rcases hmod with h | h <;> rw [h] at hz <;> omega

private lemma poly4_pos_of_large {c t : ℕ} (ht : 4 ≤ t) (hc : 2 ^ (2 * t - 2) ≤ c) :
    0 < poly4 c t := by
  set u : ℤ := (2 : ℤ) ^ t
  have hu16 : 16 ≤ u := by
    have h : 16 ≤ 2 ^ t := by
      calc 16 = 2 ^ 4 := by norm_num
        _ ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) ht
    dsimp [u]
    exact_mod_cast h
  have hc4u : 4 * u ≤ (c : ℤ) := by
    have hle : 2 ^ (2 + t) ≤ 2 ^ (2 * t - 2) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have hnat : 4 * 2 ^ t ≤ c := by
      calc 4 * 2 ^ t = 2 ^ 2 * 2 ^ t := by norm_num
        _ = 2 ^ (2 + t) := (pow_add 2 2 t).symm
        _ ≤ 2 ^ (2 * t - 2) := hle
        _ ≤ c := hc
    dsimp [u]
    exact_mod_cast hnat
  have h4t : (2 : ℤ) ^ (2 * t + 1) = 2 * u ^ 2 := by
    have h2 : 2 * t = t + t := by omega
    rw [pow_succ, h2, pow_add]
    ring
  have h3nonneg : (0 : ℤ) ≤ (3 : ℤ) ^ t := by positivity
  have h1 : 4 * u ^ 2 ≤ (c : ℤ) * ((c : ℤ) - 1) := by nlinarith
  have h2 : 56 * u ^ 2 ≤ (c : ℤ) * ((c : ℤ) - 1) * ((c : ℤ) - 2 - 3 * u) := by nlinarith
  have hterm : 0 ≤ 6 * (c : ℤ) * (3 : ℤ) ^ t := by positivity
  unfold poly4
  rw [h4t]
  have hid :
      (c : ℤ) * (((c : ℤ) - 1) * ((c : ℤ) - 2) - 3 * u * ((c : ℤ) - 1) + 6 * (3 : ℤ) ^ t) -
        3 * (2 * u ^ 2) =
      (c : ℤ) * ((c : ℤ) - 1) * ((c : ℤ) - 2 - 3 * u) + 6 * (c : ℤ) * (3 : ℤ) ^ t -
        6 * u ^ 2 := by ring
  rw [hid]
  nlinarith

private lemma poly4_ne_zero_of_mul_two_pow {k m a t : ℕ}
    (hkm : k * m = 3) (ha : 4 ≤ a) (ht : 4 ≤ t) (hat : a ≤ 2 * t + 1) :
    poly4 (k * 2 ^ a) t ≠ 0 := by
  intro h0
  have hk1 : 1 ≤ k := by
    by_contra h
    have : k = 0 := by omega
    rw [this, zero_mul] at hkm
    omega
  have hage : 2 * t - 2 ≤ a := by
    by_contra hlt
    have h4 : 4 ≤ 2 * t + 1 - a := by omega
    have hkmz : (k : ℤ) * (m : ℤ) = 3 := by exact_mod_cast hkm
    have hpow : (2 : ℤ) ^ a * (2 : ℤ) ^ (2 * t + 1 - a) = (2 : ℤ) ^ (2 * t + 1) := by
      rw [← pow_add, Nat.add_sub_of_le hat]
    have hrhs : 3 * (2 : ℤ) ^ (2 * t + 1) =
        ((k : ℤ) * (2 : ℤ) ^ a) * ((m : ℤ) * (2 : ℤ) ^ (2 * t + 1 - a)) := by
      calc 3 * (2 : ℤ) ^ (2 * t + 1)
          = ((k : ℤ) * (m : ℤ)) * ((2 : ℤ) ^ a * (2 : ℤ) ^ (2 * t + 1 - a)) := by
            rw [hkmz, hpow]
        _ = ((k : ℤ) * (2 : ℤ) ^ a) * ((m : ℤ) * (2 : ℤ) ^ (2 * t + 1 - a)) := by ring
    unfold poly4 at h0
    push_cast at h0
    rw [hrhs, sub_eq_zero] at h0
    have hne : (k : ℤ) * (2 : ℤ) ^ a ≠ 0 := by positivity
    have hcancel := mul_left_cancel₀ hne h0
    have hdvd16 : ∀ r : ℕ, 4 ≤ r → (16 : ℤ) ∣ (2 : ℤ) ^ r := by
      intro r hr
      refine ⟨(2 : ℤ) ^ (r - 4), ?_⟩
      rw [show (16 : ℤ) = 2 ^ 4 by norm_num, ← pow_add, Nat.add_sub_of_le hr]
    have hiso : 2 + 6 * (3 : ℤ) ^ t =
        (m : ℤ) * (2 : ℤ) ^ (2 * t + 1 - a) -
          (k : ℤ) * (2 : ℤ) ^ a * ((k : ℤ) * (2 : ℤ) ^ a - 3 - 3 * (2 : ℤ) ^ t) -
          3 * (2 : ℤ) ^ t := by
      linarith
    have hd1 : (16 : ℤ) ∣ (m : ℤ) * (2 : ℤ) ^ (2 * t + 1 - a) :=
      dvd_mul_of_dvd_right (hdvd16 _ h4) _
    have hd2 : (16 : ℤ) ∣
        (k : ℤ) * (2 : ℤ) ^ a * ((k : ℤ) * (2 : ℤ) ^ a - 3 - 3 * (2 : ℤ) ^ t) :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hdvd16 _ ha) _) _
    have hd3 : (16 : ℤ) ∣ 3 * (2 : ℤ) ^ t :=
      dvd_mul_of_dvd_right (hdvd16 _ ht) _
    have hd : (16 : ℤ) ∣ 2 + 6 * (3 : ℤ) ^ t := by
      rw [hiso]
      exact dvd_sub (dvd_sub hd1 hd2) hd3
    exact not_dvd_sixteen_two_add_six_mul_three_pow t hd
  have hclarge : 2 ^ (2 * t - 2) ≤ k * 2 ^ a := by
    calc 2 ^ (2 * t - 2) ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) hage
      _ = 1 * 2 ^ a := (one_mul _).symm
      _ ≤ k * 2 ^ a := Nat.mul_le_mul_right _ hk1
  have hpos := poly4_pos_of_large ht hclarge
  omega

private lemma four_pow_gt_24_bound (k : ℕ) :
    2024 + 24 * 3 ^ (k + 12) < 4 ^ (k + 12) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [show k + 1 + 12 = (k + 12) + 1 by omega, pow_succ 3 (k + 12), pow_succ 4 (k + 12)]
    omega

private lemma poly4_24_ne_zero (t : ℕ) : poly4 24 t ≠ 0 := by
  by_cases ht : t < 12
  · have hsmall : ∀ s ∈ Finset.range 12, poly4 24 s ≠ 0 := by decide
    exact hsmall t (Finset.mem_range.mpr ht)
  · have hge : 12 ≤ t := by omega
    have hbound := four_pow_gt_24_bound (t - 12)
    rw [Nat.sub_add_cancel hge] at hbound
    have hboundz : (2024 : ℤ) + 24 * (3 : ℤ) ^ t < (4 : ℤ) ^ t := by exact_mod_cast hbound
    have h4t : (3 : ℤ) * (2 : ℤ) ^ (2 * t + 1) = 6 * (4 : ℤ) ^ t := by
      rw [show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_mul, pow_succ]
      ring
    have h2pos : (0 : ℤ) ≤ (2 : ℤ) ^ t := by positivity
    unfold poly4
    rw [h4t]
    push_cast
    linarith

private lemma poly4_pow_two_small :
    ∀ t ∈ Finset.range 4, ∀ a ∈ Finset.range 8, 12 < 2 ^ a → poly4 (2 ^ a) t ≠ 0 := by
  decide

private lemma poly4_three_mul_pow_two_small :
    ∀ t ∈ Finset.range 4, ∀ a ∈ Finset.range 8, 12 < 3 * 2 ^ a → poly4 (3 * 2 ^ a) t ≠ 0 := by
  decide

private lemma coeffInt4_three_ne_zero {card : ℕ} (hcard : 12 < card) (t : ℕ) :
    coeffInt4 card 3 t ≠ 0 := by
  intro h0
  have hp0 : poly4 card t = 0 := by
    rw [← six_mul_coeffInt4_three (by omega) t, h0, mul_zero]
  have hdvd_z : (card : ℤ) ∣ ((3 * 2 ^ (2 * t + 1) : ℕ) : ℤ) := by
    refine ⟨((card : ℤ) - 1) * ((card : ℤ) - 2) -
      3 * (2 : ℤ) ^ t * ((card : ℤ) - 1) + 6 * (3 : ℤ) ^ t, ?_⟩
    unfold poly4 at hp0
    push_cast
    linarith
  have hdvd_n : card ∣ 3 * 2 ^ (2 * t + 1) := Int.ofNat_dvd.mp hdvd_z
  rcases dvd_three_mul_two_pow hdvd_n with ⟨a, hat, rfl⟩ | ⟨a, hat, rfl⟩
  · have ha4 : 4 ≤ a := by
      by_contra hlt
      have hle : a ≤ 3 := by omega
      have : 2 ^ a ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) hle
      omega
    by_cases ht : t < 4
    · exact poly4_pow_two_small t (Finset.mem_range.mpr ht) a
        (Finset.mem_range.mpr (by omega)) hcard hp0
    · have hne := poly4_ne_zero_of_mul_two_pow (k := 1) (m := 3) rfl ha4 (by omega) hat
      rw [one_mul] at hne
      exact hne hp0
  · have ha3 : 3 ≤ a := by
      by_contra hlt
      have hle : a ≤ 2 := by omega
      have : 2 ^ a ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) hle
      omega
    by_cases ha : a = 3
    · subst ha
      exact poly4_24_ne_zero t hp0
    · have ha4 : 4 ≤ a := by omega
      by_cases ht : t < 4
      · exact poly4_three_mul_pow_two_small t (Finset.mem_range.mpr ht) a
          (Finset.mem_range.mpr (by omega)) hcard hp0
      · exact poly4_ne_zero_of_mul_two_pow (k := 3) (m := 1) rfl ha4 (by omega) hat hp0

private lemma pSum4_eq_of_sumMultiset_eq {n card : ℕ}
    (hcoeff : ∀ m' : ℕ, coeffInt4 card n m' ≠ 0)
    {A B : Finset ℂ} (hA : A.card = card) (hB : B.card = card)
    (hsum : sumMultiset A (n + 1) = sumMultiset B (n + 1)) :
    ∀ m : ℕ, pSum4 A m = pSum4 B m := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero =>
      simp [pSum4, hA, hB]
    | succ m' =>
      have hS : subsetPowSum4 A (n + 1) (m' + 1) = subsetPowSum4 B (n + 1) (m' + 1) := by
        rw [subsetPowSum4_eq_sumMultiset_pow, subsetPowSum4_eq_sumMultiset_pow, hsum]
      have hAe := subsetPowSum4_succ_succ_split A n m'
      have hBe := subsetPowSum4_succ_succ_split B n m'
      rw [hA] at hAe
      rw [hB] at hBe
      have htail :
          ∑ d ∈ Finset.range m',
            (m'.choose (d + 1) : ℂ) * pSum4 A (m' - d) *
              ∑ i ∈ Finset.range (n + 1),
                (-1 : ℂ) ^ i * ((i + 1 : ℕ) : ℂ) ^ (m' - (d + 1)) *
                  subsetPowSum4 A (n - i) (d + 1) =
          ∑ d ∈ Finset.range m',
            (m'.choose (d + 1) : ℂ) * pSum4 B (m' - d) *
              ∑ i ∈ Finset.range (n + 1),
                (-1 : ℂ) ^ i * ((i + 1 : ℕ) : ℂ) ^ (m' - (d + 1)) *
                  subsetPowSum4 B (n - i) (d + 1) := by
        refine Finset.sum_congr rfl fun d hd => ?_
        rw [Finset.mem_range] at hd
        rw [ih (m' - d) (by omega)]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        have hsub := subsetPowSum4_eq_of_pSum4_eq (hA.trans hB.symm) (d + 1)
          (fun t ht => ih t (by omega)) (n - i)
        rw [hsub]
      have hmul :
          (coeffInt4 card n m' : ℂ) * pSum4 A (m' + 1) =
            (coeffInt4 card n m' : ℂ) * pSum4 B (m' + 1) := by
        linear_combination -hAe + hBe + hS - htail
      have hne : (coeffInt4 card n m' : ℂ) ≠ 0 :=
        Int.cast_ne_zero.mpr (hcoeff m')
      exact mul_left_cancel₀ hne hmul

private lemma eq_of_pSum4_eq {A B : Finset ℂ} (h : ∀ m : ℕ, pSum4 A m = pSum4 B m) :
    A = B := by
  have hpoly : ∀ (S : Finset ℂ) (f : Polynomial ℂ),
      ∑ x ∈ S, f.eval x = ∑ i ∈ Finset.range (f.natDegree + 1), f.coeff i * pSum4 S i := by
    intro S f
    calc ∑ x ∈ S, f.eval x
        = ∑ x ∈ S, ∑ i ∈ Finset.range (f.natDegree + 1), f.coeff i * x ^ i := by
          refine Finset.sum_congr rfl fun x _ => Polynomial.eval_eq_sum_range x
      _ = ∑ i ∈ Finset.range (f.natDegree + 1), ∑ x ∈ S, f.coeff i * x ^ i := Finset.sum_comm
      _ = ∑ i ∈ Finset.range (f.natDegree + 1), f.coeff i * pSum4 S i := by
          refine Finset.sum_congr rfl fun i _ => by rw [pSum4, Finset.mul_sum]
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

theorem erdos_494.variants.k_eq_4_card_gt_12 :
    ∀ card > 12, Erdos494Unique 4 card := by
  intro card hcard A B hA hB hsum
  exact eq_of_pSum4_eq
    (pSum4_eq_of_sumMultiset_eq (coeffInt4_three_ne_zero hcard) hA hB hsum)

end OpenProofs.Erdos494
