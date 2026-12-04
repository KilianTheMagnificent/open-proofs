import FormalConjectures.ErdosProblems.«494»

/-!
# `Erdos494.erdos_494.variants.card_divisible_by_prime_gt_k`

Upstream: `Erdos494.erdos_494.variants.card_divisible_by_prime_gt_k` (category research solved), `FormalConjectures/ErdosProblems/494.lean` line 104.
Proof idea: Following Selfridge and Straus, we show that the power sums `p_m(A) = ∑ a ∈ A, a ^ m`
are uniquely determined by `sumMultiset A k` and `|A|` whenever a prime `p > k` divides `|A|`.
Writing `S(A, r, m) = ∑ s ∈ A.powersetCard r, (s.sum id) ^ m`, an inclusion-exclusion telescoping
identity for subsets of `A.erase a` yields a recurrence expressing `S(A, n + 1, m + 1)` as
`C(|A|, n, m) * p_{m + 1}(A)` plus a combination of lower-degree terms `p_t(A)` and `S(A, j, d)`
with `t, d ≤ m`. Modulo `p`, every binomial coefficient `|A|.choose j` with `0 < j < p` vanishes,
leaving `C(|A|, n, m) ≡ (-1) ^ n * (n + 1) ^ m ≢ 0 (mod p)`, so `C(|A|, n, m) ≠ 0` in `ℂ`. Strong
induction then gives `p_m(A) = p_m(B)` for all `m`, and Lagrange interpolation forces `A = B`.
-/

open Filter
open Erdos494

namespace OpenProofs.Erdos494

private def pSum (A : Finset ℂ) (m : ℕ) : ℂ :=
  ∑ a ∈ A, a ^ m

private def subsetPowSum (A : Finset ℂ) (r m : ℕ) : ℂ :=
  ∑ s ∈ A.powersetCard r, (s.sum id) ^ m

private def coeffInt (card n m : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (n + 1),
    (-1 : ℤ) ^ i * ((i + 1 : ℕ) : ℤ) ^ m * (card.choose (n - i) : ℤ)

private lemma subsetPowSum_eq_sumMultiset_pow (A : Finset ℂ) (r m : ℕ) :
    subsetPowSum A r m = ((sumMultiset A r).map (· ^ m)).sum := by
  unfold subsetPowSum sumMultiset
  rw [Multiset.map_map]
  rfl

private lemma subsetPowSum_zero_right (A : Finset ℂ) (r : ℕ) :
    subsetPowSum A r 0 = (A.card.choose r : ℂ) := by
  simp [subsetPowSum]

private lemma subsetPowSum_zero_left (A : Finset ℂ) (m : ℕ) :
    subsetPowSum A 0 m = (0 : ℂ) ^ m := by
  simp [subsetPowSum]

private lemma sum_powersetCard_succ_eq {A : Finset ℂ} {a : ℂ} (ha : a ∈ A)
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

private lemma sum_erase_powersetCard_eq_alternating {A : Finset ℂ} {a : ℂ} (ha : a ∈ A)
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
    rw [hshift, sum_powersetCard_succ_eq ha n f c]
    ring

private lemma subsetPowSum_succ_succ_eq_sum_erase (A : Finset ℂ) (n m : ℕ) :
    subsetPowSum A (n + 1) (m + 1) =
      ∑ a ∈ A, a * ∑ t ∈ (A.erase a).powersetCard n, (a + t.sum id) ^ m := by
  unfold subsetPowSum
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

private lemma subsetPowSum_succ_succ_rec (A : Finset ℂ) (n m : ℕ) :
    subsetPowSum A (n + 1) (m + 1) =
      ∑ d ∈ Finset.range (m + 1),
        (m.choose d : ℂ) * pSum A (m - d + 1) *
          ∑ i ∈ Finset.range (n + 1),
            (-1 : ℂ) ^ i * ((i + 1 : ℕ) : ℂ) ^ (m - d) * subsetPowSum A (n - i) d := by
  rw [subsetPowSum_succ_succ_eq_sum_erase]
  have hexpand :
      ∑ a ∈ A, a * ∑ t ∈ (A.erase a).powersetCard n, (a + t.sum id) ^ m =
        ∑ a ∈ A, ∑ i ∈ Finset.range (n + 1), ∑ d ∈ Finset.range (m + 1),
          ((m.choose d : ℂ) * a ^ (m - d + 1)) *
            ((-1 : ℂ) ^ i * ((i + 1 : ℕ) : ℂ) ^ (m - d) * subsetPowSum A (n - i) d) := by
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [sum_erase_powersetCard_eq_alternating ha (· ^ m) n a, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hinner :
        ∑ t ∈ A.powersetCard (n - i), (a + (i : ℂ) * a + t.sum id) ^ m =
          ∑ d ∈ Finset.range (m + 1),
            subsetPowSum A (n - i) d * (((i + 1 : ℕ) : ℂ) * a) ^ (m - d) * (m.choose d : ℂ) := by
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
              subsetPowSum A (n - i) d * (((i + 1 : ℕ) : ℂ) * a) ^ (m - d) * (m.choose d : ℂ) := by
            refine Finset.sum_congr rfl fun d _ => ?_
            unfold subsetPowSum
            rw [Finset.sum_mul, Finset.sum_mul]
    rw [hinner, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [mul_pow, pow_succ]
    ring
  rw [hexpand]
  calc ∑ a ∈ A, ∑ i ∈ Finset.range (n + 1), ∑ d ∈ Finset.range (m + 1),
        ((m.choose d : ℂ) * a ^ (m - d + 1)) *
          ((-1 : ℂ) ^ i * ((i + 1 : ℕ) : ℂ) ^ (m - d) * subsetPowSum A (n - i) d)
      = ∑ a ∈ A, ∑ d ∈ Finset.range (m + 1), ∑ i ∈ Finset.range (n + 1),
          ((m.choose d : ℂ) * a ^ (m - d + 1)) *
            ((-1 : ℂ) ^ i * ((i + 1 : ℕ) : ℂ) ^ (m - d) * subsetPowSum A (n - i) d) := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ d ∈ Finset.range (m + 1), ∑ a ∈ A, ∑ i ∈ Finset.range (n + 1),
          ((m.choose d : ℂ) * a ^ (m - d + 1)) *
            ((-1 : ℂ) ^ i * ((i + 1 : ℕ) : ℂ) ^ (m - d) * subsetPowSum A (n - i) d) :=
        Finset.sum_comm
    _ = ∑ d ∈ Finset.range (m + 1),
          (m.choose d : ℂ) * pSum A (m - d + 1) *
            ∑ i ∈ Finset.range (n + 1),
              (-1 : ℂ) ^ i * ((i + 1 : ℕ) : ℂ) ^ (m - d) * subsetPowSum A (n - i) d := by
        refine Finset.sum_congr rfl fun d _ => ?_
        unfold pSum
        rw [Finset.mul_sum (s := A), Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        exact (Finset.mul_sum _ _ _).symm

private lemma subsetPowSum_succ_succ_split (A : Finset ℂ) (n m : ℕ) :
    subsetPowSum A (n + 1) (m + 1) =
      (coeffInt A.card n m : ℂ) * pSum A (m + 1) +
        ∑ d ∈ Finset.range m,
          (m.choose (d + 1) : ℂ) * pSum A (m - d) *
            ∑ i ∈ Finset.range (n + 1),
              (-1 : ℂ) ^ i * ((i + 1 : ℕ) : ℂ) ^ (m - (d + 1)) *
                subsetPowSum A (n - i) (d + 1) := by
  rw [subsetPowSum_succ_succ_rec, Finset.sum_range_succ', add_comm]
  congr 1
  · simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero,
      subsetPowSum_zero_right]
    rw [mul_comm]
    congr 1
    unfold coeffInt
    push_cast
    rfl
  · refine Finset.sum_congr rfl fun d hd => ?_
    rw [Finset.mem_range] at hd
    have hsub : m - (d + 1) + 1 = m - d := by omega
    rw [hsub]

private lemma subsetPowSum_eq_of_pSum_eq {A B : Finset ℂ} (hcard : A.card = B.card) :
    ∀ d : ℕ, (∀ t ≤ d, pSum A t = pSum B t) → ∀ j : ℕ, subsetPowSum A j d = subsetPowSum B j d := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hp j
    cases d with
    | zero =>
      rw [subsetPowSum_zero_right, subsetPowSum_zero_right, hcard]
    | succ m =>
      cases j with
      | zero =>
        rw [subsetPowSum_zero_left, subsetPowSum_zero_left]
      | succ n =>
        rw [subsetPowSum_succ_succ_rec A n m, subsetPowSum_succ_succ_rec B n m]
        refine Finset.sum_congr rfl fun d' hd' => ?_
        rw [Finset.mem_range] at hd'
        have hps : pSum A (m - d' + 1) = pSum B (m - d' + 1) := hp (m - d' + 1) (by omega)
        rw [hps]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        have hsub := ih d' (by omega) (fun t ht => hp t (by omega)) (n - i)
        rw [hsub]

private lemma prime_dvd_choose_of_dvd {p card j : ℕ} (hp : p.Prime)
    (hdiv : p ∣ card) (hj0 : 0 < j) (hjp : j < p) :
    p ∣ card.choose j := by
  cases card with
  | zero =>
    cases j with
    | zero => omega
    | succ j' =>
      rw [Nat.choose_zero_succ]
      exact dvd_zero p
  | succ c =>
    cases j with
    | zero => omega
    | succ j' =>
      have hmul : (c + 1) * c.choose j' = (c + 1).choose (j' + 1) * (j' + 1) :=
        Nat.add_one_mul_choose_eq c j'
      have hdvd_prod : p ∣ (c + 1).choose (j' + 1) * (j' + 1) := by
        rw [← hmul]
        exact dvd_mul_of_dvd_left hdiv _
      rcases hp.dvd_mul.mp hdvd_prod with h1 | h2
      · exact h1
      · exact (Nat.not_dvd_of_pos_of_lt hj0 hjp h2).elim

private lemma coeffInt_ne_zero {card n m p : ℕ} (hp : p.Prime)
    (hnp : n + 1 < p) (hdiv : p ∣ card) :
    coeffInt card n m ≠ 0 := by
  have : Fact p.Prime := ⟨hp⟩
  intro hzero
  have hmod : ((coeffInt card n m : ℤ) : ZMod p) = 0 := by
    rw [hzero, Int.cast_zero]
  unfold coeffInt at hmod
  push_cast at hmod
  rw [Finset.sum_range_succ] at hmod
  have hprefix :
      ∑ i ∈ Finset.range n,
        (-1 : ZMod p) ^ i * ((i : ZMod p) + 1) ^ m * ((card.choose (n - i) : ℕ) : ZMod p) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Finset.mem_range] at hi
    have hch : p ∣ card.choose (n - i) :=
      prime_dvd_choose_of_dvd hp hdiv (by omega) (by omega)
    have hch0 : ((card.choose (n - i) : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr hch
    rw [hch0, mul_zero]
  rw [hprefix, zero_add, Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, mul_one] at hmod
  have hneg : (-1 : ZMod p) ^ n ≠ 0 := pow_ne_zero n (neg_ne_zero.mpr one_ne_zero)
  have hbase : ((n : ZMod p) + 1) ≠ 0 := by
    rw [← Nat.cast_add_one, Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos n) hnp
  exact mul_ne_zero hneg (pow_ne_zero m hbase) hmod

private lemma pSum_eq_of_sumMultiset_eq {n card p : ℕ} (hp : p.Prime)
    (hnp : n + 1 < p) (hdiv : p ∣ card)
    {A B : Finset ℂ} (hA : A.card = card) (hB : B.card = card)
    (hsum : sumMultiset A (n + 1) = sumMultiset B (n + 1)) :
    ∀ m : ℕ, pSum A m = pSum B m := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero =>
      simp [pSum, hA, hB]
    | succ m' =>
      have hS : subsetPowSum A (n + 1) (m' + 1) = subsetPowSum B (n + 1) (m' + 1) := by
        rw [subsetPowSum_eq_sumMultiset_pow, subsetPowSum_eq_sumMultiset_pow, hsum]
      have hAe := subsetPowSum_succ_succ_split A n m'
      have hBe := subsetPowSum_succ_succ_split B n m'
      rw [hA] at hAe
      rw [hB] at hBe
      have htail :
          ∑ d ∈ Finset.range m',
            (m'.choose (d + 1) : ℂ) * pSum A (m' - d) *
              ∑ i ∈ Finset.range (n + 1),
                (-1 : ℂ) ^ i * ((i + 1 : ℕ) : ℂ) ^ (m' - (d + 1)) *
                  subsetPowSum A (n - i) (d + 1) =
          ∑ d ∈ Finset.range m',
            (m'.choose (d + 1) : ℂ) * pSum B (m' - d) *
              ∑ i ∈ Finset.range (n + 1),
                (-1 : ℂ) ^ i * ((i + 1 : ℕ) : ℂ) ^ (m' - (d + 1)) *
                  subsetPowSum B (n - i) (d + 1) := by
        refine Finset.sum_congr rfl fun d hd => ?_
        rw [Finset.mem_range] at hd
        rw [ih (m' - d) (by omega)]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        have hsub := subsetPowSum_eq_of_pSum_eq (hA.trans hB.symm) (d + 1)
          (fun t ht => ih t (by omega)) (n - i)
        rw [hsub]
      have hmul :
          (coeffInt card n m' : ℂ) * pSum A (m' + 1) =
            (coeffInt card n m' : ℂ) * pSum B (m' + 1) := by
        linear_combination -hAe + hBe + hS - htail
      have hne : (coeffInt card n m' : ℂ) ≠ 0 :=
        Int.cast_ne_zero.mpr (coeffInt_ne_zero hp hnp hdiv)
      exact mul_left_cancel₀ hne hmul

private lemma eq_of_pSum_eq {A B : Finset ℂ} (h : ∀ m : ℕ, pSum A m = pSum B m) :
    A = B := by
  have hpoly : ∀ (S : Finset ℂ) (f : Polynomial ℂ),
      ∑ x ∈ S, f.eval x = ∑ i ∈ Finset.range (f.natDegree + 1), f.coeff i * pSum S i := by
    intro S f
    calc ∑ x ∈ S, f.eval x
        = ∑ x ∈ S, ∑ i ∈ Finset.range (f.natDegree + 1), f.coeff i * x ^ i := by
          refine Finset.sum_congr rfl fun x _ => Polynomial.eval_eq_sum_range x
      _ = ∑ i ∈ Finset.range (f.natDegree + 1), ∑ x ∈ S, f.coeff i * x ^ i := Finset.sum_comm
      _ = ∑ i ∈ Finset.range (f.natDegree + 1), f.coeff i * pSum S i := by
          refine Finset.sum_congr rfl fun i _ => by rw [pSum, Finset.mul_sum]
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

theorem erdos_494.variants.card_divisible_by_prime_gt_k :
    ∀ (k card p : ℕ), p.Prime → k ∈ Set.Ioo 0 p → p ∣ card → Erdos494Unique k card := by
  intro k card p hp hk hdiv A B hA hB hsum
  cases k with
  | zero =>
    exact (Nat.lt_irrefl 0 hk.1).elim
  | succ n =>
    exact eq_of_pSum_eq (pSum_eq_of_sumMultiset_eq hp hk.2 hdiv hA hB hsum)

end OpenProofs.Erdos494
