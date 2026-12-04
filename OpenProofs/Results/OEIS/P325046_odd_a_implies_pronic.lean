import FormalConjectures.OEIS.«325046»

/-!
# `OeisA325046.odd_a_implies_pronic`

Upstream: `OeisA325046.odd_a_implies_pronic` (category research solved), `FormalConjectures/OEIS/325046.lean` line 99.
Proof idea: Substituting `a = n - k` rewrites `a N` as the sum over all triples `(a, k, j)` with
`(a + k) * (k + 1) + (a + k + 1) * j = N` of the trinomial coefficient
`C(a + k, k) * C(a + k + j, j) = (a + k + j)! / (a! * k! * j!)`. Swapping `a` and `j` leaves both
the equation for `N` and the trinomial coefficient unchanged, so all off-diagonal terms (`a ≠ j`)
cancel in pairs modulo `2`. On the diagonal (`a = j`), whenever `a ≥ 1` the summand equals
`C(2a + k, k) * C(2a, a)`, which is even since the central binomial coefficient `C(2a, a)` is even.
Hence an odd value of `a N` forces a diagonal term with `a = j = 0`, giving `N = k * (k + 1)`.
-/

open Nat
open Finset
open OeisA325046

namespace OpenProofs.OeisA325046

private lemma o325046_trinomial_symm (a k j : ℕ) :
    (a + k).choose k * (a + k + j).choose j = (j + k).choose k * (j + k + a).choose a := by
  have hpos : 0 < a.factorial * k.factorial * j.factorial := by positivity
  apply Nat.eq_of_mul_eq_mul_right hpos
  have h1 : (a + k).choose k * k.factorial * a.factorial = (a + k).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (show k ≤ a + k by omega)
    rw [show a + k - k = a by omega] at this
    exact this
  have h2 : (a + k + j).choose j * j.factorial * (a + k).factorial = (a + k + j).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (show j ≤ a + k + j by omega)
    rw [show a + k + j - j = a + k by omega] at this
    exact this
  have h3 : (j + k).choose k * k.factorial * j.factorial = (j + k).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (show k ≤ j + k by omega)
    rw [show j + k - k = j by omega] at this
    exact this
  have h4 : (j + k + a).choose a * a.factorial * (j + k).factorial = (j + k + a).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (show a ≤ j + k + a by omega)
    rw [show j + k + a - a = j + k by omega] at this
    exact this
  have hL : (a + k).choose k * (a + k + j).choose j * (a.factorial * k.factorial * j.factorial) =
      (a + k + j).factorial := by
    calc (a + k).choose k * (a + k + j).choose j * (a.factorial * k.factorial * j.factorial)
        = ((a + k + j).choose j * j.factorial) * ((a + k).choose k * k.factorial * a.factorial) := by
          ring
      _ = (a + k + j).choose j * j.factorial * (a + k).factorial := by rw [h1]
      _ = (a + k + j).factorial := h2
  have hR : (j + k).choose k * (j + k + a).choose a * (a.factorial * k.factorial * j.factorial) =
      (j + k + a).factorial := by
    calc (j + k).choose k * (j + k + a).choose a * (a.factorial * k.factorial * j.factorial)
        = ((j + k + a).choose a * a.factorial) * ((j + k).choose k * k.factorial * j.factorial) := by
          ring
      _ = (j + k + a).choose a * a.factorial * (j + k).factorial := by rw [h3]
      _ = (j + k + a).factorial := h4
  rw [hL, hR, show a + k + j = j + k + a by omega]

private lemma o325046_diag_even (a k : ℕ) (ha : 1 ≤ a) :
    Even ((a + k).choose k * (a + k + a).choose a) := by
  have heq : (a + k).choose k * (a + k + a).choose a = (2 * a + k).choose k * (2 * a).choose a := by
    have hpos : 0 < a.factorial * k.factorial * a.factorial := by positivity
    apply Nat.eq_of_mul_eq_mul_right hpos
    have h1 : (a + k).choose k * k.factorial * a.factorial = (a + k).factorial := by
      have := Nat.choose_mul_factorial_mul_factorial (show k ≤ a + k by omega)
      rw [show a + k - k = a by omega] at this
      exact this
    have h2 : (a + k + a).choose a * a.factorial * (a + k).factorial = (a + k + a).factorial := by
      have := Nat.choose_mul_factorial_mul_factorial (show a ≤ a + k + a by omega)
      rw [show a + k + a - a = a + k by omega] at this
      exact this
    have h3 : (2 * a).choose a * a.factorial * a.factorial = (2 * a).factorial := by
      have := Nat.choose_mul_factorial_mul_factorial (show a ≤ 2 * a by omega)
      rw [show 2 * a - a = a by omega] at this
      exact this
    have h4 : (2 * a + k).choose k * k.factorial * (2 * a).factorial = (2 * a + k).factorial := by
      have := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * a + k by omega)
      rw [show 2 * a + k - k = 2 * a by omega] at this
      exact this
    have hL : (a + k).choose k * (a + k + a).choose a * (a.factorial * k.factorial * a.factorial) =
        (a + k + a).factorial := by
      calc (a + k).choose k * (a + k + a).choose a * (a.factorial * k.factorial * a.factorial)
          = ((a + k + a).choose a * a.factorial) * ((a + k).choose k * k.factorial * a.factorial) := by
            ring
        _ = (a + k + a).choose a * a.factorial * (a + k).factorial := by rw [h1]
        _ = (a + k + a).factorial := h2
    have hR : (2 * a + k).choose k * (2 * a).choose a * (a.factorial * k.factorial * a.factorial) =
        (2 * a + k).factorial := by
      calc (2 * a + k).choose k * (2 * a).choose a * (a.factorial * k.factorial * a.factorial)
          = ((2 * a + k).choose k * k.factorial) * ((2 * a).choose a * a.factorial * a.factorial) := by
            ring
        _ = (2 * a + k).choose k * k.factorial * (2 * a).factorial := by rw [h3]
        _ = (2 * a + k).factorial := h4
    rw [hL, hR, show a + k + a = 2 * a + k by omega]
  rw [heq]
  have hcb : Even ((2 * a).choose a) := by
    obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
    have hpascal : (2 * (b + 1)).choose (b + 1) =
        (2 * b + 1).choose b + (2 * b + 1).choose (b + 1) := by
      rw [show 2 * (b + 1) = (2 * b + 1) + 1 by omega, Nat.choose_succ_succ]
    have hsym : (2 * b + 1).choose (b + 1) = (2 * b + 1).choose b := by
      rw [← Nat.choose_symm (show b + 1 ≤ 2 * b + 1 by omega),
        show 2 * b + 1 - (b + 1) = b by omega]
    exact ⟨(2 * b + 1).choose b, by omega⟩
  exact hcb.mul_left _

theorem odd_a_implies_pronic (N : ℕ) : a N % 2 = 1 → ∃ k : ℕ, N = k * (k + 1) := by
  intro hodd
  let B : Finset ((ℕ × ℕ) × ℕ) := (range (N + 1) ×ˢ range (N + 1)) ×ˢ range (N + 1)
  let S : Finset ((ℕ × ℕ) × ℕ) :=
    B.filter (fun t => (t.1.1 + t.1.2) * (t.1.2 + 1) + (t.1.1 + t.1.2 + 1) * t.2 = N)
  let w : (ℕ × ℕ) × ℕ → ℕ := fun t =>
    (t.1.1 + t.1.2).choose t.1.2 * (t.1.1 + t.1.2 + t.2).choose t.2
  have ha_eq : a N = ∑ t ∈ S, w t := by
    change (∑ n ∈ range (N + 1), ∑ k ∈ range (n + 1),
      if n * (k + 1) ≤ N ∧ (N - n * (k + 1)) % (n + 1) = 0 then
        n.choose k * (n + (N - n * (k + 1)) / (n + 1)).choose ((N - n * (k + 1)) / (n + 1))
      else 0) = ∑ t ∈ S, w t
    have hdouble : (∑ n ∈ range (N + 1), ∑ k ∈ range (n + 1),
        if n * (k + 1) ≤ N ∧ (N - n * (k + 1)) % (n + 1) = 0 then
          n.choose k * (n + (N - n * (k + 1)) / (n + 1)).choose ((N - n * (k + 1)) / (n + 1))
        else 0) =
      ∑ p ∈ (range (N + 1) ×ˢ range (N + 1)).filter
          (fun p => p.2 ≤ p.1 ∧ p.1 * (p.2 + 1) ≤ N ∧ (N - p.1 * (p.2 + 1)) % (p.1 + 1) = 0),
        p.1.choose p.2 *
          (p.1 + (N - p.1 * (p.2 + 1)) / (p.1 + 1)).choose ((N - p.1 * (p.2 + 1)) / (p.1 + 1)) := by
      rw [Finset.sum_filter]
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hsub : range (n + 1) ⊆ range (N + 1) :=
        Finset.range_mono (by simp only [Finset.mem_range] at hn; omega)
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun k hk => ?_
        have hkn : k ≤ n := by simp only [Finset.mem_range] at hk; omega
        simp [hkn]
      · intro k _ hknot
        have hgt : ¬ k ≤ n := by simp only [Finset.mem_range] at hknot; omega
        simp [hgt]
    rw [hdouble]
    refine Finset.sum_bij (fun p _ => ((p.1 - p.2, p.2), (N - p.1 * (p.2 + 1)) / (p.1 + 1)))
      ?_ ?_ ?_ ?_
    · rintro ⟨n, k⟩ hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      obtain ⟨⟨hn, hk⟩, hkn, hle, hmod⟩ := hp
      set j := (N - n * (k + 1)) / (n + 1)
      have hdiv : (n + 1) * j = N - n * (k + 1) :=
        Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)
      have heqN : (n - k + k) * (k + 1) + (n - k + k + 1) * j = N := by
        rw [Nat.sub_add_cancel hkn]; omega
      have hjN : j ≤ N := by nlinarith
      simp only [S, B, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, heqN⟩
    · rintro ⟨n₁, k₁⟩ hp₁ ⟨n₂, k₂⟩ hp₂ heq
      simp only [Finset.mem_filter] at hp₁ hp₂
      have h1 : n₁ - k₁ = n₂ - k₂ := congrArg (fun t => t.1.1) heq
      have h2 : k₁ = k₂ := congrArg (fun t => t.1.2) heq
      have hkn₁ : k₁ ≤ n₁ := hp₁.2.1
      have hkn₂ : k₂ ≤ n₂ := hp₂.2.1
      ext <;> omega
    · rintro ⟨⟨a', k'⟩, j'⟩ ht
      simp only [S, B, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ht
      obtain ⟨⟨⟨ha', hk'⟩, hj'⟩, heqN⟩ := ht
      have hn_le : a' + k' ≤ N := by nlinarith
      have hmul_le : (a' + k') * (k' + 1) ≤ N := by omega
      have hrem : N - (a' + k') * (k' + 1) = (a' + k' + 1) * j' := by omega
      have hmod : (N - (a' + k') * (k' + 1)) % (a' + k' + 1) = 0 := by
        rw [hrem, Nat.mul_mod_right]
      have hquot : (N - (a' + k') * (k' + 1)) / (a' + k' + 1) = j' := by
        rw [hrem, Nat.mul_div_cancel_left _ (by omega)]
      refine ⟨(a' + k', k'), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        exact ⟨⟨by omega, by omega⟩, by omega, hmul_le, hmod⟩
      · dsimp only
        rw [hquot, show a' + k' - k' = a' by omega]
    · rintro ⟨n, k⟩ hp
      simp only [Finset.mem_filter] at hp
      have hkn : k ≤ n := hp.2.1
      dsimp only [w]
      rw [Nat.sub_add_cancel hkn]
  let S_lt := S.filter (fun t => t.1.1 < t.2)
  let S_gt := S.filter (fun t => t.2 < t.1.1)
  let S_eq := S.filter (fun t => t.1.1 = t.2)
  have hpart : S = S_lt ∪ (S_gt ∪ S_eq) := by
    ext t
    simp only [S_lt, S_gt, S_eq, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro ht
      rcases lt_trichotomy t.1.1 t.2 with h | h | h
      · exact Or.inl ⟨ht, h⟩
      · exact Or.inr (Or.inr ⟨ht, h⟩)
      · exact Or.inr (Or.inl ⟨ht, h⟩)
    · rintro (⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩) <;> exact ht
  have hd1 : Disjoint S_lt (S_gt ∪ S_eq) := by
    rw [Finset.disjoint_left]
    intro t h1 h2
    simp only [S_lt, S_gt, S_eq, Finset.mem_union, Finset.mem_filter] at h1 h2
    omega
  have hd2 : Disjoint S_gt S_eq := by
    rw [Finset.disjoint_left]
    intro t h1 h2
    simp only [S_gt, S_eq, Finset.mem_filter] at h1 h2
    omega
  have hsym : ∑ t ∈ S_gt, w t = ∑ t ∈ S_lt, w t := by
    refine Finset.sum_bij (fun t _ => ((t.2, t.1.2), t.1.1)) ?_ ?_ ?_ ?_
    · rintro ⟨⟨a', k'⟩, j'⟩ ht
      simp only [S_gt, S_lt, S, B, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ht ⊢
      obtain ⟨⟨⟨⟨ha', hk'⟩, hj'⟩, heqN⟩, hlt⟩ := ht
      exact ⟨⟨⟨⟨hj', hk'⟩, ha'⟩, by linarith⟩, hlt⟩
    · rintro ⟨⟨a₁, k₁⟩, j₁⟩ _ ⟨⟨a₂, k₂⟩, j₂⟩ _ heq
      have h1 : j₁ = j₂ := congrArg (fun t => t.1.1) heq
      have h2 : k₁ = k₂ := congrArg (fun t => t.1.2) heq
      have h3 : a₁ = a₂ := congrArg Prod.snd heq
      subst h1; subst h2; subst h3; rfl
    · rintro ⟨⟨a', k'⟩, j'⟩ ht
      simp only [S_lt, S, B, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ht
      obtain ⟨⟨⟨⟨ha', hk'⟩, hj'⟩, heqN⟩, hlt⟩ := ht
      refine ⟨((j', k'), a'), ?_, rfl⟩
      simp only [S_gt, S, B, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨⟨⟨hj', hk'⟩, ha'⟩, by linarith⟩, hlt⟩
    · rintro ⟨⟨a', k'⟩, j'⟩ _
      exact o325046_trinomial_symm a' k' j'
  have hsum_eq : a N = 2 * (∑ t ∈ S_lt, w t) + ∑ t ∈ S_eq, w t := by
    rw [ha_eq, hpart, Finset.sum_union hd1, Finset.sum_union hd2, hsym]
    ring
  have hSeq_odd : (∑ t ∈ S_eq, w t) % 2 = 1 := by omega
  have hex : ∃ t ∈ S_eq, ¬ Even (w t) := by
    by_contra hall
    push Not at hall
    have hev_sum : Even (∑ t ∈ S_eq, w t) := by
      rw [even_iff_two_dvd]
      exact Finset.dvd_sum fun t ht => even_iff_two_dvd.mp (hall t ht)
    rw [Nat.even_iff] at hev_sum
    omega
  obtain ⟨⟨⟨a', k'⟩, j'⟩, ht, hnot_ev⟩ := hex
  simp only [S_eq, S, B, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ht
  obtain ⟨⟨_, heqN⟩, haj⟩ := ht
  subst haj
  have ha0 : a' = 0 := by
    by_contra hne
    exact hnot_ev (o325046_diag_even a' k' (by omega))
  subst ha0
  exact ⟨k', by linarith⟩

end OpenProofs.OeisA325046
