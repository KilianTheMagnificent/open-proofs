import FormalConjectures.OEIS.«93456»

/-!
# `OeisA93456.conjecture`

Upstream: `OeisA93456.conjecture` (category research solved), `FormalConjectures/OEIS/93456.lean` line 64.
Proof idea: Given any bound `N`, choose a prime `p ≥ max (N ^ 2 + 25) 25` and let `m` be the unique
natural number with `m.choose 2 < 2 * p ≤ (m + 1).choose 2`. Then `N < m + 1` and `2 * m + 1 < p`.
Because `2 * p` is a composite integer in `[m.choose 2 + 1, (m + 1).choose 2]`, we have `p ∣ a m`.
On the other hand, every integer `x` in `[(m + 1).choose 2 + 1, (m + 2).choose 2]` satisfies
`2 * p < x ≤ (m + 2).choose 2 = m.choose 2 + 2 * m + 1 < 2 * p + p = 3 * p`, so `p` divides no
element of that interval and hence `¬ (p ∣ a (m + 1))`. Therefore `¬ (a m ∣ a (m + 1))`, showing
the set `{n | 1 < n ∧ ¬ (a (n - 1) ∣ a n)}` is unbounded and hence infinite.
-/

open OeisA93456

namespace OpenProofs.OeisA93456

private lemma o93456_choose2 (k : ℕ) : 2 * k.choose 2 = k * (k - 1) := by
  rw [Nat.choose_two_right]
  have hev : 2 ∣ k * (k - 1) := by
    rcases Nat.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · exact dvd_mul_of_dvd_left ⟨r, by omega⟩ _
    · exact dvd_mul_of_dvd_right ⟨r, by omega⟩ _
  exact Nat.mul_div_cancel' hev

theorem conjecture :
    ¬ Set.Finite {n : ℕ | 1 < n ∧ ¬ (a (n - 1) ∣ a n)} := by
  intro hfin
  set S : Set ℕ := {n : ℕ | 1 < n ∧ ¬ (a (n - 1) ∣ a n)}
  have hbdd : ∃ N : ℕ, ∀ n ∈ S, n ≤ N := by
    rcases hfin.toFinset.eq_empty_or_nonempty with hempty | hne
    · refine ⟨0, fun n hn => ?_⟩
      have : n ∈ hfin.toFinset := hfin.mem_toFinset.mpr hn
      rw [hempty] at this
      exact absurd this (Finset.notMem_empty n)
    · refine ⟨hfin.toFinset.max' hne, fun n hn => Finset.le_max' _ n (hfin.mem_toFinset.mpr hn)⟩
  obtain ⟨N, hN⟩ := hbdd
  obtain ⟨p, hp_ge, hp⟩ := Nat.exists_infinite_primes (max (N ^ 2 + 25) 25)
  have hp25 : 25 ≤ p := le_trans (le_max_right _ _) hp_ge
  have hpN : N ^ 2 + 25 ≤ p := le_trans (le_max_left _ _) hp_ge
  have hex : ∃ k : ℕ, 2 * p ≤ (k + 1).choose 2 := by
    refine ⟨2 * p, ?_⟩
    have hc := o93456_choose2 (2 * p + 1)
    rw [show 2 * p + 1 - 1 = 2 * p by omega] at hc
    nlinarith
  classical
  set m : ℕ := Nat.find hex
  have hm_hi : 2 * p ≤ (m + 1).choose 2 := Nat.find_spec hex
  have hm_pos : 1 ≤ m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    rw [hm0] at hm_hi
    norm_num at hm_hi
    omega
  have hm_lo : m.choose 2 < 2 * p := by
    have := Nat.find_min hex (show m - 1 < m by omega)
    rw [show m - 1 + 1 = m by omega] at this
    omega
  have hc_m : 2 * m.choose 2 = m * (m - 1) := o93456_choose2 m
  have hc_m1 : 2 * (m + 1).choose 2 = (m + 1) * m := by
    simpa using o93456_choose2 (m + 1)
  have hc_m2 : (m + 2).choose 2 = m.choose 2 + (2 * m + 1) := by
    have h1 := o93456_choose2 (m + 2)
    rw [show m + 2 - 1 = m + 1 by omega] at h1
    have h2 := o93456_choose2 m
    zify [hm_pos] at h1 h2 ⊢
    linarith
  have hm_gt_N : N < m + 1 := by
    by_contra hle
    have h1 : m + 1 ≤ N := by omega
    nlinarith
  have h2m_lt_p : 2 * m + 1 < p := by
    by_contra hge
    have h1 : p ≤ 2 * m + 1 := by omega
    have h2 : (p - 1) * (p - 3) ≤ 4 * (m * (m - 1)) := by
      have : p - 1 ≤ 2 * m := by omega
      have : p - 3 ≤ 2 * (m - 1) := by omega
      nlinarith
    have hlt : m * (m - 1) < 4 * p := by omega
    zify [show 1 ≤ p by omega, show 3 ≤ p by omega] at h2 hlt
    nlinarith
  have hp_dvd_am : p ∣ a m := by
    change p ∣ ((Finset.Icc (m.choose 2 + 1) ((m + 1).choose 2)).filter
      (fun k => 1 < k ∧ ¬ k.Prime)).prod id
    have hmem : 2 * p ∈ (Finset.Icc (m.choose 2 + 1) ((m + 1).choose 2)).filter
        (fun k => 1 < k ∧ ¬ k.Prime) := by
      simp only [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨by omega, hm_hi⟩, by omega, ?_⟩
      intro h2p
      rcases h2p.eq_one_or_self_of_dvd 2 (dvd_mul_right 2 p) with h1 | h2 <;> omega
    exact dvd_trans (dvd_mul_left p 2) (Finset.dvd_prod_of_mem id hmem)
  have hp_ndvd_am1 : ¬ p ∣ a (m + 1) := by
    change ¬ p ∣ ((Finset.Icc ((m + 1).choose 2 + 1) ((m + 2).choose 2)).filter
      (fun k => 1 < k ∧ ¬ k.Prime)).prod id
    rw [hp.prime.dvd_finsetProd_iff]
    rintro ⟨x, hx, hpx⟩
    simp only [Finset.mem_filter, Finset.mem_Icc] at hx
    obtain ⟨⟨hxlo, hxhi⟩, _, _⟩ := hx
    obtain ⟨c, rfl⟩ := hpx
    have h2lt : 2 * p < p * c := by omega
    have hlt3 : p * c < 3 * p := by omega
    have hc2 : 2 < c := by nlinarith
    have hc3 : c < 3 := by nlinarith
    omega
  have hmemS : m + 1 ∈ S := by
    refine ⟨by omega, ?_⟩
    intro hdvd
    exact hp_ndvd_am1 (dvd_trans hp_dvd_am hdvd)
  have hleN := hN (m + 1) hmemS
  omega

end OpenProofs.OeisA93456
