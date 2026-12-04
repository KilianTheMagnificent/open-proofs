import FormalConjectures.OEIS.«129365»
import OpenProofs.Results.OEIS.P129365_conjecture1

/-!
# `OeisA129365.conjecture3`

Upstream: `OeisA129365.conjecture3` (category research solved), `FormalConjectures/OEIS/129365.lean` line 128.
Proof idea: Using `o129365_val_eq` from `P129365_conjecture1`, for any `N > 0` and prime `p`,
`padicValRat p (a N) = ∑ r ∈ Ico 1 (N + 1), (b (N / p ^ r) : ℤ)`. Since `b 0 = 0`, we can extend
both sums to `Ico 1 (n * p + k + 1)`. For every `r ≥ 1` and `k < p`,
`(n * p + k) / p ^ r = ((n * p + k) / p) / p ^ (r - 1) = n / p ^ (r - 1) = (n * p) / p ^ r`,
so the sums agree term by term.
-/

open OeisA129365

namespace OpenProofs.OeisA129365

private lemma o129365_padicValRat_a (N p : ℕ) (hN : 0 < N) (hp : p.Prime) :
    padicValRat p (a N) = ∑ r ∈ Finset.Ico 1 (N + 1), (b (N / p ^ r) : ℤ) := by
  have : Fact p.Prime := ⟨hp⟩
  have hdvd : o129365_den N ∣ o129365_num N := OpenProofs.OeisA129365.conjecture1 N hN
  set m : ℕ := o129365_num N / o129365_den N
  have hmul : o129365_den N * m = o129365_num N := Nat.mul_div_cancel' hdvd
  have hm_ne : m ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hmul; exact (o129365_num_pos N).ne' hmul.symm
  have ha_eq : a N = (m : ℚ) := by
    have hnum_cast : ((Finset.Icc 1 N).prod fun j => (Finset.Icc 1 N).prod fun k =>
        (Nat.gcd j k : ℚ)) = (o129365_num N : ℚ) := by
      unfold o129365_num; push_cast; rfl
    have hden_cast : ((Finset.Icc 1 N).prod fun k => ((N / k).factorial : ℚ) ^ k) =
        (o129365_den N : ℚ) := by
      unfold o129365_den; push_cast; rfl
    have hraw : a N = ((Finset.Icc 1 N).prod fun j => (Finset.Icc 1 N).prod fun k =>
        (Nat.gcd j k : ℚ)) / ((Finset.Icc 1 N).prod fun k => ((N / k).factorial : ℚ) ^ k) := rfl
    rw [hraw, hnum_cast, hden_cast]
    have hden_q : (o129365_den N : ℚ) ≠ 0 := by exact_mod_cast (o129365_den_pos N).ne'
    rw [div_eq_iff hden_q]
    exact_mod_cast ((mul_comm m (o129365_den N)).trans hmul).symm
  have hm_val : m.factorization p = ∑ r ∈ Finset.Ico 1 (N + 1), b (N / p ^ r) := by
    have hfac := congrArg (fun x => x.factorization p) hmul
    rw [Nat.factorization_mul (o129365_den_pos N).ne' hm_ne,
      o129365_val_eq N p hp] at hfac
    simp only [Finsupp.coe_add, Pi.add_apply] at hfac
    omega
  rw [ha_eq, padicValRat.of_nat, ← Nat.factorization_def m hp, hm_val]
  push_cast
  rfl

theorem conjecture3 (n p k : ℕ) (hn : 0 < n) (hp : p.Prime) (hk : k < p) :
    padicValRat p (a (n * p)) = padicValRat p (a (n * p + k)) := by
  have hnp_pos : 0 < n * p := Nat.mul_pos hn hp.pos
  rw [o129365_padicValRat_a (n * p) p hnp_pos hp,
    o129365_padicValRat_a (n * p + k) p (by omega) hp]
  have hext : ∑ r ∈ Finset.Ico 1 (n * p + 1), (b ((n * p) / p ^ r) : ℤ) =
      ∑ r ∈ Finset.Ico 1 (n * p + k + 1), (b ((n * p) / p ^ r) : ℤ) := by
    refine Finset.sum_subset (Finset.Ico_subset_Ico_right (by omega)) ?_
    intro r hr hrnot
    simp only [Finset.mem_Ico] at hr hrnot
    have hr_gt : n * p < r := by omega
    have hlt : n * p < p ^ r := lt_of_lt_of_le (lt_trans hr_gt Nat.lt_two_pow_self)
      (Nat.pow_le_pow_left hp.two_le r)
    rw [Nat.div_eq_of_lt hlt]
    simp [b]
  rw [hext]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hr1 : 1 ≤ r := (Finset.mem_Ico.mp hr).1
  have hdiv_eq : (n * p) / p ^ r = (n * p + k) / p ^ r := by
    rw [show p ^ r = p * p ^ (r - 1) by rw [← _root_.pow_succ', show r - 1 + 1 = r by omega],
      ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
      Nat.mul_div_cancel n hp.pos,
      show (n * p + k) / p = n by
        rw [add_comm, Nat.add_mul_div_right _ _ hp.pos, Nat.div_eq_of_lt hk, zero_add]]
  rw [hdiv_eq]

end OpenProofs.OeisA129365
