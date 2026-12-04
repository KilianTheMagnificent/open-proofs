import FormalConjectures.OEIS.«129365»
import OpenProofs.Results.OEIS.P129365_conjecture1

/-!
# `OeisA129365.conjecture4`

Upstream: `OeisA129365.conjecture4` (category research solved), `FormalConjectures/OEIS/129365.lean` line 145.
Proof idea: By `o129365_val_eq` from `P129365_conjecture1`,
`padicValRat p (a (n * p)) = ∑ r ∈ Ico 1 (n * p + 1), (b ((n * p) / p ^ r) : ℤ)`.
Reindexing `r = i + 1` turns `(n * p) / p ^ (i + 1)` into `n / p ^ i`, giving
`∑ i ∈ range (n * p), (b (n / p ^ i) : ℤ)`. Every `i ≥ n * p` satisfies `n < p ^ i` and hence
`b (n / p ^ i) = b 0 = 0`, so `tsum_eq_sum` identifies this finite sum with
`∑' i : ℕ, (b (n / p ^ i) : ℤ)`.
-/

open OeisA129365

namespace OpenProofs.OeisA129365

theorem conjecture4 (n p : ℕ) (hn : 0 < n) (hp : p.Prime) :
    padicValRat p (a (n * p)) = ∑' i : ℕ, (b (n / p ^ i) : ℤ) := by
  have : Fact p.Prime := ⟨hp⟩
  set N : ℕ := n * p
  have hN : 0 < N := Nat.mul_pos hn hp.pos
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
  have hreindex : (∑ r ∈ Finset.Ico 1 (N + 1), (b (N / p ^ r) : ℤ)) =
      ∑ i ∈ Finset.range N, (b (n / p ^ i) : ℤ) := by
    refine Finset.sum_bij (fun r _ => r - 1) ?_ ?_ ?_ ?_
    · intro r hr; simp only [Finset.mem_Ico, Finset.mem_range] at hr ⊢; omega
    · intro r₁ hr₁ r₂ hr₂ heq; simp only [Finset.mem_Ico] at hr₁ hr₂; omega
    · intro i hi; simp only [Finset.mem_range] at hi
      exact ⟨i + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro r hr; simp only [Finset.mem_Ico] at hr
      have hdiv : N / p ^ r = n / p ^ (r - 1) := by
        dsimp only [N]
        rw [show p ^ r = p * p ^ (r - 1) by rw [← _root_.pow_succ', show r - 1 + 1 = r by omega],
          ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel n hp.pos]
      rw [hdiv]
  rw [hreindex]
  symm
  refine tsum_eq_sum fun i hi => ?_
  simp only [Finset.mem_range] at hi
  have hi_ge : N ≤ i := by omega
  have hlt : n < p ^ i := by
    have h1 : n ≤ N := Nat.le_mul_of_pos_right n hp.pos
    have h2 : i < 2 ^ i := Nat.lt_two_pow_self
    have h3 : 2 ^ i ≤ p ^ i := Nat.pow_le_pow_left hp.two_le i
    omega
  rw [Nat.div_eq_of_lt hlt]
  simp [b]

end OpenProofs.OeisA129365
