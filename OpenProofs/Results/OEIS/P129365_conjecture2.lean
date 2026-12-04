import FormalConjectures.OEIS.«129365»
import OpenProofs.Results.OEIS.P129365_conjecture1

/-!
# `OeisA129365.conjecture2`

Upstream: `OeisA129365.conjecture2` (category research solved), `FormalConjectures/OEIS/129365.lean` line 108.
Proof idea: By `conjecture1`, `a n` equals the natural number `m = o129365_num n / o129365_den n`,
whose `p`-adic valuation is `∑_{r=1}^n b (n / p ^ r)` by `o129365_val_eq`. Since `b M = 0` for
`M ≤ 2` and `b M ≥ M % (M - 1) = 1` for `M ≥ 3`, this sum is positive if and only if
`n / p ≥ 3`, i.e., `p ≤ n / 3`.
-/

open OeisA129365

namespace OpenProofs.OeisA129365

private lemma o129365_b_pos_iff (M : ℕ) : 0 < b M ↔ 3 ≤ M := by
  constructor
  · intro hpos
    by_contra hlt
    have hM2 : M ≤ 2 := by omega
    interval_cases M <;> exact absurd hpos (by decide)
  · intro hM3
    change 0 < ∑ k ∈ Finset.Icc 1 M, M % k
    have hmem : M - 1 ∈ Finset.Icc 1 M := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hmod : M % (M - 1) = 1 := by
      set k := M - 1
      have hM : M = k + 1 := by omega
      rw [hM, add_comm, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hle : M % (M - 1) ≤ ∑ k ∈ Finset.Icc 1 M, M % k :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
    omega

theorem conjecture2 (n p : ℕ) (hn : 0 < n) (hp : p.Prime) :
    (∃ m : ℕ, a n = m ∧ p ∣ m) ↔ p ≤ n / 3 := by
  have hdvd : o129365_den n ∣ o129365_num n := OpenProofs.OeisA129365.conjecture1 n hn
  set m : ℕ := o129365_num n / o129365_den n
  have hmul : o129365_den n * m = o129365_num n := Nat.mul_div_cancel' hdvd
  have hm_ne : m ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hmul; exact (o129365_num_pos n).ne' hmul.symm
  have ha_eq : a n = (m : ℚ) := by
    have hnum_cast : ((Finset.Icc 1 n).prod fun j => (Finset.Icc 1 n).prod fun k =>
        (Nat.gcd j k : ℚ)) = (o129365_num n : ℚ) := by
      unfold o129365_num; push_cast; rfl
    have hden_cast : ((Finset.Icc 1 n).prod fun k => ((n / k).factorial : ℚ) ^ k) =
        (o129365_den n : ℚ) := by
      unfold o129365_den; push_cast; rfl
    have hraw : a n = ((Finset.Icc 1 n).prod fun j => (Finset.Icc 1 n).prod fun k =>
        (Nat.gcd j k : ℚ)) / ((Finset.Icc 1 n).prod fun k => ((n / k).factorial : ℚ) ^ k) := rfl
    rw [hraw, hnum_cast, hden_cast]
    have hden_q : (o129365_den n : ℚ) ≠ 0 := by exact_mod_cast (o129365_den_pos n).ne'
    rw [div_eq_iff hden_q]
    exact_mod_cast ((mul_comm m (o129365_den n)).trans hmul).symm
  have hm_val : m.factorization p = ∑ r ∈ Finset.Ico 1 (n + 1), b (n / p ^ r) := by
    have hfac := congrArg (fun x => x.factorization p) hmul
    rw [Nat.factorization_mul (o129365_den_pos n).ne' hm_ne,
      o129365_val_eq n p hp] at hfac
    simp only [Finsupp.coe_add, Pi.add_apply] at hfac
    omega
  constructor
  · rintro ⟨m', hm', hpdvd⟩
    have hm_eq : m' = m := by
      have : (m' : ℚ) = (m : ℚ) := by rw [← hm', ha_eq]
      exact_mod_cast this
    subst hm_eq
    have hpos : 0 < m.factorization p := by
      have := (hp.dvd_iff_one_le_factorization hm_ne).mp hpdvd
      omega
    rw [hm_val] at hpos
    obtain ⟨r, hr, hbr⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
    have hr1 : 1 ≤ r := (Finset.mem_Ico.mp hr).1
    have h3 : 3 ≤ n / p ^ r := (o129365_b_pos_iff _).mp (Nat.pos_of_ne_zero hbr)
    have hle_pow : p ≤ p ^ r := le_self_pow₀ hp.one_lt.le (by omega)
    have h3p : 3 ≤ n / p := le_trans h3 (Nat.div_le_div_left hle_pow hp.pos)
    have hmul3 : 3 * p ≤ n := le_trans (Nat.mul_le_mul_right p h3p) (Nat.div_mul_le_self n p)
    exact (Nat.le_div_iff_mul_le (by norm_num)).mpr (by linarith)
  · intro hp3
    refine ⟨m, ha_eq, ?_⟩
    rw [hp.dvd_iff_one_le_factorization hm_ne, hm_val]
    have h3p : 3 * p ≤ n := by
      have := (Nat.le_div_iff_mul_le (by norm_num)).mp hp3
      linarith
    have hdiv3 : 3 ≤ n / p := (Nat.le_div_iff_mul_le hp.pos).mpr (by linarith)
    have hb1 : 1 ≤ b (n / p ^ 1) := by
      rw [pow_one]
      exact (o129365_b_pos_iff _).mpr hdiv3
    have hmem1 : 1 ∈ Finset.Ico 1 (n + 1) := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
    exact le_trans hb1
      (Finset.single_le_sum (f := fun r => b (n / p ^ r)) (fun _ _ => Nat.zero_le _) hmem1)

end OpenProofs.OeisA129365
