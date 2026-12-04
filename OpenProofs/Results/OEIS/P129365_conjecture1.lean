import FormalConjectures.OEIS.«129365»

/-!
# `OeisA129365.conjecture1`

Upstream: `OeisA129365.conjecture1` (category research solved), `FormalConjectures/OEIS/129365.lean` line 87.
Proof idea: For any prime `p` and `B = n + 1` (so `n < p ^ B`), we compute the `p`-adic valuation
of both products:
- In the numerator `num n = ∏_{j=1}^n ∏_{k=1}^n gcd(j, k)`, counting pairs `(j, k)` with
  `p ^ r ∣ gcd(j, k)` gives `v_p(num n) = ∑_{r=1}^{B-1} (n / p ^ r) ^ 2`.
- In the denominator `den n = ∏_{k=1}^n (n / k)! ^ k`, Legendre's formula and
  `(n / k) / p ^ r = (n / p ^ r) / k` give `v_p(den n) = ∑_{r=1}^{B-1} ∑_{k=1}^n k * ((n / p ^ r) / k)`.
For each `M = n / p ^ r ≤ n`, `∑_{k=1}^n k * (M / k) + b M = ∑_{k=1}^M (k * (M / k) + M % k) = M ^ 2`.
Hence `v_p(num n) = v_p(den n) + ∑_{r=1}^{B-1} b (n / p ^ r) ≥ v_p(den n)` for every prime `p`,
so `den n ∣ num n`.
-/

open OeisA129365

namespace OpenProofs.OeisA129365

def o129365_num (n : ℕ) : ℕ :=
  (Finset.Icc 1 n).prod fun j => (Finset.Icc 1 n).prod fun k => Nat.gcd j k

def o129365_den (n : ℕ) : ℕ :=
  (Finset.Icc 1 n).prod fun k => (n / k).factorial ^ k

lemma o129365_num_pos (n : ℕ) : 0 < o129365_num n := by
  unfold o129365_num
  refine Finset.prod_pos fun j hj => Finset.prod_pos fun k hk => ?_
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  exact Nat.gcd_pos_of_pos_left k (by omega)

lemma o129365_den_pos (n : ℕ) : 0 < o129365_den n := by
  unfold o129365_den
  refine Finset.prod_pos fun k _ => pow_pos (Nat.factorial_pos _) k

private lemma o129365_card_multiples (n q : ℕ) (hq : 0 < q) :
    ((Finset.Icc 1 n).filter (fun m => q ∣ m)).card = n / q := by
  have hbij : ((Finset.Icc 1 n).filter (fun m => q ∣ m)).card = (Finset.Icc 1 (n / q)).card := by
    refine Finset.card_bij (fun m _ => m / q) ?_ ?_ ?_
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_Icc] at hm ⊢
      obtain ⟨⟨hm1, hmn⟩, hdvd⟩ := hm
      have hqm : q ≤ m := Nat.le_of_dvd (by omega) hdvd
      exact ⟨Nat.div_pos hqm hq, Nat.div_le_div_right hmn⟩
    · intro m₁ hm₁ m₂ hm₂ heq
      simp only [Finset.mem_filter] at hm₁ hm₂
      have h1 := Nat.mul_div_cancel' hm₁.2
      have h2 := Nat.mul_div_cancel' hm₂.2
      rw [← h1, ← h2, heq]
    · intro t ht
      simp only [Finset.mem_Icc] at ht
      refine ⟨q * t, ?_, Nat.mul_div_cancel_left t hq⟩
      simp only [Finset.mem_filter, Finset.mem_Icc]
      have hqt : q * t ≤ n := le_trans (Nat.mul_le_mul_left q ht.2) (Nat.mul_div_le n q)
      exact ⟨⟨by nlinarith, hqt⟩, dvd_mul_right q t⟩
  rw [hbij]
  simp

private lemma o129365_factorization_eq_sum_ite (m p B : ℕ) (hm : 0 < m) (hp : p.Prime)
    (hB : m < p ^ B) :
    m.factorization p = ∑ r ∈ Finset.Ico 1 B, if p ^ r ∣ m then 1 else 0 := by
  set e := m.factorization p
  have heB : e < B := by
    have hpe : p ^ e ≤ m := Nat.le_of_dvd hm (Nat.ordProj_dvd m p)
    by_contra hge
    have : p ^ B ≤ p ^ e := Nat.pow_le_pow_right hp.pos (Nat.le_of_not_lt hge)
    omega
  rw [Finset.sum_ite, Finset.sum_const, smul_eq_mul, mul_one, Finset.sum_const_zero, add_zero]
  have hfilt : (Finset.Ico 1 B).filter (fun r => p ^ r ∣ m) = Finset.Ico 1 (e + 1) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_Ico]
    rw [hp.pow_dvd_iff_le_factorization hm.ne']
    omega
  rw [hfilt, Nat.card_Ico]
  omega

private lemma o129365_num_val (n p : ℕ) (hp : p.Prime) :
    (o129365_num n).factorization p = ∑ r ∈ Finset.Ico 1 (n + 1), (n / p ^ r) ^ 2 := by
  set B : ℕ := n + 1
  have hB : n < p ^ B := lt_of_lt_of_le
    (lt_trans (Nat.lt_succ_self n) Nat.lt_two_pow_self) (Nat.pow_le_pow_left hp.two_le B)
  have hnum_fac : (o129365_num n).factorization p =
      ∑ j ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 n, (Nat.gcd j k).factorization p := by
    unfold o129365_num
    rw [Nat.factorization_prod (fun j hj => by
      exact (Finset.prod_pos fun k _ =>
        Nat.gcd_pos_of_pos_left k (by have := (Finset.mem_Icc.mp hj).1; omega)).ne')]
    simp only [Finsupp.coe_finsetSum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Nat.factorization_prod (fun k _ =>
      (Nat.gcd_pos_of_pos_left k (by have := (Finset.mem_Icc.mp hj).1; omega)).ne')]
    simp only [Finsupp.coe_finsetSum, Finset.sum_apply]
  rw [hnum_fac]
  have hterm : ∀ j ∈ Finset.Icc 1 n, ∀ k ∈ Finset.Icc 1 n,
      (Nat.gcd j k).factorization p =
        ∑ r ∈ Finset.Ico 1 B, if p ^ r ∣ j ∧ p ^ r ∣ k then 1 else 0 := by
    intro j hj k hk
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hjn : j ≤ n := (Finset.mem_Icc.mp hj).2
    have hgpos : 0 < Nat.gcd j k := Nat.gcd_pos_of_pos_left k (by omega)
    have hgle : Nat.gcd j k ≤ j := Nat.gcd_le_left k (by omega)
    rw [o129365_factorization_eq_sum_ite _ p B hgpos hp (lt_of_le_of_lt (le_trans hgle hjn) hB)]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp [Nat.dvd_gcd_iff]
  calc ∑ j ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 n, (Nat.gcd j k).factorization p
      = ∑ j ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 n,
          ∑ r ∈ Finset.Ico 1 B, if p ^ r ∣ j ∧ p ^ r ∣ k then 1 else 0 :=
        Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun k hk => hterm j hj k hk
    _ = ∑ j ∈ Finset.Icc 1 n, ∑ r ∈ Finset.Ico 1 B,
          ∑ k ∈ Finset.Icc 1 n, if p ^ r ∣ j ∧ p ^ r ∣ k then 1 else 0 :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ r ∈ Finset.Ico 1 B, ∑ j ∈ Finset.Icc 1 n,
          ∑ k ∈ Finset.Icc 1 n, if p ^ r ∣ j ∧ p ^ r ∣ k then 1 else 0 := Finset.sum_comm
    _ = ∑ r ∈ Finset.Ico 1 B, (n / p ^ r) ^ 2 := by
        refine Finset.sum_congr rfl fun r _ => ?_
        have hqpos : 0 < p ^ r := pow_pos hp.pos r
        have hinner : ∀ j ∈ Finset.Icc 1 n,
            (∑ k ∈ Finset.Icc 1 n, if p ^ r ∣ j ∧ p ^ r ∣ k then 1 else 0) =
              if p ^ r ∣ j then n / p ^ r else 0 := by
          intro j _
          by_cases hj : p ^ r ∣ j
          · simp only [hj, true_and, ↓reduceIte, Finset.sum_ite, Finset.sum_const, smul_eq_mul,
              mul_one]
            exact o129365_card_multiples n (p ^ r) hqpos
          · simp [hj]
        rw [Finset.sum_congr rfl hinner, Finset.sum_ite, Finset.sum_const, smul_eq_mul,
          Finset.sum_const_zero, add_zero, o129365_card_multiples n (p ^ r) hqpos, sq]

private lemma o129365_den_val (n p : ℕ) (hp : p.Prime) :
    (o129365_den n).factorization p =
      ∑ r ∈ Finset.Ico 1 (n + 1), ∑ k ∈ Finset.Icc 1 n, k * ((n / p ^ r) / k) := by
  have : Fact p.Prime := ⟨hp⟩
  set B : ℕ := n + 1
  have hB : n < p ^ B := lt_of_lt_of_le
    (lt_trans (Nat.lt_succ_self n) Nat.lt_two_pow_self) (Nat.pow_le_pow_left hp.two_le B)
  unfold o129365_den
  rw [Nat.factorization_prod (fun k _ => (pow_pos (Nat.factorial_pos _) k).ne')]
  simp only [Finsupp.coe_finsetSum, Finset.sum_apply, Nat.factorization_pow, Finsupp.coe_smul,
    Pi.smul_apply, smul_eq_mul]
  have hterm : ∀ k ∈ Finset.Icc 1 n,
      k * (n / k).factorial.factorization p =
        ∑ r ∈ Finset.Ico 1 B, k * ((n / p ^ r) / k) := by
    intro k _
    have hfac : (n / k).factorial.factorization p = ∑ r ∈ Finset.Ico 1 B, (n / k) / p ^ r := by
      rw [Nat.factorization_def _ hp]
      refine padicValNat_factorial ?_
      rcases Nat.eq_zero_or_pos (n / k) with h0 | hpos
      · rw [h0]; simp [B]
      · exact (Nat.log_lt_iff_lt_pow hp.one_lt hpos.ne').mpr
          (lt_of_le_of_lt (Nat.div_le_self n k) hB)
    rw [hfac, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm k (p ^ r)]
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]

private lemma o129365_layer_eq (n M : ℕ) (hM : M ≤ n) :
    (∑ k ∈ Finset.Icc 1 n, k * (M / k)) + b M = M ^ 2 := by
  have hsub : Finset.Icc 1 M ⊆ Finset.Icc 1 n := Finset.Icc_subset_Icc_right hM
  have htrim : ∑ k ∈ Finset.Icc 1 n, k * (M / k) = ∑ k ∈ Finset.Icc 1 M, k * (M / k) := by
    symm
    refine Finset.sum_subset hsub ?_
    intro k hk hknot
    simp only [Finset.mem_Icc] at hk hknot
    have hlt : M < k := by omega
    rw [Nat.div_eq_of_lt hlt, mul_zero]
  rw [htrim]
  change (∑ k ∈ Finset.Icc 1 M, k * (M / k)) + (∑ k ∈ Finset.Icc 1 M, M % k) = M ^ 2
  rw [← Finset.sum_add_distrib]
  have hpt : ∀ k ∈ Finset.Icc 1 M, k * (M / k) + M % k = M := fun k _ => Nat.div_add_mod M k
  rw [Finset.sum_congr rfl hpt, Finset.sum_const, smul_eq_mul, Nat.card_Icc]
  have : M + 1 - 1 = M := by omega
  rw [this, sq]

lemma o129365_val_eq (n p : ℕ) (hp : p.Prime) :
    (o129365_num n).factorization p =
      (o129365_den n).factorization p + ∑ r ∈ Finset.Ico 1 (n + 1), b (n / p ^ r) := by
  rw [o129365_num_val n p hp, o129365_den_val n p hp, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  exact (o129365_layer_eq n (n / p ^ r) (Nat.div_le_self n _)).symm

theorem conjecture1 (n : ℕ) (hn : 0 < n) :
    ((Finset.Icc 1 n).prod fun k => (n / k).factorial ^ k) ∣
      ((Finset.Icc 1 n).prod fun j => (Finset.Icc 1 n).prod fun k => Nat.gcd j k) := by
  have _ := hn
  change o129365_den n ∣ o129365_num n
  rw [← Nat.factorization_le_iff_dvd (o129365_den_pos n).ne' (o129365_num_pos n).ne']
  intro p
  by_cases hp : p.Prime
  · rw [o129365_val_eq n p hp]
    omega
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

end OpenProofs.OeisA129365
