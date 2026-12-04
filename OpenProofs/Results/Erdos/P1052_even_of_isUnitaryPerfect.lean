import FormalConjectures.ErdosProblems.«1052»

/-!
# `Erdos1052.even_of_isUnitaryPerfect`

Upstream: `Erdos1052.even_of_isUnitaryPerfect` (category research solved), `FormalConjectures/ErdosProblems/1052.lean` line 52.
Proof idea: let `U(n)` be the set of all unitary divisors of `n` (including `n`), so that
`∑ U(n) = ∑ properUnitaryDivisors n + n`. For coprime `A, B` the map `(a, b) ↦ a * b` is a
bijection `U(A) × U(B) → U(A * B)` (inverse `d ↦ (gcd d A, gcd d B)`), so the sum is
multiplicative, and `U(p ^ k) = {1, p ^ k}`. For odd `n > 1`, splitting off the full power `A` of
the least prime factor gives `∑ U(n) = (1 + A) * ∑ U(B)` with `1 + A` even. If `n` is odd and
unitary perfect then `n ≠ 1` and `∑ U(n) = 2 * n`; if `B = 1` this reads `1 + n = 2 * n`, which is
impossible, and if `B > 1` then splitting `B` once more shows `4 ∣ 2 * n`, contradicting `n` odd.
-/

open Erdos1052

namespace OpenProofs.Erdos1052

/-- All unitary divisors of `n`, including `n` itself. -/
def unitDivsE1052 (n : ℕ) : Finset ℕ := {d ∈ n.divisors | d.Coprime (n / d)}

theorem mem_unitDivsE1052 {n d : ℕ} :
    d ∈ unitDivsE1052 n ↔ (d ∣ n ∧ n ≠ 0) ∧ d.Coprime (n / d) := by
  simp [unitDivsE1052, Nat.mem_divisors]

theorem gcdSplitE1052 {A B d : ℕ} (hAB : A.Coprime B) (hd : d ∣ A * B) :
    Nat.gcd d A * Nat.gcd d B = d := by
  rw [← Nat.Coprime.gcd_mul d hAB]
  exact Nat.gcd_eq_left hd

theorem unitDivsE1052_sum_mul {A B : ℕ} (hAB : A.Coprime B) :
    ∑ d ∈ unitDivsE1052 (A * B), d =
      (∑ a ∈ unitDivsE1052 A, a) * (∑ b ∈ unitDivsE1052 B, b) := by
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  apply Finset.sum_nbij' (fun x => x.1 * x.2) (fun d => (Nat.gcd d A, Nat.gcd d B))
  · rintro ⟨a, b⟩ h
    simp only [Finset.mem_product, mem_unitDivsE1052] at h ⊢
    obtain ⟨⟨⟨ha, hA⟩, hca⟩, ⟨⟨hb, hB⟩, hcb⟩⟩ := h
    refine ⟨⟨Nat.mul_dvd_mul ha hb, Nat.mul_ne_zero hA hB⟩, ?_⟩
    rw [← Nat.div_mul_div_comm ha hb]
    have haB : a.Coprime (B / b) :=
      Nat.Coprime.coprime_dvd_right (Nat.div_dvd_of_dvd hb)
        (Nat.Coprime.coprime_dvd_left ha hAB)
    have hbA : b.Coprime (A / a) :=
      Nat.Coprime.coprime_dvd_right (Nat.div_dvd_of_dvd ha)
        (Nat.Coprime.coprime_dvd_left hb hAB.symm)
    exact Nat.Coprime.mul_left (Nat.Coprime.mul_right hca haB) (Nat.Coprime.mul_right hbA hcb)
  · intro d hd
    simp only [Finset.mem_product, mem_unitDivsE1052] at hd ⊢
    obtain ⟨⟨hd, hAB0⟩, hcd⟩ := hd
    have hA0 : A ≠ 0 := left_ne_zero_of_mul hAB0
    have hB0 : B ≠ 0 := right_ne_zero_of_mul hAB0
    have hsplit := gcdSplitE1052 hAB hd
    have hq : A * B / d = (A / Nat.gcd d A) * (B / Nat.gcd d B) := by
      conv_lhs => rw [← hsplit]
      exact (Nat.div_mul_div_comm (Nat.gcd_dvd_right d A) (Nat.gcd_dvd_right d B)).symm
    rw [hq] at hcd
    refine ⟨⟨⟨Nat.gcd_dvd_right d A, hA0⟩, ?_⟩, ⟨⟨Nat.gcd_dvd_right d B, hB0⟩, ?_⟩⟩
    · exact Nat.Coprime.coprime_dvd_right (Dvd.intro _ rfl)
        (Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_left d A) hcd)
    · exact Nat.Coprime.coprime_dvd_right (Dvd.intro_left _ rfl)
        (Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_left d B) hcd)
  · rintro ⟨a, b⟩ h
    simp only [Finset.mem_product, mem_unitDivsE1052] at h
    obtain ⟨⟨⟨ha, hA⟩, hca⟩, ⟨⟨hb, hB⟩, hcb⟩⟩ := h
    have hbA : b.Coprime A := Nat.Coprime.coprime_dvd_left hb hAB.symm
    have haB : a.Coprime B := Nat.Coprime.coprime_dvd_left ha hAB
    simp only [Prod.mk.injEq]
    constructor
    · rw [Nat.Coprime.gcd_mul_right_cancel a hbA]
      exact Nat.gcd_eq_left ha
    · rw [Nat.Coprime.gcd_mul_left_cancel b haB]
      exact Nat.gcd_eq_left hb
  · intro d hd
    simp only [mem_unitDivsE1052] at hd
    exact gcdSplitE1052 hAB hd.1.1
  · intro x _
    rfl

theorem unitDivsE1052_primePow {p k : ℕ} (hp : p.Prime) :
    unitDivsE1052 (p ^ k) = {1, p ^ k} := by
  ext d
  simp only [mem_unitDivsE1052, Finset.mem_insert, Finset.mem_singleton]
  have hpk0 : p ^ k ≠ 0 := pow_ne_zero _ hp.ne_zero
  constructor
  · rintro ⟨⟨hd, -⟩, hc⟩
    obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow hp).1 hd
    rw [Nat.pow_div hi hp.pos] at hc
    by_cases hi0 : i = 0
    · left; simp [hi0]
    by_cases hik : i = k
    · right; rw [hik]
    exfalso
    have h := Nat.dvd_gcd (dvd_pow_self p hi0) (dvd_pow_self p (show k - i ≠ 0 by omega))
    rw [hc.gcd_eq_one] at h
    exact hp.not_dvd_one h
  · rintro (rfl | rfl)
    · exact ⟨⟨one_dvd _, hpk0⟩, Nat.coprime_one_left _⟩
    · refine ⟨⟨dvd_rfl, hpk0⟩, ?_⟩
      rw [Nat.div_self (Nat.pos_of_ne_zero hpk0)]
      exact Nat.coprime_one_right _

theorem unitDivsE1052_primePow_sum {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) :
    ∑ d ∈ unitDivsE1052 (p ^ k), d = 1 + p ^ k := by
  rw [unitDivsE1052_primePow hp, Finset.sum_pair]
  exact (Nat.one_lt_pow hk hp.one_lt).ne

theorem unitDivsE1052_eq_insert {n : ℕ} (hn : 0 < n) :
    unitDivsE1052 n = insert n (properUnitaryDivisors n) := by
  ext d
  simp only [mem_unitDivsE1052, Finset.mem_insert, properUnitaryDivisors, Finset.mem_filter,
    Finset.mem_Ico]
  constructor
  · rintro ⟨⟨hd, -⟩, hc⟩
    rcases (Nat.le_of_dvd hn hd).lt_or_eq with h | h
    · right; exact ⟨⟨Nat.pos_of_dvd_of_pos hd hn, h⟩, hd, hc⟩
    · left; exact h
  · rintro (rfl | ⟨-, hd, hc⟩)
    · refine ⟨⟨dvd_rfl, hn.ne'⟩, ?_⟩
      rw [Nat.div_self hn]; exact Nat.coprime_one_right _
    · exact ⟨⟨hd, hn.ne'⟩, hc⟩

theorem unitDivsE1052_sum_eq {n : ℕ} (hn : 0 < n) :
    ∑ d ∈ unitDivsE1052 n, d = ∑ d ∈ properUnitaryDivisors n, d + n := by
  rw [unitDivsE1052_eq_insert hn, Finset.sum_insert, add_comm]
  simp [properUnitaryDivisors]

theorem decompE1052 {n : ℕ} (hodd : Odd n) (h1 : 1 < n) :
    ∃ A B, 1 < A ∧ Odd A ∧ n = A * B ∧
      ∑ d ∈ unitDivsE1052 n, d = (1 + A) * ∑ d ∈ unitDivsE1052 B, d := by
  set p := n.minFac with hpdef
  have hp : p.Prime := Nat.minFac_prime h1.ne'
  have hn0 : n ≠ 0 := by omega
  have hk : n.factorization p ≠ 0 :=
    (hp.factorization_pos_of_dvd hn0 (Nat.minFac_dvd n)).ne'
  have hnAB : p ^ n.factorization p * (n / p ^ n.factorization p) = n :=
    Nat.ordProj_mul_ordCompl_eq_self n p
  have hcop : (p ^ n.factorization p).Coprime (n / p ^ n.factorization p) :=
    (Nat.coprime_ordCompl hp hn0).pow_left _
  refine ⟨p ^ n.factorization p, n / p ^ n.factorization p, Nat.one_lt_pow hk hp.one_lt, ?_,
    hnAB.symm, ?_⟩
  · exact Odd.of_dvd_nat hodd (Dvd.intro _ hnAB)
  · conv_lhs => rw [← hnAB]
    rw [unitDivsE1052_sum_mul hcop, unitDivsE1052_primePow_sum hp hk]

theorem even_of_isUnitaryPerfect (n : ℕ) (hn : IsUnitaryPerfect n) : Even n := by
  obtain ⟨hsum, hpos⟩ := hn
  by_contra hev
  have hodd : Odd n := Nat.not_even_iff_odd.1 hev
  have htot : ∑ d ∈ unitDivsE1052 n, d = 2 * n := by
    rw [unitDivsE1052_sum_eq hpos, hsum]; ring
  have h1 : 1 < n := by
    by_contra h
    have : n = 1 := by omega
    subst this
    simp [properUnitaryDivisors] at hsum
  obtain ⟨A, B, hA1, hAodd, hnAB, hs⟩ := decompE1052 hodd h1
  rw [htot] at hs
  have hB0 : B ≠ 0 := by
    rintro rfl
    simp at hnAB
    omega
  rcases (Nat.one_le_iff_ne_zero.2 hB0).lt_or_eq with hB1 | hB1
  · have hBodd : Odd B := Odd.of_dvd_nat hodd (Dvd.intro_left _ hnAB.symm)
    obtain ⟨A', B', -, hAodd', -, hs'⟩ := decompE1052 hBodd hB1
    rw [hs'] at hs
    obtain ⟨a, ha⟩ := hAodd
    obtain ⟨a', ha'⟩ := hAodd'
    obtain ⟨m, hm⟩ := hodd
    subst ha ha' hm
    have h4 : 4 * ((a + 1) * ((a' + 1) * ∑ d ∈ unitDivsE1052 B', d)) = 2 * (2 * m + 1) := by
      rw [hs]; ring
    generalize (a + 1) * ((a' + 1) * ∑ d ∈ unitDivsE1052 B', d) = X at h4
    omega
  · subst hB1
    have h1s : ∑ d ∈ unitDivsE1052 1, d = 1 := by
      simp [unitDivsE1052, Finset.filter_singleton]
    rw [h1s] at hs
    omega

end OpenProofs.Erdos1052
