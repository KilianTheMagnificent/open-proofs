import FormalConjectures.ErdosProblems.«1113»

/-!
# `Erdos1113.erdos_1113.variants.infinitely_many_sierpinski`

Upstream: `Erdos1113.erdos_1113.variants.infinitely_many_sierpinski` (category research solved), `FormalConjectures/ErdosProblems/1113.lean` line 68.
Proof idea: Using Selfridge's covering system `{3, 5, 7, 13, 19, 37, 73}` with modulus
`M = 2 * 3 * 5 * 7 * 13 * 19 * 37 * 73 = 140100870`, every integer `k = 78557 + t * M` (`t : ℕ`)
is odd and satisfies `k * 2 ^ n + 1 > 73` for all `n`. The 7 congruence classes `n % 2 = 0`,
`n % 4 = 1`, `n % 3 = 1`, `n % 12 = 11`, `n % 18 = 15`, `n % 36 = 27`, `n % 9 = 3` cover all
`n : ℕ`, and in each class the corresponding prime `p ∈ {3, 5, 7, 13, 19, 37, 73}` divides
`k * 2 ^ n + 1`, so `k * 2 ^ n + 1` is composite. Since `t ↦ 78557 + t * M` is injective, there
are infinitely many Sierpiński numbers.
-/

open Erdos1113

namespace OpenProofs.Erdos1113

private lemma dvd_sierpinski_class {p d r : ℕ}
    (hpM : p ∣ 140100870) (hpow : 2 ^ d ≡ 1 [MOD p])
    (hbase : 78557 * 2 ^ r + 1 ≡ 0 [MOD p]) (t n : ℕ) (hn : n % d = r) :
    p ∣ (78557 + t * 140100870) * 2 ^ n + 1 := by
  have hk : 78557 + t * 140100870 ≡ 78557 [MOD p] := by
    have h0 : t * 140100870 ≡ 0 [MOD p] :=
      Nat.modEq_zero_iff_dvd.2 (dvd_mul_of_dvd_right hpM t)
    simpa using h0.add_left 78557
  have h2n : 2 ^ n ≡ 2 ^ r [MOD p] := by
    have hdecomp : n = d * (n / d) + r := by rw [← hn]; exact (Nat.div_add_mod n d).symm
    rw [hdecomp, pow_add, pow_mul]
    have h1 : (2 ^ d) ^ (n / d) ≡ 1 [MOD p] := by
      simpa using hpow.pow (n / d)
    simpa using h1.mul_right (2 ^ r)
  have hcomb : (78557 + t * 140100870) * 2 ^ n + 1 ≡ 0 [MOD p] :=
    ((hk.mul h2n).add_right 1).trans hbase
  exact Nat.modEq_zero_iff_dvd.1 hcomb

private lemma not_prime_of_small_dvd {p m : ℕ} (hp1 : 1 < p) (hpm : p < m) (hdvd : p ∣ m) :
    ¬ m.Prime := by
  intro hm
  rcases hm.eq_one_or_self_of_dvd p hdvd with rfl | rfl <;> omega

theorem erdos_1113.variants.infinitely_many_sierpinski :
    Set.Infinite {k : ℕ | k.IsSierpinskiNumber} := by
  refine Set.infinite_of_injective_forall_mem
    (f := fun t : ℕ => 78557 + t * 140100870)
    (fun a b h => by dsimp only at h; omega) ?_
  intro t
  change ¬ 2 ∣ (78557 + t * 140100870) ∧
    ∀ n : ℕ, 1 < (78557 + t * 140100870) * 2 ^ n + 1 ∧
      ¬ ((78557 + t * 140100870) * 2 ^ n + 1).Prime
  refine ⟨by omega, fun n => ?_⟩
  have h2pos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hgt73 : 73 < (78557 + t * 140100870) * 2 ^ n + 1 := by nlinarith
  refine ⟨by omega, ?_⟩
  have hcov : n % 2 = 0 ∨ n % 4 = 1 ∨ n % 3 = 1 ∨ n % 12 = 11 ∨
      n % 18 = 15 ∨ n % 36 = 27 ∨ n % 9 = 3 := by omega
  rcases hcov with h | h | h | h | h | h | h
  · exact not_prime_of_small_dvd (p := 3) (by omega) (by omega)
      (dvd_sierpinski_class (d := 2) (r := 0) (by norm_num) (by decide) (by decide) t n h)
  · exact not_prime_of_small_dvd (p := 5) (by omega) (by omega)
      (dvd_sierpinski_class (d := 4) (r := 1) (by norm_num) (by decide) (by decide) t n h)
  · exact not_prime_of_small_dvd (p := 7) (by omega) (by omega)
      (dvd_sierpinski_class (d := 3) (r := 1) (by norm_num) (by decide) (by decide) t n h)
  · exact not_prime_of_small_dvd (p := 13) (by omega) (by omega)
      (dvd_sierpinski_class (d := 12) (r := 11) (by norm_num) (by decide) (by decide) t n h)
  · exact not_prime_of_small_dvd (p := 19) (by omega) (by omega)
      (dvd_sierpinski_class (d := 18) (r := 15) (by norm_num) (by decide) (by decide) t n h)
  · exact not_prime_of_small_dvd (p := 37) (by omega) (by omega)
      (dvd_sierpinski_class (d := 36) (r := 27) (by norm_num) (by decide) (by decide) t n h)
  · exact not_prime_of_small_dvd (p := 73) (by omega) (by omega)
      (dvd_sierpinski_class (d := 9) (r := 3) (by norm_num) (by decide) (by decide) t n h)

end OpenProofs.Erdos1113
