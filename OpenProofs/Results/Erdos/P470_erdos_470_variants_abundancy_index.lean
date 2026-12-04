import FormalConjectures.ErdosProblems.«470»

/-!
# `Erdos470.erdos_470.variants.abundancy_index`

Upstream: `Erdos470.erdos_470.variants.abundancy_index` (category research solved), `FormalConjectures/ErdosProblems/470.lean` line 130.
Proof idea: Write a weird number `n = 2 ^ k * m` with `m` odd. Since a multiple of a pseudoperfect
number is pseudoperfect, `m` cannot be pseudoperfect (hence not perfect, and by the no-odd-weird
hypothesis also not abundant). Thus `σ(m) < 2 * m`, while `σ(2 ^ k) = 2 ^ (k + 1) - 1 < 2 * 2 ^ k`.
By multiplicativity of `σ` on coprime `2 ^ k` and `m`, `σ(n) = σ(2 ^ k) * σ(m) < 4 * n`, giving
`AbundancyIndex n < 4`.
-/

open Erdos470

namespace OpenProofs.Erdos470

private lemma p470_sum_divisors_two_pow :
    ∀ k : ℕ, ∑ d ∈ (2 ^ k).divisors, d < 2 * 2 ^ k := by
  intro k
  have hdiv : (2 ^ k).divisors = (Finset.range (k + 1)).map ⟨fun j => 2 ^ j,
      fun a b h => Nat.pow_right_injective (by norm_num : 2 ≤ 2) h⟩ := by
    ext d
    simp only [Nat.mem_divisors, Finset.mem_map, Finset.mem_range]
    constructor
    · rintro ⟨hd, -⟩
      obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
      exact ⟨j, Nat.lt_succ_of_le hj, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨Nat.pow_dvd_pow 2 (Nat.lt_succ_iff.mp hj), by positivity⟩
  rw [hdiv, Finset.sum_map]
  change ∑ j ∈ Finset.range (k + 1), 2 ^ j < 2 * 2 ^ k
  have hsum : ∀ n : ℕ, ∑ j ∈ Finset.range (n + 1), 2 ^ j + 1 = 2 * 2 ^ n := by
    intro n
    induction n with
    | zero => norm_num
    | succ r ih =>
      rw [Finset.sum_range_succ, pow_succ]
      omega
  have := hsum k
  omega

private lemma p470_pseudoperfect_mul_left {a m : ℕ} (ha : 0 < a) (hm : m.Pseudoperfect) :
    (a * m).Pseudoperfect := by
  obtain ⟨hm_pos, s, hs, hsum⟩ := hm
  refine ⟨Nat.mul_pos ha hm_pos, s.image (fun d => a * d), ?_, ?_⟩
  · intro x hx
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp (hs hd)
    exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_left a hdvd, Nat.mul_lt_mul_of_pos_left hlt ha⟩
  · rw [Finset.sum_image (fun x _ y _ hxy => mul_left_cancel₀ ha.ne' hxy), ← Finset.mul_sum, hsum]

private lemma p470_sum_divisors_mul_of_coprime {a b : ℕ} (hcop : a.Coprime b) :
    ∑ d ∈ (a * b).divisors, d = (∑ d ∈ a.divisors, d) * (∑ d ∈ b.divisors, d) := by
  have hmult := ArithmeticFunction.isMultiplicative_sigma (k := 1)
  have h := hmult.map_mul_of_coprime hcop
  simpa [ArithmeticFunction.sigma_apply] using h

theorem erdos_470.variants.abundancy_index :
    (∀ n : ℕ, n.Weird → ¬Odd n) → ∀ n, n.Weird → AbundancyIndex n < 4 := by
  intro hno_odd n hn
  have hn_pos : 0 < n := hn.pos
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let k : ℕ := padicValNat 2 n
  have h2k_dvd : 2 ^ k ∣ n := pow_padicValNat_dvd
  let m : ℕ := n / 2 ^ k
  have hnm : 2 ^ k * m = n := Nat.mul_div_cancel' h2k_dvd
  have hm_pos : 0 < m :=
    Nat.pos_of_ne_zero fun hm0 => by rw [hm0, mul_zero] at hnm; omega
  have h2_ndvd_m : ¬ 2 ∣ m := by
    intro h2m
    have hpow_dvd : 2 ^ (k + 1) ∣ n := by
      rw [← hnm, pow_succ]
      exact mul_dvd_mul_left (2 ^ k) h2m
    have hle : k + 1 ≤ padicValNat 2 n := (padicValNat_dvd_iff_le hn_pos.ne').mp hpow_dvd
    omega
  have hm_odd : Odd m := Nat.odd_iff.mpr (by omega)
  have hcop : (2 ^ k).Coprime m :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr h2_ndvd_m).pow_left k
  have hm_not_pp : ¬ m.Pseudoperfect := fun hpp =>
    hn.2 (hnm ▸ p470_pseudoperfect_mul_left (pow_pos (by norm_num) k) hpp)
  have hm_not_ab : ¬ m.Abundant := fun hab =>
    hno_odd m ⟨hab, hm_not_pp⟩ hm_odd
  have hm_sum_ne : ∑ d ∈ m.properDivisors, d ≠ m := fun heq =>
    hm_not_pp ⟨hm_pos, m.properDivisors, Finset.Subset.refl _, heq⟩
  have hm_sum_lt : ∑ d ∈ m.properDivisors, d < m := by
    have hle : ¬ m < ∑ d ∈ m.properDivisors, d := hm_not_ab
    omega
  have hm_div_lt : ∑ d ∈ m.divisors, d < 2 * m := by
    have hsplit : ∑ d ∈ m.divisors, d = (∑ d ∈ m.properDivisors, d) + m :=
      Nat.sum_divisors_eq_sum_properDivisors_add_self
    omega
  have h2k_div_lt : ∑ d ∈ (2 ^ k).divisors, d < 2 * 2 ^ k := p470_sum_divisors_two_pow k
  have hprod_lt : ∑ d ∈ n.divisors, d < 4 * n := by
    rw [← hnm, p470_sum_divisors_mul_of_coprime hcop]
    have h1 := Nat.mul_lt_mul_of_lt_of_lt h2k_div_lt hm_div_lt
    linarith
  change ((∑ d ∈ n.divisors, d : ℕ) : ℚ) / (n : ℚ) < 4
  have hn_qpos : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr hn_pos
  rw [div_lt_iff₀ hn_qpos]
  exact_mod_cast hprod_lt

end OpenProofs.Erdos470
