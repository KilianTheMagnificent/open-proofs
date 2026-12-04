import FormalConjectures.OEIS.«63880»

/-!
# `OeisA63880.exists_primitive_of_a`

Upstream: `OeisA63880.exists_primitive_of_a` (category research solved), `FormalConjectures/OEIS/63880.lean` line 233.
Proof idea: Strip off all primes dividing `n` to the first power using strong induction and the
upstream lemma `A_of_mul_prime`, writing `n = m * s` with `A m`, `m.Powerful`, `Squarefree s`, and
`m.Coprime s`. To show `m` is primitive, observe that `usigma` (like `σ 1`) is multiplicative on
coprime positive integers and satisfies `usigma (p ^ e) = 1 + p ^ e` for `e ≥ 1`. Consequently,
`f(n) := (σ 1 n : ℚ) / (usigma n : ℚ)` is multiplicative on coprime positive integers, satisfies
`f(1) = f(p) = 1`, and is strictly increasing on prime powers `p ^ e` for `e ≥ 1` (since
`σ(p ^ e) * (1 + p ^ (e + 1)) + p ^ (e + 1) + p ^ e = σ(p ^ (e + 1)) * (1 + p ^ e)`). By
`Nat.recOnPrimeCoprime`, every proper positive divisor `d` of a powerful number `m` satisfies
`f(d) < f(m) = 2`, so `¬ A d`, proving `IsPrimitiveTerm m`.
-/

open scoped ArithmeticFunction.sigma
open OeisA63880

namespace OpenProofs.OeisA63880

private lemma o63880_mem_unitaryDivisors {n d : ℕ} :
    d ∈ unitaryDivisors n ↔ d ∈ n.divisors ∧ d.Coprime (n / d) :=
  Finset.mem_filter

private lemma o63880_usigma_pos {n : ℕ} (hn : 0 < n) : 0 < usigma n := by
  have h1 : 1 ∈ unitaryDivisors n :=
    o63880_mem_unitaryDivisors.mpr ⟨Nat.mem_divisors.mpr ⟨one_dvd n, hn.ne'⟩, Nat.coprime_one_left _⟩
  exact Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) h1

private lemma o63880_sigma_pos {n : ℕ} (hn : 0 < n) : 0 < σ 1 n := by
  have h1 : 1 ∈ n.divisors := Nat.mem_divisors.mpr ⟨one_dvd n, hn.ne'⟩
  rw [ArithmeticFunction.sigma_one_apply]
  exact Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) h1

private lemma o63880_usigma_one : usigma 1 = 1 := by decide

private lemma o63880_unitaryDivisors_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hcop : a.Coprime b) :
    unitaryDivisors (a * b) =
      (unitaryDivisors a ×ˢ unitaryDivisors b).image (fun p => p.1 * p.2) := by
  ext d
  simp only [Finset.mem_image, Finset.mem_product, o63880_mem_unitaryDivisors]
  constructor
  · rintro ⟨hd_mem, hcd⟩
    have hd_dvd : d ∣ a * b := (Nat.mem_divisors.mp hd_mem).1
    obtain ⟨d₁, d₂, hd₁, hd₂, rfl⟩ := dvd_mul.mp hd_dvd
    obtain ⟨t₁, rfl⟩ := hd₁
    obtain ⟨t₂, rfl⟩ := hd₂
    have hd₁0 : 0 < d₁ := Nat.pos_of_mul_pos_right ha
    have hd₂0 : 0 < d₂ := Nat.pos_of_mul_pos_right hb
    have hdiv : d₁ * t₁ * (d₂ * t₂) / (d₁ * d₂) = t₁ * t₂ := by
      have : d₁ * t₁ * (d₂ * t₂) = (d₁ * d₂) * (t₁ * t₂) := by ring
      rw [this, Nat.mul_div_cancel_left _ (Nat.mul_pos hd₁0 hd₂0)]
    rw [hdiv] at hcd
    refine ⟨(d₁, d₂), ⟨⟨Nat.mem_divisors.mpr ⟨dvd_mul_right d₁ t₁, ha.ne'⟩, ?_⟩,
      ⟨Nat.mem_divisors.mpr ⟨dvd_mul_right d₂ t₂, hb.ne'⟩, ?_⟩⟩, rfl⟩
    · rw [Nat.mul_div_cancel_left _ hd₁0]
      exact (Nat.coprime_mul_iff_right.mp (Nat.coprime_mul_iff_left.mp hcd).1).1
    · rw [Nat.mul_div_cancel_left _ hd₂0]
      exact (Nat.coprime_mul_iff_right.mp (Nat.coprime_mul_iff_left.mp hcd).2).2
  · rintro ⟨⟨d₁, d₂⟩, ⟨⟨hd₁_mem, hc₁⟩, ⟨hd₂_mem, hc₂⟩⟩, rfl⟩
    obtain ⟨t₁, rfl⟩ := (Nat.mem_divisors.mp hd₁_mem).1
    obtain ⟨t₂, rfl⟩ := (Nat.mem_divisors.mp hd₂_mem).1
    have hd₁0 : 0 < d₁ := Nat.pos_of_mul_pos_right ha
    have hd₂0 : 0 < d₂ := Nat.pos_of_mul_pos_right hb
    rw [Nat.mul_div_cancel_left _ hd₁0] at hc₁
    rw [Nat.mul_div_cancel_left _ hd₂0] at hc₂
    refine ⟨Nat.mem_divisors.mpr ⟨mul_dvd_mul (dvd_mul_right d₁ t₁) (dvd_mul_right d₂ t₂),
      (Nat.mul_pos ha hb).ne'⟩, ?_⟩
    have hdiv : d₁ * t₁ * (d₂ * t₂) / (d₁ * d₂) = t₁ * t₂ := by
      have : d₁ * t₁ * (d₂ * t₂) = (d₁ * d₂) * (t₁ * t₂) := by ring
      rw [this, Nat.mul_div_cancel_left _ (Nat.mul_pos hd₁0 hd₂0)]
    rw [hdiv]
    have hd₁t₂ : d₁.Coprime t₂ :=
      (Nat.coprime_mul_iff_right.mp (Nat.coprime_mul_iff_left.mp hcop).1).2
    have hd₂t₁ : d₂.Coprime t₁ :=
      ((Nat.coprime_mul_iff_right.mp (Nat.coprime_mul_iff_left.mp hcop).2).1).symm
    exact Nat.Coprime.mul_left (Nat.Coprime.mul_right hc₁ hd₁t₂) (Nat.Coprime.mul_right hd₂t₁ hc₂)

private lemma o63880_usigma_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hcop : a.Coprime b) :
    usigma (a * b) = usigma a * usigma b := by
  change ∑ d ∈ unitaryDivisors (a * b), d = (∑ x ∈ unitaryDivisors a, x) * ∑ y ∈ unitaryDivisors b, y
  rw [o63880_unitaryDivisors_mul ha hb hcop]
  have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 * p.2)
      (↑(unitaryDivisors a ×ˢ unitaryDivisors b) : Set (ℕ × ℕ)) := by
    rintro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ hmul
    dsimp only at hmul
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, o63880_mem_unitaryDivisors] at h₁ h₂
    have hx₁ : x₁ ∣ a := (Nat.mem_divisors.mp h₁.1.1).1
    have hy₁ : y₁ ∣ b := (Nat.mem_divisors.mp h₁.2.1).1
    have hx₂ : x₂ ∣ a := (Nat.mem_divisors.mp h₂.1.1).1
    have hy₂ : y₂ ∣ b := (Nat.mem_divisors.mp h₂.2.1).1
    have hc12 : x₁.Coprime y₂ := hcop.coprime_dvd_left hx₁ |>.coprime_dvd_right hy₂
    have hc21 : x₂.Coprime y₁ := hcop.coprime_dvd_left hx₂ |>.coprime_dvd_right hy₁
    have hdx1 : x₁ ∣ x₂ := hc12.dvd_of_dvd_mul_right (hmul ▸ dvd_mul_right x₁ y₁)
    have hdx2 : x₂ ∣ x₁ := hc21.dvd_of_dvd_mul_right (hmul.symm ▸ dvd_mul_right x₂ y₂)
    have hx : x₁ = x₂ := Nat.dvd_antisymm hdx1 hdx2
    have hx0 : 0 < x₁ := Nat.pos_of_dvd_of_pos hx₁ ha
    have hy : y₁ = y₂ := Nat.eq_of_mul_eq_mul_left hx0 (by rwa [← hx] at hmul)
    exact Prod.ext hx hy
  rw [Finset.sum_image hinj, Finset.sum_product, Finset.sum_mul_sum]

private lemma o63880_usigma_prime_pow {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    usigma (p ^ e) = 1 + p ^ e := by
  have hpe_pos : 0 < p ^ e := pow_pos hp.pos e
  have hset : unitaryDivisors (p ^ e) = {1, p ^ e} := by
    ext d
    simp only [o63880_mem_unitaryDivisors, Finset.mem_insert, Finset.mem_singleton,
      Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hdvd, _⟩, hcop⟩
      obtain ⟨k, hke, rfl⟩ := (Nat.dvd_prime_pow hp).mp hdvd
      have hdiv : p ^ e / p ^ k = p ^ (e - k) := by
        rw [← Nat.pow_div hke hp.pos]
      rw [hdiv] at hcop
      by_cases hk0 : k = 0
      · left; simp [hk0]
      · by_cases hkeq : k = e
        · right; simp [hkeq]
        · exfalso
          have h1 : p ∣ p ^ k := dvd_pow_self p hk0
          have h2 : p ∣ p ^ (e - k) := dvd_pow_self p (by omega)
          have h3 : p ∣ Nat.gcd (p ^ k) (p ^ (e - k)) := Nat.dvd_gcd h1 h2
          rw [hcop.gcd_eq_one] at h3
          exact hp.not_dvd_one h3
    · rintro (rfl | rfl)
      · exact ⟨⟨one_dvd _, hpe_pos.ne'⟩, Nat.coprime_one_left _⟩
      · rw [Nat.div_self hpe_pos]
        exact ⟨⟨dvd_rfl, hpe_pos.ne'⟩, Nat.coprime_one_right _⟩
  change ∑ d ∈ unitaryDivisors (p ^ e), d = 1 + p ^ e
  have hne : (1 : ℕ) ≠ p ^ e := by
    have hge : 2 ≤ p ^ e := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
    omega
  rw [hset, Finset.sum_pair (by simpa using hne)]

private noncomputable def o63880_ratio (n : ℕ) : ℚ := (σ 1 n : ℚ) / (usigma n : ℚ)

private lemma o63880_ratio_pos {n : ℕ} (hn : 0 < n) : 0 < o63880_ratio n :=
  div_pos (by exact_mod_cast o63880_sigma_pos hn) (by exact_mod_cast o63880_usigma_pos hn)

private lemma o63880_ratio_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hcop : a.Coprime b) :
    o63880_ratio (a * b) = o63880_ratio a * o63880_ratio b := by
  dsimp only [o63880_ratio]
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop, o63880_usigma_mul ha hb hcop]
  push_cast
  ring

private lemma o63880_geom_nat (p e : ℕ) (hp : 1 ≤ p) :
    (p - 1) * (∑ k ∈ Finset.range (e + 1), p ^ k) + 1 = p ^ (e + 1) := by
  induction e with
  | zero =>
    rw [Finset.sum_range_one, pow_zero, mul_one, pow_one]
    omega
  | succ e ih =>
    rw [Finset.sum_range_succ, mul_add]
    have hmul : (p - 1) * p ^ (e + 1) + p ^ (e + 1) = p ^ (e + 1 + 1) := by
      have h1 : (p - 1) * p ^ (e + 1) + 1 * p ^ (e + 1) = p * p ^ (e + 1) := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hp]
      rw [one_mul, ← pow_succ'] at h1
      exact h1
    omega

private lemma o63880_ratio_prime_pow_step {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    o63880_ratio (p ^ e) < o63880_ratio (p ^ (e + 1)) := by
  dsimp only [o63880_ratio]
  rw [o63880_usigma_prime_pow hp he, o63880_usigma_prime_pow hp (by omega)]
  have h1 : (0 : ℚ) < ((1 + p ^ e : ℕ) : ℚ) := by positivity
  have h2 : (0 : ℚ) < ((1 + p ^ (e + 1) : ℕ) : ℚ) := by positivity
  rw [div_lt_div_iff₀ h1 h2]
  suffices hnat : σ 1 (p ^ e) * (1 + p ^ (e + 1)) < σ 1 (p ^ (e + 1)) * (1 + p ^ e) by
    exact_mod_cast hnat
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp,
    ArithmeticFunction.sigma_one_apply_prime_pow hp]
  set S := ∑ k ∈ Finset.range (e + 1), p ^ k
  have hS1 : ∑ k ∈ Finset.range (e + 2), p ^ k = S + p ^ (e + 1) := Finset.sum_range_succ _ _
  rw [hS1]
  have hgeom := o63880_geom_nat p e (le_of_lt hp.one_lt)
  have hpm1 : 1 ≤ p - 1 := by have := hp.two_le; omega
  have hmul_pe : S * p ^ (e + 1) + p ^ e = S * p ^ e + p ^ (2 * e + 1) := by
    have hsp : S * p ^ (e + 1) = S * p ^ e + (p - 1) * S * p ^ e := by
      have hp1 : p = 1 + (p - 1) := by have := hp.two_le; omega
      calc S * p ^ (e + 1) = S * (p * p ^ e) := by rw [pow_succ']
        _ = S * ((1 + (p - 1)) * p ^ e) := by rw [← hp1]
        _ = S * p ^ e + (p - 1) * S * p ^ e := by ring
    have h2e : p ^ (e + 1) * p ^ e = p ^ (2 * e + 1) := by
      rw [← pow_add]; congr 1; omega
    calc S * p ^ (e + 1) + p ^ e
        = S * p ^ e + ((p - 1) * S + 1) * p ^ e := by rw [hsp]; ring
      _ = S * p ^ e + p ^ (e + 1) * p ^ e := by rw [hgeom]
      _ = S * p ^ e + p ^ (2 * e + 1) := by rw [h2e]
  have hid : S * (1 + p ^ (e + 1)) + (p ^ (e + 1) + p ^ e) = (S + p ^ (e + 1)) * (1 + p ^ e) := by
    have h2e : p ^ (e + 1) * p ^ e = p ^ (2 * e + 1) := by
      rw [← pow_add]; congr 1; omega
    calc S * (1 + p ^ (e + 1)) + (p ^ (e + 1) + p ^ e)
        = S + (S * p ^ (e + 1) + p ^ e) + p ^ (e + 1) := by ring
      _ = S + (S * p ^ e + p ^ (2 * e + 1)) + p ^ (e + 1) := by rw [hmul_pe]
      _ = S + S * p ^ e + p ^ (e + 1) * p ^ e + p ^ (e + 1) := by rw [← h2e]; ring
      _ = (S + p ^ (e + 1)) * (1 + p ^ e) := by ring
  have hpos : 0 < p ^ (e + 1) + p ^ e := Nat.add_pos_left (pow_pos hp.pos _) _
  omega

private lemma o63880_ratio_prime_pow_one {p : ℕ} (hp : p.Prime) :
    o63880_ratio (p ^ 1) = o63880_ratio 1 := by
  dsimp only [o63880_ratio]
  rw [o63880_usigma_prime_pow hp le_rfl, o63880_usigma_one]
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
  have h1 : σ 1 1 = 1 := by decide
  rw [h1]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, zero_add]
  have hne : ((1 + p : ℕ) : ℚ) ≠ 0 := by positivity
  rw [div_self hne]
  norm_num

private lemma o63880_ratio_prime_pow_le {p k e : ℕ} (hp : p.Prime) (hke : k ≤ e) :
    o63880_ratio (p ^ k) ≤ o63880_ratio (p ^ e) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hke
  induction d with
  | zero => simp
  | succ d ih =>
    calc o63880_ratio (p ^ k) ≤ o63880_ratio (p ^ (k + d)) := ih (by omega)
      _ ≤ o63880_ratio (p ^ (k + d + 1)) := by
        by_cases h0 : k + d = 0
        · rw [h0, zero_add, pow_zero, o63880_ratio_prime_pow_one hp]
        · exact le_of_lt (o63880_ratio_prime_pow_step hp (by omega))

private lemma o63880_ratio_prime_pow_lt {p k e : ℕ} (hp : p.Prime) (hke : k < e) (he2 : 2 ≤ e) :
    o63880_ratio (p ^ k) < o63880_ratio (p ^ e) := by
  calc o63880_ratio (p ^ k) ≤ o63880_ratio (p ^ (e - 1)) :=
        o63880_ratio_prime_pow_le hp (by omega)
    _ < o63880_ratio (p ^ ((e - 1) + 1)) := o63880_ratio_prime_pow_step hp (by omega)
    _ = o63880_ratio (p ^ e) := by rw [Nat.sub_add_cancel (by omega)]

private lemma o63880_ratio_dvd_le_and_lt (m : ℕ) :
    0 < m →
      (∀ d, 0 < d → d ∣ m → o63880_ratio d ≤ o63880_ratio m) ∧
      (m.Powerful → ∀ d, 0 < d → d ∣ m → d < m → o63880_ratio d < o63880_ratio m) := by
  induction m using Nat.recOnPrimeCoprime with
  | zero => intro h0; omega
  | prime_pow p e hp =>
    intro hpos
    constructor
    · intro d _ hdvd
      obtain ⟨k, hke, rfl⟩ := (Nat.dvd_prime_pow hp).mp hdvd
      exact o63880_ratio_prime_pow_le hp hke
    · intro hpow d _ hdvd hlt
      obtain ⟨k, hke, rfl⟩ := (Nat.dvd_prime_pow hp).mp hdvd
      have hklt : k < e := by
        by_contra hge
        have : k = e := by omega
        subst this
        exact lt_irrefl _ hlt
      have he1 : 1 ≤ e := by omega
      have hpmem : p ∈ (p ^ e).primeFactors := by
        rw [Nat.mem_primeFactors]
        exact ⟨hp, dvd_pow_self p (by omega), hpos.ne'⟩
      have hp2 : p ^ 2 ∣ p ^ e := hpow p hpmem
      have he2 : 2 ≤ e := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hp2
      exact o63880_ratio_prime_pow_lt hp hklt he2
  | coprime a b ha hb hcop iha ihb =>
    intro hpos
    have ha0 : 0 < a := Nat.pos_of_mul_pos_right hpos
    have hb0 : 0 < b := Nat.pos_of_mul_pos_left hpos
    obtain ⟨hale, halt⟩ := iha ha0
    obtain ⟨hble, hblt⟩ := ihb hb0
    have hsplit : ∀ d, 0 < d → d ∣ a * b →
        ∃ d₁ d₂, 0 < d₁ ∧ 0 < d₂ ∧ d₁ ∣ a ∧ d₂ ∣ b ∧ d₁.Coprime d₂ ∧ d = d₁ * d₂ := by
      intro d hd0 hdvd
      obtain ⟨d₁, d₂, hd₁, hd₂, rfl⟩ := dvd_mul.mp hdvd
      exact ⟨d₁, d₂, Nat.pos_of_mul_pos_right hd0, Nat.pos_of_mul_pos_left hd0,
        hd₁, hd₂, hcop.coprime_dvd_left hd₁ |>.coprime_dvd_right hd₂, rfl⟩
    constructor
    · intro d hd0 hdvd
      obtain ⟨d₁, d₂, hd₁0, hd₂0, hd₁a, hd₂b, hdcop, rfl⟩ := hsplit d hd0 hdvd
      rw [o63880_ratio_mul hd₁0 hd₂0 hdcop, o63880_ratio_mul ha0 hb0 hcop]
      exact mul_le_mul (hale d₁ hd₁0 hd₁a) (hble d₂ hd₂0 hd₂b)
        (le_of_lt (o63880_ratio_pos hd₂0)) (le_of_lt (o63880_ratio_pos ha0))
    · intro hpow d hd0 hdvd hlt
      have hpow_a : a.Powerful := by
        intro p hp
        have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
        have hpa : p ∣ a := Nat.dvd_of_mem_primeFactors hp
        have hpab : p ∈ (a * b).primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hpp, dvd_mul_of_dvd_left hpa b, hpos.ne'⟩
        have hp2 : p ^ 2 ∣ a * b := hpow p hpab
        have hpcop : (p ^ 2).Coprime b := (hcop.coprime_dvd_left hpa).pow_left 2
        exact hpcop.dvd_of_dvd_mul_right hp2
      have hpow_b : b.Powerful := by
        intro p hp
        have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
        have hpb : p ∣ b := Nat.dvd_of_mem_primeFactors hp
        have hpab : p ∈ (a * b).primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hpp, dvd_mul_of_dvd_right hpb a, hpos.ne'⟩
        have hp2 : p ^ 2 ∣ a * b := hpow p hpab
        have hpcop : (p ^ 2).Coprime a := (hcop.symm.coprime_dvd_left hpb).pow_left 2
        exact hpcop.dvd_of_dvd_mul_left hp2
      obtain ⟨d₁, d₂, hd₁0, hd₂0, hd₁a, hd₂b, hdcop, rfl⟩ := hsplit d hd0 hdvd
      have hle1 : d₁ ≤ a := Nat.le_of_dvd ha0 hd₁a
      have hle2 : d₂ ≤ b := Nat.le_of_dvd hb0 hd₂b
      rw [o63880_ratio_mul hd₁0 hd₂0 hdcop, o63880_ratio_mul ha0 hb0 hcop]
      by_cases hlt1 : d₁ < a
      · calc o63880_ratio d₁ * o63880_ratio d₂
            < o63880_ratio a * o63880_ratio d₂ :=
              mul_lt_mul_of_pos_right (halt hpow_a d₁ hd₁0 hd₁a hlt1) (o63880_ratio_pos hd₂0)
          _ ≤ o63880_ratio a * o63880_ratio b :=
              mul_le_mul_of_nonneg_left (hble d₂ hd₂0 hd₂b) (le_of_lt (o63880_ratio_pos ha0))
      · have hlt2 : d₂ < b := by
          have heq1 : d₁ = a := by omega
          subst heq1
          by_contra hge2
          have heq2 : d₂ = b := by omega
          subst heq2
          exact lt_irrefl _ hlt
        calc o63880_ratio d₁ * o63880_ratio d₂
            ≤ o63880_ratio a * o63880_ratio d₂ :=
              mul_le_mul_of_nonneg_right (hale d₁ hd₁0 hd₁a) (le_of_lt (o63880_ratio_pos hd₂0))
          _ < o63880_ratio a * o63880_ratio b :=
              mul_lt_mul_of_pos_left (hblt hpow_b d₂ hd₂0 hd₂b hlt2) (o63880_ratio_pos ha0)

private lemma o63880_isPrimitive_of_powerful {m : ℕ} (hA : A m) (hpow : m.Powerful) :
    IsPrimitiveTerm m := by
  rw [IsPrimitiveTerm, Set.isPrimitive_iff]
  refine ⟨hA, fun d hd hAd => ?_⟩
  obtain ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp hd
  have hstrict := (o63880_ratio_dvd_le_and_lt m hA.1).2 hpow d hAd.1 hdvd hlt
  have hrm : o63880_ratio m = 2 := by
    dsimp only [o63880_ratio]
    have hpos : (usigma m : ℚ) ≠ 0 := by exact_mod_cast (o63880_usigma_pos hA.1).ne'
    rw [div_eq_iff hpos]
    exact_mod_cast hA.2
  have hrd : o63880_ratio d = 2 := by
    dsimp only [o63880_ratio]
    have hpos : (usigma d : ℚ) ≠ 0 := by exact_mod_cast (o63880_usigma_pos hAd.1).ne'
    rw [div_eq_iff hpos]
    exact_mod_cast hAd.2
  rw [hrm, hrd] at hstrict
  exact lt_irrefl (2 : ℚ) hstrict

private lemma o63880_split_powerful :
    ∀ n : ℕ, A n → ∃ m s, A m ∧ m.Powerful ∧ Squarefree s ∧ m.Coprime s ∧ n = m * s := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hA
    by_cases hpow : n.Powerful
    · exact ⟨n, 1, hA, hpow, squarefree_one, Nat.coprime_one_right n, (mul_one n).symm⟩
    · have hex : ∃ p ∈ n.primeFactors, ¬ p ^ 2 ∣ n := by
        by_contra hall
        push Not at hall
        exact hpow hall
      obtain ⟨p, hpmem, hnp2⟩ := hex
      have hp : p.Prime := Nat.prime_of_mem_primeFactors hpmem
      have hpn : p ∣ n := Nat.dvd_of_mem_primeFactors hpmem
      obtain ⟨k, rfl⟩ := hpn
      have hk0 : 0 < k := Nat.pos_of_mul_pos_left hA.1
      have hpk : ¬ p ∣ k := fun h => hnp2 (by rw [sq]; exact Nat.mul_dvd_mul_left p h)
      have hlt : k < p * k := by
        have := hp.two_le
        nlinarith
      have hAk : A k := A_of_mul_prime hk0 (by rw [mul_comm]; exact hA) hp hpk
      obtain ⟨m, s, hAm, hmpow, hsq, hcop, hk_eq⟩ := ih k hlt hAk
      have hpm : ¬ p ∣ m := fun h => hpk (hk_eq ▸ dvd_mul_of_dvd_left h s)
      have hps : ¬ p ∣ s := fun h => hpk (hk_eq ▸ dvd_mul_of_dvd_right h m)
      have hcop_mp : m.Coprime p := ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpm).symm
      have hcop_sp : s.Coprime p := ((Nat.Prime.coprime_iff_not_dvd hp).mpr hps).symm
      have hsq_sp : Squarefree (s * p) :=
        (Nat.squarefree_mul hcop_sp).mpr ⟨hsq, hp.squarefree⟩
      refine ⟨m, s * p, hAm, hmpow, hsq_sp, Nat.Coprime.mul_right hcop hcop_mp, ?_⟩
      rw [hk_eq]
      ring

theorem exists_primitive_of_a {n : ℕ} (h : A n) :
    ∃ m s, IsPrimitiveTerm m ∧ Squarefree s ∧ m.Coprime s ∧ n = m * s := by
  obtain ⟨m, s, hAm, hpow, hsq, hcop, heq⟩ := o63880_split_powerful n h
  exact ⟨m, s, o63880_isPrimitive_of_powerful hAm hpow, hsq, hcop, heq⟩

end OpenProofs.OeisA63880
