import FormalConjectures.ErdosProblems.«939»

/-!
# `Erdos939.erdos_939.variants.infinite_of_six_le`

Upstream: `Erdos939.erdos_939.variants.infinite_of_six_le` (category research solved), `FormalConjectures/ErdosProblems/939.lean` line 92.
Proof idea: For fixed `r ≥ 6`, set `N = (r + 1) / 2`, `m = r / 2 - 2 ≥ 1`, `D = ∑ i ∈ range m, (i + 1)`, `K = 2 * r.factorial`, `B = D * K`, and `Y = B ^ r`. For any sufficiently large prime `q` and `X = q ^ r`, expanding `(X + Y) ^ r = (X - Y) ^ r + ∑_{t < N} 2 * choose r (2t + 1) * X ^ (r - (2t + 1)) * Y ^ (2t + 1)` and splitting the `t = 1` (`j = 3`) term into `m` distinct pieces `(i + 1) * 2 * choose r 3 * X ^ (r - 3) * K * B ^ (3r - 1)` yields `r - 2` positive, pairwise distinct, `r`-full summands whose sum is the `r`-full number `(X + Y) ^ r`. Setwise coprimality follows from `Nat.Coprime ((X - Y) ^ r) (2 * r * X ^ (r - 1) * Y)`, and varying the prime `q` produces sums exceeding any finite bound.
-/

open Nat
open Erdos939

namespace OpenProofs.Erdos939

private lemma erdos939_full_pow (r n : ℕ) : r.Full (n ^ r) := by
  intro p hp
  rw [Nat.mem_primeFactors] at hp
  exact pow_dvd_pow_of_dvd (hp.1.dvd_of_dvd_pow hp.2.1) r

private lemma erdos939_full_mul {r a b : ℕ} (ha : r.Full a) (hb : r.Full b) :
    r.Full (a * b) := by
  intro p hp
  rw [Nat.mem_primeFactors] at hp
  rcases hp with ⟨hp_prime, hp_dvd, hab_ne⟩
  have ⟨ha_ne, hb_ne⟩ := mul_ne_zero_iff.mp hab_ne
  rcases hp_prime.dvd_mul.mp hp_dvd with hpa | hpb
  · exact dvd_mul_of_dvd_left (ha p (Nat.mem_primeFactors.mpr ⟨hp_prime, hpa, ha_ne⟩)) b
  · exact dvd_mul_of_dvd_right (hb p (Nat.mem_primeFactors.mpr ⟨hp_prime, hpb, hb_ne⟩)) a

private lemma erdos939_full_mul_pow_of_prime_dvd {r c B k : ℕ} (hk : r ≤ k)
    (hc : ∀ p, p.Prime → p ∣ c → p ∣ B) : r.Full (c * B ^ k) := by
  intro p hp
  rw [Nat.mem_primeFactors] at hp
  rcases hp with ⟨hp_prime, hp_dvd, _⟩
  have hpB : p ∣ B := by
    rcases hp_prime.dvd_mul.mp hp_dvd with hpc | hpBk
    · exact hc p hp_prime hpc
    · exact hp_prime.dvd_of_dvd_pow hpBk
  exact dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow_of_dvd hpB r) (pow_dvd_pow B hk)) c

private lemma erdos939_choose_dvd_factorial {n k : ℕ} (hk : k ≤ n) :
    n.choose k ∣ n.factorial :=
  ⟨k.factorial * (n - k).factorial, by
    rw [← Nat.mul_assoc, Nat.choose_mul_factorial_mul_factorial hk]⟩

private lemma erdos939_choose_le_two_pow (n k : ℕ) : n.choose k ≤ 2 ^ n := by
  by_cases hk : k ≤ n
  · calc n.choose k
        ≤ ∑ j ∈ Finset.range (n + 1), n.choose j :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
      _ = 2 ^ n := Nat.sum_range_choose n
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    exact Nat.zero_le _

private lemma erdos939_coprime_of_dvd_right {a b c : ℕ} (h : Nat.Coprime a c) (hbc : b ∣ c) :
    Nat.Coprime a b := by
  rw [Nat.coprime_iff_gcd_eq_one]
  apply Nat.eq_one_of_dvd_one
  rw [← h.gcd_eq_one]
  exact Nat.dvd_gcd (Nat.gcd_dvd_left a b) (dvd_trans (Nat.gcd_dvd_right a b) hbc)

private lemma erdos939_coprime_pow_sub_left {q B r : ℕ} (hr : 1 ≤ r)
    (hcop : Nat.Coprime q B) (hBq : B ^ r ≤ q ^ r) : Nat.Coprime (q ^ r - B ^ r) q := by
  rw [Nat.coprime_iff_gcd_eq_one]
  apply Nat.eq_one_of_dvd_one
  set d := (q ^ r - B ^ r).gcd q
  have h1 : d ∣ q ^ r - B ^ r := Nat.gcd_dvd_left _ _
  have h2 : d ∣ q := Nat.gcd_dvd_right _ _
  have h3 : d ∣ (q ^ r - B ^ r) + B ^ r := by
    rw [Nat.sub_add_cancel hBq]
    exact dvd_trans h2 (dvd_pow_self q (by omega))
  have h4 : d ∣ B ^ r := (Nat.dvd_add_iff_right h1).mpr h3
  have hcop' : Nat.Coprime q (B ^ r) := hcop.pow_right r
  rw [← hcop'.gcd_eq_one]
  exact Nat.dvd_gcd h2 h4

private lemma erdos939_coprime_pow_sub_right {q B r : ℕ} (hr : 1 ≤ r)
    (hcop : Nat.Coprime q B) (hBq : B ^ r ≤ q ^ r) : Nat.Coprime (q ^ r - B ^ r) B := by
  rw [Nat.coprime_iff_gcd_eq_one]
  apply Nat.eq_one_of_dvd_one
  set d := (q ^ r - B ^ r).gcd B
  have h1 : d ∣ q ^ r - B ^ r := Nat.gcd_dvd_left _ _
  have h2 : d ∣ B := Nat.gcd_dvd_right _ _
  have h3 : d ∣ B ^ r := dvd_trans h2 (dvd_pow_self B (by omega))
  have h4 : d ∣ q ^ r := by
    have hadd : d ∣ (q ^ r - B ^ r) + B ^ r := dvd_add h1 h3
    rwa [Nat.sub_add_cancel hBq] at hadd
  have hcop' : Nat.Coprime B (q ^ r) := hcop.symm.pow_right r
  rw [← hcop'.gcd_eq_one]
  exact Nat.dvd_gcd h2 h4

private lemma erdos939_finset_coprime_of_pair {S : Finset ℕ} {a b : ℕ}
    (ha : a ∈ S) (hb : b ∈ S) (hab : Nat.Coprime a b) : S.Coprime := by
  unfold Finset.Coprime
  apply Nat.eq_one_of_dvd_one
  rw [← hab.gcd_eq_one]
  exact Nat.dvd_gcd (Finset.gcd_dvd ha) (Finset.gcd_dvd hb)

private lemma erdos939_sum_range_odd_of_even_zero (f : ℕ → ℤ) (hf : ∀ k, f (2 * k) = 0) :
    ∀ n, ∑ j ∈ Finset.range n, f j = ∑ t ∈ Finset.range (n / 2), f (2 * t + 1)
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ, erdos939_sum_range_odd_of_even_zero f hf n]
    have hpar : ∃ k, n = 2 * k ∨ n = 2 * k + 1 := ⟨n / 2, by omega⟩
    rcases hpar with ⟨k, rfl | rfl⟩
    · have h1 : (2 * k + 1) / 2 = k := by omega
      have h2 : (2 * k) / 2 = k := by omega
      rw [h1, h2, hf k, add_zero]
    · have h1 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
      have h2 : (2 * k + 1) / 2 = k := by omega
      rw [h1, h2, Finset.sum_range_succ]

private lemma erdos939_add_pow_eq_sub_pow_add_sum (r X Y : ℕ) (hYX : Y ≤ X) :
    (X + Y) ^ r = (X - Y) ^ r +
      ∑ t ∈ Finset.range ((r + 1) / 2),
        2 * r.choose (2 * t + 1) * X ^ (r - (2 * t + 1)) * Y ^ (2 * t + 1) := by
  suffices hcast :
      (((X + Y) ^ r : ℕ) : ℤ) =
      (((X - Y) ^ r +
        ∑ t ∈ Finset.range ((r + 1) / 2),
          2 * r.choose (2 * t + 1) * X ^ (r - (2 * t + 1)) * Y ^ (2 * t + 1) : ℕ) : ℤ) by
    exact_mod_cast hcast
  simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_sub hYX, Nat.cast_sum, Nat.cast_mul,
    Nat.cast_ofNat]
  set x : ℤ := (X : ℤ)
  set y : ℤ := (Y : ℤ)
  suffices h : (x + y) ^ r - (x - y) ^ r =
      ∑ t ∈ Finset.range ((r + 1) / 2),
        2 * (r.choose (2 * t + 1) : ℤ) * x ^ (r - (2 * t + 1)) * y ^ (2 * t + 1) by
    linarith
  have hadd : (x + y) ^ r =
      ∑ j ∈ Finset.range (r + 1), y ^ j * x ^ (r - j) * (r.choose j : ℤ) := by
    rw [show x + y = y + x by ring, add_pow]
  have hsub : (x - y) ^ r =
      ∑ j ∈ Finset.range (r + 1), (-y) ^ j * x ^ (r - j) * (r.choose j : ℤ) := by
    rw [show x - y = -y + x by ring, add_pow]
  rw [hadd, hsub, ← Finset.sum_sub_distrib]
  let f : ℕ → ℤ := fun j => (y ^ j - (-y) ^ j) * x ^ (r - j) * (r.choose j : ℤ)
  have hcongr : ∑ j ∈ Finset.range (r + 1),
      (y ^ j * x ^ (r - j) * (r.choose j : ℤ) - (-y) ^ j * x ^ (r - j) * (r.choose j : ℤ)) =
      ∑ j ∈ Finset.range (r + 1), f j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp [f]
    ring
  rw [hcongr, erdos939_sum_range_odd_of_even_zero f]
  · refine Finset.sum_congr rfl fun t _ => ?_
    dsimp [f]
    have hpow : (-y) ^ (2 * t + 1) = -(y ^ (2 * t + 1)) := by
      rw [_root_.pow_succ (-y), _root_.pow_succ y, _root_.pow_mul, neg_sq, ← _root_.pow_mul]
      ring
    rw [hpow]
    ring
  · intro k
    dsimp [f]
    have hpow : (-y) ^ (2 * k) = y ^ (2 * k) := by
      rw [_root_.pow_mul, neg_sq, ← _root_.pow_mul]
    rw [hpow]
    ring

private def erdos939_oddTerm (r X Y t : ℕ) : ℕ :=
  2 * r.choose (2 * t + 1) * X ^ (r - (2 * t + 1)) * Y ^ (2 * t + 1)

private def erdos939_splitCoeff (r X K B : ℕ) : ℕ :=
  2 * r.choose 3 * X ^ (r - 3) * K * B ^ (3 * r - 1)

private def erdos939_splitTerm (r X K B i : ℕ) : ℕ :=
  (i + 1) * erdos939_splitCoeff r X K B

private lemma erdos939_D_mul_splitCoeff {r X Y D K B : ℕ} (hr : 1 ≤ r)
    (hB : B = D * K) (hY : Y = B ^ r) :
    D * erdos939_splitCoeff r X K B = erdos939_oddTerm r X Y 1 := by
  have hB3r : B * B ^ (3 * r - 1) = Y ^ 3 := by
    calc B * B ^ (3 * r - 1)
        = B ^ 1 * B ^ (3 * r - 1) := by rw [pow_one]
      _ = B ^ (1 + (3 * r - 1)) := (_root_.pow_add B 1 (3 * r - 1)).symm
      _ = B ^ (r * 3) := by congr 1; omega
      _ = (B ^ r) ^ 3 := _root_.pow_mul B r 3
      _ = Y ^ 3 := by rw [hY]
  change D * (2 * r.choose 3 * X ^ (r - 3) * K * B ^ (3 * r - 1)) =
    2 * r.choose 3 * X ^ (r - 3) * Y ^ 3
  calc D * (2 * r.choose 3 * X ^ (r - 3) * K * B ^ (3 * r - 1))
      = 2 * r.choose 3 * X ^ (r - 3) * ((D * K) * B ^ (3 * r - 1)) := by ring
    _ = 2 * r.choose 3 * X ^ (r - 3) * (B * B ^ (3 * r - 1)) := by rw [← hB]
    _ = 2 * r.choose 3 * X ^ (r - 3) * Y ^ 3 := by rw [hB3r]

private lemma erdos939_oddTerm_strictAnti {r X Y t₁ t₂ : ℕ}
    (hX_pos : 0 < X) (hY_pos : 0 < Y) (h2Y : 2 ^ r * Y < X) (hYX : Y < X)
    (h12 : t₁ < t₂) (hj2 : 2 * t₂ + 1 ≤ r) :
    erdos939_oddTerm r X Y t₂ < erdos939_oddTerm r X Y t₁ := by
  set j₁ := 2 * t₁ + 1
  set j₂ := 2 * t₂ + 1
  set d := j₂ - j₁
  have hj1_le : j₁ ≤ r := by omega
  have hYpow : Y ^ j₂ = Y ^ j₁ * Y ^ d := by
    rw [← _root_.pow_add, show j₁ + d = j₂ by omega]
  have hXpow : X ^ (r - j₁) = X ^ (r - j₂) * X ^ d := by
    rw [← _root_.pow_add, show r - j₂ + d = r - j₁ by omega]
  have hYd : Y ^ d = Y * Y ^ (d - 1) := by
    calc Y ^ d = Y ^ (1 + (d - 1)) := by congr 1; omega
      _ = Y ^ 1 * Y ^ (d - 1) := _root_.pow_add Y 1 (d - 1)
      _ = Y * Y ^ (d - 1) := by rw [pow_one]
  have hXd : X ^ d = X * X ^ (d - 1) := by
    calc X ^ d = X ^ (1 + (d - 1)) := by congr 1; omega
      _ = X ^ 1 * X ^ (d - 1) := _root_.pow_add X 1 (d - 1)
      _ = X * X ^ (d - 1) := by rw [pow_one]
  have hpow_lt : r.choose j₂ * Y ^ d < r.choose j₁ * X ^ d := by
    have hch_le : r.choose j₂ ≤ 2 ^ r := erdos939_choose_le_two_pow r j₂
    have hch_pos : 1 ≤ r.choose j₁ := Nat.choose_pos hj1_le
    have hYXd : Y ^ (d - 1) ≤ X ^ (d - 1) := Nat.pow_le_pow_left (le_of_lt hYX) (d - 1)
    have hXd_pos : 0 < X ^ (d - 1) := pow_pos hX_pos (d - 1)
    calc r.choose j₂ * Y ^ d
        ≤ 2 ^ r * Y ^ d := Nat.mul_le_mul_right _ hch_le
      _ = (2 ^ r * Y) * Y ^ (d - 1) := by rw [hYd]; ring
      _ ≤ (2 ^ r * Y) * X ^ (d - 1) := Nat.mul_le_mul_left _ hYXd
      _ < X * X ^ (d - 1) := Nat.mul_lt_mul_of_pos_right h2Y hXd_pos
      _ = X ^ d := hXd.symm
      _ = 1 * X ^ d := (one_mul _).symm
      _ ≤ r.choose j₁ * X ^ d := Nat.mul_le_mul_right _ hch_pos
  have hpref_pos : 0 < 2 * X ^ (r - j₂) * Y ^ j₁ := by positivity
  calc erdos939_oddTerm r X Y t₂
      = 2 * r.choose j₂ * X ^ (r - j₂) * Y ^ j₂ := rfl
    _ = (2 * X ^ (r - j₂) * Y ^ j₁) * (r.choose j₂ * Y ^ d) := by rw [hYpow]; ring
    _ < (2 * X ^ (r - j₂) * Y ^ j₁) * (r.choose j₁ * X ^ d) :=
        Nat.mul_lt_mul_of_pos_left hpow_lt hpref_pos
    _ = 2 * r.choose j₁ * (X ^ (r - j₂) * X ^ d) * Y ^ j₁ := by ring
    _ = erdos939_oddTerm r X Y t₁ := by rw [← hXpow]; rfl

private lemma erdos939_oddTerm2_lt_split0 {r X Y D K B : ℕ} (hr : 6 ≤ r)
    (hX_pos : 0 < X) (hY_pos : 0 < Y) (hB : B = D * K) (hY : Y = B ^ r)
    (hD2Y : D * 2 ^ r * Y < X) (hYX : Y < X) :
    erdos939_oddTerm r X Y 2 < erdos939_splitTerm r X K B 0 := by
  apply Nat.lt_of_mul_lt_mul_left (a := D)
  have hsplit0 : D * erdos939_splitTerm r X K B 0 = erdos939_oddTerm r X Y 1 := by
    change D * ((0 + 1) * erdos939_splitCoeff r X K B) = erdos939_oddTerm r X Y 1
    rw [Nat.zero_add, one_mul]
    exact erdos939_D_mul_splitCoeff (by omega) hB hY
  rw [hsplit0]
  have hXpow : X ^ (r - 3) = X ^ (r - 5) * X ^ 2 := by
    rw [← _root_.pow_add, show r - 5 + 2 = r - 3 by omega]
  have hYpow : Y ^ 5 = Y ^ 3 * Y ^ 2 := by ring
  have hcmp : D * r.choose 5 * Y ^ 2 < r.choose 3 * X ^ 2 := by
    have hch5 : r.choose 5 ≤ 2 ^ r := erdos939_choose_le_two_pow r 5
    have hch3 : 1 ≤ r.choose 3 := Nat.choose_pos (by omega)
    calc D * r.choose 5 * Y ^ 2
        ≤ D * 2 ^ r * Y ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left D hch5)
      _ = (D * 2 ^ r * Y) * Y := by ring
      _ ≤ (D * 2 ^ r * Y) * X := Nat.mul_le_mul_left _ (le_of_lt hYX)
      _ < X * X := Nat.mul_lt_mul_of_pos_right hD2Y hX_pos
      _ = 1 * X ^ 2 := by ring
      _ ≤ r.choose 3 * X ^ 2 := Nat.mul_le_mul_right _ hch3
  have hpref_pos : 0 < 2 * X ^ (r - 5) * Y ^ 3 := by positivity
  calc D * erdos939_oddTerm r X Y 2
      = D * (2 * r.choose 5 * X ^ (r - 5) * Y ^ 5) := rfl
    _ = (2 * X ^ (r - 5) * Y ^ 3) * (D * r.choose 5 * Y ^ 2) := by rw [hYpow]; ring
    _ < (2 * X ^ (r - 5) * Y ^ 3) * (r.choose 3 * X ^ 2) :=
        Nat.mul_lt_mul_of_pos_left hcmp hpref_pos
    _ = 2 * r.choose 3 * (X ^ (r - 5) * X ^ 2) * Y ^ 3 := by ring
    _ = erdos939_oddTerm r X Y 1 := by rw [← hXpow]; rfl

private lemma erdos939_oddTerm0_lt_diff {r X Y : ℕ} (hr : 1 ≤ r)
    (hX_pos : 0 < X) (h2rY : 2 ^ (r + 1) * r * Y < X) (h2Y : 2 * Y ≤ X) :
    erdos939_oddTerm r X Y 0 < (X - Y) ^ r := by
  apply Nat.lt_of_mul_lt_mul_left (a := 2 ^ r)
  have hX_le : X ≤ 2 * (X - Y) := by omega
  have hXr_le : X ^ r ≤ 2 ^ r * (X - Y) ^ r := by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left hX_le r
  have hXr_eq : X * X ^ (r - 1) = X ^ r := by
    calc X * X ^ (r - 1) = X ^ 1 * X ^ (r - 1) := by rw [pow_one]
      _ = X ^ (1 + (r - 1)) := (_root_.pow_add X 1 (r - 1)).symm
      _ = X ^ r := by congr 1; omega
  have hX1_pos : 0 < X ^ (r - 1) := pow_pos hX_pos (r - 1)
  have ha0_eq : erdos939_oddTerm r X Y 0 = 2 * r * X ^ (r - 1) * Y := by
    change 2 * r.choose 1 * X ^ (r - 1) * Y ^ 1 = 2 * r * X ^ (r - 1) * Y
    rw [Nat.choose_one_right, pow_one]
  calc 2 ^ r * erdos939_oddTerm r X Y 0
      = 2 ^ r * (2 * r * X ^ (r - 1) * Y) := by rw [ha0_eq]
    _ = (2 ^ (r + 1) * r * Y) * X ^ (r - 1) := by rw [_root_.pow_succ]; ring
    _ < X * X ^ (r - 1) := Nat.mul_lt_mul_of_pos_right h2rY hX1_pos
    _ = X ^ r := hXr_eq
    _ ≤ 2 ^ r * (X - Y) ^ r := hXr_le

private lemma erdos939_oddTerm_pos_full {r q B K D t : ℕ}
    (hB : B = D * K) (hK : K = 2 * r.factorial) (hq : 0 < q) (hB_pos : 0 < B)
    (hjt : 2 * t + 1 ≤ r) :
    0 < erdos939_oddTerm r (q ^ r) (B ^ r) t ∧ r.Full (erdos939_oddTerm r (q ^ r) (B ^ r) t) := by
  have hpos : 0 < erdos939_oddTerm r (q ^ r) (B ^ r) t := by
    have hch : 0 < r.choose (2 * t + 1) := Nat.choose_pos hjt
    dsimp only [erdos939_oddTerm]
    positivity
  have hfull : r.Full (erdos939_oddTerm r (q ^ r) (B ^ r) t) := by
    have heq : erdos939_oddTerm r (q ^ r) (B ^ r) t =
        (2 * r.choose (2 * t + 1) * B ^ (r * (2 * t + 1))) *
          (q ^ (r - (2 * t + 1))) ^ r := by
      dsimp only [erdos939_oddTerm]
      rw [← _root_.pow_mul, ← _root_.pow_mul, mul_comm r (r - (2 * t + 1)), _root_.pow_mul]
      ring
    rw [heq]
    refine erdos939_full_mul ?_ (erdos939_full_pow r _)
    refine erdos939_full_mul_pow_of_prime_dvd (Nat.le_mul_of_pos_right r (by omega)) ?_
    have hdvd : 2 * r.choose (2 * t + 1) ∣ B := by
      rw [hB, hK]
      exact dvd_trans (mul_dvd_mul_left 2 (erdos939_choose_dvd_factorial hjt)) (dvd_mul_left _ D)
    exact fun _ _ hp => dvd_trans hp hdvd
  exact ⟨hpos, hfull⟩

private lemma erdos939_splitTerm_pos_full {r q B K D i : ℕ} (hr : 6 ≤ r)
    (hB : B = D * K) (hK : K = 2 * r.factorial) (hq : 0 < q) (hB_pos : 0 < B)
    (hi : i + 1 ≤ r) :
    0 < erdos939_splitTerm r (q ^ r) K B i ∧ r.Full (erdos939_splitTerm r (q ^ r) K B i) := by
  have hK_pos : 0 < K := by rw [hK]; exact Nat.mul_pos (by omega) (Nat.factorial_pos r)
  have hpos : 0 < erdos939_splitTerm r (q ^ r) K B i := by
    have hch : 0 < r.choose 3 := Nat.choose_pos (by omega)
    dsimp only [erdos939_splitTerm, erdos939_splitCoeff]
    positivity
  have hfull : r.Full (erdos939_splitTerm r (q ^ r) K B i) := by
    have heq : erdos939_splitTerm r (q ^ r) K B i =
        (((i + 1) * (2 * r.choose 3) * K) * B ^ (3 * r - 1)) * (q ^ (r - 3)) ^ r := by
      dsimp only [erdos939_splitTerm, erdos939_splitCoeff]
      rw [← _root_.pow_mul, mul_comm r (r - 3), _root_.pow_mul]
      ring
    rw [heq]
    refine erdos939_full_mul ?_ (erdos939_full_pow r _)
    refine erdos939_full_mul_pow_of_prime_dvd (by omega) ?_
    intro p hp_prime hp_dvd
    have hKB : K ∣ B := by rw [hB]; exact dvd_mul_left K D
    rcases hp_prime.dvd_mul.mp hp_dvd with hp12 | hpK
    · rcases hp_prime.dvd_mul.mp hp12 with hp1 | hp2
      · have hi_dvd : i + 1 ∣ K := by
          rw [hK]
          exact dvd_trans (Nat.dvd_factorial (by omega) hi) (dvd_mul_left r.factorial 2)
        exact dvd_trans hp1 (dvd_trans hi_dvd hKB)
      · have hch_dvd : 2 * r.choose 3 ∣ K := by
          rw [hK]
          exact mul_dvd_mul_left 2 (erdos939_choose_dvd_factorial (by omega))
        exact dvd_trans hp2 (dvd_trans hch_dvd hKB)
    · exact dvd_trans hpK hKB
  exact ⟨hpos, hfull⟩

private lemma erdos939_construct_set {r q D K B X Y : ℕ} (hr : 6 ≤ r)
    (hD : D = ∑ i ∈ Finset.range (r / 2 - 2), (i + 1))
    (hK : K = 2 * r.factorial) (hB : B = D * K) (hX : X = q ^ r) (hY : Y = B ^ r)
    (hq_pos : 0 < q) (hB_pos : 0 < B) (hcop_qB : Nat.Coprime q B)
    (h2rY : 2 ^ (r + 1) * r * Y < X) (hD2Y : D * 2 ^ r * Y < X)
    (h2Y : 2 ^ r * Y < X) (hYX : Y < X) (h2Y_le : 2 * Y ≤ X) :
    ∃ S ∈ Erdos939Sums r, ∑ s ∈ S, s = (X + Y) ^ r := by
  have hX_pos : 0 < X := by rw [hX]; exact pow_pos hq_pos r
  have hY_pos : 0 < Y := by rw [hY]; exact pow_pos hB_pos r
  have hC_pos : 0 < erdos939_splitCoeff r X K B := by
    have hch3 : 0 < r.choose 3 := Nat.choose_pos (by omega)
    have hK_pos : 0 < K := by rw [hK]; exact Nat.mul_pos (by omega) (Nat.factorial_pos r)
    dsimp only [erdos939_splitCoeff]
    positivity
  have hDC : D * erdos939_splitCoeff r X K B = erdos939_oddTerm r X Y 1 :=
    erdos939_D_mul_splitCoeff (by omega) hB hY
  have hsum_split : ∑ i ∈ Finset.range (r / 2 - 2), erdos939_splitTerm r X K B i =
      erdos939_oddTerm r X Y 1 := by
    dsimp only [erdos939_splitTerm]
    rw [← Finset.sum_mul, ← hD]
    exact hDC
  have ha_odd_lt : ∀ t₁ t₂, t₁ < t₂ → t₂ < (r + 1) / 2 →
      erdos939_oddTerm r X Y t₂ < erdos939_oddTerm r X Y t₁ := fun t₁ t₂ h12 ht2 =>
    erdos939_oddTerm_strictAnti hX_pos hY_pos h2Y hYX h12 (by omega)
  have ha_odd2_lt_split0 : erdos939_oddTerm r X Y 2 < erdos939_splitTerm r X K B 0 :=
    erdos939_oddTerm2_lt_split0 hr hX_pos hY_pos hB hY hD2Y hYX
  have ha_odd0_lt_diff : erdos939_oddTerm r X Y 0 < (X - Y) ^ r :=
    erdos939_oddTerm0_lt_diff (by omega) hX_pos h2rY h2Y_le
  have ha_split_le_odd1 : ∀ i ∈ Finset.range (r / 2 - 2),
      erdos939_splitTerm r X K B i ≤ erdos939_oddTerm r X Y 1 := by
    intro i hi
    have hi_le_D : i + 1 ≤ D := by
      rw [hD]
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
    calc erdos939_splitTerm r X K B i = (i + 1) * erdos939_splitCoeff r X K B := rfl
      _ ≤ D * erdos939_splitCoeff r X K B := Nat.mul_le_mul_right _ hi_le_D
      _ = erdos939_oddTerm r X Y 1 := hDC
  have ha_split0_le : ∀ i, erdos939_splitTerm r X K B 0 ≤ erdos939_splitTerm r X K B i := fun i =>
    Nat.mul_le_mul_right _ (by omega)
  have ha_odd_le_two : ∀ t ∈ Finset.Ico 2 ((r + 1) / 2),
      erdos939_oddTerm r X Y t ≤ erdos939_oddTerm r X Y 2 := by
    intro t ht
    rw [Finset.mem_Ico] at ht
    rcases eq_or_lt_of_le ht.1 with rfl | h2t
    · exact le_rfl
    · exact le_of_lt (ha_odd_lt 2 t h2t ht.2)
  have ha_odd1_lt_odd0 : erdos939_oddTerm r X Y 1 < erdos939_oddTerm r X Y 0 :=
    ha_odd_lt 0 1 (by omega) (by omega)
  have ha_odd_injOn : Set.InjOn (erdos939_oddTerm r X Y) (Finset.Ico 2 ((r + 1) / 2) : Set ℕ) := by
    intro t₁ ht₁ t₂ ht₂ heq
    rw [Finset.mem_coe, Finset.mem_Ico] at ht₁ ht₂
    rcases lt_trichotomy t₁ t₂ with h | rfl | h
    · exact absurd heq (ne_of_gt (ha_odd_lt t₁ t₂ h ht₂.2))
    · rfl
    · exact absurd heq (_root_.ne_of_lt (ha_odd_lt t₂ t₁ h ht₁.2))
  have ha_split_inj : Function.Injective (erdos939_splitTerm r X K B) := by
    intro i j heq
    have h1 : i + 1 = j + 1 := Nat.eq_of_mul_eq_mul_right hC_pos heq
    omega
  let S_lo : Finset ℕ := (Finset.Ico 2 ((r + 1) / 2)).image (erdos939_oddTerm r X Y)
  let S_split : Finset ℕ := (Finset.range (r / 2 - 2)).image (erdos939_splitTerm r X K B)
  let S_mid : Finset ℕ := S_lo ∪ S_split
  let S : Finset ℕ := insert ((X - Y) ^ r) (insert (erdos939_oddTerm r X Y 0) S_mid)
  have hdisj : Disjoint S_lo S_split := by
    rw [Finset.disjoint_left]
    intro x hx_lo hx_sp
    rcases Finset.mem_image.mp hx_lo with ⟨t, ht, rfl⟩
    rcases Finset.mem_image.mp hx_sp with ⟨i, _, heq⟩
    have h1 := ha_odd_le_two t ht
    have h2 := ha_split0_le i
    omega
  have h0_notMem : erdos939_oddTerm r X Y 0 ∉ S_mid := by
    intro hmem
    rcases Finset.mem_union.mp hmem with hlo | hsp
    · rcases Finset.mem_image.mp hlo with ⟨t, ht, heq⟩
      rw [Finset.mem_Ico] at ht
      have := ha_odd_lt 0 t (by omega) ht.2
      omega
    · rcases Finset.mem_image.mp hsp with ⟨i, hi, heq⟩
      have := ha_split_le_odd1 i hi
      omega
  have hdiff_notMem : (X - Y) ^ r ∉ insert (erdos939_oddTerm r X Y 0) S_mid := by
    intro hmem
    rcases Finset.mem_insert.mp hmem with heq | hmid
    · omega
    · rcases Finset.mem_union.mp hmid with hlo | hsp
      · rcases Finset.mem_image.mp hlo with ⟨t, ht, heq⟩
        rw [Finset.mem_Ico] at ht
        have := ha_odd_lt 0 t (by omega) ht.2
        omega
      · rcases Finset.mem_image.mp hsp with ⟨i, hi, heq⟩
        have := ha_split_le_odd1 i hi
        omega
  have hcard_S : S.card = r - 2 := by
    have hcard_lo : S_lo.card = (r + 1) / 2 - 2 := by
      rw [Finset.card_image_of_injOn ha_odd_injOn, Nat.card_Ico]
    have hcard_sp : S_split.card = r / 2 - 2 := by
      rw [Finset.card_image_of_injective _ ha_split_inj, Finset.card_range]
    rw [Finset.card_insert_of_notMem hdiff_notMem, Finset.card_insert_of_notMem h0_notMem,
      Finset.card_union_of_disjoint hdisj, hcard_lo, hcard_sp]
    omega
  have hsum_S : ∑ s ∈ S, s = (X + Y) ^ r := by
    rw [Finset.sum_insert hdiff_notMem, Finset.sum_insert h0_notMem, Finset.sum_union hdisj]
    have hsum_lo : ∑ s ∈ S_lo, s = ∑ t ∈ Finset.Ico 2 ((r + 1) / 2), erdos939_oddTerm r X Y t :=
      Finset.sum_image ha_odd_injOn
    have hsum_sp : ∑ s ∈ S_split, s =
        ∑ i ∈ Finset.range (r / 2 - 2), erdos939_splitTerm r X K B i :=
      Finset.sum_image (fun _ _ _ _ h => ha_split_inj h)
    rw [hsum_lo, hsum_sp, hsum_split]
    have hrange_eq : Finset.range ((r + 1) / 2) =
        insert 0 (insert 1 (Finset.Ico 2 ((r + 1) / 2))) := by
      ext x
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    have hsum_range : ∑ t ∈ Finset.range ((r + 1) / 2), erdos939_oddTerm r X Y t =
        erdos939_oddTerm r X Y 0 + (erdos939_oddTerm r X Y 1 +
          ∑ t ∈ Finset.Ico 2 ((r + 1) / 2), erdos939_oddTerm r X Y t) := by
      rw [hrange_eq, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    rw [erdos939_add_pow_eq_sub_pow_add_sum r X Y (le_of_lt hYX)]
    change (X - Y) ^ r + (erdos939_oddTerm r X Y 0 +
        ((∑ t ∈ Finset.Ico 2 ((r + 1) / 2), erdos939_oddTerm r X Y t) +
          erdos939_oddTerm r X Y 1)) =
      (X - Y) ^ r + ∑ t ∈ Finset.range ((r + 1) / 2), erdos939_oddTerm r X Y t
    rw [hsum_range]
    ring
  have hcop_S : S.Coprime := by
    have hBq_le : B ^ r ≤ q ^ r := by rw [← hX, ← hY]; exact le_of_lt hYX
    have hcop_sub_q : Nat.Coprime (X - Y) q := by
      have h := erdos939_coprime_pow_sub_left (by omega) hcop_qB hBq_le
      rwa [← hX, ← hY] at h
    have hcop_sub_B : Nat.Coprime (X - Y) B := by
      have h := erdos939_coprime_pow_sub_right (by omega) hcop_qB hBq_le
      rwa [← hX, ← hY] at h
    have hdvd_2r_B : 2 * r.choose 1 ∣ B := by
      rw [hB, hK]
      exact dvd_trans (mul_dvd_mul_left 2 (erdos939_choose_dvd_factorial (by omega)))
        (dvd_mul_left _ D)
    have hcop_sub_2r : Nat.Coprime (X - Y) (2 * r.choose 1) :=
      erdos939_coprime_of_dvd_right hcop_sub_B hdvd_2r_B
    have hcop_sub_X : Nat.Coprime (X - Y) (X ^ (r - 1)) := by
      have h1 : Nat.Coprime (X - Y) X := by
        have h := hcop_sub_q.pow_right r
        rwa [← hX] at h
      exact h1.pow_right (r - 1)
    have hcop_sub_Y : Nat.Coprime (X - Y) (Y ^ 1) := by
      have h1 : Nat.Coprime (X - Y) Y := by
        have h := hcop_sub_B.pow_right r
        rwa [← hY] at h
      exact h1.pow_right 1
    have hcop_pair : Nat.Coprime ((X - Y) ^ r) (erdos939_oddTerm r X Y 0) :=
      ((hcop_sub_2r.mul_right hcop_sub_X).mul_right hcop_sub_Y).pow_left r
    exact erdos939_finset_coprime_of_pair
      (Finset.mem_insert_self _ _)
      (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      hcop_pair
  have hmem_props : ∀ s ∈ S, 0 < s ∧ r.Full s := by
    intro s hs
    rcases Finset.mem_insert.mp hs with rfl | hs1
    · exact ⟨pow_pos (Nat.sub_pos_of_lt hYX) r, erdos939_full_pow r (X - Y)⟩
    · rcases Finset.mem_insert.mp hs1 with rfl | hs2
      · rw [hX, hY]
        exact erdos939_oddTerm_pos_full hB hK hq_pos hB_pos (by omega)
      · rcases Finset.mem_union.mp hs2 with hlo | hsp
        · rcases Finset.mem_image.mp hlo with ⟨t, ht, rfl⟩
          rw [Finset.mem_Ico] at ht
          rw [hX, hY]
          exact erdos939_oddTerm_pos_full hB hK hq_pos hB_pos (by omega)
        · rcases Finset.mem_image.mp hsp with ⟨i, hi, rfl⟩
          rw [Finset.mem_range] at hi
          rw [hX]
          exact erdos939_splitTerm_pos_full hr hB hK hq_pos hB_pos (by omega)
  have hsum_full : r.Full (∑ s ∈ S, s) := by
    rw [hsum_S]
    exact erdos939_full_pow r (X + Y)
  exact ⟨S, ⟨hcard_S, hcop_S, hsum_full, hmem_props⟩, hsum_S⟩

private lemma erdos939_exists_sum_gt (r M : ℕ) (hr : 6 ≤ r) :
    ∃ S ∈ Erdos939Sums r, M < ∑ s ∈ S, s := by
  let D : ℕ := ∑ i ∈ Finset.range (r / 2 - 2), (i + 1)
  let K : ℕ := 2 * r.factorial
  let B : ℕ := D * K
  let Y : ℕ := B ^ r
  have hD_pos : 1 ≤ D := by
    have h0 : 0 ∈ Finset.range (r / 2 - 2) := Finset.mem_range.mpr (by omega)
    exact Finset.single_le_sum (f := fun i => i + 1) (fun _ _ => Nat.zero_le _) h0
  have hK_pos : 0 < K := Nat.mul_pos (by omega) (Nat.factorial_pos r)
  have hB_pos : 0 < B := Nat.mul_pos (by omega) hK_pos
  obtain ⟨q, hq_ge, hq_prime⟩ :=
    Nat.exists_infinite_primes (max (D * 2 ^ (r + 1) * r * Y + B + 1) (M + 1))
  let X : ℕ := q ^ r
  have hq_gt_M : M < q := by
    have := le_trans (le_max_right _ _) hq_ge
    omega
  have hq_gt_bound : D * 2 ^ (r + 1) * r * Y + B < q := by
    have := le_trans (le_max_left _ _) hq_ge
    omega
  have hq_ndvd_B : ¬ q ∣ B := by
    intro h
    have := Nat.le_of_dvd hB_pos h
    omega
  have hcop_qB : Nat.Coprime q B := hq_prime.coprime_iff_not_dvd.mpr hq_ndvd_B
  have hq_pos : 0 < q := hq_prime.pos
  have hX_ge_q : q ≤ X := by
    calc q = q ^ 1 := (pow_one q).symm
      _ ≤ q ^ r := Nat.pow_le_pow_right hq_pos (by omega)
  have hX_gt_bound : D * 2 ^ (r + 1) * r * Y < X := by omega
  have h2rY_lt_X : 2 ^ (r + 1) * r * Y < X := by
    calc 2 ^ (r + 1) * r * Y = 1 * (2 ^ (r + 1) * r * Y) := (one_mul _).symm
      _ ≤ D * (2 ^ (r + 1) * r * Y) := Nat.mul_le_mul_right _ hD_pos
      _ = D * 2 ^ (r + 1) * r * Y := by ring
      _ < X := hX_gt_bound
  have hD2Y_lt_X : D * 2 ^ r * Y < X := by
    have h2le : 2 ^ r ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have h1 : D * 2 ^ r ≤ D * 2 ^ (r + 1) := Nat.mul_le_mul_left D h2le
    have h2 : D * 2 ^ r ≤ D * 2 ^ (r + 1) * r :=
      le_trans h1 (Nat.le_mul_of_pos_right _ (by omega))
    exact lt_of_le_of_lt (Nat.mul_le_mul_right Y h2) hX_gt_bound
  have h2Y_lt_X : 2 ^ r * Y < X := by
    calc 2 ^ r * Y = 1 * (2 ^ r * Y) := (one_mul _).symm
      _ ≤ D * (2 ^ r * Y) := Nat.mul_le_mul_right _ hD_pos
      _ = D * 2 ^ r * Y := by ring
      _ < X := hD2Y_lt_X
  have hY_lt_X : Y < X := by
    have h1 : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by omega)
    calc Y = 1 * Y := (one_mul _).symm
      _ ≤ 2 ^ r * Y := Nat.mul_le_mul_right Y h1
      _ < X := h2Y_lt_X
  have h2Y_le_X : 2 * Y ≤ X := by
    have h1 : 2 ≤ 2 ^ r := by
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) (by omega)
    exact le_of_lt (lt_of_le_of_lt (Nat.mul_le_mul_right Y h1) h2Y_lt_X)
  obtain ⟨S, hS_mem, hS_sum⟩ := erdos939_construct_set hr rfl rfl rfl rfl rfl
    hq_pos hB_pos hcop_qB h2rY_lt_X hD2Y_lt_X h2Y_lt_X hY_lt_X h2Y_le_X
  have hsum_gt : M < ∑ s ∈ S, s := by
    rw [hS_sum]
    have h1 : X + Y ≤ (X + Y) ^ r := by
      calc X + Y = (X + Y) ^ 1 := (pow_one _).symm
        _ ≤ (X + Y) ^ r := Nat.pow_le_pow_right (by omega) (by omega)
    calc M < q := hq_gt_M
      _ ≤ X := hX_ge_q
      _ ≤ X + Y := Nat.le_add_right X Y
      _ ≤ (X + Y) ^ r := h1
  exact ⟨S, hS_mem, hsum_gt⟩

theorem erdos_939.variants.infinite_of_six_le : ∀ r ≥ 6, (Erdos939Sums r).Infinite := by
  intro r hr hfin
  set M := hfin.toFinset.sup (fun S => ∑ s ∈ S, s)
  obtain ⟨S, hS_mem, hS_gt⟩ := erdos939_exists_sum_gt r M hr
  have hle : ∑ s ∈ S, s ≤ M :=
    Finset.le_sup (f := fun T => ∑ s ∈ T, s) (hfin.mem_toFinset.mpr hS_mem)
  omega

end OpenProofs.Erdos939
