import FormalConjectures.OEIS.«289411»

/-!
# `OeisA289411.a_symm`

Upstream: `OeisA289411.a_symm` (category research solved), `FormalConjectures/OEIS/289411.lean` line 78.
Proof idea: Let `S(m) = (Nat.digits 10 m).sum` and `f(j) = Int.sign (S(5 * j) - S(j))`. For every
`k ≥ 1` and `j < 10 ^ k`, let `j' = 10 ^ k - 1 - j`.
1. Since `10 ^ k - 1` has `k` nines in base 10, `S(j) + S(j') = 9 * k`.
2. Furthermore, `5 * j + 5 * j' = 5 * (10 ^ k - 1)`: if `j = 2 * t` is even (`t < 5 * 10 ^ (k - 1)`),
   then `5 * j = 10 * t` has `S(5 * j) = S(t)` while `5 * j' = 10 * (5 * 10 ^ (k - 1) - 1 - t) + 5`
   has `S(5 * j') = (4 + 9 * (k - 1) - S(t)) + 5 = 9 * k - S(t)`, giving `S(5 * j) + S(5 * j') = 9 * k`;
   by symmetry the same holds for odd `j`.
Hence `(S(5 * j') - S(j')) = -(S(5 * j) - S(j))` and `f(j') = -f(j)`. Since `2 * m_k + 1 = 10 ^ k - 1`,
pairing `j` with `10 ^ k - 1 - j` cancels `∑_{j = m_k - i + 1}^{m_k + i} f(j) = 0`, so the signed
sums for `m_k - i` and `m_k + i` are equal and their `.toNat` values agree.
-/

open Nat
open OeisA289411

namespace OpenProofs.OeisA289411

private def o289411_S (m : ℕ) : ℕ := (Nat.digits 10 m).sum

private lemma o289411_S_ten_mul_add (q d : ℕ) (hd : d < 10) :
    o289411_S (10 * q + d) = d + o289411_S q := by
  dsimp only [o289411_S]
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · rcases Nat.eq_zero_or_pos d with rfl | hdpos
    · simp
    · rw [mul_zero, zero_add, Nat.digits_of_lt 10 d hdpos.ne' hd]
      simp
  · have hpos : 0 < 10 * q + d := by omega
    rw [Nat.digits_def' (by norm_num) hpos, List.sum_cons]
    have hmod : (10 * q + d) % 10 = d := by omega
    have hdiv : (10 * q + d) / 10 = q := by omega
    rw [hmod, hdiv]

private lemma o289411_S_complement_nines (k : ℕ) :
    ∀ x : ℕ, x < 10 ^ k → o289411_S x + o289411_S (10 ^ k - 1 - x) = 9 * k := by
  induction k with
  | zero =>
    intro x hx
    have hx0 : x = 0 := by omega
    subst hx0; decide
  | succ k ih =>
    intro x hx
    have hx_div : x / 10 < 10 ^ k := by
      have : 10 ^ (k + 1) = 10 * 10 ^ k := by rw [pow_succ']
      omega
    have h10k : 1 ≤ 10 ^ k := Nat.one_le_pow k 10 (by norm_num)
    set q := x / 10
    set d := x % 10
    have hxd : x = 10 * q + d := (Nat.div_add_mod x 10).symm
    have hd : d < 10 := Nat.mod_lt x (by norm_num)
    have hcomp : 10 ^ (k + 1) - 1 - x = 10 * (10 ^ k - 1 - q) + (9 - d) := by
      have h10 : 10 ^ (k + 1) = 10 * 10 ^ k := by rw [pow_succ']
      omega
    rw [hcomp, hxd, o289411_S_ten_mul_add q d hd, o289411_S_ten_mul_add _ (9 - d) (by omega)]
    have hih := ih q hx_div
    omega

private lemma o289411_S_complement_half (k : ℕ) :
    ∀ t : ℕ, t < 5 * 10 ^ k → o289411_S t + o289411_S (5 * 10 ^ k - 1 - t) = 9 * k + 4 := by
  induction k with
  | zero =>
    intro t ht
    simp only [pow_zero, mul_one, mul_zero, zero_add] at ht ⊢
    interval_cases t <;> decide
  | succ k ih =>
    intro t ht
    have h10k : 1 ≤ 10 ^ k := Nat.one_le_pow k 10 (by norm_num)
    set q := t / 10
    set d := t % 10
    have htd : t = 10 * q + d := (Nat.div_add_mod t 10).symm
    have hd : d < 10 := Nat.mod_lt t (by norm_num)
    have hq : q < 5 * 10 ^ k := by
      have : 10 ^ (k + 1) = 10 * 10 ^ k := by rw [pow_succ']
      omega
    have hcomp : 5 * 10 ^ (k + 1) - 1 - t = 10 * (5 * 10 ^ k - 1 - q) + (9 - d) := by
      have : 10 ^ (k + 1) = 10 * 10 ^ k := by rw [pow_succ']
      omega
    rw [hcomp, htd, o289411_S_ten_mul_add q d hd, o289411_S_ten_mul_add _ (9 - d) (by omega)]
    have hih := ih q hq
    omega

private lemma o289411_S_five_complement (k : ℕ) (hk : 0 < k) (j : ℕ) (hj : j < 10 ^ k) :
    o289411_S (5 * j) + o289411_S (5 * (10 ^ k - 1 - j)) = 9 * k := by
  have hpow : 10 ^ k = 10 * 10 ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, _root_.pow_succ']
  have h10 : 1 ≤ 10 ^ (k - 1) := Nat.one_le_pow (k - 1) 10 (by norm_num)
  have heven : ∀ m : ℕ, m < 10 ^ k → m % 2 = 0 →
      o289411_S (5 * m) + o289411_S (5 * (10 ^ k - 1 - m)) = 9 * k := by
    intro m hm hmev
    set t := m / 2
    have hmt : m = 2 * t := by omega
    have ht : t < 5 * 10 ^ (k - 1) := by omega
    have h5m : 5 * m = 10 * t + 0 := by omega
    have h5c : 5 * (10 ^ k - 1 - m) = 10 * (5 * 10 ^ (k - 1) - 1 - t) + 5 := by omega
    rw [h5m, h5c, o289411_S_ten_mul_add t 0 (by norm_num),
      o289411_S_ten_mul_add _ 5 (by norm_num)]
    have hhalf := o289411_S_complement_half (k - 1) t ht
    omega
  by_cases hj2 : j % 2 = 0
  · exact heven j hj hj2
  · set j' := 10 ^ k - 1 - j
    have hj' : j' < 10 ^ k := by omega
    have hj'2 : j' % 2 = 0 := by omega
    have hsym : 10 ^ k - 1 - j' = j := by omega
    have h := heven j' hj' hj'2
    rw [hsym, add_comm] at h
    exact h

private lemma o289411_sign_neg (z : ℤ) : Int.sign (-z) = -Int.sign z := by
  rcases lt_trichotomy z 0 with hlt | rfl | hgt
  · rw [Int.sign_eq_neg_one_of_neg hlt, Int.sign_eq_one_of_pos (by omega)]
    norm_num
  · simp
  · rw [Int.sign_eq_one_of_pos hgt, Int.sign_eq_neg_one_of_neg (by omega)]

theorem a_symm (k : ℕ) (hk : 0 < k) :
    let m_k : ℕ := (10 ^ k) / 2 - 1
    ∀ i : ℕ, i ≤ m_k → a (m_k - i) = a (m_k + i) := by
  intro m_k i hi
  let f : ℕ → ℤ := fun j => Int.sign ((o289411_S (5 * j) : ℤ) - (o289411_S j : ℤ))
  change ((Finset.range (m_k - i + 1)).sum f).toNat = ((Finset.range (m_k + i + 1)).sum f).toNat
  congr 1
  have h10k : 2 ∣ 10 ^ k := by
    rw [show k = (k - 1) + 1 by omega, pow_succ']
    exact dvd_mul_of_dvd_left (by decide) _
  have h10ge : 10 ≤ 10 ^ k := by
    calc 10 = 10 ^ 1 := (pow_one 10).symm
      _ ≤ 10 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have h2m : 2 * m_k + 1 = 10 ^ k - 1 := by
    have hdiv := Nat.mul_div_cancel' h10k
    dsimp only [m_k]
    omega
  have hanti : ∀ j : ℕ, j < 10 ^ k → f (10 ^ k - 1 - j) = -f j := by
    intro j hj
    dsimp only [f]
    have h1 := o289411_S_complement_nines k j hj
    have h5 := o289411_S_five_complement k hk j hj
    have hneg : ((o289411_S (5 * (10 ^ k - 1 - j)) : ℤ) - (o289411_S (10 ^ k - 1 - j) : ℤ)) =
        -((o289411_S (5 * j) : ℤ) - (o289411_S j : ℤ)) := by omega
    rw [hneg, o289411_sign_neg]
  have hsplit : (Finset.range (m_k + i + 1)).sum f =
      (Finset.range (m_k - i + 1)).sum f + (Finset.Ico (m_k - i + 1) (m_k + i + 1)).sum f := by
    rw [← Finset.sum_union]
    · congr 1
      ext x
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
      omega
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2
      omega
  have hcancel : (Finset.Ico (m_k - i + 1) (m_k + i + 1)).sum f = 0 := by
    have hbij : (Finset.Ico (m_k - i + 1) (m_k + i + 1)).sum f =
        (Finset.Ico (m_k - i + 1) (m_k + i + 1)).sum (fun j => f (10 ^ k - 1 - j)) := by
      refine Finset.sum_bij (fun j _ => 10 ^ k - 1 - j) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_Ico] at hj ⊢; omega
      · intro j₁ hj₁ j₂ hj₂ heq; simp only [Finset.mem_Ico] at hj₁ hj₂; omega
      · intro j hj; simp only [Finset.mem_Ico] at hj
        exact ⟨10 ^ k - 1 - j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j hj; simp only [Finset.mem_Ico] at hj
        rw [show 10 ^ k - 1 - (10 ^ k - 1 - j) = j by omega]
    have hneg_sum : (Finset.Ico (m_k - i + 1) (m_k + i + 1)).sum (fun j => f (10 ^ k - 1 - j)) =
        -(Finset.Ico (m_k - i + 1) (m_k + i + 1)).sum f := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [Finset.mem_Ico] at hj
      exact hanti j (by omega)
    omega
  rw [hsplit, hcancel, add_zero]

end OpenProofs.OeisA289411
