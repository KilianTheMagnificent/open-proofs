import FormalConjectures.ErdosProblems.«291»

/-! Divisibility propagation for numerators with the common harmonic denominator. -/
namespace OpenProofs.Lib.HarmonicNumerators
open Finset
open Erdos291

lemma h291_dvd_L {n k : ℕ} (hk : k ∈ Icc 1 n) : k ∣ L n := by
  exact Finset.dvd_lcm hk

lemma h291_L_pos (n : ℕ) : 0 < L n := by
  apply Nat.pos_of_ne_zero
  rw [L, Finset.lcm_ne_zero_iff]
  intro k hk
  have hh := mem_Icc.mp hk
  omega

lemma h291_scaled_lcm_dvd {p n : ℕ} (hp : 0 < p) (hn : 0 < n) :
    p * L n ∣ L (p*n) := by
  have hpd : p ∣ L (p*n) := h291_dvd_L (by
    apply mem_Icc.mpr
    constructor
    · omega
    · nlinarith)
  apply (Nat.dvd_div_iff_mul_dvd hpd).mp
  apply Finset.lcm_dvd
  intro j hj
  apply (Nat.dvd_div_iff_mul_dvd hpd).mpr
  apply h291_dvd_L
  obtain ⟨hj1,hjn⟩ := mem_Icc.mp hj
  apply mem_Icc.mpr
  constructor <;> nlinarith

lemma h291_multiples {p n : ℕ} (hp : 0 < p) :
    (Icc 1 (p*n)).filter (fun j => p ∣ j) = (Icc 1 n).image (fun j => p*j) := by
  ext j
  constructor
  · intro hj
    obtain ⟨hjb,hjd⟩ := mem_filter.mp hj
    obtain ⟨k,rfl⟩ := hjd
    obtain ⟨hj1,hjn⟩ := mem_Icc.mp hjb
    apply mem_image.mpr
    refine ⟨k, ?_, rfl⟩
    apply mem_Icc.mpr
    constructor <;> nlinarith
  · intro hj
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
    obtain ⟨hk1,hkn⟩ := mem_Icc.mp hk
    apply mem_filter.mpr
    refine ⟨?_, dvd_mul_right p k⟩
    apply mem_Icc.mpr
    constructor <;> nlinarith

lemma h291_prime_propagation {p n : ℕ} (hp : p.Prime) (hn : 0 < n)
    (ha : p ∣ a n) : p ∣ a (p*n) := by
  obtain ⟨c,hc⟩ := h291_scaled_lcm_dvd hp.pos hn
  have hpd : p ∣ L (p*n) := h291_dvd_L (by
    apply mem_Icc.mpr
    constructor
    · exact hp.one_lt.le
    · nlinarith [hp.pos])
  have hsum : ∑ j ∈ (Icc 1 (p*n)).filter (fun j => p ∣ j), L (p*n)/j =
      c * a n := by
    rw [h291_multiples hp.pos, sum_image (fun x _ y _ hxy => by nlinarith [hp.pos])]
    calc
      (∑ j ∈ Icc 1 n, L (p*n)/(p*j)) = ∑ j ∈ Icc 1 n, c*(L n/j) := by
        apply sum_congr rfl
        intro j hj
        calc
          L (p*n)/(p*j) = (p*(c*L n))/(p*j) := by rw [hc]; congr 1; ring
          _ = (c*L n)/j := Nat.mul_div_mul_left _ _ hp.pos
          _ = c*(L n/j) := Nat.mul_div_assoc c (h291_dvd_L hj)
      _ = c*a n := by rw [a, mul_sum]
  rw [a, ← sum_filter_add_sum_filter_not (Icc 1 (p*n))
    (fun j => p ∣ j) (fun j => L (p*n)/j)]
  apply dvd_add
  · rw [hsum]
    exact dvd_mul_of_dvd_right ha c
  · apply Finset.dvd_sum
    intro j hj
    obtain ⟨hjb,hjnd⟩ := mem_filter.mp hj
    have hd := h291_dvd_L hjb
    have hh : p ∣ (L (p*n)/j)*j := by rwa [Nat.div_mul_cancel hd]
    exact (hp.dvd_mul.mp hh).resolve_right hjnd

lemma h291_three_dvd_scaled_two (k : ℕ) : 3 ∣ a (2*3^k) := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hstep := h291_prime_propagation (by decide : Nat.Prime 3)
      (by positivity : 0 < 2*3^k) ih
    have he : 3*(2*3^k) = 2*3^(k+1) := by rw [pow_succ]; ring
    simpa only [he] using hstep

lemma h291_infinitely_many : {n : ℕ | Nat.gcd (a n) (L n) > 1}.Infinite := by
  apply Set.infinite_iff_exists_gt.mpr
  intro N
  refine ⟨2*3^(N+1), ?_, ?_⟩
  · change 1 < Nat.gcd (a (2*3^(N+1))) (L (2*3^(N+1)))
    have hpow : 0 < 3^N := by positivity
    have hn : 3 ≤ 2*3^(N+1) := by rw [pow_succ]; nlinarith
    have hL : 3 ∣ L (2*3^(N+1)) := h291_dvd_L (mem_Icc.mpr ⟨by decide,hn⟩)
    have hd := Nat.dvd_gcd (h291_three_dvd_scaled_two (N+1)) hL
    have hpos := Nat.gcd_pos_of_pos_right (a (2*3^(N+1))) (h291_L_pos (2*3^(N+1)))
    have hh := Nat.le_of_dvd hpos hd
    omega
  · have hp : N+1 < 3^(N+1) := Nat.lt_pow_self (by decide)
    omega

end OpenProofs.Lib.HarmonicNumerators
