import OpenProofs.Lib.HarmonicNumerators

/-! Leading-digit divisibility for harmonic numerators. -/
namespace OpenProofs.Lib.HarmonicNumerators
open Finset Erdos291

lemma h291g_L_factor (n : ℕ) {p : ℕ} (hp : p.Prime) :
    (L n).factorization p = Nat.log p n := by
  exact Nat.factorization_lcmUpto n hp

lemma h291g_quotient_dvd {n i p : ℕ} (hp : p.Prime) (hi : i ∈ Icc 1 n) :
    p ∣ L n / i ↔ ¬ p^(Nat.log p n) ∣ i := by
  have hi0 : i ≠ 0 := by have hh := mem_Icc.mp hi; omega
  have hiD := h291_dvd_L hi
  have hL0 := (h291_L_pos n).ne'
  have hQ0 : L n / i ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (h291_L_pos n) hiD)
    (Nat.pos_of_ne_zero hi0)).ne'
  rw [hp.dvd_iff_one_le_factorization hQ0, hp.pow_dvd_iff_le_factorization hi0,
    Nat.factorization_div hiD, Finsupp.tsub_apply, h291g_L_factor n hp]
  omega

lemma h291g_filtered_multiples (n q : ℕ) (hq : 0 < q) :
    (Icc 1 n).filter (fun j => q ∣ j) = (Icc 1 (n/q)).image (fun j => q*j) := by
  ext j
  constructor
  · intro hj
    obtain ⟨hjb,hjd⟩ := mem_filter.mp hj
    obtain ⟨k,rfl⟩ := hjd
    obtain ⟨hj1,hjn⟩ := mem_Icc.mp hjb
    apply mem_image.mpr
    refine ⟨k,mem_Icc.mpr ⟨by nlinarith,?_⟩,rfl⟩
    apply (Nat.le_div_iff_mul_le hq).mpr
    nlinarith
  · intro hj
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
    obtain ⟨hk1,hkn⟩ := mem_Icc.mp hk
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by nlinarith,?_⟩,dvd_mul_right q k⟩
    have hh := (Nat.le_div_iff_mul_le hq).mp hkn
    nlinarith

lemma h291g_scaled_L {n q : ℕ} (hq : 0 < q) (hqn : q ≤ n) :
    q * L (n/q) ∣ L n := by
  have hqD : q ∣ L n := h291_dvd_L (mem_Icc.mpr ⟨hq,hqn⟩)
  apply (Nat.dvd_div_iff_mul_dvd hqD).mp
  apply Finset.lcm_dvd
  intro j hj
  apply (Nat.dvd_div_iff_mul_dvd hqD).mpr
  apply h291_dvd_L
  obtain ⟨hj1,hjn⟩ := mem_Icc.mp hj
  have hh := (Nat.le_div_iff_mul_le hq).mp hjn
  exact mem_Icc.mpr ⟨by nlinarith,by nlinarith⟩

lemma h291g_reduce_numerator (n p : ℕ) (hp : p.Prime) (hpn : p ≤ n) :
    p ∣ a n ↔ p ∣ a (n / p^Nat.log p n) := by
  let e := Nat.log p n
  let q := p^e
  let k := n/q
  have hn0 : n ≠ 0 := by have hh := hp.pos; omega
  have hq0 : 0 < q := pow_pos hp.pos _
  have hqn : q ≤ n := Nat.pow_log_le_self p hn0
  have hqD := h291g_scaled_L hq0 hqn
  obtain ⟨c,hc⟩ := hqD
  have hqL : q ∣ L n := h291_dvd_L (mem_Icc.mpr ⟨hq0,hqn⟩)
  have hqexact : ¬ p ∣ L n / q := by
    rw [hp.dvd_iff_one_le_factorization
      ((Nat.div_pos (Nat.le_of_dvd (h291_L_pos n) hqL) hq0).ne'),
      Nat.factorization_div hqL, Finsupp.tsub_apply,h291g_L_factor n hp]
    simp [q,e,hp.factorization_pow]
  have hcnd : ¬ p ∣ c := by
    intro hpc
    apply hqexact
    have he : L n / q = L k*c := by
      rw [hc, mul_assoc, Nat.mul_div_right _ hq0]
    rw [he]
    exact dvd_mul_of_dvd_right hpc _
  have hmult : (∑ j ∈ (Icc 1 n).filter (fun j => q ∣ j), L n/j) = c*a k := by
    rw [h291g_filtered_multiples n q hq0,
      sum_image (fun x _ y _ hxy => by nlinarith)]
    calc
      (∑ j ∈ Icc 1 (n/q), L n/(q*j)) = ∑ j ∈ Icc 1 k, c*(L k/j) := by
        apply sum_congr rfl
        intro j hj
        calc
          L n/(q*j) = (q*(c*L k))/(q*j) := by rw [hc]; congr 1; ring
          _ = (c*L k)/j := Nat.mul_div_mul_left _ _ hq0
          _ = c*(L k/j) := Nat.mul_div_assoc c (h291_dvd_L hj)
      _ = c*a k := by rw [a,mul_sum]
  have hrest : p ∣ ∑ j ∈ (Icc 1 n).filter (fun j => ¬q ∣ j), L n/j := by
    apply dvd_sum
    intro j hj
    obtain ⟨hjb,hjnd⟩ := mem_filter.mp hj
    exact (h291g_quotient_dvd hp hjb).mpr hjnd
  have hsum := sum_filter_add_sum_filter_not (Icc 1 n)
    (fun j => q ∣ j) (fun j => L n/j)
  change p ∣ a n ↔ p ∣ a k
  rw [a,←hsum,hmult,Nat.dvd_add_left hrest,hp.dvd_mul]
  exact or_iff_right hcnd

lemma h291g_small_L_not_dvd (k p : ℕ) (hp : p.Prime) (hkp : k < p) :
    ¬p ∣ L k := by
  rw [hp.dvd_iff_one_le_factorization (h291_L_pos k).ne',h291g_L_factor k hp,
    Nat.log_of_lt hkp]
  omega

lemma h291g_harmonic_eq (k : ℕ) :
    (∑ i ∈ Icc 1 k, (1 : ℚ)/i) = (a k : ℚ)/L k := by
  rw [a,Nat.cast_sum,sum_div]
  apply sum_congr rfl
  intro i hi
  have hi0 : (i : ℚ) ≠ 0 := by
    have hh := mem_Icc.mp hi
    exact_mod_cast (by omega : i ≠ 0)
  have hL0 : (L k : ℚ) ≠ 0 := by exact_mod_cast (h291_L_pos k).ne'
  rw [Nat.cast_div (h291_dvd_L hi) hi0]
  field_simp

lemma h291g_small_num_dvd (k p : ℕ) (hp : p.Prime) (hkp : k < p) :
    p ∣ a k ↔ (p : ℤ) ∣ (∑ i ∈ Icc 1 k, (1 : ℚ)/i).num := by
  let H := ∑ i ∈ Icc 1 k, (1 : ℚ)/i
  have hH : H = (a k : ℚ)/L k := h291g_harmonic_eq k
  have hLn := h291g_small_L_not_dvd k p hp hkp
  have hden : H.den ∣ L k := by
    apply Int.natCast_dvd_natCast.mp
    rw [hH,Rat.natCast_div_eq_divInt]
    exact Rat.den_dvd _ _
  have hdennd : ¬ p ∣ H.den := fun hh => hLn (hh.trans hden)
  have hHpos : 0 ≤ H := Finset.sum_nonneg (fun _ _ => by positivity)
  have hHnum : (H.num.natAbs : ℚ)/H.den = H := by
    have hn : (H.num.natAbs : ℚ) = (H.num : ℚ) := by
      simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z : ℚ))
        (Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hHpos))
    rw [hn]
    exact Rat.num_div_den H
  have heR : (H.num.natAbs : ℚ)*L k = (a k : ℚ)*H.den := by
    have hh := hHnum.trans hH
    exact (div_eq_div_iff (by exact_mod_cast H.den_nz)
      (by exact_mod_cast (h291_L_pos k).ne')).mp hh
  have he : H.num.natAbs * L k = a k * H.den := by exact_mod_cast heR
  rw [Int.natCast_dvd]
  constructor
  · intro hh
    have hd : p ∣ H.num.natAbs*L k := by rw [he]; exact dvd_mul_of_dvd_left hh _
    exact (hp.dvd_mul.mp hd).resolve_right hLn
  · intro hh
    have hd : p ∣ a k*H.den := by rw [←he]; exact dvd_mul_of_dvd_left hh _
    exact (hp.dvd_mul.mp hd).resolve_right hdennd

lemma h291g_leading_digit (n p : ℕ) (hp : p.Prime) (hpn : p ≤ n) :
    let k := n / p^Nat.log p n
    p ∣ Nat.gcd (a n) (L n) ↔ (p : ℤ) ∣ (∑ i ∈ Icc 1 k, (1 : ℚ)/i).num := by
  dsimp only
  have hL : p ∣ L n := h291_dvd_L (mem_Icc.mpr ⟨hp.pos,hpn⟩)
  have hkp : n / p^Nat.log p n < p := by
    apply (Nat.div_lt_iff_lt_mul (pow_pos hp.pos _)).mpr
    have hh := Nat.lt_pow_succ_log_self hp.one_lt n
    simpa only [pow_succ,mul_comm] using hh
  rw [Nat.dvd_gcd_iff,and_iff_left hL,h291g_reduce_numerator n p hp hpn,
    h291g_small_num_dvd _ p hp hkp]

end OpenProofs.Lib.HarmonicNumerators
