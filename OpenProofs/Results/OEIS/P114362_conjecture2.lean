import FormalConjectures.OEIS.«114362»

/-!
# `OeisA114362.conjecture2`

Upstream: `OeisA114362.conjecture2` (category research solved), `FormalConjectures/OEIS/114362.lean` line 105.
Proof idea: For `n ≥ 2`, write `(riemannZeta n).re = ∑' k, 1 / (k + 1)^n` and
`(riemannZeta (2 * n)).re = ∑' k, 1 / (k + 1)^(2 * n)`. Split the first sum after `k = 9`
(giving `1 + a + r₁` with `0 ≤ r₁ ≤ 13 / 11^n`) and the second after `k = 2`
(giving `1 + u^2 + v^2 + r₂` with `0 ≤ r₂ ≤ 6 / 11^n`), where `u = 2⁻ⁿ, v = 3⁻ⁿ, w = 5⁻ⁿ, z = 7⁻ⁿ`,
`S = u + v + w + z`, and `a = S + e` with `e = u^2 + u*v + u^3 + v^2 + u*w`. Writing
`(1 - t n) / (1 + t n) - S = ((ζ(n)^2 - ζ(2n)) - S * (ζ(n)^2 + ζ(2n))) / (ζ(n)^2 + ζ(2n))`,
the polynomial numerator factors cleanly as
`-(2*u*z + 2*v*w + 2*v*z + w^2 + 2*w*z + z^2) + e^2 - u * (2*u*c + c^2 + v^2) - d * (a^2 + u^2 + v^2)`
where `d = v + w + z` and `c = d + e`, which is bounded in absolute value by `365 / 11^n`.
Together with the tail error and `ζ(n)^2 + ζ(2n) ≥ 2`, this yields
`|(1 - t n) / (1 + t n) - S| ≤ 841 / 11^n` for all `n ≥ 2`.
-/

open scoped Nat Real
open Filter
open Complex
open OeisA114362

namespace OpenProofs.OeisA114362

private lemma o114362_zeta_re_eq_tsum (m : ℕ) (hm : 2 ≤ m) :
    (riemannZeta (m : ℂ)).re = ∑' k : ℕ, (1 : ℝ) / ((k + 1 : ℝ) ^ m) := by
  have hre : (1 : ℝ) < ((m : ℂ)).re := by
    simp only [Complex.natCast_re]
    exact_mod_cast (by omega : 1 < m)
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hre]
  have hsum_c : Summable (fun k : ℕ => (1 : ℂ) / ((k : ℂ) + 1) ^ (m : ℂ)) := by
    have h0 : Summable (fun n : ℕ => (1 : ℂ) / (n : ℂ) ^ (m : ℂ)) :=
      Complex.summable_one_div_nat_cpow.mpr hre
    have h1 := (summable_nat_add_iff 1).mpr h0
    simpa [Nat.cast_add, Nat.cast_one] using h1
  rw [Complex.re_tsum hsum_c]
  congr 1
  ext k
  have hcast :
      (1 : ℂ) / ((k : ℂ) + 1) ^ (m : ℂ) = (((1 : ℝ) / ((k + 1 : ℝ) ^ m) : ℝ) : ℂ) := by
    rw [Complex.cpow_natCast]
    push_cast
    rfl
  rw [hcast, Complex.ofReal_re]

private lemma o114362_summable_pow (m : ℕ) (hm : 2 ≤ m) :
    Summable (fun k : ℕ => (1 : ℝ) / ((k + 1 : ℝ) ^ m)) := by
  have h0 : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ m) :=
    Real.summable_one_div_nat_pow.mpr (by omega)
  have h1 := (summable_nat_add_iff 1).mpr h0
  simpa [Nat.cast_add, Nat.cast_one] using h1

private lemma o114362_tail_bound (N m : ℕ) (hN : 2 ≤ N) (hm : 2 ≤ m) :
    ∑' k : ℕ, (1 : ℝ) / (((k + N : ℕ) + 1 : ℝ) ^ m) ≤
      (((N + 1 : ℕ) : ℝ) ^ 2 / (N : ℝ)) * (1 / ((N + 1 : ℕ) : ℝ) ^ m) := by
  set M : ℕ := N + 1
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hsum_lhs : Summable (fun k : ℕ => (1 : ℝ) / (((k + N : ℕ) + 1 : ℝ) ^ m)) := by
    have h1 := (summable_nat_add_iff N).mpr (o114362_summable_pow m hm)
    simpa [Nat.cast_add, add_assoc] using h1
  let tele : ℕ → ℝ := fun k => 1 / ((k + N : ℕ) : ℝ) - 1 / ((k + N + 1 : ℕ) : ℝ)
  have hhas_tele : HasSum tele (1 / (N : ℝ)) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg]
    · have hpart : ∀ K : ℕ, ∑ k ∈ Finset.range K, tele k =
          1 / (N : ℝ) - 1 / ((K + N : ℕ) : ℝ) := by
        intro K
        induction K with
        | zero => simp
        | succ K ih =>
          rw [Finset.sum_range_succ, ih]
          dsimp only [tele]
          have h1 : (K + 1 + N : ℕ) = K + N + 1 := by omega
          rw [h1]
          ring
      simp_rw [hpart]
      have hzero : Tendsto (fun K : ℕ => (1 : ℝ) / ((K + N : ℕ) : ℝ)) atTop (nhds 0) := by
        have ht : Tendsto (fun K : ℕ => ((K + N : ℕ) : ℝ)) atTop atTop :=
          tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat N)
        exact tendsto_const_nhds.div_atTop ht
      simpa using tendsto_const_nhds.sub hzero
    · intro k
      dsimp only [tele]
      have h1 : (0 : ℝ) < ((k + N : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k + N)
      have h2 : ((k + N : ℕ) : ℝ) ≤ ((k + N + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : k + N ≤ k + N + 1)
      have hle := one_div_le_one_div_of_le h1 h2
      linarith
  have hhas_rhs : HasSum (fun k : ℕ => (1 / (M : ℝ) ^ (m - 2)) * tele k)
      ((1 / (M : ℝ) ^ (m - 2)) * (1 / (N : ℝ))) := hhas_tele.mul_left _
  have hle_pt : ∀ k : ℕ, (1 : ℝ) / (((k + N : ℕ) + 1 : ℝ) ^ m) ≤
      (1 / (M : ℝ) ^ (m - 2)) * tele k := by
    intro k
    have hkn_pos : (0 : ℝ) < ((k + N : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k + N)
    have hkn1_pos : (0 : ℝ) < ((k + N + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k + N + 1)
    have htele_eq : tele k = 1 / (((k + N : ℕ) : ℝ) * ((k + N + 1 : ℕ) : ℝ)) := by
      dsimp only [tele]
      have hdiff : ((k + N + 1 : ℕ) : ℝ) = ((k + N : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [hdiff]
      have h1 : ((k + N : ℕ) : ℝ) ≠ 0 := hkn_pos.ne'
      have h2 : ((k + N : ℕ) : ℝ) + 1 ≠ 0 := by linarith
      field_simp
      ring
    rw [htele_eq]
    have hcast_eq : (((k + N : ℕ) + 1 : ℝ)) = ((k + N + 1 : ℕ) : ℝ) := by push_cast; rfl
    rw [hcast_eq]
    have hpow_ge : (M : ℝ) ^ (m - 2) * (((k + N : ℕ) : ℝ) * ((k + N + 1 : ℕ) : ℝ)) ≤
        ((k + N + 1 : ℕ) : ℝ) ^ m := by
      have hm_split : m = (m - 2) + 2 := by omega
      conv_rhs => rw [hm_split, pow_add, sq]
      have h1 : (M : ℝ) ^ (m - 2) ≤ ((k + N + 1 : ℕ) : ℝ) ^ (m - 2) :=
        pow_le_pow_left₀ (le_of_lt hM_pos) (by exact_mod_cast (by omega : M ≤ k + N + 1)) _
      have h2 : ((k + N : ℕ) : ℝ) * ((k + N + 1 : ℕ) : ℝ) ≤
          ((k + N + 1 : ℕ) : ℝ) * ((k + N + 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : k + N ≤ k + N + 1)) (le_of_lt hkn1_pos)
      exact mul_le_mul h1 h2 (by positivity) (by positivity)
    rw [one_div_mul_one_div]
    exact one_div_le_one_div_of_le (by positivity) hpow_ge
  have htsum_le := hsum_lhs.tsum_le_tsum hle_pt hhas_rhs.summable
  rw [hhas_rhs.tsum_eq] at htsum_le
  have heq : (1 / (M : ℝ) ^ (m - 2)) * (1 / (N : ℝ)) =
      ((M : ℝ) ^ 2 / (N : ℝ)) * (1 / (M : ℝ) ^ m) := by
    have hm_split : m = (m - 2) + 2 := by omega
    conv_rhs => rw [hm_split, pow_add]
    have h1 : (M : ℝ) ^ (m - 2) ≠ 0 := pow_ne_zero _ hM_pos.ne'
    have h2 : (M : ℝ) ^ 2 ≠ 0 := pow_ne_zero _ hM_pos.ne'
    have h3 : (N : ℝ) ≠ 0 := hN_pos.ne'
    field_simp
  linarith

private lemma o114362_poly_identity (u v w z : ℝ) :
    let S := u + v + w + z
    let e := u ^ 2 + u * v + u ^ 3 + v ^ 2 + u * w
    let d := v + w + z
    let c := d + e
    let a := S + e
    ((1 + a) ^ 2 - (1 + u ^ 2 + v ^ 2)) - S * ((1 + a) ^ 2 + (1 + u ^ 2 + v ^ 2)) =
      -(2 * u * z + 2 * v * w + 2 * v * z + w ^ 2 + 2 * w * z + z ^ 2) +
        e ^ 2 - u * (2 * u * c + c ^ 2 + v ^ 2) - d * (a ^ 2 + u ^ 2 + v ^ 2) := by
  intro S e d c a
  have h1 : ((1 + a) ^ 2 - (1 + u ^ 2 + v ^ 2)) - S * ((1 + a) ^ 2 + (1 + u ^ 2 + v ^ 2)) =
      (2 * e - u ^ 2 - v ^ 2 - S ^ 2) + e ^ 2 - S * (a ^ 2 + u ^ 2 + v ^ 2) := by
    have ha : a = S + e := rfl
    rw [ha]; ring
  have h2 : 2 * e - u ^ 2 - v ^ 2 - S ^ 2 =
      2 * u ^ 3 - (2 * u * z + 2 * v * w + 2 * v * z + w ^ 2 + 2 * w * z + z ^ 2) := by
    dsimp only [e, S]; ring
  have h3 : 2 * u ^ 3 - S * (a ^ 2 + u ^ 2 + v ^ 2) =
      -u * (2 * u * c + c ^ 2 + v ^ 2) - d * (a ^ 2 + u ^ 2 + v ^ 2) := by
    have hS : S = u + d := by dsimp only [S, d]; ring
    have ha : a = u + c := by dsimp only [a, S, d, c]; ring
    conv_lhs => rw [hS, ha]
    conv_rhs => rw [ha]
    ring
  linarith

private lemma o114362_poly_bound_aux {u v w z b S e d c : ℝ}
    (hu0 : 0 ≤ u) (hv0 : 0 ≤ v) (hw0 : 0 ≤ w) (hz0 : 0 ≤ z)
    (hvu : v ≤ u) (he0 : 0 ≤ e) (he_le : e ≤ 5 * u ^ 2)
    (hd0 : 0 ≤ d) (hd_le : d ≤ 3 * v) (hc0 : 0 ≤ c) (hc_le : c ≤ 8 * v)
    (hSe0 : 0 ≤ S + e) (hSe_le : S + e ≤ 9 * u)
    (h_u4 : u ^ 4 ≤ b) (h_u2v : u ^ 2 * v ≤ b) (h_uv2 : u * v ^ 2 ≤ b)
    (h_uz : u * z ≤ b) (h_vw : v * w ≤ b) (h_vz : v * z ≤ b)
    (h_w2 : w ^ 2 ≤ b) (h_wz : w * z ≤ b) (h_z2 : z ^ 2 ≤ b) :
    |-(2 * u * z + 2 * v * w + 2 * v * z + w ^ 2 + 2 * w * z + z ^ 2) +
      e ^ 2 - u * (2 * u * c + c ^ 2 + v ^ 2) - d * ((S + e) ^ 2 + u ^ 2 + v ^ 2)| ≤ 365 * b := by
  have hterm1 : 0 ≤ 2 * u * z + 2 * v * w + 2 * v * z + w ^ 2 + 2 * w * z + z ^ 2 := by positivity
  have hterm1_le : 2 * u * z + 2 * v * w + 2 * v * z + w ^ 2 + 2 * w * z + z ^ 2 ≤ 10 * b := by
    linarith
  have he2_le : e ^ 2 ≤ 25 * b := by
    have h1 : e ^ 2 ≤ (5 * u ^ 2) ^ 2 := by
      rw [sq, sq]; exact mul_le_mul he_le he_le he0 (by positivity)
    have h2 : (5 * u ^ 2) ^ 2 = 25 * u ^ 4 := by ring
    linarith
  have huc_le : u * (2 * u * c + c ^ 2 + v ^ 2) ≤ 81 * b := by
    have h1 : 2 * u ^ 2 * c ≤ 16 * (u ^ 2 * v) := by
      have := mul_le_mul_of_nonneg_left hc_le (by positivity : 0 ≤ 2 * u ^ 2)
      linarith
    have hc2 : c ^ 2 ≤ 64 * v ^ 2 := by
      have := mul_le_mul hc_le hc_le hc0 (by positivity : 0 ≤ 8 * v)
      have hsq : (8 * v) * (8 * v) = 64 * v ^ 2 := by ring
      rw [sq]; linarith
    have h2 : u * c ^ 2 ≤ 64 * (u * v ^ 2) := by
      have := mul_le_mul_of_nonneg_left hc2 hu0
      linarith
    have h3 : u * (2 * u * c + c ^ 2 + v ^ 2) = 2 * u ^ 2 * c + u * c ^ 2 + u * v ^ 2 := by ring
    linarith
  have hda_le : d * ((S + e) ^ 2 + u ^ 2 + v ^ 2) ≤ 249 * b := by
    have hSe2 : (S + e) ^ 2 ≤ 81 * u ^ 2 := by
      have := mul_le_mul hSe_le hSe_le hSe0 (by positivity : 0 ≤ 9 * u)
      have hsq : (9 * u) * (9 * u) = 81 * u ^ 2 := by ring
      rw [sq]; linarith
    have hv2 : v ^ 2 ≤ u ^ 2 := by
      rw [sq, sq]; exact mul_le_mul hvu hvu hv0 hu0
    have ha2 : (S + e) ^ 2 + u ^ 2 + v ^ 2 ≤ 83 * u ^ 2 := by linarith
    have hmul : d * ((S + e) ^ 2 + u ^ 2 + v ^ 2) ≤ (3 * v) * (83 * u ^ 2) :=
      mul_le_mul hd_le ha2 (by positivity) (by positivity)
    have hmul_eq : (3 * v) * (83 * u ^ 2) = 249 * (u ^ 2 * v) := by ring
    linarith
  have huc_nn : 0 ≤ u * (2 * u * c + c ^ 2 + v ^ 2) := by positivity
  have hda_nn : 0 ≤ d * ((S + e) ^ 2 + u ^ 2 + v ^ 2) := by positivity
  have he2_nn : 0 ≤ e ^ 2 := sq_nonneg e
  rw [abs_le]
  constructor <;> linarith

private lemma o114362_poly_bound {u v w z b : ℝ}
    (hu0 : 0 ≤ u) (hv0 : 0 ≤ v) (hw0 : 0 ≤ w) (hz0 : 0 ≤ z)
    (hvu : v ≤ u) (hwv : w ≤ v) (hzw : z ≤ w)
    (hu2v : u ^ 2 ≤ v)
    (h_u4 : u ^ 4 ≤ b) (h_u2v : u ^ 2 * v ≤ b) (h_uv2 : u * v ^ 2 ≤ b)
    (h_uz : u * z ≤ b) (h_vw : v * w ≤ b) (h_vz : v * z ≤ b)
    (h_w2 : w ^ 2 ≤ b) (h_wz : w * z ≤ b) (h_z2 : z ^ 2 ≤ b) :
    let S := u + v + w + z
    let a := u + v + u ^ 2 + w + u * v + z + u ^ 3 + v ^ 2 + u * w
    |((1 + a) ^ 2 - (1 + u ^ 2 + v ^ 2)) - S * ((1 + a) ^ 2 + (1 + u ^ 2 + v ^ 2))| ≤ 365 * b := by
  intro S a
  have ha_eq : a = S + (u ^ 2 + u * v + u ^ 3 + v ^ 2 + u * w) := by dsimp only [a, S]; ring
  rw [ha_eq, o114362_poly_identity u v w z]
  have hu1 : u ≤ 1 := by nlinarith
  have he_nn : 0 ≤ u ^ 2 + u * v + u ^ 3 + v ^ 2 + u * w := by positivity
  have hd_nn : 0 ≤ v + w + z := by positivity
  have hc_nn : 0 ≤ (v + w + z) + (u ^ 2 + u * v + u ^ 3 + v ^ 2 + u * w) := by positivity
  have he_le : u ^ 2 + u * v + u ^ 3 + v ^ 2 + u * w ≤ 5 * u ^ 2 := by
    have h1 : u * v ≤ u ^ 2 := by simpa [sq] using mul_le_mul_of_nonneg_left hvu hu0
    have h2 : u ^ 3 ≤ u ^ 2 := by nlinarith
    have h3 : v ^ 2 ≤ u ^ 2 := by rw [sq, sq]; exact mul_le_mul hvu hvu hv0 hu0
    have h4 : u * w ≤ u ^ 2 := by simpa [sq] using mul_le_mul_of_nonneg_left (le_trans hwv hvu) hu0
    linarith
  have hd_le : v + w + z ≤ 3 * v := by linarith
  have hc_le : (v + w + z) + (u ^ 2 + u * v + u ^ 3 + v ^ 2 + u * w) ≤ 8 * v := by linarith
  have hSe_nn : 0 ≤ S + (u ^ 2 + u * v + u ^ 3 + v ^ 2 + u * w) := by dsimp only [S]; positivity
  have hSe_le : S + (u ^ 2 + u * v + u ^ 3 + v ^ 2 + u * w) ≤ 9 * u := by
    have hS_le : S ≤ 4 * u := by dsimp only [S]; linarith
    have he_u : u ^ 2 + u * v + u ^ 3 + v ^ 2 + u * w ≤ 5 * u := by nlinarith
    linarith
  exact o114362_poly_bound_aux hu0 hv0 hw0 hz0 hvu he_nn he_le hd_nn hd_le hc_nn hc_le
    hSe_nn hSe_le h_u4 h_u2v h_uv2 h_uz h_vw h_vz h_w2 h_wz h_z2

private lemma o114362_step_bound {Z1 Z2 a r1 r2 u v w z b : ℝ}
    (hZ1 : Z1 = 1 + a + r1) (hZ2 : Z2 = 1 + u ^ 2 + v ^ 2 + r2)
    (ha0 : 0 ≤ a) (ha9 : a ≤ 9) (hr1_0 : 0 ≤ r1) (hr1_le : r1 ≤ 13 * b)
    (hr2_0 : 0 ≤ r2) (hr2_le : r2 ≤ 6 * b) (hb1 : b ≤ 1)
    (hu0 : 0 ≤ u) (hv0 : 0 ≤ v) (hw0 : 0 ≤ w) (hz0 : 0 ≤ z)
    (hu1 : u ≤ 1) (hv1 : v ≤ 1) (hw1 : w ≤ 1) (hz1 : z ≤ 1)
    (hpoly : |((1 + a) ^ 2 - (1 + u ^ 2 + v ^ 2)) -
      (u + v + w + z) * ((1 + a) ^ 2 + (1 + u ^ 2 + v ^ 2))| ≤ 365 * b) :
    |(1 - Z2 / Z1 ^ 2) / (1 + Z2 / Z1 ^ 2) - (u + v + w + z)| ≤ 841 * b := by
  set S := u + v + w + z
  have hZ1_ge1 : 1 ≤ Z1 := by linarith
  have hZ2_ge1 : 1 ≤ Z2 := by
    have : 0 ≤ u ^ 2 + v ^ 2 := by positivity
    linarith
  have hden_ge2 : 2 ≤ Z1 ^ 2 + Z2 := by nlinarith
  have ht_eq : (1 - Z2 / Z1 ^ 2) / (1 + Z2 / Z1 ^ 2) - S =
      ((Z1 ^ 2 - Z2) - S * (Z1 ^ 2 + Z2)) / (Z1 ^ 2 + Z2) := by
    have hZ1_ne : Z1 ^ 2 ≠ 0 := by positivity
    have hden_ne : Z1 ^ 2 + Z2 ≠ 0 := by linarith
    have h1t_ne : 1 + Z2 / Z1 ^ 2 ≠ 0 := by
      have : 0 < Z2 / Z1 ^ 2 := by positivity
      linarith
    field_simp
  rw [ht_eq, abs_div, abs_of_pos (by linarith : 0 < Z1 ^ 2 + Z2)]
  have hdiv_le : |(Z1 ^ 2 - Z2) - S * (Z1 ^ 2 + Z2)| / (Z1 ^ 2 + Z2) ≤
      |(Z1 ^ 2 - Z2) - S * (Z1 ^ 2 + Z2)| / 2 :=
    div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) hden_ge2
  have hnum_split : (Z1 ^ 2 - Z2) - S * (Z1 ^ 2 + Z2) =
      (((1 + a) ^ 2 - (1 + u ^ 2 + v ^ 2)) - S * ((1 + a) ^ 2 + (1 + u ^ 2 + v ^ 2))) +
        ((1 - S) * (2 * (1 + a) * r1 + r1 ^ 2) - (1 + S) * r2) := by
    rw [hZ1, hZ2]; ring
  have hS_nn : 0 ≤ S := by dsimp only [S]; positivity
  have hS_le : S ≤ 4 := by dsimp only [S]; linarith
  have hr1_le13 : r1 ≤ 13 := by linarith
  have hterm1 : |1 - S| ≤ 3 := by rw [abs_le]; constructor <;> linarith
  have hterm2 : 0 ≤ 2 * (1 + a) * r1 + r1 ^ 2 := by positivity
  have hterm2_le : 2 * (1 + a) * r1 + r1 ^ 2 ≤ 33 * r1 := by nlinarith
  have habs1 : |(1 - S) * (2 * (1 + a) * r1 + r1 ^ 2)| ≤ 99 * r1 := by
    rw [abs_mul, abs_of_nonneg hterm2]
    have := mul_le_mul hterm1 hterm2_le hterm2 (by norm_num)
    linarith
  have habs2 : |(1 + S) * r2| ≤ 5 * r2 := by
    rw [abs_of_nonneg (by positivity)]
    nlinarith
  have hrem : |(1 - S) * (2 * (1 + a) * r1 + r1 ^ 2) - (1 + S) * r2| ≤ 1317 * b := by
    have := abs_sub ((1 - S) * (2 * (1 + a) * r1 + r1 ^ 2)) ((1 + S) * r2)
    linarith
  have htot : |(Z1 ^ 2 - Z2) - S * (Z1 ^ 2 + Z2)| ≤ 1682 * b := by
    rw [hnum_split]
    exact le_trans (abs_add_le _ _) (by linarith)
  linarith

theorem conjecture2 :
    (fun n : ℕ => (1 - t n) / (1 + t n) -
      (1 / (2:ℝ)^n + 1 / (3:ℝ)^n + 1 / (5:ℝ)^n + 1 / (7:ℝ)^n))
      =O[atTop] (fun n : ℕ => 1 / (11:ℝ)^n) := by
  refine Asymptotics.IsBigO.of_bound 841 ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 1 / (11 : ℝ) ^ n)]
  set u : ℝ := 1 / (2 : ℝ) ^ n
  set v : ℝ := 1 / (3 : ℝ) ^ n
  set w : ℝ := 1 / (5 : ℝ) ^ n
  set z : ℝ := 1 / (7 : ℝ) ^ n
  set b : ℝ := 1 / (11 : ℝ) ^ n
  set a : ℝ := u + v + u ^ 2 + w + u * v + z + u ^ 3 + v ^ 2 + u * w
  set Z1 : ℝ := (riemannZeta (n : ℂ)).re
  set Z2 : ℝ := (riemannZeta (2 * (n : ℂ))).re
  have hZ1_tsum : Z1 = ∑' k : ℕ, (1 : ℝ) / ((k + 1 : ℝ) ^ n) :=
    o114362_zeta_re_eq_tsum n hn
  have hZ2_tsum : Z2 = ∑' k : ℕ, (1 : ℝ) / ((k + 1 : ℝ) ^ (2 * n)) := by
    have hcast : (2 * (n : ℂ)) = ((2 * n : ℕ) : ℂ) := by push_cast; rfl
    dsimp only [Z2]
    rw [hcast]
    exact o114362_zeta_re_eq_tsum (2 * n) (by omega)
  let r1 : ℝ := ∑' k : ℕ, (1 : ℝ) / (((k + 10 : ℕ) + 1 : ℝ) ^ n)
  let r2 : ℝ := ∑' k : ℕ, (1 : ℝ) / (((k + 3 : ℕ) + 1 : ℝ) ^ (2 * n))
  have hZ1_split : Z1 = 1 + a + r1 := by
    rw [hZ1_tsum, ← (o114362_summable_pow n hn).sum_add_tsum_nat_add 10]
    have htail : (∑' k : ℕ, (1 : ℝ) / (((k + 10 : ℕ) : ℝ) + 1) ^ n) = r1 := rfl
    rw [htail]
    have hfin : ∑ k ∈ Finset.range 10, (1 : ℝ) / ((k + 1 : ℝ) ^ n) = 1 + a := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      dsimp only [a, u, v, w, z]
      have h4 : (4 : ℝ) ^ n = ((2 : ℝ) ^ n) ^ 2 := by rw [← pow_mul, mul_comm n 2, pow_mul]; norm_num
      have h6 : (6 : ℝ) ^ n = (2 : ℝ) ^ n * (3 : ℝ) ^ n := by rw [← mul_pow]; norm_num
      have h8 : (8 : ℝ) ^ n = ((2 : ℝ) ^ n) ^ 3 := by rw [← pow_mul, mul_comm n 3, pow_mul]; norm_num
      have h9 : (9 : ℝ) ^ n = ((3 : ℝ) ^ n) ^ 2 := by rw [← pow_mul, mul_comm n 2, pow_mul]; norm_num
      have h10 : (10 : ℝ) ^ n = (2 : ℝ) ^ n * (5 : ℝ) ^ n := by rw [← mul_pow]; norm_num
      norm_num
      rw [h4, h6, h8, h9, h10]
      ring
    rw [hfin]
  have hZ2_split : Z2 = 1 + u ^ 2 + v ^ 2 + r2 := by
    rw [hZ2_tsum, ← (o114362_summable_pow (2 * n) (by omega)).sum_add_tsum_nat_add 3]
    have htail : (∑' k : ℕ, (1 : ℝ) / (((k + 3 : ℕ) : ℝ) + 1) ^ (2 * n)) = r2 := rfl
    rw [htail]
    have hfin : ∑ k ∈ Finset.range 3, (1 : ℝ) / ((k + 1 : ℝ) ^ (2 * n)) = 1 + u ^ 2 + v ^ 2 := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      dsimp only [u, v]
      have h22 : (2 : ℝ) ^ (2 * n) = ((2 : ℝ) ^ n) ^ 2 := by rw [mul_comm 2 n, pow_mul]
      have h32 : (3 : ℝ) ^ (2 * n) = ((3 : ℝ) ^ n) ^ 2 := by rw [mul_comm 2 n, pow_mul]
      norm_num
      rw [h22, h32]
    rw [hfin]
  have hr1_nn : 0 ≤ r1 := tsum_nonneg fun k => by positivity
  have hr2_nn : 0 ≤ r2 := tsum_nonneg fun k => by positivity
  have hr1_le : r1 ≤ 13 * b := by
    have htb := o114362_tail_bound 10 n (by norm_num) hn
    have hnum : (((10 + 1 : ℕ) : ℝ) ^ 2 / (10 : ℝ)) ≤ 13 := by norm_num
    have h11 : (1 : ℝ) / ((10 + 1 : ℕ) : ℝ) ^ n = b := by dsimp only [b]; norm_num
    rw [h11] at htb
    exact le_trans htb (mul_le_mul_of_nonneg_right hnum (by positivity))
  have hr2_le : r2 ≤ 6 * b := by
    have htb := o114362_tail_bound 3 (2 * n) (by norm_num) (by omega)
    have hnum : (((3 + 1 : ℕ) : ℝ) ^ 2 / (3 : ℝ)) ≤ 6 := by norm_num
    have h16 : (1 : ℝ) / ((3 + 1 : ℕ) : ℝ) ^ (2 * n) ≤ b := by
      dsimp only [b]
      apply one_div_le_one_div_of_le (by positivity)
      have h4 : ((3 + 1 : ℕ) : ℝ) ^ (2 * n) = (16 : ℝ) ^ n := by rw [pow_mul]; norm_num
      rw [h4]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) n
    exact le_trans htb (mul_le_mul hnum h16 (by positivity) (by norm_num))
  have hpow_mono : ∀ {c d : ℝ}, 0 < c → c ≤ d → 1 / d ^ n ≤ 1 / c ^ n := fun hc hcd =>
    one_div_le_one_div_of_le (pow_pos hc n) (pow_le_pow_left₀ (le_of_lt hc) hcd n)
  have hu0 : 0 ≤ u := by positivity
  have hv0 : 0 ≤ v := by positivity
  have hw0 : 0 ≤ w := by positivity
  have hz0 : 0 ≤ z := by positivity
  have hvu : v ≤ u := hpow_mono (by norm_num) (by norm_num)
  have hwv : w ≤ v := hpow_mono (by norm_num) (by norm_num)
  have hzw : z ≤ w := hpow_mono (by norm_num) (by norm_num)
  have hu1 : u ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)
  have hv1 : v ≤ 1 := le_trans hvu hu1
  have hw1 : w ≤ 1 := le_trans hwv hv1
  have hz1 : z ≤ 1 := le_trans hzw hw1
  have hb1 : b ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)
  have hu2v : u ^ 2 ≤ v := by
    have h4 : u ^ 2 = 1 / (4 : ℝ) ^ n := by dsimp only [u]; rw [one_div_pow, ← pow_mul, mul_comm n 2, pow_mul]; norm_num
    rw [h4]; exact hpow_mono (by norm_num) (by norm_num)
  have ha_nn : 0 ≤ a := by dsimp only [a]; positivity
  have ha_le : a ≤ 9 := by
    dsimp only [a]
    have : u ^ 2 ≤ 1 := by nlinarith
    have : u ^ 3 ≤ 1 := by nlinarith
    have : v ^ 2 ≤ 1 := by nlinarith
    have : u * v ≤ 1 := by nlinarith
    have : u * w ≤ 1 := by nlinarith
    linarith
  have hpoly : |((1 + a) ^ 2 - (1 + u ^ 2 + v ^ 2)) -
      (u + v + w + z) * ((1 + a) ^ 2 + (1 + u ^ 2 + v ^ 2))| ≤ 365 * b := by
    apply o114362_poly_bound hu0 hv0 hw0 hz0 hvu hwv hzw hu2v
    · have : u ^ 4 = 1 / (16 : ℝ) ^ n := by dsimp only [u]; rw [one_div_pow, ← pow_mul, mul_comm n 4, pow_mul]; norm_num
      rw [this]; exact hpow_mono (by norm_num) (by norm_num)
    · have : u ^ 2 * v = 1 / (12 : ℝ) ^ n := by dsimp only [u, v]; rw [one_div_pow, one_div_mul_one_div, ← pow_mul, mul_comm n 2, pow_mul, ← mul_pow]; norm_num
      rw [this]; exact hpow_mono (by norm_num) (by norm_num)
    · have : u * v ^ 2 = 1 / (18 : ℝ) ^ n := by dsimp only [u, v]; rw [one_div_pow, one_div_mul_one_div, ← pow_mul, mul_comm n 2, pow_mul, ← mul_pow]; norm_num
      rw [this]; exact hpow_mono (by norm_num) (by norm_num)
    · have : u * z = 1 / (14 : ℝ) ^ n := by dsimp only [u, z]; rw [one_div_mul_one_div, ← mul_pow]; norm_num
      rw [this]; exact hpow_mono (by norm_num) (by norm_num)
    · have : v * w = 1 / (15 : ℝ) ^ n := by dsimp only [v, w]; rw [one_div_mul_one_div, ← mul_pow]; norm_num
      rw [this]; exact hpow_mono (by norm_num) (by norm_num)
    · have : v * z = 1 / (21 : ℝ) ^ n := by dsimp only [v, z]; rw [one_div_mul_one_div, ← mul_pow]; norm_num
      rw [this]; exact hpow_mono (by norm_num) (by norm_num)
    · have : w ^ 2 = 1 / (25 : ℝ) ^ n := by dsimp only [w]; rw [one_div_pow, ← pow_mul, mul_comm n 2, pow_mul]; norm_num
      rw [this]; exact hpow_mono (by norm_num) (by norm_num)
    · have : w * z = 1 / (35 : ℝ) ^ n := by dsimp only [w, z]; rw [one_div_mul_one_div, ← mul_pow]; norm_num
      rw [this]; exact hpow_mono (by norm_num) (by norm_num)
    · have : z ^ 2 = 1 / (49 : ℝ) ^ n := by dsimp only [z]; rw [one_div_pow, ← pow_mul, mul_comm n 2, pow_mul]; norm_num
      rw [this]; exact hpow_mono (by norm_num) (by norm_num)
  have htd : t n = Z2 / Z1 ^ 2 := rfl
  rw [htd]
  exact o114362_step_bound hZ1_split hZ2_split ha_nn ha_le hr1_nn hr1_le hr2_nn hr2_le hb1
    hu0 hv0 hw0 hz0 hu1 hv1 hw1 hz1 hpoly

end OpenProofs.OeisA114362
