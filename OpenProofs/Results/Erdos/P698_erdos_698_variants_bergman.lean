import FormalConjectures.ErdosProblems.«698»
import OpenProofs.Results.Erdos.P698_erdos_698_variants_erdos_szekeres

/-!
# `Erdos698.erdos_698.variants.bergman`

Upstream: `Erdos698.erdos_698.variants.bergman` (category research solved), `FormalConjectures/ErdosProblems/698.lean` line 86.
Proof idea: Let `g = Nat.gcd (n.choose i) (n.choose j)` and `a = n.choose i / g`, so `a` is coprime
to `b = n.choose j / g`. Using the three Vandermonde/multinomial identities
`C(n, j) * C(j, r) * C(n - j, i - r) = C(n, i) * C(i, r) * C(n - i, j - r)` for `r = i, i - 1, i - 2`,
coprimality yields `(i - 1) * a ∣ C(j, i - 2) * D`, where
`D = gcd(u * (u - 1), u * v, (i - 1) * v * (v - 1))` with `u = j - i + 2`, `v = n - j`
(`u + v = n - i + 2`). Writing `d₀ = gcd(u, v)`, `u' = u / d₀`, `v' = v / d₀`,
`d₁ = gcd(u', (i - 1) * (v - 1))`, `d₂ = gcd(u - 1, v')`, elementary `Nat.gcd` cancellation gives
`D ∣ d₀ * d₁ * d₂`, while `d₀ * d₁ ≤ u`, `d₀ * d₂ ≤ v`, and `d₁ * d₂ ≤ (i - 1) * (u + v - 1)`
(as `gcd(d₁, d₂) = 1` and both divide `(i - 1) * (u + v - 1)`), so
`D ^ 2 ≤ u * v * (i - 1) * (n - i + 1)`. Combining with `4 * u * v ≤ (n - i + 2) ^ 2`,
`2 ^ (i - 2) * C(j, i - 2) ≤ C(n, i - 2)`, `i * (i - 1) * C(n, i) = C(n, i - 2) * (n - i + 2) * (n - i + 1)`,
and `n ≤ 2 * (n - i + 1)` yields the pure-`ℕ` inequality `n * (2 ^ i) ^ 2 ≤ 16 * i ^ 3 * g ^ 2`,
giving the theorem with `c = 1 / 4`.
-/

open Filter
open Erdos698

namespace OpenProofs.Erdos698

private lemma erdos698_coprime_gcd_mul_left {x y z : ℕ} (h : Nat.Coprime x y) :
    Nat.gcd x (y * z) = Nat.gcd x z := by
  apply Nat.dvd_antisymm
  · refine Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ?_
    exact (h.coprime_dvd_left (Nat.gcd_dvd_left _ _)).dvd_of_dvd_mul_left (Nat.gcd_dvd_right _ _)
  · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) y)

private lemma erdos698_gcd_mul_left_dvd (x y z : ℕ) :
    Nat.gcd (x * y) z ∣ Nat.gcd x z * y := by
  rw [← Nat.gcd_mul_right]
  exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) y)

private lemma erdos698_triple_gcd_sq_le {u v k : ℕ} (hu : 2 ≤ u) (hv : 2 ≤ v) (hk : 1 ≤ k) :
    (Nat.gcd (Nat.gcd (u * (u - 1)) (u * v)) (k * v * (v - 1))) ^ 2 ≤
      u * v * (k * (u + v - 1)) := by
  set d₀ := Nat.gcd u v
  have hd₀_pos : 0 < d₀ := Nat.gcd_pos_of_pos_left v (by omega)
  set u' := u / d₀
  set v' := v / d₀
  have hu_eq : d₀ * u' = u := Nat.mul_div_cancel' (Nat.gcd_dvd_left u v)
  have hv_eq : d₀ * v' = v := Nat.mul_div_cancel' (Nat.gcd_dvd_right u v)
  have hu'_pos : 0 < u' := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hu_eq; omega
  have hv'_pos : 0 < v' := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hv_eq; omega
  have hcop_uv : Nat.Coprime u' v' := Nat.coprime_div_gcd_div_gcd hd₀_pos
  have hcop_u : Nat.Coprime u (u - 1) := by
    unfold Nat.Coprime
    have h1 : Nat.gcd u (u - 1) ∣ u - (u - 1) :=
      Nat.dvd_sub (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
    rw [show u - (u - 1) = 1 by omega] at h1
    exact Nat.eq_one_of_dvd_one h1
  have hcop_d₀ : Nat.Coprime d₀ (u - 1) := hcop_u.coprime_dvd_left (Nat.gcd_dvd_left u v)
  set d₁ := Nat.gcd u' (k * (v - 1))
  set d₂ := Nat.gcd (u - 1) v'
  have hstep1 : Nat.gcd (u * (u - 1)) (u * v) = d₀ * (u' * d₂) := by
    calc Nat.gcd (u * (u - 1)) (u * v)
        = u * Nat.gcd (u - 1) v := Nat.gcd_mul_left _ _ _
      _ = u * d₂ := by rw [← hv_eq, erdos698_coprime_gcd_mul_left hcop_d₀.symm]
      _ = d₀ * (u' * d₂) := by rw [← hu_eq, mul_assoc]
  have hstep2 : k * v * (v - 1) = d₀ * (v' * (k * (v - 1))) := by
    rw [← hv_eq]; ring
  have hD_eq : Nat.gcd (Nat.gcd (u * (u - 1)) (u * v)) (k * v * (v - 1)) =
      d₀ * Nat.gcd (u' * d₂) (v' * (k * (v - 1))) := by
    rw [hstep1, hstep2, Nat.gcd_mul_left]
  have hD_dvd : Nat.gcd (Nat.gcd (u * (u - 1)) (u * v)) (k * v * (v - 1)) ∣ d₀ * (d₁ * d₂) := by
    rw [hD_eq]
    apply mul_dvd_mul_left d₀
    have h := erdos698_gcd_mul_left_dvd u' d₂ (v' * (k * (v - 1)))
    rwa [erdos698_coprime_gcd_mul_left hcop_uv] at h
  have hd₁_pos : 0 < d₁ := Nat.gcd_pos_of_pos_left _ hu'_pos
  have hd₂_pos : 0 < d₂ := Nat.gcd_pos_of_pos_right _ hv'_pos
  have hD_le : Nat.gcd (Nat.gcd (u * (u - 1)) (u * v)) (k * v * (v - 1)) ≤ d₀ * d₁ * d₂ := by
    have h := Nat.le_of_dvd (Nat.mul_pos hd₀_pos (Nat.mul_pos hd₁_pos hd₂_pos)) hD_dvd
    linarith [mul_assoc d₀ d₁ d₂]
  have h01 : d₀ * d₁ ≤ u :=
    Nat.le_of_dvd (by omega) (by rw [← hu_eq]; exact mul_dvd_mul_left d₀ (Nat.gcd_dvd_left _ _))
  have h02 : d₀ * d₂ ≤ v :=
    Nat.le_of_dvd (by omega) (by rw [← hv_eq]; exact mul_dvd_mul_left d₀ (Nat.gcd_dvd_right _ _))
  have hd₁_u : d₁ ∣ u := dvd_trans (Nat.gcd_dvd_left _ _) ⟨d₀, by rw [← hu_eq, mul_comm]⟩
  have hd₂_u1 : d₂ ∣ u - 1 := Nat.gcd_dvd_left _ _
  have hd₂_v : d₂ ∣ v := dvd_trans (Nat.gcd_dvd_right _ _) ⟨d₀, by rw [← hv_eq, mul_comm]⟩
  have hcop_12 : Nat.Coprime d₁ d₂ :=
    (hcop_u.coprime_dvd_left hd₁_u).coprime_dvd_right hd₂_u1
  have hd₁_sum : d₁ ∣ k * (u + v - 1) := by
    have heq : k * (u + v - 1) = k * u + k * (v - 1) := by
      rw [show u + v - 1 = u + (v - 1) by omega, mul_add]
    rw [heq]
    exact dvd_add (dvd_mul_of_dvd_right hd₁_u k) (Nat.gcd_dvd_right _ _)
  have hd₂_sum : d₂ ∣ k * (u + v - 1) := by
    have heq : u + v - 1 = (u - 1) + v := by omega
    exact dvd_mul_of_dvd_right (heq ▸ dvd_add hd₂_u1 hd₂_v) k
  have h12 : d₁ * d₂ ≤ k * (u + v - 1) :=
    Nat.le_of_dvd (Nat.mul_pos hk (by omega)) (hcop_12.mul_dvd_of_dvd_of_dvd hd₁_sum hd₂_sum)
  calc (Nat.gcd (Nat.gcd (u * (u - 1)) (u * v)) (k * v * (v - 1))) ^ 2
      ≤ (d₀ * d₁ * d₂) ^ 2 := Nat.pow_le_pow_left hD_le 2
    _ = (d₀ * d₁) * (d₀ * d₂) * (d₁ * d₂) := by ring
    _ ≤ u * v * (k * (u + v - 1)) := Nat.mul_le_mul (Nat.mul_le_mul h01 h02) h12

private lemma erdos698_id_r1 {n j i : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) (hjn : j + 1 ≤ n) :
    n.choose j * (j.choose (i - 1) * (n - j)) =
      n.choose i * (i * (n - i).choose (j - i + 1)) := by
  have hpos : 0 < (i - 1).factorial * (j - i + 1).factorial * (n - j - 1).factorial :=
    Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) (Nat.factorial_pos _)
  apply Nat.eq_of_mul_eq_mul_right hpos
  have h1 : j.choose (i - 1) * (i - 1).factorial * (j - i + 1).factorial = j.factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show i - 1 ≤ j by omega)
    rwa [show j - (i - 1) = j - i + 1 by omega] at h
  have h2 : n.choose j * j.factorial * (n - j).factorial = n.factorial :=
    Nat.choose_mul_factorial_mul_factorial (by omega)
  have h3 : (n - j) * (n - j - 1).factorial = (n - j).factorial := by
    have he : n - j = (n - j - 1) + 1 := by omega
    conv_rhs => rw [he, Nat.factorial_succ, ← he]
  have h4 : i * (i - 1).factorial = i.factorial := by
    have he : i = (i - 1) + 1 := by omega
    conv_rhs => rw [he, Nat.factorial_succ, ← he]
  have h5 : (n - i).choose (j - i + 1) * (j - i + 1).factorial * (n - j - 1).factorial =
      (n - i).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show j - i + 1 ≤ n - i by omega)
    rwa [show n - i - (j - i + 1) = n - j - 1 by omega] at h
  have h6 : n.choose i * i.factorial * (n - i).factorial = n.factorial :=
    Nat.choose_mul_factorial_mul_factorial (by omega)
  calc n.choose j * (j.choose (i - 1) * (n - j)) *
        ((i - 1).factorial * (j - i + 1).factorial * (n - j - 1).factorial)
      = n.choose j * (j.choose (i - 1) * (i - 1).factorial * (j - i + 1).factorial) *
          ((n - j) * (n - j - 1).factorial) := by ring
    _ = n.choose j * j.factorial * (n - j).factorial := by rw [h1, h3]
    _ = n.factorial := h2
    _ = n.choose i * i.factorial * (n - i).factorial := h6.symm
    _ = n.choose i * (i * (i - 1).factorial) *
          ((n - i).choose (j - i + 1) * (j - i + 1).factorial * (n - j - 1).factorial) := by
        rw [h4, h5]
    _ = n.choose i * (i * (n - i).choose (j - i + 1)) *
          ((i - 1).factorial * (j - i + 1).factorial * (n - j - 1).factorial) := by ring

private lemma erdos698_id_r2 {n j i : ℕ} (hi : 2 ≤ i) (hij : i ≤ j) (hjn : j + 2 ≤ n) :
    n.choose j * (j.choose (i - 2) * (n - j).choose 2) =
      n.choose i * (i.choose 2 * (n - i).choose (j - i + 2)) := by
  have hpos : 0 < (2 : ℕ).factorial * (i - 2).factorial * (j - i + 2).factorial *
      (n - j - 2).factorial :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
      (Nat.factorial_pos _)) (Nat.factorial_pos _)
  apply Nat.eq_of_mul_eq_mul_right hpos
  have h1 : j.choose (i - 2) * (i - 2).factorial * (j - i + 2).factorial = j.factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show i - 2 ≤ j by omega)
    rwa [show j - (i - 2) = j - i + 2 by omega] at h
  have h2 : (n - j).choose 2 * (2 : ℕ).factorial * (n - j - 2).factorial = (n - j).factorial :=
    Nat.choose_mul_factorial_mul_factorial (by omega)
  have h3 : n.choose j * j.factorial * (n - j).factorial = n.factorial :=
    Nat.choose_mul_factorial_mul_factorial (by omega)
  have h4 : i.choose 2 * (2 : ℕ).factorial * (i - 2).factorial = i.factorial :=
    Nat.choose_mul_factorial_mul_factorial hi
  have h5 : (n - i).choose (j - i + 2) * (j - i + 2).factorial * (n - j - 2).factorial =
      (n - i).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show j - i + 2 ≤ n - i by omega)
    rwa [show n - i - (j - i + 2) = n - j - 2 by omega] at h
  have h6 : n.choose i * i.factorial * (n - i).factorial = n.factorial :=
    Nat.choose_mul_factorial_mul_factorial (by omega)
  calc n.choose j * (j.choose (i - 2) * (n - j).choose 2) *
        ((2 : ℕ).factorial * (i - 2).factorial * (j - i + 2).factorial * (n - j - 2).factorial)
      = n.choose j * (j.choose (i - 2) * (i - 2).factorial * (j - i + 2).factorial) *
          ((n - j).choose 2 * (2 : ℕ).factorial * (n - j - 2).factorial) := by ring
    _ = n.choose j * j.factorial * (n - j).factorial := by rw [h1, h2]
    _ = n.factorial := h3
    _ = n.choose i * i.factorial * (n - i).factorial := h6.symm
    _ = n.choose i * (i.choose 2 * (2 : ℕ).factorial * (i - 2).factorial) *
          ((n - i).choose (j - i + 2) * (j - i + 2).factorial * (n - j - 2).factorial) := by
        rw [h4, h5]
    _ = n.choose i * (i.choose 2 * (n - i).choose (j - i + 2)) *
          ((2 : ℕ).factorial * (i - 2).factorial * (j - i + 2).factorial *
            (n - j - 2).factorial) := by ring

private lemma erdos698_choose_step2 {m i : ℕ} (hi : 2 ≤ i) (him : i ≤ m) :
    i * (i - 1) * m.choose i = m.choose (i - 2) * ((m - i + 2) * (m - i + 1)) := by
  have h1 : m.choose (i - 1) * (i - 1) = m.choose (i - 2) * (m - i + 2) := by
    have h := Nat.choose_succ_right_eq m (i - 2)
    rwa [show i - 2 + 1 = i - 1 by omega, show m - (i - 2) = m - i + 2 by omega] at h
  have h2 : m.choose i * i = m.choose (i - 1) * (m - i + 1) := by
    have h := Nat.choose_succ_right_eq m (i - 1)
    rwa [show i - 1 + 1 = i by omega, show m - (i - 1) = m - i + 1 by omega] at h
  calc i * (i - 1) * m.choose i
      = (m.choose i * i) * (i - 1) := by ring
    _ = (m.choose (i - 1) * (i - 1)) * (m - i + 1) := by rw [h2]; ring
    _ = m.choose (i - 2) * ((m - i + 2) * (m - i + 1)) := by rw [h1]; ring

lemma erdos698_bergman_nat (n i j : ℕ) (hi : 2 ≤ i) (hij : i < j) (hj : j ≤ n / 2) :
    n * (2 ^ i) ^ 2 ≤ 16 * i ^ 3 * (Nat.gcd (n.choose i) (n.choose j)) ^ 2 := by
  set g := Nat.gcd (n.choose i) (n.choose j)
  have hni_pos : 0 < n.choose i := Nat.choose_pos (by omega)
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ hni_pos
  set a := n.choose i / g
  set b := n.choose j / g
  have ha_eq : g * a = n.choose i := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hb_eq : g * b = n.choose j := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have ha_pos : 0 < a := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at ha_eq; omega
  have hcop : Nat.Coprime a b := Nat.coprime_div_gcd_div_gcd hg_pos
  set u := j - i + 2
  set v := n - j
  have hu : 2 ≤ u := by omega
  have hv : 2 ≤ v := by omega
  have huv_eq : u + v = n - i + 2 := by omega
  have huv1_eq : u + v - 1 = n - i + 1 := by omega
  have hcancel : ∀ x y : ℕ, n.choose j * x = n.choose i * y → a ∣ x := by
    intro x y hxy
    have h1 : g * (b * x) = g * (a * y) := by
      rw [← mul_assoc, hb_eq, ← mul_assoc, ha_eq, hxy]
    have h2 : b * x = a * y := Nat.eq_of_mul_eq_mul_left hg_pos h1
    exact hcop.dvd_of_dvd_mul_left ⟨y, h2⟩
  have hdvd1 : (i - 1) * a ∣ j.choose (i - 2) * (u * (u - 1)) := by
    have ha_j : a ∣ j.choose i :=
      hcancel _ _ (OpenProofs.Erdos698.erdos698_choose_mul_eq (by omega) (by omega))
    have hstep := erdos698_choose_step2 hi (show i ≤ j by omega)
    rw [show j - i + 2 = u by omega, show j - i + 1 = u - 1 by omega] at hstep
    rw [← hstep]
    exact dvd_trans (dvd_mul_left ((i - 1) * a) i)
      (by rw [show i * ((i - 1) * a) = i * (i - 1) * a by ring]; exact mul_dvd_mul_left _ ha_j)
  have hdvd2 : (i - 1) * a ∣ j.choose (i - 2) * (u * v) := by
    have ha_j : a ∣ j.choose (i - 1) * v :=
      hcancel _ _ (erdos698_id_r1 (by omega) (by omega) (by omega))
    have hstep : j.choose (i - 1) * (i - 1) = j.choose (i - 2) * u := by
      have h := Nat.choose_succ_right_eq j (i - 2)
      rwa [show i - 2 + 1 = i - 1 by omega, show j - (i - 2) = u by omega] at h
    have heq : (i - 1) * (j.choose (i - 1) * v) = j.choose (i - 2) * (u * v) := by
      calc (i - 1) * (j.choose (i - 1) * v)
          = (j.choose (i - 1) * (i - 1)) * v := by ring
        _ = j.choose (i - 2) * (u * v) := by rw [hstep]; ring
    rw [← heq]
    exact mul_dvd_mul_left (i - 1) ha_j
  have hdvd3 : (i - 1) * a ∣ j.choose (i - 2) * ((i - 1) * v * (v - 1)) := by
    have ha_j : a ∣ j.choose (i - 2) * v.choose 2 :=
      hcancel _ _ (erdos698_id_r2 hi (by omega) (by omega))
    have hv2 : 2 * v.choose 2 = v * (v - 1) := by
      have h := Nat.choose_succ_right_eq v 1
      rw [Nat.choose_one_right] at h
      linarith
    have heq : 2 * (i - 1) * (j.choose (i - 2) * v.choose 2) =
        j.choose (i - 2) * ((i - 1) * v * (v - 1)) := by
      calc 2 * (i - 1) * (j.choose (i - 2) * v.choose 2)
          = j.choose (i - 2) * (i - 1) * (2 * v.choose 2) := by ring
        _ = j.choose (i - 2) * ((i - 1) * v * (v - 1)) := by rw [hv2]; ring
    rw [← heq]
    exact dvd_trans (dvd_mul_left ((i - 1) * a) 2)
      (by rw [show 2 * ((i - 1) * a) = 2 * (i - 1) * a by ring]; exact mul_dvd_mul_left _ ha_j)
  set D := Nat.gcd (Nat.gcd (u * (u - 1)) (u * v)) ((i - 1) * v * (v - 1))
  have hdvdD : (i - 1) * a ∣ j.choose (i - 2) * D := by
    have h12 : (i - 1) * a ∣ j.choose (i - 2) * Nat.gcd (u * (u - 1)) (u * v) := by
      rw [← Nat.gcd_mul_left]; exact Nat.dvd_gcd hdvd1 hdvd2
    rw [show j.choose (i - 2) * D =
      Nat.gcd (j.choose (i - 2) * Nat.gcd (u * (u - 1)) (u * v))
        (j.choose (i - 2) * ((i - 1) * v * (v - 1))) by rw [Nat.gcd_mul_left]]
    exact Nat.dvd_gcd h12 hdvd3
  have hD_pos : 0 < D :=
    Nat.gcd_pos_of_pos_left _ (Nat.gcd_pos_of_pos_left _ (Nat.mul_pos (by omega) (by omega)))
  have hia_le : (i - 1) * a ≤ j.choose (i - 2) * D :=
    Nat.le_of_dvd (Nat.mul_pos (Nat.choose_pos (by omega)) hD_pos) hdvdD
  have hD_sq : D ^ 2 ≤ u * v * ((i - 1) * (n - i + 1)) := by
    have h := erdos698_triple_gcd_sq_le hu hv (show 1 ≤ i - 1 by omega)
    rwa [huv1_eq] at h
  have h4uv : 4 * (u * v) ≤ (n - i + 2) ^ 2 := by
    rw [← huv_eq]
    zify
    nlinarith [sq_nonneg ((u : ℤ) - (v : ℤ))]
  have h2pow : 2 ^ (i - 2) * j.choose (i - 2) ≤ n.choose (i - 2) :=
    OpenProofs.Erdos698.erdos698_pow_two_mul_choose_le (by omega) (i - 2)
  have hstep_n := erdos698_choose_step2 hi (show i ≤ n by omega)
  have hbig : (4 * (2 ^ (i - 2)) ^ 2 * (n - i + 1)) * ((i - 1) ^ 2 * a ^ 2) ≤
      (i ^ 2 * (i - 1) * g ^ 2) * ((i - 1) ^ 2 * a ^ 2) := by
    calc (4 * (2 ^ (i - 2)) ^ 2 * (n - i + 1)) * ((i - 1) ^ 2 * a ^ 2)
        = (n - i + 1) * (4 * (2 ^ (i - 2)) ^ 2 * ((i - 1) * a) ^ 2) := by ring
      _ ≤ (n - i + 1) * (4 * (2 ^ (i - 2)) ^ 2 * (j.choose (i - 2) * D) ^ 2) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hia_le 2))
      _ = (n - i + 1) * ((2 ^ (i - 2) * j.choose (i - 2)) ^ 2 * (4 * D ^ 2)) := by ring
      _ ≤ (n - i + 1) * ((n.choose (i - 2)) ^ 2 * (4 * (u * v * ((i - 1) * (n - i + 1))))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_left h2pow 2)
            (Nat.mul_le_mul_left 4 hD_sq))
      _ = (n - i + 1) * ((n.choose (i - 2)) ^ 2 * ((4 * (u * v)) * ((i - 1) * (n - i + 1)))) := by
          ring
      _ ≤ (n - i + 1) * ((n.choose (i - 2)) ^ 2 * ((n - i + 2) ^ 2 * ((i - 1) * (n - i + 1)))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h4uv))
      _ = (n.choose (i - 2) * ((n - i + 2) * (n - i + 1))) ^ 2 * (i - 1) := by ring
      _ = (i * (i - 1) * n.choose i) ^ 2 * (i - 1) := by rw [← hstep_n]
      _ = (i * (i - 1) * (g * a)) ^ 2 * (i - 1) := by rw [← ha_eq]
      _ = (i ^ 2 * (i - 1) * g ^ 2) * ((i - 1) ^ 2 * a ^ 2) := by ring
  have hmid : 4 * (2 ^ (i - 2)) ^ 2 * (n - i + 1) ≤ i ^ 2 * (i - 1) * g ^ 2 :=
    Nat.le_of_mul_le_mul_right hbig
      (Nat.mul_pos (pow_pos (by omega : 0 < i - 1) 2) (pow_pos ha_pos 2))
  have hpow_eq : 2 ^ i = 4 * 2 ^ (i - 2) := by
    conv_lhs => rw [show i = (i - 2) + 2 by omega]
    rw [pow_add]; ring
  have hn_le : n ≤ 2 * (n - i + 1) := by omega
  have hi1_le : i - 1 ≤ i := by omega
  calc n * (2 ^ i) ^ 2
      ≤ (2 * (n - i + 1)) * (4 * 2 ^ (i - 2)) ^ 2 := by
        rw [hpow_eq]; exact Nat.mul_le_mul_right _ hn_le
    _ = 8 * (4 * (2 ^ (i - 2)) ^ 2 * (n - i + 1)) := by ring
    _ ≤ 8 * (i ^ 2 * (i - 1) * g ^ 2) := Nat.mul_le_mul_left 8 hmid
    _ ≤ 16 * (i ^ 2 * i * g ^ 2) := by
        have : i ^ 2 * (i - 1) * g ^ 2 ≤ i ^ 2 * i * g ^ 2 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hi1_le)
        omega
    _ = 16 * i ^ 3 * g ^ 2 := by ring

theorem erdos_698.variants.bergman :
    ∃ c : ℝ, 0 < c ∧ ∀ n i j : ℕ, 2 ≤ i → i < j → j ≤ n / 2 →
      c * (Real.sqrt (n : ℝ) * (2 : ℝ) ^ i / ((i : ℝ) * Real.sqrt (i : ℝ))) ≤
        (Nat.gcd (n.choose i) (n.choose j) : ℝ) := by
  refine ⟨1 / 4, by norm_num, fun n i j hi hij hj => ?_⟩
  set g := Nat.gcd (n.choose i) (n.choose j)
  have hreal : (n : ℝ) * ((2 : ℝ) ^ i) ^ 2 ≤ 16 * (i : ℝ) ^ 3 * (g : ℝ) ^ 2 := by
    exact_mod_cast erdos698_bergman_nat n i j hi hij hj
  have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqi_pos : (0 : ℝ) < Real.sqrt (i : ℝ) := Real.sqrt_pos.mpr hi_pos
  have hsq : (Real.sqrt (n : ℝ) * (2 : ℝ) ^ i) ^ 2 ≤
      (4 * (g : ℝ) * ((i : ℝ) * Real.sqrt (i : ℝ))) ^ 2 := by
    have hsn : (Real.sqrt (n : ℝ)) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
    have hsi : (Real.sqrt (i : ℝ)) ^ 2 = (i : ℝ) := Real.sq_sqrt (Nat.cast_nonneg i)
    calc (Real.sqrt (n : ℝ) * (2 : ℝ) ^ i) ^ 2
        = (Real.sqrt (n : ℝ)) ^ 2 * ((2 : ℝ) ^ i) ^ 2 := by ring
      _ = (n : ℝ) * ((2 : ℝ) ^ i) ^ 2 := by rw [hsn]
      _ ≤ 16 * (i : ℝ) ^ 3 * (g : ℝ) ^ 2 := hreal
      _ = 16 * (g : ℝ) ^ 2 * (i : ℝ) ^ 2 * (Real.sqrt (i : ℝ)) ^ 2 := by rw [hsi]; ring
      _ = (4 * (g : ℝ) * ((i : ℝ) * Real.sqrt (i : ℝ))) ^ 2 := by ring
  have hlhs_nn : 0 ≤ Real.sqrt (n : ℝ) * (2 : ℝ) ^ i := by positivity
  have hrhs_nn : 0 ≤ 4 * (g : ℝ) * ((i : ℝ) * Real.sqrt (i : ℝ)) := by positivity
  have hlin : Real.sqrt (n : ℝ) * (2 : ℝ) ^ i ≤
      4 * (g : ℝ) * ((i : ℝ) * Real.sqrt (i : ℝ)) := by nlinarith
  have hden_pos : (0 : ℝ) < 4 * ((i : ℝ) * Real.sqrt (i : ℝ)) := by positivity
  rw [show (1 / 4 : ℝ) * (Real.sqrt (n : ℝ) * (2 : ℝ) ^ i / ((i : ℝ) * Real.sqrt (i : ℝ))) =
      (Real.sqrt (n : ℝ) * (2 : ℝ) ^ i) / (4 * ((i : ℝ) * Real.sqrt (i : ℝ))) by ring,
    div_le_iff₀ hden_pos]
  calc Real.sqrt (n : ℝ) * (2 : ℝ) ^ i
      ≤ 4 * (g : ℝ) * ((i : ℝ) * Real.sqrt (i : ℝ)) := hlin
    _ = (g : ℝ) * (4 * ((i : ℝ) * Real.sqrt (i : ℝ))) := by ring

end OpenProofs.Erdos698
