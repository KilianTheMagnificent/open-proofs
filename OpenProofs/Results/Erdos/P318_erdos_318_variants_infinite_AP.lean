import FormalConjectures.ErdosProblems.«318»
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.SumPrimeReciprocals

/-!
# `Erdos318.erdos_318.variants.infinite_AP`

Upstream: `Erdos318.erdos_318.variants.infinite_AP` (category research solved), `FormalConjectures/ErdosProblems/318.lean` line 131.
Proof idea: Unpack the infinite arithmetic progression `A = {a + k * d | k : ℕ}` with `d > 0`,
divide out `g = gcd(a, d)` (scaling all reciprocals by `g`), and handle `a = 0` to reduce to
`A₀ = {a₀ + k * d₀ | k : ℕ}` with `a₀ ≥ 1`, `d₀ ≥ 1`, and `gcd(a₀, d₀) = 1`. Given witnesses
`x₀, y₀ ∈ A₀` with `f(x₀) = 1` and `f(y₀) = -1`, let `D = d₀ * x₀ * y₀`, `c = y₀ / gcd(x₀, y₀)`,
and `c' = x₀ / gcd(x₀, y₀)`. For every residue unit `r ∈ (ZMod d₀)ˣ`, we build an initial finite
set `U₀(r)` of integers in an arithmetic progression modulo `D` (all dividing `M₀` and coprime to
`D`) whose subset sums cover `[A₁, S - A₁]`. By induction over all integers `N > B₀`, multiplying
simultaneously across all units `r ∈ (ZMod d₀)ˣ` at each prime `p` via
`U'(r) = U(r) ∪ p · U(p⁻¹ r)` and using Bertrand's postulate to bound consecutive prime gaps, we
preserve the subset-sum interval `[A₁, S - A₁]` while multiplying `min_r (S_r / M)` by `1 + 1/p`.
Since `∑ 1/p` diverges, we reach `M_N` and `U = U_N(M_N mod d₀)` with `∑ U ≥ 6 M_N`. Setting
`Z = {x₀ (M_N / u) | u ∈ U} ∪ {y₀ (M_N / u) | u ∈ U} ⊆ A₀ \ {x₀, y₀}` and `L = lcm(x₀, y₀) * M_N`,
the rescaled weights `L / z` form `{c * u | u ∈ U} ⊔ {c' * u | u ∈ U}`, whose subset sums cover
every integer in `[(c + c') A₁ + c c', (c + c') (S - A₁) - c c']` by coprimality of `c, c'`.
Comparing the negative and positive halves of `Z` gives a subset `T ⊆ Z` matching either
`w(Z⁻) + L / y₀` or `w(Z⁺) + L / x₀`, and cancelling common elements yields a finite nonempty
subset of `A₀` on which `∑ f(n) / n = 0`.
-/

open Set Real Finset
open Erdos318

namespace OpenProofs.Erdos318

/- ### Section 1: Pure `ℕ` arithmetic and subset-sum lemmas -/

private lemma dvd_sub_of_mod_eq {a b m : ℕ} (hab : b ≤ a) (h : a % m = b % m) : m ∣ (a - b) := by
  have h1 : a = m * (a / m) + a % m := (Nat.div_add_mod a m).symm
  have h2 : b = m * (b / m) + b % m := (Nat.div_add_mod b m).symm
  refine ⟨a / m - b / m, ?_⟩
  rw [Nat.mul_sub_left_distrib]
  omega

private lemma pow_bounds_of_two_le {D : ℕ} (hD : 2 ≤ D) :
    4 ≤ D ^ 2 ∧ 8 ≤ D ^ 3 ∧ 16 ≤ D ^ 4 ∧
    2 * D ≤ D ^ 2 ∧ 2 * D ^ 2 ≤ D ^ 3 ∧ 2 * D ^ 3 ≤ D ^ 4 := by
  have h2 : 2 * D ≤ D ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right D hD
  have h4 : 4 ≤ D ^ 2 := by omega
  have h3 : 2 * D ^ 2 ≤ D ^ 3 := by
    rw [show D ^ 3 = D * D ^ 2 by ring]; exact Nat.mul_le_mul_right (D ^ 2) hD
  have h8 : 8 ≤ D ^ 3 := by omega
  have h4' : 2 * D ^ 3 ≤ D ^ 4 := by
    rw [show D ^ 4 = D * D ^ 3 by ring]; exact Nat.mul_le_mul_right (D ^ 3) hD
  have h16 : 16 ≤ D ^ 4 := by omega
  exact ⟨h4, h8, h16, h2, h3, h4'⟩

private lemma two_mul_tri (s : ℕ) : 2 * (s * (s - 1) / 2) = s * (s - 1) := by
  have hev : Even (s * (s - 1)) := Nat.even_mul_pred_self s
  obtain ⟨k, hk⟩ := hev
  omega

private lemma tri_succ (s : ℕ) : (s + 1) * s / 2 = s * (s - 1) / 2 + s := by
  have h1 : 2 * ((s + 1) * s / 2) = (s + 1) * s := by
    simpa [Nat.add_sub_cancel] using two_mul_tri (s + 1)
  have h2 : 2 * (s * (s - 1) / 2) = s * (s - 1) := two_mul_tri s
  cases s with
  | zero => simp
  | succ m =>
    simp only [Nat.add_sub_cancel] at h1 h2 ⊢
    have h3 : (m + 1 + 1) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by ring
    omega

private lemma subsetSum_range_card :
    ∀ (K s t : ℕ), s ≤ K + 1 →
      s * (s - 1) / 2 ≤ t → t + s * (s - 1) / 2 ≤ s * K →
      ∃ I : Finset ℕ, I ⊆ Finset.range (K + 1) ∧ I.card = s ∧ ∑ k ∈ I, k = t := by
  intro K
  induction K with
  | zero =>
    intro s t hs hlo hhi
    interval_cases s
    · refine ⟨∅, Finset.empty_subset _, by simp, by simp; omega⟩
    · have ht0 : t = 0 := by omega
      subst ht0
      refine ⟨{0}, by simp, by simp, by simp⟩
  | succ K ih =>
    intro s t hs hlo hhi
    by_cases hcase : s ≤ K + 1 ∧ t + s * (s - 1) / 2 ≤ s * K
    · obtain ⟨I, hIsub, hIcard, hIsum⟩ := ih s t hcase.1 hlo hcase.2
      exact ⟨I, hIsub.trans (Finset.range_mono (by omega)), hIcard, hIsum⟩
    · have hs_pos : 1 ≤ s := by
        by_contra h0
        have hs0 : s = 0 := by omega
        subst hs0
        simp at hhi
        exact hcase ⟨by omega, by omega⟩
      obtain ⟨s', hs_eq⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
      subst hs_eq
      have htri : (s' + 1) * s' / 2 = s' * (s' - 1) / 2 + s' := tri_succ s'
      rw [Nat.add_sub_cancel, htri] at hlo hhi hcase
      have hs'_le : s' ≤ K + 1 := by omega
      have ht_ge : K + 1 + s' * (s' - 1) / 2 ≤ t := by
        by_cases htop : s' = K + 1
        · subst htop
          omega
        · have hs'leK : s' ≤ K := by omega
          have hgt : (s' + 1) * K < t + (s' * (s' - 1) / 2 + s') := by
            by_contra hle
            exact hcase ⟨by omega, by omega⟩
          have h2tri : 2 * (s' * (s' - 1) / 2) = s' * (s' - 1) := two_mul_tri s'
          have hsq : s' * (s' - 1) + s' ≤ s' * K := by
            cases s' with
            | zero => simp
            | succ m =>
              simp only [Nat.add_sub_cancel]
              have hm : (m + 1) * m + (m + 1) = (m + 1) * (m + 1) := by ring
              rw [hm]
              exact Nat.mul_le_mul_left (m + 1) hs'leK
          have hmulK : (s' + 1) * K = s' * K + K := by ring
          omega
      set t' : ℕ := t - (K + 1)
      have ht'_add : t' + (K + 1) = t := by omega
      have ht'_lo : s' * (s' - 1) / 2 ≤ t' := by omega
      have ht'_hi : t' + s' * (s' - 1) / 2 ≤ s' * K := by
        have hmul : (s' + 1) * (K + 1) = s' * K + s' + (K + 1) := by ring
        omega
      obtain ⟨I', hI'sub, hI'card, hI'sum⟩ := ih s' t' hs'_le ht'_lo ht'_hi
      have hnotmem : K + 1 ∉ I' := by
        intro hmem
        have := Finset.mem_range.mp (hI'sub hmem)
        omega
      refine ⟨insert (K + 1) I', ?_, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact Finset.mem_range.mpr (by omega)
        · exact Finset.range_mono (by omega) (hI'sub hx')
      · rw [Finset.card_insert_of_notMem hnotmem, hI'card]
      · rw [Finset.sum_insert hnotmem, hI'sum]
        omega

private lemma exists_cong_in_interval {m r n L : ℕ} (hm : 0 < m) (hcop : Nat.Coprime r m) :
    ∃ s : ℕ, L ≤ s ∧ s < L + m ∧ (s * r) % m = n % m := by
  have : NeZero m := ⟨by omega⟩
  let u : (ZMod m)ˣ := ZMod.unitOfCoprime r hcop
  let x : ZMod m := (n : ZMod m) * (u⁻¹ : (ZMod m)ˣ).val - (L : ZMod m)
  refine ⟨L + x.val, Nat.le_add_right L x.val, Nat.add_lt_add_left (ZMod.val_lt x) L, ?_⟩
  have hcast : (((L + x.val) * r : ℕ) : ZMod m) = (n : ZMod m) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
    have hu : (r : ZMod m) = u.val := (ZMod.coe_unitOfCoprime r hcop).symm
    rw [hu]
    dsimp [x]
    have h1 : (L : ZMod m) + ((n : ZMod m) * (u⁻¹ : (ZMod m)ˣ).val - (L : ZMod m)) =
        (n : ZMod m) * (u⁻¹ : (ZMod m)ˣ).val := by ring
    rw [h1, mul_assoc]
    have h2 : (u⁻¹ : (ZMod m)ˣ).val * u.val = 1 := by
      exact_mod_cast Units.inv_mul u
    rw [h2, mul_one]
  have hval := congrArg ZMod.val hcast
  rw [ZMod.val_natCast, ZMod.val_natCast] at hval
  exact hval

private lemma sum_ap_image (D r₀ K : ℕ) (hD : 0 < D) :
    ∑ u ∈ (Finset.range (K + 1)).image (fun k => r₀ + k * D), u =
      (K + 1) * r₀ + D * (K * (K + 1) / 2) := by
  have hinj : Function.Injective (fun k => r₀ + k * D) := by
    intro a b hab
    dsimp only at hab
    have : a * D = b * D := by omega
    exact Nat.eq_of_mul_eq_mul_right hD this
  rw [Finset.sum_image (fun a _ b _ h => hinj h)]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
    ← Finset.sum_mul, Finset.sum_range_id, mul_comm _ D]
  have hcomm : (K + 1) * K / 2 = K * (K + 1) / 2 := by rw [mul_comm]
  rw [Nat.add_sub_cancel, hcomm]

/- Top-level parameter definitions so `nlinarith`/`omega` never unfold Finset expressions. -/

private def apK (D : ℕ) : ℕ := 20 * D ^ 3

private def apA₁ (D : ℕ) : ℕ := 3 * D ^ 3

private def apB₀ (D : ℕ) : ℕ := (apK D + 1) * D

private def apM₀ (D : ℕ) : ℕ :=
  ∏ n ∈ (Finset.Icc 1 (apB₀ D)).filter (fun n => Nat.Coprime n D), n

private def apPN (B₀ N : ℕ) : Finset ℕ :=
  N.primesBelow \ (B₀ + 1).primesBelow

private def apMN (D N : ℕ) : ℕ :=
  apM₀ D * ∏ p ∈ apPN (apB₀ D) N, p

private noncomputable def apMu0 (D : ℕ) : ℝ :=
  ((D * apK D * (apK D + 1) / 2 : ℕ) : ℝ) / (apM₀ D : ℝ)

private lemma subsetSum_ap_base_half {D r₀ : ℕ} (hD : 2 ≤ D) (hr₀_pos : 1 ≤ r₀)
    (hr₀_lt : r₀ < D) (hcop : Nat.Coprime r₀ D) :
    ∀ n : ℕ, apA₁ D ≤ n →
      2 * n ≤ ∑ u ∈ (Finset.range (apK D + 1)).image (fun k => r₀ + k * D), u →
      ∃ T ⊆ (Finset.range (apK D + 1)).image (fun k => r₀ + k * D), ∑ u ∈ T, u = n := by
  intro n hn_lo hn_hi
  obtain ⟨hD2, hD3, _, h2D_D2, h2D2_D3, _⟩ := pow_bounds_of_two_le hD
  have hD_pos : 0 < D := by omega
  have hK_eq : apK D = 20 * D ^ 3 := rfl
  have hA₁_eq : apA₁ D = 3 * D ^ 3 := rfl
  have hK_ge : 160 ≤ apK D := by omega
  have hS : ∑ u ∈ (Finset.range (apK D + 1)).image (fun k => r₀ + k * D), u =
      (apK D + 1) * r₀ + D * (apK D * (apK D + 1) / 2) :=
    sum_ap_image D r₀ (apK D) hD_pos
  have h2triK : 2 * (apK D * (apK D + 1) / 2) = apK D * (apK D + 1) := by
    have h := two_mul_tri (apK D + 1)
    rw [Nat.add_sub_cancel, mul_comm (apK D + 1) (apK D)] at h
    exact h
  have h2S_le : 2 * ((apK D + 1) * r₀ + D * (apK D * (apK D + 1) / 2)) ≤
      D * (apK D + 1) * (apK D + 2) := by
    have h1 : 2 * ((apK D + 1) * r₀ + D * (apK D * (apK D + 1) / 2)) =
        2 * (apK D + 1) * r₀ + D * (2 * (apK D * (apK D + 1) / 2)) := by ring
    rw [h1, h2triK]
    have hr : (apK D + 1) * r₀ ≤ (apK D + 1) * D := Nat.mul_le_mul_left _ (le_of_lt hr₀_lt)
    have hexp : 2 * (apK D + 1) * D + D * (apK D * (apK D + 1)) =
        D * (apK D + 1) * (apK D + 2) := by ring
    nlinarith only [hr, hexp]
  rw [hS] at hn_hi
  have h4n_le : 4 * n ≤ D * (apK D + 1) * (apK D + 2) := by omega
  set K := apK D
  set q : ℕ := (2 * n) / (D * K)
  have hDK_pos : 0 < D * K := Nat.mul_pos hD_pos (by omega)
  have hq_lo : q * (D * K) ≤ 2 * n := Nat.div_mul_le_self (2 * n) (D * K)
  have hq_hi : 2 * n < (q + 1) * (D * K) := by
    have h := Nat.lt_mul_div_succ (2 * n) hDK_pos
    rw [mul_comm (D * K) _] at h
    exact h
  have hq_ub : 2 * q ≤ K + 3 := by
    have h1 : D * (2 * q * K) ≤ D * ((K + 1) * (K + 2)) := by
      have heq1 : D * (2 * q * K) = 2 * (q * (D * K)) := by ring
      have heq2 : D * ((K + 1) * (K + 2)) = D * (K + 1) * (K + 2) := by ring
      linarith only [heq1, heq2, hq_lo, h4n_le]
    have h2 : 2 * q * K ≤ (K + 1) * (K + 2) := Nat.le_of_mul_le_mul_left h1 hD_pos
    have h3 : (K + 1) * (K + 2) < (K + 4) * K := by nlinarith only [hK_ge]
    have h4 : 2 * q * K < (K + 4) * K := lt_of_le_of_lt h2 h3
    have h5 : 2 * q < K + 4 := Nat.lt_of_mul_lt_mul_right h4
    omega
  obtain ⟨s, hs_lo, hs_lt, hs_mod⟩ := exists_cong_in_interval (L := q + D) hD_pos hcop
  have hs_le_K : s ≤ K := by omega
  have hs_le_K1 : s ≤ K + 1 := by omega
  have hlower_2n : D * s * (s + 1) ≤ 2 * n := by
    by_cases hq0 : q = 0
    · have hs_le : s ≤ 2 * D - 1 := by omega
      have h1 : s * (s + 1) ≤ (2 * D - 1) * (2 * D) := Nat.mul_le_mul hs_le (by omega)
      have h2 : (2 * D - 1) * (2 * D) ≤ 4 * D ^ 2 := by
        have : 2 * D - 1 ≤ 2 * D := Nat.sub_le _ _
        have hmul := Nat.mul_le_mul_right (2 * D) this
        linarith only [hmul, show 2 * D * (2 * D) = 4 * D ^ 2 by ring]
      have h3 : D * s * (s + 1) ≤ 4 * D ^ 3 := by
        calc D * s * (s + 1) = D * (s * (s + 1)) := by ring
          _ ≤ D * (4 * D ^ 2) := Nat.mul_le_mul_left D (h1.trans h2)
          _ = 4 * D ^ 3 := by ring
      omega
    · have hq1 : 1 ≤ q := by omega
      have hstep : (q + 2 * D) ^ 2 ≤ q * K := by
        have h1 : 2 * q ^ 2 ≤ q * (K + 3) := by nlinarith only [hq_ub]
        have hcoef : 8 * D + 8 * D ^ 2 + 3 ≤ K := by omega
        have h2 : q * (8 * D + 8 * D ^ 2 + 3) ≤ q * K := Nat.mul_le_mul_left q hcoef
        have h3 : 8 * D ^ 2 ≤ 8 * D ^ 2 * q := Nat.le_mul_of_pos_right _ (by omega)
        have hexp : 2 * (q + 2 * D) ^ 2 = 2 * q ^ 2 + 8 * D * q + 8 * D ^ 2 := by ring
        nlinarith only [h1, h2, h3, hexp]
      have hs1 : s + 1 ≤ q + 2 * D := by omega
      have hs2 : s ≤ q + 2 * D := by omega
      have hss : s * (s + 1) ≤ (q + 2 * D) ^ 2 := by
        calc s * (s + 1) ≤ (q + 2 * D) * (q + 2 * D) := Nat.mul_le_mul hs2 hs1
          _ = (q + 2 * D) ^ 2 := by ring
      calc D * s * (s + 1) = D * (s * (s + 1)) := by ring
        _ ≤ D * (q + 2 * D) ^ 2 := Nat.mul_le_mul_left D hss
        _ ≤ D * (q * K) := Nat.mul_le_mul_left D hstep
        _ = q * (D * K) := by ring
        _ ≤ 2 * n := hq_lo
  have hsr_le_n : s * r₀ ≤ n := by
    have h1 : 2 * (s * r₀) ≤ D * s * (s + 1) := by
      have hsr : r₀ ≤ D := le_of_lt hr₀_lt
      have hs_pos : 2 ≤ s + 1 := by omega
      have h2 : s * r₀ ≤ s * D := Nat.mul_le_mul_left s hsr
      have h3 : 2 * (s * D) ≤ (s + 1) * (s * D) := Nat.mul_le_mul_right (s * D) hs_pos
      have h4 : (s + 1) * (s * D) = D * s * (s + 1) := by ring
      linarith only [h2, h3, h4]
    omega
  have hdiv : D ∣ (n - s * r₀) := dvd_sub_of_mod_eq hsr_le_n hs_mod.symm
  set t : ℕ := (n - s * r₀) / D
  have hnt : s * r₀ + D * t = n := by
    have hmul : D * t = n - s * r₀ := Nat.mul_div_cancel' hdiv
    omega
  have h2tris : 2 * (s * (s - 1) / 2) = s * (s - 1) := two_mul_tri s
  have ht_lo : s * (s - 1) / 2 ≤ t := by
    have h1 : 2 * D * (s * (s - 1) / 2) = D * (s * (s - 1)) := by
      calc 2 * D * (s * (s - 1) / 2) = D * (2 * (s * (s - 1) / 2)) := by ring
        _ = D * (s * (s - 1)) := by rw [h2tris]
    have h2 : D * (s * (s - 1)) + 2 * (s * r₀) ≤ D * s * (s + 1) := by
      have hss : s * (s - 1) + 2 * s = s * (s + 1) := by
        cases s with
        | zero => simp
        | succ m => simp only [Nat.add_sub_cancel]; ring
      have hsr : s * r₀ ≤ s * D := Nat.mul_le_mul_left s (le_of_lt hr₀_lt)
      have hexp : D * (s * (s - 1)) + 2 * (s * D) = D * s * (s + 1) := by
        calc D * (s * (s - 1)) + 2 * (s * D) = D * (s * (s - 1) + 2 * s) := by ring
          _ = D * (s * (s + 1)) := by rw [hss]
          _ = D * s * (s + 1) := by ring
      linarith only [hsr, hexp]
    have h3 : 2 * D * (s * (s - 1) / 2) ≤ 2 * D * t := by
      linarith only [h1, h2, hlower_2n, hnt]
    exact Nat.le_of_mul_le_mul_left h3 (by positivity)
  have ht_hi : t + s * (s - 1) / 2 ≤ s * K := by
    have h1 : 2 * D * (s * (s - 1) / 2) = D * (s * (s - 1)) := by
      calc 2 * D * (s * (s - 1) / 2) = D * (2 * (s * (s - 1) / 2)) := by ring
        _ = D * (s * (s - 1)) := by rw [h2tris]
    have hquad : (q + 1) * K ≤ s * (2 * K - s) := by
      have hqd_le2K : q + D ≤ 2 * K := by omega
      have hs_le2K : s ≤ 2 * K := by omega
      have hmon : (q + D) * (2 * K - (q + D)) ≤ s * (2 * K - s) := by
        have hdiff : (s : ℤ) * (2 * (K : ℤ) - s) - (q + D : ℤ) * (2 * (K : ℤ) - (q + D)) =
            ((s : ℤ) - (q + D)) * (2 * (K : ℤ) - s - (q + D)) := by ring
        have hp1 : (0 : ℤ) ≤ (s : ℤ) - (q + D) := by omega
        have hp2 : (0 : ℤ) ≤ 2 * (K : ℤ) - s - (q + D) := by omega
        have hnonneg : (0 : ℤ) ≤ ((s : ℤ) - (q + D)) * (2 * (K : ℤ) - s - (q + D)) :=
          mul_nonneg hp1 hp2
        zify [hqd_le2K, hs_le2K]
        linarith only [hdiff, hnonneg]
      have hqd_ok : (q + 1) * K ≤ (q + D) * (2 * K - (q + D)) := by
        have hK_minus : (0 : ℤ) ≤ (K : ℤ) - (q : ℤ) - 2 * (D : ℤ) := by omega
        have h2 : (0 : ℤ) ≤ (2 * (D : ℤ) - 1) * (K : ℤ) - (D : ℤ) ^ 2 := by
          have hD2_le : D ^ 2 ≤ K := by omega
          have h3K : (3 : ℤ) * (K : ℤ) ≤ (2 * (D : ℤ) - 1) * (K : ℤ) := by
            have : (3 : ℤ) ≤ 2 * (D : ℤ) - 1 := by omega
            exact mul_le_mul_of_nonneg_right this (by omega)
          have hD2Z : (D : ℤ) ^ 2 ≤ (K : ℤ) := by exact_mod_cast hD2_le
          linarith only [h3K, hD2Z]
        have hq_nonneg : (0 : ℤ) ≤ (q : ℤ) := by omega
        have hqterm : (0 : ℤ) ≤ (q : ℤ) * ((K : ℤ) - (q : ℤ) - 2 * (D : ℤ)) :=
          mul_nonneg hq_nonneg hK_minus
        have hid : ((q : ℤ) + (D : ℤ)) * (2 * (K : ℤ) - ((q : ℤ) + (D : ℤ))) -
            ((q : ℤ) + 1) * (K : ℤ) =
            (q : ℤ) * ((K : ℤ) - (q : ℤ) - 2 * (D : ℤ)) +
            ((2 * (D : ℤ) - 1) * (K : ℤ) - (D : ℤ) ^ 2) := by ring
        zify [hqd_le2K]
        linarith only [hid, hqterm, h2]
      exact hqd_ok.trans hmon
    have h2n_lt : 2 * n ≤ D * (s * (2 * K - s)) := by
      calc 2 * n ≤ (q + 1) * (D * K) := le_of_lt hq_hi
        _ = D * ((q + 1) * K) := by ring
        _ ≤ D * (s * (2 * K - s)) := Nat.mul_le_mul_left D hquad
    have hss_le : s * (2 * K - s) + s * (s - 1) ≤ 2 * s * K := by
      have h1' : s * (2 * K - s) + s * s = 2 * s * K := by
        calc s * (2 * K - s) + s * s = s * (2 * K - s + s) := (Nat.mul_add s (2 * K - s) s).symm
          _ = s * (2 * K) := by rw [Nat.sub_add_cancel (by omega : s ≤ 2 * K)]
          _ = 2 * s * K := by ring
      have h2' : s * (s - 1) ≤ s * s := Nat.mul_le_mul_left s (Nat.sub_le s 1)
      omega
    have h3 : 2 * D * (t + s * (s - 1) / 2) ≤ 2 * D * (s * K) := by
      have h4 : 2 * D * (t + s * (s - 1) / 2) = 2 * (D * t) + D * (s * (s - 1)) := by
        linarith only [h1]
      have h5 : 2 * (D * t) ≤ 2 * n := by omega
      have h6 : D * (s * (2 * K - s)) + D * (s * (s - 1)) ≤ D * (2 * s * K) := by
        rw [← Nat.mul_add]
        exact Nat.mul_le_mul_left D hss_le
      have h7 : D * (2 * s * K) = 2 * D * (s * K) := by ring
      linarith only [h4, h5, h2n_lt, h6, h7]
    exact Nat.le_of_mul_le_mul_left h3 (by positivity)
  obtain ⟨I, hIsub, hIcard, hIsum⟩ := subsetSum_range_card K s t hs_le_K1 ht_lo ht_hi
  have hinj : Function.Injective (fun k => r₀ + k * D) := by
    intro a b hab
    dsimp only at hab
    have : a * D = b * D := by omega
    exact Nat.eq_of_mul_eq_mul_right hD_pos this
  refine ⟨I.image (fun k => r₀ + k * D), Finset.image_subset_image hIsub, ?_⟩
  rw [Finset.sum_image (fun a _ b _ h => hinj h), Finset.sum_add_distrib, Finset.sum_const,
    smul_eq_mul, hIcard, ← Finset.sum_mul, hIsum, mul_comm t D, hnt]

private lemma subsetSum_ap_base {D r₀ : ℕ} (hD : 2 ≤ D) (hr₀_pos : 1 ≤ r₀)
    (hr₀_lt : r₀ < D) (hcop : Nat.Coprime r₀ D) :
    ∀ n : ℕ, apA₁ D ≤ n →
      n + apA₁ D ≤ ∑ u ∈ (Finset.range (apK D + 1)).image (fun k => r₀ + k * D), u →
      ∃ T ⊆ (Finset.range (apK D + 1)).image (fun k => r₀ + k * D), ∑ u ∈ T, u = n := by
  intro n hn_lo hn_hi
  set U := (Finset.range (apK D + 1)).image (fun k => r₀ + k * D)
  set S := ∑ u ∈ U, u
  by_cases hhalf : 2 * n ≤ S
  · exact subsetSum_ap_base_half hD hr₀_pos hr₀_lt hcop n hn_lo hhalf
  · have hm_lo : apA₁ D ≤ S - n := by omega
    have hm_half : 2 * (S - n) ≤ S := by omega
    obtain ⟨T', hT'sub, hT'sum⟩ :=
      subsetSum_ap_base_half hD hr₀_pos hr₀_lt hcop (S - n) hm_lo hm_half
    refine ⟨U \ T', Finset.sdiff_subset, ?_⟩
    have hsplit : ∑ u ∈ U \ T', u + ∑ u ∈ T', u = S := Finset.sum_sdiff hT'sub
    omega

private lemma subsetSum_mul_step {U₁ U₂ : Finset ℕ} {A₁ p : ℕ}
    (hA₁ : 1 ≤ A₁) (hp : 2 ≤ p)
    (hdisj : Disjoint U₁ (U₂.image (p * ·)))
    (hcov₁ : ∀ n, A₁ ≤ n → n + A₁ ≤ ∑ u ∈ U₁, u → ∃ T ⊆ U₁, ∑ u ∈ T, u = n)
    (hcov₂ : ∀ n, A₁ ≤ n → n + A₁ ≤ ∑ u ∈ U₂, u → ∃ T ⊆ U₂, ∑ u ∈ T, u = n)
    (hgap₁ : p * A₁ + 2 * A₁ ≤ ∑ u ∈ U₁, u + 1)
    (hgap₂ : 2 * A₁ ≤ ∑ u ∈ U₂, u) :
    ∀ n, A₁ ≤ n → n + A₁ ≤ ∑ u ∈ (U₁ ∪ U₂.image (p * ·)), u →
      ∃ T ⊆ (U₁ ∪ U₂.image (p * ·)), ∑ u ∈ T, u = n := by
  intro n hn_lo hn_hi
  have hp_pos : 0 < p := by omega
  have hinj : Function.Injective (p * ·) := fun a b h => Nat.eq_of_mul_eq_mul_left hp_pos h
  have hsum_img : ∀ T₂ : Finset ℕ, ∑ u ∈ T₂.image (p * ·), u = p * ∑ u ∈ T₂, u := by
    intro T₂
    rw [Finset.sum_image (fun a _ b _ h => hinj h), Finset.mul_sum]
  have hsum_tot : ∑ u ∈ U₁ ∪ U₂.image (p * ·), u = (∑ u ∈ U₁, u) + p * (∑ u ∈ U₂, u) := by
    rw [Finset.sum_union hdisj, hsum_img]
  set S₁ := ∑ u ∈ U₁, u
  set S₂ := ∑ u ∈ U₂, u
  rw [hsum_tot] at hn_hi
  have hcombine : ∀ T₁ T₂ : Finset ℕ, T₁ ⊆ U₁ → T₂ ⊆ U₂ →
      (∑ u ∈ T₁, u) + p * (∑ u ∈ T₂, u) = n →
      ∃ T ⊆ (U₁ ∪ U₂.image (p * ·)), ∑ u ∈ T, u = n := by
    intro T₁ T₂ hT₁ hT₂ heq
    refine ⟨T₁ ∪ T₂.image (p * ·), Finset.union_subset_union hT₁ (Finset.image_subset_image hT₂), ?_⟩
    have hd : Disjoint T₁ (T₂.image (p * ·)) :=
      hdisj.mono hT₁ (Finset.image_subset_image hT₂)
    rw [Finset.sum_union hd, hsum_img, heq]
  by_cases hc1 : n + A₁ ≤ S₁
  · obtain ⟨T₁, hT₁, hT₁sum⟩ := hcov₁ n hn_lo hc1
    exact hcombine T₁ ∅ hT₁ (Finset.empty_subset _) (by simp [hT₁sum])
  · by_cases hc2 : p * S₂ + A₁ ≤ n
    · set x := n - p * S₂
      have hx_lo : A₁ ≤ x := by omega
      have hx_hi : x + A₁ ≤ S₁ := by omega
      obtain ⟨T₁, hT₁, hT₁sum⟩ := hcov₁ x hx_lo hx_hi
      refine hcombine T₁ U₂ hT₁ (Finset.Subset.refl _) ?_
      change (∑ u ∈ T₁, u) + p * S₂ = n
      rw [hT₁sum]
      omega
    · set y := min (S₂ - A₁) ((n - A₁) / p)
      have hy_lo : A₁ ≤ y := by
        apply le_min
        · omega
        · have hpa : p * A₁ ≤ n - A₁ := by omega
          exact (Nat.le_div_iff_mul_le hp_pos).mpr (by rw [mul_comm]; exact hpa)
      have hy_hi : y + A₁ ≤ S₂ := by
        have : y ≤ S₂ - A₁ := min_le_left _ _
        omega
      have hpy_le : p * y ≤ n - A₁ := by
        have hy_le : y ≤ (n - A₁) / p := min_le_right _ _
        calc p * y ≤ p * ((n - A₁) / p) := Nat.mul_le_mul_left p hy_le
          _ ≤ n - A₁ := Nat.mul_div_le (n - A₁) p
      set x := n - p * y
      have hx_add : x + p * y = n := by omega
      have hx_lo : A₁ ≤ x := by omega
      have hx_hi : x + A₁ ≤ S₁ := by
        rcases min_cases (S₂ - A₁) ((n - A₁) / p) with ⟨hy_eq, _⟩ | ⟨hy_eq, _⟩
        · have hy_eq' : y = S₂ - A₁ := hy_eq
          have hpy : p * y + p * A₁ = p * S₂ := by
            rw [hy_eq', ← Nat.mul_add, Nat.sub_add_cancel (by omega : A₁ ≤ S₂)]
          omega
        · have hy_eq' : y = (n - A₁) / p := hy_eq
          have hlt : n - A₁ < p * (y + 1) := by
            rw [hy_eq']
            exact Nat.lt_mul_div_succ (n - A₁) hp_pos
          have hp_le_pA : p ≤ p * A₁ := Nat.le_mul_of_pos_right p (by omega)
          have hmul1 : p * (y + 1) = p * y + p := by ring
          have hnA : n - A₁ + A₁ = n := by omega
          linarith only [hx_add, hlt, hp_le_pA, hmul1, hnA, hgap₁]
      obtain ⟨T₁, hT₁, hT₁sum⟩ := hcov₁ x hx_lo hx_hi
      obtain ⟨T₂, hT₂, hT₂sum⟩ := hcov₂ y hy_lo hy_hi
      exact hcombine T₁ T₂ hT₁ hT₂ (by rw [hT₁sum, hT₂sum]; omega)

private lemma frobenius_interval {c c' A₁ B₁ n : ℕ}
    (hc : 1 ≤ c) (hc' : 1 ≤ c') (hcop : Nat.Coprime c c')
    (hL : max c c' ≤ B₁ - A₁)
    (hlo : (c + c') * A₁ + c * c' ≤ n)
    (hhi : n + c * c' ≤ (c + c') * B₁) :
    ∃ s t : ℕ, A₁ ≤ s ∧ s ≤ B₁ ∧ A₁ ≤ t ∧ t ≤ B₁ ∧ c * s + c' * t = n := by
  have hc_le : c ≤ B₁ - A₁ := le_trans (le_max_left c c') hL
  have hc'_le : c' ≤ B₁ - A₁ := le_trans (le_max_right c c') hL
  have hA₁B₁ : A₁ ≤ B₁ := by omega
  set L := B₁ - A₁
  have hB₁_eq : B₁ = A₁ + L := by omega
  set n' := n - (c + c') * A₁
  have hn'_add : (c + c') * A₁ + n' = n := by omega
  have hn'_lo : c * c' ≤ n' := by omega
  have hn'_hi : n' + c * c' ≤ (c + c') * L := by
    have h1 : (c + c') * B₁ = (c + c') * A₁ + (c + c') * L := by
      rw [hB₁_eq]; ring
    linarith only [hhi, hn'_add, h1]
  by_cases hcase : n' ≤ c * L
  · obtain ⟨y, _, hy_lt, hy_mod⟩ :=
      exists_cong_in_interval (m := c) (r := c') (n := n') (L := 0) (by omega) hcop.symm
    simp only [zero_add] at hy_lt
    have hy_le : y ≤ L := by omega
    have hc'y_le : c' * y ≤ n' := by
      have : c' * y ≤ c' * c := Nat.mul_le_mul_left c' (le_of_lt hy_lt)
      linarith only [this, hn'_lo, show c' * c = c * c' by ring]
    have hdiv : c ∣ (n' - c' * y) := by
      apply dvd_sub_of_mod_eq hc'y_le
      rw [mul_comm c' y]
      exact hy_mod.symm
    let x := (n' - c' * y) / c
    have hcx : c * x = n' - c' * y := Nat.mul_div_cancel' hdiv
    have hxy : c * x + c' * y = n' := by omega
    have hx_le : x ≤ L := by
      have : c * x ≤ c * L := by omega
      exact Nat.le_of_mul_le_mul_left this (by omega)
    refine ⟨A₁ + x, A₁ + y, Nat.le_add_right _ _, by linarith only [hx_le, hB₁_eq],
      Nat.le_add_right _ _, by linarith only [hy_le, hB₁_eq], ?_⟩
    have hexp : c * (A₁ + x) + c' * (A₁ + y) = (c + c') * A₁ + (c * x + c' * y) := by ring
    linarith only [hexp, hxy, hn'_add]
  · obtain ⟨x, hx_ge, hx_lt, hx_mod⟩ :=
      exists_cong_in_interval (m := c') (r := c) (n := n') (L := L - c' + 1) (by omega) hcop
    have hx_le : x ≤ L := by omega
    have hcx_le : c * x ≤ n' := by
      have : c * x ≤ c * L := Nat.mul_le_mul_left c hx_le
      omega
    have hdiv : c' ∣ (n' - c * x) := by
      apply dvd_sub_of_mod_eq hcx_le
      rw [mul_comm c x]
      exact hx_mod.symm
    let y := (n' - c * x) / c'
    have hc'y : c' * y = n' - c * x := Nat.mul_div_cancel' hdiv
    have hxy : c * x + c' * y = n' := by omega
    have hy_le : y ≤ L := by
      have h1 : c * L ≤ c * x + c * c' := by
        have : L ≤ x + c' := by omega
        have hmul := Nat.mul_le_mul_left c this
        linarith only [hmul, show c * (x + c') = c * x + c * c' by ring]
      have h2 : c' * y ≤ c' * L := by
        have h3 : (c + c') * L = c * L + c' * L := by ring
        linarith only [h1, hxy, hn'_hi, h3]
      exact Nat.le_of_mul_le_mul_left h2 (by omega)
    refine ⟨A₁ + x, A₁ + y, Nat.le_add_right _ _, by linarith only [hx_le, hB₁_eq],
      Nat.le_add_right _ _, by linarith only [hy_le, hB₁_eq], ?_⟩
    have hexp : c * (A₁ + x) + c' * (A₁ + y) = (c + c') * A₁ + (c * x + c' * y) := by ring
    linarith only [hexp, hxy, hn'_add]

/- ### Section 2: Divergence of `∏ (1 + 1/p)` over large primes -/

private lemma one_add_sum_le_prod_one_add (S : Finset ℕ) (g : ℕ → ℝ)
    (hg : ∀ x ∈ S, 0 ≤ g x) :
    1 + ∑ x ∈ S, g x ≤ ∏ x ∈ S, (1 + g x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hga : 0 ≤ g a := hg a (Finset.mem_insert_self a s)
    have hgs : ∀ x ∈ s, 0 ≤ g x := fun x hx => hg x (Finset.mem_insert_of_mem hx)
    have hs_nonneg : 0 ≤ ∑ x ∈ s, g x := Finset.sum_nonneg hgs
    have hih := ih hgs
    nlinarith only [hga, hs_nonneg, hih]

private lemma primesBelow_mono {a b : ℕ} (h : a ≤ b) : a.primesBelow ⊆ b.primesBelow := by
  intro p hp
  rw [Nat.mem_primesBelow] at hp ⊢
  exact ⟨lt_of_lt_of_le hp.1 h, hp.2⟩

private lemma exists_large_prime_recip_sum (B : ℕ) :
    ∀ m : ℕ, ∃ N : ℕ, B ≤ N ∧ (m : ℝ) / 2 ≤ ∑ p ∈ N.primesBelow \ B.primesBelow, (1 / (p : ℝ)) := by
  intro m
  induction m with
  | zero =>
    exact ⟨B, le_rfl, by simp⟩
  | succ m ih =>
    obtain ⟨N₁, hBN₁, hsum₁⟩ := ih
    let N₂ := max N₁ (4 ^ (N₁.primesBelow.card + 1)).succ
    have hN₁N₂ : N₁ ≤ N₂ := le_max_left _ _
    have hBN₂ : B ≤ N₂ := hBN₁.trans hN₁N₂
    have hsub1 : (4 ^ (N₁.primesBelow.card + 1)).succ.primesBelow \ N₁.primesBelow ⊆
        N₂.primesBelow \ N₁.primesBelow :=
      Finset.sdiff_subset_sdiff (primesBelow_mono (le_max_right _ _)) (Finset.Subset.refl _)
    have hblock : (1 : ℝ) / 2 ≤ ∑ p ∈ N₂.primesBelow \ N₁.primesBelow, (1 / (p : ℝ)) := by
      calc (1 : ℝ) / 2
        _ ≤ ∑ p ∈ (4 ^ (N₁.primesBelow.card + 1)).succ.primesBelow \ N₁.primesBelow,
              (1 / (p : ℝ)) := one_half_le_sum_primes_ge_one_div N₁
        _ ≤ ∑ p ∈ N₂.primesBelow \ N₁.primesBelow, (1 / (p : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub1 (fun p _ _ => by positivity)
    have hunion : N₂.primesBelow \ B.primesBelow =
        (N₂.primesBelow \ N₁.primesBelow) ∪ (N₁.primesBelow \ B.primesBelow) := by
      ext p
      simp only [Finset.mem_sdiff, Finset.mem_union]
      have h1 := primesBelow_mono hBN₁
      have h2 := primesBelow_mono hN₁N₂
      constructor
      · intro ⟨hp2, hpB⟩
        by_cases hp1 : p ∈ N₁.primesBelow
        · exact Or.inr ⟨hp1, hpB⟩
        · exact Or.inl ⟨hp2, hp1⟩
      · rintro (⟨hp2, hp1⟩ | ⟨hp1, hpB⟩)
        · exact ⟨hp2, fun hpB => hp1 (h1 hpB)⟩
        · exact ⟨h2 hp1, hpB⟩
    have hdisj : Disjoint (N₂.primesBelow \ N₁.primesBelow) (N₁.primesBelow \ B.primesBelow) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      exact (Finset.mem_sdiff.mp hp1).2 (Finset.mem_sdiff.mp hp2).1
    refine ⟨N₂, hBN₂, ?_⟩
    rw [hunion, Finset.sum_union hdisj]
    push_cast
    linarith only [hsum₁, hblock]

private lemma exists_large_prime_prod (B : ℕ) (C : ℝ) :
    ∃ N : ℕ, B ≤ N ∧ C ≤ ∏ p ∈ N.primesBelow \ B.primesBelow, (1 + 1 / (p : ℝ)) := by
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * max C 0)
  obtain ⟨N, hBN, hsum⟩ := exists_large_prime_recip_sum B m
  refine ⟨N, hBN, ?_⟩
  have hprod := one_add_sum_le_prod_one_add (N.primesBelow \ B.primesBelow)
    (fun p => 1 / (p : ℝ)) (fun p _ => by positivity)
  have hC : C ≤ max C 0 := le_max_left _ _
  linarith only [hm, hsum, hprod, hC]

/- ### Section 3: Prime-product tower across all residue units `(ZMod d)ˣ` -/

private lemma coprime_prod_filter_coprime (S : Finset ℕ) (D : ℕ) :
    Nat.Coprime (∏ n ∈ S.filter (fun n => Nat.Coprime n D), n) D := by
  exact Nat.Coprime.prod_left (fun n hn => (Finset.mem_filter.mp hn).2)

private lemma prime_coprime_apM₀ {p D : ℕ} (hp : Nat.Prime p) (hgt : apB₀ D < p) :
    Nat.Coprime p (apM₀ D) := by
  rw [hp.coprime_iff_not_dvd]
  intro hdvd
  obtain ⟨n, hn, hpn⟩ := (hp.prime.dvd_finsetProd_iff (fun n => n)).mp hdvd
  have hnIcc := (Finset.mem_filter.mp hn).1
  rw [Finset.mem_Icc] at hnIcc
  have hple : p ≤ n := Nat.le_of_dvd (by omega) hpn
  omega

private lemma base_M0_bounds {D : ℕ} (hD : 2 ≤ D) :
    apB₀ D < apM₀ D ∧ 7 * D ^ 4 ≤ apM₀ D := by
  obtain ⟨_, hD3, _, _, _, _⟩ := pow_bounds_of_two_le hD
  have hD_pos : 0 < D := by omega
  have hK_eq : apK D = 20 * D ^ 3 := rfl
  have hK : 160 ≤ apK D := by omega
  have hB₀_eq : apB₀ D = (apK D + 1) * D := rfl
  set S := (Finset.Icc 1 (apB₀ D)).filter (fun n => Nat.Coprime n D)
  let W : Finset ℕ := {1 + D, 1 + 2 * D, 1 + 3 * D, 1 + 4 * D, 1 + apK D * D}
  have hcop_add : ∀ k : ℕ, Nat.Coprime (1 + k * D) D := by
    intro k
    have h1 : (1 + k * D) % D = 1 % D := by
      rw [add_comm, Nat.mul_add_mod_self_right]
    rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, h1]
    simp [Nat.mod_eq_of_lt (by omega : 1 < D)]
  have hWsub : W ⊆ S := by
    intro x hx
    simp only [W, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, ?_⟩, ?_⟩
      · rw [hB₀_eq]; exact Nat.le_trans (by omega) (Nat.mul_le_mul_right D (by omega : 2 ≤ apK D + 1))
      · have := hcop_add 1; simp only [one_mul] at this; exact this
    · refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, ?_⟩, hcop_add 2⟩
      rw [hB₀_eq]; exact Nat.le_trans (by omega) (Nat.mul_le_mul_right D (by omega : 3 ≤ apK D + 1))
    · refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, ?_⟩, hcop_add 3⟩
      rw [hB₀_eq]; exact Nat.le_trans (by omega) (Nat.mul_le_mul_right D (by omega : 4 ≤ apK D + 1))
    · refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, ?_⟩, hcop_add 4⟩
      rw [hB₀_eq]; exact Nat.le_trans (by omega) (Nat.mul_le_mul_right D (by omega : 5 ≤ apK D + 1))
    · refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, ?_⟩, hcop_add (apK D)⟩
      rw [hB₀_eq]; rw [Nat.add_mul, one_mul]; omega
  have hdvd : (∏ n ∈ W, n) ∣ apM₀ D := Finset.prod_dvd_prod_of_subset W S id hWsub
  have hM₀_pos : 0 < apM₀ D := by
    apply Finset.prod_pos
    intro n hn
    have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
    omega
  have hprod_le : ∏ n ∈ W, n ≤ apM₀ D := Nat.le_of_dvd hM₀_pos hdvd
  have hne_mul : ∀ a b : ℕ, a ≠ b → 1 + a * D ≠ 1 + b * D := by
    intro a b hab heq
    have : a * D = b * D := by omega
    exact hab (Nat.eq_of_mul_eq_mul_right hD_pos this)
  have hWprod : ∏ n ∈ W, n =
      (1 + D) * (1 + 2 * D) * (1 + 3 * D) * (1 + 4 * D) * (1 + apK D * D) := by
    have h1 : 1 + D ∉ ({1 + 2 * D, 1 + 3 * D, 1 + 4 * D, 1 + apK D * D} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa using hne_mul 1 2 (by omega)
      · simpa using hne_mul 1 3 (by omega)
      · simpa using hne_mul 1 4 (by omega)
      · simpa using hne_mul 1 (apK D) (by omega)
    have h2 : 1 + 2 * D ∉ ({1 + 3 * D, 1 + 4 * D, 1 + apK D * D} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hne_mul 2 3 (by omega), hne_mul 2 4 (by omega), hne_mul 2 (apK D) (by omega)⟩
    have h3 : 1 + 3 * D ∉ ({1 + 4 * D, 1 + apK D * D} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hne_mul 3 4 (by omega), hne_mul 3 (apK D) (by omega)⟩
    have h4 : 1 + 4 * D ∉ ({1 + apK D * D} : Finset ℕ) := by
      simp only [Finset.mem_singleton]
      exact hne_mul 4 (apK D) (by omega)
    dsimp [W]
    rw [Finset.prod_insert h1, Finset.prod_insert h2, Finset.prod_insert h3,
      Finset.prod_insert h4, Finset.prod_singleton]
    ring
  rw [hWprod] at hprod_le
  have h1234 : 24 * D ^ 4 < (1 + D) * (1 + 2 * D) * (1 + 3 * D) * (1 + 4 * D) := by
    have hpol : (1 + D) * (1 + 2 * D) * (1 + 3 * D) * (1 + 4 * D) =
        24 * D ^ 4 + 50 * D ^ 3 + 35 * D ^ 2 + 10 * D + 1 := by ring
    omega
  have h1K : apB₀ D < (1 + D) * (1 + apK D * D) := by
    have hpol : (1 + D) * (1 + apK D * D) = apK D * D * D + apK D * D + D + 1 := by ring
    rw [hB₀_eq, Nat.add_mul, one_mul, hpol]
    omega
  have hpos_mid : 0 < (1 + 2 * D) * (1 + 3 * D) * (1 + 4 * D) := by positivity
  have hpos_last : 0 < 1 + apK D * D := by omega
  constructor
  · calc apB₀ D < (1 + D) * (1 + apK D * D) := h1K
      _ ≤ (1 + D) * (1 + apK D * D) * ((1 + 2 * D) * (1 + 3 * D) * (1 + 4 * D)) :=
          Nat.le_mul_of_pos_right _ hpos_mid
      _ = (1 + D) * (1 + 2 * D) * (1 + 3 * D) * (1 + 4 * D) * (1 + apK D * D) := by ring
      _ ≤ apM₀ D := hprod_le
  · calc 7 * D ^ 4 ≤ 24 * D ^ 4 := by omega
      _ ≤ (1 + D) * (1 + 2 * D) * (1 + 3 * D) * (1 + 4 * D) := le_of_lt h1234
      _ ≤ (1 + D) * (1 + 2 * D) * (1 + 3 * D) * (1 + 4 * D) * (1 + apK D * D) :=
          Nat.le_mul_of_pos_right _ hpos_last
      _ ≤ apM₀ D := hprod_le

private lemma prime_tower_exists {d x₀ y₀ : ℕ} [NeZero d] (hd : 1 ≤ d) (hx₀ : 1 ≤ x₀)
    (hy₀ : 1 ≤ y₀) (hxd : Nat.Coprime x₀ d) (hyd : Nat.Coprime y₀ d) (hne : x₀ ≠ y₀) :
    ∀ N : ℕ, apB₀ (d * (x₀ * y₀)) + 1 ≤ N →
      ∃ (U : (ZMod d)ˣ → Finset ℕ) (Q : ℕ),
        apB₀ (d * (x₀ * y₀)) ≤ Q ∧ Q < N ∧ (∀ p : ℕ, Nat.Prime p → Q < p → N ≤ p) ∧
        (∀ r : (ZMod d)ˣ, ∀ u ∈ U r,
          u ∣ apMN (d * (x₀ * y₀)) N ∧ u < apMN (d * (x₀ * y₀)) N ∧ (u : ZMod d) = r.val) ∧
        (∀ r : (ZMod d)ˣ, ∀ n : ℕ, apA₁ (d * (x₀ * y₀)) ≤ n →
          n + apA₁ (d * (x₀ * y₀)) ≤ ∑ u ∈ U r, u → ∃ T ⊆ U r, ∑ u ∈ T, u = n) ∧
        (∀ r : (ZMod d)ˣ, (2 * Q + 2) * apA₁ (d * (x₀ * y₀)) ≤ ∑ u ∈ U r, u) ∧
        (∀ r : (ZMod d)ˣ,
          apMu0 (d * (x₀ * y₀)) * (∏ p ∈ apPN (apB₀ (d * (x₀ * y₀))) N, (1 + 1 / (p : ℝ))) ≤
          ((∑ u ∈ U r, u : ℕ) : ℝ) / (apMN (d * (x₀ * y₀)) N : ℝ)) := by
  set D := d * (x₀ * y₀)
  have hxy_ge2 : 2 ≤ x₀ * y₀ := by
    by_cases h1 : x₀ = 1
    · have hy2 : 2 ≤ y₀ := by omega
      calc 2 ≤ y₀ := hy2
        _ = 1 * y₀ := (one_mul y₀).symm
        _ = x₀ * y₀ := by rw [h1]
    · have hx2 : 2 ≤ x₀ := by omega
      exact le_trans hx2 (Nat.le_mul_of_pos_right x₀ hy₀)
  have hD : 2 ≤ D := le_trans hxy_ge2 (Nat.le_mul_of_pos_left (x₀ * y₀) hd)
  have hD_pos : 0 < D := by omega
  obtain ⟨_, hD3, _, _, _, _⟩ := pow_bounds_of_two_le hD
  have hK_eq : apK D = 20 * D ^ 3 := rfl
  have hA₁_eq : apA₁ D = 3 * D ^ 3 := rfl
  have hB₀_eq : apB₀ D = (apK D + 1) * D := rfl
  have hA₁_pos : 1 ≤ apA₁ D := by omega
  have hK_ge : 160 ≤ apK D := by omega
  have hD_le_B₀ : D ≤ apB₀ D := by
    rw [hB₀_eq]
    exact Nat.le_mul_of_pos_left D (by omega)
  have hB₀_ge2 : 2 ≤ apB₀ D := by omega
  have hM₀_bounds := base_M0_bounds hD
  have hB₀_lt_M₀ : apB₀ D < apM₀ D := hM₀_bounds.1
  have hM₀_pos : 0 < apM₀ D := by omega
  have hd_cop_xy : Nat.Coprime d (x₀ * y₀) := (hxd.mul_left hyd).symm
  -- Prove by induction on `k` where `N = apB₀ D + 1 + k`.
  suffices hmain : ∀ k : ℕ,
      let N := apB₀ D + 1 + k
      ∃ (U : (ZMod d)ˣ → Finset ℕ) (Q : ℕ),
        apB₀ D ≤ Q ∧ Q < N ∧ (∀ p : ℕ, Nat.Prime p → Q < p → N ≤ p) ∧
        (∀ r : (ZMod d)ˣ, ∀ u ∈ U r, u ∣ apMN D N ∧ u < apMN D N ∧ (u : ZMod d) = r.val) ∧
        (∀ r : (ZMod d)ˣ, ∀ n : ℕ, apA₁ D ≤ n → n + apA₁ D ≤ ∑ u ∈ U r, u →
          ∃ T ⊆ U r, ∑ u ∈ T, u = n) ∧
        (∀ r : (ZMod d)ˣ, (2 * Q + 2) * apA₁ D ≤ ∑ u ∈ U r, u) ∧
        (∀ r : (ZMod d)ˣ, apMu0 D * (∏ p ∈ apPN (apB₀ D) N, (1 + 1 / (p : ℝ))) ≤
          ((∑ u ∈ U r, u : ℕ) : ℝ) / (apMN D N : ℝ)) by
    intro N hN
    have hk := hmain (N - (apB₀ D + 1))
    have heq : apB₀ D + 1 + (N - (apB₀ D + 1)) = N := by omega
    simpa [heq] using hk
  intro k
  induction k with
  | zero =>
    have hP0 : apPN (apB₀ D) (apB₀ D + 1 + 0) = ∅ := by simp [apPN]
    have hMN0 : apMN D (apB₀ D + 1 + 0) = apM₀ D := by simp [apMN, hP0]
    have hr₀_ex : ∀ r : (ZMod d)ˣ,
        ∃ r₀ : ℕ, 1 ≤ r₀ ∧ r₀ < D ∧ Nat.Coprime r₀ D ∧ (r₀ : ZMod d) = r.val := by
      intro r
      let cr := Nat.chineseRemainder hd_cop_xy r.val.val 1
      let r₀ := cr.val % D
      have hmod_d : r₀ ≡ r.val.val [MOD d] := by
        have h1 : cr.val % D ≡ cr.val [MOD d] :=
          (Nat.mod_modEq cr.val D).of_dvd (dvd_mul_right d (x₀ * y₀))
        exact h1.trans cr.property.1
      have hmod_xy : r₀ ≡ 1 [MOD x₀ * y₀] := by
        have h1 : cr.val % D ≡ cr.val [MOD x₀ * y₀] :=
          (Nat.mod_modEq cr.val D).of_dvd (dvd_mul_left (x₀ * y₀) d)
        exact h1.trans cr.property.2
      have hr₀_lt : r₀ < D := Nat.mod_lt cr.val hD_pos
      have hr₀_pos : 1 ≤ r₀ := by
        by_contra h0
        have hr0 : r₀ = 0 := by omega
        have : 0 % (x₀ * y₀) = 1 % (x₀ * y₀) := by simpa [hr0, Nat.ModEq] using hmod_xy
        rw [Nat.zero_mod, Nat.mod_eq_of_lt (by omega : 1 < x₀ * y₀)] at this
        omega
      have hcop_d : Nat.Coprime r₀ d := by
        have hrcop : Nat.Coprime r.val.val d := by
          have hu : IsUnit (r.val : ZMod d) := r.isUnit
          rw [← ZMod.natCast_zmod_val r.val] at hu
          exact (ZMod.isUnit_iff_coprime r.val.val d).mp hu
        rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, show r₀ % d = r.val.val % d from hmod_d]
        rw [← Nat.gcd_rec, Nat.gcd_comm]
        exact hrcop
      have hcop_xy : Nat.Coprime r₀ (x₀ * y₀) := by
        rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec,
          show r₀ % (x₀ * y₀) = 1 % (x₀ * y₀) from hmod_xy]
        rw [Nat.mod_eq_of_lt (by omega : 1 < x₀ * y₀)]
        simp
      have hcop_D : Nat.Coprime r₀ D := hcop_d.mul_right hcop_xy
      have hcast_d : (r₀ : ZMod d) = r.val := by
        have h1 : (r₀ : ZMod d) = (r.val.val : ZMod d) :=
          (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod_d
        rw [h1, ZMod.natCast_zmod_val]
      exact ⟨r₀, hr₀_pos, hr₀_lt, hcop_D, hcast_d⟩
    choose r₀ hr₀_pos hr₀_lt hr₀_cop hr₀_cast using hr₀_ex
    let U : (ZMod d)ˣ → Finset ℕ :=
      fun r => (Finset.range (apK D + 1)).image (fun j => r₀ r + j * D)
    refine ⟨U, apB₀ D, le_rfl, by omega, fun p _ h1 => by omega, ?_, ?_, ?_, ?_⟩
    · intro r u hu
      rw [hMN0]
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
      have hj_le : j ≤ apK D := by have := Finset.mem_range.mp hj; omega
      have hu_ge : 1 ≤ r₀ r + j * D := by have := hr₀_pos r; omega
      have hu_le : r₀ r + j * D ≤ apB₀ D := by
        have hlt := hr₀_lt r
        have hmul : j * D ≤ apK D * D := Nat.mul_le_mul_right D hj_le
        rw [hB₀_eq, Nat.add_mul, one_mul]
        omega
      have hu_cop : Nat.Coprime (r₀ r + j * D) D := by
        have hmod : (r₀ r + j * D) % D = r₀ r % D := by
          rw [add_comm, Nat.mul_add_mod_self_right]
        rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, hmod, ← Nat.gcd_rec, Nat.gcd_comm]
        exact hr₀_cop r
      have hmem : r₀ r + j * D ∈ (Finset.Icc 1 (apB₀ D)).filter (fun n => Nat.Coprime n D) :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hu_ge, hu_le⟩, hu_cop⟩
      refine ⟨Finset.dvd_prod_of_mem _ hmem, lt_of_le_of_lt hu_le hB₀_lt_M₀, ?_⟩
      have hD_cast : (D : ZMod d) = 0 := by
        dsimp [D]
        push_cast
        simp
      push_cast
      rw [hD_cast, mul_zero, add_zero, hr₀_cast r]
    · intro r n hn_lo hn_hi
      exact subsetSum_ap_base hD (hr₀_pos r) (hr₀_lt r) (hr₀_cop r) n hn_lo hn_hi
    · intro r
      have hS := sum_ap_image D (r₀ r) (apK D) hD_pos
      have hS_ge : D * (apK D * (apK D + 1) / 2) ≤ ∑ u ∈ U r, u := by
        dsimp [U]; rw [hS]; omega
      have h2triK : 2 * (apK D * (apK D + 1) / 2) = apK D * (apK D + 1) := by
        have h := two_mul_tri (apK D + 1)
        rw [Nat.add_sub_cancel, mul_comm (apK D + 1) (apK D)] at h
        exact h
      have hDK : 10 * D ^ 3 * apB₀ D ≤ D * (apK D * (apK D + 1) / 2) := by
        have h1 : 2 * (D * (apK D * (apK D + 1) / 2)) = D * apK D * (apK D + 1) := by
          calc 2 * (D * (apK D * (apK D + 1) / 2)) = D * (2 * (apK D * (apK D + 1) / 2)) := by ring
            _ = D * (apK D * (apK D + 1)) := by rw [h2triK]
            _ = D * apK D * (apK D + 1) := by ring
        have h2 : 2 * (10 * D ^ 3 * apB₀ D) = D * apK D * (apK D + 1) := by
          rw [hB₀_eq, hK_eq]; ring
        omega
      have hgoal : (2 * apB₀ D + 2) * apA₁ D ≤ 10 * D ^ 3 * apB₀ D := by
        have h1 : (2 * apB₀ D + 2) * apA₁ D = 6 * D ^ 3 * apB₀ D + 6 * D ^ 3 := by
          rw [hA₁_eq]; ring
        have h2 : 6 * D ^ 3 ≤ 4 * D ^ 3 * apB₀ D := by
          have : 6 ≤ 4 * apB₀ D := by omega
          have hmul := Nat.mul_le_mul_left (D ^ 3) this
          linarith only [hmul, show D ^ 3 * 6 = 6 * D ^ 3 by ring,
            show D ^ 3 * (4 * apB₀ D) = 4 * D ^ 3 * apB₀ D by ring]
        have hsum : 6 * D ^ 3 * apB₀ D + 4 * D ^ 3 * apB₀ D = 10 * D ^ 3 * apB₀ D := by ring
        linarith only [h1, h2, hsum]
      exact hgoal.trans (hDK.trans hS_ge)
    · intro r
      rw [hP0, hMN0, Finset.prod_empty, mul_one]
      have hS := sum_ap_image D (r₀ r) (apK D) hD_pos
      have hS_ge : D * apK D * (apK D + 1) / 2 ≤ ∑ u ∈ U r, u := by
        have h1 : D * (apK D * (apK D + 1) / 2) = D * apK D * (apK D + 1) / 2 := by
          have hev : Even (apK D * (apK D + 1)) := by
            rw [mul_comm]
            simpa [Nat.add_sub_cancel] using Nat.even_mul_pred_self (apK D + 1)
          obtain ⟨m, hm⟩ := hev
          have h3 : apK D * (apK D + 1) / 2 = m := by omega
          have h4 : D * apK D * (apK D + 1) = 2 * (D * m) := by
            calc D * apK D * (apK D + 1) = D * (apK D * (apK D + 1)) := by ring
              _ = D * (m + m) := by rw [hm]
              _ = 2 * (D * m) := by ring
          rw [h3, h4, Nat.mul_div_right _ (by omega : 0 < 2)]
        dsimp [U]; rw [hS, ← h1]; omega
      dsimp [apMu0]
      gcongr
  | succ k ih =>
    set N := apB₀ D + 1 + k
    have hN_gt_B₀ : apB₀ D < N := by omega
    obtain ⟨U, Q, hB₀Q, hQN, hno_prime, hmem, hcov, hgap, hratio⟩ := ih
    have hMN_pos : 0 < apMN D N := by
      apply Nat.mul_pos hM₀_pos
      apply Finset.prod_pos
      intro p hp
      exact (Nat.prime_of_mem_primesBelow (Finset.mem_sdiff.mp hp).1).pos
    have hsucc_eq : apB₀ D + 1 + (k + 1) = N + 1 := by omega
    rw [hsucc_eq]
    by_cases hNp : Nat.Prime N
    · -- Case: `N` is prime.
      have hN_notmem : N ∉ apPN (apB₀ D) N := by
        intro hmemN
        have := (Nat.mem_primesBelow.mp (Finset.mem_sdiff.mp hmemN).1).1
        omega
      have hP_succ : apPN (apB₀ D) (N + 1) = insert N (apPN (apB₀ D) N) := by
        ext p
        simp only [apPN, Finset.mem_sdiff, Nat.mem_primesBelow, Finset.mem_insert]
        constructor
        · intro ⟨⟨hp1, hpp⟩, hp2⟩
          by_cases hpeq : p = N
          · exact Or.inl hpeq
          · exact Or.inr ⟨⟨by omega, hpp⟩, hp2⟩
        · rintro (rfl | ⟨⟨hp1, hpp⟩, hp2⟩)
          · exact ⟨⟨by omega, hNp⟩, fun h => by omega⟩
          · exact ⟨⟨by omega, hpp⟩, hp2⟩
      have hM_succ : apMN D (N + 1) = N * apMN D N := by
        dsimp [apMN]
        rw [hP_succ, Finset.prod_insert hN_notmem]
        ring
      have hN_cop_M₀ : Nat.Coprime N (apM₀ D) := prime_coprime_apM₀ hNp hN_gt_B₀
      have hN_cop_P : Nat.Coprime N (∏ p ∈ apPN (apB₀ D) N, p) := by
        apply Nat.Coprime.prod_right
        intro p hp
        have hp_lt : p < N := (Nat.mem_primesBelow.mp (Finset.mem_sdiff.mp hp).1).1
        have hpp : Nat.Prime p := Nat.prime_of_mem_primesBelow (Finset.mem_sdiff.mp hp).1
        exact (Nat.coprime_primes hNp hpp).mpr (by omega)
      have hN_cop_MN : Nat.Coprime N (apMN D N) := hN_cop_M₀.mul_right hN_cop_P
      have hN_gt_d : d < N := by
        have hdD : d ≤ D := Nat.le_mul_of_pos_right d (by omega)
        omega
      have hN_cop_d : Nat.Coprime N d := by
        rw [hNp.coprime_iff_not_dvd]
        intro hdvd
        have := Nat.le_of_dvd (by omega) hdvd
        omega
      have hN_le_2Q : N ≤ 2 * Q := by
        obtain ⟨p, hpp, hQp, hp2Q⟩ := Nat.exists_prime_lt_and_le_two_mul Q (by omega)
        have hNp_le : N ≤ p := hno_prime p hpp hQp
        omega
      let uN : (ZMod d)ˣ := ZMod.unitOfCoprime N hN_cop_d
      let U' : (ZMod d)ˣ → Finset ℕ := fun r => U r ∪ (U (uN⁻¹ * r)).image (N * ·)
      have hdisj : ∀ r : (ZMod d)ˣ, Disjoint (U r) ((U (uN⁻¹ * r)).image (N * ·)) := by
        intro r
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx2
        have hxdvd : N * y ∣ apMN D N := (hmem r (N * y) hx1).1
        have hNdvd : N ∣ apMN D N := dvd_trans (dvd_mul_right N y) hxdvd
        exact (hNp.coprime_iff_not_dvd.mp hN_cop_MN) hNdvd
      have hinjN : Function.Injective (N * ·) :=
        fun a b h => Nat.eq_of_mul_eq_mul_left hNp.pos h
      have hsum_U' : ∀ r : (ZMod d)ˣ,
          ∑ u ∈ U' r, u = (∑ u ∈ U r, u) + N * (∑ u ∈ U (uN⁻¹ * r), u) := by
        intro r
        dsimp [U']
        rw [Finset.sum_union (hdisj r), Finset.sum_image (fun a _ b _ h => hinjN h), Finset.mul_sum]
      refine ⟨U', N, by omega, by omega, fun p _ h1 => by omega, ?_, ?_, ?_, ?_⟩
      · intro r u hu
        rw [hM_succ]
        rcases Finset.mem_union.mp hu with hu1 | hu2
        · obtain ⟨hdvd, hlt, hcast⟩ := hmem r u hu1
          refine ⟨dvd_mul_of_dvd_right hdvd N, ?_, hcast⟩
          have h1 : apMN D N < N * apMN D N := lt_mul_of_one_lt_left hMN_pos hNp.one_lt
          omega
        · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu2
          obtain ⟨hdvd, hlt, hcast⟩ := hmem (uN⁻¹ * r) v hv
          refine ⟨mul_dvd_mul_left N hdvd, Nat.mul_lt_mul_of_pos_left hlt hNp.pos, ?_⟩
          push_cast
          rw [hcast]
          have h1 : (N : ZMod d) = uN.val := (ZMod.coe_unitOfCoprime N hN_cop_d).symm
          rw [h1]
          have h2 : uN.val * (uN⁻¹ * r).val = r.val := by
            have : (uN * (uN⁻¹ * r) : (ZMod d)ˣ) = r := by group
            exact_mod_cast congrArg Units.val this
          exact h2
      · intro r n hn_lo hn_hi
        have hgap1 : N * apA₁ D + 2 * apA₁ D ≤ ∑ u ∈ U r, u + 1 := by
          have hg := hgap r
          have hmul : N * apA₁ D ≤ (2 * Q) * apA₁ D := Nat.mul_le_mul_right (apA₁ D) hN_le_2Q
          have hexp : (2 * Q + 2) * apA₁ D = (2 * Q) * apA₁ D + 2 * apA₁ D := by ring
          linarith only [hg, hmul, hexp]
        have hgap2 : 2 * apA₁ D ≤ ∑ u ∈ U (uN⁻¹ * r), u := by
          have hg := hgap (uN⁻¹ * r)
          have hle : 2 ≤ 2 * Q + 2 := by omega
          have hmul : 2 * apA₁ D ≤ (2 * Q + 2) * apA₁ D := Nat.mul_le_mul_right (apA₁ D) hle
          exact hmul.trans hg
        exact subsetSum_mul_step hA₁_pos hNp.two_le (hdisj r) (hcov r) (hcov (uN⁻¹ * r))
          hgap1 hgap2 n hn_lo hn_hi
      · intro r
        rw [hsum_U' r]
        have hg1 := hgap r
        have hg2 := hgap (uN⁻¹ * r)
        have h2Q : 4 ≤ 2 * Q + 2 := by omega
        have h1 : 4 * apA₁ D ≤ ∑ u ∈ U r, u :=
          (Nat.mul_le_mul_right (apA₁ D) h2Q).trans hg1
        have h2 : 4 * apA₁ D ≤ ∑ u ∈ U (uN⁻¹ * r), u :=
          (Nat.mul_le_mul_right (apA₁ D) h2Q).trans hg2
        have h3 : N * (4 * apA₁ D) ≤ N * ∑ u ∈ U (uN⁻¹ * r), u := Nat.mul_le_mul_left N h2
        have hexp : (2 * N + 2) * apA₁ D ≤ 4 * apA₁ D + N * (4 * apA₁ D) := by
          have h4 : 4 * apA₁ D + N * (4 * apA₁ D) = (4 * N + 4) * apA₁ D := by ring
          rw [h4]
          exact Nat.mul_le_mul_right (apA₁ D) (by omega)
        linarith only [h1, h3, hexp]
      · intro r
        rw [hM_succ, hP_succ, Finset.prod_insert hN_notmem, hsum_U' r]
        have hr1 := hratio r
        have hr2 := hratio (uN⁻¹ * r)
        have hN_real_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNp.pos
        have hMN_real_pos : (0 : ℝ) < (apMN D N : ℝ) := by exact_mod_cast hMN_pos
        have hsplit : (((∑ u ∈ U r, u) + N * (∑ u ∈ U (uN⁻¹ * r), u) : ℕ) : ℝ) /
            ((N * apMN D N : ℕ) : ℝ) =
            (1 / (N : ℝ)) * (((∑ u ∈ U r, u : ℕ) : ℝ) / (apMN D N : ℝ)) +
            (((∑ u ∈ U (uN⁻¹ * r), u : ℕ) : ℝ) / (apMN D N : ℝ)) := by
          push_cast
          field_simp
        rw [hsplit]
        have h1 : (1 / (N : ℝ)) * (apMu0 D * ∏ p ∈ apPN (apB₀ D) N, (1 + 1 / (p : ℝ))) ≤
            (1 / (N : ℝ)) * (((∑ u ∈ U r, u : ℕ) : ℝ) / (apMN D N : ℝ)) :=
          mul_le_mul_of_nonneg_left hr1 (by positivity)
        have hcomb : apMu0 D * ((1 + 1 / (N : ℝ)) * ∏ p ∈ apPN (apB₀ D) N, (1 + 1 / (p : ℝ))) =
            (1 / (N : ℝ)) * (apMu0 D * ∏ p ∈ apPN (apB₀ D) N, (1 + 1 / (p : ℝ))) +
            (apMu0 D * ∏ p ∈ apPN (apB₀ D) N, (1 + 1 / (p : ℝ))) := by ring
        linarith only [h1, hr2, hcomb]
    · -- Case: `N` is not prime; nothing changes.
      have hP_eq : apPN (apB₀ D) (N + 1) = apPN (apB₀ D) N := by
        ext p
        simp only [apPN, Finset.mem_sdiff, Nat.mem_primesBelow]
        constructor
        · intro ⟨⟨hp1, hpp⟩, hp2⟩
          have hneN : p ≠ N := fun h => hNp (h ▸ hpp)
          exact ⟨⟨by omega, hpp⟩, hp2⟩
        · intro ⟨⟨hp1, hpp⟩, hp2⟩
          exact ⟨⟨by omega, hpp⟩, hp2⟩
      have hM_eq : apMN D (N + 1) = apMN D N := by
        dsimp [apMN]
        rw [hP_eq]
      refine ⟨U, Q, hB₀Q, by omega, ?_, ?_, hcov, hgap, ?_⟩
      · intro p hpp hQp
        have hle : N ≤ p := hno_prime p hpp hQp
        have hneN : p ≠ N := fun h => hNp (h ▸ hpp)
        omega
      · intro r u hu
        rw [hM_eq]
        exact hmem r u hu
      · intro r
        rw [hP_eq, hM_eq]
        exact hratio r

/- ### Section 4: Subset-sum-to-zero-sum bridge and coprime AP theorem -/

private lemma cancel_to_zero_sum {A : Set ℕ} {f : ℕ → ℝ} {L : ℕ} (hL : 0 < L)
    (Z T Y : Finset ℕ) (y₀ : ℕ) (σ : ℝ)
    (hy₀A : y₀ ∈ A) (hy₀_notZ : y₀ ∉ Z)
    (hZA : ↑Z ⊆ A) (hTZ : T ⊆ Z) (hYZ : Y ⊆ Z)
    (hfY : ∀ z ∈ Y, f z = σ) (hfy₀ : f y₀ = σ)
    (hfX : ∀ z ∈ Z \ Y, f z = -σ)
    (hdvd_Z : ∀ z ∈ Z, z ∣ L) (hdvd_y₀ : y₀ ∣ L)
    (hpos_Z : ∀ z ∈ Z, 0 < z) (hpos_y₀ : 0 < y₀)
    (heq : ∑ z ∈ T, (L / z) = (∑ z ∈ Y, (L / z)) + (L / y₀)) :
    ∃ S : Finset ℕ, S.Nonempty ∧ ↑S ⊆ A ∧ ∑ n ∈ S, f n / (n : ℝ) = 0 := by
  classical
  let S₁ : Finset ℕ := T \ Y
  let S₂ : Finset ℕ := insert y₀ (Y \ T)
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have hxT := (Finset.mem_sdiff.mp hx1).1
    have hx_notY := (Finset.mem_sdiff.mp hx1).2
    rcases Finset.mem_insert.mp hx2 with rfl | hx2'
    · exact hy₀_notZ (hTZ hxT)
    · exact hx_notY (Finset.mem_sdiff.mp hx2').1
  have hy₀_notYT : y₀ ∉ Y \ T := fun h => hy₀_notZ (hYZ (Finset.mem_sdiff.mp h).1)
  have hS_ne : (S₁ ∪ S₂).Nonempty := ⟨y₀, Finset.mem_union_right _ (Finset.mem_insert_self _ _)⟩
  have hS_sub : ↑(S₁ ∪ S₂) ⊆ A := by
    intro x hx
    rw [Finset.mem_coe, Finset.mem_union] at hx
    rcases hx with hx1 | hx2
    · exact hZA (hTZ (Finset.mem_sdiff.mp hx1).1)
    · rcases Finset.mem_insert.mp hx2 with rfl | hx2'
      · exact hy₀A
      · exact hZA (hYZ (Finset.mem_sdiff.mp hx2').1)
  have hT_split : ∑ z ∈ T, (L / z) = (∑ z ∈ T \ Y, (L / z)) + ∑ z ∈ T ∩ Y, (L / z) := by
    have hsdiff : T \ (T ∩ Y) = T \ Y := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
    have h := Finset.sum_sdiff (f := fun z => L / z) (Finset.inter_subset_left (s₁ := T) (s₂ := Y))
    rw [hsdiff] at h
    exact h.symm
  have hY_split : ∑ z ∈ Y, (L / z) = (∑ z ∈ Y \ T, (L / z)) + ∑ z ∈ T ∩ Y, (L / z) := by
    have hsdiff : Y \ (T ∩ Y) = Y \ T := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
    have h := Finset.sum_sdiff (f := fun z => L / z) (Finset.inter_subset_right (s₁ := T) (s₂ := Y))
    rw [hsdiff] at h
    exact h.symm
  have hcancel : ∑ z ∈ S₁, (L / z) = ∑ z ∈ S₂, (L / z) := by
    dsimp [S₁, S₂]
    rw [Finset.sum_insert hy₀_notYT]
    omega
  have hrecip : ∀ z : ℕ, 0 < z → z ∣ L → (1 : ℝ) / (z : ℝ) = ((L / z : ℕ) : ℝ) / (L : ℝ) := by
    intro z hz hdvd
    have hmul : (L / z) * z = L := by rw [mul_comm]; exact Nat.mul_div_cancel' hdvd
    have hzR : (z : ℝ) ≠ 0 := by exact_mod_cast (show z ≠ 0 by omega)
    have hLR : (L : ℝ) ≠ 0 := by exact_mod_cast (show L ≠ 0 by omega)
    rw [div_eq_div_iff hzR hLR, one_mul]
    exact_mod_cast hmul.symm
  have hsum_S₁ : ∑ n ∈ S₁, f n / (n : ℝ) = (-σ) * (((∑ z ∈ S₁, (L / z) : ℕ) : ℝ) / (L : ℝ)) := by
    calc ∑ n ∈ S₁, f n / (n : ℝ)
      _ = ∑ n ∈ S₁, (-σ) * ((1 : ℝ) / (n : ℝ)) := by
          apply Finset.sum_congr rfl
          intro n hn
          have hfn : f n = -σ := hfX n (Finset.mem_sdiff.mpr ⟨hTZ (Finset.mem_sdiff.mp hn).1,
            (Finset.mem_sdiff.mp hn).2⟩)
          rw [hfn]; ring
      _ = (-σ) * ∑ n ∈ S₁, ((L / n : ℕ) : ℝ) / (L : ℝ) := by
          rw [← Finset.mul_sum]
          congr 1
          apply Finset.sum_congr rfl
          intro n hn
          have hnZ : n ∈ Z := hTZ (Finset.mem_sdiff.mp hn).1
          exact hrecip n (hpos_Z n hnZ) (hdvd_Z n hnZ)
      _ = (-σ) * (((∑ z ∈ S₁, (L / z) : ℕ) : ℝ) / (L : ℝ)) := by
          rw [← Finset.sum_div, Nat.cast_sum]
  have hsum_S₂ : ∑ n ∈ S₂, f n / (n : ℝ) = σ * (((∑ z ∈ S₂, (L / z) : ℕ) : ℝ) / (L : ℝ)) := by
    calc ∑ n ∈ S₂, f n / (n : ℝ)
      _ = ∑ n ∈ S₂, σ * ((1 : ℝ) / (n : ℝ)) := by
          apply Finset.sum_congr rfl
          intro n hn
          have hfn : f n = σ := by
            rcases Finset.mem_insert.mp hn with rfl | hn'
            · exact hfy₀
            · exact hfY n (Finset.mem_sdiff.mp hn').1
          rw [hfn]; ring
      _ = σ * ∑ n ∈ S₂, ((L / n : ℕ) : ℝ) / (L : ℝ) := by
          rw [← Finset.mul_sum]
          congr 1
          apply Finset.sum_congr rfl
          intro n hn
          rcases Finset.mem_insert.mp hn with rfl | hn'
          · exact hrecip n hpos_y₀ hdvd_y₀
          · have hnZ : n ∈ Z := hYZ (Finset.mem_sdiff.mp hn').1
            exact hrecip n (hpos_Z n hnZ) (hdvd_Z n hnZ)
      _ = σ * (((∑ z ∈ S₂, (L / z) : ℕ) : ℝ) / (L : ℝ)) := by
          rw [← Finset.sum_div, Nat.cast_sum]
  refine ⟨S₁ ∪ S₂, hS_ne, hS_sub, ?_⟩
  rw [Finset.sum_union hdisj, hsum_S₁, hsum_S₂, hcancel]
  ring

private lemma p1_coprime_ap {a d : ℕ} (ha : 1 ≤ a) (hd : 1 ≤ d) (hcop : Nat.Coprime a d)
    {f : ℕ → ℝ} (hf : ∀ n : ℕ, f n = 1 ∨ f n = -1)
    {x₀ y₀ : ℕ} (hx₀A : x₀ ∈ {a + k * d | k : ℕ}) (hy₀A : y₀ ∈ {a + k * d | k : ℕ})
    (hfx₀ : f x₀ = 1) (hfy₀ : f y₀ = -1) :
    ∃ S : Finset ℕ, S.Nonempty ∧ ↑S ⊆ {a + k * d | k : ℕ} ∧ ∑ n ∈ S, f n / (n : ℝ) = 0 := by
  classical
  have : NeZero d := ⟨by omega⟩
  set A₀ : Set ℕ := {a + k * d | k : ℕ}
  obtain ⟨kx, hkx⟩ := hx₀A
  obtain ⟨ky, hky⟩ := hy₀A
  have hx₀_pos : 1 ≤ x₀ := by omega
  have hy₀_pos : 1 ≤ y₀ := by omega
  have hne : x₀ ≠ y₀ := by
    intro h
    rw [h] at hfx₀
    linarith only [hfx₀, hfy₀]
  have hxd : Nat.Coprime x₀ d := by
    rw [← hkx]
    have hmod : (a + kx * d) % d = a % d := by rw [add_comm, Nat.mul_add_mod_self_right]
    rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, hmod, ← Nat.gcd_rec, Nat.gcd_comm]
    exact hcop
  have hyd : Nat.Coprime y₀ d := by
    rw [← hky]
    have hmod : (a + ky * d) % d = a % d := by rw [add_comm, Nat.mul_add_mod_self_right]
    rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, hmod, ← Nat.gcd_rec, Nat.gcd_comm]
    exact hcop
  set g₀ := Nat.gcd x₀ y₀
  have hg₀_pos : 0 < g₀ := Nat.gcd_pos_of_pos_left y₀ (by omega)
  set c := y₀ / g₀
  set c' := x₀ / g₀
  have hc_mul : g₀ * c = y₀ := Nat.mul_div_cancel' (Nat.gcd_dvd_right x₀ y₀)
  have hc'_mul : g₀ * c' = x₀ := Nat.mul_div_cancel' (Nat.gcd_dvd_left x₀ y₀)
  have hc_pos : 1 ≤ c := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right x₀ y₀)) hg₀_pos
  have hc'_pos : 1 ≤ c' := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left x₀ y₀)) hg₀_pos
  have hcop_cc' : Nat.Coprime c c' := (Nat.coprime_div_gcd_div_gcd hg₀_pos).symm
  have hxc_eq : x₀ * c = y₀ * c' := by
    calc x₀ * c = (g₀ * c') * c := by rw [hc'_mul]
      _ = (g₀ * c) * c' := by ring
      _ = y₀ * c' := by rw [hc_mul]
  set D := d * (x₀ * y₀)
  have hxy_ge2 : 2 ≤ x₀ * y₀ := by
    by_cases h1 : x₀ = 1
    · have hy2 : 2 ≤ y₀ := by omega
      calc 2 ≤ y₀ := hy2
        _ = 1 * y₀ := (one_mul y₀).symm
        _ = x₀ * y₀ := by rw [h1]
    · have hx2 : 2 ≤ x₀ := by omega
      exact le_trans hx2 (Nat.le_mul_of_pos_right x₀ hy₀_pos)
  have hD : 2 ≤ D := le_trans hxy_ge2 (Nat.le_mul_of_pos_left (x₀ * y₀) hd)
  obtain ⟨hD2, hD3, hD4, h2D_D2, h2D2_D3, h2D3_D4⟩ := pow_bounds_of_two_le hD
  have hK_eq : apK D = 20 * D ^ 3 := rfl
  have hA₁_eq : apA₁ D = 3 * D ^ 3 := rfl
  have hB₀_eq : apB₀ D = (apK D + 1) * D := rfl
  have hD_le_B₀ : D ≤ apB₀ D := by
    rw [hB₀_eq]
    exact Nat.le_mul_of_pos_left D (by omega)
  have hM₀_bounds := base_M0_bounds hD
  have hM₀_pos : 0 < apM₀ D := by omega
  have hμ₀_pos : 0 < apMu0 D := by
    dsimp [apMu0]
    apply div_pos
    · have hK2 : 2 ≤ apK D := by omega
      have hnum : 1 ≤ D * apK D * (apK D + 1) / 2 := by
        have h1 : 4 ≤ D * apK D := Nat.mul_le_mul hD hK2
        have h2 : 4 ≤ D * apK D * (apK D + 1) :=
          le_trans h1 (Nat.le_mul_of_pos_right _ (by omega))
        omega
      exact_mod_cast hnum
    · exact_mod_cast hM₀_pos
  obtain ⟨N, hBN, hprod_ge⟩ := exists_large_prime_prod (apB₀ D + 1) (6 / apMu0 D)
  obtain ⟨U, Q, _, _, _, hmem, hcov, _, hratio⟩ :=
    prime_tower_exists hd hx₀_pos hy₀_pos hxd hyd hne N hBN
  have hP_pos : 0 < ∏ p ∈ apPN (apB₀ D) N, p := by
    apply Finset.prod_pos
    intro p hp
    exact (Nat.prime_of_mem_primesBelow (Finset.mem_sdiff.mp hp).1).pos
  have hM₀_le_MN : apM₀ D ≤ apMN D N := Nat.le_mul_of_pos_right (apM₀ D) hP_pos
  have hMN_pos : 0 < apMN D N := Nat.mul_pos hM₀_pos hP_pos
  have hMN_cop_D : Nat.Coprime (apMN D N) D := by
    have h1 : Nat.Coprime (apM₀ D) D := coprime_prod_filter_coprime (Finset.Icc 1 (apB₀ D)) D
    have h2 : Nat.Coprime (∏ p ∈ apPN (apB₀ D) N, p) D := by
      apply Nat.Coprime.prod_left
      intro p hp
      have hpp := Nat.prime_of_mem_primesBelow (Finset.mem_sdiff.mp hp).1
      have hp_gt : apB₀ D < p := by
        by_contra hle
        have hmemB : p ∈ (apB₀ D + 1).primesBelow := Nat.mem_primesBelow.mpr ⟨by omega, hpp⟩
        exact (Finset.mem_sdiff.mp hp).2 hmemB
      rw [hpp.coprime_iff_not_dvd]
      intro hdvd
      have hle := Nat.le_of_dvd (by omega) hdvd
      omega
    exact h1.mul_left h2
  have hMN_cop_d : Nat.Coprime (apMN D N) d := hMN_cop_D.coprime_dvd_right (dvd_mul_right d (x₀ * y₀))
  have hMN_cop_xy : Nat.Coprime (apMN D N) (x₀ * y₀) :=
    hMN_cop_D.coprime_dvd_right (dvd_mul_left (x₀ * y₀) d)
  let rStar : (ZMod d)ˣ := ZMod.unitOfCoprime (apMN D N) hMN_cop_d
  set M_N := apMN D N
  set U₀ := U rStar
  set S := ∑ u ∈ U₀, u
  have h6MN_le_S : 6 * M_N ≤ S := by
    have h1 := hratio rStar
    have h2 : (6 : ℝ) ≤ apMu0 D * (∏ p ∈ apPN (apB₀ D) N, (1 + 1 / (p : ℝ))) := by
      calc (6 : ℝ) = apMu0 D * (6 / apMu0 D) := by field_simp
        _ ≤ apMu0 D * (∏ p ∈ apPN (apB₀ D) N, (1 + 1 / (p : ℝ))) :=
            mul_le_mul_of_nonneg_left hprod_ge (le_of_lt hμ₀_pos)
    have h3 : (6 : ℝ) ≤ ((S : ℕ) : ℝ) / (M_N : ℝ) := h2.trans h1
    have hMN_R : (0 : ℝ) < (M_N : ℝ) := by exact_mod_cast hMN_pos
    have h4 : (6 : ℝ) * (M_N : ℝ) ≤ (S : ℝ) := (le_div_iff₀ hMN_R).mp h3
    exact_mod_cast h4
  have hm_props : ∀ u ∈ U₀,
      0 < u ∧ u * (M_N / u) = M_N ∧ 1 < M_N / u ∧ (M_N / u) ∣ M_N ∧
      Nat.Coprime (M_N / u) (x₀ * y₀) ∧ ((M_N / u : ℕ) : ZMod d) = 1 := by
    intro u hu
    obtain ⟨hdvd, hlt, hcast⟩ := hmem rStar u hu
    have hu_pos : 0 < u := Nat.pos_of_dvd_of_pos hdvd hMN_pos
    have hmul : u * (M_N / u) = M_N := Nat.mul_div_cancel' hdvd
    have hm_gt1 : 1 < M_N / u := by
      by_contra hle
      have h1 : M_N / u ≤ 1 := by omega
      have h2 : u * (M_N / u) ≤ u * 1 := Nat.mul_le_mul_left u h1
      omega
    have hm_dvd : (M_N / u) ∣ M_N := ⟨u, by linarith only [hmul]⟩
    have hm_cop : Nat.Coprime (M_N / u) (x₀ * y₀) := hMN_cop_xy.coprime_dvd_left hm_dvd
    have hm_zmod : ((M_N / u : ℕ) : ZMod d) = 1 := by
      have h1 : (u : ZMod d) * ((M_N / u : ℕ) : ZMod d) = (M_N : ZMod d) := by
        rw [← Nat.cast_mul, hmul]
      have hMN_cast : (M_N : ZMod d) = rStar.val := (ZMod.coe_unitOfCoprime M_N hMN_cop_d).symm
      rw [hcast, hMN_cast] at h1
      have h2 := congrArg ((rStar⁻¹ : (ZMod d)ˣ).val * ·) h1
      have hinv : (rStar⁻¹ : (ZMod d)ˣ).val * rStar.val = 1 := by
        exact_mod_cast Units.inv_mul rStar
      simpa [← mul_assoc, hinv] using h2
    exact ⟨hu_pos, hmul, hm_gt1, hm_dvd, hm_cop, hm_zmod⟩
  let φ₁ : ℕ → ℕ := fun u => x₀ * (M_N / u)
  let φ₂ : ℕ → ℕ := fun u => y₀ * (M_N / u)
  have hφ₁_inj : Set.InjOn φ₁ (U₀ : Set ℕ) := by
    intro u₁ hu₁ u₂ hu₂ heq
    have h1 := (hm_props u₁ hu₁).2.1
    have h2 := (hm_props u₂ hu₂).2.1
    have hm_eq : M_N / u₁ = M_N / u₂ := Nat.eq_of_mul_eq_mul_left (by omega : 0 < x₀) heq
    have hm_pos : 0 < M_N / u₁ := by have := (hm_props u₁ hu₁).2.2.1; omega
    have : u₁ * (M_N / u₁) = u₂ * (M_N / u₁) := by rw [h1, hm_eq, h2]
    exact Nat.eq_of_mul_eq_mul_right hm_pos this
  have hφ₂_inj : Set.InjOn φ₂ (U₀ : Set ℕ) := by
    intro u₁ hu₁ u₂ hu₂ heq
    have h1 := (hm_props u₁ hu₁).2.1
    have h2 := (hm_props u₂ hu₂).2.1
    have hm_eq : M_N / u₁ = M_N / u₂ := Nat.eq_of_mul_eq_mul_left (by omega : 0 < y₀) heq
    have hm_pos : 0 < M_N / u₁ := by have := (hm_props u₁ hu₁).2.2.1; omega
    have : u₁ * (M_N / u₁) = u₂ * (M_N / u₁) := by rw [h1, hm_eq, h2]
    exact Nat.eq_of_mul_eq_mul_right hm_pos this
  set Z₁ := U₀.image φ₁
  set Z₂ := U₀.image φ₂
  set Z := Z₁ ∪ Z₂
  have hmem_A₀ : ∀ x m : ℕ, x ∈ A₀ → 1 ≤ m → ((m : ℕ) : ZMod d) = 1 → x * m ∈ A₀ := by
    intro x m ⟨k, hk⟩ hm1 hm_zmod
    have hx_ge : a ≤ x := by omega
    have hxm_ge : a ≤ x * m := le_trans hx_ge (Nat.le_mul_of_pos_right x (by omega))
    have hcast_xm : ((x * m : ℕ) : ZMod d) = (a : ZMod d) := by
      push_cast
      rw [hm_zmod, mul_one, ← hk]
      push_cast
      simp
    have hmod_xm : x * m ≡ a [MOD d] := (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast_xm
    have hdvd_sub : d ∣ (x * m - a) := dvd_sub_of_mod_eq hxm_ge hmod_xm
    refine ⟨(x * m - a) / d, ?_⟩
    have hmul := Nat.mul_div_cancel' hdvd_sub
    rw [mul_comm] at hmul
    omega
  have hZA : ↑Z ⊆ A₀ := by
    intro z hz
    rw [Finset.mem_coe, Finset.mem_union] at hz
    rcases hz with hz1 | hz2
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz1
      have hp := hm_props u hu
      exact hmem_A₀ x₀ (M_N / u) ⟨kx, hkx⟩ (by omega) hp.2.2.2.2.2
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz2
      have hp := hm_props u hu
      exact hmem_A₀ y₀ (M_N / u) ⟨ky, hky⟩ (by omega) hp.2.2.2.2.2
  have hdisj_Z : Disjoint Z₁ Z₂ := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp hz1
    obtain ⟨u₂, hu₂, heq⟩ := Finset.mem_image.mp hz2
    have hm1_cop := (hm_props u₁ hu₁).2.2.2.2.1
    have hm2_cop := (hm_props u₂ hu₂).2.2.2.2.1
    have hmul_cc' : c' * (M_N / u₁) = c * (M_N / u₂) := by
      have : g₀ * (c' * (M_N / u₁)) = g₀ * (c * (M_N / u₂)) := by
        calc g₀ * (c' * (M_N / u₁)) = (g₀ * c') * (M_N / u₁) := by ring
          _ = x₀ * (M_N / u₁) := by rw [hc'_mul]
          _ = y₀ * (M_N / u₂) := heq.symm
          _ = (g₀ * c) * (M_N / u₂) := by rw [hc_mul]
          _ = g₀ * (c * (M_N / u₂)) := by ring
      exact Nat.eq_of_mul_eq_mul_left hg₀_pos this
    have hc_dvd_m1 : c ∣ (M_N / u₁) := hcop_cc'.dvd_of_dvd_mul_left ⟨M_N / u₂, hmul_cc'⟩
    have hc'_dvd_m2 : c' ∣ (M_N / u₂) :=
      hcop_cc'.symm.dvd_of_dvd_mul_left ⟨M_N / u₁, hmul_cc'.symm⟩
    have hc_cop_m1 : Nat.Coprime c (M_N / u₁) := by
      have hcy : c ∣ x₀ * y₀ := dvd_mul_of_dvd_right ⟨g₀, by linarith only [hc_mul]⟩ x₀
      exact (hm1_cop.coprime_dvd_right hcy).symm
    have hc'_cop_m2 : Nat.Coprime c' (M_N / u₂) := by
      have hc'x : c' ∣ x₀ * y₀ := dvd_mul_of_dvd_left ⟨g₀, by linarith only [hc'_mul]⟩ y₀
      exact (hm2_cop.coprime_dvd_right hc'x).symm
    have hc1 : c = 1 := Nat.eq_one_of_dvd_one (hc_cop_m1.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hc_dvd_m1)
    have hc'1 : c' = 1 := Nat.eq_one_of_dvd_one (hc'_cop_m2.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hc'_dvd_m2)
    have : x₀ = y₀ := by rw [← hc'_mul, ← hc_mul, hc1, hc'1]
    exact hne this
  have hx₀_notZ : x₀ ∉ Z := by
    intro hx
    rcases Finset.mem_union.mp hx with hx1 | hx2
    · obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp hx1
      have hm_gt1 := (hm_props u hu).2.2.1
      have : x₀ * (M_N / u) = x₀ * 1 := by simpa using heq
      have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < x₀) this
      omega
    · obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp hx2
      have hm_gt1 := (hm_props u hu).2.2.1
      have hm_cop := (hm_props u hu).2.2.2.2.1
      have hm_dvd_x : (M_N / u) ∣ x₀ := ⟨y₀, by dsimp [φ₂] at heq; rw [mul_comm]; exact heq.symm⟩
      have hm_cop_x : Nat.Coprime (M_N / u) x₀ := hm_cop.coprime_dvd_right (dvd_mul_right x₀ y₀)
      have := Nat.eq_one_of_dvd_one (hm_cop_x.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hm_dvd_x)
      omega
  have hy₀_notZ : y₀ ∉ Z := by
    intro hy
    rcases Finset.mem_union.mp hy with hy1 | hy2
    · obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp hy1
      have hm_gt1 := (hm_props u hu).2.2.1
      have hm_cop := (hm_props u hu).2.2.2.2.1
      have hm_dvd_y : (M_N / u) ∣ y₀ := ⟨x₀, by dsimp [φ₁] at heq; rw [mul_comm]; exact heq.symm⟩
      have hm_cop_y : Nat.Coprime (M_N / u) y₀ := hm_cop.coprime_dvd_right (dvd_mul_left y₀ x₀)
      have := Nat.eq_one_of_dvd_one (hm_cop_y.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hm_dvd_y)
      omega
    · obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp hy2
      have hm_gt1 := (hm_props u hu).2.2.1
      have : y₀ * (M_N / u) = y₀ * 1 := by simpa using heq
      have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < y₀) this
      omega
  set L := x₀ * c * M_N
  have hL_pos : 0 < L := by positivity
  have hL_eq' : L = y₀ * c' * M_N := by dsimp [L]; rw [hxc_eq]
  have hL_div_x₀ : L / x₀ = c * M_N := by
    have : L = x₀ * (c * M_N) := by dsimp [L]; ring
    rw [this, Nat.mul_div_right _ (by omega : 0 < x₀)]
  have hL_div_y₀ : L / y₀ = c' * M_N := by
    have : L = y₀ * (c' * M_N) := by rw [hL_eq']; ring
    rw [this, Nat.mul_div_right _ (by omega : 0 < y₀)]
  have hL_div_φ₁ : ∀ u ∈ U₀, L / φ₁ u = c * u := by
    intro u hu
    have hmul := (hm_props u hu).2.1
    have hφ_pos : 0 < φ₁ u := by have := (hm_props u hu).2.2.1; dsimp [φ₁]; positivity
    have hprod : φ₁ u * (c * u) = L := by
      dsimp [φ₁, L]
      calc x₀ * (M_N / u) * (c * u) = x₀ * c * (u * (M_N / u)) := by ring
        _ = x₀ * c * M_N := by rw [hmul]
    rw [← hprod, Nat.mul_div_right _ hφ_pos]
  have hL_div_φ₂ : ∀ u ∈ U₀, L / φ₂ u = c' * u := by
    intro u hu
    have hmul := (hm_props u hu).2.1
    have hφ_pos : 0 < φ₂ u := by have := (hm_props u hu).2.2.1; dsimp [φ₂]; positivity
    have hprod : φ₂ u * (c' * u) = L := by
      dsimp [φ₂]; rw [hL_eq']
      calc y₀ * (M_N / u) * (c' * u) = y₀ * c' * (u * (M_N / u)) := by ring
        _ = y₀ * c' * M_N := by rw [hmul]
    rw [← hprod, Nat.mul_div_right _ hφ_pos]
  have hdvd_Z : ∀ z ∈ Z, z ∣ L := by
    intro z hz
    rcases Finset.mem_union.mp hz with hz1 | hz2
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz1
      refine ⟨c * u, ?_⟩
      have hmul := (hm_props u hu).2.1
      dsimp [φ₁, L]
      calc x₀ * c * M_N = x₀ * c * (u * (M_N / u)) := by rw [hmul]
        _ = x₀ * (M_N / u) * (c * u) := by ring
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz2
      refine ⟨c' * u, ?_⟩
      have hmul := (hm_props u hu).2.1
      dsimp [φ₂]; rw [hL_eq']
      calc y₀ * c' * M_N = y₀ * c' * (u * (M_N / u)) := by rw [hmul]
        _ = y₀ * (M_N / u) * (c' * u) := by ring
  have hpos_Z : ∀ z ∈ Z, 0 < z := fun z hz => Nat.pos_of_dvd_of_pos (hdvd_Z z hz) hL_pos
  have hdvd_x₀ : x₀ ∣ L := ⟨c * M_N, by dsimp [L]; ring⟩
  have hdvd_y₀ : y₀ ∣ L := ⟨c' * M_N, by rw [hL_eq']; ring⟩
  have hZ_weight : ∑ z ∈ Z, (L / z) = (c + c') * S := by
    rw [Finset.sum_union hdisj_Z]
    have h1 : ∑ z ∈ Z₁, (L / z) = c * S := by
      dsimp [Z₁, S]
      rw [Finset.sum_image hφ₁_inj, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun u hu => hL_div_φ₁ u hu)
    have h2 : ∑ z ∈ Z₂, (L / z) = c' * S := by
      dsimp [Z₂, S]
      rw [Finset.sum_image hφ₂_inj, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun u hu => hL_div_φ₂ u hu)
    rw [h1, h2]
    ring
  have hcc'_le_D : c ≤ D ∧ c' ≤ D := by
    have hc_y : c ≤ y₀ := by rw [← hc_mul]; exact Nat.le_mul_of_pos_left c hg₀_pos
    have hc'_x : c' ≤ x₀ := by rw [← hc'_mul]; exact Nat.le_mul_of_pos_left c' hg₀_pos
    have hy_xy : y₀ ≤ x₀ * y₀ := Nat.le_mul_of_pos_left y₀ hx₀_pos
    have hx_xy : x₀ ≤ x₀ * y₀ := Nat.le_mul_of_pos_right x₀ hy₀_pos
    have hxy_D : x₀ * y₀ ≤ D := Nat.le_mul_of_pos_left (x₀ * y₀) hd
    exact ⟨hc_y.trans (hy_xy.trans hxy_D), hc'_x.trans (hx_xy.trans hxy_D)⟩
  have hmargin : (c + c') * apA₁ D + c * c' ≤ M_N := by
    have h1 : (c + c') * apA₁ D ≤ 6 * D ^ 4 := by
      have hcc : c + c' ≤ 2 * D := by omega
      have hmul := Nat.mul_le_mul_right (apA₁ D) hcc
      have heq : 2 * D * apA₁ D = 6 * D ^ 4 := by rw [hA₁_eq]; ring
      linarith only [hmul, heq]
    have h2 : c * c' ≤ D ^ 4 := by
      have hmul : c * c' ≤ D * D := Nat.mul_le_mul hcc'_le_D.1 hcc'_le_D.2
      have hsq : D * D = D ^ 2 := by ring
      omega
    have h3 : 7 * D ^ 4 ≤ M_N := hM₀_bounds.2.trans hM₀_le_MN
    omega
  have hreach : ∀ target : ℕ,
      (c + c') * apA₁ D + c * c' ≤ target →
      target + c * c' + (c + c') * apA₁ D ≤ (c + c') * S →
      ∃ T ⊆ Z, ∑ z ∈ T, (L / z) = target := by
    intro target ht_lo ht_hi
    have h2A₁_le : 2 * apA₁ D + max c c' ≤ S := by
      have hmax : max c c' ≤ D := max_le hcc'_le_D.1 hcc'_le_D.2
      have h1 : 2 * apA₁ D + D ≤ 7 * D ^ 4 := by omega
      have h2 : 7 * D ^ 4 ≤ M_N := hM₀_bounds.2.trans hM₀_le_MN
      omega
    have hA₁_le_S : apA₁ D ≤ S := by omega
    have hhi_frob : target + c * c' ≤ (c + c') * (S - apA₁ D) := by
      have : (c + c') * (S - apA₁ D) + (c + c') * apA₁ D = (c + c') * S := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hA₁_le_S]
      omega
    obtain ⟨s, t, hs_lo, hs_hi, ht'_lo, ht'_hi, hst_eq⟩ :=
      frobenius_interval hc_pos hc'_pos hcop_cc' (B₁ := S - apA₁ D) (by omega) ht_lo hhi_frob
    obtain ⟨T₁, hT₁sub, hT₁sum⟩ := hcov rStar s hs_lo (by change s + apA₁ D ≤ S; omega)
    obtain ⟨T₂, hT₂sub, hT₂sum⟩ := hcov rStar t ht'_lo (by change t + apA₁ D ≤ S; omega)
    refine ⟨T₁.image φ₁ ∪ T₂.image φ₂,
      Finset.union_subset_union (Finset.image_subset_image hT₁sub)
        (Finset.image_subset_image hT₂sub), ?_⟩
    have hd : Disjoint (T₁.image φ₁) (T₂.image φ₂) :=
      hdisj_Z.mono (Finset.image_subset_image hT₁sub) (Finset.image_subset_image hT₂sub)
    rw [Finset.sum_union hd, Finset.sum_image (hφ₁_inj.mono (by exact_mod_cast hT₁sub)),
      Finset.sum_image (hφ₂_inj.mono (by exact_mod_cast hT₂sub))]
    have h1 : ∑ u ∈ T₁, L / φ₁ u = c * s := by
      rw [← hT₁sum, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun u hu => hL_div_φ₁ u (hT₁sub hu))
    have h2 : ∑ u ∈ T₂, L / φ₂ u = c' * t := by
      rw [← hT₂sum, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun u hu => hL_div_φ₂ u (hT₂sub hu))
    rw [h1, h2, hst_eq]
  set Y := Z.filter (fun z => f z = -1)
  set X := Z.filter (fun z => f z = 1)
  have hXY_disj : Disjoint X Y := by
    rw [Finset.disjoint_left]
    intro z hx hy
    have h1 := (Finset.mem_filter.mp hx).2
    have h2 := (Finset.mem_filter.mp hy).2
    linarith only [h1, h2]
  have hXY_union : X ∪ Y = Z := by
    ext z
    simp only [X, Y, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
    · intro hz
      rcases hf z with h1 | h2
      · exact Or.inl ⟨hz, h1⟩
      · exact Or.inr ⟨hz, h2⟩
  have hXY_sum : (∑ z ∈ X, (L / z)) + (∑ z ∈ Y, (L / z)) = (c + c') * S := by
    rw [← Finset.sum_union hXY_disj, hXY_union, hZ_weight]
  by_cases hhalf : 2 * (∑ z ∈ Y, (L / z)) ≤ (c + c') * S
  · set target := (∑ z ∈ Y, (L / z)) + (L / y₀)
    have ht_lo : (c + c') * apA₁ D + c * c' ≤ target := by
      rw [show target = (∑ z ∈ Y, (L / z)) + (L / y₀) from rfl, hL_div_y₀]
      have : M_N ≤ c' * M_N := Nat.le_mul_of_pos_left M_N hc'_pos
      omega
    have ht_hi : target + c * c' + (c + c') * apA₁ D ≤ (c + c') * S := by
      have hmul : (c + c') * (6 * M_N) ≤ (c + c') * S := Nat.mul_le_mul_left (c + c') h6MN_le_S
      have hc'le : c' * M_N + M_N ≤ (c + c') * M_N := by
        have : c' + 1 ≤ c + c' := by omega
        have hm := Nat.mul_le_mul_right M_N this
        linarith only [hm, show (c' + 1) * M_N = c' * M_N + M_N by ring]
      have h2t : 2 * (target + c * c' + (c + c') * apA₁ D) ≤ 2 * ((c + c') * S) := by
        have ht_def : target = (∑ z ∈ Y, (L / z)) + c' * M_N := by
          dsimp [target]; rw [hL_div_y₀]
        have h6 : (c + c') * (6 * M_N) = 6 * ((c + c') * M_N) := by ring
        linarith only [ht_def, hhalf, hmargin, hc'le, hmul, h6]
      omega
    obtain ⟨T, hTZ, hTsum⟩ := hreach target ht_lo ht_hi
    have hfX_neg : ∀ z ∈ Z \ Y, f z = -(-1 : ℝ) := by
      intro z hz
      have hzZ := (Finset.mem_sdiff.mp hz).1
      have hz_notY := (Finset.mem_sdiff.mp hz).2
      rcases hf z with h1 | h2
      · linarith only [h1]
      · exact False.elim (hz_notY (Finset.mem_filter.mpr ⟨hzZ, h2⟩))
    exact cancel_to_zero_sum hL_pos Z T Y y₀ (-1) ⟨ky, hky⟩ hy₀_notZ
      hZA hTZ (Finset.filter_subset _ _) (fun z hz => (Finset.mem_filter.mp hz).2)
      hfy₀ hfX_neg hdvd_Z hdvd_y₀ hpos_Z (by omega) hTsum
  · have hX_half : 2 * (∑ z ∈ X, (L / z)) ≤ (c + c') * S := by omega
    set target := (∑ z ∈ X, (L / z)) + (L / x₀)
    have ht_lo : (c + c') * apA₁ D + c * c' ≤ target := by
      rw [show target = (∑ z ∈ X, (L / z)) + (L / x₀) from rfl, hL_div_x₀]
      have : M_N ≤ c * M_N := Nat.le_mul_of_pos_left M_N hc_pos
      omega
    have ht_hi : target + c * c' + (c + c') * apA₁ D ≤ (c + c') * S := by
      have hmul : (c + c') * (6 * M_N) ≤ (c + c') * S := Nat.mul_le_mul_left (c + c') h6MN_le_S
      have hcle : c * M_N + M_N ≤ (c + c') * M_N := by
        have : c + 1 ≤ c + c' := by omega
        have hm := Nat.mul_le_mul_right M_N this
        linarith only [hm, show (c + 1) * M_N = c * M_N + M_N by ring]
      have h2t : 2 * (target + c * c' + (c + c') * apA₁ D) ≤ 2 * ((c + c') * S) := by
        have ht_def : target = (∑ z ∈ X, (L / z)) + c * M_N := by
          dsimp [target]; rw [hL_div_x₀]
        have h6 : (c + c') * (6 * M_N) = 6 * ((c + c') * M_N) := by ring
        linarith only [ht_def, hX_half, hmargin, hcle, hmul, h6]
      omega
    obtain ⟨T, hTZ, hTsum⟩ := hreach target ht_lo ht_hi
    have hfY_neg : ∀ z ∈ Z \ X, f z = -(1 : ℝ) := by
      intro z hz
      have hzZ := (Finset.mem_sdiff.mp hz).1
      have hz_notX := (Finset.mem_sdiff.mp hz).2
      rcases hf z with h1 | h2
      · exact False.elim (hz_notX (Finset.mem_filter.mpr ⟨hzZ, h1⟩))
      · exact h2
    exact cancel_to_zero_sum hL_pos Z T X x₀ 1 ⟨kx, hkx⟩ hx₀_notZ
      hZA hTZ (Finset.filter_subset _ _) (fun z hz => (Finset.mem_filter.mp hz).2)
      hfx₀ hfY_neg hdvd_Z hdvd_x₀ hpos_Z (by omega) hTsum

/- ### Section 5: Main theorem -/

theorem erdos_318.variants.infinite_AP {A : Set ℕ} (hA : A.IsAPOfLength ⊤) : P₁ A := by
  change ∀ (f : ℕ → ℝ),
    f ∘ (Subtype.val : (A \ {0} : Set ℕ) → ℕ) ≠ (fun _ => 1) →
    f ∘ (Subtype.val : (A \ {0} : Set ℕ) → ℕ) ≠ (fun _ => -1) →
    Set.range f ⊆ {1, -1} →
    ∃ S : Finset ℕ, S.Nonempty ∧ ↑S ⊆ A \ {0} ∧ ∑ n ∈ S, f n / n = 0
  intro f hne1 hnem1 hrange
  have hf_val : ∀ n : ℕ, f n = 1 ∨ f n = -1 := by
    intro n
    have hmem : f n ∈ ({1, -1} : Set ℝ) := hrange ⟨n, rfl⟩
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hmem
  have hx_ex : ∃ x ∈ A \ {0}, f x = 1 := by
    have hex : ∃ x : (A \ {0} : Set ℕ), f x.1 ≠ -1 := by
      by_contra hall
      push Not at hall
      apply hnem1
      funext x
      exact hall x
    obtain ⟨⟨x, hx⟩, hfx⟩ := hex
    rcases hf_val x with h1 | hm1
    · exact ⟨x, hx, h1⟩
    · exact False.elim (hfx hm1)
  have hy_ex : ∃ y ∈ A \ {0}, f y = -1 := by
    have hex : ∃ y : (A \ {0} : Set ℕ), f y.1 ≠ 1 := by
      by_contra hall
      push Not at hall
      apply hne1
      funext y
      exact hall y
    obtain ⟨⟨y, hy⟩, hfy⟩ := hex
    rcases hf_val y with h1 | hm1
    · exact False.elim (hfy h1)
    · exact ⟨y, hy, hm1⟩
  obtain ⟨x_raw, hx_raw, hfx_raw⟩ := hx_ex
  obtain ⟨y_raw, hy_raw, hfy_raw⟩ := hy_ex
  -- Unpack `A.IsAPOfLength ⊤` definitionally without rewriting upstream constants.
  have hA' : ∃ a d : ℕ, ENat.card A = ⊤ ∧ A = {a + n • d | (n : ℕ) (_ : (n : ℕ∞) < ⊤)} := hA
  obtain ⟨a, d, hcard, hAeq⟩ := hA'
  have hA_simp : A = {a + n * d | n : ℕ} := by
    ext m
    rw [hAeq]
    simp only [Set.mem_ofPred_eq, smul_eq_mul, exists_prop]
    exact ⟨fun ⟨n, _, hn⟩ => ⟨n, hn⟩, fun ⟨n, hn⟩ => ⟨n, WithTop.coe_lt_top n, hn⟩⟩
  have hd_pos : 0 < d := by
    by_contra hd0
    have hd_eq : d = 0 := by omega
    have hAsingle : A = {a} := by
      ext m
      rw [hA_simp, hd_eq]
      simp [eq_comm]
    rw [hAsingle] at hcard
    have hlt : ENat.card ({a} : Set ℕ) < ⊤ := ENat.card_lt_top.mpr (Set.finite_singleton a)
    exact (ne_of_lt hlt) hcard
  set g := Nat.gcd a d
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right a hd_pos
  set a' := a / g
  set d' := d / g
  have hga' : g * a' = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a d)
  have hgd' : g * d' = d := Nat.mul_div_cancel' (Nat.gcd_dvd_right a d)
  have hd'_pos : 1 ≤ d' := Nat.div_pos (Nat.le_of_dvd hd_pos (Nat.gcd_dvd_right a d)) hg_pos
  have hcop' : Nat.Coprime a' d' := Nat.coprime_div_gcd_div_gcd hg_pos
  set a₀ := if a' = 0 then 1 else a'
  have ha₀_pos : 1 ≤ a₀ := by
    dsimp [a₀]
    split_ifs with h
    · omega
    · exact Nat.pos_of_ne_zero h
  have hcop₀ : Nat.Coprime a₀ d' := by
    dsimp [a₀]
    split_ifs with h
    · exact Nat.coprime_one_left d'
    · exact hcop'
  set A₀ : Set ℕ := {a₀ + k * d' | k : ℕ}
  have hscale_to : ∀ m ∈ A₀, g * m ∈ A \ {0} := by
    intro m ⟨k, hk⟩
    refine ⟨?_, ?_⟩
    · rw [hA_simp]
      dsimp [a₀] at hk
      split_ifs at hk with ha'0
      · have hd'1 : d' = 1 := by
          have : Nat.Coprime 0 d' := ha'0 ▸ hcop'
          simpa using this
        have ha0 : a = 0 := by rw [← hga', ha'0, mul_zero]
        have hd_g : d = g := by rw [← hgd', hd'1, mul_one]
        refine ⟨1 + k, ?_⟩
        rw [ha0, hd_g, zero_add, ← hk, hd'1, mul_one, mul_comm]
      · refine ⟨k, ?_⟩
        calc a + k * d = g * a' + k * (g * d') := by rw [hga', hgd']
          _ = g * (a' + k * d') := by ring
          _ = g * m := by rw [hk]
    · simp only [Set.mem_singleton_iff]
      have hm_pos : 1 ≤ m := by omega
      positivity
  have hscale_from : ∀ n ∈ A \ {0}, ∃ m ∈ A₀, g * m = n := by
    intro n ⟨hnA, hn0⟩
    rw [hA_simp] at hnA
    obtain ⟨k, rfl⟩ := hnA
    have hn_ne : a + k * d ≠ 0 := by simpa using hn0
    dsimp [A₀, a₀]
    split_ifs with ha'0
    · have hd'1 : d' = 1 := by
        have : Nat.Coprime 0 d' := ha'0 ▸ hcop'
        simpa using this
      have ha0 : a = 0 := by rw [← hga', ha'0, mul_zero]
      have hd_g : d = g := by rw [← hgd', hd'1, mul_one]
      have hk_pos : 1 ≤ k := by
        by_contra h0
        have hk0 : k = 0 := by omega
        exact hn_ne (by simp [ha0, hk0])
      refine ⟨k, ⟨k - 1, ?_⟩, ?_⟩
      · rw [hd'1, mul_one]; omega
      · rw [ha0, hd_g, zero_add, mul_comm]
    · refine ⟨a' + k * d', ⟨k, rfl⟩, ?_⟩
      calc g * (a' + k * d') = g * a' + k * (g * d') := by ring
        _ = a + k * d := by rw [hga', hgd']
  obtain ⟨x₀, hx₀A₀, hx₀_eq⟩ := hscale_from x_raw hx_raw
  obtain ⟨y₀, hy₀A₀, hy₀_eq⟩ := hscale_from y_raw hy_raw
  let f' : ℕ → ℝ := fun m => f (g * m)
  have hf'_val : ∀ m : ℕ, f' m = 1 ∨ f' m = -1 := fun m => hf_val (g * m)
  have hfx₀ : f' x₀ = 1 := by dsimp [f']; rw [hx₀_eq]; exact hfx_raw
  have hfy₀ : f' y₀ = -1 := by dsimp [f']; rw [hy₀_eq]; exact hfy_raw
  obtain ⟨S', hS'_ne, hS'_sub, hS'_sum⟩ :=
    p1_coprime_ap ha₀_pos hd'_pos hcop₀ hf'_val hx₀A₀ hy₀A₀ hfx₀ hfy₀
  have hinj_g : Function.Injective (g * ·) :=
    fun u v h => Nat.eq_of_mul_eq_mul_left hg_pos h
  refine ⟨S'.image (g * ·), hS'_ne.image _, ?_, ?_⟩
  · intro n hn
    rw [Finset.mem_coe] at hn
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hn
    exact hscale_to m (hS'_sub hm)
  · rw [Finset.sum_image (fun u _ v _ h => hinj_g h)]
    have hrew : ∑ m ∈ S', f (g * m) / ((g * m : ℕ) : ℝ) =
        (1 / (g : ℝ)) * ∑ m ∈ S', f' m / (m : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m _
      dsimp [f']
      push_cast
      ring
    rw [hrew, hS'_sum, mul_zero]

end OpenProofs.Erdos318
