import FormalConjectures.Wikipedia.GaussCircleProblem
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.NumberTheory.Zsqrtd.QuadraticReciprocity
import Mathlib.NumberTheory.SumTwoSquares
import OpenProofs.Lib.Chi4DivisorSum

/-!
# `GaussCircleProblem.exact_form_floor`

Upstream: `GaussCircleProblem.exact_form_floor` (category research solved), `FormalConjectures/Wikipedia/GaussCircleProblem.lean` line 104.
Proof idea: Let `M = ⌊r ^ 2⌋₊`. Lattice points `(m, n) ∈ ℤ × ℤ` inside `closedBall 0 r` correspond to
Gaussian integers `z ∈ ℤ[i]` with `z.norm.natAbs ≤ M`. Grouping by `k = z.norm.natAbs` gives
`N r = 1 + ∑_{k=1}^M r₂(k)`, where `r₂(k)` counts Gaussian integers of norm `k`. Every nonzero
Gaussian integer has a unique associate in the first quadrant `{z | 0 < z.re ∧ 0 ≤ z.im}` among its
four unit multiples `{±1, ±i}`, so `r₂(k) = 4 * f(k)` where `f(k)` counts first-quadrant elements of
norm `k`. Using Euclidean gcds in `ℤ[i]` we prove `f` is multiplicative on coprime arguments, and
evaluate `f(p^e)` on prime powers via prime splitting (`p = 2` ramified, `p ≡ 1 (mod 4)` split,
`p ≡ 3 (mod 4)` inert) to match `∑_{d ∣ k} χ₄(d)`. Summing over `1 ≤ k ≤ M` via
`Chi4DivisorSum.R_eq_RInt`, grouping terms in blocks of 4, and identifying `⌊r^2 / d⌋ = ⌊M / d⌋`
collapses the infinite sum to the finite block sum and completes the proof.
-/

open Filter Finset
open scoped EuclideanGeometry Real Topology
open GaussCircleProblem OpenProofs.Lib.Chi4DivisorSum

namespace OpenProofs.GaussCircleProblem

/- ## Section 1: Units and first-quadrant normalization in `GaussianInt` -/

private def iG : GaussianInt := ⟨0, 1⟩

private def unitsQ : Finset GaussianInt := {1, -1, iG, -iG}

private def isQ1 (z : GaussianInt) : Prop := 0 < z.re ∧ 0 ≤ z.im

private instance (z : GaussianInt) : Decidable (isQ1 z) :=
  inferInstanceAs (Decidable (0 < z.re ∧ 0 ≤ z.im))

private def normalizeQ1 (z : GaussianInt) : GaussianInt :=
  if 0 < z.re ∧ 0 ≤ z.im then z
  else if z.re ≤ 0 ∧ 0 < z.im then (-iG) * z
  else if z.re < 0 ∧ z.im ≤ 0 then (-1) * z
  else iG * z

private lemma isUnit_iG : IsUnit iG :=
  (Zsqrtd.norm_eq_one_iff' (by norm_num) iG).mp (by decide)

private lemma isUnit_neg_iG : IsUnit (-iG) := isUnit_iG.neg

private lemma isUnit_iff_eq_units (u : GaussianInt) :
    IsUnit u ↔ u = 1 ∨ u = -1 ∨ u = iG ∨ u = -iG := by
  constructor
  · intro hu
    have hnorm : u.norm = 1 := (Zsqrtd.norm_eq_one_iff' (by norm_num) u).mpr hu
    have hsq : u.re * u.re + u.im * u.im = 1 := by
      have : u.norm = u.re * u.re - (-1) * u.im * u.im := rfl
      linarith
    have hre_lo : -1 ≤ u.re := by nlinarith
    have hre_hi : u.re ≤ 1 := by nlinarith
    have him_lo : -1 ≤ u.im := by nlinarith
    have him_hi : u.im ≤ 1 := by nlinarith
    rcases u with ⟨a, b⟩
    dsimp at hsq hre_lo hre_hi him_lo him_hi
    interval_cases a <;> interval_cases b
    all_goals
      try norm_num at hsq
    · right; left; rfl
    · right; right; right; rfl
    · right; right; left; rfl
    · left; rfl
  · rintro (rfl | rfl | rfl | rfl)
    · exact isUnit_one
    · exact isUnit_one.neg
    · exact isUnit_iG
    · exact isUnit_neg_iG

private lemma mem_unitsQ_iff (u : GaussianInt) : u ∈ unitsQ ↔ IsUnit u := by
  rw [isUnit_iff_eq_units]
  simp [unitsQ]

private lemma card_unitsQ : unitsQ.card = 4 := by decide

private lemma isQ1_ne_zero {z : GaussianInt} (hz : isQ1 z) : z ≠ 0 := by
  intro h0
  rw [h0] at hz
  exact lt_irrefl 0 hz.1

private lemma associated_normalizeQ1 (z : GaussianInt) : Associated z (normalizeQ1 z) := by
  unfold normalizeQ1
  split_ifs
  · exact Associated.refl z
  · exact ⟨isUnit_neg_iG.unit, by simp [mul_comm]⟩
  · exact ⟨isUnit_one.neg.unit, by simp [mul_comm]⟩
  · exact ⟨isUnit_iG.unit, by simp [mul_comm]⟩

private lemma isQ1_normalizeQ1 {z : GaussianInt} (hz : z ≠ 0) : isQ1 (normalizeQ1 z) := by
  have hne : z.re ≠ 0 ∨ z.im ≠ 0 := by
    by_contra h
    push Not at h
    exact hz (Zsqrtd.ext h.1 h.2)
  unfold normalizeQ1 isQ1
  split_ifs with h1 h2 h3
  · exact h1
  · simp [iG]; omega
  · simp; omega
  · simp [iG]; omega

private lemma norm_normalizeQ1 (z : GaussianInt) : (normalizeQ1 z).norm = z.norm :=
  Zsqrtd.norm_eq_of_associated (by norm_num) (associated_normalizeQ1 z).symm

private lemma eq_of_isQ1_of_associated {w₁ w₂ : GaussianInt}
    (h₁ : isQ1 w₁) (h₂ : isQ1 w₂) (h : Associated w₁ w₂) : w₁ = w₂ := by
  obtain ⟨u, hu⟩ := h
  have hmem := (isUnit_iff_eq_units (u : GaussianInt)).mp u.isUnit
  rcases hmem with h1 | h2 | h3 | h4
  · rw [← hu, h1, mul_one]
  · exfalso
    have hre : w₂.re = -w₁.re := by rw [← hu, h2]; simp
    have him : w₂.im = -w₁.im := by rw [← hu, h2]; simp
    unfold isQ1 at h₁ h₂; omega
  · exfalso
    have hre : w₂.re = -w₁.im := by rw [← hu, h3]; simp [iG]
    have him : w₂.im = w₁.re := by rw [← hu, h3]; simp [iG]
    unfold isQ1 at h₁ h₂; omega
  · exfalso
    have hre : w₂.re = w₁.im := by rw [← hu, h4]; simp [iG]
    have him : w₂.im = -w₁.re := by rw [← hu, h4]; simp [iG]
    unfold isQ1 at h₁ h₂; omega

private lemma normalizeQ1_eq_self {w : GaussianInt} (hw : isQ1 w) : normalizeQ1 w = w := by
  unfold normalizeQ1
  exact if_pos hw

private lemma normalizeQ1_eq_iff {z₁ z₂ : GaussianInt} (h₁ : z₁ ≠ 0) (h₂ : z₂ ≠ 0) :
    normalizeQ1 z₁ = normalizeQ1 z₂ ↔ Associated z₁ z₂ := by
  constructor
  · intro heq
    exact (associated_normalizeQ1 z₁).trans (heq ▸ (associated_normalizeQ1 z₂).symm)
  · intro hass
    exact eq_of_isQ1_of_associated (isQ1_normalizeQ1 h₁) (isQ1_normalizeQ1 h₂)
      ((associated_normalizeQ1 z₁).symm.trans (hass.trans (associated_normalizeQ1 z₂)))

/- ## Section 2: Finite norm fibers `gaussNormFinset`, `Q1`, `r2`, and `fQ1` -/

private def gaussBox (M : ℕ) : Finset GaussianInt :=
  (Finset.Icc (-(M : ℤ)) (M : ℤ) ×ˢ Finset.Icc (-(M : ℤ)) (M : ℤ)).image
    (fun p => (⟨p.1, p.2⟩ : GaussianInt))

private def gaussNormFinset (k : ℕ) : Finset GaussianInt :=
  (gaussBox k).filter (fun z => z.norm.natAbs = k)

private def Q1 (k : ℕ) : Finset GaussianInt :=
  (gaussNormFinset k).filter (fun z => isQ1 z)

private def r2 (k : ℕ) : ℕ := (gaussNormFinset k).card

private def fQ1 (k : ℕ) : ℕ := (Q1 k).card

private lemma mem_gaussBox_of_norm_le {M : ℕ} {z : GaussianInt} (h : z.norm.natAbs ≤ M) :
    z ∈ gaussBox M := by
  have hnorm := GaussianInt.natAbs_norm_eq z
  have hre_nat : z.re.natAbs ≤ M := by
    have := Nat.le_mul_self z.re.natAbs
    omega
  have him_nat : z.im.natAbs ≤ M := by
    have := Nat.le_mul_self z.im.natAbs
    omega
  have hre : -(M : ℤ) ≤ z.re ∧ z.re ≤ (M : ℤ) := by omega
  have him : -(M : ℤ) ≤ z.im ∧ z.im ≤ (M : ℤ) := by omega
  simp only [gaussBox, mem_image, mem_product, mem_Icc]
  exact ⟨(z.re, z.im), ⟨hre, him⟩, by cases z; rfl⟩

private lemma mem_gaussNormFinset_iff (k : ℕ) (z : GaussianInt) :
    z ∈ gaussNormFinset k ↔ z.norm.natAbs = k := by
  simp only [gaussNormFinset, mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨mem_gaussBox_of_norm_le h.le, h⟩⟩

private lemma mem_Q1_iff (k : ℕ) (z : GaussianInt) :
    z ∈ Q1 k ↔ z.norm.natAbs = k ∧ isQ1 z := by
  simp only [Q1, mem_filter, mem_gaussNormFinset_iff]

private lemma r2_zero : r2 0 = 1 := by
  have hset : gaussNormFinset 0 = {0} := by
    ext z
    rw [mem_gaussNormFinset_iff, mem_singleton]
    rw [Int.natAbs_eq_zero, GaussianInt.norm_eq_zero]
  simp [r2, hset]

private lemma Q1_one : Q1 1 = {1} := by
  ext z
  rw [mem_Q1_iff, mem_singleton]
  constructor
  · rintro ⟨hnorm, hq⟩
    have hu : IsUnit z := Zsqrtd.norm_eq_one_iff.mp hnorm
    exact eq_of_isQ1_of_associated hq (by decide) (associated_one_iff_isUnit.mpr hu)
  · rintro rfl
    exact ⟨by decide, by decide⟩

private lemma fQ1_one : fQ1 1 = 1 := by simp [fQ1, Q1_one]

private lemma r2_eq_four_mul_fQ1 {k : ℕ} (hk : 1 ≤ k) : r2 k = 4 * fQ1 k := by
  unfold r2 fQ1
  rw [← card_unitsQ, ← Finset.card_product]
  symm
  refine Finset.card_bij (fun p _ => p.1 * p.2) ?_ ?_ ?_
  · intro ⟨u, w⟩ hp
    simp only [mem_product, mem_unitsQ_iff, mem_Q1_iff] at hp
    rw [mem_gaussNormFinset_iff, Zsqrtd.norm_mul, Int.natAbs_mul,
      Zsqrtd.norm_eq_one_iff.mpr hp.1, hp.2.1, one_mul]
  · intro ⟨u₁, w₁⟩ hp₁ ⟨u₂, w₂⟩ hp₂ heq
    simp only [mem_product, mem_unitsQ_iff, mem_Q1_iff] at hp₁ hp₂
    have hass : Associated w₁ w₂ := by
      obtain ⟨v₁, rfl⟩ := hp₁.1
      obtain ⟨v₂, rfl⟩ := hp₂.1
      refine ⟨v₁ * v₂⁻¹, ?_⟩
      dsimp at heq ⊢
      have : (v₂ : GaussianInt) * w₂ = (v₁ : GaussianInt) * w₁ := heq.symm
      calc w₁ * ((v₁ * v₂⁻¹ : GaussianIntˣ) : GaussianInt)
          = ((v₂⁻¹ : GaussianIntˣ) : GaussianInt) * ((v₁ : GaussianInt) * w₁) := by
              simp [Units.val_mul]; ring
        _ = ((v₂⁻¹ : GaussianIntˣ) : GaussianInt) * ((v₂ : GaussianInt) * w₂) := by rw [this]
        _ = w₂ := by
              rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
    have hw : w₁ = w₂ := eq_of_isQ1_of_associated hp₁.2.2 hp₂.2.2 hass
    subst hw
    have hw0 : w₁ ≠ 0 := isQ1_ne_zero hp₁.2.2
    have hu : u₁ = u₂ := mul_right_cancel₀ hw0 heq
    exact Prod.ext hu rfl
  · intro z hz
    rw [mem_gaussNormFinset_iff] at hz
    have hz0 : z ≠ 0 := by
      intro h0
      rw [h0] at hz
      simp at hz
      omega
    obtain ⟨u, hu⟩ := (associated_normalizeQ1 z).symm
    refine ⟨((u : GaussianInt), normalizeQ1 z), ?_, ?_⟩
    · simp only [mem_product, mem_unitsQ_iff, mem_Q1_iff]
      refine ⟨u.isUnit, ?_, isQ1_normalizeQ1 hz0⟩
      rw [norm_normalizeQ1, hz]
    · rw [mul_comm, hu]

/- ## Section 3: Multiplicativity of `fQ1` -/

private lemma isCoprime_of_coprime_norm {a b : ℕ} (hab : a.Coprime b)
    {x y : GaussianInt} (hx : x.norm.natAbs = a) (hy : y.norm.natAbs = b) :
    IsCoprime x y := by
  have hcop : IsCoprime (a : ℤ) (b : ℤ) := Nat.isCoprime_iff_coprime.mpr hab
  obtain ⟨u, v, huv⟩ := hcop
  refine ⟨(u : GaussianInt) * star x, (v : GaussianInt) * star y, ?_⟩
  have hxn : (a : GaussianInt) = x * star x := by
    have : (a : ℤ) = x.norm := by
      rw [← hx, GaussianInt.abs_natCast_norm]
    rw [← Zsqrtd.norm_eq_mul_conj, ← this]
    norm_cast
  have hyn : (b : GaussianInt) = y * star y := by
    have : (b : ℤ) = y.norm := by
      rw [← hy, GaussianInt.abs_natCast_norm]
    rw [← Zsqrtd.norm_eq_mul_conj, ← this]
    norm_cast
  have huvG : (u : GaussianInt) * (a : GaussianInt) + (v : GaussianInt) * (b : GaussianInt) = 1 := by
    have := congr_arg (Int.cast : ℤ → GaussianInt) huv
    simpa using this
  calc (u : GaussianInt) * star x * x + (v : GaussianInt) * star y * y
      = (u : GaussianInt) * (x * star x) + (v : GaussianInt) * (y * star y) := by ring
    _ = (u : GaussianInt) * (a : GaussianInt) + (v : GaussianInt) * (b : GaussianInt) := by
          rw [← hxn, ← hyn]
    _ = 1 := huvG

private lemma norm_natCast_gaussianInt (n : ℕ) : ((n : GaussianInt).norm).natAbs = n * n := by
  have h := GaussianInt.natAbs_norm_eq (n : GaussianInt)
  simpa using h

private lemma fQ1_mul_of_coprime {a b : ℕ} (hab : a.Coprime b) :
    fQ1 (a * b) = fQ1 a * fQ1 b := by
  rcases Nat.eq_zero_or_pos a with rfl | ha_pos
  · have h0 : Q1 0 = ∅ := by
      ext z; simp only [mem_Q1_iff, notMem_empty, iff_false, not_and]
      intro hn hq
      exact isQ1_ne_zero hq (GaussianInt.norm_eq_zero.mp (Int.natAbs_eq_zero.mp hn))
    simp [fQ1, h0]
  rcases Nat.eq_zero_or_pos b with rfl | hb_pos
  · have h0 : Q1 0 = ∅ := by
      ext z; simp only [mem_Q1_iff, notMem_empty, iff_false, not_and]
      intro hn hq
      exact isQ1_ne_zero hq (GaussianInt.norm_eq_zero.mp (Int.natAbs_eq_zero.mp hn))
    simp [fQ1, h0]
  unfold fQ1
  rw [← Finset.card_product]
  symm
  refine Finset.card_bij (fun p _ => normalizeQ1 (p.1 * p.2)) ?_ ?_ ?_
  · intro ⟨w₁, w₂⟩ hp
    simp only [mem_product, mem_Q1_iff] at hp
    have hmul0 : w₁ * w₂ ≠ 0 := mul_ne_zero (isQ1_ne_zero hp.1.2) (isQ1_ne_zero hp.2.2)
    rw [mem_Q1_iff]
    refine ⟨?_, isQ1_normalizeQ1 hmul0⟩
    rw [norm_normalizeQ1, Zsqrtd.norm_mul, Int.natAbs_mul, hp.1.1, hp.2.1]
  · intro ⟨w₁, w₂⟩ hp₁ ⟨w₁', w₂'⟩ hp₂ heq
    simp only [mem_product, mem_Q1_iff] at hp₁ hp₂
    have hm1 : w₁ * w₂ ≠ 0 := mul_ne_zero (isQ1_ne_zero hp₁.1.2) (isQ1_ne_zero hp₁.2.2)
    have hm2 : w₁' * w₂' ≠ 0 := mul_ne_zero (isQ1_ne_zero hp₂.1.2) (isQ1_ne_zero hp₂.2.2)
    have hass : Associated (w₁ * w₂) (w₁' * w₂') := (normalizeQ1_eq_iff hm1 hm2).mp heq
    have hdvd1 : w₁ ∣ w₁' * w₂' := dvd_trans (dvd_mul_right w₁ w₂) hass.dvd
    have hcop1 : IsCoprime w₁ w₂' := isCoprime_of_coprime_norm hab hp₁.1.1 hp₂.2.1
    have hw1_dvd : w₁ ∣ w₁' := hcop1.dvd_of_dvd_mul_right hdvd1
    obtain ⟨t, ht⟩ := hw1_dvd
    have ht_norm : t.norm.natAbs = 1 := by
      have h1 : w₁'.norm.natAbs = w₁.norm.natAbs * t.norm.natAbs := by
        rw [ht, Zsqrtd.norm_mul, Int.natAbs_mul]
      rw [hp₁.1.1, hp₂.1.1] at h1
      have : a * 1 = a * t.norm.natAbs := by omega
      exact (Nat.mul_left_cancel ha_pos this).symm
    have hass1 : Associated w₁ w₁' := ⟨(Zsqrtd.norm_eq_one_iff.mp ht_norm).unit, ht.symm⟩
    have hw1 : w₁ = w₁' := eq_of_isQ1_of_associated hp₁.1.2 hp₂.1.2 hass1
    subst hw1
    have hass2 : Associated w₂ w₂' := by
      obtain ⟨u, hu⟩ := hass
      refine ⟨u, ?_⟩
      exact mul_left_cancel₀ (isQ1_ne_zero hp₁.1.2) (by rw [← mul_assoc, hu])
    have hw2 : w₂ = w₂' := eq_of_isQ1_of_associated hp₁.2.2 hp₂.2.2 hass2
    exact Prod.ext rfl hw2
  · intro z hz
    rw [mem_Q1_iff] at hz
    have hz0 : z ≠ 0 := isQ1_ne_zero hz.2
    let g₁ : GaussianInt := EuclideanDomain.gcd z (a : GaussianInt)
    let g₂ : GaussianInt := EuclideanDomain.gcd z (b : GaussianInt)
    have hg1_z : g₁ ∣ z := EuclideanDomain.gcd_dvd_left z (a : GaussianInt)
    have hg1_a : g₁ ∣ (a : GaussianInt) := EuclideanDomain.gcd_dvd_right z (a : GaussianInt)
    have hg2_z : g₂ ∣ z := EuclideanDomain.gcd_dvd_left z (b : GaussianInt)
    have hg2_b : g₂ ∣ (b : GaussianInt) := EuclideanDomain.gcd_dvd_right z (b : GaussianInt)
    have hcop_ab : IsCoprime (a : GaussianInt) (b : GaussianInt) := by
      obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr hab
      refine ⟨(u : GaussianInt), (v : GaussianInt), ?_⟩
      have := congr_arg (Int.cast : ℤ → GaussianInt) huv
      simpa using this
    have hcop_g : IsCoprime g₁ g₂ := by
      obtain ⟨u, v, huv⟩ := hcop_ab
      obtain ⟨a', ha'⟩ := hg1_a
      obtain ⟨b', hb'⟩ := hg2_b
      refine ⟨u * a', v * b', ?_⟩
      calc u * a' * g₁ + v * b' * g₂
          = u * (g₁ * a') + v * (g₂ * b') := by ring
        _ = u * (a : GaussianInt) + v * (b : GaussianInt) := by rw [← ha', ← hb']
        _ = 1 := huv
    have hmul_dvd_z : g₁ * g₂ ∣ z := hcop_g.mul_dvd hg1_z hg2_z
    have hz_dvd_ab : z ∣ (a : GaussianInt) * (b : GaussianInt) := by
      have hab_norm : ((a : GaussianInt) * (b : GaussianInt)) = (z.norm : GaussianInt) := by
        have h1 : ((a * b : ℕ) : ℤ) = z.norm := by
          rw [← hz.1, GaussianInt.abs_natCast_norm]
        have h2 := congr_arg (Int.cast : ℤ → GaussianInt) h1
        simpa using h2
      rw [hab_norm, Zsqrtd.norm_eq_mul_conj]
      exact dvd_mul_right z (star z)
    have hz_dvd_mul : z ∣ g₁ * g₂ := by
      have heq1 := EuclideanDomain.gcd_eq_gcd_ab z (a : GaussianInt)
      have heq2 := EuclideanDomain.gcd_eq_gcd_ab z (b : GaussianInt)
      obtain ⟨c, hc⟩ := hz_dvd_ab
      refine ⟨z * EuclideanDomain.gcdA z (a : GaussianInt) * EuclideanDomain.gcdA z (b : GaussianInt) +
        (b : GaussianInt) * EuclideanDomain.gcdA z (a : GaussianInt) * EuclideanDomain.gcdB z (b : GaussianInt) +
        (a : GaussianInt) * EuclideanDomain.gcdB z (a : GaussianInt) * EuclideanDomain.gcdA z (b : GaussianInt) +
        c * EuclideanDomain.gcdB z (a : GaussianInt) * EuclideanDomain.gcdB z (b : GaussianInt), ?_⟩
      calc g₁ * g₂
          = (z * EuclideanDomain.gcdA z (a : GaussianInt) + (a : GaussianInt) * EuclideanDomain.gcdB z (a : GaussianInt)) *
            (z * EuclideanDomain.gcdA z (b : GaussianInt) + (b : GaussianInt) * EuclideanDomain.gcdB z (b : GaussianInt)) := by
              rw [← heq1, ← heq2]
        _ = z * (z * EuclideanDomain.gcdA z (a : GaussianInt) * EuclideanDomain.gcdA z (b : GaussianInt) +
            (b : GaussianInt) * EuclideanDomain.gcdA z (a : GaussianInt) * EuclideanDomain.gcdB z (b : GaussianInt) +
            (a : GaussianInt) * EuclideanDomain.gcdB z (a : GaussianInt) * EuclideanDomain.gcdA z (b : GaussianInt)) +
            ((a : GaussianInt) * (b : GaussianInt)) * (EuclideanDomain.gcdB z (a : GaussianInt) * EuclideanDomain.gcdB z (b : GaussianInt)) := by ring
        _ = z * (z * EuclideanDomain.gcdA z (a : GaussianInt) * EuclideanDomain.gcdA z (b : GaussianInt) +
            (b : GaussianInt) * EuclideanDomain.gcdA z (a : GaussianInt) * EuclideanDomain.gcdB z (b : GaussianInt) +
            (a : GaussianInt) * EuclideanDomain.gcdB z (a : GaussianInt) * EuclideanDomain.gcdA z (b : GaussianInt) +
            c * EuclideanDomain.gcdB z (a : GaussianInt) * EuclideanDomain.gcdB z (b : GaussianInt)) := by
              rw [hc]; ring
    have hass_g : Associated (g₁ * g₂) z := associated_of_dvd_dvd hmul_dvd_z hz_dvd_mul
    have hnorm_prod : g₁.norm.natAbs * g₂.norm.natAbs = a * b := by
      have h1 := Zsqrtd.norm_eq_of_associated (by norm_num) hass_g
      have h2 := congr_arg Int.natAbs h1
      rw [Zsqrtd.norm_mul, Int.natAbs_mul, hz.1] at h2
      exact h2
    have hg1_dvd_a : g₁.norm.natAbs ∣ a := by
      have hd1 : g₁.norm.natAbs ∣ a * a := by
        obtain ⟨t, ht⟩ := hg1_a
        refine ⟨t.norm.natAbs, ?_⟩
        have h1 := congr_arg (fun w : GaussianInt => w.norm.natAbs) ht
        rw [norm_natCast_gaussianInt, Zsqrtd.norm_mul, Int.natAbs_mul] at h1
        exact h1
      have hcop1 : g₁.norm.natAbs.Coprime b :=
        Nat.Coprime.coprime_dvd_left hd1 (hab.mul_left hab)
      exact hcop1.dvd_of_dvd_mul_right ⟨g₂.norm.natAbs, hnorm_prod.symm⟩
    have hg2_dvd_b : g₂.norm.natAbs ∣ b := by
      have hd2 : g₂.norm.natAbs ∣ b * b := by
        obtain ⟨t, ht⟩ := hg2_b
        refine ⟨t.norm.natAbs, ?_⟩
        have h1 := congr_arg (fun w : GaussianInt => w.norm.natAbs) ht
        rw [norm_natCast_gaussianInt, Zsqrtd.norm_mul, Int.natAbs_mul] at h1
        exact h1
      have hcop2 : g₂.norm.natAbs.Coprime a :=
        Nat.Coprime.coprime_dvd_left hd2 (hab.symm.mul_left hab.symm)
      exact hcop2.dvd_of_dvd_mul_left ⟨g₁.norm.natAbs, by linarith⟩
    have hg1_le : g₁.norm.natAbs ≤ a := Nat.le_of_dvd ha_pos hg1_dvd_a
    have hg2_le : g₂.norm.natAbs ≤ b := Nat.le_of_dvd hb_pos hg2_dvd_b
    have hg1_norm : g₁.norm.natAbs = a := by
      by_contra hne
      have hlt : g₁.norm.natAbs < a := lt_of_le_of_ne hg1_le hne
      have h1 : g₁.norm.natAbs * g₂.norm.natAbs ≤ g₁.norm.natAbs * b :=
        Nat.mul_le_mul_left _ hg2_le
      have h2 : g₁.norm.natAbs * b < a * b := Nat.mul_lt_mul_of_pos_right hlt hb_pos
      omega
    have hg2_norm : g₂.norm.natAbs = b := by
      rw [hg1_norm] at hnorm_prod
      exact Nat.mul_left_cancel ha_pos hnorm_prod
    have hg1_ne : g₁ ≠ 0 := by
      intro h0; rw [h0] at hg1_norm; simp at hg1_norm; omega
    have hg2_ne : g₂ ≠ 0 := by
      intro h0; rw [h0] at hg2_norm; simp at hg2_norm; omega
    refine ⟨(normalizeQ1 g₁, normalizeQ1 g₂), ?_, ?_⟩
    · simp only [mem_product, mem_Q1_iff]
      exact ⟨⟨by rw [norm_normalizeQ1, hg1_norm], isQ1_normalizeQ1 hg1_ne⟩,
             ⟨by rw [norm_normalizeQ1, hg2_norm], isQ1_normalizeQ1 hg2_ne⟩⟩
    · have hprod_ne : normalizeQ1 g₁ * normalizeQ1 g₂ ≠ 0 :=
        mul_ne_zero (isQ1_ne_zero (isQ1_normalizeQ1 hg1_ne)) (isQ1_ne_zero (isQ1_normalizeQ1 hg2_ne))
      have hass_tot : Associated (normalizeQ1 g₁ * normalizeQ1 g₂) z :=
        ((associated_normalizeQ1 g₁).symm.mul_mul (associated_normalizeQ1 g₂).symm).trans hass_g
      rw [← normalizeQ1_eq_self hz.2]
      exact (normalizeQ1_eq_iff hprod_ne hz0).mpr hass_tot

/- ## Section 4: Evaluation of `fQ1` on prime powers -/

private lemma norm_pow_natAbs (z : GaussianInt) (n : ℕ) :
    (z ^ n).norm.natAbs = z.norm.natAbs ^ n := by
  change (Zsqrtd.normMonoidHom (z ^ n)).natAbs = (Zsqrtd.normMonoidHom z).natAbs ^ n
  rw [map_pow, Int.natAbs_pow]

private lemma prime_of_norm_prime {piG : GaussianInt} {p : ℕ}
    (hp : p.Prime) (hpi : piG.norm.natAbs = p) : Prime piG := by
  rw [← irreducible_iff_prime]
  refine ⟨?_, ?_⟩
  · intro hu
    have := Zsqrtd.norm_eq_one_iff.mpr hu
    rw [hpi] at this
    exact hp.ne_one this
  · intro a b hab
    have hmul : a.norm.natAbs * b.norm.natAbs = p := by
      have := congr_arg (fun w : GaussianInt => w.norm.natAbs) hab
      rw [hpi, Zsqrtd.norm_mul, Int.natAbs_mul] at this
      exact this.symm
    rcases hp.eq_one_or_self_of_dvd a.norm.natAbs ⟨b.norm.natAbs, hmul.symm⟩ with ha | ha
    · left; exact Zsqrtd.norm_eq_one_iff.mp ha
    · right
      rw [ha] at hmul
      have hb : b.norm.natAbs = 1 := Nat.mul_left_cancel hp.pos (by omega)
      exact Zsqrtd.norm_eq_one_iff.mp hb

private lemma star_dvd_star_iff {x y : GaussianInt} : star x ∣ star y ↔ x ∣ y := by
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨star t, ?_⟩
    have := congr_arg star ht
    simpa [star_mul, mul_comm] using this
  · rintro ⟨t, rfl⟩
    exact ⟨star t, by simp [star_mul, mul_comm]⟩

private lemma fQ1_two_pow (e : ℕ) : fQ1 (2 ^ e) = 1 := by
  let piG : GaussianInt := ⟨1, 1⟩
  have hpi_norm : piG.norm.natAbs = 2 := by decide
  have hpi_prime : Prime piG := prime_of_norm_prime Nat.prime_two hpi_norm
  have hpi_ne : piG ≠ 0 := hpi_prime.ne_zero
  have hstar_eq : star piG = (-iG) * piG := by decide
  have htwo_eq : (2 : GaussianInt) = piG * star piG := by decide
  have hQ1 : ∀ n : ℕ, Q1 (2 ^ n) = {normalizeQ1 (piG ^ n)} := by
    intro n
    induction n with
    | zero =>
      simp only [pow_zero, Q1_one]
      have h1 : normalizeQ1 (1 : GaussianInt) = 1 := normalizeQ1_eq_self (by decide)
      rw [h1]
    | succ n ih =>
      ext z
      rw [mem_Q1_iff, mem_singleton]
      constructor
      · rintro ⟨hznorm, hzq⟩
        have hz0 : z ≠ 0 := isQ1_ne_zero hzq
        have hzz : z * star z = (2 : GaussianInt) ^ (n + 1) := by
          rw [← Zsqrtd.norm_eq_mul_conj]
          have h1 : (z.norm : ℤ) = ((2 ^ (n + 1) : ℕ) : ℤ) := by
            rw [← GaussianInt.abs_natCast_norm, hznorm]
          have h2 := congr_arg (Int.cast : ℤ → GaussianInt) h1
          simpa using h2
        have hpi_dvd_mul : piG ∣ z * star z := by
          rw [hzz, pow_succ, htwo_eq]
          exact ⟨(piG * star piG) ^ n * star piG, by ring⟩
        have hpi_dvd_z : piG ∣ z := by
          rcases hpi_prime.dvd_or_dvd hpi_dvd_mul with h | h
          · exact h
          · have hst : star piG ∣ z := by
              rw [← star_star z]
              exact star_dvd_star_iff.mpr h
            rw [hstar_eq] at hst
            exact dvd_trans (dvd_mul_left piG (-iG)) hst
        obtain ⟨w, rfl⟩ := hpi_dvd_z
        have hw_norm : w.norm.natAbs = 2 ^ n := by
          rw [Zsqrtd.norm_mul, Int.natAbs_mul, hpi_norm, pow_succ'] at hznorm
          exact Nat.mul_left_cancel (by norm_num : 0 < 2) hznorm
        have hw0 : w ≠ 0 := right_ne_zero_of_mul hz0
        have hw_mem : normalizeQ1 w ∈ Q1 (2 ^ n) := by
          rw [mem_Q1_iff]
          exact ⟨by rw [norm_normalizeQ1, hw_norm], isQ1_normalizeQ1 hw0⟩
        rw [ih, mem_singleton] at hw_mem
        have hass_w : Associated w (piG ^ n) :=
          (normalizeQ1_eq_iff hw0 (pow_ne_zero n hpi_ne)).mp hw_mem
        have hass_z : Associated (piG * w) (piG ^ (n + 1)) := by
          rw [pow_succ']
          exact (Associated.refl piG).mul_mul hass_w
        rw [← normalizeQ1_eq_self hzq]
        exact (normalizeQ1_eq_iff hz0 (pow_ne_zero (n + 1) hpi_ne)).mpr hass_z
      · rintro rfl
        have hne : piG ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) hpi_ne
        refine ⟨?_, isQ1_normalizeQ1 hne⟩
        rw [norm_normalizeQ1, norm_pow_natAbs, hpi_norm]
  simp [fQ1, hQ1 e]

private lemma fQ1_prime_mod_four_eq_three {p : ℕ} (hp : p.Prime) (hp3 : p % 4 = 3) (e : ℕ) :
    fQ1 (p ^ e) = if Even e then 1 else 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hpG : Prime (p : GaussianInt) := GaussianInt.prime_of_nat_prime_of_mod_four_eq_three p hp3
  have hstep : ∀ n : ℕ, fQ1 (p ^ (n + 2)) = fQ1 (p ^ n) := by
    intro n
    unfold fQ1
    symm
    refine Finset.card_bij (fun w _ => (p : GaussianInt) * w) ?_ ?_ ?_
    · intro w hw
      rw [mem_Q1_iff] at hw ⊢
      refine ⟨?_, ?_⟩
      · rw [Zsqrtd.norm_mul, Int.natAbs_mul, norm_natCast_gaussianInt, hw.1]
        ring
      · unfold isQ1 at hw ⊢
        have hp_pos : (0 : ℤ) < p := by exact_mod_cast hp.pos
        have hre : ((p : GaussianInt) * w).re = (p : ℤ) * w.re := by simp
        have him : ((p : GaussianInt) * w).im = (p : ℤ) * w.im := by simp
        rw [hre, him]
        exact ⟨mul_pos hp_pos hw.2.1, mul_nonneg hp_pos.le hw.2.2⟩
    · intro w₁ _ w₂ _ heq
      have hp0 : (p : GaussianInt) ≠ 0 := by exact_mod_cast hp.ne_zero
      exact mul_left_cancel₀ hp0 heq
    · intro z hz
      rw [mem_Q1_iff] at hz
      have hzz : z * star z = (p : GaussianInt) ^ (n + 2) := by
        rw [← Zsqrtd.norm_eq_mul_conj]
        have h1 : (z.norm : ℤ) = ((p ^ (n + 2) : ℕ) : ℤ) := by
          rw [← GaussianInt.abs_natCast_norm, hz.1]
        have h2 := congr_arg (Int.cast : ℤ → GaussianInt) h1
        simpa using h2
      have hp_dvd_mul : (p : GaussianInt) ∣ z * star z := by
        rw [hzz, pow_succ]
        exact dvd_mul_left _ _
      have hp_dvd_z : (p : GaussianInt) ∣ z := by
        rcases hpG.dvd_or_dvd hp_dvd_mul with h | h
        · exact h
        · have hst : star (p : GaussianInt) ∣ z := by
            rw [← star_star z]
            exact star_dvd_star_iff.mpr h
          have hsp : star (p : GaussianInt) = (p : GaussianInt) := by
            ext <;> simp
          rwa [hsp] at hst
      obtain ⟨w, rfl⟩ := hp_dvd_z
      refine ⟨w, ?_, rfl⟩
      rw [mem_Q1_iff]
      refine ⟨?_, ?_⟩
      · have h1 := hz.1
        rw [Zsqrtd.norm_mul, Int.natAbs_mul, norm_natCast_gaussianInt] at h1
        have hp2 : 0 < p * p := Nat.mul_pos hp.pos hp.pos
        have h2 : p * p * w.norm.natAbs = p * p * p ^ n := by
          calc p * p * w.norm.natAbs = p ^ (n + 2) := h1
            _ = p * p * p ^ n := by ring
        exact Nat.mul_left_cancel hp2 h2
      · unfold isQ1 at hz ⊢
        have hp_pos : (0 : ℤ) < p := by exact_mod_cast hp.pos
        have hre : ((p : GaussianInt) * w).re = (p : ℤ) * w.re := by simp
        have him : ((p : GaussianInt) * w).im = (p : ℤ) * w.im := by simp
        rw [hre, him] at hz
        exact ⟨pos_of_mul_pos_right hz.2.1 hp_pos.le,
               nonneg_of_mul_nonneg_right hz.2.2 hp_pos⟩
  have hf1 : fQ1 p = 0 := by
    have hemp : Q1 p = ∅ := by
      ext z
      simp only [mem_Q1_iff, notMem_empty, iff_false, not_and]
      intro hznorm _
      have hzz : z * star z = (p : GaussianInt) := by
        rw [← Zsqrtd.norm_eq_mul_conj]
        have h1 : (z.norm : ℤ) = (p : ℤ) := by rw [← GaussianInt.abs_natCast_norm, hznorm]
        have h2 := congr_arg (Int.cast : ℤ → GaussianInt) h1
        simpa using h2
      have hp_dvd_mul : (p : GaussianInt) ∣ z * star z := by rw [hzz]
      have hp_dvd_z : (p : GaussianInt) ∣ z := by
        rcases hpG.dvd_or_dvd hp_dvd_mul with h | h
        · exact h
        · have hst : star (p : GaussianInt) ∣ z := by
            rw [← star_star z]
            exact star_dvd_star_iff.mpr h
          have hsp : star (p : GaussianInt) = (p : GaussianInt) := by ext <;> simp
          rwa [hsp] at hst
      obtain ⟨w, rfl⟩ := hp_dvd_z
      rw [Zsqrtd.norm_mul, Int.natAbs_mul, norm_natCast_gaussianInt] at hznorm
      have hw1 : 1 ≤ w.norm.natAbs := by
        rcases Nat.eq_zero_or_pos w.norm.natAbs with h0 | hpos
        · rw [h0, mul_zero] at hznorm; exact absurd hznorm.symm hp.ne_zero
        · exact hpos
      have : p * p ≤ p := by
        calc p * p = p * p * 1 := (mul_one _).symm
          _ ≤ p * p * w.norm.natAbs := Nat.mul_le_mul_left _ hw1
          _ = p := hznorm
      have := hp.two_le
      nlinarith
    simp [fQ1, hemp]
  induction e using Nat.strong_induction_on with
  | h e ih =>
    match e with
    | 0 => simp [fQ1_one]
    | 1 => simp [hf1]
    | n + 2 =>
      rw [hstep n, ih n (by omega)]
      have hev : Even (n + 2) ↔ Even n := by
        simp [Nat.even_add]
      simp [hev]

private lemma fQ1_prime_mod_four_eq_one {p : ℕ} (hp : p.Prime) (hp1 : p % 4 = 1) (e : ℕ) :
    fQ1 (p ^ e) = e + 1 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
  let piG : GaussianInt := ⟨(a : ℤ), (b : ℤ)⟩
  have hpi_norm : piG.norm.natAbs = p := by
    rw [GaussianInt.natAbs_norm_eq]
    simp only [piG, Int.natAbs_natCast]
    simpa [sq] using hab
  have hst_norm : (star piG).norm.natAbs = p := by
    rw [Zsqrtd.norm_conj, hpi_norm]
  have hpi_prime : Prime piG := prime_of_norm_prime hp hpi_norm
  have hst_prime : Prime (star piG) := prime_of_norm_prime hp hst_norm
  have hpi_ne : piG ≠ 0 := hpi_prime.ne_zero
  have hst_ne : star piG ≠ 0 := hst_prime.ne_zero
  have hnot_ass : ¬ Associated piG (star piG) := by
    rintro ⟨u, hu⟩
    have hmem := (isUnit_iff_eq_units (u : GaussianInt)).mp u.isUnit
    rcases hmem with h1 | h2 | h3 | h4
    · rw [h1, mul_one] at hu
      have him : (b : ℤ) = -(b : ℤ) := congr_arg Zsqrtd.im hu
      have hb0 : b = 0 := by omega
      rw [hb0] at hab
      have hsq : a * a = p := by simpa [sq] using hab
      rcases hp.eq_one_or_self_of_dvd a ⟨a, hsq.symm⟩ with ha | ha
      · rw [ha] at hsq; exact hp.ne_one hsq.symm
      · rw [ha] at hsq; have := hp.two_le; nlinarith
    · rw [h2] at hu
      have hre : -(a : ℤ) = (a : ℤ) := by
        have := congr_arg Zsqrtd.re hu
        simpa [piG] using this
      have ha0 : a = 0 := by omega
      rw [ha0] at hab
      have hsq : b * b = p := by simpa [sq] using hab
      rcases hp.eq_one_or_self_of_dvd b ⟨b, hsq.symm⟩ with hb | hb
      · rw [hb] at hsq; exact hp.ne_one hsq.symm
      · rw [hb] at hsq; have := hp.two_le; nlinarith
    · rw [h3] at hu
      have hre : -(b : ℤ) = (a : ℤ) := by
        have := congr_arg Zsqrtd.re hu
        simpa [piG, iG] using this
      have : a = 0 ∧ b = 0 := by omega
      rw [this.1, this.2] at hab; simp at hab; exact hp.ne_zero hab.symm
    · rw [h4] at hu
      have hre : (b : ℤ) = (a : ℤ) := by
        have := congr_arg Zsqrtd.re hu
        simpa [piG, iG] using this
      have hab_eq : a = b := by omega
      rw [hab_eq] at hab
      have h2p : 2 ∣ p := ⟨b ^ 2, by linarith⟩
      omega
  have hnot_dvd : ¬ (piG ∣ star piG) := by
    rintro ⟨t, ht⟩
    have htn : t.norm.natAbs = 1 := by
      have h1 := congr_arg (fun w : GaussianInt => w.norm.natAbs) ht
      rw [hst_norm, Zsqrtd.norm_mul, Int.natAbs_mul, hpi_norm] at h1
      exact (Nat.mul_left_cancel hp.pos (by omega)).symm
    exact hnot_ass ⟨(Zsqrtd.norm_eq_one_iff.mp htn).unit, ht.symm⟩
  have hp_eq : (p : GaussianInt) = piG * star piG := by
    rw [← Zsqrtd.norm_eq_mul_conj]
    have h1 : (p : ℤ) = piG.norm := by rw [← hpi_norm, GaussianInt.abs_natCast_norm]
    have h2 := congr_arg (Int.cast : ℤ → GaussianInt) h1
    simpa using h2
  -- Bijection from `range (e + 1)` to `Q1 (p ^ e)` via `j ↦ normalizeQ1 (piG ^ j * (star piG) ^ (e - j))`
  have hsurj : ∀ n : ℕ, ∀ z ∈ Q1 (p ^ n),
      ∃ j ≤ n, Associated z (piG ^ j * (star piG) ^ (n - j)) := by
    intro n
    induction n with
    | zero =>
      intro z hz
      rw [pow_zero, Q1_one, mem_singleton] at hz
      subst hz
      exact ⟨0, le_refl 0, by simp⟩
    | succ n ih =>
      intro z hz
      rw [mem_Q1_iff] at hz
      have hz0 : z ≠ 0 := isQ1_ne_zero hz.2
      have hzz : z * star z = (p : GaussianInt) ^ (n + 1) := by
        rw [← Zsqrtd.norm_eq_mul_conj]
        have h1 : (z.norm : ℤ) = ((p ^ (n + 1) : ℕ) : ℤ) := by
          rw [← GaussianInt.abs_natCast_norm, hz.1]
        have h2 := congr_arg (Int.cast : ℤ → GaussianInt) h1
        simpa using h2
      have hpi_dvd_mul : piG ∣ z * star z := by
        rw [hzz, pow_succ, hp_eq]
        exact ⟨(piG * star piG) ^ n * star piG, by ring⟩
      rcases hpi_prime.dvd_or_dvd hpi_dvd_mul with h | h
      · obtain ⟨w, rfl⟩ := h
        have hw_norm : w.norm.natAbs = p ^ n := by
          rw [Zsqrtd.norm_mul, Int.natAbs_mul, hpi_norm, pow_succ'] at hz
          exact Nat.mul_left_cancel hp.pos hz.1
        have hw0 : w ≠ 0 := right_ne_zero_of_mul hz0
        obtain ⟨j, hj, hass⟩ := ih (normalizeQ1 w) (by
          rw [mem_Q1_iff]; exact ⟨by rw [norm_normalizeQ1, hw_norm], isQ1_normalizeQ1 hw0⟩)
        have hass_w : Associated w (piG ^ j * (star piG) ^ (n - j)) :=
          (associated_normalizeQ1 w).trans hass
        refine ⟨j + 1, by omega, ?_⟩
        have hsub : n + 1 - (j + 1) = n - j := by omega
        rw [hsub, pow_succ', mul_assoc]
        exact (Associated.refl piG).mul_mul hass_w
      · have hst_dvd : star piG ∣ z := by
          rw [← star_star z]
          exact star_dvd_star_iff.mpr h
        obtain ⟨w, rfl⟩ := hst_dvd
        have hw_norm : w.norm.natAbs = p ^ n := by
          rw [Zsqrtd.norm_mul, Int.natAbs_mul, hst_norm, pow_succ'] at hz
          exact Nat.mul_left_cancel hp.pos hz.1
        have hw0 : w ≠ 0 := right_ne_zero_of_mul hz0
        obtain ⟨j, hj, hass⟩ := ih (normalizeQ1 w) (by
          rw [mem_Q1_iff]; exact ⟨by rw [norm_normalizeQ1, hw_norm], isQ1_normalizeQ1 hw0⟩)
        have hass_w : Associated w (piG ^ j * (star piG) ^ (n - j)) :=
          (associated_normalizeQ1 w).trans hass
        refine ⟨j, by omega, ?_⟩
        have hsub : n + 1 - j = (n - j) + 1 := by omega
        rw [hsub, pow_succ', show piG ^ j * (star piG * star piG ^ (n - j)) =
          star piG * (piG ^ j * star piG ^ (n - j)) by ring]
        exact (Associated.refl (star piG)).mul_mul hass_w
  unfold fQ1
  rw [← Finset.card_range (e + 1)]
  symm
  refine Finset.card_bij (fun j _ => normalizeQ1 (piG ^ j * (star piG) ^ (e - j))) ?_ ?_ ?_
  · intro j hj
    rw [mem_range] at hj
    have hne : piG ^ j * (star piG) ^ (e - j) ≠ 0 :=
      mul_ne_zero (pow_ne_zero j hpi_ne) (pow_ne_zero (e - j) hst_ne)
    rw [mem_Q1_iff]
    refine ⟨?_, isQ1_normalizeQ1 hne⟩
    rw [norm_normalizeQ1, Zsqrtd.norm_mul, Int.natAbs_mul, norm_pow_natAbs, norm_pow_natAbs,
      hpi_norm, hst_norm, ← pow_add, Nat.add_sub_of_le (by omega)]
  · intro j₁ hj₁ j₂ hj₂ heq
    rw [mem_range] at hj₁ hj₂
    have hne1 : piG ^ j₁ * (star piG) ^ (e - j₁) ≠ 0 :=
      mul_ne_zero (pow_ne_zero j₁ hpi_ne) (pow_ne_zero (e - j₁) hst_ne)
    have hne2 : piG ^ j₂ * (star piG) ^ (e - j₂) ≠ 0 :=
      mul_ne_zero (pow_ne_zero j₂ hpi_ne) (pow_ne_zero (e - j₂) hst_ne)
    have hass : Associated (piG ^ j₁ * (star piG) ^ (e - j₁)) (piG ^ j₂ * (star piG) ^ (e - j₂)) :=
      (normalizeQ1_eq_iff hne1 hne2).mp heq
    by_contra hne_j
    have hlt_absurd : ∀ a b : ℕ, a < b → b ≤ e →
        Associated (piG ^ a * (star piG) ^ (e - a)) (piG ^ b * (star piG) ^ (e - b)) → False := by
      intro a b hab_lt hbe h_ab
      obtain ⟨u, hu⟩ := h_ab
      have hcomm : (piG ^ a * (star piG) ^ (e - b)) * ((star piG) ^ (b - a) * (u : GaussianInt)) =
          (piG ^ a * (star piG) ^ (e - b)) * (piG ^ (b - a)) := by
        have h1 : (star piG) ^ (e - a) = (star piG) ^ (e - b) * (star piG) ^ (b - a) := by
          rw [← pow_add, show e - b + (b - a) = e - a by omega]
        have h2 : piG ^ b = piG ^ a * piG ^ (b - a) := by
          rw [← pow_add, show a + (b - a) = b by omega]
        calc (piG ^ a * (star piG) ^ (e - b)) * ((star piG) ^ (b - a) * (u : GaussianInt))
            = (piG ^ a * ((star piG) ^ (e - b) * (star piG) ^ (b - a))) * (u : GaussianInt) := by ring
          _ = (piG ^ a * (star piG) ^ (e - a)) * (u : GaussianInt) := by rw [← h1]
          _ = piG ^ b * (star piG) ^ (e - b) := hu
          _ = (piG ^ a * piG ^ (b - a)) * (star piG) ^ (e - b) := by rw [h2]
          _ = (piG ^ a * (star piG) ^ (e - b)) * piG ^ (b - a) := by ring
      have hcancel := mul_left_cancel₀
        (mul_ne_zero (pow_ne_zero a hpi_ne) (pow_ne_zero (e - b) hst_ne)) hcomm
      have hpi_dvd_pow : piG ∣ (star piG) ^ (b - a) := by
        have h1 : piG ∣ piG ^ (b - a) := dvd_pow_self piG (by omega)
        have h2 : piG ^ (b - a) ∣ (star piG) ^ (b - a) := by
          refine ⟨((u⁻¹ : GaussianIntˣ) : GaussianInt), ?_⟩
          calc (star piG) ^ (b - a)
              = (star piG) ^ (b - a) * (u : GaussianInt) * ((u⁻¹ : GaussianIntˣ) : GaussianInt) := by
                  rw [mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
            _ = piG ^ (b - a) * ((u⁻¹ : GaussianIntˣ) : GaussianInt) := by rw [hcancel]
        exact dvd_trans h1 h2
      exact hnot_dvd (hpi_prime.dvd_of_dvd_pow hpi_dvd_pow)
    rcases lt_or_gt_of_ne hne_j with hlt | hgt
    · exact hlt_absurd j₁ j₂ hlt (by omega) hass
    · exact hlt_absurd j₂ j₁ hgt (by omega) hass.symm
  · intro z hz
    obtain ⟨j, hj, hass⟩ := hsurj e z hz
    refine ⟨j, mem_range.mpr (by omega), ?_⟩
    rw [mem_Q1_iff] at hz
    have hne : piG ^ j * (star piG) ^ (e - j) ≠ 0 :=
      mul_ne_zero (pow_ne_zero j hpi_ne) (pow_ne_zero (e - j) hst_ne)
    rw [← normalizeQ1_eq_self hz.2]
    exact (normalizeQ1_eq_iff hne (isQ1_ne_zero hz.2)).mpr hass.symm

/- ## Section 5: Matching `fQ1` with the `chi4Int` divisor sum -/

private def d1Int (k : ℕ) : ℤ := ∑ d ∈ k.divisors, chi4Int d

private lemma chi4Int_one : chi4Int 1 = 1 := by decide

private lemma chi4Int_pow (p e : ℕ) : chi4Int (p ^ e) = (chi4Int p) ^ e := by
  induction e with
  | zero => simp [chi4Int_one]
  | succ e ih => rw [pow_succ, pow_succ, chi4Int_mul, ih]

private lemma d1Int_one : d1Int 1 = 1 := by simp [d1Int, chi4Int_one]

private lemma d1Int_mul_of_coprime {a b : ℕ} (hab : a.Coprime b) :
    d1Int (a * b) = d1Int a * d1Int b := by
  unfold d1Int
  rw [Finset.sum_mul_sum]
  symm
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun p _ => p.1 * p.2) ?_ ?_ ?_ ?_
  · intro ⟨x, y⟩ hp
    simp only [mem_product, Nat.mem_divisors] at hp ⊢
    exact ⟨mul_dvd_mul hp.1.1 hp.2.1, mul_ne_zero hp.1.2 hp.2.2⟩
  · intro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ heq
    simp only [mem_product, Nat.mem_divisors] at hp₁ hp₂
    have hcop1 : x₁.Coprime y₂ := (hab.coprime_dvd_left hp₁.1.1).coprime_dvd_right hp₂.2.1
    have hcop2 : x₂.Coprime y₁ := (hab.coprime_dvd_left hp₂.1.1).coprime_dvd_right hp₁.2.1
    have hx12 : x₁ ∣ x₂ := hcop1.dvd_of_dvd_mul_right ⟨y₁, heq.symm⟩
    have hx21 : x₂ ∣ x₁ := hcop2.dvd_of_dvd_mul_right ⟨y₂, heq⟩
    have hx : x₁ = x₂ := Nat.dvd_antisymm hx12 hx21
    subst hx
    have hx0 : 0 < x₁ := Nat.pos_of_dvd_of_pos hp₁.1.1 (Nat.pos_of_ne_zero hp₁.1.2)
    exact Prod.ext rfl (Nat.mul_left_cancel hx0 heq)
  · intro d hd
    rw [Nat.divisors_mul, Finset.mem_mul] at hd
    obtain ⟨x, hx, y, hy, rfl⟩ := hd
    exact ⟨(x, y), mem_product.mpr ⟨hx, hy⟩, rfl⟩
  · intro ⟨x, y⟩ _
    exact (chi4Int_mul x y).symm

private lemma d1Int_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (fQ1 (p ^ e) : ℤ) = d1Int (p ^ e) := by
  unfold d1Int
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, chi4Int_pow]
  rcases hp.eq_two_or_odd with rfl | hodd
  · rw [fQ1_two_pow]
    have hc2 : chi4Int 2 = 0 := by decide
    rw [hc2]
    induction e with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, zero_pow (Nat.succ_ne_zero n), add_zero]
  · have hmod : p % 4 = 1 ∨ p % 4 = 3 := by omega
    rcases hmod with hp1 | hp3
    · rw [fQ1_prime_mod_four_eq_one hp hp1]
      have hcp : chi4Int p = 1 := by simp [chi4Int, hp1]
      simp [hcp]
    · rw [fQ1_prime_mod_four_eq_three hp hp3]
      have hcp : chi4Int p = -1 := by unfold chi4Int; omega
      rw [hcp]
      induction e with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ← ih]
        rcases Nat.even_or_odd n with hev | hodd_n
        · have hne : ¬ Even (n + 1) := by
            intro h; exact (Nat.not_even_iff_odd.mpr (hev.add_one)) h
          have hpow : (-1 : ℤ) ^ (n + 1) = -1 := by
            obtain ⟨k, rfl⟩ := hev
            rw [← two_mul, pow_succ, pow_mul]; norm_num
          simp [hev, hne, hpow]
        · have hev1 : Even (n + 1) := hodd_n.add_one
          have hne : ¬ Even n := Nat.not_even_iff_odd.mpr hodd_n
          have hpow : (-1 : ℤ) ^ (n + 1) = 1 := by
            obtain ⟨k, rfl⟩ := hodd_n
            rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, pow_mul]; norm_num
          simp [hev1, hne, hpow]

private lemma fQ1_eq_d1Int {k : ℕ} (hk : 1 ≤ k) : (fQ1 k : ℤ) = d1Int k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases eq_or_lt_of_le hk with rfl | hk_gt
    · simp [fQ1_one, d1Int_one]
    · have hk0 : k ≠ 0 := by omega
      let p := k.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hp_dvd : p ∣ k := Nat.minFac_dvd k
      let e := k.factorization p
      let a := p ^ e
      let b := ordCompl[p] k
      have hab_eq : a * b = k := Nat.ordProj_mul_ordCompl_eq_self k p
      have hcop_pb : p.Coprime b := Nat.coprime_ordCompl hp hk0
      have hcop : a.Coprime b := hcop_pb.pow_left e
      have he_pos : 1 ≤ e := Nat.Prime.factorization_pos_of_dvd hp hk0 hp_dvd
      have ha_ge2 : 2 ≤ a := by
        calc 2 ≤ p := hp.two_le
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ e := Nat.pow_le_pow_right hp.pos he_pos
      have hb_pos : 1 ≤ b := by
        rcases Nat.eq_zero_or_pos b with hb0 | hpos
        · rw [hb0, mul_zero] at hab_eq; exact absurd hab_eq.symm hk0
        · exact hpos
      have hb_lt : b < k := by nlinarith
      rw [← hab_eq, fQ1_mul_of_coprime hcop, Nat.cast_mul, d1Int_mul_of_coprime hcop,
        d1Int_prime_pow hp e, ih b hb_lt hb_pos]

/- ## Section 6: Connecting `N r`, `RInt M`, and the floor `tsum` -/

private lemma mem_closedBall_iff_norm_le {r : ℝ} (hr : 0 ≤ r) (p : ℤ × ℤ) :
    !₂[(p.1 : ℝ), (p.2 : ℝ)] ∈ Metric.closedBall (0 : ℝ²) r ↔
      (⟨p.1, p.2⟩ : GaussianInt).norm.natAbs ≤ ⌊r ^ 2⌋₊ := by
  rw [Metric.mem_closedBall, dist_zero_right]
  have hnorm_nn : 0 ≤ ‖(!₂[(p.1 : ℝ), (p.2 : ℝ)] : ℝ²)‖ := norm_nonneg _
  have hsq_iff : ‖(!₂[(p.1 : ℝ), (p.2 : ℝ)] : ℝ²)‖ ≤ r ↔
      ‖(!₂[(p.1 : ℝ), (p.2 : ℝ)] : ℝ²)‖ ^ 2 ≤ r ^ 2 := by
    constructor
    · intro h; nlinarith
    · intro h; nlinarith
  rw [hsq_iff, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
  have hcast : ((⟨p.1, p.2⟩ : GaussianInt).norm.natAbs : ℝ) = (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 := by
    have hz : (((⟨p.1, p.2⟩ : GaussianInt).norm.natAbs : ℕ) : ℤ) = p.1 ^ 2 + p.2 ^ 2 := by
      rw [GaussianInt.abs_natCast_norm]
      change p.1 * p.1 - (-1) * p.2 * p.2 = p.1 ^ 2 + p.2 ^ 2
      ring
    have hR := congr_arg (Int.cast : ℤ → ℝ) hz
    simpa using hR
  rw [← hcast]
  exact (Nat.le_floor_iff (sq_nonneg r)).symm

private lemma N_eq_one_add_sum_r2 {r : ℝ} (hr : 0 ≤ r) :
    N r = 1 + ∑ k ∈ Finset.Icc 1 ⌊r ^ 2⌋₊, r2 k := by
  let M := ⌊r ^ 2⌋₊
  let Gball : Finset GaussianInt := (gaussBox M).filter (fun z => z.norm.natAbs ≤ M)
  let Sfin : Finset (ℤ × ℤ) := Gball.image (fun z => (z.re, z.im))
  have hset : { p : ℤ × ℤ | !₂[(p.1 : ℝ), (p.2 : ℝ)] ∈ Metric.closedBall (0 : ℝ²) r } =
      (Sfin : Set (ℤ × ℤ)) := by
    ext ⟨m, n⟩
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Sfin, mem_image, Gball, mem_filter]
    rw [mem_closedBall_iff_norm_le hr (m, n)]
    constructor
    · intro hle
      exact ⟨⟨m, n⟩, ⟨mem_gaussBox_of_norm_le hle, hle⟩, rfl⟩
    · rintro ⟨z, ⟨_, hle⟩, hzeq⟩
      simp only [Prod.mk.injEq] at hzeq
      have : (⟨m, n⟩ : GaussianInt) = z := by
        cases z; simp only [Zsqrtd.mk.injEq]; exact ⟨hzeq.1.symm, hzeq.2.symm⟩
      rwa [this]
  have hN_card : N r = Gball.card := by
    unfold N
    rw [hset, Set.ncard_coe_finset]
    exact Finset.card_image_of_injective Gball (fun z₁ z₂ h => by
      simp only [Prod.mk.injEq] at h
      exact Zsqrtd.ext h.1 h.2)
  have hfib : Gball.card =
      ∑ k ∈ Finset.range (M + 1), (Gball.filter (fun z => z.norm.natAbs = k)).card := by
    refine Finset.card_eq_sum_card_fiberwise (f := fun z : GaussianInt => z.norm.natAbs) ?_
    intro z hz
    simp only [Finset.mem_coe, Gball, Finset.mem_filter] at hz
    exact mem_range.mpr (Nat.lt_succ_of_le hz.2)
  have hfib_eq : ∀ k ∈ Finset.range (M + 1),
      (Gball.filter (fun z => z.norm.natAbs = k)).card = r2 k := by
    intro k hk
    rw [mem_range] at hk
    unfold r2
    congr 1
    ext z
    simp only [Gball, mem_filter, mem_gaussNormFinset_iff]
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨⟨mem_gaussBox_of_norm_le (by omega), by omega⟩, h⟩
  rw [hN_card, hfib, Finset.sum_congr rfl hfib_eq]
  have hsplit : Finset.range (M + 1) = insert 0 (Finset.Icc 1 M) := by
    ext k; simp only [mem_range, mem_insert, mem_Icc]; omega
  rw [hsplit, Finset.sum_insert (by simp), r2_zero]

private lemma sum_d1Int_eq_RInt (M : ℕ) :
    ∑ k ∈ Finset.Icc 1 M, d1Int k = RInt M := by
  apply Int.cast_injective (α := ℝ)
  have hL : ((∑ k ∈ Finset.Icc 1 M, d1Int k : ℤ) : ℝ) = R M := by
    unfold R OpenProofs.Lib.Chi4DivisorSum.r d1Int chi4
    push_cast
    rfl
  rw [hL, R_eq_RInt]

private lemma RInt_eq_sum_pairs (M : ℕ) :
    RInt M = ∑ i ∈ Finset.range (M + 1),
      (((M / (4 * i + 1) : ℕ) : ℤ) - ((M / (4 * i + 3) : ℕ) : ℤ)) := by
  unfold RInt
  have hext : ∑ d ∈ Finset.Icc 1 M, chi4Int d * ((M / d : ℕ) : ℤ) =
      ∑ d ∈ Finset.Icc 1 (4 * (M + 1)), chi4Int d * ((M / d : ℕ) : ℤ) := by
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega)) fun d hd hd' => ?_
    simp only [mem_Icc] at hd hd'
    rw [Nat.div_eq_of_lt (by omega : M < d)]
    simp
  rw [hext]
  have hblocks : ∀ K : ℕ,
      ∑ d ∈ Finset.Icc 1 (4 * K), chi4Int d * ((M / d : ℕ) : ℤ) =
        ∑ i ∈ Finset.range K, (((M / (4 * i + 1) : ℕ) : ℤ) - ((M / (4 * i + 3) : ℕ) : ℤ)) := by
    intro K
    induction K with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ← ih]
      have hsplit : Finset.Icc 1 (4 * (k + 1)) =
          Finset.Icc 1 (4 * k) ∪ {4 * k + 1, 4 * k + 2, 4 * k + 3, 4 * k + 4} := by
        ext x; simp only [mem_Icc, mem_union, mem_insert, mem_singleton]; omega
      have hdisj : Disjoint (Finset.Icc 1 (4 * k))
          {4 * k + 1, 4 * k + 2, 4 * k + 3, 4 * k + 4} := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [mem_Icc, mem_insert, mem_singleton] at hx1 hx2
        omega
      rw [hsplit, Finset.sum_union hdisj]
      have hne1 : 4 * k + 1 ≠ 4 * k + 2 ∧ 4 * k + 1 ≠ 4 * k + 3 ∧ 4 * k + 1 ≠ 4 * k + 4 := by omega
      have hne2 : 4 * k + 2 ≠ 4 * k + 3 ∧ 4 * k + 2 ≠ 4 * k + 4 := by omega
      have hne3 : 4 * k + 3 ≠ 4 * k + 4 := by omega
      simp only [hne1.1, hne1.2.1, hne1.2.2, hne2.1, hne2.2, hne3, or_self, not_false_eq_true,
        Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton]
      have hc1 : chi4Int (4 * k + 1) = 1 := by unfold chi4Int; omega
      have hc2 : chi4Int (4 * k + 2) = 0 := by unfold chi4Int; omega
      have hc3 : chi4Int (4 * k + 3) = -1 := by unfold chi4Int; omega
      have hc4 : chi4Int (4 * k + 4) = 0 := by unfold chi4Int; omega
      rw [hc1, hc2, hc3, hc4]
      ring
  exact hblocks (M + 1)

private lemma floor_sq_div_eq_nat_div (r : ℝ) {d : ℕ} (hd : 0 < d) :
    ⌊r ^ 2 / (d : ℝ)⌋ = ((⌊r ^ 2⌋₊ / d : ℕ) : ℤ) := by
  let M := ⌊r ^ 2⌋₊
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  rw [Int.floor_eq_iff]
  constructor
  · rw [le_div_iff₀ hd_pos]
    have h1 : ((M / d : ℕ) : ℝ) * (d : ℝ) ≤ (M : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self M d
    have h2 : (M : ℝ) ≤ r ^ 2 := Nat.floor_le (sq_nonneg r)
    exact_mod_cast h1.trans h2
  · rw [div_lt_iff₀ hd_pos]
    have h1 : r ^ 2 < (M : ℝ) + 1 := Nat.lt_floor_add_one (r ^ 2)
    have h2 : M + 1 ≤ (M / d + 1) * d := by
      have := Nat.lt_div_mul_add (a := M) (b := d) hd
      nlinarith
    have h2R : (M : ℝ) + 1 ≤ (((M / d : ℕ) : ℝ) + 1) * (d : ℝ) := by
      exact_mod_cast h2
    have : (((((M / d : ℕ) : ℤ) : ℝ) + 1) * (d : ℝ)) = (((M / d : ℕ) : ℝ) + 1) * (d : ℝ) := by
      push_cast; rfl
    linarith

theorem exact_form_floor (r : ℝ) (hr : 0 ≤ r) :
    N r = 1 + 4 * ∑' (i : ℕ), (⌊r ^ 2 / (4 * i + 1)⌋ - ⌊r ^ 2 / (4 * i + 3)⌋) := by
  let M := ⌊r ^ 2⌋₊
  have hN : (N r : ℤ) = 1 + 4 * RInt M := by
    have h1 := N_eq_one_add_sum_r2 hr
    have hcast : (N r : ℤ) = 1 + ∑ k ∈ Finset.Icc 1 M, (r2 k : ℤ) := by
      exact_mod_cast h1
    rw [hcast]
    have hsum : ∑ k ∈ Finset.Icc 1 M, (r2 k : ℤ) = 4 * ∑ k ∈ Finset.Icc 1 M, d1Int k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
      rw [r2_eq_four_mul_fQ1 hk1, Nat.cast_mul, fQ1_eq_d1Int hk1]
      rfl
    rw [hsum, sum_d1Int_eq_RInt]
  have hterm : ∀ i : ℕ,
      ⌊r ^ 2 / (4 * (i : ℝ) + 1)⌋ - ⌊r ^ 2 / (4 * (i : ℝ) + 3)⌋ =
        ((M / (4 * i + 1) : ℕ) : ℤ) - ((M / (4 * i + 3) : ℕ) : ℤ) := by
    intro i
    have h1 : ⌊r ^ 2 / (4 * (i : ℝ) + 1)⌋ = ((M / (4 * i + 1) : ℕ) : ℤ) := by
      have hc : (4 * (i : ℝ) + 1) = ((4 * i + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hc]
      exact floor_sq_div_eq_nat_div r (by omega)
    have h3 : ⌊r ^ 2 / (4 * (i : ℝ) + 3)⌋ = ((M / (4 * i + 3) : ℕ) : ℤ) := by
      have hc : (4 * (i : ℝ) + 3) = ((4 * i + 3 : ℕ) : ℝ) := by push_cast; ring
      rw [hc]
      exact floor_sq_div_eq_nat_div r (by omega)
    rw [h1, h3]
  have htsum : ∑' (i : ℕ), (⌊r ^ 2 / (4 * (i : ℝ) + 1)⌋ - ⌊r ^ 2 / (4 * (i : ℝ) + 3)⌋) =
      RInt M := by
    rw [tsum_eq_sum (s := Finset.range (M + 1))]
    · rw [RInt_eq_sum_pairs]
      exact Finset.sum_congr rfl fun i _ => hterm i
    · intro i hi
      rw [mem_range] at hi
      rw [hterm i, Nat.div_eq_of_lt (by omega : M < 4 * i + 1),
        Nat.div_eq_of_lt (by omega : M < 4 * i + 3)]
      simp
  rw [hN, htsum]

end OpenProofs.GaussCircleProblem
