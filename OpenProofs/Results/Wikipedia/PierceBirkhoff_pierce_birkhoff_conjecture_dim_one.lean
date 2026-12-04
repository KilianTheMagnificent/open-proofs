import FormalConjectures.Wikipedia.PierceBirkhoff

/-!
# `PierceBirkhoff.pierce_birkhoff_conjecture_dim_one`

Upstream: `PierceBirkhoff.pierce_birkhoff_conjecture_dim_one` (category research solved), `FormalConjectures/Wikipedia/PierceBirkhoff.lean` line 101.
Proof idea: Collect the real roots of all defining polynomials of every semi-algebraic piece `P i`
into a finite set `R : Finset ℝ`, ordered strictly via `r = R.orderEmbOfFin rfl : Fin m ↪o ℝ`.
This partitions `ℝ` into `m + 1` closed intervals `C k` (`k : Fin (m + 1)`) with nonempty convex
open interiors `U k` disjoint from `R`. By the intermediate value theorem (`intermediate_value_Icc`),
each `U k` is contained in a single piece `P i_k`; since `P i_k` is closed and `C k ⊆ closure (U k)`
(via convex combinations `(1 - t) * x + t * x₀`), `f` agrees with a single polynomial `h k` on each
`C k`, and adjacent polynomials agree at their shared breakpoint `r k`. Using the elementary bound
`|q(x)| ≤ M * (1 + (x - c) ^ 2) ^ d`, we construct for every pair `k, l : Fin (m + 1)` a separating
polynomial `p_{k, l}` satisfying `p_{k, l} ≥ h k` on `C k` and `p_{k, l} ≤ h l` on `C l` (for
`k = l`, `h k`; for `k + 1 = l`, factor `h l - h k = (X - a) * q` and take
`h k - M * (X - a) * (1 + (X - a)^2)^d`; for `k + 1 < l`, use the midpoint `c = (a + b) / 2` with
`M = B / ((b - a) / 2)`; for `l < k`, negate the `(-h l, -h k)` separator). Then
`f x = ⨆ k, ⨅ l, (p_{k, l}).eval x` over the nonempty finite type `Fin (m + 1)`.
-/

open scoped Polynomial
open PierceBirkhoff

namespace OpenProofs.PierceBirkhoff

/- ### Section 1: Polynomial growth bound and 1D separation -/

private lemma pb_poly_bound (q : Polynomial ℝ) (c : ℝ) :
    ∃ (d : ℕ) (M : ℝ), 0 ≤ M ∧ ∀ x : ℝ, |q.eval x| ≤ M * (1 + (x - c) ^ 2) ^ d := by
  let r : Polynomial ℝ := q.comp (Polynomial.X + Polynomial.C c)
  let d : ℕ := r.natDegree
  let M : ℝ := ∑ k ∈ Finset.range (d + 1), |r.coeff k|
  refine ⟨d, M, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun x => ?_⟩
  let t : ℝ := x - c
  have hq_eq : q.eval x = r.eval t := by
    dsimp only [r, t]
    rw [Polynomial.eval_comp]
    simp
  rw [hq_eq, Polynomial.eval_eq_sum_range]
  have h1t : 1 ≤ 1 + t ^ 2 := by nlinarith [sq_nonneg t]
  have habst : |t| ≤ 1 + t ^ 2 :=
    abs_le.mpr ⟨by nlinarith [sq_nonneg (t + 1)], by nlinarith [sq_nonneg (t - 1)]⟩
  calc |∑ k ∈ Finset.range (d + 1), r.coeff k * t ^ k|
      ≤ ∑ k ∈ Finset.range (d + 1), |r.coeff k * t ^ k| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k ∈ Finset.range (d + 1), |r.coeff k| * |t| ^ k := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [abs_mul, abs_pow]
    _ ≤ ∑ k ∈ Finset.range (d + 1), |r.coeff k| * (1 + t ^ 2) ^ d := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hpow : |t| ^ k ≤ (1 + t ^ 2) ^ d :=
          (pow_le_pow_left₀ (abs_nonneg t) habst k).trans (pow_le_pow_right₀ h1t hkd)
        exact mul_le_mul_of_nonneg_left hpow (abs_nonneg _)
    _ = M * (1 + t ^ 2) ^ d := (Finset.sum_mul _ _ _).symm

private lemma pb_sep_adj (h₁ h₂ : Polynomial ℝ) (a : ℝ) (heq : h₁.eval a = h₂.eval a) :
    ∃ p : Polynomial ℝ,
      (∀ x : ℝ, x ≤ a → h₁.eval x ≤ p.eval x) ∧
      (∀ x : ℝ, a ≤ x → p.eval x ≤ h₂.eval x) := by
  have hroot : (h₂ - h₁).IsRoot a := by
    simp [Polynomial.IsRoot, heq]
  obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
  obtain ⟨d, M, hM_nn, hM⟩ := pb_poly_bound q a
  let p : Polynomial ℝ :=
    h₁ - Polynomial.C M * (Polynomial.X - Polynomial.C a) *
      (1 + (Polynomial.X - Polynomial.C a) ^ 2) ^ d
  have hp_eval : ∀ x : ℝ,
      p.eval x = h₁.eval x - M * (x - a) * (1 + (x - a) ^ 2) ^ d := by
    intro x; simp [p]
  refine ⟨p, fun x hx => ?_, fun x hx => ?_⟩
  · have hdiff : p.eval x - h₁.eval x = M * (a - x) * (1 + (x - a) ^ 2) ^ d := by
      rw [hp_eval x]; ring
    have hax : 0 ≤ a - x := by linarith
    have hsq : 0 ≤ 1 + (x - a) ^ 2 := by nlinarith [sq_nonneg (x - a)]
    have hnn : 0 ≤ M * (a - x) * (1 + (x - a) ^ 2) ^ d := by positivity
    linarith
  · have hq_eval : h₂.eval x - h₁.eval x = (x - a) * q.eval x := by
      have h := congrArg (Polynomial.eval x) hq
      simpa using h
    have hexp : (x - a) * (q.eval x + M * (1 + (x - a) ^ 2) ^ d) =
        (x - a) * q.eval x + M * (x - a) * (1 + (x - a) ^ 2) ^ d := by ring
    have hdiff : h₂.eval x - p.eval x =
        (x - a) * (q.eval x + M * (1 + (x - a) ^ 2) ^ d) := by
      rw [hp_eval x]; linarith
    have hbound : -q.eval x ≤ M * (1 + (x - a) ^ 2) ^ d :=
      (neg_le_abs (q.eval x)).trans (hM x)
    have hnn : 0 ≤ (x - a) * (q.eval x + M * (1 + (x - a) ^ 2) ^ d) :=
      mul_nonneg (by linarith) (by linarith)
    linarith

private lemma pb_sep_strict (h₁ h₂ : Polynomial ℝ) (a b : ℝ) (hab : a < b) :
    ∃ p : Polynomial ℝ,
      (∀ x : ℝ, x ≤ a → h₁.eval x ≤ p.eval x) ∧
      (∀ x : ℝ, b ≤ x → p.eval x ≤ h₂.eval x) := by
  let c : ℝ := (a + b) / 2
  let δ : ℝ := (b - a) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  obtain ⟨d, B, hB_nn, hB⟩ := pb_poly_bound (h₁ - h₂) c
  let M : ℝ := B / δ
  have hM_nn : 0 ≤ M := div_nonneg hB_nn hδ.le
  let p : Polynomial ℝ :=
    h₁ - Polynomial.C M * (Polynomial.X - Polynomial.C c) *
      (1 + (Polynomial.X - Polynomial.C c) ^ 2) ^ d
  have hp_eval : ∀ x : ℝ,
      p.eval x = h₁.eval x - M * (x - c) * (1 + (x - c) ^ 2) ^ d := by
    intro x; simp [p]
  refine ⟨p, fun x hx => ?_, fun x hx => ?_⟩
  · have hdiff : p.eval x - h₁.eval x = M * (c - x) * (1 + (x - c) ^ 2) ^ d := by
      rw [hp_eval x]; ring
    have hcx : 0 ≤ c - x := by dsimp only [c]; linarith
    have hsq : 0 ≤ 1 + (x - c) ^ 2 := by nlinarith [sq_nonneg (x - c)]
    have hnn : 0 ≤ M * (c - x) * (1 + (x - c) ^ 2) ^ d := by positivity
    linarith
  · have hxc : δ ≤ x - c := by dsimp only [c, δ]; linarith
    have hsq : 0 ≤ (1 + (x - c) ^ 2) ^ d := by
      have : 0 ≤ 1 + (x - c) ^ 2 := by nlinarith [sq_nonneg (x - c)]
      positivity
    have hMmul : B ≤ M * (x - c) := by
      calc B = M * δ := (div_mul_cancel₀ B hδ.ne').symm
        _ ≤ M * (x - c) := mul_le_mul_of_nonneg_left hxc hM_nn
    have hdom : h₁.eval x - h₂.eval x ≤ M * (x - c) * (1 + (x - c) ^ 2) ^ d := by
      calc h₁.eval x - h₂.eval x
          = (h₁ - h₂).eval x := by simp
        _ ≤ |(h₁ - h₂).eval x| := le_abs_self _
        _ ≤ B * (1 + (x - c) ^ 2) ^ d := hB x
        _ ≤ M * (x - c) * (1 + (x - c) ^ 2) ^ d := mul_le_mul_of_nonneg_right hMmul hsq
    rw [hp_eval x]
    linarith

/- ### Section 2: Semi-algebraic constancy away from polynomial roots -/

private lemma pb_semiAlg_const_on_convex {S : Set ℝ} (hS : IsSemiAlgebraic₁ S) :
    ∃ R : Finset ℝ, ∀ (U : Set ℝ),
      (∀ u ∈ U, ∀ v ∈ U, ∀ z : ℝ, u ≤ z → z ≤ v → z ∈ U) →
      Disjoint U (R : Set ℝ) → (∃ x ∈ U, x ∈ S) → U ⊆ S := by
  obtain ⟨ι₀, ι₁, p₀, p₁, h0_fin, h1_fin, rfl⟩ := hS
  classical
  let : Fintype ι₀ := Fintype.ofFinite ι₀
  let : Fintype ι₁ := Fintype.ofFinite ι₁
  let R : Finset ℝ :=
    (Finset.univ.biUnion fun a : ι₀ => (p₀ a).roots.toFinset) ∪
    (Finset.univ.biUnion fun b : ι₁ => (p₁ b).roots.toFinset)
  refine ⟨R, fun U hU hdisj ⟨x, hxU, hxS⟩ y hyU => ?_⟩
  rcases hxS with hx0 | hx1
  · obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hx0
    have ha_eq : (p₀ a).eval x = 0 := ha
    have hp0 : p₀ a = 0 := by
      by_contra hne
      have hxR : x ∈ R := Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a,
          Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr ha_eq)⟩)
      exact Set.disjoint_left.mp hdisj hxU (Finset.mem_coe.mpr hxR)
    exact Or.inl (Set.mem_iUnion.mpr ⟨a, by change (p₀ a).eval y = 0; simp [hp0]⟩)
  · obtain ⟨b, hb⟩ := Set.mem_iUnion.mp hx1
    have hb_pos : 0 < (p₁ b).eval x := hb
    have hp1 : p₁ b ≠ 0 := by
      intro h; rw [h, Polynomial.eval_zero] at hb_pos; linarith
    have hno : ∀ z ∈ U, (p₁ b).eval z ≠ 0 := by
      intro z hzU hz0
      have hzR : z ∈ R := Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ b,
          Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp1).mpr hz0)⟩)
      exact Set.disjoint_left.mp hdisj hzU (Finset.mem_coe.mpr hzR)
    have hy_pos : 0 < (p₁ b).eval y := by
      by_contra hle
      push Not at hle
      by_cases hxy : y ≤ x
      · have h0 : (0 : ℝ) ∈ Set.Icc ((p₁ b).eval y) ((p₁ b).eval x) := ⟨hle, hb_pos.le⟩
        obtain ⟨z, hzIcc, hz0⟩ :=
          intermediate_value_Icc hxy (p₁ b).continuous.continuousOn h0
        exact hno z (hU y hyU x hxU z hzIcc.1 hzIcc.2) hz0
      · have hxy' : x ≤ y := le_of_not_ge hxy
        have h0 : (0 : ℝ) ∈ Set.Icc ((-(p₁ b)).eval x) ((-(p₁ b)).eval y) := by
          simp only [Set.mem_Icc, Polynomial.eval_neg]
          exact ⟨by linarith, by linarith⟩
        obtain ⟨z, hzIcc, hz0⟩ :=
          intermediate_value_Icc hxy' (-(p₁ b)).continuous.continuousOn h0
        simp only [Polynomial.eval_neg, neg_eq_zero] at hz0
        exact hno z (hU x hxU y hyU z hzIcc.1 hzIcc.2) hz0
    exact Or.inr (Set.mem_iUnion.mpr ⟨b, hy_pos⟩)

/- ### Section 3: Main theorem -/

theorem pierce_birkhoff_conjecture_dim_one (f : ℝ → ℝ)
    (hf : IsPiecewisePolynomial f) :
    ∃ (ι κ : Type) (g : ι → κ → Polynomial ℝ), Finite ι ∧ Finite κ ∧
      ∀ x, f x = ⨆ i, ⨅ j, Polynomial.eval x (g i j) := by
  obtain ⟨ι₀, P, g₀, hι₀_fin, hP_closed, hP_sa, hP_cover, hf_eq⟩ := hf
  classical
  let : Fintype ι₀ := Fintype.ofFinite ι₀
  choose Ri hRi using fun i : ι₀ => pb_semiAlg_const_on_convex (hP_sa i)
  let R : Finset ℝ := Finset.univ.biUnion Ri
  let m : ℕ := R.card
  let r : Fin m ↪o ℝ := R.orderEmbOfFin rfl
  let U : Fin (m + 1) → Set ℝ := fun k =>
    {x : ℝ | (∀ hk : 0 < k.val, r ⟨k.val - 1, by have := k.isLt; omega⟩ < x) ∧
             (∀ hk : k.val < m, x < r ⟨k.val, hk⟩)}
  let C : Fin (m + 1) → Set ℝ := fun k =>
    {x : ℝ | (∀ hk : 0 < k.val, r ⟨k.val - 1, by have := k.isLt; omega⟩ ≤ x) ∧
             (∀ hk : k.val < m, x ≤ r ⟨k.val, hk⟩)}
  have hU_ne : ∀ k : Fin (m + 1), ∃ x₀ : ℝ, x₀ ∈ U k := by
    intro k
    have hkl := k.isLt
    by_cases hk0 : 0 < k.val
    · by_cases hkm : k.val < m
      · refine ⟨(r ⟨k.val - 1, by omega⟩ + r ⟨k.val, hkm⟩) / 2, fun _ => ?_, fun _ => ?_⟩
        · have hlt : r ⟨k.val - 1, by omega⟩ < r ⟨k.val, hkm⟩ :=
            r.strictMono (show (⟨k.val - 1, by omega⟩ : Fin m) < ⟨k.val, hkm⟩ by
              change k.val - 1 < k.val; omega)
          linarith
        · have hlt : r ⟨k.val - 1, by omega⟩ < r ⟨k.val, hkm⟩ :=
            r.strictMono (show (⟨k.val - 1, by omega⟩ : Fin m) < ⟨k.val, hkm⟩ by
              change k.val - 1 < k.val; omega)
          linarith
      · exact ⟨r ⟨k.val - 1, by omega⟩ + 1, fun _ => by linarith, fun h => absurd h hkm⟩
    · by_cases hkm : k.val < m
      · exact ⟨r ⟨k.val, hkm⟩ - 1, fun h => absurd h hk0, fun _ => by linarith⟩
      · exact ⟨0, fun h => absurd h hk0, fun h => absurd h hkm⟩
  have hU_conv : ∀ k : Fin (m + 1),
      ∀ u ∈ U k, ∀ v ∈ U k, ∀ z : ℝ, u ≤ z → z ≤ v → z ∈ U k :=
    fun k _ hu _ hv _ huz hzv =>
      ⟨fun hk => lt_of_lt_of_le (hu.1 hk) huz, fun hk => lt_of_le_of_lt hzv (hv.2 hk)⟩
  have hU_disj : ∀ k : Fin (m + 1), Disjoint (U k) (R : Set ℝ) := by
    intro k
    rw [Set.disjoint_left]
    intro x hxU hxR
    rw [← Finset.range_orderEmbOfFin R rfl] at hxR
    obtain ⟨j, rfl⟩ := hxR
    have hkl := k.isLt
    have hjl := j.isLt
    by_cases hjk : j.val < k.val
    · have hle : r j ≤ r ⟨k.val - 1, by omega⟩ :=
        r.monotone (show j ≤ ⟨k.val - 1, by omega⟩ by change j.val ≤ k.val - 1; omega)
      linarith [hxU.1 (by omega)]
    · have hle : r ⟨k.val, by omega⟩ ≤ r j :=
        r.monotone (show (⟨k.val, by omega⟩ : Fin m) ≤ j by change k.val ≤ j.val; omega)
      linarith [hxU.2 (by omega)]
  have hC_sub_cl : ∀ k : Fin (m + 1), C k ⊆ closure (U k) := by
    intro k x hx
    obtain ⟨x₀, hx₀⟩ := hU_ne k
    rw [Metric.mem_closure_iff]
    intro ε hε
    let t : ℝ := min (1 / 2) (ε / (2 * (|x - x₀| + 1)))
    have hden : 0 < 2 * (|x - x₀| + 1) := by linarith [abs_nonneg (x - x₀)]
    have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hε hden)
    have ht_le1 : t ≤ 1 / 2 := min_le_left _ _
    have ht_le2 : t ≤ ε / (2 * (|x - x₀| + 1)) := min_le_right _ _
    let y : ℝ := (1 - t) * x + t * x₀
    refine ⟨y, ⟨fun hk => ?_, fun hk => ?_⟩, ?_⟩
    · have h1 := hx.1 hk; have h2 := hx₀.1 hk; dsimp only [y]; nlinarith
    · have h1 := hx.2 hk; have h2 := hx₀.2 hk; dsimp only [y]; nlinarith
    · rw [Real.dist_eq, show x - y = t * (x - x₀) by dsimp only [y]; ring,
        abs_mul, abs_of_pos ht_pos]
      calc t * |x - x₀|
          ≤ (ε / (2 * (|x - x₀| + 1))) * |x - x₀| :=
            mul_le_mul_of_nonneg_right ht_le2 (abs_nonneg _)
        _ < (ε / (2 * (|x - x₀| + 1))) * (2 * (|x - x₀| + 1)) :=
            mul_lt_mul_of_pos_left (by linarith [abs_nonneg (x - x₀)]) (div_pos hε hden)
        _ = ε := div_mul_cancel₀ ε hden.ne'
  have hpiece_ex : ∀ k : Fin (m + 1), ∃ p : Polynomial ℝ, ∀ x ∈ C k, f x = p.eval x := by
    intro k
    obtain ⟨x₀, hx₀⟩ := hU_ne k
    have hx₀_cov : x₀ ∈ ⋃ i : ι₀, P i := by rw [hP_cover]; trivial
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx₀_cov
    have hdisj_i : Disjoint (U k) (Ri i : Set ℝ) :=
      (hU_disj k).mono_right (Finset.coe_subset.mpr (Finset.subset_biUnion_of_mem Ri (Finset.mem_univ i)))
    have hU_sub : U k ⊆ P i := hRi i (U k) (hU_conv k) hdisj_i ⟨x₀, hx₀, hi⟩
    have hC_sub : C k ⊆ P i := (hC_sub_cl k).trans (closure_minimal hU_sub (hP_closed i))
    exact ⟨g₀ i, fun x hx => hf_eq i x (hC_sub hx)⟩
  choose h hh using hpiece_ex
  have hC_cover : ∀ x : ℝ, ∃ k : Fin (m + 1), x ∈ C k := by
    intro x
    let T : Finset (Fin m) := Finset.univ.filter (fun j => x ≤ r j)
    by_cases hT : T.Nonempty
    · let j₀ := T.min' hT
      have hj₀_lt := j₀.isLt
      refine ⟨⟨j₀.val, by omega⟩, fun hk => ?_, fun _ => ?_⟩
      · let j₁ : Fin m := ⟨j₀.val - 1, by omega⟩
        have hj₁_lt : j₁ < j₀ := by change 0 < j₀.val at hk; change j₀.val - 1 < j₀.val; omega
        have hj₁_not : j₁ ∉ T := fun hmem => not_le_of_gt hj₁_lt (Finset.min'_le T j₁ hmem)
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hj₁_not
        exact hj₁_not.le
      · have hj₀_mem : j₀ ∈ T := Finset.min'_mem T hT
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hj₀_mem
        exact hj₀_mem
    · refine ⟨⟨m, by omega⟩, fun hk => ?_, fun hk => by change m < m at hk; omega⟩
      let j₁ : Fin m := ⟨m - 1, by omega⟩
      have hj₁_not : j₁ ∉ T := fun hmem => hT ⟨j₁, hmem⟩
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hj₁_not
      exact hj₁_not.le
  have hagree : ∀ (k l : Fin (m + 1)) (_hadj : k.val + 1 = l.val),
      (h k).eval (r ⟨k.val, by have := l.isLt; omega⟩) =
      (h l).eval (r ⟨k.val, by have := l.isLt; omega⟩) := by
    intro k l hadj
    have hkm : k.val < m := by have := l.isLt; omega
    have hak : r ⟨k.val, hkm⟩ ∈ C k := by
      refine ⟨fun hk0 => ?_, fun _ => le_rfl⟩
      exact (r.strictMono (show (⟨k.val - 1, by have := k.isLt; omega⟩ : Fin m) < ⟨k.val, hkm⟩ by
        change k.val - 1 < k.val; omega)).le
    have hal : r ⟨k.val, hkm⟩ ∈ C l := by
      refine ⟨fun _ => ?_, fun hlm => ?_⟩
      · rw [show (⟨l.val - 1, by have := l.isLt; omega⟩ : Fin m) = ⟨k.val, hkm⟩ from
          Fin.ext (by change l.val - 1 = k.val; omega)]
      · exact (r.strictMono (show (⟨k.val, hkm⟩ : Fin m) < ⟨l.val, hlm⟩ by
          change k.val < l.val; omega)).le
    rw [← hh k _ hak, ← hh l _ hal]
  have hsep_lt : ∀ (k l : Fin (m + 1)) (p₁ p₂ : Polynomial ℝ) (_hkl : k.val < l.val),
      (k.val + 1 = l.val →
        p₁.eval (r ⟨k.val, by have := l.isLt; omega⟩) =
        p₂.eval (r ⟨k.val, by have := l.isLt; omega⟩)) →
      ∃ p : Polynomial ℝ,
        (∀ x ∈ C k, p₁.eval x ≤ p.eval x) ∧ (∀ x ∈ C l, p.eval x ≤ p₂.eval x) := by
    intro k l p₁ p₂ hkl hadj_eq
    have hkm : k.val < m := by have := l.isLt; omega
    have hl0 : 0 < l.val := by omega
    by_cases hadj : k.val + 1 = l.val
    · obtain ⟨p, hp1, hp2⟩ := pb_sep_adj p₁ p₂ (r ⟨k.val, hkm⟩) (hadj_eq hadj)
      refine ⟨p, fun x hx => hp1 x (hx.2 hkm), fun x hx => hp2 x ?_⟩
      have hxl := hx.1 hl0
      rwa [show (⟨l.val - 1, by have := l.isLt; omega⟩ : Fin m) = ⟨k.val, hkm⟩ from
        Fin.ext (by change l.val - 1 = k.val; omega)] at hxl
    · have hlt_idx : (⟨k.val, hkm⟩ : Fin m) < ⟨l.val - 1, by have := l.isLt; omega⟩ := by
        change k.val < l.val - 1; omega
      obtain ⟨p, hp1, hp2⟩ := pb_sep_strict p₁ p₂ _ _ (r.strictMono hlt_idx)
      exact ⟨p, fun x hx => hp1 x (hx.2 hkm), fun x hx => hp2 x (hx.1 hl0)⟩
  have hsep_ex : ∀ k l : Fin (m + 1), ∃ p : Polynomial ℝ,
      (∀ x ∈ C k, f x ≤ p.eval x) ∧ (∀ x ∈ C l, p.eval x ≤ f x) := by
    intro k l
    rcases lt_trichotomy k.val l.val with hkl | hkl | hlk
    · obtain ⟨p, hp1, hp2⟩ := hsep_lt k l (h k) (h l) hkl (hagree k l)
      exact ⟨p, fun x hx => by rw [hh k x hx]; exact hp1 x hx,
        fun x hx => by rw [hh l x hx]; exact hp2 x hx⟩
    · have heq : k = l := Fin.ext hkl
      subst heq
      exact ⟨h k, fun x hx => (hh k x hx).le, fun x hx => (hh k x hx).ge⟩
    · obtain ⟨q, hq1, hq2⟩ := hsep_lt l k (-h l) (-h k) hlk fun hadj => by
        simp only [Polynomial.eval_neg, hagree l k hadj]
      refine ⟨-q, fun x hx => ?_, fun x hx => ?_⟩
      · have h1 := hq2 x hx
        simp only [Polynomial.eval_neg] at h1 ⊢
        rw [hh k x hx]; linarith
      · have h1 := hq1 x hx
        simp only [Polynomial.eval_neg] at h1 ⊢
        rw [hh l x hx]; linarith
  choose p hp using hsep_ex
  refine ⟨Fin (m + 1), Fin (m + 1), p, inferInstance, inferInstance, fun x => ?_⟩
  obtain ⟨k, hx⟩ := hC_cover x
  apply le_antisymm
  · refine le_trans ?_ (le_ciSup (Set.finite_range _).bddAbove k)
    refine le_ciInf fun l => (hp k l).1 x hx
  · refine ciSup_le fun k' => ?_
    exact le_trans (ciInf_le (Set.finite_range _).bddBelow k) ((hp k' k).2 x hx)

end OpenProofs.PierceBirkhoff
