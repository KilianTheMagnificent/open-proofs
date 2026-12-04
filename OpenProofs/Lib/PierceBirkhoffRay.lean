import Mathlib

/-! Quadratic expansion on a ray and transfer of positivity between two rays. -/
namespace OpenProofs.Lib.PierceBirkhoff

open MvPolynomial Filter Topology

abbrev RayPoint (σ : Type*) := σ → ℝ
abbrev RayLinear (σ : Type*) := RayPoint σ →ₗ[ℝ] ℝ
abbrev RayBilinear (σ : Type*) := RayPoint σ →ₗ[ℝ] RayLinear σ

theorem rayExpansion {σ : Type*} (p : MvPolynomial σ ℝ) :
    ∃ (c : ℝ) (l q : MvPolynomial σ ℝ) (L : RayLinear σ) (B : RayBilinear σ),
      ∀ x : RayPoint σ, eval x l = L x ∧ eval x q = B x x ∧
        ∃ r : Polynomial ℝ, ∀ t : ℝ, eval (t • x) p =
          c + t * (L x + t * (B x x + t * r.eval t)) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨a, 0, 0, 0, 0, fun x => ⟨by simp, by simp, 0, fun t => by simp⟩⟩
  | add p q hp hq =>
    obtain ⟨c, lp, qp, L, B, h⟩ := hp
    obtain ⟨d, lq, qq, M, D, k⟩ := hq
    refine ⟨c+d, lp+lq, qp+qq, L+M, B+D, fun x => ?_⟩
    obtain ⟨hl, hq, r, hr⟩ := h x
    obtain ⟨hm, hd, s, hs⟩ := k x
    refine ⟨by simp [hl, hm], by simp [hq, hd], r+s, fun t => ?_⟩
    simp only [map_add, hr, hs, LinearMap.add_apply, Polynomial.eval_add]
    ring
  | mul_X p i hp =>
    obtain ⟨c, l, q, L, B, h⟩ := hp
    let e : RayLinear σ := LinearMap.proj i
    refine ⟨0, C c * X i, l * X i, c • e, L.smulRight e, fun x => ?_⟩
    obtain ⟨hl, _, r, hr⟩ := h x
    refine ⟨by simp [e], by simp [e, hl], Polynomial.C (x i) *
      (Polynomial.C (B x x) + Polynomial.X * r), fun t => ?_⟩
    simp [hr, e, Pi.smul_apply, smul_eq_mul]
    ring

def jetPositive (a b c : ℝ) : Prop := 0 < a ∨ a = 0 ∧ (0 < b ∨ b = 0 ∧ 0 < c)

theorem rayLimit {a : ℝ} {g : ℝ → ℝ} (hg : Continuous g) :
    Tendsto (fun t : ℝ => a + t * g t) (𝓝[>] 0) (𝓝 a) := by
  have hc : Continuous (fun t : ℝ => a + t * g t) := by fun_prop
  simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds

theorem jetPositive_of_lower_bound {a b c ε : ℝ} (hε : 0 < ε) (r : Polynomial ℝ)
    (h : ∃ᶠ t : ℝ in 𝓝[>] 0, t^2 * ε ≤ a + t * (b + t * (c + t * r.eval t))) :
    jetPositive a b c := by
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have f₀ := h.and_eventually ht
  have hc₀ : 0 ≤ a := ge_of_tendsto_of_frequently
    (rayLimit (a := a) (g := fun t => b+t*(c+t*r.eval t)) (by fun_prop))
    (f₀.mono fun t hh => (mul_nonneg (sq_nonneg t) hε.le).trans hh.1)
  rcases hc₀.eq_or_lt with ha | ha
  · refine Or.inr ⟨ha.symm, ?_⟩
    have f₁ : ∃ᶠ t : ℝ in 𝓝[>] 0, t*ε ≤ b+t*(c+t*r.eval t) :=
      f₀.mono fun t hh => (mul_le_mul_iff_right₀ hh.2).mp (by
        simpa [← ha, pow_two, mul_assoc] using hh.1)
    have hc₁ : 0 ≤ b := ge_of_tendsto_of_frequently
      (rayLimit (a := b) (g := fun t => c+t*r.eval t) (by fun_prop))
      ((f₁.and_eventually ht).mono fun t hh => (mul_nonneg hh.2.le hε.le).trans hh.1)
    rcases hc₁.eq_or_lt with hb | hb
    · refine Or.inr ⟨hb.symm, hε.trans_le ?_⟩
      apply ge_of_tendsto_of_frequently (rayLimit (a := c) r.continuous)
      exact (f₁.and_eventually ht).mono fun t hh =>
        (mul_le_mul_iff_right₀ hh.2).mp (by simpa [← hb] using hh.1)
    · exact Or.inl hb
  · exact Or.inl ha

theorem jetPositive_eventually {a b c : ℝ} (h : jetPositive a b c) (r : Polynomial ℝ) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < a+t*(b+t*(c+t*r.eval t)) := by
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  rcases h with ha | ⟨rfl, hb | ⟨rfl, hc⟩⟩
  · exact (rayLimit (g := fun t => b+t*(c+t*r.eval t)) (by fun_prop)).eventually
      (eventually_gt_nhds ha)
  · filter_upwards [ht, (rayLimit (g := fun t => c+t*r.eval t) (by fun_prop)).eventually
      (eventually_gt_nhds hb)] with t htp hh
    simpa using mul_pos htp hh
  · filter_upwards [ht, (rayLimit r.continuous).eventually (eventually_gt_nhds hc)] with t htp hh
    simpa using mul_pos htp (mul_pos htp hh)

theorem selectSeparation {ι κ : Type} [Finite ι] [Finite κ] [Nonempty ι] [Nonempty κ]
    (P N : ι → κ → ℝ) {a : ℝ} (hP : a ≤ ⨆ i, ⨅ j, P i j) (hN : (⨆ i, ⨅ j, N i j) ≤ 0) :
    ∃ i j, a ≤ P i j ∧ N i j ≤ 0 := by
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i => ⨅ j, P i j)
  obtain ⟨j, hj⟩ := exists_eq_ciInf_of_finite (f := N i)
  exact ⟨i, j, (hP.trans hi.ge).trans (ciInf_le (Set.finite_range _).bddBelow j),
    hj.le.trans ((le_ciSup (Set.finite_range _).bddAbove i).trans hN)⟩

theorem positiveRayObstruction {ι κ : Type} [Finite ι] [Finite κ] [Nonempty ι] [Nonempty κ]
    {ε : ℝ} (hε : 0 < ε) (P N : ℝ → ι → κ → ℝ)
    (hP : ∀ t > 0, t^2 * ε ≤ ⨆ i, ⨅ j, P t i j)
    (hN : ∀ t > 0, (⨆ i, ⨅ j, N t i j) ≤ 0)
    (jets : ∀ i j, ∃ (a b c d e : ℝ) (r s : Polynomial ℝ),
      (∀ t, P t i j = a+t*(b+t*(c+t*r.eval t))) ∧
      (∀ t, N t i j = a+t*(d+t*(e+t*s.eval t))) ∧
      (jetPositive a b c → jetPositive a d e)) : False := by
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have hf := (ht.mono fun t hp => selectSeparation _ _ (hP t hp) (hN t hp)).frequently
  simp only [frequently_exists] at hf
  obtain ⟨i, j, hij⟩ := hf
  obtain ⟨a, b, c, d, e, r, s, h₁, h₂, h⟩ := jets i j
  have pos := h (jetPositive_of_lower_bound hε r (hij.mono fun t ht => h₁ t ▸ ht.1))
  obtain ⟨t, ht₁, ht₂⟩ := (hij.and_eventually (jetPositive_eventually pos s)).exists
  exact (not_lt.mpr ht₁.2) ((h₂ t).symm ▸ ht₂)

end OpenProofs.Lib.PierceBirkhoff
