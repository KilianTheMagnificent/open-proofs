import FormalConjectures.ErdosProblems.«124»

/-!
# `Erdos124.erdos124.converse`

Upstream: `Erdos124.erdos124.converse` (category research solved), `FormalConjectures/ErdosProblems/124.lean` line 90.
Proof idea: Pomerance's Dirichlet pigeonhole argument. Assuming `α := ∑ d ∈ D, (d - 1)⁻¹ < 1`,
choose `δ = min 1 ((1 - α) / α) > 0` so `(1 + δ) * α ≤ 1`. Partitioning `[0, 1)^D` into `Q^|D|`
boxes for the points `(Int.fract (k * M_step / log d))_{d ∈ D}` yields `q = (i₂ - i₁) * M_step`
and integers `m_d ≥ 1` with `|q - m_d * log d| < M_log / Q` for all `d ∈ D`. Setting
`t = exp (q - M_log / Q)` and `n = ⌊t⌋ ≥ N₀`, every `d ∈ D` satisfies `n < d ^ m_d ≤ (1 + δ) * n`,
so every `a_d ∈ sumsOfDistinctPowers d 0` with `a_d ≤ n` satisfies `a_d < d ^ m_d / (d - 1)`.
Summing over nonempty `D` yields `n < (1 + δ) * α * n ≤ n`, contradiction.
-/

open Filter
open scoped Pointwise
open Erdos124

namespace OpenProofs.Erdos124

private lemma erdos124_geom_sum_lt {d : ℕ} (hd : 2 ≤ d) (m : ℕ) :
    (d - 1) * ∑ j ∈ Finset.range m, d ^ j < d ^ m := by
  have heq : ∀ r : ℕ, (d - 1) * ∑ j ∈ Finset.range r, d ^ j + 1 = d ^ r := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_range_succ, mul_add]
      have hid : (d - 1) * d ^ r + d ^ r = d ^ (r + 1) := by
        have h1 : (d - 1) + 1 = d := Nat.sub_add_cancel (by omega)
        calc (d - 1) * d ^ r + d ^ r = ((d - 1) + 1) * d ^ r := by ring
          _ = d * d ^ r := by rw [h1]
          _ = d ^ (r + 1) := (pow_succ' d r).symm
      omega
  have := heq m
  omega

private lemma erdos124_exp_le_one_add_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) :
    Real.exp x ≤ 1 + 2 * x := by
  have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  rw [Real.exp_neg] at h1
  have hmul : (1 - x) * Real.exp x ≤ 1 := by
    have := mul_le_mul_of_nonneg_right h1 (Real.exp_pos x).le
    rwa [inv_mul_cancel₀ (Real.exp_pos x).ne'] at this
  have h2 : 1 ≤ (1 - x) * (1 + 2 * x) := by nlinarith only [hx0, hx]
  exact le_of_mul_le_mul_left (hmul.trans h2) (by linarith)

theorem erdos124.converse {D : Finset ℕ} (hD₃ : ∀ d ∈ D, 3 ≤ d)
    (h : ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 0) : 1 ≤ ∑ d ∈ D, (d - 1 : ℚ)⁻¹ := by
  rw [Filter.eventually_atTop] at h
  obtain ⟨N₀, hN₀⟩ := h
  have hDne : D.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    have hn := hN₀ (max N₀ 1) (le_max_left _ _)
    rw [Finset.sum_empty, Set.mem_zero] at hn
    have : 1 ≤ max N₀ 1 := le_max_right _ _
    omega
  by_contra hlt
  push Not at hlt
  set α : ℝ := ∑ d ∈ D, ((d : ℝ) - 1)⁻¹
  have hα_lt : α < 1 := by
    have hcast : ((∑ d ∈ D, (d - 1 : ℚ)⁻¹ : ℚ) : ℝ) = α := by push_cast; rfl
    rw [← hcast]
    exact_mod_cast hlt
  have hα_pos : 0 < α := by
    obtain ⟨d₀, hd₀⟩ := hDne
    have hd₀3 : (3 : ℝ) ≤ (d₀ : ℝ) := by exact_mod_cast hD₃ d₀ hd₀
    have hpos : 0 < ((d₀ : ℝ) - 1)⁻¹ := inv_pos.mpr (by linarith)
    exact lt_of_lt_of_le hpos <|
      Finset.single_le_sum (f := fun d : ℕ => ((d : ℝ) - 1)⁻¹)
        (fun d hd => inv_nonneg.mpr (by
          have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hD₃ d hd
          linarith)) hd₀
  set δ : ℝ := min 1 ((1 - α) / α)
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos (by linarith) hα_pos)
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  have hδα : (1 + δ) * α ≤ 1 := by
    have h1 : δ * α ≤ 1 - α := (le_div_iff₀ hα_pos).mp (min_le_right _ _)
    linarith
  have hlog_pos : ∀ d ∈ D, 0 < Real.log (d : ℝ) := fun d hd =>
    Real.log_pos (by exact_mod_cast (show 1 < d by have := hD₃ d hd; omega))
  set M_log : ℝ := ∑ d ∈ D, Real.log (d : ℝ)
  have hlog_le_M : ∀ d ∈ D, Real.log (d : ℝ) ≤ M_log := fun d hd =>
    Finset.single_le_sum (f := fun d : ℕ => Real.log (d : ℝ))
      (fun x hx => (hlog_pos x hx).le) hd
  have hM_pos : 0 < M_log := by
    obtain ⟨d₀, hd₀⟩ := hDne
    exact lt_of_lt_of_le (hlog_pos d₀ hd₀) (hlog_le_M d₀ hd₀)
  let Q : ℕ := max (Nat.ceil (4 * M_log) + 1) (Nat.ceil (12 * M_log / δ) + 1)
  have hQ_pos : 0 < Q := lt_of_lt_of_le (Nat.succ_pos _) (le_max_left _ _)
  have hQ_rpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ_pos
  have h4M : 4 * M_log ≤ (Q : ℝ) := by
    have h1 : 4 * M_log ≤ (Nat.ceil (4 * M_log) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (4 * M_log) : ℝ) ≤ (Q : ℝ) := by
      exact_mod_cast le_trans (Nat.le_succ _) (le_max_left _ _)
    linarith
  have h12M : 12 * M_log / δ ≤ (Q : ℝ) := by
    have h1 : 12 * M_log / δ ≤ (Nat.ceil (12 * M_log / δ) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (12 * M_log / δ) : ℝ) ≤ (Q : ℝ) := by
      exact_mod_cast le_trans (Nat.le_succ _) (le_max_right _ _)
    linarith
  have hMQ_le_half : 2 * M_log / (Q : ℝ) ≤ 1 / 2 := by
    rw [div_le_iff₀ hQ_rpos]; linarith
  have hMQ_le_d6 : 2 * M_log / (Q : ℝ) ≤ δ / 6 := by
    rw [div_le_iff₀ hQ_rpos]
    have := (div_le_iff₀ hδ_pos).mp h12M
    linarith
  have hexp_MQ : Real.exp (2 * M_log / (Q : ℝ)) ≤ 1 + δ / 3 := by
    have h1 := erdos124_exp_le_one_add_two_mul (by positivity) hMQ_le_half
    linarith
  let N₁ : ℕ := max N₀ (Nat.ceil (3 / δ) + 1) + 2
  let M_step : ℕ := Nat.ceil (Real.log (N₁ : ℝ) + 2) + 1
  have hM_step_ge : Real.log (N₁ : ℝ) + 2 ≤ (M_step : ℝ) := by
    have h1 := Nat.le_ceil (Real.log (N₁ : ℝ) + 2)
    have h2 : (Nat.ceil (Real.log (N₁ : ℝ) + 2) : ℝ) ≤ (M_step : ℝ) := by
      exact_mod_cast Nat.le_succ _
    linarith
  let xf : ℕ → ℕ → ℝ := fun k d => ((k * M_step : ℕ) : ℝ) / Real.log (d : ℝ)
  let box : Fin (Q ^ D.card + 1) → ({ d : ℕ // d ∈ D } → Fin Q) := fun k d =>
    ⟨Nat.floor ((Q : ℝ) * Int.fract (xf k.val d.val)), by
      rw [Nat.floor_lt (mul_nonneg hQ_rpos.le (Int.fract_nonneg _))]
      have := Int.fract_lt_one (xf k.val d.val)
      nlinarith only [this, hQ_rpos]⟩
  have hcard_lt : Fintype.card ({ d : ℕ // d ∈ D } → Fin Q) < Fintype.card (Fin (Q ^ D.card + 1)) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_coe]
    exact Nat.lt_succ_self _
  obtain ⟨k₁, k₂, hne, hbox⟩ := Fintype.exists_ne_map_eq_of_card_lt box hcard_lt
  have hpair : ∃ i₁ i₂ : ℕ, i₁ < i₂ ∧ ∀ d ∈ D,
      Nat.floor ((Q : ℝ) * Int.fract (xf i₁ d)) = Nat.floor ((Q : ℝ) * Int.fract (xf i₂ d)) := by
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt12 | hlt21
    · refine ⟨k₁.val, k₂.val, hlt12, fun d hd => ?_⟩
      exact congrArg (fun f => (f ⟨d, hd⟩).val) hbox
    · refine ⟨k₂.val, k₁.val, hlt21, fun d hd => ?_⟩
      exact (congrArg (fun f => (f ⟨d, hd⟩).val) hbox).symm
  obtain ⟨i₁, i₂, hi12, hfl_eq⟩ := hpair
  let q : ℕ := (i₂ - i₁) * M_step
  have hq_ge : (M_step : ℝ) ≤ (q : ℝ) := by
    have : M_step ≤ q := by
      dsimp only [q]
      have : 1 ≤ i₂ - i₁ := by omega
      nlinarith only [this]
    exact_mod_cast this
  let t : ℝ := Real.exp ((q : ℝ) - M_log / (Q : ℝ))
  have ht_pos : 0 < t := Real.exp_pos _
  have ht_gt_N₁ : (N₁ : ℝ) < t := by
    have hN₁_pos : (0 : ℝ) < (N₁ : ℝ) := Nat.cast_pos.mpr (by omega)
    calc (N₁ : ℝ) = Real.exp (Real.log (N₁ : ℝ)) := (Real.exp_log hN₁_pos).symm
      _ < Real.exp ((q : ℝ) - M_log / (Q : ℝ)) := by
          apply Real.exp_lt_exp.mpr
          have hMQ1 : M_log / (Q : ℝ) ≤ 1 := by rw [div_le_iff₀ hQ_rpos]; linarith
          linarith
  let n : ℕ := Nat.floor t
  have hN₁_le_n : N₁ ≤ n := Nat.le_floor ht_gt_N₁.le
  have hn_ge_N₀ : N₀ ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h3d_le_n : 3 / δ ≤ (n : ℝ) := by
    have h1 := Nat.le_ceil (3 / δ)
    have h2 : (Nat.ceil (3 / δ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (show Nat.ceil (3 / δ) ≤ n by omega)
    linarith
  have hex_m : ∀ d ∈ D, ∃ m : ℕ, n < d ^ m ∧ ((d : ℝ) ^ m) ≤ (1 + δ) * (n : ℝ) := by
    intro d hd
    have hld := hlog_pos d hd
    have hfl := hfl_eq d hd
    set b := Nat.floor ((Q : ℝ) * Int.fract (xf i₁ d))
    have hb1_lo : (b : ℝ) ≤ (Q : ℝ) * Int.fract (xf i₁ d) :=
      Nat.floor_le (mul_nonneg hQ_rpos.le (Int.fract_nonneg _))
    have hb1_hi : (Q : ℝ) * Int.fract (xf i₁ d) < (b : ℝ) + 1 := Nat.lt_floor_add_one _
    have hb2_lo : (b : ℝ) ≤ (Q : ℝ) * Int.fract (xf i₂ d) := by
      rw [hfl]; exact Nat.floor_le (mul_nonneg hQ_rpos.le (Int.fract_nonneg _))
    have hb2_hi : (Q : ℝ) * Int.fract (xf i₂ d) < (b : ℝ) + 1 := by
      rw [hfl]; exact Nat.lt_floor_add_one _
    have hdiff_fract_lo : -(1 : ℝ) / (Q : ℝ) < Int.fract (xf i₂ d) - Int.fract (xf i₁ d) := by
      rw [div_lt_iff₀ hQ_rpos]; linarith
    have hdiff_fract_hi : Int.fract (xf i₂ d) - Int.fract (xf i₁ d) < 1 / (Q : ℝ) := by
      rw [lt_div_iff₀ hQ_rpos]; linarith
    have hxdiff : xf i₂ d - xf i₁ d = (q : ℝ) / Real.log (d : ℝ) := by
      dsimp only [xf, q]
      rw [← sub_div]
      congr 1
      have hnat : i₁ * M_step + (i₂ - i₁) * M_step = i₂ * M_step := by
        rw [← add_mul, Nat.add_sub_of_le hi12.le]
      have hreal : ((i₁ * M_step : ℕ) : ℝ) + (((i₂ - i₁) * M_step : ℕ) : ℝ) =
          ((i₂ * M_step : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    let c_int : ℤ := ⌊xf i₂ d⌋ - ⌊xf i₁ d⌋
    have hfrac_eq : (q : ℝ) / Real.log (d : ℝ) - (c_int : ℝ) =
        Int.fract (xf i₂ d) - Int.fract (xf i₁ d) := by
      dsimp only [c_int]
      rw [Int.cast_sub, ← hxdiff]
      simp only [Int.fract]
      ring
    have hmul_lo : (q : ℝ) - M_log / (Q : ℝ) < (c_int : ℝ) * Real.log (d : ℝ) := by
      have h1 : (q : ℝ) / Real.log (d : ℝ) - (c_int : ℝ) < 1 / (Q : ℝ) := by linarith
      have h2 := mul_lt_mul_of_pos_right h1 hld
      rw [sub_mul, div_mul_cancel₀ _ hld.ne', one_div_mul_eq_div] at h2
      have h3 : Real.log (d : ℝ) / (Q : ℝ) ≤ M_log / (Q : ℝ) :=
        div_le_div_of_nonneg_right (hlog_le_M d hd) hQ_rpos.le
      linarith
    have hmul_hi : (c_int : ℝ) * Real.log (d : ℝ) < (q : ℝ) + M_log / (Q : ℝ) := by
      have h1 : -(1 : ℝ) / (Q : ℝ) < (q : ℝ) / Real.log (d : ℝ) - (c_int : ℝ) := by linarith
      have h2 := mul_lt_mul_of_pos_right h1 hld
      rw [sub_mul, div_mul_cancel₀ _ hld.ne', neg_div, neg_mul, one_div_mul_eq_div] at h2
      have h3 : Real.log (d : ℝ) / (Q : ℝ) ≤ M_log / (Q : ℝ) :=
        div_le_div_of_nonneg_right (hlog_le_M d hd) hQ_rpos.le
      linarith
    have hq_sub_pos : 0 < (q : ℝ) - M_log / (Q : ℝ) := by
      have hN₁_gt1 : (1 : ℝ) < (N₁ : ℝ) := by exact_mod_cast (show 1 < N₁ by omega)
      have := Real.log_pos hN₁_gt1
      have hMQ1 : M_log / (Q : ℝ) ≤ 1 := by rw [div_le_iff₀ hQ_rpos]; linarith
      linarith
    have hc_pos : 0 < c_int := by
      by_contra hle
      push Not at hle
      have hcr : (c_int : ℝ) ≤ 0 := by exact_mod_cast hle
      nlinarith only [hcr, hld, hmul_lo, hq_sub_pos]
    let m : ℕ := c_int.toNat
    have hm_cast : (m : ℝ) = (c_int : ℝ) := by
      have : (m : ℤ) = c_int := Int.toNat_of_nonneg hc_pos.le
      exact_mod_cast this
    have hexp_dm : Real.exp ((m : ℝ) * Real.log (d : ℝ)) = (d : ℝ) ^ m := by
      rw [← Real.log_pow, Real.exp_log (pow_pos (Nat.cast_pos.mpr (by have := hD₃ d hd; omega)) m)]
    have ht_lt_dm : t < (d : ℝ) ^ m := by
      rw [← hexp_dm, hm_cast]
      exact Real.exp_lt_exp.mpr hmul_lo
    have hdm_lt : (d : ℝ) ^ m < Real.exp (2 * M_log / (Q : ℝ)) * t := by
      rw [← hexp_dm, hm_cast]
      dsimp only [t]
      rw [← Real.exp_add]
      apply Real.exp_lt_exp.mpr
      rw [mul_div_assoc]
      linarith
    have hn_le_t : (n : ℝ) ≤ t := Nat.floor_le ht_pos.le
    have ht_lt_n1 : t < (n : ℝ) + 1 := Nat.lt_floor_add_one t
    refine ⟨m, by exact_mod_cast lt_of_le_of_lt hn_le_t ht_lt_dm, ?_⟩
    have hn1_le : (n : ℝ) + 1 ≤ (1 + δ / 3) * (n : ℝ) := by
      have := (div_le_iff₀ hδ_pos).mp h3d_le_n
      linarith
    have hsq_d : (1 + δ / 3) * (1 + δ / 3) ≤ 1 + δ := by nlinarith only [hδ_pos, hδ_le1]
    calc (d : ℝ) ^ m ≤ Real.exp (2 * M_log / (Q : ℝ)) * t := hdm_lt.le
      _ ≤ (1 + δ / 3) * ((n : ℝ) + 1) :=
          mul_le_mul hexp_MQ ht_lt_n1.le ht_pos.le (by linarith)
      _ ≤ (1 + δ / 3) * ((1 + δ / 3) * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hn1_le (by linarith)
      _ = ((1 + δ / 3) * (1 + δ / 3)) * (n : ℝ) := by ring
      _ ≤ (1 + δ) * (n : ℝ) := mul_le_mul_of_nonneg_right hsq_d hn_pos.le
  obtain ⟨g, hg, hgs⟩ := (Set.mem_finsetSum D _ n).mp (hN₀ n hn_ge_N₀)
  have hg_lt : ∀ d ∈ D, (g d : ℝ) < (1 + δ) * (n : ℝ) * ((d : ℝ) - 1)⁻¹ := by
    intro d hd
    have hd3 := hD₃ d hd
    obtain ⟨m, hnm, hdm⟩ := hex_m d hd
    obtain ⟨s, _, hs_eq⟩ := hg hd
    have hgd_le_n : g d ≤ n := by
      rw [← hgs]
      exact Finset.single_le_sum (f := g) (fun _ _ => Nat.zero_le _) hd
    have hs_sub : s ⊆ Finset.range m := by
      intro j hj
      rw [Finset.mem_range]
      by_contra hge
      push Not at hge
      have h1 : d ^ m ≤ d ^ j := Nat.pow_le_pow_right (by omega) hge
      have h2 : d ^ j ≤ g d := by
        rw [← hs_eq]
        exact Finset.single_le_sum (f := fun i => d ^ i) (fun _ _ => Nat.zero_le _) hj
      omega
    have hgd_sum : g d ≤ ∑ j ∈ Finset.range m, d ^ j := by
      rw [← hs_eq]
      exact Finset.sum_le_sum_of_subset hs_sub
    have hnat_lt : (d - 1) * g d < d ^ m :=
      lt_of_le_of_lt (Nat.mul_le_mul_left (d - 1) hgd_sum) (erdos124_geom_sum_lt (by omega) m)
    have hreal_lt : ((d : ℝ) - 1) * (g d : ℝ) < (d : ℝ) ^ m := by
      have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
      rw [← hcast]
      exact_mod_cast hnat_lt
    have hdpos : (0 : ℝ) < (d : ℝ) - 1 := by
      have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
      linarith
    calc (g d : ℝ) < (d : ℝ) ^ m * ((d : ℝ) - 1)⁻¹ := by
          rw [← div_eq_mul_inv, lt_div_iff₀' hdpos]; exact hreal_lt
      _ ≤ (1 + δ) * (n : ℝ) * ((d : ℝ) - 1)⁻¹ :=
          mul_le_mul_of_nonneg_right hdm (inv_nonneg.mpr hdpos.le)
  have hcontra : (n : ℝ) < (n : ℝ) := calc
    (n : ℝ) = ∑ d ∈ D, (g d : ℝ) := by exact_mod_cast hgs.symm
    _ < ∑ d ∈ D, (1 + δ) * (n : ℝ) * ((d : ℝ) - 1)⁻¹ :=
        Finset.sum_lt_sum_of_nonempty hDne hg_lt
    _ = ((1 + δ) * α) * (n : ℝ) := by
        rw [← Finset.mul_sum]; dsimp only [α]; ring
    _ ≤ 1 * (n : ℝ) := mul_le_mul_of_nonneg_right hδα hn_pos.le
    _ = (n : ℝ) := one_mul _
  exact lt_irrefl _ hcontra

end OpenProofs.Erdos124
