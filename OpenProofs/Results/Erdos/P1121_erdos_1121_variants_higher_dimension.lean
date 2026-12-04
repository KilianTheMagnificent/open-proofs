import FormalConjectures.ErdosProblems.«1121»

/-!
# `Erdos1121.erdos_1121.variants.higher_dimension`

Upstream: `Erdos1121.erdos_1121.variants.higher_dimension` (category research solved), `FormalConjectures/ErdosProblems/1121.lean` line 63.
Proof idea: Goodman and Goodman (1945). Handle `n = 0` trivially; for `n ≥ 1`, take the
radius-weighted center of mass `z = (∑ rᵢ)⁻¹ • ∑ rᵢ cᵢ`. For any point `p` in some ball with
`p ≠ z`, project along the unit vector `v = ‖p - z‖⁻¹ • (p - z)` and reflect coordinates about
the maximum projected ball endpoint `M = maxᵢ (⟨v, cᵢ⟩ + rᵢ)`. The non-separability hypothesis
implies the projected intervals `[lᵢ, lᵢ + 2 rᵢ]` have no gap separating centers. Sorting by
left endpoints `lᵢ` and inducting yields `l'ₖ ≤ 2 ∑_{j < k} r'ⱼ`, whence
`∑ rᵢ (lᵢ + rᵢ) ≤ (∑ rᵢ)²` by the quadratic sum identity, giving `‖p - z‖ ≤ M - ⟨v, z⟩ ≤ ∑ rᵢ`.
-/

open scoped EuclideanGeometry
open Erdos1121

namespace OpenProofs.Erdos1121

private lemma p1121_hd_quad_sum_identity {n : ℕ} (f : Fin n → ℝ) :
    ∑ k : Fin n,
      f k * (2 * (∑ j ∈ Finset.univ.filter (fun j : Fin n => j.1 < k.1), f j) + f k) =
    (∑ k : Fin n, f k) ^ 2 := by
  let A : ℝ := ∑ k : Fin n, ∑ j : Fin n, if j.1 < k.1 then f k * f j else 0
  let B : ℝ := ∑ k : Fin n, ∑ j : Fin n, if j = k then f k * f j else 0
  let C : ℝ := ∑ k : Fin n, ∑ j : Fin n, if k.1 < j.1 then f k * f j else 0
  have hsq : (∑ k : Fin n, f k) ^ 2 = A + B + C := by
    rw [sq, Finset.sum_mul]
    have h1 : (∑ k : Fin n, f k * ∑ j : Fin n, f j) = ∑ k : Fin n, ∑ j : Fin n, f k * f j :=
      Finset.sum_congr rfl fun k _ => Finset.mul_sum Finset.univ (fun j => f j) (f k)
    rw [h1]
    have hsplit : ∀ k j : Fin n,
        f k * f j =
          (if j.1 < k.1 then f k * f j else 0) +
          (if j = k then f k * f j else 0) +
          (if k.1 < j.1 then f k * f j else 0) := by
      intro k j
      rcases lt_trichotomy j.1 k.1 with h | h | h
      · have hne : j ≠ k := fun heq => ne_of_lt h (congrArg Fin.val heq)
        have hgt : ¬ k.1 < j.1 := not_lt.mpr (le_of_lt h)
        simp [h, hne, hgt]
      · have heq : j = k := Fin.ext h
        simp [heq]
      · have hne : j ≠ k := fun heq => ne_of_gt h (congrArg Fin.val heq)
        have hlt : ¬ j.1 < k.1 := not_lt.mpr (le_of_lt h)
        simp [h, hne, hlt]
    calc
      (∑ k : Fin n, ∑ j : Fin n, f k * f j)
          = ∑ k : Fin n, ∑ j : Fin n,
              ((if j.1 < k.1 then f k * f j else 0) +
               (if j = k then f k * f j else 0) +
               (if k.1 < j.1 then f k * f j else 0)) := by
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => hsplit k j
      _ = A + B + C := by
            simp only [A, B, C, Finset.sum_add_distrib]
  have hCA : C = A := by
    dsimp only [C, A]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> ring
  have hB : B = ∑ k : Fin n, f k * f k := by
    dsimp only [B]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp
  have hA : A = ∑ k : Fin n,
      f k * ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.1 < k.1), f j := by
    dsimp only [A]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum, Finset.sum_filter]
  have hLHS :
      (∑ k : Fin n,
        f k * (2 * (∑ j ∈ Finset.univ.filter (fun j : Fin n => j.1 < k.1), f j) + f k)) =
      2 * A + B := by
    calc
      (∑ k : Fin n,
          f k * (2 * (∑ j ∈ Finset.univ.filter (fun j : Fin n => j.1 < k.1), f j) + f k))
          = ∑ k : Fin n,
              (2 * (f k * ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.1 < k.1), f j) +
                f k * f k) := by
            refine Finset.sum_congr rfl fun k _ => by ring
      _ = 2 * (∑ k : Fin n,
              f k * ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.1 < k.1), f j) +
            ∑ k : Fin n, f k * f k := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = 2 * A + B := by rw [hA, hB]
  linarith

private lemma p1121_hd_one_dim_bound {n : ℕ} (hn : 0 < n) (l r : Fin n → ℝ)
    (hr : ∀ i, 0 < r i) (hl0 : ∀ i, 0 ≤ l i) (hmin : ∃ i₀ : Fin n, l i₀ = 0)
    (hgap : ∀ t : ℝ, (∀ i : Fin n, t ∉ Set.Icc (l i) (l i + 2 * r i)) →
      (∀ i : Fin n, l i + r i < t) ∨ (∀ i : Fin n, t < l i + r i)) :
    ∑ i : Fin n, r i * (l i + r i) ≤ (∑ i : Fin n, r i) ^ 2 := by
  let σ : Equiv.Perm (Fin n) := Tuple.sort l
  let l' : Fin n → ℝ := l ∘ σ
  let r' : Fin n → ℝ := r ∘ σ
  have hl'_mono : Monotone l' := Tuple.monotone_sort l
  have hr' : ∀ k, 0 < r' k := fun k => hr (σ k)
  have hl'0 : ∀ k, 0 ≤ l' k := fun k => hl0 (σ k)
  have hl'zero : l' ⟨0, hn⟩ = 0 := by
    obtain ⟨i₀, hi₀⟩ := hmin
    have hle : l' ⟨0, hn⟩ ≤ l' (σ.symm i₀) := hl'_mono (Nat.zero_le (σ.symm i₀).1)
    have heq : l' (σ.symm i₀) = 0 := by simp [l', hi₀]
    linarith [hl'0 ⟨0, hn⟩]
  have hgap' : ∀ t : ℝ, (∀ k : Fin n, t ∉ Set.Icc (l' k) (l' k + 2 * r' k)) →
      (∀ k : Fin n, l' k + r' k < t) ∨ (∀ k : Fin n, t < l' k + r' k) := by
    intro t ht
    have ht0 : ∀ i : Fin n, t ∉ Set.Icc (l i) (l i + 2 * r i) := by
      intro i
      simpa [l', r'] using ht (σ.symm i)
    rcases hgap t ht0 with h1 | h2
    · exact Or.inl fun k => h1 (σ k)
    · exact Or.inr fun k => h2 (σ k)
  have hbound : ∀ m : ℕ, (hm : m < n) →
      l' ⟨m, hm⟩ ≤ 2 * ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.1 < m), r' j := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hm
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · have hfilt : Finset.univ.filter (fun j : Fin n => j.1 < 0) = ∅ := by
          ext j
          simp
        rw [hfilt, Finset.sum_empty, mul_zero]
        exact le_of_eq hl'zero
      · let S : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => j.1 < m)
        have h0S : (⟨0, hn⟩ : Fin n) ∈ S := by
          simp [S, hm_pos]
        have hS_ne : S.Nonempty := ⟨⟨0, hn⟩, h0S⟩
        let U : ℝ := S.sup' hS_ne (fun j => l' j + 2 * r' j)
        have hleU : l' ⟨m, hm⟩ ≤ U := by
          by_contra hlt
          replace hlt : U < l' ⟨m, hm⟩ := lt_of_not_ge hlt
          let t : ℝ := (U + l' ⟨m, hm⟩) / 2
          have hUt : U < t := by dsimp only [t]; linarith
          have htm : t < l' ⟨m, hm⟩ := by dsimp only [t]; linarith
          have ht_out : ∀ k : Fin n, t ∉ Set.Icc (l' k) (l' k + 2 * r' k) := by
            intro k hkmem
            by_cases hkm : k.1 < m
            · have hkS : k ∈ S := by simp [S, hkm]
              have hkU : l' k + 2 * r' k ≤ U := Finset.le_sup' (fun j => l' j + 2 * r' j) hkS
              linarith [hkmem.2]
            · have hmk : (⟨m, hm⟩ : Fin n) ≤ k := Nat.le_of_not_lt hkm
              have hlmk : l' ⟨m, hm⟩ ≤ l' k := hl'_mono hmk
              linarith [hkmem.1]
          rcases hgap' t ht_out with hleft | hright
          · have h1 := hleft ⟨m, hm⟩
            linarith [hr' ⟨m, hm⟩]
          · have h2 := hright ⟨0, hn⟩
            have h0U : l' ⟨0, hn⟩ + 2 * r' ⟨0, hn⟩ ≤ U :=
              Finset.le_sup' (fun j => l' j + 2 * r' j) h0S
            linarith [hr' ⟨0, hn⟩]
        obtain ⟨j₀, hj₀S, hj₀U⟩ := Finset.exists_mem_eq_sup' hS_ne (fun j => l' j + 2 * r' j)
        have hj₀_lt : j₀.1 < m := (Finset.mem_filter.mp hj₀S).2
        have hih := ih j₀.1 hj₀_lt j₀.2
        have hj₀_eta : (⟨j₀.1, j₀.2⟩ : Fin n) = j₀ := Fin.eta j₀ j₀.2
        rw [hj₀_eta] at hih
        let S₀ : Finset (Fin n) := Finset.univ.filter (fun s : Fin n => s.1 < j₀.1)
        have hj₀_not_mem : j₀ ∉ S₀ := by simp [S₀]
        have hsub : insert j₀ S₀ ⊆ S := by
          intro s hs
          rcases Finset.mem_insert.mp hs with rfl | hs₀
          · exact hj₀S
          · have hs_lt : s.1 < j₀.1 := (Finset.mem_filter.mp hs₀).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ s, lt_trans hs_lt hj₀_lt⟩
        have hsum_le : ∑ s ∈ insert j₀ S₀, r' s ≤ ∑ s ∈ S, r' s :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun s _ _ => le_of_lt (hr' s)
        rw [Finset.sum_insert hj₀_not_mem] at hsum_le
        linarith
  have hsum_eq : ∑ i : Fin n, r i * (l i + r i) = ∑ k : Fin n, r' k * (l' k + r' k) :=
    (Equiv.sum_comp σ (fun i => r i * (l i + r i))).symm
  have hr_sum_eq : ∑ k : Fin n, r' k = ∑ i : Fin n, r i :=
    Equiv.sum_comp σ r
  calc
    ∑ i : Fin n, r i * (l i + r i)
        = ∑ k : Fin n, r' k * (l' k + r' k) := hsum_eq
    _ ≤ ∑ k : Fin n,
          r' k * (2 * (∑ j ∈ Finset.univ.filter (fun j : Fin n => j.1 < k.1), r' j) + r' k) := by
          refine Finset.sum_le_sum fun k _ => ?_
          have hk := hbound k.1 k.2
          rw [Fin.eta] at hk
          exact mul_le_mul_of_nonneg_left (by linarith) (le_of_lt (hr' k))
    _ = (∑ k : Fin n, r' k) ^ 2 := p1121_hd_quad_sum_identity r'
    _ = (∑ i : Fin n, r i) ^ 2 := by rw [hr_sum_eq]

theorem erdos_1121.variants.higher_dimension {d n : ℕ} (c : Fin n → EuclideanSpace ℝ (Fin d))
    (r : Fin n → ℝ) (hr : ∀ i, 0 < r i)
    (hsep : ∀ (v : EuclideanSpace ℝ (Fin d)) (t : ℝ), v ≠ 0 →
      (∀ i, ∀ p ∈ Metric.closedBall (c i) (r i), inner ℝ v p ≠ t) →
      (∀ i, inner ℝ v (c i) < t) ∨ (∀ i, t < inner ℝ v (c i))) :
    ∃ z : EuclideanSpace ℝ (Fin d),
      (⋃ i, Metric.closedBall (c i) (r i)) ⊆ Metric.closedBall z (∑ i, r i) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, by simp⟩
  · have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    let R : ℝ := ∑ i : Fin n, r i
    have hR : 0 < R := Finset.sum_pos (fun i _ => hr i) hne
    let z : EuclideanSpace ℝ (Fin d) := R⁻¹ • ∑ i : Fin n, r i • c i
    refine ⟨z, ?_⟩
    intro p hp
    rw [Metric.mem_closedBall, dist_eq_norm]
    by_cases hpz : p = z
    · subst hpz
      simpa using le_of_lt hR
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hp
      have hdist_j : ‖p - c j‖ ≤ r j := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hj
      have hnorm_pos : 0 < ‖p - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hpz)
      let v : EuclideanSpace ℝ (Fin d) := ‖p - z‖⁻¹ • (p - z)
      have hv_norm : ‖v‖ = 1 := by
        dsimp only [v]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm_pos),
          inv_mul_cancel₀ (ne_of_gt hnorm_pos)]
      have hv_ne : v ≠ 0 := by
        intro hv0
        rw [hv0, norm_zero] at hv_norm
        norm_num at hv_norm
      have hv_inner : inner ℝ v (p - z) = ‖p - z‖ := by
        dsimp only [v]
        rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
        field_simp [ne_of_gt hnorm_pos]
      let a : Fin n → ℝ := fun i => inner ℝ v (c i) - r i
      let b : Fin n → ℝ := fun i => inner ℝ v (c i) + r i
      let M : ℝ := Finset.univ.sup' hne b
      have hball_proj : ∀ (i : Fin n) (q : EuclideanSpace ℝ (Fin d)),
          q ∈ Metric.closedBall (c i) (r i) → inner ℝ v q ∈ Set.Icc (a i) (b i) := by
        intro i q hq
        have hqnorm : ‖q - c i‖ ≤ r i := by
          simpa [Metric.mem_closedBall, dist_eq_norm] using hq
        have habs : |inner ℝ v (q - c i)| ≤ r i := by
          calc
            |inner ℝ v (q - c i)| ≤ ‖v‖ * ‖q - c i‖ := abs_real_inner_le_norm v (q - c i)
            _ = ‖q - c i‖ := by rw [hv_norm, one_mul]
            _ ≤ r i := hqnorm
        rw [inner_sub_right, abs_le] at habs
        exact ⟨by dsimp only [a]; linarith, by dsimp only [b]; linarith⟩
      have hp_le_M : inner ℝ v p ≤ M := by
        have hp_le_bj : inner ℝ v p ≤ b j := (hball_proj j p hj).2
        have hbj_le_M : b j ≤ M := Finset.le_sup' b (Finset.mem_univ j)
        exact le_trans hp_le_bj hbj_le_M
      let l : Fin n → ℝ := fun i => M - b i
      have hl0 : ∀ i : Fin n, 0 ≤ l i := by
        intro i
        have hbi : b i ≤ M := Finset.le_sup' b (Finset.mem_univ i)
        dsimp only [l]
        linarith
      have hmin : ∃ i₀ : Fin n, l i₀ = 0 := by
        obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' hne b
        exact ⟨i₀, by dsimp only [l, M]; linarith⟩
      have hgap : ∀ t : ℝ, (∀ i : Fin n, t ∉ Set.Icc (l i) (l i + 2 * r i)) →
          (∀ i : Fin n, l i + r i < t) ∨ (∀ i : Fin n, t < l i + r i) := by
        intro t ht
        have hdisj : ∀ i : Fin n, ∀ q ∈ Metric.closedBall (c i) (r i), inner ℝ v q ≠ M - t := by
          intro i q hq heq
          have hmem := hball_proj i q hq
          apply ht i
          refine ⟨?_, ?_⟩
          · dsimp only [l, b] at hmem ⊢
            linarith [hmem.2]
          · dsimp only [l, a, b] at hmem ⊢
            linarith [hmem.1]
        rcases hsep v (M - t) hv_ne hdisj with h1 | h2
        · exact Or.inr fun i => by
            have := h1 i
            dsimp only [l, b]
            linarith
        · exact Or.inl fun i => by
            have := h2 i
            dsimp only [l, b]
            linarith
      have h1d : ∑ i : Fin n, r i * (l i + r i) ≤ R ^ 2 :=
        p1121_hd_one_dim_bound hn l r hr hl0 hmin hgap
      have hMz : M - inner ℝ v z = (∑ i : Fin n, r i * (l i + r i)) / R := by
        have hinner_z : inner ℝ v z = R⁻¹ * ∑ i : Fin n, r i * inner ℝ v (c i) := by
          dsimp only [z]
          rw [real_inner_smul_right, inner_sum]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [real_inner_smul_right]
        have hRne : R ≠ 0 := ne_of_gt hR
        rw [eq_div_iff hRne]
        have hsum_ident :
            ∑ i : Fin n, r i * (l i + r i) = R * M - ∑ i : Fin n, r i * inner ℝ v (c i) := by
          calc
            ∑ i : Fin n, r i * (l i + r i)
                = ∑ i : Fin n, (r i * M - r i * inner ℝ v (c i)) := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  dsimp only [l, b]
                  ring
            _ = (∑ i : Fin n, r i * M) - ∑ i : Fin n, r i * inner ℝ v (c i) :=
                  Finset.sum_sub_distrib _ _
            _ = R * M - ∑ i : Fin n, r i * inner ℝ v (c i) := by
                  rw [← Finset.sum_mul]
        rw [hsum_ident, hinner_z]
        field_simp [hRne]
      calc
        ‖p - z‖ = inner ℝ v (p - z) := hv_inner.symm
        _ = inner ℝ v p - inner ℝ v z := inner_sub_right v p z
        _ ≤ M - inner ℝ v z := by linarith
        _ = (∑ i : Fin n, r i * (l i + r i)) / R := hMz
        _ ≤ R ^ 2 / R := div_le_div_of_nonneg_right h1d (le_of_lt hR)
        _ = R := by
            rw [sq, mul_div_cancel_right₀ R (ne_of_gt hR)]

end OpenProofs.Erdos1121
