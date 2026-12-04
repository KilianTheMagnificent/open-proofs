import FormalConjectures.Wikipedia.BeckFialaConjecture

/-!
# `BeckFiala.beck_fiala_theorem`

Upstream: `BeckFiala.beck_fiala_theorem` (category research solved), `FormalConjectures/Wikipedia/BeckFialaConjecture.lean` line 72.
Proof idea: Iterative rounding (Beck–Fiala 1981) by strong induction on the number of floating
coordinates `F = {j | |x j| < 1}` of a vector `x ∈ [-1, 1]^n`. While `F` is nonempty, double
counting on the large sets `L = {i | |S i ∩ F| > t}` yields `(t + 1) * |L| ≤ t * |F|`, so
`|L| < |F|` and the homogeneous linear system `∑_{j ∈ S i ∩ F} v j = 0` (`i ∈ L`) has a nonzero
solution `v` supported on `F`. Stepping `x' = x + λ v` by the smallest positive `λ` that hits `±1`
at some floating coordinate strictly shrinks `F` while preserving all large-set sums and fixed
coordinates. By induction `x'` rounds to `χ ∈ {-1, 1}^n` with `|∑_{j ∈ S i} (χ j - x j)| < 2 t`
whenever `i ∈ L`, since once a set leaves `L` at most `t` floating coordinates remain and each
moves by strictly less than `2`. Starting from `x = 0` gives `|∑_{j ∈ S i} χ j| < 2 t` for every
large set, and integrality tightens this to `≤ 2 t - 1`.
-/

open BeckFiala

namespace OpenProofs.BeckFiala

private lemma bf_round (n m t : ℕ) (ht : 1 ≤ t) (S : Fin m → Finset (Fin n))
    (hdeg : ∀ j, (Finset.univ.filter fun i => j ∈ S i).card ≤ t) :
    ∀ (k : ℕ) (x : Fin n → ℝ) (F : Finset (Fin n)),
      F.card = k →
      (∀ j, |x j| ≤ 1) →
      (∀ j, j ∈ F ↔ |x j| < 1) →
      ∃ χ : Fin n → ℝ,
        (∀ j, χ j = 1 ∨ χ j = -1) ∧
        (∀ j, |x j| = 1 → χ j = x j) ∧
        (∀ i : Fin m, t < (S i ∩ F).card → |∑ j ∈ S i, (χ j - x j)| < 2 * (t : ℝ)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro x F hk hx hF
    by_cases hk0 : k = 0
    · have hF_empty : F = ∅ := Finset.card_eq_zero.mp (hk.trans hk0)
      have hx_pm : ∀ j, x j = 1 ∨ x j = -1 := by
        intro j
        have hnotlt : ¬ |x j| < 1 := by
          rw [← hF j, hF_empty]
          exact Finset.notMem_empty j
        have habs : |x j| = 1 := le_antisymm (hx j) (not_lt.mp hnotlt)
        exact (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp habs
      refine ⟨x, hx_pm, fun _ _ => rfl, fun i hi => ?_⟩
      rw [hF_empty, Finset.inter_empty, Finset.card_empty] at hi
      omega
    · have hF_pos : 0 < F.card := by omega
      let L : Finset (Fin m) := Finset.univ.filter (fun i => t < (S i ∩ F).card)
      have hlower : (t + 1) * L.card ≤ ∑ i ∈ L, (S i ∩ F).card := by
        calc (t + 1) * L.card
            = ∑ _i ∈ L, (t + 1) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ i ∈ L, (S i ∩ F).card := by
              refine Finset.sum_le_sum fun i hi => ?_
              have hti : t < (S i ∩ F).card := (Finset.mem_filter.mp hi).2
              omega
      have hswap : ∑ i ∈ L, (S i ∩ F).card = ∑ j ∈ F, (L.filter (fun i => j ∈ S i)).card := by
        have hleft : ∑ i ∈ L, (S i ∩ F).card =
            ∑ i ∈ L, ∑ j ∈ F, (if j ∈ S i then 1 else 0) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_boole, Nat.cast_id]
          congr 1
          ext j
          simp [and_comm]
        have hright : ∑ j ∈ F, (L.filter (fun i => j ∈ S i)).card =
            ∑ j ∈ F, ∑ i ∈ L, (if j ∈ S i then 1 else 0) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_boole, Nat.cast_id]
        rw [hleft, hright, Finset.sum_comm]
      have hupper : ∑ j ∈ F, (L.filter (fun i => j ∈ S i)).card ≤ t * F.card := by
        calc ∑ j ∈ F, (L.filter (fun i => j ∈ S i)).card
            ≤ ∑ _j ∈ F, t := by
              refine Finset.sum_le_sum fun j _ => ?_
              have hsub : L.filter (fun i => j ∈ S i) ⊆ Finset.univ.filter (fun i => j ∈ S i) :=
                Finset.filter_subset_filter _ (Finset.subset_univ L)
              exact le_trans (Finset.card_le_card hsub) (hdeg j)
          _ = t * F.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      have hdouble : (t + 1) * L.card ≤ t * F.card := le_trans hlower (hswap ▸ hupper)
      have hLF : L.card < F.card := by
        by_contra h
        have hle : F.card ≤ L.card := not_lt.mp h
        have h1 : (t + 1) * F.card ≤ (t + 1) * L.card := Nat.mul_le_mul_left (t + 1) hle
        have h2 : (t + 1) * F.card ≤ t * F.card := le_trans h1 hdouble
        have h3 : t * F.card + F.card ≤ t * F.card := by simpa [add_mul, one_mul] using h2
        omega
      let T : (↥F → ℝ) →ₗ[ℝ] (↥L → ℝ) :=
        { toFun := fun w i => ∑ j : ↥F, if j.1 ∈ S i.1 then w j else 0
          map_add' := fun w₁ w₂ => by
            ext i
            simp only [Pi.add_apply, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            split_ifs <;> ring
          map_smul' := fun c w => by
            ext i
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            split_ifs <;> ring }
      have hdom : Module.finrank ℝ (↥F → ℝ) = F.card := by
        rw [Module.finrank_pi, Fintype.card_coe]
      have hcod : Module.finrank ℝ (↥L → ℝ) = L.card := by
        rw [Module.finrank_pi, Fintype.card_coe]
      have hrange : Module.finrank ℝ (LinearMap.range T) ≤ L.card := by
        calc Module.finrank ℝ (LinearMap.range T)
            ≤ Module.finrank ℝ (↥L → ℝ) := Submodule.finrank_le _
          _ = L.card := hcod
      have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker T) := by
        have hsum := LinearMap.finrank_range_add_finrank_ker T
        omega
      obtain ⟨⟨w, hw_ker⟩, hw_ne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hker_pos
      have hw_ne' : w ≠ 0 := by
        intro h0
        apply hw_ne
        exact Subtype.ext h0
      obtain ⟨⟨j₀, hj₀F⟩, hj₀_ne⟩ := Function.ne_iff.mp hw_ne'
      let v : Fin n → ℝ := fun j => if hj : j ∈ F then w ⟨j, hj⟩ else 0
      have hv_j₀ : v j₀ ≠ 0 := by simpa [v, hj₀F] using hj₀_ne
      have hv_out : ∀ j, j ∉ F → v j = 0 := fun j hj => dif_neg hj
      have hv_sum : ∀ i ∈ L, ∑ j ∈ S i, v j = 0 := by
        intro i hi
        have hTi : ∑ j : ↥F, (if j.1 ∈ S i then w j else 0) = 0 := by
          have := congrFun (LinearMap.mem_ker.mp hw_ker) ⟨i, hi⟩
          simpa [T] using this
        have h1 : ∑ j : ↥F, (if j.1 ∈ S i then w j else 0) =
            ∑ j ∈ F, (if j ∈ S i then v j else 0) := by
          rw [← Finset.sum_coe_sort F (fun j => if j ∈ S i then v j else 0)]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp [v, j.2]
        have h2 : ∑ j ∈ F, (if j ∈ S i then v j else 0) = ∑ j ∈ S i ∩ F, v j := by
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext j
          simp [and_comm]
        have h3 : ∑ j ∈ S i, v j = ∑ j ∈ S i ∩ F, v j := by
          symm
          refine Finset.sum_subset Finset.inter_subset_left fun j hj hj' => ?_
          have hjF : j ∉ F := fun h => hj' (Finset.mem_inter.mpr ⟨hj, h⟩)
          exact hv_out j hjF
        linarith
      classical
      let P : Finset (Fin n) := F.filter (fun j => v j ≠ 0)
      have hP_nonempty : P.Nonempty := ⟨j₀, Finset.mem_filter.mpr ⟨hj₀F, hv_j₀⟩⟩
      let step : Fin n → ℝ := fun j =>
        if 0 < v j then (1 - x j) / v j else (-1 - x j) / v j
      have hstep_pos : ∀ j ∈ P, 0 < step j := by
        intro j hj
        have hjF : j ∈ F := (Finset.mem_filter.mp hj).1
        have hjv : v j ≠ 0 := (Finset.mem_filter.mp hj).2
        have hx1 : -1 < x j ∧ x j < 1 := abs_lt.mp ((hF j).mp hjF)
        dsimp [step]
        split_ifs with hpos
        · exact div_pos (by linarith) hpos
        · have hneg : v j < 0 := lt_of_le_of_ne (not_lt.mp hpos) hjv
          exact div_pos_of_neg_of_neg (by linarith) hneg
      obtain ⟨j_min, hj_min_P, hj_min_le⟩ := Finset.exists_min_image P step hP_nonempty
      let lam : ℝ := step j_min
      have hlam_pos : 0 < lam := hstep_pos j_min hj_min_P
      let x' : Fin n → ℝ := fun j => x j + lam * v j
      have hx' : ∀ j, |x' j| ≤ 1 := by
        intro j
        by_cases hjP : j ∈ P
        · have hjF : j ∈ F := (Finset.mem_filter.mp hjP).1
          have hjv : v j ≠ 0 := (Finset.mem_filter.mp hjP).2
          have hx1 : -1 < x j ∧ x j < 1 := abs_lt.mp ((hF j).mp hjF)
          have hle : lam ≤ step j := hj_min_le j hjP
          dsimp [x']
          dsimp [step] at hle
          split_ifs at hle with hpos
          · have hmul : lam * v j ≤ (1 - x j) / v j * v j :=
              mul_le_mul_of_nonneg_right hle (le_of_lt hpos)
            rw [div_mul_cancel₀ _ hjv] at hmul
            have hprod : 0 < lam * v j := mul_pos hlam_pos hpos
            exact abs_le.mpr ⟨by linarith, by linarith⟩
          · have hneg : v j < 0 := lt_of_le_of_ne (not_lt.mp hpos) hjv
            have hmul : (-1 - x j) / v j * v j ≤ lam * v j :=
              mul_le_mul_of_nonpos_right hle (le_of_lt hneg)
            rw [div_mul_cancel₀ _ hjv] at hmul
            have hprod : lam * v j < 0 := mul_neg_of_pos_of_neg hlam_pos hneg
            exact abs_le.mpr ⟨by linarith, by linarith⟩
        · have hv0 : v j = 0 := by
            by_cases hjF : j ∈ F
            · by_contra hne
              exact hjP (Finset.mem_filter.mpr ⟨hjF, hne⟩)
            · exact hv_out j hjF
          have hxeq : x' j = x j := by simp [x', hv0]
          rw [hxeq]
          exact hx j
      have hj_min_abs : |x' j_min| = 1 := by
        have hjv : v j_min ≠ 0 := (Finset.mem_filter.mp hj_min_P).2
        dsimp [x', lam, step]
        split_ifs with hpos
        · rw [div_mul_cancel₀ _ hjv]
          have : x j_min + (1 - x j_min) = 1 := by ring
          rw [this, abs_one]
        · rw [div_mul_cancel₀ _ hjv]
          have : x j_min + (-1 - x j_min) = -1 := by ring
          rw [this, abs_neg, abs_one]
      have hx'_eq : ∀ j, |x j| = 1 → x' j = x j := by
        intro j habs
        have hjF : j ∉ F := by
          rw [hF j]
          linarith
        simp [x', hv_out j hjF]
      let F' : Finset (Fin n) := Finset.univ.filter (fun j => |x' j| < 1)
      have hF' : ∀ j, j ∈ F' ↔ |x' j| < 1 := fun j => by simp [F']
      have hF'_sub : F' ⊆ F := by
        intro j hjF'
        by_contra hjF
        have hxeq : x' j = x j := by simp [x', hv_out j hjF]
        have hlt : |x j| < 1 := by simpa [hxeq] using (hF' j).mp hjF'
        exact hjF ((hF j).mpr hlt)
      have hj_min_notF' : j_min ∉ F' := by
        rw [hF' j_min, hj_min_abs]
        exact lt_irrefl 1
      have hj_min_F : j_min ∈ F := (Finset.mem_filter.mp hj_min_P).1
      have hF'_card : F'.card < k := by
        rw [← hk]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨hF'_sub, fun heq => hj_min_notF' (heq ▸ hj_min_F)⟩)
      have hx'_sum : ∀ i ∈ L, ∑ j ∈ S i, x' j = ∑ j ∈ S i, x j := by
        intro i hi
        simp only [x', Finset.sum_add_distrib, ← Finset.mul_sum, hv_sum i hi, mul_zero, add_zero]
      obtain ⟨χ, hχ_pm, hχ_fix, hχ_bound⟩ := ih F'.card hF'_card x' F' rfl hx' hF'
      refine ⟨χ, hχ_pm, ?_, ?_⟩
      · intro j habs
        have hxeq := hx'_eq j habs
        rw [← hxeq] at habs ⊢
        exact hχ_fix j habs
      · intro i hi
        have hiL : i ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
        have hsum_eq : ∑ j ∈ S i, (χ j - x j) = ∑ j ∈ S i, (χ j - x' j) := by
          simp only [Finset.sum_sub_distrib, hx'_sum i hiL]
        rw [hsum_eq]
        by_cases hi' : t < (S i ∩ F').card
        · exact hχ_bound i hi'
        · have hle_t : (S i ∩ F').card ≤ t := not_lt.mp hi'
          have hrestrict : ∑ j ∈ S i, (χ j - x' j) = ∑ j ∈ S i ∩ F', (χ j - x' j) := by
            symm
            refine Finset.sum_subset Finset.inter_subset_left fun j hj hj' => ?_
            have hjF' : j ∉ F' := fun h => hj' (Finset.mem_inter.mpr ⟨hj, h⟩)
            have habs : |x' j| = 1 := le_antisymm (hx' j) (not_lt.mp ((hF' j).not.mp hjF'))
            rw [hχ_fix j habs, sub_self]
          rw [hrestrict]
          by_cases hne : (S i ∩ F').Nonempty
          · have hterm_lt : ∀ j ∈ S i ∩ F', |χ j - x' j| < 2 := by
              intro j hj
              have hjF' : j ∈ F' := (Finset.mem_inter.mp hj).2
              have hx'lt : -1 < x' j ∧ x' j < 1 := abs_lt.mp ((hF' j).mp hjF')
              rcases hχ_pm j with h1 | h1
              · rw [h1]
                exact abs_lt.mpr ⟨by linarith, by linarith⟩
              · rw [h1]
                exact abs_lt.mpr ⟨by linarith, by linarith⟩
            have habs_le : |∑ j ∈ S i ∩ F', (χ j - x' j)| ≤ ∑ j ∈ S i ∩ F', |χ j - x' j| :=
              Finset.abs_sum_le_sum_abs _ _
            have hsum_lt : ∑ j ∈ S i ∩ F', |χ j - x' j| < ∑ _j ∈ S i ∩ F', (2 : ℝ) :=
              Finset.sum_lt_sum_of_nonempty hne hterm_lt
            have hconst : ∑ _j ∈ S i ∩ F', (2 : ℝ) = ((S i ∩ F').card : ℝ) * 2 := by
              rw [Finset.sum_const, nsmul_eq_mul]
            have hcard_real : ((S i ∩ F').card : ℝ) ≤ (t : ℝ) := by exact_mod_cast hle_t
            linarith
          · have hempty : S i ∩ F' = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
            rw [hempty, Finset.sum_empty, abs_zero]
            have ht_real : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
            linarith

theorem beck_fiala_theorem (n m t : ℕ) (ht : 1 ≤ t) (S : Fin m → Finset (Fin n))
    (hdeg : ∀ j, (Finset.univ.filter fun i => j ∈ S i).card ≤ t) :
    ∃ χ : Fin n → ℝ, (∀ j, χ j = 1 ∨ χ j = -1) ∧
      ∀ i, |∑ j ∈ S i, χ j| ≤ 2 * (t : ℝ) - 1 := by
  obtain ⟨χ, hχ_pm, _, hχ_bound⟩ :=
    bf_round n m t ht S hdeg n (fun _ => 0) Finset.univ (by simp) (by simp) (by simp)
  refine ⟨χ, hχ_pm, fun i => ?_⟩
  have ht_real : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  by_cases hcard : (S i).card ≤ t
  · have hsum_le : |∑ j ∈ S i, χ j| ≤ ∑ j ∈ S i, |χ j| := Finset.abs_sum_le_sum_abs _ _
    have habs_one : ∑ j ∈ S i, |χ j| = ((S i).card : ℝ) := by
      calc ∑ j ∈ S i, |χ j|
          = ∑ _j ∈ S i, (1 : ℝ) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rcases hχ_pm j with h1 | h1 <;> simp [h1]
        _ = ((S i).card : ℝ) := by simp
    have hcard_real : ((S i).card : ℝ) ≤ (t : ℝ) := by exact_mod_cast hcard
    linarith
  · have hi : t < (S i ∩ Finset.univ).card := by
      rw [Finset.inter_univ]
      omega
    have hlt : |∑ j ∈ S i, χ j| < 2 * (t : ℝ) := by
      simpa using hχ_bound i hi
    classical
    let z : ℤ := ∑ j ∈ S i, if χ j = 1 then (1 : ℤ) else -1
    have hz_eq : (z : ℝ) = ∑ j ∈ S i, χ j := by
      simp only [z, Int.cast_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rcases hχ_pm j with h1 | h1
      · simp [h1]
      · rw [h1]
        norm_num
    have hz_lt_real : (|z| : ℝ) < ((2 * (t : ℤ)) : ℝ) := by
      push_cast
      simpa [hz_eq] using hlt
    have hz_lt : |z| < 2 * (t : ℤ) := by exact_mod_cast hz_lt_real
    have hz_le : |z| ≤ 2 * (t : ℤ) - 1 := by omega
    have hz_le_real : (|z| : ℝ) ≤ ((2 * (t : ℤ) - 1 : ℤ) : ℝ) := by exact_mod_cast hz_le
    push_cast at hz_le_real
    simpa [hz_eq] using hz_le_real

end OpenProofs.BeckFiala
