import Mathlib
/-!
# Graph discrepancy from independent fair signs

Hoeffding bounds control each induced edge sum. A union bound over vertex subsets
and the budget 2^(n+1) exp(-2n) < 1 give a signed coloring whose every induced
edge sum has absolute value below 2*n*sqrt(n). The construction uses Mathlib's
finite product measures and subgaussian estimates.
-/
open MeasureTheory ProbabilityTheory
namespace OpenProofs.Lib.DiscrepancySigns
noncomputable def fair : Measure ℝ :=
  bernoulliMeasure 1 (-1) ⟨1/2, by constructor <;> norm_num⟩
instance fair_probability : IsProbabilityMeasure fair := by unfold fair; infer_instance

theorem fair_values : ∀ᵐ x ∂fair, x = 1 ∨ x = -1 := by
  simp only [fair, bernoulliMeasure_def, ae_add_measure_iff]
  constructor <;>
    apply Measure.ae_smul_measure <;>
    apply (ae_dirac_iff (by measurability)).mpr <;> simp

theorem fair_mean : ∫ x, x ∂fair = 0 := by
  rw [fair, integral_bernoulliMeasure]
  norm_num

theorem fair_subgaussian : HasSubgaussianMGF (fun x : ℝ => x) 1 fair := by
  have h := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
    (μ := fair) (X := fun x : ℝ => x) (a := -1) (b := 1)
    aemeasurable_id (fair_values.mono (by intro x hx; rcases hx with rfl | rfl <;> constructor <;> norm_num))
    fair_mean
  norm_num at h ⊢
  exact h

noncomputable def signProduct (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi (fun _ => fair)
instance product_probability (ι : Type*) [Fintype ι] : IsProbabilityMeasure (signProduct ι) := by
  unfold signProduct
  infer_instance

theorem coordinate_subgaussian {ι : Type*} [Fintype ι] (i : ι) :
    HasSubgaussianMGF (fun ω : ι → ℝ => ω i) 1 (signProduct ι) := by
  have hmap : (signProduct ι).map (Function.eval i) = fair :=
    (measurePreserving_eval (fun _ : ι => fair) i).map_eq
  have h := fair_subgaussian
  rw [← hmap] at h
  exact HasSubgaussianMGF.of_map (μ := signProduct ι) (Y := Function.eval i)
    (X := fun x : ℝ => x) (measurable_pi_apply i).aemeasurable h

theorem coordinates_independent {ι : Type*} [Fintype ι] :
    iIndepFun (fun i (ω : ι → ℝ) => ω i) (signProduct ι) :=
  iIndepFun_pi (fun _ => aemeasurable_id)

theorem coordinate_values {ι : Type*} [Fintype ι] :
    ∀ᵐ ω ∂signProduct ι, ∀ i, ω i = 1 ∨ ω i = -1 := by
  apply ae_all_iff.mpr
  intro i
  exact (measurePreserving_eval (fun _ : ι => fair) i).quasiMeasurePreserving.ae
    fair_values

theorem subset_sum_tail {ι : Type*} [Fintype ι] (s : Finset ι) {u : ℝ} (hu : 0 ≤ u) :
    (signProduct ι).real {ω | u ≤ ∑ i ∈ s, ω i} ≤
      Real.exp (-u ^ 2 / (2 * (s.card : ℝ))) := by
  simpa using HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
    coordinates_independent (c := fun _ => 1) (fun i _ => coordinate_subgaussian i) hu

theorem abs_subset_sum_tail {ι : Type*} [Fintype ι] (s : Finset ι) {u : ℝ} (hu : 0 ≤ u) :
    (signProduct ι).real {ω | u ≤ |∑ i ∈ s, ω i|} ≤
      2 * Real.exp (-u ^ 2 / (2 * (s.card : ℝ))) := by
  have hplus := subset_sum_tail s hu
  have hsubG := HasSubgaussianMGF.sum_of_iIndepFun coordinates_independent
    (c := fun _ => 1) (s := s) (fun i _ => coordinate_subgaussian i)
  have hminus : (signProduct ι).real {ω | u ≤ -(∑ i ∈ s, ω i)} ≤
      Real.exp (-u ^ 2 / (2 * (s.card : ℝ))) := by
    simpa using hsubG.neg.measure_ge_le hu
  have heq : {ω : ι → ℝ | u ≤ |∑ i ∈ s, ω i|} =
      {ω | u ≤ ∑ i ∈ s, ω i} ∪ {ω | u ≤ -(∑ i ∈ s, ω i)} := by
    ext ω
    change (u ≤ |∑ i ∈ s, ω i|) ↔
      (u ≤ ∑ i ∈ s, ω i) ∨ (u ≤ -(∑ i ∈ s, ω i))
    rcases le_total 0 (∑ i ∈ s, ω i) with h | h
    · rw [abs_of_nonneg h]
      constructor
      · exact Or.inl
      · intro hh
        rcases hh with hh | hh
        · exact hh
        · linarith
    · rw [abs_of_nonpos h]
      constructor
      · exact Or.inr
      · intro hh
        rcases hh with hh | hh
        · linarith
        · exact hh
  rw [heq]
  exact (measureReal_union_le _ _).trans (by linarith)


theorem abs_subset_sum_tail_uniform {ι : Type*} [Fintype ι] (s : Finset ι)
    {N : ℕ} (hcard : s.card ≤ N) {u : ℝ} (hu : 0 < u) :
    (signProduct ι).real {ω | u ≤ |∑ i ∈ s, ω i|} ≤
      2 * Real.exp (-u ^ 2 / (2 * (N : ℝ))) := by
  by_cases hs : s.Nonempty
  · have hc : (0 : ℝ) < s.card := by exact_mod_cast Finset.card_pos.mpr hs
    have hcmp : (2 : ℝ) * s.card ≤ 2 * N := by exact_mod_cast Nat.mul_le_mul_left 2 hcard
    have hr := div_le_div_of_nonneg_left (sq_nonneg u) (by positivity : (0 : ℝ) < 2 * s.card) hcmp
    have he : -u ^ 2 / (2 * (s.card : ℝ)) ≤ -u ^ 2 / (2 * (N : ℝ)) := by
      simpa only [neg_div] using neg_le_neg hr
    exact (abs_subset_sum_tail s hu.le).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (by norm_num))
  · have hs' : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    subst s
    simp only [Finset.sum_empty, abs_zero, show ¬u ≤ 0 from not_le.mpr hu,
      Set.ofPred_false, measureReal_empty]
    positivity

theorem family_tail_bound {ι : Type*} [Fintype ι] (F : Finset (Finset ι))
    {N : ℕ} (hcard : ∀ s ∈ F, s.card ≤ N) {u : ℝ} (hu : 0 < u) :
    (signProduct ι).real (⋃ s ∈ F, {ω | u ≤ |∑ i ∈ s, ω i|}) ≤
      (F.card : ℝ) * (2 * Real.exp (-u ^ 2 / (2 * (N : ℝ)))) := by
  calc
    _ ≤ ∑ s ∈ F, (signProduct ι).real {ω | u ≤ |∑ i ∈ s, ω i|} :=
      measureReal_biUnion_finset_le F _
    _ ≤ ∑ _ ∈ F, 2 * Real.exp (-u ^ 2 / (2 * (N : ℝ))) :=
      Finset.sum_le_sum (fun s hs => abs_subset_sum_tail_uniform s (hcard s hs) hu)
    _ = _ := by simp

theorem exists_signs_of_budget {ι : Type*} [Fintype ι] (F : Finset (Finset ι))
    {N : ℕ} (hcard : ∀ s ∈ F, s.card ≤ N) {u : ℝ} (hu : 0 < u)
    (hbudget : (F.card : ℝ) * (2 * Real.exp (-u ^ 2 / (2 * (N : ℝ)))) < 1) :
    ∃ ω : ι → ℝ, (∀ i, ω i = 1 ∨ ω i = -1) ∧
      ∀ s ∈ F, |∑ i ∈ s, ω i| < u := by
  let bad : Set (ι → ℝ) := ⋃ s ∈ F, {ω | u ≤ |∑ i ∈ s, ω i|}
  have hbad : (signProduct ι).real bad < 1 :=
    (family_tail_bound F hcard hu).trans_lt hbudget
  by_contra hnone
  have hae : ∀ᵐ ω ∂signProduct ι, ω ∈ bad := by
    filter_upwards [coordinate_values] with ω hω
    by_contra hnot
    apply hnone
    refine ⟨ω, hω, ?_⟩
    intro s hs
    apply lt_of_not_ge
    intro hlarge
    exact hnot (Set.mem_iUnion₂.mpr ⟨s, hs, hlarge⟩)
  have heq : bad =ᵐ[signProduct ι] Set.univ :=
    hae.mono (fun ω hω => propext (iff_true_intro hω))
  have hreal : (signProduct ι).real bad = 1 := by
    rw [measureReal_congr heq]
    simp
  linarith


theorem exponential_budget (n : ℕ) (hn : 0 < n) :
    (2 : ℝ) ^ n * (2 * Real.exp (-(2 * (n : ℝ)))) < 1 := by
  have he : (2 : ℝ) < Real.exp 1 := by
    have h := Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)
    linarith
  have hp : (2 : ℝ) ^ (n + 1) < Real.exp 1 ^ (n + 1) :=
    pow_lt_pow_left₀ he (by norm_num) (by omega)
  have hpow : Real.exp 1 ^ (n + 1) = Real.exp ((n : ℝ) + 1) := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [hpow] at hp
  have hN : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlarge : (2 : ℝ) ^ (n + 1) < Real.exp (2 * (n : ℝ)) :=
    hp.trans_le (Real.exp_le_exp.mpr (by linarith))
  have hprod := mul_lt_mul_of_pos_right hlarge (Real.exp_pos (-(2 * (n : ℝ))))
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hprod
  simpa only [pow_succ, mul_assoc] using hprod


theorem graph_signs {α : Type*} [Fintype α] [LinearOrder α]
    (hn : 0 < Fintype.card α) :
    ∃ f : α → α → ℝ, (∀ i j, f i j = 1 ∨ f i j = -1) ∧
      ∀ X : Finset α, |∑ i ∈ X, ∑ j ∈ X.filter (fun j => i < j), f i j| <
        2 * (Fintype.card α : ℝ) * Real.sqrt (Fintype.card α : ℝ) := by
  classical
  let n := Fintype.card α
  let E (X : Finset α) := (X.product X).filter (fun p => p.1 < p.2)
  let F := Finset.univ.powerset.image E
  have hcard : ∀ s ∈ F, s.card ≤ n ^ 2 := by
    intro s hs
    exact (Finset.card_le_univ s).trans_eq (by simp [n, pow_two])
  have hcount : F.card ≤ 2 ^ n := by
    exact (Finset.card_image_le).trans_eq (by simp [n])
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hu : 0 < 2 * (n : ℝ) * Real.sqrt (n : ℝ) := by positivity
  have hexp : -(2 * (n : ℝ) * Real.sqrt (n : ℝ)) ^ 2 /
      (2 * ((n ^ 2 : ℕ) : ℝ)) = -(2 * (n : ℝ)) := by
    rw [Nat.cast_pow, mul_pow, mul_pow, Real.sq_sqrt hnR.le]
    field_simp
  have hbudget : (F.card : ℝ) *
      (2 * Real.exp (-(2 * (n : ℝ) * Real.sqrt (n : ℝ)) ^ 2 /
        (2 * ((n ^ 2 : ℕ) : ℝ)))) < 1 := by
    rw [hexp]
    have hcR : (F.card : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast hcount
    exact (mul_le_mul_of_nonneg_right hcR (by positivity)).trans_lt (exponential_budget n hn)
  obtain ⟨ω, hω, hgood⟩ := exists_signs_of_budget F hcard hu hbudget
  refine ⟨fun i j => ω (i, j), fun i j => hω (i, j), ?_⟩
  intro X
  have hmem : E X ∈ F := Finset.mem_image.mpr ⟨X, by simp, rfl⟩
  have h := hgood (E X) hmem
  have hsum : (∑ e ∈ E X, ω e) =
      ∑ i ∈ X, ∑ j ∈ X.filter (fun j => i < j), ω (i, j) := by
    simp only [E, Finset.sum_filter]
    exact Finset.sum_product X X (fun e => if e.1 < e.2 then ω e else 0)
  exact hsum ▸ h

end OpenProofs.Lib.DiscrepancySigns
