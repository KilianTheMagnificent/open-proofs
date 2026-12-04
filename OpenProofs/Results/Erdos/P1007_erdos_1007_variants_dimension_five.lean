import FormalConjectures.ErdosProblems.«1007»
import OpenProofs.Results.Erdos.P1007_erdos_1007_variants_dimension_five_extremal
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# `Erdos1007.erdos_1007.variants.dimension_five`

Upstream: `Erdos1007.erdos_1007.variants.dimension_five` (category research solved), `FormalConjectures/ErdosProblems/1007.lean` line 76.
Proof idea: Membership of `15` comes from `K_6` via `erdos_1007.variants.dimension_five_extremal`. For the lower bound, we prove by induction on `|V|` that every finite simple graph with at most `14` edges admits an injective unit-distance embedding in `ℝ^4`. Vertices of degree `0`, `1`, `2`, or `3` are deleted while completing their neighborhood to a clique (adding at most `0`, `0`, `1`, or `3` edges respectively, so the edge count never increases) and then re-placed on a circle in the orthogonal complement of their neighbors' affine span (which has dimension at least `2` in `ℝ^4`) avoiding the finite image of the remaining vertices. If every vertex has degree at least `4`, the handshaking lemma yields `4|V| ≤ 2|E| ≤ 28`, hence `|V| ≤ 7`. Graphs with `|V| ≤ 6` and `|E| ≤ 14` miss at least one edge if `|V| = 6`, so they embed into the `4`-dimensional bipyramid `K_6 - e` over a regular unit tetrahedron. Finally, if `|V| = 7`, then `G` is `4`-regular and its complement `H` is `2`-regular on `7` vertices; if `H` contains a triangle `T`, then `G` is the join of the independent set `T` with a `1`-regular graph `K_2 ⊔ K_2` on `V \ T` (embedded with rational coordinates on two orthogonal circles of radius `1/√2`), while if `H` is triangle-free then `H` is a `7`-cycle and `G ⊆ \overline{C_7}` embeds on a flat torus `S^1(r_1) × S^1(r_2) ⊆ ℝ^4`.
-/

open Finset
open scoped EuclideanGeometry RealInnerProductSpace
open Erdos1007

namespace OpenProofs.Erdos1007

section DimFiveMinEdgesHelpers

private lemma eq_one_of_sq_eq_one {x : ℝ} (hx : 0 ≤ x) (hsq : x ^ 2 = 1) : x = 1 := by
  nlinarith

private lemma card_subtype_ne {V : Type} [Fintype V] [DecidableEq V] (v : V) :
    Fintype.card {x : V // x ≠ v} = Fintype.card V - 1 := by
  have heq : (Finset.univ.filter (fun x : V => x ≠ v)) = Finset.univ.erase v := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
  rw [Fintype.card_subtype, heq, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]

private lemma exists_orthonormal_pair_orthogonal_to_two (d₁ d₂ : ℝ^4) :
    ∃ e₁ e₂ : ℝ^4,
      ⟪d₁, e₁⟫ = 0 ∧ ⟪d₂, e₁⟫ = 0 ∧ ⟪d₁, e₂⟫ = 0 ∧ ⟪d₂, e₂⟫ = 0 ∧
      ⟪e₁, e₂⟫ = 0 ∧ ⟪e₁, e₁⟫ = 1 ∧ ⟪e₂, e₂⟫ = 1 := by
  let S : Submodule ℝ (ℝ^4) := Submodule.span ℝ ({d₁, d₂} : Set (ℝ^4))
  have hfinS : Module.finrank ℝ S ≤ 2 := by
    have hle := finrank_span_le_card (R := ℝ) ({d₁, d₂} : Set (ℝ^4))
    have hcard : ({d₁, d₂} : Set (ℝ^4)).toFinset.card ≤ 2 := by
      have hsub : ({d₁, d₂} : Set (ℝ^4)).toFinset ⊆ ({d₁, d₂} : Finset (ℝ^4)) := by
        intro x hx
        simp only [Set.mem_toFinset, Set.mem_insert_iff, Set.mem_singleton_iff,
          Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        exact hx
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
    exact hle.trans hcard
  have hsum := Submodule.finrank_add_finrank_orthogonal S
  rw [finrank_euclideanSpace_fin] at hsum
  have hge2 : 2 ≤ Module.finrank ℝ Sᗮ := by omega
  let b := stdOrthonormalBasis ℝ Sᗮ
  let i₀ : Fin (Module.finrank ℝ Sᗮ) := ⟨0, by omega⟩
  let i₁ : Fin (Module.finrank ℝ Sᗮ) := ⟨1, by omega⟩
  have hi01 : i₀ ≠ i₁ := by
    intro h
    have := congrArg Fin.val h
    dsimp only [i₀, i₁] at this
    omega
  let u₁ : Sᗮ := b i₀
  let u₂ : Sᗮ := b i₁
  have hd1_mem : d₁ ∈ S := Submodule.subset_span (Set.mem_insert d₁ {d₂})
  have hd2_mem : d₂ ∈ S := Submodule.subset_span (Set.mem_insert_of_mem d₁ (Set.mem_singleton d₂))
  have horth_12 : ⟪u₁, u₂⟫ = 0 := b.orthonormal.2 hi01
  have hnorm_1 : ‖u₁‖ = 1 := b.orthonormal.1 i₀
  have hnorm_2 : ‖u₂‖ = 1 := b.orthonormal.1 i₁
  refine ⟨u₁.1, u₂.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (Submodule.mem_orthogonal S u₁.1).mp u₁.2 d₁ hd1_mem
  · exact (Submodule.mem_orthogonal S u₁.1).mp u₁.2 d₂ hd2_mem
  · exact (Submodule.mem_orthogonal S u₂.1).mp u₂.2 d₁ hd1_mem
  · exact (Submodule.mem_orthogonal S u₂.1).mp u₂.2 d₂ hd2_mem
  · exact horth_12
  · rw [real_inner_self_eq_norm_sq]
    have hn : ‖u₁.1‖ = 1 := hnorm_1
    rw [hn, one_pow]
  · rw [real_inner_self_eq_norm_sq]
    have hn : ‖u₂.1‖ = 1 := hnorm_2
    rw [hn, one_pow]

private lemma exists_circle_point_avoiding (m e₁ e₂ : ℝ^4) (r : ℝ) (hr : 0 < r)
    (he11 : ⟪e₁, e₁⟫ = 1) (he22 : ⟪e₂, e₂⟫ = 1) (he12 : ⟪e₁, e₂⟫ = 0)
    (s : Set (ℝ^4)) (hs : s.Finite) :
    ∃ p : ℝ^4, ∃ α β : ℝ, α ^ 2 + β ^ 2 = r ^ 2 ∧ p = m + α • e₁ + β • e₂ ∧ p ∉ s := by
  have he21 : ⟪e₂, e₁⟫ = 0 := by rw [real_inner_comm]; exact he12
  have hr_ne : r ≠ 0 := ne_of_gt hr
  let c : ℝ → ℝ := fun q => (1 - q ^ 2) / (1 + q ^ 2)
  let sf : ℝ → ℝ := fun q => (2 * q) / (1 + q ^ 2)
  have hcs_sq : ∀ q : ℝ, c q ^ 2 + sf q ^ 2 = 1 := by
    intro q
    have hden : 1 + q ^ 2 ≠ 0 := by positivity
    simp only [c, sf]
    field_simp [hden]
    ring
  let γ : ℝ → ℝ^4 := fun q => m + (r * c q) • e₁ + (r * sf q) • e₂
  have hγ_inj : Function.Injective γ := by
    intro q₁ q₂ heq
    have hsub_eq : (r * c q₁) • e₁ + (r * sf q₁) • e₂ =
        (r * c q₂) • e₁ + (r * sf q₂) • e₂ := by
      have h := congrArg (fun x => x - m) heq
      have h1 : ∀ q, γ q - m = (r * c q) • e₁ + (r * sf q) • e₂ := fun q => by
        simp only [γ]; abel
      rw [h1 q₁, h1 q₂] at h
      exact h
    have hc_eq : c q₁ = c q₂ := by
      have h := congrArg (fun x => ⟪x, e₁⟫) hsub_eq
      simp only [inner_add_left, real_inner_smul_left, he11, he21, mul_one, mul_zero,
        add_zero] at h
      exact mul_left_cancel₀ hr_ne h
    have hs_eq : sf q₁ = sf q₂ := by
      have h := congrArg (fun x => ⟪x, e₂⟫) hsub_eq
      simp only [inner_add_left, real_inner_smul_left, he12, he22, mul_one, mul_zero,
        zero_add] at h
      exact mul_left_cancel₀ hr_ne h
    have hrec : ∀ q : ℝ, sf q / (c q + 1) = q := by
      intro q
      have hden : 1 + q ^ 2 ≠ 0 := by positivity
      simp only [c, sf]
      field_simp [hden]
      ring
    rw [← hrec q₁, ← hrec q₂, hc_eq, hs_eq]
  have hinf : (Set.range γ).Infinite := Set.infinite_range_of_injective hγ_inj
  have hnot : ¬ Set.range γ ⊆ s := fun hsub => hinf (hs.subset hsub)
  obtain ⟨p, ⟨q, rfl⟩, hp⟩ := Set.not_subset.mp hnot
  refine ⟨γ q, r * c q, r * sf q, ?_, rfl, hp⟩
  have h1 := hcs_sq q
  nlinarith

private lemma exists_unit_neighbor_one_avoiding (p₁ : ℝ^4) (s : Set (ℝ^4)) (hs : s.Finite) :
    ∃ p : ℝ^4, dist p p₁ = 1 ∧ p ∉ s := by
  obtain ⟨e₁, e₂, _, _, _, _, he12, he11, he22⟩ := exists_orthonormal_pair_orthogonal_to_two 0 0
  have he21 : ⟪e₂, e₁⟫ = 0 := by rw [real_inner_comm]; exact he12
  obtain ⟨p, α, β, hαβ, hp_eq, hp_not⟩ :=
    exists_circle_point_avoiding p₁ e₁ e₂ 1 one_pos he11 he22 he12 s hs
  refine ⟨p, ?_, hp_not⟩
  have hsub : p - p₁ = α • e₁ + β • e₂ := by rw [hp_eq]; abel
  have hsq : dist p p₁ ^ 2 = 1 := by
    rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, hsub]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      he11, he22, he12, he21]
    nlinarith
  nlinarith [dist_nonneg (x := p) (y := p₁)]

private lemma exists_common_unit_neighbor_two_avoiding (p₁ p₂ : ℝ^4) (h12 : dist p₁ p₂ = 1)
    (s : Set (ℝ^4)) (hs : s.Finite) :
    ∃ p : ℝ^4, dist p p₁ = 1 ∧ dist p p₂ = 1 ∧ p ∉ s := by
  let d : ℝ^4 := p₂ - p₁
  have hdd : ⟪d, d⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, show ‖d‖ = dist p₂ p₁ from (dist_eq_norm p₂ p₁).symm,
      dist_comm, h12, one_pow]
  obtain ⟨e₁, e₂, hde1, _, hde2, _, he12, he11, he22⟩ :=
    exists_orthonormal_pair_orthogonal_to_two d 0
  have he1d : ⟪e₁, d⟫ = 0 := by rw [real_inner_comm]; exact hde1
  have he2d : ⟪e₂, d⟫ = 0 := by rw [real_inner_comm]; exact hde2
  have he21 : ⟪e₂, e₁⟫ = 0 := by rw [real_inner_comm]; exact he12
  let m : ℝ^4 := (1 / 2 : ℝ) • (p₁ + p₂)
  let r : ℝ := Real.sqrt 3 / 2
  have hr_pos : 0 < r := by
    have : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    positivity
  have hr_sq : r ^ 2 = 3 / 4 := by
    simp only [r, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  obtain ⟨p, α, β, hαβ, hp_eq, hp_not⟩ :=
    exists_circle_point_avoiding m e₁ e₂ r hr_pos he11 he22 he12 s hs
  have hnorm_onb : ∀ t : ℝ, ‖t • d + α • e₁ + β • e₂‖ ^ 2 = t ^ 2 + α ^ 2 + β ^ 2 := by
    intro t
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hdd, he11, he22, hde1, hde2, he1d, he2d, he12, he21]
    ring
  refine ⟨p, ?_, ?_, hp_not⟩
  · have hsub : p - p₁ = (1 / 2 : ℝ) • d + α • e₁ + β • e₂ := by
      have hmp : m - p₁ = (1 / 2 : ℝ) • d := by
        simp only [m, d, smul_add, smul_sub]
        ext i
        simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      calc p - p₁ = (m - p₁) + α • e₁ + β • e₂ := by rw [hp_eq]; abel
        _ = (1 / 2 : ℝ) • d + α • e₁ + β • e₂ := by rw [hmp]
    have hsq : dist p p₁ ^ 2 = 1 := by
      rw [dist_eq_norm, hsub, hnorm_onb]
      nlinarith [hαβ, hr_sq]
    nlinarith [dist_nonneg (x := p) (y := p₁)]
  · have hsub : p - p₂ = (-(1 / 2 : ℝ)) • d + α • e₁ + β • e₂ := by
      have hmp : m - p₂ = (-(1 / 2 : ℝ)) • d := by
        simp only [m, d, smul_add, smul_sub]
        ext i
        simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      calc p - p₂ = (m - p₂) + α • e₁ + β • e₂ := by rw [hp_eq]; abel
        _ = (-(1 / 2 : ℝ)) • d + α • e₁ + β • e₂ := by rw [hmp]
    have hsq : dist p p₂ ^ 2 = 1 := by
      rw [dist_eq_norm, hsub, hnorm_onb]
      nlinarith [hαβ, hr_sq]
    nlinarith [dist_nonneg (x := p) (y := p₂)]

private lemma exists_common_unit_neighbor_three_avoiding (p₁ p₂ p₃ : ℝ^4)
    (h12 : dist p₁ p₂ = 1) (h13 : dist p₁ p₃ = 1) (h23 : dist p₂ p₃ = 1)
    (s : Set (ℝ^4)) (hs : s.Finite) :
    ∃ p : ℝ^4, dist p p₁ = 1 ∧ dist p p₂ = 1 ∧ dist p p₃ = 1 ∧ p ∉ s := by
  let d₁ : ℝ^4 := p₂ - p₁
  let d₂ : ℝ^4 := p₃ - p₁
  have hd1_norm : ‖d₁‖ = 1 := by
    rw [show ‖d₁‖ = dist p₂ p₁ from (dist_eq_norm p₂ p₁).symm, dist_comm]; exact h12
  have hd2_norm : ‖d₂‖ = 1 := by
    rw [show ‖d₂‖ = dist p₃ p₁ from (dist_eq_norm p₃ p₁).symm, dist_comm]; exact h13
  have hd11 : ⟪d₁, d₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hd1_norm, one_pow]
  have hd22 : ⟪d₂, d₂⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hd2_norm, one_pow]
  have hd12 : ⟪d₁, d₂⟫ = 1 / 2 := by
    have hdiff : ‖d₁ - d₂‖ = 1 := by
      have hsub : d₁ - d₂ = p₂ - p₃ := by simp only [d₁, d₂]; abel
      rw [hsub, ← dist_eq_norm]
      exact h23
    have hsq := norm_sub_sq_real d₁ d₂
    rw [hdiff, hd1_norm, hd2_norm] at hsq
    linarith
  have hd21 : ⟪d₂, d₁⟫ = 1 / 2 := by rw [real_inner_comm]; exact hd12
  obtain ⟨e₁, e₂, hd1e1, hd2e1, hd1e2, hd2e2, he12, he11, he22⟩ :=
    exists_orthonormal_pair_orthogonal_to_two d₁ d₂
  have he1d1 : ⟪e₁, d₁⟫ = 0 := by rw [real_inner_comm]; exact hd1e1
  have he1d2 : ⟪e₁, d₂⟫ = 0 := by rw [real_inner_comm]; exact hd2e1
  have he2d1 : ⟪e₂, d₁⟫ = 0 := by rw [real_inner_comm]; exact hd1e2
  have he2d2 : ⟪e₂, d₂⟫ = 0 := by rw [real_inner_comm]; exact hd2e2
  have he21 : ⟪e₂, e₁⟫ = 0 := by rw [real_inner_comm]; exact he12
  let m : ℝ^4 := (1 / 3 : ℝ) • (p₁ + p₂ + p₃)
  let r : ℝ := Real.sqrt (2 / 3)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by norm_num)
  have hr_sq : r ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
  obtain ⟨p, α, β, hαβ, hp_eq, hp_not⟩ :=
    exists_circle_point_avoiding m e₁ e₂ r hr_pos he11 he22 he12 s hs
  have hnorm_comb : ∀ a b : ℝ,
      ‖(a • d₁ + b • d₂) + (α • e₁ + β • e₂)‖ ^ 2 = a ^ 2 + a * b + b ^ 2 + (α ^ 2 + β ^ 2) := by
    intro a b
    have horth_uv : ⟪a • d₁ + b • d₂, α • e₁ + β • e₂⟫ = 0 := by
      rw [inner_add_left, inner_add_right, inner_add_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
        hd1e1, hd1e2, hd2e1, hd2e2]
      ring
    have hu : ‖a • d₁ + b • d₂‖ ^ 2 = a ^ 2 + a * b + b ^ 2 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        mul_pow, mul_pow, sq_abs, sq_abs, hd1_norm, hd2_norm,
        real_inner_smul_left, real_inner_smul_right, hd12]
      ring
    have hv : ‖α • e₁ + β • e₂‖ ^ 2 = α ^ 2 + β ^ 2 := by
      have he1n : ‖e₁‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, he11]
      have he2n : ‖e₂‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, he22]
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        mul_pow, mul_pow, sq_abs, sq_abs, he1n, he2n,
        real_inner_smul_left, real_inner_smul_right, he12]
      ring
    rw [norm_add_sq_real, horth_uv, hu, hv]
    ring
  refine ⟨p, ?_, ?_, ?_, hp_not⟩
  · have hsub : p - p₁ = ((1 / 3 : ℝ) • d₁ + (1 / 3 : ℝ) • d₂) + (α • e₁ + β • e₂) := by
      have hmp : m - p₁ = (1 / 3 : ℝ) • d₁ + (1 / 3 : ℝ) • d₂ := by
        simp only [m, d₁, d₂, smul_add, smul_sub]
        ext i
        simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      calc p - p₁ = (m - p₁) + (α • e₁ + β • e₂) := by rw [hp_eq]; abel
        _ = ((1 / 3 : ℝ) • d₁ + (1 / 3 : ℝ) • d₂) + (α • e₁ + β • e₂) := by rw [hmp]
    have hsq : dist p p₁ ^ 2 = 1 := by
      rw [dist_eq_norm, hsub, hnorm_comb, hαβ, hr_sq]
      ring
    exact eq_one_of_sq_eq_one dist_nonneg hsq
  · have hsub : p - p₂ = ((-(2 / 3 : ℝ)) • d₁ + (1 / 3 : ℝ) • d₂) + (α • e₁ + β • e₂) := by
      have hmp : m - p₂ = (-(2 / 3 : ℝ)) • d₁ + (1 / 3 : ℝ) • d₂ := by
        simp only [m, d₁, d₂, smul_add, smul_sub]
        ext i
        simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      calc p - p₂ = (m - p₂) + (α • e₁ + β • e₂) := by rw [hp_eq]; abel
        _ = ((-(2 / 3 : ℝ)) • d₁ + (1 / 3 : ℝ) • d₂) + (α • e₁ + β • e₂) := by rw [hmp]
    have hsq : dist p p₂ ^ 2 = 1 := by
      rw [dist_eq_norm, hsub, hnorm_comb, hαβ, hr_sq]
      ring
    exact eq_one_of_sq_eq_one dist_nonneg hsq
  · have hsub : p - p₃ = ((1 / 3 : ℝ) • d₁ + (-(2 / 3 : ℝ)) • d₂) + (α • e₁ + β • e₂) := by
      have hmp : m - p₃ = (1 / 3 : ℝ) • d₁ + (-(2 / 3 : ℝ)) • d₂ := by
        simp only [m, d₁, d₂, smul_add, smul_sub]
        ext i
        simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      calc p - p₃ = (m - p₃) + (α • e₁ + β • e₂) := by rw [hp_eq]; abel
        _ = ((1 / 3 : ℝ) • d₁ + (-(2 / 3 : ℝ)) • d₂) + (α • e₁ + β • e₂) := by rw [hmp]
    have hsq : dist p p₃ ^ 2 = 1 := by
      rw [dist_eq_norm, hsub, hnorm_comb, hαβ, hr_sq]
      ring
    exact eq_one_of_sq_eq_one dist_nonneg hsq

private lemma bipyramid4_embed :
    ∃ pts : Fin 6 → ℝ^4, Function.Injective pts ∧
      ∀ i j : Fin 6, i ≠ j → ¬ (i = 4 ∧ j = 5) → ¬ (i = 5 ∧ j = 4) →
        dist (pts i) (pts j) = 1 := by
  let a : ℝ := (2 * Real.sqrt 2)⁻¹
  let h : ℝ := Real.sqrt (5 / 8)
  have ha_sq : a ^ 2 = 1 / 8 := by
    simp only [a, inv_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hh_sq : h ^ 2 = 5 / 8 := Real.sq_sqrt (by norm_num)
  have hh_pos : 0 < h := Real.sqrt_pos.mpr (by norm_num)
  let mk4 : ℝ → ℝ → ℝ → ℝ → ℝ^4 := fun x0 x1 x2 x3 => WithLp.toLp 2 ![x0, x1, x2, x3]
  let pts : Fin 6 → ℝ^4
    | ⟨0, _⟩ => mk4 a a a 0
    | ⟨1, _⟩ => mk4 a (-a) (-a) 0
    | ⟨2, _⟩ => mk4 (-a) a (-a) 0
    | ⟨3, _⟩ => mk4 (-a) (-a) a 0
    | ⟨4, _⟩ => mk4 0 0 0 h
    | ⟨5, _⟩ => mk4 0 0 0 (-h)
  have hdist_mk4 : ∀ a0 a1 a2 a3 b0 b1 b2 b3 : ℝ,
      dist (mk4 a0 a1 a2 a3) (mk4 b0 b1 b2 b3) ^ 2 =
        (a0 - b0) ^ 2 + (a1 - b1) ^ 2 + (a2 - b2) ^ 2 + (a3 - b3) ^ 2 := by
    intro a0 a1 a2 a3 b0 b1 b2 b3
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_four]
    simp only [mk4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Real.dist_eq, sq_abs]
  have hdist : ∀ i j : Fin 6, i ≠ j → ¬ (i = 4 ∧ j = 5) → ¬ (i = 5 ∧ j = 4) →
      dist (pts i) (pts j) = 1 := by
    intro i j hij h45 h54
    have hsq : dist (pts i) (pts j) ^ 2 = 1 := by
      fin_cases i <;> fin_cases j <;>
        first
        | exact absurd rfl hij
        | exact absurd ⟨rfl, rfl⟩ h45
        | exact absurd ⟨rfl, rfl⟩ h54
        | (dsimp only [pts]; rw [hdist_mk4]; nlinarith [ha_sq, hh_sq])
    nlinarith [dist_nonneg (x := pts i) (y := pts j)]
  refine ⟨pts, ?_, hdist⟩
  intro i j heq
  by_contra hij
  by_cases h45 : i = 4 ∧ j = 5
  · rcases h45 with ⟨rfl, rfl⟩
    have h3 := congrArg (fun x : ℝ^4 => x.ofLp 3) heq
    simp only [pts, mk4, Matrix.cons_val] at h3
    linarith
  · by_cases h54 : i = 5 ∧ j = 4
    · rcases h54 with ⟨rfl, rfl⟩
      have h3 := congrArg (fun x : ℝ^4 => x.ofLp 3) heq
      simp only [pts, mk4, Matrix.cons_val] at h3
      linarith
    · have h1 := hdist i j hij h45 h54
      rw [heq, dist_self] at h1
      norm_num at h1

private lemma embed_four_of_card_le_six {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcard : Fintype.card V ≤ 6) (hedges : G.edgeFinset.card ≤ 14) :
    ∃ f : V → ℝ^4, Function.Injective f ∧ ∀ u v : V, G.Adj u v → dist (f u) (f v) = 1 := by
  obtain ⟨pts, hpts_inj, hpts_dist⟩ := bipyramid4_embed
  by_cases hk5 : Fintype.card V ≤ 5
  · let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    let idx : V → Fin 6 := fun x => ⟨(e x).val, by omega⟩
    have hidx_inj : Function.Injective idx := fun x y hxy =>
      e.injective (Fin.ext (Fin.mk.inj hxy))
    refine ⟨pts ∘ idx, hpts_inj.comp hidx_inj, ?_⟩
    intro x y hadj
    have hxy : idx x ≠ idx y := fun h => G.ne_of_adj hadj (hidx_inj h)
    have hx_lt : (idx x).val < 5 := by
      have := (e x).isLt
      dsimp only [idx]
      omega
    have hy_lt : (idx y).val < 5 := by
      have := (e y).isLt
      dsimp only [idx]
      omega
    exact hpts_dist (idx x) (idx y) hxy
      (fun ⟨_, h5⟩ => by rw [h5] at hy_lt; omega)
      (fun ⟨h5, _⟩ => by rw [h5] at hx_lt; omega)
  · have hk6 : Fintype.card V = 6 := by omega
    have hnonadj : ∃ a b : V, a ≠ b ∧ ¬ G.Adj a b := by
      by_contra hall
      push Not at hall
      have hdeg5 : ∀ v : V, G.degree v = 5 := by
        intro v
        rw [← G.card_neighborFinset_eq_degree]
        have heq : G.neighborFinset v = Finset.univ.erase v := by
          ext w
          simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, and_true]
          exact ⟨fun h => (G.ne_of_adj h).symm, fun h => hall v w h.symm⟩
        rw [heq, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hk6]
      have h30 : 2 * G.edgeFinset.card = 30 := by
        rw [← G.sum_degrees_eq_twice_card_edges]
        calc ∑ v : V, G.degree v
            = ∑ _v : V, 5 := Finset.sum_congr rfl (fun v _ => hdeg5 v)
          _ = 30 := by rw [Finset.sum_const, Finset.card_univ, hk6]; norm_num
      omega
    obtain ⟨a, b, hab, hnadj⟩ := hnonadj
    let W := {x : V // x ≠ a ∧ x ≠ b}
    have hcardW : Fintype.card W = 4 := by
      have heq_set : (Finset.univ.filter (fun x : V => x ≠ a ∧ x ≠ b)) =
          (Finset.univ.erase a).erase b := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
        tauto
      rw [Fintype.card_subtype, heq_set,
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
        Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, hk6]
    let e : W ≃ Fin 4 := Fintype.equivFinOfCardEq hcardW
    let idx : V → Fin 6 := fun x =>
      if h1 : x = a then 4
      else if h2 : x = b then 5
      else ⟨(e ⟨x, h1, h2⟩).val, by omega⟩
    have hidx_a : idx a = 4 := by simp only [idx, ↓reduceDIte]
    have hidx_b : idx b = 5 := by simp only [idx, hab.symm, ↓reduceDIte]
    have hidx_other : ∀ (x : V) (h1 : x ≠ a) (h2 : x ≠ b),
        idx x = ⟨(e ⟨x, h1, h2⟩).val, by omega⟩ := fun x h1 h2 => by
      simp only [idx, h1, h2, ↓reduceDIte]
    have hidx_lt4 : ∀ x : V, x ≠ a → x ≠ b → (idx x).val < 4 := by
      intro x h1 h2
      rw [hidx_other x h1 h2]
      exact (e ⟨x, h1, h2⟩).isLt
    have hidx_eq4 : ∀ x : V, idx x = 4 → x = a := by
      intro x hx
      by_contra h1
      by_cases h2 : x = b
      · rw [h2, hidx_b] at hx
        exact absurd hx (by decide)
      · have hlt := hidx_lt4 x h1 h2
        rw [hx] at hlt
        omega
    have hidx_eq5 : ∀ x : V, idx x = 5 → x = b := by
      intro x hx
      by_contra h2
      by_cases h1 : x = a
      · rw [h1, hidx_a] at hx
        exact absurd hx (by decide)
      · have hlt := hidx_lt4 x h1 h2
        rw [hx] at hlt
        omega
    have hidx_inj : Function.Injective idx := by
      intro x y heq
      by_cases hx1 : x = a
      · rw [hx1, hidx_a] at heq
        exact hx1.trans (hidx_eq4 y heq.symm).symm
      · by_cases hx2 : x = b
        · rw [hx2, hidx_b] at heq
          exact hx2.trans (hidx_eq5 y heq.symm).symm
        · have hy1 : y ≠ a := fun h => by
            rw [h, hidx_a] at heq
            exact hx1 (hidx_eq4 x heq)
          have hy2 : y ≠ b := fun h => by
            rw [h, hidx_b] at heq
            exact hx2 (hidx_eq5 x heq)
          rw [hidx_other x hx1 hx2, hidx_other y hy1 hy2] at heq
          exact congrArg Subtype.val (e.injective (Fin.ext (Fin.mk.inj heq)))
    refine ⟨pts ∘ idx, hpts_inj.comp hidx_inj, ?_⟩
    intro x y hadj
    apply hpts_dist (idx x) (idx y) (fun h => G.ne_of_adj hadj (hidx_inj h))
    · rintro ⟨hx4, hy5⟩
      rw [hidx_eq4 x hx4, hidx_eq5 y hy5] at hadj
      exact hnadj hadj
    · rintro ⟨hx5, hy4⟩
      rw [hidx_eq5 x hx5, hidx_eq4 y hy4] at hadj
      exact hnadj (G.symm.symm _ _ hadj)

private lemma k2k2_join_i3_embed :
    ∃ (p : Fin 4 → ℝ^4) (q : Fin 3 → ℝ^4),
      Function.Injective p ∧ Function.Injective q ∧
      (∀ i j, p i ≠ q j) ∧
      (∀ i j, dist (p i) (q j) = 1) ∧
      dist (p 0) (p 1) = 1 ∧ dist (p 2) (p 3) = 1 := by
  let mk4 : ℝ → ℝ → ℝ → ℝ → ℝ^4 := fun x0 x1 x2 x3 => WithLp.toLp 2 ![x0, x1, x2, x3]
  let p : Fin 4 → ℝ^4
    | ⟨0, _⟩ => mk4 (1 / 2) (1 / 2) 0 0
    | ⟨1, _⟩ => mk4 (1 / 2) (-(1 / 2)) 0 0
    | ⟨2, _⟩ => mk4 (-(1 / 2)) (1 / 2) 0 0
    | ⟨3, _⟩ => mk4 (-(1 / 2)) (-(1 / 2)) 0 0
  let q : Fin 3 → ℝ^4
    | ⟨0, _⟩ => mk4 0 0 (1 / 2) (1 / 2)
    | ⟨1, _⟩ => mk4 0 0 (1 / 2) (-(1 / 2))
    | ⟨2, _⟩ => mk4 0 0 (-(1 / 2)) (1 / 2)
  have hdist_mk4 : ∀ a0 a1 a2 a3 b0 b1 b2 b3 : ℝ,
      dist (mk4 a0 a1 a2 a3) (mk4 b0 b1 b2 b3) ^ 2 =
        (a0 - b0) ^ 2 + (a1 - b1) ^ 2 + (a2 - b2) ^ 2 + (a3 - b3) ^ 2 := by
    intro a0 a1 a2 a3 b0 b1 b2 b3
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_four]
    simp only [mk4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Real.dist_eq, sq_abs]
  have hmk4_inj : ∀ a0 a1 a2 a3 b0 b1 b2 b3 : ℝ,
      mk4 a0 a1 a2 a3 = mk4 b0 b1 b2 b3 → a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3 := by
    intro a0 a1 a2 a3 b0 b1 b2 b3 heq
    exact ⟨congrArg (fun x : ℝ^4 => x.ofLp 0) heq,
           congrArg (fun x : ℝ^4 => x.ofLp 1) heq,
           congrArg (fun x : ℝ^4 => x.ofLp 2) heq,
           congrArg (fun x : ℝ^4 => x.ofLp 3) heq⟩
  refine ⟨p, q, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j heq
    fin_cases i <;> fin_cases j <;>
      first
      | rfl
      | (exfalso; obtain ⟨h0, h1, h2, h3⟩ := hmk4_inj _ _ _ _ _ _ _ _ heq; linarith)
  · intro i j heq
    fin_cases i <;> fin_cases j <;>
      first
      | rfl
      | (exfalso; obtain ⟨h0, h1, h2, h3⟩ := hmk4_inj _ _ _ _ _ _ _ _ heq; linarith)
  · intro i j heq
    fin_cases i <;> fin_cases j <;>
      (obtain ⟨h0, h1, h2, h3⟩ := hmk4_inj _ _ _ _ _ _ _ _ heq; linarith)
  · intro i j
    have hsq : dist (p i) (q j) ^ 2 = 1 := by
      fin_cases i <;> fin_cases j <;> (dsimp only [p, q]; rw [hdist_mk4]; norm_num)
    nlinarith [dist_nonneg (x := p i) (y := q j)]
  · have hsq : dist (p 0) (p 1) ^ 2 = 1 := by dsimp only [p]; rw [hdist_mk4]; norm_num
    nlinarith [dist_nonneg (x := p 0) (y := p 1)]
  · have hsq : dist (p 2) (p 3) ^ 2 = 1 := by dsimp only [p]; rw [hdist_mk4]; norm_num
    nlinarith [dist_nonneg (x := p 2) (y := p 3)]

private lemma c7_compl_embed :
    ∃ φ : Fin 7 → ℝ^4, Function.Injective φ ∧
      ∀ i j : Fin 7, i ≠ j → j ≠ i + 1 → i ≠ j + 1 → dist (φ i) (φ j) = 1 := by
  let θ : ℝ := 2 * Real.pi / 7
  let c₁ : ℝ := 1 - Real.cos θ
  let c₂ : ℝ := 1 - Real.cos (2 * θ)
  let c₃ : ℝ := 1 - Real.cos (3 * θ)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hc1_pos : 0 < c₁ := by
    have hlt : Real.cos θ < Real.cos 0 :=
      Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) (by dsimp only [θ]; linarith)
        (by dsimp only [θ]; linarith)
    rw [Real.cos_zero] at hlt
    dsimp only [c₁]; linarith
  have hc12 : c₁ < c₂ := by
    have hlt : Real.cos (2 * θ) < Real.cos θ :=
      Real.cos_lt_cos_of_nonneg_of_le_pi (by dsimp only [θ]; linarith)
        (by dsimp only [θ]; linarith) (by dsimp only [θ]; linarith)
    dsimp only [c₁, c₂]; linarith
  have hc23 : c₂ < c₃ := by
    have hlt : Real.cos (3 * θ) < Real.cos (2 * θ) :=
      Real.cos_lt_cos_of_nonneg_of_le_pi (by dsimp only [θ]; linarith)
        (by dsimp only [θ]; linarith) (by dsimp only [θ]; linarith)
    dsimp only [c₂, c₃]; linarith
  let D : ℝ := c₃ ^ 2 - c₁ * c₂
  have hD_pos : 0 < D := by dsimp only [D]; nlinarith
  have hD_ne : D ≠ 0 := ne_of_gt hD_pos
  let r₁ : ℝ := Real.sqrt ((c₃ - c₁) / (2 * D))
  let r₂ : ℝ := Real.sqrt ((c₃ - c₂) / (2 * D))
  have hr1_sq : 2 * r₁ ^ 2 = (c₃ - c₁) / D := by
    have hnn : 0 ≤ (c₃ - c₁) / (2 * D) := div_nonneg (by linarith) (by linarith)
    have hsq : r₁ ^ 2 = (c₃ - c₁) / (2 * D) := Real.sq_sqrt hnn
    rw [hsq]
    field_simp [hD_ne]
  have hr2_sq : 2 * r₂ ^ 2 = (c₃ - c₂) / D := by
    have hnn : 0 ≤ (c₃ - c₂) / (2 * D) := div_nonneg (by linarith) (by linarith)
    have hsq : r₂ ^ 2 = (c₃ - c₂) / (2 * D) := Real.sq_sqrt hnn
    rw [hsq]
    field_simp [hD_ne]
  let φ : Fin 7 → ℝ^4 := fun i =>
    WithLp.toLp 2 ![r₁ * Real.cos ((i.val : ℝ) * θ), r₁ * Real.sin ((i.val : ℝ) * θ),
                    r₂ * Real.cos (2 * (i.val : ℝ) * θ), r₂ * Real.sin (2 * (i.val : ℝ) * θ)]
  have hdist_formula : ∀ i j : Fin 7,
      dist (φ i) (φ j) ^ 2 =
        2 * r₁ ^ 2 * (1 - Real.cos (((i.val : ℝ) - (j.val : ℝ)) * θ)) +
        2 * r₂ ^ 2 * (1 - Real.cos (2 * ((i.val : ℝ) - (j.val : ℝ)) * θ)) := by
    intro i j
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_four]
    simp only [φ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Real.dist_eq, sq_abs]
    have h1 : Real.cos ((i.val : ℝ) * θ) ^ 2 + Real.sin ((i.val : ℝ) * θ) ^ 2 = 1 :=
      Real.cos_sq_add_sin_sq _
    have h2 : Real.cos ((j.val : ℝ) * θ) ^ 2 + Real.sin ((j.val : ℝ) * θ) ^ 2 = 1 :=
      Real.cos_sq_add_sin_sq _
    have h3 : Real.cos (2 * (i.val : ℝ) * θ) ^ 2 + Real.sin (2 * (i.val : ℝ) * θ) ^ 2 = 1 :=
      Real.cos_sq_add_sin_sq _
    have h4 : Real.cos (2 * (j.val : ℝ) * θ) ^ 2 + Real.sin (2 * (j.val : ℝ) * θ) ^ 2 = 1 :=
      Real.cos_sq_add_sin_sq _
    have hc1 : Real.cos (((i.val : ℝ) - (j.val : ℝ)) * θ) =
        Real.cos ((i.val : ℝ) * θ) * Real.cos ((j.val : ℝ) * θ) +
        Real.sin ((i.val : ℝ) * θ) * Real.sin ((j.val : ℝ) * θ) := by
      rw [sub_mul, Real.cos_sub]
    have hc2 : Real.cos (2 * ((i.val : ℝ) - (j.val : ℝ)) * θ) =
        Real.cos (2 * (i.val : ℝ) * θ) * Real.cos (2 * (j.val : ℝ) * θ) +
        Real.sin (2 * (i.val : ℝ) * θ) * Real.sin (2 * (j.val : ℝ) * θ) := by
      have heq : 2 * ((i.val : ℝ) - (j.val : ℝ)) * θ =
          2 * (i.val : ℝ) * θ - 2 * (j.val : ℝ) * θ := by ring
      rw [heq, Real.cos_sub]
    nlinarith [h1, h2, h3, h4, hc1, hc2]
  have hcos_mod : ∀ i j : Fin 7,
      Real.cos (((i.val : ℝ) - (j.val : ℝ)) * θ) = Real.cos (((i - j : Fin 7).val : ℝ) * θ) ∧
      Real.cos (2 * ((i.val : ℝ) - (j.val : ℝ)) * θ) =
        Real.cos (2 * ((i - j : Fin 7).val : ℝ) * θ) := by
    intro i j
    have h7θ : 7 * θ = 2 * Real.pi := by dsimp only [θ]; ring
    have hsub_ite : (i - j : Fin 7).val = if j.val ≤ i.val then i.val - j.val else i.val + 7 - j.val := by
      fin_cases i <;> fin_cases j <;> decide
    by_cases hle : j.val ≤ i.val
    · have hval : ((i - j : Fin 7).val : ℝ) = (i.val : ℝ) - (j.val : ℝ) := by
        have hsub : (i - j : Fin 7).val = i.val - j.val := by rw [hsub_ite, if_pos hle]
        rw [hsub, Nat.cast_sub hle]
      rw [hval]
      exact ⟨rfl, rfl⟩
    · have hlt : i.val < j.val := by omega
      have hval : ((i.val : ℝ) - (j.val : ℝ)) = ((i - j : Fin 7).val : ℝ) - 7 := by
        have hsub : (i - j : Fin 7).val = i.val + 7 - j.val := by rw [hsub_ite, if_neg hle]
        have h1 : ((i - j : Fin 7).val : ℝ) = (i.val : ℝ) + 7 - (j.val : ℝ) := by
          rw [hsub, Nat.cast_sub (by omega : j.val ≤ i.val + 7), Nat.cast_add]
          norm_num
        linarith
      constructor
      · rw [hval, sub_mul, h7θ, Real.cos_sub_two_pi]
      · have heq : 2 * (((i - j : Fin 7).val : ℝ) - 7) * θ =
            (2 * ((i - j : Fin 7).val : ℝ) * θ - 2 * Real.pi) - 2 * Real.pi := by
          linarith [h7θ]
        rw [hval, heq, Real.cos_sub_two_pi, Real.cos_sub_two_pi]
  have hcos_vals :
      Real.cos (4 * θ) = Real.cos (3 * θ) ∧
      Real.cos (5 * θ) = Real.cos (2 * θ) ∧
      Real.cos (6 * θ) = Real.cos θ ∧
      Real.cos (8 * θ) = Real.cos θ ∧
      Real.cos (10 * θ) = Real.cos (3 * θ) ∧
      Real.cos (12 * θ) = Real.cos (2 * θ) := by
    have h7θ : 7 * θ = 2 * Real.pi := by dsimp only [θ]; ring
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [show 4 * θ = -(3 * θ) + 2 * Real.pi by linarith, Real.cos_add_two_pi, Real.cos_neg]
    · rw [show 5 * θ = -(2 * θ) + 2 * Real.pi by linarith, Real.cos_add_two_pi, Real.cos_neg]
    · rw [show 6 * θ = -θ + 2 * Real.pi by linarith, Real.cos_add_two_pi, Real.cos_neg]
    · rw [show 8 * θ = θ + 2 * Real.pi by linarith, Real.cos_add_two_pi]
    · rw [show 10 * θ = 3 * θ + 2 * Real.pi by linarith, Real.cos_add_two_pi]
    · rw [show 12 * θ = (-(2 * θ) + 2 * Real.pi) + 2 * Real.pi by linarith,
        Real.cos_add_two_pi, Real.cos_add_two_pi, Real.cos_neg]
  have hdist_by_diff : ∀ i j : Fin 7,
      (i - j = 1 ∨ i - j = 6 → 0 < dist (φ i) (φ j) ^ 2) ∧
      (i - j = 2 ∨ i - j = 3 ∨ i - j = 4 ∨ i - j = 5 → dist (φ i) (φ j) ^ 2 = 1) := by
    intro i j
    rw [hdist_formula i j, (hcos_mod i j).1, (hcos_mod i j).2]
    set d : Fin 7 := i - j
    have heq23 : (c₃ - c₁) / D * c₂ + (c₃ - c₂) / D * c₃ = 1 := by
      field_simp [hD_ne]
      dsimp only [D]; ring
    have heq31 : (c₃ - c₁) / D * c₃ + (c₃ - c₂) / D * c₁ = 1 := by
      field_simp [hD_ne]
      dsimp only [D]; ring
    have hv1 : ((1 : Fin 7).val : ℝ) = 1 := by rw [show (1 : Fin 7).val = 1 from rfl]; norm_num
    have hv2 : ((2 : Fin 7).val : ℝ) = 2 := by rw [show (2 : Fin 7).val = 2 from rfl]; norm_num
    have hv3 : ((3 : Fin 7).val : ℝ) = 3 := by rw [show (3 : Fin 7).val = 3 from rfl]; norm_num
    have hv4 : ((4 : Fin 7).val : ℝ) = 4 := by rw [show (4 : Fin 7).val = 4 from rfl]; norm_num
    have hv5 : ((5 : Fin 7).val : ℝ) = 5 := by rw [show (5 : Fin 7).val = 5 from rfl]; norm_num
    have hv6 : ((6 : Fin 7).val : ℝ) = 6 := by rw [show (6 : Fin 7).val = 6 from rfl]; norm_num
    constructor
    · intro hd
      rcases hd with h | h
      · rw [h, hv1, one_mul, mul_one, hr1_sq, hr2_sq]
        change 0 < (c₃ - c₁) / D * c₁ + (c₃ - c₂) / D * c₂
        have h1 : 0 < (c₃ - c₁) / D * c₁ := mul_pos (div_pos (by linarith) hD_pos) hc1_pos
        have h2 : 0 < (c₃ - c₂) / D * c₂ := mul_pos (div_pos (by linarith) hD_pos) (by linarith)
        linarith
      · rw [h, hv6, show (2 : ℝ) * 6 * θ = 12 * θ by ring, hcos_vals.2.2.1, hcos_vals.2.2.2.2.2,
          hr1_sq, hr2_sq]
        change 0 < (c₃ - c₁) / D * c₁ + (c₃ - c₂) / D * c₂
        have h1 : 0 < (c₃ - c₁) / D * c₁ := mul_pos (div_pos (by linarith) hD_pos) hc1_pos
        have h2 : 0 < (c₃ - c₂) / D * c₂ := mul_pos (div_pos (by linarith) hD_pos) (by linarith)
        linarith
    · intro hd
      rcases hd with h | h | h | h
      · rw [h, hv2, show (2 : ℝ) * 2 * θ = 4 * θ by ring, hcos_vals.1, hr1_sq, hr2_sq]
        exact heq23
      · rw [h, hv3, show (2 : ℝ) * 3 * θ = 6 * θ by ring, hcos_vals.2.2.1, hr1_sq, hr2_sq]
        exact heq31
      · rw [h, hv4, show (2 : ℝ) * 4 * θ = 8 * θ by ring, hcos_vals.1, hcos_vals.2.2.2.1,
          hr1_sq, hr2_sq]
        exact heq31
      · rw [h, hv5, show (2 : ℝ) * 5 * θ = 10 * θ by ring, hcos_vals.2.1, hcos_vals.2.2.2.2.1,
          hr1_sq, hr2_sq]
        exact heq23
  refine ⟨φ, ?_, ?_⟩
  · intro i j heq
    by_contra hij
    have hd0 : i - j ≠ 0 := sub_ne_zero.mpr hij
    have hpos : 0 < dist (φ i) (φ j) ^ 2 := by
      have hcases : i - j = 1 ∨ i - j = 6 ∨ i - j = 2 ∨ i - j = 3 ∨ i - j = 4 ∨ i - j = 5 := by
        generalize h : i - j = d at hd0 ⊢
        fin_cases d
        · exact absurd rfl hd0
        · left; rfl
        · right; right; left; rfl
        · right; right; right; left; rfl
        · right; right; right; right; left; rfl
        · right; right; right; right; right; rfl
        · right; left; rfl
      rcases hcases with h1 | h6 | h2345
      · exact (hdist_by_diff i j).1 (Or.inl h1)
      · exact (hdist_by_diff i j).1 (Or.inr h6)
      · rw [(hdist_by_diff i j).2 h2345]; norm_num
    rw [heq, dist_self] at hpos
    norm_num at hpos
  · intro i j hij hji1 hij1
    have hd0 : i - j ≠ 0 := sub_ne_zero.mpr hij
    have hd1 : i - j ≠ 1 := by
      intro h
      apply hij1
      calc i = (i - j) + j := (sub_add_cancel i j).symm
        _ = 1 + j := by rw [h]
        _ = j + 1 := add_comm 1 j
    have hd6 : i - j ≠ 6 := by
      intro h
      apply hji1
      have h7 : (6 : Fin 7) + 1 = 0 := by decide
      have h1 : i + 1 - j = 0 := by
        rw [add_sub_right_comm, h, h7]
      exact (sub_eq_zero.mp h1).symm
    have h2345 : i - j = 2 ∨ i - j = 3 ∨ i - j = 4 ∨ i - j = 5 := by
      generalize h : i - j = d at hd0 hd1 hd6 ⊢
      fin_cases d
      · exact absurd rfl hd0
      · exact absurd rfl hd1
      · left; rfl
      · right; left; rfl
      · right; right; left; rfl
      · right; right; right; rfl
      · exact absurd rfl hd6
    have hsq := (hdist_by_diff i j).2 h2345
    nlinarith [dist_nonneg (x := φ i) (y := φ j)]

private lemma embed_four_of_four_regular_seven {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcard : Fintype.card V = 7) (hreg : ∀ v : V, G.degree v = 4) :
    ∃ f : V → ℝ^4, Function.Injective f ∧ ∀ u v : V, G.Adj u v → dist (f u) (f v) = 1 := by
  let H : SimpleGraph V := {
    Adj := fun u v => u ≠ v ∧ ¬ G.Adj u v
    symm := ⟨fun _ _ ⟨hne, hn⟩ => ⟨hne.symm, fun h => hn (G.symm.symm _ _ h)⟩⟩
    loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩
  }
  let _ : DecidableRel H.Adj := fun u v => show Decidable (u ≠ v ∧ ¬ G.Adj u v) from inferInstance
  have hHreg : ∀ v : V, H.degree v = 2 := by
    intro v
    rw [← H.card_neighborFinset_eq_degree]
    have hsub : G.neighborFinset v ⊆ Finset.univ.erase v := by
      intro w hw
      exact Finset.mem_erase.mpr ⟨(G.ne_of_adj ((SimpleGraph.mem_neighborFinset G v w).mp hw)).symm,
        Finset.mem_univ w⟩
    have heq : H.neighborFinset v = (Finset.univ.erase v) \ G.neighborFinset v := by
      ext w
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_sdiff, Finset.mem_erase,
        Finset.mem_univ, and_true, H]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, h2⟩, fun ⟨h1, h2⟩ => ⟨h1.symm, h2⟩⟩
    rw [heq, Finset.card_sdiff_of_subset hsub, Finset.card_erase_of_mem (Finset.mem_univ v),
      Finset.card_univ, hcard, G.card_neighborFinset_eq_degree, hreg v]
  have hH_other_nbr : ∀ x y : V, H.Adj x y → ∃ z : V, H.Adj x z ∧ z ≠ y := by
    intro x y hxy
    have hy_mem : y ∈ H.neighborFinset x := (SimpleGraph.mem_neighborFinset H x y).mpr hxy
    have hcard_er : ((H.neighborFinset x).erase y).card = 1 := by
      rw [Finset.card_erase_of_mem hy_mem, H.card_neighborFinset_eq_degree, hHreg x]
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < ((H.neighborFinset x).erase y).card)
    rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hz
    exact ⟨z, hz.2, hz.1⟩
  have hH_only_two : ∀ x y₁ y₂ z : V, y₁ ≠ y₂ → H.Adj x y₁ → H.Adj x y₂ → H.Adj x z →
      z = y₁ ∨ z = y₂ := by
    intro x y₁ y₂ z h12 h1 h2 hz
    have hsub : ({y₁, y₂} : Finset V) ⊆ H.neighborFinset x := by
      intro w hw
      rcases Finset.mem_insert.mp hw with hw1 | hw
      · rw [hw1]; exact (SimpleGraph.mem_neighborFinset H x y₁).mpr h1
      · rw [Finset.mem_singleton.mp hw]
        exact (SimpleGraph.mem_neighborFinset H x y₂).mpr h2
    have hcard_eq : ({y₁, y₂} : Finset V).card = (H.neighborFinset x).card := by
      rw [Finset.card_pair h12, H.card_neighborFinset_eq_degree, hHreg x]
    have heq : H.neighborFinset x = {y₁, y₂} := (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    have hz_mem : z ∈ ({y₁, y₂} : Finset V) := by
      rw [← heq]; exact (SimpleGraph.mem_neighborFinset H x z).mpr hz
    exact (Finset.mem_insert.mp hz_mem).imp_right Finset.mem_singleton.mp
  by_cases htri : ∃ a b c : V, H.Adj a b ∧ H.Adj b c ∧ H.Adj a c
  · obtain ⟨a, b, c, hab, hbc, hac⟩ := htri
    have hne_ab : a ≠ b := hab.1
    have hne_bc : b ≠ c := hbc.1
    have hne_ac : a ≠ c := hac.1
    let T : Finset V := {a, b, c}
    let U : Finset V := Finset.univ \ T
    have hcardT : T.card = 3 := by
      simp only [T]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp only [Finset.mem_singleton]; exact hne_bc
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hne_ab, hne_ac⟩
    have hcardU : U.card = 4 := by
      have hsum := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ T)
      rw [Finset.card_univ, hcard, hcardT] at hsum
      dsimp only [U]
      omega
    have hT_closed : ∀ x ∈ T, ∀ y : V, H.Adj x y → y ∈ T := by
      intro x hx y hxy
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with hx | hx | hx
      · rw [hx] at hxy
        rcases hH_only_two a b c y hne_bc hab hac hxy with rfl | rfl <;> tauto
      · rw [hx] at hxy
        rcases hH_only_two b a c y hne_ac (H.symm.symm _ _ hab) hbc hxy with rfl | rfl <;> tauto
      · rw [hx] at hxy
        rcases hH_only_two c a b y hne_ab (H.symm.symm _ _ hac) (H.symm.symm _ _ hbc) hxy with
          rfl | rfl <;> tauto
    have hU_uniq : ∀ u ∈ U, ∃! w : V, w ∈ U ∧ G.Adj u w := by
      intro u hu
      have hHu_sub : H.neighborFinset u ⊆ U.erase u := by
        intro w hw
        have huw : H.Adj u w := (SimpleGraph.mem_neighborFinset H u w).mp hw
        refine Finset.mem_erase.mpr ⟨huw.1.symm, Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, ?_⟩⟩
        intro hwT
        have huT : u ∈ T := hT_closed w hwT u (H.symm.symm _ _ huw)
        exact (Finset.mem_sdiff.mp hu).2 huT
      have hGu_eq : G.neighborFinset u ∩ U = (U.erase u) \ H.neighborFinset u := by
        ext w
        simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_sdiff,
          Finset.mem_erase, H]
        constructor
        · rintro ⟨hadj, hwU⟩
          exact ⟨⟨(G.ne_of_adj hadj).symm, hwU⟩, fun ⟨_, hn⟩ => hn hadj⟩
        · rintro ⟨⟨hne, hwU⟩, hnotH⟩
          refine ⟨?_, hwU⟩
          by_contra hn
          exact hnotH ⟨hne.symm, hn⟩
      have hGu_card : (G.neighborFinset u ∩ U).card = 1 := by
        rw [hGu_eq, Finset.card_sdiff_of_subset hHu_sub, Finset.card_erase_of_mem hu, hcardU,
          H.card_neighborFinset_eq_degree, hHreg u]
      obtain ⟨w₀, hw₀_eq⟩ := Finset.card_eq_one.mp hGu_card
      have hw₀_mem : w₀ ∈ G.neighborFinset u ∩ U := by rw [hw₀_eq]; exact mem_singleton_self w₀
      refine ⟨w₀, ⟨(Finset.mem_inter.mp hw₀_mem).2,
        (SimpleGraph.mem_neighborFinset G u w₀).mp (Finset.mem_inter.mp hw₀_mem).1⟩, ?_⟩
      intro w ⟨hwU, hadj⟩
      have hw_in : w ∈ G.neighborFinset u ∩ U :=
        Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G u w).mpr hadj, hwU⟩
      rw [hw₀_eq, Finset.mem_singleton] at hw_in
      exact hw_in
    obtain ⟨a₀, ha₀U⟩ := Finset.card_pos.mp (by omega : 0 < U.card)
    obtain ⟨a₁, ⟨ha₁U, hadj_a01⟩, ha₀_uniq⟩ := hU_uniq a₀ ha₀U
    have hne_a01 : a₀ ≠ a₁ := G.ne_of_adj hadj_a01
    have ha₁_uniq : ∀ w : V, w ∈ U → G.Adj a₁ w → w = a₀ := by
      obtain ⟨w₁, _, hw₁_uniq⟩ := hU_uniq a₁ ha₁U
      have h0 : a₀ = w₁ := hw₁_uniq a₀ ⟨ha₀U, G.symm.symm _ _ hadj_a01⟩
      intro w hwU hadj
      rw [hw₁_uniq w ⟨hwU, hadj⟩, h0]
    let U' : Finset V := (U.erase a₀).erase a₁
    have hcardU' : U'.card = 2 := by
      dsimp only [U']
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne_a01.symm, ha₁U⟩),
        Finset.card_erase_of_mem ha₀U, hcardU]
    obtain ⟨b₀, b₁, hne_b01, hU'_eq⟩ := Finset.card_eq_two.mp hcardU'
    have hb₀_mem : b₀ ∈ U' := by rw [hU'_eq]; simp
    have hb₁_mem : b₁ ∈ U' := by rw [hU'_eq]; simp
    have hb₀U : b₀ ∈ U := (Finset.mem_erase.mp (Finset.mem_erase.mp hb₀_mem).2).2
    have hb₁U : b₁ ∈ U := (Finset.mem_erase.mp (Finset.mem_erase.mp hb₁_mem).2).2
    have hne_b0a1 : b₀ ≠ a₁ := (Finset.mem_erase.mp hb₀_mem).1
    have hne_b0a0 : b₀ ≠ a₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hb₀_mem).2).1
    have hne_b1a1 : b₁ ≠ a₁ := (Finset.mem_erase.mp hb₁_mem).1
    have hne_b1a0 : b₁ ≠ a₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hb₁_mem).2).1
    have hU_mem_cases : ∀ u ∈ U, u = a₀ ∨ u = a₁ ∨ u = b₀ ∨ u = b₁ := by
      intro u hu
      by_cases h0 : u = a₀
      · exact Or.inl h0
      · by_cases h1 : u = a₁
        · exact Or.inr (Or.inl h1)
        · have hu' : u ∈ U' := Finset.mem_erase.mpr ⟨h1, Finset.mem_erase.mpr ⟨h0, hu⟩⟩
          rw [hU'_eq, Finset.mem_insert, Finset.mem_singleton] at hu'
          exact Or.inr (Or.inr hu')
    have hT_mem_cases : ∀ x ∈ T, x = a ∨ x = b ∨ x = c := by
      intro x hx
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
      exact hx
    have hT_no_G : ∀ x ∈ T, ∀ y ∈ T, ¬ G.Adj x y := by
      intro x hx y hy hadj
      rcases hT_mem_cases x hx with rfl | rfl | rfl <;>
        rcases hT_mem_cases y hy with rfl | rfl | rfl
      · exact G.loopless.irrefl _ hadj
      · exact hab.2 hadj
      · exact hac.2 hadj
      · exact hab.2 (G.symm.symm _ _ hadj)
      · exact G.loopless.irrefl _ hadj
      · exact hbc.2 hadj
      · exact hac.2 (G.symm.symm _ _ hadj)
      · exact hbc.2 (G.symm.symm _ _ hadj)
      · exact G.loopless.irrefl _ hadj
    obtain ⟨p, q, hp_inj, hq_inj, hpq_ne, hpq_dist, hp01, hp23⟩ := k2k2_join_i3_embed
    let idxU : V → Fin 4 := fun x =>
      if x = a₀ then 0 else if x = a₁ then 1 else if x = b₀ then 2 else 3
    let idxT : V → Fin 3 := fun x =>
      if x = a then 0 else if x = b then 1 else 2
    let f : V → ℝ^4 := fun x => if x ∈ T then q (idxT x) else p (idxU x)
    have hidxU_a0 : idxU a₀ = 0 := by simp [idxU]
    have hidxU_a1 : idxU a₁ = 1 := by simp [idxU, hne_a01.symm]
    have hidxU_b0 : idxU b₀ = 2 := by simp [idxU, hne_b0a0, hne_b0a1]
    have hidxU_b1 : idxU b₁ = 3 := by simp [idxU, hne_b1a0, hne_b1a1, hne_b01.symm]
    have hidxT_a : idxT a = 0 := by simp [idxT]
    have hidxT_b : idxT b = 1 := by simp [idxT, hne_ab.symm]
    have hidxT_c : idxT c = 2 := by simp [idxT, hne_ac.symm, hne_bc.symm]
    have hidxU_inj : ∀ u ∈ U, ∀ w ∈ U, idxU u = idxU w → u = w := by
      intro u hu w hw heq
      rcases hU_mem_cases u hu with hu | hu | hu | hu <;>
        rcases hU_mem_cases w hw with hw | hw | hw | hw <;>
        rw [hu, hw] at heq ⊢ <;>
        first
        | rfl
        | (simp only [hidxU_a0, hidxU_a1, hidxU_b0, hidxU_b1] at heq; exact absurd heq (by decide))
    have hidxT_inj : ∀ x ∈ T, ∀ y ∈ T, idxT x = idxT y → x = y := by
      intro x hx y hy heq
      rcases hT_mem_cases x hx with hx | hx | hx <;>
        rcases hT_mem_cases y hy with hy | hy | hy <;>
        rw [hx, hy] at heq ⊢ <;>
        first
        | rfl
        | (simp only [hidxT_a, hidxT_b, hidxT_c] at heq; exact absurd heq (by decide))
    refine ⟨f, ?_, ?_⟩
    · intro x y heq
      by_cases hx : x ∈ T <;> by_cases hy : y ∈ T
      · simp only [f, hx, hy, ↓reduceIte] at heq
        exact hidxT_inj x hx y hy (hq_inj heq)
      · simp only [f, hx, hy, ↓reduceIte] at heq
        exact False.elim (hpq_ne _ _ heq.symm)
      · simp only [f, hx, hy, ↓reduceIte] at heq
        exact False.elim (hpq_ne _ _ heq)
      · simp only [f, hx, hy, ↓reduceIte] at heq
        exact hidxU_inj x (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩)
          y (Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩) (hp_inj heq)
    · intro x y hadj
      by_cases hx : x ∈ T <;> by_cases hy : y ∈ T
      · exact False.elim (hT_no_G x hx y hy hadj)
      · simp only [f, hx, hy, ↓reduceIte]
        rw [dist_comm]
        exact hpq_dist _ _
      · simp only [f, hx, hy, ↓reduceIte]
        exact hpq_dist _ _
      · simp only [f, hx, hy, ↓reduceIte]
        have hxU : x ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩
        have hyU : y ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩
        rcases hU_mem_cases x hxU with hx0 | hx1 | hxb0 | hxb1
        · rw [hx0] at hadj ⊢
          have hy1 : y = a₁ := ha₀_uniq y ⟨hyU, hadj⟩
          rw [hy1, hidxU_a0, hidxU_a1]
          exact hp01
        · rw [hx1] at hadj ⊢
          have hy0 : y = a₀ := ha₁_uniq y hyU hadj
          rw [hy0, hidxU_a1, hidxU_a0, dist_comm]
          exact hp01
        · rw [hxb0] at hadj ⊢
          have hyb1 : y = b₁ := by
            rcases hU_mem_cases y hyU with hy | hy | hy | hy
            · rw [hy] at hadj
              exact False.elim (hne_b0a1 (ha₀_uniq b₀ ⟨hb₀U, G.symm.symm _ _ hadj⟩))
            · rw [hy] at hadj
              exact False.elim (hne_b0a0 (ha₁_uniq b₀ hb₀U (G.symm.symm _ _ hadj)))
            · rw [hy] at hadj
              exact False.elim (G.loopless.irrefl _ hadj)
            · exact hy
          rw [hyb1, hidxU_b0, hidxU_b1]
          exact hp23
        · rw [hxb1] at hadj ⊢
          have hyb0 : y = b₀ := by
            rcases hU_mem_cases y hyU with hy | hy | hy | hy
            · rw [hy] at hadj
              exact False.elim (hne_b1a1 (ha₀_uniq b₁ ⟨hb₁U, G.symm.symm _ _ hadj⟩))
            · rw [hy] at hadj
              exact False.elim (hne_b1a0 (ha₁_uniq b₁ hb₁U (G.symm.symm _ _ hadj)))
            · exact hy
            · rw [hy] at hadj
              exact False.elim (G.loopless.irrefl _ hadj)
          rw [hyb0, hidxU_b1, hidxU_b0, dist_comm]
          exact hp23
  · -- H is 2-regular and triangle-free on 7 vertices
    have hno_closed_ge4 : ∀ S : Finset V, 4 ≤ S.card → S.card ≤ 6 →
        (∀ x ∈ S, ∀ y : V, H.Adj x y → y ∈ S) → False := by
      intro S hS4 hS6 hSclosed
      let R : Finset V := Finset.univ \ S
      have hcardR : R.card = 7 - S.card := by
        have hsum := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
        rw [Finset.card_univ, hcard] at hsum
        dsimp only [R]
        omega
      have hR_sub : ∀ y ∈ R, H.neighborFinset y ⊆ R.erase y := by
        intro y hy w hw
        have hyw : H.Adj y w := (SimpleGraph.mem_neighborFinset H y w).mp hw
        refine Finset.mem_erase.mpr ⟨hyw.1.symm, Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, ?_⟩⟩
        intro hwS
        exact (Finset.mem_sdiff.mp hy).2 (hSclosed w hwS y (H.symm.symm _ _ hyw))
      obtain ⟨y₀, hy₀R⟩ := Finset.card_pos.mp (by omega : 0 < R.card)
      have hle := Finset.card_le_card (hR_sub y₀ hy₀R)
      rw [H.card_neighborFinset_eq_degree, hHreg y₀, Finset.card_erase_of_mem hy₀R] at hle
      have hR3 : R.card = 3 := by omega
      obtain ⟨r₀, r₁, r₂, hr01, hr02, hr12, hR_eq⟩ := Finset.card_eq_three.mp hR3
      have hr₀R : r₀ ∈ R := by rw [hR_eq]; simp
      have hr₁R : r₁ ∈ R := by rw [hR_eq]; simp
      have hr₂R : r₂ ∈ R := by rw [hR_eq]; simp
      have hnbr_eq : ∀ r ∈ R, H.neighborFinset r = R.erase r := fun r hr =>
        Finset.eq_of_subset_of_card_le (hR_sub r hr) (by
          rw [H.card_neighborFinset_eq_degree, hHreg r, Finset.card_erase_of_mem hr, hR3])
      have h01 : H.Adj r₀ r₁ := (SimpleGraph.mem_neighborFinset H r₀ r₁).mp (by
        rw [hnbr_eq r₀ hr₀R]; exact Finset.mem_erase.mpr ⟨hr01.symm, hr₁R⟩)
      have h12 : H.Adj r₁ r₂ := (SimpleGraph.mem_neighborFinset H r₁ r₂).mp (by
        rw [hnbr_eq r₁ hr₁R]; exact Finset.mem_erase.mpr ⟨hr12.symm, hr₂R⟩)
      have h02 : H.Adj r₀ r₂ := (SimpleGraph.mem_neighborFinset H r₀ r₂).mp (by
        rw [hnbr_eq r₀ hr₀R]; exact Finset.mem_erase.mpr ⟨hr02.symm, hr₂R⟩)
      exact htri ⟨r₀, r₁, r₂, h01, h12, h02⟩
    have hnonempty : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨x₀⟩ := hnonempty
    obtain ⟨x₁, hx₁_mem⟩ := Finset.card_pos.mp (by
      rw [H.card_neighborFinset_eq_degree, hHreg x₀]; omega : 0 < (H.neighborFinset x₀).card)
    have h01 : H.Adj x₀ x₁ := (SimpleGraph.mem_neighborFinset H x₀ x₁).mp hx₁_mem
    have hne01 : x₀ ≠ x₁ := h01.1
    obtain ⟨x₂, h12, hne20⟩ := hH_other_nbr x₁ x₀ (H.symm.symm _ _ h01)
    have hne12 : x₁ ≠ x₂ := h12.1
    have hna02 : ¬ H.Adj x₀ x₂ := fun h => htri ⟨x₀, x₁, x₂, h01, h12, h⟩
    obtain ⟨x₃, h23, hne31⟩ := hH_other_nbr x₂ x₁ (H.symm.symm _ _ h12)
    have hne23 : x₂ ≠ x₃ := h23.1
    have hne30 : x₃ ≠ x₀ := fun h => hna02 (h ▸ H.symm.symm _ _ h23)
    have hna03 : ¬ H.Adj x₀ x₃ := by
      intro h03
      let S : Finset V := {x₀, x₁, x₂, x₃}
      have hS4 : S.card = 4 := by
        simp only [S]
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp only [Finset.mem_singleton]; exact hne23
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hne12, hne31.symm⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hne01, hne20.symm, hne30.symm⟩
      apply hno_closed_ge4 S (by omega) (by omega)
      intro x hx y hxy
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with hx | hx | hx | hx
      · rw [hx] at hxy
        rcases hH_only_two x₀ x₁ x₃ y hne31.symm h01 h03 hxy with hy | hy <;> simp [hy]
      · rw [hx] at hxy
        rcases hH_only_two x₁ x₀ x₂ y hne20.symm (H.symm.symm _ _ h01) h12 hxy with
          hy | hy <;> simp [hy]
      · rw [hx] at hxy
        rcases hH_only_two x₂ x₁ x₃ y hne31.symm (H.symm.symm _ _ h12) h23 hxy with
          hy | hy <;> simp [hy]
      · rw [hx] at hxy
        rcases hH_only_two x₃ x₂ x₀ y hne20 (H.symm.symm _ _ h23) (H.symm.symm _ _ h03) hxy with
          hy | hy <;> simp [hy]
    obtain ⟨x₄, h34, hne42⟩ := hH_other_nbr x₃ x₂ (H.symm.symm _ _ h23)
    have hne34 : x₃ ≠ x₄ := h34.1
    have hne40 : x₄ ≠ x₀ := fun h => hna03 (h ▸ H.symm.symm _ _ h34)
    have hne41 : x₄ ≠ x₁ := by
      intro h
      have h13 : H.Adj x₁ x₃ := h ▸ H.symm.symm _ _ h34
      rcases hH_only_two x₁ x₀ x₂ x₃ hne20.symm (H.symm.symm _ _ h01) h12 h13 with h' | h'
      · exact hne30 h'
      · exact hne23 h'.symm
    have hna04 : ¬ H.Adj x₀ x₄ := by
      intro h04
      let S : Finset V := {x₀, x₁, x₂, x₃, x₄}
      have hS5 : S.card = 5 := by
        simp only [S]
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp only [Finset.mem_singleton]; exact hne34
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hne23, hne42.symm⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hne12, hne31.symm, hne41.symm⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hne01, hne20.symm, hne30.symm, hne40.symm⟩
      apply hno_closed_ge4 S (by omega) (by omega)
      intro x hx y hxy
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with hx | hx | hx | hx | hx
      · rw [hx] at hxy
        rcases hH_only_two x₀ x₁ x₄ y hne41.symm h01 h04 hxy with hy | hy <;> simp [hy]
      · rw [hx] at hxy
        rcases hH_only_two x₁ x₀ x₂ y hne20.symm (H.symm.symm _ _ h01) h12 hxy with
          hy | hy <;> simp [hy]
      · rw [hx] at hxy
        rcases hH_only_two x₂ x₁ x₃ y hne31.symm (H.symm.symm _ _ h12) h23 hxy with
          hy | hy <;> simp [hy]
      · rw [hx] at hxy
        rcases hH_only_two x₃ x₂ x₄ y hne42.symm (H.symm.symm _ _ h23) h34 hxy with
          hy | hy <;> simp [hy]
      · rw [hx] at hxy
        rcases hH_only_two x₄ x₃ x₀ y hne30 (H.symm.symm _ _ h34) (H.symm.symm _ _ h04) hxy with
          hy | hy <;> simp [hy]
    obtain ⟨x₅, h45, hne53⟩ := hH_other_nbr x₄ x₃ (H.symm.symm _ _ h34)
    have hne45 : x₄ ≠ x₅ := h45.1
    have hne50 : x₅ ≠ x₀ := fun h => hna04 (h ▸ H.symm.symm _ _ h45)
    have hne51 : x₅ ≠ x₁ := by
      intro h
      have h14 : H.Adj x₁ x₄ := h ▸ H.symm.symm _ _ h45
      rcases hH_only_two x₁ x₀ x₂ x₄ hne20.symm (H.symm.symm _ _ h01) h12 h14 with h' | h'
      · exact hne40 h'
      · exact hne42 h'
    have hne52 : x₅ ≠ x₂ := by
      intro h
      have h24 : H.Adj x₂ x₄ := h ▸ H.symm.symm _ _ h45
      rcases hH_only_two x₂ x₁ x₃ x₄ hne31.symm (H.symm.symm _ _ h12) h23 h24 with h' | h'
      · exact hne41 h'
      · exact hne34 h'.symm
    have hna05 : ¬ H.Adj x₀ x₅ := by
      intro h05
      let S : Finset V := {x₀, x₁, x₂, x₃, x₄, x₅}
      have hS6 : S.card = 6 := by
        simp only [S]
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp only [Finset.mem_singleton]; exact hne45
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hne34, hne53.symm⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hne23, hne42.symm, hne52.symm⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hne12, hne31.symm, hne41.symm, hne51.symm⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hne01, hne20.symm, hne30.symm, hne40.symm, hne50.symm⟩
      apply hno_closed_ge4 S (by omega) (by omega)
      intro x hx y hxy
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with hx | hx | hx | hx | hx | hx
      · rw [hx] at hxy
        rcases hH_only_two x₀ x₁ x₅ y hne51.symm h01 h05 hxy with hy | hy <;> simp [hy]
      · rw [hx] at hxy
        rcases hH_only_two x₁ x₀ x₂ y hne20.symm (H.symm.symm _ _ h01) h12 hxy with
          hy | hy <;> simp [hy]
      · rw [hx] at hxy
        rcases hH_only_two x₂ x₁ x₃ y hne31.symm (H.symm.symm _ _ h12) h23 hxy with
          hy | hy <;> simp [hy]
      · rw [hx] at hxy
        rcases hH_only_two x₃ x₂ x₄ y hne42.symm (H.symm.symm _ _ h23) h34 hxy with
          hy | hy <;> simp [hy]
      · rw [hx] at hxy
        rcases hH_only_two x₄ x₃ x₅ y hne53.symm (H.symm.symm _ _ h34) h45 hxy with
          hy | hy <;> simp [hy]
      · rw [hx] at hxy
        rcases hH_only_two x₅ x₄ x₀ y hne40 (H.symm.symm _ _ h45) (H.symm.symm _ _ h05) hxy with
          hy | hy <;> simp [hy]
    obtain ⟨x₆, h56, hne64⟩ := hH_other_nbr x₅ x₄ (H.symm.symm _ _ h45)
    have hne56 : x₅ ≠ x₆ := h56.1
    have hne60 : x₆ ≠ x₀ := fun h => hna05 (h ▸ H.symm.symm _ _ h56)
    have hne61 : x₆ ≠ x₁ := by
      intro h
      have h15 : H.Adj x₁ x₅ := h ▸ H.symm.symm _ _ h56
      rcases hH_only_two x₁ x₀ x₂ x₅ hne20.symm (H.symm.symm _ _ h01) h12 h15 with h' | h'
      · exact hne50 h'
      · exact hne52 h'
    have hne62 : x₆ ≠ x₂ := by
      intro h
      have h25 : H.Adj x₂ x₅ := h ▸ H.symm.symm _ _ h56
      rcases hH_only_two x₂ x₁ x₃ x₅ hne31.symm (H.symm.symm _ _ h12) h23 h25 with h' | h'
      · exact hne51 h'
      · exact hne53 h'
    have hne63 : x₆ ≠ x₃ := by
      intro h
      have h35 : H.Adj x₃ x₅ := h ▸ H.symm.symm _ _ h56
      rcases hH_only_two x₃ x₂ x₄ x₅ hne42.symm (H.symm.symm _ _ h23) h34 h35 with h' | h'
      · exact hne52 h'
      · exact hne45 h'.symm
    let seq : Fin 7 → V := ![x₀, x₁, x₂, x₃, x₄, x₅, x₆]
    have hseq_inj : Function.Injective seq := by
      intro i j heq
      fin_cases i <;> fin_cases j <;>
        first
        | rfl
        | (dsimp only [seq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at heq;
           first | exact absurd heq hne01 | exact absurd heq.symm hne01
                 | exact absurd heq hne20 | exact absurd heq.symm hne20
                 | exact absurd heq hne30 | exact absurd heq.symm hne30
                 | exact absurd heq hne40 | exact absurd heq.symm hne40
                 | exact absurd heq hne50 | exact absurd heq.symm hne50
                 | exact absurd heq hne60 | exact absurd heq.symm hne60
                 | exact absurd heq hne12 | exact absurd heq.symm hne12
                 | exact absurd heq hne31 | exact absurd heq.symm hne31
                 | exact absurd heq hne41 | exact absurd heq.symm hne41
                 | exact absurd heq hne51 | exact absurd heq.symm hne51
                 | exact absurd heq hne61 | exact absurd heq.symm hne61
                 | exact absurd heq hne23 | exact absurd heq.symm hne23
                 | exact absurd heq hne42 | exact absurd heq.symm hne42
                 | exact absurd heq hne52 | exact absurd heq.symm hne52
                 | exact absurd heq hne62 | exact absurd heq.symm hne62
                 | exact absurd heq hne34 | exact absurd heq.symm hne34
                 | exact absurd heq hne53 | exact absurd heq.symm hne53
                 | exact absurd heq hne63 | exact absurd heq.symm hne63
                 | exact absurd heq hne45 | exact absurd heq.symm hne45
                 | exact absurd heq hne64 | exact absurd heq.symm hne64
                 | exact absurd heq hne56 | exact absurd heq.symm hne56)
    have hseq_bij : Function.Bijective seq :=
      (Fintype.bijective_iff_injective_and_card seq).mpr ⟨hseq_inj, by rw [Fintype.card_fin, hcard]⟩
    let e : Fin 7 ≃ V := Equiv.ofBijective seq hseq_bij
    have h60 : H.Adj x₆ x₀ := by
      obtain ⟨z, h0z, hz1⟩ := hH_other_nbr x₀ x₁ h01
      obtain ⟨k, hk⟩ := hseq_bij.2 z
      rw [← hk] at h0z hz1
      fin_cases k
      · exact False.elim (H.loopless.irrefl _ h0z)
      · exact False.elim (hz1 rfl)
      · exact False.elim (hna02 h0z)
      · exact False.elim (hna03 h0z)
      · exact False.elim (hna04 h0z)
      · exact False.elim (hna05 h0z)
      · exact H.symm.symm _ _ h0z
    have hcycle : ∀ i : Fin 7, H.Adj (e i) (e (i + 1)) := by
      intro i
      fin_cases i
      · exact h01
      · exact h12
      · exact h23
      · exact h34
      · exact h45
      · exact h56
      · exact h60
    obtain ⟨φ, hφ_inj, hφ_dist⟩ := c7_compl_embed
    refine ⟨φ ∘ e.symm, hφ_inj.comp e.symm.injective, ?_⟩
    intro u v hadj
    let i : Fin 7 := e.symm u
    let j : Fin 7 := e.symm v
    have hadj' : G.Adj (e i) (e j) := by simp only [i, j, Equiv.apply_symm_apply]; exact hadj
    have hij : i ≠ j := fun h => G.ne_of_adj hadj' (congrArg e h)
    have hji1 : j ≠ i + 1 := fun h => by
      rw [h] at hadj'
      exact (hcycle i).2 hadj'
    have hij1 : i ≠ j + 1 := fun h => by
      rw [h] at hadj'
      exact (hcycle j).2 (G.symm.symm _ _ hadj')
    exact hφ_dist i j hij hji1 hij1

private lemma embed_four_of_card_edges_le_fourteen :
    ∀ (n : ℕ) {V : Type} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [_hdec : DecidableRel G.Adj],
      Fintype.card V = n → G.edgeFinset.card ≤ 14 →
      ∃ f : V → ℝ^4, Function.Injective f ∧ ∀ u v : V, G.Adj u v → dist (f u) (f v) = 1 := by
  intro n
  induction n with
  | zero =>
    intro V _ _ G _ hcard _
    have : IsEmpty V := Fintype.card_eq_zero_iff.mp hcard
    exact ⟨fun v => isEmptyElim v, fun u => isEmptyElim u, fun u => isEmptyElim u⟩
  | succ k ih =>
    intro V _ _ G _ hcard hedges
    by_cases hdeg0 : ∃ v : V, G.degree v = 0
    · obtain ⟨v, hv0⟩ := hdeg0
      let V' := {x : V // x ≠ v}
      let G' : SimpleGraph V' := {
        Adj := fun x y => G.Adj x.1 y.1
        symm := ⟨fun _ _ h => G.symm.symm _ _ h⟩
        loopless := ⟨fun x h => G.loopless.irrefl x.1 h⟩
      }
      let hdec' : DecidableRel G'.Adj :=
        fun x y => show Decidable (G.Adj x.1 y.1) from inferInstance
      have hcard' : Fintype.card V' = k := by rw [card_subtype_ne, hcard]; omega
      have hedges' : G'.edgeFinset.card ≤ 14 := by
        have hsub : G'.edgeFinset.image (Sym2.map Subtype.val) ⊆ G.edgeFinset := by
          intro e he
          rw [Finset.mem_image] at he
          obtain ⟨e', he', rfl⟩ := he
          induction e' using Sym2.ind with
          | _ x y =>
            simp only [Sym2.map_mk, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he' ⊢
            exact he'
        have hle : G'.edgeFinset.card ≤ G.edgeFinset.card := by
          calc G'.edgeFinset.card
              = (G'.edgeFinset.image (Sym2.map Subtype.val)).card :=
                (Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective)).symm
            _ ≤ G.edgeFinset.card := Finset.card_le_card hsub
        omega
      obtain ⟨f', hf'_inj, hf'_dist⟩ := ih G' (_hdec := hdec') hcard' hedges'
      obtain ⟨p, _, hp_not⟩ :=
        exists_unit_neighbor_one_avoiding 0 (Set.range f') (Set.finite_range f')
      let f : V → ℝ^4 := fun x => if hx : x = v then p else f' ⟨x, hx⟩
      refine ⟨f, ?_, ?_⟩
      · intro x y heq
        by_cases hx : x = v <;> by_cases hy : y = v
        · exact hx.trans hy.symm
        · simp only [f, hx, hy, ↓reduceDIte] at heq
          exact False.elim (hp_not ⟨⟨y, hy⟩, heq.symm⟩)
        · simp only [f, hx, hy, ↓reduceDIte] at heq
          exact False.elim (hp_not ⟨⟨x, hx⟩, heq⟩)
        · simp only [f, hx, hy, ↓reduceDIte] at heq
          exact congrArg Subtype.val (hf'_inj heq)
      · intro x y hadj
        have hx : x ≠ v := by
          intro hxv
          subst hxv
          have hpos : 0 < (G.neighborFinset x).card :=
            Finset.card_pos.mpr ⟨y, (SimpleGraph.mem_neighborFinset G x y).mpr hadj⟩
          rw [G.card_neighborFinset_eq_degree] at hpos
          omega
        have hy : y ≠ v := by
          intro hyv
          subst hyv
          have hpos : 0 < (G.neighborFinset y).card :=
            Finset.card_pos.mpr ⟨x, (SimpleGraph.mem_neighborFinset G y x).mpr (G.symm.symm _ _ hadj)⟩
          rw [G.card_neighborFinset_eq_degree] at hpos
          omega
        simp only [f, hx, hy, ↓reduceDIte]
        exact hf'_dist ⟨x, hx⟩ ⟨y, hy⟩ hadj
    · by_cases hdeg1 : ∃ v : V, G.degree v = 1
      · obtain ⟨v, hv1⟩ := hdeg1
        rw [← G.card_neighborFinset_eq_degree, Finset.card_eq_one] at hv1
        obtain ⟨u, hu_eq⟩ := hv1
        have hadj_vu : G.Adj v u :=
          (SimpleGraph.mem_neighborFinset G v u).mp (by rw [hu_eq]; exact mem_singleton_self u)
        have huv : u ≠ v := (G.ne_of_adj hadj_vu).symm
        have hnbr : ∀ w : V, G.Adj v w → w = u := fun w hw =>
          Finset.mem_singleton.mp (by rw [← hu_eq]; exact (SimpleGraph.mem_neighborFinset G v w).mpr hw)
        let V' := {x : V // x ≠ v}
        let G' : SimpleGraph V' := {
          Adj := fun x y => G.Adj x.1 y.1
          symm := ⟨fun _ _ h => G.symm.symm _ _ h⟩
          loopless := ⟨fun x h => G.loopless.irrefl x.1 h⟩
        }
        let hdec' : DecidableRel G'.Adj :=
          fun x y => show Decidable (G.Adj x.1 y.1) from inferInstance
        have hcard' : Fintype.card V' = k := by rw [card_subtype_ne, hcard]; omega
        have hedges' : G'.edgeFinset.card ≤ 14 := by
          have hsub : G'.edgeFinset.image (Sym2.map Subtype.val) ⊆ G.edgeFinset := by
            intro e he
            rw [Finset.mem_image] at he
            obtain ⟨e', he', rfl⟩ := he
            induction e' using Sym2.ind with
            | _ x y =>
              simp only [Sym2.map_mk, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he' ⊢
              exact he'
          have hle : G'.edgeFinset.card ≤ G.edgeFinset.card := by
            calc G'.edgeFinset.card
                = (G'.edgeFinset.image (Sym2.map Subtype.val)).card :=
                  (Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective)).symm
              _ ≤ G.edgeFinset.card := Finset.card_le_card hsub
          omega
        obtain ⟨f', hf'_inj, hf'_dist⟩ := ih G' (_hdec := hdec') hcard' hedges'
        obtain ⟨p, hp_dist, hp_not⟩ :=
          exists_unit_neighbor_one_avoiding (f' ⟨u, huv⟩) (Set.range f') (Set.finite_range f')
        let f : V → ℝ^4 := fun x => if hx : x = v then p else f' ⟨x, hx⟩
        refine ⟨f, ?_, ?_⟩
        · intro x y heq
          by_cases hx : x = v <;> by_cases hy : y = v
          · exact hx.trans hy.symm
          · simp only [f, hx, hy, ↓reduceDIte] at heq
            exact False.elim (hp_not ⟨⟨y, hy⟩, heq.symm⟩)
          · simp only [f, hx, hy, ↓reduceDIte] at heq
            exact False.elim (hp_not ⟨⟨x, hx⟩, heq⟩)
          · simp only [f, hx, hy, ↓reduceDIte] at heq
            exact congrArg Subtype.val (hf'_inj heq)
        · intro x y hadj
          by_cases hx : x = v
          · subst hx
            have hyu : y = u := hnbr y hadj
            subst hyu
            simp only [f, ↓reduceDIte, huv]
            exact hp_dist
          · by_cases hy : y = v
            · subst hy
              have hxu : x = u := hnbr x (G.symm.symm _ _ hadj)
              subst hxu
              simp only [f, ↓reduceDIte, huv]
              rw [dist_comm]
              exact hp_dist
            · simp only [f, hx, hy, ↓reduceDIte]
              exact hf'_dist ⟨x, hx⟩ ⟨y, hy⟩ hadj
      · by_cases hdeg2 : ∃ v : V, G.degree v = 2
        · obtain ⟨v, hv2⟩ := hdeg2
          rw [← G.card_neighborFinset_eq_degree, Finset.card_eq_two] at hv2
          obtain ⟨u₁, u₂, hu12, hu_eq⟩ := hv2
          have hadj1 : G.Adj v u₁ := (SimpleGraph.mem_neighborFinset G v u₁).mp (by rw [hu_eq]; simp)
          have hadj2 : G.Adj v u₂ := (SimpleGraph.mem_neighborFinset G v u₂).mp (by rw [hu_eq]; simp)
          have hu1v : u₁ ≠ v := (G.ne_of_adj hadj1).symm
          have hu2v : u₂ ≠ v := (G.ne_of_adj hadj2).symm
          have hnbr : ∀ w : V, G.Adj v w → w = u₁ ∨ w = u₂ := fun w hw => by
            have hm : w ∈ ({u₁, u₂} : Finset V) := by
              rw [← hu_eq]; exact (SimpleGraph.mem_neighborFinset G v w).mpr hw
            exact (Finset.mem_insert.mp hm).imp_right Finset.mem_singleton.mp
          let V' := {x : V // x ≠ v}
          let G' : SimpleGraph V' := {
            Adj := fun x y => G.Adj x.1 y.1 ∨ (x.1 = u₁ ∧ y.1 = u₂) ∨ (x.1 = u₂ ∧ y.1 = u₁)
            symm := ⟨fun x y h => by
              rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Or.inl (G.symm.symm _ _ h)
              · exact Or.inr (Or.inr ⟨h2, h1⟩)
              · exact Or.inr (Or.inl ⟨h2, h1⟩)⟩
            loopless := ⟨fun x h => by
              rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact G.loopless.irrefl x.1 h
              · exact hu12 (h1.symm.trans h2)
              · exact hu12 (h2.symm.trans h1)⟩
          }
          let hdec' : DecidableRel G'.Adj := fun x y =>
            show Decidable (G.Adj x.1 y.1 ∨ (x.1 = u₁ ∧ y.1 = u₂) ∨ (x.1 = u₂ ∧ y.1 = u₁)) from
              inferInstance
          have hcard' : Fintype.card V' = k := by rw [card_subtype_ne, hcard]; omega
          have hedges' : G'.edgeFinset.card ≤ 14 := by
            let E_no_v : Finset (Sym2 V) := G.edgeFinset.filter (fun e => v ∉ e)
            have hsub1 : G'.edgeFinset.image (Sym2.map Subtype.val) ⊆
                insert s(u₁, u₂) E_no_v := by
              intro e he
              rw [Finset.mem_image] at he
              obtain ⟨e', he', rfl⟩ := he
              induction e' using Sym2.ind with
              | _ x y =>
                rw [Sym2.map_mk]
                simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he'
                rcases he' with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
                · apply Finset.mem_insert_of_mem
                  rw [Finset.mem_filter]
                  refine ⟨SimpleGraph.mem_edgeFinset.mpr h, ?_⟩
                  intro hmem
                  rcases Sym2.mem_iff.mp hmem with h1 | h2
                  · exact x.2 h1.symm
                  · exact y.2 h2.symm
                · rw [h1, h2]; exact Finset.mem_insert_self _ _
                · rw [h1, h2, Sym2.eq_swap]; exact Finset.mem_insert_self _ _
            have hle1 : G'.edgeFinset.card ≤ E_no_v.card + 1 := by
              calc G'.edgeFinset.card
                  = (G'.edgeFinset.image (Sym2.map Subtype.val)).card :=
                    (Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective)).symm
                _ ≤ (insert s(u₁, u₂) E_no_v).card := Finset.card_le_card hsub1
                _ ≤ E_no_v.card + 1 := Finset.card_insert_le _ _
            have hne12 : s(v, u₁) ≠ s(v, u₂) := by
              intro heq
              have hm : u₁ ∈ s(v, u₂) := heq ▸ Sym2.mem_mk_right v u₁
              rcases Sym2.mem_iff.mp hm with h1 | h2
              · exact hu1v h1
              · exact hu12 h2
            have hnot1 : s(v, u₁) ∉ E_no_v := by
              simp only [E_no_v, Finset.mem_filter, not_and]
              intro _ h; exact h (Sym2.mem_mk_left v u₁)
            have hnot2 : s(v, u₂) ∉ E_no_v := by
              simp only [E_no_v, Finset.mem_filter, not_and]
              intro _ h; exact h (Sym2.mem_mk_left v u₂)
            have hsub2 : insert s(v, u₁) (insert s(v, u₂) E_no_v) ⊆ G.edgeFinset := by
              intro e he
              rcases Finset.mem_insert.mp he with rfl | he
              · exact SimpleGraph.mem_edgeFinset.mpr hadj1
              · rcases Finset.mem_insert.mp he with rfl | he
                · exact SimpleGraph.mem_edgeFinset.mpr hadj2
                · exact (Finset.mem_filter.mp he).1
            have hle2 : E_no_v.card + 2 ≤ G.edgeFinset.card := by
              have hnot1' : s(v, u₁) ∉ insert s(v, u₂) E_no_v := by
                rw [Finset.mem_insert]; push Not; exact ⟨hne12, hnot1⟩
              calc E_no_v.card + 2
                  = (insert s(v, u₂) E_no_v).card + 1 := by rw [Finset.card_insert_of_notMem hnot2]
                _ = (insert s(v, u₁) (insert s(v, u₂) E_no_v)).card :=
                    (Finset.card_insert_of_notMem hnot1').symm
                _ ≤ G.edgeFinset.card := Finset.card_le_card hsub2
            omega
          obtain ⟨f', hf'_inj, hf'_dist⟩ := ih G' (_hdec := hdec') hcard' hedges'
          have hdist12 : dist (f' ⟨u₁, hu1v⟩) (f' ⟨u₂, hu2v⟩) = 1 :=
            hf'_dist ⟨u₁, hu1v⟩ ⟨u₂, hu2v⟩ (Or.inr (Or.inl ⟨rfl, rfl⟩))
          obtain ⟨p, hp1, hp2, hp_not⟩ :=
            exists_common_unit_neighbor_two_avoiding (f' ⟨u₁, hu1v⟩) (f' ⟨u₂, hu2v⟩) hdist12
              (Set.range f') (Set.finite_range f')
          let f : V → ℝ^4 := fun x => if hx : x = v then p else f' ⟨x, hx⟩
          refine ⟨f, ?_, ?_⟩
          · intro x y heq
            by_cases hx : x = v <;> by_cases hy : y = v
            · exact hx.trans hy.symm
            · simp only [f, hx, hy, ↓reduceDIte] at heq
              exact False.elim (hp_not ⟨⟨y, hy⟩, heq.symm⟩)
            · simp only [f, hx, hy, ↓reduceDIte] at heq
              exact False.elim (hp_not ⟨⟨x, hx⟩, heq⟩)
            · simp only [f, hx, hy, ↓reduceDIte] at heq
              exact congrArg Subtype.val (hf'_inj heq)
          · intro x y hadj
            by_cases hx : x = v
            · subst hx
              rcases hnbr y hadj with rfl | rfl
              · simp only [f, ↓reduceDIte, hu1v]; exact hp1
              · simp only [f, ↓reduceDIte, hu2v]; exact hp2
            · by_cases hy : y = v
              · subst hy
                rcases hnbr x (G.symm.symm _ _ hadj) with rfl | rfl
                · simp only [f, ↓reduceDIte, hu1v]; rw [dist_comm]; exact hp1
                · simp only [f, ↓reduceDIte, hu2v]; rw [dist_comm]; exact hp2
              · simp only [f, hx, hy, ↓reduceDIte]
                exact hf'_dist ⟨x, hx⟩ ⟨y, hy⟩ (Or.inl hadj)
        · by_cases hdeg3 : ∃ v : V, G.degree v = 3
          · obtain ⟨v, hv3⟩ := hdeg3
            rw [← G.card_neighborFinset_eq_degree, Finset.card_eq_three] at hv3
            obtain ⟨u₁, u₂, u₃, hu12, hu13, hu23, hu_eq⟩ := hv3
            have hadj1 : G.Adj v u₁ := (SimpleGraph.mem_neighborFinset G v u₁).mp (by rw [hu_eq]; simp)
            have hadj2 : G.Adj v u₂ := (SimpleGraph.mem_neighborFinset G v u₂).mp (by rw [hu_eq]; simp)
            have hadj3 : G.Adj v u₃ := (SimpleGraph.mem_neighborFinset G v u₃).mp (by rw [hu_eq]; simp)
            have hu1v : u₁ ≠ v := (G.ne_of_adj hadj1).symm
            have hu2v : u₂ ≠ v := (G.ne_of_adj hadj2).symm
            have hu3v : u₃ ≠ v := (G.ne_of_adj hadj3).symm
            have hnbr : ∀ w : V, G.Adj v w → w = u₁ ∨ w = u₂ ∨ w = u₃ := fun w hw => by
              have hm : w ∈ ({u₁, u₂, u₃} : Finset V) := by
                rw [← hu_eq]; exact (SimpleGraph.mem_neighborFinset G v w).mpr hw
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm
              exact hm
            let N3 : Finset V := {u₁, u₂, u₃}
            let V' := {x : V // x ≠ v}
            let G' : SimpleGraph V' := {
              Adj := fun x y => G.Adj x.1 y.1 ∨ (x.1 ≠ y.1 ∧ x.1 ∈ N3 ∧ y.1 ∈ N3)
              symm := ⟨fun x y h => by
                rcases h with h | ⟨hne, hx, hy⟩
                · exact Or.inl (G.symm.symm _ _ h)
                · exact Or.inr ⟨hne.symm, hy, hx⟩⟩
              loopless := ⟨fun x h => by
                rcases h with h | ⟨hne, _, _⟩
                · exact G.loopless.irrefl x.1 h
                · exact hne rfl⟩
            }
            let hdec' : DecidableRel G'.Adj := fun x y =>
              show Decidable (G.Adj x.1 y.1 ∨ (x.1 ≠ y.1 ∧ x.1 ∈ N3 ∧ y.1 ∈ N3)) from inferInstance
            have hcard' : Fintype.card V' = k := by rw [card_subtype_ne, hcard]; omega
            have hedges' : G'.edgeFinset.card ≤ 14 := by
              let E_no_v : Finset (Sym2 V) := G.edgeFinset.filter (fun e => v ∉ e)
              let E_add : Finset (Sym2 V) :=
                insert s(u₁, u₂) (insert s(u₁, u₃) (insert s(u₂, u₃) E_no_v))
              have hsub1 : G'.edgeFinset.image (Sym2.map Subtype.val) ⊆ E_add := by
                intro e he
                rw [Finset.mem_image] at he
                obtain ⟨e', he', rfl⟩ := he
                induction e' using Sym2.ind with
                | _ x y =>
                  rw [Sym2.map_mk]
                  simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he'
                  rcases he' with h | ⟨hne, hx, hy⟩
                  · apply Finset.mem_insert_of_mem
                    apply Finset.mem_insert_of_mem
                    apply Finset.mem_insert_of_mem
                    rw [Finset.mem_filter]
                    refine ⟨SimpleGraph.mem_edgeFinset.mpr h, ?_⟩
                    intro hmem
                    rcases Sym2.mem_iff.mp hmem with h1 | h2
                    · exact x.2 h1.symm
                    · exact y.2 h2.symm
                  · simp only [N3, Finset.mem_insert, Finset.mem_singleton] at hx hy
                    rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;>
                      first
                      | exact absurd (hx.trans hy.symm) hne
                      | (rw [hx, hy]; simp only [E_add, Finset.mem_insert]; tauto)
                      | (rw [hx, hy, Sym2.eq_swap]; simp only [E_add, Finset.mem_insert]; tauto)
              have hle1 : G'.edgeFinset.card ≤ E_no_v.card + 3 := by
                calc G'.edgeFinset.card
                    = (G'.edgeFinset.image (Sym2.map Subtype.val)).card :=
                      (Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective)).symm
                  _ ≤ E_add.card := Finset.card_le_card hsub1
                  _ ≤ (insert s(u₁, u₃) (insert s(u₂, u₃) E_no_v)).card + 1 :=
                      Finset.card_insert_le _ _
                  _ ≤ ((insert s(u₂, u₃) E_no_v).card + 1) + 1 :=
                      Nat.add_le_add_right (Finset.card_insert_le _ _) 1
                  _ ≤ ((E_no_v.card + 1) + 1) + 1 :=
                      Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) 1
                  _ = E_no_v.card + 3 := by omega
              have hne_e : ∀ a b : V, a ≠ v → a ≠ b → s(v, a) ≠ s(v, b) := by
                intro a b hav hab heq
                have hm : a ∈ s(v, b) := heq ▸ Sym2.mem_mk_right v a
                rcases Sym2.mem_iff.mp hm with h1 | h2
                · exact hav h1
                · exact hab h2
              have hnot_v : ∀ a : V, s(v, a) ∉ E_no_v := by
                intro a
                simp only [E_no_v, Finset.mem_filter, not_and]
                intro _ h; exact h (Sym2.mem_mk_left v a)
              have hsub2 : insert s(v, u₁) (insert s(v, u₂) (insert s(v, u₃) E_no_v)) ⊆
                  G.edgeFinset := by
                intro e he
                rcases Finset.mem_insert.mp he with rfl | he
                · exact SimpleGraph.mem_edgeFinset.mpr hadj1
                · rcases Finset.mem_insert.mp he with rfl | he
                  · exact SimpleGraph.mem_edgeFinset.mpr hadj2
                  · rcases Finset.mem_insert.mp he with rfl | he
                    · exact SimpleGraph.mem_edgeFinset.mpr hadj3
                    · exact (Finset.mem_filter.mp he).1
              have hle2 : E_no_v.card + 3 ≤ G.edgeFinset.card := by
                have hnot2' : s(v, u₂) ∉ insert s(v, u₃) E_no_v := by
                  rw [Finset.mem_insert]; push Not; exact ⟨hne_e u₂ u₃ hu2v hu23, hnot_v u₂⟩
                have hnot1' : s(v, u₁) ∉ insert s(v, u₂) (insert s(v, u₃) E_no_v) := by
                  rw [Finset.mem_insert, Finset.mem_insert]; push Not
                  exact ⟨hne_e u₁ u₂ hu1v hu12, hne_e u₁ u₃ hu1v hu13, hnot_v u₁⟩
                calc E_no_v.card + 3
                    = (insert s(v, u₃) E_no_v).card + 2 := by
                      rw [Finset.card_insert_of_notMem (hnot_v u₃)]
                  _ = (insert s(v, u₂) (insert s(v, u₃) E_no_v)).card + 1 := by
                      rw [Finset.card_insert_of_notMem hnot2']
                  _ = (insert s(v, u₁) (insert s(v, u₂) (insert s(v, u₃) E_no_v))).card :=
                      (Finset.card_insert_of_notMem hnot1').symm
                  _ ≤ G.edgeFinset.card := Finset.card_le_card hsub2
              omega
            obtain ⟨f', hf'_inj, hf'_dist⟩ := ih G' (_hdec := hdec') hcard' hedges'
            have hdist12 : dist (f' ⟨u₁, hu1v⟩) (f' ⟨u₂, hu2v⟩) = 1 :=
              hf'_dist ⟨u₁, hu1v⟩ ⟨u₂, hu2v⟩ (Or.inr ⟨hu12, by simp [N3], by simp [N3]⟩)
            have hdist13 : dist (f' ⟨u₁, hu1v⟩) (f' ⟨u₃, hu3v⟩) = 1 :=
              hf'_dist ⟨u₁, hu1v⟩ ⟨u₃, hu3v⟩ (Or.inr ⟨hu13, by simp [N3], by simp [N3]⟩)
            have hdist23 : dist (f' ⟨u₂, hu2v⟩) (f' ⟨u₃, hu3v⟩) = 1 :=
              hf'_dist ⟨u₂, hu2v⟩ ⟨u₃, hu3v⟩ (Or.inr ⟨hu23, by simp [N3], by simp [N3]⟩)
            obtain ⟨p, hp1, hp2, hp3, hp_not⟩ :=
              exists_common_unit_neighbor_three_avoiding
                (f' ⟨u₁, hu1v⟩) (f' ⟨u₂, hu2v⟩) (f' ⟨u₃, hu3v⟩)
                hdist12 hdist13 hdist23 (Set.range f') (Set.finite_range f')
            let f : V → ℝ^4 := fun x => if hx : x = v then p else f' ⟨x, hx⟩
            refine ⟨f, ?_, ?_⟩
            · intro x y heq
              by_cases hx : x = v <;> by_cases hy : y = v
              · exact hx.trans hy.symm
              · simp only [f, hx, hy, ↓reduceDIte] at heq
                exact False.elim (hp_not ⟨⟨y, hy⟩, heq.symm⟩)
              · simp only [f, hx, hy, ↓reduceDIte] at heq
                exact False.elim (hp_not ⟨⟨x, hx⟩, heq⟩)
              · simp only [f, hx, hy, ↓reduceDIte] at heq
                exact congrArg Subtype.val (hf'_inj heq)
            · intro x y hadj
              by_cases hx : x = v
              · subst hx
                rcases hnbr y hadj with rfl | rfl | rfl
                · simp only [f, ↓reduceDIte, hu1v]; exact hp1
                · simp only [f, ↓reduceDIte, hu2v]; exact hp2
                · simp only [f, ↓reduceDIte, hu3v]; exact hp3
              · by_cases hy : y = v
                · subst hy
                  rcases hnbr x (G.symm.symm _ _ hadj) with rfl | rfl | rfl
                  · simp only [f, ↓reduceDIte, hu1v]; rw [dist_comm]; exact hp1
                  · simp only [f, ↓reduceDIte, hu2v]; rw [dist_comm]; exact hp2
                  · simp only [f, ↓reduceDIte, hu3v]; rw [dist_comm]; exact hp3
                · simp only [f, hx, hy, ↓reduceDIte]
                  exact hf'_dist ⟨x, hx⟩ ⟨y, hy⟩ (Or.inl hadj)
          · -- Every vertex has degree at least 4
            have hdeg_ge4 : ∀ v : V, 4 ≤ G.degree v := by
              intro v
              have h0 : G.degree v ≠ 0 := fun h => hdeg0 ⟨v, h⟩
              have h1 : G.degree v ≠ 1 := fun h => hdeg1 ⟨v, h⟩
              have h2 : G.degree v ≠ 2 := fun h => hdeg2 ⟨v, h⟩
              have h3 : G.degree v ≠ 3 := fun h => hdeg3 ⟨v, h⟩
              omega
            have hsum_ge : 4 * (k + 1) ≤ 2 * G.edgeFinset.card := by
              calc 4 * (k + 1)
                  = ∑ _v : V, 4 := by rw [Finset.sum_const, Finset.card_univ, hcard]; ring
                _ ≤ ∑ v : V, G.degree v := Finset.sum_le_sum (fun v _ => hdeg_ge4 v)
                _ = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges
            by_cases hk6 : k + 1 ≤ 6
            · exact embed_four_of_card_le_six G (by omega) hedges
            · have hk7 : Fintype.card V = 7 := by omega
              have hreg : ∀ v : V, G.degree v = 4 := by
                intro v
                by_contra hne
                have hge5 : 5 ≤ G.degree v := by have := hdeg_ge4 v; omega
                have hsplit :=
                  Finset.add_sum_erase Finset.univ (fun w : V => G.degree w) (Finset.mem_univ v)
                have herase : 4 * 6 ≤ ∑ w ∈ Finset.univ.erase v, G.degree w := by
                  calc 4 * 6
                      = ∑ _w ∈ Finset.univ.erase v, 4 := by
                        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ v),
                          Finset.card_univ, hk7]
                        norm_num
                    _ ≤ ∑ w ∈ Finset.univ.erase v, G.degree w :=
                        Finset.sum_le_sum (fun w _ => hdeg_ge4 w)
                have htot : ∑ w : V, G.degree w = 2 * G.edgeFinset.card :=
                  G.sum_degrees_eq_twice_card_edges
                omega
              exact embed_four_of_four_regular_seven G hk7 hreg

end DimFiveMinEdgesHelpers

variable {V : Type*}

theorem erdos_1007.variants.dimension_five :
    IsLeast {m | ∃ (n : ℕ) (G : SimpleGraph (Fin n)), G.HasDimension 5 ∧ G.edgeSet.ncard = m}
      15 := by
  refine ⟨⟨6, SimpleGraph.completeGraph (Fin 6),
    erdos_1007.variants.dimension_five_extremal.1⟩, ?_⟩
  rintro m ⟨n, G, hdim, rfl⟩
  have hdim' : IsLeast {k | ∃ f : Fin n → ℝ^k, Function.Injective f ∧
      ∀ u v : Fin n, G.Adj u v → dist (f u) (f v) = 1} 5 := hdim
  by_contra hlt
  push Not at hlt
  classical
  have hedges : G.edgeFinset.card ≤ 14 := by
    have hcard_eq : G.edgeSet.ncard = G.edgeFinset.card := by
      rw [Set.ncard_eq_toFinset_card']
      rfl
    omega
  have hembed4 := embed_four_of_card_edges_le_fourteen n G (Fintype.card_fin n) hedges
  have h54 : 5 ≤ 4 := hdim'.2 hembed4
  omega

end OpenProofs.Erdos1007
