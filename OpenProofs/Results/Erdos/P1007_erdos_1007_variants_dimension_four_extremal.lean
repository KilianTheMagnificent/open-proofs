import FormalConjectures.ErdosProblems.«1007»
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# `Erdos1007.erdos_1007.variants.dimension_four_extremal`

Upstream: `Erdos1007.erdos_1007.variants.dimension_four_extremal` (category research solved), `FormalConjectures/ErdosProblems/1007.lean` line 64.
Proof idea: Let `G` be a simple graph on `Fin n` with `9` edges, no isolated vertices, and dimension `4` (so `G` has no unit-distance embedding in `ℝ^3`). Every finite graph with at most `8` edges embeds in `ℝ^3` by induction on `|V|`: vertices of degree `0`, `1`, or `2` are deleted (for degree `2`, adding an edge between the two neighbors so the edge count decreases by at least `1`) and re-placed on a circle avoiding the finite image, while graphs of minimum degree at least `3` and at most `9` edges have at most `5` vertices if `|E| ≤ 8` (and any graph on at most `5` vertices with at most `9` edges embeds into the triangular bipyramid `K_5 - e` in `ℝ^3`). Applying the same degree-`1` and degree-`2` reductions to `G` shows every vertex of `G` has degree at least `3`, so `3n ≤ 2|E| = 18` gives `n ≤ 6`; since `n ≤ 5` would embed into `K_5 - e`, we must have `n = 6` and `G` is `3`-regular. If `G` contains a triangle `T`, each vertex of `T` has a unique neighbor in `V \ T`, and each vertex of `V \ T` has at least one neighbor in `T` (as it has at most `2` neighbors in `V \ T`), yielding a bijection between `T` and `V \ T` along which `G` embeds into a unit triangular prism in `ℝ^3`, contradicting `G.HasDimension 4`. Hence `G` is triangle-free; taking the neighborhood `B` of vertex `0` and its complement `A` gives two independent sets of size `3` with every vertex of `A` adjacent to every vertex of `B`, establishing `G ≃g completeBipartiteGraph (Fin 3) (Fin 3)`.
-/

open Finset
open scoped EuclideanGeometry RealInnerProductSpace
open Erdos1007

namespace OpenProofs.Erdos1007

section DimFourExtremalHelpers

private lemma inner_fin3 (a b : ℝ^3) :
    ⟪a, b⟫ = a.ofLp 0 * b.ofLp 0 + a.ofLp 1 * b.ofLp 1 + a.ofLp 2 * b.ofLp 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private lemma card_subtype_ne {V : Type} [Fintype V] [DecidableEq V] (v : V) :
    Fintype.card {x : V // x ≠ v} = Fintype.card V - 1 := by
  have heq : (Finset.univ.filter (fun x : V => x ≠ v)) = Finset.univ.erase v := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
  rw [Fintype.card_subtype, heq, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]

private lemma exists_common_unit_neighbor_avoiding (p₁ p₂ : ℝ^3) (h12 : dist p₁ p₂ = 1)
    (s : Set (ℝ^3)) (hs : s.Finite) :
    ∃ p : ℝ^3, dist p p₁ = 1 ∧ dist p p₂ = 1 ∧ p ∉ s := by
  let d : ℝ^3 := p₂ - p₁
  have hd_norm : ‖d‖ = 1 := by
    rw [show ‖d‖ = dist p₂ p₁ from (dist_eq_norm p₂ p₁).symm, dist_comm]
    exact h12
  have hd_sq : d.ofLp 0 ^ 2 + d.ofLp 1 ^ 2 + d.ofLp 2 ^ 2 = 1 := by
    have h1 : ⟪d, d⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hd_norm, one_pow]
    rw [inner_fin3] at h1
    linarith
  have hframe : ∃ e₁ e₂ : ℝ^3,
      ⟪d, e₁⟫ = 0 ∧ ⟪d, e₂⟫ = 0 ∧ ⟪e₁, e₂⟫ = 0 ∧ ⟪e₁, e₁⟫ = 1 ∧ ⟪e₂, e₂⟫ = 1 := by
    let x := d.ofLp 0
    let y := d.ofLp 1
    let z := d.ofLp 2
    by_cases hxy : x ^ 2 + y ^ 2 = 0
    · have hx0 : d.ofLp 0 = 0 := by dsimp only [x, y] at hxy; nlinarith
      have hy0 : d.ofLp 1 = 0 := by dsimp only [x, y] at hxy; nlinarith
      refine ⟨WithLp.toLp 2 ![1, 0, 0], WithLp.toLp 2 ![0, 1, 0], ?_, ?_, ?_, ?_, ?_⟩ <;>
        (rw [inner_fin3]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val];
         nlinarith [hx0, hy0])
    · have hxy_pos : 0 < x ^ 2 + y ^ 2 := by
        have hnn : 0 ≤ x ^ 2 + y ^ 2 := by positivity
        exact lt_of_le_of_ne hnn (Ne.symm hxy)
      let r := Real.sqrt (x ^ 2 + y ^ 2)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr hxy_pos
      have hr_ne : r ≠ 0 := ne_of_gt hr_pos
      have hr2 : r ^ 2 = d.ofLp 0 ^ 2 + d.ofLp 1 ^ 2 := Real.sq_sqrt (le_of_lt hxy_pos)
      refine ⟨WithLp.toLp 2 ![-y / r, x / r, 0],
              WithLp.toLp 2 ![-x * z / r, -y * z / r, r], ?_, ?_, ?_, ?_, ?_⟩
      · rw [inner_fin3]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, x, y]
        field_simp [hr_ne]
        ring
      · rw [inner_fin3]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, x, y, z]
        field_simp [hr_ne]
        rw [hr2]
        ring
      · rw [inner_fin3]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, x, y, z]
        field_simp [hr_ne]
        ring
      · rw [inner_fin3]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, x, y]
        field_simp [hr_ne]
        nlinarith [hr2]
      · rw [inner_fin3]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, x, y, z]
        field_simp [hr_ne]
        nlinarith [hr2, hd_sq]
  obtain ⟨e₁, e₂, hde1, hde2, he12, he11, he22⟩ := hframe
  have hdd : ⟪d, d⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hd_norm, one_pow]
  have he1d : ⟪e₁, d⟫ = 0 := by rw [real_inner_comm]; exact hde1
  have he2d : ⟪e₂, d⟫ = 0 := by rw [real_inner_comm]; exact hde2
  have he21 : ⟪e₂, e₁⟫ = 0 := by rw [real_inner_comm]; exact he12
  let m : ℝ^3 := (1 / 2 : ℝ) • (p₁ + p₂)
  let c : ℝ → ℝ := fun q => (1 - q ^ 2) / (1 + q ^ 2)
  let sf : ℝ → ℝ := fun q => (2 * q) / (1 + q ^ 2)
  let r3 : ℝ := Real.sqrt 3 / 2
  have hr3_sq : r3 ^ 2 = 3 / 4 := by
    simp only [r3, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  have hr3_ne : r3 ≠ 0 := by
    simp only [r3]
    have hpos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    positivity
  have hcs_sq : ∀ q : ℝ, c q ^ 2 + sf q ^ 2 = 1 := by
    intro q
    have hden : 1 + q ^ 2 ≠ 0 := by positivity
    simp only [c, sf]
    field_simp [hden]
    ring
  let γ : ℝ → ℝ^3 := fun q => m + (r3 * c q) • e₁ + (r3 * sf q) • e₂
  have hnorm_onb : ∀ α β δ : ℝ, ‖α • d + β • e₁ + δ • e₂‖ ^ 2 = α ^ 2 + β ^ 2 + δ ^ 2 := by
    intro α β δ
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hdd, he11, he22, hde1, hde2, he1d, he2d, he12, he21]
    ring
  have hdist1 : ∀ q : ℝ, dist (γ q) p₁ = 1 := by
    intro q
    have hsub : γ q - p₁ = (1 / 2 : ℝ) • d + (r3 * c q) • e₁ + (r3 * sf q) • e₂ := by
      have hmp : m - p₁ = (1 / 2 : ℝ) • d := by
        simp only [m, d, smul_add, smul_sub]
        ext i
        simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      calc γ q - p₁ = (m - p₁) + (r3 * c q) • e₁ + (r3 * sf q) • e₂ := by simp only [γ]; abel
        _ = (1 / 2 : ℝ) • d + (r3 * c q) • e₁ + (r3 * sf q) • e₂ := by rw [hmp]
    have hsq : dist (γ q) p₁ ^ 2 = 1 := by
      rw [dist_eq_norm, hsub, hnorm_onb]
      have h1 := hcs_sq q
      nlinarith [hr3_sq]
    nlinarith [dist_nonneg (x := γ q) (y := p₁)]
  have hdist2 : ∀ q : ℝ, dist (γ q) p₂ = 1 := by
    intro q
    have hsub : γ q - p₂ = (-(1 / 2 : ℝ)) • d + (r3 * c q) • e₁ + (r3 * sf q) • e₂ := by
      have hmp : m - p₂ = (-(1 / 2 : ℝ)) • d := by
        simp only [m, d, smul_add, smul_sub]
        ext i
        simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      calc γ q - p₂ = (m - p₂) + (r3 * c q) • e₁ + (r3 * sf q) • e₂ := by simp only [γ]; abel
        _ = (-(1 / 2 : ℝ)) • d + (r3 * c q) • e₁ + (r3 * sf q) • e₂ := by rw [hmp]
    have hsq : dist (γ q) p₂ ^ 2 = 1 := by
      rw [dist_eq_norm, hsub, hnorm_onb]
      have h1 := hcs_sq q
      nlinarith [hr3_sq]
    nlinarith [dist_nonneg (x := γ q) (y := p₂)]
  have hγ_inj : Function.Injective γ := by
    intro q₁ q₂ heq
    have hsub_eq : (r3 * c q₁) • e₁ + (r3 * sf q₁) • e₂ =
        (r3 * c q₂) • e₁ + (r3 * sf q₂) • e₂ := by
      have h := congrArg (fun x => x - m) heq
      have h1 : ∀ q, γ q - m = (r3 * c q) • e₁ + (r3 * sf q) • e₂ := fun q => by
        simp only [γ]; abel
      rw [h1 q₁, h1 q₂] at h
      exact h
    have hc_eq : c q₁ = c q₂ := by
      have h := congrArg (fun x => ⟪x, e₁⟫) hsub_eq
      simp only [inner_add_left, real_inner_smul_left, he11, he21, mul_one, mul_zero,
        add_zero] at h
      exact mul_left_cancel₀ hr3_ne h
    have hs_eq : sf q₁ = sf q₂ := by
      have h := congrArg (fun x => ⟪x, e₂⟫) hsub_eq
      simp only [inner_add_left, real_inner_smul_left, he12, he22, mul_one, mul_zero,
        zero_add] at h
      exact mul_left_cancel₀ hr3_ne h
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
  exact ⟨γ q, hdist1 q, hdist2 q, hp⟩

private lemma exists_unit_neighbor_avoiding (p₁ : ℝ^3) (s : Set (ℝ^3)) (hs : s.Finite) :
    ∃ p : ℝ^3, dist p p₁ = 1 ∧ p ∉ s := by
  let p₂ : ℝ^3 := p₁ + WithLp.toLp 2 ![1, 0, 0]
  have h12 : dist p₁ p₂ = 1 := by
    have hsq : dist p₁ p₂ ^ 2 = 1 := by
      rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, inner_fin3]
      simp only [p₂, PiLp.sub_apply, PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      ring
    nlinarith [dist_nonneg (x := p₁) (y := p₂)]
  obtain ⟨p, hp1, _, hps⟩ := exists_common_unit_neighbor_avoiding p₁ p₂ h12 s hs
  exact ⟨p, hp1, hps⟩

private lemma bipyramid_embed :
    ∃ pts : Fin 5 → ℝ^3, Function.Injective pts ∧
      ∀ i j : Fin 5, i ≠ j → ¬ (i = 3 ∧ j = 4) → ¬ (i = 4 ∧ j = 3) →
        dist (pts i) (pts j) = 1 := by
  let s3 : ℝ := Real.sqrt 3
  let h : ℝ := Real.sqrt (2 / 3)
  have hs3_sq : s3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hh_sq : h ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
  have hh_pos : 0 < h := Real.sqrt_pos.mpr (by norm_num)
  let mk3 : ℝ → ℝ → ℝ → ℝ^3 := fun x0 x1 x2 => WithLp.toLp 2 ![x0, x1, x2]
  let pts : Fin 5 → ℝ^3
    | ⟨0, _⟩ => mk3 (-(1 / 2)) (-(s3 / 6)) 0
    | ⟨1, _⟩ => mk3 (1 / 2) (-(s3 / 6)) 0
    | ⟨2, _⟩ => mk3 0 (s3 / 3) 0
    | ⟨3, _⟩ => mk3 0 0 h
    | ⟨4, _⟩ => mk3 0 0 (-h)
  have hdist_mk3 : ∀ a0 a1 a2 b0 b1 b2 : ℝ,
      dist (mk3 a0 a1 a2) (mk3 b0 b1 b2) ^ 2 =
        (a0 - b0) ^ 2 + (a1 - b1) ^ 2 + (a2 - b2) ^ 2 := by
    intro a0 a1 a2 b0 b1 b2
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three]
    simp only [mk3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Real.dist_eq, sq_abs]
  have hdist : ∀ i j : Fin 5, i ≠ j → ¬ (i = 3 ∧ j = 4) → ¬ (i = 4 ∧ j = 3) →
      dist (pts i) (pts j) = 1 := by
    intro i j hij h34 h43
    have hsq : dist (pts i) (pts j) ^ 2 = 1 := by
      fin_cases i <;> fin_cases j <;>
        first
        | exact absurd rfl hij
        | exact absurd ⟨rfl, rfl⟩ h34
        | exact absurd ⟨rfl, rfl⟩ h43
        | (dsimp only [pts]; rw [hdist_mk3]; nlinarith [hs3_sq, hh_sq])
    nlinarith [dist_nonneg (x := pts i) (y := pts j)]
  refine ⟨pts, ?_, hdist⟩
  intro i j heq
  by_contra hij
  by_cases h34 : i = 3 ∧ j = 4
  · rcases h34 with ⟨rfl, rfl⟩
    have h2 := congrArg (fun x : ℝ^3 => x.ofLp 2) heq
    simp only [pts, mk3, Matrix.cons_val] at h2
    linarith
  · by_cases h43 : i = 4 ∧ j = 3
    · rcases h43 with ⟨rfl, rfl⟩
      have h2 := congrArg (fun x : ℝ^3 => x.ofLp 2) heq
      simp only [pts, mk3, Matrix.cons_val] at h2
      linarith
    · have h1 := hdist i j hij h34 h43
      rw [heq, dist_self] at h1
      norm_num at h1

private lemma triangular_prism_embed :
    ∃ (bot top : Fin 3 → ℝ^3),
      (∀ i j : Fin 3, bot i ≠ top j) ∧
      Function.Injective bot ∧
      Function.Injective top ∧
      (∀ i j : Fin 3, i ≠ j → dist (bot i) (bot j) = 1) ∧
      (∀ i j : Fin 3, i ≠ j → dist (top i) (top j) = 1) ∧
      (∀ i : Fin 3, dist (bot i) (top i) = 1) := by
  let s3 : ℝ := Real.sqrt 3
  have hs3_sq : s3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  let mk3 : ℝ → ℝ → ℝ → ℝ^3 := fun x0 x1 x2 => WithLp.toLp 2 ![x0, x1, x2]
  let bot : Fin 3 → ℝ^3
    | ⟨0, _⟩ => mk3 0 0 0
    | ⟨1, _⟩ => mk3 1 0 0
    | ⟨2, _⟩ => mk3 (1 / 2) (s3 / 2) 0
  let top : Fin 3 → ℝ^3
    | ⟨0, _⟩ => mk3 0 0 1
    | ⟨1, _⟩ => mk3 1 0 1
    | ⟨2, _⟩ => mk3 (1 / 2) (s3 / 2) 1
  have hdist_mk3 : ∀ a0 a1 a2 b0 b1 b2 : ℝ,
      dist (mk3 a0 a1 a2) (mk3 b0 b1 b2) ^ 2 =
        (a0 - b0) ^ 2 + (a1 - b1) ^ 2 + (a2 - b2) ^ 2 := by
    intro a0 a1 a2 b0 b1 b2
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three]
    simp only [mk3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Real.dist_eq, sq_abs]
  have hbot_dist : ∀ i j : Fin 3, i ≠ j → dist (bot i) (bot j) = 1 := by
    intro i j hij
    have hsq : dist (bot i) (bot j) ^ 2 = 1 := by
      fin_cases i <;> fin_cases j <;>
        first
        | exact absurd rfl hij
        | (dsimp only [bot]; rw [hdist_mk3]; nlinarith [hs3_sq])
    nlinarith [dist_nonneg (x := bot i) (y := bot j)]
  have htop_dist : ∀ i j : Fin 3, i ≠ j → dist (top i) (top j) = 1 := by
    intro i j hij
    have hsq : dist (top i) (top j) ^ 2 = 1 := by
      fin_cases i <;> fin_cases j <;>
        first
        | exact absurd rfl hij
        | (dsimp only [top]; rw [hdist_mk3]; nlinarith [hs3_sq])
    nlinarith [dist_nonneg (x := top i) (y := top j)]
  have hbt_dist : ∀ i : Fin 3, dist (bot i) (top i) = 1 := by
    intro i
    have hsq : dist (bot i) (top i) ^ 2 = 1 := by
      fin_cases i <;> (dsimp only [bot, top]; rw [hdist_mk3]; norm_num)
    nlinarith [dist_nonneg (x := bot i) (y := top i)]
  have hbt_ne : ∀ i j : Fin 3, bot i ≠ top j := by
    intro i j heq
    have h2 := congrArg (fun x : ℝ^3 => x.ofLp 2) heq
    fin_cases i <;> fin_cases j <;>
      (dsimp only [bot, top, mk3, Matrix.cons_val] at h2; norm_num at h2)
  have hbot_inj : Function.Injective bot := by
    intro i j heq
    by_contra hij
    have h1 := hbot_dist i j hij
    rw [heq, dist_self] at h1
    norm_num at h1
  have htop_inj : Function.Injective top := by
    intro i j heq
    by_contra hij
    have h1 := htop_dist i j hij
    rw [heq, dist_self] at h1
    norm_num at h1
  exact ⟨bot, top, hbt_ne, hbot_inj, htop_inj, hbot_dist, htop_dist, hbt_dist⟩

private lemma embed_three_of_card_le_five {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcard : Fintype.card V ≤ 5) (hedges : G.edgeFinset.card ≤ 9) :
    ∃ f : V → ℝ^3, Function.Injective f ∧ ∀ u v : V, G.Adj u v → dist (f u) (f v) = 1 := by
  obtain ⟨pts, hpts_inj, hpts_dist⟩ := bipyramid_embed
  by_cases hk4 : Fintype.card V ≤ 4
  · let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    let idx : V → Fin 5 := fun x => ⟨(e x).val, by omega⟩
    have hidx_inj : Function.Injective idx := fun x y hxy =>
      e.injective (Fin.ext (Fin.mk.inj hxy))
    refine ⟨pts ∘ idx, hpts_inj.comp hidx_inj, ?_⟩
    intro x y hadj
    have hxy : idx x ≠ idx y := fun h => G.ne_of_adj hadj (hidx_inj h)
    have hx_lt : (idx x).val < 4 := by
      have := (e x).isLt
      dsimp only [idx]
      omega
    have hy_lt : (idx y).val < 4 := by
      have := (e y).isLt
      dsimp only [idx]
      omega
    exact hpts_dist (idx x) (idx y) hxy
      (fun ⟨_, h4⟩ => by rw [h4] at hy_lt; omega)
      (fun ⟨h4, _⟩ => by rw [h4] at hx_lt; omega)
  · have hk5 : Fintype.card V = 5 := by omega
    have hnonadj : ∃ a b : V, a ≠ b ∧ ¬ G.Adj a b := by
      by_contra hall
      push Not at hall
      have hdeg4 : ∀ v : V, G.degree v = 4 := by
        intro v
        rw [← G.card_neighborFinset_eq_degree]
        have heq : G.neighborFinset v = Finset.univ.erase v := by
          ext w
          simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, and_true]
          exact ⟨fun h => (G.ne_of_adj h).symm, fun h => hall v w h.symm⟩
        rw [heq, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hk5]
      have h20 : 2 * G.edgeFinset.card = 20 := by
        rw [← G.sum_degrees_eq_twice_card_edges]
        calc ∑ v : V, G.degree v
            = ∑ _v : V, 4 := Finset.sum_congr rfl (fun v _ => hdeg4 v)
          _ = 20 := by rw [Finset.sum_const, Finset.card_univ, hk5]; norm_num
      omega
    obtain ⟨a, b, hab, hnadj⟩ := hnonadj
    let W := {x : V // x ≠ a ∧ x ≠ b}
    have hcardW : Fintype.card W = 3 := by
      have heq_set : (Finset.univ.filter (fun x : V => x ≠ a ∧ x ≠ b)) =
          (Finset.univ.erase a).erase b := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
        tauto
      rw [Fintype.card_subtype, heq_set,
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
        Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, hk5]
    let e : W ≃ Fin 3 := Fintype.equivFinOfCardEq hcardW
    let idx : V → Fin 5 := fun x =>
      if h1 : x = a then 3
      else if h2 : x = b then 4
      else ⟨(e ⟨x, h1, h2⟩).val, by omega⟩
    have hidx_a : idx a = 3 := by simp only [idx, ↓reduceDIte]
    have hidx_b : idx b = 4 := by simp only [idx, hab.symm, ↓reduceDIte]
    have hidx_other : ∀ (x : V) (h1 : x ≠ a) (h2 : x ≠ b),
        idx x = ⟨(e ⟨x, h1, h2⟩).val, by omega⟩ := fun x h1 h2 => by
      simp only [idx, h1, h2, ↓reduceDIte]
    have hidx_lt3 : ∀ x : V, x ≠ a → x ≠ b → (idx x).val < 3 := by
      intro x h1 h2
      rw [hidx_other x h1 h2]
      exact (e ⟨x, h1, h2⟩).isLt
    have hidx_eq3 : ∀ x : V, idx x = 3 → x = a := by
      intro x hx
      by_contra h1
      by_cases h2 : x = b
      · rw [h2, hidx_b] at hx
        exact absurd hx (by decide)
      · have hlt := hidx_lt3 x h1 h2
        rw [hx] at hlt
        omega
    have hidx_eq4 : ∀ x : V, idx x = 4 → x = b := by
      intro x hx
      by_contra h2
      by_cases h1 : x = a
      · rw [h1, hidx_a] at hx
        exact absurd hx (by decide)
      · have hlt := hidx_lt3 x h1 h2
        rw [hx] at hlt
        omega
    have hidx_inj : Function.Injective idx := by
      intro x y heq
      by_cases hx1 : x = a
      · rw [hx1, hidx_a] at heq
        exact hx1.trans (hidx_eq3 y heq.symm).symm
      · by_cases hx2 : x = b
        · rw [hx2, hidx_b] at heq
          exact hx2.trans (hidx_eq4 y heq.symm).symm
        · have hy1 : y ≠ a := fun h => by
            rw [h, hidx_a] at heq
            exact hx1 (hidx_eq3 x heq)
          have hy2 : y ≠ b := fun h => by
            rw [h, hidx_b] at heq
            exact hx2 (hidx_eq4 x heq)
          rw [hidx_other x hx1 hx2, hidx_other y hy1 hy2] at heq
          exact congrArg Subtype.val (e.injective (Fin.ext (Fin.mk.inj heq)))
    refine ⟨pts ∘ idx, hpts_inj.comp hidx_inj, ?_⟩
    intro x y hadj
    apply hpts_dist (idx x) (idx y) (fun h => G.ne_of_adj hadj (hidx_inj h))
    · rintro ⟨hx3, hy4⟩
      rw [hidx_eq3 x hx3, hidx_eq4 y hy4] at hadj
      exact hnadj hadj
    · rintro ⟨hx4, hy3⟩
      rw [hidx_eq4 x hx4, hidx_eq3 y hy3] at hadj
      exact hnadj (G.symm.symm _ _ hadj)

private lemma reduce_deg_zero {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (hv0 : G.degree v = 0) :
    ∃ (G' : SimpleGraph {x : V // x ≠ v}) (_ : DecidableRel G'.Adj),
      G'.edgeFinset.card ≤ G.edgeFinset.card ∧
      ((∃ f' : {x : V // x ≠ v} → ℝ^3, Function.Injective f' ∧
          ∀ x y, G'.Adj x y → dist (f' x) (f' y) = 1) →
       ∃ f : V → ℝ^3, Function.Injective f ∧
          ∀ x y, G.Adj x y → dist (f x) (f y) = 1) := by
  let V' := {x : V // x ≠ v}
  let G' : SimpleGraph V' := {
    Adj := fun x y => G.Adj x.1 y.1
    symm := ⟨fun _ _ h => G.symm.symm _ _ h⟩
    loopless := ⟨fun x h => G.loopless.irrefl x.1 h⟩
  }
  let hdec' : DecidableRel G'.Adj := fun x y => show Decidable (G.Adj x.1 y.1) from inferInstance
  refine ⟨G', hdec', ?_, ?_⟩
  · have hsub : G'.edgeFinset.image (Sym2.map Subtype.val) ⊆ G.edgeFinset := by
      intro e he
      rw [Finset.mem_image] at he
      obtain ⟨e', he', rfl⟩ := he
      induction e' using Sym2.ind with
      | _ x y =>
        simp only [Sym2.map_mk, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he' ⊢
        exact he'
    calc G'.edgeFinset.card
        = (G'.edgeFinset.image (Sym2.map Subtype.val)).card :=
          (Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective)).symm
      _ ≤ G.edgeFinset.card := Finset.card_le_card hsub
  · rintro ⟨f', hf'_inj, hf'_dist⟩
    obtain ⟨p, _, hp_not⟩ := exists_unit_neighbor_avoiding 0 (Set.range f') (Set.finite_range f')
    let f : V → ℝ^3 := fun x => if hx : x = v then p else f' ⟨x, hx⟩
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
        have hmem : y ∈ G.neighborFinset x := (SimpleGraph.mem_neighborFinset G x y).mpr hadj
        have hpos : 0 < (G.neighborFinset x).card := Finset.card_pos.mpr ⟨y, hmem⟩
        rw [← G.card_neighborFinset_eq_degree] at hv0
        omega
      have hy : y ≠ v := by
        intro hyv
        subst hyv
        have hmem : x ∈ G.neighborFinset y :=
          (SimpleGraph.mem_neighborFinset G y x).mpr (G.symm.symm _ _ hadj)
        have hpos : 0 < (G.neighborFinset y).card := Finset.card_pos.mpr ⟨x, hmem⟩
        rw [← G.card_neighborFinset_eq_degree] at hv0
        omega
      simp only [f, hx, hy, ↓reduceDIte]
      exact hf'_dist ⟨x, hx⟩ ⟨y, hy⟩ hadj

private lemma reduce_deg_one {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (hv1 : G.degree v = 1) :
    ∃ (G' : SimpleGraph {x : V // x ≠ v}) (_ : DecidableRel G'.Adj),
      G'.edgeFinset.card + 1 ≤ G.edgeFinset.card ∧
      ((∃ f' : {x : V // x ≠ v} → ℝ^3, Function.Injective f' ∧
          ∀ x y, G'.Adj x y → dist (f' x) (f' y) = 1) →
       ∃ f : V → ℝ^3, Function.Injective f ∧
          ∀ x y, G.Adj x y → dist (f x) (f y) = 1) := by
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
  let hdec' : DecidableRel G'.Adj := fun x y => show Decidable (G.Adj x.1 y.1) from inferInstance
  refine ⟨G', hdec', ?_, ?_⟩
  · have hsub : G'.edgeFinset.image (Sym2.map Subtype.val) ⊆ G.edgeFinset.erase s(v, u) := by
      intro e he
      rw [Finset.mem_image] at he
      obtain ⟨e', he', rfl⟩ := he
      induction e' using Sym2.ind with
      | _ x y =>
        rw [Sym2.map_mk, Finset.mem_erase]
        refine ⟨?_, ?_⟩
        · intro heq
          have hv_mem : v ∈ s(x.1, y.1) := heq ▸ Sym2.mem_mk_left v u
          rcases Sym2.mem_iff.mp hv_mem with h1 | h2
          · exact x.2 h1.symm
          · exact y.2 h2.symm
        · simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he' ⊢
          exact he'
    calc G'.edgeFinset.card + 1
        = (G'.edgeFinset.image (Sym2.map Subtype.val)).card + 1 := by
          rw [Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]
      _ ≤ (G.edgeFinset.erase s(v, u)).card + 1 := Nat.add_le_add_right (Finset.card_le_card hsub) 1
      _ = G.edgeFinset.card := Finset.card_erase_add_one (SimpleGraph.mem_edgeFinset.mpr hadj_vu)
  · rintro ⟨f', hf'_inj, hf'_dist⟩
    obtain ⟨p, hp_dist, hp_not⟩ :=
      exists_unit_neighbor_avoiding (f' ⟨u, huv⟩) (Set.range f') (Set.finite_range f')
    let f : V → ℝ^3 := fun x => if hx : x = v then p else f' ⟨x, hx⟩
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

private lemma reduce_deg_two {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (hv2 : G.degree v = 2) :
    ∃ (G' : SimpleGraph {x : V // x ≠ v}) (_ : DecidableRel G'.Adj),
      G'.edgeFinset.card + 1 ≤ G.edgeFinset.card ∧
      ((∃ f' : {x : V // x ≠ v} → ℝ^3, Function.Injective f' ∧
          ∀ x y, G'.Adj x y → dist (f' x) (f' y) = 1) →
       ∃ f : V → ℝ^3, Function.Injective f ∧
          ∀ x y, G.Adj x y → dist (f x) (f y) = 1) := by
  rw [← G.card_neighborFinset_eq_degree, Finset.card_eq_two] at hv2
  obtain ⟨u₁, u₂, hu12, hu_eq⟩ := hv2
  have hadj1 : G.Adj v u₁ := (SimpleGraph.mem_neighborFinset G v u₁).mp (by rw [hu_eq]; simp)
  have hadj2 : G.Adj v u₂ := (SimpleGraph.mem_neighborFinset G v u₂).mp (by rw [hu_eq]; simp)
  have hu1v : u₁ ≠ v := (G.ne_of_adj hadj1).symm
  have hu2v : u₂ ≠ v := (G.ne_of_adj hadj2).symm
  have hnbr : ∀ w : V, G.Adj v w → w = u₁ ∨ w = u₂ := fun w hw => by
    have hm : w ∈ ({u₁, u₂} : Finset V) := by
      rw [← hu_eq]; exact (SimpleGraph.mem_neighborFinset G v w).mpr hw
    exact Finset.mem_insert.mp hm |>.imp_right Finset.mem_singleton.mp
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
  refine ⟨G', hdec', ?_, ?_⟩
  · let E_no_v : Finset (Sym2 V) := G.edgeFinset.filter (fun e => v ∉ e)
    have hsub1 : G'.edgeFinset.image (Sym2.map Subtype.val) ⊆ insert s(u₁, u₂) E_no_v := by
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
        · rw [h1, h2]
          exact Finset.mem_insert_self _ _
        · rw [h1, h2, Sym2.eq_swap]
          exact Finset.mem_insert_self _ _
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
      intro _ h
      exact h (Sym2.mem_mk_left v u₁)
    have hnot2 : s(v, u₂) ∉ E_no_v := by
      simp only [E_no_v, Finset.mem_filter, not_and]
      intro _ h
      exact h (Sym2.mem_mk_left v u₂)
    have hsub2 : insert s(v, u₁) (insert s(v, u₂) E_no_v) ⊆ G.edgeFinset := by
      intro e he
      rcases Finset.mem_insert.mp he with rfl | he
      · exact SimpleGraph.mem_edgeFinset.mpr hadj1
      · rcases Finset.mem_insert.mp he with rfl | he
        · exact SimpleGraph.mem_edgeFinset.mpr hadj2
        · exact (Finset.mem_filter.mp he).1
    have hle2 : E_no_v.card + 2 ≤ G.edgeFinset.card := by
      have hnot1' : s(v, u₁) ∉ insert s(v, u₂) E_no_v := by
        rw [Finset.mem_insert]
        push Not
        exact ⟨hne12, hnot1⟩
      calc E_no_v.card + 2
          = (insert s(v, u₂) E_no_v).card + 1 := by
            rw [Finset.card_insert_of_notMem hnot2]
        _ = (insert s(v, u₁) (insert s(v, u₂) E_no_v)).card :=
            (Finset.card_insert_of_notMem hnot1').symm
        _ ≤ G.edgeFinset.card := Finset.card_le_card hsub2
    omega
  · rintro ⟨f', hf'_inj, hf'_dist⟩
    have hdist12 : dist (f' ⟨u₁, hu1v⟩) (f' ⟨u₂, hu2v⟩) = 1 :=
      hf'_dist ⟨u₁, hu1v⟩ ⟨u₂, hu2v⟩ (Or.inr (Or.inl ⟨rfl, rfl⟩))
    obtain ⟨p, hp1, hp2, hp_not⟩ :=
      exists_common_unit_neighbor_avoiding (f' ⟨u₁, hu1v⟩) (f' ⟨u₂, hu2v⟩) hdist12
        (Set.range f') (Set.finite_range f')
    let f : V → ℝ^3 := fun x => if hx : x = v then p else f' ⟨x, hx⟩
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

private lemma embed_three_of_card_edges_le_eight :
    ∀ (n : ℕ) {V : Type} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [_hdec : DecidableRel G.Adj],
      Fintype.card V = n → G.edgeFinset.card ≤ 8 →
      ∃ f : V → ℝ^3, Function.Injective f ∧ ∀ u v : V, G.Adj u v → dist (f u) (f v) = 1 := by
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
      obtain ⟨G', hdec', hedges', hlift⟩ := reduce_deg_zero G v hv0
      have hcard' : Fintype.card {x : V // x ≠ v} = k := by rw [card_subtype_ne, hcard]; omega
      exact hlift (ih G' (_hdec := hdec') hcard' (by omega))
    · by_cases hdeg1 : ∃ v : V, G.degree v = 1
      · obtain ⟨v, hv1⟩ := hdeg1
        obtain ⟨G', hdec', hedges', hlift⟩ := reduce_deg_one G v hv1
        have hcard' : Fintype.card {x : V // x ≠ v} = k := by rw [card_subtype_ne, hcard]; omega
        exact hlift (ih G' (_hdec := hdec') hcard' (by omega))
      · by_cases hdeg2 : ∃ v : V, G.degree v = 2
        · obtain ⟨v, hv2⟩ := hdeg2
          obtain ⟨G', hdec', hedges', hlift⟩ := reduce_deg_two G v hv2
          have hcard' : Fintype.card {x : V // x ≠ v} = k := by rw [card_subtype_ne, hcard]; omega
          exact hlift (ih G' (_hdec := hdec') hcard' (by omega))
        · have hdeg_ge3 : ∀ v : V, 3 ≤ G.degree v := by
            intro v
            have h0 : G.degree v ≠ 0 := fun h => hdeg0 ⟨v, h⟩
            have h1 : G.degree v ≠ 1 := fun h => hdeg1 ⟨v, h⟩
            have h2 : G.degree v ≠ 2 := fun h => hdeg2 ⟨v, h⟩
            omega
          have hsum_ge : 3 * (k + 1) ≤ 2 * G.edgeFinset.card := by
            calc 3 * (k + 1)
                = ∑ _v : V, 3 := by rw [Finset.sum_const, Finset.card_univ, hcard]; ring
              _ ≤ ∑ v : V, G.degree v := Finset.sum_le_sum (fun v _ => hdeg_ge3 v)
              _ = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges
          exact embed_three_of_card_le_five G (by omega) (by omega)

private lemma embed_three_of_cubic_six_with_triangle (G : SimpleGraph (Fin 6)) [DecidableRel G.Adj]
    (hreg : ∀ v : Fin 6, G.degree v = 3)
    (a₀ a₁ a₂ : Fin 6) (h01 : G.Adj a₀ a₁) (h12 : G.Adj a₁ a₂) (h02 : G.Adj a₀ a₂) :
    ∃ f : Fin 6 → ℝ^3, Function.Injective f ∧ ∀ u v : Fin 6, G.Adj u v → dist (f u) (f v) = 1 := by
  have ha01 : a₀ ≠ a₁ := G.ne_of_adj h01
  have ha12 : a₁ ≠ a₂ := G.ne_of_adj h12
  have ha02 : a₀ ≠ a₂ := G.ne_of_adj h02
  let T : Finset (Fin 6) := {a₀, a₁, a₂}
  let U : Finset (Fin 6) := Finset.univ \ T
  have hcardT : T.card = 3 := by
    simp only [T]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [Finset.mem_singleton]; exact ha12
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨ha01, ha02⟩
  have hcardU : U.card = 3 := by
    have hsum := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ T)
    rw [Finset.card_univ, Fintype.card_fin, hcardT] at hsum
    dsimp only [U]
    omega
  have hT_clique : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → G.Adj x y := by
    intro x hx y hy hxy
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact absurd rfl hxy
    · exact h01
    · exact h02
    · exact G.symm.symm _ _ h01
    · exact absurd rfl hxy
    · exact h12
    · exact G.symm.symm _ _ h02
    · exact G.symm.symm _ _ h12
    · exact absurd rfl hxy
  have hT_uniq_nbr : ∀ a : T, ∃! b : U, G.Adj a.1 b.1 := by
    intro a
    have hinter : G.neighborFinset a.1 ∩ T = T.erase a.1 := by
      ext x
      simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_erase]
      exact ⟨fun ⟨hadj, hx⟩ => ⟨(G.ne_of_adj hadj).symm, hx⟩,
        fun ⟨hne, hx⟩ => ⟨hT_clique a.1 a.2 x hx hne.symm, hx⟩⟩
    have hinter_card : (G.neighborFinset a.1 ∩ T).card = 2 := by
      rw [hinter, Finset.card_erase_of_mem a.2, hcardT]
    have hsdiff_card : (G.neighborFinset a.1 \ T).card = 1 := by
      have hpart := Finset.card_sdiff_add_card_inter (G.neighborFinset a.1) T
      rw [G.card_neighborFinset_eq_degree, hreg a.1, hinter_card] at hpart
      omega
    obtain ⟨b₀, hb₀_eq⟩ := Finset.card_eq_one.mp hsdiff_card
    have hb₀_mem : b₀ ∈ G.neighborFinset a.1 \ T := by rw [hb₀_eq]; exact mem_singleton_self b₀
    have hb₀_adj : G.Adj a.1 b₀ :=
      (SimpleGraph.mem_neighborFinset G a.1 b₀).mp (Finset.mem_sdiff.mp hb₀_mem).1
    have hb₀_U : b₀ ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ b₀, (Finset.mem_sdiff.mp hb₀_mem).2⟩
    refine ⟨⟨b₀, hb₀_U⟩, hb₀_adj, ?_⟩
    intro b hb_adj
    have hb_notT : b.1 ∉ T := (Finset.mem_sdiff.mp b.2).2
    have hb_in : b.1 ∈ G.neighborFinset a.1 \ T :=
      Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset G a.1 b.1).mpr hb_adj, hb_notT⟩
    rw [hb₀_eq, Finset.mem_singleton] at hb_in
    exact Subtype.ext hb_in
  let φ : T → U := fun a => Classical.choose (hT_uniq_nbr a)
  have hφ_adj : ∀ a : T, G.Adj a.1 (φ a).1 := fun a => (Classical.choose_spec (hT_uniq_nbr a)).1
  have hφ_uniq : ∀ (a : T) (b : U), G.Adj a.1 b.1 → b = φ a :=
    fun a b hab => (Classical.choose_spec (hT_uniq_nbr a)).2 b hab
  have hφ_surj : Function.Surjective φ := by
    intro b
    have hhas : ∃ a : T, G.Adj a.1 b.1 := by
      by_contra hnone
      push Not at hnone
      have hsub : G.neighborFinset b.1 ⊆ U.erase b.1 := by
        intro x hx
        have hadj : G.Adj b.1 x := (SimpleGraph.mem_neighborFinset G b.1 x).mp hx
        have hnotT : x ∉ T := fun hxT => hnone ⟨x, hxT⟩ (G.symm.symm _ _ hadj)
        exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hadj).symm,
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hnotT⟩⟩
      have hle : (G.neighborFinset b.1).card ≤ (U.erase b.1).card := Finset.card_le_card hsub
      rw [G.card_neighborFinset_eq_degree, hreg b.1, Finset.card_erase_of_mem b.2, hcardU] at hle
      omega
    obtain ⟨a, hab⟩ := hhas
    exact ⟨a, (hφ_uniq a b hab).symm⟩
  let eT : T ≃ Fin 3 := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hcardT)
  let eU : U ≃ Fin 3 := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hcardU)
  let ψ : Fin 3 → Fin 3 := fun i => eU (φ (eT.symm i))
  have hψ_surj : Function.Surjective ψ := eU.surjective.comp (hφ_surj.comp eT.symm.surjective)
  have hψ_inj : Function.Injective ψ := Finite.injective_iff_surjective.mpr hψ_surj
  let eψ : Fin 3 ≃ Fin 3 := Equiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩
  obtain ⟨bot, top, hbt_ne, hbot_inj, htop_inj, hbot_dist, htop_dist, hbt_dist⟩ :=
    triangular_prism_embed
  let f : Fin 6 → ℝ^3 := fun x =>
    if hx : x ∈ T then bot (eT ⟨x, hx⟩)
    else top (eψ.symm (eU ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩))
  refine ⟨f, ?_, ?_⟩
  · intro x y heq
    by_cases hx : x ∈ T <;> by_cases hy : y ∈ T
    · simp only [f, hx, hy, ↓reduceDIte] at heq
      exact congrArg Subtype.val (eT.injective (hbot_inj heq))
    · simp only [f, hx, hy, ↓reduceDIte] at heq
      exact False.elim (hbt_ne _ _ heq)
    · simp only [f, hx, hy, ↓reduceDIte] at heq
      exact False.elim (hbt_ne _ _ heq.symm)
    · simp only [f, hx, hy, ↓reduceDIte] at heq
      exact congrArg Subtype.val (eU.injective (eψ.symm.injective (htop_inj heq)))
  · intro x y hadj
    have hxy : x ≠ y := G.ne_of_adj hadj
    by_cases hx : x ∈ T <;> by_cases hy : y ∈ T
    · simp only [f, hx, hy, ↓reduceDIte]
      apply hbot_dist
      intro heq
      exact hxy (congrArg Subtype.val (eT.injective heq))
    · simp only [f, hx, hy, ↓reduceDIte]
      let a : T := ⟨x, hx⟩
      let b : U := ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩⟩
      have hb_eq : b = φ a := hφ_uniq a b hadj
      have hidx : eψ.symm (eU b) = eT a := by
        apply eψ.injective
        rw [Equiv.apply_symm_apply]
        change eU b = eU (φ (eT.symm (eT a)))
        rw [Equiv.symm_apply_apply, hb_eq]
      rw [hidx]
      exact hbt_dist (eT a)
    · simp only [f, hx, hy, ↓reduceDIte]
      let a : T := ⟨y, hy⟩
      let b : U := ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩
      have hb_eq : b = φ a := hφ_uniq a b (G.symm.symm _ _ hadj)
      have hidx : eψ.symm (eU b) = eT a := by
        apply eψ.injective
        rw [Equiv.apply_symm_apply]
        change eU b = eU (φ (eT.symm (eT a)))
        rw [Equiv.symm_apply_apply, hb_eq]
      rw [hidx, dist_comm]
      exact hbt_dist (eT a)
    · simp only [f, hx, hy, ↓reduceDIte]
      apply htop_dist
      intro heq
      exact hxy (congrArg Subtype.val (eU.injective (eψ.symm.injective heq)))

private lemma iso_k33_of_cubic_six_triangle_free (G : SimpleGraph (Fin 6)) [DecidableRel G.Adj]
    (hreg : ∀ v : Fin 6, G.degree v = 3)
    (htf : ∀ a b c : Fin 6, G.Adj a b → G.Adj b c → ¬ G.Adj a c) :
    Nonempty (G ≃g completeBipartiteGraph (Fin 3) (Fin 3)) := by
  let B : Finset (Fin 6) := G.neighborFinset 0
  let A : Finset (Fin 6) := Finset.univ \ B
  have hcardB : B.card = 3 := by
    dsimp only [B]
    rw [G.card_neighborFinset_eq_degree, hreg 0]
  have hcardA : A.card = 3 := by
    have hsum := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ B)
    rw [Finset.card_univ, Fintype.card_fin, hcardB] at hsum
    dsimp only [A]
    omega
  have hmemA_iff : ∀ x : Fin 6, x ∈ A ↔ x ∉ B := fun x => by
    simp only [A, Finset.mem_sdiff, Finset.mem_univ, true_and]
  have hB_indep : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y := by
    intro x hx y hy hxy
    have h0x : G.Adj 0 x := (SimpleGraph.mem_neighborFinset G 0 x).mp hx
    have h0y : G.Adj 0 y := (SimpleGraph.mem_neighborFinset G 0 y).mp hy
    exact htf 0 x y h0x hxy h0y
  have hB_nbr : ∀ b ∈ B, G.neighborFinset b = A := by
    intro b hb
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rw [hmemA_iff]
      intro hxB
      exact hB_indep b hb x hxB ((SimpleGraph.mem_neighborFinset G b x).mp hx)
    · rw [G.card_neighborFinset_eq_degree, hreg b, hcardA]
  have hAB_adj : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b := by
    intro a ha b hb
    have hba : G.Adj b a := by
      have hm : a ∈ G.neighborFinset b := by rw [hB_nbr b hb]; exact ha
      exact (SimpleGraph.mem_neighborFinset G b a).mp hm
    exact G.symm.symm _ _ hba
  have hA_nbr : ∀ a ∈ A, G.neighborFinset a = B := by
    intro a ha
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro b hb
      exact (SimpleGraph.mem_neighborFinset G a b).mpr (hAB_adj a ha b hb)
    · rw [G.card_neighborFinset_eq_degree, hreg a, hcardB]
  have hA_indep : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y := by
    intro x hx y hy hxy
    have hyB : y ∈ B := by
      rw [← hA_nbr x hx]
      exact (SimpleGraph.mem_neighborFinset G x y).mpr hxy
    exact (hmemA_iff y).mp hy hyB
  have hadj_iff : ∀ x y : Fin 6, G.Adj x y ↔ (x ∈ A ∧ y ∈ B) ∨ (x ∈ B ∧ y ∈ A) := by
    intro x y
    constructor
    · intro hxy
      by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
      · exact False.elim (hA_indep x hx y hy hxy)
      · exact Or.inl ⟨hx, by_contra fun hyB => hy ((hmemA_iff y).mpr hyB)⟩
      · exact Or.inr ⟨by_contra fun hxB => hx ((hmemA_iff x).mpr hxB), hy⟩
      · exact False.elim (hB_indep x (by_contra fun hxB => hx ((hmemA_iff x).mpr hxB))
          y (by_contra fun hyB => hy ((hmemA_iff y).mpr hyB)) hxy)
    · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩)
      · exact hAB_adj x hx y hy
      · exact G.symm.symm _ _ (hAB_adj y hy x hx)
  let eA : A ≃ Fin 3 := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hcardA)
  let eB : B ≃ Fin 3 := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hcardB)
  let toFun : Fin 6 → Fin 3 ⊕ Fin 3 := fun x =>
    if hx : x ∈ A then Sum.inl (eA ⟨x, hx⟩)
    else Sum.inr (eB ⟨x, by_contra fun hxB => hx ((hmemA_iff x).mpr hxB)⟩)
  let invFun : Fin 3 ⊕ Fin 3 → Fin 6
    | Sum.inl i => (eA.symm i).1
    | Sum.inr j => (eB.symm j).1
  have hleft : Function.LeftInverse invFun toFun := by
    intro x
    by_cases hx : x ∈ A
    · simp only [toFun, hx, ↓reduceDIte, invFun, Equiv.symm_apply_apply]
    · simp only [toFun, hx, ↓reduceDIte, invFun, Equiv.symm_apply_apply]
  have hright : Function.RightInverse invFun toFun := by
    intro s
    rcases s with i | j
    · have hiA : (eA.symm i).1 ∈ A := (eA.symm i).2
      simp only [invFun, toFun, hiA, ↓reduceDIte, Subtype.coe_eta, Equiv.apply_symm_apply]
    · have hjB : (eB.symm j).1 ∈ B := (eB.symm j).2
      have hjA : (eB.symm j).1 ∉ A := fun h => (hmemA_iff _).mp h hjB
      simp only [invFun, toFun, hjA, ↓reduceDIte, Subtype.coe_eta, Equiv.apply_symm_apply]
  let e : Fin 6 ≃ Fin 3 ⊕ Fin 3 := ⟨toFun, invFun, hleft, hright⟩
  have hisLeft : ∀ x : Fin 6, (e x).isLeft ↔ x ∈ A := by
    intro x
    by_cases hx : x ∈ A
    · simp only [e, Equiv.coe_fn_mk, toFun, hx, ↓reduceDIte, Sum.isLeft_inl]
    · simp only [e, Equiv.coe_fn_mk, toFun, hx, ↓reduceDIte, Sum.isLeft_inr, Bool.false_eq_true]
  have hisRight : ∀ x : Fin 6, (e x).isRight ↔ x ∈ B := by
    intro x
    by_cases hx : x ∈ A
    · simp only [e, Equiv.coe_fn_mk, toFun, hx, ↓reduceDIte, Sum.isRight_inl, Bool.false_eq_true,
        false_iff]
      exact (hmemA_iff x).mp hx
    · simp only [e, Equiv.coe_fn_mk, toFun, hx, ↓reduceDIte, Sum.isRight_inr, true_iff]
      exact by_contra fun hxB => hx ((hmemA_iff x).mpr hxB)
  refine ⟨⟨e, ?_⟩⟩
  intro x y
  change ((e x).isLeft ∧ (e y).isRight ∨ (e x).isRight ∧ (e y).isLeft) ↔ G.Adj x y
  rw [hisLeft x, hisRight y, hisRight x, hisLeft y, hadj_iff x y]

private lemma erdos1007_extremal_aux (n : ℕ) (G : SimpleGraph (Fin n))
    (hno3 : ¬ ∃ f : Fin n → ℝ^3, Function.Injective f ∧
      ∀ u v : Fin n, G.Adj u v → dist (f u) (f v) = 1)
    (hcard : G.edgeSet.ncard = 9)
    (hdeg : ∀ v : Fin n, ∃ w : Fin n, G.Adj v w) :
    Nonempty (G ≃g completeBipartiteGraph (Fin 3) (Fin 3)) := by
  classical
  have hedges : G.edgeFinset.card = 9 := by
    have hcard_eq : G.edgeSet.ncard = G.edgeFinset.card := by
      rw [Set.ncard_eq_toFinset_card']
      rfl
    omega
  have hdeg_ge3 : ∀ v : Fin n, 3 ≤ G.degree v := by
    intro v
    have h0 : G.degree v ≠ 0 := by
      obtain ⟨w, hw⟩ := hdeg v
      have hpos : 0 < (G.neighborFinset v).card :=
        Finset.card_pos.mpr ⟨w, (SimpleGraph.mem_neighborFinset G v w).mpr hw⟩
      rw [G.card_neighborFinset_eq_degree] at hpos
      omega
    have h1 : G.degree v ≠ 1 := by
      intro hv1
      obtain ⟨G', hdec', hedges', hlift⟩ := reduce_deg_one G v hv1
      exact hno3 (hlift (embed_three_of_card_edges_le_eight (Fintype.card {x : Fin n // x ≠ v})
        G' (_hdec := hdec') rfl (by omega)))
    have h2 : G.degree v ≠ 2 := by
      intro hv2
      obtain ⟨G', hdec', hedges', hlift⟩ := reduce_deg_two G v hv2
      exact hno3 (hlift (embed_three_of_card_edges_le_eight (Fintype.card {x : Fin n // x ≠ v})
        G' (_hdec := hdec') rfl (by omega)))
    omega
  have hsum_deg : ∑ v : Fin n, G.degree v = 18 := by
    rw [G.sum_degrees_eq_twice_card_edges, hedges]
  have hn_le : n ≤ 6 := by
    have h3n : 3 * n ≤ ∑ v : Fin n, G.degree v := by
      calc 3 * n
          = ∑ _v : Fin n, 3 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
        _ ≤ ∑ v : Fin n, G.degree v := Finset.sum_le_sum (fun v _ => hdeg_ge3 v)
    omega
  have hn_gt5 : ¬ n ≤ 5 := by
    intro hle5
    exact hno3 (embed_three_of_card_le_five G (by rw [Fintype.card_fin]; exact hle5) (by omega))
  have hn6 : n = 6 := by omega
  subst hn6
  have hreg : ∀ v : Fin 6, G.degree v = 3 := by
    intro v
    by_contra hne
    have hge4 : 4 ≤ G.degree v := by have := hdeg_ge3 v; omega
    have hsplit := Finset.add_sum_erase Finset.univ (fun w : Fin 6 => G.degree w) (Finset.mem_univ v)
    have herase : 3 * 5 ≤ ∑ w ∈ Finset.univ.erase v, G.degree w := by
      calc 3 * 5
          = ∑ _w ∈ Finset.univ.erase v, 3 := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ v),
              Finset.card_univ, Fintype.card_fin]
            norm_num
        _ ≤ ∑ w ∈ Finset.univ.erase v, G.degree w :=
            Finset.sum_le_sum (fun w _ => hdeg_ge3 w)
    omega
  have htf : ∀ a b c : Fin 6, G.Adj a b → G.Adj b c → ¬ G.Adj a c := by
    intro a b c hab hbc hac
    exact hno3 (embed_three_of_cubic_six_with_triangle G hreg a b c hab hbc hac)
  exact iso_k33_of_cubic_six_triangle_free G hreg htf

end DimFourExtremalHelpers

variable {V : Type*}

theorem erdos_1007.variants.dimension_four_extremal (n : ℕ) (G : SimpleGraph (Fin n))
    (hdim : G.HasDimension 4) (hcard : G.edgeSet.ncard = 9)
    (hdeg : ∀ v : Fin n, ∃ w : Fin n, G.Adj v w) :
    Nonempty (G ≃g completeBipartiteGraph (Fin 3) (Fin 3)) := by
  have hdim' : IsLeast {k | ∃ f : Fin n → ℝ^k, Function.Injective f ∧
      ∀ u v : Fin n, G.Adj u v → dist (f u) (f v) = 1} 4 := hdim
  have hno3 : ¬ ∃ f : Fin n → ℝ^3, Function.Injective f ∧
      ∀ u v : Fin n, G.Adj u v → dist (f u) (f v) = 1 := fun hf => by
    have h43 : 4 ≤ 3 := hdim'.2 hf
    omega
  exact erdos1007_extremal_aux n G hno3 hcard hdeg

end OpenProofs.Erdos1007
