import FormalConjectures.ErdosProblems.«1007»
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# `Erdos1007.erdos_1007`

Upstream: `Erdos1007.erdos_1007` (category research solved), `FormalConjectures/ErdosProblems/1007.lean` line 53.
Proof idea: To show that `9` is the smallest number of edges in a finite graph of dimension `4`, we exhibit `K_{3,3}` on `Fin 6` (which has `9` edges) and prove it has dimension `4`, and we show that every finite graph with at most `8` edges embeds in `ℝ^3` with unit-length edges. For `K_{3,3}`, placing the two parts at `(±s, 0, 0, 0), (0, s, 0, 0)` and `(0, 0, ±s, 0), (0, 0, 0, s)` with `s = 1 / √2` gives an embedding in `ℝ^4`; conversely, in any embedding of `K_{3,3}` in `ℝ^k`, the edge differences `u_1 - u_0, u_2 - u_0` and `v_1 - v_0, v_2 - v_0` span orthogonal `2`-dimensional subspaces (since three distinct unit vectors cannot be collinear), giving `4 ≤ k`. For the lower bound, we prove by induction on `|V|` that every finite graph with at most `8` edges embeds in `ℝ^3`: any vertex of degree `0` or `1` can be deleted and re-placed on a circle avoiding the finite image, and any vertex `v` of degree `2` with neighbors `u_1, u_2` can be deleted while adding the edge `{u_1, u_2}` (not increasing the edge count), after which `v` can be re-placed on the infinite intersection circle of the unit spheres around `f(u_1)` and `f(u_2)`; finally, if every vertex has degree at least `3`, the handshaking lemma gives `3|V| ≤ 2|E| ≤ 16`, so `|V| ≤ 5`, and every graph on at most `5` vertices with at most `8` edges is a subgraph of `K_5 - e`, which embeds in `ℝ^3` as a triangular bipyramid.
-/

open Finset
open scoped EuclideanGeometry RealInnerProductSpace
open Erdos1007

namespace OpenProofs.Erdos1007

section Erdos1007Helpers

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

private lemma no_collinear_three_unit {m : ℕ} {u : Fin 3 → ℝ^m}
    (hu_inj : Function.Injective u) (hu_norm : ∀ i, ‖u i‖ = 1)
    {c : Fin 3 → ℝ} (hsum : c 0 + c 1 + c 2 = 0)
    (hlin : c 0 • u 0 + c 1 • u 1 + c 2 • u 2 = 0) :
    c 0 = 0 ∧ c 1 = 0 ∧ c 2 = 0 := by
  have hinner_one : ∀ {x y : ℝ^m}, ‖x‖ = 1 → ‖y‖ = 1 → ⟪x, y⟫ = 1 → x = y := by
    intro x y hx hy hxy
    have hsq : ‖x - y‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, hx, hy, hxy]
      ring
    have h0 : ‖x - y‖ = 0 := by nlinarith [norm_nonneg (x - y)]
    exact sub_eq_zero.mp (norm_eq_zero.mp h0)
  have hzero_of_three : ∀ (a b d : ℝ) (x y z : ℝ^m),
      x ≠ y → x ≠ z → y ≠ z → ‖x‖ = 1 → ‖y‖ = 1 → ‖z‖ = 1 →
      a + b + d = 0 → a • x + b • y + d • z = 0 → d = 0 := by
    intro a b d x y z hxy hxz hyz hx hy hz habd hcomb
    by_contra hd
    let t : ℝ := -b / d
    have hz_eq : z = (1 - t) • x + t • y := by
      have ha : a = -(b + d) := by linarith
      have h1 : d • z = (b + d) • x + (-b) • y := by
        have hdz : d • z = -(a • x + b • y) := eq_neg_of_add_eq_zero_right hcomb
        rw [hdz, ha, neg_add, neg_smul, neg_neg, neg_smul]
      have h2 := congrArg (d⁻¹ • ·) h1
      simp only [smul_smul, inv_mul_cancel₀ hd, one_smul, smul_add] at h2
      rw [h2]
      congr 1
      · congr 1; simp only [t]; field_simp [hd]; ring
      · congr 1; simp only [t]; field_simp [hd]
    have ht0 : t ≠ 0 := by
      intro ht
      rw [ht, sub_zero, one_smul, zero_smul, add_zero] at hz_eq
      exact hxz hz_eq.symm
    have ht1 : t ≠ 1 := by
      intro ht
      rw [ht, sub_self, zero_smul, one_smul, zero_add] at hz_eq
      exact hyz hz_eq.symm
    have hsq : ‖z‖ ^ 2 = (1 - t) ^ 2 * ‖x‖ ^ 2 + 2 * (1 - t) * t * ⟪x, y⟫ + t ^ 2 * ‖y‖ ^ 2 := by
      rw [hz_eq, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right]
      ring
    rw [hx, hy, hz] at hsq
    have hprod : 2 * t * (1 - t) * (1 - ⟪x, y⟫) = 0 := by linarith
    have h2t : 2 * t * (1 - t) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) ht0) (sub_ne_zero.mpr (Ne.symm ht1))
    have h1ip : 1 - ⟪x, y⟫ = 0 := (mul_eq_zero.mp hprod).resolve_left h2t
    exact hxy (hinner_one hx hy (by linarith))
  have hc2 : c 2 = 0 := hzero_of_three (c 0) (c 1) (c 2) (u 0) (u 1) (u 2)
    (fun h => by have := hu_inj h; omega)
    (fun h => by have := hu_inj h; omega)
    (fun h => by have := hu_inj h; omega)
    (hu_norm 0) (hu_norm 1) (hu_norm 2) hsum hlin
  rw [hc2, add_zero] at hsum
  rw [hc2, zero_smul, add_zero] at hlin
  have hc1 : c 1 = 0 := by
    by_contra h1
    have hc0 : c 0 = -c 1 := by linarith
    rw [hc0, neg_smul, ← sub_eq_neg_add, ← smul_sub] at hlin
    have heq : u 1 = u 0 := sub_eq_zero.mp ((smul_eq_zero.mp hlin).resolve_left h1)
    have := hu_inj heq
    omega
  exact ⟨by linarith, hc1, hc2⟩

private def k33Graph : SimpleGraph (Fin 6) where
  Adj u v := (u.val < 3 ∧ 3 ≤ v.val) ∨ (3 ≤ u.val ∧ v.val < 3)
  symm.symm u v h := by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩
    · exact Or.inl ⟨h2, h1⟩
  loopless.irrefl u h := by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

private instance : DecidableRel k33Graph.Adj := fun u v =>
  show Decidable ((u.val < 3 ∧ 3 ≤ v.val) ∨ (3 ≤ u.val ∧ v.val < 3)) from inferInstance

private lemma k33_card_edges : k33Graph.edgeSet.ncard = 9 := by
  rw [Set.ncard_eq_toFinset_card']
  change k33Graph.edgeFinset.card = 9
  decide

private lemma k33_embed_four :
    ∃ f : Fin 6 → ℝ^4, Function.Injective f ∧
      ∀ u v : Fin 6, k33Graph.Adj u v → dist (f u) (f v) = 1 := by
  let s : ℝ := (Real.sqrt 2)⁻¹
  have hs2 : s ^ 2 = 1 / 2 := by
    simp only [s, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
  have hs_pos : 0 < s := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
  let mk4 : ℝ → ℝ → ℝ → ℝ → ℝ^4 := fun x0 x1 x2 x3 =>
    WithLp.toLp 2 ![x0, x1, x2, x3]
  let f : Fin 6 → ℝ^4
    | ⟨0, _⟩ => mk4 s 0 0 0
    | ⟨1, _⟩ => mk4 (-s) 0 0 0
    | ⟨2, _⟩ => mk4 0 s 0 0
    | ⟨3, _⟩ => mk4 0 0 s 0
    | ⟨4, _⟩ => mk4 0 0 (-s) 0
    | ⟨5, _⟩ => mk4 0 0 0 s
  have hleft : ∀ u : Fin 6, u.val < 3 →
      (f u).ofLp 0 ^ 2 + (f u).ofLp 1 ^ 2 = 1 / 2 ∧ (f u).ofLp 2 = 0 ∧ (f u).ofLp 3 = 0 := by
    intro u hu
    fin_cases u <;> first
      | (dsimp only at hu; omega)
      | (dsimp only [f, mk4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
         exact ⟨by nlinarith [hs2], rfl, rfl⟩)
  have hright : ∀ v : Fin 6, 3 ≤ v.val →
      (f v).ofLp 0 = 0 ∧ (f v).ofLp 1 = 0 ∧ (f v).ofLp 2 ^ 2 + (f v).ofLp 3 ^ 2 = 1 / 2 := by
    intro v hv
    fin_cases v <;> first
      | (dsimp only at hv; omega)
      | (dsimp only [f, mk4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
         exact ⟨rfl, rfl, by nlinarith [hs2]⟩)
  have hdist_lr : ∀ u v : Fin 6, u.val < 3 → 3 ≤ v.val → dist (f u) (f v) = 1 := by
    intro u v hu hv
    obtain ⟨hu01, hu2, hu3⟩ := hleft u hu
    obtain ⟨hv0, hv1, hv23⟩ := hright v hv
    have hsq : dist (f u) (f v) ^ 2 = 1 := by
      rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_four]
      simp only [Real.dist_eq, sq_abs, hu2, hu3, hv0, hv1, sub_zero, zero_sub, neg_sq]
      linarith
    nlinarith [dist_nonneg (x := f u) (y := f v)]
  refine ⟨f, ?_, ?_⟩
  · intro u v heq
    have hc0 := congrArg (fun x : ℝ^4 => x.ofLp 0) heq
    have hc1 := congrArg (fun x : ℝ^4 => x.ofLp 1) heq
    have hc2 := congrArg (fun x : ℝ^4 => x.ofLp 2) heq
    have hc3 := congrArg (fun x : ℝ^4 => x.ofLp 3) heq
    fin_cases u <;> fin_cases v <;> first
      | rfl
      | (exfalso
         dsimp only [f, mk4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
           at hc0 hc1 hc2 hc3
         linarith)
  · intro u v hadj
    rcases hadj with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact hdist_lr u v hu hv
    · rw [dist_comm]
      exact hdist_lr v u hv hu

private lemma k33_dim_ge_four {m : ℕ}
    (hf : ∃ f : Fin 6 → ℝ^m, Function.Injective f ∧
      ∀ u v : Fin 6, k33Graph.Adj u v → dist (f u) (f v) = 1) :
    4 ≤ m := by
  obtain ⟨f, hf_inj, hdist⟩ := hf
  let u : Fin 3 → ℝ^m := fun i => f ⟨i.val, by omega⟩
  let v : Fin 3 → ℝ^m := fun j => f ⟨j.val + 3, by omega⟩
  have huv_dist : ∀ i j : Fin 3, dist (u i) (v j) = 1 := by
    intro i j
    apply hdist
    left
    exact ⟨i.isLt, Nat.le_add_left 3 j.val⟩
  let a : Fin 3 → ℝ^m := fun i => u i - v 0
  let b : Fin 3 → ℝ^m := fun j => v j - u 0
  have ha_inj : Function.Injective a := fun i₁ i₂ heq => by
    have h1 : u i₁ = u i₂ := sub_left_injective heq
    have h2 := hf_inj h1
    exact Fin.ext (Fin.mk.inj h2)
  have hb_inj : Function.Injective b := fun j₁ j₂ heq => by
    have h1 : v j₁ = v j₂ := sub_left_injective heq
    have h2 := hf_inj h1
    have h3 : j₁.val + 3 = j₂.val + 3 := Fin.mk.inj h2
    exact Fin.ext (by omega)
  have ha_norm : ∀ i : Fin 3, ‖a i‖ = 1 := fun i => by
    rw [show ‖a i‖ = dist (u i) (v 0) from (dist_eq_norm _ _).symm]
    exact huv_dist i 0
  have hb_norm : ∀ j : Fin 3, ‖b j‖ = 1 := fun j => by
    rw [show ‖b j‖ = dist (v j) (u 0) from (dist_eq_norm _ _).symm, dist_comm]
    exact huv_dist 0 j
  have horth : ∀ i j : Fin 3, ⟪a i - a 0, b j - b 0⟫ = 0 := by
    intro i j
    have hinner : ∀ k : Fin 3, 2 * ⟪a k, b j - b 0⟫ = ‖b j - b 0‖ ^ 2 := by
      intro k
      have hsub : a k - (b j - b 0) = u k - v j := by
        simp only [a, b]
        abel
      have hnorm : ‖a k - (b j - b 0)‖ = 1 := by
        rw [hsub, ← dist_eq_norm]
        exact huv_dist k j
      have hsq := norm_sub_sq_real (a k) (b j - b 0)
      rw [hnorm, ha_norm k] at hsq
      linarith
    rw [inner_sub_left]
    linarith [hinner i, hinner 0]
  let w : Fin 4 → ℝ^m := ![a 1 - a 0, a 2 - a 0, b 1 - b 0, b 2 - b 0]
  have hli : LinearIndependent ℝ w := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_four] at hc
    simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hc
    let x : ℝ^m := c 0 • (a 1 - a 0) + c 1 • (a 2 - a 0)
    let y : ℝ^m := c 2 • (b 1 - b 0) + c 3 • (b 2 - b 0)
    have hxy_sum : x + y = 0 := by
      have hsum : x + y = c 0 • (a 1 - a 0) + c 1 • (a 2 - a 0) +
          c 2 • (b 1 - b 0) + c 3 • (b 2 - b 0) := by
        simp only [x, y]; abel
      rw [hsum]; exact hc
    have hxy_orth : ⟪x, y⟫ = 0 := by
      simp only [x, y, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        horth]
      ring
    have hx_zero : x = 0 := by
      have hsq : ‖x‖ ^ 2 = 0 := by
        rw [← real_inner_self_eq_norm_sq]
        have hx_neg : x = -y := eq_neg_of_add_eq_zero_left hxy_sum
        calc ⟪x, x⟫ = ⟪x, -y⟫ := by rw [← hx_neg]
          _ = -⟪x, y⟫ := inner_neg_right x y
          _ = 0 := by rw [hxy_orth, neg_zero]
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg x])
    have hy_zero : y = 0 := by
      rw [hx_zero, zero_add] at hxy_sum
      exact hxy_sum
    have hx_comb : (-(c 0 + c 1)) • a 0 + c 0 • a 1 + c 1 • a 2 = 0 := by
      have h : (-(c 0 + c 1)) • a 0 + c 0 • a 1 + c 1 • a 2 = x := by
        simp only [x, smul_sub, neg_smul, add_smul]; abel
      rw [h, hx_zero]
    have hy_comb : (-(c 2 + c 3)) • b 0 + c 2 • b 1 + c 3 • b 2 = 0 := by
      have h : (-(c 2 + c 3)) • b 0 + c 2 • b 1 + c 3 • b 2 = y := by
        simp only [y, smul_sub, neg_smul, add_smul]; abel
      rw [h, hy_zero]
    have ⟨_, hc0, hc1⟩ := no_collinear_three_unit ha_inj ha_norm
      (c := ![-(c 0 + c 1), c 0, c 1]) (by simp) hx_comb
    have ⟨_, hc2, hc3⟩ := no_collinear_three_unit hb_inj hb_norm
      (c := ![-(c 2 + c 3), c 2, c 3]) (by simp) hy_comb
    intro i
    fin_cases i <;> assumption
  have hcard := hli.fintype_card_le_finrank
  rw [Fintype.card_fin, finrank_euclideanSpace_fin] at hcard
  exact hcard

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

private lemma embed_three_of_card_edges_le_eight :
    ∀ (n : ℕ) {V : Type} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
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
      let V' := {x : V // x ≠ v}
      let G' : SimpleGraph V' := {
        Adj := fun x y => G.Adj x.1 y.1
        symm := ⟨fun _ _ h => G.symm.symm _ _ h⟩
        loopless := ⟨fun x h => G.loopless.irrefl x.1 h⟩
      }
      let _ : DecidableRel G'.Adj := fun x y => show Decidable (G.Adj x.1 y.1) from inferInstance
      have hcard' : Fintype.card V' = k := by
        rw [card_subtype_ne, hcard]
        omega
      have hedges' : G'.edgeFinset.card ≤ 8 := by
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
      obtain ⟨f', hf'_inj, hf'_dist⟩ := ih G' hcard' hedges'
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
        let _ : DecidableRel G'.Adj := fun x y => show Decidable (G.Adj x.1 y.1) from inferInstance
        have hcard' : Fintype.card V' = k := by
          rw [card_subtype_ne, hcard]
          omega
        have hedges' : G'.edgeFinset.card ≤ 8 := by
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
        obtain ⟨f', hf'_inj, hf'_dist⟩ := ih G' hcard' hedges'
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
          let _ : DecidableRel G'.Adj := fun x y =>
            show Decidable (G.Adj x.1 y.1 ∨ (x.1 = u₁ ∧ y.1 = u₂) ∨ (x.1 = u₂ ∧ y.1 = u₁)) from
              inferInstance
          have hcard' : Fintype.card V' = k := by
            rw [card_subtype_ne, hcard]
            omega
          have hedges' : G'.edgeFinset.card ≤ 8 := by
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
          obtain ⟨f', hf'_inj, hf'_dist⟩ := ih G' hcard' hedges'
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
        · -- Every vertex has degree at least 3
          have hdeg_ge3 : ∀ v : V, 3 ≤ G.degree v := by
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
          have hk_le : k + 1 ≤ 5 := by omega
          obtain ⟨pts, hpts_inj, hpts_dist⟩ := bipyramid_embed
          by_cases hk4 : k + 1 ≤ 4
          · let e : V ≃ Fin (k + 1) := Fintype.equivFinOfCardEq hcard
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
                  simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase, Finset.mem_univ,
                    and_true]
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
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
                  and_true]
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

end Erdos1007Helpers

variable {V : Type*}

theorem erdos_1007 :
    IsLeast {m | ∃ (n : ℕ) (G : SimpleGraph (Fin n)), G.HasDimension 4 ∧ G.edgeSet.ncard = m}
      9 := by
  change IsLeast {m | ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      IsLeast {k | ∃ f : Fin n → ℝ^k, Function.Injective f ∧
        ∀ u v : Fin n, G.Adj u v → dist (f u) (f v) = 1} 4 ∧
      G.edgeSet.ncard = m} 9
  refine ⟨⟨6, k33Graph, ⟨k33_embed_four, fun k hk => k33_dim_ge_four hk⟩, k33_card_edges⟩, ?_⟩
  rintro m ⟨n, G, ⟨_, hdim_le⟩, rfl⟩
  by_contra hlt
  push Not at hlt
  classical
  have hedges : G.edgeFinset.card ≤ 8 := by
    have hcard_eq : G.edgeSet.ncard = G.edgeFinset.card := by
      rw [Set.ncard_eq_toFinset_card']
      rfl
    omega
  have hembed3 := embed_three_of_card_edges_le_eight n G (Fintype.card_fin n) hedges
  have h43 : 4 ≤ 3 := hdim_le hembed3
  omega

end OpenProofs.Erdos1007
