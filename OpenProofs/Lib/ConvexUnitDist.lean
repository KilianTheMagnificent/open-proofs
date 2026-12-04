import OpenProofs.Lib.ConvexUnitDistAux

/-!
# Strictly convex point sets with arbitrarily high unit-distance density and minimum degree

This library provides a clean-room elementary construction proving that for every `K, N₀ : ℕ`,
there exists a finite convex-independent point set `P : Finset ℝ²` with `N₀ ≤ P.card` and
`K * P.card ≤ unitDistNum P`, and consequently a nonempty convex-independent `S : Finset ℝ²`
in which every point has at least `k` unit-distance neighbors in `S`.

Attribution: This paradigm—embedding a middle-levels bipartite graph into two near-antipodal arcs,
applying products of small correction rotations, and perturbing radii to separate all rotation
products—is due to the 2026 breakthrough of OpenAI / Alon–Bloom–Gowers–Litt–Sawin–Shankar–
Tsimerman–Wang–Matchett Wood and Liam Kruer, Jensen Kohlmeyer, and Liam Price disproving
Erdős Problems #96 and #97.
-/

open scoped BigOperators EuclideanGeometry Real
open Finset Set Metric

namespace OpenProofs.Lib.ConvexUnitDist

set_option maxHeartbeats 1600000

/- ## Section 5: Middle-levels graph and lifted strictly convex unit-distance set -/

private abbrev LayerL (m : ℕ) := { S : Finset (Fin (2 * m + 1)) // S.card = m }

private abbrev LayerR (m : ℕ) := { T : Finset (Fin (2 * m + 1)) // T.card = m + 1 }

private abbrev SeedV (m : ℕ) := LayerL m ⊕ LayerR m

private abbrev MidEdge (m : ℕ) := Σ S : LayerL m, { j : Fin (2 * m + 1) // j ∉ S.val }

private def edgeSrc {m : ℕ} (e : MidEdge m) : LayerL m := e.1

private def edgeElem {m : ℕ} (e : MidEdge m) : Fin (2 * m + 1) := e.2.1

private def edgeTgt {m : ℕ} (e : MidEdge m) : LayerR m :=
  ⟨insert e.2.1 e.1.val, by rw [Finset.card_insert_of_notMem e.2.2, e.1.prop]⟩

private lemma edge_endpoints_injective {m : ℕ} {e₁ e₂ : MidEdge m}
    (hS : edgeSrc e₁ = edgeSrc e₂) (hT : edgeTgt e₁ = edgeTgt e₂) : e₁ = e₂ := by
  rcases e₁ with ⟨S₁, ⟨j₁, hj₁⟩⟩
  rcases e₂ with ⟨S₂, ⟨j₂, hj₂⟩⟩
  dsimp only [edgeSrc] at hS
  subst hS
  have hset : insert j₁ S₁.val = insert j₂ S₁.val := congrArg Subtype.val hT
  have hj1_in : j₁ ∈ insert j₂ S₁.val := hset ▸ Finset.mem_insert_self j₁ S₁.val
  have hj12 : j₁ = j₂ := (Finset.mem_insert.mp hj1_in).resolve_right hj₁
  subst hj12
  rfl

private lemma card_layerR_eq_layerL (m : ℕ) :
    Fintype.card (LayerR m) = Fintype.card (LayerL m) := by
  refine Fintype.card_congr
    { toFun := fun T => ⟨T.valᶜ, by rw [Finset.card_compl, Fintype.card_fin, T.prop]; omega⟩
      invFun := fun S => ⟨S.valᶜ, by rw [Finset.card_compl, Fintype.card_fin, S.prop]; omega⟩
      left_inv := fun T => by ext x; simp
      right_inv := fun S => by ext x; simp }

private lemma one_le_card_layerL (m : ℕ) : 1 ≤ Fintype.card (LayerL m) := by
  let S₀ : Finset (Fin (2 * m + 1)) :=
    Finset.univ.filter (fun i : Fin (2 * m + 1) => i.val < m)
  have hS₀ : S₀.card = m := by
    have himg : S₀ = (Finset.univ : Finset (Fin m)).image (Fin.castLE (by omega)) := by
      ext i
      simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hi
        exact ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
      · rintro ⟨j, rfl⟩
        exact j.isLt
    rw [himg, Finset.card_image_of_injective _ (Fin.castLE_injective (by omega)),
        Finset.card_univ, Fintype.card_fin]
  have : Nonempty (LayerL m) := ⟨⟨S₀, hS₀⟩⟩
  exact Fintype.card_pos

private lemma card_midEdge (m : ℕ) :
    Fintype.card (MidEdge m) = (m + 1) * Fintype.card (LayerL m) := by
  rw [Fintype.card_sigma]
  have hfiber : ∀ S : LayerL m, Fintype.card { j : Fin (2 * m + 1) // j ∉ S.val } = m + 1 := by
    intro S
    rw [Fintype.card_of_subtype S.valᶜ (fun x => by simp), Finset.card_compl, Fintype.card_fin,
        S.prop]
    omega
  simp_rw [hfiber, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

private abbrev ExpGrid (m q : ℕ) := MidEdge m → Fin q

private lemma q_mul_good_fiber_card {m q : ℕ} (hq : 2 ≤ q) (e : MidEdge m) :
    q * ((Finset.univ : Finset (ExpGrid m q)).filter (fun c => (c e).val + 1 < q)).card =
      (q - 1) * Fintype.card (ExpGrid m q) := by
  classical
  let fiber : Fin q → Finset (ExpGrid m q) :=
    fun j => Finset.univ.filter (fun c => c e = j)
  let j0 : Fin q := ⟨0, by omega⟩
  have hfib_eq : ∀ j : Fin q, (fiber j).card = (fiber j0).card := by
    intro j
    refine Finset.card_bij (fun c _ => Function.update c e j0) ?_ ?_ ?_
    · intro c _; simp [fiber]
    · intro c₁ hc₁ c₂ hc₂ heq
      have h1 : c₁ e = j := (Finset.mem_filter.mp hc₁).2
      have h2 : c₂ e = j := (Finset.mem_filter.mp hc₂).2
      funext e'
      by_cases he' : e' = e
      · subst he'; rw [h1, h2]
      · have := congrFun heq e'
        simpa [Function.update_of_ne he'] using this
    · intro c hc
      have h0 : c e = j0 := (Finset.mem_filter.mp hc).2
      refine ⟨Function.update c e j, by simp [fiber], ?_⟩
      funext e'
      by_cases he' : e' = e
      · subst he'; simp [h0]
      · simp [Function.update_of_ne he']
  have huniv_card : Fintype.card (ExpGrid m q) = q * (fiber j0).card := by
    have hbi : (Finset.univ : Finset (ExpGrid m q)) =
        (Finset.univ : Finset (Fin q)).biUnion fiber := by
      ext c; simp [fiber]
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin q)) fiber := by
      intro j₁ _ j₂ _ hne
      change Disjoint (fiber j₁) (fiber j₂)
      rw [Finset.disjoint_left]
      intro c hc₁ hc₂
      exact hne ((Finset.mem_filter.mp hc₁).2.symm.trans (Finset.mem_filter.mp hc₂).2)
    rw [← Finset.card_univ, hbi, Finset.card_biUnion hdisj]
    simp_rw [hfib_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  let Jgood : Finset (Fin q) := Finset.univ.filter (fun j : Fin q => j.val + 1 < q)
  have hJgood_card : Jgood.card = q - 1 := by
    let jlast : Fin q := ⟨q - 1, by omega⟩
    have hJ : Jgood = Finset.univ.erase jlast := by
      ext j
      simp only [Jgood, Finset.mem_filter, Finset.mem_univ, true_and, and_true, Finset.mem_erase,
        ne_eq, Fin.ext_iff, jlast]
      have := j.isLt
      omega
    rw [hJ, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hgood_bi : (Finset.univ : Finset (ExpGrid m q)).filter (fun c => (c e).val + 1 < q) =
      Jgood.biUnion fiber := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Jgood, fiber]
    constructor
    · intro h; exact ⟨c e, h, rfl⟩
    · rintro ⟨j, hj, hce⟩; rwa [hce]
  have hdisj_g : Set.PairwiseDisjoint (Jgood : Set (Fin q)) fiber := by
    intro j₁ _ j₂ _ hne
    change Disjoint (fiber j₁) (fiber j₂)
    rw [Finset.disjoint_left]
    intro c hc₁ hc₂
    exact hne ((Finset.mem_filter.mp hc₁).2.symm.trans (Finset.mem_filter.mp hc₂).2)
  have hgood_card : ((Finset.univ : Finset (ExpGrid m q)).filter
      (fun c => (c e).val + 1 < q)).card = (q - 1) * (fiber j0).card := by
    rw [hgood_bi, Finset.card_biUnion hdisj_g]
    simp_rw [hfib_eq, Finset.sum_const, hJgood_card, smul_eq_mul]
  rw [hgood_card, huniv_card]
  ring

private lemma card_goodPairs {m q : ℕ} (hq : 2 ≤ q) :
    q * ((Finset.univ : Finset (MidEdge m × ExpGrid m q)).filter
      (fun p => (p.2 p.1).val + 1 < q)).card =
      (q - 1) * Fintype.card (MidEdge m) * Fintype.card (ExpGrid m q) := by
  classical
  have hsplit : ((Finset.univ : Finset (MidEdge m × ExpGrid m q)).filter
      (fun p => (p.2 p.1).val + 1 < q)).card =
      ∑ e : MidEdge m, ((Finset.univ : Finset (ExpGrid m q)).filter
        (fun c => (c e).val + 1 < q)).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.card_filter]
  rw [hsplit, Finset.mul_sum]
  simp_rw [q_mul_good_fiber_card hq, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  ring

private noncomputable def baseRadius {m : ℕ} (ε : ℝ) : SeedV m → ℝ
  | Sum.inl S => 1 / 2 - (1 / 8) * ε ^ 2 * sumQ S.val
  | Sum.inr T => 1 / 2 + (1 / 8) * ε ^ 2 * sumQ T.val

private noncomputable def seedAngle {m : ℕ} (ε : ℝ) : SeedV m → ℝ
  | Sum.inl S => Real.pi + ε * sumX S.val
  | Sum.inr T => ε * sumX T.val

private noncomputable def edgePhi {m : ℕ} (r : SeedV m → ℝ) (ε : ℝ) (e : MidEdge m) : ℝ :=
  theta (r (Sum.inl (edgeSrc e))) (r (Sum.inr (edgeTgt e))) - ε * tenPow (edgeElem e).val

private noncomputable def angSum {m q : ℕ} (r : SeedV m → ℝ) (ε : ℝ) (c : ExpGrid m q) : ℝ :=
  ∑ e : MidEdge m, ((c e).val : ℝ) * edgePhi r ε e

private noncomputable def liftedPt {m q : ℕ} (r : SeedV m → ℝ) (ε : ℝ)
    (v : SeedV m) (c : ExpGrid m q) : ℝ² :=
  polarPt (r v) (seedAngle ε v + angSum r ε c)

private lemma angSum_update {m q : ℕ} (r : SeedV m → ℝ) (ε : ℝ) (c : ExpGrid m q)
    (e₀ : MidEdge m) (j : Fin q) :
    angSum r ε (Function.update c e₀ j) - angSum r ε c =
      (((j.val : ℝ) - ((c e₀).val : ℝ)) * edgePhi r ε e₀) := by
  classical
  unfold angSum
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e₀),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ e₀)]
  have hrest :
      ∑ e ∈ Finset.univ.erase e₀, ((Function.update c e₀ j e).val : ℝ) * edgePhi r ε e =
      ∑ e ∈ Finset.univ.erase e₀, ((c e).val : ℝ) * edgePhi r ε e := by
    refine Finset.sum_congr rfl fun e he => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase he)]
  rw [hrest, Function.update_self]
  ring

private lemma exists_middle_levels_convex_set (m q : ℕ) (hq : 2 ≤ q) :
    ∃ P : Finset ℝ²,
      P.card = 2 * Fintype.card (LayerL m) * Fintype.card (ExpGrid m q) ∧
      EuclideanGeometry.ConvexIndep (P : Set ℝ²) ∧
      q * unitDistNum P ≥
        (q - 1) * Fintype.card (MidEdge m) * Fintype.card (ExpGrid m q) := by
  classical
  let N := 2 * m + 1
  let M_X := maxX N
  have hM1 : 1 ≤ M_X := one_le_maxX (by omega)
  have hMpos : 0 < M_X := lt_of_lt_of_le zero_lt_one hM1
  let Ecard := Fintype.card (MidEdge m)
  let ε : ℝ := 1 / (10000 * (q : ℝ) * ((Ecard : ℝ) + 1) * M_X ^ 4)
  have hε : 0 < ε := by
    dsimp only [ε]
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    positivity
  have hεM : ε * M_X ≤ 1 / 10 := by
    dsimp only [ε]
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
    have hE1 : (1 : ℝ) ≤ (Ecard : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) Ecard]
    have hM3 : 1 ≤ M_X ^ 3 := one_le_pow₀ hM1
    have hden : 0 < 10000 * (q : ℝ) * ((Ecard : ℝ) + 1) * M_X ^ 4 := by positivity
    rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ hden (by norm_num)]
    have hqE : (1 : ℝ) ≤ (q : ℝ) * ((Ecard : ℝ) + 1) := one_le_mul_of_one_le_of_one_le hq1 hE1
    have hqEM : (1 : ℝ) ≤ (q : ℝ) * ((Ecard : ℝ) + 1) * M_X ^ 3 :=
      one_le_mul_of_one_le_of_one_le hqE hM3
    have h10 : (10 : ℝ) ≤ 10000 * (q : ℝ) * ((Ecard : ℝ) + 1) * M_X ^ 3 := by linarith only [hqEM]
    have hmul := mul_le_mul_of_nonneg_left h10 hMpos.le
    linarith only [hmul, show 1 * (10000 * (q : ℝ) * ((Ecard : ℝ) + 1) * M_X ^ 4) =
      M_X * (10000 * (q : ℝ) * ((Ecard : ℝ) + 1) * M_X ^ 3) by ring]
  let r₀ : SeedV m → ℝ := baseRadius ε
  let δ : ℝ := ε ^ 5
  have hδ : 0 < δ := pow_pos hε 5
  let B₀ : Set (SeedV m → ℝ) := Metric.ball r₀ δ
  have hB₀_edge : ∀ r ∈ B₀, ∀ e : MidEdge m,
      2 / 5 < r (Sum.inl (edgeSrc e)) ∧ r (Sum.inl (edgeSrc e)) < 3 / 5 ∧
      2 / 5 < r (Sum.inr (edgeTgt e)) ∧ r (Sum.inr (edgeTgt e)) < 3 / 5 ∧
      1 < r (Sum.inl (edgeSrc e)) + r (Sum.inr (edgeTgt e)) ∧
      |edgePhi r ε e| ≤ 128 * ε ^ 3 * M_X ^ 4 := by
    intro r hr e
    have hpi := (dist_pi_lt_iff hδ).mp (Metric.mem_ball.mp hr)
    have hrS : |r (Sum.inl (edgeSrc e)) - (1 / 2 - (1 / 8) * ε ^ 2 * sumQ (edgeSrc e).val)| < ε ^ 5 := by
      have h := hpi (Sum.inl (edgeSrc e))
      rw [Real.dist_eq] at h
      exact h
    have hrT : |r (Sum.inr (edgeTgt e)) - (1 / 2 + (1 / 8) * ε ^ 2 * sumQ (edgeTgt e).val)| < ε ^ 5 := by
      have h := hpi (Sum.inr (edgeTgt e))
      rw [Real.dist_eq] at h
      exact h
    have hxj1 : 1 ≤ tenPow (edgeElem e).val := one_le_tenPow _
    have hxjM : tenPow (edgeElem e).val ≤ M_X :=
      Finset.single_le_sum (fun i _ => (tenPow_pos i.val).le) (Finset.mem_univ (edgeElem e))
    have hqdiff : sumQ (edgeTgt e).val - sumQ (edgeSrc e).val = (tenPow (edgeElem e).val) ^ 2 := by
      unfold sumQ edgeTgt edgeSrc edgeElem
      dsimp only
      rw [Finset.sum_insert e.2.2]
      ring
    exact phi_abs_bound hε hxj1 hxjM hεM
      (sumQ_nonneg _) (sumQ_le_maxX_sq _) (sumQ_nonneg _) (sumQ_le_maxX_sq _)
      hqdiff hrS hrT
  have hB₀_rad : ∀ r ∈ B₀, ∀ v : SeedV m, 199 / 400 ≤ r v ∧ r v < 3 / 5 := by
    intro r hr v
    have hpi := (dist_pi_lt_iff hδ).mp (Metric.mem_ball.mp hr) v
    rw [Real.dist_eq] at hpi
    have hε10 : ε ≤ 1 / 10 := by nlinarith only [hε, hM1, hεM]
    have hεM2 : ε ^ 2 * M_X ^ 2 ≤ 1 / 100 := by
      have hsq : (ε * M_X) ^ 2 ≤ (1 / 10 : ℝ) ^ 2 := by
        nlinarith only [hεM, mul_nonneg hε.le hMpos.le]
      linarith only [hsq, show (ε * M_X) ^ 2 = ε ^ 2 * M_X ^ 2 by ring]
    have hε5 : ε ^ 5 ≤ 1 / 100000 := by
      have h2 : ε ^ 2 ≤ 1 / 100 := by nlinarith only [hε, hε10]
      have h4 : ε ^ 4 ≤ 1 / 10000 := by nlinarith only [h2, sq_nonneg ε]
      nlinarith only [h4, hε, hε10]
    have hb := abs_le.mp hpi.le
    cases v with
    | inl S =>
      dsimp only [r₀, baseRadius, δ] at hb
      have h1 : 0 ≤ ε ^ 2 * sumQ S.val := mul_nonneg (sq_nonneg ε) (sumQ_nonneg S.val)
      have h2 : ε ^ 2 * sumQ S.val ≤ ε ^ 2 * M_X ^ 2 :=
        mul_le_mul_of_nonneg_left (sumQ_le_maxX_sq S.val) (sq_nonneg ε)
      constructor <;> linarith only [hb.1, hb.2, h1, h2, hεM2, hε5]
    | inr T =>
      dsimp only [r₀, baseRadius, δ] at hb
      have h1 : 0 ≤ ε ^ 2 * sumQ T.val := mul_nonneg (sq_nonneg ε) (sumQ_nonneg T.val)
      have h2 : ε ^ 2 * sumQ T.val ≤ ε ^ 2 * M_X ^ 2 :=
        mul_le_mul_of_nonneg_left (sumQ_le_maxX_sq T.val) (sq_nonneg ε)
      constructor <;> linarith only [hb.1, hb.2, h1, h2, hεM2, hε5]
  let CoeffSet : Finset (ExpGrid m q × ExpGrid m q) :=
    Finset.univ.filter (fun p => p.1 ≠ p.2)
  let F : (ExpGrid m q × ExpGrid m q) → (SeedV m → ℝ) → ℝ :=
    fun p r => ∑ e : MidEdge m, (((p.1 e).val : ℝ) - ((p.2 e).val : ℝ)) * edgePhi r ε e
  have hF_cont : ∀ p ∈ CoeffSet, ContinuousOn (F p) B₀ := by
    intro p _
    refine continuousOn_finsetSum _ fun e _ => ?_
    refine continuousOn_const.mul ?_
    intro r hr
    have hr_ed := hB₀_edge r hr e
    have hL : ContinuousAt (fun x : SeedV m → ℝ => x (Sum.inl (edgeSrc e))) r :=
      (continuous_apply (Sum.inl (edgeSrc e))).continuousAt
    have hR : ContinuousAt (fun x : SeedV m → ℝ => x (Sum.inr (edgeTgt e))) r :=
      (continuous_apply (Sum.inr (edgeTgt e))).continuousAt
    have hnum : ContinuousAt
        (fun x : SeedV m → ℝ => 1 - (x (Sum.inl (edgeSrc e))) ^ 2 - (x (Sum.inr (edgeTgt e))) ^ 2) r :=
      (continuousAt_const.sub (hL.pow 2)).sub (hR.pow 2)
    have hden : ContinuousAt
        (fun x : SeedV m → ℝ => 2 * x (Sum.inl (edgeSrc e)) * x (Sum.inr (edgeTgt e))) r :=
      (continuousAt_const.mul hL).mul hR
    have hden_ne : 2 * r (Sum.inl (edgeSrc e)) * r (Sum.inr (edgeTgt e)) ≠ 0 := by
      have h1 : 0 < r (Sum.inl (edgeSrc e)) := by linarith only [hr_ed.1]
      have h2 : 0 < r (Sum.inr (edgeTgt e)) := by linarith only [hr_ed.2.2.1]
      positivity
    have hdiv : ContinuousAt (fun x : SeedV m → ℝ =>
        cosArg (x (Sum.inl (edgeSrc e))) (x (Sum.inr (edgeTgt e)))) r :=
      hnum.div hden hden_ne
    have hphi_at : ContinuousAt (fun x : SeedV m → ℝ => edgePhi x ε e) r :=
      (hdiv.arccos).sub continuousAt_const
    exact hphi_at.continuousWithinAt
  have hF_nondeg : ∀ p ∈ CoeffSet, ∀ c : SeedV m → ℝ, ∀ ρ : ℝ, 0 < ρ →
      Metric.ball c ρ ⊆ B₀ → ∃ x ∈ Metric.ball c ρ, F p x ≠ 0 := by
    intro p hp c ρ hρ hsub
    have hpne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
    obtain ⟨e₀, he₀⟩ : ∃ e₀ : MidEdge m, p.1 e₀ ≠ p.2 e₀ := Function.ne_iff.mp hpne
    have hcoeff_ne : ((p.1 e₀).val : ℝ) - ((p.2 e₀).val : ℝ) ≠ 0 := by
      intro h
      apply he₀
      apply Fin.ext
      exact_mod_cast (sub_eq_zero.mp h)
    let vL : SeedV m := Sum.inl (edgeSrc e₀)
    let vR : SeedV m := Sum.inr (edgeTgt e₀)
    have hvLR : vL ≠ vR := by simp [vL, vR]
    let u₁ := c vL - ρ / 2
    let u₂ := c vL + ρ / 2
    let v₁ := c vR - ρ / 2
    let v₂ := c vR + ρ / 2
    let corner : ℝ → ℝ → (SeedV m → ℝ) :=
      fun u v => Function.update (Function.update c vL u) vR v
    have hcorner_L : ∀ u v, corner u v vL = u := by
      intro u v; dsimp only [corner]; rw [Function.update_of_ne hvLR, Function.update_self]
    have hcorner_R : ∀ u v, corner u v vR = v := by
      intro u v; dsimp only [corner]; rw [Function.update_self]
    have hcorner_other : ∀ u v (w : SeedV m), w ≠ vL → w ≠ vR → corner u v w = c w := by
      intro u v w hwL hwR; dsimp only [corner]; rw [Function.update_of_ne hwR, Function.update_of_ne hwL]
    have hcorner_mem : ∀ u v, |u - c vL| < ρ → |v - c vR| < ρ → corner u v ∈ Metric.ball c ρ := by
      intro u v hu hv
      rw [Metric.mem_ball, dist_pi_lt_iff hρ]
      intro w
      rw [Real.dist_eq]
      by_cases hwR : w = vR
      · subst hwR; rw [hcorner_R]; exact hv
      · by_cases hwL : w = vL
        · subst hwL; rw [hcorner_L]; exact hu
        · rw [hcorner_other u v w hwL hwR, sub_self, abs_zero]; exact hρ
    have hu1_b : |u₁ - c vL| < ρ := by
      dsimp only [u₁]
      rw [show c vL - ρ / 2 - c vL = -(ρ / 2) by ring, abs_neg, abs_of_pos (half_pos hρ)]; linarith
    have hu2_b : |u₂ - c vL| < ρ := by
      dsimp only [u₂]
      rw [show c vL + ρ / 2 - c vL = ρ / 2 by ring, abs_of_pos (half_pos hρ)]; linarith
    have hv1_b : |v₁ - c vR| < ρ := by
      dsimp only [v₁]
      rw [show c vR - ρ / 2 - c vR = -(ρ / 2) by ring, abs_neg, abs_of_pos (half_pos hρ)]; linarith
    have hv2_b : |v₂ - c vR| < ρ := by
      dsimp only [v₂]
      rw [show c vR + ρ / 2 - c vR = ρ / 2 by ring, abs_of_pos (half_pos hρ)]; linarith
    have hm11 : corner u₁ v₁ ∈ Metric.ball c ρ := hcorner_mem u₁ v₁ hu1_b hv1_b
    have hm12 : corner u₁ v₂ ∈ Metric.ball c ρ := hcorner_mem u₁ v₂ hu1_b hv2_b
    have hm21 : corner u₂ v₁ ∈ Metric.ball c ρ := hcorner_mem u₂ v₁ hu2_b hv1_b
    have hm22 : corner u₂ v₂ ∈ Metric.ball c ρ := hcorner_mem u₂ v₂ hu2_b hv2_b
    have h11_ed := hB₀_edge (corner u₁ v₁) (hsub hm11) e₀
    have h22_ed := hB₀_edge (corner u₂ v₂) (hsub hm22) e₀
    rw [hcorner_L, hcorner_R] at h11_ed h22_ed
    have hcross : theta u₂ v₂ - theta u₂ v₁ - theta u₁ v₂ + theta u₁ v₁ < 0 :=
      theta_cross_diff_neg (by linarith [h11_ed.1]) (by dsimp only [u₁, u₂]; linarith)
        (by linarith [h22_ed.2.1]) (by linarith [h11_ed.2.2.1])
        (by dsimp only [v₁, v₂]; linarith) (by linarith [h22_ed.2.2.2.1])
        h11_ed.2.2.2.2.1
    have halt :
        F p (corner u₂ v₂) - F p (corner u₂ v₁) - F p (corner u₁ v₂) + F p (corner u₁ v₁) =
        (((p.1 e₀).val : ℝ) - ((p.2 e₀).val : ℝ)) *
          (theta u₂ v₂ - theta u₂ v₁ - theta u₁ v₂ + theta u₁ v₁) := by
      have hcombine :
          F p (corner u₂ v₂) - F p (corner u₂ v₁) - F p (corner u₁ v₂) + F p (corner u₁ v₁) =
          ∑ e : MidEdge m, (((p.1 e).val : ℝ) - ((p.2 e).val : ℝ)) *
            (edgePhi (corner u₂ v₂) ε e - edgePhi (corner u₂ v₁) ε e -
             edgePhi (corner u₁ v₂) ε e + edgePhi (corner u₁ v₁) ε e) := by
        dsimp only [F]
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun e _ => by ring
      rw [hcombine, Finset.sum_eq_single e₀]
      · unfold edgePhi
        change (((p.1 e₀).val : ℝ) - ((p.2 e₀).val : ℝ)) *
          ((theta (corner u₂ v₂ vL) (corner u₂ v₂ vR) - ε * tenPow (edgeElem e₀).val) -
           (theta (corner u₂ v₁ vL) (corner u₂ v₁ vR) - ε * tenPow (edgeElem e₀).val) -
           (theta (corner u₁ v₂ vL) (corner u₁ v₂ vR) - ε * tenPow (edgeElem e₀).val) +
           (theta (corner u₁ v₁ vL) (corner u₁ v₁ vR) - ε * tenPow (edgeElem e₀).val)) = _
        rw [hcorner_L, hcorner_R, hcorner_L, hcorner_R, hcorner_L, hcorner_R, hcorner_L, hcorner_R]
        ring
      · intro e _ hne
        have hdiff_ep : edgeSrc e ≠ edgeSrc e₀ ∨ edgeTgt e ≠ edgeTgt e₀ := by
          by_contra hboth
          push Not at hboth
          exact hne (edge_endpoints_injective hboth.1 hboth.2)
        rcases hdiff_ep with hS | hT
        · have hneL : (Sum.inl (edgeSrc e) : SeedV m) ≠ vL := fun h => hS (Sum.inl.inj h)
          have hneR : (Sum.inl (edgeSrc e) : SeedV m) ≠ vR := by simp [vR]
          have h1 : edgePhi (corner u₂ v₂) ε e = edgePhi (corner u₁ v₂) ε e := by
            unfold edgePhi
            have hA : corner u₂ v₂ (Sum.inl (edgeSrc e)) = corner u₁ v₂ (Sum.inl (edgeSrc e)) := by
              rw [hcorner_other _ _ _ hneL hneR, hcorner_other _ _ _ hneL hneR]
            have hB : corner u₂ v₂ (Sum.inr (edgeTgt e)) = corner u₁ v₂ (Sum.inr (edgeTgt e)) := by
              by_cases hTR : (Sum.inr (edgeTgt e) : SeedV m) = vR
              · rw [hTR, hcorner_R, hcorner_R]
              · have hTL : (Sum.inr (edgeTgt e) : SeedV m) ≠ vL := by simp [vL]
                rw [hcorner_other _ _ _ hTL hTR, hcorner_other _ _ _ hTL hTR]
            rw [hA, hB]
          have h2 : edgePhi (corner u₂ v₁) ε e = edgePhi (corner u₁ v₁) ε e := by
            unfold edgePhi
            have hA : corner u₂ v₁ (Sum.inl (edgeSrc e)) = corner u₁ v₁ (Sum.inl (edgeSrc e)) := by
              rw [hcorner_other _ _ _ hneL hneR, hcorner_other _ _ _ hneL hneR]
            have hB : corner u₂ v₁ (Sum.inr (edgeTgt e)) = corner u₁ v₁ (Sum.inr (edgeTgt e)) := by
              by_cases hTR : (Sum.inr (edgeTgt e) : SeedV m) = vR
              · rw [hTR, hcorner_R, hcorner_R]
              · have hTL : (Sum.inr (edgeTgt e) : SeedV m) ≠ vL := by simp [vL]
                rw [hcorner_other _ _ _ hTL hTR, hcorner_other _ _ _ hTL hTR]
            rw [hA, hB]
          rw [h1, h2]; ring
        · have hneR : (Sum.inr (edgeTgt e) : SeedV m) ≠ vR := fun h => hT (Sum.inr.inj h)
          have hneL : (Sum.inr (edgeTgt e) : SeedV m) ≠ vL := by simp [vL]
          have h1 : edgePhi (corner u₂ v₂) ε e = edgePhi (corner u₂ v₁) ε e := by
            unfold edgePhi
            have hB : corner u₂ v₂ (Sum.inr (edgeTgt e)) = corner u₂ v₁ (Sum.inr (edgeTgt e)) := by
              rw [hcorner_other _ _ _ hneL hneR, hcorner_other _ _ _ hneL hneR]
            have hA : corner u₂ v₂ (Sum.inl (edgeSrc e)) = corner u₂ v₁ (Sum.inl (edgeSrc e)) := by
              by_cases hSL : (Sum.inl (edgeSrc e) : SeedV m) = vL
              · rw [hSL, hcorner_L, hcorner_L]
              · have hSR : (Sum.inl (edgeSrc e) : SeedV m) ≠ vR := by simp [vR]
                rw [hcorner_other _ _ _ hSL hSR, hcorner_other _ _ _ hSL hSR]
            rw [hA, hB]
          have h2 : edgePhi (corner u₁ v₂) ε e = edgePhi (corner u₁ v₁) ε e := by
            unfold edgePhi
            have hB : corner u₁ v₂ (Sum.inr (edgeTgt e)) = corner u₁ v₁ (Sum.inr (edgeTgt e)) := by
              rw [hcorner_other _ _ _ hneL hneR, hcorner_other _ _ _ hneL hneR]
            have hA : corner u₁ v₂ (Sum.inl (edgeSrc e)) = corner u₁ v₁ (Sum.inl (edgeSrc e)) := by
              by_cases hSL : (Sum.inl (edgeSrc e) : SeedV m) = vL
              · rw [hSL, hcorner_L, hcorner_L]
              · have hSR : (Sum.inl (edgeSrc e) : SeedV m) ≠ vR := by simp [vR]
                rw [hcorner_other _ _ _ hSL hSR, hcorner_other _ _ _ hSL hSR]
            rw [hA, hB]
          rw [h1, h2]; ring
      · intro h; exact False.elim (h (Finset.mem_univ e₀))
    have halt_ne :
        F p (corner u₂ v₂) - F p (corner u₂ v₁) - F p (corner u₁ v₂) + F p (corner u₁ v₁) ≠ 0 := by
      rw [halt]
      exact mul_ne_zero hcoeff_ne hcross.ne
    by_cases h22 : F p (corner u₂ v₂) ≠ 0
    · exact ⟨corner u₂ v₂, hm22, h22⟩
    by_cases h21 : F p (corner u₂ v₁) ≠ 0
    · exact ⟨corner u₂ v₁, hm21, h21⟩
    by_cases h12 : F p (corner u₁ v₂) ≠ 0
    · exact ⟨corner u₁ v₂, hm12, h12⟩
    by_cases h11 : F p (corner u₁ v₁) ≠ 0
    · exact ⟨corner u₁ v₁, hm11, h11⟩
    push Not at h22 h21 h12 h11
    exfalso
    apply halt_ne
    rw [h22, h21, h12, h11]
    ring
  obtain ⟨r, hrB₀, hr_avoid⟩ :=
    exists_avoid_finset_ball B₀ CoeffSet F hF_cont hF_nondeg r₀ δ hδ Subset.rfl
  let Θ : ℝ := ∑ e : MidEdge m, (q : ℝ) * |edgePhi r ε e|
  have hΘ_bound : Θ < ε ^ 2 / 30 := by
    have hsum_le : Θ ≤ (Ecard : ℝ) * ((q : ℝ) * (128 * ε ^ 3 * M_X ^ 4)) := by
      calc Θ = ∑ e : MidEdge m, (q : ℝ) * |edgePhi r ε e| := rfl
        _ ≤ ∑ _e : MidEdge m, (q : ℝ) * (128 * ε ^ 3 * M_X ^ 4) := by
            refine Finset.sum_le_sum fun e _ => ?_
            exact mul_le_mul_of_nonneg_left (hB₀_edge r hrB₀ e).2.2.2.2.2 (Nat.cast_nonneg q)
        _ = (Ecard : ℝ) * ((q : ℝ) * (128 * ε ^ 3 * M_X ^ 4)) := by
            simp [Ecard]
    have hε_eq : (q : ℝ) * ((Ecard : ℝ) + 1) * M_X ^ 4 * ε = 1 / 10000 := by
      dsimp only [ε]
      have hden : 10000 * (q : ℝ) * ((Ecard : ℝ) + 1) * M_X ^ 4 ≠ 0 := by
        have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
        positivity
      field_simp [hden]
    have hlt_step : (Ecard : ℝ) * ((q : ℝ) * (128 * ε ^ 3 * M_X ^ 4)) <
        128 * ((q : ℝ) * ((Ecard : ℝ) + 1) * M_X ^ 4 * ε) * ε ^ 2 := by
      have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
      have h1 : 0 < 128 * (q : ℝ) * M_X ^ 4 * ε ^ 3 := by positivity
      linarith
    rw [hε_eq] at hlt_step
    have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
    linarith only [hsum_le, hlt_step, hε2]
  have hΘ_lt_pi : Θ < Real.pi := by
    have hε10 : ε ≤ 1 / 10 := by nlinarith only [hε, hM1, hεM]
    have hε2 : ε ^ 2 ≤ 1 / 100 := by nlinarith only [hε, hε10]
    linarith only [hΘ_bound, hε2, Real.pi_gt_three]
  have hang_diff_le : ∀ c₁ c₂ : ExpGrid m q, |angSum r ε c₂ - angSum r ε c₁| ≤ Θ := by
    intro c₁ c₂
    have hsub : angSum r ε c₂ - angSum r ε c₁ =
        ∑ e : MidEdge m, (((c₂ e).val : ℝ) - ((c₁ e).val : ℝ)) * edgePhi r ε e := by
      unfold angSum
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun e _ => by ring
    rw [hsub]
    calc |∑ e : MidEdge m, (((c₂ e).val : ℝ) - ((c₁ e).val : ℝ)) * edgePhi r ε e|
        ≤ ∑ e : MidEdge m, |(((c₂ e).val : ℝ) - ((c₁ e).val : ℝ)) * edgePhi r ε e| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ e : MidEdge m, (q : ℝ) * |edgePhi r ε e| := by
          refine Finset.sum_le_sum fun e _ => ?_
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          have h1 : ((c₁ e).val : ℝ) < (q : ℝ) := by exact_mod_cast (c₁ e).isLt
          have h2 : ((c₂ e).val : ℝ) < (q : ℝ) := by exact_mod_cast (c₂ e).isLt
          have h1_0 : (0 : ℝ) ≤ ((c₁ e).val : ℝ) := Nat.cast_nonneg _
          have h2_0 : (0 : ℝ) ≤ ((c₂ e).val : ℝ) := Nat.cast_nonneg _
          rw [abs_le]
          constructor <;> linarith only [h1, h2, h1_0, h2_0]
  have hang_abs_le : ∀ c : ExpGrid m q, |angSum r ε c| ≤ Θ := by
    intro c
    let c0 : ExpGrid m q := fun _ => ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) hq⟩
    have h0 : angSum r ε c0 = 0 := by simp [angSum, c0]
    have hd := hang_diff_le c0 c
    rw [h0, sub_zero] at hd
    exact hd
  have hseed_margin : ∀ v₁ v₂ : SeedV m, v₁ ≠ v₂ →
      ε ^ 2 / 30 ≤ r v₁ - r v₂ * Real.cos (seedAngle ε v₂ - seedAngle ε v₁) := by
    intro v₁ v₂ hvne
    have hr1 := hB₀_rad r hrB₀ v₁
    have hr2 := hB₀_rad r hrB₀ v₂
    have hpi := (dist_pi_lt_iff hδ).mp (Metric.mem_ball.mp hrB₀)
    have hε10 : ε ≤ 1 / 10 := by nlinarith
    cases v₁ with
    | inl S₁ =>
      cases v₂ with
      | inl S₂ =>
        have hSne : S₁.val ≠ S₂.val := fun h => hvne (congrArg Sum.inl (Subtype.ext h))
        have h1 := abs_le.mp (by simpa [Real.dist_eq, r₀, baseRadius, δ] using (hpi (Sum.inl S₁)).le)
        have h2 := abs_le.mp (by simpa [Real.dist_eq, r₀, baseRadius, δ] using (hpi (Sum.inl S₂)).le)
        have hdiff : -(1 / 8) * ε ^ 2 * |sumQ S₁.val - sumQ S₂.val| - 2 * ε ^ 5 ≤
            r (Sum.inl S₁) - r (Sum.inl S₂) := by
          have habs := abs_le.mp (le_refl |sumQ S₁.val - sumQ S₂.val|)
          nlinarith
        have hang : seedAngle ε (Sum.inl S₂) - seedAngle ε (Sum.inl S₁) =
            ε * sumX S₂.val - ε * sumX S₁.val := by
          dsimp only [seedAngle]; ring
        rw [hang]
        exact same_side_radial_margin hSne hε hεM (by linarith [hr1.1]) hr2.1 hdiff
      | inr T₂ =>
        have hang : seedAngle ε (Sum.inr T₂) - seedAngle ε (Sum.inl S₁) =
            (ε * sumX T₂.val - ε * sumX S₁.val) - Real.pi := by
          dsimp only [seedAngle]; ring
        rw [hang, cos_sub_pi_eq]
        have hd_abs : |ε * sumX T₂.val - ε * sumX S₁.val| ≤ 1 / 10 := by
          rw [abs_le]
          constructor <;> nlinarith [sumX_nonneg S₁.val, sumX_le_maxX S₁.val,
            sumX_nonneg T₂.val, sumX_le_maxX T₂.val]
        have hcos_pos : 0 ≤ Real.cos (ε * sumX T₂.val - ε * sumX S₁.val) := by
          have hc := Real.one_sub_sq_div_two_le_cos (x := ε * sumX T₂.val - ε * sumX S₁.val)
          have hsq : (ε * sumX T₂.val - ε * sumX S₁.val) ^ 2 ≤ 1 / 100 := by
            have := abs_le.mp hd_abs; nlinarith
          linarith
        nlinarith
    | inr T₁ =>
      cases v₂ with
      | inl S₂ =>
        have hang : seedAngle ε (Sum.inl S₂) - seedAngle ε (Sum.inr T₁) =
            (ε * sumX S₂.val - ε * sumX T₁.val) + Real.pi := by
          dsimp only [seedAngle]; ring
        rw [hang, cos_add_pi_eq]
        have hd_abs : |ε * sumX S₂.val - ε * sumX T₁.val| ≤ 1 / 10 := by
          rw [abs_le]
          constructor <;> nlinarith [sumX_nonneg S₂.val, sumX_le_maxX S₂.val,
            sumX_nonneg T₁.val, sumX_le_maxX T₁.val]
        have hcos_pos : 0 ≤ Real.cos (ε * sumX S₂.val - ε * sumX T₁.val) := by
          have hc := Real.one_sub_sq_div_two_le_cos (x := ε * sumX S₂.val - ε * sumX T₁.val)
          have hsq : (ε * sumX S₂.val - ε * sumX T₁.val) ^ 2 ≤ 1 / 100 := by
            have := abs_le.mp hd_abs; nlinarith
          linarith
        nlinarith
      | inr T₂ =>
        have hTne : T₁.val ≠ T₂.val := fun h => hvne (congrArg Sum.inr (Subtype.ext h))
        have h1 := abs_le.mp (by simpa [Real.dist_eq, r₀, baseRadius, δ] using (hpi (Sum.inr T₁)).le)
        have h2 := abs_le.mp (by simpa [Real.dist_eq, r₀, baseRadius, δ] using (hpi (Sum.inr T₂)).le)
        have hdiff : -(1 / 8) * ε ^ 2 * |sumQ T₁.val - sumQ T₂.val| - 2 * ε ^ 5 ≤
            r (Sum.inr T₁) - r (Sum.inr T₂) := by
          have habs := abs_le.mp (le_refl |sumQ T₁.val - sumQ T₂.val|)
          nlinarith
        have hang : seedAngle ε (Sum.inr T₂) - seedAngle ε (Sum.inr T₁) =
            ε * sumX T₂.val - ε * sumX T₁.val := rfl
        rw [hang]
        exact same_side_radial_margin hTne hε hεM (by linarith [hr1.1]) hr2.1 hdiff
  have hstrict_sep : ∀ (p₁ p₂ : SeedV m × ExpGrid m q), p₁ ≠ p₂ →
      inner ℝ (liftedPt r ε p₂.1 p₂.2) (polarPt 1 (seedAngle ε p₁.1 + angSum r ε p₁.2)) <
      inner ℝ (liftedPt r ε p₁.1 p₁.2) (polarPt 1 (seedAngle ε p₁.1 + angSum r ε p₁.2)) := by
    intro ⟨v₁, c₁⟩ ⟨v₂, c₂⟩ hpne
    rw [liftedPt, liftedPt, inner_polarPt, inner_polarPt, sub_self, Real.cos_zero, mul_one, mul_one,
        mul_one]
    have hr1 := hB₀_rad r hrB₀ v₁
    have hr2 := hB₀_rad r hrB₀ v₂
    by_cases hv : v₁ = v₂
    · subst hv
      have hcne : c₁ ≠ c₂ := fun h => hpne (Prod.ext rfl h)
      have hmem : (c₁, c₂) ∈ CoeffSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcne⟩
      have hFne : F (c₁, c₂) r ≠ 0 := hr_avoid (c₁, c₂) hmem
      have hψ_ne : angSum r ε c₂ - angSum r ε c₁ ≠ 0 := by
        intro h0
        apply hFne
        have hEq : F (c₁, c₂) r = -(angSum r ε c₂ - angSum r ε c₁) := by
          dsimp only [F]; unfold angSum
          rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun e _ => by ring
        rw [hEq, h0, neg_zero]
      let ψ := angSum r ε c₂ - angSum r ε c₁
      have hψ_le : |ψ| ≤ Real.pi := le_trans (hang_diff_le c₁ c₂) hΘ_lt_pi.le
      have hcos_lt : Real.cos ψ < 1 := by
        have hc := Real.cos_le_one_sub_mul_cos_sq hψ_le
        have hpos : 0 < 2 / Real.pi ^ 2 * ψ ^ 2 := by
          have hsq : 0 < ψ ^ 2 := sq_pos_of_ne_zero hψ_ne
          have hpi : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
          positivity
        linarith
      have hang_eq : (seedAngle ε v₁ + angSum r ε c₂) - (seedAngle ε v₁ + angSum r ε c₁) = ψ := by
        dsimp only [ψ]; ring
      rw [hang_eq]
      nlinarith
    · let α := seedAngle ε v₂ - seedAngle ε v₁
      let ψ := angSum r ε c₂ - angSum r ε c₁
      have hang_eq : (seedAngle ε v₂ + angSum r ε c₂) - (seedAngle ε v₁ + angSum r ε c₁) = α + ψ := by
        dsimp only [α, ψ]; ring
      rw [hang_eq]
      have hcos_pert : Real.cos (α + ψ) ≤ Real.cos α + |ψ| := by
        linarith [(abs_le.mp (abs_cos_add_sub_cos_le α ψ)).2]
      have hψ_le : |ψ| ≤ Θ := hang_diff_le c₁ c₂
      have hm := hseed_margin v₁ v₂ hv
      nlinarith
  have hinj : Function.Injective (fun p : SeedV m × ExpGrid m q => liftedPt r ε p.1 p.2) := by
    intro p₁ p₂ heq
    dsimp only at heq
    by_contra hne
    have hlt := hstrict_sep p₁ p₂ hne
    rw [heq] at hlt
    exact lt_irrefl _ hlt
  let P : Finset ℝ² := Finset.univ.image (fun p : SeedV m × ExpGrid m q => liftedPt r ε p.1 p.2)
  have hP_card : P.card = 2 * Fintype.card (LayerL m) * Fintype.card (ExpGrid m q) := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod,
        Fintype.card_sum, card_layerR_eq_layerL]
    ring
  have hP_conv : EuclideanGeometry.ConvexIndep (P : Set ℝ²) := by
    refine convexIndep_of_strict_inner fun a ha => ?_
    obtain ⟨p₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
    refine ⟨polarPt 1 (seedAngle ε p₁.1 + angSum r ε p₁.2), fun b hb hba => ?_⟩
    obtain ⟨p₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
    exact hstrict_sep p₁ p₂ (fun h => hba (by rw [h]))
  have hleft_neg : ∀ (S : LayerL m) (c : ExpGrid m q), (liftedPt r ε (Sum.inl S) c) 0 < 0 := by
    intro S c
    rw [liftedPt, polarPt, pt2_apply_zero]
    have hang : seedAngle ε (Sum.inl S) + angSum r ε c = (ε * sumX S.val + angSum r ε c) + Real.pi := by
      dsimp only [seedAngle]; ring
    rw [hang, cos_add_pi_eq]
    have hε10 : ε ≤ 1 / 10 := by nlinarith only [hε, hM1, hεM]
    have hε2 : ε ^ 2 ≤ 1 / 100 := by nlinarith only [hε, hε10]
    have hsum_abs : |ε * sumX S.val + angSum r ε c| ≤ 1 / 2 := by
      have h1 : 0 ≤ ε * sumX S.val := mul_nonneg hε.le (sumX_nonneg _)
      have h2 : ε * sumX S.val ≤ 1 / 10 := by
        have := mul_le_mul_of_nonneg_left (sumX_le_maxX S.val) hε.le
        linarith only [this, hεM]
      have h3 : |angSum r ε c| ≤ 1 / 10 := by linarith only [hang_abs_le c, hΘ_bound, hε2]
      have h3b := abs_le.mp h3
      rw [abs_le]; constructor <;> linarith only [h1, h2, h3b.1, h3b.2]
    have hcos_pos : 0 < Real.cos (ε * sumX S.val + angSum r ε c) := by
      have hc := Real.one_sub_sq_div_two_le_cos (x := ε * sumX S.val + angSum r ε c)
      have hsq : (ε * sumX S.val + angSum r ε c) ^ 2 ≤ 1 / 4 := by
        have := abs_le.mp hsum_abs; nlinarith only [this.1, this.2]
      linarith only [hc, hsq]
    have hrpos : 0 < r (Sum.inl S) := by linarith only [(hB₀_rad r hrB₀ (Sum.inl S)).1]
    nlinarith only [hrpos, hcos_pos]
  have hright_pos : ∀ (T : LayerR m) (c : ExpGrid m q), 0 < (liftedPt r ε (Sum.inr T) c) 0 := by
    intro T c
    rw [liftedPt, polarPt, pt2_apply_zero]
    dsimp only [seedAngle]
    have hε10 : ε ≤ 1 / 10 := by nlinarith only [hε, hM1, hεM]
    have hε2 : ε ^ 2 ≤ 1 / 100 := by nlinarith only [hε, hε10]
    have hsum_abs : |ε * sumX T.val + angSum r ε c| ≤ 1 / 2 := by
      have h1 : 0 ≤ ε * sumX T.val := mul_nonneg hε.le (sumX_nonneg _)
      have h2 : ε * sumX T.val ≤ 1 / 10 := by
        have := mul_le_mul_of_nonneg_left (sumX_le_maxX T.val) hε.le
        linarith only [this, hεM]
      have h3 : |angSum r ε c| ≤ 1 / 10 := by linarith only [hang_abs_le c, hΘ_bound, hε2]
      have h3b := abs_le.mp h3
      rw [abs_le]; constructor <;> linarith only [h1, h2, h3b.1, h3b.2]
    have hcos_pos : 0 < Real.cos (ε * sumX T.val + angSum r ε c) := by
      have hc := Real.one_sub_sq_div_two_le_cos (x := ε * sumX T.val + angSum r ε c)
      have hsq : (ε * sumX T.val + angSum r ε c) ^ 2 ≤ 1 / 4 := by
        have := abs_le.mp hsum_abs; nlinarith only [this.1, this.2]
      linarith only [hc, hsq]
    have hrpos : 0 < r (Sum.inr T) := by linarith only [(hB₀_rad r hrB₀ (Sum.inr T)).1]
    nlinarith only [hrpos, hcos_pos]
  let GoodPairs : Finset (MidEdge m × ExpGrid m q) :=
    Finset.univ.filter (fun p => (p.2 p.1).val + 1 < q)
  have hGood_card :
      q * GoodPairs.card = (q - 1) * Fintype.card (MidEdge m) * Fintype.card (ExpGrid m q) :=
    card_goodPairs hq
  let pairMap : (MidEdge m × ExpGrid m q) → Sym2 ℝ² := fun p =>
    let j : Fin q := if h : (p.2 p.1).val + 1 < q then ⟨(p.2 p.1).val + 1, h⟩ else p.2 p.1
    s(liftedPt r ε (Sum.inl (edgeSrc p.1)) p.2,
      liftedPt r ε (Sum.inr (edgeTgt p.1)) (Function.update p.2 p.1 j))
  have hGood_le_unit : GoodPairs.card ≤ unitDistNum P := by
    unfold unitDistNum
    refine Finset.card_le_card_of_injOn pairMap ?_ ?_
    · intro ⟨e, c⟩ hmem
      have hlt : (c e).val + 1 < q := (Finset.mem_filter.mp (Finset.mem_coe.mp hmem)).2
      let c' : ExpGrid m q := Function.update c e ⟨(c e).val + 1, hlt⟩
      have hpm : pairMap (e, c) =
          s(liftedPt r ε (Sum.inl (edgeSrc e)) c, liftedPt r ε (Sum.inr (edgeTgt e)) c') := by
        simp [pairMap, hlt, c']
      rw [Finset.mem_coe, Finset.mem_filter, hpm]
      refine ⟨?_, ?_⟩
      · rw [Finset.mem_sym2_iff]
        intro x hx
        rcases Sym2.mem_iff.mp hx with rfl | rfl
        · exact Finset.mem_image.mpr ⟨(Sum.inl (edgeSrc e), c), Finset.mem_univ _, rfl⟩
        · exact Finset.mem_image.mpr ⟨(Sum.inr (edgeTgt e), c'), Finset.mem_univ _, rfl⟩
      · have hdist1 : dist (liftedPt r ε (Sum.inl (edgeSrc e)) c)
            (liftedPt r ε (Sum.inr (edgeTgt e)) c') = 1 := by
          apply dist_eq_one_of_sq
          rw [liftedPt, liftedPt, dist_polarPt_sq]
          have hang_up : angSum r ε c' - angSum r ε c = edgePhi r ε e := by
            have h := angSum_update r ε c e ⟨(c e).val + 1, hlt⟩
            dsimp only at h
            rw [h]
            push_cast
            ring
          have hX_step : sumX (edgeTgt e).val - sumX (edgeSrc e).val = tenPow (edgeElem e).val := by
            unfold sumX edgeTgt edgeSrc edgeElem
            dsimp only
            rw [Finset.sum_insert e.2.2]
            ring
          have hang_diff :
              (seedAngle ε (Sum.inl (edgeSrc e)) + angSum r ε c) -
              (seedAngle ε (Sum.inr (edgeTgt e)) + angSum r ε c') =
              Real.pi - theta (r (Sum.inl (edgeSrc e))) (r (Sum.inr (edgeTgt e))) := by
            dsimp only [seedAngle]
            unfold edgePhi at hang_up
            linear_combination -hang_up - ε * hX_step
          rw [hang_diff, cos_pi_sub_eq]
          have hed := hB₀_edge r hrB₀ e
          have harg_pos : 0 < cosArg (r (Sum.inl (edgeSrc e))) (r (Sum.inr (edgeTgt e))) := by
            unfold cosArg; apply div_pos <;> nlinarith only [hed.1, hed.2.1, hed.2.2.1, hed.2.2.2.1]
          have harg_lt1 : cosArg (r (Sum.inl (edgeSrc e))) (r (Sum.inr (edgeTgt e))) < 1 := by
            unfold cosArg
            rw [div_lt_one (by nlinarith only [hed.1, hed.2.2.1])]
            nlinarith only [hed.2.2.2.2.1, hed.1, hed.2.2.1]
          rw [theta, Real.cos_arccos (by linarith only [harg_pos]) harg_lt1.le]
          unfold cosArg
          have hrL_ne : r (Sum.inl (edgeSrc e)) ≠ 0 := by linarith only [hed.1]
          have hrR_ne : r (Sum.inr (edgeTgt e)) ≠ 0 := by linarith only [hed.2.2.1]
          field_simp [hrL_ne, hrR_ne]
          ring
        set s0 := s(liftedPt r ε (Sum.inl (edgeSrc e)) c, liftedPt r ε (Sum.inr (edgeTgt e)) c')
        have hout : s(s0.out.1, s0.out.2) = s0 := Quot.out_eq s0
        have hpair := Sym2.eq_iff.mp hout
        rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]; exact hdist1
        · rw [h1, h2, dist_comm]; exact hdist1
    · intro ⟨e₁, c₁⟩ h1 ⟨e₂, c₂⟩ h2 heq
      have hlt1 : (c₁ e₁).val + 1 < q := (Finset.mem_filter.mp (Finset.mem_coe.mp h1)).2
      have hlt2 : (c₂ e₂).val + 1 < q := (Finset.mem_filter.mp (Finset.mem_coe.mp h2)).2
      simp only [pairMap, hlt1, hlt2, ↓reduceDIte] at heq
      rcases Sym2.eq_iff.mp heq with ⟨hL, hR⟩ | ⟨hLR, _⟩
      · have h1' := Prod.mk.inj (hinj hL)
        have h2' := Prod.mk.inj (hinj hR)
        have hS : edgeSrc e₁ = edgeSrc e₂ := Sum.inl.inj h1'.1
        have hT : edgeTgt e₁ = edgeTgt e₂ := Sum.inr.inj h2'.1
        exact Prod.ext (edge_endpoints_injective hS hT) h1'.2
      · exfalso
        have hneg := hleft_neg (edgeSrc e₁) c₁
        have hpos := hright_pos (edgeTgt e₂) (Function.update c₂ e₂ ⟨(c₂ e₂).val + 1, hlt2⟩)
        rw [hLR] at hneg
        linarith
  refine ⟨P, hP_card, hP_conv, ?_⟩
  rw [← hGood_card]
  exact Nat.mul_le_mul_left q hGood_le_unit

/- ## Section 6: Public master theorems for Erdős #96 and Erdős #97 -/

/-- For every `K, N₀ : ℕ`, there exists a convex-independent finite set `P : Finset ℝ²` with
`N₀ ≤ P.card` and `K * P.card ≤ unitDistNum P`. -/
theorem exists_convexIndep_high_unitDist (K N₀ : ℕ) :
    ∃ P : Finset ℝ², N₀ ≤ P.card ∧ EuclideanGeometry.ConvexIndep (P : Set ℝ²) ∧
      K * P.card ≤ unitDistNum P := by
  let m := 4 * K
  let q := max 2 N₀
  have hq : 2 ≤ q := le_max_left 2 N₀
  obtain ⟨P, hP_card, hP_conv, hP_unit⟩ := exists_middle_levels_convex_set m q hq
  have hL1 : 1 ≤ Fintype.card (LayerL m) := one_le_card_layerL m
  have hE_eq : Fintype.card (MidEdge m) = (m + 1) * Fintype.card (LayerL m) := card_midEdge m
  have hE1 : 1 ≤ Fintype.card (MidEdge m) := by
    rw [hE_eq]
    calc 1 = 1 * 1 := rfl
      _ ≤ (m + 1) * Fintype.card (LayerL m) := Nat.mul_le_mul (by omega) hL1
  have hExp_ge_q : q ≤ Fintype.card (ExpGrid m q) := by
    rw [Fintype.card_fun, Fintype.card_fin]
    calc q = q ^ 1 := (pow_one q).symm
      _ ≤ q ^ Fintype.card (MidEdge m) := Nat.pow_le_pow_right (by omega) hE1
  have hN0 : N₀ ≤ P.card := by
    rw [hP_card]
    have hqN0 : N₀ ≤ q := le_max_right 2 N₀
    calc N₀ ≤ q := hqN0
      _ ≤ Fintype.card (ExpGrid m q) := hExp_ge_q
      _ = 1 * Fintype.card (ExpGrid m q) := (one_mul _).symm
      _ ≤ 2 * Fintype.card (LayerL m) * Fintype.card (ExpGrid m q) :=
          Nat.mul_le_mul_right _ (by omega)
  have hK : K * P.card ≤ unitDistNum P := by
    have hq_pos : 0 < q := by omega
    apply Nat.le_of_mul_le_mul_left _ hq_pos
    calc q * (K * P.card)
        = q * (K * (2 * Fintype.card (LayerL m) * Fintype.card (ExpGrid m q))) := by rw [hP_card]
      _ = (2 * q * K) * Fintype.card (LayerL m) * Fintype.card (ExpGrid m q) := by ring
      _ ≤ ((q - 1) * (m + 1)) * Fintype.card (LayerL m) * Fintype.card (ExpGrid m q) := by
          apply Nat.mul_le_mul_right
          apply Nat.mul_le_mul_right
          have h2q : q ≤ 2 * (q - 1) := by omega
          have h1 : 2 * q * K ≤ 4 * (q - 1) * K := by
            have := Nat.mul_le_mul_right (2 * K) h2q
            linarith
          have h2 : 4 * (q - 1) * K = (q - 1) * m := by dsimp only [m]; ring
          have h3 : (q - 1) * m ≤ (q - 1) * (m + 1) := Nat.mul_le_mul_left _ (Nat.le_succ m)
          omega
      _ = (q - 1) * Fintype.card (MidEdge m) * Fintype.card (ExpGrid m q) := by
          rw [hE_eq]; ring
      _ ≤ q * unitDistNum P := hP_unit
  exact ⟨P, hN0, hP_conv, hK⟩

/-- For every `k : ℕ`, there exists a nonempty convex-independent finite set `S : Finset ℝ²`
such that every vertex of `S` has at least `k` unit-distance neighbors in `S`. -/
theorem exists_convexIndep_min_unitDist_deg (k : ℕ) :
    ∃ S : Finset ℝ², S.Nonempty ∧ EuclideanGeometry.ConvexIndep (S : Set ℝ²) ∧
      ∀ p ∈ S, k ≤ (S.filter fun q => dist p q = 1).card := by
  let k' := max k 1
  obtain ⟨P, hcard, hconv, hunit⟩ := exists_convexIndep_high_unitDist k' 1
  have hPne : P.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨S, hSP, hSne, hdeg⟩ :=
    exists_k_core_of_unitDistNum (le_max_right k 1) hPne hunit
  exact ⟨S, hSne, convexIndep_mono (Finset.coe_subset.mpr hSP) hconv,
    fun p hp => le_trans (le_max_left k 1) (hdeg p hp)⟩

end OpenProofs.Lib.ConvexUnitDist
