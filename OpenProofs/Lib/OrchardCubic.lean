import FormalConjecturesUtil

/-!
# Reusable geometry library for Sylvester's Orchard Problem (`Erdos588` and `Erdos669`)

Provides:
1. A general double-counting upper bound for lines containing at least `k` points of a finite
   planar point set `S : Finset ℝ²`.
2. A parabola point configuration attaining `n.choose 2` ordinary lines (for `k = 2`).
3. The serpentine cubic `t ↦ (t, t / (1 + t^2))` sampled at `t_j = tan((j + 1/3) * π / n)`:
   - No 4 points are collinear.
   - `n^2 ≤ 6 * (linesWithPointsFor 3 S).ncard + 3 * n`, yielding `n^2 / 6 - O(n)` exact 3-point lines.
4. Asymptotic wrappers for `=O`, lower-bound `∀ᶠ`, and `¬ =o`.
-/

open EuclideanGeometry Filter Asymptotics
open scoped EuclideanGeometry

namespace OpenProofs.Lib

/-- Construct a point in `ℝ² = EuclideanSpace ℝ (Fin 2)` from its two coordinates. -/
noncomputable def orchardPt (x y : ℝ) : ℝ² :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, y]

@[simp] lemma orchardPt_zero (x y : ℝ) : orchardPt x y 0 = x := by
  simp [orchardPt]

@[simp] lemma orchardPt_one (x y : ℝ) : orchardPt x y 1 = y := by
  simp [orchardPt]

lemma orchardPt_ext {p q : ℝ²} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-- Two distinct points lying on a line spanned by two distinct points span the same line. -/
theorem affineSpan_pair_eq_of_mem {a b p q : ℝ²} (hab : a ≠ b) (hpq : p ≠ q)
    (hp : p ∈ affineSpan ℝ ({a, b} : Set ℝ²)) (hq : q ∈ affineSpan ℝ ({a, b} : Set ℝ²)) :
    affineSpan ℝ ({p, q} : Set ℝ²) = affineSpan ℝ ({a, b} : Set ℝ²) := by
  have hle : affineSpan ℝ ({p, q} : Set ℝ²) ≤ affineSpan ℝ ({a, b} : Set ℝ²) :=
    affineSpan_pair_le_of_mem_of_mem hp hq
  apply (AffineSubspace.eq_iff_direction_eq_of_mem
    (left_mem_affineSpan_pair ℝ p q) hp).mpr
  have hfin : FiniteDimensional ℝ (affineSpan ℝ ({a, b} : Set ℝ²)).direction := by
    rw [direction_affineSpan, vectorSpan_pair]
    infer_instance
  apply Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le hle)
  rw [direction_affineSpan, vectorSpan_pair, finrank_span_singleton (vsub_ne_zero.mpr hpq),
      direction_affineSpan, vectorSpan_pair, finrank_span_singleton (vsub_ne_zero.mpr hab)]

/-- Double-counting upper bound: any family `T` of distinct determined lines each meeting a finite
point set `S` in at least `k` points satisfies `T.ncard * k.choose 2 ≤ S.card.choose 2`. -/
theorem card_lines_mul_choose_two_le (S : Finset ℝ²) (k : ℕ)
    (T : Set (AffineSubspace ℝ ℝ²))
    (hdet : ∀ L ∈ T, ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ affineSpan ℝ ({p, q} : Set ℝ²) = L)
    (hcard : ∀ L ∈ T, k ≤ ((L : Set ℝ²) ∩ (S : Set ℝ²)).ncard) :
    T.Finite ∧ T.ncard * k.choose 2 ≤ S.card.choose 2 := by
  classical
  have hTsub : T ⊆ (fun pq : ℝ² × ℝ² => affineSpan ℝ ({pq.1, pq.2} : Set ℝ²)) ''
      ((S : Set ℝ²) ×ˢ (S : Set ℝ²)) := by
    intro L hL
    obtain ⟨p, hp, q, hq, -, rfl⟩ := hdet L hL
    exact ⟨(p, q), Set.mk_mem_prod (Finset.mem_coe.2 hp) (Finset.mem_coe.2 hq), rfl⟩
  have hTfin : T.Finite :=
    ((S.finite_toSet.prod S.finite_toSet).image _).subset hTsub
  refine ⟨hTfin, ?_⟩
  let Tf : Finset (AffineSubspace ℝ ℝ²) := hTfin.toFinset
  have hTcard : T.ncard = Tf.card := Set.ncard_eq_toFinset_card T hTfin
  rw [hTcard]
  let P : AffineSubspace ℝ ℝ² → Finset (Finset ℝ²) :=
    fun L => (S.filter (fun p => p ∈ L)).powersetCard 2
  have hPsub : ∀ L ∈ Tf, P L ⊆ S.powersetCard 2 := fun L _ =>
    Finset.powersetCard_mono (Finset.filter_subset _ _)
  have hPcard : ∀ L ∈ Tf, k.choose 2 ≤ (P L).card := by
    intro L hL
    have hLT : L ∈ T := hTfin.mem_toFinset.mp hL
    have hfilt : ((L : Set ℝ²) ∩ (S : Set ℝ²)).ncard = (S.filter (fun p => p ∈ L)).card := by
      rw [← Set.ncard_coe_finset]
      congr 1
      ext p
      simp [and_comm]
    rw [Finset.card_powersetCard]
    exact Nat.choose_le_choose 2 (hfilt ▸ hcard L hLT)
  have hdisj : Set.PairwiseDisjoint (Tf : Set (AffineSubspace ℝ ℝ²)) P := by
    intro L₁ hL₁ L₂ hL₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro e he₁ he₂
    have he1 := Finset.mem_powersetCard.mp he₁
    have he2 := Finset.mem_powersetCard.mp he₂
    obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.mp he1.2
    have hp1 : p ∈ L₁ := (Finset.mem_filter.mp (he1.1 (by simp))).2
    have hq1 : q ∈ L₁ := (Finset.mem_filter.mp (he1.1 (by simp))).2
    have hp2 : p ∈ L₂ := (Finset.mem_filter.mp (he2.1 (by simp))).2
    have hq2 : q ∈ L₂ := (Finset.mem_filter.mp (he2.1 (by simp))).2
    obtain ⟨a₁, _, b₁, _, hab₁, rfl⟩ := hdet L₁ (hTfin.mem_toFinset.mp hL₁)
    obtain ⟨a₂, _, b₂, _, hab₂, rfl⟩ := hdet L₂ (hTfin.mem_toFinset.mp hL₂)
    have h1 := affineSpan_pair_eq_of_mem hab₁ hpq hp1 hq1
    have h2 := affineSpan_pair_eq_of_mem hab₂ hpq hp2 hq2
    exact hne (h1.symm.trans h2)
  calc
    Tf.card * k.choose 2
        = ∑ _L ∈ Tf, k.choose 2 := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ L ∈ Tf, (P L).card := Finset.sum_le_sum hPcard
    _ = (Tf.biUnion P).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (S.powersetCard 2).card := Finset.card_le_card (Finset.biUnion_subset.mpr hPsub)
    _ = S.card.choose 2 := Finset.card_powersetCard 2 S

/-- Cross-product characterization of membership in a non-vertical line `affineSpan ℝ {p, q}`. -/
lemma mem_affineSpan_pair_iff_cross {p q r : ℝ²} (h0 : q 0 ≠ p 0) :
    r ∈ affineSpan ℝ ({p, q} : Set ℝ²) ↔
      (q 0 - p 0) * (r 1 - p 1) = (r 0 - p 0) * (q 1 - p 1) := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨s, hs⟩
    have h0' : r 0 = p 0 + s * (q 0 - p 0) := by
      rw [← hs]
      simp [AffineMap.lineMap_apply]
      ring
    have h1' : r 1 = p 1 + s * (q 1 - p 1) := by
      rw [← hs]
      simp [AffineMap.lineMap_apply]
      ring
    rw [h0', h1']
    ring
  · intro hcross
    refine ⟨(r 0 - p 0) / (q 0 - p 0), orchardPt_ext ?_ ?_⟩
    · simp only [AffineMap.lineMap_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
        vsub_eq_sub, vadd_eq_add, smul_eq_mul]
      have hne : q 0 - p 0 ≠ 0 := sub_ne_zero.mpr h0
      field_simp
      ring
    · simp only [AffineMap.lineMap_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
        vsub_eq_sub, vadd_eq_add, smul_eq_mul]
      have hne : q 0 - p 0 ≠ 0 := sub_ne_zero.mpr h0
      field_simp
      linarith

/-- Points on the parabola `t ↦ (t, t^2)`. -/
noncomputable def parabolaPt (t : ℝ) : ℝ² := orchardPt t (t ^ 2)

lemma parabolaPt_injective : Function.Injective parabolaPt := by
  intro a b h
  have h0 := congr_arg (fun p : ℝ² => p 0) h
  simpa [parabolaPt] using h0

lemma mem_affineSpan_parabolaPt_iff {a b c : ℝ} (hab : a ≠ b) :
    parabolaPt c ∈ affineSpan ℝ ({parabolaPt a, parabolaPt b} : Set ℝ²) ↔ c = a ∨ c = b := by
  rw [mem_affineSpan_pair_iff_cross (by simpa [parabolaPt] using hab.symm)]
  simp only [parabolaPt, orchardPt_zero, orchardPt_one]
  have hfac : (b - a) * (c ^ 2 - a ^ 2) - (c - a) * (b ^ 2 - a ^ 2) =
      (b - a) * (c - a) * (c - b) := by ring
  constructor
  · intro h
    have hz : (b - a) * (c - a) * (c - b) = 0 := by linarith
    rcases mul_eq_zero.mp hz with h1 | h2
    · rcases mul_eq_zero.mp h1 with hba | hca
      · exact (hab (sub_eq_zero.mp hba).symm).elim
      · exact Or.inl (sub_eq_zero.mp hca)
    · exact Or.inr (sub_eq_zero.mp h2)
  · rintro (rfl | rfl) <;> ring

/-- For every `n`, there is a set of `n` points in `ℝ²` determining `n.choose 2` ordinary lines. -/
theorem exists_parabola_finset (n : ℕ) :
    ∃ S : Finset ℝ², S.card = n ∧
      (EuclideanGeometry.linesWithPointsFor 2 (S : Set ℝ²)).ncard = n.choose 2 := by
  classical
  let f : ℕ → ℝ² := fun i => parabolaPt (i : ℝ)
  have hf_inj : Function.Injective f := fun i j hij =>
    Nat.cast_injective (parabolaPt_injective hij)
  let S : Finset ℝ² := (Finset.range n).image f
  have hScard : S.card = n := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_range]
  refine ⟨S, hScard, ?_⟩
  have hup := card_lines_mul_choose_two_le S 2 (EuclideanGeometry.linesWithPointsFor 2 (S : Set ℝ²))
    (fun L hL => by
      obtain ⟨⟨p, hp, q, hq, hpq, rfl⟩, -⟩ := hL
      exact ⟨p, Finset.mem_coe.1 hp, q, Finset.mem_coe.1 hq, hpq, rfl⟩)
    (fun L hL => hL.2.ge)
  have hle : (EuclideanGeometry.linesWithPointsFor 2 (S : Set ℝ²)).ncard ≤ n.choose 2 := by
    simpa [hScard] using hup.2
  refine le_antisymm hle ?_
  let g : Finset ℝ² → AffineSubspace ℝ ℝ² := fun e => affineSpan ℝ (e : Set ℝ²)
  have hg_inter : ∀ e ∈ S.powersetCard 2, (g e : Set ℝ²) ∩ (S : Set ℝ²) = (e : Set ℝ²) := by
    intro e he
    have he' := Finset.mem_powersetCard.mp he
    obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.mp he'.2
    have hpS : p ∈ S := he'.1 (by simp)
    have hqS : q ∈ S := he'.1 (by simp)
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hpS
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hqS
    subst hi; subst hj
    have hij : (i : ℝ) ≠ (j : ℝ) := fun h => hpq (by simp [f, h])
    ext r
    simp only [g, Finset.coe_insert, Finset.coe_singleton, Set.mem_inter_iff, SetLike.mem_coe,
      Finset.mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hrL, hrS⟩
      obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp hrS
      have hm := (mem_affineSpan_parabolaPt_iff hij).mp hrL
      rcases hm with hmi | hmj
      · exact Or.inl (by simp [f, hmi])
      · exact Or.inr (by simp [f, hmj])
    · rintro (rfl | rfl)
      · exact ⟨left_mem_affineSpan_pair ℝ _ _, hpS⟩
      · exact ⟨right_mem_affineSpan_pair ℝ _ _, hqS⟩
  have hg_mem : ∀ e ∈ S.powersetCard 2, g e ∈ EuclideanGeometry.linesWithPointsFor 2 (S : Set ℝ²) := by
    intro e he
    have he' := Finset.mem_powersetCard.mp he
    obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.mp he'.2
    refine ⟨⟨p, Finset.mem_coe.2 (he'.1 (by simp)), q, Finset.mem_coe.2 (he'.1 (by simp)), hpq, ?_⟩, ?_⟩
    · simp [g]
    · rw [hg_inter {p, q} he, Set.ncard_coe_finset, Finset.card_pair hpq]
  have hg_inj : Set.InjOn g (S.powersetCard 2 : Set (Finset ℝ²)) := by
    intro e₁ he₁ e₂ he₂ hEq
    have h1 := hg_inter e₁ (Finset.mem_coe.1 he₁)
    have h2 := hg_inter e₂ (Finset.mem_coe.1 he₂)
    rw [hEq] at h1
    exact Finset.coe_injective (h1.symm.trans h2)
  have hsub : g '' (S.powersetCard 2 : Set (Finset ℝ²)) ⊆
      EuclideanGeometry.linesWithPointsFor 2 (S : Set ℝ²) := by
    rintro _ ⟨e, he, rfl⟩
    exact hg_mem e (Finset.mem_coe.1 he)
  calc
    n.choose 2 = (S.powersetCard 2).card := by rw [Finset.card_powersetCard, hScard]
    _ = ((S.powersetCard 2 : Set (Finset ℝ²))).ncard := (Set.ncard_coe_finset _).symm
    _ = (g '' (S.powersetCard 2 : Set (Finset ℝ²))).ncard := hg_inj.ncard_image.symm
    _ ≤ (EuclideanGeometry.linesWithPointsFor 2 (S : Set ℝ²)).ncard :=
        Set.ncard_le_ncard hsub hup.1

/-- Points on the serpentine cubic `t ↦ (t, t / (1 + t^2))`. -/
noncomputable def serpPt (t : ℝ) : ℝ² := orchardPt t (t / (1 + t ^ 2))

lemma serpPt_injective : Function.Injective serpPt := by
  intro a b h
  have h0 := congr_arg (fun p : ℝ² => p 0) h
  simpa [serpPt] using h0

/-- Exact collinearity criterion on the serpentine cubic. -/
lemma mem_affineSpan_serpPt_iff {a b c : ℝ} (hab : a ≠ b) :
    serpPt c ∈ affineSpan ℝ ({serpPt a, serpPt b} : Set ℝ²) ↔
      c = a ∨ c = b ∨ a + b + c = a * b * c := by
  rw [mem_affineSpan_pair_iff_cross (by simpa [serpPt] using hab.symm)]
  simp only [serpPt, orchardPt_zero, orchardPt_one]
  have ha : (0 : ℝ) < 1 + a ^ 2 := by positivity
  have hb : (0 : ℝ) < 1 + b ^ 2 := by positivity
  have hc : (0 : ℝ) < 1 + c ^ 2 := by positivity
  have hden : (1 + a ^ 2) * (1 + b ^ 2) * (1 + c ^ 2) ≠ 0 := by positivity
  have hid :
      (b - a) * (c / (1 + c ^ 2) - a / (1 + a ^ 2)) -
        (c - a) * (b / (1 + b ^ 2) - a / (1 + a ^ 2)) =
      (b - a) * (c - a) * (b - c) * (a + b + c - a * b * c) /
        ((1 + a ^ 2) * (1 + b ^ 2) * (1 + c ^ 2)) := by
    field_simp
    ring
  constructor
  · intro h
    have hzero : (b - a) * (c - a) * (b - c) * (a + b + c - a * b * c) /
        ((1 + a ^ 2) * (1 + b ^ 2) * (1 + c ^ 2)) = 0 := by linarith
    have hnum : (b - a) * (c - a) * (b - c) * (a + b + c - a * b * c) = 0 :=
      (div_eq_zero_iff.mp hzero).resolve_right hden
    rcases mul_eq_zero.mp hnum with h1 | h4
    · rcases mul_eq_zero.mp h1 with h2 | h3
      · rcases mul_eq_zero.mp h2 with hba | hca
        · exact (hab (sub_eq_zero.mp hba).symm).elim
        · exact Or.inl (sub_eq_zero.mp hca)
      · exact Or.inr (Or.inl (sub_eq_zero.mp h3).symm)
    · exact Or.inr (Or.inr (sub_eq_zero.mp h4))
  · intro h
    have hnum : (b - a) * (c - a) * (b - c) * (a + b + c - a * b * c) = 0 := by
      rcases h with rfl | rfl | hsum
      · ring
      · ring
      · rw [hsum]; ring
    rw [hnum, zero_div] at hid
    linarith

/-- Uniqueness of the third collinear point on the serpentine cubic. -/
lemma serpPt_third_unique {a b c d : ℝ} (hc : a + b + c = a * b * c) (hd : a + b + d = a * b * d) :
    c = d := by
  by_contra hcd
  have hsub : (1 - a * b) * (c - d) = 0 := by linarith
  have hab1 : a * b = 1 := by
    rcases mul_eq_zero.mp hsub with h1 | h2
    · linarith
    · exact (hcd (sub_eq_zero.mp h2)).elim
  rw [hab1, one_mul] at hc
  have hb : b = -a := by linarith
  rw [hb] at hab1
  nlinarith [sq_nonneg a]

/-- No 4 distinct points on the serpentine cubic are collinear. -/
theorem nonCollinearFor_four_serpPt :
    EuclideanGeometry.NonCollinearFor 4 (Set.range serpPt) := by
  classical
  intro A hA hfin hcard hcol
  let Af : Finset ℝ² := hfin.toFinset
  have hAfcard : Af.card = 4 := by
    rw [← Set.ncard_eq_toFinset_card A hfin, hcard]
  obtain ⟨p₁, hp₁⟩ := Finset.card_pos.mp (by omega : 0 < Af.card)
  have hc1 : (Af.erase p₁).card = 3 := by rw [Finset.card_erase_of_mem hp₁, hAfcard]
  obtain ⟨p₂, hp₂⟩ := Finset.card_pos.mp (by omega : 0 < (Af.erase p₁).card)
  have hc2 : ((Af.erase p₁).erase p₂).card = 2 := by rw [Finset.card_erase_of_mem hp₂, hc1]
  obtain ⟨p₃, p₄, h34, hpair⟩ := Finset.card_eq_two.mp hc2
  have hp₂A : p₂ ∈ Af := Finset.mem_of_mem_erase hp₂
  have h12 : p₁ ≠ p₂ := (Finset.ne_of_mem_erase hp₂).symm
  have hp₃e : p₃ ∈ (Af.erase p₁).erase p₂ := by rw [hpair]; simp
  have hp₄e : p₄ ∈ (Af.erase p₁).erase p₂ := by rw [hpair]; simp
  have hp₃A : p₃ ∈ Af := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp₃e)
  have hp₄A : p₄ ∈ Af := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp₄e)
  have h32 : p₃ ≠ p₂ := Finset.ne_of_mem_erase hp₃e
  have h31 : p₃ ≠ p₁ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hp₃e)
  have h42 : p₄ ≠ p₂ := Finset.ne_of_mem_erase hp₄e
  have h41 : p₄ ≠ p₁ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hp₄e)
  obtain ⟨t₁, ht₁⟩ := hA (hfin.mem_toFinset.mp hp₁)
  obtain ⟨t₂, ht₂⟩ := hA (hfin.mem_toFinset.mp hp₂A)
  obtain ⟨t₃, ht₃⟩ := hA (hfin.mem_toFinset.mp hp₃A)
  obtain ⟨t₄, ht₄⟩ := hA (hfin.mem_toFinset.mp hp₄A)
  have hp₃L : serpPt t₃ ∈ affineSpan ℝ ({serpPt t₁, serpPt t₂} : Set ℝ²) := by
    rw [ht₁, ht₂, ht₃]
    exact hcol.mem_affineSpan_of_mem_of_ne (hfin.mem_toFinset.mp hp₁)
      (hfin.mem_toFinset.mp hp₂A) (hfin.mem_toFinset.mp hp₃A) h12
  have hp₄L : serpPt t₄ ∈ affineSpan ℝ ({serpPt t₁, serpPt t₂} : Set ℝ²) := by
    rw [ht₁, ht₂, ht₄]
    exact hcol.mem_affineSpan_of_mem_of_ne (hfin.mem_toFinset.mp hp₁)
      (hfin.mem_toFinset.mp hp₂A) (hfin.mem_toFinset.mp hp₄A) h12
  have ht12 : t₁ ≠ t₂ := fun h => h12 (by rw [← ht₁, ← ht₂, h])
  have ht31 : t₃ ≠ t₁ := fun h => h31 (by rw [← ht₃, ← ht₁, h])
  have ht32 : t₃ ≠ t₂ := fun h => h32 (by rw [← ht₃, ← ht₂, h])
  have ht41 : t₄ ≠ t₁ := fun h => h41 (by rw [← ht₄, ← ht₁, h])
  have ht42 : t₄ ≠ t₂ := fun h => h42 (by rw [← ht₄, ← ht₂, h])
  have ht34 : t₃ ≠ t₄ := fun h => h34 (by rw [← ht₃, ← ht₄, h])
  have hsum3 : t₁ + t₂ + t₃ = t₁ * t₂ * t₃ := by
    rcases (mem_affineSpan_serpPt_iff ht12).mp hp₃L with h | h | h
    · exact (ht31 h).elim
    · exact (ht32 h).elim
    · exact h
  have hsum4 : t₁ + t₂ + t₄ = t₁ * t₂ * t₄ := by
    rcases (mem_affineSpan_serpPt_iff ht12).mp hp₄L with h | h | h
    · exact (ht41 h).elim
    · exact (ht42 h).elim
    · exact h
  exact ht34 (serpPt_third_unique hsum3 hsum4)

/-- Sampling angle `θ_j = (j + 1/3) * π / n`. -/
private noncomputable def orchardAngle (n j : ℕ) : ℝ := ((j : ℝ) + 1 / 3) * Real.pi / (n : ℝ)

private lemma orchardAngle_pos {n j : ℕ} (hn : 0 < n) : 0 < orchardAngle n j := by
  unfold orchardAngle
  have hpi : 0 < Real.pi := Real.pi_pos
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  positivity

private lemma orchardAngle_lt_pi {n j : ℕ} (hj : j < n) : orchardAngle n j < Real.pi := by
  unfold orchardAngle
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hj)
  have hj' : (j : ℝ) + 1 / 3 < (n : ℝ) := by
    have : (j : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hj
    linarith
  rw [div_lt_iff₀ hn']
  nlinarith [Real.pi_pos]

private lemma cos_orchardAngle_ne_zero {n j : ℕ} (hj : j < n) :
    Real.cos (orchardAngle n j) ≠ 0 := by
  intro hcos
  obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.mp hcos
  have hn : 0 < n := Nat.zero_lt_of_lt hj
  have hpos := orchardAngle_pos (j := j) hn
  have hlt := orchardAngle_lt_pi hj
  have hk0 : k = 0 := by
    have h1 : (-1 : ℤ) < k := by exact_mod_cast (by nlinarith [Real.pi_pos] : (-1 : ℝ) < (k : ℝ))
    have h2 : k < (1 : ℤ) := by exact_mod_cast (by nlinarith [Real.pi_pos] : (k : ℝ) < (1 : ℝ))
    omega
  rw [hk0] at hk
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  unfold orchardAngle at hk
  have hratio : 6 * (j : ℝ) + 2 = 3 * (n : ℝ) := by
    have h1 : ((j : ℝ) + 1 / 3) / (n : ℝ) = 1 / 2 := by
      have : (((j : ℝ) + 1 / 3) / (n : ℝ)) * Real.pi = (1 / 2) * Real.pi := by
        linarith [show ((j : ℝ) + 1 / 3) * Real.pi / (n : ℝ) = (((j : ℝ) + 1 / 3) / (n : ℝ)) * Real.pi by ring]
      exact mul_right_cancel₀ hpi this
    field_simp at h1
    linarith
  have hnat : 6 * j + 2 = 3 * n := by exact_mod_cast hratio
  omega

private lemma tan_orchardAngle_inj {n i j : ℕ} (hi : i < n) (hj : j < n)
    (h : Real.tan (orchardAngle n i) = Real.tan (orchardAngle n j)) : i = j := by
  have hci := cos_orchardAngle_ne_zero hi
  have hcj := cos_orchardAngle_ne_zero hj
  rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, div_eq_div_iff hci hcj] at h
  have hsin : Real.sin (orchardAngle n i - orchardAngle n j) = 0 := by
    rw [Real.sin_sub]
    linarith
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin
  have hn : 0 < n := Nat.zero_lt_of_lt hi
  have hi_pos := orchardAngle_pos (j := i) hn
  have hj_pos := orchardAngle_pos (j := j) hn
  have hi_lt := orchardAngle_lt_pi hi
  have hj_lt := orchardAngle_lt_pi hj
  have hk0 : k = 0 := by
    have h1 : (-1 : ℤ) < k := by exact_mod_cast (by nlinarith [Real.pi_pos] : (-1 : ℝ) < (k : ℝ))
    have h2 : k < (1 : ℤ) := by exact_mod_cast (by nlinarith [Real.pi_pos] : (k : ℝ) < (1 : ℝ))
    omega
  rw [hk0, Int.cast_zero, zero_mul] at hk
  have heq : orchardAngle n i = orchardAngle n j := by linarith
  unfold orchardAngle at heq
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hij : (i : ℝ) = (j : ℝ) := by
    have := mul_right_cancel₀ hpi (by
      have := congr_arg (fun x => x * (n : ℝ)) heq
      simp only [div_mul_cancel₀ _ hn'] at this
      exact this)
    linarith
  exact_mod_cast hij

private lemma tan_sum_eq_mul_of_sin_add_eq_zero {α β γ : ℝ}
    (hα : Real.cos α ≠ 0) (hβ : Real.cos β ≠ 0) (hγ : Real.cos γ ≠ 0)
    (hs : Real.sin (α + β + γ) = 0) :
    Real.tan α + Real.tan β + Real.tan γ = Real.tan α * Real.tan β * Real.tan γ := by
  rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos]
  have hid : Real.sin (α + β + γ) =
      Real.sin α * Real.cos β * Real.cos γ + Real.cos α * Real.sin β * Real.cos γ +
      Real.cos α * Real.cos β * Real.sin γ - Real.sin α * Real.sin β * Real.sin γ := by
    rw [Real.sin_add, Real.sin_add, Real.cos_add]
    ring
  rw [hs] at hid
  field_simp
  linarith

/-- For every `n`, there exists a set `S` of `n` points in `ℝ²` with no 4 collinear and
`n^2 ≤ 6 * (linesWithPointsFor 3 S).ncard + 3 * n`. -/
theorem exists_serpentine_finset (n : ℕ) :
    ∃ S : Finset ℝ², S.card = n ∧
      EuclideanGeometry.NonCollinearFor 4 (S : Set ℝ²) ∧
      n * n ≤ 6 * (EuclideanGeometry.linesWithPointsFor 3 (S : Set ℝ²)).ncard + 3 * n := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨∅, rfl, nonCollinearFor_four_serpPt.subset (by simp), by simp⟩
  let P : ℕ → ℝ² := fun j => serpPt (Real.tan (orchardAngle n j))
  have hP_inj : Set.InjOn P (Finset.range n : Set ℕ) := by
    intro i hi j hj hEq
    exact tan_orchardAngle_inj (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)
      (serpPt_injective hEq)
  let S : Finset ℝ² := (Finset.range n).image P
  have hScard : S.card = n := by
    rw [Finset.card_image_of_injOn hP_inj, Finset.card_range]
  have hSsub : (S : Set ℝ²) ⊆ Set.range serpPt := by
    intro p hp
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp)
    exact ⟨Real.tan (orchardAngle n j), rfl⟩
  have hSnc4 : EuclideanGeometry.NonCollinearFor 4 (S : Set ℝ²) :=
    nonCollinearFor_four_serpPt.subset hSsub
  refine ⟨S, hScard, hSnc4, ?_⟩
  let partner : ℕ → ℕ → ℕ := fun a b =>
    if a + b + 1 ≤ n then n - 1 - a - b else 2 * n - 1 - a - b
  have hpart_lt : ∀ a b, a < n → b < n → partner a b < n := by
    intro a b ha hb
    dsimp only [partner]
    split_ifs <;> omega
  have hpart_sum : ∀ a b, a < n → b < n →
      a + b + partner a b + 1 = n ∨ a + b + partner a b + 1 = 2 * n := by
    intro a b ha hb
    dsimp only [partner]
    split_ifs <;> omega
  have hpart_col : ∀ a b, a < n → b < n →
      Real.tan (orchardAngle n a) + Real.tan (orchardAngle n b) +
        Real.tan (orchardAngle n (partner a b)) =
      Real.tan (orchardAngle n a) * Real.tan (orchardAngle n b) *
        Real.tan (orchardAngle n (partner a b)) := by
    intro a b ha hb
    have hc := hpart_lt a b ha hb
    apply tan_sum_eq_mul_of_sin_add_eq_zero
      (cos_orchardAngle_ne_zero ha) (cos_orchardAngle_ne_zero hb) (cos_orchardAngle_ne_zero hc)
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    rcases hpart_sum a b ha hb with h1 | h2
    · have h1r : (a : ℝ) + (b : ℝ) + (partner a b : ℝ) + 1 = (n : ℝ) := by exact_mod_cast h1
      have hsum : orchardAngle n a + orchardAngle n b + orchardAngle n (partner a b) = Real.pi := by
        unfold orchardAngle
        field_simp
        nlinarith
      rw [hsum, Real.sin_pi]
    · have h2r : (a : ℝ) + (b : ℝ) + (partner a b : ℝ) + 1 = 2 * (n : ℝ) := by exact_mod_cast h2
      have hsum : orchardAngle n a + orchardAngle n b + orchardAngle n (partner a b) =
          2 * Real.pi := by
        unfold orchardAngle
        field_simp
        nlinarith
      rw [hsum, Real.sin_two_pi]
  let R2 := Finset.range n ×ˢ Finset.range n
  let G := R2.filter (fun p => p.1 ≠ p.2 ∧ p.1 ≠ partner p.1 p.2 ∧ p.2 ≠ partner p.1 p.2)
  let B1 := R2.filter (fun p => p.1 = p.2)
  let B2 := R2.filter (fun p => p.1 = partner p.1 p.2)
  let B3 := R2.filter (fun p => p.2 = partner p.1 p.2)
  have hB1 : B1.card ≤ n := by
    calc
      B1.card ≤ (Finset.range n).card := Finset.card_le_card_of_injOn Prod.fst
        (fun p hp => (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)
        (fun p hp q hq hfst => by
          have hp' := (Finset.mem_filter.mp hp).2
          have hq' := (Finset.mem_filter.mp hq).2
          exact Prod.ext hfst (by omega))
      _ = n := Finset.card_range n
  have hB2 : B2.card ≤ n := by
    calc
      B2.card ≤ (Finset.range n).card := Finset.card_le_card_of_injOn Prod.fst
        (fun p hp => (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)
        (fun p hp q hq hfst => by
          have hpR := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
          have hqR := Finset.mem_product.mp (Finset.mem_filter.mp hq).1
          have hp' := (Finset.mem_filter.mp hp).2
          have hq' := (Finset.mem_filter.mp hq).2
          have hps := hpart_sum p.1 p.2 (Finset.mem_range.mp hpR.1) (Finset.mem_range.mp hpR.2)
          have hqs := hpart_sum q.1 q.2 (Finset.mem_range.mp hqR.1) (Finset.mem_range.mp hqR.2)
          have hpb := Finset.mem_range.mp hpR.2
          have hqb := Finset.mem_range.mp hqR.2
          exact Prod.ext hfst (by omega))
      _ = n := Finset.card_range n
  have hB3 : B3.card ≤ n := by
    calc
      B3.card ≤ (Finset.range n).card := Finset.card_le_card_of_injOn Prod.snd
        (fun p hp => (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2)
        (fun p hp q hq hsnd => by
          have hpR := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
          have hqR := Finset.mem_product.mp (Finset.mem_filter.mp hq).1
          have hp' := (Finset.mem_filter.mp hp).2
          have hq' := (Finset.mem_filter.mp hq).2
          have hps := hpart_sum p.1 p.2 (Finset.mem_range.mp hpR.1) (Finset.mem_range.mp hpR.2)
          have hqs := hpart_sum q.1 q.2 (Finset.mem_range.mp hqR.1) (Finset.mem_range.mp hqR.2)
          have hpa := Finset.mem_range.mp hpR.1
          have hqa := Finset.mem_range.mp hqR.1
          exact Prod.ext (by omega) hsnd)
      _ = n := Finset.card_range n
  have hR2sub : R2 ⊆ G ∪ B1 ∪ B2 ∪ B3 := by
    intro p hp
    simp only [G, B1, B2, B3, Finset.mem_union, Finset.mem_filter]
    by_cases h1 : p.1 = p.2
    · exact Or.inl (Or.inl (Or.inr ⟨hp, h1⟩))
    · by_cases h2 : p.1 = partner p.1 p.2
      · exact Or.inl (Or.inr ⟨hp, h2⟩)
      · by_cases h3 : p.2 = partner p.1 p.2
        · exact Or.inr ⟨hp, h3⟩
        · exact Or.inl (Or.inl (Or.inl ⟨hp, h1, h2, h3⟩))
  have hGcard : n * n ≤ G.card + 3 * n := by
    have h1 := Finset.card_le_card hR2sub
    have h2 : (G ∪ B1 ∪ B2 ∪ B3).card ≤ G.card + B1.card + B2.card + B3.card := by
      have u1 := Finset.card_union_le (G ∪ B1 ∪ B2) B3
      have u2 := Finset.card_union_le (G ∪ B1) B2
      have u3 := Finset.card_union_le G B1
      omega
    have hR2card : R2.card = n * n := by
      rw [Finset.card_product, Finset.card_range]
    omega
  let Lmap : ℕ × ℕ → AffineSubspace ℝ ℝ² := fun p => affineSpan ℝ ({P p.1, P p.2} : Set ℝ²)
  have hL_inter : ∀ p ∈ G,
      (Lmap p : Set ℝ²) ∩ (S : Set ℝ²) = {P p.1, P p.2, P (partner p.1 p.2)} := by
    intro p hp
    have hpR := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
    have hp_cond := (Finset.mem_filter.mp hp).2
    have ha : p.1 < n := Finset.mem_range.mp hpR.1
    have hb : p.2 < n := Finset.mem_range.mp hpR.2
    have hc : partner p.1 p.2 < n := hpart_lt p.1 p.2 ha hb
    have htab : Real.tan (orchardAngle n p.1) ≠ Real.tan (orchardAngle n p.2) :=
      fun h => hp_cond.1 (tan_orchardAngle_inj ha hb h)
    ext x
    simp only [Set.mem_inter_iff, SetLike.mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hxL, hxS⟩
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hxS)
      rcases (mem_affineSpan_serpPt_iff htab).mp hxL with h1 | h2 | h3
      · exact Or.inl (by simp [P, h1])
      · exact Or.inr (Or.inl (by simp [P, h2]))
      · have htc := serpPt_third_unique h3 (hpart_col p.1 p.2 ha hb)
        exact Or.inr (Or.inr (by simp [P, htc]))
    · rintro (rfl | rfl | rfl)
      · exact ⟨left_mem_affineSpan_pair ℝ _ _, Finset.mem_coe.mpr (Finset.mem_image_of_mem P hpR.1)⟩
      · exact ⟨right_mem_affineSpan_pair ℝ _ _, Finset.mem_coe.mpr (Finset.mem_image_of_mem P hpR.2)⟩
      · refine ⟨(mem_affineSpan_serpPt_iff htab).mpr (Or.inr (Or.inr (hpart_col p.1 p.2 ha hb))),
          Finset.mem_coe.mpr (Finset.mem_image_of_mem P (Finset.mem_range.mpr hc))⟩
  have hL_mem : ∀ p ∈ G, Lmap p ∈ EuclideanGeometry.linesWithPointsFor 3 (S : Set ℝ²) := by
    intro p hp
    have hpR := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
    have hp_cond := (Finset.mem_filter.mp hp).2
    have ha : p.1 < n := Finset.mem_range.mp hpR.1
    have hb : p.2 < n := Finset.mem_range.mp hpR.2
    have hc : partner p.1 p.2 < n := hpart_lt p.1 p.2 ha hb
    have hPab : P p.1 ≠ P p.2 := fun h =>
      hp_cond.1 (hP_inj (Finset.mem_range.mpr ha) (Finset.mem_range.mpr hb) h)
    have hPac : P p.1 ≠ P (partner p.1 p.2) := fun h =>
      hp_cond.2.1 (hP_inj (Finset.mem_range.mpr ha) (Finset.mem_range.mpr hc) h)
    have hPbc : P p.2 ≠ P (partner p.1 p.2) := fun h =>
      hp_cond.2.2 (hP_inj (Finset.mem_range.mpr hb) (Finset.mem_range.mpr hc) h)
    refine ⟨⟨P p.1, Finset.mem_coe.2 (Finset.mem_image_of_mem P hpR.1),
      P p.2, Finset.mem_coe.2 (Finset.mem_image_of_mem P hpR.2), hPab, rfl⟩, ?_⟩
    rw [hL_inter p hp]
    have hfin3 : ({P p.2, P (partner p.1 p.2)} : Set ℝ²).Finite := by simp
    rw [Set.ncard_insert_of_notMem (by simp [hPab, hPac]) hfin3,
        Set.ncard_pair hPbc]
  have hup := card_lines_mul_choose_two_le S 3 (EuclideanGeometry.linesWithPointsFor 3 (S : Set ℝ²))
    (fun L hL => by
      obtain ⟨⟨p, hp, q, hq, hpq, rfl⟩, -⟩ := hL
      exact ⟨p, Finset.mem_coe.1 hp, q, Finset.mem_coe.1 hq, hpq, rfl⟩)
    (fun L hL => hL.2.ge)
  have himg_sub : (G.image Lmap : Set (AffineSubspace ℝ ℝ²)) ⊆
      EuclideanGeometry.linesWithPointsFor 3 (S : Set ℝ²) := by
    intro M hM
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hM)
    exact hL_mem p hp
  have himg_le : (G.image Lmap).card ≤ (EuclideanGeometry.linesWithPointsFor 3 (S : Set ℝ²)).ncard := by
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard himg_sub hup.1
  have hfiber : ∀ M ∈ G.image Lmap, (G.filter (fun p => Lmap p = M)).card ≤ 6 := by
    intro M hM
    obtain ⟨p₀, hp₀, rfl⟩ := Finset.mem_image.mp hM
    have hM3 : (S.filter (fun x => x ∈ Lmap p₀)).card = 3 := by
      have hMmem := hL_mem p₀ hp₀
      have hfilt : ((Lmap p₀ : Set ℝ²) ∩ (S : Set ℝ²)).ncard =
          (S.filter (fun x => x ∈ Lmap p₀)).card := by
        rw [← Set.ncard_coe_finset]
        congr 1
        ext x
        simp [and_comm]
      linarith [hMmem.2]
    let T3 := S.filter (fun x => x ∈ Lmap p₀)
    have hToff : T3.offDiag.card = 6 := by
      rw [Finset.offDiag_card, hM3]
    rw [← hToff]
    refine Finset.card_le_card_of_injOn (fun p : ℕ × ℕ => (P p.1, P p.2)) ?_ ?_
    · intro p hp
      have hpG := (Finset.mem_filter.mp hp).1
      have hpM := (Finset.mem_filter.mp hp).2
      have hpR := Finset.mem_product.mp (Finset.mem_filter.mp hpG).1
      have hp_cond := (Finset.mem_filter.mp hpG).2
      have hP1 : P p.1 ∈ T3 := Finset.mem_filter.mpr
        ⟨Finset.mem_image_of_mem P hpR.1, hpM ▸ left_mem_affineSpan_pair ℝ (P p.1) (P p.2)⟩
      have hP2 : P p.2 ∈ T3 := Finset.mem_filter.mpr
        ⟨Finset.mem_image_of_mem P hpR.2, hpM ▸ right_mem_affineSpan_pair ℝ (P p.1) (P p.2)⟩
      have hne : P p.1 ≠ P p.2 := fun h => hp_cond.1 (hP_inj hpR.1 hpR.2 h)
      exact Finset.mem_offDiag.mpr ⟨hP1, hP2, hne⟩
    · intro p hp q hq hEq
      have hpR := Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
      have hqR := Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
      have h1 : P p.1 = P q.1 := congr_arg Prod.fst hEq
      have h2 : P p.2 = P q.2 := congr_arg Prod.snd hEq
      exact Prod.ext (hP_inj hpR.1 hqR.1 h1) (hP_inj hpR.2 hqR.2 h2)
  have hG_le : G.card ≤ 6 * (G.image Lmap).card := by
    calc
      G.card = ∑ M ∈ G.image Lmap, (G.filter (fun p => Lmap p = M)).card :=
        Finset.card_eq_sum_card_image Lmap G
      _ ≤ ∑ _M ∈ G.image Lmap, 6 := Finset.sum_le_sum hfiber
      _ = 6 * (G.image Lmap).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  omega

/-- Asymptotic `=O(n)` wrapper from `n^2/6 - n/2 ≤ f n ≤ n^2/6`. -/
theorem orchard_isBigO {f : ℕ → ℕ}
    (hlo : ∀ n : ℕ, (n : ℝ) ^ 2 / 6 - (n : ℝ) / 2 ≤ (f n : ℝ))
    (hhi : ∀ n : ℕ, (f n : ℝ) ≤ (n : ℝ) ^ 2 / 6) :
    (fun n : ℕ => (f n : ℝ) - (n : ℝ) ^ 2 / 6) =O[Filter.atTop] (fun n : ℕ => (n : ℝ)) := by
  refine Asymptotics.isBigO_iff.mpr ⟨1 / 2, Filter.Eventually.of_forall fun n => ?_⟩
  have hnn : |(n : ℝ)| = (n : ℝ) := abs_of_nonneg (Nat.cast_nonneg n)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hnn, abs_le]
  constructor <;> linarith [hlo n, hhi n]

/-- Lower bound `(1/6 - ε) n^2 ≤ f n` eventually, from `n^2/6 - n/2 ≤ f n`. -/
theorem orchard_three_lower {f : ℕ → ℕ}
    (hlo : ∀ n : ℕ, (n : ℝ) ^ 2 / 6 - (n : ℝ) / 2 ≤ (f n : ℝ)) :
    ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in Filter.atTop, (1 / 6 - ε) * (n : ℝ) ^ 2 ≤ (f n : ℝ) := by
  intro ε hε
  refine Filter.eventually_atTop.mpr ⟨⌈1 / (2 * ε)⌉₊ + 1, fun n hn => ?_⟩
  have hceil : 1 / (2 * ε) ≤ (n : ℝ) := by
    have h1 : 1 / (2 * ε) ≤ (⌈1 / (2 * ε)⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈1 / (2 * ε)⌉₊ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : ⌈1 / (2 * ε)⌉₊ ≤ n)
    linarith
  have hhalf : (1 : ℝ) / 2 ≤ ε * (n : ℝ) := by
    have := mul_le_mul_of_nonneg_left hceil (by positivity : (0 : ℝ) ≤ 2 * ε)
    have hsimp : 2 * ε * (1 / (2 * ε)) = 1 := by field_simp
    linarith
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hmul : (n : ℝ) / 2 ≤ ε * (n : ℝ) ^ 2 := by nlinarith
  linarith [hlo n]

/-- `f n` is not `o(n^2)` when `n^2/6 - n/2 ≤ f n`. -/
theorem orchard_not_isLittleO {f : ℕ → ℕ}
    (hlo : ∀ n : ℕ, (n : ℝ) ^ 2 / 6 - (n : ℝ) / 2 ≤ (f n : ℝ)) :
    ¬ (fun n : ℕ => (f n : ℝ)) =o[Filter.atTop] (fun n : ℕ => (n : ℝ) ^ 2) := by
  intro ho
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (ho.bound (by norm_num : (0 : ℝ) < 1 / 12))
  let m : ℕ := max N 7
  have hmN : N ≤ m := le_max_left N 7
  have hm7 : (7 : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_max_right N 7
  have hbound := hN m hmN
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _),
      abs_of_nonneg (sq_nonneg _)] at hbound
  nlinarith [hlo m]

end OpenProofs.Lib
