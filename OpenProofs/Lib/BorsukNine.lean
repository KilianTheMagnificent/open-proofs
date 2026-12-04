import FormalConjectures.Wikipedia.BorsukConjecture

/-!
# Nine-part Borsuk cover in four dimensions

A finite minimum enclosing ball has its center in the convex hull of its boundary
points. Caratheodory reduces this hull to at most five points; a weighted distance
identity bounds the squared radius by two fifths of the squared diameter.
Compactness extends the ball bound to arbitrary bounded sets.

A contact point and an isometry put a compact set into a Lassak enclosure.
One cap and eight coordinate-sign regions cover that enclosure, each with diameter
at most 49/50 of the original diameter. Passing to the closure handles bounded sets.
-/

open Metric Bornology Filter Set
open scoped EuclideanGeometry Topology RealInnerProductSpace

namespace OpenProofs.Lib.BorsukNine

noncomputable def bsRadiusSq (s : Finset (ℝ^4)) (hne : s.Nonempty) (c : ℝ^4) : ℝ :=
  s.sup' hne (fun x => ‖x-c‖^2)

lemma bsRadiusSq_le (s : Finset (ℝ^4)) (hne : s.Nonempty) (c : ℝ^4)
    {x : ℝ^4} (hx : x ∈ s) : ‖x-c‖^2 ≤ bsRadiusSq s hne c :=
  Finset.le_sup' (fun y => ‖y-c‖^2) hx

lemma bsRadiusSq_nonneg (s : Finset (ℝ^4)) (hne : s.Nonempty) (c : ℝ^4) :
    0 ≤ bsRadiusSq s hne c := by
  let x := hne.choose
  have hx := hne.choose_spec
  exact (sq_nonneg _).trans (bsRadiusSq_le s hne c hx)

lemma bsRadiusSq_continuous (s : Finset (ℝ^4)) (hne : s.Nonempty) :
    Continuous (bsRadiusSq s hne) :=
  Continuous.finset_sup'_apply hne (fun _ _ => by fun_prop)

lemma bsMinCenter (s : Finset (ℝ^4)) (hne : s.Nonempty) :
    ∃ c : ℝ^4, ∀ d : ℝ^4, bsRadiusSq s hne c ≤ bsRadiusSq s hne d := by
  let x := hne.choose
  have hx := hne.choose_spec
  apply (bsRadiusSq_continuous s hne).exists_forall_le' x
  filter_upwards [(isCompact_closedBall x (bsRadiusSq s hne x+1)).compl_mem_cocompact] with c hc
  have hdist : bsRadiusSq s hne x+1 < dist c x := by
    simpa only [Set.mem_compl_iff, mem_closedBall, not_le] using hc
  have hbound := bsRadiusSq_le s hne c hx
  rw [← dist_eq_norm, dist_comm x c] at hbound
  nlinarith [bsRadiusSq_nonneg s hne x]

noncomputable def bsActive (s : Finset (ℝ^4)) (hne : s.Nonempty) (c : ℝ^4) :
    Finset (ℝ^4) := by
  classical
  exact s.filter (fun x => ‖x-c‖^2 = bsRadiusSq s hne c)

lemma bsActive_nonempty (s : Finset (ℝ^4)) (hne : s.Nonempty) (c : ℝ^4) :
    (bsActive s hne c).Nonempty := by
  classical
  obtain ⟨x,hx,heq⟩ := s.exists_mem_eq_sup' hne (fun x => ‖x-c‖^2)
  exact ⟨x, Finset.mem_filter.mpr ⟨hx,heq.symm⟩⟩

lemma bsNormShift (x c v : ℝ^4) (t : ℝ) :
    ‖x-(c+t • v)‖^2 = ‖x-c‖^2 - 2*t*⟪v,x-c⟫ + t^2*‖v‖^2 := by
  rw [show x-(c+t • v) = (x-c)-t • v by module, norm_sub_sq_real,
    real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    real_inner_comm (x-c) v]
  ring

lemma bsStrictShift {x c v : ℝ^4} (h : 0 < ⟪v,x-c⟫) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ‖x-(c+t • v)‖^2 < ‖x-c‖^2 := by
  have hu : ∀ᶠ t : ℝ in 𝓝[>] 0, t*‖v‖^2 < 2*⟪v,x-c⟫ :=
    ((continuous_id.mul continuous_const).continuousAt.eventually
      (isOpen_Iio.mem_nhds (by simp; positivity))).filter_mono nhdsWithin_le_nhds
  filter_upwards [hu, self_mem_nhdsWithin] with t ht htpos
  change 0 < t at htpos
  rw [bsNormShift]
  nlinarith [mul_pos htpos (sub_pos.mpr ht)]

lemma bsCenterInActiveHull (s : Finset (ℝ^4)) (hne : s.Nonempty) (c : ℝ^4)
    (hmin : ∀ d, bsRadiusSq s hne c ≤ bsRadiusSq s hne d) :
    c ∈ convexHull ℝ (bsActive s hne c : Set (ℝ^4)) := by
  classical
  let T := bsActive s hne c
  have hT : T.Nonempty := bsActive_nonempty s hne c
  have hHull : (convexHull ℝ (T : Set (ℝ^4))).Nonempty :=
    hT.to_set.convexHull
  by_contra hc
  obtain ⟨w, hw, hproj⟩ := exists_norm_eq_iInf_of_complete_convex hHull
    ((T.finite_toSet.isCompact_convexHull ℝ).isClosed.isComplete)
    (convex_convexHull ℝ (T : Set (ℝ^4))) c
  have hwp := (norm_eq_iInf_iff_real_inner_le_zero
    (convex_convexHull ℝ (T : Set (ℝ^4))) hw).mp hproj
  have hwc : w ≠ c := by
    intro he
    apply hc
    change c ∈ convexHull ℝ (T : Set (ℝ^4))
    rw [← he]
    exact hw
  have hvpos : 0 < ‖w-c‖^2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hwc))
  have hinner (x : ℝ^4) (hx : x ∈ T) : 0 < ⟪w-c,x-c⟫ := by
    have hi := hwp x (subset_convexHull ℝ (T : Set (ℝ^4)) hx)
    rw [show c-w = -(w-c) by module, inner_neg_left] at hi
    rw [show x-c = (x-w)+(w-c) by module, inner_add_right,
      real_inner_self_eq_norm_sq]
    linarith
  have hpoint (x : ℝ^4) (hx : x ∈ s) :
      ∀ᶠ t : ℝ in 𝓝[>] 0, ‖x-(c+t • (w-c))‖^2 < bsRadiusSq s hne c := by
    by_cases ha : x ∈ T
    · have heq : ‖x-c‖^2 = bsRadiusSq s hne c := (Finset.mem_filter.mp ha).2
      simpa only [heq] using bsStrictShift (hinner x ha)
    · have hlt : ‖x-c‖^2 < bsRadiusSq s hne c := by
        apply lt_of_le_of_ne (bsRadiusSq_le s hne c hx)
        intro heq
        exact ha (Finset.mem_filter.mpr ⟨hx,heq⟩)
      have ht : ContinuousAt (fun t : ℝ => ‖x-(c+t • (w-c))‖^2) 0 := by fun_prop
      exact (ht.eventually (isOpen_Iio.mem_nhds (by simpa using hlt))).filter_mono
        nhdsWithin_le_nhds
  have hall : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ x ∈ s,
      ‖x-(c+t • (w-c))‖^2 < bsRadiusSq s hne c :=
    (Filter.eventually_all_finset s).mpr hpoint
  obtain ⟨t,ht⟩ := hall.exists
  have hlt : bsRadiusSq s hne (c+t • (w-c)) < bsRadiusSq s hne c :=
    (Finset.sup'_lt_iff hne).mpr ht
  exact (not_lt_of_ge (hmin _)) hlt



lemma bsWeightedDistance (t : Finset (ℝ^4)) (w : (ℝ^4) → ℝ) (c : ℝ^4) (R : ℝ)
    (hw : ∑ y ∈ t, w y = 1) (hc : ∑ y ∈ t, w y • y = c)
    (hR : ∀ y ∈ t, ‖y-c‖^2 = R) {x : ℝ^4} (hx : x ∈ t) :
    ∑ y ∈ t, w y * ‖x-y‖^2 = 2*R := by
  have hshift : ∑ y ∈ t, w y • (y-c) = 0 := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw, hc,
      one_smul, sub_self]
  have hi : ∑ y ∈ t, w y * ⟪x-c,y-c⟫ = 0 := by
    simpa only [inner_sum, real_inner_smul_right, inner_zero_right] using
      congrArg (fun v => ⟪x-c,v⟫) hshift
  calc
    ∑ y ∈ t, w y * ‖x-y‖^2 =
        ∑ y ∈ t, (2*R*w y - 2*(w y*⟪x-c,y-c⟫)) := by
      apply Finset.sum_congr rfl
      intro y hy
      rw [show x-y = (x-c)-(y-c) by module, norm_sub_sq_real, hR x hx, hR y hy]
      ring
    _ = 2*R := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hw, hi]
      ring

lemma bsLargeWeight (t : Finset (ℝ^4)) (ht : t.Nonempty) (hcard : t.card ≤ 5)
    (w : (ℝ^4) → ℝ) (hw : ∑ y ∈ t, w y = 1) :
    ∃ x ∈ t, (1/5:ℝ) ≤ w x := by
  by_contra! h
  have hsum : ∑ y ∈ t, w y < ∑ _y ∈ t, (1/5:ℝ) :=
    Finset.sum_lt_sum (fun y hy => (h y hy).le)
      (by obtain ⟨y,hy⟩ := ht; exact ⟨y,hy,h y hy⟩)
  have hc : (t.card : ℝ) ≤ 5 := by exact_mod_cast hcard
  simp only [hw, Finset.sum_const, nsmul_eq_mul] at hsum
  linarith

lemma bsRadiusFromWeights (t : Finset (ℝ^4)) (ht : t.Nonempty) (hcard : t.card ≤ 5)
    (w : (ℝ^4) → ℝ) (c : ℝ^4) (D R : ℝ) (hD : 0 ≤ D)
    (hwn : ∀ y ∈ t, 0 ≤ w y) (hw : ∑ y ∈ t, w y = 1)
    (hc : ∑ y ∈ t, w y • y = c) (hR : ∀ y ∈ t, ‖y-c‖^2 = R)
    (hpair : ∀ x ∈ t, ∀ y ∈ t, ‖x-y‖ ≤ D) : R ≤ (2/5)*D^2 := by
  classical
  obtain ⟨x,hx,hweight⟩ := bsLargeWeight t ht hcard w hw
  have hsum := bsWeightedDistance t w c R hw hc hR hx
  have hwErase : ∑ y ∈ t.erase x, w y = 1-w x := by
    have h := t.sum_erase_add w hx
    rw [hw] at h
    linarith
  have hupper : ∑ y ∈ t, w y*‖x-y‖^2 ≤ (1-w x)*D^2 := by
    calc
      ∑ y ∈ t, w y*‖x-y‖^2 = ∑ y ∈ t.erase x, w y*‖x-y‖^2 := by
        rw [← t.sum_erase_add (fun y => w y*‖x-y‖^2) hx]
        simp only [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero]
      _ ≤ ∑ y ∈ t.erase x, w y*D^2 := by
        apply Finset.sum_le_sum
        intro y hy
        have hyt := (Finset.mem_erase.mp hy).2
        exact mul_le_mul_of_nonneg_left
          ((sq_le_sq₀ (norm_nonneg _) hD).mpr (hpair x hx y hyt)) (hwn y hyt)
      _ = (1-w x)*D^2 := by rw [← Finset.sum_mul, hwErase]
  have hwt := mul_le_mul_of_nonneg_right hweight (sq_nonneg D)
  nlinarith



lemma bsJungFinite (s : Finset (ℝ^4)) (D : ℝ) (hD : 0 ≤ D)
    (hpair : ∀ x ∈ s, ∀ y ∈ s, ‖x-y‖ ≤ D) :
    ∃ c : ℝ^4, ∀ x ∈ s, ‖x-c‖^2 ≤ (2/5)*D^2 := by
  classical
  by_cases hne : s.Nonempty
  · obtain ⟨c,hmin⟩ := bsMinCenter s hne
    have hHull := bsCenterInActiveHull s hne c hmin
    let t := Caratheodory.minCardFinsetOfMemConvexHull hHull
    have htSub : (t : Set (ℝ^4)) ⊆ (bsActive s hne c : Set (ℝ^4)) :=
      Caratheodory.minCardFinsetOfMemConvexHull_subseteq hHull
    have htInd : AffineIndependent ℝ ((↑) : t → (ℝ^4)) :=
      Caratheodory.affineIndependent_minCardFinsetOfMemConvexHull hHull
    have htMem : c ∈ convexHull ℝ (t : Set (ℝ^4)) :=
      Caratheodory.mem_minCardFinsetOfMemConvexHull hHull
    have htNe : t.Nonempty := Caratheodory.minCardFinsetOfMemConvexHull_nonempty hHull
    have htCard : t.card ≤ 5 := by
      have hc := htInd.card_le_finrank_succ
      have hr := Submodule.finrank_le (vectorSpan ℝ (Set.range ((↑) : t → (ℝ^4))))
      have hr4 : Module.finrank ℝ (ℝ^4) = 4 := by simp
      rw [hr4] at hr
      simpa only [Fintype.card_coe] using hc.trans (Nat.add_le_add_right hr 1)
    rw [Finset.convexHull_eq] at htMem
    obtain ⟨w,hwn,hws,hwc⟩ := htMem
    rw [Finset.centerMass_eq_of_sum_1 _ _ hws] at hwc
    have htPoints {x : ℝ^4} (hx : x ∈ t) :
        x ∈ s ∧ ‖x-c‖^2 = bsRadiusSq s hne c :=
      Finset.mem_filter.mp (htSub hx)
    have hR := bsRadiusFromWeights t htNe htCard w c D (bsRadiusSq s hne c)
      hD hwn hws hwc (fun x hx => (htPoints hx).2)
      (fun x hx y hy => hpair x (htPoints hx).1 y (htPoints hy).1)
    exact ⟨c,fun x hx => (bsRadiusSq_le s hne c hx).trans hR⟩
  · exact ⟨0,by simp only [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.notMem_empty,
      false_implies, implies_true]⟩

lemma bsJungBounded {s : Set (ℝ^4)} (D : ℝ) (hD : 0 ≤ D)
    (hpair : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ D) :
    ∃ c : ℝ^4, ∀ x ∈ s, dist x c ≤ Real.sqrt ((2/5)*D^2) := by
  classical
  by_cases hne : s.Nonempty
  · obtain ⟨x0,hx0⟩ := hne
    let R := Real.sqrt ((2/5)*D^2)
    obtain ⟨c,hc0,hc⟩ := (isCompact_closedBall x0 R).inter_iInter_nonempty
      (fun x : s => closedBall (x : ℝ^4) R) (fun _ => isClosed_closedBall) (by
        intro u
        let t : Finset (ℝ^4) := insert x0 (u.image Subtype.val)
        have hts : ∀ x ∈ t, x ∈ s := by
          intro x hx
          obtain rfl | hx := Finset.mem_insert.mp hx
          · exact hx0
          · obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hx
            exact y.property
        obtain ⟨c,hc⟩ := bsJungFinite t D hD
          (fun x hx y hy => by rw [← dist_eq_norm]; exact hpair x (hts x hx) y (hts y hy))
        have hball (x : ℝ^4) (hx : x ∈ t) : c ∈ closedBall x R := by
          rw [mem_closedBall, dist_comm, Real.le_sqrt (dist_nonneg) (by positivity)]
          simpa only [dist_eq_norm] using hc x hx
        refine ⟨c, hball x0 (Finset.mem_insert_self _ _), ?_⟩
        simp only [Set.mem_iInter]
        intro x hx
        exact hball x (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hx)))
    refine ⟨c,fun x hx => ?_⟩
    have h := Set.mem_iInter.mp hc ⟨x,hx⟩
    simpa only [mem_closedBall, dist_comm] using h
  · exact ⟨0,fun x hx => False.elim (hne ⟨x,hx⟩)⟩

noncomputable def bsFarthest (s : Set (ℝ^4)) (c : ℝ^4) : ℝ :=
  sSup ((fun x => dist x c) '' s)

lemma bsFarthest_ge {s : Set (ℝ^4)} (hs : IsCompact s) (c : ℝ^4)
    {x : ℝ^4} (hx : x ∈ s) : dist x c ≤ bsFarthest s c :=
  le_csSup (hs.bddAbove_image (by fun_prop)) (Set.mem_image_of_mem _ hx)

lemma bsFarthest_le {s : Set (ℝ^4)} (hne : s.Nonempty) (c : ℝ^4) (R : ℝ)
    (h : ∀ x ∈ s, dist x c ≤ R) : bsFarthest s c ≤ R := by
  apply csSup_le (hne.image _)
  rintro _ ⟨x,hx,rfl⟩
  exact h x hx

lemma bsFarthest_continuous {s : Set (ℝ^4)} (hs : IsCompact s) (hne : s.Nonempty) :
    Continuous (bsFarthest s) := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_le_add
  intro c d
  apply bsFarthest_le hne
  intro x hx
  calc
    dist x c ≤ dist x d+dist d c := dist_triangle x d c
    _ ≤ bsFarthest s d+dist c d := by rw [dist_comm d c]; gcongr; exact bsFarthest_ge hs d hx

lemma bsFarthest_max {s : Set (ℝ^4)} (hs : IsCompact s) (hne : s.Nonempty) (c : ℝ^4) :
    ∃ x ∈ s, bsFarthest s c = dist x c := by
  obtain ⟨x,hx,hm⟩ := hs.exists_isMaxOn hne (by fun_prop : ContinuousOn (fun x => dist x c) s)
  exact ⟨x,hx,le_antisymm (bsFarthest_le hne c _ (fun y hy => hm hy))
    (bsFarthest_ge hs c hx)⟩

lemma bsContactBall {s : Set (ℝ^4)} (hs : IsCompact s) (hne : s.Nonempty)
    (R : ℝ) (hR : 0 ≤ R) (hball : ∃ c : ℝ^4, ∀ x ∈ s, dist x c ≤ R) :
    ∃ c y : ℝ^4, y ∈ s ∧ dist y c = R ∧ ∀ x ∈ s, dist x c ≤ R := by
  obtain ⟨c0,hc0⟩ := hball
  let x0 := hne.choose
  have hx0 := hne.choose_spec
  let c1 : ℝ^4 := x0 + EuclideanSpace.single 3 R
  have hd : dist x0 c1 = R := by
    rw [dist_eq_norm]
    simp [c1, PiLp.norm_single, Real.norm_eq_abs, abs_of_nonneg hR]
  let g : ℝ → ℝ := fun t => bsFarthest s ((1-t) • c0+t • c1)
  have hg : Continuous g := (bsFarthest_continuous hs hne).comp (by fun_prop)
  have h0 : g 0 ≤ R := by simpa [g] using bsFarthest_le hne c0 R hc0
  have h1 : R ≤ g 1 := by
    have h := bsFarthest_ge hs c1 hx0
    change dist x0 c1 ≤ bsFarthest s c1 at h
    rw [hd] at h
    simpa [g] using h
  obtain ⟨t,_,ht⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1) hg.continuousOn
    (show R ∈ Set.Icc (g 0) (g 1) from ⟨h0,h1⟩)
  let c : ℝ^4 := (1-t) • c0+t • c1
  obtain ⟨y,hy,hm⟩ := bsFarthest_max hs hne c
  exact ⟨c,y,hy,hm.symm.trans ht,fun x hx => (bsFarthest_ge hs c hx).trans_eq ht⟩



open Borsuk

lemma bsNormSq (x : ℝ^4) :
    ‖x‖ ^ 2 = (x 0)^2 + (x 1)^2 + (x 2)^2 + (x 3)^2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [Fin.sum_univ_succ]
  ring

lemma bsDistSq (x y : ℝ^4) :
    dist x y ^ 2 = (x 0-y 0)^2 + (x 1-y 1)^2 +
      (x 2-y 2)^2 + (x 3-y 3)^2 := by
  rw [dist_eq_norm, bsNormSq]
  rfl

def bsLens (D r : ℝ) : Set (ℝ^4) :=
  {x | ‖x‖^2 ≤ (2/5)*D^2 ∧ ‖x‖^2 - 2*r*x 3 + r^2 ≤ D^2}

lemma bsCapDistSq {D r : ℝ} (hD : 0 ≤ D) {x y : ℝ^4}
    (hx : x ∈ bsLens D r) (hy : y ∈ bsLens D r)
    (hz : (2/5)*D ≤ x 3) (hw : (2/5)*D ≤ y 3) :
    dist x y ^ 2 ≤ (24/25)*D^2 := by
  have hx' := hx.1
  have hy' := hy.1
  rw [bsNormSq] at hx' hy'
  rw [bsDistSq]
  have hsum : ((4/5)*D)^2 ≤ (x 3+y 3)^2 :=
    (sq_le_sq₀ (by positivity) (by linarith)).mpr (by linarith)
  nlinarith [sq_nonneg (x 0+y 0), sq_nonneg (x 1+y 1), sq_nonneg (x 2+y 2)]

lemma bsProductLower {D z w : ℝ} (hD : 0 ≤ D)
    (hzlo : -(D/10) ≤ z) (hzhi : z ≤ (2/5)*D)
    (hwlo : -(D/10) ≤ w) (hwhi : w ≤ (2/5)*D) :
    -(D^2/25) ≤ z*w := by
  by_cases hz : 0 ≤ z
  · by_cases hw : 0 ≤ w
    · nlinarith [mul_nonneg hz hw, sq_nonneg D]
    · have h1 := mul_le_mul_of_nonpos_left hzhi (le_of_not_ge hw)
      have h2 := mul_le_mul_of_nonneg_left hwlo (by positivity : 0 ≤ (2/5:ℝ)*D)
      nlinarith
  · by_cases hw : 0 ≤ w
    · have h1 := mul_le_mul_of_nonpos_left hwhi (le_of_not_ge hz)
      have h2 := mul_le_mul_of_nonneg_left hzlo (by positivity : 0 ≤ (2/5:ℝ)*D)
      nlinarith
    · nlinarith [mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge hz) (le_of_not_ge hw),
        sq_nonneg D]

lemma bsSideLowDistSq {D r : ℝ} (hD : 0 ≤ D) (hr : (3/5)*D ≤ r)
    (hrsq : r^2 = (2/5)*D^2) {x y : ℝ^4}
    (hx : x ∈ bsLens D r) (hy : y ∈ bsLens D r)
    (hxlo : x 3 ≤ -(D/10)) (hyhi : y 3 ≤ (2/5)*D)
    (hprod : ∀ i : Fin 3, 0 ≤ x i.castSucc * y i.castSucc) :
    dist x y ^ 2 ≤ (24/25)*D^2 := by
  have hgap : D/5 ≤ r-y 3 := by linarith
  have h1 := mul_le_mul_of_nonneg_right hxlo (by linarith : 0 ≤ r-y 3)
  have h2 := mul_le_mul_of_nonpos_left hgap (by linarith : -(D/10) ≤ 0)
  have hx' := hx.2
  have hy' := hy.1
  rw [bsNormSq] at hx' hy'
  rw [bsDistSq]
  have hp0 := hprod 0
  have hp1 := hprod 1
  have hp2 := hprod 2
  change 0 ≤ x 0*y 0 at hp0
  change 0 ≤ x 1*y 1 at hp1
  change 0 ≤ x 2*y 2 at hp2
  nlinarith

lemma bsSideDistSq {D r : ℝ} (hD : 0 ≤ D) (hr : (3/5)*D ≤ r)
    (hrsq : r^2 = (2/5)*D^2) {x y : ℝ^4}
    (hx : x ∈ bsLens D r) (hy : y ∈ bsLens D r)
    (hxhi : x 3 ≤ (2/5)*D) (hyhi : y 3 ≤ (2/5)*D)
    (hprod : ∀ i : Fin 3, 0 ≤ x i.castSucc * y i.castSucc) :
    dist x y ^ 2 ≤ (24/25)*D^2 := by
  by_cases hxlo : x 3 ≤ -(D/10)
  · exact bsSideLowDistSq hD hr hrsq hx hy hxlo hyhi hprod
  by_cases hylo : y 3 ≤ -(D/10)
  · rw [dist_comm]
    exact bsSideLowDistSq hD hr hrsq hy hx hylo hxhi
      (fun i => by rw [mul_comm]; exact hprod i)
  have hlast := bsProductLower hD (le_of_not_ge hxlo) hxhi (le_of_not_ge hylo) hyhi
  have hx' := hx.1
  have hy' := hy.1
  rw [bsNormSq] at hx' hy'
  rw [bsDistSq]
  have hp0 := hprod 0
  have hp1 := hprod 1
  have hp2 := hprod 2
  change 0 ≤ x 0*y 0 at hp0
  change 0 ≤ x 1*y 1 at hp1
  change 0 ≤ x 2*y 2 at hp2
  nlinarith [sq_nonneg D]

def bsPiece (D r : ℝ) : Option (Fin 3 → Bool) → Set (ℝ^4)
  | none => {x | x ∈ bsLens D r ∧ (2/5)*D ≤ x 3}
  | some b => {x | x ∈ bsLens D r ∧ x 3 ≤ (2/5)*D ∧
      ∀ i : Fin 3, if b i then 0 ≤ x i.castSucc else x i.castSucc ≤ 0}

lemma bsPieceCover {D r : ℝ} {x : ℝ^4} (hx : x ∈ bsLens D r) :
    ∃ b, x ∈ bsPiece D r b := by
  classical
  by_cases hcap : (2/5)*D ≤ x 3
  · exact ⟨none, hx, hcap⟩
  refine ⟨some (fun i => decide (0 ≤ x i.castSucc)), hx, (le_of_not_ge hcap), ?_⟩
  intro i
  by_cases hi : 0 ≤ x i.castSucc
  · simp [hi]
  · simp [hi, le_of_not_ge hi]

lemma bsPieceDist {D r : ℝ} (hD : 0 ≤ D) (hr : (3/5)*D ≤ r)
    (hrsq : r^2 = (2/5)*D^2) (b : Option (Fin 3 → Bool))
    {x y : ℝ^4} (hx : x ∈ bsPiece D r b) (hy : y ∈ bsPiece D r b) :
    dist x y ≤ (49/50)*D := by
  have hsq : dist x y ^ 2 ≤ (24/25)*D^2 := by
    cases b with
    | none => exact bsCapDistSq hD hx.1 hy.1 hx.2 hy.2
    | some b =>
      refine bsSideDistSq hD hr hrsq hx.1 hy.1 hx.2.1 hy.2.1 ?_
      intro i
      have hi := hx.2.2 i
      have hj := hy.2.2 i
      cases hb : b i
      · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hi hj
        exact mul_nonneg_of_nonpos_of_nonpos hi hj
      · simp only [hb, ↓reduceIte] at hi hj
        exact mul_nonneg hi hj
  nlinarith [dist_nonneg (x := x) (y := y), sq_nonneg D]

lemma bsLensCover {s : Set (ℝ^4)} (hs : IsBounded s) (hnt : s.Nontrivial)
    {r : ℝ} (hr : (3/5)*diam s ≤ r) (hrsq : r^2 = (2/5)*(diam s)^2)
    (hsub : s ⊆ bsLens (diam s) r) : HasBorsukCover 9 s := by
  classical
  let e : Fin 9 ≃ Option (Fin 3 → Bool) :=
    (Fintype.equivFinOfCardEq (by decide)).symm
  have hD : 0 < diam s := diam_pos hnt hs
  refine ⟨fun i => bsPiece (diam s) r (e i), ?_, ?_⟩
  · intro x hx
    obtain ⟨b, hb⟩ := bsPieceCover (hsub hx)
    exact Set.mem_iUnion.mpr ⟨e.symm b, by simpa only [e.apply_symm_apply] using hb⟩
  · intro i
    apply lt_of_le_of_lt (ediam_le_of_forall_dist_le
      (fun x hx y hy => bsPieceDist hD.le hr hrsq (e i) hx hy))
    have he : ENNReal.ofReal (diam s) = ediam s := ENNReal.ofReal_toReal hs.ediam_ne_top
    rw [← he]
    exact (ENNReal.ofReal_lt_ofReal_iff hD).mpr (by linarith)



lemma bsCompactNine {s : Set (ℝ^4)} (hs : IsCompact s) (hnt : s.Nontrivial) :
    HasBorsukCover 9 s := by
  let D := diam s
  have hD : 0 < D := diam_pos hnt hs.isBounded
  let R := Real.sqrt ((2/5)*D^2)
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hRsq : R^2 = (2/5)*D^2 := Real.sq_sqrt (by positivity)
  have hRlo : (3/5)*D ≤ R := by
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    nlinarith [sq_nonneg D]
  have hpair : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ D :=
    fun _ hx _ hy => dist_le_diam_of_mem hs.isBounded hx hy
  obtain ⟨c,y,hy,hyc,hc⟩ := bsContactBall hs hnt.nonempty R hR
    (bsJungBounded D hD.le hpair)
  let w : ℝ^4 := EuclideanSpace.single 3 R
  have hwn : ‖w‖ = R := by simp [w, Real.norm_eq_abs, abs_of_nonneg hR]
  let A : (ℝ^4) ≃ₗᵢ[ℝ] (ℝ^4) := Submodule.reflection (ℝ ∙ ((y-c)-w))ᗮ
  have hAy : A (y-c) = w := Submodule.reflection_sub
    (by rw [← dist_eq_norm,hyc,hwn])
  let f : (ℝ^4) → (ℝ^4) := fun x => A (x-c)
  have hf : Isometry f := by
    apply Isometry.of_dist_eq
    intro x z
    rw [show f x = A (x-c) from rfl, show f z = A (z-c) from rfl, A.dist_map]
    simp only [dist_eq_norm, sub_sub_sub_cancel_right]
  have hdiam : diam (f '' s) = D := hf.diam_image s
  apply (HasBorsukCover.isometry_image_iff hf).mp
  refine bsLensCover (hs.image hf.continuous).isBounded (hnt.image hf.injective)
    (r := R) (by rw [hdiam]; exact hRlo) (by rw [hdiam]; exact hRsq) ?_
  rw [hdiam]
  rintro _ ⟨x,hx,rfl⟩
  have hfx : ‖f x‖ ≤ R := by
    change ‖A (x-c)‖ ≤ R
    rw [A.norm_map,← dist_eq_norm]
    exact hc x hx
  have he : f x-w = A (x-y) := by
    rw [← hAy]
    change A (x-c)-A (y-c) = A (x-y)
    rw [← map_sub, sub_sub_sub_cancel_right]
  have hother : ‖f x-w‖ ≤ D := by
    rw [he,A.norm_map,← dist_eq_norm]
    exact hpair x hx y hy
  have hnormeq : ‖f x-w‖^2 = ‖f x‖^2 - 2*R*(f x) 3+R^2 := by
    rw [norm_sub_sq_real,hwn]
    simp only [w, EuclideanSpace.inner_single_right, RCLike.conj_to_real]
    ring
  refine ⟨?_,?_⟩
  · rw [← hRsq]
    exact (sq_le_sq₀ (norm_nonneg _) hR).mpr hfx
  · rw [← hnormeq]
    exact (sq_le_sq₀ (norm_nonneg _) hD.le).mpr hother

lemma bsNine {s : Set (ℝ^4)} (hs : IsBounded s) (hnt : s.Nontrivial) :
    HasBorsukCover 9 s := by
  obtain ⟨c,hc,hd⟩ := bsCompactNine hs.isCompact_closure (hnt.mono subset_closure)
  exact ⟨c,subset_closure.trans hc,fun i => by simpa only [ediam_closure] using hd i⟩

end OpenProofs.Lib.BorsukNine
