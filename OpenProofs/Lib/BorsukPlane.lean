import OpenProofs.Lib.BorsukNine

/-! Three smaller-diameter pieces covering a bounded planar set. -/

open Metric Bornology Filter Set Borsuk
open scoped EuclideanGeometry Topology RealInnerProductSpace
open OpenProofs.Lib.BorsukNine

namespace OpenProofs.Lib.BorsukPlane

def bpEmbed (x : ℝ^2) : ℝ^4 := WithLp.toLp 2 ![x 0,0,0,x 1]

def bpProject (x : ℝ^4) : ℝ^2 := WithLp.toLp 2 ![x 0,x 3]

lemma bpNormSq (x : ℝ^2) : ‖x‖^2 = (x 0)^2+(x 1)^2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [Fin.sum_univ_succ]

lemma bpDistSq (x y : ℝ^2) : dist x y ^ 2 = (x 0-y 0)^2+(x 1-y 1)^2 := by
  rw [dist_eq_norm,bpNormSq]
  rfl

lemma bpEmbedIsometry : Isometry bpEmbed := by
  apply Isometry.of_dist_eq
  intro x y
  have hsq : dist (bpEmbed x) (bpEmbed y)^2 = dist x y^2 := by
    rw [bsDistSq,bpDistSq]
    simp [bpEmbed]
  nlinarith [dist_nonneg (x := x) (y := y), dist_nonneg (x := bpEmbed x) (y := bpEmbed y)]

lemma bpEmbedNorm (x : ℝ^2) : ‖bpEmbed x‖ = ‖x‖ := by
  have hz : bpEmbed 0 = 0 := by ext i; fin_cases i <;> rfl
  simpa only [hz,dist_zero_right] using bpEmbedIsometry.dist_eq x 0

lemma bpProjectionDist (x : ℝ^2) (c : ℝ^4) :
    dist x (bpProject c) ≤ dist (bpEmbed x) c := by
  have hsq : dist x (bpProject c)^2 ≤ dist (bpEmbed x) c^2 := by
    rw [bsDistSq,bpDistSq]
    simp only [bpProject,bpEmbed]
    dsimp
    nlinarith [sq_nonneg (c 1),sq_nonneg (c 2)]
  nlinarith [dist_nonneg (x := x) (y := bpProject c), dist_nonneg (x := bpEmbed x) (y := c)]

lemma bpJungBounded {s : Set (ℝ^2)} (D : ℝ) (hD : 0 ≤ D)
    (hpair : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ D) :
    ∃ c : ℝ^2, ∀ x ∈ s, dist x c ≤ Real.sqrt ((2/5)*D^2) := by
  obtain ⟨c,hc⟩ := bsJungBounded (s := bpEmbed '' s) D hD (by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    rw [bpEmbedIsometry.dist_eq]
    exact hpair x hx y hy)
  exact ⟨bpProject c,fun x hx => (bpProjectionDist x c).trans (hc _ ⟨x,hx,rfl⟩)⟩

def bpIndex : Option Bool → Option (Fin 3 → Bool)
  | none => none
  | some b => some ![b,false,false]

def bpPiece (D r : ℝ) (b : Option Bool) : Set (ℝ^2) :=
  bpEmbed ⁻¹' bsPiece D r (bpIndex b)

lemma bpPieceCover {D r : ℝ} {x : ℝ^2} (hx : bpEmbed x ∈ bsLens D r) :
    ∃ b, x ∈ bpPiece D r b := by
  obtain ⟨b,hb⟩ := bsPieceCover hx
  cases b with
  | none => exact ⟨none,hb⟩
  | some b =>
    refine ⟨some (b 0),hb.1,hb.2.1,?_⟩
    intro i
    fin_cases i
    · exact hb.2.2 0
    · simp [bpEmbed]
    · simp [bpEmbed]

lemma bpLensCover {s : Set (ℝ^2)} (hs : IsBounded s) (hnt : s.Nontrivial)
    {r : ℝ} (hr : (3/5)*diam s ≤ r) (hrsq : r^2 = (2/5)*(diam s)^2)
    (hsub : ∀ x ∈ s, bpEmbed x ∈ bsLens (diam s) r) : HasBorsukCover 3 s := by
  classical
  let e : Fin 3 ≃ Option Bool := (Fintype.equivFinOfCardEq (by decide)).symm
  have hD : 0 < diam s := diam_pos hnt hs
  refine ⟨fun i => bpPiece (diam s) r (e i), ?_, ?_⟩
  · intro x hx
    obtain ⟨b,hb⟩ := bpPieceCover (hsub x hx)
    exact Set.mem_iUnion.mpr ⟨e.symm b,by simpa only [e.apply_symm_apply] using hb⟩
  · intro i
    refine lt_of_le_of_lt (ediam_le_of_forall_dist_le (C := (49/50)*diam s) ?_) ?_
    · intro x hx y hy
      rw [← bpEmbedIsometry.dist_eq]
      exact bsPieceDist hD.le hr hrsq (bpIndex (e i)) hx hy
    · have he : ENNReal.ofReal (diam s) = ediam s := ENNReal.ofReal_toReal hs.ediam_ne_top
      rw [← he]
      exact (ENNReal.ofReal_lt_ofReal_iff hD).mpr (by linarith)

noncomputable def bpFarthest (s : Set (ℝ^2)) (c : ℝ^2) : ℝ :=
  sSup ((fun x => dist x c) '' s)

lemma bpFarthest_ge {s : Set (ℝ^2)} (hs : IsCompact s) (c : ℝ^2)
    {x : ℝ^2} (hx : x ∈ s) : dist x c ≤ bpFarthest s c :=
  le_csSup (hs.bddAbove_image (by fun_prop)) (Set.mem_image_of_mem _ hx)

lemma bpFarthest_le {s : Set (ℝ^2)} (hne : s.Nonempty) (c : ℝ^2) (R : ℝ)
    (h : ∀ x ∈ s, dist x c ≤ R) : bpFarthest s c ≤ R := by
  apply csSup_le (hne.image _)
  rintro _ ⟨x,hx,rfl⟩
  exact h x hx

lemma bpFarthest_continuous {s : Set (ℝ^2)} (hs : IsCompact s) (hne : s.Nonempty) :
    Continuous (bpFarthest s) := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_le_add
  intro c d
  apply bpFarthest_le hne
  intro x hx
  calc
    dist x c ≤ dist x d+dist d c := dist_triangle x d c
    _ ≤ bpFarthest s d+dist c d := by rw [dist_comm d c]; gcongr; exact bpFarthest_ge hs d hx

lemma bpFarthest_max {s : Set (ℝ^2)} (hs : IsCompact s) (hne : s.Nonempty) (c : ℝ^2) :
    ∃ x ∈ s, bpFarthest s c = dist x c := by
  obtain ⟨x,hx,hm⟩ := hs.exists_isMaxOn hne (by fun_prop : ContinuousOn (fun x => dist x c) s)
  exact ⟨x,hx,le_antisymm (bpFarthest_le hne c _ (fun y hy => hm hy))
    (bpFarthest_ge hs c hx)⟩

lemma bpContactBall {s : Set (ℝ^2)} (hs : IsCompact s) (hne : s.Nonempty)
    (R : ℝ) (hR : 0 ≤ R) (hball : ∃ c : ℝ^2, ∀ x ∈ s, dist x c ≤ R) :
    ∃ c y : ℝ^2, y ∈ s ∧ dist y c = R ∧ ∀ x ∈ s, dist x c ≤ R := by
  obtain ⟨c0,hc0⟩ := hball
  let x0 := hne.choose
  have hx0 := hne.choose_spec
  let c1 : ℝ^2 := x0 + EuclideanSpace.single 1 R
  have hd : dist x0 c1 = R := by
    rw [dist_eq_norm]
    simp [c1, PiLp.norm_single, Real.norm_eq_abs, abs_of_nonneg hR]
  let g : ℝ → ℝ := fun t => bpFarthest s ((1-t) • c0+t • c1)
  have hg : Continuous g := (bpFarthest_continuous hs hne).comp (by fun_prop)
  have h0 : g 0 ≤ R := by simpa [g] using bpFarthest_le hne c0 R hc0
  have h1 : R ≤ g 1 := by
    have h := bpFarthest_ge hs c1 hx0
    change dist x0 c1 ≤ bpFarthest s c1 at h
    rw [hd] at h
    simpa [g] using h
  obtain ⟨t,_,ht⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1) hg.continuousOn
    (show R ∈ Set.Icc (g 0) (g 1) from ⟨h0,h1⟩)
  let c : ℝ^2 := (1-t) • c0+t • c1
  obtain ⟨y,hy,hm⟩ := bpFarthest_max hs hne c
  exact ⟨c,y,hy,hm.symm.trans ht,fun x hx => (bpFarthest_ge hs c hx).trans_eq ht⟩



open Borsuk

lemma bpCompactThree {s : Set (ℝ^2)} (hs : IsCompact s) (hnt : s.Nontrivial) :
    HasBorsukCover 3 s := by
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
  obtain ⟨c,y,hy,hyc,hc⟩ := bpContactBall hs hnt.nonempty R hR
    (bpJungBounded D hD.le hpair)
  let w : ℝ^2 := EuclideanSpace.single 1 R
  have hwn : ‖w‖ = R := by simp [w, Real.norm_eq_abs, abs_of_nonneg hR]
  let A : (ℝ^2) ≃ₗᵢ[ℝ] (ℝ^2) := Submodule.reflection (ℝ ∙ ((y-c)-w))ᗮ
  have hAy : A (y-c) = w := Submodule.reflection_sub
    (by rw [← dist_eq_norm,hyc,hwn])
  let f : (ℝ^2) → (ℝ^2) := fun x => A (x-c)
  have hf : Isometry f := by
    apply Isometry.of_dist_eq
    intro x z
    rw [show f x = A (x-c) from rfl, show f z = A (z-c) from rfl, A.dist_map]
    simp only [dist_eq_norm, sub_sub_sub_cancel_right]
  have hdiam : diam (f '' s) = D := hf.diam_image s
  apply (HasBorsukCover.isometry_image_iff hf).mp
  refine bpLensCover (hs.image hf.continuous).isBounded (hnt.image hf.injective)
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
  have hnormeq : ‖f x-w‖^2 = ‖f x‖^2 - 2*R*(f x) 1+R^2 := by
    rw [norm_sub_sq_real,hwn]
    simp only [w, EuclideanSpace.inner_single_right, RCLike.conj_to_real]
    ring
  change ‖bpEmbed (f x)‖^2 ≤ (2/5)*D^2 ∧
    ‖bpEmbed (f x)‖^2-2*R*(bpEmbed (f x)) 3+R^2 ≤ D^2
  rw [bpEmbedNorm]
  change ‖f x‖^2 ≤ (2/5)*D^2 ∧ ‖f x‖^2-2*R*(f x) 1+R^2 ≤ D^2
  refine ⟨?_,?_⟩
  · rw [← hRsq]
    exact (sq_le_sq₀ (norm_nonneg _) hR).mpr hfx
  · rw [← hnormeq]
    exact (sq_le_sq₀ (norm_nonneg _) hD.le).mpr hother

lemma bpThree {s : Set (ℝ^2)} (hs : IsBounded s) (hnt : s.Nontrivial) :
    HasBorsukCover 3 s := by
  obtain ⟨c,hc,hd⟩ := bpCompactThree hs.isCompact_closure (hnt.mono subset_closure)
  exact ⟨c,subset_closure.trans hc,fun i => by simpa only [ediam_closure] using hd i⟩


end OpenProofs.Lib.BorsukPlane
