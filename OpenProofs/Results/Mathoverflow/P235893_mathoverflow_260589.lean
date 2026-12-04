import FormalConjectures.Mathoverflow.«235893»

/-!
# `Mathoverflow235893.mathoverflow_260589`

Upstream: `Mathoverflow235893.mathoverflow_260589` (category research solved), `FormalConjectures/Mathoverflow/235893.lean` line 217.
Proof idea: Using the homeomorphism `ℝ^2 ≃ₜ ℝ × ℝ`, construct a connected bijection
`g : ℝ ≃ ℝ × ℝ`. Every bijection fails `IsConnectedMap g.symm` because `{g 0}ᶜ` is connected in
`ℝ × ℝ` (via two-segment axis-aligned paths to `(p.1 + 1, p.2 + 1)`) whereas `g.symm '' {g 0}ᶜ = {0}ᶜ`
is not order-connected in `ℝ`. To build a connected bijection `g`, let `MoClosed` be the family of
closed subsets of `ℝ × ℝ` of cardinality `𝔠` (bounded above by `𝔠` via rational open boxes and below
by vertical lines). Any `S ⊆ ℝ × ℝ` meeting every `F ∈ MoClosed` is both dense (every nonempty open
set contains a closed box of size `𝔠`) and connected (for disjoint nonempty open `U, V`, shifting a
segment from `a ∈ U` to `b ∈ V` orthogonally produces `𝔠` disjoint paths hitting `(U ∪ V)ᶜ`). Taking
an initial well-order `(α, r)` of size `𝔠` (all proper initial segments `< 𝔠`) enumerating
`MoRatInt × MoClosed`, `WellFounded.fix` chooses disjoint four-tuples `(x_a, y_a, u_a, v_a)` with
`x_a` in the `a`-th rational open interval and `y_a` in the `a`-th closed set; the spare witnesses
`u_a, v_a` ensure `#(range x)ᶜ = #(range y)ᶜ = 𝔠`, so `Equiv.Set.compl` extends `x_a ↦ y_a` to a
bijection `g : ℝ ≃ ℝ × ℝ` mapping every nontrivial interval onto a set meeting every `F ∈ MoClosed`.
-/

open scoped EuclideanGeometry Cardinal
open Mathoverflow235893

namespace OpenProofs.Mathoverflow235893

noncomputable section

private def moFin2Homeo : (Fin 2 → ℝ) ≃ₜ ℝ × ℝ where
  toFun v := (v 0, v 1)
  invFun p i := if i = 0 then p.1 else p.2
  left_inv v := by
    ext i
    fin_cases i
    · exact if_pos rfl
    · exact if_neg (by decide)
  right_inv p := by
    apply Prod.ext
    · dsimp only; exact if_pos rfl
    · dsimp only; exact if_neg (by decide)
  continuous_toFun := (continuous_apply 0).prodMk (continuous_apply 1)
  continuous_invFun := continuous_pi fun i => by
    fin_cases i
    · exact continuous_fst.congr fun p =>
        (show (if (0 : Fin 2) = 0 then p.1 else p.2) = p.1 from if_pos rfl).symm
    · exact continuous_snd.congr fun p =>
        (show (if (1 : Fin 2) = 0 then p.1 else p.2) = p.2 from if_neg (by decide)).symm

private def moE2Homeo : ℝ^2 ≃ₜ ℝ × ℝ :=
  (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.trans moFin2Homeo

private lemma mo_preconnected_union {X : Type*} [TopologicalSpace X] {s t : Set X} {z : X}
    (hs : IsPreconnected s) (ht : IsPreconnected t) (hzs : z ∈ s) (hzt : z ∈ t) :
    IsPreconnected (s ∪ t) := by
  intro U V hU hV hsub ⟨a, ha, haU⟩ ⟨b, hb, hbV⟩
  have hs_sub : s ⊆ U ∪ V := Set.subset_union_left.trans hsub
  have ht_sub : t ⊆ U ∪ V := Set.subset_union_right.trans hsub
  rcases hsub (Or.inl hzs) with hzU | hzV
  · rcases hb with hbs | hbt
    · obtain ⟨w, hws, hw⟩ := hs U V hU hV hs_sub ⟨z, hzs, hzU⟩ ⟨b, hbs, hbV⟩
      exact ⟨w, Or.inl hws, hw⟩
    · obtain ⟨w, hwt, hw⟩ := ht U V hU hV ht_sub ⟨z, hzt, hzU⟩ ⟨b, hbt, hbV⟩
      exact ⟨w, Or.inr hwt, hw⟩
  · rcases ha with has | hat
    · obtain ⟨w, hws, hw⟩ := hs U V hU hV hs_sub ⟨a, has, haU⟩ ⟨z, hzs, hzV⟩
      exact ⟨w, Or.inl hws, hw⟩
    · obtain ⟨w, hwt, hw⟩ := ht U V hU hV ht_sub ⟨a, hat, haU⟩ ⟨z, hzt, hzV⟩
      exact ⟨w, Or.inr hwt, hw⟩

private lemma mo_compl_singleton_connected (p : ℝ × ℝ) :
    IsConnected ({p}ᶜ : Set (ℝ × ℝ)) := by
  let q : ℝ × ℝ := (p.1 + 1, p.2 + 1)
  have hq : q ∈ ({p}ᶜ : Set (ℝ × ℝ)) := by
    intro h
    have h1 : p.1 + 1 = p.1 := congrArg Prod.fst h
    linarith
  refine ⟨⟨q, hq⟩, ?_⟩
  have hconn_to_q : ∀ a ∈ ({p}ᶜ : Set (ℝ × ℝ)),
      ∃ C : Set (ℝ × ℝ), IsPreconnected C ∧ C ⊆ {p}ᶜ ∧ a ∈ C ∧ q ∈ C := by
    intro a ha
    by_cases h1 : a.1 = p.1
    · have h2 : a.2 ≠ p.2 := fun h2eq => ha (Prod.ext h1 h2eq)
      let C1 : Set (ℝ × ℝ) := (fun t : ℝ => (t, a.2)) '' Set.Icc (min a.1 q.1) (max a.1 q.1)
      let C2 : Set (ℝ × ℝ) := (fun t : ℝ => (q.1, t)) '' Set.Icc (min a.2 q.2) (max a.2 q.2)
      have hC1_pc : IsPreconnected C1 :=
        isPreconnected_Icc.image _ (continuous_id.prodMk continuous_const).continuousOn
      have hC2_pc : IsPreconnected C2 :=
        isPreconnected_Icc.image _ (continuous_const.prodMk continuous_id).continuousOn
      have hmid1 : (q.1, a.2) ∈ C1 := ⟨q.1, ⟨min_le_right _ _, le_max_right _ _⟩, rfl⟩
      have hmid2 : (q.1, a.2) ∈ C2 := ⟨a.2, ⟨min_le_left _ _, le_max_left _ _⟩, rfl⟩
      refine ⟨C1 ∪ C2, mo_preconnected_union hC1_pc hC2_pc hmid1 hmid2, ?_, ?_, ?_⟩
      · rintro z (⟨t, _, rfl⟩ | ⟨t, _, rfl⟩)
        · intro hz; have hsnd := congrArg Prod.snd hz; exact h2 hsnd
        · intro hz; have hfst := congrArg Prod.fst hz; dsimp only [q] at hfst; linarith
      · exact Or.inl ⟨a.1, ⟨min_le_left _ _, le_max_left _ _⟩, rfl⟩
      · exact Or.inr ⟨q.2, ⟨min_le_right _ _, le_max_right _ _⟩, rfl⟩
    · let C1 : Set (ℝ × ℝ) := (fun t : ℝ => (a.1, t)) '' Set.Icc (min a.2 q.2) (max a.2 q.2)
      let C2 : Set (ℝ × ℝ) := (fun t : ℝ => (t, q.2)) '' Set.Icc (min a.1 q.1) (max a.1 q.1)
      have hC1_pc : IsPreconnected C1 :=
        isPreconnected_Icc.image _ (continuous_const.prodMk continuous_id).continuousOn
      have hC2_pc : IsPreconnected C2 :=
        isPreconnected_Icc.image _ (continuous_id.prodMk continuous_const).continuousOn
      have hmid1 : (a.1, q.2) ∈ C1 := ⟨q.2, ⟨min_le_right _ _, le_max_right _ _⟩, rfl⟩
      have hmid2 : (a.1, q.2) ∈ C2 := ⟨a.1, ⟨min_le_left _ _, le_max_left _ _⟩, rfl⟩
      refine ⟨C1 ∪ C2, mo_preconnected_union hC1_pc hC2_pc hmid1 hmid2, ?_, ?_, ?_⟩
      · rintro z (⟨t, _, rfl⟩ | ⟨t, _, rfl⟩)
        · intro hz; have hfst := congrArg Prod.fst hz; exact h1 hfst
        · intro hz; have hsnd := congrArg Prod.snd hz; dsimp only [q] at hsnd; linarith
      · exact Or.inl ⟨a.2, ⟨min_le_left _ _, le_max_left _ _⟩, rfl⟩
      · exact Or.inr ⟨q.1, ⟨min_le_right _ _, le_max_right _ _⟩, rfl⟩
  intro U V hU hV hsub ⟨a, ha, haU⟩ ⟨b, hb, hbV⟩
  obtain ⟨Ca, hCa_pc, hCa_sub, haCa, hqCa⟩ := hconn_to_q a ha
  obtain ⟨Cb, hCb_pc, hCb_sub, hbCb, hqCb⟩ := hconn_to_q b hb
  have hCab_pc : IsPreconnected (Ca ∪ Cb) := mo_preconnected_union hCa_pc hCb_pc hqCa hqCb
  have hCab_sub : Ca ∪ Cb ⊆ U ∪ V := (Set.union_subset hCa_sub hCb_sub).trans hsub
  obtain ⟨z, hzC, hzUV⟩ := hCab_pc U V hU hV hCab_sub ⟨a, Or.inl haCa, haU⟩ ⟨b, Or.inr hbCb, hbV⟩
  exact ⟨z, Set.union_subset hCa_sub hCb_sub hzC, hzUV⟩

private lemma mo_not_isConnectedMap_symm (g : ℝ ≃ ℝ × ℝ) : ¬ IsConnectedMap g.symm := by
  intro hconn
  have hc : IsConnected (g.symm '' ({g 0}ᶜ : Set (ℝ × ℝ))) :=
    hconn (mo_compl_singleton_connected (g 0))
  have himg : g.symm '' ({g 0}ᶜ : Set (ℝ × ℝ)) = ({0}ᶜ : Set ℝ) := by
    ext x
    simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨y, hy, rfl⟩ hx
      apply hy
      rw [← hx, g.apply_symm_apply]
    · intro hx
      exact ⟨g x, fun h => hx (g.injective h), g.symm_apply_apply x⟩
  rw [himg] at hc
  have hord : ({0}ᶜ : Set ℝ).OrdConnected := hc.isPreconnected.ordConnected
  have h0 : (0 : ℝ) ∈ ({0}ᶜ : Set ℝ) :=
    hord.out (show (-1 : ℝ) ≠ 0 by norm_num) (show (1 : ℝ) ≠ 0 by norm_num)
      ⟨by norm_num, by norm_num⟩
  exact h0 rfl

private lemma mo_mk_prod_real : #(ℝ × ℝ) = 𝔠 := by
  simp [Cardinal.mk_real]

private lemma mo_mk_closed_le : #{F : Set (ℝ × ℝ) // IsClosed F} ≤ 𝔠 := by
  let box : ℚ × ℚ × ℚ × ℚ → Set (ℝ × ℝ) := fun q =>
    Set.Ioo (q.1 : ℝ) (q.2.1 : ℝ) ×ˢ Set.Ioo (q.2.2.1 : ℝ) (q.2.2.2 : ℝ)
  let φ : {F : Set (ℝ × ℝ) // IsClosed F} → Set (ℚ × ℚ × ℚ × ℚ) := fun F =>
    {q | box q ⊆ F.1ᶜ}
  have hφ_inj : Function.Injective φ := by
    intro F₁ F₂ h
    have hsub_compl : ∀ (A B : {F : Set (ℝ × ℝ) // IsClosed F}), φ A = φ B → A.1ᶜ ⊆ B.1ᶜ := by
      intro A B hAB p hp
      obtain ⟨r, hr_pos, hr⟩ := Metric.isOpen_iff.mp A.2.isOpen_compl p hp
      obtain ⟨a₁, ha₁_lo, ha₁_hi⟩ := exists_rat_btwn (by linarith : p.1 - r < p.1)
      obtain ⟨a₂, ha₂_lo, ha₂_hi⟩ := exists_rat_btwn (by linarith : p.1 < p.1 + r)
      obtain ⟨b₁, hb₁_lo, hb₁_hi⟩ := exists_rat_btwn (by linarith : p.2 - r < p.2)
      obtain ⟨b₂, hb₂_lo, hb₂_hi⟩ := exists_rat_btwn (by linarith : p.2 < p.2 + r)
      let q : ℚ × ℚ × ℚ × ℚ := (a₁, a₂, b₁, b₂)
      have hqA : q ∈ φ A := fun z ⟨hz1, hz2⟩ => hr <| by
        rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff]
        exact ⟨abs_lt.mpr ⟨by linarith [hz1.1], by linarith [hz1.2]⟩,
          abs_lt.mpr ⟨by linarith [hz2.1], by linarith [hz2.2]⟩⟩
      have hqB : q ∈ φ B := hAB ▸ hqA
      exact hqB ⟨⟨ha₁_hi, ha₂_lo⟩, ⟨hb₁_hi, hb₂_lo⟩⟩
    exact Subtype.ext (compl_inj_iff.mp (Set.Subset.antisymm
      (hsub_compl F₁ F₂ h) (hsub_compl F₂ F₁ h.symm)))
  have hset : #(Set (ℚ × ℚ × ℚ × ℚ)) ≤ 𝔠 := by simp
  exact (Cardinal.mk_le_of_injective hφ_inj).trans hset

private lemma mo_mk_closed_box {p : ℝ × ℝ} {r : ℝ} (hr : 0 < r) :
    #((Set.Icc (p.1 - r) (p.1 + r) ×ˢ Set.Icc (p.2 - r) (p.2 + r)) : Set (ℝ × ℝ)) = 𝔠 := by
  refine le_antisymm ((Cardinal.mk_set_le _).trans_eq mo_mk_prod_real) ?_
  rw [← Cardinal.mk_Icc_real (by linarith : p.1 - r < p.1 + r)]
  exact Cardinal.mk_le_of_injective
    (f := fun t : Set.Icc (p.1 - r) (p.1 + r) =>
      ⟨(t.1, p.2), t.2, by linarith, by linarith⟩)
    (fun _ _ h => Subtype.ext (congrArg (fun z => z.1.1) h))

private lemma mo_mk_separator {U V : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hV : IsOpen V) (hUne : U.Nonempty) (hVne : V.Nonempty)
    (hdisj : U ∩ V = ∅) :
    #((U ∪ V)ᶜ : Set (ℝ × ℝ)) = 𝔠 := by
  refine le_antisymm ((Cardinal.mk_set_le _).trans_eq mo_mk_prod_real) ?_
  obtain ⟨a, haU⟩ := hUne
  obtain ⟨b, hbV⟩ := hVne
  have hab : a ≠ b := by
    intro heq
    have hmem : a ∈ U ∩ V := ⟨haU, heq ▸ hbV⟩
    rw [hdisj] at hmem
    exact hmem
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.isOpen_iff.mp hU a haU
  obtain ⟨r₂, hr₂_pos, hr₂⟩ := Metric.isOpen_iff.mp hV b hbV
  let r : ℝ := min r₁ r₂
  have hr_pos : 0 < r := lt_min hr₁_pos hr₂_pos
  let vx : ℝ := b.1 - a.1
  let vy : ℝ := b.2 - a.2
  let wx : ℝ := -vy
  let wy : ℝ := vx
  have hnorm_pos : 0 < wx ^ 2 + wy ^ 2 := by
    by_cases h1 : vx = 0
    · have h2 : vy ≠ 0 := fun h2 => hab (Prod.ext (sub_eq_zero.mp h1).symm (sub_eq_zero.mp h2).symm)
      dsimp only [wx, wy]
      have : 0 < vy ^ 2 := sq_pos_of_ne_zero h2
      nlinarith
    · dsimp only [wx, wy]
      have : 0 < vx ^ 2 := sq_pos_of_ne_zero h1
      nlinarith
  let denom : ℝ := |wx| + |wy| + 1
  have hdenom_pos : 0 < denom := by
    dsimp only [denom]
    linarith [abs_nonneg wx, abs_nonneg wy]
  let δ : ℝ := r / denom
  have hδ_pos : 0 < δ := div_pos hr_pos hdenom_pos
  have hex : ∀ t : Set.Ioo (0 : ℝ) δ,
      ∃ s ∈ Set.Icc (0 : ℝ) 1,
        ((a.1 + s * vx + t.1 * wx, a.2 + s * vy + t.1 * wy) : ℝ × ℝ) ∈ (U ∪ V)ᶜ := by
    intro t
    let γ : ℝ → ℝ × ℝ := fun s => (a.1 + s * vx + t.1 * wx, a.2 + s * vy + t.1 * wy)
    have ht0 : 0 < t.1 := t.2.1
    have htδ : t.1 < δ := t.2.2
    have htwx : |t.1 * wx| < r := by
      rw [abs_mul, abs_of_pos ht0]
      have h1 : t.1 * denom < r := (lt_div_iff₀ hdenom_pos).mp htδ
      have h2 : |wx| ≤ denom := by dsimp only [denom]; linarith [abs_nonneg wy]
      nlinarith
    have htwy : |t.1 * wy| < r := by
      rw [abs_mul, abs_of_pos ht0]
      have h1 : t.1 * denom < r := (lt_div_iff₀ hdenom_pos).mp htδ
      have h2 : |wy| ≤ denom := by dsimp only [denom]; linarith [abs_nonneg wx]
      nlinarith
    have hγ0 : γ 0 ∈ U := hr₁ <| by
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff]
      have hx_eq : (γ 0).1 - a.1 = t.1 * wx := by dsimp only [γ]; ring
      have hy_eq : (γ 0).2 - a.2 = t.1 * wy := by dsimp only [γ]; ring
      rw [hx_eq, hy_eq]
      exact ⟨htwx.trans_le (min_le_left _ _), htwy.trans_le (min_le_left _ _)⟩
    have hγ1 : γ 1 ∈ V := hr₂ <| by
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff]
      have hx_eq : (γ 1).1 - b.1 = t.1 * wx := by dsimp only [γ, vx]; ring
      have hy_eq : (γ 1).2 - b.2 = t.1 * wy := by dsimp only [γ, vy]; ring
      rw [hx_eq, hy_eq]
      exact ⟨htwx.trans_le (min_le_right _ _), htwy.trans_le (min_le_right _ _)⟩
    by_contra h
    push Not at h
    have hsub : γ '' Set.Icc (0 : ℝ) 1 ⊆ U ∪ V := by
      rintro z ⟨s, hs, rfl⟩
      have hns := h s hs
      rw [Set.mem_compl_iff, not_not] at hns
      exact hns
    have hγ_cont : Continuous γ :=
      ((continuous_const.add (continuous_id.mul continuous_const)).add continuous_const).prodMk
        ((continuous_const.add (continuous_id.mul continuous_const)).add continuous_const)
    have hpc : IsPreconnected (γ '' Set.Icc (0 : ℝ) 1) :=
      isPreconnected_Icc.image γ hγ_cont.continuousOn
    obtain ⟨z, _, hzUV⟩ := hpc U V hU hV hsub
      ⟨γ 0, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩, hγ0⟩
      ⟨γ 1, ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩, hγ1⟩
    rw [hdisj] at hzUV
    exact hzUV
  let sOf : Set.Ioo (0 : ℝ) δ → ℝ := fun t => Classical.choose (hex t)
  let ψ : Set.Ioo (0 : ℝ) δ → ↥((U ∪ V)ᶜ : Set (ℝ × ℝ)) := fun t =>
    ⟨(a.1 + sOf t * vx + t.1 * wx, a.2 + sOf t * vy + t.1 * wy),
      (Classical.choose_spec (hex t)).2⟩
  have hψ_inj : Function.Injective ψ := by
    intro t₁ t₂ heq
    have hval := congrArg Subtype.val heq
    have hfst : a.1 + sOf t₁ * vx + t₁.1 * wx = a.1 + sOf t₂ * vx + t₂.1 * wx :=
      congrArg Prod.fst hval
    have hsnd : a.2 + sOf t₁ * vy + t₁.1 * wy = a.2 + sOf t₂ * vy + t₂.1 * wy :=
      congrArg Prod.snd hval
    have hmul : t₁.1 * (wx ^ 2 + wy ^ 2) = t₂.1 * (wx ^ 2 + wy ^ 2) := by
      have horth : vx * wx + vy * wy = 0 := by dsimp only [wx, wy]; ring
      linear_combination wx * hfst + wy * hsnd - (sOf t₁ - sOf t₂) * horth
    exact Subtype.ext (mul_right_cancel₀ hnorm_pos.ne' hmul)
  rw [← Cardinal.mk_Ioo_real hδ_pos]
  exact Cardinal.mk_le_of_injective hψ_inj

private abbrev MoClosed : Type := {F : Set (ℝ × ℝ) // IsClosed F ∧ #F = 𝔠}
private abbrev MoRatInt : Type := {q : ℚ × ℚ // q.1 < q.2}

private lemma mo_isConnected_of_hits_closed {S : Set (ℝ × ℝ)}
    (hS : ∀ F : MoClosed, (S ∩ F.1).Nonempty) : IsConnected S := by
  have huniv : MoClosed := ⟨Set.univ, isClosed_univ, by simp⟩
  obtain ⟨p₀, hp₀, _⟩ := hS huniv
  refine ⟨⟨p₀, hp₀⟩, fun U V hU hV hsub hSU hSV => ?_⟩
  by_contra hUV
  rw [Set.not_nonempty_iff_eq_empty] at hUV
  have hdisj : U ∩ V = ∅ := by
    by_contra hne
    obtain ⟨p, hp⟩ := Set.nonempty_iff_ne_empty.mpr hne
    obtain ⟨r, hr_pos, hr⟩ := Metric.isOpen_iff.mp (hU.inter hV) p hp
    let r' : ℝ := r / 2
    have hr'_pos : 0 < r' := half_pos hr_pos
    let B : Set (ℝ × ℝ) := Set.Icc (p.1 - r') (p.1 + r') ×ˢ Set.Icc (p.2 - r') (p.2 + r')
    have hB_sub : B ⊆ U ∩ V := fun z ⟨hz1, hz2⟩ => hr <| by
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff]
      dsimp only [r'] at hz1 hz2
      exact ⟨abs_lt.mpr ⟨by linarith [hz1.1], by linarith [hz1.2]⟩,
        abs_lt.mpr ⟨by linarith [hz2.1], by linarith [hz2.2]⟩⟩
    obtain ⟨z, hzS, hzB⟩ := hS ⟨B, isClosed_Icc.prod isClosed_Icc, mo_mk_closed_box hr'_pos⟩
    have hzmem : z ∈ S ∩ (U ∩ V) := ⟨hzS, hB_sub hzB⟩
    rw [hUV] at hzmem
    exact hzmem
  have hUne : U.Nonempty := hSU.mono Set.inter_subset_right
  have hVne : V.Nonempty := hSV.mono Set.inter_subset_right
  obtain ⟨z, hzS, hzF⟩ :=
    hS ⟨(U ∪ V)ᶜ, (hU.union hV).isClosed_compl, mo_mk_separator hU hV hUne hVne hdisj⟩
  exact hzF (hsub hzS)

private lemma mo_mk_rat_closed : #(MoRatInt × MoClosed) = 𝔠 := by
  have hC_le : #MoClosed ≤ 𝔠 :=
    (Cardinal.mk_le_of_injective
      (f := fun F : MoClosed => (⟨F.1, F.2.1⟩ : {F : Set (ℝ × ℝ) // IsClosed F}))
      (fun _ _ h => Subtype.ext (congrArg (fun G : {F : Set (ℝ × ℝ) // IsClosed F} => G.1) h))).trans mo_mk_closed_le
  have hC_ge : 𝔠 ≤ #MoClosed := by
    let line : ℝ → MoClosed := fun c =>
      ⟨({c} : Set ℝ) ×ˢ (Set.univ : Set ℝ), isClosed_singleton.prod isClosed_univ,
        le_antisymm ((Cardinal.mk_set_le _).trans_eq mo_mk_prod_real) <| by
          rw [← Cardinal.mk_real]
          exact Cardinal.mk_le_of_injective
            (f := fun y : ℝ => (⟨(c, y), Set.mem_singleton c, Set.mem_univ y⟩ :
              ↥(({c} : Set ℝ) ×ˢ (Set.univ : Set ℝ))))
            (fun _ _ hy => congrArg (fun z => z.1.2) hy)⟩
    have hline_inj : Function.Injective line := fun c₁ c₂ h => by
      have hset : ({c₁} : Set ℝ) ×ˢ (Set.univ : Set ℝ) = ({c₂} : Set ℝ) ×ˢ (Set.univ : Set ℝ) := congrArg Subtype.val h
      have hmem : (c₁, (0 : ℝ)) ∈ ({c₁} : Set ℝ) ×ˢ (Set.univ : Set ℝ) :=
        ⟨Set.mem_singleton c₁, Set.mem_univ 0⟩
      rw [hset] at hmem
      exact Set.mem_singleton_iff.mp hmem.1
    rw [← Cardinal.mk_real]
    exact Cardinal.mk_le_of_injective hline_inj
  have hC_eq : #MoClosed = 𝔠 := le_antisymm hC_le hC_ge
  have hQ_le : #MoRatInt ≤ 𝔠 := Cardinal.mk_le_aleph0.trans Cardinal.aleph0_le_continuum
  have hQ_ne : #MoRatInt ≠ 0 := by
    have : Nonempty MoRatInt := ⟨⟨(0, 1), by norm_num⟩⟩
    exact Cardinal.mk_ne_zero MoRatInt
  simp only [Cardinal.mk_prod, Cardinal.lift_id, hC_eq]
  exact Cardinal.mul_eq_right Cardinal.aleph0_le_continuum hQ_le hQ_ne

private lemma mo_exists_initial_wellOrder :
    ∃ (α : Type) (r : α → α → Prop), WellFounded r ∧ (∀ x y : α, r x y ∨ x = y ∨ r y x) ∧
      #α = 𝔠 ∧ ∀ a : α, #{b : α // r b a} < 𝔠 := by
  let r : ℝ → ℝ → Prop := WellOrderingRel
  have hwf : WellFounded r := IsWellFounded.wf
  have htri : ∀ x y : ℝ, r x y ∨ x = y ∨ r y x := fun x y => trichotomous_of WellOrderingRel x y
  let S : Set ℝ := {a : ℝ | #{b : ℝ // r b a} = 𝔠}
  by_cases hS : S.Nonempty
  · obtain ⟨m, hm_mem, hm_min⟩ := hwf.has_min S hS
    let α : Type := {b : ℝ // r b m}
    let r' : α → α → Prop := fun x y => r x.1 y.1
    refine ⟨α, r', InvImage.wf Subtype.val hwf, fun x y => ?_, hm_mem, fun a => ?_⟩
    · rcases htri x.1 y.1 with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (Subtype.ext h))
      · exact Or.inr (Or.inr h)
    · have hle : #{b : α // r' b a} ≤ #{b : ℝ // r b a.1} :=
        Cardinal.mk_le_of_injective (f := fun b => ⟨b.1.1, b.2⟩)
          (fun _ _ hxy => Subtype.ext (Subtype.ext (congrArg (fun c : {b : ℝ // r b a.1} => c.1) hxy)))
      have hle_c : #{b : ℝ // r b a.1} ≤ 𝔠 :=
        (Cardinal.mk_le_of_injective Subtype.val_injective).trans_eq Cardinal.mk_real
      have hne : #{b : ℝ // r b a.1} ≠ 𝔠 := fun heq => hm_min a.1 heq a.2
      exact hle.trans_lt (lt_of_le_of_ne hle_c hne)
  · refine ⟨ℝ, r, hwf, htri, Cardinal.mk_real, fun a => ?_⟩
    have hle_c : #{b : ℝ // r b a} ≤ 𝔠 :=
      (Cardinal.mk_le_of_injective Subtype.val_injective).trans_eq Cardinal.mk_real
    have hne : #{b : ℝ // r b a} ≠ 𝔠 := fun heq => hS ⟨a, heq⟩
    exact lt_of_le_of_ne hle_c hne

private structure MoStep : Type where
  x : ℝ
  y : ℝ × ℝ
  u : ℝ
  v : ℝ × ℝ

private lemma mo_exists_not_mem {β : Type} {S A : Set β}
    (hS : #S = 𝔠) (hA : #A < 𝔠) : ∃ b ∈ S, b ∉ A := by
  by_contra h
  push Not at h
  have hsub : S ⊆ A := h
  exact (hS ▸ Cardinal.mk_le_mk_of_subset hsub).not_gt hA

private lemma mo_mk_prev_lt {α β : Type} {r : α → α → Prop} {a : α}
    (ha : #{b : α // r b a} < 𝔠) (f₁ f₂ : {b : α // r b a} → β) :
    #↥(Set.range f₁ ∪ Set.range f₂) < 𝔠 :=
  (Cardinal.mk_union_le _ _).trans_lt
    (Cardinal.add_lt_of_lt Cardinal.aleph0_le_continuum
      (Cardinal.mk_range_le.trans_lt ha) (Cardinal.mk_range_le.trans_lt ha))

private lemma mo_mk_insert_lt {β : Type} {A : Set β} (z : β) (hA : #A < 𝔠) :
    #↥(insert z A) < 𝔠 := by
  rw [Set.insert_eq]
  refine (Cardinal.mk_union_le _ _).trans_lt
    (Cardinal.add_lt_of_lt Cardinal.aleph0_le_continuum ?_ hA)
  rw [Cardinal.mk_singleton]
  exact Cardinal.one_lt_aleph0.trans Cardinal.aleph0_lt_continuum

private lemma mo_step_exists {α : Type} {r : α → α → Prop}
    (hinit : ∀ a : α, #{b : α // r b a} < 𝔠) (e : α ≃ MoRatInt × MoClosed)
    (a : α) (prev : ∀ b, r b a → MoStep) :
    ∃ s : MoStep,
      s.x ∈ Set.Ioo ((e a).1.1.1 : ℝ) ((e a).1.1.2 : ℝ) ∧
      s.y ∈ (e a).2.1 ∧
      s.u ≠ s.x ∧
      s.v ≠ s.y ∧
      (∀ b (hba : r b a),
        s.x ≠ (prev b hba).x ∧ s.x ≠ (prev b hba).u ∧
        s.y ≠ (prev b hba).y ∧ s.y ≠ (prev b hba).v ∧
        s.u ≠ (prev b hba).x ∧ s.u ≠ (prev b hba).u ∧
        s.v ≠ (prev b hba).y ∧ s.v ≠ (prev b hba).v) := by
  let prevX : Set ℝ :=
    Set.range (fun b : {b : α // r b a} => (prev b.1 b.2).x) ∪
    Set.range (fun b : {b : α // r b a} => (prev b.1 b.2).u)
  let prevY : Set (ℝ × ℝ) :=
    Set.range (fun b : {b : α // r b a} => (prev b.1 b.2).y) ∪
    Set.range (fun b : {b : α // r b a} => (prev b.1 b.2).v)
  have hpx : #prevX < 𝔠 := mo_mk_prev_lt (hinit a) _ _
  have hpy : #prevY < 𝔠 := mo_mk_prev_lt (hinit a) _ _
  have hq_lt : ((e a).1.1.1 : ℝ) < ((e a).1.1.2 : ℝ) := Rat.cast_lt.mpr (e a).1.2
  obtain ⟨x, hx_mem, hx_not⟩ := mo_exists_not_mem (Cardinal.mk_Ioo_real hq_lt) hpx
  obtain ⟨y, hy_mem, hy_not⟩ := mo_exists_not_mem (e a).2.2.2 hpy
  have hunivR : #(Set.univ : Set ℝ) = 𝔠 := by simp [Cardinal.mk_real]
  have hunivP : #(Set.univ : Set (ℝ × ℝ)) = 𝔠 := by simp
  obtain ⟨u, _, hu_not⟩ := mo_exists_not_mem hunivR (mo_mk_insert_lt x hpx)
  obtain ⟨v, _, hv_not⟩ := mo_exists_not_mem hunivP (mo_mk_insert_lt y hpy)
  refine ⟨⟨x, y, u, v⟩, hx_mem, hy_mem,
    fun h => hu_not (Set.mem_insert_iff.mpr (Or.inl h)),
    fun h => hv_not (Set.mem_insert_iff.mpr (Or.inl h)),
    fun b hba => ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro h; exact hx_not (Or.inl ⟨⟨b, hba⟩, h.symm⟩)
  · intro h; exact hx_not (Or.inr ⟨⟨b, hba⟩, h.symm⟩)
  · intro h; exact hy_not (Or.inl ⟨⟨b, hba⟩, h.symm⟩)
  · intro h; exact hy_not (Or.inr ⟨⟨b, hba⟩, h.symm⟩)
  · intro h; exact hu_not (Set.mem_insert_of_mem x (Or.inl ⟨⟨b, hba⟩, h.symm⟩))
  · intro h; exact hu_not (Set.mem_insert_of_mem x (Or.inr ⟨⟨b, hba⟩, h.symm⟩))
  · intro h; exact hv_not (Set.mem_insert_of_mem y (Or.inl ⟨⟨b, hba⟩, h.symm⟩))
  · intro h; exact hv_not (Set.mem_insert_of_mem y (Or.inr ⟨⟨b, hba⟩, h.symm⟩))

private lemma mo_exists_connected_equiv_prod :
    ∃ g : ℝ ≃ ℝ × ℝ, IsConnectedMap g := by
  classical
  obtain ⟨α, r, hwf, htri, hα, hinit⟩ := mo_exists_initial_wellOrder
  let e : α ≃ MoRatInt × MoClosed :=
    Classical.choice (Cardinal.eq.mp (hα.trans mo_mk_rat_closed.symm))
  let step : ∀ a : α, (∀ b, r b a → MoStep) → MoStep :=
    fun a prev => Classical.choose (mo_step_exists hinit e a prev)
  let seq : α → MoStep := hwf.fix step
  have hseq : ∀ a : α, seq a = step a (fun b _ => seq b) := hwf.fix_eq step
  have hspec : ∀ a : α,
      (seq a).x ∈ Set.Ioo ((e a).1.1.1 : ℝ) ((e a).1.1.2 : ℝ) ∧
      (seq a).y ∈ (e a).2.1 ∧
      (seq a).u ≠ (seq a).x ∧
      (seq a).v ≠ (seq a).y ∧
      (∀ b, r b a →
        (seq a).x ≠ (seq b).x ∧ (seq a).x ≠ (seq b).u ∧
        (seq a).y ≠ (seq b).y ∧ (seq a).y ≠ (seq b).v ∧
        (seq a).u ≠ (seq b).x ∧ (seq a).u ≠ (seq b).u ∧
        (seq a).v ≠ (seq b).y ∧ (seq a).v ≠ (seq b).v) := fun a => by
    have h := Classical.choose_spec (mo_step_exists hinit e a (fun b _ => seq b))
    rw [show Classical.choose (mo_step_exists hinit e a (fun b _ => seq b)) = seq a from
      (hseq a).symm] at h
    exact h
  let fx : α → ℝ := fun a => (seq a).x
  let fy : α → ℝ × ℝ := fun a => (seq a).y
  let fu : α → ℝ := fun a => (seq a).u
  let fv : α → ℝ × ℝ := fun a => (seq a).v
  have hx_inj : Function.Injective fx := fun a b hab => by
    rcases htri a b with h | h | h
    · exact absurd hab.symm ((hspec b).2.2.2.2 a h).1
    · exact h
    · exact absurd hab ((hspec a).2.2.2.2 b h).1
  have hy_inj : Function.Injective fy := fun a b hab => by
    rcases htri a b with h | h | h
    · exact absurd hab.symm ((hspec b).2.2.2.2 a h).2.2.1
    · exact h
    · exact absurd hab ((hspec a).2.2.2.2 b h).2.2.1
  have hu_inj : Function.Injective fu := fun a b hab => by
    rcases htri a b with h | h | h
    · exact absurd hab.symm ((hspec b).2.2.2.2 a h).2.2.2.2.2.1
    · exact h
    · exact absurd hab ((hspec a).2.2.2.2 b h).2.2.2.2.2.1
  have hv_inj : Function.Injective fv := fun a b hab => by
    rcases htri a b with h | h | h
    · exact absurd hab.symm ((hspec b).2.2.2.2 a h).2.2.2.2.2.2.2
    · exact h
    · exact absurd hab ((hspec a).2.2.2.2 b h).2.2.2.2.2.2.2
  have hu_disj : ∀ a : α, fu a ∈ (Set.range fx)ᶜ := by
    rintro a ⟨b, hb⟩
    rcases htri a b with h | rfl | h
    · exact ((hspec b).2.2.2.2 a h).2.1 hb
    · exact (hspec a).2.2.1 hb.symm
    · exact ((hspec a).2.2.2.2 b h).2.2.2.2.1 hb.symm
  have hv_disj : ∀ a : α, fv a ∈ (Set.range fy)ᶜ := by
    rintro a ⟨b, hb⟩
    rcases htri a b with h | rfl | h
    · exact ((hspec b).2.2.2.2 a h).2.2.2.1 hb
    · exact (hspec a).2.2.2.1 hb.symm
    · exact ((hspec a).2.2.2.2 b h).2.2.2.2.2.2.1 hb.symm
  have hxc : #↥((Set.range fx)ᶜ : Set ℝ) = 𝔠 :=
    le_antisymm ((Cardinal.mk_set_le _).trans_eq Cardinal.mk_real) <|
      hα ▸ Cardinal.mk_le_of_injective
        (f := fun a : α => (⟨fu a, hu_disj a⟩ : ↥((Set.range fx)ᶜ : Set ℝ)))
        (fun _ _ h => hu_inj (congrArg Subtype.val h))
  have hyc : #↥((Set.range fy)ᶜ : Set (ℝ × ℝ)) = 𝔠 :=
    le_antisymm ((Cardinal.mk_set_le _).trans_eq mo_mk_prod_real) <|
      hα ▸ Cardinal.mk_le_of_injective
        (f := fun a : α => (⟨fv a, hv_disj a⟩ : ↥((Set.range fy)ᶜ : Set (ℝ × ℝ))))
        (fun _ _ h => hv_inj (congrArg Subtype.val h))
  let e1 : ↥(Set.range fx) ≃ ↥(Set.range fy) :=
    (Equiv.ofInjective fx hx_inj).symm.trans (Equiv.ofInjective fy hy_inj)
  let e2 : ↥((Set.range fx)ᶜ : Set ℝ) ≃ ↥((Set.range fy)ᶜ : Set (ℝ × ℝ)) :=
    Classical.choice (Cardinal.eq.mp (hxc.trans hyc.symm))
  let gpair := (Equiv.Set.compl e1).symm e2
  let g : ℝ ≃ ℝ × ℝ := gpair.1
  have hg_apply : ∀ a : α, g (fx a) = fy a := fun a => by
    have h := gpair.2 (Equiv.ofInjective fx hx_inj a)
    dsimp only [g, e1] at h
    rw [Equiv.trans_apply, (Equiv.ofInjective fx hx_inj).symm_apply_apply] at h
    exact h
  refine ⟨g, fun s hs => ?_⟩
  by_cases hsub : s.Subsingleton
  · obtain ⟨x₀, hx₀⟩ := hs.nonempty
    have hs_eq : s = {x₀} :=
      Set.Subset.antisymm (fun x hx => hsub hx hx₀) (Set.singleton_subset_iff.mpr hx₀)
    rw [hs_eq, Set.image_singleton]
    exact isConnected_singleton
  · have hpair : ∃ a ∈ s, ∃ b ∈ s, a < b := by
      by_contra h
      push Not at h
      apply hsub
      intro x hx y hy
      exact le_antisymm (h y hy x hx) (h x hx y hy)
    obtain ⟨a, ha, b, hb, hab⟩ := hpair
    obtain ⟨q₁, hq₁_lo, hq₁_hi⟩ := exists_rat_btwn hab
    obtain ⟨q₂, hq₂_lo, hq₂_hi⟩ := exists_rat_btwn hq₁_hi
    have hq12 : q₁ < q₂ := Rat.cast_lt.mp hq₂_lo
    apply mo_isConnected_of_hits_closed
    intro F
    let i : α := e.symm (⟨(q₁, q₂), hq12⟩, F)
    have hei : e i = (⟨(q₁, q₂), hq12⟩, F) := e.apply_symm_apply _
    have hxi_mem : fx i ∈ Set.Ioo (q₁ : ℝ) (q₂ : ℝ) := by
      have h := (hspec i).1
      rw [hei] at h
      exact h
    have hyi_mem : fy i ∈ F.1 := by
      have h := (hspec i).2.1
      rw [hei] at h
      exact h
    have hxi_s : fx i ∈ s :=
      hs.isPreconnected.ordConnected.out ha hb ⟨by linarith [hxi_mem.1], by linarith [hxi_mem.2]⟩
    exact ⟨fy i, ⟨fx i, hxi_s, hg_apply i⟩, hyi_mem⟩

end

theorem mathoverflow_260589 :
    ∃ f : ℝ ≃ ℝ^2, IsConnectedMap f ∧ ¬ IsConnectedMap f.symm := by
  obtain ⟨g, hg_conn⟩ := mo_exists_connected_equiv_prod
  let f : ℝ ≃ ℝ^2 := g.trans moE2Homeo.symm.toEquiv
  refine ⟨f, ?_, ?_⟩
  · change IsConnectedMap (moE2Homeo.symm ∘ g)
    exact isConnectedMap_comp hg_conn (isConnectedMap_homeomorph moE2Homeo.symm)
  · intro hf_symm
    apply mo_not_isConnectedMap_symm g
    have hgs : (g.symm : ℝ × ℝ → ℝ) = f.symm ∘ moE2Homeo.symm := by
      ext p
      dsimp only [f]
      simp
    rw [hgs]
    exact isConnectedMap_comp (isConnectedMap_homeomorph moE2Homeo.symm) hf_symm

end OpenProofs.Mathoverflow235893
