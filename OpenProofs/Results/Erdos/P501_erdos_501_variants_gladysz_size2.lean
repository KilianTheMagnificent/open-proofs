import FormalConjectures.ErdosProblems.«501»

/-!
# `Erdos501.erdos_501.variants.gladysz_size2`

Upstream: `Erdos501.erdos_501.variants.gladysz_size2` (category research solved), `FormalConjectures/ErdosProblems/501.lean` line 151.
Proof idea: We prove the stronger size-3 closed-set theorem `e501_closed_size3` (reused by
`closed_size3`) and deduce `gladysz_size2` immediately. Indexing rational open intervals
`I (a, b) = (a, b)` by `ℚ × ℚ`, form the countable-union Borel envelopes
`B2 = ⋃ q, closure {x | Disjoint (I q) (A x)} ×ˢ I q` in `ℝ²` and
`B3 = ⋃ (q₁, q₂), closure {x | Disjoint (I q₁) (A x) ∧ Disjoint (I q₂) (A x)} ×ˢ (I q₁ ×ˢ I q₂)`
in `ℝ × ℝ²`. Since every `A x` is closed, `(A x)ᶜ ⊆ B2_x` and `(A x)ᶜ ×ˢ (A x)ᶜ ⊆ B3_x`.
By monotone convergence (`Monotone.measure_iUnion`), `P = {yz ∈ ℝ² | 2 < volume (B3^yz)}` is OPEN!
Assuming no independent triple exists, no independent pair `(y, z)` lies in `P` (else
`closure S3(q₁, q₂) ⊆ A y ∪ A z ∪ {y, z}` gives `volume (B3^{y,z}) ≤ 2`), and openness of `P`
implies `closure S2(q) ⊆ A z ∪ {y | (y, z) ∉ P} ∪ {z}` for `z ∈ I q`, whence
`volume {y | (y, z) ∈ B2 ∩ P} ≤ volume (A z) ≤ 1`. Tonelli on `J = [0, 10]` then gives
`810 ≤ 10 * μ²(P ∩ J²) + 2 * μ²(J² \ P)` ⇒ `610 ≤ 8 * μ²(P ∩ J²)`, `90 ≤ μ²(B2 ∩ J²)`, and
`μ²(B2 ∩ P ∩ J²) ≤ 10`, yielding the contradiction `1330 ≤ 8 * (μ²(B2 ∩ J²) + μ²(P ∩ J²)) ≤ 880`.
-/

open Set MeasureTheory
open scoped Cardinal ENNReal
open Erdos501

namespace OpenProofs.Erdos501

private def e501_I (q : ℚ × ℚ) : Set ℝ := Set.Ioo (q.1 : ℝ) (q.2 : ℝ)

private lemma e501_exists_rat_Ioo {U : Set ℝ} (hU : IsOpen U) {y : ℝ} (hy : y ∈ U) :
    ∃ q : ℚ × ℚ, y ∈ e501_I q ∧ e501_I q ⊆ U := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU y hy
  obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show y - ε < y by linarith)
  obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show y < y + ε by linarith)
  refine ⟨(a, b), ⟨ha2, hb1⟩, fun t ht => hball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

private lemma e501_closure_subset_union_of_closed {S K F : Set ℝ}
    (hK : IsClosed K) (hF : F.Finite) (h : S \ F ⊆ K) :
    closure S ⊆ K ∪ F := by
  refine closure_minimal (fun x hx => ?_) (hK.union hF.isClosed)
  by_cases hxF : x ∈ F
  · exact Or.inr hxF
  · exact Or.inl (h ⟨hx, hxF⟩)

private lemma e501_triple_ncard {x y z : ℝ} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ({x, y, z} : Set ℝ).ncard = 3 := by
  classical
  have hcoe : ({x, y, z} : Set ℝ) = (({x, y, z} : Finset ℝ) : Set ℝ) := by simp
  rw [hcoe, Set.ncard_coe_finset, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_singleton]
  · simp [hyz]
  · simp [hxy, hxz]

lemma e501_closed_size3 :
    ∀ (A : ℝ → Set ℝ),
      (∀ x, IsClosed (A x)) →
      (∀ x, volume (A x) < 1) →
      ∃ X : Set ℝ, 3 ≤ X.ncard ∧ X.Pairwise (fun x y => x ∉ A y) := by
  classical
  intro A hclosed hvol
  by_contra hno3
  have hnot_triple : ∀ x y z : ℝ, x ≠ y → x ≠ z → y ≠ z →
      x ∉ A y → y ∉ A x → x ∉ A z → z ∉ A x → y ∉ A z → z ∉ A y → False := by
    intro x y z hxy hxz hyz h1 h2 h3 h4 h5 h6
    refine hno3 ⟨{x, y, z}, ?_, ?_⟩
    · rw [e501_triple_ncard hxy hxz hyz]
    · intro a ha b hb hab
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact absurd rfl hab
      · exact h1
      · exact h3
      · exact h2
      · exact absurd rfl hab
      · exact h5
      · exact h4
      · exact h6
      · exact absurd rfl hab
  let S2 : ℚ × ℚ → Set ℝ := fun q => {x : ℝ | Disjoint (e501_I q) (A x)}
  let B2 : Set (ℝ × ℝ) := ⋃ q : ℚ × ℚ, closure (S2 q) ×ˢ e501_I q
  have hB2_meas : MeasurableSet B2 :=
    MeasurableSet.iUnion fun _ => isClosed_closure.measurableSet.prod isOpen_Ioo.measurableSet
  have hB2_horiz : ∀ x : ℝ, (A x)ᶜ ⊆ {y : ℝ | (x, y) ∈ B2} := by
    intro x y hy
    obtain ⟨q, hyq, hqsub⟩ := e501_exists_rat_Ioo (hclosed x).isOpen_compl hy
    refine Set.mem_iUnion.mpr ⟨q, subset_closure ?_, hyq⟩
    exact Set.disjoint_left.mpr fun t ht => hqsub ht
  let S3 : (ℚ × ℚ) × (ℚ × ℚ) → Set ℝ := fun p =>
    {x : ℝ | Disjoint (e501_I p.1) (A x) ∧ Disjoint (e501_I p.2) (A x)}
  let B3 : Set (ℝ × (ℝ × ℝ)) :=
    ⋃ p : (ℚ × ℚ) × (ℚ × ℚ), closure (S3 p) ×ˢ (e501_I p.1 ×ˢ e501_I p.2)
  have hB3_meas : MeasurableSet B3 :=
    MeasurableSet.iUnion fun _ =>
      isClosed_closure.measurableSet.prod (isOpen_Ioo.measurableSet.prod isOpen_Ioo.measurableSet)
  have hB3_horiz : ∀ x : ℝ, (A x)ᶜ ×ˢ (A x)ᶜ ⊆ {yz : ℝ × ℝ | (x, yz) ∈ B3} := by
    rintro x ⟨y, z⟩ ⟨hy, hz⟩
    obtain ⟨q₁, hyq, hq1⟩ := e501_exists_rat_Ioo (hclosed x).isOpen_compl hy
    obtain ⟨q₂, hzq, hq2⟩ := e501_exists_rat_Ioo (hclosed x).isOpen_compl hz
    refine Set.mem_iUnion.mpr ⟨(q₁, q₂), subset_closure ?_, hyq, hzq⟩
    exact ⟨Set.disjoint_left.mpr fun t ht => hq1 ht, Set.disjoint_left.mpr fun t ht => hq2 ht⟩
  let μ : Measure ℝ := volume
  let μ2 : Measure (ℝ × ℝ) := μ.prod μ
  let μ3 : Measure (ℝ × (ℝ × ℝ)) := μ.prod μ2
  let B3_slice : ℝ × ℝ → Set ℝ := fun yz => {x : ℝ | (x, yz) ∈ B3}
  let P : Set (ℝ × ℝ) := {yz : ℝ × ℝ | 2 < μ (B3_slice yz)}
  have hP_open : IsOpen P := by
    obtain ⟨inj, hinj⟩ := Countable.exists_injective_nat ((ℚ × ℚ) × (ℚ × ℚ))
    let p₀ : (ℚ × ℚ) × (ℚ × ℚ) := ((0, 0), (0, 0))
    let f : ℕ → (ℚ × ℚ) × (ℚ × ℚ) := fun m =>
      if h : ∃ p, inj p = m then Classical.choose h else p₀
    have hf : Function.Surjective f := fun p => by
      refine ⟨inj p, ?_⟩
      dsimp only [f]
      have hex : ∃ q, inj q = inj p := ⟨p, rfl⟩
      rw [dif_pos hex]
      exact hinj (Classical.choose_spec hex)
    rw [isOpen_iff_forall_mem_open]
    intro yz hyz
    let F : ℕ → Set ℝ := fun N =>
      ⋃ m ∈ Finset.range N, if yz ∈ e501_I (f m).1 ×ˢ e501_I (f m).2 then closure (S3 (f m)) else ∅
    have hF_mono : Monotone F := by
      intro N₁ N₂ hN x hx
      rcases Set.mem_iUnion₂.mp hx with ⟨m, hm, hxm⟩
      exact Set.mem_iUnion₂.mpr ⟨m, Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hm) hN),
        hxm⟩
    have hF_union : (⋃ N : ℕ, F N) = B3_slice yz := by
      ext x
      constructor
      · intro hx
        rcases Set.mem_iUnion.mp hx with ⟨N, hN⟩
        rcases Set.mem_iUnion₂.mp hN with ⟨m, _, hxm⟩
        by_cases hmem : yz ∈ e501_I (f m).1 ×ˢ e501_I (f m).2
        · rw [if_pos hmem] at hxm
          exact Set.mem_iUnion.mpr ⟨f m, hxm, hmem⟩
        · rw [if_neg hmem] at hxm
          exact False.elim hxm
      · intro hx
        rcases Set.mem_iUnion.mp hx with ⟨p, hxp, hyzp⟩
        obtain ⟨m, rfl⟩ := hf p
        refine Set.mem_iUnion.mpr ⟨m + 1, Set.mem_iUnion₂.mpr
          ⟨m, Finset.mem_range.mpr (Nat.lt_succ_self m), ?_⟩⟩
        rw [if_pos hyzp]
        exact hxp
    have hsup : (2 : ℝ≥0∞) < ⨆ N : ℕ, μ (F N) := by
      rw [← hF_mono.measure_iUnion, hF_union]
      exact hyz
    obtain ⟨N, hN⟩ := lt_iSup_iff.mp hsup
    let G : Set ℕ := {m : ℕ | m < N ∧ yz ∈ e501_I (f m).1 ×ˢ e501_I (f m).2}
    have hG_fin : G.Finite := (Set.finite_lt_nat N).subset fun _ hm => hm.1
    let W : Set (ℝ × ℝ) := ⋂ m ∈ G, e501_I (f m).1 ×ˢ e501_I (f m).2
    refine ⟨W, ?_, hG_fin.isOpen_biInter fun _ _ => isOpen_Ioo.prod isOpen_Ioo,
      Set.mem_biInter fun _ hm => hm.2⟩
    intro yz' hyz'
    have hsub : F N ⊆ B3_slice yz' := by
      intro x hx
      rcases Set.mem_iUnion₂.mp hx with ⟨m, hm, hxm⟩
      by_cases hmem : yz ∈ e501_I (f m).1 ×ˢ e501_I (f m).2
      · rw [if_pos hmem] at hxm
        have hmG : m ∈ G := ⟨Finset.mem_range.mp hm, hmem⟩
        exact Set.mem_iUnion.mpr ⟨f m, hxm, Set.mem_iInter₂.mp hyz' m hmG⟩
      · rw [if_neg hmem] at hxm
        exact False.elim hxm
    exact hN.trans_le (measure_mono hsub)
  have hP_no_indep : ∀ y z : ℝ, y ≠ z → y ∉ A z → z ∉ A y → (y, z) ∉ P := by
    intro y z hyz hyAz hzAy hmemP
    have hsub : B3_slice (y, z) ⊆ (A y ∪ A z) ∪ {y, z} := by
      intro x hx
      rcases Set.mem_iUnion.mp hx with ⟨p, hxp, hyp, hzp⟩
      refine e501_closure_subset_union_of_closed ((hclosed y).union (hclosed z))
        (Set.toFinite {y, z}) ?_ hxp
      rintro w ⟨hwS, hwne⟩
      have hwy : w ≠ y := fun h => hwne (Or.inl h)
      have hwz : w ≠ z := fun h => hwne (Or.inr h)
      have hyAw : y ∉ A w := Set.disjoint_left.mp hwS.1 hyp
      have hzAw : z ∉ A w := Set.disjoint_left.mp hwS.2 hzp
      by_contra hnot
      exact hnot_triple w y z hwy hwz hyz (fun h => hnot (Or.inl h)) hyAw
        (fun h => hnot (Or.inr h)) hzAw hyAz hzAy
    have hle : μ (B3_slice (y, z)) ≤ 2 := by
      have hpair0 : μ ({y, z} : Set ℝ) = 0 := (Set.toFinite {y, z}).measure_zero μ
      calc μ (B3_slice (y, z))
          ≤ μ ((A y ∪ A z) ∪ {y, z}) := measure_mono hsub
        _ ≤ μ (A y ∪ A z) + μ ({y, z} : Set ℝ) := measure_union_le _ _
        _ ≤ (μ (A y) + μ (A z)) + 0 := add_le_add (measure_union_le _ _) hpair0.le
        _ ≤ (1 + 1) + 0 := add_le_add (add_le_add (hvol y).le (hvol z).le) le_rfl
        _ = 2 := by norm_num
    exact not_lt_of_ge hle hmemP
  have hB2P_slice : ∀ z : ℝ, μ ((fun y => (y, z)) ⁻¹' (B2 ∩ P)) ≤ 1 := by
    intro z
    let Pz : Set ℝ := (fun y => (y, z)) ⁻¹' P
    have hPz_open : IsOpen Pz := hP_open.preimage (continuous_id.prodMk continuous_const)
    have hsub : (fun y => (y, z)) ⁻¹' (B2 ∩ P) ⊆ A z ∪ {z} := by
      rintro y ⟨hyB2, hyP⟩
      rcases Set.mem_iUnion.mp hyB2 with ⟨q, hyq, hzq⟩
      have hcl : closure (S2 q) ⊆ (A z ∪ Pzᶜ) ∪ {z} := by
        refine e501_closure_subset_union_of_closed
          ((hclosed z).union hPz_open.isClosed_compl) (Set.finite_singleton z) ?_
        rintro w ⟨hwS, hwne⟩
        have hwz : w ≠ z := fun h => hwne h
        have hzAw : z ∉ A w := Set.disjoint_left.mp hwS hzq
        by_cases hwAz : w ∈ A z
        · exact Or.inl hwAz
        · exact Or.inr (hP_no_indep w z hwz hwAz hzAw)
      rcases hcl hyq with (hAz | hnPz) | hz_eq
      · exact Or.inl hAz
      · exact absurd hyP hnPz
      · exact Or.inr hz_eq
    calc μ ((fun y => (y, z)) ⁻¹' (B2 ∩ P))
        ≤ μ (A z ∪ {z}) := measure_mono hsub
      _ ≤ μ (A z) + μ ({z} : Set ℝ) := measure_union_le _ _
      _ ≤ 1 + 0 := add_le_add (hvol z).le (measure_singleton z).le
      _ = 1 := add_zero 1
  let J : Set ℝ := Set.Icc 0 10
  have hJ_meas : MeasurableSet J := isClosed_Icc.measurableSet
  have hJ_vol : μ J = 10 := by
    dsimp only [μ, J]
    rw [Real.volume_Icc, sub_zero, ENNReal.ofReal_ofNat]
  have hJsdiff : ∀ x : ℝ, 9 ≤ μ (J \ A x) := fun x => by
    calc (9 : ℝ≥0∞) = 10 - 1 := by
          rw [show (10 : ℝ≥0∞) = 9 + 1 by norm_num, ENNReal.add_sub_cancel_right ENNReal.one_ne_top]
      _ ≤ μ J - μ (A x) := by rw [hJ_vol]; exact tsub_le_tsub_left (hvol x).le _
      _ ≤ μ (J \ A x) := le_measure_sdiff
  have hJ2_meas : MeasurableSet (J ×ˢ J) := hJ_meas.prod hJ_meas
  have hJ3_meas : MeasurableSet (J ×ˢ (J ×ˢ J)) := hJ_meas.prod hJ2_meas
  have hJ2_vol : μ2 (J ×ˢ J) = 100 := by
    dsimp only [μ2]; rw [Measure.prod_prod, hJ_vol]; norm_num
  have hB3_lb : 810 ≤ μ3 (B3 ∩ (J ×ˢ (J ×ˢ J))) := by
    rw [show μ3 = μ.prod μ2 from rfl, Measure.prod_apply (hB3_meas.inter hJ3_meas)]
    calc (810 : ℝ≥0∞) = 81 * μ J := by rw [hJ_vol]; norm_num
      _ = ∫⁻ x, J.indicator (fun _ => (81 : ℝ≥0∞)) x ∂μ := by
          rw [lintegral_indicator hJ_meas, setLIntegral_const]
      _ ≤ ∫⁻ x, μ2 (Prod.mk x ⁻¹' (B3 ∩ (J ×ˢ (J ×ˢ J)))) ∂μ := by
          refine lintegral_mono fun x => ?_
          by_cases hx : x ∈ J
          · rw [Set.indicator_of_mem hx]
            have hsub : (J \ A x) ×ˢ (J \ A x) ⊆ Prod.mk x ⁻¹' (B3 ∩ (J ×ˢ (J ×ˢ J))) := by
              rintro ⟨y, z⟩ ⟨⟨hyJ, hyA⟩, ⟨hzJ, hzA⟩⟩
              exact ⟨hB3_horiz x ⟨hyA, hzA⟩, hx, hyJ, hzJ⟩
            calc (81 : ℝ≥0∞) = 9 * 9 := by norm_num
              _ ≤ μ (J \ A x) * μ (J \ A x) := mul_le_mul' (hJsdiff x) (hJsdiff x)
              _ = μ2 ((J \ A x) ×ˢ (J \ A x)) := (Measure.prod_prod _ _).symm
              _ ≤ μ2 (Prod.mk x ⁻¹' (B3 ∩ (J ×ˢ (J ×ˢ J)))) := measure_mono hsub
          · rw [Set.indicator_of_notMem hx]; exact zero_le
  let P' : Set (ℝ × ℝ) := (J ×ˢ J) ∩ P
  let Q' : Set (ℝ × ℝ) := (J ×ˢ J) \ P
  have hP'_meas : MeasurableSet P' := hJ2_meas.inter hP_open.measurableSet
  have hQ'_meas : MeasurableSet Q' := hJ2_meas.inter hP_open.measurableSet.compl
  have hPQ : μ2 P' + μ2 Q' = 100 := by
    have hdisj : Disjoint P' Q' := Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1.2
    have hunion : P' ∪ Q' = J ×ˢ J := by
      ext yz; simp only [P', Q', Set.mem_union, Set.mem_inter_iff, Set.mem_diff]; tauto
    rw [← measure_union hdisj hQ'_meas, hunion, hJ2_vol]
  have hB3_ub : μ3 (B3 ∩ (J ×ˢ (J ×ˢ J))) ≤ 10 * μ2 P' + 2 * μ2 Q' := by
    rw [show μ3 = μ.prod μ2 from rfl, Measure.prod_apply_symm (hB3_meas.inter hJ3_meas)]
    calc ∫⁻ yz, μ ((fun x => (x, yz)) ⁻¹' (B3 ∩ (J ×ˢ (J ×ˢ J)))) ∂μ2
        ≤ ∫⁻ yz, (P'.indicator (fun _ => (10 : ℝ≥0∞)) yz +
            Q'.indicator (fun _ => (2 : ℝ≥0∞)) yz) ∂μ2 := by
          refine lintegral_mono fun yz => ?_
          by_cases hJ : yz ∈ J ×ˢ J
          · by_cases hP : yz ∈ P
            · have hp' : yz ∈ P' := ⟨hJ, hP⟩
              have hq' : yz ∉ Q' := fun h => h.2 hP
              rw [Set.indicator_of_mem hp', Set.indicator_of_notMem hq', add_zero, ← hJ_vol]
              exact measure_mono fun x hx => hx.2.1
            · have hp' : yz ∉ P' := fun h => hP h.2
              have hq' : yz ∈ Q' := ⟨hJ, hP⟩
              rw [Set.indicator_of_notMem hp', Set.indicator_of_mem hq', zero_add]
              have hle2 : μ (B3_slice yz) ≤ 2 := not_lt.mp hP
              exact (measure_mono fun x hx => hx.1).trans hle2
          · have hp' : yz ∉ P' := fun h => hJ h.1
            have hq' : yz ∉ Q' := fun h => hJ h.1
            rw [Set.indicator_of_notMem hp', Set.indicator_of_notMem hq', add_zero]
            have hemp : (fun x => (x, yz)) ⁻¹' (B3 ∩ (J ×ˢ (J ×ˢ J))) = ∅ := by
              ext x; simp [hJ]
            rw [hemp, measure_empty]
      _ = 10 * μ2 P' + 2 * μ2 Q' := by
          rw [lintegral_add_left (measurable_const.indicator hP'_meas),
            lintegral_indicator hP'_meas, lintegral_indicator hQ'_meas,
            setLIntegral_const, setLIntegral_const]
  have h200 : (810 : ℝ≥0∞) ≤ 200 + 8 * μ2 P' := by
    calc (810 : ℝ≥0∞) ≤ 10 * μ2 P' + 2 * μ2 Q' := hB3_lb.trans hB3_ub
      _ = 2 * (μ2 P' + μ2 Q') + 8 * μ2 P' := by ring
      _ = 200 + 8 * μ2 P' := by rw [hPQ]; norm_num
  have h610 : (610 : ℝ≥0∞) ≤ 8 * μ2 P' := by
    by_contra hlt
    push Not at hlt
    have hstrict : (200 : ℝ≥0∞) + 8 * μ2 P' < 200 + 610 :=
      ENNReal.add_lt_add_left (by simp) hlt
    have h810 : (200 : ℝ≥0∞) + 610 = 810 := by norm_num
    rw [h810] at hstrict
    exact (lt_of_le_of_lt h200 hstrict).false
  let E : Set (ℝ × ℝ) := B2 ∩ (J ×ˢ J)
  have hE_meas : MeasurableSet E := hB2_meas.inter hJ2_meas
  have hE_lb : (90 : ℝ≥0∞) ≤ μ2 E := by
    rw [show μ2 = μ.prod μ from rfl, Measure.prod_apply hE_meas]
    calc (90 : ℝ≥0∞) = 9 * μ J := by rw [hJ_vol]; norm_num
      _ = ∫⁻ x, J.indicator (fun _ => (9 : ℝ≥0∞)) x ∂μ := by
          rw [lintegral_indicator hJ_meas, setLIntegral_const]
      _ ≤ ∫⁻ x, μ (Prod.mk x ⁻¹' E) ∂μ := by
          refine lintegral_mono fun x => ?_
          by_cases hx : x ∈ J
          · rw [Set.indicator_of_mem hx]
            exact (hJsdiff x).trans (measure_mono fun y ⟨hyJ, hyA⟩ => ⟨hB2_horiz x hyA, hx, hyJ⟩)
          · rw [Set.indicator_of_notMem hx]; exact zero_le
  have hEP_ub : μ2 (E ∩ P') ≤ 10 := by
    rw [show μ2 = μ.prod μ from rfl, Measure.prod_apply_symm (hE_meas.inter hP'_meas)]
    calc ∫⁻ z, μ ((fun y => (y, z)) ⁻¹' (E ∩ P')) ∂μ
        ≤ ∫⁻ z, J.indicator (fun _ => (1 : ℝ≥0∞)) z ∂μ := by
          refine lintegral_mono fun z => ?_
          by_cases hz : z ∈ J
          · rw [Set.indicator_of_mem hz]
            have hsub : (fun y => (y, z)) ⁻¹' (E ∩ P') ⊆ (fun y => (y, z)) ⁻¹' (B2 ∩ P) :=
              fun _ hy => ⟨hy.1.1, hy.2.2⟩
            exact (measure_mono hsub).trans (hB2P_slice z)
          · rw [Set.indicator_of_notMem hz]
            have hemp : (fun y => (y, z)) ⁻¹' (E ∩ P') = ∅ := by
              ext y; simp [E, hz]
            rw [hemp, measure_empty]
      _ = 10 := by rw [lintegral_indicator hJ_meas, setLIntegral_const, hJ_vol, one_mul]
  have hE_split : μ2 E = μ2 (E ∩ P') + μ2 (E \ P') := by
    have hdisj : Disjoint (E ∩ P') (E \ P') := Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1.2
    have hEsd_meas : MeasurableSet (E \ P') := hE_meas.inter hP'_meas.compl
    rw [← measure_union hdisj hEsd_meas]
    congr 1; ext yz; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_diff]; tauto
  have hEsdiff : μ2 (E \ P') ≤ μ2 Q' :=
    measure_mono fun _ ⟨⟨_, hJ⟩, hnP'⟩ => ⟨hJ, fun hP => hnP' ⟨hJ, hP⟩⟩
  have hsum_ub : μ2 E + μ2 P' ≤ 110 := by
    calc μ2 E + μ2 P' = μ2 (E ∩ P') + (μ2 P' + μ2 (E \ P')) := by rw [hE_split]; ring
      _ ≤ 10 + (μ2 P' + μ2 Q') := add_le_add hEP_ub (add_le_add le_rfl hEsdiff)
      _ = 110 := by rw [hPQ]; norm_num
  have hcontra : (1330 : ℝ≥0∞) ≤ 880 :=
    calc (1330 : ℝ≥0∞) = 8 * 90 + 610 := by norm_num
      _ ≤ 8 * μ2 E + 8 * μ2 P' := add_le_add (mul_le_mul' le_rfl hE_lb) h610
      _ = 8 * (μ2 E + μ2 P') := by ring
      _ ≤ 8 * 110 := mul_le_mul' le_rfl hsum_ub
      _ = 880 := by norm_num
  norm_num at hcontra

theorem erdos_501.variants.gladysz_size2 :
    ∀ (A : ℝ → Set ℝ),
      (∀ x, IsClosed (A x)) →
      (∀ x, volume (A x) < 1) →
      ∃ X : Set ℝ, 2 ≤ X.ncard ∧ X.Pairwise (fun x y => x ∉ A y) := by
  intro A hclosed hvol
  obtain ⟨X, hcard, hpair⟩ := e501_closed_size3 A hclosed hvol
  exact ⟨X, by omega, hpair⟩

end OpenProofs.Erdos501
