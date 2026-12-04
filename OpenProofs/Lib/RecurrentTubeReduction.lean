import OpenProofs.Lib.RecurrentTubeAssignment
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Order.Interval.Set.IsoIoo

/-! The gate lemma, slit-plane coordinates and the reduction from a recurrent tube to a counterexample. -/

namespace OpenProofs.Lib.RecurrentTube

open Set

/-! ## The gate lemma of Peter Lim -/

theorem gate_lemma {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (g : X → Y) (E : Set X)
    (hc : ContinuousOn g Eᶜ) (hE : ∀ S ⊆ E, IsConnected S → IsConnected (g '' S))
    (hg : ∀ x ∈ E, ∀ O, IsOpen O → g x ∈ O → ∀ z ∉ E,
            ∃ N, IsOpen N ∧ E ⊆ N ∧ z ∉ N ∧ g '' frontier N ⊆ O) :
    ∀ S, IsConnected S → IsConnected (g '' S) := by
  intro S hS
  by_cases h1 : S ⊆ E
  · exact hE S h1 hS
  by_cases h2 : Disjoint S E
  · exact hS.image g (hc.mono fun s hs hsE => (Set.disjoint_left.mp h2 hs hsE))
  refine ⟨hS.nonempty.image g, ?_⟩
  have key : ∀ u v : Set Y, IsOpen u → IsOpen v → g '' S ⊆ u ∪ v →
      (∃ x ∈ S, x ∈ E ∧ g x ∈ u) → (∃ z ∈ S, z ∉ E ∧ g z ∈ v) → (g '' S ∩ (u ∩ v)).Nonempty := by
    intro u v hu hv huv ⟨x, hxS, hxE, hxu⟩ ⟨z, hzS, hzE, hzv⟩
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    have hdisj : ∀ s ∈ S, g s ∈ u → g s ∈ v → False := fun s hs h1 h2 =>
      (Set.eq_empty_iff_forall_notMem.mp hne (g s)) ⟨mem_image_of_mem g hs, h1, h2⟩
    obtain ⟨N, hN, hEN, hzN, hfr⟩ := hg x hxE u hu hxu z hzE
    obtain ⟨Wu, hWu, hWu'⟩ := (continuousOn_iff'.mp hc) u hu
    obtain ⟨Wv, hWv, hWv'⟩ := (continuousOn_iff'.mp hc) v hv
    have memWu : ∀ s, s ∉ E → (s ∈ Wu ↔ g s ∈ u) := fun s hs => by
      have := Set.ext_iff.mp hWu' s
      simp only [mem_inter_iff, mem_preimage, mem_compl_iff, hs, not_false_eq_true, and_true] at this
      exact this.symm
    have memWv : ∀ s, s ∉ E → (s ∈ Wv ↔ g s ∈ v) := fun s hs => by
      have := Set.ext_iff.mp hWv' s
      simp only [mem_inter_iff, mem_preimage, mem_compl_iff, hs, not_false_eq_true, and_true] at this
      exact this.symm
    have hfrN : ∀ s ∈ frontier N, g s ∈ u := fun s hs => hfr (mem_image_of_mem g hs)
    have hpre := hS.isPreconnected (Wv \ closure N) (N ∪ Wu) (hWv.sdiff isClosed_closure) (hN.union hWu)
      (by
        intro s hs
        by_cases hsN : s ∈ N
        · exact Or.inr (Or.inl hsN)
        have hsE : s ∉ E := fun h => hsN (hEN h)
        rcases huv (mem_image_of_mem g hs) with h | h
        · exact Or.inr (Or.inr ((memWu s hsE).mpr h))
        · by_cases hsu : g s ∈ u
          · exact Or.inr (Or.inr ((memWu s hsE).mpr hsu))
          · refine Or.inl ⟨(memWv s hsE).mpr h, fun hcl => ?_⟩
            rw [closure_eq_self_union_frontier] at hcl
            rcases hcl with h' | h'
            · exact hsN h'
            · exact hsu (hfrN s h'))
      ⟨z, hzS, (memWv z hzE).mpr hzv, fun hcl => by
        rw [closure_eq_self_union_frontier] at hcl
        rcases hcl with h' | h'
        · exact hzN h'
        · exact hdisj z hzS (hfrN z h') hzv⟩
      ⟨x, hxS, Or.inl (hEN hxE)⟩
    obtain ⟨s, hsS, ⟨hsWv, hsN⟩, hs2⟩ := hpre
    have hsN' : s ∉ N := fun h => hsN (subset_closure h)
    have hsE : s ∉ E := fun h => hsN' (hEN h)
    rcases hs2 with h | h
    · exact hsN' h
    · exact hdisj s hsS ((memWu s hsE).mp h) ((memWv s hsE).mp hsWv)
  rintro u v hu hv huv ⟨_, ⟨s1, hs1, rfl⟩, hy1⟩ ⟨_, ⟨s2, hs2, rfl⟩, hy2⟩
  obtain ⟨x0, hx0S, hx0E⟩ : ∃ x, x ∈ S ∧ x ∈ E := by
    by_contra h
    exact h2 (Set.disjoint_left.mpr fun s hs hsE => h ⟨s, hs, hsE⟩)
  obtain ⟨z0, hz0S, hz0E⟩ : ∃ z, z ∈ S ∧ z ∉ E := by
    by_contra h
    exact h1 fun s hs => by_contra fun hsE => h ⟨s, hs, hsE⟩
  rcases huv (mem_image_of_mem g hx0S) with hx0u | hx0v
  · by_cases hz : ∃ z ∈ S, z ∉ E ∧ g z ∈ v
    · exact key u v hu hv huv ⟨x0, hx0S, hx0E, hx0u⟩ hz
    · have hs2E : s2 ∈ E := by
        by_contra h; exact hz ⟨s2, hs2, h, hy2⟩
      have hz0u : g z0 ∈ u := by
        rcases huv (mem_image_of_mem g hz0S) with h | h
        · exact h
        · exact absurd ⟨z0, hz0S, hz0E, h⟩ hz
      have := key v u hv hu (by rwa [Set.union_comm]) ⟨s2, hs2, hs2E, hy2⟩ ⟨z0, hz0S, hz0E, hz0u⟩
      rwa [Set.inter_comm v u] at this
  · by_cases hz : ∃ z ∈ S, z ∉ E ∧ g z ∈ u
    · have := key v u hv hu (by rwa [Set.union_comm]) ⟨x0, hx0S, hx0E, hx0v⟩ hz
      rwa [Set.inter_comm v u] at this
    · have hs1E : s1 ∈ E := by
        by_contra h; exact hz ⟨s1, hs1, h, hy1⟩
      have hz0v : g z0 ∈ v := by
        rcases huv (mem_image_of_mem g hz0S) with h | h
        · exact absurd ⟨z0, hz0S, hz0E, h⟩ hz
        · exact h
      exact key u v hu hv huv ⟨s1, hs1, hs1E, hy1⟩ ⟨z0, hz0S, hz0E, hz0v⟩

end OpenProofs.Lib.RecurrentTube

namespace OpenProofs.Lib.RecurrentTube

open Set
noncomputable section

/-! ## Square-root coordinates on the slit plane -/

abbrev Plane := ℝ × ℝ
abbrev Width := Ioo (-1 : ℝ) 1
abbrev Time := Ioi (0 : ℝ)

def ray : Set Plane := {z | 0 ≤ z.1 ∧ z.2 = 0}

/-- Imaginary coordinate of the square root chosen above the slit. -/
def tau (z : Plane) : ℝ := Real.sqrt ((Real.sqrt (z.1 ^ 2 + z.2 ^ 2) - z.1) / 2)

theorem continuous_tau : Continuous tau := by unfold tau; fun_prop

private theorem radius_ge (x y : ℝ) : x ≤ Real.sqrt (x ^ 2 + y ^ 2) := by
  have h := Real.sq_sqrt (show 0 ≤ x ^ 2 + y ^ 2 by positivity)
  nlinarith [Real.sqrt_nonneg (x ^ 2 + y ^ 2), sq_nonneg y]

theorem tau_sq (z : Plane) : tau z ^ 2 = (Real.sqrt (z.1 ^ 2 + z.2 ^ 2) - z.1) / 2 :=
  Real.sq_sqrt (by linarith [radius_ge z.1 z.2])

theorem tau_zero_iff (z : Plane) : tau z = 0 ↔ z ∈ ray := by
  constructor
  · intro hz
    have h := tau_sq z
    rw [hz] at h
    have hr : Real.sqrt (z.1 ^ 2 + z.2 ^ 2) = z.1 := by linarith
    have he := Real.sq_sqrt (show 0 ≤ z.1 ^ 2 + z.2 ^ 2 by positivity)
    rw [hr] at he
    exact ⟨hr ▸ Real.sqrt_nonneg _, by nlinarith⟩
  · rintro ⟨hx, hy⟩
    simp [tau, hy, Real.sqrt_sq hx]

theorem tau_pos {z : Plane} (hz : z ∉ ray) : 0 < tau z :=
  lt_of_le_of_ne (Real.sqrt_nonneg _) (fun he => hz ((tau_zero_iff z).mp he.symm))

def rootU (z : Plane) : ℝ := z.2 / (2 * tau z)

def square (u v : ℝ) : Plane := (u ^ 2 - v ^ 2, 2 * u * v)

theorem tau_square (u : ℝ) {v : ℝ} (hv : 0 < v) : tau (square u v) = v := by
  have h : (u ^ 2 - v ^ 2) ^ 2 + (2 * u * v) ^ 2 = (u ^ 2 + v ^ 2) ^ 2 := by ring
  simp only [tau, square, h, Real.sqrt_sq (by positivity : 0 ≤ u ^ 2 + v ^ 2)]
  convert Real.sqrt_sq hv.le using 2; ring

theorem rootU_square (u : ℝ) {v : ℝ} (hv : 0 < v) : rootU (square u v) = u := by
  rw [rootU, tau_square u hv]
  change 2 * u * v / (2 * v) = u
  field_simp

theorem square_root {z : Plane} (hz : z ∉ ray) : square (rootU z) (tau z) = z := by
  have hv := tau_pos hz
  have hs := tau_sq z
  have hr := Real.sq_sqrt (show 0 ≤ z.1 ^ 2 + z.2 ^ 2 by positivity)
  have hy : z.2 ^ 2 = (2 * tau z) ^ 2 * (z.1 + tau z ^ 2) := by
    have he : Real.sqrt (z.1 ^ 2 + z.2 ^ 2) = z.1 + 2 * tau z ^ 2 := by linarith
    rw [he] at hr
    nlinarith only [hr]
  apply Prod.ext
  · change (z.2 / (2 * tau z)) ^ 2 - tau z ^ 2 = z.1
    rw [div_pow, hy, mul_div_cancel_left₀ _ (by positivity)]
    ring
  · change 2 * (z.2 / (2 * tau z)) * tau z = z.2
    field_simp

def widthIso : ℝ ≃o Width := orderIsoIooNegOneOne ℝ

/-- Coordinates off the ray. Late times approach the ray. -/
def source : (rayᶜ : Set Plane) ≃ Width × Time where
  toFun z := (widthIso (rootU z), ⟨(tau z)⁻¹, inv_pos.mpr (tau_pos z.property)⟩)
  invFun p :=
    ⟨square ((widthIso).symm p.1) (p.2.val)⁻¹, fun h => by
      have he := (tau_zero_iff _).mpr h
      rw [tau_square _ (inv_pos.mpr p.2.property)] at he
      exact (inv_pos.mpr p.2.property).ne' he⟩
  left_inv z := by apply Subtype.ext; simpa using square_root z.property
  right_inv p := by
    apply Prod.ext
    · simp [rootU_square _ (inv_pos.mpr p.2.property)]
    · apply Subtype.ext
      simp [tau_square _ (inv_pos.mpr p.2.property)]

theorem continuous_source : Continuous source := by
  have ht : Continuous (fun z : (rayᶜ : Set Plane) => tau z.val) :=
    continuous_tau.comp continuous_subtype_val
  have hu : Continuous (fun z : (rayᶜ : Set Plane) => rootU z.val) :=
    (continuous_snd.comp continuous_subtype_val).div (continuous_const.mul ht)
      (fun z => mul_ne_zero (by norm_num) (tau_pos z.property).ne')
  exact ((widthIso).continuous.comp hu).prodMk
    ((ht.inv₀ (fun z => (tau_pos z.property).ne')).subtype_mk _)

theorem source_gate {z : Plane} (hz : z ∉ ray) {t : ℝ} (ht : (tau z)⁻¹ < t) :
    ∃ N : Set Plane, IsOpen N ∧ ray ⊆ N ∧ z ∉ N ∧
      ∀ w ∈ frontier N, ∃ hw : w ∉ ray, ((source ⟨w, hw⟩).2 : ℝ) = t := by
  have hv := tau_pos hz
  have hp : 0 < t := (inv_pos.mpr hv).trans ht
  refine ⟨{w | tau w < t⁻¹}, isOpen_lt continuous_tau continuous_const, ?_, ?_, ?_⟩
  · intro w hw
    change tau w < t⁻¹
    rw [(tau_zero_iff w).mpr hw]
    exact inv_pos.mpr hp
  · intro h
    have he : t⁻¹⁻¹ ≤ (tau z)⁻¹ := inv_anti₀ hv (le_of_lt h)
    exact ht.not_ge (by simpa using he)
  · intro w hw
    have he : tau w = t⁻¹ := frontier_lt_subset_eq continuous_tau continuous_const hw
    have hw' : w ∉ ray := fun h => (inv_pos.mpr hp).ne' (he.symm.trans ((tau_zero_iff w).mpr h))
    exact ⟨hw', show (tau w)⁻¹ = t by rw [he, inv_inv]⟩

end
end OpenProofs.Lib.RecurrentTube

open Set Cardinal
open scoped Cardinal

namespace OpenProofs.Lib.RecurrentTube

/-! ## From the tube and its wall to a planar bijection -/

/-- A strip that returns in arbitrarily thin sections to each point of its complement. -/
structure TubeData where
  tube : Width × Time → Plane
  cont : Continuous tube
  inj : Function.Injective tube
  returns : ∀ p ∉ range tube, ∀ ε > 0, ∀ T : ℝ,
    ∃ t : Time, T < t.val ∧ ∀ a : Width, dist (tube (a,t)) p < ε
  wall : ℝ → ((range tube)ᶜ : Set Plane)
  wallCont : ContinuousOn wall (Ici 1)
  wallInj : InjOn wall (Ici 1)
  wallEdge : ∀ (t : Time), 1 ≤ t.val →
    (wall t.val).val ∈ closure (range (fun a : Width => tube (a,t)))

private theorem assign_wall (d : TubeData) :
    ∃ b : RayLine ≃ ((range d.tube)ᶜ : Set Plane), (∀ S, IsConnected S → IsConnected (b '' S)) ∧
      ∃ C, IsConnected C ∧ ¬ IsConnected (b.symm '' C) := by
  let X := (range d.tube)ᶜ
  have cap : #X ≤ 𝔠 := (mk_set_le _).trans (by simp [Plane, mk_prod, mk_real, continuum_mul_self])
  have : Nonempty X := ⟨d.wall 1⟩
  have late (p : X) (ε : ℝ) (hε : 0 < ε) (T : ℝ) :
      ∃ t > T, dist (d.wall t) p < ε := by
    obtain ⟨t, ht, hnear⟩ := d.returns p.val p.property (ε/2) (half_pos hε) (max 1 T)
    have he := d.wallEdge t ((le_max_left _ _).trans ht.le)
    have hs : range (fun a : Width => d.tube (a,t)) ⊆ Metric.closedBall p.val (ε/2) := by
      rintro _ ⟨a, rfl⟩
      exact (hnear a).le
    have hle : dist (d.wall t).val p.val ≤ ε/2 := closure_minimal hs Metric.isClosed_closedBall he
    exact ⟨t.val, (le_max_right _ _).trans_lt ht, hle.trans_lt (half_lt_self hε)⟩
  obtain ⟨A,hc,hs,hsep,hits⟩ := recurrent_arcs d.wall d.wallCont d.wallInj late
  obtain ⟨D,hD,sep⟩ := recurrent_tracks (ι := Option Colour) cap hc hs hsep hits
  exact track_assignment cap D hD sep

private def axis (x : RayLine) : Plane := (x.val,0)

private noncomputable def project (z : Plane) : RayLine := ⟨max z.1 0, le_max_right z.1 0⟩

private theorem project_cont : Continuous project :=
  ((continuous_fst : Continuous (Prod.fst : Plane → ℝ)).max (continuous_const (y := (0 : ℝ)))).subtype_mk _

private theorem project_axis (x : RayLine) : project (axis x) = x :=
  Subtype.ext (max_eq_left x.property)

private theorem axis_project {z : Plane} (h : z ∈ ray) : axis (project z) = z :=
  Prod.ext (max_eq_left h.1) h.2.symm

private noncomputable def rayEquiv : ray ≃ RayLine where
  toFun z := project z
  invFun x := ⟨axis x,x.property,rfl⟩
  left_inv z := Subtype.ext (axis_project z.property)
  right_inv := project_axis

theorem planar_counterexample (d : TubeData) :
    ∃ F : Plane ≃ Plane, (∀ S, IsConnected S → IsConnected (F '' S)) ∧
      ∃ C, IsConnected C ∧ ¬ IsConnected (F.symm '' C) := by
  classical
  obtain ⟨b, hb, C, hc, hbad⟩ := assign_wall d
  let into : Width × Time ≃ range d.tube := Equiv.ofInjective d.tube d.inj
  let F := (Equiv.Set.sumCompl ray).symm.trans
    (((rayEquiv.trans b).sumCongr (source.trans into)).trans
      ((Equiv.sumComm _ _).trans (Equiv.Set.sumCompl (range d.tube))))
  have onRay (z : Plane) (h : z ∈ ray) : F z = (b (project z)).val := by
    simp [F, Equiv.Set.sumCompl_symm_apply_of_mem h,rayEquiv]
  have offRay (z : Plane) (h : z ∉ ray) : F z = d.tube (source ⟨z,h⟩) := by
    simp [F, Equiv.Set.sumCompl_symm_apply_of_notMem h,into]
  have onAxis (x : RayLine) : F (axis x) = (b x).val := by
    rw [onRay (axis x) ⟨x.property,rfl⟩, project_axis]
  refine ⟨F, gate_lemma F ray ?_ ?_ ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (d.cont.comp continuous_source).congr (fun z => (offRay z.val z.property).symm)
  · intro S hs hS
    have he : F '' S = Subtype.val '' (b '' (project '' S)) := by
      ext y
      constructor
      · rintro ⟨z,hz,rfl⟩
        exact ⟨_,⟨_,⟨z,hz,rfl⟩,rfl⟩,(onRay z (hs hz)).symm⟩
      · rintro ⟨_,⟨_,⟨z,hz,rfl⟩,rfl⟩,rfl⟩
        exact ⟨z,hz,onRay z (hs hz)⟩
    rw [he]
    exact (hb _ (hS.image _ project_cont.continuousOn)).image _ continuous_subtype_val.continuousOn
  · intro x hx O hO hxO z hz
    obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hO _ hxO
    have hp : F x ∉ range d.tube := onRay x hx ▸ (b (project x)).property
    obtain ⟨t,ht,hsec⟩ := d.returns (F x) hp ε hε (tau z)⁻¹
    obtain ⟨N,hN,hr,hzN,hfr⟩ := source_gate hz ht
    refine ⟨N,hN,hr,hzN,?_⟩
    rintro _ ⟨w,hw,rfl⟩
    obtain ⟨hw', he⟩ := hfr w hw
    rw [offRay w hw']
    apply hball
    let p := source ⟨w,hw'⟩
    have ht' : p.2 = t := Subtype.ext he
    change dist (d.tube p) (F x) < ε
    simpa only [← ht'] using hsec p.1
  · refine ⟨Subtype.val '' C, hc.image _ continuous_subtype_val.continuousOn, fun h => hbad ?_⟩
    have he : project '' (F.symm '' (Subtype.val '' C)) = b.symm '' C := by
      ext z
      have hh (p : ((range d.tube)ᶜ : Set Plane)) : project (F.symm p.val) = b.symm p := by
        have ha : F (axis (b.symm p)) = p.val := by rw [onAxis, b.apply_symm_apply]
        rw [F.symm_apply_eq.mpr ha.symm, project_axis]
      constructor
      · rintro ⟨_,⟨_,⟨p,hp,rfl⟩,rfl⟩,rfl⟩
        exact ⟨p,hp,(hh p).symm⟩
      · rintro ⟨p,hp,rfl⟩
        exact ⟨_,⟨_,⟨p,hp,rfl⟩,rfl⟩,hh p⟩
    rw [← he]
    exact h.image _ project_cont.continuousOn

end OpenProofs.Lib.RecurrentTube
