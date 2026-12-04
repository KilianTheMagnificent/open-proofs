import OpenProofs.Lib.RecurrentTubeGeometry
import OpenProofs.Lib.RecurrentTubeReduction

/-! Recurrence on both sides of the axis and the construction in whole-plane coordinates. -/

namespace OpenProofs.Lib.RecurrentTube
open Set

/-! ## Approaching block boundaries from below -/

private def climb (j : ℕ) : ℤ := Nat.rec 0 (fun _ z => 3*z+1) j

private theorem climb_succ (j : ℕ) : climb (j+1) = 3*climb j+1 := rfl

private theorem climb_ge (j : ℕ) : (j:ℤ) ≤ climb j := by
  induction j with
  | zero => decide
  | succ j ih => rw [climb_succ,Nat.cast_succ]; omega

private theorem climb_height (j : ℕ) (a : ℝ) : height (climb j) a = 3+(a-3)*(1/4)^j := by
  induction j with
  | zero => simp [climb,height_zero]
  | succ j ih => rw [climb_succ,height_plus,ih,pow_succ]; ring

private def descend (k : ℕ) (n : ℤ) : ℤ := Nat.rec n (fun _ z => 3*z-1) k

private theorem descend_succ (k : ℕ) (n : ℤ) : descend (k+1) n = 3*descend k n-1 := rfl

private theorem descend_ge (k : ℕ) {n : ℤ} (hn : 1 ≤ n) : n ≤ descend k n := by
  induction k with
  | zero => rfl
  | succ k ih => rw [descend_succ]; omega

private theorem descend_height (k : ℕ) (n : ℤ) (a : ℝ) :
    height (descend k n) a = scale k (height n a) := by
  induction k with
  | zero => rw [scale_zero]; rfl
  | succ k ih => rw [descend_succ,height_minus,ih,scale_succ]

theorem boundary_windows (k N : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ n : ℤ, N ≤ n.natAbs ∧ ∀ a ∈ fullWidth, height n a ∈ block k ∧
        mid k < height n a ∧ |height n a - top k| < δ := by
  have he : 0 < min δ 1 / 4 := by positivity
  obtain ⟨m,hm⟩ := exists_pow_lt_of_lt_one he (by norm_num : (1:ℝ)/4 < 1)
  let j := max m N + 1
  have hj : 1 ≤ climb j := by have := climb_ge j; dsimp [j] at *; omega
  let n := descend k (climb j)
  have hn : N ≤ n.natAbs := by
    have := descend_ge k hj
    have := climb_ge j
    dsimp [n,j] at *
    omega
  refine ⟨n, hn, fun a ha => ?_⟩
  have hpow : (1/4:ℝ)^j < min δ 1 / 4 :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (show m ≤ j by dsimp [j]; omega)).trans_lt hm
  have hs : 0 < (1/4:ℝ)^j := by positivity
  have hsmall : (3-a)*(1/4)^j < min δ 1 := by
    nlinarith [mul_le_mul_of_nonneg_right (show 3-a ≤ 4 by linarith [ha.1]) hs.le]
  have hpos : 0 < (3-a)*(1/4)^j := mul_pos (by linarith [ha.2]) hs
  let v := 3+(a-3)*(1/4)^j
  have hvl : 3/2 < v := by dsimp [v]; linarith [min_le_right δ 1]
  have hvu : v < 3 := by dsimp [v]; linarith
  have hvδ : 3-v < δ := by dsimp [v]; linarith [min_le_left δ 1]
  change height (descend k (climb j)) a ∈ _ ∧ _ < height (descend k (climb j)) a ∧ _
  rw [descend_height,climb_height]
  change scale k v ∈ block k ∧ mid k < scale k v ∧ |scale k v - top k| < δ
  refine ⟨⟨?_,scale_strict k hvu⟩,scale_strict k hvl,?_⟩
  · rw [top_bottom]; exact scale_strict k (by linarith)
  · unfold top
    rw [abs_of_neg (sub_neg.mpr (scale_strict k hvu))]
    have hq := pow_le_one₀ (n := k) (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num : (1:ℝ)/4 ≤ 1)
    unfold scale
    nlinarith [mul_le_mul_of_nonneg_left hq (sub_nonneg.mpr hvu.le)]

end OpenProofs.Lib.RecurrentTube

namespace OpenProofs.Lib.RecurrentTube
open Set
noncomputable section

/-! ## Recurrence on the left and on the crossing axis -/

theorem snake_left (i : ℕ) {a : ℝ} (ha : a ∈ fullWidth) {s : ℝ} (hs : s ∈ unitTime) :
    snake a ((2*i+2 : ℕ) + orient (leftUp i) s) =
      mirror (walk |leftHeight i a| (-|leftHeight i a|) |leftHeight i a| s) := by
  rw [snake_stage _ _ (orient_mem _ hs), stage_left, left_canonical i ha]

theorem left_returns {p : ℝ × ℝ} (hp : p ∈ Box) (hx : p.1 ≤ 0) (outside : Outside p) :
    RecurrentAt p := by
  let g := max (-p.1) |p.2|
  have hgx : -p.1 ≤ g := le_max_left _ _
  have hgy : |p.2| ≤ g := le_max_right _ _
  have hg : 1 ≤ g := by
    by_contra! h
    have ha : p.2 ∈ Ioo (-1:ℝ) 1 := abs_lt.mp (hgy.trans_lt h)
    have ht : 0 < p.1+1 := by linarith
    have he := snake_stage 0 p.2 (s := p.1+1) ⟨ht.le,by linarith⟩
    apply outside p.2 ha (p.1+1) ht
    simpa [stage_cap] using he
  have hgl : g < 3 := max_lt (by linarith [hp.1.1]) (abs_lt.mpr hp.2)
  have hsh : OnShell g (-g) g (mirror p) := by
    obtain ⟨hy1,hy2⟩ := abs_le.mp hgy
    refine ⟨by change 0 ≤ -p.1; linarith,hgx,hy1,hy2,?_⟩
    rcases le_total |p.2| (-p.1) with h | h
    · exact Or.inl (max_eq_left h).symm
    · have he : g = |p.2| := max_eq_right h
      by_cases hy : 0 ≤ p.2
      · exact Or.inr (Or.inr (he.trans (abs_of_nonneg hy)).symm)
      · right; left
        change p.2 = -g
        rw [he,abs_of_neg (lt_of_not_ge hy),neg_neg]
  have hg0 : 0 < g := zero_lt_one.trans_le hg
  obtain ⟨s,hs,hwalk⟩ := shell_walk hg0 (by linarith : -g<g) hsh
  have hpwalk : mirror (walk g (-g) g s) = p := by rw [hwalk,mirror_mirror]
  have hmiss (n : ℤ) : g ∉ window n := by
    intro hwin
    rw [←window_image] at hwin
    obtain ⟨u,hu,heu⟩ := hwin
    have hn : n ≠ 0 := by rintro rfl; rw [height_zero] at heu; linarith [hu.2]
    obtain ⟨i,_,hf | hf⟩ := left_window_index hn
    · have ha := reflect_open true hu
      change -u ∈ Ioo (-1:ℝ) 1 at ha
      have he : |leftHeight i (-u)| = g := by rw [hf,neg_neg,heu,abs_of_pos hg0]
      let t : ℝ := (2*i+2 : ℕ) + orient (leftUp i) s
      apply outside (-u) ha t (by dsimp [t]; have := (orient_mem (leftUp i) hs).1; push_cast; positivity)
      rw [show snake (-u) t = _ from snake_left i ⟨ha.1.le,ha.2.le⟩ hs, he, hpwalk]
    · have he : |leftHeight i u| = g := by rw [hf,heu,abs_neg,abs_of_pos hg0]
      let t : ℝ := (2*i+2 : ℕ) + orient (leftUp i) s
      apply outside u hu t (by dsimp [t]; have := (orient_mem (leftUp i) hs).1; push_cast; positivity)
      rw [show snake u t = _ from snake_left i ⟨hu.1.le,hu.2.le⟩ hs, he,hpwalk]
  intro ε hε T
  let curve (v : ℝ) := mirror (walk v (-v) v s)
  have hC : Continuous curve := by
    have hh := walk_cont continuous_id continuous_neg continuous_id (continuous_const (y := s))
    exact hh.fst.neg.prodMk hh.snd
  obtain ⟨δ,hδ,hclose⟩ := Metric.continuousAt_iff.mp (hC.continuousAt (x := g)) ε hε
  obtain ⟨N,hN⟩ := exists_nat_gt (max T 1 + 2)
  obtain ⟨n,hn,hnear⟩ := window_late ⟨by linarith, hgl⟩ hmiss hδ N
  have hn' : n ≠ 0 := by rintro rfl; simp at hn; subst N; norm_num at hN; linarith [le_max_right T 1]
  obtain ⟨i,hi,hi'⟩ := left_window_index hn'
  let t : ℝ := (2*i+2 : ℕ) + orient (leftUp i) s
  have ht : max T 1 < t := by
    have hn'' : (N:ℝ) ≤ i+1 := by exact_mod_cast (hi.symm ▸ hn : N ≤ i+1)
    have hnon := (orient_mem (leftUp i) hs).1
    dsimp [t]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) i]
  refine ⟨t,(le_max_left _ _).trans_lt ht,zero_lt_one.trans ((le_max_right _ _).trans_lt ht),fun a ha => ?_⟩
  have he : dist |leftHeight i a| g < δ := by
    rcases hi' with hh | hh
    · rw [hh, ← abs_of_pos hg0]
      exact (abs_abs_sub_abs_le_abs_sub _ _).trans_lt (hnear (-a) (neg_width ha))
    · rw [hh,abs_neg,←abs_of_pos hg0]
      exact (abs_abs_sub_abs_le_abs_sub _ _).trans_lt (hnear a ha)
  have hh := hclose he
  rw [show snake a t = _ from snake_left i ha hs,←hpwalk]
  exact hh

end
end OpenProofs.Lib.RecurrentTube

namespace OpenProofs.Lib.RecurrentTube
open Set
noncomputable section

/-! ## Recurrence in the right-hand blocks -/

theorem snake_right (i : ℕ) {a : ℝ} (ha : a ∈ fullWidth) {s : ℝ} (hs : s ∈ unitTime) :
    snake a ((2*i+1 : ℕ) + orient (rp i).startUp s) =
      walk ((rp i).depth a) (down (rp i).k ((rp i).depth a)) (up (rp i).k ((rp i).depth a)) s := by
  rw [snake_stage _ _ (orient_mem _ hs), stage_right, right_canonical i ha]

private def Samples (k : ℕ) (y : ℝ) := ∀ δ > 0, ∀ N : ℕ, ∃ n : ℤ, N ≤ n.natAbs ∧
    height n 0 ∈ block k ∧ mid k < height n 0 ∧ ∀ a ∈ fullWidth, |height n a - y| < δ

private theorem right_from_samples (k : ℕ) (g : ℝ) {s : ℝ} (hs : s ∈ unitTime)
    (samples : Samples k (up k g)) : RecurrentAt (walk g (down k g) (up k g) s) := by
  intro ε hε T
  let curve (y : ℝ) := walk (depthOf k y) (down k (depthOf k y)) (up k (depthOf k y)) s
  have hd : Continuous (depthOf k) := by unfold depthOf; fun_prop
  have hc : Continuous curve := walk_cont hd ((down_cont k).comp hd) ((up_cont k).comp hd) continuous_const
  obtain ⟨δ,hδ,hclose⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := up k g)) ε hε
  obtain ⟨N,hN⟩ := exists_nat_gt (max T 1 + 2)
  obtain ⟨n,hn,hB,hm,hnear⟩ := samples δ hδ N
  obtain ⟨i,b,hi,hk,h⟩ := find_upper_window (by norm_num [fullWidth] : (0:ℝ) ∈ fullWidth) hB hm
  let t : ℝ := (2*i+1 : ℕ) + orient (rp i).startUp s
  have ht : max T 1 < t := by
    have h' : (N:ℝ) ≤ i+1 := by exact_mod_cast hn.trans hi
    have hnon := (orient_mem (rp i).startUp hs).1
    dsimp [t]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) i]
  refine ⟨t,(le_max_left _ _).trans_lt ht,zero_lt_one.trans ((le_max_right _ _).trans_lt ht),fun a ha => ?_⟩
  have hdist : dist (up k ((rp i).depth a)) (up k g) < δ := by
    rw [h a ha,Real.dist_eq]
    exact hnear _ (reflect_mem b ha)
  have hh := hclose hdist
  rw [show snake a t = _ from snake_right i ha hs,hk]
  simpa only [curve,depthOf_up] using hh

private theorem shell_at {p : ℝ × ℝ} {k : ℕ} (hx : 0 < p.1) (hx' : p.1 < 3/2)
    (hy : p.2 ∈ block k) : ∃ g : ℝ, 0 < g ∧ g < 3/2 ∧ OnShell g (down k g) (up k g) p := by
  have ⟨_,h1,h2,_⟩ := shell_bounds (k := k) hx hx'
  have hsep (g : ℝ) (hg : 0 < g) (hb : g < 3/2) : down k g < up k g :=
    (shell_bounds (k := k) hg hb).2.1.trans (shell_bounds (k := k) hg hb).2.2.1
  rcases le_or_gt (down k p.1) p.2 with hl | hl
  · rcases le_or_gt p.2 (up k p.1) with hu | hu
    · exact ⟨p.1,hx,hx',hx.le,le_rfl,hl,hu,Or.inl rfl⟩
    have he : p.2 ≤ up k (3/2) := up_limit k ▸ hy.2.le
    obtain ⟨g,hg,h⟩ := intermediate_value_Icc hx'.le (up_cont k).continuousOn ⟨hu.le,he⟩
    have hb : g < 3/2 := hg.2.lt_of_ne (by rintro rfl; rw [up_limit] at h; exact hy.2.ne h.symm)
    have hlo := hsep g (hx.trans_le hg.1) hb
    exact ⟨g,hx.trans_le hg.1,hb,hx.le,hg.1,h ▸ hlo.le,h.ge,Or.inr (Or.inr h.symm)⟩
  · have he : down k (3/2) ≤ p.2 := down_limit k ▸ hy.1.le
    obtain ⟨g,hg,h⟩ := intermediate_value_Icc' hx'.le (down_cont k).continuousOn ⟨he,hl.le⟩
    have hb : g < 3/2 := hg.2.lt_of_ne (by rintro rfl; rw [down_limit] at h; exact hy.1.ne h)
    have hlo := hsep g (hx.trans_le hg.1) hb
    exact ⟨g,hx.trans_le hg.1,hb,hx.le,hg.1,h.le,h ▸ hlo.le,Or.inr (Or.inl h.symm)⟩

theorem right_returns {p : ℝ × ℝ} (hp : p ∈ Box) (hx : 0 < p.1) (outside : Outside p) :
    RecurrentAt p := by
  obtain ⟨k,hy | hy⟩ := blocks_cover hp.2
  · obtain ⟨g,hg,hb,hshell⟩ := shell_at hx hp.1.2 hy
    obtain ⟨hb0,hm,hM,ht⟩ := shell_bounds (k := k) hg hb
    obtain ⟨s,hs,hwalk⟩ := shell_walk hg (hm.trans hM) hshell
    have hmiss (n : ℤ) : up k g ∉ window n := by
      intro hwin
      rw [←window_image] at hwin
      obtain ⟨u,hu,he⟩ := hwin
      have hu' : u ∈ fullWidth := ⟨hu.1.le,hu.2.le⟩
      have hB : height n u ∈ block k := he ▸ ⟨hb0.trans (hm.trans hM),ht⟩
      obtain ⟨i,b,_,hk,h⟩ := find_upper_window hu' hB (he ▸ hM)
      let a := reflectParam b u
      have ha := reflect_open b hu
      have hh := h a (reflect_mem b hu')
      rw [show reflectParam b a = u from reflect_twice _ _,he] at hh
      have hh' := upper_inj k hh
      let t : ℝ := (2*i+1 : ℕ) + orient (rp i).startUp s
      apply outside a ha t (by
        have hh0 := (orient_mem (rp i).startUp hs).1
        dsimp [t]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) i])
      rw [show snake a t = _ from snake_right i (reflect_mem b hu') hs,hk,hh',hwalk]
    rw [←hwalk]
    apply right_from_samples k g hs
    intro δ hδ N
    let η := min δ (min (up k g - mid k) (top k - up k g))
    have hη : 0 < η := lt_min hδ (lt_min (sub_pos.mpr hM) (sub_pos.mpr ht))
    have hy' : up k g ∈ Ioo (-3 : ℝ) 3 :=
      ⟨(top_gt _).trans (hb0.trans (hm.trans hM)),ht.trans_le (top_le _)⟩
    obtain ⟨n,hn,hnear⟩ := window_late hy' hmiss hη N
    obtain ⟨hl,hr⟩ := abs_lt.mp (hnear 0 (by norm_num [fullWidth]))
    have hη1 : η ≤ up k g - mid k := (min_le_right _ _).trans (min_le_left _ _)
    have hη2 : η ≤ top k - up k g := (min_le_right _ _).trans (min_le_right _ _)
    have h1 : mid k < height n 0 := by linarith
    have h2 : height n 0 < top k := by linarith
    exact ⟨n,hn,⟨hb0.trans (hm.trans h1),h2⟩,h1,fun a ha => (hnear a ha).trans_le (min_le_left _ _)⟩
  · have hl := top_decreases (Nat.lt_succ_self k)
    have hsep : down k (3/2) < up k (3/2) := by rw [down_limit,up_limit]; exact hl
    have hsh : OnShell (3/2) (down k (3/2)) (up k (3/2)) p := by
      rw [OnShell,down_limit,up_limit,hy]
      exact ⟨hx.le,hp.1.2.le,hl.le,le_rfl,Or.inr (Or.inr rfl)⟩
    obtain ⟨s,hs,hwalk⟩ := shell_walk (by norm_num : (0:ℝ)<3/2) hsep hsh
    rw [←hwalk]
    apply right_from_samples k (3/2) hs
    rw [up_limit]
    intro δ hδ N
    obtain ⟨n,hn,h⟩ := boundary_windows k N hδ
    have h0 := h 0 (by norm_num [fullWidth])
    exact ⟨n,hn,h0.1,h0.2.1,fun a ha => (h a ha).2.2⟩

end
end OpenProofs.Lib.RecurrentTube

namespace OpenProofs.Lib.RecurrentTube
open Set
noncomputable section

/-! ## Transport to the plane and the wall curve -/

private def boxNormal : Box ≃ₜ Width × Width where
  toFun p := (⟨(4*p.val.1+3)/9, by constructor <;> linarith [p.property.1.1,p.property.1.2]⟩,
    ⟨p.val.2/3, by constructor <;> linarith [p.property.2.1,p.property.2.2]⟩)
  invFun q := ⟨((9*q.1.val-3)/4,3*q.2.val),
    ⟨⟨by linarith [q.1.property.1],by linarith [q.1.property.2]⟩,
     ⟨by linarith [q.2.property.1],by linarith [q.2.property.2]⟩⟩⟩
  left_inv p := by apply Subtype.ext; apply Prod.ext <;> dsimp <;> ring
  right_inv q := by apply Prod.ext <;> apply Subtype.ext <;> dsimp <;> ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private def boxPlane : Box ≃ₜ Plane := boxNormal.trans
  ((widthIso).symm.toHomeomorph.prodCongr (widthIso).symm.toHomeomorph)

private def inBox (w : fullWidth × Time) : Box :=
  ⟨snake w.1.val w.2.val, snake_box w.1.property w.2.property⟩

private theorem inBox_cont : Continuous inBox := by
  let f (w : fullWidth × Time) : Plane := (w.1.val,w.2.val)
  have hf : Continuous f := (continuous_subtype_val.comp continuous_fst).prodMk
    (continuous_subtype_val.comp continuous_snd)
  exact (snake_cont.comp_continuous hf (fun w => (show 0 ≤ w.2.val from w.2.property.le))).subtype_mk _

private def extended (w : fullWidth × Time) := boxPlane (inBox w)

private theorem extended_cont : Continuous extended := boxPlane.continuous.comp inBox_cont

private theorem extended_inj : Function.Injective extended := by
  intro p q he
  have h := congrArg Subtype.val (boxPlane.injective he)
  obtain ⟨ha,ht⟩ := snake_injective p.1.property q.1.property p.2.property q.2.property h
  exact Prod.ext (Subtype.ext ha) (Subtype.ext ht)

private def widen (a : Width) : fullWidth := ⟨a.val,a.property.1.le,a.property.2.le⟩
private def edge : fullWidth := ⟨1,by norm_num [fullWidth]⟩
private def tubeMap (p : Width × Time) := extended (widen p.1,p.2)

private theorem edge_outside (t : Time) : extended (edge,t) ∉ range tubeMap := by
  rintro ⟨⟨a,s⟩,he⟩
  have h := congrArg (fun w : fullWidth × Time => w.1.val) (extended_inj he)
  exact a.property.2.ne h

private def wallTime (t : ℝ) : Time := ⟨max 1 t,lt_of_lt_of_le zero_lt_one (le_max_left 1 t)⟩

private def wallMap (t : ℝ) : ((range tubeMap)ᶜ : Set Plane) :=
  ⟨extended (edge,wallTime t),edge_outside _⟩

private theorem wall_closure (t : Time) :
    extended (edge,t) ∈ closure (range (fun a : Width => tubeMap (a,t))) := by
  have he : edge ∈ closure (range widen) := by
    rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image]
    have heq : Subtype.val '' range widen = Ioo (-1:ℝ) 1 := by
      ext y
      constructor
      · rintro ⟨_,⟨a,rfl⟩,rfl⟩
        exact a.property
      · exact fun h => ⟨_,⟨⟨y,h⟩,rfl⟩,rfl⟩
    rw [heq,closure_Ioo (by norm_num : (-1:ℝ) ≠ 1)]
    exact edge.property
  have hcont : Continuous (fun a : fullWidth => extended (a,t)) :=
    extended_cont.comp (continuous_id.prodMk continuous_const)
  have h := mem_closure_image hcont.continuousAt he
  rw [←range_comp] at h
  exact h

/-- The two-sided rectilinear construction in whole-plane coordinates. -/
def recurrentSnake : TubeData where
  tube := tubeMap
  cont := extended_cont.comp (((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk continuous_snd)
  inj := by
    intro p q h
    have he := extended_inj h
    exact Prod.ext (Subtype.ext (congrArg (fun w : fullWidth × Time => w.1.val) he)) (congrArg (fun w : fullWidth × Time => w.2) he)
  returns := by
    intro p hp ε hε T
    let q := boxPlane.symm p
    have hout : Outside q.val := by
      intro a ha t ht he
      let w : Width × Time := (⟨a,ha⟩,⟨t,ht⟩)
      apply hp
      refine ⟨w,?_⟩
      change boxPlane (inBox (widen w.1,w.2)) = p
      exact boxPlane.toEquiv.eq_symm_apply.mp (Subtype.ext he)
    have hr : RecurrentAt q.val := (le_or_gt q.val.1 0).elim
      (fun h => left_returns q.property h hout) (fun h => right_returns q.property h hout)
    obtain ⟨δ,hδ,hclose⟩ := Metric.continuousAt_iff.mp (boxPlane.continuous.continuousAt (x := q)) ε hε
    obtain ⟨t,ht,ht0,hnear⟩ := hr δ hδ T
    refine ⟨⟨t,ht0⟩,ht,fun a => ?_⟩
    have hd : dist (inBox (widen a,⟨t,ht0⟩)) q < δ := hnear a.val (widen a).property
    change dist (boxPlane (inBox (widen a,⟨t,ht0⟩))) p < ε
    simpa only [q,Homeomorph.apply_symm_apply] using hclose hd
  wall := wallMap
  wallCont := by
    have hw : Continuous wallTime := ((continuous_const (y := (1:ℝ))).max continuous_id).subtype_mk _
    exact ((extended_cont.comp (continuous_const.prodMk hw)).subtype_mk _).continuousOn
  wallInj := by
    intro t ht s hs he
    have h := congrArg (fun w : fullWidth × Time => w.2.val) (extended_inj (congrArg Subtype.val he))
    change max 1 t = max 1 s at h
    change 1 ≤ t at ht
    change 1 ≤ s at hs
    simpa only [max_eq_right ht,max_eq_right hs] using h
  wallEdge := by
    intro t ht
    have he : wallTime t.val = t := Subtype.ext (max_eq_right ht)
    change extended (edge,wallTime t.val) ∈ _
    rw [he]
    exact wall_closure t

end
end OpenProofs.Lib.RecurrentTube
