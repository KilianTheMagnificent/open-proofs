import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Logic.Encodable.Basic
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.SetTheory.Cardinal.Arithmetic

/-! Dense connected tracks on the wall and the assignment by rational cosets. -/

open Set Cardinal
open scoped Cardinal

namespace OpenProofs.Lib.RecurrentTube

/-! ## Connected tracks from repeated visits -/

theorem connected_dense_union {X : Type*} [TopologicalSpace X] {A : ℕ → Set X}
    (hA : ∀ i, IsConnected (A i))
    (hits : ∀ p : X, ∀ O : Set X, IsOpen O → p ∈ O → ∃ n, ∀ i ≥ n, (A i ∩ O).Nonempty)
    {I : Set ℕ} (hI : I.Infinite) : IsConnected (⋃ i ∈ I, A i) ∧ Dense (⋃ i ∈ I, A i) := by
  have sub (i) (hi : i ∈ I) : A i ⊆ ⋃ j ∈ I, A j := fun _ hx => mem_iUnion₂.mpr ⟨i, hi, hx⟩
  obtain ⟨i, hi⟩ := hI.nonempty
  refine ⟨⟨(hA i).nonempty.mono (sub i hi), ?_⟩, ?_⟩
  · intro u v hu hv hcov hx hy
    obtain ⟨x, _, hxu⟩ := hx
    obtain ⟨y, _, hyv⟩ := hy
    obtain ⟨n, hn⟩ := hits x u hu hxu
    obtain ⟨m, hm⟩ := hits y v hv hyv
    obtain ⟨j, hj, hlarge⟩ := hI.exists_gt (max n m)
    obtain ⟨z, hz, hzu, hzv⟩ := (hA j).isPreconnected u v hu hv ((sub j hj).trans hcov)
      (hn j ((le_max_left _ _).trans hlarge.le)) (hm j ((le_max_right _ _).trans hlarge.le))
    exact ⟨z, sub j hj hz, hzu, hzv⟩
  · intro x
    rw [mem_closure_iff]
    intro O hO hx
    obtain ⟨n, hn⟩ := hits x O hO hx
    obtain ⟨j, hj, hjn⟩ := hI.exists_gt n
    obtain ⟨z, hz, hzO⟩ := hn j hjn.le
    exact ⟨z, hzO, sub j hj hz⟩

private noncomputable def trackSamples (X : Type) [MetricSpace X] [TopologicalSpace.SeparableSpace X]
    [Nonempty X] : ℕ → X := TopologicalSpace.denseSeq X

/-- Long disjoint intervals on a curve, each visiting progressively finer neighbourhoods. -/
theorem recurrent_arcs {X : Type} [MetricSpace X] [TopologicalSpace.SeparableSpace X]
    [Nonempty X] (f : ℝ → X) (hc : ContinuousOn f (Ici 1)) (hi : InjOn f (Ici 1))
    (late : ∀ p : X, ∀ ε > 0, ∀ T : ℝ, ∃ t > T, dist (f t) p < ε) :
    ∃ A : ℕ → Set X, (∀ i, IsConnected (A i)) ∧
      (∀ i, #(A i) = 𝔠) ∧ (Pairwise fun i j => Disjoint (A i) (A j)) ∧
      ∀ p : X, ∀ O : Set X, IsOpen O → p ∈ O → ∃ n, ∀ i ≥ n, (A i ∩ O).Nonempty := by
  classical
  let q := trackSamples X
  have hdense : DenseRange q := TopologicalSpace.denseRange_denseSeq X
  have visit (n : ℕ) (a : ℝ) : ∃ b > a + 1, ∀ j ≤ n, ∃ t ∈ Icc (a+1) b,
      dist (f t) (q j) < 1 / (n + 1 : ℝ) := by
    choose u hu1 hu2 using fun j : Fin (n+1) => late (q j) (1 / (n + 1 : ℝ)) (by positivity) (a+1)
    let b := (Finset.univ : Finset (Fin (n+1))).sup' Finset.univ_nonempty u
    have hb (j) : u j ≤ b := Finset.le_sup' u (Finset.mem_univ j)
    refine ⟨b, (hu1 0).trans_le (hb 0), fun j hj => ?_⟩
    let k : Fin (n+1) := ⟨j, by omega⟩
    exact ⟨u k, ⟨(hu1 k).le, hb k⟩, hu2 k⟩
  choose next hn hvisit using visit
  let s : ℕ → ℝ := Nat.rec 1 (fun n a => next n a)
  have step (n) : s n + 1 < s (n+1) := hn n (s n)
  have mono : Monotone s := monotone_nat_of_le_succ fun n => by linarith [step n]
  have inRay (n) : Icc (s n + 1) (s (n+1)) ⊆ Ici 1 := by
    intro t ht
    have h : 1 ≤ s n := mono (Nat.zero_le n)
    exact le_trans (by linarith : 1 ≤ s n + 1) ht.1
  let A (n : ℕ) := f '' Icc (s n+1) (s (n+1))
  refine ⟨A, fun n => (isConnected_Icc (step n).le).image _ (hc.mono (inRay n)), ?_, ?_, ?_⟩
  · intro n
    exact (mk_image_eq_of_injOn _ _ (hi.mono (inRay n))).trans (mk_Icc_real (step n))
  · suffices ∀ i j : ℕ, i < j → Disjoint (A i) (A j) from
      fun i j h => (lt_or_gt_of_ne h).elim (this i j) (fun h' => (this j i h').symm)
    intro i j hij
    apply Set.disjoint_left.mpr
    rintro x ⟨t, ht, rfl⟩ ⟨t', ht', he⟩
    have htt := hi (inRay j ht') (inRay i ht) he
    have hm := mono (Nat.succ_le_of_lt hij)
    linarith [ht.2, ht'.1]
  · intro p O hO hp
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hO p hp
    obtain ⟨j, hj⟩ := Metric.denseRange_iff.mp hdense p
      (ε/2) (by positivity)
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos hε)
    refine ⟨max j m, fun n hn' => ?_⟩
    obtain ⟨t, ht, hclose⟩ := hvisit n (s n) j ((le_max_left _ _).trans hn')
    refine ⟨f t, ⟨t, ht, rfl⟩, hball ?_⟩
    change dist (f t) p < ε
    have he := Nat.one_div_le_one_div (α := ℝ) ((le_max_right j m).trans hn')
    have hj' : dist (q j) p < ε / 2 := by rw [dist_comm]; exact hj
    linarith [dist_triangle (f t) (q j) p]

/-- Group the arcs into disjoint dense connected sets, one per colour. -/
theorem recurrent_tracks {X ι : Type} [TopologicalSpace X] [Countable ι]
    (cap : #X ≤ 𝔠) {A : ℕ → Set X} (hA : ∀ i, IsConnected (A i))
    (size : ∀ i, #(A i) = 𝔠) (disj : Pairwise fun i j => Disjoint (A i) (A j))
    (hits : ∀ p : X, ∀ O : Set X, IsOpen O → p ∈ O → ∃ n, ∀ i ≥ n, (A i ∩ O).Nonempty) :
    ∃ D : ι → Set X, (∀ i, IsConnected (D i) ∧ Dense (D i) ∧ #(D i) = 𝔠) ∧
      Pairwise fun i j => Disjoint (D i) (D j) := by
  classical
  let := Encodable.ofCountable (ι × ℕ)
  let key (i : ι) (m : ℕ) := Encodable.encode (i,m)
  let I (i : ι) := range (key i)
  let D (i : ι) := ⋃ j ∈ I i, A j
  have hinf (i : ι) : (I i).Infinite := infinite_range_of_injective (f := key i)
    (fun x y h => congrArg Prod.snd (Encodable.encode_injective h))
  refine ⟨D, fun i => ?_, ?_⟩
  · obtain ⟨hc, hd⟩ := connected_dense_union hA hits (hinf i)
    refine ⟨hc, hd, le_antisymm ((mk_set_le _).trans cap) ?_⟩
    rw [← size (key i 0)]
    exact mk_le_mk_of_subset (fun _ hx => mem_iUnion₂_of_mem (mem_range_self 0) hx :
      A (key i 0) ⊆ D i)
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro x hi hj
    obtain ⟨_, ⟨m, rfl⟩, hm⟩ := mem_iUnion₂.mp hi
    obtain ⟨_, ⟨n, rfl⟩, hn⟩ := mem_iUnion₂.mp hj
    exact Set.disjoint_left.mp (disj (fun h => hij (congrArg Prod.fst
      (Encodable.encode_injective h)))) hm hn

end OpenProofs.Lib.RecurrentTube

open Set Cardinal
open scoped Cardinal

namespace OpenProofs.Lib.RecurrentTube

noncomputable section

/-! ## Colouring the ray by rational cosets -/

abbrev RayLine := Ici (0 : ℝ)
abbrev Colour := {p : ℚ × ℚ // 0 ≤ p.1 ∧ p.1 < p.2}

def band (i : Colour) : Set ℝ := Ioo (i.val.1 : ℝ) (i.val.2 : ℝ)

def ratShift : Setoid ℝ where
  r x y := ∃ q : ℚ, x + q = y
  iseqv := {
    refl := fun x => ⟨0, by simp⟩
    symm := by
      rintro x _ ⟨q, rfl⟩
      exact ⟨-q, by simp⟩
    trans := by
      rintro x _ _ ⟨q, rfl⟩ ⟨q', rfl⟩
      exact ⟨q + q', by simp [add_assoc]⟩ }

abbrev Cosets := Quotient ratShift

def coset (x : ℝ) : Cosets := Quotient.mk _ x

theorem coset_in_band (c : Cosets) {a b : ℝ} (h : a < b) :
    ∃ x ∈ Ioo a b, coset x = c := by
  induction c using Quotient.inductionOn with
  | _ r =>
    obtain ⟨q, hl, hr⟩ := exists_rat_btwn (sub_lt_sub_right h r)
    exact ⟨r+q, ⟨by linarith, by linarith⟩, (Quotient.sound (s := ratShift) ⟨q,rfl⟩).symm⟩

theorem cosets_card : #Cosets = 𝔠 := by
  apply le_antisymm (mk_quotient_le.trans mk_real.le)
  by_contra! hlt
  let g (p : Cosets × ℚ) : ℝ := p.1.out + p.2
  have hsur : Function.Surjective g := by
    intro x
    have h : coset (coset x).out = coset x := Quotient.out_eq _
    obtain ⟨q, hq⟩ := Quotient.exact h
    exact ⟨(coset x,q), hq⟩
  have bound := mk_le_of_surjective hsur
  rw [mk_real, mk_prod, lift_id, lift_id] at bound
  exact (mul_lt_of_lt aleph0_lt_continuum.le hlt
    (mk_le_aleph0.trans_lt aleph0_lt_continuum)).not_ge bound

def tags : Cosets ≃ Option Colour × ℝ := Classical.choice (Cardinal.eq.mp (by
  rw [cosets_card, mk_prod, lift_id, lift_id, mk_real]
  exact (mul_eq_right aleph0_lt_continuum.le (mk_le_aleph0.trans aleph0_lt_continuum.le)
    (by simp)).symm))

def rayColour (x : RayLine) : Option Colour :=
  by classical
     exact (tags (coset x)).1.bind (fun i => if x.val ∈ band i then some i else none)

theorem rayColour_raw (x : RayLine) (i : Colour) :
    rayColour x = some i ↔ (tags (coset x)).1 = some i ∧ x.val ∈ band i := by
  unfold rayColour
  cases h : (tags (coset x)).1 with
  | none => simp
  | some j => by_cases he : j = i
              · subst j; by_cases hj : x.val ∈ band i <;> simp [hj]
              · by_cases hj : x.val ∈ band j <;> simp [he, hj]

theorem rayColour_card (k : Option Colour) : #({x : RayLine // rayColour x = k}) = 𝔠 := by
  refine le_antisymm ((mk_subtype_le _).trans ((mk_set_le _).trans mk_real.le)) ?_
  rw [← mk_real]
  apply mk_le_of_surjective (f := fun x : {x : RayLine // rayColour x = k} =>
    (tags (coset x.val)).2)
  intro r
  let c := tags.symm (k,r)
  have hc : tags c = (k,r) := tags.apply_symm_apply _
  cases k with
  | none =>
    obtain ⟨x, hx, hxc⟩ := coset_in_band c (show (0 : ℝ) < 1 by norm_num)
    let z : RayLine := ⟨x,hx.1.le⟩
    have hz : tags (coset z) = (none,r) := hxc ▸ hc
    exact ⟨⟨z, by simp [rayColour, hz]⟩, congrArg Prod.snd hz⟩
  | some i =>
    have hlt : (i.val.1 : ℝ) < i.val.2 := by exact_mod_cast i.property.2
    obtain ⟨x, hx, hxc⟩ := coset_in_band c hlt
    have hzero : 0 ≤ (i.val.1 : ℝ) := by exact_mod_cast i.property.1
    let z : RayLine := ⟨x,hzero.trans hx.1.le⟩
    have hz : tags (coset z) = (some i,r) := hxc ▸ hc
    exact ⟨⟨z, (rayColour_raw _ _).mpr ⟨congrArg Prod.fst hz,hx⟩⟩, congrArg Prod.snd hz⟩

theorem uncoloured_between {x y : RayLine} (hxy : x < y) :
    ∃ z : RayLine, x < z ∧ z < y ∧ rayColour z = none := by
  let c := tags.symm (none,0)
  obtain ⟨w, hw, hwc⟩ := coset_in_band c (show x.val < y.val from hxy)
  let z : RayLine := ⟨w,x.property.trans hw.1.le⟩
  have hz : tags (coset z) = (none,0) := hwc ▸ tags.apply_symm_apply _
  exact ⟨z, hw.1, hw.2, by simp [rayColour,hz]⟩

theorem full_colour_between {x y : RayLine} (hxy : x < y) :
    ∃ i : Colour, ∀ z : RayLine, rayColour z = some i → z ∈ Icc x y := by
  obtain ⟨a, hxa, hay⟩ := exists_rat_btwn (show x.val < y.val from hxy)
  obtain ⟨b, hab, hby⟩ := exists_rat_btwn hay
  let i : Colour := ⟨(a,b), by exact_mod_cast (x.property.trans hxa.le), by exact_mod_cast hab⟩
  refine ⟨i, fun z hz => ?_⟩
  have h := ((rayColour_raw _ _).mp hz).2
  exact ⟨(hxa.trans h.1).le, (h.2.trans hby).le⟩

theorem coloured_fibre_disconnected (i : Colour) :
    ¬ IsConnected {x : RayLine | rayColour x = some i} := by
  intro hc
  have hsize := rayColour_card (some i)
  have hns : ¬ ({x : RayLine | rayColour x = some i} : Set RayLine).Subsingleton := by
    intro h
    have hh := h.cardinalMk_le_one
    rw [show #({x : RayLine | rayColour x = some i} : Set RayLine) = 𝔠 from hsize] at hh
    exact (Cardinal.nat_lt_continuum 1).not_ge (by simpa using hh)
  obtain ⟨x, hx, y, hy, hlt⟩ := (Set.not_subsingleton_iff.mp hns).exists_lt
  obtain ⟨z, hxz, hzy, hz⟩ := uncoloured_between hlt
  have he : rayColour z = some i := hc.isPreconnected.ordConnected.out hx hy ⟨hxz.le,hzy.le⟩
  simp [hz] at he

end
end OpenProofs.Lib.RecurrentTube

open Set Cardinal
open scoped Cardinal

namespace OpenProofs.Lib.RecurrentTube

noncomputable section

/-! ## Matching the fibres -/

private theorem fibre_transport {X Y K : Type} (a : X → K) (b : Y → K)
    (h : ∀ k, #({x // a x = k}) = #({y // b y = k})) :
    ∃ e : X ≃ Y, ∀ x, b (e x) = a x := by
  let f (k) := Classical.choice (Cardinal.eq.mp (h k))
  exact ⟨(Equiv.sigmaFiberEquiv a).symm.trans
    ((Equiv.sigmaCongrRight f).trans (Equiv.sigmaFiberEquiv b)), fun x =>
      (f (a x) ⟨x,rfl⟩).property⟩

/-- Assign every remaining point to the uncoloured class. -/
theorem track_assignment {X : Type} [TopologicalSpace X] (cap : #X ≤ 𝔠)
    (D : Option Colour → Set X)
    (hD : ∀ i, IsConnected (D i) ∧ Dense (D i) ∧ #(D i) = 𝔠)
    (sep : Pairwise fun i j => Disjoint (D i) (D j)) :
    ∃ b : RayLine ≃ X, (∀ S, IsConnected S → IsConnected (b '' S)) ∧
      ∃ C : Set X, IsConnected C ∧ ¬ IsConnected (b.symm '' C) := by
  classical
  let label (x : X) : Option Colour :=
    if h : ∃ i : Colour, x ∈ D (some i) then some h.choose else none
  have some_iff (x : X) (i : Colour) : label x = some i ↔ x ∈ D (some i) := by
    dsimp [label]
    split
    next h =>
      rw [Option.some.injEq]
      constructor
      · rintro rfl; exact h.choose_spec
      · intro hx
        by_contra he
        exact disjoint_left.mp (sep (Option.some_injective _ |>.ne he)) h.choose_spec hx
    next h => simp [show x ∉ D (some i) from fun hx => h ⟨i,hx⟩]
  have incl (k) : D k ⊆ {x | label x = k} := by
    intro x hx
    cases k with
    | some i => exact (some_iff _ _).mpr hx
    | none =>
      change label x = none
      cases h : label x with
      | none => rfl
      | some i => exact False.elim (disjoint_left.mp (sep (show (none : Option Colour) ≠ some i by simp)) hx
          ((some_iff x i).mp h))
  obtain ⟨b,hb⟩ := fibre_transport rayColour label (fun k => by
    rw [rayColour_card]
    exact le_antisymm ((hD k).2.2 ▸ mk_le_mk_of_subset (incl k)) ((mk_subtype_le _).trans cap))
  have match' (x : RayLine) (i : Colour) : b x ∈ D (some i) ↔ rayColour x = some i := by
    rw [← some_iff, hb]
  refine ⟨b, ?_, ?_⟩
  · intro S hS
    by_cases h : S.Subsingleton
    · exact ⟨hS.1.image _, (h.image b).isPreconnected⟩
    obtain ⟨x,hx,y,hy,hxy⟩ := (not_subsingleton_iff.mp h).exists_lt
    obtain ⟨i,hi⟩ := full_colour_between hxy
    apply (hD (some i)).1.subset_closure _ (fun z _ => (hD (some i)).2.1 z)
    intro z hz
    have hm : b (b.symm z) ∈ D (some i) := by simpa using hz
    exact ⟨b.symm z, hS.isPreconnected.ordConnected.out hx hy
      (hi _ ((match' _ _).mp hm)), b.apply_symm_apply _⟩
  · let i : Colour := ⟨(0,1), by norm_num, by norm_num⟩
    refine ⟨D (some i), (hD _).1, ?_⟩
    have he : b.symm '' D (some i) = {x : RayLine | rayColour x = some i} := by
      rw [Equiv.image_symm_eq_preimage]
      exact Set.ext (fun x => match' x i)
    rw [he]
    exact coloured_fibre_disconnected i

end
end OpenProofs.Lib.RecurrentTube
