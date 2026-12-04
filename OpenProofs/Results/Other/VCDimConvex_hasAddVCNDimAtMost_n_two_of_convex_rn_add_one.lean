import FormalConjectures.Other.VCDimConvex
import OpenProofs.Lib.VCDimConvexCore
import Mathlib
/-!
# A uniform bound of two for additive VC dimension in codimension one

For a grid with three choices per row, distinguish two rows. In each cone,
one distinguished row supplies two signed edges and every other row supplies
one. Each ridge belongs to two cones. Counting a generic point modulo two
finds a family covering the space. Applying this cover to the difference
of two shattering translations contradicts strict separation.
-/
open Finset
open scoped BigOperators
namespace OpenProofs.VCDimConvex

private theorem l98_telescoping (s : Finset ℝ) (f : Finset ℝ → ZMod 2) :
    ∑ t ∈ s, (f (s.filter (· ≤ t)) - f (s.filter (· < t))) = f s - f ∅ := by
  classical
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s ha ih =>
    have hn : a ∉ s := fun h => (ha a h).false
    rw [sum_insert hn]
    have he (t : ℝ) (ht : t ∈ s) :
        f ((insert a s).filter (· ≤ t)) - f ((insert a s).filter (· < t)) =
        f (s.filter (· ≤ t)) - f (s.filter (· < t)) := by
      simp [Finset.filter_insert, (ha t ht).not_ge, (ha t ht).not_gt]
    rw [sum_congr rfl he, ih]
    have hl : s.filter (· < a) = s := filter_true_of_mem fun t ht => ha t ht
    have hw : s.filter (· ≤ a) = s := filter_true_of_mem fun t ht => (ha t ht).le
    simp [Finset.filter_insert,hl,hw]

private noncomputable def l98_bit (p : Prop) : ZMod 2 := by
  classical
  exact if p then 1 else 0

private theorem l98_switch (p q : Prop) :
    l98_bit p - l98_bit q = l98_bit (¬ (p ↔ q)) := by
  classical
  by_cases hp : p <;> by_cases hq : q <;> simp [l98_bit,hp,hq]

/-- Follow a ray across the faces of one basis cone and count its crossings modulo two. -/
private theorem l98_ray {I : Type*} [Fintype I] (r v : I → ℝ)
    (hv : ∀ i, v i ≠ 0) (hr : Function.Injective r) (hn : ∀ i, r i ≠ 0) :
    l98_bit (∀ i, 0 < v i) - l98_bit (∀ i, 0 < (0-r i)*v i) =
    ∑ i, l98_bit (0 < r i ∧ ∀ j, j ≠ i → 0 < (r i-r j)*v j) := by
  classical
  let dates := (univ.image r).filter (0 < ·)
  let test (s : Finset ℝ) (i : I) := if r i ≤ 0 ∨ r i ∈ s then 0 < v i else v i < 0
  let f (s : Finset ℝ) := l98_bit (∀ i, test s i)
  have hfinish : f dates = l98_bit (∀ i, 0 < v i) := by
    apply congrArg l98_bit
    apply propext
    apply forall_congr'
    intro i
    by_cases hi : r i ≤ 0
    · simp [test,hi]
    · simp [test,dates,lt_of_not_ge hi]
  have hstart : f ∅ = l98_bit (∀ i, 0 < (0-r i)*v i) := by
    apply congrArg l98_bit
    apply propext
    apply forall_congr'
    intro i
    rcases lt_or_gt_of_ne (hn i) with h | h
    · simp only [test,h.le,true_or,if_true,zero_sub,neg_mul,neg_pos]
      exact ⟨fun z => mul_neg_of_neg_of_pos h z, fun z => pos_of_mul_neg_right z h.le⟩
    · simp [test,h.not_ge]
      exact ⟨fun z => mul_neg_of_pos_of_neg h z, fun z => neg_of_mul_neg_right z h.le⟩
  rw [← hfinish,← hstart,← l98_telescoping]
  have localStep (i : I) (hi : 0 < r i) :
      f (dates.filter (· ≤ r i)) - f (dates.filter (· < r i)) =
      l98_bit (∀ j, j ≠ i → 0 < (r i-r j)*v j) := by
    have he (j : I) (hj : j ≠ i) :
        (test (dates.filter (· ≤ r i)) j ↔ 0 < (r i-r j)*v j) ∧
        (test (dates.filter (· < r i)) j ↔ 0 < (r i-r j)*v j) := by
      rcases lt_or_gt_of_ne (hr.ne hj) with h|h
      · by_cases h0 : r j ≤ 0
        · simp [test,h0,mul_pos_iff_of_pos_left (sub_pos.mpr h)]
        · simp [test,dates,h,h.le,lt_of_not_ge h0,mul_pos_iff_of_pos_left (sub_pos.mpr h)]
      · have h0 := hi.trans h
        simp [test,dates,h.not_ge,h.not_gt,h0,h0.not_ge,mul_pos_iff,(sub_neg.mpr h),(sub_neg.mpr h).not_gt]
    have atIt : (test (dates.filter (· ≤ r i)) i ↔ 0 < v i) ∧
        (test (dates.filter (· < r i)) i ↔ v i < 0) := by simp [test,dates,hi,hi.not_ge]
    change l98_bit _ - l98_bit _ = _
    rw [l98_switch]
    congr 1
    apply propext
    by_cases hh : ∀ j, j ≠ i → 0 < (r i-r j)*v j
    · have hl (j) (hj : j ≠ i) := (he j hj).1.mpr (hh j hj)
      have hr' (j) (hj : j ≠ i) := (he j hj).2.mpr (hh j hj)
      have h₁ : (∀ j, test (dates.filter (· ≤ r i)) j) ↔ 0 < v i :=
        ⟨fun a => atIt.1.mp (a i), fun a j => by by_cases hj : j = i; subst j; exact atIt.1.mpr a; exact hl j hj⟩
      have h₂ : (∀ j, test (dates.filter (· < r i)) j) ↔ v i < 0 :=
        ⟨fun a => atIt.2.mp (a i), fun a j => by by_cases hj : j = i; subst j; exact atIt.2.mpr a; exact hr' j hj⟩
      refine ⟨fun _ => hh, fun _ => ?_⟩
      rcases lt_or_gt_of_ne (hv i) with hh' | hh' <;> simp [h₁,h₂,hh',hh'.not_gt]
    · have hl : ¬ ∀ j, test (dates.filter (· ≤ r i)) j :=
        fun h => hh fun j hj => (he j hj).1.mp (h j)
      have hr' : ¬ ∀ j, test (dates.filter (· < r i)) j :=
        fun h => hh fun j hj => (he j hj).2.mp (h j)
      simp [hh,hl,hr']
  have hdates : dates = (univ.filter (fun i => 0 < r i)).image r := by ext t; simp [dates]; aesop
  nth_rw 1 [hdates]
  rw [sum_image (fun _ _ _ _ h => hr h)]
  rw [← sum_filter_add_sum_filter_not univ (fun i => 0 < r i)
    (fun i => l98_bit (0 < r i ∧ ∀ j, j ≠ i → 0 < (r i-r j)*v j))]
  have hzero : ∑ i ∈ univ.filter (fun i => ¬ 0 < r i),
      l98_bit (0 < r i ∧ ∀ j, j ≠ i → 0 < (r i-r j)*v j) = 0 :=
    sum_eq_zero fun i hi => by simp [l98_bit,(mem_filter.mp hi).2]
  rw [hzero,add_zero]
  apply sum_congr rfl
  intro i hi
  have hpos := (mem_filter.mp hi).2
  simpa only [hpos,true_and] using localStep i hpos

section
variable {E B J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Fintype B] [Fintype J] [DecidableEq J]
open Module

private theorem l98_dense {H : Type*} [Finite H] (f : H → E →ₗ[ℝ] ℝ)
    (hf : ∀ h, f h ≠ 0) : Dense {x : E | ∀ h, f h x ≠ 0} := by
  classical
  rw [show {x : E | ∀ h, f h x ≠ 0} = ⋂ h, {x : E | f h x ≠ 0} by ext; simp]
  let _ := FiniteDimensional.complete ℝ E
  apply dense_iInter_of_isOpen
  · intro h
    exact (isOpen_ne (x := (0 : ℝ))).preimage (f h).continuous_of_finiteDimensional
  · intro h
    change Dense ((LinearMap.ker (f h) : Set E)ᶜ)
    rw [← interior_eq_empty_iff_dense_compl]
    apply Set.not_nonempty_iff_eq_empty.mp
    intro hn
    exact hf h (LinearMap.ker_eq_top.mp ((LinearMap.ker (f h)).eq_top_of_nonempty_interior' hn))

private def l98_face (g : J → E) (q : Finset J) (x : E) : Prop :=
  ∃ w : J → ℝ, (∀ j ∈ q, 0 < w j) ∧ ∑ j ∈ q, w j • g j = x

omit [FiniteDimensional ℝ E] [Fintype J] in
private theorem l98_face_iff (g : J → E) (s : Finset J) (b : Basis (↥s) ℝ E)
    (hb : ∀ i, b i = g i) (i : ↥s) (x : E) :
    l98_face g (s.erase i) x ↔ b.repr x i = 0 ∧ ∀ j ≠ i, 0 < b.repr x j := by
  classical
  let c (w : J → ℝ) (j : ↥s) : ℝ := if j = i then 0 else w j
  have rep (w : J → ℝ) : ∑ j : ↥s, c w j • b j = ∑ j ∈ s.erase i.val, w j • g j := by
    calc
      _ = ∑ j : ↥s, (if j.val = i.val then 0 else w j • g j) := by
        apply sum_congr rfl
        intro j _
        by_cases hh : j = i
        · subst j
          simp [c]
        · simp [c,hb,hh,show j.val ≠ i.val from fun h => hh (Subtype.ext h)]
      _ = ∑ j ∈ s, (if j = i.val then 0 else w j • g j) := by
        simpa only [Finset.attach_eq_univ] using Finset.sum_attach s (fun j => if j = i.val then 0 else w j • g j)
      _ = _ := by
        have he : s.filter (fun j => j ≠ i.val) = s.erase i.val := by ext; simp [and_comm]
        rw [← he,Finset.sum_filter]
        apply sum_congr rfl
        intro j _
        by_cases h : j = i.val <;> simp [h]
  constructor
  · rintro ⟨w,hw,he⟩
    have e (j : ↥s) : b.repr x j = c w j := by
      rw [← he,← rep,b.repr_sum_self]
    refine ⟨by simp [e,c],fun j hj => ?_⟩
    rw [e,show c w j = w j by simp [c,hj]]
    exact hw _ (mem_erase.mpr ⟨fun h => hj (Subtype.ext h),j.property⟩)
  · rintro ⟨hz,hp⟩
    let w (j : J) : ℝ := if h : j ∈ s then b.repr x ⟨j,h⟩ else 0
    refine ⟨w,fun j hj => ?_,?_⟩
    · obtain ⟨hne,hm⟩ := mem_erase.mp hj
      simp [w,hm,hp ⟨j,hm⟩ (fun h => hne (congrArg Subtype.val h))]
    · rw [← rep]
      convert b.sum_repr x using 2 with j
      by_cases hj : j = i
      · subst j
        simp [c,hz]
      · simp [c,w,hj,j.property]

/-- An odd family of basis cones covers the space when its boundary cancels in pairs. -/
theorem l98_cones_cover (g : J → E) (s : B → Finset J)
    (b : ∀ a, Basis (↥(s a)) ℝ E) (hb : ∀ a i, b a i = g i)
    (cycle : ∀ f : Finset J → ZMod 2, ∑ a, ∑ i : ↥(s a), f ((s a).erase i.val) = 0)
    (z : E) (hz : ∀ a i, (b a).repr z i ≠ 0)
    (odd : ∑ a, l98_bit (∀ i, 0 < (b a).repr z i) ≠ 0)
    (d : E) : ∃ a, ∀ i, 0 ≤ (b a).repr d i := by
  classical
  by_contra! no
  let U : Set E := {u | ∀ a, ∃ i, (b a).repr u i < 0}
  have hd : d ∈ U := no
  have hopen : IsOpen U := by
    rw [show U = ⋂ a, ⋃ i, {u : E | (b a).repr u i < 0} by ext; simp [U]]
    exact isOpen_iInter_of_finite fun a => isOpen_iUnion fun i =>
      isOpen_lt ((b a).coord i).continuous_of_finiteDimensional continuous_const
  let F (p : Σ a, ↥(s a)) := (b p.1).coord p.2
  let G (p : Σ a, {ij : ↥(s a) × ↥(s a) // ij.1 ≠ ij.2}) : E →ₗ[ℝ] ℝ :=
    ((b p.1).repr z p.2.1.2) • (b p.1).coord p.2.1.1 -
    ((b p.1).repr z p.2.1.1) • (b p.1).coord p.2.1.2
  have hF (p) : F p ≠ 0 := fun h => hz p.1 p.2 (LinearMap.congr_fun h z)
  have hG (p) : G p ≠ 0 := by
    intro h
    have he := LinearMap.congr_fun h (b p.1 p.2.1.1)
    exact hz p.1 p.2.1.2 (by simpa [G,Basis.coord_apply,Basis.repr_self,Finsupp.single_apply,p.2.property] using he)
  have dense := l98_dense (Sum.elim F G) (fun p => by cases p with
    | inl p => exact hF p
    | inr p => exact hG p)
  obtain ⟨u,hu,hU⟩ := dense.exists_mem_open hopen ⟨d,hd⟩
  let r (a : B) (i : ↥(s a)) := -(b a).repr u i / (b a).repr z i
  have hn a i : r a i ≠ 0 := div_ne_zero (neg_ne_zero.mpr (hu (Sum.inl ⟨a,i⟩))) (hz a i)
  have hinj (a) : Function.Injective (r a) := by
    intro i j hh
    by_contra ne
    have H := hu (Sum.inr ⟨a,⟨(i,j),ne⟩⟩)
    apply H
    have eq := (div_eq_div_iff (hz a i) (hz a j)).mp hh
    change (b a).repr z j * (b a).repr u i - (b a).repr z i * (b a).repr u j = 0
    linarith
  have coord (a) (i : ↥(s a)) (t : ℝ) :
      (b a).repr (u + t • z) i = (t-r a i)*(b a).repr z i := by
    simp [r,sub_mul,div_mul_cancel₀ _ (hz a i)]
    ring
  let hit (q : Finset J) := ∃ t : ℝ, 0 < t ∧ l98_face g q (u+t • z)
  have event (a) (i : ↥(s a)) :
      (0 < r a i ∧ ∀ j, j ≠ i → 0 < (r a i - r a j)*(b a).repr z j) ↔ hit ((s a).erase i.val) := by
    constructor
    · rintro ⟨hp,hh⟩
      exact ⟨r a i,hp,(l98_face_iff g _ (b a) (hb a) i _).mpr
        ⟨by rw [coord,sub_self,zero_mul],fun j hj => (coord a j _).symm ▸ hh j hj⟩⟩
    · rintro ⟨t,ht,hf⟩
      obtain ⟨hi,hj⟩ := (l98_face_iff g _ (b a) (hb a) i _).mp hf
      rw [coord] at hi
      have he := sub_eq_zero.mp ((mul_eq_zero.mp hi).resolve_right (hz a i))
      subst t
      exact ⟨ht,fun j h => coord a j _ ▸ hj j h⟩
  apply odd
  rw [← cycle (fun q => l98_bit (hit q))]
  apply sum_congr rfl
  intro a _
  have ray := l98_ray (r a) (fun i => (b a).repr z i) (hz a) (hinj a) (hn a)
  obtain ⟨i,hi⟩ := hU a
  have neg : ¬ ∀ i, 0 < (0-r a i)*(b a).repr z i := fun h => hi.not_gt (by
    simpa only [← coord,zero_smul,add_zero] using h i)
  simpa only [event,l98_bit,if_neg neg,sub_zero] using ray
end

section
variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I]

private theorem vcd_expose {C : Set E} (hc : Convex ℝ C) (x : I → E)
    (y : Set I → E) (h : ∀ i s, y s + x i ∈ C ↔ i ∈ s)
    (s : Set I) (p : I) (hp : p ∉ s) :
    ∃ f : E →ₗ[ℝ] ℝ, ∀ t : Set I, ∀ q ∈ t, f (y s + x p) < f (y t + x q) := by
  classical
  let A := Set.range fun a : {a : Set I × I // a.2 ∈ a.1} => y a.1.1 + x a.1.2
  have hA : A ⊆ C := by
    rintro _ ⟨a,rfl⟩
    exact (h _ _).mpr a.2
  obtain ⟨f, c, hl, hr⟩ := geometric_hahn_banach_point_closed
    (convex_convexHull ℝ A) ((Set.finite_range _).isClosed_convexHull ℝ)
    (fun hm => hp ((h _ _).mp (convexHull_min hA hc hm)))
  refine ⟨f.toLinearMap, fun t q hq => hl.trans (hr _ (subset_convexHull ℝ A ?_))⟩
  exact ⟨⟨(t,q),hq⟩, rfl⟩

private theorem vcd_vertex {C : Set E} (hc : Convex ℝ C) (x : I → E)
    (y : Set I → E) (h : ∀ i s, y s + x i ∈ C ↔ i ∈ s) (p : I) :
    ∃ f : E →ₗ[ℝ] ℝ, ∀ q ≠ p, f (x p) < f (x q) := by
  let s : Set I := {q | q ≠ p}
  obtain ⟨f,hf⟩ := vcd_expose hc x y h s p (fun hn => hn rfl)
  exact ⟨f, fun q hq => by simpa only [map_add, add_lt_add_iff_left] using hf s q hq⟩

private theorem vcd_direction {C : Set E} (hc : Convex ℝ C) (x : I → E)
    (y : Set I → E) (h : ∀ i s, y s + x i ∈ C ↔ i ∈ s)
    {s t : Set I} {p : I} (hp : p ∉ s) (hq : p ∈ t) :
    ∃ f : E →ₗ[ℝ] ℝ, f (y s - y t) < 0 ∧ ∀ q ∈ s, 0 < f (x q - x p) := by
  obtain ⟨f,hf⟩ := vcd_expose hc x y h s p hp
  have hv := hf t p hq
  simp only [map_add, add_lt_add_iff_right] at hv
  refine ⟨f, by simpa only [map_sub, sub_neg] using hv, fun q hq => ?_⟩
  simpa only [map_add, add_lt_add_iff_left, map_sub, sub_pos] using hf s q hq

private theorem vcd_eval_nonneg {J : Type*} [Fintype J] (z w : J → ℝ) (p : J)
    (hs : ∑ i, w i = 0) (hw : ∀ i ≠ p, 0 ≤ w i)
    (hz : ∀ i, 0 < w i → z p ≤ z i) : 0 ≤ ∑ i, w i * z i := by
  have he : ∑ i, w i * (z i - z p) = ∑ i, w i * z i := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hs, zero_mul, sub_zero]
  rw [← he]
  apply sum_nonneg
  intro i _
  by_cases hi : i = p
  · simp [hi]
  by_cases h0 : w i = 0
  · simp [h0]
  exact mul_nonneg (hw i hi) (sub_nonneg.mpr (hz i (lt_of_le_of_ne (hw i hi) (Ne.symm h0))))

private theorem vcd_strict_vertex {J : Type*} [Fintype J] (z w : J → ℝ) (p : J)
    (hs : ∑ i, w i = 0) (hw : ∀ i ≠ p, 0 ≤ w i)
    (hz : ∀ i ≠ p, z p < z i) (he : ∑ i, w i * z i = 0) : ∀ i, w i = 0 := by
  classical
  have hterm (i) : 0 ≤ w i * (z i - z p) := by
    by_cases h : i = p
    · simp [h]
    exact mul_nonneg (hw i h) (sub_nonneg.mpr (hz i h).le)
  have hsum : ∑ i, w i * (z i - z p) = 0 := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hs, he, zero_mul, sub_zero]
  have hv (i) (hi : i ≠ p) : w i = 0 :=
    (mul_eq_zero.mp (congrFun ((Fintype.sum_eq_zero_iff_of_nonneg hterm).mp hsum) i)).resolve_right
      (sub_ne_zero.mpr (hz i hi).ne')
  intro i
  by_cases hi : i = p
  · subst i
    rwa [sum_eq_single p (fun j _ hj => hv j hj) (by simp)] at hs
  exact hv i hi

section
variable {K J : Type*} [Fintype K] [Fintype J] [DecidableEq K]
omit [Fintype J] in
private theorem vcd_edge {D : Type*} [AddCommGroup D] (x : K → J → D) (p : K → J) (k : K) (j : J) :
    (∑ l, x l (Function.update p k j l)) - ∑ l, x l (p l) = x k j - x k (p k) := by
  rw [← sum_sub_distrib]
  rw [sum_eq_single k]
  · simp
  · intro l _ hl
    simp [Function.update_of_ne hl]
  · simp

omit [DecidableEq K] in
private theorem vcd_grid_zero (x : K → J → E) (w : K → J → ℝ)
    (hs : ∀ k, ∑ j, w k j = 0) (he : ∑ k, ∑ j, w k j • x k j = 0)
    (p : K → J) (hw : ∀ k i, i ≠ p k → 0 ≤ w k i)
    (f : E →ₗ[ℝ] ℝ) (hf : ∀ k j, j ≠ p k → f (x k (p k)) < f (x k j)) :
    ∀ k j, w k j = 0 := by
  have hsum : ∑ k, ∑ j, w k j * f (x k j) = 0 := by simpa using congrArg f he
  have hn (k) : 0 ≤ ∑ j, w k j * f (x k j) := by
    apply vcd_eval_nonneg _ _ (p k) (hs k) (hw k)
    intro i _
    by_cases h : i = p k
    · simp [h]
    exact (hf k i h).le
  have hh := (sum_eq_zero_iff_of_nonneg (fun k _ => hn k)).mp hsum
  exact fun k => vcd_strict_vertex _ _ (p k) (hs k) (hw k) (hf k) (hh k (mem_univ k))

omit [DecidableEq K] in
private theorem vcd_grid_forbid (x : K → J → E) (w : K → J → ℝ)
    (hs : ∀ k, ∑ j, w k j = 0) {d : E} (he : ∑ k, ∑ j, w k j • x k j = d)
    (p : K → J) (hw : ∀ k i, i ≠ p k → 0 ≤ w k i)
    (f : E →ₗ[ℝ] ℝ) (hf : f d < 0)
    (hpos : ∀ k j, 0 < w k j → f (x k (p k)) ≤ f (x k j)) : False := by
  apply hf.not_ge
  rw [← he]
  simp only [map_sum, map_smul, smul_eq_mul]
  exact sum_nonneg fun k _ => vcd_eval_nonneg _ _ (p k) (hs k) (hw k) (hpos k)

private theorem vcd_grid_vertex {C : Set E} (hc : Convex ℝ C) (x : K → J → E)
    (y : Set (K → J) → E) (h : ∀ i s, y s + ∑ k, x k (i k) ∈ C ↔ i ∈ s)
    (p : K → J) : ∃ f : E →ₗ[ℝ] ℝ, ∀ k j, j ≠ p k → f (x k (p k)) < f (x k j) := by
  obtain ⟨f,hf⟩ := vcd_vertex hc _ y h p
  refine ⟨f, fun k j hj => ?_⟩
  have hu : Function.update p k j ≠ p := fun hh => hj (by simpa using congrFun hh k)
  have hh := sub_pos.mpr (hf _ hu)
  rwa [← map_sub, vcd_edge, map_sub, sub_pos] at hh


end

private theorem vcd_three (w : Fin 3 → ℝ) :
    (∃ p, ∀ i ≠ p, 0 ≤ w i) ∨ (∃ p, ∀ i ≠ p, w i ≤ 0) := by
  simp only [Fin.forall_fin_succ, Fin.exists_fin_succ]
  simp
  grind

private theorem vcd_three_zero (w : Fin 3 → ℝ) (hs : ∑ i, w i = 0) (j : Fin 3) (hj : w j = 0) :
    (∃ p, ∀ i ≠ p, 0 ≤ w i) ∧ (∃ p, ∀ i ≠ p, w i ≤ 0) := by
  simp [Fin.sum_univ_succ] at hs
  simp only [Fin.forall_fin_succ, Fin.exists_fin_succ]
  fin_cases j <;> simp_all <;> grind

end

section
variable {K : Type*} [Fintype K] [DecidableEq K]
private abbrev Row (K : Type*) := Bool ⊕ K
private abbrev Point (K : Type*) := Row K → Fin 3
/-- The doubled distinguished row, the omitted point of its partner, and one omission per other row. -/
private abbrev Shape (K : Type*) := Bool × Fin 3 × (K → Fin 3)

private def supported (q : Shape K) (k : Row K) (j : Fin 3) : Prop :=
  match k with
  | .inl b => b = q.1 ∨ j ≠ q.2.1
  | .inr l => j ≠ q.2.2 l

private def legal (q : Shape K) (m : Point K) : Prop := ∀ k, supported q k (m k)

private noncomputable def rays (q : Shape K) (m : Point K) : Finset (Row K × Fin 3) := by
  classical
  exact univ.filter fun u => u.2 ≠ m u.1 ∧ supported q u.1 u.2

omit [DecidableEq K] in
private theorem mem_rays {q : Shape K} {m : Point K} {k j} :
    (k,j) ∈ rays q m ↔ j ≠ m k ∧ supported q k j := by classical simp [rays]

private def altShape (q : Shape K) (u : Row K × Fin 3) : Shape K :=
  match u.1 with
  | .inl b => (if b = q.1 then !q.1 else q.1, u.2,q.2.2)
  | .inr k => (q.1,q.2.1,Function.update q.2.2 k u.2)

private def altRay (q : Shape K) (u : Row K × Fin 3) : Row K × Fin 3 :=
  match u.1 with
  | .inl _ => (.inl (!q.1),q.2.1)
  | .inr k => (.inr k,q.2.2 k)

/-- Swap the two basis cones incident to the ridge obtained by deleting one generator. -/
private theorem l98_pair (q : Shape K) (m : Point K) (hm : legal q m)
    (u : Row K × Fin 3) (hu : u ∈ rays q m) :
    let q' := altShape q u
    let u' := altRay q u
    legal q' m ∧ u' ∈ rays q' m ∧ q' ≠ q ∧
      altShape q' u' = q ∧ altRay q' u' = u ∧
      (rays q' m).erase u' = (rays q m).erase u := by
  classical
  rcases q with ⟨b,j,o⟩
  rcases u with ⟨c,h⟩
  have hleg := hm
  change ∀ k, supported _ k _ at hleg
  obtain ⟨hne,hs⟩ := mem_rays.mp hu
  cases c with
  | inl a =>
    have done (b a : Bool) (hn : h ≠ m (.inl a))
        (hs : a = b ∨ h ≠ j) (hm : m (.inl (!b)) ≠ j)
        (hh : ∀ k, m (.inr k) ≠ o k) :
        let q : Shape K := (b,j,o)
        let u : Row K × Fin 3 := (.inl a,h)
        let q' := altShape q u
        let u' := altRay q u
        legal q' m ∧ u' ∈ rays q' m ∧ q' ≠ q ∧
          altShape q' u' = q ∧ altRay q' u' = u ∧
          (rays q' m).erase u' = (rays q m).erase u := by
      cases a <;> cases b <;> dsimp only [altShape,altRay]
      all_goals refine ⟨?_,?_,?_,?_,?_,?_⟩
      all_goals try (solve | simp_all [legal,supported,mem_rays,Sum.forall,Bool.forall_bool] <;> grind)
      all_goals
        ext ⟨k,i⟩
        cases k with
        | inl k => cases k <;> simp [mem_erase,mem_rays,supported] <;> grind
        | inr k => simp [mem_erase,mem_rays,supported]
    exact done b a hne hs (by simpa [supported] using hleg (.inl (!b)))
      (fun k => hleg (.inr k))
  | inr k =>
    have hk : m (.inr k) ≠ o k := hleg (.inr k)
    have hs' : h ≠ o k := hs
    dsimp only [altShape,altRay]
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · intro r
      cases r with
      | inl a => exact hleg (.inl a)
      | inr l =>
        by_cases he : l = k
        · subst l
          simpa [supported] using hne.symm
        · simpa [supported,Function.update_of_ne he] using hleg (.inr l)
    · exact mem_rays.mpr ⟨hk.symm,by simpa [supported] using hs'.symm⟩
    · intro he
      exact hs' (by simpa using congrArg (fun (q : Shape K) => q.2.2 k) he)
    · simp
    · simp
    · ext ⟨r,i⟩
      cases r with
      | inl a => simp [mem_rays,mem_erase,supported]
      | inr l =>
        by_cases he : l = k
        · subst l
          simp [mem_rays,mem_erase,supported]
          tauto
        · simp [mem_rays,mem_erase,supported,he]

end

section
open Module
variable {K E : Type*} [Fintype K] [DecidableEq K] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
private abbrev LegalShape (m : Point K) := {q : Shape K // legal q m}

private noncomputable instance (m : Point K) : Fintype (LegalShape m) := Fintype.ofFinite _

private theorem l98_cycle (m : Point K) (f : Finset (Row K × Fin 3) → ZMod 2) :
    ∑ q : LegalShape m, ∑ i : ↥(rays q.val m), f ((rays q.val m).erase i.val) = 0 := by
  classical
  let D := Σ q : LegalShape m, ↥(rays q.val m)
  let data (a : D) := l98_pair a.1.val m a.1.property a.2.val a.2.property
  let next (a : D) : D := ⟨⟨_,(data a).1⟩,⟨_,(data a).2.1⟩⟩
  let face (a : D) := (rays a.1.val m).erase a.2.val
  change ∑ q, ∑ i, f (face ⟨q,i⟩) = 0
  rw [← Fintype.sum_sigma']
  apply Finset.sum_ninvolution next
  · intro a
    change f (face a) + f ((rays _ m).erase _) = 0
    rw [(data a).2.2.2.2.2]
    exact CharTwo.add_self_eq_zero _
  · intro a _ eq
    exact (data a).2.2.1 (congrArg (fun t : D => t.1.val) eq)
  · simp
  · intro a
    apply Sigma.ext (Subtype.ext (data a).2.2.2.1)
    exact (Subtype.heq_iff_coe_eq (fun u => by change u ∈ rays (altShape (altShape a.1.val a.2.val) (altRay a.1.val a.2.val)) m ↔ _; rw [(data a).2.2.2.1])).mpr (data a).2.2.2.2.1

private def negRow (b : Bool) (k : Row K) : Bool := b && (match k with | .inl t => t | .inr _ => false)
private def signVal (b : Bool) (k : Row K) : ℝ := if negRow b k then -1 else 1
private def generator (x : Row K → Fin 3 → E) (b : Bool) (m : Point K) (p : Row K × Fin 3) : E :=
  signVal b p.1 • (x p.1 p.2 - x p.1 (m p.1))

private noncomputable def extend98 {q : Shape K} {m : Point K} (a : ↥(rays q m) → ℝ)
    (k : Row K) (j : Fin 3) : ℝ := if h : (k,j) ∈ rays q m then a ⟨_,h⟩ else 0
private noncomputable def weights {q : Shape K} {m : Point K} (b : Bool)
    (a : ↥(rays q m) → ℝ) (k : Row K) (j : Fin 3) : ℝ :=
  signVal b k * extend98 a k j - (if j = m k then ∑ l, signVal b k * extend98 a k l else 0)

private theorem weights_sum {q : Shape K} {m : Point K} (b : Bool) (a : ↥(rays q m) → ℝ) (k) :
    ∑ j, weights b a k j = 0 := by classical simp [weights,sum_sub_distrib]

private theorem weights_supp {q : Shape K} {m : Point K} (hm : legal q m)
    (b : Bool) (a : ↥(rays q m) → ℝ) (k j) (hj : ¬ supported q k j) :
    weights b a k j = 0 := by
  classical
  have hn : j ≠ m k := fun h => hj (h ▸ hm k)
  have h' : (k,j) ∉ rays q m := fun h => hj (mem_rays.mp h).2
  simp [weights,hn,extend98,h']

omit [FiniteDimensional ℝ E] in
private theorem weights_eval (x : Row K → Fin 3 → E) {q : Shape K} {m : Point K}
    (b : Bool) (a : ↥(rays q m) → ℝ) :
    ∑ k, ∑ j, weights b a k j • x k j = ∑ i, a i • generator x b m i := by
  classical
  have row (k : Row K) : ∑ j, weights b a k j • x k j =
      ∑ j, extend98 a k j • generator x b m (k,j) := by
    simp [weights,generator,sub_smul,ite_smul,sum_sub_distrib,smul_sub,smul_smul,sum_smul,
      mul_comm]
  simp_rw [row]
  rw [← Fintype.sum_prod_type']
  let f (p : Row K × Fin 3) := extend98 a p.1 p.2 • generator x b m p
  change ∑ p, f p = _
  rw [← Finset.sum_subset (s₁ := rays q m) (subset_univ _) (fun p _ hp => ?_)]
  · rw [← (rays q m).sum_attach f]
    apply sum_congr (Finset.attach_eq_univ) (fun i _ => ?_)
    simp [f,extend98,i.property]
  · rcases p with ⟨k,j⟩
    simp [f,extend98,hp]

omit [FiniteDimensional ℝ E] in
private theorem l98_null {C : Set E} (hc : Convex ℝ C) (x : Row K → Fin 3 → E)
    (y : Set (Point K) → E) (h : ∀ i s, y s + ∑ k, x k (i k) ∈ C ↔ i ∈ s)
    (q : Shape K) (w : Row K → Fin 3 → ℝ) (hs : ∀ k, ∑ j, w k j = 0)
    (h0 : ∀ k j, ¬ supported q k j → w k j = 0)
    (he : ∑ k, ∑ j, w k j • x k j = 0) : ∀ k j, w k j = 0 := by
  have hsing (k : Row K) (hk : k ≠ .inl q.1) : ∃ j, w k j = 0 := by
    cases k with
    | inl b => exact ⟨q.2.1,h0 _ _ (by simpa [supported] using hk)⟩
    | inr l => exact ⟨q.2.2 l,h0 _ _ (by simp [supported])⟩
  have one (v : Row K → Fin 3 → ℝ) (vs : ∀ k, ∑ j, v k j = 0)
      (ve : ∑ k, ∑ j, v k j • x k j = 0) (hh : ∀ k, ∃ p, ∀ j ≠ p, 0 ≤ v k j) :
      ∀ k j, v k j = 0 := by
    choose p hp using hh
    obtain ⟨f,hf⟩ := vcd_grid_vertex hc x y h p
    exact vcd_grid_zero x v vs ve p hp f hf
  have both (k : Row K) (hk : k ≠ .inl q.1) : (∃ p, ∀ j ≠ p, 0 ≤ w k j) ∧ (∃ p, ∀ j ≠ p, w k j ≤ 0) := by
    obtain ⟨j,hj⟩ := hsing k hk
    exact vcd_three_zero (w k) (hs k) j hj
  rcases vcd_three (w (.inl q.1)) with plus | minus
  · apply one w hs he
    intro k
    by_cases e : k = .inl q.1
    · exact e ▸ plus
    · exact (both k e).1
  · have nn := one (fun k j => -w k j) (by simp [hs]) (by simp [he]) (fun k => by
      have hh : ∃ p, ∀ j ≠ p, w k j ≤ 0 := by
        by_cases e : k = .inl q.1
        · exact e ▸ minus
        · exact (both k e).2
      simpa using hh)
    simpa using nn

private theorem l98_size (q : Shape K) (m : Point K) (hm : legal q m) :
    (rays q m).card = Fintype.card K + 3 := by
  classical
  have one (i j : Fin 3) (h : i ≠ j) :
      (∑ l : Fin 3, if l ≠ i ∧ l ≠ j then 1 else 0 : ℕ) = 1 := by
    fin_cases i <;> fin_cases j <;> first | contradiction | decide
  have two (i : Fin 3) :
      (∑ l : Fin 3, if l ≠ i then 1 else 0 : ℕ) = 2 := by fin_cases i <;> decide
  have count (k : Row K) : (∑ j : Fin 3, if j ≠ m k ∧ supported q k j then 1 else 0 : ℕ) =
      if k = .inl q.1 then 2 else 1 := by
    cases k with
    | inl a =>
      by_cases e : a = q.1
      · simpa only [supported,e,true_or,and_true,if_pos, Sum.inl.injEq] using two (m (.inl a))
      · have hh : m (.inl a) ≠ q.2.1 := (hm (.inl a)).resolve_left e
        simpa only [supported,e,false_or,Sum.inl.injEq,if_false] using one _ _ hh
    | inr k =>
      have eqP (j : Fin 3) : supported q (.inr k) j ↔ j ≠ q.2.2 k := Iff.rfl
      simp_rw [eqP]
      exact one _ _ (hm (.inr k))
  simp only [rays,card_filter,Fintype.sum_prod_type,count,Fintype.sum_sum_type,Fintype.sum_bool]
  cases e : q.1 <;> simp <;> omega

private theorem l98_bases {C : Set E} (hc : Convex ℝ C) (x : Row K → Fin 3 → E)
    (y : Set (Point K) → E) (h : ∀ i s, y s + ∑ k, x k (i k) ∈ C ↔ i ∈ s)
    (hd : Module.finrank ℝ E = Fintype.card K + 3) (q : Shape K) (m : Point K)
    (hm : legal q m) (b : Bool) :
    ∃ bas : Basis (↥(rays q m)) ℝ E, ∀ i, bas i = generator x b m i := by
  classical
  let g (i : ↥(rays q m)) := generator x b m i
  have li : LinearIndependent ℝ g := by
    apply Fintype.linearIndependent_iff.mpr
    intro a he i
    have hw := l98_null hc x y h q (weights b a) (weights_sum b a) (weights_supp hm b a)
      ((weights_eval x b a).trans he) i.val.1 i.val.2
    have hi := mem_rays.mp i.property
    cases hsign : negRow b i.val.1 <;> simpa [weights,hi.1,extend98,i.property,signVal,hsign] using hw
  let bas := basisOfLinearIndependentOfCardEqFinrank' g li (by simpa [hd] using l98_size q m hm)
  exact ⟨bas,fun i => congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _) i⟩
end

section
variable {K : Type*} [Fintype K] [DecidableEq K]

private def accept98 (P : Fin 3 → Prop) (v : Fin 3 → ℝ) (b : Bool) (m : Fin 3) : Prop :=
  P m ∧ ∀ j ≠ m, P j → if b then v j < 0 else 0 < v j

private noncomputable def nAccept (P : Fin 3 → Prop) (v : Fin 3 → ℝ) (b : Bool) : ZMod 2 :=
  ∑ m, l98_bit (accept98 P v b m)

private theorem twoAccept (v : Fin 3 → ℝ) (i : Fin 3) (hs : ∑ j, v j = 0)
    (hz : v i = 0) (hn : ∀ j ≠ i, v j ≠ 0) (b : Bool) : nAccept (· ≠ i) v b = 1 := by
  simp only [Fin.sum_univ_succ, Fin.isValue, Fin.succ_zero_eq_one,Fin.succ_one_eq_two,
    Finset.univ_eq_empty,Finset.sum_empty,add_zero] at hs
  simp only [nAccept,Fin.sum_univ_succ]
  fin_cases i <;> cases b <;> simp_all [accept98,l98_bit,Fin.forall_fin_succ] <;>
    split_ifs <;> first | decide | exfalso; grind

private theorem threeAccept (v : Fin 3 → ℝ) (hs : ∑ j, v j = 0) (hn : ∀ j, v j ≠ 0) :
    nAccept (fun _ => True) v false + nAccept (fun _ => True) v true = 1 := by
  simp [Fin.sum_univ_succ] at hs
  have aux (a b c : ℝ) (h : a+b+c=0) (an : a ≠ 0) (bn : b ≠ 0) (cn : c ≠ 0) :
      nAccept (fun _ => True) ![a,b,c] false + nAccept (fun _ => True) ![a,b,c] true = 1 := by
    simp only [nAccept,Fin.sum_univ_succ]
    rcases lt_or_gt_of_ne an with ha | ha <;> rcases lt_or_gt_of_ne bn with hb | hb <;>
      rcases lt_or_gt_of_ne cn with hc | hc <;>
      first | exfalso; linarith | simp [accept98,l98_bit,Fin.forall_fin_succ,
        ha,hb,hc,ha.not_gt,hb.not_gt,hc.not_gt]
  have he : ![v 0,v 1,v 2] = v := by ext i; fin_cases i <;> rfl
  simpa only [he] using aux (v 0) (v 1) (v 2) (by linarith) (hn _) (hn _) (hn _)

private noncomputable def good98 (c : Shape K → Row K → Fin 3 → ℝ) (q : Shape K) (b : Bool)
    (m : Point K) : Prop := ∀ k, accept98 (supported q k) (c q k) (negRow b k) (m k)

/-- Flipping the sign of one distinguished row changes the total count by an odd number. -/
private theorem l98_oddChoice (c : Shape K → Row K → Fin 3 → ℝ)
    (hs : ∀ q k, ∑ j, c q k j = 0)
    (hn : ∀ q k j, c q k j ≠ 0 ↔ supported q k j) :
    ∃ b m, ∑ q : Shape K, l98_bit (good98 c q b m) ≠ 0 := by
  classical
  let full (q : Shape K) (b : Bool) := nAccept (fun _ => True) (c q (.inl q.1)) (negRow b (Sum.inl q.1 : Row K))
  have count (q : Shape K) (b : Bool) :
      ∑ m : Point K, l98_bit (good98 c q b m) = full q b := by
    let R (k : Row K) := nAccept (supported q k) (c q k) (negRow b k)
    have fact : ∑ m : Point K, l98_bit (good98 c q b m) = ∏ k, R k := by
      unfold R nAccept
      rw [Fintype.prod_sum]
      apply sum_congr rfl
      intro m _
      simp [good98,l98_bit,Fintype.prod_ite_zero]
    rw [fact,Finset.prod_eq_single (.inl q.1)]
    · apply congrArg (fun P => nAccept P (c q (.inl q.1)) (negRow b (Sum.inl q.1 : Row K)))
      funext j
      simp [supported]
    · intro k _ ne
      obtain ⟨i,hi⟩ : ∃ i, ∀ j, supported q k j ↔ j ≠ i := by
        cases k with
        | inl a => exact ⟨q.2.1, fun j => by simpa [supported] using
            (or_iff_right (show a ≠ q.1 from fun h => ne (congrArg Sum.inl h)))⟩
        | inr l => exact ⟨q.2.2 l, fun _ => Iff.rfl⟩
      have hp : supported q k = (· ≠ i) := funext fun j => propext (hi j)
      unfold R
      rw [hp]
      apply twoAccept _ _ (hs q k)
      · by_contra nz
        exact (hi i).mp ((hn _ _ _).mp nz) rfl
      · exact fun j hj => (hn _ _ _).mpr ((hi j).mpr hj)
    · simp
  have add (q : Shape K) : full q false + full q true = if q.1 then 1 else 0 := by
    rcases q with ⟨p,j,o⟩
    cases p
    · simp [full,negRow,CharTwo.add_self_eq_zero]
    · simpa [full,negRow] using threeAccept (c (true,j,o) (.inl true))
        (hs _ _) (fun i => (hn _ _ _).mpr (by simp [supported]))
  by_contra! no
  have zero (b : Bool) : ∑ q : Shape K, full q b = 0 := by
    simp_rw [← count]
    rw [sum_comm]
    exact sum_eq_zero fun m _ => no b m
  have H : (∑ q : Shape K, (if q.1 then 1 else 0 : ZMod 2)) = 0 := by
    simp only [← add,sum_add_distrib,zero,add_zero]
  rw [Fintype.sum_prod_type, Fintype.sum_bool] at H
  have hh : (3 : ZMod 2) = 1 := by decide
  simp [hh] at H
end

section
open Module
variable {K E : Type*} [Fintype K] [DecidableEq K] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

omit [Fintype K] [DecidableEq K] in
private theorem canAvoid (q : Shape K) (j : Fin 3) : ∃ m : Point K, legal q m ∧ ∀ k, m k ≠ j := by
  classical
  have pick (i l : Fin 3) : ∃ a : Fin 3, a ≠ i ∧ a ≠ l := by fin_cases i <;> fin_cases l <;> decide
  have hi (k : Row K) : ∃ a, supported q k a ∧ a ≠ j := by
    cases k with
    | inl b =>
      obtain ⟨a,ha,hl⟩ := pick q.2.1 j
      exact ⟨a,Or.inr ha,hl⟩
    | inr k => exact pick _ _
  choose m hm hn using hi
  exact ⟨m,hm,hn⟩

/-- One choice of row signs and middles covers every translation difference. -/
private theorem l98_geom {C : Set E} (hc : Convex ℝ C) (x : Row K → Fin 3 → E)
    (y : Set (Point K) → E) (h : ∀ i s, y s + ∑ k, x k (i k) ∈ C ↔ i ∈ s)
    (hd : Module.finrank ℝ E = Fintype.card K + 3) :
    ∃ b m, ∀ d : E, ∃ (q : Shape K) (a : ↥(rays q m) → ℝ), legal q m ∧
      (∀ i, 0 ≤ a i) ∧ ∑ i, a i • generator x b m i = d := by
  classical
  have bases (b : Bool) (m : Point K) (q : LegalShape m) :=
    l98_bases hc x y h hd q.val m q.property b
  choose bas hbas using bases
  let D := Σ p : Bool × Point K, Σ q : LegalShape p.2, ↥(rays q.val p.2)
  let F (p : D) := (bas p.1.1 p.1.2 p.2.1).coord p.2.2
  have hF (p : D) : F p ≠ 0 := by
    intro e
    have he := LinearMap.congr_fun e (bas p.1.1 p.1.2 p.2.1 p.2.2)
    simp [F,Basis.coord_apply,Basis.repr_self] at he
  obtain ⟨z,hz⟩ := (l98_dense F hF).nonempty
  have hh (b m q i) : (bas b m q).repr z i ≠ 0 := hz ⟨(b,m),q,i⟩
  let w (b : Bool) (m : Point K) (q : LegalShape m) := weights b (fun i => (bas b m q).repr z i)
  have ev (b m q) : ∑ k, ∑ j, w b m q k j • x k j = z := by
    rw [show (∑ k, ∑ j, w b m q k j • x k j) = _ from weights_eval x b _]
    simpa only [hbas] using (bas b m q).sum_repr z
  choose mid hm _ using fun q : Shape K => canAvoid q 0
  let c (q : Shape K) := w false (mid q) ⟨q,hm q⟩
  have cs (q k) : ∑ j, c q k j = 0 := weights_sum _ _ _
  have cw (b m) (q : LegalShape m) (k j) : c q.val k j = w b m q k j := by
    apply sub_eq_zero.mp
    apply l98_null hc x y h q.val (fun l i => c q.val l i - w b m q l i)
    · intro l
      simp only [sum_sub_distrib,cs,w,weights_sum,sub_self]
    · intro l i hi
      exact sub_eq_zero.mpr ((weights_supp (hm q.val) false _ l i hi).trans
        (weights_supp q.property b _ l i hi).symm)
    · simp only [sub_smul,sum_sub_distrib,c,ev,sub_self]
  have cr (b m) (q : LegalShape m) (i : ↥(rays q.val m)) :
      c q.val i.val.1 i.val.2 = signVal b i.val.1 * (bas b m q).repr z i := by
    rw [cw b m q]
    simp [w,weights,(mem_rays.mp i.property).1,extend98,i.property]
  have cn (q k j) : c q k j ≠ 0 ↔ supported q k j := by
    constructor
    · intro hn
      by_contra no
      exact hn (weights_supp (hm q) false _ _ _ no)
    · intro hj
      obtain ⟨m,hm,ha⟩ := canAvoid q j
      let v : LegalShape m := ⟨q,hm⟩
      let i : ↥(rays q m) := ⟨(k,j),mem_rays.mpr ⟨(ha k).symm,hj⟩⟩
      change c v.val i.val.1 i.val.2 ≠ 0
      rw [cr false m v i]
      simpa [signVal,negRow] using hh false m v i
  obtain ⟨b,m,hodd⟩ := l98_oddChoice c cs cn
  have same (q : LegalShape m) :
      good98 c q.val b m ↔ ∀ i, 0 < (bas b m q).repr z i := by
    constructor
    · intro H i
      have hi := mem_rays.mp i.property
      have hval := (H i.val.1).2 i.val.2 hi.1 hi.2
      rw [cr b m q i] at hval
      cases hh' : negRow b i.val.1 <;> simpa [hh',signVal] using hval
    · intro H k
      refine ⟨q.property k,fun j hj hs => ?_⟩
      let i : ↥(rays q.val m) := ⟨(k,j),mem_rays.mpr ⟨hj,hs⟩⟩
      have eq := cr b m q i
      change c q.val k j = signVal b k * (bas b m q).repr z i at eq
      rw [eq]
      cases hh' : negRow b k <;> simpa [hh',signVal] using H i
  have odd : ∑ q : LegalShape m, l98_bit (∀ i, 0 < (bas b m q).repr z i) ≠ 0 := by
    intro zero
    apply hodd
    let f (q : Shape K) := l98_bit (good98 c q b m)
    have equal : ∑ q : LegalShape m, f q.val = ∑ q : Shape K, f q := calc
      _ = ∑ q ∈ univ.filter (fun q : Shape K => legal q m), f q :=
        (Finset.sum_subtype _ (by simp) f).symm
      _ = _ := sum_subset (filter_subset _ _) (fun q _ hn => by
        have nl : ¬ legal q m := fun hh => hn (mem_filter.mpr ⟨mem_univ _,hh⟩)
        exact if_neg (fun h => nl fun k => (h k).1))
    change ∑ q, f q = 0
    rw [← equal]
    simpa only [f,same] using zero
  refine ⟨b,m,fun d => ?_⟩
  obtain ⟨q,hq⟩ := l98_cones_cover (generator x b m) (fun q : LegalShape m => rays q.val m)
    (bas b m) (hbas b m) (l98_cycle m) z (hh b m) odd d
  exact ⟨q.val, fun i => (bas b m q).repr d i,q.property,hq,by simpa only [hbas] using (bas b m q).sum_repr d⟩

private def pos98 (b : Bool) (m : Point K) (k : Row K) (j : Fin 3) : Prop :=
  if negRow b k then j = m k else j ≠ m k

omit [FiniteDimensional ℝ E] in
private theorem l98_obstruct {C : Set E} (hc : Convex ℝ C) (x : Row K → Fin 3 → E)
    (y : Set (Point K) → E) (h : ∀ i s, y s + ∑ k, x k (i k) ∈ C ↔ i ∈ s)
    (P : Row K → Fin 3 → Prop) (pol : ∀ k, ∃ j, ¬ P k j)
    (w : Row K → Fin 3 → ℝ) (hs : ∀ k, ∑ j, w k j = 0)
    (hp : ∀ k j, 0 < w k j → P k j) (hn : ∀ k j, w k j < 0 → ¬ P k j)
    (single : ∀ k, ∃ p, ∀ j ≠ p, 0 ≤ w k j)
    (e : ∑ k, ∑ j, w k j • x k j =
      y {p | ∃ k, P k (p k)} - y {p | ∃ k, ¬ P k (p k)}) : False := by
  classical
  have pick (k) : ∃ p, ¬ P k p ∧ ∀ j ≠ p, 0 ≤ w k j := by
    obtain ⟨p,hp'⟩ := single k
    by_cases hh : w k p < 0
    · exact ⟨p,hn k p hh,hp'⟩
    · obtain ⟨j,hj⟩ := pol k
      exact ⟨j,hj,fun i _ => by by_cases eq : i = p; subst i; exact le_of_not_gt hh; exact hp' i eq⟩
  choose p pn base using pick
  have pS : p ∉ {i : Point K | ∃ k, P k (i k)} := fun ⟨k,h⟩ => pn k h
  have pT : p ∈ {i : Point K | ∃ k, ¬ P k (i k)} := ⟨.inl false,pn _⟩
  obtain ⟨f,hfd,hf⟩ := vcd_direction hc (fun p => ∑ k, x k (p k)) y h pS pT
  apply vcd_grid_forbid x w hs e p base f hfd
  intro k j hj
  have H := hf (Function.update p k j) ⟨k,by simpa using hp k j hj⟩
  rw [vcd_edge,map_sub,sub_pos] at H
  exact H.le

private theorem l98_grid {C : Set E} (hc : Convex ℝ C) (x : Row K → Fin 3 → E)
    (y : Set (Point K) → E) (h : ∀ i s, y s + ∑ k, x k (i k) ∈ C ↔ i ∈ s)
    (hd : Module.finrank ℝ E = Fintype.card K + 3) : False := by
  classical
  obtain ⟨b,m,cover⟩ := l98_geom hc x y h hd
  let P := pos98 b m
  let S : Set (Point K) := {p | ∃ k, P k (p k)}
  let T : Set (Point K) := {p | ∃ k, ¬ P k (p k)}
  obtain ⟨q,a,hm,ha,he⟩ := cover (y S-y T)
  let w := weights b a
  have ws (k) : ∑ j, w k j = 0 := weights_sum _ _ _
  have we : ∑ k, ∑ j, w k j • x k j = y S-y T := (weights_eval x b a).trans he
  have both (k) : (∃ j, P k j) ∧ (∃ j, ¬ P k j) := by
    cases hh : negRow b k <;> simp [P,pos98,hh,exists_ne]
  have nn (k j) : 0 ≤ extend98 a k j := by unfold extend98; split; exact ha _; exact le_rfl
  have compat (k j) : (0 < w k j → P k j) ∧ (w k j < 0 → ¬ P k j) := by
    have sm : 0 ≤ ∑ l, extend98 a k l := sum_nonneg fun l _ => nn k l
    by_cases hj : j = m k
    · subst j
      have nm : (k,m k) ∉ rays q m := fun hi => (mem_rays.mp hi).1 rfl
      have ez : extend98 a k (m k) = 0 := dif_neg nm
      cases hh : negRow b k <;> simp [P,pos98,w,weights,signVal,hh,ez,sum_neg_distrib,sm]
    · cases hh : negRow b k <;> simp [P,pos98,w,weights,signVal,hh,hj,nn]
  have flex (k : Row K) (hk : k ≠ .inl q.1) :
      (∃ p, ∀ j ≠ p, 0 ≤ w k j) ∧ (∃ p, ∀ j ≠ p, w k j ≤ 0) := by
    obtain ⟨j,hj⟩ : ∃ j, ¬ supported q k j := by
      cases k with
      | inl s => exact ⟨q.2.1,by simpa [supported] using hk⟩
      | inr l => exact ⟨q.2.2 l,by simp [supported]⟩
    exact vcd_three_zero _ (ws k) _ (weights_supp hm b a k j hj)
  rcases vcd_three (w (.inl q.1)) with plus | minus
  · apply l98_obstruct hc x y h P (fun k => (both k).2) w ws
      (fun k j => (compat k j).1) (fun k j => (compat k j).2) _ we
    intro k
    by_cases hk : k = .inl q.1
    · exact hk ▸ plus
    · exact (flex k hk).1
  · apply l98_obstruct hc x y h (fun k j => ¬ P k j) (by simpa using fun k => (both k).1)
      (fun k j => -w k j) (by simp [ws])
      (fun k j hj => (compat k j).2 (neg_pos.mp hj))
      (fun k j hj => not_not.mpr ((compat k j).1 (neg_neg_iff_pos.mp hj)))
    · intro k
      have H : ∃ p, ∀ j ≠ p, w k j ≤ 0 := by
        by_cases hk : k = .inl q.1
        · exact hk ▸ minus
        · exact (flex k hk).2
      simpa using H
    · simp only [neg_smul,sum_neg_distrib,we,neg_sub,Classical.not_not,S,T]

/-- Every convex set in dimension n+1 has additive VCₙ dimension at most two for n at least two. -/
theorem vcd_all_two {n : ℕ} (hn : 2 ≤ n) {C : Set E}
    (hd : Module.finrank ℝ E = n + 1) (hc : Convex ℝ C) : HasAddVCNDimAtMost C n 2 := by
  classical
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  intro x y h
  let e : Row (Fin k) ≃ Fin (2+k) := Fintype.equivOfCardEq (by simp [Row])
  let p : Point (Fin k) ≃ (Fin (2+k) → Fin 3) := e.arrowCongr (Equiv.refl _)
  let X (r : Row (Fin k)) (j : Fin 3) := x (e r) j
  let Y (s : Set (Point (Fin k))) := y (p '' s)
  apply l98_grid hc X Y _ (by simp; omega)
  intro i s
  have sumEq : ∑ r, X r (i r) = ∑ r, x r (p i r) := by
    convert e.sum_comp (fun r => x r (p i r)) using 2 with r
    simp [X,p,Equiv.arrowCongr]
  change Y s + ∑ r, X r (i r) ∈ C ↔ i ∈ s
  rw [sumEq]
  exact (h (p i) (p '' s)).trans p.injective.mem_set_image

/-- The pinned uniform bound, including the planar case. -/
theorem hasAddVCNDimAtMost_n_two_of_convex_rn_add_one :
    ∀ ⦃n : ℕ⦄, n ≠ 0 → ∀ ⦃C : Set (EuclideanSpace ℝ (Fin (n + 1)))⦄,
      Convex ℝ C → HasAddVCNDimAtMost C n 3 := by
  intro n hn C hc
  rcases n with _ | n
  · contradiction
  rcases n with _ | n
  · exact hasAddVCNDimAtMost_one.mpr (OpenProofs.Lib.VCDimConvexCore.vcd_planar (by simp) hc)
  · exact HasAddVCNDimAtMost.mono (by decide : 2 ≤ 3) (vcd_all_two (by omega) (by simp) hc)

end


end OpenProofs.VCDimConvex
