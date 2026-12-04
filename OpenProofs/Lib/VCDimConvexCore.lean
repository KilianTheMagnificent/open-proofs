import FormalConjectures.Other.VCDimConvex
import Mathlib

/-!
# Additive VC dimension of convex sets

The positive samples of a finite shattering witness lie in one finite convex
hull inside the given set. Strictly separating an omitted sample from this
hull supplies a linear functional on translation and point differences.

In the plane and in three dimensions we slide coefficient vectors along a
linear dependence until a coefficient vanishes. For higher dimensions we
use a basis on every box, count the possible simultaneous signs of its
coordinates using the Sauer–Shelah lemma, and choose a coloring that rules
out every possible difference of two translations.
-/
open scoped BigOperators EuclideanGeometry
open Finset
namespace OpenProofs.Lib.VCDimConvexCore
set_option maxHeartbeats 2000000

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

/-- Move along a dependence until a coefficient reaches zero and all other signs agree with it. -/
private theorem vcd_align {J : Type*} [Fintype J] [Nonempty J] (u w : J → ℝ)
    (hw : ∀ i, w i ≠ 0) : ∃ t : ℝ, (∃ j, u j + t * w j = 0) ∧
      (∀ i, 0 < u i + t * w i → 0 < w i) ∧ (∀ i, u i + t * w i < 0 → w i < 0) := by
  obtain ⟨j, _, hj⟩ := univ.exists_max_image (fun i => -u i / w i) univ_nonempty
  let t := -u j / w j
  have h (i) : 0 ≤ t - (-u i / w i) := sub_nonneg.mpr (hj i (mem_univ i))
  have he (i) : u i + t * w i = (t - (-u i / w i)) * w i := by rw [sub_mul, div_mul_cancel₀ _ (hw i)]; ring
  refine ⟨t, ⟨j, by simp [t, div_mul_cancel₀ _ (hw j)]⟩, ?_, ?_⟩
  · intro i hi
    rw [he] at hi
    exact pos_of_mul_pos_right hi (h i)
  · intro i hi
    rw [he] at hi
    exact neg_of_mul_neg_right hi (h i)

private theorem vcd_basis {J : Type*} [Fintype J] [FiniteDimensional ℝ E]
    (x : J → E) (hx : LinearIndependent ℝ x) (hd : Fintype.card J = Module.finrank ℝ E)
    (v : E) : ∃ c : J → ℝ, ∑ i, c i • x i = v := by
  let b := basisOfLinearIndependentOfCardEqFinrank' x hx hd
  have hb : (b : J → E) = x := coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _
  exact ⟨fun i => b.repr v i, (by rw [← hb]; exact b.sum_repr v)⟩


private theorem vcd_sparse_four (w : Fin 4 → ℝ) (hw : ∃ j, w j = 0) :
    (∃ p, ∀ i ≠ p, 0 ≤ w i) ∨ (∃ p, ∀ i ≠ p, w i ≤ 0) := by
  have h : ∀ a b : Fin 4 → Bool, (∀ i, ¬ (a i = true ∧ b i = true)) →
      (∃ i, a i = false ∧ b i = false) →
      (∃ p, ∀ i ≠ p, a i = false) ∨ (∃ p, ∀ i ≠ p, b i = false) := by
    intro a b
    simp only [Fin.forall_fin_succ, Fin.exists_fin_succ]
    simp
    grind
  simpa using h (fun i => decide (w i < 0)) (fun i => decide (0 < w i))
    (fun i => by simp; exact fun hi => hi.le) (by obtain ⟨j,hj⟩ := hw; exact ⟨j,by simp [hj]⟩)

theorem vcd_planar {C : Set E} [FiniteDimensional ℝ E] (hd : Module.finrank ℝ E = 2)
    (hc : Convex ℝ C) : HasAddVCDimAtMost C 3 := by
  classical
  intro x y h
  change ∀ (i : Fin 4) (s : Set (Fin 4)), y s + x i ∈ C ↔ i ∈ s at h
  have hzero (w : Fin 4 → ℝ) (hw : ∑ i, w i = 0) (hx : ∑ i, w i • x i = 0)
      (hz : ∃ j, w j = 0) : ∀ i, w i = 0 := by
    have hsingle (a : Fin 4 → ℝ) (hs : ∑ i, a i = 0) (he : ∑ i, a i • x i = 0)
        (p : Fin 4) (hp : ∀ i ≠ p, 0 ≤ a i) : ∀ i, a i = 0 := by
      obtain ⟨f,hf⟩ := vcd_vertex hc x y h p
      apply vcd_strict_vertex (fun i => f (x i)) a p hs hp hf
      simpa using congrArg f he
    rcases vcd_sparse_four w hz with ⟨p,hp⟩ | ⟨p,hp⟩
    · exact hsingle w hw hx p hp
    · simpa using hsingle (fun i => -w i) (by simp [hw]) (by simp [hx]) p
        (fun i hi => neg_nonneg.mpr (hp i hi))
  let b : Fin 2 → E := ![x 1 - x 0, x 2 - x 0]
  have hb : LinearIndependent ℝ b := by
    apply Fintype.linearIndependent_iff.mpr
    intro c he i
    simp [Fin.sum_univ_succ, b] at he
    have hz := hzero ![-c 0 - c 1, c 0, c 1, 0] (by simp [Fin.sum_univ_succ])
      (by simp [Fin.sum_univ_succ]; linear_combination (norm := module) he) ⟨3,rfl⟩
    fin_cases i
    · exact hz 1
    · exact hz 2
  have hrep (d : E) : ∃ c : Fin 4 → ℝ, ∑ i, c i = 0 ∧ ∑ i, c i • x i = d ∧ c 3 = 0 := by
    obtain ⟨a,ha⟩ := vcd_basis b hb (by simp [hd]) d
    refine ⟨![-a 0 - a 1, a 0, a 1, 0], by simp [Fin.sum_univ_succ], ?_, rfl⟩
    simp [Fin.sum_univ_succ, b] at ha ⊢
    linear_combination (norm := module) ha
  obtain ⟨r,hrs,hr,hr3⟩ := hrep (x 3 - x 0)
  let w (i : Fin 4) := r i + (if i = 0 then 1 else 0) - (if i = 3 then 1 else 0)
  have hw : ∑ i, w i = 0 := by simp [w, sum_sub_distrib, sum_add_distrib, hrs]
  have hx : ∑ i, w i • x i = 0 := by
    simp [w, sub_smul, add_smul, sum_sub_distrib, sum_add_distrib, ite_smul, hr]
  have hwn (i) : w i ≠ 0 := by
    intro hi
    have := hzero w hw hx ⟨i,hi⟩ 3
    norm_num [w,hr3, show (3 : Fin 4) ≠ 0 by decide] at this
  let S : Set (Fin 4) := {i | 0 < w i}
  let T : Set (Fin 4) := {i | w i < 0}
  obtain ⟨u,hus,hu,-⟩ := hrep (y S - y T)
  obtain ⟨t,ht,hpos,hneg⟩ := vcd_align u w hwn
  let a i := u i + t * w i
  have has : ∑ i, a i = 0 := by simp [a, sum_add_distrib, ← mul_sum, hus, hw]
  have hae : ∑ i, a i • x i = y S - y T := by
    simp [a, add_smul, mul_smul, sum_add_distrib, ← smul_sum, hu, hx]
  have swap (P Q : Set (Fin 4)) (c : Fin 4 → ℝ) (cs : ∑ i, c i = 0)
      (ce : ∑ i, c i • x i = y P - y Q) (cp : ∀ i, 0 < c i → i ∈ P)
      (cn : ∀ i, c i < 0 → i ∉ P ∧ i ∈ Q) (p : Fin 4) (hp : ∀ i ≠ p, 0 ≤ c i)
      (hn : ∃ i, c i < 0) : False := by
    obtain ⟨q,hq⟩ := hn
    have eq : q = p := by by_contra ne; exact hq.not_ge (hp q ne)
    subst q
    obtain ⟨f,hf,hqf⟩ := vcd_direction hc x y h (cn p hq).1 (cn p hq).2
    apply hf.not_ge
    rw [← ce, map_sum]
    simp only [map_smul, smul_eq_mul]
    exact vcd_eval_nonneg (fun i => f (x i)) c p cs hp fun i hi =>
      (sub_pos.mp (by simpa only [map_sub] using hqf i (cp i hi))).le
  have hn : ∃ i, a i < 0 := by
    by_contra! hall
    have hz := congrFun ((Fintype.sum_eq_zero_iff_of_nonneg hall).mp has)
    simp [hz] at hae
    have hy : y S = y T := sub_eq_zero.mp hae.symm
    have hmem := (h 3 S).symm.trans (hy ▸ h 3 T)
    norm_num [S,T,w,hr3, show (3 : Fin 4) ≠ 0 by decide] at hmem
  have hp : ∃ i, 0 < a i := by
    by_contra! hall
    have hz := congrFun ((Fintype.sum_eq_zero_iff_of_nonpos hall).mp has)
    obtain ⟨i,hi⟩ := hn
    simp [hz] at hi
  rcases vcd_sparse_four a ht with ⟨p,hh⟩ | ⟨p,hh⟩
  · exact swap S T a has hae hpos (fun i hi => ⟨not_lt.mpr (hneg i hi).le, hneg i hi⟩) p hh hn
  · apply swap T S (fun i => -a i) (by simp [has]) (by simp [hae])
      (fun i hi => hneg i (neg_pos.mp hi))
      (fun i hi => ⟨not_lt.mpr (hpos i (neg_neg_iff_pos.mp hi)).le, hpos i (neg_neg_iff_pos.mp hi)⟩)
      p (fun i hi => neg_nonneg.mpr (hh i hi))
    simpa using hp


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

omit [Fintype J] in
private theorem vcd_choose_base (w a : J → ℝ) (hneg : ∃ i, w i < 0)
    (ha : ∀ i, a i < 0 → w i < 0)
    (hp : ∃ p, ∀ i ≠ p, 0 ≤ a i) : ∃ p, w p < 0 ∧ ∀ i ≠ p, 0 ≤ a i := by
  obtain ⟨p,hp⟩ := hp
  by_cases h : a p < 0
  · exact ⟨p, ha p h, hp⟩
  obtain ⟨q,hq⟩ := hneg
  refine ⟨q,hq,fun i _ => ?_⟩
  by_cases hi : i = p
  · exact hi ▸ le_of_not_gt h
  exact hp i hi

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

/-- A zero component makes one triangle row compatible with either overall sign. -/
private theorem vcd_two_three (w : Fin 2 → Fin 3 → ℝ) (hs : ∀ k, ∑ i, w k i = 0)
    (hz : ∃ k j, w k j = 0) :
    (∀ k, ∃ p, ∀ i ≠ p, 0 ≤ w k i) ∨ (∀ k, ∃ p, ∀ i ≠ p, w k i ≤ 0) := by
  obtain ⟨k,j,hj⟩ := hz
  have hh := vcd_three_zero _ (hs k) j hj
  fin_cases k
  · rcases vcd_three (w 1) with h | h
    · exact Or.inl (Fin.forall_fin_two.mpr ⟨hh.1,h⟩)
    · exact Or.inr (Fin.forall_fin_two.mpr ⟨hh.2,h⟩)
  · rcases vcd_three (w 0) with h | h
    · exact Or.inl (Fin.forall_fin_two.mpr ⟨h,hh.1⟩)
    · exact Or.inr (Fin.forall_fin_two.mpr ⟨h,hh.2⟩)

theorem vcd_3d {C : Set E} [FiniteDimensional ℝ E] (hd : Module.finrank ℝ E = 3)
    (hc : Convex ℝ C) : HasAddVCNDimAtMost C 2 2 := by
  classical
  intro x y h
  change ∀ (i : Fin 2 → Fin 3) (s : Set (Fin 2 → Fin 3)), y s + ∑ k, x k (i k) ∈ C ↔ i ∈ s at h
  have hzero (w : Fin 2 → Fin 3 → ℝ) (hs : ∀ k, ∑ i, w k i = 0)
      (he : ∑ k, ∑ i, w k i • x k i = 0) (hz : ∃ k j, w k j = 0) : ∀ k j, w k j = 0 := by
    have one (a : Fin 2 → Fin 3 → ℝ) (asum : ∀ k, ∑ i, a k i = 0)
        (ae : ∑ k, ∑ i, a k i • x k i = 0) (hh : ∀ k, ∃ p, ∀ i ≠ p, 0 ≤ a k i) :
        ∀ k j, a k j = 0 := by
      choose p hp using hh
      obtain ⟨f,hf⟩ := vcd_grid_vertex hc x y h p
      exact vcd_grid_zero x a asum ae p hp f hf
    rcases vcd_two_three w hs hz with hh | hh
    · exact one w hs he hh
    · simpa using one (fun k i => -w k i) (by simp [hs]) (by simp [he])
        (fun k => (hh k).imp fun p hp i hi => neg_nonneg.mpr (hp i hi))
  let b : Fin 3 → E := ![x 0 1 - x 0 0, x 0 2 - x 0 0, x 1 1 - x 1 0]
  let lift (c : Fin 3 → ℝ) : Fin 2 → Fin 3 → ℝ := ![![-c 0 - c 1,c 0,c 1], ![-c 2,c 2,0]]
  have hls c (k : Fin 2) : ∑ i, lift c k i = 0 := by fin_cases k <;> simp [lift,Fin.sum_univ_succ]
  have hle c : ∑ k, ∑ i, lift c k i • x k i = ∑ i, c i • b i := by
    simp [lift,b,Fin.sum_univ_succ]
    all_goals module
  have hb : LinearIndependent ℝ b := by
    apply Fintype.linearIndependent_iff.mpr
    intro c he i
    have hz := hzero (lift c) (hls c) ((hle c).trans he) ⟨1,2,rfl⟩
    fin_cases i
    · exact hz 0 1
    · exact hz 0 2
    · exact hz 1 1
  have rep (v : E) : ∃ r : Fin 2 → Fin 3 → ℝ, (∀ k, ∑ i, r k i = 0) ∧
      (∑ k, ∑ i, r k i • x k i) = v ∧ r 1 2 = 0 := by
    obtain ⟨c,hc⟩ := vcd_basis b hb (by simp [hd]) v
    exact ⟨lift c, hls c, (hle c).trans hc, rfl⟩
  obtain ⟨r,hrs,hr,hrz⟩ := rep (x 1 2 - x 1 0)
  let corr : Fin 2 → Fin 3 → ℝ := ![![0,0,0],![1,0,-1]]
  let w k i := r k i + corr k i
  have ws (k) : ∑ i, w k i = 0 := by
    simp only [w,sum_add_distrib,hrs,zero_add]
    fin_cases k <;> norm_num [corr,Fin.sum_univ_succ]
  have we : ∑ k, ∑ i, w k i • x k i = 0 := by
    simp only [w,add_smul,sum_add_distrib,hr]
    simp [corr,Fin.sum_univ_succ]
    abel
  have wn (k j) : w k j ≠ 0 := by
    intro hh
    have := hzero w ws we ⟨k,j,hh⟩ 1 2
    change r 1 2 + (-1 : ℝ) = 0 at this
    linarith
  let S (v : Fin 2 → Fin 3 → ℝ) : Set (Fin 2 → Fin 3) := {p | ¬ ∀ k, v k (p k) < 0}
  let neg (v : Fin 2 → Fin 3 → ℝ) (k : Fin 2) (i : Fin 3) := -v k i
  obtain ⟨u,us,ue,-⟩ := rep (y (S w) - y (S (neg w)))
  obtain ⟨t,⟨⟨k₀,j₀⟩,hz⟩,hp,hn⟩ := vcd_align (fun v : Fin 2 × Fin 3 => u v.1 v.2)
    (fun v => w v.1 v.2) (fun v => wn _ _)
  let a k i := u k i + t * w k i
  have asum (k) : ∑ i, a k i = 0 := by simp [a,sum_add_distrib,← mul_sum,us,ws]
  have ae : ∑ k, ∑ i, a k i • x k i = y (S w) - y (S (neg w)) := by
    simp only [a,add_smul,mul_smul,sum_add_distrib,← smul_sum,we,smul_zero,add_zero,ue]
  have flip (v c : Fin 2 → Fin 3 → ℝ) (vs : ∀ k, ∑ i, v k i = 0) (vn : ∀ k j, v k j ≠ 0)
      (cs : ∀ k, ∑ i, c k i = 0) (ce : ∑ k, ∑ i, c k i • x k i = y (S v) - y (S (neg v)))
      (cpos : ∀ k i, 0 < c k i → 0 < v k i) (cneg : ∀ k i, c k i < 0 → v k i < 0)
      (hh : ∀ k, ∃ p, ∀ i ≠ p, 0 ≤ c k i) : False := by
    have vg (k) : ∃ i, v k i < 0 := by
      by_contra! hall
      exact vn k 0 (congrFun ((Fintype.sum_eq_zero_iff_of_nonneg hall).mp (vs k)) 0)
    choose p hv hmin using fun k => vcd_choose_base (v k) (c k) (vg k) (cneg k) (hh k)
    have ps : p ∉ S v := fun no => no hv
    have pt : p ∈ S (neg v) := fun no => (not_lt_of_ge (neg_nonneg.mpr (hv 0).le)) (no 0)
    obtain ⟨f,hfd,hf⟩ := vcd_direction hc (fun p => ∑ k, x k (p k)) y h ps pt
    apply vcd_grid_forbid x c cs ce p hmin f hfd
    intro k j hj
    have hm : Function.update p k j ∈ S v := fun no =>
      (cpos k j hj).not_gt (by simpa using no k)
    have hf' := hf _ hm
    rw [vcd_edge, map_sub, sub_pos] at hf'
    exact hf'.le
  rcases vcd_two_three a asum ⟨k₀,j₀,hz⟩ with hh | hh
  · exact flip w a ws wn asum ae (fun k i => hp (k,i)) (fun k i => hn (k,i)) hh
  · exact flip (neg w) (neg a) (by simp [neg,ws]) (by simpa [neg] using wn)
      (by simp [neg,asum]) (by simp [neg,ae]) (fun k i hi => neg_pos.mpr (hn (k,i) (neg_pos.mp hi)))
      (fun k i hi => neg_neg_of_pos (hp (k,i) (neg_neg_iff_pos.mp hi)))
      (fun k => (hh k).imp fun p hv i hi => neg_nonneg.mpr (hv i hi))

section
variable {n : ℕ} [NeZero n]
private theorem vcd_orient_rows (w : Fin n → Fin 3 → ℝ) (hs : ∀ k, ∑ j, w k j = 0)
    (hz : ∀ k ≠ 0, w k 2 = 0) :
    (∀ k, ∃ p, ∀ i ≠ p, 0 ≤ w k i) ∨ (∀ k, ∃ p, ∀ i ≠ p, w k i ≤ 0) := by
  rcases vcd_three (w 0) with h | h
  · exact Or.inl (fun k => by
      by_cases hk : k = 0
      · exact hk ▸ h
      exact (vcd_three_zero _ (hs k) _ (hz k hk)).1)
  · exact Or.inr (fun k => by
      by_cases hk : k = 0
      · exact hk ▸ h
      exact (vcd_three_zero _ (hs k) _ (hz k hk)).2)

/-- The triangle in row zero and one edge in each other row give a basis. -/
private theorem vcd_box_forms [FiniteDimensional ℝ E] (hd : Module.finrank ℝ E = n+1)
    {C : Set E} (hc : Convex ℝ C) (x : Fin n → Fin 3 → E) (y : Set (Fin n → Fin 3) → E)
    (h : ∀ i s, y s + ∑ k, x k (i k) ∈ C ↔ i ∈ s) :
    ∃ L : Fin n → Fin 3 → E →ₗ[ℝ] ℝ, (∀ v k, ∑ j, L k j v = 0) ∧
      (∀ v, ∑ k, ∑ j, L k j v • x k j = v) ∧ (∀ v k, k ≠ 0 → L k 2 v = 0) := by
  classical
  let b : Option (Fin n) → E := fun o => o.elim (x 0 2 - x 0 0) (fun k => x k 1 - x k 0)
  let lift (c : Option (Fin n) → ℝ) (k : Fin n) : Fin 3 → ℝ :=
    ![-c (some k) - (if k = 0 then c none else 0),c (some k),if k = 0 then c none else 0]
  have hs c k : ∑ i, lift c k i = 0 := by simp [lift,Fin.sum_univ_succ]
  have hz c k (hk : k ≠ 0) : lift c k 2 = 0 := by
    change (if k = 0 then c none else 0) = 0
    simp [hk]
  have he (c) : ∑ k, ∑ i, lift c k i • x k i = ∑ o, c o • b o := by
    have hr (k) : ∑ i, lift c k i • x k i = c (some k) • (x k 1 - x k 0) +
        (if k = 0 then c none • (x 0 2 - x 0 0) else 0) := by
      by_cases hk : k = 0
      · subst k
        simp [lift,Fin.sum_univ_succ]
        all_goals module
      · simp [lift,Fin.sum_univ_succ,hk]
        all_goals module
    simp [hr,b,Fintype.sum_option,sum_add_distrib,add_comm]
  have hb : LinearIndependent ℝ b := by
    apply Fintype.linearIndependent_iff.mpr
    intro c h0
    have hh := (he c).trans h0
    have one (w : Fin n → Fin 3 → ℝ) (hws : ∀ k, ∑ j, w k j = 0)
        (hwe : ∑ k, ∑ i, w k i • x k i = 0) (hmin : ∀ k, ∃ p, ∀ i ≠ p, 0 ≤ w k i) :
        ∀ k j, w k j = 0 := by
      choose p hp using hmin
      obtain ⟨f,hf⟩ := vcd_grid_vertex hc x y h p
      exact vcd_grid_zero x w hws hwe p hp f hf
    have hall : ∀ k j, lift c k j = 0 := by
      rcases vcd_orient_rows _ (hs c) (hz c) with hp | hp
      · exact one _ (hs c) hh hp
      · simpa using one (fun k i => -lift c k i) (by simp [hs]) (by simp [hh])
          (fun k => (hp k).imp fun p h i hi => neg_nonneg.mpr (h i hi))
    intro o
    cases o with
    | none => simpa [lift,Matrix.cons_val_fin_one] using hall 0 2
    | some k => exact hall k 1
  let bas := basisOfLinearIndependentOfCardEqFinrank' b hb (by simp [hd])
  let L (k : Fin n) : Fin 3 → E →ₗ[ℝ] ℝ :=
    ![-bas.coord (some k) - (if k = 0 then bas.coord none else 0),bas.coord (some k),
      if k = 0 then bas.coord none else 0]
  have hl (v k j) : L k j v = lift (fun o => bas.repr v o) k j := by
    fin_cases j <;> by_cases hk : k = 0 <;> simp [L,lift,hk,Module.Basis.coord_apply]
  refine ⟨L, fun v k => by simpa only [hl] using hs (fun o => bas.repr v o) k,
    fun v => ?_, fun v k hk => by simpa only [hl] using hz (fun o => bas.repr v o) k hk⟩
  simp only [hl,he]
  have hb' : (bas : Option (Fin n) → E) = b := coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _
  rw [← hb']
  exact bas.sum_repr v

end

section
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

private noncomputable def vcd_pattern {J : Type*} [Fintype J] (f : J → V →ₗ[ℝ] ℝ) (v : V) : Finset J :=
  univ.filter fun i => 0 ≤ f i v

private noncomputable def vcd_family {J : Type*} [Fintype J] (f : J → V →ₗ[ℝ] ℝ) : Finset (Finset J) :=
  (Set.range (vcd_pattern f)).toFinite.toFinset

/-- A shattered set of signs is linearly independent in the dual space. Sauer–Shelah bounds its family. -/
private theorem vcd_sauer {J : Type*} [Fintype J] [FiniteDimensional ℝ V]
    (f : J → V →ₗ[ℝ] ℝ) : (vcd_family f).card ≤
      ∑ j ∈ range (Module.finrank ℝ V + 1), (Fintype.card J).choose j := by
  classical
  let A := vcd_family f
  have hs (s : Finset J) (h : A.Shatters s) : LinearIndependent ℝ (fun i : s => f i.1) := by
    by_contra hn
    obtain ⟨w, hw, i, hi⟩ := Fintype.not_linearIndependent_iff.mp hn
    have no (c : s → ℝ) (hc : ∑ k : s, c k • f k.1 = 0) (hneg : ∃ k, c k < 0) : False := by
      let t := s.filter fun j => ∃ hj : j ∈ s, 0 ≤ c ⟨j,hj⟩
      obtain ⟨u, hu, he⟩ := h (filter_subset _ _ : t ⊆ s)
      change u ∈ (Set.range (vcd_pattern f)).toFinite.toFinset at hu
      have hur : u ∈ Set.range (vcd_pattern f) := by simpa only [Set.Finite.mem_toFinset] using hu
      obtain ⟨v,rfl⟩ := hur
      have hal (j : s) : 0 ≤ f j.1 v ↔ 0 ≤ c j := by
        have := Finset.ext_iff.mp he j.1
        simpa [vcd_pattern,t,j.property] using this
      have hp : 0 < ∑ k : s, c k * f k.1 v := by
        apply sum_pos'
        · intro k _
          by_cases hk : 0 ≤ c k
          · exact mul_nonneg hk ((hal k).mpr hk)
          · exact mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge hk) (le_of_not_ge (mt (hal k).mp hk))
        · obtain ⟨k,hk⟩ := hneg
          exact ⟨k,mem_univ k,mul_pos_of_neg_of_neg hk (lt_of_not_ge (mt (hal k).mp hk.not_ge))⟩
      have hh := LinearMap.congr_fun hc v
      exact hp.ne' (by simpa [LinearMap.sum_apply] using hh)
    rcases lt_or_gt_of_ne hi with hi | hi
    · exact no w hw ⟨i,hi⟩
    · have hneg : ∑ k : s, (-w k) • f k.1 = 0 := calc
        _ = ∑ k : s, -(w k • f k.1) := sum_congr rfl fun k _ => neg_smul _ _
        _ = -(∑ k : s, w k • f k.1) := sum_neg_distrib _
        _ = 0 := by rw [hw, neg_zero]
      exact no (fun k => -w k) hneg ⟨i,neg_neg_of_pos hi⟩
  have hd : A.vcDim ≤ Module.finrank ℝ V := by
    apply Finset.sup_le
    intro s hs'
    simpa [Module.finrank_linearMap_self] using (hs s (mem_shatterer.mp hs')).fintype_card_le_finrank
  apply (card_le_card_shatterer A).trans
  apply card_shatterer_le_sum_vcDim.trans
  rw [← Nat.range_succ_eq_Iic]
  exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (by intros; positivity)

private theorem vcd_binom_power (h k : ℕ) : (∑ j ∈ range (k + 1), h.choose j) ≤ (h + 1)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, pow_succ]
    have h1 := Nat.choose_le_pow h (k+1)
    have h2 : h^k ≤ (h+1)^k := Nat.pow_le_pow_left (by omega) _
    rw [pow_succ] at h1
    nlinarith [Nat.mul_le_mul_right h h2]

/-- Count all weak sign patterns of linear functionals, including those realized on a hyperplane. -/
theorem vcd_sign_pattern_count {J : Type*} [Fintype J] [FiniteDimensional ℝ V]
    (f : J → V →ₗ[ℝ] ℝ) {k : ℕ} (hk : Module.finrank ℝ V ≤ k) :
    (Set.range (fun v : V => fun i => decide (0 ≤ f i v))).ncard ≤
      ∑ j ∈ range (k+1), (Fintype.card J).choose j ∧
    (∑ j ∈ range (k+1), (Fintype.card J).choose j) ≤ (Fintype.card J + 1)^k := by
  classical
  let encode (s : Finset J) := fun i => decide (i ∈ s)
  refine ⟨?_,vcd_binom_power _ _⟩
  have hs : Set.range (fun v : V => fun i => decide (0 ≤ f i v)) ⊆
      encode '' (vcd_family f : Set (Finset J)) := by
    rintro _ ⟨v,rfl⟩
    refine ⟨vcd_pattern f v, by simp [vcd_family], ?_⟩
    funext i
    simp [encode,vcd_pattern]
  apply (Set.ncard_le_ncard hs).trans
  apply (Set.ncard_image_le (f := encode) (s := (vcd_family f : Set (Finset J)))).trans
  rw [Set.ncard_coe_finset]
  exact (vcd_sauer f).trans (sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (by intros; positivity))

end

/-- Every missed pattern rules out at most two of the three colors in each box. -/
private theorem vcd_hit {B J : Type*} [Fintype B] [Fintype J] [DecidableEq J]
    (A : Finset J) (wanted : J → B → Fin 3) (h : A.card * 2^(Fintype.card B) < 3^(Fintype.card B)) :
    ∃ g : B → Fin 3, ∀ s ∈ A, ∃ b, g b = wanted s b := by
  classical
  by_contra! hn
  let bad (s : J) := Fintype.piFinset fun b => (univ : Finset (Fin 3)).erase (wanted s b)
  have hall : univ ⊆ A.biUnion bad := by
    intro g _
    obtain ⟨s,hs,hg⟩ := hn g
    exact mem_biUnion.mpr ⟨s,hs,Fintype.mem_piFinset.mpr fun b => mem_erase.mpr ⟨hg b,mem_univ _⟩⟩
  have hb (s) : (bad s).card = 2^(Fintype.card B) := by simp [bad, card_erase_of_mem]
  have hh := (card_le_card hall).trans (card_biUnion_le)
  simp [hb] at hh
  omega

private theorem vcd_budget (n : ℕ) (hn : 3 ≤ n) :
    (∑ j ∈ range (n + 2), (6*n*4^n).choose j) * 2^(4^n) < 3^(4^n) := by
  rcases hn.eq_or_lt with rfl | hn
  · norm_num [sum_range_succ, Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial]
  have hbase (m : ℕ) (hm : 3 ≤ m) : 6*m+1 ≤ 4^m := by
    induction m, hm using Nat.le_induction with
    | base => decide
    | succ m hm ih => rw [pow_succ]; omega
  have hdeg (m : ℕ) (hm : 4 ≤ m) : 8*m*(m+1) ≤ 4^m := by
    induction m, hm using Nat.le_induction with
    | base => decide
    | succ m hm ih => rw [pow_succ]; nlinarith
  have hsmall : 1 ≤ 4^n := Nat.one_le_pow _ _ (by decide)
  have hh : 6*n*4^n + 1 ≤ 16^n := by
    have h16 : 16^n = 4^n * 4^n := by rw [← mul_pow]; rfl
    rw [h16]
    nlinarith [Nat.mul_le_mul_right (4^n) (hbase n (by omega))]
  have hpow := (vcd_binom_power (6*n*4^n) (n+1)).trans (Nat.pow_le_pow_left hh _)
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  have he := hdeg (m+1) (by omega)
  rw [pow_succ] at he
  have hd : 4*(m+1)*(m+1+1) ≤ 2*4^m := by nlinarith
  have h2 : (16^(m+1))^(m+1+1) = 2^(4*(m+1)*(m+1+1)) := by rw [pow_mul,pow_mul]; rfl
  rw [h2] at hpow
  apply lt_of_le_of_lt (Nat.mul_le_mul_right _ (hpow.trans (Nat.pow_le_pow_right (by decide) hd)))
  rw [show 4^(m+1) = 4*4^m by rw [pow_succ, Nat.mul_comm], ← pow_add,
    show 2*4^m + 4*4^m = 6*4^m by ring, pow_mul, pow_mul]
  exact Nat.pow_lt_pow_left (by decide) (by positivity)

/-- Four disjoint triples in each row give enough boxes to rule out shattering at side length twelve. -/
theorem vcd_uniform [FiniteDimensional ℝ E] (n : ℕ) (hn : 3 ≤ n) (hd : Module.finrank ℝ E = n+1)
    {C : Set E} (hc : Convex ℝ C) : HasAddVCNDimAtMost C n 11 := by
  classical
  have : NeZero n := ⟨by omega⟩
  intro x y h
  change ∀ (i : Fin n → Fin 12) (s : Set (Fin n → Fin 12)), y s + ∑ k, x k (i k) ∈ C ↔ i ∈ s at h
  let B := Fin n → Fin 4
  let P := Fin n → Fin 3
  let G := Fin n → Fin 12
  let D := B × Fin n × Fin 3 × Bool
  let e : Fin 4 × Fin 3 ≃ Fin 12 := finProdFinEquiv
  let enc (b : B) (p : P) : G := fun k => e (b k,p k)
  let box (q : G) : B := fun k => (e.symm (q k)).1
  let digit (q : G) : P := fun k => (e.symm (q k)).2
  have hbox (b p) : box (enc b p) = b := by ext k; simp [box,enc]
  have hdigit (b p) : digit (enc b p) = p := by ext k; simp [digit,enc]
  have hinj (b) : Function.Injective (enc b) := fun p q hh =>
    (hdigit b p).symm.trans ((congrArg digit hh).trans (hdigit b q))
  let X (b : B) k (j : Fin 3) := x k (e (b k,j))
  have hl (b : B) := vcd_box_forms hd hc (X b) (fun s => y ((enc b) '' s))
    (fun i s => (h (enc b i) ((enc b) '' s)).trans (hinj b).mem_set_image)
  choose L Lsum Leval Lzero using hl
  let F (d : D) : E →ₗ[ℝ] ℝ := if d.2.2.2 then -L d.1 d.2.1 d.2.2.1 else L d.1 d.2.1 d.2.2.1
  let A := vcd_family F
  have hre (s : ↥A) : ∃ v : E, vcd_pattern F v = s.val := by
    have hh := s.property
    simpa only [A,vcd_family,Set.Finite.mem_toFinset,Set.mem_range] using hh
  choose representative hrep using hre
  let col (p : P) : Fin 3 := ∑ k, p k
  have diff (p : P) (k j) (hj : j ≠ p k) : col (Function.update p k j) ≠ col p := by
    intro hh
    have he := vcd_edge (fun (_ : Fin n) (j : Fin 3) => j) p k j
    change col (Function.update p k j) - col p = j - p k at he
    exact hj (sub_eq_zero.mp (by simpa [hh] using he.symm))
  let S (g : B → Fin 3) : Set G := {q | col (digit q) ≠ g (box q)}
  let T (g : B → Fin 3) : Set G := {q | col (digit q) ≠ g (box q) + 1}
  have localHit (s : ↥A) (b : B) : ∃ z : Fin 3, ∀ g : B → Fin 3, g b = z →
      vcd_pattern F (y (S g) - y (T g)) ≠ s.val := by
    let r := representative s
    have orientation := vcd_orient_rows (fun k j => L b k j r) (Lsum b r) (Lzero b r)
    have transfer (g : B → Fin 3) (sig : vcd_pattern F (y (S g) - y (T g)) = s.val) (d : D) :
        0 ≤ F d r → 0 ≤ F d (y (S g) - y (T g)) := by
      have hh := Finset.ext_iff.mp (sig.trans (hrep s).symm) d
      simpa [vcd_pattern,r] using hh.mpr
    have obstruction (U V : Set G) (p : P) (w : Fin n → Fin 3 → ℝ)
        (hs : ∀ k, ∑ j, w k j = 0) (he : ∑ k, ∑ j, w k j • X b k j = y U - y V)
        (hw : ∀ k j, j ≠ p k → 0 ≤ w k j)
        (hu : enc b p ∉ U) (hv : enc b p ∈ V)
        (hm : ∀ k j, j ≠ p k → enc b (Function.update p k j) ∈ U) : False := by
      obtain ⟨f,hfd,hf⟩ := vcd_direction hc (fun q => ∑ k, x k (q k)) y h hu hv
      apply vcd_grid_forbid (X b) w hs he p hw f hfd
      intro k j _
      by_cases hj : j = p k
      · simp [hj]
      have hh := hf _ (hm k j hj)
      change 0 < f ((∑ l, X b l (Function.update p k j l)) - ∑ l, X b l (p l)) at hh
      rw [vcd_edge,map_sub,sub_pos] at hh
      exact hh.le
    rcases orientation with plus | minus
    · choose p hp using plus
      refine ⟨col p, fun g hg sig => ?_⟩
      let d := y (S g) - y (T g)
      apply obstruction (S g) (T g) p (fun k j => L b k j d) (Lsum b d) (Leval b d)
      · intro k j hj
        exact transfer g sig (b,k,j,false) (hp k j hj)
      · simp [S,hdigit,hbox,hg]
      · simp [T,hdigit,hbox,hg]
      · intro k j hj
        simpa [S,hdigit,hbox,hg] using diff p k j hj
    · choose p hp using minus
      refine ⟨col p - 1, fun g hg sig => ?_⟩
      let d := y (S g) - y (T g)
      apply obstruction (T g) (S g) p (fun k j => -L b k j d)
      · intro k
        simp only [sum_neg_distrib,Lsum,neg_zero]
      · simp only [neg_smul,sum_neg_distrib,Leval,d,neg_sub]
      · intro k j hj
        apply transfer g sig (b,k,j,true)
        exact neg_nonneg.mpr (hp k j hj)
      · simp [T,hdigit,hbox,hg]
      · simp only [S,Set.mem_ofPred_eq,hdigit,hbox,hg]
        exact (by decide : ∀ z : Fin 3, z ≠ z - 1) _
      · intro k j hj
        simpa [T,hdigit,hbox,hg] using diff p k j hj
  choose wanted hwanted using localHit
  have cb : Fintype.card B = 4^n := by simp [B]
  have cd : Fintype.card D = 6*n*4^n := by simp [D,cb]; ring
  have lim := vcd_sauer F
  rw [cd, hd] at lim
  have num := lt_of_le_of_lt (Nat.mul_le_mul_right (2^(4^n)) lim) (vcd_budget n hn)
  obtain ⟨g,hg⟩ := vcd_hit (univ : Finset ↥A) wanted (by simpa [cb,A] using num)
  have hm : vcd_pattern F (y (S g) - y (T g)) ∈ A := by simp [A,vcd_family]
  let s : ↥A := ⟨_,hm⟩
  obtain ⟨b,hb⟩ := hg s (mem_univ s)
  exact hwanted s b g hb rfl


end OpenProofs.Lib.VCDimConvexCore
