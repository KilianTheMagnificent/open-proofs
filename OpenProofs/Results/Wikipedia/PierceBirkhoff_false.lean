import OpenProofs.Lib.PierceBirkhoffParameters
import OpenProofs.Lib.PierceBirkhoffOrbit

/-!
The counterexample is due to Zehua Lai, Lek-Heng Lim and Junyu Ren, arXiv:2609.10420.
The finite-family argument below uses the quadratic expansion of each proposed polynomial.
-/
namespace OpenProofs.PierceBirkhoffNeg

open OpenProofs.Lib.PierceBirkhoff
open Matrix MvPolynomial Filter Topology Finset

private def sameSide (x y : ℝ) := (0 < x ↔ 0 < y) ∧ (x = 0 ↔ y = 0)

private theorem sideNear (p : ThirtyPoly) (A B : FiveMat) (o : Fin 30 → ℝ)
    (h₀ : ∀ η, framePath A B η 0 = o)
    (h : (∀ t, eval (framePath A B 1 t) p = eval (framePath A B (-1) t) p) ∨ eval o p ≠ 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, sameSide (eval (framePath A B 1 t) p) (eval (framePath A B (-1) t) p) := by
  rcases h with h | h
  · exact .of_forall fun t => by rw [h t]; exact ⟨Iff.rfl, Iff.rfl⟩
  have ht (η : ℝ) : Tendsto (fun t => eval (framePath A B η t) p) (𝓝[>] 0) (𝓝 (eval o p)) := by
    simpa only [Function.comp_def, h₀] using
      ((p.continuous_eval.comp (continuous_framePath A B η)).tendsto 0).mono_left nhdsWithin_le_nhds
  rcases h.lt_or_gt with hn | hp
  · filter_upwards [(ht 1).eventually (eventually_lt_nhds hn),
      (ht (-1)).eventually (eventually_lt_nhds hn)] with t h₁ h₂
    exact ⟨iff_of_false h₁.not_gt h₂.not_gt, iff_of_false h₁.ne h₂.ne⟩
  · filter_upwards [(ht 1).eventually (eventually_gt_nhds hp),
      (ht (-1)).eventually (eventually_gt_nhds hp)] with t h₁ h₂
    exact ⟨iff_of_true h₁ h₂, iff_of_false h₁.ne' h₂.ne'⟩

theorem pierce_birkhoff_conjecture_false :
    ¬ (type_of% @_root_.PierceBirkhoff.pierce_birkhoff_conjecture) := by
  classical
  intro proposed
  obtain ⟨ι, κ, g, hi, hk, repr⟩ := proposed counterexample30 counterexample30_piecewise
  have h1 : (1 : FiveMat) * (1 : FiveMat)ᵀ = 1 := by simp
  have baseValue := (framePath_values 1 1 h1 1 zero_lt_one).1
  have atOne := repr (framePath 1 1 1 1)
  rw [baseValue, one_pow] at atOne
  rcases isEmpty_or_nonempty ι with hi₀ | hi₀
  · simp [iSup_of_empty', Real.sSup_empty] at atOne
  rcases isEmpty_or_nonempty κ with hk₀ | hk₀
  · simp [iInf_of_isEmpty, Real.sInf_empty, ciSup_const] at atOne
  let _ := Fintype.ofFinite ι
  let _ := Fintype.ofFinite κ
  choose c l q L Q coeff using fun i j => rayExpansion (g i j)
  let lin (z : ι × κ) := l z.1 z.2
  let quad (z : ι × κ) := q z.1 z.2
  let S := univ.image lin ∪ univ.image quad
  obtain ⟨a, hregular, generic⟩ := genericGramPoint S
  obtain ⟨A, B, hdual, hbase⟩ := gramFrame a hregular
  have ho (η : ℝ) : framePath A B η 0 = gramImage a := (framePath_zero A B η).trans hbase.symm
  have zeroOn (p : ThirtyPoly) (h : ∀ a : Parameters → ℝ, eval (gramImage a) p = 0) :
      vanishesOnGram p := fun u v w z => h (fun k => ![u,v,w,z] k.1 k.2)
  have hl (i : ι) (j : κ) := (coeff i j)
  have sides (i : ι) (j : κ) : ∀ᶠ t : ℝ in 𝓝[>] 0,
      sameSide (L i j (framePath A B 1 t)) (L i j (framePath A B (-1) t)) ∧
      sameSide (Q i j (framePath A B 1 t) (framePath A B 1 t))
        (Q i j (framePath A B (-1) t) (framePath A B (-1) t)) := by
    have gl := generic (l i j) (mem_union_left _ (mem_image_of_mem lin (mem_univ (i,j))))
    have gq := generic (q i j) (mem_union_right _ (mem_image_of_mem quad (mem_univ (i,j))))
    have ls := sideNear _ _ _ _ ho (gl.imp_left fun h =>
      invariantLinear _ (zeroOn _ h) (L i j) (fun x => (hl i j x).1) hdual)
    have qs := sideNear _ _ _ _ ho (gq.imp_left fun h =>
      invariantQuadratic _ (zeroOn _ h) (Q i j) (fun x => (hl i j x).2.1) hdual)
    exact (ls.and qs).mono fun t h => by
      simpa only [(hl i j _).1, (hl i j _).2.1] using h
  have both := eventually_all.mpr fun i => eventually_all.mpr (sides i)
  have positive : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t, good, ht⟩ := (both.and positive).exists
  let x := framePath A B 1 t
  let y := framePath A B (-1) t
  have hxy := framePath_values A B hdual t ht
  apply positiveRayObstruction (sq_pos_of_pos ht)
    (fun s i j => eval (s • x) (g i j)) (fun s i j => eval (s • y) (g i j))
  · intro s hs
    exact le_of_eq (by rw [← repr, counterexample30_homogeneous _ hs, show counterexample30 x = t^2 from hxy.1])
  · intro s hs
    rw [← repr, counterexample30_homogeneous _ hs, show counterexample30 y = 0 from hxy.2, mul_zero]
  · intro i j
    obtain ⟨r, hr⟩ := (hl i j x).2.2
    obtain ⟨s, hs⟩ := (hl i j y).2.2
    refine ⟨_, _, _, _, _, r, s, hr, hs, ?_⟩
    obtain ⟨⟨hL, hL₀⟩, hQ, _⟩ := good i j
    exact fun h => h.imp_right fun hh => ⟨hh.1, hh.2.imp hL.mp (fun k => ⟨hL₀.mp k.1, hQ.mp k.2⟩)⟩

end OpenProofs.PierceBirkhoffNeg
