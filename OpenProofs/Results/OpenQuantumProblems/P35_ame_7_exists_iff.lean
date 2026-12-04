import FormalConjectures.OpenQuantumProblems.«35»
import OpenProofs.Results.OpenQuantumProblems.P35_ame_7_2_not_exists
import OpenProofs.Lib.AME7Constructions
import OpenProofs.Lib.AME7OddAndSteane

/-!
# `OpenQuantumProblem35.ame_7_exists_iff`

Upstream: `OpenQuantumProblem35.ame_7_exists_iff` (category research solved), `FormalConjectures/OpenQuantumProblems/35.lean` line 754.
Proof idea: Complete existence classification of seven-partite AME states for all local dimensions
`d ≥ 2` following Shi–Zhang–Zhao–Li (arXiv:2608.01011).
- `d = 2`: impossible by `OpenProofs.OpenQuantumProblem35.ame_7_2_not_exists`.
- Odd `q ≥ 3`: cyclic quadratic-phase graph state on `C̄_7` (`OpenProofs.Lib.ame7os_exists_odd`).
- Twice-odd `d = 2q` (`q ≥ 3` odd): coupled Steane `[7, 3, 4]` binary code + shifted `C̄_7`
  phase state `|Ψ_{2q}⟩`, where binary cross-blocks vanish on all 28 non-Fano cuts while cyclic
  shifts of `h_0 = (0, 0, 1, 0, 0, -1, 1)` kill the `ZMod q` cross-blocks on all 7 Fano cuts.
- `d = 4` and `d = 8`: `OpenProofs.Lib.ame7c_exists_four` and `OpenProofs.Lib.ame7c_exists_eight`.
- All remaining `4 ∣ d` (`d ≥ 12`): strong induction via `OpenProofs.Lib.ame7c_existsAME_mul`
  writing `d = 4 * (d / 4)`.
-/

open scoped BigOperators
open OpenQuantumProblem35
open OpenProofs.Lib

namespace OpenProofs.OpenQuantumProblem35

/- ### Linear shift vector `cVec`, Fano null vectors `h_t`, and cross-block cancellation -/

private def ame7iff_cVec (i : Fin 7) : ℤ :=
  match i.1 with
  | 0 => 1 | 1 => -1 | 2 => 1 | _ => 0

private def ame7iff_h0 (i : Fin 7) : ℤ :=
  match i.1 with
  | 2 => 1 | 5 => -1 | 6 => 1 | _ => 0

private def ame7iff_ht (t i : Fin 7) : ℤ :=
  ame7iff_h0 ⟨(i.1 + 7 - t.1) % 7, Nat.mod_lt _ (by decide)⟩

private lemma ame7iff_ht_vanish_fano (t i : Fin 7) (hi : ame7os_inFano t i = true) :
    ame7iff_ht t i = 0 := by
  revert t i hi; decide

private lemma ame7iff_ht_orth_gamma (t j : Fin 7) (hj : ame7os_inFano t j = true) :
    (∑ i : Fin 7, ame7os_gamma7Int i j * ame7iff_ht t i) = 0 := by
  rw [Fin.sum_univ_seven]
  revert t j hj; decide

private lemma ame7iff_ht_dot_cVec_good (t : Fin 7) :
    ame7os_goodDet (∑ i : Fin 7, ame7iff_cVec i * ame7iff_ht t i) = true := by
  rw [Fin.sum_univ_seven]
  revert t; decide

private def ame7iff_linC (q : ℕ) (w : Config 7 q) : ZMod q :=
  ∑ i : Fin 7, (ame7iff_cVec i : ZMod q) * ((w i).1 : ZMod q)

private lemma ame7iff_linC_shiftVec (q : ℕ) (hq : 0 < q) (v : Fin 7 → ZMod q) (w : Config 7 q) :
    ame7iff_linC q (ame7os_shiftVec q hq v w) =
      ame7iff_linC q w + ∑ i : Fin 7, (ame7iff_cVec i : ZMod q) * v i := by
  unfold ame7iff_linC
  simp only [ame7os_shiftVec, ame7os_natCast_finShift, mul_add, Finset.sum_add_distrib]

private noncomputable def ame7iff_S11 (q : ℕ) (π : Equiv.Perm (Fin 7))
    (x y : Config 3 q) : ℂ :=
  ∑ z : Config 4 q,
    ame7os_char q (ame7os_Q q (permuteConfig π (combineFirst (n := 7) (d := q) 3 (by decide) x z)) +
        ame7iff_linC q (permuteConfig π (combineFirst (n := 7) (d := q) 3 (by decide) x z))) *
      star (ame7os_char q (ame7os_Q q (permuteConfig π (combineFirst (n := 7) (d := q) 3 (by decide) y z)) +
        ame7iff_linC q (permuteConfig π (combineFirst (n := 7) (d := q) 3 (by decide) y z))))

private lemma ame7iff_S11_eq {q : ℕ} (hq : 3 ≤ q) (hodd : Odd q)
    (π : Equiv.Perm (Fin 7)) (x y : Config 3 q) :
    ame7iff_S11 q π x y = if x = y then ((q : ℂ) ^ 4) else 0 := by
  have hq0 : 0 < q := by omega
  let δ : ZMod q := ∑ i : Fin 7,
    if h : (π i).1 < 3 then
      (ame7iff_cVec i : ZMod q) * (((x ⟨(π i).1, h⟩).1 : ZMod q) - ((y ⟨(π i).1, h⟩).1 : ZMod q))
    else 0
  have hfac : ame7iff_S11 q π x y = ame7os_char q δ * ame7os_S00 q π x y := by
    unfold ame7iff_S11 ame7os_S00
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [ame7os_star_char hq0, ame7os_star_char hq0,
      ← ame7os_char_add hq0, ← ame7os_char_add hq0, ← ame7os_char_add hq0]
    congr 1
    have hlin :
        ame7iff_linC q (permuteConfig π (combineFirst (n := 7) (d := q) 3 (by decide) x z)) -
        ame7iff_linC q (permuteConfig π (combineFirst (n := 7) (d := q) 3 (by decide) y z)) = δ := by
      unfold ame7iff_linC
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : (π i).1 < 3
      · simp only [dif_pos hi, permuteConfig, combineFirst]; ring
      · simp only [dif_neg hi, permuteConfig, combineFirst]; ring
    linear_combination hlin
  rw [hfac, ame7os_S00_eq hq hodd π x y]
  by_cases hxy : x = y
  · subst hxy
    have hδ0 : δ = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hi : (π i).1 < 3 <;> simp [hi]
    rw [if_pos rfl, hδ0, ame7os_char_zero, one_mul]
  · rw [if_neg hxy, mul_zero]

private noncomputable def ame7iff_S01 (q : ℕ) (π : Equiv.Perm (Fin 7))
    (x y : Config 3 q) : ℂ :=
  ∑ z : Config 4 q,
    ame7os_char q (ame7os_Q q (permuteConfig π (combineFirst (n := 7) (d := q) 3 (by decide) x z))) *
      star (ame7os_char q (ame7os_Q q (permuteConfig π (combineFirst (n := 7) (d := q) 3 (by decide) y z)) +
        ame7iff_linC q (permuteConfig π (combineFirst (n := 7) (d := q) 3 (by decide) y z))))

private noncomputable def ame7iff_S10 (q : ℕ) (π : Equiv.Perm (Fin 7))
    (x y : Config 3 q) : ℂ :=
  ∑ z : Config 4 q,
    ame7os_char q (ame7os_Q q (permuteConfig π (combineFirst (n := 7) (d := q) 3 (by decide) x z)) +
        ame7iff_linC q (permuteConfig π (combineFirst (n := 7) (d := q) 3 (by decide) x z))) *
      star (ame7os_char q (ame7os_Q q (permuteConfig π (combineFirst (n := 7) (d := q) 3 (by decide) y z))))

private lemma ame7iff_S01_fano_zero {q : ℕ} (hq : 3 ≤ q) (hodd : Odd q)
    (π : Equiv.Perm (Fin 7)) (t : Fin 7)
    (hFano : ∀ i : Fin 7, (π i).1 < 3 ↔ ame7os_inFano t i = true)
    (x y : Config 3 q) : ame7iff_S01 q π x y = 0 := by
  have hq0 : 0 < q := by omega
  let v : Fin 7 → ZMod q := fun i => (ame7iff_ht t i : ZMod q)
  have hv : ∀ i : Fin 7, (π i).1 < 3 → v i = 0 := fun i hi => by
    simp [v, ame7iff_ht_vanish_fano t i ((hFano i).mp hi)]
  let dotZ : ℤ := ∑ i : Fin 7, ame7iff_cVec i * ame7iff_ht t i
  have hdot_cast : (∑ i : Fin 7, (ame7iff_cVec i : ZMod q) * v i) = (dotZ : ZMod q) := by
    dsimp only [dotZ, v]; push_cast; rfl
  have hshift : ame7iff_S01 q π x y = ame7os_char q (-(dotZ : ZMod q)) * ame7iff_S01 q π x y := by
    calc
      ame7iff_S01 q π x y
          = ∑ z : Config 4 q,
              ame7os_char q (ame7os_Q q (permuteConfig π
                (combineFirst (n := 7) (d := q) 3 (by decide) x (ame7os_shiftConfig4 q hq0 π v z)))) *
              star (ame7os_char q (ame7os_Q q (permuteConfig π
                (combineFirst (n := 7) (d := q) 3 (by decide) y (ame7os_shiftConfig4 q hq0 π v z))) +
                ame7iff_linC q (permuteConfig π
                (combineFirst (n := 7) (d := q) 3 (by decide) y (ame7os_shiftConfig4 q hq0 π v z))))) := by
            unfold ame7iff_S01
            exact (Equiv.sum_comp (ame7os_shiftConfig4 q hq0 π v) _).symm
      _ = ∑ z : Config 4 q,
            ame7os_char q (-(dotZ : ZMod q)) *
              (ame7os_char q (ame7os_Q q (permuteConfig π (combineFirst (n := 7) (d := q) 3 (by decide) x z))) *
                star (ame7os_char q (ame7os_Q q (permuteConfig π (combineFirst (n := 7) (d := q) 3 (by decide) y z)) +
                  ame7iff_linC q (permuteConfig π (combineFirst (n := 7) (d := q) 3 (by decide) y z))))) := by
            refine Finset.sum_congr rfl fun z _ => ?_
            rw [ame7os_permute_combine_shiftVec q hq0 π v hv x z,
              ame7os_permute_combine_shiftVec q hq0 π v hv y z,
              ame7os_star_char hq0, ame7os_star_char hq0,
              ← ame7os_char_add hq0, ← ame7os_char_add hq0, ← ame7os_char_add hq0]
            congr 1
            rw [ame7os_Q_shiftVec q hq0 v, ame7os_Q_shiftVec q hq0 v, ame7iff_linC_shiftVec q hq0 v,
              hdot_cast]
            have hquad_cancel :
                (∑ i : Fin 7, ∑ j : Fin 7, ame7os_gamma7 q i j * v i *
                    ((permuteConfig π (combineFirst (n := 7) (d := q) 3 (by decide) x z) j).1 : ZMod q)) -
                (∑ i : Fin 7, ∑ j : Fin 7, ame7os_gamma7 q i j * v i *
                    ((permuteConfig π (combineFirst (n := 7) (d := q) 3 (by decide) y z) j).1 : ZMod q)) = 0 := by
              rw [← Finset.sum_sub_distrib]
              simp_rw [← Finset.sum_sub_distrib]
              rw [Finset.sum_comm]
              refine Finset.sum_eq_zero fun j _ => ?_
              by_cases hj : (π j).1 < 3
              · have hcol0 : (∑ i : Fin 7, ame7os_gamma7 q i j * v i) = 0 := by
                  have hZ := ame7iff_ht_orth_gamma t j ((hFano j).mp hj)
                  have hcast : (∑ i : Fin 7, ame7os_gamma7 q i j * v i) =
                      ((∑ i : Fin 7, ame7os_gamma7Int i j * ame7iff_ht t i : ℤ) : ZMod q) := by
                    dsimp only [ame7os_gamma7, v]; push_cast; rfl
                  rw [hcast, hZ, Int.cast_zero]
                rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
                  hcol0, zero_mul, zero_mul, sub_self]
              · refine Finset.sum_eq_zero fun i _ => ?_
                simp [permuteConfig, combineFirst, hj]
            linear_combination hquad_cancel
      _ = ame7os_char q (-(dotZ : ZMod q)) * ame7iff_S01 q π x y := by
            rw [← Finset.mul_sum]; rfl
  have hne0 : -(dotZ : ZMod q) ≠ 0 := by
    intro h0
    have hpos : (dotZ : ZMod q) = 0 := neg_eq_zero.mp h0
    exact ame7os_goodDet_ne_zero hq hodd (ame7iff_ht_dot_cVec_good t) hpos
  have hmul : (1 - ame7os_char q (-(dotZ : ZMod q))) * ame7iff_S01 q π x y = 0 := by
    linear_combination hshift
  have hne1 : 1 - ame7os_char q (-(dotZ : ZMod q)) ≠ 0 :=
    sub_ne_zero.mpr (ame7os_char_ne_one hq0 hne0).symm
  exact (mul_eq_zero.mp hmul).resolve_left hne1

private lemma ame7iff_S10_fano_zero {q : ℕ} (hq : 3 ≤ q) (hodd : Odd q)
    (π : Equiv.Perm (Fin 7)) (t : Fin 7)
    (hFano : ∀ i : Fin 7, (π i).1 < 3 ↔ ame7os_inFano t i = true)
    (x y : Config 3 q) : ame7iff_S10 q π x y = 0 := by
  have hconj : ame7iff_S10 q π x y = star (ame7iff_S01 q π y x) := by
    unfold ame7iff_S10 ame7iff_S01
    rw [star_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [star_mul', star_star, mul_comm]
  rw [hconj, ame7iff_S01_fano_zero hq hodd π t hFano y x, star_zero]

/- ### Coupled Steane + shifted `C̄_7` state `|Ψ_{2q}⟩` for twice-odd `d = 2q` -/

private noncomputable def ame7iff_stateTwoOdd (q : ℕ) : StateVector 7 (2 * q) :=
  mkStateVector fun w =>
    let p := ame7c_splitConfig 7 2 q w
    let sc : ℂ := (((4 * Real.sqrt ((q : ℝ) ^ 7))⁻¹ : ℝ) : ℂ)
    if ame7os_inC p.1 = true then sc * ame7os_char q (ame7os_Q q p.2)
    else if ame7os_inC1 p.1 = true then sc * ame7os_char q (ame7os_Q q p.2 + ame7iff_linC q p.2)
    else 0

private lemma ame7iff_exists_two_mul_odd {q : ℕ} (hq : 3 ≤ q) (hodd : Odd q) :
    ExistsAME 7 (2 * q) := by
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsq : ((4 * Real.sqrt ((q : ℝ) ^ 7))⁻¹ : ℝ) ^ 2 = (16 * (q : ℝ) ^ 7)⁻¹ := by
    rw [inv_pow, mul_pow, Real.sq_sqrt (by positivity)]; norm_num
  have hsc_mul :
      (((4 * Real.sqrt ((q : ℝ) ^ 7))⁻¹ : ℝ) : ℂ) *
        star (((4 * Real.sqrt ((q : ℝ) ^ 7))⁻¹ : ℝ) : ℂ) = (16 * (q : ℂ) ^ 7)⁻¹ := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← sq, hsq]
    push_cast; rfl
  refine ⟨ame7iff_stateTwoOdd q, ?_, ?_⟩
  · have hfil : Finset.univ.filter (fun b : Config 7 2 => ame7os_inC b = true ∨ ame7os_inC1 b = true) =
        Finset.univ.image ame7os_encD := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hb; exact ⟨ame7os_decD b, ame7os_encD_decD_of_inD b hb⟩
      · rintro ⟨m, rfl⟩
        rw [ame7os_inC_encD, ame7os_inC1_encD, decide_eq_true_eq, decide_eq_true_eq]
        omega
    have hnorm_sq : ‖ame7iff_stateTwoOdd q‖ ^ 2 = 1 := by
      calc
        ‖ame7iff_stateTwoOdd q‖ ^ 2 = ∑ w : Config 7 (2 * q), ‖ame7iff_stateTwoOdd q w‖ ^ 2 := by
          simpa using (EuclideanSpace.norm_sq_eq (ame7iff_stateTwoOdd q))
        _ = ∑ p : Config 7 2 × Config 7 q,
              ‖ame7iff_stateTwoOdd q ((ame7c_splitConfig 7 2 q).symm p)‖ ^ 2 := by
            exact ((ame7c_splitConfig 7 2 q).symm.sum_comp _).symm
        _ = ∑ b : Config 7 2, ∑ u : Config 7 q,
              if ame7os_inC b = true ∨ ame7os_inC1 b = true then (16 * (q : ℝ) ^ 7)⁻¹ else 0 := by
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun u _ => ?_
            simp only [ame7iff_stateTwoOdd, mkStateVector_apply, Equiv.apply_symm_apply]
            by_cases hc : ame7os_inC b = true
            · rw [if_pos hc, if_pos (Or.inl hc)]
              simp only [norm_mul, ame7os_norm_char, mul_one, Complex.norm_real,
                Real.norm_eq_abs, sq_abs, hsq]
            · by_cases hc1 : ame7os_inC1 b = true
              · rw [if_neg hc, if_pos hc1, if_pos (Or.inr hc1)]
                simp only [norm_mul, ame7os_norm_char, mul_one, Complex.norm_real,
                  Real.norm_eq_abs, sq_abs, hsq]
              · simp [hc, hc1]
        _ = ∑ b : Config 7 2,
              if ame7os_inC b = true ∨ ame7os_inC1 b = true then ((16 : ℝ)⁻¹) else 0 := by
            refine Finset.sum_congr rfl fun b _ => ?_
            by_cases hb : ame7os_inC b = true ∨ ame7os_inC1 b = true
            · simp only [if_pos hb, Finset.sum_const, Finset.card_univ, card_config, nsmul_eq_mul]
              push_cast
              field_simp [hqR]
            · simp [hb]
        _ = ((Finset.univ.image ame7os_encD).card : ℝ) * (16 : ℝ)⁻¹ := by
            rw [← Finset.sum_filter, hfil, Finset.sum_const, nsmul_eq_mul]
        _ = 1 := by
            rw [Finset.card_image_of_injective _ ame7os_encD_injective, Finset.card_univ,
              Fintype.card_fin]
            norm_num
    exact (isNormalized_iff_norm_sq_eq_one _).2 hnorm_sq
  · intro π
    ext x y
    set rx := (ame7c_splitConfig 3 2 q x).1
    set ux := (ame7c_splitConfig 3 2 q x).2
    set ry := (ame7c_splitConfig 3 2 q y).1
    set uy := (ame7c_splitConfig 3 2 q y).2
    let C00 : ℂ := ∑ bz : Config 4 2,
      if ame7os_inC (permuteConfig π (combineFirst (n := 7) (d := 2) 3 (by decide) rx bz)) = true ∧
         ame7os_inC (permuteConfig π (combineFirst (n := 7) (d := 2) 3 (by decide) ry bz)) = true
      then 1 else 0
    let C11 : ℂ := ∑ bz : Config 4 2,
      if ame7os_inC1 (permuteConfig π (combineFirst (n := 7) (d := 2) 3 (by decide) rx bz)) = true ∧
         ame7os_inC1 (permuteConfig π (combineFirst (n := 7) (d := 2) 3 (by decide) ry bz)) = true
      then 1 else 0
    let C01 : ℂ := ∑ bz : Config 4 2,
      if ame7os_inC (permuteConfig π (combineFirst (n := 7) (d := 2) 3 (by decide) rx bz)) = true ∧
         ame7os_inC1 (permuteConfig π (combineFirst (n := 7) (d := 2) 3 (by decide) ry bz)) = true
      then 1 else 0
    let C10 : ℂ := ∑ bz : Config 4 2,
      if ame7os_inC1 (permuteConfig π (combineFirst (n := 7) (d := 2) 3 (by decide) rx bz)) = true ∧
         ame7os_inC (permuteConfig π (combineFirst (n := 7) (d := 2) 3 (by decide) ry bz)) = true
      then 1 else 0
    have hdecomp :
        reducedDensityFirst (n := 7) (d := 2 * q) 3 (by decide)
            (permuteState π (ame7iff_stateTwoOdd q)) x y =
          (16 * (q : ℂ) ^ 7)⁻¹ *
            (C00 * ame7os_S00 q π ux uy + C11 * ame7iff_S11 q π ux uy +
             C01 * ame7iff_S01 q π ux uy + C10 * ame7iff_S10 q π ux uy) := by
      unfold reducedDensityFirst
      rw [← (ame7c_splitConfig 4 2 q).symm.sum_comp, Fintype.sum_prod_type]
      have hterm : ∀ bz : Config 4 2, ∀ uz : Config 4 q,
          let bx := permuteConfig π (combineFirst (n := 7) (d := 2) 3 (by decide) rx bz)
          let by_ := permuteConfig π (combineFirst (n := 7) (d := 2) 3 (by decide) ry bz)
          let wx := permuteConfig π (combineFirst (n := 7) (d := q) 3 (by decide) ux uz)
          let wy := permuteConfig π (combineFirst (n := 7) (d := q) 3 (by decide) uy uz)
          permuteState π (ame7iff_stateTwoOdd q)
              (combineFirst (n := 7) (d := 2 * q) 3 (by decide) x
                ((ame7c_splitConfig 4 2 q).symm (bz, uz))) *
            star (permuteState π (ame7iff_stateTwoOdd q)
              (combineFirst (n := 7) (d := 2 * q) 3 (by decide) y
                ((ame7c_splitConfig 4 2 q).symm (bz, uz)))) =
          (16 * (q : ℂ) ^ 7)⁻¹ *
            ((if ame7os_inC bx = true ∧ ame7os_inC by_ = true then (1 : ℂ) else 0) *
                (ame7os_char q (ame7os_Q q wx) * star (ame7os_char q (ame7os_Q q wy))) +
             (if ame7os_inC1 bx = true ∧ ame7os_inC1 by_ = true then (1 : ℂ) else 0) *
                (ame7os_char q (ame7os_Q q wx + ame7iff_linC q wx) *
                  star (ame7os_char q (ame7os_Q q wy + ame7iff_linC q wy))) +
             (if ame7os_inC bx = true ∧ ame7os_inC1 by_ = true then (1 : ℂ) else 0) *
                (ame7os_char q (ame7os_Q q wx) *
                  star (ame7os_char q (ame7os_Q q wy + ame7iff_linC q wy))) +
             (if ame7os_inC1 bx = true ∧ ame7os_inC by_ = true then (1 : ℂ) else 0) *
                (ame7os_char q (ame7os_Q q wx + ame7iff_linC q wx) *
                  star (ame7os_char q (ame7os_Q q wy)))) := by
        intro bz uz
        dsimp only
        set bx := permuteConfig π (combineFirst (n := 7) (d := 2) 3 (by decide) rx bz)
        set by_ := permuteConfig π (combineFirst (n := 7) (d := 2) 3 (by decide) ry bz)
        set wx := permuteConfig π (combineFirst (n := 7) (d := q) 3 (by decide) ux uz)
        set wy := permuteConfig π (combineFirst (n := 7) (d := q) 3 (by decide) uy uz)
        have hbx : permuteConfig π (combineFirst (n := 7) (d := 2) 3 (by decide) (ame7c_splitConfig 3 2 q x).1 bz) = bx := rfl
        have hby : permuteConfig π (combineFirst (n := 7) (d := 2) 3 (by decide) (ame7c_splitConfig 3 2 q y).1 bz) = by_ := rfl
        have hwx : permuteConfig π (combineFirst (n := 7) (d := q) 3 (by decide) (ame7c_splitConfig 3 2 q x).2 uz) = wx := rfl
        have hwy : permuteConfig π (combineFirst (n := 7) (d := q) 3 (by decide) (ame7c_splitConfig 3 2 q y).2 uz) = wy := rfl
        simp only [permuteState_apply, ame7iff_stateTwoOdd,
          ame7c_splitConfig_permute_combine, Equiv.apply_symm_apply, hbx, hby, hwx, hwy]
        have hdisx := ame7os_inC_inC1_disjoint bx
        have hdisy := ame7os_inC_inC1_disjoint by_
        by_cases hx0 : ame7os_inC bx = true <;> by_cases hx1 : ame7os_inC1 bx = true
        · exact (hdisx ⟨hx0, hx1⟩).elim
        all_goals
          by_cases hy0 : ame7os_inC by_ = true <;> by_cases hy1 : ame7os_inC1 by_ = true
          · exact (hdisy ⟨hy0, hy1⟩).elim
          all_goals
            simp only [hx0, hx1, hy0, hy1, Bool.false_eq_true, ↓reduceIte, and_self, and_true,
              true_and, and_false, false_and, zero_mul, mul_zero, one_mul, add_zero, zero_add,
              star_zero, star_mul']
            try rw [mul_mul_mul_comm, hsc_mul]
      simp_rw [hterm, ← Finset.mul_sum]
      congr 1
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      rfl
    have hdiagC : C00 + C11 = if rx = ry then (2 : ℂ) else 0 := by
      by_cases hr : rx = ry
      · rw [if_pos hr]
        dsimp only [C00, C11]
        simp only [← hr]
        rw [← Finset.sum_add_distrib]
        have hpt : ∀ bz : Config 4 2,
            (if ame7os_inC (permuteConfig π (combineFirst (n := 7) (d := 2) 3 (by decide) rx bz)) = true ∧
                ame7os_inC (permuteConfig π (combineFirst (n := 7) (d := 2) 3 (by decide) rx bz)) = true
             then (1 : ℂ) else 0) +
            (if ame7os_inC1 (permuteConfig π (combineFirst (n := 7) (d := 2) 3 (by decide) rx bz)) = true ∧
                ame7os_inC1 (permuteConfig π (combineFirst (n := 7) (d := 2) 3 (by decide) rx bz)) = true
             then (1 : ℂ) else 0) =
            if ame7os_inC (permuteConfig π (combineFirst (n := 7) (d := 2) 3 (by decide) rx bz)) = true ∨
               ame7os_inC1 (permuteConfig π (combineFirst (n := 7) (d := 2) 3 (by decide) rx bz)) = true
            then (1 : ℂ) else 0 := by
          intro bz
          have hdis := ame7os_inC_inC1_disjoint (permuteConfig π (combineFirst (n := 7) (d := 2) 3 (by decide) rx bz))
          by_cases h0 : ame7os_inC (permuteConfig π (combineFirst (n := 7) (d := 2) 3 (by decide) rx bz)) = true <;>
            by_cases h1 : ame7os_inC1 (permuteConfig π (combineFirst (n := 7) (d := 2) 3 (by decide) rx bz)) = true
          · exact absurd ⟨h0, h1⟩ hdis
          · simp [h0, h1]
          · simp [h0, h1]
          · simp [h0, h1]
        simp_rw [hpt, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hbij :
            (Finset.univ.filter fun bz : Config 4 2 =>
              ame7os_inC (permuteConfig π (combineFirst (n := 7) (d := 2) 3 (by decide) rx bz)) = true ∨
              ame7os_inC1 (permuteConfig π (combineFirst (n := 7) (d := 2) 3 (by decide) rx bz)) = true).card =
            (Finset.univ.filter fun m : Fin 16 => ame7os_projL π m = rx).card := by
          symm
          refine Finset.card_bij (fun m _ => ame7os_projR π m) ?_ ?_ ?_
          · intro m hm
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
            have heq := (ame7os_encD_eq_combine_iff π m rx (ame7os_projR π m)).mpr ⟨hm, rfl⟩
            rw [← heq, ame7os_inC_encD, ame7os_inC1_encD, decide_eq_true_eq, decide_eq_true_eq]
            omega
          · intro m₁ hm₁ m₂ hm₂ hR
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm₁ hm₂
            have h1 := (ame7os_encD_eq_combine_iff π m₁ rx (ame7os_projR π m₁)).mpr ⟨hm₁, rfl⟩
            have h2 := (ame7os_encD_eq_combine_iff π m₂ rx (ame7os_projR π m₂)).mpr ⟨hm₂, rfl⟩
            rw [hR] at h1
            exact ame7os_encD_injective (h1.trans h2.symm)
          · intro bz hbz
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hbz
            let m := ame7os_decD (permuteConfig π (combineFirst (n := 7) (d := 2) 3 (by decide) rx bz))
            have hm := ame7os_encD_decD_of_inD _ hbz
            rcases (ame7os_encD_eq_combine_iff π m rx bz).mp hm with ⟨hL, hR⟩
            exact ⟨m, by simp [hL], hR⟩
        rw [hbij, ame7os_projL_fiber_card π rx]; norm_num
      · rw [if_neg hr]
        have h00 : C00 = 0 := Finset.sum_eq_zero fun bz _ => by
          by_cases h : ame7os_inC (permuteConfig π (combineFirst (n := 7) (d := 2) 3 (by decide) rx bz)) = true ∧
              ame7os_inC (permuteConfig π (combineFirst (n := 7) (d := 2) 3 (by decide) ry bz)) = true
          · exact absurd (ame7os_same_coset_eq_of_agree_B π (Or.inl h)) hr
          · simp [h]
        have h11 : C11 = 0 := Finset.sum_eq_zero fun bz _ => by
          by_cases h : ame7os_inC1 (permuteConfig π (combineFirst (n := 7) (d := 2) 3 (by decide) rx bz)) = true ∧
              ame7os_inC1 (permuteConfig π (combineFirst (n := 7) (d := 2) 3 (by decide) ry bz)) = true
          · exact absurd (ame7os_same_coset_eq_of_agree_B π (Or.inr h)) hr
          · simp [h]
        rw [h00, h11, add_zero]
    have hcross : C01 * ame7iff_S01 q π ux uy = 0 ∧ C10 * ame7iff_S10 q π ux uy = 0 := by
      by_cases hfano : ∃ t : Fin 7, ∀ i : Fin 7, (π i).1 < 3 ↔ ame7os_inFano t i = true
      · rcases hfano with ⟨t, ht⟩
        rw [ame7iff_S01_fano_zero hq hodd π t ht ux uy,
          ame7iff_S10_fano_zero hq hodd π t ht ux uy, mul_zero, mul_zero]
        exact ⟨rfl, rfl⟩
      · have h01 : C01 = 0 := Finset.sum_eq_zero fun bz _ => by
          by_cases h : ame7os_inC (permuteConfig π (combineFirst (n := 7) (d := 2) 3 (by decide) rx bz)) = true ∧
              ame7os_inC1 (permuteConfig π (combineFirst (n := 7) (d := 2) 3 (by decide) ry bz)) = true
          · exact absurd (ame7os_cross_coset_implies_fano π (Or.inl h)) hfano
          · simp [h]
        have h10 : C10 = 0 := Finset.sum_eq_zero fun bz _ => by
          by_cases h : ame7os_inC1 (permuteConfig π (combineFirst (n := 7) (d := 2) 3 (by decide) rx bz)) = true ∧
              ame7os_inC (permuteConfig π (combineFirst (n := 7) (d := 2) 3 (by decide) ry bz)) = true
          · exact absurd (ame7os_cross_coset_implies_fano π (Or.inr h)) hfano
          · simp [h]
        rw [h01, h10, zero_mul, zero_mul]
        exact ⟨rfl, rfl⟩
    rw [hdecomp, ame7os_S00_eq hq hodd π ux uy, ame7iff_S11_eq hq hodd π ux uy,
      hcross.1, hcross.2, add_zero, add_zero, ← add_mul, hdiagC]
    simp only [maximallyMixed, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    have heq_iff : x = y ↔ rx = ry ∧ ux = uy := by
      constructor
      · rintro rfl; exact ⟨rfl, rfl⟩
      · intro ⟨ha, hb⟩
        exact (ame7c_splitConfig 3 2 q).injective (Prod.ext ha hb)
    by_cases hxy : x = y
    · rcases heq_iff.mp hxy with ⟨ha, hb⟩
      rw [if_pos hxy, if_pos ha, if_pos hb, mul_one, card_config]
      push_cast
      field_simp [hqC]
      try ring
    · rw [if_neg hxy, mul_zero]
      by_cases ha : rx = ry
      · have hb : ux ≠ uy := fun h => hxy (heq_iff.mpr ⟨ha, h⟩)
        rw [if_neg hb, mul_zero, mul_zero]
      · rw [if_neg ha, zero_mul, mul_zero]

/- ### Main Classification Theorem -/

private lemma ame7iff_exists_ge_three : ∀ d : ℕ, 3 ≤ d → ExistsAME 7 d := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd
    by_cases hodd : d % 2 = 1
    · exact ame7os_exists_odd hd ⟨d / 2, by omega⟩
    · by_cases hmod4 : d % 4 = 2
      · rw [show d = 2 * (d / 2) by omega]
        exact ame7iff_exists_two_mul_odd (by omega) ⟨(d / 2) / 2, by omega⟩
      · by_cases h4 : d = 4
        · subst h4; exact ame7c_exists_four
        · by_cases h8 : d = 8
          · subst h8; exact ame7c_exists_eight
          · rw [show d = 4 * (d / 4) by omega]
            exact ame7c_existsAME_mul ame7c_exists_four (ih (d / 4) (by omega) (by omega))

theorem ame_7_exists_iff (d : ℕ) (hd : 2 ≤ d) : ExistsAME 7 d ↔ 3 ≤ d := by
  constructor
  · intro hex
    by_contra hlt
    have hd2 : d = 2 := by omega
    subst hd2
    exact ame_7_2_not_exists hex
  · exact ame7iff_exists_ge_three d

end OpenProofs.OpenQuantumProblem35
