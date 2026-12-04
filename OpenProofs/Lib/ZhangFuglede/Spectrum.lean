import OpenProofs.Lib.ZhangFuglede.Characters
import OpenProofs.Lib.ZhangFuglede.Lift

namespace OpenProofs.Lib.ZhangFuglede

noncomputable section

open scoped ComplexConjugate

def zf_freq (b : Fin 60 → ZFGroup) (w : ZFIndex) : Fin 2 → ℝ :=
  ![((b w.1).1.val + (w.2.1.val : ℝ) / 49) / 60, ((b w.1).2.val + (w.2.2.val : ℝ) / 49) / 12]

def zf_base (a b : Fin 60 → ZFGroup) (v u : ZFIndex) (i : Fin 60) : ℝ :=
  (zf_freq b v 0 - zf_freq b u 0) * (a i).1.val + (zf_freq b v 1 - zf_freq b u 1) * (a i).2.val

def zf_factor (s t l : Fin 49) : ℂ :=
  ZMod.stdAddChar (N := 49) ((l.val : ZMod 49) * ((s.val : ZMod 49) - t.val))

theorem zf_factor_sum {s t : Fin 49} (h : s ≠ t) : ∑ l, zf_factor s t l = 0 := by
  let w : ZMod 49 := (s.val : ZMod 49) - t.val
  have castFin (x : Fin 49) : (x.val : ZMod 49) = x := ZMod.natCast_zmod_val (n := 49) x
  have hw : w ≠ 0 := by
    apply sub_ne_zero.mpr
    intro e
    rw [castFin s, castFin t] at e
    exact h e
  have H := AddChar.sum_mulShift w (ZMod.isPrimitive_stdAddChar 49)
  rw [if_neg hw] at H
  change ∑ l : Fin 49, (ZMod.stdAddChar (N := 49) ((l.val : ZMod 49) * w) : ℂ) = 0
  refine (Finset.sum_congr rfl fun l _ => ?_).trans (H.trans Nat.cast_zero)
  exact congrArg (fun x : ZMod 49 => (ZMod.stdAddChar (N := 49) (x * w) : ℂ)) (castFin l)

theorem zf_factor_real (s t l : Fin 49) :
    zf_ch (((s.val : ℝ) - t.val) * l.val / 49) = zf_factor s t l := by
  refine (Eq.trans (congrArg zf_ch ?_) (zf_ch_rat 49 (((s.val : ℤ) - t.val) * l.val))).trans ?_
  · push_cast; rfl
  · unfold zf_factor
    exact congrArg (fun x : ZMod 49 => (ZMod.stdAddChar (N := 49) x : ℂ)) (by push_cast; ring)

theorem zf_row_factor (a b : Fin 60 → ZFGroup) (v u : ZFIndex) (j : ZFIndex) :
    exponentialCharacter (zf_freq b v) (zf_real (zf_lift a j)) *
      conj (exponentialCharacter (zf_freq b u) (zf_real (zf_lift a j))) =
      zf_ch (zf_base a b v u j.1) * zf_factor v.2.1 u.2.1 j.2.1 * zf_factor v.2.2 u.2.2 j.2.2 := by
  rw [zf_exp, zf_exp, ← zf_ch_sub, ← zf_factor_real, ← zf_factor_real, ← zf_ch_add, ← zf_ch_add]
  let m : ℤ := ((b v.1).1.val - ((b u.1).1.val : ℤ))*j.2.1.val +
    ((b v.1).2.val - ((b u.1).2.val : ℤ))*j.2.2.val
  rw [← mul_one (zf_ch (_ + _)), ← zf_ch_int m, ← zf_ch_add]
  congr 1
  simp [zf_dot, Fin.sum_univ_two, zf_real, zf_lift, zf_freq, zf_base, m]
  ring

theorem zf_base_same (a b : Fin 60 → ZFGroup) (v u i : Fin 60) (s : Fin 49 × Fin 49) :
    zf_ch (zf_base a b (v,s) (u,s) i) =
      ZMod.stdAddChar (N := 60) (zf_phaseZ (b v) (a i) - zf_phaseZ (b u) (a i)) := by
  let m (j : Fin 60) : ℤ := (b j).1.val * ((a i).1.val : ℤ) + 5 * (b j).2.val * (a i).2.val
  have hr : zf_base a b (v,s) (u,s) i = ((m v - m u : ℤ) : ℝ) / 60 := by
    simp [m, zf_base, zf_freq]
    ring
  rw [hr]
  refine (zf_ch_rat 60 (m v - m u)).trans ?_
  exact congrArg (fun x : ZMod 60 => (ZMod.stdAddChar (N := 60) x : ℂ)) (by
    dsimp only [m, zf_phaseZ]
    push_cast
    ring)

/-- The lifted character rows are mutually orthogonal and span all functions on the lifted points. -/
theorem finite_spectrum_F49 (a b : Fin 60 → ZFGroup)
    (base : ∀ v u : Fin 60, v ≠ u → ∑ i, ZMod.stdAddChar (N := 60)
      (zf_phaseZ (b v) (a i) - zf_phaseZ (b u) (a i)) = 0) :
    (Pairwise fun u v => inner ℂ (zf_rows (zf_lift a) (zf_freq b u)) (zf_rows (zf_lift a) (zf_freq b v)) = 0) ∧
      Submodule.span ℂ (Set.range fun u => zf_rows (zf_lift a) (zf_freq b u)) = ⊤ := by
  have ho : Pairwise fun u v => inner ℂ (zf_rows (zf_lift a) (zf_freq b u)) (zf_rows (zf_lift a) (zf_freq b v)) = 0 := by
    rintro ⟨u,s,t⟩ ⟨v,p,q⟩ h
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, zf_rows, PiLp.toLp_apply, zf_row_factor]
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, ← Finset.mul_sum, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
    by_cases hp : p = s
    · subst p
      by_cases hq : q = t
      · subst q
        have hv : v ≠ u := fun he => h (by rw [he])
        have hs0 : ∑ i : Fin 60, zf_ch (zf_base a b (v, s, t) (u, s, t) i) = 0 :=
          (Finset.sum_congr rfl fun i _ => zf_base_same a b v u i (s, t)).trans (base v u hv)
        rw [hs0, zero_mul]
      · simp [zf_factor_sum hq]
    · simp [zf_factor_sum hp]
  have nz (u : ZFIndex) : zf_rows (zf_lift a) (zf_freq b u) ≠ 0 := by
    intro h
    have he := congrArg (fun x : EuclideanSpace ℂ ZFIndex => x (0,0,0)) h
    exact Complex.exp_ne_zero _ he
  exact ⟨ho, (linearIndependent_of_ne_zero_of_inner_eq_zero nz ho).span_eq_top_of_card_eq_finrank' (by simp)⟩

end

end OpenProofs.Lib.ZhangFuglede
