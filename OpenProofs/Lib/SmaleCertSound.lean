import OpenProofs.Lib.SmaleRootInclusion
import OpenProofs.Lib.SmaleCertTree
import OpenProofs.Lib.SmaleCertNodes
import Mathlib

namespace OpenProofs.Lib.SmaleCert

open Polynomial

/-- grid coordinate → real number (unit `2^-64`, offset `2^66`) -/
noncomputable def toR (X : ℕ) : ℝ := ((X : ℝ) - 2 ^ 66) / 2 ^ 64
noncomputable def toC (X Y : ℕ) : ℂ := ⟨toR X, toR Y⟩
/-- signed pair `(xp - xm) + i (yp - ym)` -/
noncomputable def pairC (xp xm yp ym : ℕ) : ℂ := ⟨(xp : ℝ) - xm, (yp : ℝ) - ym⟩

/-- the closed square of half-width `H` grid units around the grid point `(X, Y)` -/
def InBox (X Y H : ℕ) (z : ℂ) : Prop :=
  |z.re - toR X| ≤ (H : ℝ) / 2 ^ 64 ∧ |z.im - toR Y| ≤ (H : ℝ) / 2 ^ 64

noncomputable def cS : ℝ := 170849 / 2 ^ 18
noncomputable def xiC (j : Fin XI.length) : ℂ := toC XI[j.1].1 XI[j.1].2
noncomputable def poleC (k : Fin PL.length) : ℂ := toC PL[k.1].px PL[k.1].py
noncomputable def resC (k : Fin PL.length) : ℂ :=
  pairC PL[k.1].bxp PL[k.1].bxm PL[k.1].byp PL[k.1].bym / 2 ^ 18

/-- `q(z) = ∏ (z - ξ_j) / C^80` -/
noncomputable def qPoly : ℂ[X] := C (((cS : ℂ)⁻¹) ^ 80) * ∏ j : Fin XI.length, (X - C (xiC j))
/-- `g(z) = f(z)/z = 1 + ∑ b_k z / (z - p_k)` -/
noncomputable def Gfun (z : ℂ) : ℂ := 1 + ∑ k : Fin PL.length, resC k * z / (z - poleC k)
/-- `f'(z) = 1 + ∑ b_k (1 - p_k² / (z - p_k)²)` -/
noncomputable def Fpfun (z : ℂ) : ℂ :=
  1 + ∑ k : Fin PL.length, resC k * (1 - poleC k ^ 2 / (z - poleC k) ^ 2)

theorem toR_OFF : toR OFF = 0 := by norm_num [toR, OFF]

theorem smale_adiff_cast (x y : ℕ) : (adiff x y : ℝ) = |(x : ℝ) - y| := by
  rcases le_total x y with h | h
  · simp [adiff, Nat.sub_eq_zero_of_le h, Nat.cast_sub h, abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h : (x : ℝ) ≤ y))]
  · simp [adiff, Nat.sub_eq_zero_of_le h, Nat.cast_sub h, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h : (y : ℝ) ≤ x))]

theorem smale_xiBound_mem {l : List (ℕ × ℕ)} (h : xiBound l = true)
    {r : ℕ × ℕ} (hr : r ∈ l) : adiff r.1 OFF ≤ XB ∧ adiff r.2 OFF ≤ XB := by
  induction l with
  | nil => simp at hr
  | cons a l ih =>
    change ((Nat.ble _ _ && Nat.ble _ _) && xiBound l) = true at h
    simp only [Bool.and_eq_true, Nat.ble_eq] at h
    rcases List.mem_cons.mp hr with rfl | hmem
    · exact h.1
    · exact ih h.2 hmem

theorem smale_toR_bound {x : ℕ} (h : adiff x OFF ≤ XB) : |toR x| ≤ 27 / 26 := by
  have hh : (adiff x OFF : ℝ) ≤ XB := by exact_mod_cast h
  rw [smale_adiff_cast] at hh
  norm_num [toR, OFF, XB, T46, abs_div] at hh ⊢
  linarith

theorem smale_xi_coord (j : Fin XI.length) :
    |(xiC j).re| ≤ 27 / 26 ∧ |(xiC j).im| ≤ 27 / 26 := by
  obtain ⟨hx, hy⟩ := smale_xiBound_mem xi_bound_ok (List.getElem_mem (l := XI) j.2)
  exact ⟨smale_toR_bound hx, smale_toR_bound hy⟩

theorem smale_qnorm (z : ℂ) :
    ‖qPoly.eval z‖ = ∏ j : Fin XI.length, (‖z - xiC j‖ / cS) := by
  have hc : 0 < cS := by norm_num [cS]
  simp only [qPoly, eval_mul, eval_C, eval_prod, eval_sub, eval_X, norm_mul, norm_pow,
    norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc, norm_prod, div_eq_mul_inv, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, lens_ok.1, inv_pow]
  ring

/-- Equal lower bounds for all eighty factors give a lower bound for the full product. -/
theorem smale_qnorm_lower (z : ℂ) (b : ℝ) (hb : 0 ≤ b)
    (h : ∀ j, b ≤ ‖z - xiC j‖ / cS) : b ^ 80 ≤ ‖qPoly.eval z‖ := by
  rw [smale_qnorm]
  calc
    b ^ 80 = ∏ _j : Fin XI.length, b := by simp only [Finset.prod_const, Finset.card_univ,
                                          Fintype.card_fin, lens_ok.1]
    _ ≤ _ := Finset.prod_le_prod (fun _ _ => hb) (fun j _ => h j)

theorem exterior {z : ℂ} (hz : ¬ InBox OFF OFF H0 z) : 1 < ‖qPoly.eval z‖ := by
  have hc : 0 < cS := by norm_num [cS]
  have ha : (1 : ℝ) < (4 / 3 : ℝ)^80 := one_lt_pow₀ (by norm_num) (by decide)
  apply ha.trans_le (smale_qnorm_lower z _ (by norm_num) ?_)
  intro j
  rw [le_div_iff₀ hc]
  have ⟨hx, hy⟩ := smale_xi_coord j
  have hcoord (a b : ℝ) (hbig : 2 < |a|) (hsmall : |b| ≤ 27 / 26) :
      4 / 3 * cS ≤ |a - b| := by
    have ht := abs_sub_abs_le_abs_sub a b
    norm_num [cS]
    linarith
  norm_num [InBox, toR_OFF, H0] at hz
  by_cases hre : |z.re| ≤ 2
  · exact (hcoord _ _ (hz hre) hy).trans
      (Complex.abs_im_le_norm (z - xiC j))
  · exact (hcoord _ _ (lt_of_not_ge hre) hx).trans (Complex.abs_re_le_norm (z - xiC j))

theorem growth : ∀ z : ℂ, 7 ≤ ‖z‖ → ‖z‖ ≤ ‖qPoly.eval z‖ := by
  intro z hz
  apply (le_self_pow₀ (by linarith : 1 ≤ ‖z‖) (by decide : 80 ≠ 0)).trans
  apply smale_qnorm_lower z _ (norm_nonneg z)
  intro j
  have ⟨hx, hy⟩ := smale_xi_coord j
  have ht := norm_sub_norm_le z (xiC j)
  have hs := Complex.norm_le_abs_re_add_abs_im (xiC j)
  rw [le_div_iff₀ (show 0 < cS by norm_num [cS])]
  norm_num [cS]
  linarith

/-- An even-width grid interval is covered by its two half-sized intervals. -/
theorem smale_half_interval {x H : ℕ} {r : ℝ} (hx : H ≤ x)
    (he : H / 2 + H / 2 = H) (hr : |r - toR x| ≤ (H : ℝ) / 2^64) :
    |r - toR (x - H / 2)| ≤ (H / 2 : ℕ) / (2^64 : ℝ) ∨
    |r - toR (x + H / 2)| ≤ (H / 2 : ℕ) / (2^64 : ℝ) := by
  have hd : H / 2 ≤ x := by omega
  have he' : ((H / 2 : ℕ) : ℝ) + (H / 2 : ℕ) = H := by exact_mod_cast he
  simp only [toR, Nat.cast_sub hd, Nat.cast_add, abs_le] at hr ⊢
  rcases le_total r (toR x) with h | h <;> unfold toR at h
  · left; constructor <;> linarith
  · right; constructor <;> linarith

/-- Induction on the certificate tree transports the three leaf conclusions to every point
of the root square. The three premises can be proved independently of the tree data. -/
theorem smale_tree_cover (P : ℂ → Prop)
    (ho : ∀ x y h z, qOut x y h = true → InBox x y h z → P z)
    (hi : ∀ x y h z, qIn x y h = true → InBox x y h z → P z)
    (hb : ∀ x y h z, gT x y h = true → InBox x y h z → P z)
    (t : QT) {x y H : ℕ} (hx : H ≤ x) (hy : H ≤ y) (ht : chk t x y H = true)
    {z : ℂ} (hz : InBox x y H z) : P z := by
  induction t generalizing x y H with
  | o => exact ho x y H z ht hz
  | i => exact hi x y H z ht hz
  | b => exact hb x y H z ht hz
  | n a t₂ c d ia ib ic id' =>
    let k := H / 2
    change (Nat.beq (k+k) H && (chk a (x-k) (y-k) k &&
      (chk t₂ (x+k) (y-k) k && (chk c (x-k) (y+k) k && chk d (x+k) (y+k) k)))) = true at ht
    simp only [Bool.and_eq_true, Nat.beq_eq] at ht
    obtain ⟨he, h₁, h₂, h₃, h₄⟩ := ht
    rcases smale_half_interval hx he hz.1 with hxl | hxr <;>
      rcases smale_half_interval hy he hz.2 with hyl | hyr
    · exact ia (by omega) (by omega) h₁ ⟨hxl, hyl⟩
    · exact ic (by omega) (by omega) h₃ ⟨hxl, hyr⟩
    · exact ib (by omega) (by omega) h₂ ⟨hxr, hyl⟩
    · exact id' (by omega) (by omega) h₄ ⟨hxr, hyr⟩

theorem smale_polesOut_mem {l : List Pole} (h : polesOut l = true) {p : Pole} (hp : p ∈ l) :
    qOut p.px p.py 0 = true := by
  induction l with
  | nil => simp at hp
  | cons a l ih =>
    change (qOut a.px a.py 0 && polesOut l) = true at h
    obtain ⟨ha, hl⟩ := Bool.and_eq_true_iff.mp h
    rcases List.mem_cons.mp hp with rfl | hm
    · exact ha
    · exact ih hl hm

def smaleGridSq (x y : ℕ) (r : ℕ × ℕ) : ℕ :=
  adiff x r.1 * adiff x r.1 + adiff y r.2 * adiff y r.2

theorem smale_qInFin_point {p a b c d t : ℕ} (h : qInFin p a b c d t = true) : p < CONST := by
  unfold qInFin at h
  obtain ⟨_, h⟩ := Bool.and_eq_true_iff.mp h
  apply Nat.lt_of_mul_lt_mul_right (a := MF16)
  apply (Nat.blt_eq.mp h).trans_le
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.sub_le _ _) _)

theorem smale_qOutFin_point {p a b c d t v : ℕ} (h : qOutFin p a b c d t v = true) : CONST < p := by
  unfold qOutFin at h
  obtain ⟨_, h⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨_, h⟩ := Bool.and_eq_true_iff.mp h
  apply Nat.lt_of_mul_lt_mul_right (a := MF16)
  apply (Nat.blt_eq.mp h).trans_le
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.sub_le _ _) _)

theorem smale_qIn_point_prod (x y : ℕ) (l : List (ℕ × ℕ)) (p a b c d t : ℕ)
    (h : qInGo x y 0 0 0 0 l p a b c d t = true) :
    p * (l.map (smaleGridSq x y)).prod < CONST := by
  induction l generalizing p a b c d t with
  | nil => simpa using smale_qInFin_point h
  | cons r l ih =>
    let n := smaleGridSq x y r
    change (cond (Nat.ble 0 n && Nat.blt 0 n) _ _) = true at h
    rw [Bool.cond_eq_ite] at h
    split at h
    · rw [List.map_cons, List.prod_cons, ← Nat.mul_assoc]
      exact ih (p * smaleGridSq x y r) _ _ _ _ _ h
    · rw [List.map_cons, List.prod_cons, ← Nat.mul_assoc]
      exact ih (p * smaleGridSq x y r) _ _ _ _ _ h

theorem smale_qOut_point_prod (x y : ℕ) (l : List (ℕ × ℕ)) (p a b c d t v : ℕ)
    (h : qOutGo x y 0 0 0 0 l p a b c d t v = true) :
    CONST < p * (l.map (smaleGridSq x y)).prod := by
  induction l generalizing p a b c d t v with
  | nil => simpa using smale_qOutFin_point h
  | cons r l ih =>
    unfold qOutGo at h
    simp only [Bool.cond_eq_ite, Nat.ble_eq, Nat.zero_le, if_true] at h
    rw [List.map_cons, List.prod_cons, ← Nat.mul_assoc]
    exact ih (p * smaleGridSq x y r) _ _ _ _ _ _ h

theorem smale_grid_sq_dist (x y : ℕ) (r : ℕ × ℕ) :
    (‖toC x y - toC r.1 r.2‖ / cS)^2 = (smaleGridSq x y r : ℝ) / (CB : ℝ)^2 := by
  rw [div_pow, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, smaleGridSq, Nat.cast_add, Nat.cast_pow, smale_adiff_cast,
    ← sq, sq_abs]
  norm_num [toC, toR, cS, CB, T46]
  ring

theorem smale_grid_qnorm_sq (x y : ℕ) : ‖qPoly.eval (toC x y)‖^2 =
    ((XI.map (smaleGridSq x y)).prod : ℝ) / CONST := by
  have hc : (CONST : ℝ) = (CB : ℝ)^160 := Nat.cast_pow CB 160
  rw [hc, smale_qnorm, ← Finset.prod_pow]
  simp_rw [xiC, smale_grid_sq_dist]
  rw [Finset.prod_div_distrib, ← Nat.cast_prod, Fin.prod_univ_fun_getElem]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, lens_ok.1,
    ← pow_mul, Nat.reduceMul]

theorem q_zero_lt_one : ‖qPoly.eval 0‖ < 1 := by
  have h := smale_qIn_point_prod OFF OFF XI 1 0 0 0 0 0 origin_ok
  rw [one_mul] at h
  have hC : (0 : ℝ) < CONST := by exact_mod_cast (show 0 < CONST by decide)
  have hgrid := smale_grid_qnorm_sq OFF OFF
  have hc : toC OFF OFF = 0 := Complex.ext (by simp [toC, toR_OFF]) (by simp [toC, toR_OFF])
  rw [hc] at hgrid
  have hsq : ‖qPoly.eval 0‖^2 < 1 := by rw [hgrid, div_lt_one hC]; exact_mod_cast h
  exact (sq_lt_one_iff₀ (norm_nonneg _)).mp hsq

theorem pole_outside (k : Fin PL.length) : 1 < ‖qPoly.eval (poleC k)‖ := by
  let p := PL[k.1]
  have ht : qOut p.px p.py 0 = true := smale_polesOut_mem poles_ok (List.getElem_mem (l := PL) k.2)
  have h := smale_qOut_point_prod p.px p.py XI 1 0 0 0 0 0 0 ht
  rw [one_mul] at h
  have hC : (0 : ℝ) < CONST := by exact_mod_cast (show 0 < CONST by decide)
  have hsq : 1 < ‖qPoly.eval (toC p.px p.py)‖^2 := by
    rw [smale_grid_qnorm_sq, one_lt_div hC]; exact_mod_cast h
  change 1 < ‖qPoly.eval (toC p.px p.py)‖
  exact (one_lt_sq_iff₀ (norm_nonneg _)).mp hsq

/-- Each truncated nonnegative quotient differs from the real quotient by less than one. -/
theorem smale_floor_err (a n : ℕ) (hn : 0 < n) :
    (a / n : ℕ) ≤ (a:ℝ)/n ∧ (a:ℝ)/n < (a / n : ℕ) + 1 := by
  refine ⟨Nat.cast_div_le, (div_lt_iff₀ (by exact_mod_cast hn : (0:ℝ)<n)).mpr ?_⟩
  have h := Nat.lt_mul_div_succ a hn
  rw [mul_comm] at h
  exact_mod_cast h

/-- A signed fixed-point quotient, split into its two nonnegative pieces. -/
theorem smale_signed_round (K x y n : ℕ) (hn : 0<n) :
    |(K:ℝ) * ((x:ℝ)-y) / n -
      (((K*(x-y)/n : ℕ):ℝ) - (K*(y-x)/n : ℕ))| ≤ 1 := by
  rcases le_total x y with h | h
  · have he := smale_floor_err (K*(y-x)) n hn
    simp only [Nat.cast_mul, Nat.cast_sub h] at he
    simp only [Nat.sub_eq_zero_of_le h, Nat.mul_zero, Nat.zero_div, Nat.cast_zero, zero_sub]
    rw [show (K:ℝ)*((x:ℝ)-y)/n = -((K:ℝ)*((y:ℝ)-x)/n) by ring, abs_le]
    constructor <;> linarith only [he.1, he.2]
  · have he := smale_floor_err (K*(x-y)) n hn
    simp only [Nat.cast_mul, Nat.cast_sub h] at he
    simp only [Nat.sub_eq_zero_of_le h, Nat.mul_zero, Nat.zero_div, Nat.cast_zero, sub_zero]
    rw [abs_le]
    constructor <;> linarith only [he.1, he.2]

theorem smale_bounded_linear {u a b : ℝ} (hu : |u| ≤ 1) (he : |a-b| ≤ 1) :
    u*a ≤ u*b + 1 := by
  have hm : |u*(a-b)| ≤ 1 := by rw [abs_mul]; exact mul_le_one₀ hu (abs_nonneg _) he
  linarith [le_abs_self (u*(a-b))]

/-- The denominator in the last integer comparison bounds the exponential
used to combine the per-root linear and quadratic errors. -/
theorem smale_exp_factor {e : ℕ} (he : e < MF) :
    ((MF-e : ℕ) : ℝ)^16 ≤ (MF:ℝ)^16 * Real.exp (-(e:ℝ)/TF) := by
  have hTF : (0:ℝ) < TF := by exact_mod_cast (show 0<TF by decide)
  have hMF : (MF:ℝ) = 16 * TF := by change ((16 * TF : ℕ):ℝ) = _; push_cast; rfl
  have he' : (e:ℝ) < MF := by exact_mod_cast he
  have he16 : (e:ℝ)/TF ≤ (16:ℕ) := by rw [div_le_iff₀ hTF]; simpa [hMF] using he'.le
  have hpow := Real.one_sub_div_pow_le_exp_neg he16
  rw [Nat.cast_sub he.le]
  calc
    ((MF:ℝ)-e)^16 = (MF:ℝ)^16 * (1 - (e:ℝ)/TF/(16:ℕ))^16 := by
      rw [← mul_pow, hMF]
      congr 1
      field_simp
      ring
    _ ≤ _ := by
      rw [neg_div]
      exact mul_le_mul_of_nonneg_left hpow (by positivity)

def smaleBoxWeight (s t : ℝ) (a b c d k : ℕ) : ℝ :=
  s*((a:ℝ)-b) + t*((c:ℝ)-d) + k

theorem smale_weight_le {s t : ℝ} (hs : |s| ≤ 1) (ht : |t| ≤ 1) (a b c d k : ℕ) :
    smaleBoxWeight s t a b c d k ≤ |(a:ℝ)-b| + |(c:ℝ)-d| + k := by
  have bound (u v : ℝ) (hu : |u| ≤ 1) : u*v ≤ |v| := by
    calc
      u*v ≤ |u*v| := le_abs_self _
      _ = |u| * |v| := abs_mul _ _
      _ ≤ |v| := mul_le_of_le_one_left (abs_nonneg _) hu
  exact add_le_add (add_le_add (bound _ _ hs) (bound _ _ ht)) (le_refl _)

/-- The squared distance in units of the integer grid for a displaced point. -/
def smaleFactor (H : ℕ) (s t : ℝ) (x y : ℕ) (r : ℕ × ℕ) :=
  ((x:ℝ)-r.1 + H*s)^2 + ((y:ℝ)-r.2 + H*t)^2

theorem smale_in_far_real {A B H u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) (hN : 0 < A^2+B^2) :
    (A+H*u)^2+(B+H*v)^2 ≤ (A^2+B^2) * Real.exp
      ((2*H*u*A + 2*H*v*B + 2*H^2)/(A^2+B^2)) := by
  let E := (2*H*u*A + 2*H*v*B + 2*H^2)/(A^2+B^2)
  have hE : E*(A^2+B^2) = 2*H*u*A+2*H*v*B+2*H^2 := div_mul_cancel₀ _ hN.ne'
  have ha := (Real.add_one_le_exp E)
  have h1 : u^2 ≤ 1 := (sq_le_one_iff_abs_le_one u).mpr hu
  have h2 : v^2 ≤ 1 := (sq_le_one_iff_abs_le_one v).mpr hv
  apply le_trans _ (mul_le_mul_of_nonneg_left ha hN.le)
  nlinarith [mul_nonneg (sq_nonneg H) (sub_nonneg.mpr h1),
    mul_nonneg (sq_nonneg H) (sub_nonneg.mpr h2)]

theorem smale_fixed_scale_pos : 0 < (TF:ℝ) := by exact_mod_cast (show 0<TF by decide)

theorem smale_integer_exp {p c e : ℕ} (he : e < MF) (h : p*MF16 < c*(MF-e)^16) :
    (p : ℝ)*Real.exp ((e:ℝ)/TF) < c := by
  have hf : (0:ℝ)<(MF:ℝ)^16 := by positivity [show 0 < MF from (by decide)]
  have hc : (p:ℝ)*(MF:ℝ)^16 < (c:ℝ)*((MF-e : ℕ):ℝ)^16 := by
    exact_mod_cast (show p*MF^16 < c*(MF-e)^16 from h)
  have hcmp := hc.trans_le (mul_le_mul_of_nonneg_left (smale_exp_factor he) (Nat.cast_nonneg c))
  rw [neg_div, Real.exp_neg, mul_left_comm, ← mul_assoc] at hcmp
  have h' : (p:ℝ) < c * (Real.exp ((e:ℝ)/TF))⁻¹ := by
    apply (mul_lt_mul_iff_left₀ hf).mp
    convert hcmp using 1
    ring
  exact (lt_div_iff₀ (Real.exp_pos _)).mp (by simpa only [div_eq_mul_inv] using h')

theorem smale_in_fin {s t : ℝ} (hs : |s| ≤ 1) (ht : |t| ≤ 1) {p a b c d k : ℕ}
    (h : qInFin p a b c d k = true) :
    (p:ℝ) * Real.exp (smaleBoxWeight s t a b c d k / TF) < CONST := by
  obtain ⟨he, hlt⟩ := Bool.and_eq_true_iff.mp h
  let e := adiff a b + adiff c d + k
  have he' : e < MF := Nat.blt_eq.mp he
  have hlt' : p*MF16 < CONST*(MF-e)^16 := Nat.blt_eq.mp hlt
  have hw : smaleBoxWeight s t a b c d k ≤ (e:ℝ) := by
    simpa only [e, Nat.cast_add, smale_adiff_cast] using smale_weight_le hs ht a b c d k
  apply lt_of_le_of_lt _ (smale_integer_exp he' hlt')
  gcongr

def smalePosQuot (K n x y : ℕ) := K*(x-y)/n

theorem smale_grid_sq_cast (x y : ℕ) (r : ℕ × ℕ) :
    (smaleGridSq x y r:ℝ) = ((x:ℝ)-r.1)^2 + ((y:ℝ)-r.2)^2 := by
  simp only [smaleGridSq, Nat.cast_add, Nat.cast_pow, smale_adiff_cast, ← sq, sq_abs]

theorem smale_in_far {H x y : ℕ} {r : ℕ × ℕ} {s t : ℝ} (hs : |s| ≤ 1) (ht : |t| ≤ 1)
    (hn : 0 < smaleGridSq x y r) :
    let n := smaleGridSq x y r
    let K := 2*H*TF
    let T := 2*(H*H)*TF
    smaleFactor H s t x y r ≤ n * Real.exp
      (smaleBoxWeight s t (smalePosQuot K n x r.1) (smalePosQuot K n r.1 x)
        (smalePosQuot K n y r.2) (smalePosQuot K n r.2 y) (T/n+3) / TF) := by
  dsimp only
  let n := smaleGridSq x y r
  let K := 2*H*TF
  let T := 2*(H*H)*TF
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hf := smale_in_far_real (A := (x:ℝ)-r.1) (B := (y:ℝ)-r.2) (H := (H:ℝ))
    hs ht (by rwa [← smale_grid_sq_cast])
  rw [← smale_grid_sq_cast] at hf
  apply hf.trans
  apply mul_le_mul_of_nonneg_left _ hn'.le
  apply Real.exp_le_exp.mpr
  have hx := smale_bounded_linear hs (smale_signed_round K x r.1 n hn)
  have hy := smale_bounded_linear ht (smale_signed_round K y r.2 n hn)
  have hT := (smale_floor_err T n hn).2
  change (2*H*s*((x:ℝ)-r.1)+2*H*t*((y:ℝ)-r.2)+2*(H:ℝ)^2)/(n:ℝ) ≤
    smaleBoxWeight s t (smalePosQuot K n x r.1) (smalePosQuot K n r.1 x)
      (smalePosQuot K n y r.2) (smalePosQuot K n r.2 y) (T/n+3) / TF
  rw [le_div_iff₀ smale_fixed_scale_pos]
  unfold smaleBoxWeight smalePosQuot
  push_cast
  have hK : (K:ℝ) = 2*H*TF := by simp [K]
  have hT' : (T:ℝ) = 2*(H*H:ℝ)*TF := by simp [T]
  rw [hK] at hx hy
  rw [hT'] at hT
  simp only [div_eq_mul_inv] at hx hy hT ⊢
  linarith only [hx, hy, hT]

def smaleNearSquare (x y H : ℕ) (r : ℕ × ℕ) :=
  let a := adiff x r.1 + H
  let b := adiff y r.2 + H
  a*a+b*b

theorem smale_in_near (x y H : ℕ) (r : ℕ × ℕ) {s t : ℝ} (hs : |s| ≤ 1) (ht : |t| ≤ 1) :
    smaleFactor H s t x y r ≤ (smaleNearSquare x y H r:ℝ) := by
  have coord (a b : ℕ) (u : ℝ) (hu : |u| ≤ 1) :
      ((a:ℝ)-b+H*u)^2 ≤ (adiff a b + H : ℝ)^2 := by
    have step : |(a:ℝ)-b+H*u| ≤ |(a:ℝ)-b| + H := by
      apply (abs_add_le ..).trans (add_le_add le_rfl _)
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg H)]
      exact mul_le_of_le_one_right (Nat.cast_nonneg _) hu
    rw [smale_adiff_cast]
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr at step
    simpa [sq_abs] using step
  simpa only [smaleFactor, smaleNearSquare, Nat.cast_add, Nat.cast_pow, ← sq] using
    add_le_add (coord x r.1 s hs) (coord y r.2 t ht)

noncomputable def smaleBoxAccum (s t : ℝ) (p a b c d k : ℕ) : ℝ :=
  p * Real.exp (smaleBoxWeight s t a b c d k / TF)

theorem smale_accum_mul (s t : ℝ) (p a b c d k m a' b' c' d' k' : ℕ) :
    smaleBoxAccum s t (p*m) (a+a') (b+b') (c+c') (d+d') (k+k') =
    smaleBoxAccum s t p a b c d k * smaleBoxAccum s t m a' b' c' d' k' := by
  have hw : smaleBoxWeight s t (a+a') (b+b') (c+c') (d+d') (k+k') =
      smaleBoxWeight s t a b c d k + smaleBoxWeight s t a' b' c' d' k' := by
    simp only [smaleBoxWeight, Nat.cast_add]
    ring
  rw [smaleBoxAccum, hw, add_div, Real.exp_add]
  simp only [smaleBoxAccum, Nat.cast_mul]
  ring

theorem smale_factor_prod_nonneg (H : ℕ) (s t : ℝ) (x y : ℕ) (l : List (ℕ × ℕ)) :
    0 ≤ (l.map (smaleFactor H s t x y)).prod := by
  induction l with
  | nil => simp
  | cons r l ih =>
    rw [List.map_cons, List.prod_cons]
    exact mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) ih

theorem smale_in_loop (x y H : ℕ) {s t : ℝ} (hs : |s| ≤ 1) (ht : |t| ≤ 1)
    (thr : ℕ) (l : List (ℕ × ℕ)) (p a b c d k : ℕ)
    (h : qInGo x y H thr (2*H*TF) (2*(H*H)*TF) l p a b c d k = true) :
    smaleBoxAccum s t p a b c d k * (l.map (smaleFactor H s t x y)).prod < CONST := by
  induction l generalizing p a b c d k with
  | nil => simpa only [smaleBoxAccum, List.map_nil, List.prod_nil, mul_one] using smale_in_fin hs ht h
  | cons r l ih =>
    let n := smaleGridSq x y r
    let K := 2*H*TF
    let T := 2*(H*H)*TF
    let ax := smalePosQuot K n x r.1
    let bx := smalePosQuot K n r.1 x
    let cy := smalePosQuot K n y r.2
    let dy := smalePosQuot K n r.2 y
    let f := smaleNearSquare x y H r
    change (cond (Nat.ble thr n && Nat.blt 0 n)
      (qInGo x y H thr K T l (p*n) (a+ax) (b+bx) (c+cy) (d+dy) (k+(T/n+3)))
      (qInGo x y H thr K T l (p*f) a b c d k)) = true at h
    rw [List.map_cons, List.prod_cons, ← mul_assoc]
    have hP : 0 ≤ smaleBoxAccum s t p a b c d k := by
      unfold smaleBoxAccum
      positivity
    have hprod := smale_factor_prod_nonneg H s t x y l
    cases he : (Nat.ble thr n && Nat.blt 0 n) with
    | true =>
      rw [he, cond_true] at h
      have hf := smale_in_far (H := H) hs ht (Nat.blt_eq.mp (Bool.and_eq_true_iff.mp he).2)
      have hlim := ih _ _ _ _ _ _ h
      rw [smale_accum_mul] at hlim
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf hP) hprod).trans_lt hlim
    | false =>
      rw [he, cond_false] at h
      have hlim := ih _ _ _ _ _ _ h
      have heq : smaleBoxAccum s t (p*f) a b c d k =
          smaleBoxAccum s t p a b c d k * (f:ℝ) := by
        simp only [smaleBoxAccum, Nat.cast_mul]; ring
      rw [heq] at hlim
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (smale_in_near x y H r hs ht) hP) hprod).trans_lt hlim

theorem smale_box_param {r : ℝ} {x H : ℕ} (h : |r - toR x| ≤ (H:ℝ)/2^64) :
    ∃ s : ℝ, |s| ≤ 1 ∧ r = toR x + (H:ℝ)*s/2^64 := by
  by_cases hH : H = 0
  · subst H
    simp only [Nat.cast_zero, zero_div, abs_nonpos_iff, sub_eq_zero] at h
    exact ⟨0, by norm_num, by simp [h]⟩
  have hp : (0:ℝ) < H := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hH)
  refine ⟨(r-toR x)/((H:ℝ)/2^64), ?_, ?_⟩
  · rw [abs_div, abs_of_pos (by positivity : (0:ℝ)<H/2^64), div_le_one (by positivity)]
    exact h
  · field_simp
    ring

theorem smale_qnorm_param {z : ℂ} {x y H : ℕ} {s t : ℝ}
    (hx : z.re = toR x + H*s/2^64) (hy : z.im = toR y + H*t/2^64) :
    ‖qPoly.eval z‖^2 = (XI.map (smaleFactor H s t x y)).prod / CONST := by
  have hfac (r : ℕ × ℕ) : (‖z - toC r.1 r.2‖ / cS)^2 =
      smaleFactor H s t x y r / (CB:ℝ)^2 := by
    rw [div_pow, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, hx, hy]
    dsimp only [toC, smaleFactor]
    norm_num [CB, T46, cS, toR]
    ring
  have hC : (CONST:ℝ) = (CB:ℝ)^160 := Nat.cast_pow CB 160
  rw [smale_qnorm, ← Finset.prod_pow, hC]
  simp_rw [xiC, hfac]
  rw [Finset.prod_div_distrib, Fin.prod_univ_fun_getElem]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, lens_ok.1, ← pow_mul, Nat.reduceMul]

theorem qIn_sound {x y H : ℕ} (h : qIn x y H = true) {z : ℂ} (hz : InBox x y H z) :
    ‖qPoly.eval z‖ < 1 := by
  obtain ⟨s, hs, hx⟩ := smale_box_param hz.1
  obtain ⟨t, ht, hy⟩ := smale_box_param hz.2
  have he := smale_in_loop x y H hs ht _ XI 1 0 0 0 0 0 h
  simp only [smaleBoxAccum, smaleBoxWeight, Nat.cast_zero, sub_zero, mul_zero, add_zero,
    zero_div, Real.exp_zero, Nat.cast_one, one_mul] at he
  apply (sq_lt_one_iff₀ (norm_nonneg _)).mp
  rw [smale_qnorm_param hx hy, div_lt_one]
  · exact he
  · exact_mod_cast (show 0 < CONST by decide)

def smaleLowerSquare (x y H : ℕ) (r : ℕ × ℕ) :=
  let a := adiff x r.1 - H
  let b := adiff y r.2 - H
  a*a+b*b

theorem smale_lower_le_grid (x y H : ℕ) (r : ℕ × ℕ) :
    smaleLowerSquare x y H r ≤ smaleGridSq x y r := by
  exact Nat.add_le_add (Nat.mul_le_mul (Nat.sub_le ..) (Nat.sub_le ..))
    (Nat.mul_le_mul (Nat.sub_le ..) (Nat.sub_le ..))

theorem smale_out_near (x y H : ℕ) (r : ℕ × ℕ) {s t : ℝ} (hs : |s| ≤ 1) (ht : |t| ≤ 1) :
    (smaleLowerSquare x y H r : ℝ) ≤ smaleFactor H s t x y r := by
  have coord (a b : ℕ) (u : ℝ) (hu : |u| ≤ 1) :
      ((adiff a b - H : ℕ):ℝ)^2 ≤ ((a:ℝ)-b+H*u)^2 := by
    by_cases h : H ≤ adiff a b
    · have hhu : |(H:ℝ)*u| ≤ H := by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg H)]
        exact mul_le_of_le_one_right (Nat.cast_nonneg _) hu
      have htri := abs_add_le ((a:ℝ)-b+H*u) (-(H*u))
      rw [add_neg_cancel_right, abs_neg] at htri
      have he : ((adiff a b - H : ℕ):ℝ) ≤ |(a:ℝ)-b+H*u| := by
        rw [Nat.cast_sub h, smale_adiff_cast]; linarith
      simpa only [sq_abs] using (sq_le_sq₀ (Nat.cast_nonneg _) (abs_nonneg _)).mpr he
    · simp [Nat.sub_eq_zero_of_le (le_of_not_ge h), sq_nonneg]
  simpa only [smaleLowerSquare, smaleFactor, Nat.cast_add, ← sq, Nat.cast_pow] using
    add_le_add (coord x r.1 s hs) (coord y r.2 t ht)

theorem smale_out_far_algebra (a b u v : ℝ) :
    let N := a^2+b^2
    let D := (a+u)^2+(b+v)^2
    let L := a*u+b*v
    let U := u^2+v^2
    N*N-N*D+2*L*D ≤ U*(D+2*N) := by
  dsimp only
  nlinarith only [sq_nonneg (a*v-b*u), sq_nonneg (u^2+v^2)]

theorem smale_out_far_real {A B H s t R : ℝ} (hs : |s| ≤ 1) (ht : |t| ≤ 1)
    (hN : 0 < A^2+B^2) (hR : 0 < R) (hD : R ≤ (A+H*s)^2+(B+H*t)^2) :
    A^2+B^2 ≤ ((A+H*s)^2+(B+H*t)^2) * Real.exp
      (-(2*H*s*A+2*H*t*B)/(A^2+B^2) + 2*H^2*(1/(A^2+B^2)+2/R)) := by
  let N := A^2+B^2
  let D := (A+H*s)^2+(B+H*t)^2
  let L := A*(H*s)+B*(H*t)
  let U := (H*s)^2+(H*t)^2
  have hD' : 0 < D := hR.trans_le hD
  have hdisc : N/D - 1 + 2*L/N ≤ U*(1/N+2/D) := by
    have hh : N*N-N*D+2*L*D ≤ U*(D+2*N) := smale_out_far_algebra _ _ _ _
    have hN' : 0 < N := hN
    field_simp [hD', hN']
    nlinarith only [hh]
  have hU : U ≤ 2*H^2 := by
    dsimp only [U]
    nlinarith only [mul_nonneg (sq_nonneg H) (sub_nonneg.mpr ((sq_le_one_iff_abs_le_one _).mpr hs)),
      mul_nonneg (sq_nonneg H) (sub_nonneg.mpr ((sq_le_one_iff_abs_le_one _).mpr ht))]
  have huv : U*(1/N+2/D) ≤ 2*H^2*(1/N+2/R) :=
    mul_le_mul hU (add_le_add le_rfl (div_le_div_of_nonneg_left (by norm_num) hR hD))
      (by positivity) (by positivity)
  rw [mul_comm ((A+H*s)^2+(B+H*t)^2)]
  apply (div_le_iff₀ hD').mp
  have he := Real.add_one_le_exp (N/D-1)
  apply (show N/D ≤ Real.exp (N/D-1) by linarith only [he]).trans
  apply Real.exp_le_exp.mpr
  have heq : -(2*H*s*A+2*H*t*B)/N = -(2*L/N) := by dsimp [L]; ring
  change N/D-1 ≤ -(2*H*s*A+2*H*t*B)/N + _
  rw [heq]
  linarith only [hdisc, huv]

theorem smale_out_far {H x y : ℕ} {r : ℕ × ℕ} {s t : ℝ} (hs : |s| ≤ 1) (ht : |t| ≤ 1)
    (hR : 0 < smaleLowerSquare x y H r) :
    let n := smaleGridSq x y r
    let R := smaleLowerSquare x y H r
    let K := 2*H*TF
    let T := 2*(H*H)*TF
    (n:ℝ) ≤ smaleFactor H s t x y r * Real.exp
      (smaleBoxWeight (-s) (-t) (smalePosQuot K n x r.1) (smalePosQuot K n r.1 x)
        (smalePosQuot K n y r.2) (smalePosQuot K n r.2 y) (T*(R+2*n)/(n*R)+3) / TF) := by
  dsimp only
  let n := smaleGridSq x y r
  let R := smaleLowerSquare x y H r
  let K := 2*H*TF
  let T := 2*(H*H)*TF
  have hn : 0 < n := hR.trans_le (smale_lower_le_grid ..)
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hr' : 0 < (R:ℝ) := by exact_mod_cast hR
  have hg := smale_out_far_real (A := (x:ℝ)-r.1) (B := (y:ℝ)-r.2) (H := (H:ℝ))
    hs ht (by rwa [← smale_grid_sq_cast]) hr' (smale_out_near x y H r hs ht)
  rw [← smale_grid_sq_cast] at hg
  apply hg.trans
  apply mul_le_mul_of_nonneg_left _ (add_nonneg (sq_nonneg _) (sq_nonneg _))
  apply Real.exp_le_exp.mpr
  have hxx := smale_bounded_linear (by simpa using hs : |-s| ≤ 1) (smale_signed_round K x r.1 n hn)
  have hyy := smale_bounded_linear (by simpa using ht : |-t| ≤ 1) (smale_signed_round K y r.2 n hn)
  have hT := (smale_floor_err (T*(R+2*n)) (n*R) (Nat.mul_pos hn hR)).2
  change -(2*H*s*((x:ℝ)-r.1)+2*H*t*((y:ℝ)-r.2))/(n:ℝ) + 2*(H:ℝ)^2*(1/n+2/R) ≤
    smaleBoxWeight (-s) (-t) (smalePosQuot K n x r.1) (smalePosQuot K n r.1 x)
      (smalePosQuot K n y r.2) (smalePosQuot K n r.2 y) (T*(R+2*n)/(n*R)+3) / TF
  rw [le_div_iff₀ smale_fixed_scale_pos]
  unfold smaleBoxWeight smalePosQuot
  push_cast
  have hK : (K:ℝ) = 2*H*TF := by simp [K]
  have hT' : (T:ℝ) = 2*(H*H:ℝ)*TF := by simp [T]
  rw [hK] at hxx hyy
  push_cast at hT
  rw [hT'] at hT
  have hh : 2*((H:ℝ)*H)*TF * (R+2*(n:ℝ))/(n*R) = 2*(H:ℝ)^2*TF*(1/n+2/R) := by
    field_simp
  rw [hh] at hT
  simp only [div_eq_mul_inv] at hxx hyy hT ⊢
  linarith only [hxx, hyy, hT]
noncomputable def smaleLowerAccum (s t : ℝ) (p a b c d k : ℕ) : ℝ :=
  p / Real.exp (smaleBoxWeight (-s) (-t) a b c d k / TF)

theorem smale_out_fin {s t : ℝ} (hs : |s| ≤ 1) (ht : |t| ≤ 1) {p a b c d k v : ℕ}
    (h : qOutFin p a b c d k v = true) : v = 0 ∧ (CONST:ℝ) < smaleLowerAccum s t p a b c d k := by
  change (Nat.beq v 0 && (Nat.blt (adiff a b+adiff c d+k) MF &&
    Nat.blt (CONST*MF16) (p*(MF-(adiff a b+adiff c d+k))^16))) = true at h
  simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at h
  obtain ⟨hv, he, hlt⟩ := h
  refine ⟨hv, (lt_div_iff₀ (Real.exp_pos _)).mpr ?_⟩
  have hw : smaleBoxWeight (-s) (-t) a b c d k ≤ ((adiff a b + adiff c d + k : ℕ) : ℝ) := by
    simpa only [Nat.cast_add, smale_adiff_cast] using
      smale_weight_le (by simpa using hs : |-s| ≤ 1) (by simpa using ht : |-t| ≤ 1) a b c d k
  apply lt_of_le_of_lt _ (smale_integer_exp he hlt)
  gcongr

theorem smale_lower_accum_mul (s t : ℝ) (p a b c d k m a' b' c' d' k' : ℕ) :
    smaleLowerAccum s t (p*m) (a+a') (b+b') (c+c') (d+d') (k+k') =
    smaleLowerAccum s t p a b c d k * smaleLowerAccum s t m a' b' c' d' k' := by
  have hw : smaleBoxWeight (-s) (-t) (a+a') (b+b') (c+c') (d+d') (k+k') =
      smaleBoxWeight (-s) (-t) a b c d k + smaleBoxWeight (-s) (-t) a' b' c' d' k' := by
    simp only [smaleBoxWeight, Nat.cast_add]; ring
  simp only [smaleLowerAccum, hw, add_div, Real.exp_add, Nat.cast_mul, div_mul_div_comm]

theorem smale_out_loop (x y H : ℕ) {s t : ℝ} (hs : |s| ≤ 1) (ht : |t| ≤ 1)
    (thr : ℕ) (l : List (ℕ × ℕ)) (p a b c d k v : ℕ)
    (h : qOutGo x y H thr (2*H*TF) (2*(H*H)*TF) l p a b c d k v = true) :
    v = 0 ∧ (CONST:ℝ) < smaleLowerAccum s t p a b c d k * (l.map (smaleFactor H s t x y)).prod := by
  induction l generalizing p a b c d k v with
  | nil => simpa only [List.map_nil, List.prod_nil, mul_one] using smale_out_fin hs ht h
  | cons r l ih =>
    let n := smaleGridSq x y r
    let R := smaleLowerSquare x y H r
    let K := 2*H*TF
    let T := 2*(H*H)*TF
    let ax := smalePosQuot K n x r.1
    let bx := smalePosQuot K n r.1 x
    let cy := smalePosQuot K n y r.2
    let dy := smalePosQuot K n r.2 y
    let dt := T*(R+2*n)/(n*R)+3
    change (cond (Nat.ble thr R)
      (qOutGo x y H thr K T l (p*n) (a+ax) (b+bx) (c+cy) (d+dy) (k+dt) (v+(1-R)))
      (qOutGo x y H thr K T l (p*R) a b c d k (v+(1-R)))) = true at h
    rw [List.map_cons, List.prod_cons, ← mul_assoc]
    have hP : 0 ≤ smaleLowerAccum s t p a b c d k := by unfold smaleLowerAccum; positivity
    have hprod := smale_factor_prod_nonneg H s t x y l
    cases he : Nat.ble thr R with
    | true =>
      rw [he, cond_true] at h
      obtain ⟨hv, hlim⟩ := ih _ _ _ _ _ _ _ h
      have hR : 0<R := by omega
      have hf : smaleLowerAccum s t n ax bx cy dy dt ≤ smaleFactor H s t x y r :=
        (div_le_iff₀ (Real.exp_pos _)).mpr (smale_out_far hs ht hR)
      rw [smale_lower_accum_mul] at hlim
      exact ⟨by omega, hlim.trans_le (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf hP) hprod)⟩
    | false =>
      rw [he, cond_false] at h
      obtain ⟨hv, hlim⟩ := ih _ _ _ _ _ _ _ h
      have hEq : smaleLowerAccum s t (p*R) a b c d k =
          smaleLowerAccum s t p a b c d k * (R:ℝ) := by
        simp only [smaleLowerAccum, Nat.cast_mul]; ring
      rw [hEq] at hlim
      exact ⟨by omega, hlim.trans_le (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (smale_out_near x y H r hs ht) hP) hprod)⟩

theorem qOut_sound {x y H : ℕ} (h : qOut x y H = true) {z : ℂ} (hz : InBox x y H z) :
    1 < ‖qPoly.eval z‖ := by
  obtain ⟨s, hs, hx⟩ := smale_box_param hz.1
  obtain ⟨t, ht, hy⟩ := smale_box_param hz.2
  have he := (smale_out_loop x y H hs ht _ XI 1 0 0 0 0 0 0 h).2
  simp only [smaleLowerAccum, smaleBoxWeight, Nat.cast_zero, sub_zero, mul_zero, add_zero,
    zero_div, Real.exp_zero, Nat.cast_one, div_one, one_mul] at he
  apply (one_lt_sq_iff₀ (norm_nonneg _)).mp
  rw [smale_qnorm_param hx hy, one_lt_div]
  · exact he
  · exact_mod_cast (show 0 < CONST by decide)

structure SmaleSigned where
  plusRe : ℕ
  minusRe : ℕ
  plusIm : ℕ
  minusIm : ℕ

noncomputable def SmaleSigned.val (a : SmaleSigned) :=
  pairC a.plusRe a.minusRe a.plusIm a.minusIm

def SmaleSigned.plus (a b : SmaleSigned) : SmaleSigned :=
  ⟨a.plusRe+b.plusRe, a.minusRe+b.minusRe, a.plusIm+b.plusIm, a.minusIm+b.minusIm⟩

def SmaleSigned.negative (a : SmaleSigned) : SmaleSigned :=
  ⟨a.minusRe, a.plusRe, a.minusIm, a.plusIm⟩

def SmaleSigned.conjMul (a b : SmaleSigned) : SmaleSigned :=
  ⟨pmp a.plusRe a.minusRe b.plusRe b.minusRe + pmp a.plusIm a.minusIm b.plusIm b.minusIm,
   pmp a.plusRe a.minusRe b.minusRe b.plusRe + pmp a.plusIm a.minusIm b.minusIm b.plusIm,
   pmp a.plusIm a.minusIm b.plusRe b.minusRe + pmp a.plusRe a.minusRe b.minusIm b.plusIm,
   pmp a.plusIm a.minusIm b.minusRe b.plusRe + pmp a.plusRe a.minusRe b.plusIm b.minusIm⟩

def SmaleSigned.rounded (a : SmaleSigned) (K n : ℕ) : SmaleSigned :=
  ⟨(a.plusRe-a.minusRe)*K/n, (a.minusRe-a.plusRe)*K/n,
   (a.plusIm-a.minusIm)*K/n, (a.minusIm-a.plusIm)*K/n⟩

def smaleGridOffset (x y a b : ℕ) : SmaleSigned := ⟨x-a, a-x, y-b, b-y⟩

theorem smale_sub_cast (a b : ℕ) : ((a-b:ℕ):ℝ) - (b-a:ℕ) = (a:ℝ)-b := by
  rcases le_total a b with h | h
  · simp [Nat.sub_eq_zero_of_le h, Nat.cast_sub h]
  · simp [Nat.sub_eq_zero_of_le h, Nat.cast_sub h]

theorem smale_offset_val (x y a b : ℕ) :
    (smaleGridOffset x y a b).val = ⟨(x:ℝ)-a, (y:ℝ)-b⟩ := by
  apply Complex.ext <;> exact smale_sub_cast _ _

theorem SmaleSigned.plus_val (a b : SmaleSigned) : (a.plus b).val = a.val+b.val := by
  apply Complex.ext <;> simp [plus, val, pairC] <;> ring

theorem SmaleSigned.negative_val (a : SmaleSigned) : a.negative.val = -a.val := by
  apply Complex.ext <;> simp [negative, val, pairC]

theorem SmaleSigned.conjMul_val (a b : SmaleSigned) : (a.conjMul b).val = a.val*(starRingEnd ℂ) b.val := by
  apply Complex.ext <;> simp only [conjMul, val, pairC, Complex.mul_re, Complex.mul_im, Complex.conj_re,
    Complex.conj_im, show ∀ a b c d, pmp a b c d = a*c+b*d from fun _ _ _ _ => rfl, Nat.cast_add, Nat.cast_mul] <;> ring

theorem smale_norm_rect {z : ℂ} (hx : |z.re| ≤ 1) (hy : |z.im| ≤ 1) : ‖z‖ ≤ 17/12 := by
  have h₁ := (sq_le_one_iff_abs_le_one _).mpr hx
  have h₂ := (sq_le_one_iff_abs_le_one _).mpr hy
  have h₃ := Complex.sq_norm_sub_sq_re z
  nlinarith [norm_nonneg z]

theorem SmaleSigned.rounded_norm (a : SmaleSigned) (K n : ℕ) (hn : 0<n) :
    ‖((K:ℂ)/n)*a.val - (a.rounded K n).val‖ ≤ 17/12 := by
  rw [show ((K:ℂ)/n) = (((K:ℝ)/n:ℝ):ℂ) by push_cast; rfl]
  apply smale_norm_rect
  · simp only [Complex.sub_re, Complex.re_ofReal_mul, val, pairC, rounded]
    rw [div_mul_eq_mul_div]
    simpa only [Nat.mul_comm K] using smale_signed_round K a.plusRe a.minusRe n hn
  · simp only [Complex.sub_im, Complex.im_ofReal_mul, val, pairC, rounded]
    rw [div_mul_eq_mul_div]
    simpa only [Nat.mul_comm K] using smale_signed_round K a.plusIm a.minusIm n hn

theorem smale_offset_norm (x y a b : ℕ) : ‖(smaleGridOffset x y a b).val‖^2 =
    (smaleGridSq x y (a,b) : ℝ) := by
  rw [smale_offset_val, Complex.sq_norm, Complex.normSq_apply, smale_grid_sq_cast]
  simp only [sq]

theorem smale_offset_point (x y px py : ℕ) :
    toC x y - toC px py = (smaleGridOffset x y px py).val / (2:ℂ)^64 := by
  rw [smale_offset_val]
  rw [show (2:ℂ)^64 = (((2:ℝ)^64:ℝ):ℂ) by push_cast; rfl]
  apply Complex.ext
  · simp only [Complex.sub_re, Complex.div_ofReal_re, toC, toR]; ring
  · simp only [Complex.sub_im, Complex.div_ofReal_im, toC, toR]; ring

noncomputable def smaleLambda (p : Pole) : SmaleSigned := ⟨p.lxp, p.lxm, p.lyp, p.lym⟩
def smaleBeta (p : Pole) : SmaleSigned := ⟨p.bxp, p.bxm, p.byp, p.bym⟩
def smaleGamma (p : Pole) : SmaleSigned := ⟨p.gxp, p.gxm, p.gyp, p.gym⟩

theorem smale_peq_cast {a b c d : ℕ} (h : peq a b c d = true) :
    (a:ℝ) - b = (c:ℝ)-d := by
  have hn : a+d=c+b := Nat.beq_eq.mp h
  have hr : (a:ℝ)+d=(c:ℝ)+b := by exact_mod_cast hn
  linarith

theorem smale_pmp_cast (a b c d : ℕ) : (pmp a b c d : ℝ) = (a:ℝ)*c+(b:ℝ)*d := by
  change ((a*c+b*d:ℕ):ℝ) = _
  push_cast; rfl

theorem smale_data_mem {l : List Pole} {a b c d : ℕ} (h : dataGo l a b c d = true) :
    ∀ p ∈ l, poleOk p = true := by
  induction l generalizing a b c d with
  | nil => simp
  | cons r l ih =>
    change (poleOk r && dataGo l (a+r.bxp) (b+r.bxm) (c+r.byp) (d+r.bym)) = true at h
    obtain ⟨hr, htail⟩ := Bool.and_eq_true_iff.mp h
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hr
    · exact ih htail p hp

theorem smale_pole_tables (p : Pole) (h : poleOk p = true) :
    (smaleLambda p).val * (T46:ℂ) = (smaleBeta p).val * (smaleGridOffset p.px p.py OFF OFF).val ∧
    (smaleGamma p).val * (T46:ℂ) = (smaleLambda p).val * (smaleGridOffset p.px p.py OFF OFF).val ∧
    ‖(smaleLambda p).val‖ ≤ p.lh := by
  simp only [poleOk, Bool.and_eq_true] at h
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := h
  have hA := smale_peq_cast h₁
  have hB := smale_peq_cast h₂
  have hC := smale_peq_cast h₃
  have hD := smale_peq_cast h₄
  have hA' (a b : ℕ) : ((Nat.mul a b):ℝ)=(a:ℝ)*b := Nat.cast_mul a b
  have hB' (a b : ℕ) : ((Nat.add a b):ℝ)=(a:ℝ)+b := Nat.cast_add a b
  simp only [hA', hB', smale_pmp_cast] at hA hB hC hD
  rw [smale_offset_val]
  refine ⟨Complex.ext ?_ ?_, Complex.ext ?_ ?_, ?_⟩
  · simp only [smaleLambda, smaleBeta, SmaleSigned.val, pairC, Complex.mul_re, Complex.natCast_re,
      Complex.natCast_im, mul_zero, sub_zero]
    linarith only [hA]
  · simp only [smaleLambda, smaleBeta, SmaleSigned.val, pairC, Complex.mul_im, Complex.natCast_re,
      Complex.natCast_im, mul_zero, zero_add]
    linarith only [hB]
  · simp only [smaleLambda, smaleGamma, SmaleSigned.val, pairC, Complex.mul_re, Complex.natCast_re,
      Complex.natCast_im, mul_zero, sub_zero]
    linarith only [hC]
  · simp only [smaleLambda, smaleGamma, SmaleSigned.val, pairC, Complex.mul_im, Complex.natCast_re,
      Complex.natCast_im, mul_zero, zero_add]
    linarith only [hD]
  · have hr : (p.lxp+p.lxm:ℝ)^2+(p.lyp+p.lym:ℝ)^2 ≤ (p.lh:ℝ)^2 := by
      rw [sq, sq, sq]
      exact_mod_cast (show (p.lxp+p.lxm)*(p.lxp+p.lxm)+(p.lyp+p.lym)*(p.lyp+p.lym) ≤ p.lh*p.lh from Nat.ble_eq.mp h₅)
    apply (sq_le_sq₀ (norm_nonneg _) (Nat.cast_nonneg _)).mp
    rw [Complex.sq_norm, Complex.normSq_apply]
    change ((p.lxp:ℝ)-p.lxm)*((p.lxp:ℝ)-p.lxm) + ((p.lyp:ℝ)-p.lym)*((p.lyp:ℝ)-p.lym) ≤ _
    nlinarith only [hr, mul_nonneg (Nat.cast_nonneg p.lxp (α := ℝ)) (Nat.cast_nonneg p.lxm),
      mul_nonneg (Nat.cast_nonneg p.lyp (α := ℝ)) (Nat.cast_nonneg p.lym)]

theorem smale_residue_identity (k : Fin PL.length) :
    resC k * poleC k = (smaleLambda PL[k.1]).val / (2:ℂ)^36 := by
  let p := PL[k.1]
  have h := (smale_pole_tables p (smale_data_mem data_ok p (List.getElem_mem ..))).1
  have hp : poleC k = (smaleGridOffset p.px p.py OFF OFF).val / (2:ℂ)^64 := by
    have ho : toC OFF OFF = 0 := Complex.ext (by simp [toC, toR_OFF]) (by simp [toC, toR_OFF])
    change toC p.px p.py = _
    simpa only [ho, sub_zero] using smale_offset_point p.px p.py OFF OFF
  rw [hp]
  change ((smaleBeta p).val / (2:ℂ)^18) * (_ / (2:ℂ)^64) = (smaleLambda p).val / (2:ℂ)^36
  have hh : ((T46:ℕ):ℂ) = 2^46 := by norm_num [T46]
  rw [hh] at h
  linear_combination (norm := ring_nf) -h / (2:ℂ)^82

theorem smale_dist_floor (a b : ℕ) :
    ((max (max a b) ((a+b)*181/256) : ℕ):ℝ)^2 ≤ (a:ℝ)^2+(b:ℝ)^2 := by
  let m := (a+b)*181/256
  have hm : (m:ℝ) ≤ ((a:ℝ)+b)*181/256 := by
    simpa only [m, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
      (Nat.cast_div_le (m := (a+b)*181) (n := 256) (α := ℝ))
  have hm0 : 0 ≤ (m:ℝ) := Nat.cast_nonneg _
  have hm2 := (sq_le_sq₀ hm0 (by positivity)).mpr hm
  change ((max (max a b) m:ℕ):ℝ)^2 ≤ _
  rcases max_choice (max a b) m with h | h <;> rw [h]
  · rcases max_choice a b with h | h <;> rw [h] <;> nlinarith [sq_nonneg (a:ℝ), sq_nonneg (b:ℝ)]
  · nlinarith [sq_nonneg ((a:ℝ)-b), sq_nonneg ((a:ℝ)+b)]

theorem smale_rational_remainder {l e w : ℂ} (he : e ≠ 0) (hew : e+w ≠ 0) :
    l/(e+w) - l/e - (-l/e^2)*w = l*w^2/(e^2*(e+w)) := by
  field_simp
  ring

noncomputable def smaleGcenter (p : Pole) (e : SmaleSigned) (n : ℕ) :=
  ((smaleLambda p).conjMul e).rounded K1 n

noncomputable def smaleGslope (p : Pole) (e : SmaleSigned) (H n : ℕ) :=
  ((((smaleLambda p).conjMul e).conjMul e).negative).rounded (K1*H) (n*n)

def smaleDistanceFloor (x y H : ℕ) (p : Pole) :=
  let a := adiff x p.px - H
  let b := adiff y p.py - H
  max (max a b) ((a+b)*181/256)

def smaleRemNat (x y H : ℕ) (p : Pole) :=
  p.lh * (2*(H*H)*K1) / (smaleGridSq x y (p.px,p.py)*smaleDistanceFloor x y H p) + 1

theorem smale_recip_conj {e : ℂ} {n : ℕ} (he : ‖e‖^2 = (n:ℝ)) (hn : 0<n) :
    (starRingEnd ℂ) e / n = e⁻¹ := by
  have h : e*(starRingEnd ℂ) e = (n:ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, he, Complex.ofReal_natCast]
  have he' : e ≠ 0 := by
    intro he0
    rw [he0, norm_zero, zero_pow (by decide)] at he
    exact (Nat.cast_pos.mpr hn : (0:ℝ)<n).ne he
  have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp
  linear_combination h

theorem smale_g_center_round (p : Pole) (e : SmaleSigned) (n : ℕ) (he : ‖e.val‖^2=(n:ℝ))
    (hn : 0<n) : ‖(K1:ℂ)*(smaleLambda p).val/e.val - (smaleGcenter p e n).val‖ ≤ 17/12 := by
  have h := ((smaleLambda p).conjMul e).rounded_norm K1 n hn
  rw [SmaleSigned.conjMul_val] at h
  have hEq : ((K1:ℂ)/n)*((smaleLambda p).val * (starRingEnd ℂ) e.val) =
      (K1:ℂ)*(smaleLambda p).val/e.val := by
    rw [div_eq_mul_inv _ e.val, ← smale_recip_conj he hn]
    ring
  rwa [hEq] at h

theorem smale_g_slope_round (p : Pole) (e : SmaleSigned) (H n : ℕ) (he : ‖e.val‖^2=(n:ℝ))
    (hn : 0<n) : ‖-((K1:ℂ)*(smaleLambda p).val)*H/e.val^2 - (smaleGslope p e H n).val‖ ≤ 17/12 := by
  have h := ((((smaleLambda p).conjMul e).conjMul e).negative).rounded_norm (K1*H) (n*n) (Nat.mul_pos hn hn)
  rw [SmaleSigned.negative_val, SmaleSigned.conjMul_val, SmaleSigned.conjMul_val] at h
  have hEq : (((K1*H:ℕ):ℂ)/(n*n:ℕ))*(-((smaleLambda p).val*(starRingEnd ℂ) e.val*(starRingEnd ℂ) e.val)) =
      -((K1:ℂ)*(smaleLambda p).val)*H/e.val^2 := by
    push_cast
    rw [div_eq_mul_inv _ (e.val^2), ← inv_pow, ← smale_recip_conj he hn]
    ring
  rwa [hEq] at h

theorem smale_g_radius {x y H : ℕ} (p : Pole) {s t : ℝ} (hs : |s|≤1) (ht : |t|≤1)
    (hclear : 0 < smaleLowerSquare x y H (p.px,p.py)) :
    let d := smaleDistanceFloor x y H p
    0<d ∧ (d:ℝ) ≤ ‖(smaleGridOffset x y p.px p.py).val + H*(⟨s,t⟩:ℂ)‖ := by
  let a := adiff x p.px - H
  let b := adiff y p.py - H
  have hpos : 0 < max a b := by
    by_contra! h
    have ha : a=0 := by omega
    have hb : b=0 := by omega
    change 0 < a*a+b*b at hclear
    simp [ha,hb] at hclear
  refine ⟨hpos.trans_le (le_max_left ..), ?_⟩
  apply (sq_le_sq₀ (Nat.cast_nonneg _) (norm_nonneg _)).mp
  have hlo := smale_out_near x y H (p.px,p.py) hs ht
  change (((a*a+b*b:ℕ):ℝ)) ≤ _ at hlo
  have hsq := smale_dist_floor a b
  rw [smale_offset_val, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.natCast_re,
    Complex.natCast_im, zero_mul, sub_zero, add_zero, ← sq]
  apply hsq.trans
  simpa only [smaleFactor, Nat.cast_add, ← sq, Nat.cast_pow] using hlo

theorem smale_g_local (x y H : ℕ) (p : Pole) {s t : ℝ} (hs : |s|≤1) (ht : |t|≤1)
    (hclear : 0 < smaleLowerSquare x y H (p.px,p.py)) (hp : poleOk p=true) :
    let e := smaleGridOffset x y p.px p.py
    let n := smaleGridSq x y (p.px,p.py)
    let w : ℂ := ⟨s,t⟩
    ‖(K1:ℂ)*(smaleLambda p).val/(e.val+H*w) -
      ((smaleGcenter p e n).val + (smaleGslope p e H n).val * w)‖ ≤
      smaleRemNat x y H p + 24/7 := by
  let e := smaleGridOffset x y p.px p.py
  let n := smaleGridSq x y (p.px,p.py)
  let w : ℂ := ⟨s,t⟩
  let l := (K1:ℂ)*(smaleLambda p).val
  let d := smaleDistanceFloor x y H p
  dsimp only
  have hen : ‖e.val‖^2 = (n:ℝ) := smale_offset_norm ..
  have hn : 0<n := hclear.trans_le (smale_lower_le_grid ..)
  have hnr : (0:ℝ)<n := by exact_mod_cast hn
  have he : e.val ≠ 0 := by intro hh; rw [hh, norm_zero, zero_pow (by decide)] at hen; exact hnr.ne hen
  have ⟨hd, hdb⟩ := smale_g_radius p hs ht hclear
  have hdr : (0:ℝ)<d := by exact_mod_cast hd
  have hew : e.val+H*w ≠ 0 := norm_pos_iff.mp (hdr.trans_le hdb)
  have hrem := smale_rational_remainder (l := l) he hew
  let err := l*(H*w)^2/(e.val^2*(e.val+H*w))
  have hw : ‖w‖ ≤ 17/12 := smale_norm_rect hs ht
  have hw2 : ‖w‖^2 ≤ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    change s*s+t*t ≤ 2
    nlinarith only [(sq_le_one_iff_abs_le_one _).mpr hs, (sq_le_one_iff_abs_le_one _).mpr ht]
  have hR : ‖err‖ ≤ (smaleRemNat x y H p:ℝ) := by
    have hfloor := (smale_floor_err (p.lh*(2*(H*H)*K1)) (n*d) (Nat.mul_pos hn hd)).2.le
    change ‖l*(H*w)^2/(e.val^2*(e.val+H*w))‖ ≤ ((p.lh*(2*(H*H)*K1)/(n*d)+1:ℕ):ℝ)
    rw [Nat.cast_add, Nat.cast_one]
    apply le_trans _ hfloor
    simp only [l, norm_div, norm_mul, norm_pow, Complex.norm_natCast, hen, Nat.cast_mul,
      Nat.cast_ofNat, mul_pow]
    apply div_le_div₀ (by positivity) _ (mul_pos hnr hdr) (mul_le_mul_of_nonneg_left hdb hnr.le)
    have hResidue := (smale_pole_tables p hp).2.2
    calc
      _ ≤ ((K1:ℝ)*p.lh)*((H:ℝ)^2*2) := by gcongr
      _ = _ := by ring
  have hA := smale_g_center_round p e n hen hn
  have hB := smale_g_slope_round p e H n hen hn
  let da := l/e.val-(smaleGcenter p e n).val
  let db := -l*H/e.val^2-(smaleGslope p e H n).val
  have hb : ‖db*w‖ ≤ (17/12:ℝ)^2 := by
    rw [norm_mul, sq]; exact mul_le_mul hB hw (norm_nonneg _) (by norm_num)
  have heq : l/(e.val+H*w)-((smaleGcenter p e n).val+(smaleGslope p e H n).val*w) =
      da + db*w + err := by
    dsimp only [da, db, err]
    linear_combination hrem
  change ‖l/(e.val+H*w)-((smaleGcenter p e n).val+(smaleGslope p e H n).val*w)‖ ≤ _
  rw [heq]
  have htri := norm_add_le (da+db*w) err
  have htri' := norm_add_le da (db*w)
  change ‖da‖ ≤ 17/12 at hA
  linarith

/-- Coordinates in units of a single grid step, with zero at the geometric origin. -/
noncomputable def smaleGridPoint (r : ℕ × ℕ) : ℂ :=
  ⟨(r.1:ℝ)-OFF, (r.2:ℝ)-OFF⟩

noncomputable def smaleScale (z : ℂ) := (2:ℂ)^64*z

theorem smale_gridPoint_injective : Function.Injective smaleGridPoint := by
  rintro ⟨x,y⟩ ⟨u,v⟩ h
  have hx := congrArg Complex.re h
  have hy := congrArg Complex.im h
  simp only [smaleGridPoint, sub_left_inj, Nat.cast_inj] at hx hy
  exact Prod.ext hx hy

theorem smale_scale_point (r : ℕ × ℕ) : smaleScale (toC r.1 r.2) = smaleGridPoint r := by
  unfold smaleScale
  rw [show (2:ℂ)^64 = (((2:ℝ)^64:ℝ):ℂ) by push_cast; rfl]
  apply Complex.ext <;> simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul, toC, toR,
    smaleGridPoint, OFF] <;> norm_num <;> ring

theorem smale_gridPoint_sub (w r : ℕ × ℕ) :
    smaleGridPoint w - smaleGridPoint r = (smaleGridOffset w.1 w.2 r.1 r.2).val := by
  rw [smale_offset_val]
  apply Complex.ext <;> simp only [Complex.sub_re, Complex.sub_im, smaleGridPoint] <;> ring

theorem smale_grid_norm (w r : ℕ × ℕ) : ‖smaleGridPoint w-smaleGridPoint r‖^2 = (smaleGridSq w.1 w.2 r:ℝ) := by
  rw [smale_gridPoint_sub]; exact smale_offset_norm ..

theorem smale_in_node_box {z : ℂ} {w : ℕ × ℕ} (h : ‖smaleScale z-smaleGridPoint w‖ ≤ ETA) :
    InBox w.1 w.2 ETA z := by
  rw [← smale_scale_point w, smaleScale, smaleScale, ← mul_sub, norm_mul, norm_pow] at h
  have hnorm : ‖z-toC w.1 w.2‖ ≤ (ETA:ℝ)/2^64 := by
    rw [le_div_iff₀ (by norm_num)]
    norm_num at h ⊢
    linarith
  exact ⟨(Complex.abs_re_le_norm _).trans hnorm, (Complex.abs_im_le_norm _).trans hnorm⟩

def smaleSepFactor (w r : ℕ × ℕ) :=
  let d := smaleGridSq w.1 w.2 r
  d+(1-d)

theorem smale_sep_prod (w : ℕ × ℕ) (l : List (ℕ × ℕ)) (a : ℕ) :
    sepGo w.1 w.2 l a = a * (l.map (smaleSepFactor w)).prod := by
  induction l generalizing a with
  | nil => simp [sepGo]
  | cons r l ih =>
    change sepGo w.1 w.2 l (a*smaleSepFactor w r) = _
    rw [ih, List.map_cons, List.prod_cons, mul_assoc]

theorem smale_sep_norm {l : List (ℕ × ℕ)} (hl : l.Nodup) (i : Fin l.length) :
    (sepGo l[i.1].1 l[i.1].2 l 1 : ℝ) =
      (∏ j ∈ Finset.univ.erase i, ‖smaleGridPoint l[i.1] - smaleGridPoint l[j.1]‖)^2 := by
  let w := l[i.1]
  have h0 : smaleSepFactor w w = 1 := by simp [smaleSepFactor, smaleGridSq, adiff]
  have hoff (j : Fin l.length) (hji : j ≠ i) :
      smaleSepFactor w l[j.1] = smaleGridSq w.1 w.2 l[j.1] := by
    have hn : smaleGridPoint w ≠ smaleGridPoint l[j.1] := fun h =>
      hji (hl.injective_get (smale_gridPoint_injective h)).symm
    have hp : 0 < (smaleGridSq w.1 w.2 l[j.1] : ℝ) := by
      rw [← smale_grid_norm]; exact sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hn))
    have hp' : 0 < smaleGridSq w.1 w.2 l[j.1] := by exact_mod_cast hp
    simp [smaleSepFactor, Nat.sub_eq_zero_of_le hp']
  change (sepGo w.1 w.2 l 1:ℝ) = _
  rw [smale_sep_prod, one_mul, ← Fin.prod_univ_fun_getElem, Nat.cast_prod, ← Finset.prod_pow]
  rw [← Finset.mul_prod_erase Finset.univ (fun j : Fin l.length => (smaleSepFactor w l[j.1]:ℝ)) (Finset.mem_univ i)]
  rw [show smaleSepFactor w l[i.1]=1 from h0, Nat.cast_one, one_mul]
  exact Finset.prod_congr rfl fun j hj =>
    (congrArg (Nat.cast (R:=ℝ)) (hoff j (Finset.ne_of_mem_erase hj))).trans (smale_grid_norm _ _).symm

theorem smale_node_inclusion {l : List (ℕ × ℕ)} (hl : l.Nodup) (P : ℂ[X]) (a : ℂ)
    (ha : a ≠ 0) (hd : (P-C a * ∏ i : Fin l.length, (X-C (smaleGridPoint l[i.1]))).degree < l.length)
    (hr : ∀ i : Fin l.length, (l.length:ℝ)^2*‖P.eval (smaleGridPoint l[i.1])‖^2 ≤
      (ETA:ℝ)^2*‖a‖^2*(sepGo l[i.1].1 l[i.1].2 l 1:ℝ))
    {z : ℂ} (hz : P.eval (smaleScale z) = 0) :
    ∃ i : Fin l.length, InBox l[i.1].1 l[i.1].2 ETA z := by
  let w (i : Fin l.length) := smaleGridPoint l[i.1]
  have hw : Function.Injective w := smale_gridPoint_injective.comp hl.injective_get
  obtain ⟨i, hi⟩ := root_inclusion P a ha w hw hd (smaleScale z) hz
  refine ⟨i, smale_in_node_box (hi.trans ?_)⟩
  have hp : 0 < ∏ j ∈ Finset.univ.erase i, ‖w i-w j‖ := Finset.prod_pos (fun j hj =>
    norm_pos_iff.mpr (sub_ne_zero.mpr fun h => (Finset.ne_of_mem_erase hj) (hw h).symm))
  rw [div_le_iff₀ (mul_pos (norm_pos_iff.mpr ha) hp)]
  have h := hr i
  rw [smale_sep_norm hl i] at h
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  simpa only [w, mul_pow, mul_assoc] using h

theorem smale_allF_mem {l : List (ℕ × ℕ)} (h : allF l = true) : ∀ w ∈ l, fNodeOk w = true := by
  induction l with
  | nil => simp
  | cons w l ih =>
    change (fNodeOk w && allF l) = true at h
    simpa only [List.forall_mem_cons] using And.intro (Bool.and_eq_true_iff.mp h).1 (ih (Bool.and_eq_true_iff.mp h).2)

theorem smale_allQ_mem {l : List (ℕ × ℕ)} {ks : List Bool} (h : allQ l ks = true) :
    ∀ w ∈ l, ∃ k, qNodeOk w k = true := by
  induction l generalizing ks with
  | nil => simp
  | cons w l ih =>
    cases ks with
    | nil => contradiction
    | cons b ks =>
      change (qNodeOk w b && allQ l ks) = true at h
      rw [List.forall_mem_cons]
      exact ⟨⟨b, (Bool.and_eq_true_iff.mp h).1⟩, ih (Bool.and_eq_true_iff.mp h).2⟩

theorem smale_projection {A B w V : ℂ} {F E : ℝ} (hw₁ : |w.re| ≤ 1) (hw₂ : |w.im| ≤ 1)
    (hrem : ‖V-(A+B*w)‖ ≤ E)
    (hgap : ‖A‖*(F+E) < ‖A‖^2 -
      (|((starRingEnd ℂ) A * B).re| + |((starRingEnd ℂ) A * B).im|)) : F < ‖V‖ := by
  let D := (starRingEnd ℂ) A
  let e := V-(A+B*w)
  have hD : ‖D‖ = ‖A‖ := Complex.norm_conj _
  have hV : (D*V).re ≤ ‖A‖*‖V‖ := by simpa only [norm_mul, hD] using Complex.re_le_norm (D*V)
  have he : -(‖A‖*E) ≤ (D*e).re := by
    have ha := (abs_le.mp (Complex.abs_re_le_norm (D*e))).1
    rw [norm_mul, hD] at ha
    exact (neg_le_neg (mul_le_mul_of_nonneg_left hrem (norm_nonneg A))).trans ha
  have bound (u v : ℝ) (h : |v| ≤ 1) : |u*v| ≤ |u| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) h
  have hbr := abs_le.mp (bound (D*B).re w.re hw₁)
  have hbi := abs_le.mp (bound (D*B).im w.im hw₂)
  have hr : -(|(D*B).re| + |(D*B).im|) ≤ (D*B*w).re := by rw [Complex.mul_re (D*B) w]; linarith only [hbr.1, hbi.2]
  have heq : D*V = D*A + (D*B*w) + D*e := by dsimp [e]; ring
  have ha : (D*A).re = ‖A‖^2 := by rw [show D*A= ((Complex.normSq A:ℝ):ℂ) from Complex.normSq_eq_conj_mul_self.symm]; exact Complex.normSq_eq_norm_sq _
  rw [heq, Complex.add_re, Complex.add_re, ha] at hV
  have hlt : ‖A‖*F < ‖A‖*‖V‖ := by change ‖A‖*(F+E) < ‖A‖^2 - (|(D*B).re|+|(D*B).im|) at hgap; linarith
  exact lt_of_mul_lt_mul_left hlt (norm_nonneg A)

theorem smale_gFin_sound (A B : SmaleSigned) (R v : ℕ) (h :
    gFin A.plusRe A.minusRe A.plusIm A.minusIm B.plusRe B.minusRe B.plusIm B.minusIm R v = true)
    (w V : ℂ) (hw₁ : |w.re|≤1) (hw₂ : |w.im|≤1) (hrem : ‖V-(A.val+B.val*w)‖ ≤ 175+R) :
    (TF:ℝ)<‖V‖ := by
  let self := A.conjMul A
  let cross := A.conjMul B
  let a2 := self.plusRe-self.minusRe
  let cr := adiff cross.plusRe cross.minusRe
  let ci := adiff (pmp A.plusRe A.minusRe B.plusIm B.minusIm + pmp A.plusIm A.minusIm B.minusRe B.plusRe)
    (pmp A.plusRe A.minusRe B.minusIm B.plusIm + pmp A.plusIm A.minusIm B.plusRe B.minusRe)
  let xv := a2-(cr+ci)
  let t := TF+175+R
  change (Nat.beq v 0 && (Nat.blt 0 xv && Nat.blt (a2*(t*t)) (xv*xv))) = true at h
  simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at h
  have hself : (self.plusRe:ℝ)-self.minusRe = ‖A.val‖^2 := by
    change self.val.re = _
    rw [show self.val=A.val*(starRingEnd ℂ) A.val from SmaleSigned.conjMul_val .., Complex.mul_conj]
    exact Complex.normSq_eq_norm_sq _
  have hnon : self.minusRe ≤ self.plusRe := by
    exact_mod_cast (sub_nonneg.mp (hself ▸ sq_nonneg ‖A.val‖))
  have ha : (a2:ℝ)=‖A.val‖^2 := (Nat.cast_sub hnon).trans hself
  have hcr : (cr:ℝ)=|((starRingEnd ℂ) A.val * B.val).re| := by
    rw [show (cr:ℝ)=|cross.val.re| from smale_adiff_cast .., SmaleSigned.conjMul_val]
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, mul_neg, neg_mul]
  have hci : (ci:ℝ)=|((starRingEnd ℂ) A.val * B.val).im| := by
    dsimp only [ci]; rw [smale_adiff_cast]
    congr 1
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, SmaleSigned.val, pairC,
      Nat.cast_add, smale_pmp_cast]
    ring
  have hv : cr+ci ≤ a2 := by have := h.2.1; dsimp only [xv] at this; omega
  have hx : (xv:ℝ) = ‖A.val‖^2-(|((starRingEnd ℂ) A.val * B.val).re|+|((starRingEnd ℂ) A.val * B.val).im|) := by
    simp only [xv, Nat.cast_sub hv, ha, Nat.cast_add, hcr, hci]
  apply smale_projection hw₁ hw₂ hrem
  rw [← hx]
  have hb : (a2:ℝ)*((t:ℝ)*t) < (xv:ℝ)*xv := by exact_mod_cast h.2.2
  rw [ha] at hb
  have hh : ‖A.val‖*(t:ℝ) < xv := by nlinarith [norm_nonneg A.val, Nat.cast_nonneg t (α:=ℝ), Nat.cast_nonneg xv (α:=ℝ)]
  simpa only [t, Nat.cast_add, Nat.cast_ofNat, add_assoc] using hh

theorem smale_data_base {l : List Pole} {a b c d : ℕ} (h : dataGo l a b c d = true) :
    pairC ONEXP ONEXM ONEYP ONEYM = (TF:ℂ) +
      (2:ℂ)^42*(pairC a b c d + (l.map (fun p => (smaleBeta p).val)).sum) := by
  induction l generalizing a b c d with
  | nil =>
    change sumsOk a b c d = true at h
    simp only [sumsOk, Bool.and_eq_true] at h
    have hx := smale_peq_cast h.1
    have hy := smale_peq_cast h.2.1
    have hplus (a b : ℕ) : ((Nat.add a b):ℝ)=(a:ℝ)+b := Nat.cast_add a b
    have hmul (a b : ℕ) : ((Nat.mul a b):ℝ)=(a:ℝ)*b := Nat.cast_mul a b
    norm_num only [hplus, hmul, show ((Nat.pow 2 42:ℕ):ℝ)=(2:ℝ)^42 by norm_num] at hx hy
    simp only [List.map_nil, List.sum_nil, add_zero]
    rw [show (2:ℂ)^42 = (((2:ℝ)^42:ℝ):ℂ) by push_cast; rfl]
    apply Complex.ext
    · simp only [pairC, Complex.add_re, Complex.natCast_re, Complex.re_ofReal_mul]
      linarith only [hx]
    · simp only [pairC, Complex.add_im, Complex.natCast_im, Complex.im_ofReal_mul, zero_add]
      linarith only [hy]
  | cons p l ih =>
    change (poleOk p && dataGo l (a+p.bxp) (b+p.bxm) (c+p.byp) (d+p.bym)) = true at h
    rw [ih (Bool.and_eq_true_iff.mp h).2]
    simp only [List.map_cons, List.sum_cons]
    have he : pairC (a+p.bxp) (b+p.bxm) (c+p.byp) (d+p.bym) = pairC a b c d+(smaleBeta p).val :=
      SmaleSigned.plus_val (⟨a,b,c,d⟩:SmaleSigned) (smaleBeta p)
    rw [he, add_assoc]

noncomputable def smalePoleTerm (x y H : ℕ) (w : ℂ) (p : Pole) :=
  (K1:ℂ)*(smaleLambda p).val / ((smaleGridOffset x y p.px p.py).val + H*w)

theorem smale_g_fold (x y H : ℕ) (l : List Pole) (A B : SmaleSigned) (R v : ℕ)
    (h : gGo x y H (K1*H) (2*(H*H)*K1) l A.plusRe A.minusRe A.plusIm A.minusIm
      B.plusRe B.minusRe B.plusIm B.minusIm R v = true)
    (hdata : ∀ p ∈ l, poleOk p=true) {s t : ℝ} (hs : |s|≤1) (ht : |t|≤1) :
    let w : ℂ := ⟨s,t⟩
    v = 0 ∧ (∀ p ∈ l, 0 < smaleLowerSquare x y H (p.px,p.py)) ∧
    ∃ A' B' : SmaleSigned, ∃ R' : ℕ,
      gFin A'.plusRe A'.minusRe A'.plusIm A'.minusIm B'.plusRe B'.minusRe B'.plusIm B'.minusIm R' 0 = true ∧
      ‖(A.val+B.val*w+(l.map (smalePoleTerm x y H w)).sum) - (A'.val+B'.val*w)‖ ≤
        ((R':ℝ)-R) + (24/7)*(l.length:ℝ) := by
  let w : ℂ := ⟨s,t⟩
  induction l generalizing A B R v with
  | nil =>
    change gFin _ _ _ _ _ _ _ _ R v=true at h
    have hv := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).1
    subst v
    exact ⟨rfl, by simp, A, B, R, h, by simp⟩
  | cons p l ih =>
    let e := smaleGridOffset x y p.px p.py
    let n := smaleGridSq x y (p.px,p.py)
    let nr := smaleLowerSquare x y H (p.px,p.py)
    let C := smaleGcenter p e n
    let D := smaleGslope p e H n
    let dr := smaleRemNat x y H p
    have hnext : gGo x y H (K1*H) (2*(H*H)*K1) l (A.plus C).plusRe (A.plus C).minusRe
        (A.plus C).plusIm (A.plus C).minusIm (B.plus D).plusRe (B.plus D).minusRe
        (B.plus D).plusIm (B.plus D).minusIm (R+dr) (v+(1-nr)) = true := h
    obtain ⟨hv, hc, A', B', R', hf, htail⟩ := ih (A.plus C) (B.plus D) (R+dr) (v+(1-nr))
      hnext (fun a ha => hdata a (List.mem_cons_of_mem _ ha))
    have hclear : 0<nr := by omega
    refine ⟨by omega, ?_, A', B', R', hf, ?_⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | hal
      · exact hclear
      · exact hc a hal
    · let tail := (l.map (smalePoleTerm x y H w)).sum
      let ep := smalePoleTerm x y H w p - (C.val+D.val*w)
      let et := (A.plus C).val+(B.plus D).val*w+tail-(A'.val+B'.val*w)
      have heq : A.val+B.val*w+(smalePoleTerm x y H w p+tail)-(A'.val+B'.val*w) = ep+et := by
        dsimp only [ep,et]
        rw [SmaleSigned.plus_val, SmaleSigned.plus_val]
        ring
      change ‖A.val+B.val*w+(smalePoleTerm x y H w p+tail)-(A'.val+B'.val*w)‖ ≤ _
      rw [heq]
      have hlocal : ‖ep‖ ≤ dr+24/7 := smale_g_local x y H p hs ht hclear (hdata p (List.mem_cons_self ..))
      change ‖et‖ ≤ ((R':ℝ)-(R+dr:ℕ)) + (24/7)*(l.length:ℝ) at htail
      simp only [Nat.cast_add] at htail
      simp only [List.length_cons, Nat.cast_add_one]
      linarith only [norm_add_le ep et, hlocal, htail]

theorem smale_box_grid_eq {x y H : ℕ} {z : ℂ} {s t : ℝ}
    (hx : z.re = toR x + H*s/2^64) (hy : z.im = toR y + H*t/2^64) (p : Pole) :
    z - toC p.px p.py =
      ((smaleGridOffset x y p.px p.py).val + H * (⟨s,t⟩:ℂ)) / (2:ℂ)^64 := by
  rw [smale_offset_val, show (2:ℂ)^64=(((2:ℝ)^64:ℝ):ℂ) by push_cast; rfl]
  apply Complex.ext
  · simp only [Complex.sub_re, Complex.div_ofReal_re, Complex.add_re, Complex.mul_re,
      Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero, hx, toC, toR]
    ring
  · simp only [Complex.sub_im, Complex.div_ofReal_im, Complex.add_im, Complex.mul_im,
      Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero, hy, toC, toR]
    ring

set_option maxHeartbeats 900000 in
theorem gT_sound {x y H : ℕ} (h : gT x y H = true) {z : ℂ} (hz : InBox x y H z) :
    1 < ‖Gfun z‖ := by
  obtain ⟨s, hs, hx⟩ := smale_box_param hz.1
  obtain ⟨t, ht, hy⟩ := smale_box_param hz.2
  let w : ℂ := ⟨s,t⟩
  let A : SmaleSigned := ⟨ONEXP,ONEXM,ONEYP,ONEYM⟩
  let B : SmaleSigned := ⟨0,0,0,0⟩
  obtain ⟨_, hclear, A', B', R, hf, he⟩ := smale_g_fold x y H PL A B 0 0 h
    (smale_data_mem data_ok) hs ht
  have hsc : (TF:ℂ) = 2^60 := by norm_num [TF]
  have hk1 : (K1:ℂ) = 2^88 := by norm_num [K1]
  have hB : B.val=0 := Complex.ext (by simp [B, SmaleSigned.val, pairC]) (by simp [B, SmaleSigned.val, pairC])
  have hbase : A.val = (TF:ℂ)*(1+∑ k : Fin PL.length, resC k) := by
    have hb := smale_data_base data_ok
    change pairC ONEXP ONEXM ONEYP ONEYM = _
    rw [hb, ← Fin.sum_univ_fun_getElem, hsc]
    have h0 : pairC 0 0 0 0 = 0 := Complex.ext (by simp [pairC]) (by simp [pairC])
    rw [h0, zero_add, mul_add, mul_one, Finset.mul_sum, Finset.mul_sum]
    apply congrArg ((2:ℂ)^60 + ·)
    apply Finset.sum_congr rfl
    intro k _
    change (2:ℂ)^42*(smaleBeta PL[k.1]).val = 2^60*((smaleBeta PL[k.1]).val/2^18)
    ring
  have hterm (k : Fin PL.length) : (TF:ℂ)*(resC k*z/(z-poleC k)) =
      (TF:ℂ)*resC k+smalePoleTerm x y H w PL[k.1] := by
    let p := PL[k.1]
    let e := (smaleGridOffset x y p.px p.py).val + H*w
    have hr := smale_g_radius p hs ht (hclear p (List.getElem_mem ..))
    have he0 : e ≠ 0 := norm_pos_iff.mp ((Nat.cast_pos.mpr hr.1).trans_le hr.2)
    have hz' : z-poleC k = e/(2:ℂ)^64 := smale_box_grid_eq hx hy p
    have hz0 : z-poleC k ≠ 0 := hz' ▸ div_ne_zero he0 (by norm_num)
    have hres := smale_residue_identity k
    calc
      (TF:ℂ)*(resC k*z/(z-poleC k)) = (TF:ℂ)*resC k + TF*(resC k*poleC k)/(z-poleC k) := by
        field_simp; ring
      _ = _ := by
        rw [hz', hres, hsc]
        change _ = _ + (K1:ℂ)*(smaleLambda p).val/e
        rw [hk1]; dsimp only [p]; ring_nf
  have hV : (TF:ℂ)*Gfun z = A.val+B.val*w+(PL.map (smalePoleTerm x y H w)).sum := by
    rw [Gfun, hbase, hB, zero_mul, add_zero, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, ← Fin.sum_univ_fun_getElem, add_assoc]
  have hnorm : ‖(TF:ℂ)*Gfun z-(A'.val+B'.val*w)‖ ≤ 175+R := by
    rw [hV]
    have hh : (PL.length:ℝ) = 51 := by exact_mod_cast lens_ok.2.1
    change ‖A.val+B.val*w+_-(A'.val+B'.val*w)‖ ≤ (R:ℝ)-(0:ℕ)+(24/7)*(PL.length:ℝ) at he
    rw [hh] at he; linarith
  have hg := smale_gFin_sound A' B' R 0 hf w ((TF:ℂ)*Gfun z) hs ht hnorm
  rw [norm_mul, Complex.norm_natCast] at hg
  exact (lt_mul_iff_one_lt_right smale_fixed_scale_pos).mp hg

theorem chk_sound (t : QT) {x y H : ℕ} (hx : H ≤ x) (hy : H ≤ y) (h : chk t x y H=true)
    {z : ℂ} (hz : InBox x y H z) :
    1 < ‖qPoly.eval z‖ ∨ ‖qPoly.eval z‖ < 1 ∨ 1 < ‖Gfun z‖ :=
  smale_tree_cover _ (fun _ _ _ _ ho hb => Or.inl (qOut_sound ho hb))
    (fun _ _ _ _ hi hb => Or.inr (Or.inl (qIn_sound hi hb)))
    (fun _ _ _ _ hg hb => Or.inr (Or.inr (gT_sound hg hb))) t hx hy h hz

/-- K1: `1 < ‖g‖` on `L = {‖q‖ = 1}` -/
theorem G_gt_one : ∀ z : ℂ, ‖qPoly.eval z‖ = 1 → 1 < ‖Gfun z‖ := by
  intro z hz
  by_cases hb : InBox OFF OFF H0 z
  · have hH : H0 ≤ OFF := by decide
    rcases chk_sound root hH hH root_ok hb with h | h | h
    · exact absurd hz (ne_of_gt h)
    · exact absurd hz (ne_of_lt h)
    · exact h
  · exact absurd hz (ne_of_gt (exterior hb))

theorem smale_signed_norm_le (a : SmaleSigned) :
    ‖a.val‖ ≤ (adiff a.plusRe a.minusRe + adiff a.plusIm a.minusIm : ℕ) := by
  rw [Nat.cast_add, smale_adiff_cast, smale_adiff_cast]
  exact Complex.norm_le_abs_re_add_abs_im _

def smaleSnodeStep (w r : ℕ × ℕ) : SmaleSigned :=
  let n := smaleGridSq w.1 w.2 r
  ⟨(w.1-r.1)*KKS/n,(r.1-w.1)*KKS/n,(r.2-w.2)*KKS/n,(w.2-r.2)*KKS/n⟩

theorem smale_snode_round (w r : ℕ × ℕ) (hn : 0 < smaleGridSq w.1 w.2 r) :
    ‖(KKS:ℂ)/(smaleGridPoint w-smaleGridPoint r) - (smaleSnodeStep w r).val‖ ≤ 2 := by
  let n := smaleGridSq w.1 w.2 r
  let e := smaleGridPoint w-smaleGridPoint r
  have he : ‖e‖^2 = (n:ℝ) := smale_grid_norm ..
  have h : (KKS:ℂ)/e = (((KKS:ℝ)/n:ℝ):ℂ)*(starRingEnd ℂ) e := by
    push_cast
    rw [div_eq_mul_inv _ e, ← smale_recip_conj he hn]; ring
  change ‖(KKS:ℂ)/e-_‖ ≤ _
  rw [h]
  apply le_trans (smale_norm_rect ?_ ?_) (by norm_num)
  · simp only [Complex.sub_re, Complex.re_ofReal_mul, Complex.conj_re, e, Complex.sub_re,
      smaleGridPoint, smaleSnodeStep, SmaleSigned.val, pairC, div_mul_eq_mul_div, sub_sub_sub_cancel_right]
    simpa only [Nat.mul_comm KKS] using smale_signed_round KKS w.1 r.1 n hn
  · simp only [Complex.sub_im, Complex.im_ofReal_mul, Complex.conj_im, e, Complex.sub_im,
      smaleGridPoint, smaleSnodeStep, SmaleSigned.val, pairC, div_mul_eq_mul_div, sub_sub_sub_cancel_right, neg_sub]
    simpa only [Nat.mul_comm KKS] using smale_signed_round KKS r.2 w.2 n hn

theorem smale_snode_fold (w : ℕ × ℕ) (l : List (ℕ × ℕ)) (rhs : ℕ) (A : SmaleSigned) (pn : ℕ)
    (h : sNodeGo w.1 w.2 rhs l A.plusRe A.minusRe A.minusIm A.plusIm pn = true) :
    ∃ B : SmaleSigned, ∃ qn : ℕ, sNodeFin rhs B.plusRe B.minusRe B.minusIm B.plusIm qn = true ∧
      qn = pn*(l.map (smaleGridSq w.1 w.2)).prod ∧ 0<pn ∧ (∀ r ∈ l, 0<smaleGridSq w.1 w.2 r) ∧
      ‖A.val+(l.map (fun r => (KKS:ℂ)/(smaleGridPoint w-smaleGridPoint r))).sum-B.val‖ ≤ 2*(l.length:ℝ) := by
  induction l generalizing A pn with
  | nil =>
    change sNodeFin rhs _ _ _ _ pn=true at h
    have hp : 0<pn := Nat.blt_eq.mp (Bool.and_eq_true_iff.mp h).1
    exact ⟨A,pn,h,by simp,hp,by simp,by simp⟩
  | cons r l ih =>
    let n := smaleGridSq w.1 w.2 r
    let S := smaleSnodeStep w r
    have hnext : sNodeGo w.1 w.2 rhs l (A.plus S).plusRe (A.plus S).minusRe
      (A.plus S).minusIm (A.plus S).plusIm (pn*n)=true := h
    obtain ⟨B, qn, hf, he, hp, hclear, herr⟩ := ih (A.plus S) (pn*n) hnext
    have hpn : 0 < pn := by
      by_contra! hnp
      have hz : pn = 0 := by omega
      simp [hz] at hp
    have hn : 0 < n := by
      by_contra! hnp
      have hz : n = 0 := by omega
      simp [hz] at hp
    refine ⟨B, qn, hf, ?_, hpn, ?_, ?_⟩
    · simpa only [List.map_cons, List.prod_cons, ← Nat.mul_assoc] using he
    · exact List.forall_mem_cons.mpr ⟨hn, hclear⟩
    · let tail := (l.map (fun r => (KKS:ℂ)/(smaleGridPoint w-smaleGridPoint r))).sum
      let v := (KKS:ℂ)/(smaleGridPoint w-smaleGridPoint r)
      have h' : A.val+(v+tail)-B.val = (v-S.val)+((A.plus S).val+tail-B.val) := by
        rw [SmaleSigned.plus_val]; ring
      change ‖A.val+(v+tail)-B.val‖ ≤ _
      rw [h']
      apply (norm_add_le ..).trans
      have hv : ‖v-S.val‖ ≤ 2 := smale_snode_round w r hn
      simp only [List.length_cons, Nat.cast_add_one]
      change ‖(A.plus S).val+tail-B.val‖ ≤ _ at herr
      linarith only [hv, herr]

noncomputable def smaleLinearProduct {ι : Type*} [Fintype ι] (f : ι → ℂ) : ℂ[X] :=
  ∏ i, (X-C (f i))

theorem smale_linear_eval {ι : Type*} [Fintype ι] (f : ι → ℂ) (z : ℂ) :
    (smaleLinearProduct f).eval z = ∏ i, (z-f i) := by simp [smaleLinearProduct, eval_prod]

theorem smale_linear_deriv {ι : Type*} [Fintype ι] (f : ι → ℂ) (z : ℂ) (h : ∀ i, z ≠ f i) :
    (smaleLinearProduct f).derivative.eval z = (smaleLinearProduct f).eval z * ∑ i, (z-f i)⁻¹ := by
  classical
  rw [smale_linear_eval, Finset.mul_sum]
  simp only [smaleLinearProduct, derivative_prod_finset, derivative_sub, derivative_X, derivative_C,
    sub_zero, mul_one, eval_finsetSum, eval_prod, eval_sub, eval_X, eval_C]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_prod_erase Finset.univ (fun i => z-f i) (Finset.mem_univ i)]
  field_simp [sub_ne_zero.mpr (h i)]

theorem smale_linear_prod_degree {ι : Type*} [Fintype ι] (f : ι → ℂ) :
    (smaleLinearProduct f).degree = Fintype.card ι := by
  rw [smaleLinearProduct, degree_eq_natDegree (monic_prod_X_sub_C f Finset.univ).ne_zero,
    natDegree_prod_of_monic Finset.univ (fun i => X-C (f i)) (fun i _ => monic_X_sub_C (f i))]
  simp

noncomputable def smaleGridRoots (i : Fin XI.length) := smaleGridPoint XI[i.1]
noncomputable def smaleGridQ := smaleLinearProduct smaleGridRoots

theorem smale_grid_q_deriv_zero (z : ℂ) (hz : qPoly.derivative.eval z = 0) :
    smaleGridQ.derivative.eval (smaleScale z) = 0 := by
  let S : ℂ := 2^64
  let a : ℂ := ((cS:ℂ)⁻¹)^80 / S^80
  have ha : a ≠ 0 := by dsimp [a,cS,S]; norm_num
  have hS : S ≠ 0 := by norm_num [S]
  have heq : qPoly = C a * smaleGridQ.comp (C S * X) := by
    apply Polynomial.funext
    intro w
    simp only [qPoly, eval_mul, eval_C, eval_prod, eval_sub, eval_X, eval_comp, smaleGridQ, smale_linear_eval]
    have hf (i : Fin XI.length) : S*w-smaleGridRoots i = S*(w-xiC i) := by
      change S*w-smaleGridPoint XI[i.1] = _
      rw [← smale_scale_point]; change S*w-S*xiC i = _; ring
    simp_rw [hf]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, show S ^ XI.length = S ^ 80 from congrArg (S ^ ·) lens_ok.1]
    dsimp [a]; field_simp
  rw [heq, derivative_C_mul, derivative_comp, derivative_C_mul, derivative_X, mul_one] at hz
  simp only [eval_mul, eval_C, eval_comp, eval_X] at hz
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left ha)).resolve_left hS

theorem smale_q_final_arith (k pn u sh sep eta : ℝ) (hk : 0<k) (hp : 0≤pn)
    (hu : (k*u)^2 ≤ sh^2) (hb : 79^2*pn*sh^2 ≤ eta^2*80^2*k^2*sep) :
    79^2*(pn*u^2) ≤ eta^2*80^2*sep := by
  have hc := (mul_le_mul_of_nonneg_left hu (show 0≤(79:ℝ)^2*pn by positivity)).trans hb
  apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hk)).mp
  convert hc using 1 <;> ring

set_option exponentiation.threshold 512 in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem smale_qnode_radius (w : ℕ × ℕ) (b : Bool) (h : qNodeOk w b = true) :
    (79:ℝ)^2 * ‖smaleGridQ.derivative.eval (smaleGridPoint w)‖^2 ≤
    (ETA:ℝ)^2*‖(80:ℂ)‖^2*(sepGo w.1 w.2 WQ 1:ℝ) := by
  let rhs := RHSQ * sepGo w.1 w.2 WQ 1
  let A : SmaleSigned := ⟨0,0,0,0⟩
  obtain ⟨B, pn, hf, hpn, _, hclear, herr⟩ := smale_snode_fold w XI rhs A 1 (Bool.and_eq_true_iff.mp h).1
  let sh := adiff B.plusRe B.minusRe + adiff B.minusIm B.plusIm + 160
  have hnat : 6241*pn*(sh*sh) ≤ rhs := Nat.ble_eq.mp (Bool.and_eq_true_iff.mp hf).2
  have hne (i : Fin XI.length) : smaleGridPoint w ≠ smaleGridRoots i := by
    intro he
    have hh := smale_grid_norm w XI[i.1]
    change ‖smaleGridPoint w-smaleGridRoots i‖^2 = _ at hh
    rw [he, sub_self, norm_zero, zero_pow (by decide)] at hh
    exact (Nat.cast_pos.mpr (hclear _ (List.getElem_mem ..)) : (0:ℝ)<_).ne hh
  let U := ∑ i : Fin XI.length, (smaleGridPoint w-smaleGridRoots i)⁻¹
  have hP : ‖smaleGridQ.eval (smaleGridPoint w)‖^2 = (pn:ℝ) := by
    rw [hpn, one_mul, ← Fin.prod_univ_fun_getElem, Nat.cast_prod, smaleGridQ, smale_linear_eval, norm_prod, ← Finset.prod_pow]
    exact Finset.prod_congr rfl (fun i _ => smale_grid_norm w XI[i.1])
  have hz : A.val = 0 := Complex.ext (by simp [A, SmaleSigned.val, pairC]) (by simp [A, SmaleSigned.val, pairC])
  have hsum : (XI.map (fun r => (KKS:ℂ)/(smaleGridPoint w-smaleGridPoint r))).sum = (KKS:ℂ)*U := by
    rw [← Fin.sum_univ_fun_getElem, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => div_eq_mul_inv ..)
  rw [hz, zero_add, hsum, lens_ok.1] at herr
  have hr := norm_sub_norm_le ((KKS:ℂ)*U) B.val
  rw [norm_mul, Complex.norm_natCast] at hr
  have hU : (KKS:ℝ)*‖U‖ ≤ (sh:ℝ) := by
    have ha : adiff B.minusIm B.plusIm = adiff B.plusIm B.minusIm := Nat.add_comm ..
    dsimp only [sh]; rw [ha, Nat.cast_add]
    have hn := smale_signed_norm_le B
    norm_num1 at herr ⊢
    linarith only [herr, hr, hn]
  have hsquare := (sq_le_sq₀ (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)) (Nat.cast_nonneg _)).mpr hU
  have hreal : (79:ℝ)^2*pn*(sh:ℝ)^2 ≤ (RHSQ:ℝ)*(sepGo w.1 w.2 WQ 1:ℝ) := by
    exact_mod_cast (show 79^2*pn*sh^2 ≤ rhs by simpa only [sq, Nat.reduceMul] using hnat)
  have hscale : (RHSQ:ℝ) = (ETA:ℝ)^2*(80:ℝ)^2*(KKS:ℝ)^2 := by
    have he : RHSQ=ETA^2*80^2*KKS^2 := by decide
    calc
      (RHSQ:ℝ) = ((ETA^2*80^2*KKS^2:ℕ):ℝ) := congrArg (fun v:ℕ => (v:ℝ)) he
      _ = _ := by push_cast; norm_num
  rw [hscale] at hreal
  change (79:ℝ)^2 * ‖(smaleLinearProduct smaleGridRoots).derivative.eval _‖^2 ≤ _
  unfold smaleGridQ at hP
  rw [smale_linear_deriv _ _ hne, norm_mul, mul_pow, hP]
  change (79:ℝ)^2*((pn:ℝ)*‖U‖^2) ≤ _
  rw [Complex.norm_ofNat]
  exact smale_q_final_arith _ _ _ _ _ _ (by norm_num [KKS]) (Nat.cast_nonneg pn) hsquare hreal

theorem smale_lagrange_degree (l : List (ℕ × ℕ)) (P : ℂ[X]) (a : ℂ)
    (ha : a ≠ 0) (hP : P.degree = l.length) (hlead : P.leadingCoeff = a) :
    (P-C a * ∏ i : Fin l.length, (X-C (smaleGridPoint l[i.1]))).degree < l.length := by
  let f (i : Fin l.length) := smaleGridPoint l[i.1]
  have hdeg : (smaleLinearProduct f).degree = l.length := by
    simpa only [Fintype.card_fin] using smale_linear_prod_degree f
  have hmon : (smaleLinearProduct f).Monic := monic_prod_X_sub_C f Finset.univ
  change (P-C a*smaleLinearProduct f).degree < _
  rw [← hP]
  exact degree_sub_lt_left (hP.trans ((degree_C_mul ha).trans hdeg).symm)
    (fun e => by rw [e, degree_zero] at hP; exact WithBot.bot_ne_coe hP)
    (hlead.trans (hmon.leadingCoeff_C_mul a).symm)

theorem smale_classified_disjoint (a b o i : Bool) (v : ℝ)
    (h : (a && cond b o i) = true) (ho : o=true → 1<v) (hi : i=true → v<1) : v≠1 := by
  have ht := (Bool.and_eq_true_iff.mp h).2
  cases b with
  | false => exact ne_of_lt (hi ht)
  | true => exact ne_of_gt (ho ht)

theorem smale_q_node_avoids (w : ℕ × ℕ) (b : Bool) (h : qNodeOk w b = true)
    {z : ℂ} (hi : InBox w.1 w.2 ETA z) : ‖qPoly.eval z‖≠1 :=
  smale_classified_disjoint (sNodeGo w.1 w.2 (RHSQ*sepGo w.1 w.2 WQ 1) XI 0 0 0 0 1) b
    (qOut w.1 w.2 ETA) (qIn w.1 w.2 ETA) ‖qPoly.eval z‖ h
    (fun ho => qOut_sound ho hi) (fun hin => qIn_sound hin hi)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1000000 in
theorem dq_ne_zero (z : ℂ) (hz : ‖qPoly.eval z‖=1) : qPoly.derivative.eval z ≠ 0 := by
  intro hzero
  have hmon : smaleGridQ.Monic := monic_prod_X_sub_C smaleGridRoots Finset.univ
  have hq : smaleGridQ.degree = (80:ℕ) := by
    exact (smale_linear_prod_degree smaleGridRoots).trans (by rw [Fintype.card_fin, lens_ok.1])
  have hn := natDegree_eq_of_degree_eq_some hq
  have hd : smaleGridQ.derivative.degree = (WQ.length:ℕ) := by
    rw [degree_derivative (by omega : smaleGridQ.natDegree ≠ 0), hn, nodupQ.2]
  have hlead : smaleGridQ.derivative.leadingCoeff = (80:ℂ) := by
    rw [leadingCoeff_derivative, hmon.leadingCoeff, one_mul, hn]; norm_num
  have hb (i : Fin WQ.length) := smale_allQ_mem nodesQ_ok WQ[i.1] (List.getElem_mem ..)
  obtain ⟨i, hi⟩ := smale_node_inclusion nodupQ.1 smaleGridQ.derivative (80:ℂ) (by norm_num)
    (smale_lagrange_degree WQ _ _ (by norm_num) hd hlead) (fun i => by
      obtain ⟨b, h⟩ := hb i
      rw [show (WQ.length:ℝ)=79 by exact_mod_cast nodupQ.2]
      exact smale_qnode_radius _ _ h)
    (smale_grid_q_deriv_zero z hzero)
  obtain ⟨b, h⟩ := hb i
  exact smale_q_node_avoids WQ[i.1] b h hi hz

def SmaleSigned.times (a b : SmaleSigned) : SmaleSigned :=
  ⟨pmp a.plusRe a.minusRe b.plusRe b.minusRe + pmp a.plusIm a.minusIm b.minusIm b.plusIm,
   pmp a.plusRe a.minusRe b.minusRe b.plusRe + pmp a.plusIm a.minusIm b.plusIm b.minusIm,
   pmp a.plusRe a.minusRe b.plusIm b.minusIm + pmp a.plusIm a.minusIm b.plusRe b.minusRe,
   pmp a.plusRe a.minusRe b.minusIm b.plusIm + pmp a.plusIm a.minusIm b.minusRe b.plusRe⟩

theorem SmaleSigned.times_val (a b : SmaleSigned) : (a.times b).val = a.val*b.val := by
  apply Complex.ext <;> simp only [times, val, pairC, Complex.mul_re, Complex.mul_im, Nat.cast_add,
    smale_pmp_cast] <;> ring

def smaleFpE2 (w : ℕ × ℕ) (p : Pole) : SmaleSigned :=
  let u := w.1-p.px
  let v := p.px-w.1
  let s := w.2-p.py
  let t := p.py-w.2
  ⟨(u+v)*(u+v), (s+t)*(s+t), 2*(u*t+v*s), 2*(u*s+v*t)⟩

def smaleFpStep (w : ℕ × ℕ) (p : Pole) :=
  let n := smaleGridSq w.1 w.2 (p.px,p.py)
  (((smaleGamma p).times (smaleFpE2 w p)).negative).rounded KKF (n*n)

noncomputable def smaleFpTerm (w : ℕ × ℕ) (p : Pole) :=
  -(KKF:ℂ)*(smaleGamma p).val / (smaleGridPoint w - smaleGridPoint (p.px,p.py))^2

theorem smale_fp_e2_val (w : ℕ × ℕ) (p : Pole) :
    (smaleFpE2 w p).val = ((starRingEnd ℂ) (smaleGridPoint w-smaleGridPoint (p.px,p.py)))^2 := by
  let e := smaleGridOffset w.1 w.2 p.px p.py
  rw [smale_gridPoint_sub]
  change (smaleFpE2 w p).val = ((starRingEnd ℂ) e.val)^2
  have hprod (a b : ℕ) : (((a-b:ℕ):ℝ))*((b-a:ℕ):ℝ) = 0 := by
    rcases le_total a b with h | h <;> simp [Nat.sub_eq_zero_of_le h]
  have hr := hprod w.1 p.px
  have hi := hprod w.2 p.py
  apply Complex.ext <;> simp only [sq, Complex.mul_re, Complex.mul_im, Complex.conj_re,
    Complex.conj_im, smaleFpE2, SmaleSigned.val, pairC, smaleGridOffset, e, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] <;>
    linarith only [hr, hi]

theorem smale_fpnode_round (w : ℕ × ℕ) (p : Pole) (hn : 0<smaleGridSq w.1 w.2 (p.px,p.py)) :
    ‖smaleFpTerm w p-(smaleFpStep w p).val‖ ≤ 2 := by
  let n := smaleGridSq w.1 w.2 (p.px,p.py)
  let e := smaleGridPoint w-smaleGridPoint (p.px,p.py)
  have h := (((smaleGamma p).times (smaleFpE2 w p)).negative).rounded_norm KKF (n*n) (Nat.mul_pos hn hn)
  rw [SmaleSigned.negative_val, SmaleSigned.times_val, smale_fp_e2_val] at h
  have he : ‖e‖^2 = (n:ℝ) := smale_grid_norm ..
  have heq : ((KKF:ℂ)/(n*n:ℕ))*(-((smaleGamma p).val*((starRingEnd ℂ) e)^2)) = smaleFpTerm w p := by
    change _ = -(KKF:ℂ)*(smaleGamma p).val/e^2
    push_cast
    rw [div_eq_mul_inv _ (e^2), ← inv_pow, ← smale_recip_conj he hn]
    ring
  rw [heq] at h
  exact h.trans (by norm_num)

theorem smale_fpnode_fold (w : ℕ × ℕ) (l : List Pole) (rhs : ℕ) (A : SmaleSigned) (pn : ℕ)
    (h : fpNodeGo w.1 w.2 rhs l A.plusRe A.minusRe A.plusIm A.minusIm pn = true) :
    ∃ B : SmaleSigned, ∃ qn : ℕ, fpNodeFin rhs B.plusRe B.minusRe B.plusIm B.minusIm qn = true ∧
      qn = pn*(l.map (fun p => smaleGridSq w.1 w.2 (p.px,p.py))).prod ∧ 0<pn ∧
      (∀ p ∈ l, 0<smaleGridSq w.1 w.2 (p.px,p.py)) ∧
      ‖A.val+(l.map (smaleFpTerm w)).sum-B.val‖ ≤ 2*(l.length:ℝ) := by
  induction l generalizing A pn with
  | nil =>
    change fpNodeFin rhs _ _ _ _ pn=true at h
    have hp : 0<pn := Nat.blt_eq.mp (Bool.and_eq_true_iff.mp h).1
    exact ⟨A,pn,h,by simp,hp,by simp,by simp⟩
  | cons p l ih =>
    let n := smaleGridSq w.1 w.2 (p.px,p.py)
    let S := smaleFpStep w p
    have hnext : fpNodeGo w.1 w.2 rhs l (A.plus S).plusRe (A.plus S).minusRe
      (A.plus S).plusIm (A.plus S).minusIm (pn*n)=true := h
    obtain ⟨B, qn, hf, he, hp, hclear, herr⟩ := ih (A.plus S) (pn*n) hnext
    have hpn : 0 < pn := by
      by_contra! hnp
      have hz : pn = 0 := by omega
      simp [hz] at hp
    have hn : 0 < n := by
      by_contra! hnp
      have hz : n = 0 := by omega
      simp [hz] at hp
    refine ⟨B, qn, hf, ?_, hpn, ?_, ?_⟩
    · simpa only [List.map_cons, List.prod_cons, ← Nat.mul_assoc] using he
    · exact List.forall_mem_cons.mpr ⟨hn, hclear⟩
    · let tail := (l.map (smaleFpTerm w)).sum
      let v := smaleFpTerm w p
      have h' : A.val+(v+tail)-B.val = (v-S.val)+((A.plus S).val+tail-B.val) := by
        rw [SmaleSigned.plus_val]; ring
      change ‖A.val+(v+tail)-B.val‖ ≤ _
      rw [h']
      apply (norm_add_le ..).trans
      have hv : ‖v-S.val‖ ≤ 2 := smale_fpnode_round w p hn
      simp only [List.length_cons, Nat.cast_add_one]
      change ‖(A.plus S).val+tail-B.val‖ ≤ _ at herr
      linarith only [hv, herr]


noncomputable def smalePoleGrid (k : Fin PL.length) := smaleGridPoint (PL[k.1].px,PL[k.1].py)
noncomputable def smaleFpLead : ℂ := 1+∑ k : Fin PL.length, resC k
noncomputable def smaleFpCoef (k : Fin PL.length) := resC k*(smalePoleGrid k)^2
noncomputable def smaleFpRational (u : ℂ) :=
  smaleFpLead - ∑ k : Fin PL.length, smaleFpCoef k/(u-smalePoleGrid k)^2

theorem smale_fp_lead_pair : pairC ONEXP ONEXM ONEYP ONEYM = (2:ℂ)^60*smaleFpLead := by
  have hb := smale_data_base data_ok
  rw [hb, ← Fin.sum_univ_fun_getElem, show (TF:ℂ)=2^60 by norm_num [TF]]
  have h0 : pairC 0 0 0 0 = 0 := Complex.ext (by simp [pairC]) (by simp [pairC])
  rw [h0, zero_add, smaleFpLead, mul_add, mul_one, Finset.mul_sum, Finset.mul_sum]
  apply congrArg ((2:ℂ)^60 + ·)
  apply Finset.sum_congr rfl
  intro k _
  change (2:ℂ)^42*(smaleBeta PL[k.1]).val = 2^60*((smaleBeta PL[k.1]).val/2^18)
  ring

theorem smale_fp_base : pairC ONE2XP ONE2XM ONE2YP ONE2YM = (2:ℂ)^100*smaleFpLead := by
  calc
    _ = (2:ℂ)^40*pairC ONEXP ONEXM ONEYP ONEYM := by
      rw [show (2:ℂ)^40 = (((2:ℝ)^40:ℝ):ℂ) by push_cast; rfl]
      apply Complex.ext <;> norm_num [Complex.re_ofReal_mul, Complex.im_ofReal_mul, pairC,
        ONE2XP,ONE2XM,ONE2YP,ONE2YM,ONEXP,ONEXM,ONEYP,ONEYM]
    _ = _ := by rw [smale_fp_lead_pair]; ring

theorem smale_fp_lead_size : (LD:ℝ) = (2:ℝ)^36*‖smaleFpLead‖^2 := by
  have h := congrArg (fun v:ℂ => ‖v‖^2) smale_fp_lead_pair
  simp only [norm_mul, norm_pow, Complex.norm_ofNat, mul_pow] at h
  have he : ‖pairC ONEXP ONEXM ONEYP ONEYM‖^2 = (LD:ℝ)*2^84 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    norm_num [pairC, ONEXP, ONEXM, ONEYP, ONEYM, LD]
  rw [he] at h
  linarith only [h]

theorem smale_fp_lead_ne : smaleFpLead ≠ 0 := by
  intro h
  have hh := smale_fp_lead_size
  rw [h, norm_zero] at hh
  norm_num [LD] at hh

theorem smale_grid_coef (k : Fin PL.length) :
    smaleFpCoef k = (smaleGamma PL[k.1]).val*(2:ℂ)^74 := by
  let p := PL[k.1]
  let e := (smaleGridOffset p.px p.py OFF OFF).val
  have hh := smale_pole_tables p (smale_data_mem data_ok p (List.getElem_mem ..))
  have hl : (smaleLambda p).val*(2:ℂ)^46 = (smaleBeta p).val*e := by
    simpa only [show (T46:ℂ) = 2^46 by norm_num [T46]] using hh.1
  have hg : (smaleGamma p).val*(2:ℂ)^46 = (smaleLambda p).val*e := by
    simpa only [show (T46:ℂ) = 2^46 by norm_num [T46]] using hh.2.1
  have hp : smalePoleGrid k = e := by
    dsimp only [smalePoleGrid,e]
    rw [smale_offset_val]
    rfl
  rw [smaleFpCoef,hp]
  change (smaleBeta p).val/(2:ℂ)^18*e^2=(smaleGamma p).val*2^74
  calc
    _ = ((smaleBeta p).val*e)*e/(2:ℂ)^18 := by ring
    _ = ((smaleLambda p).val*e)*(2:ℂ)^28 := by rw [← hl]; ring
    _ = _ := by rw [← hg]; ring

theorem smale_fp_rational_scale (z : ℂ) (hz : ∀ k, z≠poleC k) :
    smaleFpRational (smaleScale z) = Fpfun z := by
  unfold smaleFpRational smaleFpLead Fpfun
  simp_rw [mul_sub, mul_one]
  rw [Finset.sum_sub_distrib, ← add_sub_assoc]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have h : smalePoleGrid k = smaleScale (poleC k) := (smale_scale_point (PL[k.1].px,PL[k.1].py)).symm
  rw [smaleFpCoef,h,smaleScale,smaleScale,← mul_sub]
  field_simp [sub_ne_zero.mpr (hz k)]

noncomputable def smaleSquaredFactors (s : Finset (Fin PL.length)) : ℂ[X] :=
  ∏ j ∈ s, (X-C (smalePoleGrid j))^2
noncomputable def smaleFpError : ℂ[X] :=
  ∑ k : Fin PL.length, C (smaleFpCoef k)*smaleSquaredFactors (Finset.univ.erase k)
noncomputable def smaleFpNum : ℂ[X] :=
  C smaleFpLead*smaleSquaredFactors Finset.univ-smaleFpError

theorem smale_squared_monic (s : Finset (Fin PL.length)) : (smaleSquaredFactors s).Monic :=
  monic_prod_of_monic _ _ (fun j _ => (monic_X_sub_C (smalePoleGrid j)).pow 2)

theorem smale_squared_degree (s : Finset (Fin PL.length)) :
    (smaleSquaredFactors s).degree = (↑(2*s.card):WithBot ℕ) := by
  rw [smaleSquaredFactors, degree_prod_of_monic s (fun j => (X-C (smalePoleGrid j))^2)
    (fun j _ => (monic_X_sub_C (smalePoleGrid j)).pow 2)]
  simp [degree_pow, nsmul_eq_mul, mul_comm]

set_option maxRecDepth 16384 in
theorem smale_fp_num_meta : smaleFpNum.degree = (WF.length:ℕ) ∧
    smaleFpNum.leadingCoeff = smaleFpLead := by
  let P := C smaleFpLead*smaleSquaredFactors Finset.univ
  have hd : P.degree = 102 := by
    rw [show P = _ from rfl, degree_C_mul smale_fp_lead_ne, smale_squared_degree,
      Finset.card_univ, Fintype.card_fin, lens_ok.2.1]
    rfl
  have hb : smaleFpError.degree ≤ 100 := by
    refine (degree_sum_le _ _).trans (Finset.sup_le fun k _ => ?_)
    by_cases h : smaleFpCoef k = 0
    · simp [h]
    · rw [degree_C_mul h,smale_squared_degree,Finset.card_erase_of_mem (Finset.mem_univ k),
        Finset.card_univ,Fintype.card_fin,lens_ok.2.1]
      decide
  have hlt : smaleFpError.degree < P.degree := hb.trans_lt (by rw [hd]; decide)
  have hl : P.leadingCoeff=smaleFpLead := (smale_squared_monic _).leadingCoeff_C_mul _
  have hc : (102:WithBot ℕ) = (WF.length:ℕ) := by rw [nodupF.2]; rfl
  exact ⟨(degree_sub_eq_left_of_degree_lt hlt).trans (hd.trans hc),
    (leadingCoeff_sub_of_degree_lt hlt).trans hl⟩

theorem smale_squared_eval_gen {ι : Type*} [Fintype ι] [DecidableEq ι] (p c : ι → ℂ) (a u : ℂ)
    (hu : ∀ k, u≠p k) :
    (C a*(∏ j, (X-C (p j))^2) - ∑ k, C (c k)*(∏ j ∈ Finset.univ.erase k, (X-C (p j))^2)).eval u =
      (a-∑ k, c k/(u-p k)^2) * ∏ j, (u-p j)^2 := by
  simp only [eval_sub,eval_finsetSum,eval_mul,eval_C,eval_prod,eval_pow,eval_X,sub_mul,Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.mul_prod_erase Finset.univ (fun j => (u-p j)^2) (Finset.mem_univ k)]
  field_simp [sub_ne_zero.mpr (hu k)]

set_option maxRecDepth 16384 in
theorem smale_fp_num_eval (u : ℂ) (hu : ∀ k, u≠smalePoleGrid k) :
    smaleFpNum.eval u = smaleFpRational u * ∏ j, (u-smalePoleGrid j)^2 := by
  unfold smaleFpNum smaleFpError smaleSquaredFactors smaleFpRational
  exact smale_squared_eval_gen smalePoleGrid smaleFpCoef smaleFpLead u hu

theorem smale_fp_final_arith (k d g pn u ah sep eta : ℝ) (hk : 0<k) (hd : 0<d)
    (hu : (k*u)^2≤ah^2)
    (hb : 102^2*ah^2*(pn^2*d)≤(eta^2*k^2)*(d*g^2)*sep) :
    102^2*(u*pn)^2 ≤ eta^2*g^2*sep := by
  have hh : 102^2*(k*u)^2*(pn^2*d) ≤ 102^2*ah^2*(pn^2*d) := by
    gcongr
  have h := hh.trans hb
  apply (mul_le_mul_iff_left₀ (mul_pos (sq_pos_of_pos hk) hd)).mp
  convert h using 1 <;> ring

theorem smale_fp_term_coef (w : ℕ × ℕ) (k : Fin PL.length) :
    smaleFpTerm w PL[k.1] = -((2:ℂ)^100*(smaleFpCoef k/(smaleGridPoint w-smalePoleGrid k)^2)) := by
  rw [smale_grid_coef]
  dsimp only [smaleFpTerm,smalePoleGrid]
  rw [show (KKF:ℂ)=2^174 by norm_num [KKF]]
  ring

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1000000 in
theorem smale_fpnode_radius (w : ℕ × ℕ) (h : fNodeOk w = true) :
    (102:ℝ)^2 * ‖smaleFpNum.eval (smaleGridPoint w)‖^2 ≤
    (ETA:ℝ)^2*‖smaleFpLead‖^2*(sepGo w.1 w.2 WF 1:ℝ) := by
  let rhs := RHSF*LD*sepGo w.1 w.2 WF 1
  let A : SmaleSigned := ⟨ONE2XP,ONE2XM,ONE2YP,ONE2YM⟩
  obtain ⟨B,pn,hf,hpn,_,hclear,herr⟩ := smale_fpnode_fold w PL rhs A 1 (Bool.and_eq_true_iff.mp h).1
  let ah := adiff B.plusRe B.minusRe + adiff B.plusIm B.minusIm + 102
  have hnat : 10404*(ah*ah)*(pn*pn*68719476736) ≤ RHSF*LD*sepGo w.1 w.2 WF 1 :=
    Nat.ble_eq.mp (Bool.and_eq_true_iff.mp hf).2
  have hne (i : Fin PL.length) : smaleGridPoint w ≠ smalePoleGrid i := by
    intro he
    have hh := smale_grid_norm w (PL[i.1].px,PL[i.1].py)
    change ‖smaleGridPoint w-smalePoleGrid i‖^2 = _ at hh
    rw [he, sub_self, norm_zero, zero_pow (by decide)] at hh
    exact (Nat.cast_pos.mpr (hclear _ (List.getElem_mem ..)) : (0:ℝ)<_).ne hh
  let u := smaleFpRational (smaleGridPoint w)
  have hsum : A.val + (PL.map (smaleFpTerm w)).sum = (2:ℂ)^100*u := by
    rw [← Fin.sum_univ_fun_getElem,show A.val=(2:ℂ)^100*smaleFpLead from smale_fp_base]
    simp_rw [smale_fp_term_coef]
    rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
    change _ = (2:ℂ)^100 * (smaleFpLead-_)
    ring
  rw [hsum, lens_ok.2.1] at herr
  have hr := norm_sub_norm_le ((2:ℂ)^100*u) B.val
  rw [norm_mul,norm_pow,Complex.norm_ofNat] at hr
  have hab : (2:ℝ)^100*‖u‖ ≤ (ah:ℝ) := by
    dsimp only [ah]; rw [Nat.cast_add]
    have hn := smale_signed_norm_le B
    norm_num1 at herr hr ⊢
    linarith only [herr,hr,hn]
  have hs := (sq_le_sq₀ (mul_nonneg (by positivity) (norm_nonneg u)) (Nat.cast_nonneg ah)).mpr hab
  have hden : ‖∏ j, (smaleGridPoint w-smalePoleGrid j)^2‖ = (pn:ℝ) := by
    rw [hpn,one_mul,← Fin.prod_univ_fun_getElem,Nat.cast_prod,norm_prod]
    apply Finset.prod_congr rfl
    intro i _
    rw [norm_pow]
    exact smale_grid_norm w (PL[i.1].px,PL[i.1].py)
  have hi : (102:ℝ)^2*(ah:ℝ)^2*((pn:ℝ)^2*2^36) ≤ (RHSF:ℝ)*LD*(sepGo w.1 w.2 WF 1:ℝ) := by
    exact_mod_cast (show 102^2*ah^2*(pn^2*2^36) ≤ RHSF*LD*sepGo w.1 w.2 WF 1 by
      simpa only [sq,Nat.reduceMul,Nat.reducePow] using hnat)
  have hscale : (RHSF:ℝ) = (ETA:ℝ)^2*((2:ℝ)^100)^2 := by norm_num [RHSF,ETA]
  rw [hscale,smale_fp_lead_size] at hi
  rw [smale_fp_num_eval _ hne,norm_mul,hden]
  exact smale_fp_final_arith _ _ _ _ _ _ _ _ (by positivity) (by positivity) hs hi

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1000000 in
theorem fp_ne_zero (z : ℂ) (hz : ‖qPoly.eval z‖≤1) : Fpfun z ≠ 0 := by
  intro hf
  have hp (k : Fin PL.length) : z≠poleC k := by
    rintro rfl
    exact (not_lt_of_ge hz) (pole_outside k)
  have hs (k : Fin PL.length) : smaleScale z ≠ smalePoleGrid k := by
    rw [show smalePoleGrid k = smaleScale (poleC k) from (smale_scale_point _).symm]
    exact fun h => hp k ((mul_right_inj' (by norm_num : (2:ℂ)^64 ≠ 0)).mp h)
  have hzero : smaleFpNum.eval (smaleScale z) = 0 := by
    rw [smale_fp_num_eval _ hs,smale_fp_rational_scale _ hp,hf,zero_mul]
  have hb (i : Fin WF.length) := smale_allF_mem nodesF_ok WF[i.1] (List.getElem_mem ..)
  obtain ⟨i,hi⟩ := smale_node_inclusion nodupF.1 smaleFpNum smaleFpLead smale_fp_lead_ne
    (smale_lagrange_degree WF _ _ smale_fp_lead_ne smale_fp_num_meta.1 smale_fp_num_meta.2)
    (fun i => by
      rw [show (WF.length:ℝ)=102 by exact_mod_cast nodupF.2]
      exact smale_fpnode_radius _ (hb i)) hzero
  exact (not_lt_of_ge hz) (qOut_sound (Bool.and_eq_true_iff.mp (hb i)).2 hi)

end OpenProofs.Lib.SmaleCert
