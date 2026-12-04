import OpenProofs.Lib.Erdos123Reduction
import OpenProofs.Lib.Erdos123Fourier

/-! Consecutive points with small rounding errors have exactly proportional rounded values. -/

namespace OpenProofs.Lib.Erdos123Snug
open Finset

theorem rounded_edge {α η : ℝ} {x y u v M : ℕ}
    (hxy : u*x = v*y) (hu : u ≤ M) (hv : v ≤ M) (hM : 2*(M:ℝ)*η < 1)
    (hx : distInt (α*x) < η) (hy : distInt (α*y) < η) :
    (u:ℤ)*round (α*x) = (v:ℤ)*round (α*y) := by
  have hx' := abs_lt.mp hx
  have hy' := abs_lt.mp hy
  have he : (u:ℝ)*(α*x) = v*(α*y) := by
    have ht : (u:ℝ)*x = v*y := by exact_mod_cast hxy
    linear_combination α*ht
  have hη : 0 < η := (abs_nonneg _).trans_lt hx
  have hb1 := mul_le_mul_of_nonneg_right (show (u:ℝ) ≤ M by exact_mod_cast hu) hη.le
  have hb2 := mul_le_mul_of_nonneg_right (show (v:ℝ) ≤ M by exact_mod_cast hv) hη.le
  have h1 := mul_le_mul_of_nonneg_left hx'.1.le (Nat.cast_nonneg (α:=ℝ) u)
  have h2 := mul_le_mul_of_nonneg_left hx'.2.le (Nat.cast_nonneg (α:=ℝ) u)
  have h3 := mul_le_mul_of_nonneg_left hy'.1.le (Nat.cast_nonneg (α:=ℝ) v)
  have h4 := mul_le_mul_of_nonneg_left hy'.2.le (Nat.cast_nonneg (α:=ℝ) v)
  have hlow : (-1:ℤ) < (u:ℤ)*round (α*x)-(v:ℤ)*round (α*y) := by exact_mod_cast
    (show (-1:ℝ) < (u:ℝ)*round (α*x)-(v:ℝ)*round (α*y) by linarith)
  have hhi : (u:ℤ)*round (α*x)-(v:ℤ)*round (α*y) < 1 := by exact_mod_cast
    (show (u:ℝ)*round (α*x)-(v:ℝ)*round (α*y) < 1 by linarith)
  omega

theorem StripPath.exponents {p q N D : ℕ} {Z W : ℝ} (P : StripPath p q N Z W D)
    {i t : ℕ} (ht : i+t ≤ N) :
    P.a (i+t)+t ≤ P.a i ∧ P.b i+t ≤ P.b (i+t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h := ih (by omega)
    have ha := (P.a_step (i+t) (by omega)).1
    have hb := (P.b_step (i+t) (by omega)).1
    simp only [← Nat.add_assoc] at *
    omega

theorem StripPath.factor_ends {p q N D : ℕ} {Z W : ℝ} (P : StripPath p q N Z W D)
    {i t : ℕ} (ht : i+t ≤ N) :
    ∃ c, P.value i = c*p^(P.a i-P.a (i+t)) ∧
      P.value (i+t) = c*q^(P.b (i+t)-P.b i) := by
  have h := P.exponents ht
  refine ⟨p^P.a (i+t)*q^P.b i,?_,?_⟩
  · dsimp [value]
    conv_lhs => rw [show P.a i = P.a (i+t) + (P.a i-P.a (i+t)) by omega,pow_add]
    ring
  · dsimp [value]
    conv_lhs => rw [show P.b (i+t) = P.b i + (P.b (i+t)-P.b i) by omega,pow_add]
    ring

noncomputable def nearestFrac (α : ℝ) (x : ℕ) : ℚ := Rat.divInt (round (α*x)) (x:ℤ)

theorem nearestFrac_den_dvd (α : ℝ) (x : ℕ) : (nearestFrac α x).den ∣ x :=
  Int.natCast_dvd_natCast.mp (Rat.den_dvd _ _)

theorem StripPath.same_fraction {p q N D H M : ℕ} {Z W α η : ℝ}
    (P : StripPath p q N Z W D) (hp : 0 < p) (hq : 0 < q) (hH : 0 < H)
    (hP : p^D ≤ M) (hQ : q^D ≤ M) (hM : 2*(M:ℝ)*η < 1)
    {i t : ℕ} (ht : i+t ≤ N)
    (hg : ∀ j, i ≤ j → j ≤ i+t → distInt (α*(H*P.value j:ℕ)) < η) :
    nearestFrac α (H*P.value i) = nearestFrac α (H*P.value (i+t)) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hN : i+t < N := by omega
    have hprev := ih hN.le (fun j ha hb => hg j ha (by omega))
    rw [hprev]
    let j := i+t
    change nearestFrac α (H*P.value j) = nearestFrac α (H*P.value (j+1))
    let u := q^(P.b (j+1)-P.b j)
    let v := p^(P.a j-P.a (j+1))
    have hu : u ≤ M := (Nat.pow_le_pow_right hq (by have := (P.b_step j hN).2; omega)).trans hQ
    have hv : v ≤ M := (Nat.pow_le_pow_right hp (by have := (P.a_step j hN).2; omega)).trans hP
    obtain ⟨c,hx,hy⟩ := P.factor_ends (i:=j) (t:=1) (by omega)
    have hxy : u*(H*P.value j) = v*(H*P.value (j+1)) := by rw [hx,hy]; dsimp [u,v]; ring
    have hr := rounded_edge hxy hu hv hM (hg j (by dsimp [j]; omega) (by omega))
      (hg (j+1) (by dsimp [j]; omega) (by omega))
    have hxp : 0 < H*P.value j := by dsimp [value]; positivity
    have hyp : 0 < H*P.value (j+1) := by dsimp [value]; positivity
    have hup : 0 < u := Nat.pow_pos hq
    rw [nearestFrac,nearestFrac,Rat.divInt_eq_div,Rat.divInt_eq_div]
    apply (div_eq_div_iff (by exact_mod_cast hxp.ne') (by exact_mod_cast hyp.ne')).mpr
    push_cast
    have hxy' : (u:ℚ)*(H*P.value j) = v*(H*P.value (j+1)) := by exact_mod_cast hxy
    have hr' : (u:ℚ)*round (α*(H*P.value j:ℕ)) =
      v*round (α*(H*P.value (j+1):ℕ)) := by exact_mod_cast hr
    apply (mul_right_inj' (show (u:ℚ) ≠ 0 by exact_mod_cast hup.ne')).mp
    linear_combination (norm := (simp only [Nat.cast_mul, mul_assoc]; ring)) (H*P.value (j+1):ℚ)*hr' - (round (α*(H*P.value (j+1):ℕ)):ℚ)*hxy'

theorem StripPath.den_bound {p q N D H : ℕ} {Z W α : ℝ} (P : StripPath p q N Z W D)
    (hp : 1 < p) (hq : 0 < q) (hc : p.Coprime q) (hH : 0 < H)
    {i t : ℕ} (ht : i+t ≤ N) (he :
      nearestFrac α (H*P.value i) = nearestFrac α (H*P.value (i+t))) :
    (nearestFrac α (H*P.value i)).den*p^t ≤ H*P.value i := by
  let Q := nearestFrac α (H*P.value i)
  have h1 : Q.den ∣ H*P.value i := nearestFrac_den_dvd _ _
  have h2 : Q.den ∣ H*P.value (i+t) := by
    change (nearestFrac α (H*P.value i)).den ∣ _
    rw [he]; exact nearestFrac_den_dvd _ _
  obtain ⟨c,hx,hy⟩ := P.factor_ends ht
  have hcd := Nat.dvd_gcd h1 h2
  rw [hx,hy,← Nat.mul_assoc,← Nat.mul_assoc,Nat.gcd_mul_left] at hcd
  have hcop := (hc.pow_left (P.a i-P.a (i+t))).pow_right (P.b (i+t)-P.b i)
  rw [hcop.gcd_eq_one,mul_one] at hcd
  have hcp : c ≠ 0 := by
    rintro rfl
    have hpos : 0 < P.value i := by dsimp [value]; positivity
    simp_all
  have hle := Nat.le_of_dvd (Nat.mul_pos hH (Nat.pos_of_ne_zero hcp)) hcd
  change Q.den*p^t ≤ H*P.value i
  conv_rhs => rw [hx,← Nat.mul_assoc]
  apply Nat.mul_le_mul hle
  exact Nat.pow_le_pow_right (by omega) (by have := P.exponents ht; omega)

theorem StripPath.run_bound {p q N D : ℕ} {Z W : ℝ} (P : StripPath p q N Z W D)
    (hp : 1 < p) (hq : 0 < q) (hc : p.Coprime q) {i t : ℕ}
    (ht : i+t ≤ N) {w w' : ℤ} (hw : w ≠ 0)
    (hprop : (P.value (i+t):ℤ)*w = (P.value i:ℤ)*w') :
    p^t ≤ w.natAbs := by
  have he := congrArg Int.natAbs hprop
  simp only [Int.natAbs_mul, Int.natAbs_natCast] at he
  obtain ⟨c,hx,hy⟩ := P.factor_ends ht
  have hcp : c ≠ 0 := by
    rintro rfl
    have hpos : 0 < P.value i := by dsimp [value]; positivity
    simp_all
  rw [hx,hy,Nat.mul_assoc,Nat.mul_assoc] at he
  have hr := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hcp) he
  have hcop := (hc.pow_left (P.a i-P.a (i+t))).pow_right (P.b (i+t)-P.b i)
  have hdiv := hcop.dvd_of_dvd_mul_left (show p^(P.a i-P.a (i+t)) ∣ _ from ⟨_,hr⟩)
  exact (Nat.pow_le_pow_right (by omega) (by have := P.exponents ht; omega)).trans
    (Nat.le_of_dvd (Int.natAbs_pos.mpr hw) hdiv)

end OpenProofs.Lib.Erdos123Snug
