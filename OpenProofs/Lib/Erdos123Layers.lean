import OpenProofs.Lib.Erdos123Rigidity

/-! At depth m a run of good points has fewer than 3m edges. -/

namespace OpenProofs.Lib.Erdos123Snug
open Finset

theorem smooth_divisor {x y : ℕ} (hy : smooth y) (hd : x ∣ y) : smooth x := by
  obtain ⟨i,j,k,rfl⟩ := hy
  obtain ⟨ab,c,hab,hc,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
  obtain ⟨a,b,ha,hb,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hab
  obtain ⟨i',_,rfl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 2)).mp ha
  obtain ⟨j',_,rfl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp hb
  obtain ⟨k',_,rfl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 5)).mp hc
  exact ⟨i',j',k',rfl⟩

theorem nearest_close {α η : ℝ} {Y x : ℕ} (hx : 0 < x) (hY : Y ≤ x)
    (hg : distInt (α*x) < η) : |α-(nearestFrac α x : ℚ)| *Y < η := by
  rw [nearestFrac,Rat.cast_divInt_of_ne_zero _ (b:=(x:ℤ)) (by exact_mod_cast hx.ne' : ((x:ℤ):ℝ) ≠ 0),Int.cast_natCast]
  have he : (α - (round (α*x):ℝ)/x)*x = α*x - round (α*x) := by field_simp
  unfold distInt at hg
  rw [← he,abs_mul,abs_of_pos (by exact_mod_cast hx : (0:ℝ) < x)] at hg
  apply lt_of_le_of_lt _ hg
  gcongr

theorem layer_error {α η : ℝ} {H d z : ℕ} {r : ℤ} (hH : 0 < H) (hd : 0 < d)
    (hg : distInt (α*(H*z:ℕ)) < η)
    (hnear : |α-(r:ℝ)/((H*d:ℕ):ℝ)| *((H*z:ℕ):ℝ) ≤ 2*η) :
    (Int.natAbs (r*(z:ℤ) - (d:ℤ)*round (α*(H*z:ℕ))) : ℝ) < 3*η*d := by
  let x := ((H*z:ℕ):ℝ)
  let a := (r:ℝ)/((H*d:ℕ):ℝ)
  have hX : 0 ≤ x := Nat.cast_nonneg _
  change |α-a| *x ≤ 2*η at hnear
  change |α*x-round (α*x)| < η at hg
  have h1 : |(a-α)*x| ≤ 2*η := by rwa [abs_mul,abs_sub_comm,abs_of_nonneg hX]
  have hz : a*x*(d:ℝ) = r*z := by dsimp [a,x]; push_cast; field_simp
  have he : (r:ℝ)*z-d*round (α*x) = ((a-α)*x + (α*x-round (α*x)))*d := by linarith
  rw [show (Int.natAbs (r*(z:ℤ) - (d:ℤ)*round (α*(H*z:ℕ))) : ℝ) =
      |(r:ℝ)*z-d*round (α*x)| by simp only [Nat.cast_natAbs,Int.cast_abs,Int.cast_sub,Int.cast_mul,Int.cast_natCast]; rfl]
  rw [he,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) d)]
  apply mul_lt_mul_of_pos_right _ (by exact_mod_cast hd)
  linarith [abs_add_le ((a-α)*x) (α*x-round (α*x))]

theorem StripPath.layer_run {p q N D H M d : ℕ} {r : ℤ} {Z W α η : ℝ}
    (P : StripPath p q N Z W D) (hp : 1 < p) (hq : 0 < q) (hc : p.Coprime q)
    (hH : 0 < H) (hd : 1 < d) (hP : p^D ≤ M) (hQ : q^D ≤ M)
    (hM : 2*(M:ℝ)*η < 1) (hη : 3*η ≤ 1)
    {i t : ℕ} (ht : i+t ≤ N) (hcop : d.Coprime (r.natAbs * P.value i))
    (hg : ∀ j, i ≤ j → j ≤ i+t → distInt (α*(H*P.value j:ℕ)) < η)
    (hne : |α-(r:ℝ)/((H*d:ℕ):ℝ)| *((H*P.value i:ℕ):ℝ) ≤ 2*η) : p^t < d := by
  let m := fun j => round (α*(H*P.value j:ℕ))
  let w := fun j => r*(P.value j:ℤ) - d*m j
  have hi := hg i le_rfl (by omega)
  have hb := layer_error hH (by omega : 0 < d) hi hne
  have hwb : (w i).natAbs < d := by
    change ((w i).natAbs : ℝ) < 3*η*d at hb
    have hh : 3*η*(d:ℝ) ≤ d := by linarith [mul_le_mul_of_nonneg_right hη (Nat.cast_nonneg (α:=ℝ) d)]
    exact_mod_cast hb.trans_le hh
  have hw : w i ≠ 0 := by
    intro h
    have hr : r*(P.value i:ℤ) = d*m i := sub_eq_zero.mp h
    have hab := congrArg Int.natAbs hr
    simp only [Int.natAbs_mul,Int.natAbs_natCast] at hab
    have h := Nat.eq_one_of_dvd_coprimes hcop (dvd_refl d) ⟨_,hab⟩
    omega
  have he := P.same_fraction (by omega) hq hH hP hQ hM ht hg
  have hz (j : ℕ) : 0 < H*P.value j := by dsimp [value]; positivity
  have eqm := (Rat.divInt_eq_divInt_iff (by exact_mod_cast (hz i).ne')
    (by exact_mod_cast (hz (i+t)).ne')).mp he
  change m i * ((H*P.value (i+t) : ℕ):ℤ) = m (i+t)*((H*P.value i : ℕ):ℤ) at eqm
  push_cast only [Nat.cast_mul] at eqm
  have hlinear : m i*(P.value (i+t):ℤ) = m (i+t)*(P.value i:ℤ) := by
    apply (mul_right_inj' (show (H:ℤ) ≠ 0 by exact_mod_cast hH.ne')).mp
    linarith only [eqm]
  have hprop : (P.value (i+t):ℤ)*w i = (P.value i:ℤ)*w (i+t) := by
    dsimp [w]
    linear_combination -(d:ℤ)*hlinear
  exact (P.run_bound hp hq hc ht hw hprop).trans_lt hwb

theorem length_contradiction {p s m : ℕ} (hp : 2 ≤ p) (hs : s ≤ 5) :
    ¬ p^(3*m) < s^m := by
  rw [pow_mul]
  have h : s ≤ p^3 := by nlinarith [Nat.pow_le_pow_left hp 3]
  exact not_lt_of_ge (Nat.pow_le_pow_left h m)

theorem block_witnesses {T L b : ℕ} (_hb : 0 < b)
    {P : ℕ → ℕ} (hP : Set.InjOn P (Set.Iic L)) {B : Finset ℕ}
    (hw : T*b ≤ L+1)
    (hbad : ∀ a, a+b ≤ L+1 → ∃ i, a ≤ i ∧ i < a+b ∧ P i ∈ B) :
    T ≤ B.card := by
  classical
  have h (j : Fin T) : ∃ i, (j:ℕ)*b ≤ i ∧ i < ((j:ℕ)+1)*b ∧ P i ∈ B := by
    have h' := Nat.mul_le_mul_right b j.isLt
    rw [Nat.succ_mul] at h'
    simpa only [Nat.add_mul,one_mul] using hbad ((j:ℕ)*b) (by omega)
  choose f hf using h
  let g := fun j : Fin T => P (f j)
  have hginj : Function.Injective g := by
    intro j k he
    have hbnd (j : Fin T) : f j ≤ L := by exact Nat.le_of_lt_succ (((hf j).2.1.trans_le (Nat.mul_le_mul_right b j.isLt)).trans_le hw)
    have hfEq := hP (hbnd j) (hbnd k) he
    apply Fin.ext
    rcases lt_trichotomy (j:ℕ) k with hlt|hEq|hlt
    · have h1 := Nat.mul_le_mul_right b hlt
      exact False.elim ((hf j).2.1.not_ge (h1.trans ((hf k).1.trans_eq hfEq.symm)))
    · exact hEq
    · have h1 := Nat.mul_le_mul_right b hlt
      exact False.elim ((hf k).2.1.not_ge (h1.trans ((hf j).1.trans_eq hfEq)))
  have hcard := card_le_card (show (univ.image g) ⊆ B by
    intro x hx; obtain ⟨j,_,rfl⟩ := mem_image.mp hx; exact (hf j).2.2)
  simpa only [card_image_of_injective _ hginj, card_univ, Fintype.card_fin] using hcard

end OpenProofs.Lib.Erdos123Snug
