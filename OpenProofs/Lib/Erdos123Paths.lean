import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.GCD.Basic

/-! Bounded steps between powers of two coprime bases in a narrow interval. -/

namespace OpenProofs.Lib.Erdos123Snug
open Finset Real

theorem log_nonresonance {p q : ℕ} (hp : 1 < p) (hq : 1 < q) (hc : p.Coprime q)
    {k : ℕ} (hk : 0 < k) (j : ℤ) :
    (k:ℝ)*(Real.log q / Real.log p) ≠ j := by
  have hp' : (1:ℝ) < p := by exact_mod_cast hp
  have hq' : (1:ℝ) < q := by exact_mod_cast hq
  have hP := Real.log_pos hp'
  have hQ := Real.log_pos hq'
  intro he
  have hj' : (0:ℝ) < j := by rw [← he]; positivity
  lift j to ℕ using (by exact_mod_cast hj'.le) with j
  have hr : Real.log ((q:ℝ)^k) = Real.log ((p:ℝ)^j) := by
    rw [Real.log_pow,Real.log_pow]
    push_cast at he
    field_simp at he
    linarith
  have hpow : q^k = p^j := by
    exact_mod_cast Real.log_injOn_pos (show 0 < (q:ℝ)^k by positivity)
      (show 0 < (p:ℝ)^j by positivity) hr
  have hd := dvd_pow_self q hk.ne'
  rw [hpow] at hd
  have hu := Nat.eq_one_of_dvd_coprimes (hc.pow_left j) hd (dvd_refl q)
  omega

theorem small_step (θ : ℝ) (hθ : ∀ k : ℕ, 0 < k → ∀ j : ℤ, (k:ℝ)*θ ≠ j)
    {δ : ℝ} (hδ : 0 < δ) : ∃ a b : ℤ, 0 < (a:ℝ)+b*θ ∧ (a:ℝ)+b*θ < δ := by
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hδ
  obtain ⟨k,hk,_,h⟩ := Real.exists_nat_abs_mul_sub_round_le θ (Nat.succ_pos n)
  let j := round ((k:ℝ)*θ)
  have hd : |(k:ℝ)*θ-j| < δ := by
    apply h.trans_lt
    apply lt_of_le_of_lt _ hn
    gcongr; norm_num
  have hp := abs_lt.mp hd
  rcases lt_or_gt_of_ne (hθ k hk j) with hl | hl
  · exact ⟨j,-(k:ℤ),by push_cast; linarith,by push_cast; linarith⟩
  · exact ⟨-j,k,by push_cast; linarith,by push_cast; linarith⟩

theorem bounded_net (θ : ℝ) (hθ : ∀ k : ℕ, 0 < k → ∀ j : ℤ, (k:ℝ)*θ ≠ j)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ B : ℕ, ∀ t : ℝ, ∃ a b : ℤ, |b| ≤ B ∧ t ≤ (a:ℝ)+b*θ ∧ (a:ℝ)+b*θ < t+δ := by
  obtain ⟨u,v,hd,hδ'⟩ := small_step θ hθ hδ
  let d := (u:ℝ)+v*θ
  change 0 < d at hd
  refine ⟨⌈1/d⌉₊ * v.natAbs, ?_⟩
  intro t
  let k := ⌈(t-⌊t⌋)/d⌉₊
  have hx : 0 ≤ t-⌊t⌋ := sub_nonneg.mpr (Int.floor_le t)
  have hx' : t-⌊t⌋ < 1 := by linarith [Int.lt_floor_add_one t]
  have hk : k ≤ ⌈1/d⌉₊ := Nat.ceil_mono (div_le_div_of_nonneg_right hx'.le hd.le)
  have hlo := (div_le_iff₀ hd).mp (Nat.le_ceil ((t-⌊t⌋)/d))
  have hhi := Nat.ceil_lt_add_one (div_nonneg hx hd.le)
  have hhigh : (k:ℝ)*d < t-⌊t⌋+d := by
    apply (lt_div_iff₀ hd).mp
    simpa only [k,add_div,div_self hd.ne'] using hhi
  refine ⟨⌊t⌋+(k:ℤ)*u,(k:ℤ)*v,?_,?_,?_⟩
  · rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg k),← Int.natCast_natAbs]
    exact_mod_cast Nat.mul_le_mul_right v.natAbs hk
  · change _ ≤ (k:ℝ)*d at hlo
    change t-(⌊t⌋:ℝ) ≤ (k:ℝ)*((u:ℝ)+v*θ) at hlo
    push_cast
    linarith
  · change (k:ℝ)*((u:ℝ)+v*θ) < t-(⌊t⌋:ℝ)+((u:ℝ)+v*θ) at hhigh
    push_cast
    linarith

structure StripPath (p q N : ℕ) (Z W : ℝ) (D : ℕ) where
  a : ℕ → ℕ
  b : ℕ → ℕ
  lower : ∀ i ≤ N, Z ≤ ((p^(a i)*q^(b i) : ℕ) : ℝ)
  upper : ∀ i ≤ N, ((p^(a i)*q^(b i) : ℕ) : ℝ) < W*Z
  a_step : ∀ i < N, a (i+1) < a i ∧ a i ≤ a (i+1)+D
  b_step : ∀ i < N, b i < b (i+1) ∧ b (i+1) ≤ b i+D

theorem path_exists {p q : ℕ} (hp : 1 < p) (hpq : p < q) (hc : p.Coprime q)
    {W : ℝ} (hW : 1 < W) :
    ∃ C D : ℕ, 0 < C ∧ 0 < D ∧ ∀ N : ℕ, ∀ Z : ℝ, 0 < Z →
      C*(N+1:ℝ) ≤ Real.log Z →
      Nonempty (StripPath p q N Z W D) := by
  have hp' : (1:ℝ) < p := by exact_mod_cast hp
  have hpq' : (p:ℝ) < q := by exact_mod_cast hpq
  have hP := Real.log_pos hp'
  have hQ := Real.log_pos (hp'.trans hpq')
  have pp : 0 < p := by omega
  have pq : 0 < q := by omega
  have ppr : (0:ℝ) < p := by exact_mod_cast pp
  have pqr : (0:ℝ) < q := by exact_mod_cast pq
  have hWr : 0 < W := by linarith
  let θ := Real.log q / Real.log p
  have hθ : 1 < θ := (one_lt_div hP).mpr ((Real.log_lt_log (by positivity) hpq'))
  let δ := min (Real.log W / Real.log p) (1/2)
  have hδ : 0 < δ := lt_min (div_pos (Real.log_pos hW) hP) (by norm_num)
  obtain ⟨B,net⟩ := bounded_net θ (fun _ hk j => log_nonresonance hp (hp.trans hpq) hc hk j) hδ
  let d : ℕ := 2*B+2
  let C := ⌈(d:ℝ)*Real.log q⌉₊ + 1
  let D := ⌈(2*(d:ℝ)+1)*θ+2⌉₊ + d + d + 1
  refine ⟨C,D,by dsimp [C]; omega,by dsimp [D]; omega,?_⟩
  intro N Z hZ hsize
  let H := Real.log Z / Real.log p
  choose A b hb hlo hhi using (fun i : ℕ => net (H-((i*d+B:ℕ):ℝ)*θ))
  let E (i : ℕ) : ℤ := (i*d+B:ℕ) + b i
  have hbnd (i : ℕ) : ((i*d:ℕ):ℤ) ≤ E i ∧ E i ≤ ((i*d+2*B:ℕ):ℤ) := by
    have h := abs_le.mp (hb i)
    dsimp [E]; omega
  have hE (i : ℕ) : 0 ≤ E i := (Int.natCast_nonneg _).trans (hbnd i).1
  have band (i : ℕ) : H ≤ (A i:ℝ)+(E i:ℝ)*θ ∧ (A i:ℝ)+(E i:ℝ)*θ < H+δ := by
    have h1 := hlo i
    have h2 := hhi i
    dsimp [E]; push_cast at *; constructor <;> linarith
  have pre (i : ℕ) (hi : i ≤ N) : 0 ≤ A i := by
    have hEq : θ * Real.log p = Real.log q := div_mul_cancel₀ _ hP.ne'
    have hb' := (hbnd i).2
    have hbound : E i ≤ ((N+1)*d : ℕ) := by
      have := Nat.mul_le_mul_right d hi
      dsimp [d] at *; push_cast at *; nlinarith
    have h1 : (E i:ℝ)*θ ≤ ((N:ℝ)+1)*d*θ := by
      gcongr
      exact_mod_cast hbound
    have h2 : (d:ℝ)*Real.log q ≤ C := by
      exact (Nat.le_ceil _).trans (by dsimp [C]; push_cast; linarith)
    have h3 : ((N:ℝ)+1)*d*θ ≤ H := by
      apply (le_div_iff₀ hP).2
      calc
        _ = ((N:ℝ)+1)*((d:ℝ)*Real.log q) := by rw [←hEq]; ring
        _ ≤ ((N:ℝ)+1)*C := by gcongr
        _ ≤ _ := by linarith
    have h4 := (band i).1
    exact_mod_cast (show 0 ≤ (A i:ℝ) by linarith)
  have steep (i : ℕ) : 2 ≤ E (i+1)-E i ∧ E (i+1)-E i ≤ 2*d := by
    have h1 := hbnd i
    have h2 := hbnd (i+1)
    simp only [Nat.add_mul,one_mul] at h2
    dsimp [d] at *; push_cast at *; omega
  let a := fun i => (A i).toNat
  let e := fun i => (E i).toNat
  have hlog (i : ℕ) (hi : i ≤ N) :
      Real.log (((p^(a i)*q^(e i):ℕ):ℝ)) = ((A i:ℝ)+(E i:ℝ)*θ)*Real.log p := by
    have h1 : (a i:ℝ) = (A i:ℝ) := by exact_mod_cast Int.toNat_of_nonneg (pre i hi)
    have h2 : (e i:ℝ) = (E i:ℝ) := by exact_mod_cast Int.toNat_of_nonneg (hE i)
    push_cast
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,h1,h2]
    dsimp [θ]; field_simp
  refine ⟨⟨a,e,?_,?_,?_,?_⟩⟩
  · intro i hi
    apply (Real.log_le_log_iff hZ (by positivity)).mp
    rw [hlog i hi]
    exact (div_le_iff₀ hP).mp (band i).1
  · intro i hi
    apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
    rw [hlog i hi,Real.log_mul (by positivity) hZ.ne']
    have h1 := mul_lt_mul_of_pos_right (band i).2 hP
    have h2 := (le_div_iff₀ hP).mp (min_le_left (Real.log W / Real.log p) (1/2))
    dsimp [H] at h1
    rw [add_mul _ δ,div_mul_cancel₀ _ hP.ne'] at h1
    change δ * Real.log p ≤ Real.log W at h2
    linarith
  · intro i hi
    have h1 := band i
    have h2 := band (i+1)
    have hs := steep i
    have hS : (2:ℝ) ≤ (E (i+1):ℝ)-E i := by exact_mod_cast hs.1
    have hT : (E (i+1):ℝ)-E i ≤ 2*d := by exact_mod_cast hs.2
    have hδ' : δ ≤ 1/2 := min_le_right _ _
    have hD : (2*(d:ℝ)+1)*θ+2 ≤ D := (Nat.le_ceil _).trans (by dsimp [D]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) d])
    have ha : (A (i+1):ℝ) < (A i:ℝ) := by nlinarith [mul_le_mul_of_nonneg_right hS (by linarith : 0 ≤ θ)]
    have ha' : (A i:ℝ) ≤ (A (i+1):ℝ)+D := by nlinarith [mul_le_mul_of_nonneg_right hT (by linarith : 0 ≤ θ)]
    have hA := Int.toNat_of_nonneg (pre i hi.le)
    have hA' := Int.toNat_of_nonneg (pre (i+1) hi)
    dsimp [a]; have : A (i+1) < A i := by exact_mod_cast ha
    have : A i ≤ A (i+1)+D := by exact_mod_cast ha'
    omega
  · intro i hi
    have hs := steep i
    have h1 := Int.toNat_of_nonneg (hE i)
    have h2 := Int.toNat_of_nonneg (hE (i+1))
    have hD : 2*d ≤ D := by dsimp [D]; omega
    dsimp [e]; omega

end OpenProofs.Lib.Erdos123Snug
