import OpenProofs.Lib.Erdos123Supply

/-! A long clean segment on one row suffices to extract a small rational denominator. -/

namespace OpenProofs.Lib.Erdos123Snug
open Finset Filter

theorem clean_fraction {ε α η : ℝ} {Y C D M R L T t : ℕ}
    (hsup : supplies ε C D) (he : ε ≤ 1) (hY : 0 < Y)
    (hM : 2*(M:ℝ)*η < 1) (hcap : 5^D ≤ M)
    (hrows : ∀ j < R, (C:ℝ)*(L+1) ≤ Real.log ((Y:ℝ)/5^j))
    (hslots : T*(t+1) ≤ L+1) (hbad : (bad ε Y α η).card < R*T) :
    ∃ Q : ℚ, smooth Q.den ∧ Q.den*2^t ≤ 2*Y ∧ |α-(Q:ℝ)| * Y < η := by
  classical
  by_contra hno
  let B := bad ε Y α η
  have h (j : ℕ) (hj : j ∈ range R) : T ≤ (fibre B 5 j).card := by
    let H := 5^j
    have hH : 0 < H := by dsimp [H]; positivity
    have hsm : smooth H := ⟨0,0,j,by simp [H]⟩
    have hZ : 0 < (Y:ℝ)/H := by positivity
    have hsize : (C:ℝ)*(L+1) ≤ Real.log ((Y:ℝ)/H) := by
      simpa [H] using hrows j (mem_range.mp hj)
    obtain ⟨P⟩ := hsup 5 2 3 (Or.inr (Or.inr ⟨rfl,rfl,rfl⟩)) L _ hZ hsize
    have hm := scaled_path (s:=5) (Or.inr (Or.inr ⟨rfl,rfl,rfl⟩)) he hH hsm P
    have hf : H.factorization 5 = j := by simp [H,(by decide : Nat.Prime 5).factorization_pow]
    apply block_witnesses (b:=t+1) (L:=L) (P:=fun i => H*P.value i) (by omega) ?_ hslots
    · intro a ha
      by_contra! hn
      have hg (i : ℕ) (hai : a ≤ i) (hi : i ≤ a+t) : distInt (α*(H*P.value i:ℕ)) < η := by
        have hi' := hm i (by omega)
        have hn' := hn i hai (by omega)
        dsimp [fibre,B,bad] at hn'
        simp only [mem_filter,hi'.1,hi'.2,hf,true_and,and_true,not_le] at hn'
        exact hn'
      have ht : a+t ≤ L := by omega
      have hfrac := P.same_fraction (by decide) (by decide) hH ((Nat.pow_le_pow_left (by decide : 2 ≤ 5) D).trans hcap)
        ((Nat.pow_le_pow_left (by decide : 3 ≤ 5) D).trans hcap) hM ht hg
      let x := H*P.value a
      have hxb := (band_mem he).mp (hm a (by omega)).1
      have hx : x ≤ 2*Y := by
        exact_mod_cast hxb.2.2.le.trans (show (1+ε)*(Y:ℝ) ≤ 2*Y by gcongr; linarith)
      have hxpos : 0 < x := hY.trans_le hxb.2.1
      apply hno
      exact ⟨nearestFrac α x, smooth_divisor hxb.1 (nearestFrac_den_dvd α x),
        (P.den_bound (by decide) (by decide) (by decide) hH ht hfrac).trans hx,
        nearest_close hxpos hxb.2.1 (hg a le_rfl (by omega))⟩
    · intro i hi k hk hEq
      exact P.inj (by decide) (by decide) (by decide) hi hk (Nat.eq_of_mul_eq_mul_left hH hEq)
  have hh := (sum_le_sum h).trans (fibre_sum_le B 5 (range R))
  simp only [sum_const,card_range,nsmul_eq_mul] at hh
  exact (Nat.not_le_of_gt hbad) hh

theorem log_two_bounds : (1/2:ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ 1 := by
  constructor
  · have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    norm_num at this ⊢; linarith
  · linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem log_rows {C A n : ℕ} (_hC : 0 < C) (hA : 10*(C+1) ≤ A) (hn : 0 < n) :
    ∀ j < n, (C:ℝ)*(n+1) ≤ Real.log (((2^(A*n):ℕ):ℝ)/5^j) := by
  intro j hj
  push_cast
  rw [Real.log_div (by positivity) (by positivity),Real.log_pow,Real.log_pow]
  push_cast
  have ht := log_two_bounds.1
  have h5 : Real.log 5 ≤ 4 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 5)]
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h2 : (j:ℝ) ≤ n := by exact_mod_cast hj.le
  have h3 : 10*((C:ℝ)+1) ≤ A := by exact_mod_cast hA
  nlinarith [mul_le_mul_of_nonneg_left ht (mul_nonneg (Nat.cast_nonneg (α:=ℝ) A) (Nat.cast_nonneg (α:=ℝ) n)),
    mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg (α:=ℝ) n),
    mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg (α:=ℝ) j),
    mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α:=ℝ) C)]

theorem log_room {C N t Y s : ℕ} (hs : 0 < s) (hY : 0 < Y)
    (ht : 2*C*(N+1)+2 ≤ t) (hb : s*2^t ≤ 2*Y) :
    (C:ℝ)*(N+1) ≤ Real.log ((Y:ℝ)/s) := by
  have hb' : (s:ℝ)*2^t ≤ 2*(Y:ℝ) := by exact_mod_cast hb
  have hl := Real.log_le_log (show 0 < (s:ℝ)*2^t by positivity) hb'
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by norm_num) (by positivity),Real.log_pow] at hl
  rw [Real.log_div (by positivity) (by positivity)]
  have ht' : 2*(C:ℝ)*(N+1)+2 ≤ t := by exact_mod_cast ht
  linarith [mul_le_mul_of_nonneg_left log_two_bounds.1 (Nat.cast_nonneg (α:=ℝ) t), log_two_bounds.2]

end OpenProofs.Lib.Erdos123Snug
