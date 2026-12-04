import OpenProofs.Lib.Erdos123Arcs
import Mathlib.Analysis.SpecificLimits.Normed

/-! Both frequency errors vanish even when only the single zero frequency is retained. -/

namespace OpenProofs.Lib.Erdos123Snug
open Filter Finset
open scoped Topology

theorem exponential_budget (G S : ℕ) (hG : 0 < G) {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1) :
    ∀ᶠ N : ℕ in atTop, let K := (G*N+2)^3
      (((2*S+1)*(S+1)*(4*K+5):ℕ):ℝ)*Real.exp (-c*N) +
        (((2*K+1)*2^(G*N):ℕ):ℝ)*Real.exp (-2*G*N) < 1 := by
  let L := ((G:ℝ)+2)^3
  let F := (2*(S:ℝ)+1)*(S+1)
  let B := F*(4*L+5)+2*L+1
  have ht : Tendsto (fun N : ℕ => (N:ℝ)^3*Real.exp (-c*N)) atTop (𝓝 0) := by
    have h := tendsto_pow_const_mul_const_pow_of_abs_lt_one 3 (r:=Real.exp (-c))
      (by rw [abs_of_pos (Real.exp_pos _),Real.exp_lt_one_iff]; linarith)
    simpa only [← Real.exp_nat_mul,mul_comm (↑_ : ℝ) (-c)] using h
  have htB : Tendsto (fun N : ℕ => B*((N:ℝ)^3*Real.exp (-c*N))) atTop (𝓝 0) := by
    simpa only [mul_zero] using ht.const_mul B
  filter_upwards [htB.eventually_lt_const (by norm_num : (0:ℝ) < 1),eventually_ge_atTop 1] with N hn hN
  let K := (G*N+2)^3
  change (((2*S+1)*(S+1)*(4*K+5):ℕ):ℝ)*_ + (((2*K+1)*2^(G*N):ℕ):ℝ)*_ < 1
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hN3 : (1:ℝ) ≤ (N:ℝ)^3 := one_le_pow₀ hN'
  have hK : (K:ℝ) ≤ L*N^3 := by
    dsimp [K,L]; push_cast; rw [← mul_pow]; gcongr; linarith
  have hGN : (N:ℝ) ≤ (G:ℝ)*N := by
    have h : (1:ℝ) ≤ G := by exact_mod_cast hG
    simpa using mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) N)
  have hpow : (2:ℝ)^(G*N) ≤ Real.exp ((G:ℝ)*N) := by
    have hh : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    have hr := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hh (G*N)
    simpa only [← Real.exp_nat_mul,Nat.cast_mul,mul_one] using hr
  have hfast : (2:ℝ)^(G*N)*Real.exp (-2*G*N) ≤ Real.exp (-c*N) := by
    calc
      _ ≤ Real.exp ((G:ℝ)*N)*Real.exp (-2*G*N) := by gcongr
      _ = Real.exp (-(G:ℝ)*N) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := by apply Real.exp_le_exp.mpr; linarith [mul_le_mul_of_nonneg_right hc' (Nat.cast_nonneg (α:=ℝ) N)]
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hcoef : F*(4*(K:ℝ)+5)+(2*K+1) ≤ B*N^3 := by
    have hf := mul_le_mul_of_nonneg_left (show 4*(K:ℝ)+5 ≤ (4*L+5)*N^3 by linarith) hF
    dsimp [B]; linarith
  push_cast
  change F*(4*(K:ℝ)+5)*Real.exp (-c*N) + (2*(K:ℝ)+1)*2^(G*N)*Real.exp (-2*G*N) < 1
  rw [mul_assoc (2*(K:ℝ)+1)]
  calc
    _ ≤ (F*(4*(K:ℝ)+5)+(2*K+1))*Real.exp (-c*N) := by
      conv_rhs => rw [add_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hfast (show 0 ≤ 2*(K:ℝ)+1 by positivity))
    _ ≤ (B*N^3)*Real.exp (-c*N) := by gcongr
    _ < _ := by simpa only [mul_assoc] using hn

end OpenProofs.Lib.Erdos123Snug
