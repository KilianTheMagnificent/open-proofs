import OpenProofs.Lib.Erdos123Supply

/-! Summing the disjoint layers bounds the denominator independently of the scale. -/

namespace OpenProofs.Lib.Erdos123Snug
open Finset Filter

theorem large_factor {s U : ℕ} (hs : smooth s) (h : 30^U < s) :
    ∃ v p q, triad v p q ∧ U < s.factorization v := by
  obtain ⟨i,j,k,rfl⟩ := hs
  have hfac (v : ℕ) : (2^i*3^j*5^k).factorization v =
      (if v=2 then i else 0)+(if v=3 then j else 0)+(if v=5 then k else 0) := by
    simp only [Nat.factorization_mul (by positivity : 2^i*3^j ≠ 0) (by positivity : 5^k ≠ 0),
      Nat.factorization_mul (by positivity : 2^i ≠ 0) (by positivity : 3^j ≠ 0),
      Finsupp.add_apply,(by decide : Nat.Prime 2).factorization_pow,
      (by decide : Nat.Prime 3).factorization_pow,(by decide : Nat.Prime 5).factorization_pow,
      Finsupp.single_apply,eq_comm]
  by_cases hi : U < i
  · exact ⟨2,3,5,Or.inl ⟨rfl,rfl,rfl⟩,by rw [hfac]; simpa using hi⟩
  by_cases hj : U < j
  · exact ⟨3,2,5,Or.inr (Or.inl ⟨rfl,rfl,rfl⟩),by rw [hfac]; simpa using hj⟩
  have hk : U < k := by
    by_contra! hf
    have hh : 2^i*3^j*5^k ≤ 2^U*3^U*5^U := by gcongr <;> omega
    rw [← mul_pow,← mul_pow] at hh
    exact (not_lt_of_ge hh) h
  exact ⟨5,2,3,Or.inr (Or.inr ⟨rfl,rfl,rfl⟩),by rw [hfac]; simpa using hk⟩

theorem sum_layers {ε α η : ℝ} {Y N C D M v p q U : ℕ} {Q : ℚ}
    (ht : triad v p q) (hsup : supplies ε C D) (he : ε ≤ 1) (hY : 0 < Y)
    (hη : 0 ≤ η) (hη1 : 3*η ≤ 1) (hM : 2*(M:ℝ)*η < 1) (hcap : 5^D ≤ M)
    (hden : smooth Q.den) (hval : U ≤ Q.den.factorization v)
    (hsize : (C:ℝ)*(N+1) ≤ Real.log ((Y:ℝ)/Q.den))
    (hnear : |α-(Q:ℝ)| * Y < η) :
    ∑ m ∈ range U, (N+1)/(3*(m+1)+1) ≤ (bad ε Y α η).card := by
  classical
  let f := fun m : ℕ => Q.den.factorization v-(m+1)
  have hv := (triad_info ht).1
  let B := bad ε Y α η
  have h (m : ℕ) (hm : m ∈ range U) : (N+1)/(3*(m+1)+1) ≤ (fibre B v (f m)).card := by
    have hm' : m+1 ≤ U := mem_range.mp hm
    have hpow := (hv.pow_dvd_iff_le_factorization Q.den_ne_zero).mpr (hm'.trans hval)
    let H := Q.den / v^(m+1)
    have hEq : H*v^(m+1) = Q.den := Nat.div_mul_cancel hpow
    have hH : 0 < H := Nat.div_pos (Nat.le_of_dvd Q.den_pos hpow) (Nat.pow_pos hv.pos)
    have hHD : H ∣ Q.den := Dvd.intro_left _ (by simpa [Nat.mul_comm] using hEq)
    have hZ : 0 < (Y:ℝ)/H := by positivity
    have hZ' : (Y:ℝ)/Q.den ≤ (Y:ℝ)/H := by
      gcongr
      exact_mod_cast Nat.le_of_dvd Q.den_pos hHD
    obtain ⟨P⟩ := hsup v p q ht N _ hZ (hsize.trans (Real.log_le_log (by positivity) hZ'))
    have hfac : H.factorization v = f m := by
      dsimp [H,f]; rw [Nat.factorization_div hpow,hv.factorization_pow]; simp
    have hcop := Q.reduced.symm.coprime_dvd_left ((dvd_pow_self v (Nat.succ_ne_zero m)).trans hpow)
    rw [← hfac]
    apply tight_layer ht he hH (smooth_divisor hden hHD) P hM hη hη1 hcap (by omega) hcop
    rw [hEq,← Rat.cast_def]
    exact hnear
  apply (sum_le_sum h).trans
  have hImage := fibre_sum_le B v ((range U).image f)
  rw [sum_image] at hImage
  · exact hImage
  · intro a ha b hb heq
    have ha' := mem_range.mp ha; have hb' := mem_range.mp hb; dsimp [f] at heq; omega

theorem harmonic_budget (K : ℕ) : ∃ U : ℕ, ∀ N ≥ U,
    K*N < ∑ m ∈ range U, (N+1)/(3*(m+1)+1) := by
  obtain ⟨U,hU⟩ := (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually_ge_atTop
    (4*((K:ℝ)+2))).exists
  refine ⟨U,?_⟩
  intro N hN
  let f := fun m : ℕ => (N+1)/(3*(m+1)+1)
  have h (m : ℕ) : ((N:ℝ)+1)/4 * (1/((m:ℝ)+1)) ≤ (f m:ℝ)+1 := by
    have hd : 0 < 3*(m+1)+1 := by omega
    have hlt := Nat.lt_mul_div_succ (N+1) hd
    change N+1 < (3*(m+1)+1)*(f m + 1) at hlt
    have hreal : (N:ℝ)+1 < (3*((m:ℝ)+1)+1)*((f m:ℝ)+1) := by exact_mod_cast hlt
    rw [mul_one_div,div_le_iff₀ (by positivity)]
    nlinarith [Nat.cast_nonneg (α:=ℝ) m, Nat.cast_nonneg (α:=ℝ) (f m),
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) (Nat.cast_nonneg (α:=ℝ) (f m))]
  have htotal := sum_le_sum (s:=range U) (fun m _ => h m)
  rw [← mul_sum,sum_add_distrib] at htotal
  simp only [sum_const,card_range,nsmul_eq_mul,mul_one,← Nat.cast_sum] at htotal
  change 4*((K:ℝ)+2) ≤ ∑ i ∈ range U, (1 / ((i:ℝ)+1)) at hU
  have hbig := mul_le_mul_of_nonneg_left hU (show 0 ≤ ((N:ℝ)+1)/4 by positivity)
  have hN' : (U:ℝ) ≤ N := by exact_mod_cast hN
  change K*N < ∑ m ∈ range U, f m
  exact_mod_cast (show (K:ℝ)*N < ((∑ m ∈ range U, f m : ℕ):ℝ) by linarith)

theorem denominator_and_decay {ε α η : ℝ} {Y N C D M U K : ℕ} {Q : ℚ}
    (hsup : supplies ε C D) (he : ε ≤ 1) (hY : 0 < Y) (hη : 0 ≤ η)
    (hη1 : 3*η ≤ 1) (hM : 2*(M:ℝ)*η < 1) (hcap : 5^D ≤ M)
    (hden : smooth Q.den) (hsize : (C:ℝ)*(N+1) ≤ Real.log ((Y:ℝ)/Q.den))
    (hnear : |α-(Q:ℝ)| * Y < η) (hB : (bad ε Y α η).card ≤ K*N)
    (hlarge : K*N < ∑ m ∈ range U, (N+1)/(3*(m+1)+1)) :
    Q.den ≤ 30^U ∧ (Q.den ≠ 1 → (N+1)/4 ≤ (bad ε Y α η).card) := by
  constructor
  · by_contra! h
    obtain ⟨v,p,q,ht,hv⟩ := large_factor hden h
    exact (hlarge.trans_le (sum_layers ht hsup he hY hη hη1 hM hcap hden hv.le hsize hnear)).not_ge hB
  · intro h
    have hs : 30^0 < Q.den := by have := Q.den_pos; omega
    obtain ⟨v,p,q,ht,hv⟩ := large_factor hden hs
    simpa using sum_layers ht hsup he hY hη hη1 hM hcap hden hv hsize hnear

end OpenProofs.Lib.Erdos123Snug
