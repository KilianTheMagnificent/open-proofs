import OpenProofs.Lib.SmoothPrimeReciprocals

/-! Irrationality of the running-LCM reciprocal series for infinitely many primes. -/
namespace OpenProofs.Lib.SmoothLcm
open Filter Finset Erdos269
open scoped Topology Classical

lemma sl_irrational {P : Set ℕ} (h : ∀ p ∈ P, p.Prime) (hP : P.Infinite) :
    Irrational (series P) := by
  intro ⟨v,hv⟩
  obtain ⟨d,hd,hlower⟩ := sl_rational_lower h hP v hv
  obtain ⟨q,hqP⟩ := hP.nonempty
  obtain ⟨r,hrP,hrq⟩ := hP.nontrivial.exists_ne q
  have hqr : q ≠ r := Ne.symm hrq
  let C : ℝ := (q : ℝ)*r
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  by_cases hs : Summable (sl_v P)
  · have hz : Tendsto (fun p : ℕ => C*(∑' i, sl_v P (i+p))) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_sum_nat_add (sl_v P)).const_mul C
    have hevent : ∀ᶠ p : ℕ in atTop, C*(∑' i, sl_v P (i+p)) < 1/(d : ℝ) :=
      hz.eventually (gt_mem_nhds (by positivity))
    obtain ⟨N,hN⟩ := eventually_atTop.mp hevent
    obtain ⟨p,hpP,hpN⟩ := hP.exists_gt N
    have hsmall : (sl_H P (p-1) : ℝ)*sl_T P p < 1/(d : ℝ) :=
      (sl_sparse_tail_bound h hP hs hqP hrP hqr hpP).trans_lt (hN p hpN.le)
    have hlt := (lt_div_iff₀ hd0).mp hsmall
    have hge := hlower p (h p hpP).pos
    nlinarith
  · have hu : ¬ Summable (sl_u P) := fun hu => hs (sl_prime_summable_implies_smooth h hu)
    let ε : ℝ := 1/(4*(d : ℝ))
    have hε : 0 < ε := by dsimp [ε]; positivity
    have hdε : (d : ℝ)*ε = 1/4 := by dsimp [ε]; field_simp
    obtain ⟨N,hN⟩ := exists_nat_gt (8*(d : ℝ)*C)
    obtain ⟨p,hpP,t,htP,hNp,hpt,hclose⟩ := sl_close_primes h hP hu hε N
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (h p hpP).pos
    have hN' : (N : ℝ) ≤ p := by exact_mod_cast hNp
    have hterm : 2*C/(p : ℝ) < ε := by
      dsimp [ε]
      apply (div_lt_div_iff₀ hp0 (by positivity : (0 : ℝ) < 4*(d : ℝ))).mpr
      nlinarith
    have hgap : ((t : ℝ)-p)/p ≤ ε := by
      apply (div_le_iff₀ hp0).mpr
      nlinarith
    have hsmall : (sl_H P (p-1) : ℝ)*sl_T P p < 2*ε := by
      have hb := sl_pair_tail_bound h hP hqP hrP hqr hpP htP hpt
      change (sl_H P (p-1) : ℝ)*sl_T P p ≤ ((t : ℝ)-p)/p + 2*C/p at hb
      linarith
    have hlt := mul_lt_mul_of_pos_left hsmall hd0
    have hge := hlower p (h p hpP).pos
    nlinarith

end OpenProofs.Lib.SmoothLcm
