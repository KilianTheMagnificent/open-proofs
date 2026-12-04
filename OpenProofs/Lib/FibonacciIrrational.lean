import FormalConjectures.ErdosProblems.«267»
import OpenProofs.Lib.FibonacciQSeries
import OpenProofs.Lib.FibonacciQSeriesTail
import OpenProofs.Lib.FibonacciQuadraticNorm

/-! Irrationality of the reciprocal Fibonacci sum by conjugate integer norms. -/
namespace OpenProofs.Lib.FibonacciIrrational
open Filter Finset
open FibonacciQSeries FibonacciQuadraticNorm
open scoped Topology goldenRatio

lemma fi_X_prefix (a b : ℤ) (n : ℕ) : fn_X a b φ n = fq_den (-(φ^2)) n *
    ∑ i ∈ range (n+1), ((a : ℝ)+(b : ℝ)*i*(2*φ-1))*fq_term (-(φ^2)) φ i := by
  induction n with
  | zero => simp [fn_X,fq_den,fq_term]
  | succ n ih =>
    rw [fn_X,ih,sum_range_succ _ (n+1)]
    have hl : fq_den (-(φ^2)) (n+1)*fq_term (-(φ^2)) φ (n+1)=φ^(n+1) := by
      dsimp only [fq_term]
      rw [mul_comm, div_mul_cancel₀ _ (fq_den_ne fq_phi_q_large (n+1))]
    rw [← hl]
    simp only [fq_den_step]
    ring

lemma fi_small (a b : ℤ)
    (hsum : (∑' i : ℕ, ((a : ℝ)+(b : ℝ)*i*(2*φ-1))*fq_term (-(φ^2)) φ i)=0) :
    Tendsto (fn_X a b φ) atTop (𝓝 0) := by
  let B : ℝ := (b : ℝ)*(2*φ-1)
  have hs := fq_linear_summable fq_phi_q_large φ (a : ℝ) B
  have hsum' : (∑' i : ℕ, ((a : ℝ)+B*i)*fq_term (-(φ^2)) φ i)=0 := by
    convert hsum using 1
    apply tsum_congr
    intro i
    dsimp [B]
    ring
  have heq (n : ℕ) : fn_X a b φ n = -(fq_den (-(φ^2)) n *
      ∑' j : ℕ, ((a : ℝ)+B*(j+(n+1) : ℕ))*fq_term (-(φ^2)) φ (j+(n+1))) := by
    have hsplit := hs.sum_add_tsum_nat_add (n+1)
    rw [hsum'] at hsplit
    calc
      _ = fq_den (-(φ^2)) n * ∑ i ∈ range (n+1), ((a : ℝ)+B*i)*fq_term (-(φ^2)) φ i := by
        rw [fi_X_prefix]
        congr 1
        apply sum_congr rfl
        intro i _
        dsimp [B]
        ring
      _ = _ := by
        have hh := congrArg (fun t : ℝ => fq_den (-(φ^2)) n*t) hsplit
        nlinarith [hh]
  have hz := (fq_scaled_tail_zero fq_phi_q_large fq_phi_lt_q (a : ℝ) B).neg
  simpa only [← heq,neg_zero] using hz

lemma fi_irrational : Irrational (∑' n : ℕ, 1 / (Nat.fib n : ℝ)) := by
  intro ⟨a,ha⟩
  have hrel := fq_fib_rational_relation a ha.symm
  have hphi : 2*φ-1=√5 := by rw [Real.goldenRatio]; ring
  have hvanish : (∑' i : ℕ, ((a.num : ℝ)+((a.den : ℤ) : ℝ)*i*(2*φ-1))*fq_term (-(φ^2)) φ i)=0 := by
    simpa only [Int.cast_natCast,hphi] using hrel
  have hb : (a.den : ℤ)≠0 := by exact_mod_cast a.den_nz
  exact fn_impossible a.num a.den hb (fi_small a.num a.den hvanish) (fn_conjugate_bounded a.num a.den)

end OpenProofs.Lib.FibonacciIrrational
