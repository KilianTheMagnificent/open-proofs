import FormalConjectures.ErdosProblems.«283»
import OpenProofs.Lib.P283Imported.Bundle12

/-! Bridges from the licensed polynomial Egyptian-sum theorem to current statements. -/
namespace OpenProofs.Lib.PolynomialEgyptianBridge
open Filter Polynomial Finset
open P283Imported.PolynomialEgyptianSums
open scoped Topology

lemma pe_representations (p : ℚ[X]) (α : ℚ) (hα : 0 < α)
    (hi : ∀ n : ℤ, ∃ z : ℤ, p.eval (n : ℚ) = z)
    (hl : 0 < p.leadingCoeff)
    (hn : ¬ ∃ d : ℤ, d ≥ 2 ∧ ∀ n : ℤ, n ≥ 1 → ∃ z : ℤ, p.eval (n : ℚ) = d*z) :
    ∃ N : ℕ, ∀ m : ℕ, N ≤ m → ∃ k : ℕ, ∃ n : Fin (k+1) → ℕ,
      StrictMono n ∧ 1 < n 0 ∧ α = ∑ i, (1 : ℚ)/(n i) ∧
      (m : ℚ) = ∑ i, p.eval (n i : ℚ) := by
  let hp : IntValued p := by
    intro z
    obtain ⟨v,hv⟩ := hi z
    exact ⟨v,hv.symm⟩
  have hd : NoFixedDivisor p hp := by
    intro d hd hdiv
    apply hn
    refine ⟨(d : ℤ), by exact_mod_cast hd, ?_⟩
    intro n hn
    have he : (n.toNat : ℤ) = n := by omega
    obtain ⟨z,hz⟩ := hdiv n.toNat (by omega)
    refine ⟨z, ?_⟩
    have hc := congrArg (fun z : ℤ => (z : ℚ)) hz
    rw [he, intEval_spec] at hc
    simpa only [Int.cast_mul,Int.cast_natCast] using hc
  exact theorem_1 α hα 1 (le_refl 1) p hp hl hd

lemma pe_tail_indices (k : ℕ) :
    Icc (1 : Fin (k+1+1)) (Fin.last (k+1)) =
      image Fin.succ (univ : Finset (Fin (k+1))) := by
  ext i
  simp only [mem_Icc,mem_image,mem_univ,true_and]
  constructor
  · intro ⟨h1,h2⟩
    obtain ⟨v,hv⟩ := i
    simp [Fin.le_def,Fin.val_last] at h1 h2
    refine ⟨⟨v-1, ?_⟩, ?_⟩
    · simp; omega
    · ext; simp; omega
  · rintro ⟨j,rfl⟩
    obtain ⟨w,hw⟩ := j
    refine ⟨?_,?_⟩
    · simp [Fin.le_def]
    · simp [Fin.le_def,Fin.val_last]; omega

lemma pe_condition (p : ℚ[X]) : Erdos283.Condition p := by
  intro hi hl hn
  obtain ⟨N,hN⟩ := pe_representations p 1 (by norm_num) hi hl hn
  apply eventually_atTop.mpr
  refine ⟨(N : ℤ), fun m hm => ?_⟩
  have hmcast : (m.toNat : ℤ) = m := by omega
  obtain ⟨k,n,hs,hn0,hr,hp⟩ := hN m.toNat (by omega)
  refine ⟨k+1,by omega,Fin.cons 0 (fun i : Fin (k+1) => (n i : ℤ)),rfl,?_,?_,?_⟩
  · intro i j hij
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact absurd hij (lt_irrefl _)
      | succ j =>
        rw [Fin.cons_zero,Fin.cons_succ]
        have hh := hs.monotone (Fin.zero_le j)
        have hn : 0 < n j := by omega
        exact_mod_cast hn
    | succ i =>
      induction j using Fin.cases with
      | zero => exact absurd hij (Fin.not_lt_zero _)
      | succ j =>
        rw [Fin.cons_succ,Fin.cons_succ]
        exact_mod_cast hs (Fin.succ_lt_succ_iff.mp hij)
  · rw [pe_tail_indices, sum_image (fun a _ b _ he => Fin.succ_injective _ he)]
    simp_rw [Fin.cons_succ,Int.cast_natCast]
    exact hr
  · rw [pe_tail_indices, sum_image (fun a _ b _ he => Fin.succ_injective _ he)]
    simp_rw [Fin.cons_succ,Int.cast_natCast]
    have hc : (m.toNat : ℚ) = (m : ℚ) := by exact_mod_cast hmcast
    simpa only [hc] using hp

lemma pe_finite_representations (p : ℚ[X]) (α : ℚ) (hα : 0 < α)
    (hi : ∀ n : ℤ, ∃ z : ℤ, p.eval (n : ℚ) = z)
    (hl : 0 < p.leadingCoeff)
    (hn : ¬ ∃ d : ℤ, d ≥ 2 ∧ ∀ n : ℤ, n ≥ 1 → ∃ z : ℤ, p.eval (n : ℚ) = d*z) :
    ∀ᶠ m : ℕ in atTop, ∃ S : Finset ℕ, (∀ n ∈ S, 1 ≤ n) ∧
      (∑ n ∈ S, (1 : ℚ)/n) = α ∧ (∑ n ∈ S, p.eval (n : ℚ)) = m := by
  obtain ⟨N,hN⟩ := pe_representations p α hα hi hl hn
  apply eventually_atTop.mpr
  refine ⟨N,fun m hm => ?_⟩
  obtain ⟨k,n,hs,hn0,hr,hp⟩ := hN m hm
  refine ⟨univ.image n, ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    have hh := hs.monotone (Fin.zero_le i)
    omega
  · rw [sum_image (fun a _ b _ he => hs.injective he)]
    exact hr.symm
  · rw [sum_image (fun a _ b _ he => hs.injective he)]
    exact hp.symm

end OpenProofs.Lib.PolynomialEgyptianBridge
