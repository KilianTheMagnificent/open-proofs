import FormalConjectures.ErdosProblems.«283»
import OpenProofs.Lib.PolynomialEgyptianBridge

/-!
# `Erdos283.erdos_283.variants.burr`

Upstream: `Erdos283.erdos_283.variants.burr` (category research solved), `FormalConjectures/ErdosProblems/283.lean` line 112.
Proof idea: Apply the general polynomial Egyptian-sum theorem to X raised to k. Integer values and a positive leading coefficient are immediate, and evaluation at one excludes a fixed divisor. Forget distinctness to obtain a multiset and transport the two sums. The licensed general proof is documented in OpenProofs/Lib/P283Imported/README.md.
-/

open Filter Polynomial Finset
open Erdos283

namespace OpenProofs.Erdos283

theorem erdos_283.variants.burr :
  ∀ (k : ℕ), k ≥ 1 →
    ∀ᶠ (m : ℕ) in atTop,
      ∃ M : Multiset ℕ, (∀ n ∈ M, 1 ≤ n) ∧
        (M.map (fun n ↦ 1 / (n : ℚ))).sum = 1 ∧
        (M.map (fun n ↦ (n : ℤ)^k)).sum = (m : ℤ) := by
  intro k _
  have hi : ∀ n : ℤ, ∃ z : ℤ, (X ^ k : ℚ[X]).eval (n : ℚ) = z := by
    intro n
    exact ⟨n^k, by simp⟩
  have hl : (0 : ℚ) < (X ^ k : ℚ[X]).leadingCoeff := by simp
  have hn : ¬ ∃ d : ℤ, d ≥ 2 ∧ ∀ n : ℤ, n ≥ 1 →
      ∃ z : ℤ, (X ^ k : ℚ[X]).eval (n : ℚ) = d*z := by
    rintro ⟨d,hd,hh⟩
    obtain ⟨z,hz⟩ := hh 1 (by norm_num)
    have hz' : (1 : ℤ) = d*z := by
      have ht : (1 : ℚ) = (d : ℚ)*(z : ℚ) := by simpa using hz
      exact_mod_cast ht
    have hzpos : 0 < z := by nlinarith
    nlinarith
  filter_upwards [OpenProofs.Lib.PolynomialEgyptianBridge.pe_finite_representations
      (X ^ k) 1 (by norm_num) hi hl hn] with m hm
  obtain ⟨S,hS,hr,hp⟩ := hm
  refine ⟨S.val,hS,?_,?_⟩
  · simpa only [Multiset.bind_def, Multiset.pure_def, Multiset.bind_singleton, Multiset.map_map, Function.comp_def, Finset.sum] using hr
  ·
    have hc : (∑ n ∈ S, (n : ℤ)^k) = (m : ℤ) := by
      simp only [Polynomial.eval_pow,Polynomial.eval_X] at hp
      exact_mod_cast hp
    simpa only [Multiset.bind_def, Multiset.pure_def, Multiset.bind_singleton, Multiset.map_map, Function.comp_def, Finset.sum] using hc

end OpenProofs.Erdos283
