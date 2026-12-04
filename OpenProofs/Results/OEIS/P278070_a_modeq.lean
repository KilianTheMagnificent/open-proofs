import FormalConjectures.OEIS.«278070»

/-!
# `OeisA278070.a_modeq`

Upstream: `OeisA278070.a_modeq` (category research solved), `FormalConjectures/OEIS/278070.lean` line 77.
Proof idea: Each summand `T(n, j) = n.choose j * (n + j - 1).choose j * j!` satisfies
`j! * T(n, j) = A(n, j) * B(n, j)`, where `A(n, j) = n.descFactorial j = j! * n.choose j` and
`B(n, j) = (n + j - 1).descFactorial j = j! * (n + j - 1).choose j`. Viewed in `ℤ`, both `A(·, j)`
and `B(·, j)` are products of linear shifts in `n`, so `A(n + k, j) ≡ A(n, j) (mod k)` and
`B(n + k, j) ≡ B(n, j) (mod k)`. Writing `A(n + k, j) * B(n + k, j) - A(n, j) * B(n, j)` as
`(A(n + k, j) - A(n, j)) * B(n + k, j) + A(n, j) * (B(n + k, j) - B(n, j))`, both terms are
divisible by `k * j!`, so cancelling `j! > 0` yields `T(n + k, j) ≡ T(n, j) (mod k)`. Extending the
sum for `a n` to `range (n + k + 1)` (the extra terms vanish since `n.choose j = 0` for `j > n`)
and summing the termwise congruences gives `a (n + k) ≡ a n [MOD k]`.
-/

open Nat Finset
open OeisA278070

namespace OpenProofs.OeisA278070

private def o278070_descZ (x : ℤ) (d : ℕ) : ℤ :=
  ∏ i ∈ Finset.range d, (x - (i : ℤ))

private lemma o278070_descFactorial_eq_descZ (x d : ℕ) :
    (x.descFactorial d : ℤ) = o278070_descZ (x : ℤ) d := by
  induction d with
  | zero => simp [o278070_descZ]
  | succ d ih =>
    rw [o278070_descZ, Finset.prod_range_succ, ← o278070_descZ, ← ih, Nat.descFactorial_succ]
    by_cases hdx : d ≤ x
    · push_cast [Nat.cast_sub hdx]
      ring
    · have hlt : x < d := Nat.lt_of_not_ge hdx
      have hzero : x.descFactorial d = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr hlt
      simp [hzero]

private lemma o278070_descZ_dvd_sub (x : ℤ) (k : ℤ) (d : ℕ) :
    k ∣ (o278070_descZ (x + k) d - o278070_descZ x d) := by
  induction d with
  | zero => simp [o278070_descZ]
  | succ d ih =>
    obtain ⟨u, hu⟩ := ih
    rw [o278070_descZ, o278070_descZ, Finset.prod_range_succ, Finset.prod_range_succ,
      ← o278070_descZ, ← o278070_descZ]
    refine ⟨u * (x + k - d) + o278070_descZ x d, ?_⟩
    linear_combination (x + k - d) * hu

private lemma o278070_term_modeq (n k j : ℕ) :
    Nat.ModEq k
      ((n + k).choose j * ((n + k + j).pred.choose j) * j.factorial)
      (n.choose j * ((n + j).pred.choose j) * j.factorial) := by
  cases j with
  | zero => simp [Nat.ModEq]
  | succ j' =>
    set j : ℕ := j' + 1
    have hpred1 : (n + k + j).pred = n + k + j' := rfl
    have hpred2 : (n + j).pred = n + j' := rfl
    rw [hpred1, hpred2, ← Int.natCast_modEq_iff, Int.modEq_iff_dvd]
    have hA_dvd : (k : ℤ) ∣ (((n + k).descFactorial j : ℤ) - (n.descFactorial j : ℤ)) := by
      rw [o278070_descFactorial_eq_descZ, o278070_descFactorial_eq_descZ, Nat.cast_add]
      exact o278070_descZ_dvd_sub (n : ℤ) (k : ℤ) j
    have hB_dvd : (k : ℤ) ∣
        (((n + k + j').descFactorial j : ℤ) - ((n + j').descFactorial j : ℤ)) := by
      rw [o278070_descFactorial_eq_descZ, o278070_descFactorial_eq_descZ,
        show ((n + k + j' : ℕ) : ℤ) = ((n + j' : ℕ) : ℤ) + (k : ℤ) by push_cast; ring]
      exact o278070_descZ_dvd_sub ((n + j' : ℕ) : ℤ) (k : ℤ) j
    obtain ⟨u, hu⟩ := hA_dvd
    obtain ⟨v, hv⟩ := hB_dvd
    have hA1 : ((n + k).descFactorial j : ℤ) = (j.factorial : ℤ) * ((n + k).choose j : ℤ) := by
      exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose (n + k) j
    have hA2 : (n.descFactorial j : ℤ) = (j.factorial : ℤ) * (n.choose j : ℤ) := by
      exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose n j
    have hB1 : ((n + k + j').descFactorial j : ℤ) =
        (j.factorial : ℤ) * ((n + k + j').choose j : ℤ) := by
      exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose (n + k + j') j
    have hB2 : ((n + j').descFactorial j : ℤ) =
        (j.factorial : ℤ) * ((n + j').choose j : ℤ) := by
      exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose (n + j') j
    have hfac_ne : (j.factorial : ℤ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
    refine ⟨-(u * ((n + k + j').choose j : ℤ) + (n.choose j : ℤ) * v), ?_⟩
    apply mul_left_cancel₀ hfac_ne
    push_cast
    linear_combination -(((n + k + j').descFactorial j : ℤ) * hu + (n.descFactorial j : ℤ) * hv)
      + ((n + k + j').descFactorial j : ℤ) * hA1 + ((n + k).choose j : ℤ) * (j.factorial : ℤ) * hB1
      - ((n + j').descFactorial j : ℤ) * hA2 - (n.choose j : ℤ) * (j.factorial : ℤ) * hB2
      - (k : ℤ) * u * hB1 - (k : ℤ) * v * hA2

private lemma o278070_sum_modeq {k : ℕ} (s : Finset ℕ) (f g : ℕ → ℕ)
    (h : ∀ j ∈ s, Nat.ModEq k (f j) (g j)) :
    Nat.ModEq k (∑ j ∈ s, f j) (∑ j ∈ s, g j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Nat.ModEq.refl]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem a_modeq : ∀ (n k : ℕ), Nat.ModEq k (a (n + k)) (a n) := by
  intro n k
  change Nat.ModEq k
    (∑ j ∈ Finset.range (n + k + 1), (n + k).choose j * ((n + k + j).pred.choose j) * j.factorial)
    (∑ j ∈ Finset.range (n + 1), n.choose j * ((n + j).pred.choose j) * j.factorial)
  have hext : (∑ j ∈ Finset.range (n + 1), n.choose j * ((n + j).pred.choose j) * j.factorial) =
      ∑ j ∈ Finset.range (n + k + 1), n.choose j * ((n + j).pred.choose j) * j.factorial := by
    refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
    intro j _ hjnot
    have hlt : n < j := by
      simp only [Finset.mem_range] at hjnot
      omega
    simp [Nat.choose_eq_zero_of_lt hlt]
  rw [hext]
  exact o278070_sum_modeq (Finset.range (n + k + 1)) _ _ (fun j _ => o278070_term_modeq n k j)

end OpenProofs.OeisA278070
