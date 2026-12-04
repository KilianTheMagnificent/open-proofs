import FormalConjectures.ErdosProblems.«318»

/-! A parity obstruction for signed reciprocal sums. Original proof implementation. -/
namespace OpenProofs.Lib.SingleEvenEgyptian
open Finset

lemma se_odd_ne_zero (n : ℕ) (h : Odd n) : n ≠ 0 := by
  obtain ⟨k, hk⟩ := h
  omega

lemma se_odd_ratio (S : Finset ℕ) (hS : ∀ n ∈ S, Odd n) :
    ∃ a b : ℕ, Odd b ∧ (∑ n ∈ S, (1 : ℝ) / n) = (a : ℝ) / b := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0, 1, by decide, by simp⟩
  | @insert n S hn ih =>
    have hnodd : Odd n := hS n (mem_insert_self _ _)
    obtain ⟨a, b, hb, hab⟩ := ih (fun x hx => hS x (mem_insert_of_mem hx))
    refine ⟨b + n * a, n * b, hnodd.mul hb, ?_⟩
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast se_odd_ne_zero n hnodd
    have hb0 : (b : ℝ) ≠ 0 := by exact_mod_cast se_odd_ne_zero b hb
    rw [sum_insert hn, hab]
    push_cast
    field_simp

lemma se_no_even_unit (e : ℕ) (he : Even e) (hepos : 0 < e)
    (S : Finset ℕ) (hS : ∀ n ∈ S, Odd n) :
    (1 : ℝ) / e ≠ ∑ n ∈ S, (1 : ℝ) / n := by
  obtain ⟨a, b, hb, hab⟩ := se_odd_ratio S hS
  intro hh
  rw [hab] at hh
  have he0 : (e : ℝ) ≠ 0 := by exact_mod_cast hepos.ne'
  have hb0 : (b : ℝ) ≠ 0 := by exact_mod_cast se_odd_ne_zero b hb
  have hc := (div_eq_div_iff he0 hb0).mp hh
  have hcr : (b : ℝ) = (a : ℝ) * e := by simpa only [one_mul] using hc
  have hba : b = a * e := by exact_mod_cast hcr
  have hbe : Even b := hba.symm ▸ he.mul_left a
  exact (Nat.not_even_iff_odd.mpr hb) hbe

lemma se_counterexample {A : Set ℕ} (hA : A.Infinite)
    (hA' : {n | n ∈ A \ {0} ∧ Even n}.ncard = 1) : ¬ Erdos318.P₁ A := by
  classical
  obtain ⟨e, heq⟩ := Set.ncard_eq_one.mp hA'
  have he : e ∈ A \ {0} ∧ Even e := by
    change e ∈ {n | n ∈ A \ {0} ∧ Even n}
    rw [heq]
    simp
  have hepos : 0 < e := by
    have h := he.1.2
    simp only [Set.mem_singleton_iff] at h
    omega
  have huniq : ∀ n, n ∈ A \ {0} → Even n → n = e := by
    intro n hn hne
    have hm : n ∈ {n | n ∈ A \ {0} ∧ Even n} := ⟨hn, hne⟩
    rwa [heq, Set.mem_singleton_iff] at hm
  obtain ⟨a, haA, haN⟩ := (hA.sdiff (Set.toFinite ({0, e} : Set ℕ))).nonempty
  have ha0 : a ≠ 0 := fun hh => haN (by simp [hh])
  have hae : a ≠ e := fun hh => haN (by simp [hh])
  let f : ℕ → ℝ := fun n => if n = e then 1 else -1
  have hplus : f ∘ (Subtype.val : (A \ {0} : Set ℕ) → ℕ) ≠ (fun _ => 1) := by
    intro hh
    have h := congr_fun hh ⟨a, haA, by simpa using ha0⟩
    norm_num [Function.comp_def, f, hae] at h
  have hminus : f ∘ (Subtype.val : (A \ {0} : Set ℕ) → ℕ) ≠ (fun _ => -1) := by
    intro hh
    have h := congr_fun hh ⟨e, he.1⟩
    norm_num [Function.comp_def, f] at h
  have hsigns : Set.range f ⊆ ({1, -1} : Set ℝ) := by
    rintro _ ⟨n, rfl⟩
    dsimp [f]
    split_ifs <;> simp
  intro hP
  obtain ⟨S, hSne, hsub, hsum⟩ := hP f hplus hminus hsigns
  have hpos : ∀ n ∈ S, 0 < n := by
    intro n hn
    have h := (hsub hn).2
    simp only [Set.mem_singleton_iff] at h
    omega
  by_cases heS : e ∈ S
  · let T := S.erase e
    have hodd : ∀ n ∈ T, Odd n := by
      intro n hn
      apply Nat.not_even_iff_odd.mp
      intro hne
      have hm := Finset.mem_erase.mp hn
      exact hm.1 (huniq n (hsub hm.2) hne)
    have hterms : (∑ n ∈ T, f n / n) = -(∑ n ∈ T, (1 : ℝ) / n) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro n hn
      have hne := (Finset.mem_erase.mp hn).1
      simp [f, hne, neg_div]
    rw [← Finset.add_sum_erase S (fun n => f n / n) heS] at hsum
    change f e / e + (∑ n ∈ T, f n / n) = 0 at hsum
    rw [hterms] at hsum
    have hfe : f e = 1 := by simp [f]
    rw [hfe] at hsum
    exact se_no_even_unit e he.2 hepos T hodd (by linarith)
  · have hnegative : (∑ n ∈ S, f n / n) < 0 := by
      apply Finset.sum_neg _ hSne
      intro n hn
      have hne : n ≠ e := fun hh => heS (hh ▸ hn)
      have hfn : f n = -1 := by simp [f, hne]
      rw [hfn]
      apply div_neg_of_neg_of_pos (by norm_num)
      exact_mod_cast hpos n hn
    linarith

end OpenProofs.Lib.SingleEvenEgyptian
