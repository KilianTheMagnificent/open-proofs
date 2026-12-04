import FormalConjectures.OEIS.«237271»

/-!
# `OeisA237271.conjecture_1`

Upstream: `OeisA237271.conjecture_1` (category research solved), `FormalConjectures/OEIS/237271.lean` line 132.
Proof idea: Let `L = n.divisors.sort (· ≤ ·)`. For `n > 0`, `L` is strictly increasing and starts
with `1`, so `L = 1 :: t`. For each consecutive pair `(d, m)` in `L.zip t`, `d` is the largest
divisor of `n` strictly smaller than `m`, hence `m < 2 * d` holds if and only if some divisor `x`
of `n` satisfies `x < m < 2 * x`. Since `1` is odd and has no such divisor `x`, `A001227 n` equals
`1 + t.countP Odd`, `A239657 n` counts pairs `(d, m)` with `Odd m` and `m < 2 * d`, and `a n` is
`1` plus the count of pairs `(d, m)` with `Odd m` and `m ≥ 2 * d`. Partitioning the odd elements
of `t` by `m ≥ 2 * d` versus `m < 2 * d` gives `A001227 n = a n + A239657 n`.
-/

open Nat Finset List
open OeisA237271

namespace OpenProofs.OeisA237271

private lemma countP_sort_eq_card_filter (s : Finset ℕ) (p : ℕ → Bool)
    (P : ℕ → Prop) [DecidablePred P]
    (hp : ∀ x ∈ s, p x = true ↔ P x) :
    (s.sort (· ≤ ·)).countP p = (s.filter P).card := by
  have hnd : ((s.sort (· ≤ ·)).filter p).Nodup :=
    (s.sort_nodup (· ≤ ·)).filter p
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup hnd]
  congr 1
  ext x
  simp only [List.mem_toFinset, List.mem_filter, Finset.mem_sort, Finset.mem_filter]
  exact and_congr_right (hp x)

private lemma countP_zip_snd (a : ℕ) (t : List ℕ) (f : ℕ → Bool) :
    ((a :: t).zip t).countP (fun p => f p.2) = t.countP f := by
  induction t generalizing a with
  | nil => rfl
  | cons b t ih =>
    simp only [List.zip_cons_cons, List.countP_cons, ih b]

private lemma countP_split_ge_lt (ps : List (ℕ × ℕ)) :
    ps.countP (fun p => decide (Odd p.2)) =
      ps.countP (fun p => decide (Odd p.2 ∧ p.2 ≥ 2 * p.1)) +
      ps.countP (fun p => decide (Odd p.2 ∧ p.2 < 2 * p.1)) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.countP_cons, ih]
    by_cases ho : Odd p.2 <;> by_cases hlt : p.2 < 2 * p.1
    · have hge : ¬ (p.2 ≥ 2 * p.1) := by omega
      simp [ho, hlt, hge]
      omega
    · have hge : p.2 ≥ 2 * p.1 := by omega
      simp [ho, hlt, hge]
      omega
    · simp [ho]
    · simp [ho]

private lemma countP_zip_lt_eq_countP_tail (a : ℕ) (t : List ℕ)
    (h : (a :: t).Pairwise (· < ·)) :
    ((a :: t).zip t).countP (fun p => decide (Odd p.2 ∧ p.2 < 2 * p.1)) =
      t.countP (fun m => decide (Odd m ∧ ∃ d ∈ a :: t, d < m ∧ m < 2 * d)) := by
  induction t generalizing a with
  | nil => rfl
  | cons b t ih =>
    rw [List.pairwise_cons] at h
    rcases h with ⟨ha, hbt⟩
    have hab : a < b := ha b (by simp)
    have hbt_head : ∀ y ∈ t, b < y := (List.pairwise_cons.mp hbt).1
    simp only [List.zip_cons_cons, List.countP_cons]
    have hhead :
        decide (Odd b ∧ b < 2 * a) =
          decide (Odd b ∧ ∃ d ∈ a :: b :: t, d < b ∧ b < 2 * d) := by
      rw [decide_eq_decide]
      constructor
      · rintro ⟨ho, hba⟩
        exact ⟨ho, a, by simp, hab, hba⟩
      · rintro ⟨ho, d, hd, hdb, hbd⟩
        refine ⟨ho, ?_⟩
        rcases List.mem_cons.mp hd with rfl | hd'
        · exact hbd
        · rcases List.mem_cons.mp hd' with rfl | hd''
          · omega
          · have : b < d := hbt_head d hd''
            omega
    have htail :
        t.countP (fun m => decide (Odd m ∧ ∃ d ∈ b :: t, d < m ∧ m < 2 * d)) =
          t.countP (fun m => decide (Odd m ∧ ∃ d ∈ a :: b :: t, d < m ∧ m < 2 * d)) := by
      apply List.countP_congr
      intro y hy
      simp only [decide_eq_true_eq]
      constructor
      · rintro ⟨ho, d, hd, hdy, hyd⟩
        exact ⟨ho, d, List.mem_cons_of_mem a hd, hdy, hyd⟩
      · rintro ⟨ho, d, hd, hdy, hyd⟩
        refine ⟨ho, ?_⟩
        rcases List.mem_cons.mp hd with rfl | hd'
        · exact ⟨b, by simp, hbt_head y hy, by omega⟩
        · exact ⟨d, hd', hdy, hyd⟩
    rw [ih b hbt, hhead, htail]

theorem conjecture_1 (n : ℕ) (hn : 0 < n) :
    a n = A001227 n - A239657 n := by
  set L : List ℕ := n.divisors.sort (· ≤ ·) with hL_def
  have hmem : ∀ x : ℕ, x ∈ L ↔ x ∈ n.divisors := fun x => Finset.mem_sort (· ≤ ·)
  have hle : L.Pairwise (· ≤ ·) := n.divisors.pairwise_sort (· ≤ ·)
  have hnd : L.Nodup := n.divisors.sort_nodup (· ≤ ·)
  have hlt : L.Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem] at hle ⊢
    intro i j hi hj hij
    have h1 : L[i] ≤ L[j] := hle i j hi hj hij
    have h2 : L[i] ≠ L[j] := fun heq => Nat.ne_of_lt hij ((List.Nodup.getElem_inj_iff hnd).mp heq)
    omega
  have h1mem : 1 ∈ L := (hmem 1).mpr (Nat.one_mem_divisors.mpr hn.ne')
  cases hL : L with
  | nil => simp [hL] at h1mem
  | cons d t =>
    have hd1 : d = 1 := by
      have hd_div : d ∈ n.divisors := (hmem d).mp (by simp [hL])
      have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd_div
      have h1_in : 1 = d ∨ 1 ∈ t := by simpa [hL] using h1mem
      rcases h1_in with h1eq | h1t
      · exact h1eq.symm
      · have hlt' : (d :: t).Pairwise (· < ·) := hL ▸ hlt
        have hd_lt_1 : d < 1 := (List.pairwise_cons.mp hlt').1 1 h1t
        omega
    subst hd1
    have hlt_cons : (1 :: t).Pairwise (· < ·) := hL ▸ hlt
    have hA001227 : A001227 n = 1 + t.countP (fun m => decide (Odd m)) := by
      change (n.divisors.filter Odd).card = _
      rw [← countP_sort_eq_card_filter n.divisors (fun m => decide (Odd m)) Odd
        (fun _ _ => by simp), ← hL_def, hL, List.countP_cons]
      have ho1 : Odd (1 : ℕ) := ⟨0, rfl⟩
      simp [ho1]
      omega
    have hA239657 :
        A239657 n =
          ((1 :: t).zip t).countP (fun p => decide (Odd p.2 ∧ p.2 < 2 * p.1)) := by
      change (n.divisors.filter fun m => Odd m ∧ ∃ d ∈ n.divisors, d < m ∧ m < 2 * d).card = _
      rw [← countP_sort_eq_card_filter n.divisors
        (fun m => decide (Odd m ∧ ∃ d ∈ L, d < m ∧ m < 2 * d))
        (fun m => Odd m ∧ ∃ d ∈ n.divisors, d < m ∧ m < 2 * d)
        (fun m _ => by
          simp only [decide_eq_true_eq]
          exact and_congr_right fun _ => exists_congr fun d => by rw [hmem d])]
      rw [← hL_def, hL, List.countP_cons]
      have h1false : ¬ (Odd (1 : ℕ) ∧ ∃ d ∈ 1 :: t, d < 1 ∧ 1 < 2 * d) := by
        rintro ⟨_, d, _, hd1, h1d⟩
        omega
      simp only [h1false, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact (countP_zip_lt_eq_countP_tail 1 t hlt_cons).symm
    have ha :
        a n = 1 + ((1 :: t).zip t).countP (fun p => decide (Odd p.2 ∧ p.2 ≥ 2 * p.1)) := by
      change 1 + (L.zip L.tail).countP _ = _
      rw [hL, List.tail_cons]
    have hsplit :
        t.countP (fun m => decide (Odd m)) =
          ((1 :: t).zip t).countP (fun p => decide (Odd p.2 ∧ p.2 ≥ 2 * p.1)) +
          ((1 :: t).zip t).countP (fun p => decide (Odd p.2 ∧ p.2 < 2 * p.1)) := by
      rw [← countP_zip_snd 1 t (fun m => decide (Odd m))]
      exact countP_split_ge_lt ((1 :: t).zip t)
    omega

end OpenProofs.OeisA237271
