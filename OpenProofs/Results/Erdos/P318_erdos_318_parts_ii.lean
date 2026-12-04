import FormalConjectures.ErdosProblems.«318»
import OpenProofs.Lib.SquaresP1Circle

/-!
# `Erdos318.erdos_318.parts.ii`

Upstream: `Erdos318.erdos_318.parts.ii` (category research solved), `FormalConjectures/ErdosProblems/318.lean` line 140.
Proof idea: Following Daniel Larsen's 2026 circle-method strategy, given a nonconstant
`{-1, 1}`-coloring `f` on `{k^2 | k ≥ 2}` with witnesses `x₀` (`f x₀ = 1`) and `y₀` (`f y₀ = -1`),
we choose a large parameter `N = K^5` and form the finite set `Z = (B · Div(Q)) \ {1}` of
`N`-smooth squares times squarefree products of prime squares in `(N, N * 4^N]`. Removing small
smooth squares `< N^4` via a greedy pullback produces `S ⊆ ESmall N` and `D = Z \ ESmall N`
with `b = w(Y ∩ Z) - w(S) > 0` and bounded ratio `α = w(D) / b > 1 + ε / 8`. Using finite
character orthogonality modulo `m = lcm(B) * ∏ Q`, elementary Chebyshev prime counts in
`(M, 4M]` intervals, and a multi-scale minor-arc dichotomy (`t = 12`), we show there are at least
two distinct subsets `D₁, D₂ ⊆ D` with reciprocal sum `b`. Adjoining `S` gives a subset `Z' ⊆ Z`
distinct from `Y ∩ Z` with `w(Z') = w(Y ∩ Z)`, and cancelling `Z' ∩ (Y ∩ Z)` yields a finite
nonempty subset of `{k^2 | k ≥ 2}` on which `∑ f(n) / n = 0`.
-/

open Set Real Finset
open Erdos318
open OpenProofs.Lib.SquaresP1

namespace OpenProofs.Erdos318

private lemma extract_witnesses {f : ℕ → ℝ}
    (hne1 : f ∘ (Subtype.val : (({n | IsSquare n} \ {1}) \ {0} : Set ℕ) → ℕ) ≠ (fun _ => 1))
    (hnem1 : f ∘ (Subtype.val : (({n | IsSquare n} \ {1}) \ {0} : Set ℕ) → ℕ) ≠ (fun _ => -1))
    (hrange : Set.range f ⊆ {1, -1}) :
    (∃ r : ℕ, 2 ≤ r ∧ f (r ^ 2) = 1) ∧ (∃ r : ℕ, 2 ≤ r ∧ f (r ^ 2) = -1) := by
  have hval : ∀ n : ℕ, f n = 1 ∨ f n = -1 := by
    intro n
    have hmem : f n ∈ ({1, -1} : Set ℝ) := hrange ⟨n, rfl⟩
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hmem
  have hmem_sq : ∀ x : ℕ, x ∈ ({n | IsSquare n} \ {1}) \ {0} → ∃ r : ℕ, 2 ≤ r ∧ x = r ^ 2 := by
    intro x hx
    obtain ⟨⟨⟨r, hr⟩, hx1⟩, hx0⟩ := hx
    have hsq : x = r ^ 2 := by rw [hr]; ring
    have hr0 : r ≠ 0 := fun h0 => hx0 (by simp [hsq, h0])
    have hr1 : r ≠ 1 := fun h1 => hx1 (by simp [hsq, h1])
    exact ⟨r, by omega, hsq⟩
  constructor
  · have hex : ∃ x : (({n | IsSquare n} \ {1}) \ {0} : Set ℕ), f x.1 ≠ -1 := by
      by_contra hall
      push Not at hall
      apply hnem1
      funext x
      exact hall x
    obtain ⟨⟨x, hx⟩, hfx⟩ := hex
    obtain ⟨r, hr2, rfl⟩ := hmem_sq x hx
    rcases hval (r ^ 2) with h1 | hm1
    · exact ⟨r, hr2, h1⟩
    · exact False.elim (hfx hm1)
  · have hex : ∃ x : (({n | IsSquare n} \ {1}) \ {0} : Set ℕ), f x.1 ≠ 1 := by
      by_contra hall
      push Not at hall
      apply hne1
      funext x
      exact hall x
    obtain ⟨⟨x, hx⟩, hfx⟩ := hex
    obtain ⟨r, hr2, rfl⟩ := hmem_sq x hx
    rcases hval (r ^ 2) with h1 | hm1
    · exact False.elim (hfx h1)
    · exact ⟨r, hr2, hm1⟩

private lemma recipSum_eq_sdiff_add_inter (A B : Finset ℕ) :
    recipSum A = recipSum (A \ B) + recipSum (A ∩ B) := by
  have hsdiff : A \ (A ∩ B) = A \ B := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have h := Finset.sum_sdiff (f := fun n : ℕ => (1 : ℝ) / (n : ℝ))
    (Finset.inter_subset_left (s₁ := A) (s₂ := B))
  rw [hsdiff] at h
  unfold recipSum
  linarith

theorem erdos_318.parts.ii : P₁ ({n | IsSquare n} \ {1}) := by
  intro f hne1 hnem1 hrange
  obtain ⟨⟨rx, hrx2, hfx⟩, ⟨ry, hry2, hfy⟩⟩ := extract_witnesses hne1 hnem1 hrange
  let x₀ : ℕ := rx ^ 2
  let y₀ : ℕ := ry ^ 2
  have hx₀4 : 4 ≤ x₀ := by dsimp [x₀]; nlinarith
  have hy₀4 : 4 ≤ y₀ := by dsimp [y₀]; nlinarith
  obtain ⟨N, hNmax, hN300, hmain⟩ := exists_two_subsets_eq_sum hx₀4 hy₀4
  have hrxN : rx ≤ N := by
    have : rx ≤ x₀ := by dsimp [x₀]; nlinarith
    exact this.trans ((le_max_left x₀ y₀).trans hNmax)
  have hryN : ry ≤ N := by
    have : ry ≤ y₀ := by dsimp [y₀]; nlinarith
    exact this.trans ((le_max_right x₀ y₀).trans hNmax)
  have hx₀Z : x₀ ∈ ZSet N := sq_mem_ZSet_of_le hrx2 hrxN
  have hy₀Z : y₀ ∈ ZSet N := sq_mem_ZSet_of_le hry2 hryN
  let : DecidablePred (fun n : ℕ => f n = -1) := Classical.decPred _
  let Y_fin : Finset ℕ := (ZSet N).filter (fun n => f n = -1)
  have hYsub : Y_fin ⊆ ZSet N := filter_subset _ _
  have hx₀_mem : x₀ ∈ ZSet N \ Y_fin := by
    refine mem_sdiff.mpr ⟨hx₀Z, ?_⟩
    intro hxY
    have h1 : f x₀ = -1 := (mem_filter.mp hxY).2
    linarith [hfx]
  have hy₀_mem : y₀ ∈ Y_fin := mem_filter.mpr ⟨hy₀Z, hfy⟩
  obtain ⟨S, D₁, D₂, hSsub, hD₁sub, hD₂sub, hneD, hsumD₁, hsumD₂⟩ :=
    hmain Y_fin hYsub hx₀_mem hy₀_mem
  have hSsubZ : S ⊆ ZSet N := hSsub.trans (ESmall_subset_ZSet (by omega))
  have hdisj : ∀ D' : Finset ℕ, D' ⊆ DSet N → Disjoint S D' := by
    intro D' hD'
    rw [Finset.disjoint_left]
    intro x hxS hxD'
    exact (mem_sdiff.mp (hD' hxD')).2 (hSsub hxS)
  have hZ_choice : ∃ Z' : Finset ℕ, Z' ⊆ ZSet N ∧ Z' ≠ Y_fin ∧ recipSum Z' = recipSum Y_fin := by
    let Z₁ : Finset ℕ := S ∪ D₁
    let Z₂ : Finset ℕ := S ∪ D₂
    have hZ₁_sub : Z₁ ⊆ ZSet N := union_subset hSsubZ (hD₁sub.trans sdiff_subset)
    have hZ₂_sub : Z₂ ⊆ ZSet N := union_subset hSsubZ (hD₂sub.trans sdiff_subset)
    have hZ₁_sum : recipSum Z₁ = recipSum Y_fin := by
      unfold recipSum Z₁
      rw [Finset.sum_union (hdisj D₁ hD₁sub)]
      change recipSum S + recipSum D₁ = recipSum Y_fin
      linarith
    have hZ₂_sum : recipSum Z₂ = recipSum Y_fin := by
      unfold recipSum Z₂
      rw [Finset.sum_union (hdisj D₂ hD₂sub)]
      change recipSum S + recipSum D₂ = recipSum Y_fin
      linarith
    have hZne : Z₁ ≠ Z₂ := by
      intro heq
      apply hneD
      have hinter : ∀ D' : Finset ℕ, D' ⊆ DSet N → (S ∪ D') ∩ DSet N = D' := by
        intro D' hD'
        ext x
        simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨hxS | hxD', hxD⟩
          · exact False.elim ((mem_sdiff.mp hxD).2 (hSsub hxS))
          · exact hxD'
        · intro hxD'
          exact ⟨Or.inr hxD', hD' hxD'⟩
      have h1 := hinter D₁ hD₁sub
      have h2 := hinter D₂ hD₂sub
      rw [← h1, ← h2]
      exact congrArg (· ∩ DSet N) heq
    by_cases h1 : Z₁ = Y_fin
    · exact ⟨Z₂, hZ₂_sub, fun h2 => hZne (h1.trans h2.symm), hZ₂_sum⟩
    · exact ⟨Z₁, hZ₁_sub, h1, hZ₁_sum⟩
  obtain ⟨Z', hZ'sub, hZ'ne, hZ'sum⟩ := hZ_choice
  let X' : Finset ℕ := Z' \ Y_fin
  let Y' : Finset ℕ := Y_fin \ Z'
  let W : Finset ℕ := X' ∪ Y'
  have hX'ne : X'.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hZ'leY : Z' ⊆ Y_fin := Finset.sdiff_eq_empty_iff_subset.mp hempty
    have hY'ne : Y'.Nonempty := Finset.sdiff_nonempty.mpr (fun hYleZ => hZ'ne (Subset.antisymm hZ'leY hYleZ))
    obtain ⟨y, hy⟩ := hY'ne
    have hyZ : y ∈ ZSet N := hYsub (mem_sdiff.mp hy).1
    have hypos : (0 : ℝ) < (1 : ℝ) / (y : ℝ) := by
      have : 4 ≤ y := (mem_ZSet_isSquare_ge_four hyZ).2
      have : (0 : ℝ) < y := by exact_mod_cast (by omega : 0 < y)
      positivity
    have hY'pos : 0 < recipSum Y' :=
      lt_of_lt_of_le hypos (Finset.single_le_sum (f := fun n : ℕ => (1 : ℝ) / (n : ℝ))
        (fun _ _ => by positivity) hy)
    have hsplit : recipSum Y_fin = recipSum Y' + recipSum Z' := by
      unfold recipSum Y'
      exact (Finset.sum_sdiff hZ'leY).symm
    linarith
  refine ⟨W, hX'ne.mono subset_union_left, ?_, ?_⟩
  · intro n hn
    have hnZ : n ∈ ZSet N := by
      rcases mem_union.mp (Finset.mem_coe.mp hn) with hnX | hnY
      · exact hZ'sub (mem_sdiff.mp hnX).1
      · exact hYsub (mem_sdiff.mp hnY).1
    obtain ⟨hsq, hge4⟩ := mem_ZSet_isSquare_ge_four hnZ
    refine ⟨⟨hsq, ?_⟩, ?_⟩ <;> simp <;> omega
  · have hdisjXY : Disjoint X' Y' := by
      rw [Finset.disjoint_left]
      intro n hnX hnY
      exact (mem_sdiff.mp hnX).2 (mem_sdiff.mp hnY).1
    have hfx' : ∀ n ∈ X', f n = 1 := by
      intro n hn
      have hnZ : n ∈ ZSet N := hZ'sub (mem_sdiff.mp hn).1
      have hnNotY : n ∉ Y_fin := (mem_sdiff.mp hn).2
      have hne_m1 : f n ≠ -1 := fun hm1 => hnNotY (mem_filter.mpr ⟨hnZ, hm1⟩)
      have hmem : f n ∈ ({1, -1} : Set ℝ) := hrange ⟨n, rfl⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      rcases hmem with h1 | hm1
      · exact h1
      · exact False.elim (hne_m1 hm1)
    have hfy' : ∀ n ∈ Y', f n = -1 := fun n hn => (mem_filter.mp (mem_sdiff.mp hn).1).2
    rw [Finset.sum_union hdisjXY]
    have hsumX : ∑ n ∈ X', f n / (n : ℝ) = recipSum X' := by
      unfold recipSum
      apply Finset.sum_congr rfl
      intro n hn
      rw [hfx' n hn]
    have hsumY : ∑ n ∈ Y', f n / (n : ℝ) = -recipSum Y' := by
      unfold recipSum
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro n hn
      rw [hfy' n hn, neg_div]
    rw [hsumX, hsumY]
    have hZ'split : recipSum Z' = recipSum X' + recipSum (Z' ∩ Y_fin) :=
      recipSum_eq_sdiff_add_inter Z' Y_fin
    have hYsplit : recipSum Y_fin = recipSum Y' + recipSum (Z' ∩ Y_fin) := by
      rw [Finset.inter_comm]
      exact recipSum_eq_sdiff_add_inter Y_fin Z'
    linarith

end OpenProofs.Erdos318
