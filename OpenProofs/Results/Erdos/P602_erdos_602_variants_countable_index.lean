import FormalConjectures.ErdosProblems.«602»

/-!
# `Erdos602.erdos_602.variants.countable_index`

Upstream: `Erdos602.erdos_602.variants.countable_index` (category research solved), `FormalConjectures/ErdosProblems/602.lean` line 156.
Proof idea: Bernstein's Lemma (using only that each `A i` is infinite). Using `Nat.rec`, maintain
the finite set `state n` of all previously chosen elements; at step `n`, since `A n` is infinite,
choose `a n ∈ A n \ state n` and then `b n ∈ A n \ insert (a n) (state n)`, and update
`state (n + 1) = insert (a n) (insert (b n) (state n))`. By monotonicity of `state`, `a i ≠ b j`
for all `i, j : ℕ`. Coloring `x` by `1` iff `∃ j, x = b j` (and `0` otherwise) gives
`f (a i) = 0 ≠ 1 = f (b i)` inside every `A i`.
-/

open Set
open Erdos602

namespace OpenProofs.Erdos602

theorem erdos_602.variants.countable_index :
    ∀ {α : Type*} (A : ℕ → Set α),
      (∀ i, (A i).Countable ∧ (A i).Infinite) →
      (∀ i j, i ≠ j → (A i ∩ A j).Finite) →
      (∀ i j, i ≠ j → Set.ncard (A i ∩ A j) ≠ 1) →
      HasPropertyB ℕ A := by
  intro α A hA _ _
  classical
  have hpick : ∀ (k : ℕ) (S : Finset α),
      ∃ p : α × α, p.1 ∈ A k ∧ p.2 ∈ A k ∧ p.1 ∉ S ∧ p.2 ∉ S ∧ p.1 ≠ p.2 := by
    intro k S
    have h1 : (A k \ (S : Set α)).Nonempty :=
      ((hA k).2.sdiff S.finite_toSet).nonempty
    obtain ⟨x, hxA, hxS⟩ := h1
    have h2 : (A k \ ((insert x S : Finset α) : Set α)).Nonempty :=
      ((hA k).2.sdiff (insert x S).finite_toSet).nonempty
    obtain ⟨y, hyA, hyS⟩ := h2
    rw [Finset.mem_coe, Finset.mem_insert, not_or] at hyS
    exact ⟨(x, y), hxA, hyA, Finset.mem_coe.not.mp hxS, hyS.2, Ne.symm hyS.1⟩
  let step : ℕ → Finset α → α × α := fun k S => Classical.choose (hpick k S)
  have hstep : ∀ (k : ℕ) (S : Finset α),
      (step k S).1 ∈ A k ∧ (step k S).2 ∈ A k ∧
        (step k S).1 ∉ S ∧ (step k S).2 ∉ S ∧ (step k S).1 ≠ (step k S).2 :=
    fun k S => Classical.choose_spec (hpick k S)
  let state : ℕ → Finset α :=
    Nat.rec ∅ fun k S => insert (step k S).1 (insert (step k S).2 S)
  have hmono : ∀ {i j : ℕ}, i ≤ j → state i ⊆ state j := by
    intro i j hij
    induction j with
    | zero =>
      have : i = 0 := by omega
      subst this; exact Finset.Subset.rfl
    | succ k ih =>
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact Finset.Subset.rfl
      · exact (ih (by omega)).trans fun x hx =>
          Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)
  let a : ℕ → α := fun k => (step k (state k)).1
  let b : ℕ → α := fun k => (step k (state k)).2
  have hdisj : ∀ i j : ℕ, a i ≠ b j := by
    intro i j heq
    rcases lt_trichotomy i j with hij | rfl | hji
    · have hai : a i ∈ state j := hmono hij (Finset.mem_insert_self _ _)
      rw [heq] at hai
      exact (hstep j (state j)).2.2.2.1 hai
    · exact (hstep i (state i)).2.2.2.2 heq
    · have hbj : b j ∈ state i := hmono hji (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      rw [← heq] at hbj
      exact (hstep i (state i)).2.2.1 hbj
  let f : α → Fin 2 := fun x => if ∃ j : ℕ, x = b j then 1 else 0
  refine ⟨f, fun i hMono => ?_⟩
  have hfa : f (a i) = 0 := by
    dsimp only [f]
    exact if_neg fun ⟨j, hj⟩ => hdisj i j hj
  have hfb : f (b i) = 1 := by
    dsimp only [f]
    exact if_pos ⟨i, rfl⟩
  have heq := hMono (a i) (hstep i (state i)).1 (b i) (hstep i (state i)).2.1
  rw [hfa, hfb] at heq
  exact absurd heq (by decide)

end OpenProofs.Erdos602
