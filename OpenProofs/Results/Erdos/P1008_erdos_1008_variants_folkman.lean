import FormalConjectures.ErdosProblems.«1008»

/-!
# `Erdos1008.erdos_1008.variants.folkman`

Upstream: `Erdos1008.erdos_1008.variants.folkman` (category research solved), `FormalConjectures/ErdosProblems/1008.lean` line 68.
Proof idea: The complete bipartite graph `K_{n, n^2}` has `n * n^2 = n^3` edges (matching `Fin n × Fin (n^2)`). For any subgraph `H ≤ K_{n, n^2}`, every edge joins some `Sum.inl u` (`u : Fin n`) to some `Sum.inr y` (`y : Fin (n^2)`), so `|E(H)| = ∑ y, d_H(y)` where `d_H(y)` is the number of neighbors of `Sum.inr y` in `Fin n`. Since every natural number satisfies `d ≤ d.choose 2 + 1`, summing over all `n^2` vertices `y` gives `|E(H)| ≤ n^2 + ∑ y, d_H(y).choose 2`. Thus `|E(H)| > n^2 + n.choose 2` forces `∑ y, d_H(y).choose 2 > n.choose 2`. By the pigeonhole principle over the `n.choose 2` two-element subsets of `Fin n`, two distinct vertices `y₁ ≠ y₂` share a pair `{u, v}` of distinct common neighbors in `H`, yielding a `cycleGraph 4` subgraph embedding `0 ↦ inl u, 1 ↦ inr y₁, 2 ↦ inl v, 3 ↦ inr y₂`.
-/

open SimpleGraph
open Erdos1008

namespace OpenProofs.Erdos1008

section FolkmanHelpers

private lemma nat_le_choose_two_add_one (d : ℕ) : d ≤ d.choose 2 + 1 := by
  rcases d with _ | _ | d
  · decide
  · decide
  · have h := Nat.choose_two_right (d + 2)
    rw [h]
    have hmul : (d + 2) * (d + 2 - 1) = 2 * (d + 1) + d * (d + 1) := by
      change (d + 2) * (d + 1) = _
      ring
    rw [hmul]
    omega

end FolkmanHelpers

theorem erdos_1008.variants.folkman (n : ℕ) :
    ((completeBipartiteGraph (Fin n) (Fin (n ^ 2))).edgeSet.ncard = n ^ 3) ∧
      ∀ H ≤ completeBipartiteGraph (Fin n) (Fin (n ^ 2)),
        n ^ 2 + n.choose 2 < H.edgeSet.ncard → cycleGraph 4 ⊑ H := by
  classical
  let K := completeBipartiteGraph (Fin n) (Fin (n ^ 2))
  constructor
  · rw [Set.ncard_eq_toFinset_card' K.edgeSet]
    change K.edgeFinset.card = n ^ 3
    have hbij : K.edgeFinset.card = (Finset.univ : Finset (Fin n × Fin (n ^ 2))).card := by
      symm
      refine Finset.card_bij (fun (p : Fin n × Fin (n ^ 2)) _ => s(Sum.inl p.1, Sum.inr p.2))
        ?_ ?_ ?_
      · rintro ⟨u, y⟩ _
        rw [mem_edgeFinset]
        change K.Adj (Sum.inl u) (Sum.inr y)
        simp [K, completeBipartiteGraph]
      · rintro ⟨u₁, y₁⟩ _ ⟨u₂, y₂⟩ _ heq
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨h1, h2⟩ | ⟨h1, _⟩
        · exact Prod.ext (Sum.inl.inj h1) (Sum.inr.inj h2)
        · exact nomatch h1
      · intro e he
        rw [mem_edgeFinset] at he
        induction e using Sym2.ind with
        | _ a b =>
          change K.Adj a b at he
          cases a with
          | inl u =>
            cases b with
            | inl u' => simp [K, completeBipartiteGraph] at he
            | inr y => exact ⟨(u, y), Finset.mem_univ _, rfl⟩
          | inr y =>
            cases b with
            | inl u => exact ⟨(u, y), Finset.mem_univ _, Sym2.eq_swap⟩
            | inr y' => simp [K, completeBipartiteGraph] at he
    rw [hbij, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    ring
  · intro H hHK hcard
    rw [Set.ncard_eq_toFinset_card' H.edgeSet] at hcard
    change n ^ 2 + n.choose 2 < H.edgeFinset.card at hcard
    let nbr : Fin (n ^ 2) → Finset (Fin n) :=
      fun y => Finset.univ.filter (fun u : Fin n => H.Adj (Sum.inl u) (Sum.inr y))
    have hedge_eq : H.edgeFinset.card = ∑ y : Fin (n ^ 2), (nbr y).card := by
      let T : Finset (Σ _ : Fin (n ^ 2), Fin n) := Finset.univ.sigma nbr
      have hT : T.card = ∑ y : Fin (n ^ 2), (nbr y).card := Finset.card_sigma _ _
      rw [← hT]
      symm
      refine Finset.card_bij (fun p _ => s(Sum.inl p.2, Sum.inr p.1)) ?_ ?_ ?_
      · rintro ⟨y, u⟩ hp
        simp only [T, nbr, Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter] at hp
        rw [mem_edgeFinset]
        exact hp
      · rintro ⟨y₁, u₁⟩ _ ⟨y₂, u₂⟩ _ heq
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨h1, h2⟩ | ⟨h1, _⟩
        · obtain rfl := Sum.inl.inj h1
          obtain rfl := Sum.inr.inj h2
          rfl
        · exact nomatch h1
      · intro e he
        rw [mem_edgeFinset] at he
        induction e using Sym2.ind with
        | _ a b =>
          have habK : K.Adj a b := hHK he
          cases a with
          | inl u =>
            cases b with
            | inl u' => simp [K, completeBipartiteGraph] at habK
            | inr y =>
              refine ⟨⟨y, u⟩, ?_, rfl⟩
              simp only [T, nbr, Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter]
              exact he
          | inr y =>
            cases b with
            | inl u =>
              refine ⟨⟨y, u⟩, ?_, Sym2.eq_swap⟩
              simp only [T, nbr, Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter]
              exact he.symm
            | inr y' => simp [K, completeBipartiteGraph] at habK
    have hsum_le :
        ∑ y : Fin (n ^ 2), (nbr y).card ≤
          (∑ y : Fin (n ^ 2), (nbr y).card.choose 2) + n ^ 2 := by
      have h1 : ∑ y : Fin (n ^ 2), (nbr y).card ≤
          ∑ y : Fin (n ^ 2), ((nbr y).card.choose 2 + 1) :=
        Finset.sum_le_sum fun y _ => nat_le_choose_two_add_one (nbr y).card
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, mul_one] at h1
      exact h1
    have hcherry_gt : n.choose 2 < ∑ y : Fin (n ^ 2), (nbr y).card.choose 2 := by
      omega
    let P2 : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard 2
    let Cherries : Finset (Σ _ : Fin (n ^ 2), Finset (Fin n)) :=
      Finset.univ.sigma (fun y => (nbr y).powersetCard 2)
    have hP2_card : P2.card = n.choose 2 := by
      simp [P2]
    have hCh_card : Cherries.card = ∑ y : Fin (n ^ 2), (nbr y).card.choose 2 := by
      rw [Finset.card_sigma]
      refine Finset.sum_congr rfl fun y _ => Finset.card_powersetCard 2 (nbr y)
    have hmaps : ∀ p ∈ Cherries, p.2 ∈ P2 := by
      rintro ⟨y, s⟩ hp
      simp only [Cherries, Finset.mem_sigma, Finset.mem_univ, true_and,
        Finset.mem_powersetCard] at hp
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s, hp.2⟩
    have hlt_card : P2.card < Cherries.card := by omega
    obtain ⟨p₁, hp₁, p₂, hp₂, hne, hsame⟩ :=
      Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt_card hmaps
    rcases p₁ with ⟨y₁, s₁⟩
    rcases p₂ with ⟨y₂, s₂⟩
    dsimp only at hsame
    subst hsame
    have hy_ne : y₁ ≠ y₂ := fun h => hne (by subst h; rfl)
    simp only [Cherries, Finset.mem_sigma, Finset.mem_univ, true_and,
      Finset.mem_powersetCard] at hp₁ hp₂
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hp₁.2
    have hu1 : H.Adj (Sum.inl u) (Sum.inr y₁) :=
      (Finset.mem_filter.mp (hp₁.1 (Finset.mem_insert_self u {v}))).2
    have hv1 : H.Adj (Sum.inl v) (Sum.inr y₁) :=
      (Finset.mem_filter.mp (hp₁.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self v)))).2
    have hu2 : H.Adj (Sum.inl u) (Sum.inr y₂) :=
      (Finset.mem_filter.mp (hp₂.1 (Finset.mem_insert_self u {v}))).2
    have hv2 : H.Adj (Sum.inl v) (Sum.inr y₂) :=
      (Finset.mem_filter.mp (hp₂.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self v)))).2
    let f : Fin 4 → Fin n ⊕ Fin (n ^ 2)
      | 0 => Sum.inl u
      | 1 => Sum.inr y₁
      | 2 => Sum.inl v
      | 3 => Sum.inr y₂
    have hf_inj : Function.Injective f := by
      intro a b hab
      fin_cases a <;> fin_cases b <;>
        simp [f, huv, huv.symm, hy_ne, hy_ne.symm] at hab ⊢
    refine ⟨⟨⟨f, ?_⟩, hf_inj⟩⟩
    intro a b hab
    fin_cases a <;> fin_cases b <;>
      first
      | exact absurd hab (by decide)
      | exact hu1
      | exact hu1.symm
      | exact hv1
      | exact hv1.symm
      | exact hu2
      | exact hu2.symm
      | exact hv2
      | exact hv2.symm

end OpenProofs.Erdos1008
