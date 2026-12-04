import FormalConjectures.ErdosProblems.«816»

/-!
# `Erdos816.erdos_816.variants.complete_bipartite`

Upstream: `Erdos816.erdos_816.variants.complete_bipartite` (category research solved), `FormalConjectures/ErdosProblems/816.lean` line 81.
Proof idea: In `G = completeBipartiteGraph (Fin n) (Fin (n + 1))`, every left vertex `Sum.inl i`
has neighborhood `{Sum.inr j}` of size `n + 1`, and every right vertex `Sum.inr j` has neighborhood
`{Sum.inl i}` of size `n`. By the handshaking lemma `2 * |E(G)| = n * (n + 1) + (n + 1) * n`, so
`|E(G)| = n ^ 2 + n`. Every edge flips `Sum.isLeft`, so along any walk of length `3` the endpoints
lie on opposite sides of the bipartition and hence have degrees `n` and `n + 1`, which cannot agree.
-/

open SimpleGraph
open Erdos816

namespace OpenProofs.Erdos816

open scoped Classical in
theorem erdos_816.variants.complete_bipartite : ∀ n : ℕ,
    (completeBipartiteGraph (Fin n) (Fin (n + 1))).edgeFinset.card = n ^ 2 + n ∧
      ¬ HasEqualDegreePathThree (completeBipartiteGraph (Fin n) (Fin (n + 1))) := by
  intro n
  let G := completeBipartiteGraph (Fin n) (Fin (n + 1))
  have hdeg_l : ∀ i : Fin n, G.degree (Sum.inl i) = n + 1 := by
    intro i
    rw [← card_neighborFinset_eq_degree]
    have hnb : G.neighborFinset (Sum.inl i) = Finset.univ.image Sum.inr := by
      ext x
      rw [mem_neighborFinset, Finset.mem_image]
      cases x with
      | inl i' =>
        constructor
        · intro h
          rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact Bool.noConfusion h2
          · exact Bool.noConfusion h1
        · rintro ⟨j, _, hj⟩; cases hj
      | inr j =>
        exact ⟨fun _ => ⟨j, Finset.mem_univ _, rfl⟩, fun _ => Or.inl ⟨rfl, rfl⟩⟩
    rw [hnb, Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_fin]
  have hdeg_r : ∀ j : Fin (n + 1), G.degree (Sum.inr j) = n := by
    intro j
    rw [← card_neighborFinset_eq_degree]
    have hnb : G.neighborFinset (Sum.inr j) = Finset.univ.image Sum.inl := by
      ext x
      rw [mem_neighborFinset, Finset.mem_image]
      cases x with
      | inl i =>
        exact ⟨fun _ => ⟨i, Finset.mem_univ _, rfl⟩, fun _ => Or.inr ⟨rfl, rfl⟩⟩
      | inr j' =>
        constructor
        · intro h
          rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact Bool.noConfusion h1
          · exact Bool.noConfusion h2
        · rintro ⟨i, _, hi⟩; cases hi
    rw [hnb, Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, Fintype.card_fin]
  have hflip : ∀ {x y : Fin n ⊕ Fin (n + 1)}, G.Adj x y → x.isLeft ≠ y.isLeft := by
    intro x y h
    cases x <;> cases y
    · rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact Bool.noConfusion h2
      · exact Bool.noConfusion h1
    · intro heq; cases heq
    · intro heq; cases heq
    · rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact Bool.noConfusion h1
      · exact Bool.noConfusion h2
  constructor
  · have hhs := G.sum_degrees_eq_twice_card_edges
    rw [Fintype.sum_sum_type,
      Finset.sum_congr rfl (fun i _ => hdeg_l i),
      Finset.sum_congr rfl (fun j _ => hdeg_r j),
      Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul,
      Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin] at hhs
    have hsq : n ^ 2 + n = n * (n + 1) := by ring
    have hcomm : (n + 1) * n = n * (n + 1) := mul_comm _ _
    change G.edgeFinset.card = n ^ 2 + n
    omega
  · rintro ⟨u, v, _, hdeg, p, _, hlen⟩
    cases p with
    | nil => simp at hlen
    | @cons _ w1 _ h1 p1 =>
      cases p1 with
      | nil => simp at hlen
      | @cons _ w2 _ h2 p2 =>
        cases p2 with
        | nil => simp at hlen
        | @cons _ w3 _ h3 p3 =>
          cases p3 with
          | cons _ _ => simp at hlen
          | nil =>
            have hf1 := hflip h1
            have hf2 := hflip h2
            have hf3 := hflip h3
            have huv : u.isLeft ≠ v.isLeft := by
              cases hlu : u.isLeft <;> cases hlw1 : w1.isLeft <;>
                cases hlw2 : w2.isLeft <;> cases hlv : v.isLeft <;> simp_all
            cases u with
            | inl i =>
              cases v with
              | inl i' => exact huv rfl
              | inr j =>
                change G.degree (Sum.inl i) = G.degree (Sum.inr j) at hdeg
                rw [hdeg_l i, hdeg_r j] at hdeg
                omega
            | inr j =>
              cases v with
              | inl i =>
                change G.degree (Sum.inr j) = G.degree (Sum.inl i) at hdeg
                rw [hdeg_r j, hdeg_l i] at hdeg
                omega
              | inr j' => exact huv rfl

end OpenProofs.Erdos816
