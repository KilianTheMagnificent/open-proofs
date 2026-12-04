import FormalConjectures.ErdosProblems.«151»

/-!
# `Erdos151.erdos_151.variants.cliqueFree_three`

Upstream: `Erdos151.erdos_151.variants.cliqueFree_three` (category research solved), `FormalConjectures/ErdosProblems/151.lean` line 85.
Proof idea: The defining set `S` of `H n` is nonempty (`0 ∈ S` via the empty independent set) and
bounded above by `n` (applying any `k ∈ S` to `G` yields a `k`-subset of `Fin n`), so `H n ∈ S`
by `Nat.sSup_mem`. Hence our triangle-free graph `G` has an independent set `I` of size `H n`. Its
complement `T = Finset.univ \ I` has card `n - H n` and meets every maximal clique `s` with
`|s| ≥ 2`, since any two distinct vertices of `s` are adjacent and cannot both lie in `I`.
Therefore `cliqueTransversalNumber G ≤ n - H n` by `Nat.sInf_le`.
-/

open SimpleGraph
open Erdos151

namespace OpenProofs.Erdos151

variable {V : Type*}

theorem erdos_151.variants.cliqueFree_three (n : ℕ) (G : SimpleGraph (Fin n))
    (hG : G.CliqueFree 3) : cliqueTransversalNumber G ≤ n - H n := by
  let S : Set ℕ :=
    {k | ∀ G' : SimpleGraph (Fin n), G'.CliqueFree 3 → ∃ s, G'.IsNIndepSet k s}
  have hS_ne : S.Nonempty := by
    refine ⟨0, fun G' _ => ⟨∅, ⟨?_, Finset.card_empty⟩⟩⟩
    intro x hx
    exact False.elim (Finset.notMem_empty x (Finset.mem_coe.mp hx))
  have hS_bdd : BddAbove S := by
    refine ⟨n, fun k hk => ?_⟩
    obtain ⟨s, hs⟩ := hk G hG
    have hle : s.card ≤ (Finset.univ : Finset (Fin n)).card :=
      Finset.card_le_card (Finset.subset_univ s)
    rw [hs.card_eq, Finset.card_univ, Fintype.card_fin] at hle
    exact hle
  have hH_mem : H n ∈ S := Nat.sSup_mem hS_ne hS_bdd
  obtain ⟨I, hI⟩ := hH_mem G hG
  let T : Finset (Fin n) := Finset.univ \ I
  have hT_trans : IsCliqueTransversal G T := by
    intro s hs
    have h1 : 1 < s.card := by have := hs.2; omega
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp h1
    by_cases huI : u ∈ I
    · have hvI : v ∉ I := fun hvI =>
        hI.isIndepSet (Finset.mem_coe.mpr huI) (Finset.mem_coe.mpr hvI) huv
          (hs.1.prop (Finset.mem_coe.mpr hu) (Finset.mem_coe.mpr hv) huv)
      exact ⟨v, hv, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvI⟩⟩
    · exact ⟨u, hu, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huI⟩⟩
  have hT_card : T.card = n - H n := by
    dsimp only [T]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ, Fintype.card_fin,
      hI.card_eq]
  exact Nat.sInf_le ⟨T, hT_trans, hT_card⟩

end OpenProofs.Erdos151
