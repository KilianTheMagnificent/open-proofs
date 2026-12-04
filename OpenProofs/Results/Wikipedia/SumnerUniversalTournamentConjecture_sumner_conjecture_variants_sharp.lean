import FormalConjectures.Wikipedia.SumnerUniversalTournamentConjecture

/-!
# `SumnerUniversalTournamentConjecture.sumner_conjecture.variants.sharp`

Upstream: `SumnerUniversalTournamentConjecture.sumner_conjecture.variants.sharp` (category research solved), `FormalConjectures/Wikipedia/SumnerUniversalTournamentConjecture.lean` line 103.
Proof idea: Take `D` to be the out-star on `Fin n` centered at `0` (arcs `0 → v` for all `v ≠ 0`),
which orients the star tree on `Fin n`, and take `G` to be the cyclic regular tournament on
`Fin (2 * n - 3)` where `u → v` iff `(v - u) mod (2 * n - 3) ∈ {1, ..., n - 2}`. Every vertex of
`G` has out-degree `n - 2`, whereas any injective digraph homomorphism `f : D →g G` maps the
`n - 1` nonzero vertices of `Fin n` injectively into the out-neighborhood of `f 0`, a contradiction.
-/

open SimpleGraph Digraph
open SumnerUniversalTournamentConjecture

namespace OpenProofs.SumnerUniversalTournamentConjecture

private def starDigraph (n : ℕ) : Digraph (Fin n) where
  Adj u v := u.val = 0 ∧ v.val ≠ 0

private def starGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v := (u.val = 0 ∧ v.val ≠ 0) ∨ (v.val = 0 ∧ u.val ≠ 0)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact h2 h1⟩

private lemma starDigraph_isOrientedTree {n : ℕ} (hn : 2 ≤ n) :
    IsOrientedTree (starDigraph n) := by
  refine ⟨starGraph n, ?_, ?_⟩
  · constructor
    · refine { preconnected := fun u v => ?_, nonempty := ⟨⟨0, by omega⟩⟩ }
      have reach0 : ∀ x : Fin n, (starGraph n).Reachable x ⟨0, by omega⟩ := by
        intro x
        by_cases hx : x.val = 0
        · have hx0 : x = ⟨0, by omega⟩ := Fin.ext hx
          rw [hx0]
        · exact SimpleGraph.Adj.reachable (Or.inr ⟨rfl, hx⟩)
      exact (reach0 u).trans (reach0 v).symm
    · intro v p hp
      have h3 : 3 ≤ p.length := hp.three_le_length
      have hnodup : p.support.tail.Nodup := hp.support_nodup
      have hlen_tail : p.support.tail.length = p.length := by
        rw [List.length_tail, p.length_support]
        omega
      have hne_getVert : ∀ i j, i < p.length → j < p.length → i ≠ j →
          p.getVert (i + 1) ≠ p.getVert (j + 1) := by
        intro i j hi hj hij heq
        have hi' : i < p.support.tail.length := by omega
        have hj' : j < p.support.tail.length := by omega
        have hget : p.support.tail[i]'hi' = p.support.tail[j]'hj' := by
          rw [List.getElem_tail, List.getElem_tail,
            p.support_getElem_eq_getVert (by rw [p.length_support]; omega),
            p.support_getElem_eq_getVert (by rw [p.length_support]; omega)]
          exact heq
        have hinj := (List.nodup_iff_injective_getElem.mp hnodup) (a₁ := ⟨i, hi'⟩) (a₂ := ⟨j, hj'⟩) hget
        exact hij (congrArg Fin.val hinj)
      by_cases h0 : (p.getVert 0).val = 0
      · have ha0 := p.adj_getVert_succ (by omega : 0 < p.length)
        have h1 : (p.getVert 1).val ≠ 0 := by
          dsimp [starGraph] at ha0
          rcases ha0 with ⟨_, hne⟩ | ⟨_, h0ne⟩
          · exact hne
          · exact absurd h0 h0ne
        have ha1 := p.adj_getVert_succ (by omega : 1 < p.length)
        have h2 : (p.getVert 2).val = 0 := by
          dsimp [starGraph] at ha1
          rcases ha1 with ⟨h1', _⟩ | ⟨h2', _⟩
          · exact absurd h1' h1
          · exact h2'
        have hlast : (p.getVert p.length).val = 0 := by
          rw [p.getVert_length, ← p.getVert_zero]
          exact h0
        have heq : p.getVert (1 + 1) = p.getVert ((p.length - 1) + 1) := by
          rw [show (p.length - 1) + 1 = p.length by omega]
          exact Fin.ext (h2.trans hlast.symm)
        exact hne_getVert 1 (p.length - 1) (by omega) (by omega) (by omega) heq
      · have ha0 := p.adj_getVert_succ (by omega : 0 < p.length)
        have h1 : (p.getVert 1).val = 0 := by
          dsimp [starGraph] at ha0
          rcases ha0 with ⟨h0', _⟩ | ⟨h1', _⟩
          · exact absurd h0' h0
          · exact h1'
        have ha1 := p.adj_getVert_succ (by omega : 1 < p.length)
        have h2 : (p.getVert 2).val ≠ 0 := by
          dsimp [starGraph] at ha1
          rcases ha1 with ⟨_, hne⟩ | ⟨_, h1ne⟩
          · exact hne
          · exact absurd h1 h1ne
        have ha2 := p.adj_getVert_succ (by omega : 2 < p.length)
        have h3v : (p.getVert 3).val = 0 := by
          dsimp [starGraph] at ha2
          rcases ha2 with ⟨h2', _⟩ | ⟨h3', _⟩
          · exact absurd h2' h2
          · exact h3'
        have heq : p.getVert (0 + 1) = p.getVert (2 + 1) := Fin.ext (h1.trans h3v.symm)
        exact hne_getVert 0 2 (by omega) (by omega) (by omega) heq
  · refine ⟨fun u v h => Or.inl h, fun u v h => ?_⟩
    dsimp [starGraph] at h
    rcases h with ⟨hu, hv⟩ | ⟨hv, hu⟩
    · simp [starDigraph, hu, hv]
    · simp [starDigraph, hu, hv]

private def regTourn (n : ℕ) : Digraph (Fin (2 * n - 3)) where
  Adj u v :=
    let m := 2 * n - 3
    let d := (v.val + m - u.val) % m
    1 ≤ d ∧ d ≤ n - 2

private def regTourn_decRel (n : ℕ) : DecidableRel (regTourn n).Adj :=
  fun u v => by dsimp [regTourn]; infer_instance

attribute [local instance] regTourn_decRel

private lemma mod_diff_of_le {m a b : ℕ} (hb : b < m) (hab : a ≤ b) :
    (b + m - a) % m = b - a := by
  rw [show b + m - a = (b - a) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private lemma mod_diff_of_gt {m a b : ℕ} (ha : a < m) (hab : b < a) :
    (b + m - a) % m = b + m - a :=
  Nat.mod_eq_of_lt (by omega)

private lemma regTourn_isTournament {n : ℕ} (hn : 2 ≤ n) :
    (regTourn n).IsTournament := by
  refine ⟨?_, ?_⟩
  · intro v
    simp only [regTourn, Nat.add_sub_cancel_left, Nat.mod_self]
    omega
  · intro u v huv
    have hne : u.val ≠ v.val := fun h => huv (Fin.ext h)
    dsimp [regTourn]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [mod_diff_of_le v.isLt hlt.le, mod_diff_of_gt v.isLt hlt]
      omega
    · rw [mod_diff_of_gt u.isLt hgt, mod_diff_of_le u.isLt hgt.le]
      omega

private lemma regTourn_outdeg_le {n : ℕ} (hn : 2 ≤ n) (x : Fin (2 * n - 3)) :
    (Finset.univ.filter (fun y => (regTourn n).Adj x y)).card ≤ n - 2 := by
  let m := 2 * n - 3
  let φ : Fin m → ℕ := fun y => (y.val + m - x.val) % m
  have hφ_inj : Function.Injective φ := by
    intro y₁ y₂ h
    dsimp [φ] at h
    rcases le_or_gt x.val y₁.val with h1 | h1 <;> rcases le_or_gt x.val y₂.val with h2 | h2
    · rw [mod_diff_of_le y₁.isLt h1, mod_diff_of_le y₂.isLt h2] at h
      exact Fin.ext (by omega)
    · rw [mod_diff_of_le y₁.isLt h1, mod_diff_of_gt x.isLt h2] at h
      omega
    · rw [mod_diff_of_gt x.isLt h1, mod_diff_of_le y₂.isLt h2] at h
      omega
    · rw [mod_diff_of_gt x.isLt h1, mod_diff_of_gt x.isLt h2] at h
      exact Fin.ext (by omega)
  have hsub : (Finset.univ.filter (fun y => (regTourn n).Adj x y)).image φ ⊆ Finset.Icc 1 (n - 2) := by
    intro d hd
    rw [Finset.mem_image] at hd
    obtain ⟨y, hy, rfl⟩ := hd
    rw [Finset.mem_filter] at hy
    rw [Finset.mem_Icc]
    exact hy.2
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hφ_inj, Nat.card_Icc] at hcard
  omega

theorem sumner_conjecture.variants.sharp (n : ℕ) (hn : 2 ≤ n) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (D : Digraph W) (_ : DecidableRel D.Adj),
      Fintype.card W = n ∧ IsOrientedTree D ∧
      ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : Digraph V) (_ : DecidableRel G.Adj),
        Fintype.card V = 2 * n - 3 ∧ G.IsTournament ∧ ¬ Embeds D G := by
  refine ⟨Fin n, inferInstance, inferInstance, starDigraph n, fun u v => by dsimp [starDigraph]; infer_instance,
    Fintype.card_fin n, starDigraph_isOrientedTree hn,
    Fin (2 * n - 3), inferInstance, inferInstance, regTourn n, regTourn_decRel n,
    Fintype.card_fin (2 * n - 3), regTourn_isTournament hn, ?_⟩
  rintro ⟨f, hf⟩
  let z0 : Fin n := ⟨0, by omega⟩
  let S : Finset (Fin n) := Finset.univ.erase z0
  have hScard : S.card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ z0), Finset.card_fin]
  have hsub : S.image f ⊆ Finset.univ.filter (fun y => (regTourn n).Adj (f z0) y) := by
    intro y hy
    rw [Finset.mem_image] at hy
    obtain ⟨u, hu, rfl⟩ := hy
    rw [Finset.mem_erase] at hu
    have hu0 : u.val ≠ 0 := fun h => hu.1 (Fin.ext h)
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, f.map_adj' ⟨rfl, hu0⟩⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hf, hScard] at hle
  have hout := regTourn_outdeg_le hn (f z0)
  omega

end OpenProofs.SumnerUniversalTournamentConjecture
