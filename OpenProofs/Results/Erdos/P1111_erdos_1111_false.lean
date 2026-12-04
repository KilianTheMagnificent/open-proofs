import FormalConjectures.ErdosProblems.«1111»
import OpenProofs.Lib.ElZaharErdosCounterexample

/-!
# Disproof of `Erdos1111.erdos_1111` (variant, tier b)

Reference: `OpenProofs.Statements.Erdos1111Neg.erdos_1111_false`, the negation of the upstream
statement `Erdos1111.erdos_1111` (Erdős Problem #1111, the 1985 El-Zahar–Erdős conjecture).

Attribution: The El-Zahar–Erdős conjecture was disproved in November 2026 by Chenghua Liu and
Boning Meng (*A disproof of the El-Zahar–Erdős conjecture*, arXiv:2611.24735). This file and its
companion library `OpenProofs.Lib.ElZaharErdosCounterexample` give a clean-room elementary
formalization disproving the conjecture at `t = 3, c = 9` across all universes `u`.
-/

namespace OpenProofs.Erdos1111

theorem erdos_1111_false.{u} : ¬ (type_of% @_root_.Erdos1111.erdos_1111.{u}) := by
  intro h
  obtain ⟨d, _hd, hG⟩ := h 3 9 (by norm_num) (by norm_num)
  obtain ⟨V₀, hFin₀, G₀, hchi₀, hcf₀, hno₀⟩ :=
    OpenProofs.Lib.ElZaharErdosCounterexample.exists_counterexample d
  have : Finite V₀ := hFin₀
  let V : Type u := ULift.{u} V₀
  have : Finite V := Finite.of_equiv V₀ Equiv.ulift.symm
  let G : SimpleGraph V := G₀.comap ULift.down
  have hhom_up : G₀ →g G := ⟨ULift.up, fun hadj => hadj⟩
  have hchi : (d : ℕ∞) ≤ G.chromaticNumber :=
    le_trans hchi₀ (SimpleGraph.chromaticNumber_mono_of_hom hhom_up)
  have hcf : G.CliqueFree 3 := by
    classical
    intro s hs
    obtain ⟨a, b, c, hab, hac, hbc, _⟩ := SimpleGraph.is3Clique_iff.mp hs
    exact hcf₀ {a.down, b.down, c.down} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hab, hac, hbc⟩)
  obtain ⟨A, B, hAnti, hA9, hB9⟩ := hG V G hchi hcf
  let A₀ : Set V₀ := ULift.down '' A
  let B₀ : Set V₀ := ULift.down '' B
  have hAnti₀ : _root_.Erdos1111.Anticomplete G₀ A₀ B₀ := by
    refine ⟨Set.disjoint_iff.mpr ?_, ?_⟩
    · rintro x ⟨⟨a, ha, rfl⟩, ⟨b, hb, hba⟩⟩
      have hab : b = a := ULift.down_injective hba
      exact Set.disjoint_left.mp hAnti.1 ha (hab ▸ hb)
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hadj
      exact hAnti.2 a ha b hb hadj
  have hhomA : (G.induce A) →g (G₀.induce A₀) :=
    ⟨fun x => ⟨x.1.down, ⟨x.1, x.2, rfl⟩⟩, fun hadj => hadj⟩
  have hhomB : (G.induce B) →g (G₀.induce B₀) :=
    ⟨fun x => ⟨x.1.down, ⟨x.1, x.2, rfl⟩⟩, fun hadj => hadj⟩
  have hA₀9 : (9 : ℕ∞) ≤ (G₀.induce A₀).chromaticNumber :=
    le_trans hA9 (SimpleGraph.chromaticNumber_mono_of_hom hhomA)
  have hB₀9 : (9 : ℕ∞) ≤ (G₀.induce B₀).chromaticNumber :=
    le_trans hB9 (SimpleGraph.chromaticNumber_mono_of_hom hhomB)
  exact hno₀ A₀ B₀ hAnti₀ ⟨hA₀9, hB₀9⟩

end OpenProofs.Erdos1111
