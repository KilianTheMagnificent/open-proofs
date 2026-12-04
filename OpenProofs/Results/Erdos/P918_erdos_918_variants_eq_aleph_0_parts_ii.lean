import FormalConjectures.ErdosProblems.«918»

/-!
# `Erdos918.erdos_918.variants.eq_aleph_0.parts.ii`

Upstream: `Erdos918.erdos_918.variants.eq_aleph_0.parts.ii` (category textbook), `FormalConjectures/ErdosProblems/918.lean` line 128.
Proof idea: Since `G.chromaticCardinal = ℵ₁`, there is a proper coloring `c : G.Coloring C` with
`#C = ℵ₁`. Partitioning `V` into color classes, not all classes can have size `≤ ℵ_ ω` (otherwise
`#V ≤ ℵ₁ * ℵ_ ω = ℵ_ ω < ℵ_ (ω + 1) = #V`), so some color class has size `≥ ℵ_ ω` and contains an
independent set `W₁ ⊆ V` of size `ℵ_ ω`. Then `G.induce W₁` is colorable by `PUnit`, giving
chromatic cardinal `≤ 1 < ℵ₀`, contradicting `(G.induce W₁).chromaticCardinal = ℵ₀`.
-/

open scoped Cardinal Ordinal
open Erdos918

namespace OpenProofs.Erdos918

universe u

theorem erdos_918.variants.eq_aleph_0.parts.ii :
    ¬∃ (V : Type u) (G : SimpleGraph V), #V = ℵ_ (ω + 1) ∧ G.chromaticCardinal = ℵ₁ ∧
      ∀ (W : Set V) (_ : #W = ℵ_ ω), (G.induce W).chromaticCardinal = ℵ₀ := by
  rintro ⟨V, G, hV, hchrG, hsub⟩
  have hne : {κ : Cardinal.{u} | ∃ (C : Type u) (_ : #C = κ), Nonempty (G.Coloring C)}.Nonempty :=
    ⟨#V, V, rfl, ⟨SimpleGraph.Coloring.mk id fun h => G.ne_of_adj h⟩⟩
  have hmem : G.chromaticCardinal ∈
      {κ : Cardinal.{u} | ∃ (C : Type u) (_ : #C = κ), Nonempty (G.Coloring C)} :=
    csInf_mem hne
  rw [hchrG] at hmem
  obtain ⟨C, hC, ⟨c⟩⟩ := hmem
  have hex : ∃ a : C, (ℵ_ ω : Cardinal.{u}) ≤ #{x : V | c x = a} := by
    by_contra hall
    push Not at hall
    have hle_aw : ∀ a : C, #{x : V | c x = a} ≤ (ℵ_ ω : Cardinal.{u}) := fun a => le_of_lt (hall a)
    have hsum : #V ≤ Cardinal.sum (fun a : C => #{x : V | c x = a}) := by
      have hbij : #V = #(Σ a : C, {x : V | c x = a}) := by
        refine Cardinal.mk_congr
          { toFun := fun x => ⟨c x, ⟨x, rfl⟩⟩
            invFun := fun p => p.2.1
            left_inv := fun _ => rfl
            right_inv := fun ⟨a, ⟨x, hx⟩⟩ => by subst hx; rfl }
      rw [hbij, Cardinal.mk_sigma]
    have hsum_le : Cardinal.sum (fun a : C => #{x : V | c x = a}) ≤ #C * (ℵ_ ω : Cardinal.{u}) := by
      calc
        Cardinal.sum (fun a : C => #{x : V | c x = a})
            ≤ Cardinal.sum (fun _ : C => (ℵ_ ω : Cardinal.{u})) := Cardinal.sum_le_sum _ _ hle_aw
        _ = #C * (ℵ_ ω : Cardinal.{u}) := by simp [Cardinal.sum_const]
    have ha0_le1 : (ℵ₀ : Cardinal.{u}) ≤ ℵ₁ := Cardinal.aleph0_lt_aleph_one.le
    have ha1_lew : (ℵ₁ : Cardinal.{u}) ≤ ℵ_ ω :=
      Cardinal.aleph_le_aleph.mpr (by simpa using (Ordinal.natCast_lt_omega0 (1 : ℕ)).le)
    have ha0_lew : (ℵ₀ : Cardinal.{u}) ≤ ℵ_ ω := ha0_le1.trans ha1_lew
    have hmul : #C * (ℵ_ ω : Cardinal.{u}) = ℵ_ ω := by
      rw [hC, Cardinal.mul_eq_max ha0_le1 ha0_lew, max_eq_right ha1_lew]
    have hV_le : (ℵ_ (ω + 1) : Cardinal.{u}) ≤ ℵ_ ω := by
      rw [← hV, ← hmul]
      exact hsum.trans hsum_le
    have hlt : (ℵ_ ω : Cardinal.{u}) < ℵ_ (ω + 1) :=
      Cardinal.aleph_lt_aleph.mpr (lt_add_of_pos_right ω (zero_lt_one (α := Ordinal.{u})))
    exact not_lt_of_ge hV_le hlt
  obtain ⟨a, ha⟩ := hex
  obtain ⟨W₁, hW₁_sub, hW₁_card⟩ := Cardinal.le_mk_iff_exists_subset.mp ha
  have hchr₁ : (G.induce W₁).chromaticCardinal = ℵ₀ := hsub W₁ hW₁_card
  have hcol : Nonempty ((G.induce W₁).Coloring PUnit.{u + 1}) := by
    refine ⟨SimpleGraph.Coloring.mk (fun _ => PUnit.unit) fun {u v} huv => ?_⟩
    have hu : c u.1 = a := hW₁_sub u.2
    have hv : c v.1 = a := hW₁_sub v.2
    exact absurd (hu.trans hv.symm) (c.valid huv)
  have hle1 : (G.induce W₁).chromaticCardinal ≤ 1 :=
    csInf_le (OrderBot.bddBelow _) ⟨PUnit.{u + 1}, Cardinal.mk_punit, hcol⟩
  rw [hchr₁] at hle1
  exact not_lt_of_ge hle1 Cardinal.one_lt_aleph0

end OpenProofs.Erdos918
