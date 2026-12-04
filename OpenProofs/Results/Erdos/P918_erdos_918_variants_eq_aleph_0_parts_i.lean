import FormalConjectures.ErdosProblems.«918»

/-!
# `Erdos918.erdos_918.variants.eq_aleph_0.parts.i`

Upstream: `Erdos918.erdos_918.variants.eq_aleph_0.parts.i` (category textbook), `FormalConjectures/ErdosProblems/918.lean` line 103.
Proof idea: Choose a subset `W₀ ⊆ V` with `#W₀ = ℵ₁`. Since `(G.induce W₀).chromaticCardinal = ℵ₀`,
there is a proper coloring `c : (G.induce W₀).Coloring C` with `#C = ℵ₀`. Partitioning `W₀` into
its color classes, not all classes can have size `≤ ℵ₀` (otherwise `#W₀ ≤ ℵ₀ * ℵ₀ = ℵ₀ < ℵ₁`), so
some color class has size `≥ ℵ₁` and contains an independent subset `W₁ ⊆ V` of size `ℵ₁`. Then
`G.induce W₁` is colorable by `PUnit`, giving chromatic cardinal `≤ 1 < ℵ₀`, a contradiction.
-/

open scoped Cardinal Ordinal
open Erdos918

namespace OpenProofs.Erdos918

universe u

theorem erdos_918.variants.eq_aleph_0.parts.i :
    ¬∃ (V : Type u) (G : SimpleGraph V), #V = ℵ_ 2 ∧ G.chromaticCardinal = ℵ_ 2 ∧
      ∀ (W : Set V) (_ : #W = ℵ₁), (G.induce W).chromaticCardinal = ℵ₀ := by
  rintro ⟨V, G, hV, -, hsub⟩
  have hle : (ℵ₁ : Cardinal.{u}) ≤ #V := by
    rw [hV]
    exact Cardinal.aleph_le_aleph.mpr (by norm_num)
  obtain ⟨W₀, hW₀⟩ := Cardinal.le_mk_iff_exists_set.mp hle
  have hchr₀ : (G.induce W₀).chromaticCardinal = ℵ₀ := hsub W₀ hW₀
  have hne : {κ : Cardinal.{u} | ∃ (C : Type u) (_ : #C = κ), Nonempty ((G.induce W₀).Coloring C)}.Nonempty :=
    ⟨#W₀, W₀, rfl, ⟨SimpleGraph.Coloring.mk id fun h => (G.induce W₀).ne_of_adj h⟩⟩
  have hmem : (G.induce W₀).chromaticCardinal ∈
      {κ : Cardinal.{u} | ∃ (C : Type u) (_ : #C = κ), Nonempty ((G.induce W₀).Coloring C)} :=
    csInf_mem hne
  rw [hchr₀] at hmem
  obtain ⟨C, hC, ⟨c⟩⟩ := hmem
  have hex : ∃ a : C, (ℵ₁ : Cardinal.{u}) ≤ #{x : W₀ | c x = a} := by
    by_contra hall
    push Not at hall
    have hle_a0 : ∀ a : C, #{x : W₀ | c x = a} ≤ (ℵ₀ : Cardinal.{u}) := fun a => by
      have hlt : #{x : W₀ | c x = a} < Order.succ (ℵ₀ : Cardinal.{u}) := by
        simpa [Cardinal.succ_aleph0] using hall a
      exact Order.le_of_lt_succ hlt
    have hsum : #W₀ ≤ Cardinal.sum (fun a : C => #{x : W₀ | c x = a}) := by
      have hbij : #W₀ = #(Σ a : C, {x : W₀ | c x = a}) := by
        refine Cardinal.mk_congr
          { toFun := fun x => ⟨c x, ⟨x, rfl⟩⟩
            invFun := fun p => p.2.1
            left_inv := fun _ => rfl
            right_inv := fun ⟨a, ⟨x, hx⟩⟩ => by subst hx; rfl }
      rw [hbij, Cardinal.mk_sigma]
    have hsum_le : Cardinal.sum (fun a : C => #{x : W₀ | c x = a}) ≤ #C * (ℵ₀ : Cardinal.{u}) := by
      calc
        Cardinal.sum (fun a : C => #{x : W₀ | c x = a})
            ≤ Cardinal.sum (fun _ : C => (ℵ₀ : Cardinal.{u})) := Cardinal.sum_le_sum _ _ hle_a0
        _ = #C * (ℵ₀ : Cardinal.{u}) := by simp [Cardinal.sum_const]
    have hmul : #C * (ℵ₀ : Cardinal.{u}) = ℵ₀ := by
      rw [hC, Cardinal.mul_eq_max le_rfl le_rfl, max_self]
    have hW₀_le : (ℵ₁ : Cardinal.{u}) ≤ ℵ₀ := by
      rw [← hW₀, ← hmul]
      exact hsum.trans hsum_le
    exact not_lt_of_ge hW₀_le Cardinal.aleph0_lt_aleph_one
  obtain ⟨a, ha⟩ := hex
  let I : Set V := Subtype.val '' {x : W₀ | c x = a}
  have hI : (ℵ₁ : Cardinal.{u}) ≤ #I := by
    have heq : #I = #{x : W₀ | c x = a} := Cardinal.mk_image_eq Subtype.val_injective
    rwa [heq]
  obtain ⟨W₁, hW₁_sub, hW₁_card⟩ := Cardinal.le_mk_iff_exists_subset.mp hI
  have hchr₁ : (G.induce W₁).chromaticCardinal = ℵ₀ := hsub W₁ hW₁_card
  have hcol : Nonempty ((G.induce W₁).Coloring PUnit.{u + 1}) := by
    refine ⟨SimpleGraph.Coloring.mk (fun _ => PUnit.unit) fun {u v} huv => ?_⟩
    obtain ⟨u', hu', hu_eq⟩ := hW₁_sub u.2
    obtain ⟨v', hv', hv_eq⟩ := hW₁_sub v.2
    have huv' : (G.induce W₀).Adj u' v' := by
      change G.Adj u'.1 v'.1
      rw [hu_eq, hv_eq]
      exact huv
    have hne_c : c u' ≠ c v' := c.valid huv'
    have heq_c : c u' = c v' := hu'.trans hv'.symm
    exact absurd heq_c hne_c
  have hle1 : (G.induce W₁).chromaticCardinal ≤ 1 :=
    csInf_le (OrderBot.bddBelow _) ⟨PUnit.{u + 1}, Cardinal.mk_punit, hcol⟩
  rw [hchr₁] at hle1
  exact not_lt_of_ge hle1 Cardinal.one_lt_aleph0

end OpenProofs.Erdos918
