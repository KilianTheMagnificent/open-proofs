import FormalConjectures.ErdosProblems.«150»
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite

/-! Finite minimal-cut certificates and the parallel-path construction. -/

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

namespace OpenProofs.Lib.MinimalVertexCuts
open Erdos150

noncomputable def mvc_finset_cut {V : Type*} (G : SimpleGraph V) (T : Finset V) : Prop :=
  ¬ (G.induce (T : Set V)ᶜ).Preconnected ∧
    ∀ S : Finset V, S ⊂ T → (G.induce (S : Set V)ᶜ).Preconnected

noncomputable instance mvc_finset_decidable {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) :
    Decidable (mvc_finset_cut G T) := by
  unfold mvc_finset_cut
  infer_instance

theorem mvc_finset_iff {V : Type*} [Fintype V] (G : SimpleGraph V) (T : Finset V) :
    mvc_finset_cut G T ↔ IsMinimalCut G (T : Set V) := by
  classical
  constructor
  · rintro ⟨h, hm⟩
    refine ⟨h, ?_⟩
    intro S hS
    have hs : S.toFinset ⊂ T := by
      rw [← Finset.coe_ssubset, Set.coe_toFinset]
      exact hS
    have he : (S.toFinset : Set V) = S := Set.coe_toFinset S
    have hh := hm S.toFinset hs
    rw [he] at hh
    exact hh
  · rintro ⟨h, hm⟩
    exact ⟨h, fun S hS => hm S (Finset.coe_ssubset.mpr hS)⟩

theorem mvc_count_le_max {n : ℕ} (G : SimpleGraph (Fin n)) :
    {T : Set (Fin n) | IsMinimalCut G T}.ncard ≤ maxMinimalCuts n := by
  apply le_csSup
  · refine ⟨2 ^ n, ?_⟩
    rintro k ⟨H, rfl⟩
    simpa only [Nat.card_eq_fintype_card, Fintype.card_set, Fintype.card_fin] using
      ({T : Set (Fin n) | IsMinimalCut H T}.ncard_le_card)
  · exact ⟨G, rfl⟩

abbrev mvc_V (m : ℕ) := Bool ⊕ (Fin m × Fin 3)

noncomputable def mvc_path_edge {m : ℕ} (x y : mvc_V m) : Prop :=
  ∃ i : Fin m,
    (x = .inl false ∧ y = .inr (i, 0)) ∨
    (x = .inr (i, 0) ∧ y = .inr (i, 1)) ∨
    (x = .inr (i, 1) ∧ y = .inr (i, 2)) ∨
    (x = .inr (i, 2) ∧ y = .inl true)

noncomputable def mvc_paths (m : ℕ) : SimpleGraph (mvc_V m) where
  Adj x y := mvc_path_edge x y ∨ mvc_path_edge y x
  symm.symm _ _ h := h.symm
  loopless.irrefl x h := by
    rcases h with ⟨i, h⟩ | ⟨i, h⟩
    all_goals
      rcases h with h | h | h | h
      all_goals rcases h with ⟨hx, hy⟩; simp_all

noncomputable def mvc_cut {m : ℕ} (f : Fin m → Fin 3) : Set (mvc_V m) :=
  {v | match v with
    | .inl _ => False
    | .inr (i, j) => j = f i}

noncomputable def mvc_side {m : ℕ} (f : Fin m → Fin 3) (v : mvc_V m) : Prop :=
  match v with
  | .inl b => b = false
  | .inr (i, j) => j < f i

theorem mvc_edge_preserves {m : ℕ} (f : Fin m → Fin 3) {x y : mvc_V m}
    (hx : x ∉ mvc_cut f) (hy : y ∉ mvc_cut f) (h : (mvc_paths m).Adj x y) :
    mvc_side f x ↔ mvc_side f y := by
  rcases h with ⟨i, h⟩ | ⟨i, h⟩
  all_goals
    rcases h with h | h | h | h
    all_goals
      rcases h with ⟨rfl, rfl⟩
      simp only [mvc_cut, Set.mem_ofPred_eq, mvc_side, Fin.lt_def, Fin.ext_iff,
        Bool.true_eq_false, true_iff, iff_true, false_iff, iff_false,
        eq_self] at *
      omega

theorem mvc_cut_disconnects {m : ℕ} (f : Fin m → Fin 3) :
    ¬ ((mvc_paths m).induce (mvc_cut f)ᶜ).Preconnected := by
  intro hc
  let x : ↥((mvc_cut f)ᶜ) := ⟨Sum.inl false, by simp [mvc_cut]⟩
  let y : ↥((mvc_cut f)ᶜ) := ⟨Sum.inl true, by simp [mvc_cut]⟩
  have hp : ∀ {u v : ↥((mvc_cut f)ᶜ)},
      ((mvc_paths m).induce (mvc_cut f)ᶜ).Reachable u v →
        (mvc_side f u.val ↔ mvc_side f v.val) := by
    rintro u v ⟨p⟩
    induction p with
    | nil => rfl
    | @cons u v w h p ih =>
      exact (mvc_edge_preserves f u.property v.property h).trans ih
  have hh := hp (hc x y)
  simp [x, y, mvc_side] at hh

theorem mvc_cut_injective {m : ℕ} : Function.Injective (@mvc_cut m) := by
  intro f g h
  funext i
  have hx : Sum.inr (i, f i) ∈ mvc_cut f := rfl
  rw [h] at hx
  exact hx

theorem mvc_left_out {m : ℕ} {f : Fin m → Fin 3} {S : Set (mvc_V m)}
    (hS : S ⊆ mvc_cut f) : Sum.inl false ∉ S := by
  intro h
  exact hS h

theorem mvc_right_out {m : ℕ} {f : Fin m → Fin 3} {S : Set (mvc_V m)}
    (hS : S ⊆ mvc_cut f) : Sum.inl true ∉ S := by
  intro h
  exact hS h

theorem mvc_edge_0 {m : ℕ} (i : Fin m) :
    (mvc_paths m).Adj (.inl false) (.inr (i, 0)) :=
  Or.inl ⟨i, Or.inl ⟨rfl, rfl⟩⟩

theorem mvc_edge_1 {m : ℕ} (i : Fin m) :
    (mvc_paths m).Adj (.inr (i, 0)) (.inr (i, 1)) :=
  Or.inl ⟨i, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩

theorem mvc_edge_2 {m : ℕ} (i : Fin m) :
    (mvc_paths m).Adj (.inr (i, 1)) (.inr (i, 2)) :=
  Or.inl ⟨i, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩

theorem mvc_edge_3 {m : ℕ} (i : Fin m) :
    (mvc_paths m).Adj (.inr (i, 2)) (.inl true) :=
  Or.inl ⟨i, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩

theorem mvc_attach {m : ℕ} {f : Fin m → Fin 3} {S : Set (mvc_V m)}
    (hS : S ⊆ mvc_cut f) (v : ↥(Sᶜ)) :
    ((mvc_paths m).induce Sᶜ).Reachable v ⟨.inl false, mvc_left_out hS⟩ ∨
    ((mvc_paths m).induce Sᶜ).Reachable v ⟨.inl true, mvc_right_out hS⟩ := by
  rcases v with ⟨b | ⟨i, j⟩, hv⟩
  · cases b
    · exact Or.inl SimpleGraph.Reachable.rfl
    · exact Or.inr SimpleGraph.Reachable.rfl
  · fin_cases j
    · exact Or.inl (SimpleGraph.Adj.reachable (mvc_edge_0 i).symm)
    · by_cases hf : f i = 0
      · have hn : Sum.inr (i, (2 : Fin 3)) ∉ S := by
          intro hh
          have he := hS hh
          change (2 : Fin 3) = f i at he
          simp [hf] at he
        have h12 : ((mvc_paths m).induce Sᶜ).Adj ⟨.inr (i, 1), hv⟩ ⟨.inr (i, 2), hn⟩ :=
          mvc_edge_2 i
        have h2r : ((mvc_paths m).induce Sᶜ).Adj ⟨.inr (i, 2), hn⟩
            ⟨.inl true, mvc_right_out hS⟩ := mvc_edge_3 i
        exact Or.inr (h12.reachable.trans h2r.reachable)
      · have hn : Sum.inr (i, (0 : Fin 3)) ∉ S := by
          intro hh
          exact hf (hS hh).symm
        have h10 : ((mvc_paths m).induce Sᶜ).Adj ⟨.inr (i, 1), hv⟩ ⟨.inr (i, 0), hn⟩ :=
          (mvc_edge_1 i).symm
        have h0l : ((mvc_paths m).induce Sᶜ).Adj ⟨.inr (i, 0), hn⟩
            ⟨.inl false, mvc_left_out hS⟩ := (mvc_edge_0 i).symm
        exact Or.inl (h10.reachable.trans h0l.reachable)
    · exact Or.inr (SimpleGraph.Adj.reachable (mvc_edge_3 i))

theorem mvc_proper_connected {m : ℕ} (f : Fin m → Fin 3) (S : Set (mvc_V m))
    (hS : S ⊂ mvc_cut f) : ((mvc_paths m).induce Sᶜ).Preconnected := by
  obtain ⟨x, hx, hxs⟩ := Set.exists_of_ssubset hS
  obtain ⟨i, hi⟩ : ∃ i : Fin m, Sum.inr (i, f i) ∉ S := by
    rcases x with b | ⟨i, j⟩
    · exact hx.elim
    · change j = f i at hx
      exact ⟨i, by simpa only [hx] using hxs⟩
  have hout (j : Fin 3) : Sum.inr (i, j) ∉ S := by
    intro hh
    have he : j = f i := hS.1 hh
    exact hi (by simpa only [he] using hh)
  let l : ↥(Sᶜ) := ⟨.inl false, mvc_left_out hS.1⟩
  let r : ↥(Sᶜ) := ⟨.inl true, mvc_right_out hS.1⟩
  let a : ↥(Sᶜ) := ⟨.inr (i, 0), hout 0⟩
  let b : ↥(Sᶜ) := ⟨.inr (i, 1), hout 1⟩
  let c : ↥(Sᶜ) := ⟨.inr (i, 2), hout 2⟩
  have hla : ((mvc_paths m).induce Sᶜ).Adj l a := mvc_edge_0 i
  have hab : ((mvc_paths m).induce Sᶜ).Adj a b := mvc_edge_1 i
  have hbc : ((mvc_paths m).induce Sᶜ).Adj b c := mvc_edge_2 i
  have hcr : ((mvc_paths m).induce Sᶜ).Adj c r := mvc_edge_3 i
  have hbridge := hla.reachable.trans (hab.reachable.trans (hbc.reachable.trans hcr.reachable))
  have hall (v : ↥(Sᶜ)) : ((mvc_paths m).induce Sᶜ).Reachable v l := by
    rcases mvc_attach hS.1 v with h | h
    · exact h
    · exact h.trans hbridge.symm
  exact fun u v => (hall u).trans (hall v).symm

theorem mvc_paths_minimal {m : ℕ} (f : Fin m → Fin 3) :
    IsMinimalCut (mvc_paths m) (mvc_cut f) :=
  ⟨mvc_cut_disconnects f, mvc_proper_connected f⟩

theorem mvc_iso_minimal {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {T : Set V} (ht : IsMinimalCut G T) : IsMinimalCut H (e '' T) := by
  have hc (R : Set V) : (G.induce R).Preconnected ↔ (H.induce (e '' R)).Preconnected :=
    (e.induce e.injective.bijOn_image).preconnected_iff
  have hbij : Function.Bijective e := e.bijective
  constructor
  · intro hH
    apply ht.1
    apply (hc Tᶜ).mpr
    rw [Set.image_compl_eq hbij]
    exact hH
  · intro S hS
    have hR : e ⁻¹' S ⊂ T := by
      constructor
      · intro x hx
        obtain ⟨y, hy, he⟩ := hS.1 hx
        exact e.injective he ▸ hy
      · intro hT
        apply hS.2
        rintro _ ⟨x, hx, rfl⟩
        exact hT hx
    have hh := (hc (e ⁻¹' S)ᶜ).mp (ht.2 _ hR)
    have him : e '' (e ⁻¹' S) = S := Set.image_preimage_eq _ e.surjective
    rw [Set.image_compl_eq hbij, him] at hh
    exact hh

theorem mvc_seymour (m : ℕ) : 3 ^ m ≤ maxMinimalCuts (3 * m + 2) := by
  classical
  have hcard : Fintype.card (mvc_V m) = 3 * m + 2 := by
    simp only [mvc_V, Fintype.card_sum, Fintype.card_bool, Fintype.card_prod,
      Fintype.card_fin]
    omega
  let H := (mvc_paths m).overFin hcard
  let e := (mvc_paths m).overFinIso hcard
  let F : (Fin m → Fin 3) → Set (Fin (3 * m + 2)) := fun f => e '' mvc_cut f
  have hinj : Function.Injective F :=
    e.injective.image_injective.comp mvc_cut_injective
  have hr : Set.range F ⊆ {T | IsMinimalCut H T} := by
    rintro _ ⟨f, rfl⟩
    exact mvc_iso_minimal e (mvc_paths_minimal f)
  have hnum : (Set.range F).ncard = 3 ^ m := by
    rw [Set.ncard_range_of_injective hinj]
    simp only [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin]
  calc
    3 ^ m = (Set.range F).ncard := hnum.symm
    _ ≤ {T | IsMinimalCut H T}.ncard := Set.ncard_le_ncard hr
    _ ≤ maxMinimalCuts (3 * m + 2) := mvc_count_le_max H

end OpenProofs.Lib.MinimalVertexCuts
