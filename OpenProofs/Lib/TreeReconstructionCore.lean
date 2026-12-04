import FormalConjectures.Wikipedia.ReconstructionConjecture
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Core helpers for tree reconstruction (Kelly 1957)

Kelly's lemma, recognition of trees, degrees, leaves, diameter, Jordan's center theorem for
even and odd diameter trees, branch/limb partitions via graph distance, rooted tree isomorphisms
and rooted copy counts, and the double-broom subgraph criterion.
-/

set_option maxHeartbeats 1600000

open ReconstructionConjecture SimpleGraph

namespace OpenProofs.Lib.TreeRecon

noncomputable section

/- Section 1: Graph induction isomorphisms and Kelly's lemma -/

def isoInduceImage {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (s : Set V) : G.induce s ≃g H.induce (e '' s) where
  toEquiv := Equiv.Set.image e s e.injective
  map_rel_iff' := fun {_ _} => e.map_rel_iff

def induceInduceIso {V : Type*} (G : SimpleGraph V) (s : Set V) (t : Set s) :
    (G.induce s).induce t ≃g G.induce (Subtype.val '' t) where
  toEquiv := Equiv.Set.image Subtype.val t Subtype.val_injective
  map_rel_iff' := fun {_ _} => Iff.rfl

def comapEquivIso {α β : Type*} (G : SimpleGraph β) (e : α ≃ β) :
    G.comap e ≃g G where
  toEquiv := e
  map_rel_iff' := fun {_ _} => Iff.rfl

def induceSetEqIso {V : Type*} (G : SimpleGraph V) {s t : Set V} (h : s = t) :
    G.induce s ≃g G.induce t where
  toEquiv := Equiv.setCongr h
  map_rel_iff' := fun {_ _} => Iff.rfl

lemma map_subtype_eq_self {V : Type*} {s : Set V} [DecidablePred (· ∈ s)]
    {S : Finset V} (hS : (S : Set V) ⊆ s) :
    (S.subtype (· ∈ s)).map (Function.Embedding.subtype _) = S := by
  ext x
  simp only [Finset.mem_map, Finset.mem_subtype, Function.Embedding.coe_subtype, Subtype.exists]
  exact ⟨fun ⟨y, _, hy, hyx⟩ => hyx ▸ hy, fun hx => ⟨x, hS hx, hx, rfl⟩⟩

def inducedCopyCount {V : Type*} [Finite V] {k : ℕ}
    (F : SimpleGraph (Fin k)) (G : SimpleGraph V) : ℕ := by
  classical
  haveI : Fintype V := Fintype.ofFinite V
  exact (Finset.univ.filter fun S : Finset V =>
    Nonempty (F ≃g G.induce (S : Set V))).card

lemma inducedCopyCount_eq_card {V : Type*} [Fintype V] {k : ℕ}
    (F : SimpleGraph (Fin k)) (G : SimpleGraph V)
    [DecidablePred fun S : Finset V => Nonempty (F ≃g G.induce (S : Set V))] :
    inducedCopyCount F G =
      (Finset.univ.filter fun S : Finset V => Nonempty (F ≃g G.induce (S : Set V))).card := by
  classical
  unfold inducedCopyCount
  congr 1
  ext S
  simp

lemma inducedCopyCount_pos_iff {V : Type*} [Fintype V] {k : ℕ}
    (F : SimpleGraph (Fin k)) (G : SimpleGraph V) :
    0 < inducedCopyCount F G ↔ ∃ S : Finset V, Nonempty (F ≃g G.induce (S : Set V)) := by
  classical
  rw [inducedCopyCount_eq_card, Finset.card_pos]
  constructor
  · rintro ⟨S, hS⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    exact ⟨S, hS⟩
  · rintro ⟨S, hS⟩
    exact ⟨S, by simp [hS]⟩

lemma card_eq_of_iso_induce {V : Type*} {k : ℕ} {F : SimpleGraph (Fin k)}
    {G : SimpleGraph V} {S : Finset V} (e : F ≃g G.induce (S : Set V)) :
    S.card = k := by
  have h := Fintype.card_congr e.toEquiv
  simpa using h.symm

lemma inducedCopyCount_congr {V W : Type*} [Finite V] [Finite W] {k : ℕ}
    (F : SimpleGraph (Fin k)) {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    inducedCopyCount F G = inducedCopyCount F H := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have : Fintype W := Fintype.ofFinite W
  rw [inducedCopyCount_eq_card, inducedCopyCount_eq_card]
  refine Finset.card_bij (fun S _ => S.map e.toEquiv.toEmbedding) ?_ ?_ ?_
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
    obtain ⟨f⟩ := hS
    have hset : (e : V → W) '' (S : Set V) = (S.map e.toEquiv.toEmbedding : Set W) := by
      ext w
      simp
    exact ⟨(f.trans (isoInduceImage e (S : Set V))).trans (induceSetEqIso H hset)⟩
  · intro S₁ _ S₂ _ hEq
    exact Finset.map_injective _ hEq
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
    obtain ⟨f⟩ := hT
    refine ⟨T.map e.symm.toEquiv.toEmbedding, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hset : (e.symm : W → V) '' (T : Set W) = (T.map e.symm.toEquiv.toEmbedding : Set V) := by
        ext v
        simp
      exact ⟨(f.trans (isoInduceImage e.symm (T : Set W))).trans (induceSetEqIso G hset)⟩
    · ext w
      simp only [Finset.mem_map, Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨v, ⟨w', hw', rfl⟩, hvw⟩
        have : w' = w := by simpa using hvw
        exact this ▸ hw'
      · intro hw
        exact ⟨e.symm w, ⟨w, hw, rfl⟩, e.apply_symm_apply w⟩

lemma kelly_double_count {V : Type*} [Fintype V] {k : ℕ}
    (F : SimpleGraph (Fin k)) (G : SimpleGraph V) :
    (Fintype.card V - k) * inducedCopyCount F G =
      ∑ v : V, inducedCopyCount F (G.induce ({v}ᶜ : Set V)) := by
  classical
  let A : Finset (Finset V) :=
    Finset.univ.filter fun S : Finset V => Nonempty (F ≃g G.induce (S : Set V))
  let B : (v : V) → Finset (Finset ({v}ᶜ : Set V)) := fun v =>
    Finset.univ.filter fun T : Finset ({v}ᶜ : Set V) =>
      Nonempty (F ≃g (G.induce ({v}ᶜ : Set V)).induce (T : Set ({v}ᶜ : Set V)))
  have hLHS : (Fintype.card V - k) * inducedCopyCount F G = (A.sigma fun S => Sᶜ).card := by
    rw [inducedCopyCount_eq_card, Finset.card_sigma]
    have hsum : ∑ S ∈ A, (Sᶜ : Finset V).card = ∑ _S ∈ A, (Fintype.card V - k) := by
      refine Finset.sum_congr rfl fun S hS => ?_
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hS
      obtain ⟨e⟩ := hS
      rw [Finset.card_compl, card_eq_of_iso_induce e]
    rw [hsum, Finset.sum_const, smul_eq_mul, mul_comm]
  have hRHS : (∑ v : V, inducedCopyCount F (G.induce ({v}ᶜ : Set V))) =
      ((Finset.univ : Finset V).sigma B).card := by
    rw [Finset.card_sigma]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [inducedCopyCount_eq_card]
  rw [hLHS, hRHS]
  symm
  refine Finset.card_bij
    (fun (p : (v : V) × Finset ({v}ᶜ : Set V)) _ =>
      (⟨p.2.map (Function.Embedding.subtype _), p.1⟩ : (S : Finset V) × V)) ?_ ?_ ?_
  · rintro ⟨v, T⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and, B, A, Finset.mem_filter,
      Finset.mem_compl] at hp ⊢
    obtain ⟨e⟩ := hp
    have hset : Subtype.val '' (T : Set ({v}ᶜ : Set V)) =
        (T.map (Function.Embedding.subtype _) : Set V) := by
      ext x
      simp
    refine ⟨⟨(e.trans (induceInduceIso G ({v}ᶜ : Set V) (T : Set ({v}ᶜ : Set V)))).trans
      (induceSetEqIso G hset)⟩, ?_⟩
    simp only [Finset.mem_map, Function.Embedding.coe_subtype, not_exists, not_and]
    intro x _ hxv
    exact x.2 hxv
  · rintro ⟨v₁, T₁⟩ _ ⟨v₂, T₂⟩ _ hEq
    have hv : v₁ = v₂ := congrArg Sigma.snd hEq
    subst hv
    have hT : T₁.map (Function.Embedding.subtype _) = T₂.map (Function.Embedding.subtype _) :=
      congrArg Sigma.fst hEq
    exact congrArg (Sigma.mk v₁) (Finset.map_injective _ hT)
  · rintro ⟨S, v⟩ hp
    simp only [Finset.mem_sigma, A, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_compl] at hp
    obtain ⟨⟨e⟩, hvS⟩ := hp
    have hS : (S : Set V) ⊆ ({v}ᶜ : Set V) := by
      intro x hx hxv
      exact hvS (hxv ▸ hx)
    let T : Finset ({v}ᶜ : Set V) := S.subtype (· ∈ ({v}ᶜ : Set V))
    have hTmap : T.map (Function.Embedding.subtype _) = S := map_subtype_eq_self hS
    refine ⟨⟨v, T⟩, ?_, by simp [hTmap]⟩
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and, B, Finset.mem_filter]
    have hset : Subtype.val '' (T : Set ({v}ᶜ : Set V)) = (S : Set V) := by
      rw [← hTmap]
      ext x
      simp
    have hiso : (G.induce ({v}ᶜ : Set V)).induce (T : Set ({v}ᶜ : Set V)) ≃g G.induce (S : Set V) :=
      (induceInduceIso G ({v}ᶜ : Set V) (T : Set ({v}ᶜ : Set V))).trans (induceSetEqIso G hset)
    exact ⟨e.trans hiso.symm⟩

lemma kelly_lemma {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (h : Hypomorphic G H)
    {k : ℕ} (hk : k < Fintype.card V) (F : SimpleGraph (Fin k)) :
    inducedCopyCount F G = inducedCopyCount F H := by
  obtain ⟨σ, hσ⟩ := h
  have hcard : Fintype.card V = Fintype.card W := Fintype.card_congr σ
  have hmul : (Fintype.card V - k) * inducedCopyCount F G =
      (Fintype.card V - k) * inducedCopyCount F H := by
    rw [kelly_double_count F G]
    have hsum : (∑ v : V, inducedCopyCount F (G.induce ({v}ᶜ : Set V))) =
        ∑ w : W, inducedCopyCount F (H.induce ({w}ᶜ : Set W)) := by
      refine Fintype.sum_equiv σ _ _ fun v => ?_
      obtain ⟨e⟩ := hσ v
      exact inducedCopyCount_congr F e
    rw [hsum, ← kelly_double_count F H, ← hcard]
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < Fintype.card V - k) hmul

/- Section 2: Recognizing trees, edges, degrees, and leaves -/

lemma connected_of_two_connected_cards {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hcard : 3 ≤ Fintype.card V) {u v : V} (huv : u ≠ v)
    (hu : (G.induce ({u}ᶜ : Set V)).Connected) (hv : (G.induce ({v}ᶜ : Set V)).Connected) :
    G.Connected := by
  classical
  have hlt : ({u, v} : Finset V).card < (Finset.univ : Finset V).card := by
    have h2 : ({u, v} : Finset V).card ≤ 2 := Finset.card_le_two
    rw [Finset.card_univ]
    omega
  obtain ⟨w, -, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
  obtain ⟨hwu, hwv⟩ := hw
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨w, fun x => ?_⟩
  by_cases hxu : x = u
  · subst hxu
    exact (hv ⟨w, hwv⟩ ⟨x, huv⟩).map (SimpleGraph.Embedding.induce ({v}ᶜ : Set V)).toHom
  · exact (hu ⟨w, hwu⟩ ⟨x, hxu⟩).map (SimpleGraph.Embedding.induce ({u}ᶜ : Set V)).toHom

lemma inducedCopyCount_top_fin2 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    inducedCopyCount (⊤ : SimpleGraph (Fin 2)) G = G.edgeFinset.card := by
  classical
  rw [inducedCopyCount_eq_card]
  refine Finset.card_bij
    (fun (S : Finset V) hS => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
      let e := Classical.choice hS
      exact s((e 0).1, (e 1).1)) ?_ ?_ ?_
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    let e := Classical.choice hS
    rw [mem_edgeFinset, mem_edgeSet]
    exact e.map_rel_iff.mpr (by decide : (⊤ : SimpleGraph (Fin 2)).Adj 0 1)
  · intro S₁ hS₁ S₂ hS₂ hEq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS₁ hS₂
    let e₁ := Classical.choice hS₁
    let e₂ := Classical.choice hS₂
    have hS1_eq : S₁ = {(e₁ 0).1, (e₁ 1).1} := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hx
        have hback : (e₁ (e₁.symm ⟨x, hx⟩)).1 = x := congrArg Subtype.val (e₁.apply_symm_apply ⟨x, hx⟩)
        rcases Fin.eq_zero_or_eq_succ (e₁.symm ⟨x, hx⟩) with h0 | ⟨j, hj⟩
        · left; rw [h0] at hback; exact hback.symm
        · right
          have h1 : j.succ = 1 := by fin_cases j; rfl
          rw [hj, h1] at hback; exact hback.symm
      · rintro (rfl | rfl)
        · exact (e₁ 0).2
        · exact (e₁ 1).2
    have hS2_eq : S₂ = {(e₂ 0).1, (e₂ 1).1} := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hx
        have hback : (e₂ (e₂.symm ⟨x, hx⟩)).1 = x := congrArg Subtype.val (e₂.apply_symm_apply ⟨x, hx⟩)
        rcases Fin.eq_zero_or_eq_succ (e₂.symm ⟨x, hx⟩) with h0 | ⟨j, hj⟩
        · left; rw [h0] at hback; exact hback.symm
        · right
          have h1 : j.succ = 1 := by fin_cases j; rfl
          rw [hj, h1] at hback; exact hback.symm
      · rintro (rfl | rfl)
        · exact (e₂ 0).2
        · exact (e₂ 1).2
    rw [hS1_eq, hS2_eq]
    rw [Sym2.eq_iff] at hEq
    rcases hEq with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · rw [h0, h1]
    · rw [h0, h1, Finset.pair_comm]
  · intro e he
    induction e using Sym2.ind with
    | _ u v =>
      rw [mem_edgeFinset, mem_edgeSet] at he
      have huv : u ≠ v := he.ne
      let S : Finset V := {u, v}
      have hS_iso : Nonempty ((⊤ : SimpleGraph (Fin 2)) ≃g G.induce (S : Set V)) := by
        refine ⟨⟨{
          toFun := fun i => if i = 0 then ⟨u, by simp [S]⟩ else ⟨v, by simp [S]⟩
          invFun := fun x => if x.1 = u then 0 else 1
          left_inv := fun i => by fin_cases i <;> simp [huv.symm]
          right_inv := fun ⟨x, hx⟩ => by
            simp only [S, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> simp [huv.symm]
        }, fun {a b} => ?_⟩⟩
        fin_cases a <;> fin_cases b <;> simp [he, he.symm]
      refine ⟨S, by simp [hS_iso], ?_⟩
      dsimp only
      set f := Classical.choice hS_iso
      have hf0 : (f 0).1 ∈ S := (f 0).2
      have hf1 : (f 1).1 ∈ S := (f 1).2
      have hne : (f 0).1 ≠ (f 1).1 := fun h => by
        have : f 0 = f 1 := Subtype.ext h
        exact absurd (f.injective this) (by decide)
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hf0 hf1
      rcases hf0 with h0 | h0 <;> rcases hf1 with h1 | h1
      · exact absurd (h0.trans h1.symm) hne
      · rw [h0, h1]
      · rw [h0, h1, Sym2.eq_swap]
      · exact absurd (h0.trans h1.symm) hne

lemma card_edgeFinset_eq_of_hypomorphic {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hV : 3 ≤ Fintype.card V) (h : Hypomorphic G H) :
    G.edgeFinset.card = H.edgeFinset.card := by
  rw [← inducedCopyCount_top_fin2 G, ← inducedCopyCount_top_fin2 H]
  exact kelly_lemma h (by omega) (⊤ : SimpleGraph (Fin 2))

lemma isTree_of_hypomorphic {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hV : 3 ≤ Fintype.card V) (hG : G.IsTree) (h : Hypomorphic G H) :
    H.IsTree := by
  classical
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hW : 3 ≤ Fintype.card W := by rw [← h.card_eq]; exact hV
  obtain ⟨u, v, huv, hdu, hdv⟩ := hG.exists_ne_and_degree_eq_one
  have hGu : (G.induce ({u}ᶜ : Set V)).Connected :=
    hG.connected.induce_compl_singleton_of_degree_eq_one hdu
  have hGv : (G.induce ({v}ᶜ : Set V)).Connected :=
    hG.connected.induce_compl_singleton_of_degree_eq_one hdv
  obtain ⟨σ, hσ⟩ := h
  obtain ⟨eu⟩ := hσ u
  obtain ⟨ev⟩ := hσ v
  have hHu : (H.induce ({σ u}ᶜ : Set W)).Connected := eu.connected_iff.mp hGu
  have hHv : (H.induce ({σ v}ᶜ : Set W)).Connected := ev.connected_iff.mp hGv
  have hHconn : H.Connected :=
    connected_of_two_connected_cards hW (fun heq => huv (σ.injective heq)) hHu hHv
  have hE : G.edgeFinset.card = H.edgeFinset.card :=
    card_edgeFinset_eq_of_hypomorphic hV ⟨σ, hσ⟩
  rw [isTree_iff_connected_and_card]
  refine ⟨hHconn, ?_⟩
  have hGe := hG.card_edgeFinset
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card, ← hE,
    hGe, Fintype.card_congr σ]

lemma card_edgeFinset_induce_compl_add_degree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (G.induce ({v}ᶜ : Set V)).edgeFinset.card + G.degree v = G.edgeFinset.card := by
  classical
  rw [← G.card_incidenceFinset_eq_degree v]
  have hpart : G.edgeFinset =
      (G.edgeFinset.filter fun e => v ∉ e) ∪ (G.edgeFinset.filter fun e => v ∈ e) := by
    ext e
    simp only [Finset.mem_union, Finset.mem_filter]
    tauto
  have hdisj : Disjoint (G.edgeFinset.filter fun e => v ∉ e)
      (G.edgeFinset.filter fun e => v ∈ e) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1 h2
  rw [hpart, Finset.card_union_of_disjoint hdisj]
  congr 1
  · refine Finset.card_bij (fun e _ => e.map Subtype.val) ?_ ?_ ?_
    · intro e he
      induction e using Sym2.ind with
      | _ a b =>
        simp only [mem_edgeFinset, mem_edgeSet, comap_adj, Function.Embedding.coe_subtype,
          Finset.mem_filter, Sym2.map_mk, Sym2.mem_iff, not_or] at he ⊢
        exact ⟨he, Ne.symm a.2, Ne.symm b.2⟩
    · intro e₁ _ e₂ _ hEq
      exact Sym2.map.injective Subtype.val_injective hEq
    · intro e he
      induction e using Sym2.ind with
      | _ a b =>
        simp only [Finset.mem_filter, mem_edgeFinset, mem_edgeSet, Sym2.mem_iff, not_or] at he
        refine ⟨s(⟨a, Ne.symm he.2.1⟩, ⟨b, Ne.symm he.2.2⟩), ?_, by simp⟩
        simp [he.1]
  · congr 1
    ext e
    simp [SimpleGraph.mem_incidenceFinset, SimpleGraph.incidenceSet]

lemma card_edgeFinset_congr {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) : G.edgeFinset.card = H.edgeFinset.card := by
  rw [← inducedCopyCount_top_fin2 G, ← inducedCopyCount_top_fin2 H]
  exact inducedCopyCount_congr (⊤ : SimpleGraph (Fin 2)) e

lemma degree_eq_of_hypomorphic {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hV : 3 ≤ Fintype.card V) {σ : V ≃ W}
    (hσ : ∀ v : V, Nonempty (G.induce ({v}ᶜ : Set V) ≃g H.induce ({σ v}ᶜ : Set W)))
    (v : V) : G.degree v = H.degree (σ v) := by
  classical
  have hE : G.edgeFinset.card = H.edgeFinset.card :=
    card_edgeFinset_eq_of_hypomorphic hV ⟨σ, hσ⟩
  obtain ⟨ev⟩ := hσ v
  have hEv : (G.induce ({v}ᶜ : Set V)).edgeFinset.card =
      (H.induce ({σ v}ᶜ : Set W)).edgeFinset.card := card_edgeFinset_congr ev
  have h1 := card_edgeFinset_induce_compl_add_degree G v
  have h2 := card_edgeFinset_induce_compl_add_degree H (σ v)
  omega

/- Section 3: Paths, distances, and induced subtrees -/

lemma tree_path_length_eq_dist {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {u v : V} {p : T.Walk u v} (hp : p.IsPath) : p.length = T.dist u v := by
  obtain ⟨q, hq, hqlen⟩ := (hT.connected u v).exists_path_of_dist
  have hqp : q = p := (hT.existsUnique_path u v).unique hq hp
  rw [← hqp, hqlen]

lemma tree_exists_isPath_length_eq_dist {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    (u v : V) : ∃ p : T.Walk u v, p.IsPath ∧ p.length = T.dist u v := by
  obtain ⟨p, hp, -⟩ := hT.existsUnique_path u v
  exact ⟨p, hp, tree_path_length_eq_dist hT hp⟩

lemma tree_connected_induce_compl_iff_degree_eq_one {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) (hcard : 2 ≤ Fintype.card V) (v : V) :
    (T.induce ({v}ᶜ : Set V)).Connected ↔ T.degree v = 1 := by
  constructor
  · intro hconn
    have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    have hpos : 0 < T.degree v := hT.connected.preconnected.degree_pos_of_nontrivial v
    by_contra hne1
    have hge2 : 2 ≤ T.degree v := by omega
    rw [← T.card_neighborFinset_eq_degree] at hge2
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < (T.neighborFinset v).card)
    rw [mem_neighborFinset] at hx hy
    have hxv : x ≠ v := hx.ne.symm
    have hyv : y ≠ v := hy.ne.symm
    obtain ⟨p, hp⟩ := hconn.exists_isPath ⟨x, hxv⟩ ⟨y, hyv⟩
    let pT : T.Walk x y := p.map (SimpleGraph.Embedding.induce ({v}ᶜ : Set V)).toHom
    have hpT : pT.IsPath := hp.map Subtype.val_injective
    let qT : T.Walk x y := Walk.cons hx.symm (Walk.cons hy Walk.nil)
    have hqT : qT.IsPath := by
      simp [qT, Walk.cons_isPath_iff, hxy, hxv, hyv.symm]
    have heq : pT = qT := (hT.existsUnique_path x y).unique hpT hqT
    have hv_in_q : v ∈ qT.support := by simp [qT]
    rw [← heq] at hv_in_q
    rw [show pT.support = p.support.map Subtype.val from Walk.support_map _ p] at hv_in_q
    rw [List.mem_map] at hv_in_q
    obtain ⟨⟨w, hw⟩, _, hwv⟩ := hv_in_q
    exact hw hwv
  · intro hdeg
    exact hT.connected.induce_compl_singleton_of_degree_eq_one hdeg

lemma tree_induce_isTree {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {s : Set V} (hc : (T.induce s).Connected) : (T.induce s).IsTree :=
  ⟨hc, hT.isAcyclic.induce s⟩

lemma tree_dist_induce_eq {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {s : Set V} (hc : (T.induce s).Connected) (a b : s) :
    (T.induce s).dist a b = T.dist a.1 b.1 := by
  have hTs := tree_induce_isTree hT hc
  obtain ⟨p, hp, hlen⟩ := tree_exists_isPath_length_eq_dist hTs a b
  have hpT : (p.map (SimpleGraph.Embedding.induce s).toHom).IsPath := hp.map Subtype.val_injective
  have hlenT := tree_path_length_eq_dist hT hpT
  rw [Walk.length_map] at hlenT
  change p.length = T.dist a.1 b.1 at hlenT
  omega

lemma iso_dist_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (u v : V) : H.dist (e u) (e v) = G.dist u v := by
  have hle1 : H.dist (e u) (e v) ≤ G.dist u v := by
    by_cases hr : G.Reachable u v
    · obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
      rw [← hp, ← Walk.length_map e.toHom]
      exact H.dist_le _
    · have hr' : ¬ H.Reachable (e u) (e v) := fun h =>
        hr (by simpa using h.map e.symm.toHom)
      rw [dist_eq_zero_of_not_reachable hr, dist_eq_zero_of_not_reachable hr']
  have hle2 : G.dist u v ≤ H.dist (e u) (e v) := by
    by_cases hr : H.Reachable (e u) (e v)
    · obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
      have hlen : (p.map e.symm.toHom).length = H.dist (e u) (e v) := by
        rw [Walk.length_map, hp]
      have hd := G.dist_le (p.map e.symm.toHom)
      simpa [hlen] using hd
    · have hr' : ¬ G.Reachable u v := fun h => hr (h.map e.toHom)
      rw [dist_eq_zero_of_not_reachable hr, dist_eq_zero_of_not_reachable hr']
  omega

lemma iso_edist_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (u v : V) : H.edist (e u) (e v) = G.edist u v := by
  by_cases hr : G.Reachable u v
  · have hr' : H.Reachable (e u) (e v) := hr.map e.toHom
    rw [← hr.coe_dist_eq_edist, ← hr'.coe_dist_eq_edist, iso_dist_eq e u v]
  · have hr' : ¬ H.Reachable (e u) (e v) := fun h =>
      hr (by simpa using h.map e.symm.toHom)
    rw [edist_eq_top_of_not_reachable hr, edist_eq_top_of_not_reachable hr']

lemma iso_diam_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.diam = H.diam := by
  have hediam : G.ediam = H.ediam := by
    rw [ediam_eq_iSup_iSup_edist, ediam_eq_iSup_iSup_edist]
    refine le_antisymm ?_ ?_
    · refine iSup₂_le fun u v => ?_
      rw [← iso_edist_eq e u v]
      exact le_iSup₂ (f := H.edist) (e u) (e v)
    · refine iSup₂_le fun u v => ?_
      have h := iso_edist_eq e (e.symm u) (e.symm v)
      simp only [RelIso.apply_symm_apply] at h
      rw [h]
      exact le_iSup₂ (f := G.edist) (e.symm u) (e.symm v)
  simp [SimpleGraph.diam, hediam]

lemma tree_ediam_ne_top {V : Type*} [Finite V] {T : SimpleGraph V} (hT : T.IsTree) :
    T.ediam ≠ ⊤ := by
  have : Nonempty V := hT.connected.nonempty
  exact T.connected_iff_ediam_ne_top.mp hT.connected

lemma tree_dist_le_diam {V : Type*} [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    (u v : V) : T.dist u v ≤ T.diam :=
  SimpleGraph.dist_le_diam (tree_ediam_ne_top hT)

lemma tree_exists_dist_eq_diam {V : Type*} [Finite V] {T : SimpleGraph V} (hT : T.IsTree) :
    ∃ u v : V, T.dist u v = T.diam := by
  have : Nonempty V := hT.connected.nonempty
  exact SimpleGraph.exists_dist_eq_diam

lemma tree_diam_le_card_sub_one {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) :
    T.diam + 1 ≤ Fintype.card V := by
  classical
  obtain ⟨u, v, huv⟩ := tree_exists_dist_eq_diam hT
  obtain ⟨p, hp, hlen⟩ := tree_exists_isPath_length_eq_dist hT u v
  have h1 : p.support.length = p.length + 1 := Walk.length_support p
  have h2 : p.support.toFinset.card = p.support.length := List.toFinset_card_of_nodup hp.support_nodup
  have h3 : p.support.toFinset.card ≤ Fintype.card V := Finset.card_le_univ _
  omega

lemma tree_two_le_diam {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hV : 3 ≤ Fintype.card V) : 2 ≤ T.diam := by
  classical
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hne0 : T.diam ≠ 0 := (T.connected_iff_diam_ne_zero).mp hT.connected
  by_contra hlt
  have hd1 : T.diam = 1 := by omega
  have htop : T = ⊤ := diam_eq_one.mp hd1
  have hcf := hT.isAcyclic.cliqueFree (le_refl 3)
  have h2lt : 2 < (Finset.univ : Finset V).card := by rw [Finset.card_univ]; omega
  obtain ⟨a, -, b, -, c, -, hab, hac, hbc⟩ := Finset.two_lt_card.mp h2lt
  have hcl : T.IsNClique 3 ({a, b, c} : Finset V) := by
    refine ⟨?_, ?_⟩
    · intro x _ y _ hxy
      rw [htop]
      exact hxy
    · rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
  exact hcf {a, b, c} hcl

/- Section 4: Path graph, leaves, diameter reconstruction, and stars -/

def pathGraph (m : ℕ) : SimpleGraph (Fin m) where
  Adj i j := i.val + 1 = j.val ∨ j.val + 1 = i.val
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨fun i h => by omega⟩

lemma pathGraph_adj_iff {m : ℕ} {i j : Fin m} :
    (pathGraph m).Adj i j ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val := Iff.rfl

lemma tree_isPath_adj_getVert_iff {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {u v : V} {p : T.Walk u v} (hp : p.IsPath)
    {i j : ℕ} (hi : i ≤ p.length) (hj : j ≤ p.length) :
    T.Adj (p.getVert i) (p.getVert j) ↔ i + 1 = j ∨ j + 1 = i := by
  constructor
  · intro hadj
    have hdist : T.dist (p.getVert i) (p.getVert j) = 1 := by
      have h1 : T.edist (p.getVert i) (p.getVert j) = 1 := edist_eq_one_iff_adj.mpr hadj
      simp [SimpleGraph.dist, h1]
    have hsub : ∀ a b, a ≤ b → b ≤ p.length → T.dist (p.getVert a) (p.getVert b) = b - a := by
      intro a b hab hb
      have hpb : ((p.take b).drop a).IsPath := (hp.take b).drop a
      have hlen_take : (p.take b).length = b := by
        rw [Walk.take_length, Nat.min_eq_left hb]
      have hlen_drop : ((p.take b).drop a).length = b - a := by
        rw [Walk.drop_length, hlen_take]
      have hsrc : (p.take b).getVert a = p.getVert a := by
        rw [Walk.take_getVert, Nat.min_eq_right hab]
      have hq : ((p.take b).drop a).length = T.dist ((p.take b).getVert a) (p.getVert b) :=
        tree_path_length_eq_dist hT hpb
      rw [hlen_drop, hsrc] at hq
      exact hq.symm
    rcases le_total i j with hij | hji
    · have := hsub i j hij hj; omega
    · have := hsub j i hji hi; rw [SimpleGraph.dist_comm] at this; omega
  · rintro (rfl | rfl)
    · exact p.adj_getVert_succ (by omega)
    · exact (p.adj_getVert_succ (by omega)).symm

lemma tree_getVert_injective {V : Type*} {T : SimpleGraph V}
    {u v : V} {p : T.Walk u v} (hp : p.IsPath)
    {i j : ℕ} (hi : i ≤ p.length) (hj : j ≤ p.length)
    (heq : p.getVert i = p.getVert j) : i = j := by
  have hnodup := hp.support_nodup
  have h1 : i < p.support.length := by rw [Walk.length_support]; omega
  have h2 : j < p.support.length := by rw [Walk.length_support]; omega
  have hget : p.support[i]'h1 = p.support[j]'h2 := by
    rw [Walk.support_getElem_eq_getVert, Walk.support_getElem_eq_getVert]
    exact heq
  exact (List.Nodup.getElem_inj_iff hnodup).mp hget

lemma tree_pathGraph_iso_of_isPath {V : Type*} [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree)
    {u v : V} {p : T.Walk u v} (hp : p.IsPath) :
    Nonempty (pathGraph (p.length + 1) ≃g T.induce (p.support.toFinset : Set V)) := by
  let f : Fin (p.length + 1) → (p.support.toFinset : Set V) :=
    fun i => ⟨p.getVert i.val, by simp [Walk.getVert_mem_support]⟩
  have hfinj : Function.Injective f := by
    intro i j hij
    have hval : p.getVert i.val = p.getVert j.val := congrArg Subtype.val hij
    exact Fin.ext (tree_getVert_injective hp (by omega) (by omega) hval)
  have hfsurj : Function.Surjective f := by
    rintro ⟨x, hx⟩
    simp only [Finset.mem_coe, List.mem_toFinset] at hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have hi' : i < p.length + 1 := by rw [Walk.length_support] at hi; exact hi
    refine ⟨⟨i, hi'⟩, Subtype.ext ?_⟩
    simp [f, Walk.support_getElem_eq_getVert p hi]
  refine ⟨⟨Equiv.ofBijective f ⟨hfinj, hfsurj⟩, fun {i j} => ?_⟩⟩
  change T.Adj (p.getVert i.val) (p.getVert j.val) ↔ (pathGraph (p.length + 1)).Adj i j
  rw [pathGraph_adj_iff]
  exact tree_isPath_adj_getVert_iff hT hp (by omega) (by omega)

lemma pathGraph_walk {m : ℕ} (k : ℕ) (hk : k < m) :
    ∃ p : (pathGraph m).Walk ⟨0, by omega⟩ ⟨k, hk⟩, p.length = k := by
  induction k with
  | zero => exact ⟨Walk.nil, rfl⟩
  | succ k ih =>
    obtain ⟨p, hp⟩ := ih (by omega)
    have hadj : (pathGraph m).Adj ⟨k, by omega⟩ ⟨k + 1, hk⟩ :=
      pathGraph_adj_iff.mpr (Or.inl rfl)
    exact ⟨p.concat hadj, by rw [Walk.length_concat, hp]⟩

lemma pathGraph_dist_zero_last {k : ℕ} :
    (pathGraph (k + 1)).dist ⟨0, Nat.zero_lt_succ k⟩ ⟨k, Nat.lt_succ_self k⟩ = k := by
  have hle : (pathGraph (k + 1)).dist ⟨0, Nat.zero_lt_succ k⟩ ⟨k, Nat.lt_succ_self k⟩ ≤ k := by
    obtain ⟨p, hp⟩ := pathGraph_walk (m := k + 1) k (Nat.lt_succ_self k)
    calc (pathGraph (k + 1)).dist ⟨0, Nat.zero_lt_succ k⟩ ⟨k, Nat.lt_succ_self k⟩
        ≤ p.length := SimpleGraph.dist_le p
      _ = k := hp
  have hge : ∀ {a b : Fin (k + 1)} (p : (pathGraph (k + 1)).Walk a b),
      (b.val : ℤ) - (a.val : ℤ) ≤ p.length := by
    intro a b p
    induction p with
    | nil => simp
    | @cons x y z hxy q ih =>
      simp only [Walk.length_cons, Nat.cast_add, Nat.cast_one]
      have hxy' : x.val + 1 = y.val ∨ y.val + 1 = x.val := hxy
      rcases hxy' with h | h <;> omega
  have hconn : (pathGraph (k + 1)).Reachable ⟨0, Nat.zero_lt_succ k⟩ ⟨k, Nat.lt_succ_self k⟩ := by
    obtain ⟨p, -⟩ := pathGraph_walk (m := k + 1) k (Nat.lt_succ_self k)
    exact ⟨p⟩
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist
  have hbound := hge p
  simp only [hp, Nat.cast_zero, sub_zero] at hbound
  omega

lemma pathGraph_connected (m : ℕ) (hm : 0 < m) : (pathGraph m).Connected := by
  rw [connected_iff_exists_forall_reachable]
  refine ⟨⟨0, hm⟩, fun i => ?_⟩
  obtain ⟨p, -⟩ := pathGraph_walk (m := m) i.val i.isLt
  exact ⟨p⟩

lemma tree_inducedCopyCount_pathGraph_pos_iff {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (k : ℕ) :
    0 < inducedCopyCount (pathGraph (k + 1)) T ↔ k ≤ T.diam := by
  classical
  rw [inducedCopyCount_pos_iff]
  constructor
  · rintro ⟨S, ⟨e⟩⟩
    have hconnS : (T.induce (S : Set V)).Connected :=
      e.connected_iff.mp (pathGraph_connected (k + 1) (Nat.zero_lt_succ k))
    have hdistS : (T.induce (S : Set V)).dist (e ⟨0, Nat.zero_lt_succ k⟩)
        (e ⟨k, Nat.lt_succ_self k⟩) = k := by
      rw [iso_dist_eq e, pathGraph_dist_zero_last]
    rw [tree_dist_induce_eq hT hconnS] at hdistS
    calc k = T.dist (e ⟨0, Nat.zero_lt_succ k⟩).1 (e ⟨k, Nat.lt_succ_self k⟩).1 := hdistS.symm
      _ ≤ T.diam := tree_dist_le_diam hT _ _
  · intro hk
    obtain ⟨u, v, huv⟩ := tree_exists_dist_eq_diam hT
    obtain ⟨p, hp, hlen⟩ := tree_exists_isPath_length_eq_dist hT u v
    have hkp : k ≤ p.length := by omega
    let q := p.take k
    have hq : q.IsPath := hp.take k
    have hqlen : q.length = k := by rw [Walk.take_length, Nat.min_eq_left hkp]
    obtain ⟨e⟩ := tree_pathGraph_iso_of_isPath hT hq
    rw [hqlen] at e
    exact ⟨q.support.toFinset, ⟨e⟩⟩

lemma tree_iso_pathGraph_of_card_leaves_le_two {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (hV : 2 ≤ Fintype.card V)
    (hle : (Finset.univ.filter fun v : V => T.degree v = 1).card ≤ 2) :
    Nonempty (pathGraph (Fintype.card V) ≃g T) := by
  classical
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hdeg_pos : ∀ v : V, 1 ≤ T.degree v := fun v =>
    hT.connected.preconnected.degree_pos_of_nontrivial v
  have hsum : ∑ v : V, T.degree v = 2 * (Fintype.card V - 1) := by
    rw [T.sum_degrees_eq_twice_card_edges]
    have := hT.card_edgeFinset
    omega
  have hdeg_le_two : ∀ v : V, T.degree v ≤ 2 := by
    intro v
    by_contra hgt
    have hv3 : 3 ≤ T.degree v := by omega
    let L := Finset.univ.filter fun x : V => T.degree x = 1
    let M := Finset.univ.filter fun x : V => 2 ≤ T.degree x
    have hL_le : L.card ≤ 2 := hle
    have hpart : ∑ x : V, T.degree x = (∑ x ∈ L, T.degree x) + ∑ x ∈ M, T.degree x := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : V => T.degree x = 1)]
      congr 1
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, M]
      have := hdeg_pos x
      omega
    have hL : ∑ x ∈ L, T.degree x = L.card := by
      calc ∑ x ∈ L, T.degree x = ∑ _x ∈ L, 1 :=
            Finset.sum_congr rfl fun x hx => (Finset.mem_filter.mp hx).2
        _ = L.card := by simp
    have hvM : v ∈ M := by simp [M]; omega
    have hM : 2 * M.card + 1 ≤ ∑ x ∈ M, T.degree x := by
      rw [← Finset.add_sum_erase _ _ hvM]
      have hrest : ∑ x ∈ M.erase v, 2 ≤ ∑ x ∈ M.erase v, T.degree x :=
        Finset.sum_le_sum fun x hx => (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).2
      rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hvM] at hrest
      have hMpos : 1 ≤ M.card := Finset.one_le_card.mpr ⟨v, hvM⟩
      omega
    have hcard_eq : L.card + M.card = Fintype.card V := by
      have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
        (p := fun x : V => T.degree x = 1)
      rw [Finset.card_univ] at h1
      have hMeq : (Finset.univ.filter fun x : V => ¬T.degree x = 1) = M := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, M]
        have := hdeg_pos x
        omega
      rw [← hMeq]
      exact h1
    omega
  obtain ⟨u, v, huv⟩ := tree_exists_dist_eq_diam hT
  obtain ⟨p, hp, hlen⟩ := tree_exists_isPath_length_eq_dist hT u v
  have hp_pos : 1 ≤ p.length := by
    have hne0 : T.diam ≠ 0 := (T.connected_iff_diam_ne_zero).mp hT.connected
    omega
  have hclosed : ∀ x ∈ p.support, ∀ y : V, T.Adj x y → y ∈ p.support := by
    intro x hx y hxy
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have hi_le : i ≤ p.length := by rw [Walk.length_support] at hi; omega
    rw [Walk.support_getElem_eq_getVert p hi] at hxy
    by_cases h0 : i = 0
    · subst h0
      simp only [Walk.getVert_zero] at hxy
      have hdeg_u : T.degree u = 1 := by
        by_contra hne1
        have hge2 : 2 ≤ T.degree u := by have := hdeg_pos u; omega
        rw [← T.card_neighborFinset_eq_degree] at hge2
        obtain ⟨w, hw, hwsnd⟩ := Finset.exists_mem_ne (by omega : 1 < (T.neighborFinset u).card)
          (p.getVert 1)
        rw [mem_neighborFinset] at hw
        have hw_not_mem : w ∉ p.support := by
          intro hwm
          obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hwm
          have hj_le : j ≤ p.length := by rw [Walk.length_support] at hj; omega
          rw [Walk.support_getElem_eq_getVert p hj] at hjeq
          have hadj_ij : T.Adj (p.getVert 0) (p.getVert j) := by simpa [hjeq] using hw
          have := (tree_isPath_adj_getVert_iff hT hp (Nat.zero_le _) hj_le).mp hadj_ij
          have hj1 : j = 1 := by omega
          exact hwsnd (hjeq.symm.trans (by rw [hj1]))
        have hcons : (Walk.cons hw.symm p).IsPath := (Walk.cons_isPath_iff _ _).mpr ⟨hp, hw_not_mem⟩
        have hlen' := tree_path_length_eq_dist hT hcons
        have hle' := tree_dist_le_diam hT w v
        simp only [Walk.length_cons] at hlen'
        omega
      obtain ⟨w, _, hwu⟩ := degree_eq_one_iff_existsUnique_adj.mp hdeg_u
      have hsnd : p.getVert 1 = w := hwu _ (by simpa using p.adj_getVert_succ (by omega : 0 < p.length))
      have hyw : y = w := hwu _ hxy
      rw [hyw, ← hsnd]
      exact p.getVert_mem_support 1
    · by_cases hlast : i = p.length
      · subst hlast
        simp only [Walk.getVert_length] at hxy
        have hdeg_v : T.degree v = 1 := by
          by_contra hne1
          have hge2 : 2 ≤ T.degree v := by have := hdeg_pos v; omega
          rw [← T.card_neighborFinset_eq_degree] at hge2
          obtain ⟨w, hw, hwpen⟩ := Finset.exists_mem_ne (by omega : 1 < (T.neighborFinset v).card)
            (p.getVert (p.length - 1))
          rw [mem_neighborFinset] at hw
          have hw_not_mem : w ∉ p.support := by
            intro hwm
            obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hwm
            have hj_le : j ≤ p.length := by rw [Walk.length_support] at hj; omega
            rw [Walk.support_getElem_eq_getVert p hj] at hjeq
            have hadj_ij : T.Adj (p.getVert p.length) (p.getVert j) := by
              simpa [hjeq, Walk.getVert_length] using hw
            have := (tree_isPath_adj_getVert_iff hT hp (le_refl _) hj_le).mp hadj_ij
            have hj1 : j = p.length - 1 := by omega
            exact hwpen (hjeq.symm.trans (by rw [hj1]))
          have hcat : (p.concat hw).IsPath := (Walk.concat_isPath_iff _).mpr ⟨hp, hw_not_mem⟩
          have hlen' := tree_path_length_eq_dist hT hcat
          have hle' := tree_dist_le_diam hT u w
          simp only [Walk.length_concat] at hlen'
          omega
        obtain ⟨w, _, hwv⟩ := degree_eq_one_iff_existsUnique_adj.mp hdeg_v
        have hpen : p.getVert (p.length - 1) = w := hwv _ (by
          have := p.adj_getVert_succ (by omega : p.length - 1 < p.length)
          have heq : p.length - 1 + 1 = p.length := by omega
          rw [heq, Walk.getVert_length] at this
          exact this.symm)
        have hyw : y = w := hwv _ hxy
        rw [hyw, ← hpen]
        exact p.getVert_mem_support (p.length - 1)
      · have hi_lt : i < p.length := by omega
        have hprev : T.Adj (p.getVert i) (p.getVert (i - 1)) := by
          have := p.adj_getVert_succ (by omega : i - 1 < p.length)
          have heq : i - 1 + 1 = i := by omega
          rw [heq] at this
          exact this.symm
        have hnext : T.Adj (p.getVert i) (p.getVert (i + 1)) := p.adj_getVert_succ hi_lt
        have hne : p.getVert (i - 1) ≠ p.getVert (i + 1) := fun heq => by
          have := tree_getVert_injective hp (by omega) (by omega) heq
          omega
        have hsub : ({p.getVert (i - 1), p.getVert (i + 1)} : Finset V) ⊆
            T.neighborFinset (p.getVert i) := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rw [mem_neighborFinset]
          rcases hz with rfl | rfl
          · exact hprev
          · exact hnext
        have hcard_pair : ({p.getVert (i - 1), p.getVert (i + 1)} : Finset V).card = 2 :=
          Finset.card_pair hne
        have hcard_nb : (T.neighborFinset (p.getVert i)).card ≤ 2 := by
          rw [card_neighborFinset_eq_degree]
          exact hdeg_le_two _
        have heq_nb : ({p.getVert (i - 1), p.getVert (i + 1)} : Finset V) =
            T.neighborFinset (p.getVert i) :=
          Finset.eq_of_subset_of_card_le hsub (by omega)
        have hy_mem : y ∈ ({p.getVert (i - 1), p.getVert (i + 1)} : Finset V) := by
          rw [heq_nb, mem_neighborFinset]
          exact hxy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy_mem
        rcases hy_mem with rfl | rfl
        · exact p.getVert_mem_support (i - 1)
        · exact p.getVert_mem_support (i + 1)
  have hall : ∀ z : V, z ∈ p.support := by
    intro z
    obtain ⟨q⟩ := hT.connected u z
    have hmem : ∀ {a b : V} (w : T.Walk a b), a ∈ p.support → b ∈ p.support := by
      intro a b w
      induction w with
      | nil => exact id
      | cons hadj _ ih => intro ha; exact ih (hclosed _ ha _ hadj)
    exact hmem q (Walk.start_mem_support p)
  have hsupp_univ : (p.support.toFinset : Set V) = Set.univ := by
    ext z
    simp [hall z]
  have hplen : p.length + 1 = Fintype.card V := by
    have h1 : p.support.length = p.length + 1 := Walk.length_support p
    have h2 : p.support.toFinset.card = p.support.length :=
      List.toFinset_card_of_nodup hp.support_nodup
    have h3 : p.support.toFinset = Finset.univ := by
      ext z; simp [hall z]
    rw [h3, Finset.card_univ] at h2
    omega
  obtain ⟨e⟩ := tree_pathGraph_iso_of_isPath hT hp
  rw [hplen, hsupp_univ] at e
  exact ⟨e.trans (SimpleGraph.induceUnivIso T)⟩

lemma pathGraph_card_leaves_le_two {m : ℕ} [DecidableRel (pathGraph m).Adj] (hm : 2 ≤ m) :
    (Finset.univ.filter fun i : Fin m => (pathGraph m).degree i = 1).card ≤ 2 := by
  classical
  have hsub : (Finset.univ.filter fun i : Fin m => (pathGraph m).degree i = 1) ⊆
      ({⟨0, by omega⟩, ⟨m - 1, by omega⟩} : Finset (Fin m)) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra hne
    push Not at hne
    have hne0 : i.val ≠ 0 := fun h0 => hne.1 (Fin.ext h0)
    have hnem : i.val ≠ m - 1 := fun hm1 => hne.2 (Fin.ext hm1)
    have hi_lt : i.val < m := i.isLt
    have hpos : 0 < i.val := by omega
    have hlt : i.val + 1 < m := by omega
    let a : Fin m := ⟨i.val - 1, by omega⟩
    let b : Fin m := ⟨i.val + 1, hlt⟩
    have hab : a ≠ b := fun h => by have := congrArg Fin.val h; dsimp [a, b] at this; omega
    have ha : a ∈ (pathGraph m).neighborFinset i := by
      rw [mem_neighborFinset, pathGraph_adj_iff]
      right; dsimp [a]; omega
    have hb : b ∈ (pathGraph m).neighborFinset i := by
      rw [mem_neighborFinset, pathGraph_adj_iff]
      left; dsimp [b]
    have h2 : 2 ≤ (pathGraph m).degree i := by
      rw [← card_neighborFinset_eq_degree]
      calc 2 = ({a, b} : Finset (Fin m)).card := (Finset.card_pair hab).symm
        _ ≤ ((pathGraph m).neighborFinset i).card :=
          Finset.card_le_card (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption)
    omega
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

lemma tree_diam_le_card_sub_two_of_three_leaves {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree)
    (hleaves : 3 ≤ (Finset.univ.filter fun v : V => T.degree v = 1).card) :
    T.diam + 2 ≤ Fintype.card V := by
  classical
  have hle := tree_diam_le_card_sub_one hT
  by_contra hgt
  have heq : T.diam + 1 = Fintype.card V := by omega
  obtain ⟨u, v, huv⟩ := tree_exists_dist_eq_diam hT
  obtain ⟨p, hp, hlen⟩ := tree_exists_isPath_length_eq_dist hT u v
  have hplen : p.length + 1 = Fintype.card V := by omega
  have hsupp_univ : (p.support.toFinset : Set V) = Set.univ := by
    have hcard : p.support.toFinset.card = Fintype.card V := by
      rw [List.toFinset_card_of_nodup hp.support_nodup, Walk.length_support, hplen]
    have hfin : p.support.toFinset = Finset.univ := Finset.eq_univ_of_card _ hcard
    simp [hfin]
  obtain ⟨e⟩ := tree_pathGraph_iso_of_isPath hT hp
  rw [hplen, hsupp_univ] at e
  let e' : pathGraph (Fintype.card V) ≃g T := e.trans (SimpleGraph.induceUnivIso T)
  have hcard_leaves :
      (Finset.univ.filter fun v : V => T.degree v = 1).card =
      (Finset.univ.filter fun i : Fin (Fintype.card V) => (pathGraph (Fintype.card V)).degree i = 1).card := by
    refine Finset.card_bij (fun v _ => e'.symm v) ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      rw [e'.symm.degree_eq v]
      exact hv
    · intro v₁ _ v₂ _ hEq
      exact e'.symm.injective hEq
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      refine ⟨e' i, ?_, e'.symm_apply_apply i⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [e'.degree_eq i]
      exact hi
  have hV2 : 2 ≤ Fintype.card V := by
    have : 3 ≤ Fintype.card V := by
      calc 3 ≤ (Finset.univ.filter fun v : V => T.degree v = 1).card := hleaves
        _ ≤ (Finset.univ : Finset V).card := Finset.card_filter_le _ _
        _ = Fintype.card V := Finset.card_univ
    omega
  have hle2 := pathGraph_card_leaves_le_two hV2
  omega

lemma card_leaves_eq_of_hypomorphic {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hV : 3 ≤ Fintype.card V) (h : Hypomorphic G H) :
    (Finset.univ.filter fun v : V => G.degree v = 1).card =
    (Finset.univ.filter fun w : W => H.degree w = 1).card := by
  obtain ⟨σ, hσ⟩ := h
  refine Finset.card_bij (fun v _ => σ v) ?_ ?_ ?_
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    rw [← degree_eq_of_hypomorphic hV hσ v]
    exact hv
  · intro v₁ _ v₂ _ hEq
    exact σ.injective hEq
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    refine ⟨σ.symm w, ?_, σ.apply_symm_apply w⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [degree_eq_of_hypomorphic hV hσ (σ.symm w), σ.apply_symm_apply w]
    exact hw

lemma diam_eq_of_hypomorphic_trees {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hV : 3 ≤ Fintype.card V) (hG : G.IsTree) (hH : H.IsTree)
    (hleaves : 3 ≤ (Finset.univ.filter fun v : V => G.degree v = 1).card)
    (h : Hypomorphic G H) : G.diam = H.diam := by
  have hleavesH : 3 ≤ (Finset.univ.filter fun w : W => H.degree w = 1).card := by
    rw [← card_leaves_eq_of_hypomorphic hV h]
    exact hleaves
  have hdG : G.diam + 2 ≤ Fintype.card V := tree_diam_le_card_sub_two_of_three_leaves hG hleaves
  have hdH : H.diam + 2 ≤ Fintype.card V := by
    rw [h.card_eq]
    exact tree_diam_le_card_sub_two_of_three_leaves hH hleavesH
  have hle1 : G.diam ≤ H.diam := by
    rw [← tree_inducedCopyCount_pathGraph_pos_iff hH G.diam]
    rw [← kelly_lemma h (by omega : G.diam + 1 < Fintype.card V) (pathGraph (G.diam + 1))]
    exact (tree_inducedCopyCount_pathGraph_pos_iff hG G.diam).mpr le_rfl
  have hle2 : H.diam ≤ G.diam := by
    rw [← tree_inducedCopyCount_pathGraph_pos_iff hG H.diam]
    rw [kelly_lemma h (by omega : H.diam + 1 < Fintype.card V) (pathGraph (H.diam + 1))]
    exact (tree_inducedCopyCount_pathGraph_pos_iff hH H.diam).mpr le_rfl
  omega

/- Section 5: Projection onto a path and Jordan's center theorem -/

lemma tree_exists_proj_on_path {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {x y : V} {p : T.Walk x y} (hp : p.IsPath) (v : V) :
    ∃ i ≤ p.length, ∀ j ≤ p.length,
      T.dist v (p.getVert j) = T.dist v (p.getVert i) + (if i ≤ j then j - i else i - j) := by
  classical
  let idxSet : Finset (Fin (p.length + 1)) := Finset.univ
  have hne : idxSet.Nonempty := ⟨⟨0, Nat.zero_lt_succ _⟩, Finset.mem_univ _⟩
  obtain ⟨i₀, -, hmin⟩ := Finset.exists_min_image idxSet (fun i => T.dist v (p.getVert i.val)) hne
  refine ⟨i₀.val, by omega, fun j hj => ?_⟩
  obtain ⟨q, hq, hqlen⟩ := tree_exists_isPath_length_eq_dist hT v (p.getVert i₀.val)
  have hsub_len : ∀ a b, a ≤ b → b ≤ p.length →
      ∃ r : T.Walk (p.getVert a) (p.getVert b),
        r.IsPath ∧ r.length = b - a ∧ ∀ w ∈ r.support, ∃ k, a ≤ k ∧ k ≤ b ∧ w = p.getVert k := by
    intro a b hab hb
    have hlen_take : (p.take b).length = b := by rw [Walk.take_length, Nat.min_eq_left hb]
    have hsrc : (p.take b).getVert a = p.getVert a := by
      rw [Walk.take_getVert, Nat.min_eq_right hab]
    let r0 := ((p.take b).drop a).copy hsrc rfl
    have hr0_path : r0.IsPath := by
      rw [Walk.isPath_copy]
      exact (hp.take b).drop a
    have hr0_len : r0.length = b - a := by
      rw [Walk.length_copy, Walk.drop_length, hlen_take]
    refine ⟨r0, hr0_path, hr0_len, fun w hw => ?_⟩
    rw [Walk.support_copy] at hw
    obtain ⟨m, hm, hmeq⟩ := List.getElem_of_mem hw
    have hm' : m < b - a + 1 := by
      rw [Walk.length_support, Walk.drop_length, hlen_take] at hm
      exact hm
    rw [Walk.support_getElem_eq_getVert _ hm, Walk.drop_getVert, Walk.take_getVert] at hmeq
    refine ⟨a + m, by omega, by omega, ?_⟩
    rw [← hmeq, Nat.min_eq_right (by omega)]
  have hdisj_append : ∀ {w : V} (r : T.Walk (p.getVert i₀.val) w),
      r.IsPath → (∀ z ∈ r.support, ∃ k ≤ p.length, z = p.getVert k) →
      T.dist v w = T.dist v (p.getVert i₀.val) + r.length := by
    intro w r hr hrmem
    have hinter : ∀ z ∈ q.support, z ∈ r.support → z = p.getVert i₀.val := by
      intro z hzq hzr
      by_contra hne
      obtain ⟨k, hk, rfl⟩ := hrmem z hzr
      have hlt : (q.takeUntil (p.getVert k) hzq).length < q.length :=
        Walk.length_takeUntil_lt_length hzq hne
      have hdk : T.dist v (p.getVert k) ≤ (q.takeUntil (p.getVert k) hzq).length := T.dist_le _
      have hmi : T.dist v (p.getVert i₀.val) ≤ T.dist v (p.getVert k) := hmin ⟨k, by omega⟩ (Finset.mem_univ _)
      omega
    have hqr_path : (q.append r).IsPath := by
      rw [Walk.isPath_def]
      have hq_nd : q.support.Nodup := hq.support_nodup
      have hr_nd : r.support.Nodup := hr.support_nodup
      rw [Walk.support_append, List.nodup_append]
      refine ⟨hq_nd, hr_nd.tail, fun a ha b hb hab => ?_⟩
      subst hab
      have hb_in_r : a ∈ r.support := List.mem_of_mem_tail hb
      have ha_eq : a = p.getVert i₀.val := hinter a ha hb_in_r
      have hr_cons : r.support = p.getVert i₀.val :: r.support.tail := (Walk.cons_tail_support r).symm
      rw [hr_cons, List.nodup_cons] at hr_nd
      exact hr_nd.1 (ha_eq ▸ hb)
    have hlen_app := tree_path_length_eq_dist hT hqr_path
    rw [Walk.length_append, hqlen] at hlen_app
    exact hlen_app.symm
  split_ifs with hij
  · obtain ⟨r, hr, hrlen, hrmem⟩ := hsub_len i₀.val j hij hj
    rw [hdisj_append r hr (fun z hz => by
      obtain ⟨k, _, hk2, hzk⟩ := hrmem z hz
      exact ⟨k, by omega, hzk⟩), hrlen]
  · have hji : j ≤ i₀.val := by omega
    obtain ⟨r, hr, hrlen, hrmem⟩ := hsub_len j i₀.val hji (by omega)
    rw [hdisj_append r.reverse hr.reverse (fun z hz => by
      rw [Walk.support_reverse, List.mem_reverse] at hz
      obtain ⟨k, _, hk2, hzk⟩ := hrmem z hz
      exact ⟨k, by omega, hzk⟩), Walk.length_reverse, hrlen]

lemma tree_existsUnique_center_of_even_diam {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {r : ℕ} (hd : T.diam = 2 * r) :
    ∃! c : V, ∀ v : V, T.dist c v ≤ r := by
  obtain ⟨x, y, hxy⟩ := tree_exists_dist_eq_diam hT
  obtain ⟨p, hp, hlen⟩ := tree_exists_isPath_length_eq_dist hT x y
  have hplen : p.length = 2 * r := by omega
  let c := p.getVert r
  refine ⟨c, ?_, ?_⟩
  · intro v
    obtain ⟨i, hi, hproj⟩ := tree_exists_proj_on_path hT hp v
    have h0 := hproj 0 (Nat.zero_le _)
    have h2r := hproj (2 * r) (by omega)
    have hr := hproj r (by omega)
    rw [Walk.getVert_zero] at h0
    have h2r_eq : p.getVert (2 * r) = y := by rw [← hplen, Walk.getVert_length]
    rw [h2r_eq] at h2r
    have hle0 : T.dist v x ≤ 2 * r := hd ▸ tree_dist_le_diam hT v x
    have hle2r : T.dist v y ≤ 2 * r := hd ▸ tree_dist_le_diam hT v y
    rw [SimpleGraph.dist_comm]
    dsimp only [c]
    split_ifs at h0 h2r hr <;> omega
  · intro v hv
    by_contra hne
    obtain ⟨i, hi, hproj⟩ := tree_exists_proj_on_path hT hp v
    have h0 := hproj 0 (Nat.zero_le _)
    have h2r := hproj (2 * r) (by omega)
    rw [Walk.getVert_zero] at h0
    have h2r_eq : p.getVert (2 * r) = y := by rw [← hplen, Walk.getVert_length]
    rw [h2r_eq] at h2r
    have hle0 : T.dist v x ≤ r := hv x
    have hle2r : T.dist v y ≤ r := hv y
    have hdz : i = r → 1 ≤ T.dist v (p.getVert i) := by
      intro hir
      subst hir
      exact hT.connected.pos_dist_of_ne hne
    split_ifs at h0 h2r <;> omega

lemma tree_getVert_mid_eq_center {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {r : ℕ} (hd : T.diam = 2 * r)
    {c : V} (hc : ∀ v : V, T.dist c v ≤ r)
    {x y : V} {p : T.Walk x y} (hp : p.IsPath) (hplen : p.length = 2 * r) :
    p.getVert r = c := by
  have hmid : ∀ v : V, T.dist (p.getVert r) v ≤ r := by
    intro v
    obtain ⟨i, hi, hproj⟩ := tree_exists_proj_on_path hT hp v
    have h0 := hproj 0 (Nat.zero_le _)
    have h2r := hproj (2 * r) (by omega)
    have hr := hproj r (by omega)
    rw [Walk.getVert_zero] at h0
    have h2r_eq : p.getVert (2 * r) = y := by rw [← hplen, Walk.getVert_length]
    rw [h2r_eq] at h2r
    have hle0 : T.dist v x ≤ 2 * r := hd ▸ tree_dist_le_diam hT v x
    have hle2r : T.dist v y ≤ 2 * r := hd ▸ tree_dist_le_diam hT v y
    rw [SimpleGraph.dist_comm]
    split_ifs at h0 h2r hr <;> omega
  exact (tree_existsUnique_center_of_even_diam hT hd).unique hmid hc

lemma tree_exists_bicenter_of_odd_diam {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {r : ℕ} (hr : 1 ≤ r) (hd : T.diam = 2 * r - 1) :
    ∃ c₁ c₂ : V, T.Adj c₁ c₂ ∧ ∀ x : V, (∀ v : V, T.dist x v ≤ r) ↔ x = c₁ ∨ x = c₂ := by
  obtain ⟨x, y, hxy⟩ := tree_exists_dist_eq_diam hT
  obtain ⟨p, hp, hlen⟩ := tree_exists_isPath_length_eq_dist hT x y
  have hplen : p.length = 2 * r - 1 := by omega
  let c₁ := p.getVert (r - 1)
  let c₂ := p.getVert r
  have hadj : T.Adj c₁ c₂ := by
    have h := p.adj_getVert_succ (by omega : r - 1 < p.length)
    have heq : r - 1 + 1 = r := by omega
    rw [heq] at h
    exact h
  refine ⟨c₁, c₂, hadj, fun v => ⟨?_, ?_⟩⟩
  · intro hv
    obtain ⟨i, hi, hproj⟩ := tree_exists_proj_on_path hT hp v
    have h0 := hproj 0 (Nat.zero_le _)
    have h2r := hproj (2 * r - 1) (by omega)
    rw [Walk.getVert_zero] at h0
    have h2r_eq : p.getVert (2 * r - 1) = y := by rw [← hplen, Walk.getVert_length]
    rw [h2r_eq] at h2r
    have hle0 : T.dist v x ≤ r := hv x
    have hle2r : T.dist v y ≤ r := hv y
    have hdz0 : T.dist v (p.getVert i) = 0 := by
      split_ifs at h0 h2r <;> omega
    have hv_eq : v = p.getVert i := (hT.connected.dist_eq_zero_iff).mp hdz0
    have hi_cases : i = r - 1 ∨ i = r := by
      split_ifs at h0 h2r <;> omega
    rcases hi_cases with rfl | rfl
    · exact Or.inl hv_eq
    · exact Or.inr hv_eq
  · rintro (rfl | rfl)
    · intro v
      obtain ⟨i, hi, hproj⟩ := tree_exists_proj_on_path hT hp v
      have h0 := hproj 0 (Nat.zero_le _)
      have h2r := hproj (2 * r - 1) (by omega)
      have hc := hproj (r - 1) (by omega)
      rw [Walk.getVert_zero] at h0
      have h2r_eq : p.getVert (2 * r - 1) = y := by rw [← hplen, Walk.getVert_length]
      rw [h2r_eq] at h2r
      have hle0 : T.dist v x ≤ 2 * r - 1 := hd ▸ tree_dist_le_diam hT v x
      have hle2r : T.dist v y ≤ 2 * r - 1 := hd ▸ tree_dist_le_diam hT v y
      rw [SimpleGraph.dist_comm]
      dsimp only [c₁]
      split_ifs at h0 h2r hc <;> omega
    · intro v
      obtain ⟨i, hi, hproj⟩ := tree_exists_proj_on_path hT hp v
      have h0 := hproj 0 (Nat.zero_le _)
      have h2r := hproj (2 * r - 1) (by omega)
      have hc := hproj r (by omega)
      rw [Walk.getVert_zero] at h0
      have h2r_eq : p.getVert (2 * r - 1) = y := by rw [← hplen, Walk.getVert_length]
      rw [h2r_eq] at h2r
      have hle0 : T.dist v x ≤ 2 * r - 1 := hd ▸ tree_dist_le_diam hT v x
      have hle2r : T.dist v y ≤ 2 * r - 1 := hd ▸ tree_dist_le_diam hT v y
      rw [SimpleGraph.dist_comm]
      dsimp only [c₂]
      split_ifs at h0 h2r hc <;> omega

lemma tree_getVert_mid_mem_bicenter {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {r : ℕ} (hr : 1 ≤ r) (hd : T.diam = 2 * r - 1)
    {c₁ c₂ : V} (hbic : ∀ x : V, (∀ v : V, T.dist x v ≤ r) ↔ x = c₁ ∨ x = c₂)
    {x y : V} {p : T.Walk x y} (hp : p.IsPath) (hplen : p.length = 2 * r - 1) :
    (p.getVert (r - 1) = c₁ ∧ p.getVert r = c₂) ∨
    (p.getVert (r - 1) = c₂ ∧ p.getVert r = c₁) := by
  have hc1 : ∀ v : V, T.dist (p.getVert (r - 1)) v ≤ r := by
    intro v
    obtain ⟨i, hi, hproj⟩ := tree_exists_proj_on_path hT hp v
    have h0 := hproj 0 (Nat.zero_le _)
    have h2r := hproj (2 * r - 1) (by omega)
    have hc := hproj (r - 1) (by omega)
    rw [Walk.getVert_zero] at h0
    have h2r_eq : p.getVert (2 * r - 1) = y := by rw [← hplen, Walk.getVert_length]
    rw [h2r_eq] at h2r
    have hle0 : T.dist v x ≤ 2 * r - 1 := hd ▸ tree_dist_le_diam hT v x
    have hle2r : T.dist v y ≤ 2 * r - 1 := hd ▸ tree_dist_le_diam hT v y
    rw [SimpleGraph.dist_comm]
    split_ifs at h0 h2r hc <;> omega
  have hc2 : ∀ v : V, T.dist (p.getVert r) v ≤ r := by
    intro v
    obtain ⟨i, hi, hproj⟩ := tree_exists_proj_on_path hT hp v
    have h0 := hproj 0 (Nat.zero_le _)
    have h2r := hproj (2 * r - 1) (by omega)
    have hc := hproj r (by omega)
    rw [Walk.getVert_zero] at h0
    have h2r_eq : p.getVert (2 * r - 1) = y := by rw [← hplen, Walk.getVert_length]
    rw [h2r_eq] at h2r
    have hle0 : T.dist v x ≤ 2 * r - 1 := hd ▸ tree_dist_le_diam hT v x
    have hle2r : T.dist v y ≤ 2 * r - 1 := hd ▸ tree_dist_le_diam hT v y
    rw [SimpleGraph.dist_comm]
    split_ifs at h0 h2r hc <;> omega
  have hne : p.getVert (r - 1) ≠ p.getVert r := fun heq => by
    have := tree_getVert_injective hp (by omega) (by omega) heq
    omega
  rcases (hbic _).mp hc1 with h1 | h1 <;> rcases (hbic _).mp hc2 with h2 | h2
  · exact absurd (h1.trans h2.symm) hne
  · exact Or.inl ⟨h1, h2⟩
  · exact Or.inr ⟨h1, h2⟩
  · exact absurd (h1.trans h2.symm) hne

lemma nonempty_iso_of_diam_eq_two {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hcard : Fintype.card V = Fintype.card W)
    (hG : G.IsTree) (hH : H.IsTree) (hdG : G.diam = 2) (hdH : H.diam = 2) :
    Nonempty (G ≃g H) := by
  classical
  obtain ⟨cG, hcG, -⟩ := tree_existsUnique_center_of_even_diam hG (r := 1) (by omega)
  obtain ⟨cH, hcH, -⟩ := tree_existsUnique_center_of_even_diam hH (r := 1) (by omega)
  have hstarG : ∀ x y : V, G.Adj x y ↔ (x = cG ∧ y ≠ cG) ∨ (y = cG ∧ x ≠ cG) := by
    intro x y
    constructor
    · intro hxy
      by_cases hx : x = cG
      · exact Or.inl ⟨hx, hx ▸ hxy.ne.symm⟩
      · by_cases hy : y = cG
        · exact Or.inr ⟨hy, hx⟩
        · exfalso
          have hcx : G.Adj cG x := by
            have hd1 : G.dist cG x = 1 := by
              have hpos := hG.connected.pos_dist_of_ne (Ne.symm hx)
              have hle := hcG x
              omega
            exact edist_eq_one_iff_adj.mp (by rw [← (hG.connected cG x).coe_dist_eq_edist, hd1]; simp)
          have hcy : G.Adj cG y := by
            have hd1 : G.dist cG y = 1 := by
              have hpos := hG.connected.pos_dist_of_ne (Ne.symm hy)
              have hle := hcG y
              omega
            exact edist_eq_one_iff_adj.mp (by rw [← (hG.connected cG y).coe_dist_eq_edist, hd1]; simp)
          have h1 : (Walk.cons hcx (Walk.cons hxy Walk.nil)).IsPath := by
            simp [Walk.cons_isPath_iff, hxy.ne, Ne.symm hx, Ne.symm hy]
          have h2 : (Walk.cons hcy Walk.nil).IsPath := by
            simp [Walk.cons_isPath_iff, Ne.symm hy]
          have heq := (hG.existsUnique_path cG y).unique h1 h2
          have := congrArg Walk.length heq
          simp at this
    · rintro (⟨hx, hne⟩ | ⟨hy, hne⟩)
      · subst hx
        have hd1 : G.dist x y = 1 := by
          have hpos := hG.connected.pos_dist_of_ne hne.symm
          have hle := hcG y
          omega
        exact edist_eq_one_iff_adj.mp (by rw [← (hG.connected x y).coe_dist_eq_edist, hd1]; simp)
      · subst hy
        have hd1 : G.dist y x = 1 := by
          have hpos := hG.connected.pos_dist_of_ne hne.symm
          have hle := hcG x
          omega
        exact (edist_eq_one_iff_adj.mp
          (by rw [← (hG.connected y x).coe_dist_eq_edist, hd1]; simp)).symm
  have hstarH : ∀ x y : W, H.Adj x y ↔ (x = cH ∧ y ≠ cH) ∨ (y = cH ∧ x ≠ cH) := by
    intro x y
    constructor
    · intro hxy
      by_cases hx : x = cH
      · exact Or.inl ⟨hx, hx ▸ hxy.ne.symm⟩
      · by_cases hy : y = cH
        · exact Or.inr ⟨hy, hx⟩
        · exfalso
          have hcx : H.Adj cH x := by
            have hd1 : H.dist cH x = 1 := by
              have hpos := hH.connected.pos_dist_of_ne (Ne.symm hx)
              have hle := hcH x
              omega
            exact edist_eq_one_iff_adj.mp (by rw [← (hH.connected cH x).coe_dist_eq_edist, hd1]; simp)
          have hcy : H.Adj cH y := by
            have hd1 : H.dist cH y = 1 := by
              have hpos := hH.connected.pos_dist_of_ne (Ne.symm hy)
              have hle := hcH y
              omega
            exact edist_eq_one_iff_adj.mp (by rw [← (hH.connected cH y).coe_dist_eq_edist, hd1]; simp)
          have h1 : (Walk.cons hcx (Walk.cons hxy Walk.nil)).IsPath := by
            simp [Walk.cons_isPath_iff, hxy.ne, Ne.symm hx, Ne.symm hy]
          have h2 : (Walk.cons hcy Walk.nil).IsPath := by
            simp [Walk.cons_isPath_iff, Ne.symm hy]
          have heq := (hH.existsUnique_path cH y).unique h1 h2
          have := congrArg Walk.length heq
          simp at this
    · rintro (⟨hx, hne⟩ | ⟨hy, hne⟩)
      · subst hx
        have hd1 : H.dist x y = 1 := by
          have hpos := hH.connected.pos_dist_of_ne hne.symm
          have hle := hcH y
          omega
        exact edist_eq_one_iff_adj.mp (by rw [← (hH.connected x y).coe_dist_eq_edist, hd1]; simp)
      · subst hy
        have hd1 : H.dist y x = 1 := by
          have hpos := hH.connected.pos_dist_of_ne hne.symm
          have hle := hcH x
          omega
        exact (edist_eq_one_iff_adj.mp
          (by rw [← (hH.connected y x).coe_dist_eq_edist, hd1]; simp)).symm
  have hcomp_card : Fintype.card ({cG}ᶜ : Set V) = Fintype.card ({cH}ᶜ : Set W) := by
    have h1 : Fintype.card ({cG}ᶜ : Set V) = (Finset.univ.erase cG).card :=
      Fintype.card_of_subtype (Finset.univ.erase cG) (by simp)
    have h2 : Fintype.card ({cH}ᶜ : Set W) = (Finset.univ.erase cH).card :=
      Fintype.card_of_subtype (Finset.univ.erase cH) (by simp)
    rw [h1, h2, Finset.card_erase_of_mem (Finset.mem_univ cG),
      Finset.card_erase_of_mem (Finset.mem_univ cH), Finset.card_univ, Finset.card_univ, hcard]
  let eComp : ({cG}ᶜ : Set V) ≃ ({cH}ᶜ : Set W) := Fintype.equivOfCardEq hcomp_card
  let e : V ≃ W := {
    toFun := fun x => if hx : x = cG then cH else (eComp ⟨x, hx⟩).1
    invFun := fun y => if hy : y = cH then cG else (eComp.symm ⟨y, hy⟩).1
    left_inv := fun x => by
      by_cases hx : x = cG
      · simp [hx]
      · have hne : (eComp ⟨x, hx⟩).1 ≠ cH := (eComp ⟨x, hx⟩).2
        simp [hx, hne]
    right_inv := fun y => by
      by_cases hy : y = cH
      · simp [hy]
      · have hne : (eComp.symm ⟨y, hy⟩).1 ≠ cG := (eComp.symm ⟨y, hy⟩).2
        simp [hy, hne]
  }
  have hec : e cG = cH := by simp [e]
  refine ⟨⟨e, fun {a b} => ?_⟩⟩
  rw [hstarG, hstarH]
  have h1 : e a = cH ↔ a = cG := by
    rw [← hec]
    exact e.injective.eq_iff
  have h2 : e b = cH ↔ b = cG := by
    rw [← hec]
    exact e.injective.eq_iff
  simp [h1, h2]

/- Section 6: Branch and limb partitions via graph distance -/

def branchSet {V : Type*} (T : SimpleGraph V) (c u : V) : Set V :=
  {x : V | T.dist u x < T.dist c x}

lemma mem_branchSet_self {V : Type*} {T : SimpleGraph V} {c u : V} (hadj : T.Adj c u) :
    u ∈ branchSet T c u := by
  change T.dist u u < T.dist c u
  rw [dist_self]
  have hed : T.edist c u = 1 := edist_eq_one_iff_adj.mpr hadj
  simp [SimpleGraph.dist, hed]

lemma not_mem_branchSet_center {V : Type*} {T : SimpleGraph V} (c u : V) :
    c ∉ branchSet T c u := by
  change ¬ (T.dist u c < T.dist c c)
  simp

lemma tree_dist_center_eq_add_one_of_mem_branchSet {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) {c u x : V} (hadj : T.Adj c u) (hx : x ∈ branchSet T c u) :
    T.dist c x = T.dist u x + 1 := by
  have h := hT.dist_eq_dist_add_one_of_adj x hadj
  rw [SimpleGraph.dist_comm (u := x) (v := c), SimpleGraph.dist_comm (u := x) (v := u)] at h
  change T.dist u x < T.dist c x at hx
  omega

lemma tree_not_mem_branchSet_iff_dist_eq_add_one {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) {c u x : V} (hadj : T.Adj c u) :
    x ∉ branchSet T c u ↔ T.dist u x = T.dist c x + 1 := by
  have h := hT.dist_eq_dist_add_one_of_adj x hadj
  rw [SimpleGraph.dist_comm (u := x) (v := c), SimpleGraph.dist_comm (u := x) (v := u)] at h
  change ¬ (T.dist u x < T.dist c x) ↔ T.dist u x = T.dist c x + 1
  omega

lemma tree_mem_branchSet_iff_path_avoids_center {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) {c u x : V} (hadj : T.Adj c u) :
    x ∈ branchSet T c u ↔ ∀ p : T.Walk u x, p.IsPath → c ∉ p.support := by
  classical
  constructor
  · intro hx p hp hcm
    have h1 := tree_dist_center_eq_add_one_of_mem_branchSet hT hadj hx
    have hdrop : (p.dropUntil c hcm).IsPath := hp.dropUntil hcm
    have htake : (p.takeUntil c hcm).IsPath := hp.takeUntil hcm
    have hlen_p := tree_path_length_eq_dist hT hp
    have hlen_d := tree_path_length_eq_dist hT hdrop
    have hlen_t := tree_path_length_eq_dist hT htake
    have hspec := congrArg Walk.length (Walk.take_spec p hcm)
    rw [Walk.length_append] at hspec
    omega
  · intro havoid
    obtain ⟨p, hp, hplen⟩ := tree_exists_isPath_length_eq_dist hT u x
    have hcnot : c ∉ p.support := havoid p hp
    have hcons : (Walk.cons hadj p).IsPath := (Walk.cons_isPath_iff _ _).mpr ⟨hp, hcnot⟩
    have hlen_c := tree_path_length_eq_dist hT hcons
    simp only [Walk.length_cons] at hlen_c
    change T.dist u x < T.dist c x
    omega

lemma tree_branchSet_path_subset {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) {c u x : V} (hadj : T.Adj c u) (hx : x ∈ branchSet T c u)
    {p : T.Walk u x} (hp : p.IsPath) :
    ∀ z ∈ p.support, z ∈ branchSet T c u := by
  classical
  intro z hz
  have hcnot : c ∉ p.support := (tree_mem_branchSet_iff_path_avoids_center hT hadj).mp hx p hp
  rw [tree_mem_branchSet_iff_path_avoids_center hT hadj]
  intro q hq
  have htake : p.takeUntil z hz = q := (hT.existsUnique_path u z).unique (hp.takeUntil hz) hq
  rw [← htake]
  intro hc
  exact hcnot (Walk.support_takeUntil_subset_support p hz hc)

lemma tree_branchSet_connected {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) {c u : V} (hadj : T.Adj c u) :
    (T.induce (branchSet T c u)).Connected := by
  rw [connected_iff_exists_forall_reachable]
  refine ⟨⟨u, mem_branchSet_self hadj⟩, fun ⟨x, hx⟩ => ?_⟩
  obtain ⟨p, hp, -⟩ := tree_exists_isPath_length_eq_dist hT u x
  exact ⟨p.induce (branchSet T c u) (tree_branchSet_path_subset hT hadj hx hp)⟩

lemma tree_branchSet_isTree {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) {c u : V} (hadj : T.Adj c u) :
    (T.induce (branchSet T c u)).IsTree :=
  tree_induce_isTree hT (tree_branchSet_connected hT hadj)

lemma tree_branchSet_adj_closed {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) {c u x y : V} (hadj : T.Adj c u)
    (hx : x ∈ branchSet T c u) (hxy : T.Adj x y) (hyc : y ≠ c) :
    y ∈ branchSet T c u := by
  classical
  obtain ⟨p, hp, -⟩ := tree_exists_isPath_length_eq_dist hT u x
  have hcnot : c ∉ p.support := (tree_mem_branchSet_iff_path_avoids_center hT hadj).mp hx p hp
  rw [tree_mem_branchSet_iff_path_avoids_center hT hadj]
  intro q hq
  by_cases hy : y ∈ p.support
  · have htake : p.takeUntil y hy = q := (hT.existsUnique_path u y).unique (hp.takeUntil hy) hq
    rw [← htake]
    intro hc
    exact hcnot (Walk.support_takeUntil_subset_support p hy hc)
  · have hcat : (p.concat hxy).IsPath := (Walk.concat_isPath_iff _).mpr ⟨hp, hy⟩
    have heq : p.concat hxy = q := (hT.existsUnique_path u y).unique hcat hq
    rw [← heq, Walk.support_concat, List.mem_append, List.mem_singleton]
    rintro (hc | rfl)
    · exact hcnot hc
    · exact hyc rfl

lemma tree_branchSet_disjoint {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) {c u₁ u₂ : V} (h1 : T.Adj c u₁) (h2 : T.Adj c u₂) (hne : u₁ ≠ u₂) :
    Disjoint (branchSet T c u₁) (branchSet T c u₂) := by
  rw [Set.disjoint_left]
  intro x hx1 hx2
  obtain ⟨p1, hp1, -⟩ := tree_exists_isPath_length_eq_dist hT u₁ x
  obtain ⟨p2, hp2, -⟩ := tree_exists_isPath_length_eq_dist hT u₂ x
  have hc1 : c ∉ p1.support := (tree_mem_branchSet_iff_path_avoids_center hT h1).mp hx1 p1 hp1
  have hc2 : c ∉ p2.support := (tree_mem_branchSet_iff_path_avoids_center hT h2).mp hx2 p2 hp2
  have h1' : (Walk.cons h1 p1).IsPath := (Walk.cons_isPath_iff _ _).mpr ⟨hp1, hc1⟩
  have h2' : (Walk.cons h2 p2).IsPath := (Walk.cons_isPath_iff _ _).mpr ⟨hp2, hc2⟩
  have heq : Walk.cons h1 p1 = Walk.cons h2 p2 := (hT.existsUnique_path c x).unique h1' h2'
  have hsnd := congrArg (fun w : T.Walk c x => w.getVert 1) heq
  simp at hsnd
  exact hne hsnd

lemma tree_existsUnique_branchSet_of_ne {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) {c x : V} (hxc : x ≠ c) :
    ∃! u : V, T.Adj c u ∧ x ∈ branchSet T c u := by
  obtain ⟨p, hp, -⟩ := tree_exists_isPath_length_eq_dist hT c x
  have hnn : ¬ p.Nil := Walk.not_nil_of_ne hxc.symm
  let u := p.snd
  have hadj : T.Adj c u := p.adj_snd hnn
  have hx : x ∈ branchSet T c u := by
    rw [tree_mem_branchSet_iff_path_avoids_center hT hadj]
    intro q hq
    have htail : p.tail = q := (hT.existsUnique_path u x).unique hp.tail hq
    rw [← htail]
    cases p with
    | nil => exact absurd Walk.Nil.nil hnn
    | cons _ p' =>
      rw [Walk.cons_isPath_iff] at hp
      have hsup : (Walk.cons ‹_› p').tail.support = p'.support := by simp
      rw [hsup]
      exact hp.2
  refine ⟨u, ⟨hadj, hx⟩, fun u' ⟨hadj', hx'⟩ => ?_⟩
  by_contra hne
  exact Set.disjoint_left.mp (tree_branchSet_disjoint hT hadj' hadj hne) hx' hx

lemma tree_no_adj_between_branches {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) {c u₁ u₂ x y : V}
    (h1 : T.Adj c u₁) (h2 : T.Adj c u₂) (hne : u₁ ≠ u₂)
    (hx : x ∈ branchSet T c u₁) (hy : y ∈ branchSet T c u₂) : ¬ T.Adj x y := by
  intro hxy
  have hyc : y ≠ c := fun h => not_mem_branchSet_center c u₂ (h ▸ hy)
  have hy1 : y ∈ branchSet T c u₁ := tree_branchSet_adj_closed hT h1 hx hxy hyc
  exact Set.disjoint_left.mp (tree_branchSet_disjoint hT h1 h2 hne) hy1 hy

lemma tree_adj_center_iff_eq_root {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) {c u x : V} (hadj : T.Adj c u) (hx : x ∈ branchSet T c u) :
    T.Adj c x ↔ x = u := by
  constructor
  · intro hcx
    have hx' : x ∈ branchSet T c x := mem_branchSet_self hcx
    by_contra hne
    exact Set.disjoint_left.mp (tree_branchSet_disjoint hT hadj hcx (Ne.symm hne)) hx hx'
  · rintro rfl
    exact hadj

lemma tree_dist_between_branches {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) {c u₁ u₂ x y : V}
    (h1 : T.Adj c u₁) (h2 : T.Adj c u₂) (hne : u₁ ≠ u₂)
    (hx : x ∈ branchSet T c u₁) (hy : y ∈ branchSet T c u₂) :
    T.dist x y = T.dist x c + T.dist c y := by
  obtain ⟨p1, hp1, -⟩ := tree_exists_isPath_length_eq_dist hT u₁ x
  obtain ⟨p2, hp2, -⟩ := tree_exists_isPath_length_eq_dist hT u₂ y
  have hc1 : c ∉ p1.support := (tree_mem_branchSet_iff_path_avoids_center hT h1).mp hx p1 hp1
  have hc2 : c ∉ p2.support := (tree_mem_branchSet_iff_path_avoids_center hT h2).mp hy p2 hp2
  let q1 : T.Walk x c := (Walk.cons h1 p1).reverse
  let q2 : T.Walk c y := Walk.cons h2 p2
  have hq1 : q1.IsPath := ((Walk.cons_isPath_iff _ _).mpr ⟨hp1, hc1⟩).reverse
  have hq2 : q2.IsPath := (Walk.cons_isPath_iff _ _).mpr ⟨hp2, hc2⟩
  have hq12 : (q1.append q2).IsPath := by
    rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
    refine ⟨hq1.support_nodup, hq2.support_nodup.tail, fun a ha b hb hab => ?_⟩
    subst hab
    have ha_in : a ∈ (Walk.cons h1 p1).support := by
      have ha' : a ∈ (Walk.cons h1 p1).reverse.support := ha
      rwa [Walk.support_reverse, List.mem_reverse] at ha'
    have hb_in : a ∈ p2.support := by
      simpa [q2] using hb
    have hb_b2 : a ∈ branchSet T c u₂ := tree_branchSet_path_subset hT h2 hy hp2 a hb_in
    rw [Walk.support_cons, List.mem_cons] at ha_in
    rcases ha_in with hac | ha_p1
    · exact not_mem_branchSet_center c u₂ (hac ▸ hb_b2)
    · have ha_b1 : a ∈ branchSet T c u₁ := tree_branchSet_path_subset hT h1 hx hp1 a ha_p1
      exact Set.disjoint_left.mp (tree_branchSet_disjoint hT h1 h2 hne) ha_b1 hb_b2
  have hlen := tree_path_length_eq_dist hT hq12
  rw [Walk.length_append, tree_path_length_eq_dist hT hq1, tree_path_length_eq_dist hT hq2] at hlen
  exact hlen.symm

lemma tree_branchSet_compl_eq {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) {c₁ c₂ : V} (hadj : T.Adj c₁ c₂) :
    (branchSet T c₂ c₁)ᶜ = branchSet T c₁ c₂ := by
  ext x
  change ¬ (T.dist c₁ x < T.dist c₂ x) ↔ T.dist c₂ x < T.dist c₁ x
  have h := hT.dist_eq_dist_add_one_of_adj x hadj
  rw [SimpleGraph.dist_comm (u := x) (v := c₁), SimpleGraph.dist_comm (u := x) (v := c₂)] at h
  omega

lemma tree_adj_between_limbs_iff {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) {c₁ c₂ x y : V} (hadj : T.Adj c₁ c₂)
    (hx : x ∈ branchSet T c₂ c₁) (hy : y ∈ branchSet T c₁ c₂) :
    T.Adj x y ↔ x = c₁ ∧ y = c₂ := by
  constructor
  · intro hxy
    by_cases h1 : x = c₁
    · subst h1
      exact ⟨rfl, (tree_adj_center_iff_eq_root hT hadj hy).mp hxy⟩
    · exfalso
      have hy_in : y ∈ branchSet T c₂ c₁ := tree_branchSet_adj_closed hT hadj.symm hx hxy (by
        intro hy2
        subst hy2
        exact h1 ((tree_adj_center_iff_eq_root hT hadj.symm hx).mp hxy.symm))
      rw [← tree_branchSet_compl_eq hT hadj] at hy
      exact hy hy_in
  · rintro ⟨rfl, rfl⟩
    exact hadj

lemma tree_dist_between_limbs {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) {c₁ c₂ x y : V} (hadj : T.Adj c₁ c₂)
    (hx : x ∈ branchSet T c₂ c₁) (hy : y ∈ branchSet T c₁ c₂) :
    T.dist x y = T.dist x c₁ + 1 + T.dist c₂ y := by
  obtain ⟨p1, hp1, hlen1⟩ := tree_exists_isPath_length_eq_dist hT x c₁
  obtain ⟨p2, hp2, hlen2⟩ := tree_exists_isPath_length_eq_dist hT c₂ y
  have hp1_sub : ∀ z ∈ p1.support, z ∈ branchSet T c₂ c₁ := by
    intro z hz
    have hz' : z ∈ p1.reverse.support := by simpa [Walk.support_reverse] using hz
    exact tree_branchSet_path_subset hT hadj.symm hx hp1.reverse z hz'
  have hp2_sub : ∀ z ∈ p2.support, z ∈ branchSet T c₁ c₂ :=
    tree_branchSet_path_subset hT hadj hy hp2
  let q : T.Walk x y := p1.append (Walk.cons hadj p2)
  have hq : q.IsPath := by
    rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
    have hq2 : (Walk.cons hadj p2).IsPath :=
      (Walk.cons_isPath_iff _ _).mpr ⟨hp2, fun hc1 => not_mem_branchSet_center c₁ c₂ (hp2_sub c₁ hc1)⟩
    refine ⟨hp1.support_nodup, hq2.support_nodup.tail, fun a ha b hb hab => ?_⟩
    subst hab
    have ha1 := hp1_sub a ha
    have hb2 := hp2_sub a (by simpa using hb)
    rw [← tree_branchSet_compl_eq hT hadj] at hb2
    exact hb2 ha1
  have hlen := tree_path_length_eq_dist hT hq
  simp only [q, Walk.length_append, Walk.length_cons, hlen1, hlen2] at hlen
  omega

lemma iso_image_branchSet {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (c u : V) :
    e '' branchSet G c u = branchSet H (e c) (e u) := by
  ext w
  simp only [Set.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    change H.dist (e u) (e x) < H.dist (e c) (e x)
    rw [iso_dist_eq e, iso_dist_eq e]
    exact hx
  · intro hw
    refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
    change G.dist u (e.symm w) < G.dist c (e.symm w)
    have h1 := iso_dist_eq e u (e.symm w)
    have h2 := iso_dist_eq e c (e.symm w)
    simp only [RelIso.apply_symm_apply] at h1 h2
    change H.dist (e u) w < H.dist (e c) w at hw
    omega

/- Section 7: Rooted graph isomorphisms, rooted copy counts, and rooted paths -/

structure RootedIso {α β : Type*} (A : SimpleGraph α) (a : α) (B : SimpleGraph β) (b : β) where
  toIso : A ≃g B
  map_root : toIso a = b

namespace RootedIso

def rflIso {α : Type*} (A : SimpleGraph α) (a : α) : RootedIso A a A a where
  toIso := SimpleGraph.Iso.refl
  map_root := rfl

def symmIso {α β : Type*} {A : SimpleGraph α} {a : α} {B : SimpleGraph β} {b : β}
    (e : RootedIso A a B b) : RootedIso B b A a where
  toIso := e.toIso.symm
  map_root := (e.toIso.symm_apply_eq).mpr e.map_root.symm

def transIso {α β γ : Type*} {A : SimpleGraph α} {a : α} {B : SimpleGraph β} {b : β}
    {C : SimpleGraph γ} {c : γ}
    (e₁ : RootedIso A a B b) (e₂ : RootedIso B b C c) : RootedIso A a C c where
  toIso := e₁.toIso.trans e₂.toIso
  map_root := by
    change e₂.toIso (e₁.toIso a) = c
    rw [e₁.map_root, e₂.map_root]

end RootedIso

def rootedCopyCount {V : Type*} [Finite V] {k : ℕ}
    (A : SimpleGraph (Fin k)) (a : Fin k) (T : SimpleGraph V) (t : V) : ℕ := by
  classical
  haveI : Fintype V := Fintype.ofFinite V
  exact (Finset.univ.filter fun S : Finset V =>
    ∃ ht : t ∈ S, Nonempty (RootedIso A a (T.induce (S : Set V)) ⟨t, ht⟩)).card

lemma rootedCopyCount_eq_card {V : Type*} [Fintype V] {k : ℕ}
    (A : SimpleGraph (Fin k)) (a : Fin k) (T : SimpleGraph V) (t : V)
    [DecidablePred fun S : Finset V => ∃ ht : t ∈ S, Nonempty (RootedIso A a (T.induce (S : Set V)) ⟨t, ht⟩)] :
    rootedCopyCount A a T t =
      (Finset.univ.filter fun S : Finset V =>
        ∃ ht : t ∈ S, Nonempty (RootedIso A a (T.induce (S : Set V)) ⟨t, ht⟩)).card := by
  classical
  unfold rootedCopyCount
  congr 1
  ext S
  simp

lemma rootedCopyCount_congr_target {V W : Type*} [Finite V] [Finite W] {k : ℕ}
    (A : SimpleGraph (Fin k)) (a : Fin k)
    {T₁ : SimpleGraph V} {t₁ : V} {T₂ : SimpleGraph W} {t₂ : W}
    (e : RootedIso T₁ t₁ T₂ t₂) :
    rootedCopyCount A a T₁ t₁ = rootedCopyCount A a T₂ t₂ := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have : Fintype W := Fintype.ofFinite W
  rw [rootedCopyCount_eq_card, rootedCopyCount_eq_card]
  refine Finset.card_bij (fun S _ => S.map e.toIso.toEquiv.toEmbedding) ?_ ?_ ?_
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
    obtain ⟨ht, ⟨f⟩⟩ := hS
    have ht2 : t₂ ∈ S.map e.toIso.toEquiv.toEmbedding := by
      rw [Finset.mem_map]
      exact ⟨t₁, ht, e.map_root⟩
    have hset : (e.toIso : V → W) '' (S : Set V) = (S.map e.toIso.toEquiv.toEmbedding : Set W) := by
      ext w; simp
    refine ⟨ht2, ⟨{
      toIso := (f.toIso.trans (isoInduceImage e.toIso (S : Set V))).trans (induceSetEqIso T₂ hset)
      map_root := by
        apply Subtype.ext
        change e.toIso (f.toIso a).1 = t₂
        rw [f.map_root]
        exact e.map_root
    }⟩⟩
  · intro S₁ _ S₂ _ hEq
    exact Finset.map_injective _ hEq
  · intro U hU
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hU
    obtain ⟨ht2, ⟨f⟩⟩ := hU
    refine ⟨U.map e.symmIso.toIso.toEquiv.toEmbedding, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have ht1 : t₁ ∈ U.map e.symmIso.toIso.toEquiv.toEmbedding := by
        rw [Finset.mem_map]
        exact ⟨t₂, ht2, e.symmIso.map_root⟩
      have hset : (e.symmIso.toIso : W → V) '' (U : Set W) = (U.map e.symmIso.toIso.toEquiv.toEmbedding : Set V) := by
        ext v; simp
      refine ⟨ht1, ⟨{
        toIso := (f.toIso.trans (isoInduceImage e.symmIso.toIso (U : Set W))).trans (induceSetEqIso T₁ hset)
        map_root := by
          apply Subtype.ext
          change e.symmIso.toIso (f.toIso a).1 = t₁
          rw [f.map_root]
          exact e.symmIso.map_root
      }⟩⟩
    · ext w
      simp only [Finset.mem_map, Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨v, ⟨w', hw', rfl⟩, hvw⟩
        have : w' = w := by simpa [RootedIso.symmIso] using hvw
        exact this ▸ hw'
      · intro hw
        exact ⟨e.symmIso.toIso w, ⟨w, hw, rfl⟩, e.toIso.apply_symm_apply w⟩

lemma rootedCopyCount_congr_pattern {V : Type*} [Finite V] {k₁ k₂ : ℕ}
    {A₁ : SimpleGraph (Fin k₁)} {a₁ : Fin k₁} {A₂ : SimpleGraph (Fin k₂)} {a₂ : Fin k₂}
    (e : RootedIso A₁ a₁ A₂ a₂) (T : SimpleGraph V) (t : V) :
    rootedCopyCount A₁ a₁ T t = rootedCopyCount A₂ a₂ T t := by
  classical
  have : Fintype V := Fintype.ofFinite V
  rw [rootedCopyCount_eq_card, rootedCopyCount_eq_card]
  congr 1
  ext S
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨ht, ⟨f⟩⟩ => ⟨ht, ⟨e.symmIso.transIso f⟩⟩, fun ⟨ht, ⟨f⟩⟩ => ⟨ht, ⟨e.transIso f⟩⟩⟩

lemma rootedCopyCount_eq_zero_of_lt {V : Type*} [Finite V] {k : ℕ}
    (A : SimpleGraph (Fin k)) (a : Fin k) (T : SimpleGraph V) (t : V)
    (hlt : Nat.card V < k) : rootedCopyCount A a T t = 0 := by
  classical
  have : Fintype V := Fintype.ofFinite V
  rw [rootedCopyCount_eq_card, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro S _ ⟨_, ⟨f⟩⟩
  have h1 : S.card = k := card_eq_of_iso_induce f.toIso
  have h2 : S.card ≤ Fintype.card V := Finset.card_le_univ S
  rw [← Nat.card_eq_fintype_card] at h2
  omega

open Classical in
lemma rootedCopyCount_eq_ite_of_eq {V : Type*} [Finite V] {k : ℕ}
    (A : SimpleGraph (Fin k)) (a : Fin k) (T : SimpleGraph V) (t : V)
    (heq : Nat.card V = k) :
    rootedCopyCount A a T t = if Nonempty (RootedIso A a T t) then 1 else 0 := by
  have : Fintype V := Fintype.ofFinite V
  have hcard : Fintype.card V = k := by rw [← Nat.card_eq_fintype_card]; exact heq
  rw [rootedCopyCount_eq_card]
  have huniv_set : ((Finset.univ : Finset V) : Set V) = Set.univ := Finset.coe_univ
  let huniv : RootedIso (T.induce ((Finset.univ : Finset V) : Set V)) ⟨t, Finset.mem_univ t⟩ T t := {
    toIso := (induceSetEqIso T huniv_set).trans (SimpleGraph.induceUnivIso T)
    map_root := rfl
  }
  split_ifs with hiso
  · have hfilt : (Finset.univ.filter fun S : Finset V =>
        ∃ ht : t ∈ S, Nonempty (RootedIso A a (T.induce (S : Set V)) ⟨t, ht⟩)) = {Finset.univ} := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨_, ⟨f⟩⟩
        exact Finset.eq_univ_of_card S (by rw [card_eq_of_iso_induce f.toIso, hcard])
      · rintro rfl
        obtain ⟨e⟩ := hiso
        exact ⟨Finset.mem_univ t, ⟨e.transIso huniv.symmIso⟩⟩
    rw [hfilt, Finset.card_singleton]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro S _ ⟨ht, ⟨f⟩⟩
    have hS : S = Finset.univ := Finset.eq_univ_of_card S (by rw [card_eq_of_iso_induce f.toIso, hcard])
    subst hS
    exact hiso ⟨f.transIso huniv⟩

lemma rootedCopyCount_pos_iff {V : Type*} [Fintype V] {k : ℕ}
    (A : SimpleGraph (Fin k)) (a : Fin k) (T : SimpleGraph V) (t : V) :
    0 < rootedCopyCount A a T t ↔
      ∃ S : Finset V, ∃ ht : t ∈ S, Nonempty (RootedIso A a (T.induce (S : Set V)) ⟨t, ht⟩) := by
  classical
  rw [rootedCopyCount_eq_card, Finset.card_pos]
  constructor
  · rintro ⟨S, hS⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    exact ⟨S, hS⟩
  · rintro ⟨S, hS⟩
    exact ⟨S, by simp [hS]⟩

lemma rootedCopyCount_rootedPath {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (t : V) (h : ℕ) :
    rootedCopyCount (pathGraph (h + 1)) ⟨0, Nat.zero_lt_succ h⟩ T t =
      (Finset.univ.filter fun x : V => T.dist t x = h).card := by
  classical
  rw [rootedCopyCount_eq_card]
  refine Finset.card_bij
    (fun (S : Finset V) hS => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
      exact ((Classical.choice hS.2).toIso ⟨h, Nat.lt_succ_self h⟩).1) ?_ ?_ ?_
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
    let f := Classical.choice hS.2
    have hconnS : (T.induce (S : Set V)).Connected :=
      f.toIso.connected_iff.mp (pathGraph_connected (h + 1) (Nat.zero_lt_succ h))
    have hd : (T.induce (S : Set V)).dist (f.toIso ⟨0, Nat.zero_lt_succ h⟩)
        (f.toIso ⟨h, Nat.lt_succ_self h⟩) = h := by
      rw [iso_dist_eq f.toIso, pathGraph_dist_zero_last]
    rw [tree_dist_induce_eq hT hconnS, f.map_root] at hd
    exact hd
  · intro S₁ hS₁ S₂ hS₂ hEq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS₁ hS₂
    let f₁ := Classical.choice hS₁.2
    let f₂ := Classical.choice hS₂.2
    have hsupp : ∀ (S : Finset V) (ht : t ∈ S)
        (f : RootedIso (pathGraph (h + 1)) ⟨0, Nat.zero_lt_succ h⟩ (T.induce (S : Set V)) ⟨t, ht⟩),
        ∀ p : T.Walk t (f.toIso ⟨h, Nat.lt_succ_self h⟩).1, p.IsPath → S = p.support.toFinset := by
      intro S ht f p hp
      have hconnS : (T.induce (S : Set V)).Connected :=
        f.toIso.connected_iff.mp (pathGraph_connected (h + 1) (Nat.zero_lt_succ h))
      have hTs := tree_induce_isTree hT hconnS
      obtain ⟨q, hq, -⟩ := tree_exists_isPath_length_eq_dist hTs ⟨t, ht⟩ (f.toIso ⟨h, Nat.lt_succ_self h⟩)
      have hqT : (q.map (SimpleGraph.Embedding.induce (S : Set V)).toHom).IsPath :=
        hq.map Subtype.val_injective
      have hpeq : q.map (SimpleGraph.Embedding.induce (S : Set V)).toHom = p :=
        (hT.existsUnique_path _ _).unique hqT hp
      have hcard_p : p.support.toFinset.card = h + 1 := by
        rw [List.toFinset_card_of_nodup hp.support_nodup, Walk.length_support,
          tree_path_length_eq_dist hT hp]
        have hd : (T.induce (S : Set V)).dist (f.toIso ⟨0, Nat.zero_lt_succ h⟩)
            (f.toIso ⟨h, Nat.lt_succ_self h⟩) = h := by
          rw [iso_dist_eq f.toIso, pathGraph_dist_zero_last]
        rw [tree_dist_induce_eq hT hconnS, f.map_root] at hd
        change T.dist t (f.toIso ⟨h, Nat.lt_succ_self h⟩).1 = h at hd
        omega
      have hsub : p.support.toFinset ⊆ S := by
        intro z hz
        rw [List.mem_toFinset] at hz
        have hpsupp : p.support = q.support.map Subtype.val :=
          (congrArg Walk.support hpeq.symm).trans (Walk.support_map _ q)
        rw [hpsupp, List.mem_map] at hz
        obtain ⟨⟨w, hw⟩, _, rfl⟩ := hz
        exact hw
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [card_eq_of_iso_induce f.toIso, hcard_p])).symm
    obtain ⟨p, hp, -⟩ := tree_exists_isPath_length_eq_dist hT t (f₁.toIso ⟨h, Nat.lt_succ_self h⟩).1
    have h1 := hsupp S₁ hS₁.1 f₁ p hp
    have h2 := hsupp S₂ hS₂.1 f₂ (p.copy rfl hEq) (by rwa [Walk.isPath_copy])
    rw [h1, h2, Walk.support_copy]
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨p, hp, hplen⟩ := tree_exists_isPath_length_eq_dist hT t x
    have hph : p.length = h := by omega
    let S : Finset V := p.support.toFinset
    have htS : t ∈ S := by simp [S]
    let g : Fin (h + 1) → (S : Set V) :=
      fun i => ⟨p.getVert i.val, by simp [S, Walk.getVert_mem_support]⟩
    have hginj : Function.Injective g := by
      intro i j hij
      exact Fin.ext (tree_getVert_injective hp (by omega) (by omega) (congrArg Subtype.val hij))
    have hgsurj : Function.Surjective g := by
      rintro ⟨z, hz⟩
      simp only [S, Finset.mem_coe, List.mem_toFinset] at hz
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
      have hi' : i < h + 1 := by rw [Walk.length_support] at hi; omega
      refine ⟨⟨i, hi'⟩, Subtype.ext ?_⟩
      simp [g, Walk.support_getElem_eq_getVert p hi]
    let f : RootedIso (pathGraph (h + 1)) ⟨0, Nat.zero_lt_succ h⟩ (T.induce (S : Set V)) ⟨t, htS⟩ := {
      toIso := ⟨Equiv.ofBijective g ⟨hginj, hgsurj⟩, fun {i j} => by
        change T.Adj (p.getVert i.val) (p.getVert j.val) ↔ (pathGraph (h + 1)).Adj i j
        rw [pathGraph_adj_iff]
        exact tree_isPath_adj_getVert_iff hT hp (by omega) (by omega)⟩
      map_root := by
        apply Subtype.ext
        change p.getVert 0 = t
        exact Walk.getVert_zero p
    }
    have hSmem : ∃ ht : t ∈ S, Nonempty (RootedIso (pathGraph (h + 1)) ⟨0, Nat.zero_lt_succ h⟩
        (T.induce (S : Set V)) ⟨t, ht⟩) := ⟨htS, ⟨f⟩⟩
    refine ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSmem⟩, ?_⟩
    set f' := Classical.choice hSmem.2
    have hconnS : (T.induce (S : Set V)).Connected :=
      f'.toIso.connected_iff.mp (pathGraph_connected (h + 1) (Nat.zero_lt_succ h))
    have hd : T.dist t (f'.toIso ⟨h, Nat.lt_succ_self h⟩).1 = h := by
      have h0 : (T.induce (S : Set V)).dist (f'.toIso ⟨0, Nat.zero_lt_succ h⟩)
          (f'.toIso ⟨h, Nat.lt_succ_self h⟩) = h := by
        rw [iso_dist_eq f'.toIso, pathGraph_dist_zero_last]
      rw [tree_dist_induce_eq hT hconnS, f'.map_root] at h0
      exact h0
    have hmem : (f'.toIso ⟨h, Nat.lt_succ_self h⟩).1 ∈ p.support := by
      have := (f'.toIso ⟨h, Nat.lt_succ_self h⟩).2
      simpa [S] using this
    obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hmem
    have hi_le : i ≤ p.length := by rw [Walk.length_support] at hi; omega
    rw [Walk.support_getElem_eq_getVert p hi] at heq
    have hdi : T.dist t (p.getVert i) = i := by
      have htake := hp.take i
      have := tree_path_length_eq_dist hT htake
      rw [Walk.take_length, Nat.min_eq_left hi_le] at this
      exact this.symm
    have hih : i = h := by rw [heq] at hdi; omega
    change (f'.toIso ⟨h, Nat.lt_succ_self h⟩).1 = x
    rw [← heq, hih, ← hph, Walk.getVert_length]

lemma tree_card_ge_height_add_one {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {t x : V} {h : ℕ} (hx : T.dist t x = h) :
    h + 1 ≤ Fintype.card V := by
  classical
  obtain ⟨p, hp, hlen⟩ := tree_exists_isPath_length_eq_dist hT t x
  have h1 : p.support.toFinset.card = h + 1 := by
    rw [List.toFinset_card_of_nodup hp.support_nodup, Walk.length_support]; omega
  have h2 : p.support.toFinset.card ≤ Fintype.card V := Finset.card_le_univ _
  omega

lemma tree_iso_rootedPath_iff_card_eq {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (t : V) (h : ℕ)
    (hex : ∃ x : V, T.dist t x = h) :
    Fintype.card V = h + 1 ↔ Nonempty (RootedIso (pathGraph (h + 1)) ⟨0, Nat.zero_lt_succ h⟩ T t) := by
  classical
  constructor
  · intro hcard
    have hpos : 0 < rootedCopyCount (pathGraph (h + 1)) ⟨0, Nat.zero_lt_succ h⟩ T t := by
      rw [rootedCopyCount_rootedPath hT t h, Finset.card_pos]
      obtain ⟨x, hx⟩ := hex
      exact ⟨x, by simp [hx]⟩
    rw [rootedCopyCount_eq_ite_of_eq _ _ _ _ (by rw [Nat.card_eq_fintype_card, hcard])] at hpos
    split_ifs at hpos with hiso
    · exact hiso
    · omega
  · rintro ⟨e⟩
    have := Fintype.card_congr e.toIso.toEquiv
    simpa using this.symm

lemma tree_exists_height_preserving_leaf {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (t : V) (h : ℕ)
    (hex : ∃ x : V, T.dist t x = h)
    (hgt : h + 2 ≤ Fintype.card V) :
    ∃ v : V, v ≠ t ∧ T.degree v = 1 ∧ ∃ z : V, z ≠ v ∧ T.dist t z = h := by
  classical
  obtain ⟨x, hx⟩ := hex
  obtain ⟨p, hp, hplen⟩ := tree_exists_isPath_length_eq_dist hT t x
  have hpsupp_card : p.support.toFinset.card = h + 1 := by
    rw [List.toFinset_card_of_nodup hp.support_nodup, Walk.length_support]; omega
  let out := (Finset.univ : Finset V) \ p.support.toFinset
  have hout_ne : out.Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
    omega
  obtain ⟨v, hv_out, hv_max⟩ := Finset.exists_max_image out (fun w => T.dist t w) hout_ne
  simp only [out, Finset.mem_sdiff, Finset.mem_univ, true_and, List.mem_toFinset] at hv_out
  have hvt : v ≠ t := fun hvt => hv_out (hvt ▸ Walk.start_mem_support p)
  have hvx : v ≠ x := fun hvx => hv_out (hvx ▸ Walk.end_mem_support p)
  obtain ⟨q, hq, hqlen⟩ := tree_exists_isPath_length_eq_dist hT t v
  have hqnn : ¬ q.Nil := Walk.not_nil_of_ne hvt.symm
  have hdeg1 : T.degree v = 1 := by
    rw [degree_eq_one_iff_existsUnique_adj]
    refine ⟨q.penultimate, (q.adj_penultimate hqnn).symm, fun w hvw => ?_⟩
    by_contra hne
    have hnotmem : w ∉ q.support := by
      intro hwm
      exact hne (hT.isAcyclic.eq_penultimate_of_adj_end hq hvw hwm)
    have hcat : (q.concat hvw).IsPath := (Walk.concat_isPath_iff _).mpr ⟨hq, hnotmem⟩
    have hdw : T.dist t w = T.dist t v + 1 := by
      have := tree_path_length_eq_dist hT hcat
      rw [Walk.length_concat, hqlen] at this
      exact this.symm
    have hw_not_p : w ∉ p.support := by
      intro hwp
      have htake : p.takeUntil w hwp = q.concat hvw :=
        (hT.existsUnique_path t w).unique (hp.takeUntil hwp) hcat
      have hv_in_cat : v ∈ (q.concat hvw).support := by
        rw [Walk.support_concat, List.mem_append]
        exact Or.inl (Walk.end_mem_support q)
      rw [← htake] at hv_in_cat
      exact hv_out (Walk.support_takeUntil_subset_support p hwp hv_in_cat)
    have hw_out : w ∈ out := by simp [out, hw_not_p]
    have hle := hv_max w hw_out
    omega
  exact ⟨v, hvt, hdeg1, x, hvx.symm, hx⟩

/- Section 8: The double-broom subgraph criterion -/

def doubleBroom (k : ℕ) : SimpleGraph (Fin (k + 5)) where
  Adj i j :=
    (i.val < k ∧ j.val = i.val + 1) ∨
    (j.val < k ∧ i.val = j.val + 1) ∨
    (i.val = 0 ∧ (j.val = k + 1 ∨ j.val = k + 2)) ∨
    (j.val = 0 ∧ (i.val = k + 1 ∨ i.val = k + 2)) ∨
    (i.val = k ∧ (j.val = k + 3 ∨ j.val = k + 4)) ∨
    (j.val = k ∧ (i.val = k + 3 ∨ i.val = k + 4))
  symm := ⟨fun _ _ h => by rcases h with h | h | h | h | h | h <;> tauto⟩
  loopless := ⟨fun i h => by rcases h with h | h | h | h | h | h <;> omega⟩

lemma doubleBroom_adj_iff {k : ℕ} {i j : Fin (k + 5)} :
    (doubleBroom k).Adj i j ↔
      (i.val < k ∧ j.val = i.val + 1) ∨
      (j.val < k ∧ i.val = j.val + 1) ∨
      (i.val = 0 ∧ (j.val = k + 1 ∨ j.val = k + 2)) ∨
      (j.val = 0 ∧ (i.val = k + 1 ∨ i.val = k + 2)) ∨
      (i.val = k ∧ (j.val = k + 3 ∨ j.val = k + 4)) ∨
      (j.val = k ∧ (i.val = k + 3 ∨ i.val = k + 4)) := Iff.rfl

lemma doubleBroom_connected (k : ℕ) : (doubleBroom k).Connected := by
  have hpath : ∀ (m : ℕ) (hm : m ≤ k), (doubleBroom k).Reachable ⟨0, by omega⟩ ⟨m, by omega⟩ := by
    intro m
    induction m with
    | zero => intro _; exact Reachable.refl _
    | succ m ih =>
      intro hm
      refine (ih (by omega)).trans (Adj.reachable ?_)
      rw [doubleBroom_adj_iff]
      left
      exact ⟨by dsimp only; omega, rfl⟩
  rw [connected_iff_exists_forall_reachable]
  refine ⟨⟨0, by omega⟩, fun i => ?_⟩
  by_cases hi : i.val ≤ k
  · exact hpath i.val hi
  · have hcases : i.val = k + 1 ∨ i.val = k + 2 ∨ i.val = k + 3 ∨ i.val = k + 4 := by omega
    rcases hcases with h1 | h2 | h3 | h4
    · exact Adj.reachable (doubleBroom_adj_iff.mpr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl h1⟩))))
    · exact Adj.reachable (doubleBroom_adj_iff.mpr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr h2⟩))))
    · exact (hpath k le_rfl).trans (Adj.reachable (doubleBroom_adj_iff.mpr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl h3⟩)))))))
    · exact (hpath k le_rfl).trans (Adj.reachable (doubleBroom_adj_iff.mpr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr h4⟩)))))))

lemma doubleBroom_dist_zero_k (k : ℕ) :
    (doubleBroom k).dist ⟨0, by omega⟩ ⟨k, by omega⟩ = k := by
  have hwalk : ∀ (m : ℕ) (hm : m ≤ k), ∃ p : (doubleBroom k).Walk ⟨0, by omega⟩ ⟨m, by omega⟩, p.length = m := by
    intro m
    induction m with
    | zero => intro _; exact ⟨Walk.nil, rfl⟩
    | succ m ih =>
      intro hm
      obtain ⟨p, hp⟩ := ih (by omega)
      have hadj : (doubleBroom k).Adj ⟨m, by omega⟩ ⟨m + 1, by omega⟩ :=
        doubleBroom_adj_iff.mpr (Or.inl ⟨by dsimp only; omega, rfl⟩)
      exact ⟨p.concat hadj, by rw [Walk.length_concat, hp]⟩
  have hle : (doubleBroom k).dist ⟨0, by omega⟩ ⟨k, by omega⟩ ≤ k := by
    obtain ⟨p, hp⟩ := hwalk k le_rfl
    calc (doubleBroom k).dist ⟨0, by omega⟩ ⟨k, by omega⟩ ≤ p.length := SimpleGraph.dist_le p
      _ = k := hp
  let f : Fin (k + 5) → ℤ := fun i =>
    if i.val ≤ k then (i.val : ℤ)
    else if i.val ≤ k + 2 then 0
    else (k : ℤ)
  have hstep : ∀ a b : Fin (k + 5), (doubleBroom k).Adj a b → f b - f a ≤ 1 := by
    intro a b hab
    rw [doubleBroom_adj_iff] at hab
    dsimp only [f]
    rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩ <;>
      split_ifs <;> omega
  have hge : ∀ {a b : Fin (k + 5)} (p : (doubleBroom k).Walk a b), f b - f a ≤ p.length := by
    intro a b p
    induction p with
    | nil => simp
    | @cons x y z hxy q ih =>
      have hs := hstep x y hxy
      simp only [Walk.length_cons, Nat.cast_add, Nat.cast_one]
      omega
  obtain ⟨p, hp⟩ := ((doubleBroom_connected k) ⟨0, by omega⟩ ⟨k, by omega⟩).exists_walk_length_eq_dist
  have hb := hge p
  rw [hp] at hb
  have hf0 : f ⟨0, by omega⟩ = 0 := by simp [f]
  have hfk : f ⟨k, by omega⟩ = (k : ℤ) := by simp [f]
  rw [hf0, hfk] at hb
  omega

lemma tree_inducedCopyCount_doubleBroom_pos_iff {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {k : ℕ} (hk : 1 ≤ k) :
    0 < inducedCopyCount (doubleBroom k) T ↔
      ∃ x y : V, 3 ≤ T.degree x ∧ 3 ≤ T.degree y ∧ T.dist x y = k := by
  classical
  rw [inducedCopyCount_pos_iff]
  constructor
  · rintro ⟨S, ⟨e⟩⟩
    have hconnS : (T.induce (S : Set V)).Connected :=
      e.connected_iff.mp (doubleBroom_connected k)
    let x := (e ⟨0, by omega⟩).1
    let y := (e ⟨k, by omega⟩).1
    have hdist : T.dist x y = k := by
      have hd : (T.induce (S : Set V)).dist (e ⟨0, by omega⟩) (e ⟨k, by omega⟩) = k := by
        rw [iso_dist_eq e, doubleBroom_dist_zero_k k]
      rw [tree_dist_induce_eq hT hconnS] at hd
      exact hd
    have hdeg0 : 3 ≤ T.degree x := by
      let a1 := (e ⟨1, by omega⟩).1
      let a2 := (e ⟨k + 1, by omega⟩).1
      let a3 := (e ⟨k + 2, by omega⟩).1
      have h12 : a1 ≠ a2 := fun h => by
        have := congrArg Fin.val (e.injective (Subtype.ext h)); dsimp only at this; omega
      have h13 : a1 ≠ a3 := fun h => by
        have := congrArg Fin.val (e.injective (Subtype.ext h)); dsimp only at this; omega
      have h23 : a2 ≠ a3 := fun h => by
        have := congrArg Fin.val (e.injective (Subtype.ext h)); dsimp only at this; omega
      have ha1 : T.Adj x a1 := e.map_rel_iff.mpr (doubleBroom_adj_iff.mpr (Or.inl ⟨hk, rfl⟩))
      have ha2 : T.Adj x a2 := e.map_rel_iff.mpr (doubleBroom_adj_iff.mpr
        (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩))))
      have ha3 : T.Adj x a3 := e.map_rel_iff.mpr (doubleBroom_adj_iff.mpr
        (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩))))
      rw [← card_neighborFinset_eq_degree]
      have hsub : ({a1, a2, a3} : Finset V) ⊆ T.neighborFinset x := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rw [mem_neighborFinset]
        rcases hz with rfl | rfl | rfl <;> assumption
      have hcard3 : ({a1, a2, a3} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
      exact hcard3 ▸ Finset.card_le_card hsub
    have hdegk : 3 ≤ T.degree y := by
      let b1 := (e ⟨k - 1, by omega⟩).1
      let b2 := (e ⟨k + 3, by omega⟩).1
      let b3 := (e ⟨k + 4, by omega⟩).1
      have h12 : b1 ≠ b2 := fun h => by
        have := congrArg Fin.val (e.injective (Subtype.ext h)); dsimp only at this; omega
      have h13 : b1 ≠ b3 := fun h => by
        have := congrArg Fin.val (e.injective (Subtype.ext h)); dsimp only at this; omega
      have h23 : b2 ≠ b3 := fun h => by
        have := congrArg Fin.val (e.injective (Subtype.ext h)); dsimp only at this; omega
      have hb1 : T.Adj y b1 := e.map_rel_iff.mpr (doubleBroom_adj_iff.mpr
        (Or.inr (Or.inl ⟨by dsimp only; omega, by dsimp only; omega⟩)))
      have hb2 : T.Adj y b2 := e.map_rel_iff.mpr (doubleBroom_adj_iff.mpr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩))))))
      have hb3 : T.Adj y b3 := e.map_rel_iff.mpr (doubleBroom_adj_iff.mpr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩))))))
      rw [← card_neighborFinset_eq_degree]
      have hsub : ({b1, b2, b3} : Finset V) ⊆ T.neighborFinset y := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rw [mem_neighborFinset]
        rcases hz with rfl | rfl | rfl <;> assumption
      have hcard3 : ({b1, b2, b3} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
      exact hcard3 ▸ Finset.card_le_card hsub
    exact ⟨x, y, hdeg0, hdegk, hdist⟩
  · rintro ⟨x, y, hdx, hdy, hxy⟩
    obtain ⟨p, hp, hplen⟩ := tree_exists_isPath_length_eq_dist hT x y
    have hpk : p.length = k := by omega
    have hnx : (T.neighborFinset x).card ≥ 3 := by rwa [card_neighborFinset_eq_degree]
    have hny : (T.neighborFinset y).card ≥ 3 := by rwa [card_neighborFinset_eq_degree]
    have hp1_mem : p.getVert 1 ∈ T.neighborFinset x := by
      rw [mem_neighborFinset]
      simpa using p.adj_getVert_succ (by omega : 0 < p.length)
    have hpk1_mem : p.getVert (k - 1) ∈ T.neighborFinset y := by
      rw [mem_neighborFinset]
      have := p.adj_getVert_succ (by omega : k - 1 < p.length)
      have heq : k - 1 + 1 = p.length := by omega
      rw [heq, Walk.getVert_length] at this
      exact this.symm
    have hx_er : 2 ≤ ((T.neighborFinset x).erase (p.getVert 1)).card := by
      rw [Finset.card_erase_of_mem hp1_mem]; omega
    have hy_er : 2 ≤ ((T.neighborFinset y).erase (p.getVert (k - 1))).card := by
      rw [Finset.card_erase_of_mem hpk1_mem]; omega
    obtain ⟨a₁, ha₁, a₂, ha₂, ha12⟩ := Finset.one_lt_card.mp (by omega : 1 < ((T.neighborFinset x).erase (p.getVert 1)).card)
    obtain ⟨b₁, hb₁, b₂, hb₂, hb12⟩ := Finset.one_lt_card.mp (by omega : 1 < ((T.neighborFinset y).erase (p.getVert (k - 1))).card)
    simp only [Finset.mem_erase, mem_neighborFinset] at ha₁ ha₂ hb₁ hb₂
    have ha_not_p : ∀ a, a ≠ p.getVert 1 → T.Adj x a → a ∉ p.support := by
      intro a hane hxa ham
      obtain ⟨i, hi, hieq⟩ := List.getElem_of_mem ham
      have hi_le : i ≤ p.length := by rw [Walk.length_support] at hi; omega
      rw [Walk.support_getElem_eq_getVert p hi] at hieq
      have hadj := (tree_isPath_adj_getVert_iff hT hp (Nat.zero_le _) hi_le).mp
        (by simpa [hieq] using hxa)
      have hi1 : i = 1 := by omega
      exact hane (hieq.symm.trans (by rw [hi1]))
    have hb_not_p : ∀ b, b ≠ p.getVert (k - 1) → T.Adj y b → b ∉ p.support := by
      intro b hbne hyb hbm
      obtain ⟨i, hi, hieq⟩ := List.getElem_of_mem hbm
      have hi_le : i ≤ p.length := by rw [Walk.length_support] at hi; omega
      rw [Walk.support_getElem_eq_getVert p hi] at hieq
      have hadj := (tree_isPath_adj_getVert_iff hT hp (le_refl _) hi_le).mp
        (by simpa [hieq, Walk.getVert_length] using hyb)
      have hik : i = k - 1 := by omega
      exact hbne (hieq.symm.trans (by rw [hik]))
    have ha1_np := ha_not_p a₁ ha₁.1 ha₁.2
    have ha2_np := ha_not_p a₂ ha₂.1 ha₂.2
    have hb1_np := hb_not_p b₁ hb₁.1 hb₁.2
    have hb2_np := hb_not_p b₂ hb₂.1 hb₂.2
    have h01 : T.Adj x (p.getVert 1) := by simpa using p.adj_getVert_succ (by omega : 0 < p.length)
    have hp_in_br : ∀ i, 1 ≤ i → i ≤ k → p.getVert i ∈ branchSet T x (p.getVert 1) := by
      intro i hi1 hik
      rw [tree_mem_branchSet_iff_path_avoids_center hT h01]
      intro q hq
      have hsrc : (p.take i).getVert 1 = p.getVert 1 := by
        rw [Walk.take_getVert, Nat.min_eq_right hi1]
      have hdrop : ((p.take i).drop 1).copy hsrc rfl = q := by
        have hp_d : (((p.take i).drop 1).copy hsrc rfl).IsPath := by
          rw [Walk.isPath_copy]; exact (hp.take i).drop 1
        exact (hT.existsUnique_path _ _).unique hp_d hq
      intro hxmem
      rw [← hdrop, Walk.support_copy] at hxmem
      obtain ⟨m, hm, hmeq⟩ := List.getElem_of_mem hxmem
      have hm' : 1 + m ≤ i := by
        rw [Walk.length_support, Walk.drop_length, Walk.take_length, Nat.min_eq_left (by omega)] at hm
        omega
      rw [Walk.support_getElem_eq_getVert _ hm, Walk.drop_getVert, Walk.take_getVert,
        Nat.min_eq_right hm'] at hmeq
      have h0eq : p.getVert (1 + m) = p.getVert 0 := by simpa using hmeq
      have := tree_getVert_injective hp (by omega) (Nat.zero_le _) h0eq
      omega
    have hy_in_br : y ∈ branchSet T x (p.getVert 1) := by
      have := hp_in_br k hk le_rfl
      rw [← hpk, Walk.getVert_length] at this
      exact this
    have hb_in_br : ∀ b, b ≠ p.getVert (k - 1) → T.Adj y b → b ∈ branchSet T x (p.getVert 1) := by
      intro b hbne hyb
      refine tree_branchSet_adj_closed hT h01 hy_in_br hyb ?_
      intro hbx
      exact hb_not_p b hbne hyb (hbx ▸ Walk.start_mem_support p)
    have hb1_br := hb_in_br b₁ hb₁.1 hb₁.2
    have hb2_br := hb_in_br b₂ hb₂.1 hb₂.2
    let f : Fin (k + 5) → V := fun i =>
      if h : i.val ≤ k then p.getVert i.val
      else if i.val = k + 1 then a₁
      else if i.val = k + 2 then a₂
      else if i.val = k + 3 then b₁
      else b₂
    have ha_ne_b : ∀ a b, a ≠ p.getVert 1 → T.Adj x a → b ∈ branchSet T x (p.getVert 1) →
        a ≠ b ∧ ¬ T.Adj a b := by
      intro a b hane hxa hbb
      have habr : a ∈ branchSet T x a := mem_branchSet_self hxa
      have hdisj := tree_branchSet_disjoint hT hxa h01 hane
      exact ⟨fun heq => Set.disjoint_left.mp hdisj habr (heq ▸ hbb),
        tree_no_adj_between_branches hT hxa h01 hane habr hbb⟩
    have ha_adj_p_iff : ∀ a, a ≠ p.getVert 1 → T.Adj x a → ∀ i ≤ k,
        T.Adj a (p.getVert i) ↔ i = 0 := by
      intro a hane hxa i hik
      constructor
      · intro hai
        by_cases hi0 : i = 0
        · exact hi0
        · exfalso
          exact (ha_ne_b a (p.getVert i) hane hxa (hp_in_br i (by omega) hik)).2 hai
      · rintro rfl
        simpa using hxa.symm
    have hpk_adj : T.Adj y (p.getVert (k - 1)) := by
      have := p.adj_getVert_succ (by omega : k - 1 < p.length)
      have heq : k - 1 + 1 = p.length := by omega
      rw [heq, Walk.getVert_length] at this
      exact this.symm
    have hp_in_br_y : ∀ i, i < k → p.getVert i ∈ branchSet T y (p.getVert (k - 1)) := by
      intro i hik
      rw [tree_mem_branchSet_iff_path_avoids_center hT hpk_adj]
      intro q hq
      have hsrc : (p.take (k - 1)).getVert i = p.getVert i := by
        rw [Walk.take_getVert, Nat.min_eq_right (by omega)]
      let r : T.Walk (p.getVert (k - 1)) (p.getVert i) :=
        (((p.take (k - 1)).drop i).copy hsrc rfl).reverse
      have hr : r.IsPath := by
        rw [Walk.isPath_reverse_iff, Walk.isPath_copy]
        exact (hp.take (k - 1)).drop i
      have hreq : r = q := (hT.existsUnique_path _ _).unique hr hq
      rw [← hreq]
      intro hym
      rw [Walk.support_reverse, List.mem_reverse, Walk.support_copy] at hym
      obtain ⟨m, hm, hmeq⟩ := List.getElem_of_mem hym
      have hm' : i + m ≤ k - 1 := by
        rw [Walk.length_support, Walk.drop_length, Walk.take_length, Nat.min_eq_left (by omega)] at hm
        omega
      rw [Walk.support_getElem_eq_getVert _ hm, Walk.drop_getVert, Walk.take_getVert,
        Nat.min_eq_right hm'] at hmeq
      have hky : p.getVert (i + m) = p.getVert p.length := by rw [Walk.getVert_length]; exact hmeq
      have := tree_getVert_injective hp (by omega) le_rfl hky
      omega
    have hb_adj_p_iff : ∀ b, b ≠ p.getVert (k - 1) → T.Adj y b → ∀ i ≤ k,
        T.Adj b (p.getVert i) ↔ i = k := by
      intro b hbne hyb i hik
      constructor
      · intro hbi
        by_cases hi : i = k
        · exact hi
        · exfalso
          have hbbr : b ∈ branchSet T y b := mem_branchSet_self hyb
          have hibr : p.getVert i ∈ branchSet T y (p.getVert (k - 1)) := hp_in_br_y i (by omega)
          exact tree_no_adj_between_branches hT hyb hpk_adj hbne hbbr hibr hbi
      · intro hik'
        rw [hik']
        have hkeq : p.getVert k = y := by rw [← hpk, Walk.getVert_length]
        rw [hkeq]
        exact hyb.symm
    have hna12 : ¬ T.Adj a₁ a₂ :=
      tree_no_adj_between_branches hT ha₁.2 ha₂.2 ha12 (mem_branchSet_self ha₁.2) (mem_branchSet_self ha₂.2)
    have hnb12 : ¬ T.Adj b₁ b₂ :=
      tree_no_adj_between_branches hT hb₁.2 hb₂.2 hb12 (mem_branchSet_self hb₁.2) (mem_branchSet_self hb₂.2)
    have hfinj : Function.Injective f := by
      intro i j hij
      dsimp only [f] at hij
      split_ifs at hij with hi hj hj1 hj2 hj3 hi1 hj4 hj5 hj6 hi2 hj7 hj8 hj9 hi3 hj10 hj11 hj12
      · exact Fin.ext (tree_getVert_injective hp (by omega) (by omega) hij)
      · exact absurd (hij ▸ p.getVert_mem_support i.val) ha1_np
      · exact absurd (hij ▸ p.getVert_mem_support i.val) ha2_np
      · exact absurd (hij ▸ p.getVert_mem_support i.val) hb1_np
      · exact absurd (hij ▸ p.getVert_mem_support i.val) hb2_np
      · exact absurd (hij.symm ▸ p.getVert_mem_support j.val) ha1_np
      · exact Fin.ext (by omega)
      · exact absurd hij ha12
      · exact absurd hij (ha_ne_b a₁ b₁ ha₁.1 ha₁.2 hb1_br).1
      · exact absurd hij (ha_ne_b a₁ b₂ ha₁.1 ha₁.2 hb2_br).1
      · exact absurd (hij.symm ▸ p.getVert_mem_support j.val) ha2_np
      · exact absurd hij.symm ha12
      · exact Fin.ext (by omega)
      · exact absurd hij (ha_ne_b a₂ b₁ ha₂.1 ha₂.2 hb1_br).1
      · exact absurd hij (ha_ne_b a₂ b₂ ha₂.1 ha₂.2 hb2_br).1
      · exact absurd (hij.symm ▸ p.getVert_mem_support j.val) hb1_np
      · exact absurd hij.symm (ha_ne_b a₁ b₁ ha₁.1 ha₁.2 hb1_br).1
      · exact absurd hij.symm (ha_ne_b a₂ b₁ ha₂.1 ha₂.2 hb1_br).1
      · exact Fin.ext (by omega)
      · exact absurd hij hb12
      · exact absurd (hij.symm ▸ p.getVert_mem_support j.val) hb2_np
      · exact absurd hij.symm (ha_ne_b a₁ b₂ ha₁.1 ha₁.2 hb2_br).1
      · exact absurd hij.symm (ha_ne_b a₂ b₂ ha₂.1 ha₂.2 hb2_br).1
      · exact absurd hij.symm hb12
      · exact Fin.ext (by omega)
    let S : Finset V := Finset.univ.image f
    let fS : Fin (k + 5) → (S : Set V) := fun i => ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i)⟩
    have hfS_bij : Function.Bijective fS := by
      refine ⟨fun i j h => hfinj (congrArg Subtype.val h), fun ⟨z, hz⟩ => ?_⟩
      simp only [S, Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and] at hz
      obtain ⟨i, rfl⟩ := hz
      exact ⟨i, rfl⟩
    refine ⟨S, ⟨⟨Equiv.ofBijective fS hfS_bij, fun {i j} => ?_⟩⟩⟩
    change T.Adj (f i) (f j) ↔ (doubleBroom k).Adj i j
    rw [doubleBroom_adj_iff]
    dsimp only [f]
    split_ifs
    · rw [tree_isPath_adj_getVert_iff hT hp (by omega) (by omega)]
      constructor
      · rintro (h | h)
        · exact Or.inl ⟨by omega, h.symm⟩
        · exact Or.inr (Or.inl ⟨by omega, h.symm⟩)
      · rintro (⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h | h⟩ | ⟨_, h | h⟩ | ⟨_, h | h⟩ | ⟨_, h | h⟩) <;> omega
    · rw [adj_comm, ha_adj_p_iff a₁ ha₁.1 ha₁.2 i.val (by omega)]
      constructor
      · intro h0; exact Or.inr (Or.inr (Or.inl ⟨h0, Or.inl (by omega)⟩))
      · rintro (⟨_, _⟩ | ⟨_, _⟩ | ⟨h0, _⟩ | ⟨_, _ | _⟩ | ⟨_, _ | _⟩ | ⟨_, _ | _⟩) <;> omega
    · rw [adj_comm, ha_adj_p_iff a₂ ha₂.1 ha₂.2 i.val (by omega)]
      constructor
      · intro h0; exact Or.inr (Or.inr (Or.inl ⟨h0, Or.inr (by omega)⟩))
      · rintro (⟨_, _⟩ | ⟨_, _⟩ | ⟨h0, _⟩ | ⟨_, _ | _⟩ | ⟨_, _ | _⟩ | ⟨_, _ | _⟩) <;> omega
    · rw [adj_comm, hb_adj_p_iff b₁ hb₁.1 hb₁.2 i.val (by omega)]
      constructor
      · intro hk0; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hk0, Or.inl (by omega)⟩))))
      · rintro (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _ | _⟩ | ⟨_, _ | _⟩ | ⟨hk0, _⟩ | ⟨_, _ | _⟩) <;> omega
    · rw [adj_comm, hb_adj_p_iff b₂ hb₂.1 hb₂.2 i.val (by omega)]
      constructor
      · intro hk0; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hk0, Or.inr (by omega)⟩))))
      · rintro (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _ | _⟩ | ⟨_, _ | _⟩ | ⟨hk0, _⟩ | ⟨_, _ | _⟩) <;> omega
    · rw [ha_adj_p_iff a₁ ha₁.1 ha₁.2 j.val (by omega)]
      constructor
      · intro h0; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h0, Or.inl (by omega)⟩)))
      · rintro (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _ | _⟩ | ⟨h0, _⟩ | ⟨_, _ | _⟩ | ⟨_, _ | _⟩) <;> omega
    · simp only [T.irrefl, false_iff]
      rintro (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _ | _⟩ | ⟨_, _ | _⟩ | ⟨_, _ | _⟩ | ⟨_, _ | _⟩) <;> omega
    · simp only [hna12, false_iff]
      rintro (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _ | _⟩ | ⟨_, _ | _⟩ | ⟨_, _ | _⟩ | ⟨_, _ | _⟩) <;> omega
    · simp only [(ha_ne_b a₁ b₁ ha₁.1 ha₁.2 hb1_br).2, false_iff]
      rintro (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _ | _⟩ | ⟨_, _ | _⟩ | ⟨_, _ | _⟩ | ⟨_, _ | _⟩) <;> omega
    · simp only [(ha_ne_b a₁ b₂ ha₁.1 ha₁.2 hb2_br).2, false_iff]
      rintro (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _ | _⟩ | ⟨_, _ | _⟩ | ⟨_, _ | _⟩ | ⟨_, _ | _⟩) <;> omega
    · rw [ha_adj_p_iff a₂ ha₂.1 ha₂.2 j.val (by omega)]
      constructor
      · intro h0; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h0, Or.inr (by omega)⟩)))
      · rintro (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _ | _⟩ | ⟨h0, _⟩ | ⟨_, _ | _⟩ | ⟨_, _ | _⟩) <;> omega
    · simp only [show ¬ T.Adj a₂ a₁ from fun h => hna12 h.symm, false_iff]
      rintro (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _ | _⟩ | ⟨_, _ | _⟩ | ⟨_, _ | _⟩ | ⟨_, _ | _⟩) <;> omega
    · simp only [T.irrefl, false_iff]
      rintro (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _ | _⟩ | ⟨_, _ | _⟩ | ⟨_, _ | _⟩ | ⟨_, _ | _⟩) <;> omega
    · simp only [(ha_ne_b a₂ b₁ ha₂.1 ha₂.2 hb1_br).2, false_iff]
      rintro (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _ | _⟩ | ⟨_, _ | _⟩ | ⟨_, _ | _⟩ | ⟨_, _ | _⟩) <;> omega
    · simp only [(ha_ne_b a₂ b₂ ha₂.1 ha₂.2 hb2_br).2, false_iff]
      rintro (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _ | _⟩ | ⟨_, _ | _⟩ | ⟨_, _ | _⟩ | ⟨_, _ | _⟩) <;> omega
    · rw [hb_adj_p_iff b₁ hb₁.1 hb₁.2 j.val (by omega)]
      constructor
      · intro hk0; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hk0, Or.inl (by omega)⟩))))
      · rintro (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _ | _⟩ | ⟨_, _ | _⟩ | ⟨_, _ | _⟩ | ⟨hk0, _⟩) <;> omega
    · simp only [show ¬ T.Adj b₁ a₁ from fun h => (ha_ne_b a₁ b₁ ha₁.1 ha₁.2 hb1_br).2 h.symm, false_iff]
      rintro (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _ | _⟩ | ⟨_, _ | _⟩ | ⟨_, _ | _⟩ | ⟨_, _ | _⟩) <;> omega
    · simp only [show ¬ T.Adj b₁ a₂ from fun h => (ha_ne_b a₂ b₁ ha₂.1 ha₂.2 hb1_br).2 h.symm, false_iff]
      rintro (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _ | _⟩ | ⟨_, _ | _⟩ | ⟨_, _ | _⟩ | ⟨_, _ | _⟩) <;> omega
    · simp only [T.irrefl, false_iff]
      rintro (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _ | _⟩ | ⟨_, _ | _⟩ | ⟨_, _ | _⟩ | ⟨_, _ | _⟩) <;> omega
    · simp only [hnb12, false_iff]
      rintro (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _ | _⟩ | ⟨_, _ | _⟩ | ⟨_, _ | _⟩ | ⟨_, _ | _⟩) <;> omega
    · rw [hb_adj_p_iff b₂ hb₂.1 hb₂.2 j.val (by omega)]
      constructor
      · intro hk0; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hk0, Or.inr (by omega)⟩))))
      · rintro (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _ | _⟩ | ⟨_, _ | _⟩ | ⟨_, _ | _⟩ | ⟨hk0, _⟩) <;> omega
    · simp only [show ¬ T.Adj b₂ a₁ from fun h => (ha_ne_b a₁ b₂ ha₁.1 ha₁.2 hb2_br).2 h.symm, false_iff]
      rintro (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _ | _⟩ | ⟨_, _ | _⟩ | ⟨_, _ | _⟩ | ⟨_, _ | _⟩) <;> omega
    · simp only [show ¬ T.Adj b₂ a₂ from fun h => (ha_ne_b a₂ b₂ ha₂.1 ha₂.2 hb2_br).2 h.symm, false_iff]
      rintro (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _ | _⟩ | ⟨_, _ | _⟩ | ⟨_, _ | _⟩ | ⟨_, _ | _⟩) <;> omega
    · simp only [show ¬ T.Adj b₂ b₁ from fun h => hnb12 h.symm, false_iff]
      rintro (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _ | _⟩ | ⟨_, _ | _⟩ | ⟨_, _ | _⟩ | ⟨_, _ | _⟩) <;> omega
    · simp only [T.irrefl, false_iff]
      rintro (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _ | _⟩ | ⟨_, _ | _⟩ | ⟨_, _ | _⟩ | ⟨_, _ | _⟩) <;> omega

lemma exists_deg3_dist_iff_of_hypomorphic {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hG : G.IsTree) (hH : H.IsTree) (h : Hypomorphic G H)
    {k : ℕ} (hk1 : 1 ≤ k) (hklt : k + 5 < Fintype.card V) :
    (∃ x y : V, 3 ≤ G.degree x ∧ 3 ≤ G.degree y ∧ G.dist x y = k) ↔
    (∃ x y : W, 3 ≤ H.degree x ∧ 3 ≤ H.degree y ∧ H.dist x y = k) := by
  rw [← tree_inducedCopyCount_doubleBroom_pos_iff hG hk1,
    ← tree_inducedCopyCount_doubleBroom_pos_iff hH hk1,
    kelly_lemma h hklt (doubleBroom k)]

end

end OpenProofs.Lib.TreeRecon
