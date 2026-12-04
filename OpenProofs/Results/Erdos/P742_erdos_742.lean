import FormalConjectures.ErdosProblems.«742»

/-!
# Erdős Problem 742: `erdos_742` (Murty–Simon Conjecture)

Upstream: `Erdos742.erdos_742`.

Every diameter-$2$-critical finite simple graph $G$ on $n$ vertices has at most
$\lfloor n^2 / 4 \rfloor$ edges.

Attribution: The Murty–Simon conjecture was resolved for all $n \ge 3$ in October 2026 by
Sanjana Das and Jacob Fox ("A proof of the Murty–Simon conjecture on diameter-2-critical graphs",
arXiv:2610.39032), building on the edge-bound method discovered by GPT-5.6 Sol (August 2026) via
the inequality $|E(G) \setminus M| \le |\overline{E}(G)|$ for any maximal matching $M$ of $G$.

This file gives a self-contained elementary proof of that inequality using an auxiliary bipartite
graph between non-matching edges and critical non-edges together with a weighted switch-exit
charging argument into non-critical non-edges.
-/

open SimpleGraph Finset Erdos742

namespace OpenProofs.Erdos742

namespace MurtySimon

open scoped Classical

/- Basic arithmetic, `Sym2`, and fiberwise helpers -/

private lemma two_mul_choose_two (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, mul_add, ih]
    cases k with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel]
      ring

private lemma sym2_exists_mk {α : Type*} (e : Sym2 α) : ∃ a b, e = s(a, b) :=
  Sym2.ind (fun a b => ⟨a, b, rfl⟩) e

private lemma sum_fiberwise_nat {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : Finset β) (f : α → β) (g : α → ℕ)
    (hmaps : ∀ a ∈ s, f a ∈ t) :
    ∑ b ∈ t, ∑ a ∈ s.filter (fun x => f x = b), g a = ∑ a ∈ s, g a := by
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a ha => ?_
  simp [hmaps a ha]

private lemma card_fiberwise_nat {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : Finset β) (f : α → β)
    (hmaps : ∀ a ∈ s, f a ∈ t) :
    ∑ b ∈ t, (s.filter (fun x => f x = b)).card = s.card := by
  simpa using sum_fiberwise_nat s t f (fun _ => 1) hmaps

/- Section 1: Diameter-2-critical characterization -/

private lemma ediam_eq_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : IsDiameter2Critical G) : G.ediam = 2 := by
  have hne : G.diam ≠ 0 := by rw [hG.1]; decide
  have hnt : G.ediam ≠ ⊤ := G.ediam_ne_top_of_diam_ne_zero hne
  rw [← ENat.natCast_toNat hnt]
  exact congrArg Nat.cast hG.1

private lemma nonedge_has_common_neighbor {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : IsDiameter2Critical G) {u v : V}
    (hne : u ≠ v) (hnadj : ¬ G.Adj u v) :
    ∃ w, G.Adj u w ∧ G.Adj w v := by
  by_contra h
  push Not at h
  have hcn : G.commonNeighbors u v = ∅ := by
    ext w
    simp only [SimpleGraph.mem_commonNeighbors, Set.mem_empty_iff_false, iff_false]
    intro ⟨huw, hvw⟩
    exact h w huw hvw.symm
  have hgt : 2 < G.edist u v :=
    SimpleGraph.two_lt_edist_iff.mpr ⟨hne, hnadj, hcn⟩
  have hle : G.edist u v ≤ 2 := ediam_eq_two hG ▸ G.edist_le_ediam
  exact not_lt_of_ge hle hgt

private lemma edge_no_common_neighbor_or_critical {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : IsDiameter2Critical G) {x y : V} (hxy : G.Adj x y) :
    (∀ z, ¬ (G.Adj x z ∧ G.Adj z y)) ∨
    ∃ u v w : V, u ≠ v ∧ ¬ G.Adj u v ∧
      (∀ z, (G.Adj u z ∧ G.Adj z v) ↔ z = w) ∧
      (s(x, y) = s(u, w) ∨ s(x, y) = s(w, v)) := by
  by_contra h
  push Not at h
  obtain ⟨⟨z₀, hxz₀, hz₀y⟩, hnocrit⟩ := h
  let G' : SimpleGraph V := G.deleteEdges {s(x, y)}
  have hge2 : 2 ≤ G'.ediam := by
    rw [← ediam_eq_two hG]
    exact SimpleGraph.ediam_anti (SimpleGraph.deleteEdges_le _)
  have hle2 : G'.ediam ≤ 2 := by
    refine SimpleGraph.ediam_le_of_edist_le fun u v => ?_
    by_cases huv : u = v
    · subst huv; simp
    by_cases hadj' : G'.Adj u v
    · rw [SimpleGraph.edist_eq_one_iff_adj.mpr hadj']
      norm_cast
    have hstep : ∃ w, G'.Adj u w ∧ G'.Adj w v := by
      by_cases hadj : G.Adj u v
      · have heq : s(u, v) = s(x, y) := by
          by_contra hne
          exact hadj' (SimpleGraph.deleteEdges_adj.mpr ⟨hadj, fun hm => hne (Set.mem_singleton_iff.mp hm)⟩)
        have hcz : G.Adj u z₀ ∧ G.Adj z₀ v := by
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨hxz₀, hz₀y⟩
          · exact ⟨hz₀y.symm, hxz₀.symm⟩
        refine ⟨z₀, SimpleGraph.deleteEdges_adj.mpr ⟨hcz.1, ?_⟩,
          SimpleGraph.deleteEdges_adj.mpr ⟨hcz.2, ?_⟩⟩
        · intro hs
          have hs' : s(u, z₀) = s(u, v) := (Set.mem_singleton_iff.mp hs).trans heq.symm
          rw [Sym2.eq_iff] at hs'
          rcases hs' with ⟨_, hzv⟩ | ⟨huv', _⟩
          · exact hcz.2.ne hzv
          · exact huv huv'
        · intro hs
          have hs' : s(z₀, v) = s(u, v) := (Set.mem_singleton_iff.mp hs).trans heq.symm
          rw [Sym2.eq_iff] at hs'
          rcases hs' with ⟨hzu, _⟩ | ⟨_, hvu⟩
          · exact hcz.1.ne hzu.symm
          · exact huv hvu.symm
      · obtain ⟨w₁, huw₁, hw₁v⟩ := nonedge_has_common_neighbor hG huv hadj
        by_cases hhit : s(x, y) = s(u, w₁) ∨ s(x, y) = s(w₁, v)
        · have hex2 : ∃ w₂, w₂ ≠ w₁ ∧ G.Adj u w₂ ∧ G.Adj w₂ v := by
            by_contra hno2
            push Not at hno2
            have huniq : ∀ z, (G.Adj u z ∧ G.Adj z v) ↔ z = w₁ := by
              intro z
              constructor
              · intro ⟨huz, hzv⟩
                by_contra hzne
                exact hno2 z hzne huz hzv
              · rintro rfl; exact ⟨huw₁, hw₁v⟩
            have hcontra := hnocrit u v w₁ huv hadj huniq
            rcases hhit with hh | hh
            · exact hcontra.1 hh
            · exact hcontra.2 hh
          obtain ⟨w₂, hw₂ne, huw₂, hw₂v⟩ := hex2
          refine ⟨w₂, SimpleGraph.deleteEdges_adj.mpr ⟨huw₂, ?_⟩,
            SimpleGraph.deleteEdges_adj.mpr ⟨hw₂v, ?_⟩⟩
          · intro hs
            have hs' : s(u, w₂) = s(x, y) := Set.mem_singleton_iff.mp hs
            rcases hhit with hh | hh
            · rw [hh, Sym2.eq_iff] at hs'
              rcases hs' with ⟨_, h⟩ | ⟨h, _⟩
              · exact hw₂ne h
              · exact huw₁.ne h
            · rw [hh, Sym2.eq_iff] at hs'
              rcases hs' with ⟨h, _⟩ | ⟨h, _⟩
              · exact huw₁.ne h
              · exact huv h
          · intro hs
            have hs' : s(w₂, v) = s(x, y) := Set.mem_singleton_iff.mp hs
            rcases hhit with hh | hh
            · rw [hh, Sym2.eq_iff] at hs'
              rcases hs' with ⟨h, _⟩ | ⟨h, _⟩
              · exact huw₂.ne h.symm
              · exact hw₂ne h
            · rw [hh, Sym2.eq_iff] at hs'
              rcases hs' with ⟨h, _⟩ | ⟨_, h⟩
              · exact hw₂ne h
              · exact hw₁v.ne h.symm
        · push Not at hhit
          refine ⟨w₁,
            SimpleGraph.deleteEdges_adj.mpr ⟨huw₁, fun hs => hhit.1 (Set.mem_singleton_iff.mp hs).symm⟩,
            SimpleGraph.deleteEdges_adj.mpr ⟨hw₁v, fun hs => hhit.2 (Set.mem_singleton_iff.mp hs).symm⟩⟩
    obtain ⟨w, huw, hwv⟩ := hstep
    let hp : G'.Walk u v := Walk.cons huw (Walk.cons hwv Walk.nil)
    have hlen : (hp.length : ℕ∞) = 2 := rfl
    exact hlen ▸ SimpleGraph.edist_le hp
  have hediam' : G'.ediam = 2 := le_antisymm hle2 hge2
  have hdiam' : G'.diam = 2 := by simp [SimpleGraph.diam, hediam']
  exact hG.2 s(x, y) (G.mem_edgeSet.mpr hxy) hdiam'

/- Section 2: Maximal matching and partner involution -/

private def IsMatching {V : Type*} (E M : Finset (Sym2 V)) : Prop :=
  M ⊆ E ∧ ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → ∀ v : V, v ∈ e₁ → v ∉ e₂

private def Matched {V : Type*} (M : Finset (Sym2 V)) (x : V) : Prop :=
  ∃ y, s(x, y) ∈ M

private noncomputable def partner {V : Type*} (M : Finset (Sym2 V)) (x : V) : V :=
  if h : Matched M x then Classical.choose h else x

private lemma partner_mem {V : Type*} {M : Finset (Sym2 V)} {x : V} (hx : Matched M x) :
    s(x, partner M x) ∈ M := by
  simp only [partner, dif_pos hx]
  exact Classical.choose_spec hx

private lemma partner_adj {V : Type*} {G : SimpleGraph V} {E M : Finset (Sym2 V)}
    (hE : ∀ e, e ∈ E ↔ e ∈ G.edgeSet) (hM : IsMatching E M) {x : V} (hx : Matched M x) :
    G.Adj x (partner M x) :=
  G.mem_edgeSet.mp ((hE _).mp (hM.1 (partner_mem hx)))

private lemma partner_ne {V : Type*} {G : SimpleGraph V} {E M : Finset (Sym2 V)}
    (hE : ∀ e, e ∈ E ↔ e ∈ G.edgeSet) (hM : IsMatching E M) {x : V} (hx : Matched M x) :
    partner M x ≠ x :=
  (partner_adj hE hM hx).ne.symm

private lemma partner_unique {V : Type*} {G : SimpleGraph V} {E M : Finset (Sym2 V)}
    (hE : ∀ e, e ∈ E ↔ e ∈ G.edgeSet) (hM : IsMatching E M) {x y : V} (hxy : s(x, y) ∈ M) :
    partner M x = y := by
  have hx : Matched M x := ⟨y, hxy⟩
  have hpm := partner_mem hx
  have heq : s(x, partner M x) = s(x, y) := by
    by_contra hne
    exact hM.2 _ hpm _ hxy hne x (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨_, h⟩ | ⟨_, h⟩
  · exact h
  · exact absurd h (partner_ne hE hM hx)

private lemma partner_matched {V : Type*} {M : Finset (Sym2 V)} {x : V} (hx : Matched M x) :
    Matched M (partner M x) :=
  ⟨x, Sym2.eq_swap ▸ partner_mem hx⟩

private lemma partner_partner {V : Type*} {G : SimpleGraph V} {E M : Finset (Sym2 V)}
    (hE : ∀ e, e ∈ E ↔ e ∈ G.edgeSet) (hM : IsMatching E M) {x : V} (hx : Matched M x) :
    partner M (partner M x) = x :=
  partner_unique hE hM (Sym2.eq_swap ▸ partner_mem hx)

private lemma exists_maximal_matching {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (E : Finset (Sym2 V)) (hE : ∀ e, e ∈ E ↔ e ∈ G.edgeSet) :
    ∃ M : Finset (Sym2 V), IsMatching E M ∧
      ∀ x y : V, G.Adj x y → Matched M x ∨ Matched M y := by
  let matchings : Finset (Finset (Sym2 V)) :=
    E.powerset.filter (fun M => ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → ∀ v : V, v ∈ e₁ → v ∉ e₂)
  have hemp : (∅ : Finset (Sym2 V)) ∈ matchings := by simp [matchings]
  obtain ⟨M, hMmem, hMmax⟩ := Finset.exists_max_image matchings Finset.card ⟨∅, hemp⟩
  rw [Finset.mem_filter, Finset.mem_powerset] at hMmem
  refine ⟨M, ⟨hMmem.1, hMmem.2⟩, fun x y hxy => ?_⟩
  by_contra hnone
  push Not at hnone
  have hxyE : s(x, y) ∈ E := (hE _).mpr (G.mem_edgeSet.mpr hxy)
  have hnotM : s(x, y) ∉ M := fun hm => hnone.1 ⟨y, hm⟩
  have hins_mem : insert s(x, y) M ∈ matchings := by
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨Finset.insert_subset_iff.mpr ⟨hxyE, hMmem.1⟩, ?_⟩
    intro e₁ he₁ e₂ he₂ hne v hv₁ hv₂
    rw [Finset.mem_insert] at he₁ he₂
    rcases he₁ with rfl | he₁' <;> rcases he₂ with rfl | he₂'
    · exact hne rfl
    · rw [Sym2.mem_iff] at hv₁
      obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hv₂
      rcases hv₁ with rfl | rfl
      · exact hnone.1 ⟨w, he₂'⟩
      · exact hnone.2 ⟨w, he₂'⟩
    · rw [Sym2.mem_iff] at hv₂
      obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hv₁
      rcases hv₂ with rfl | rfl
      · exact hnone.1 ⟨w, he₁'⟩
      · exact hnone.2 ⟨w, he₁'⟩
    · exact hMmem.2 e₁ he₁' e₂ he₂' hne v hv₁ hv₂
  have hle := hMmax (insert s(x, y) M) hins_mem
  rw [Finset.card_insert_of_notMem hnotM] at hle
  omega

private lemma two_mul_card_matching_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {E M : Finset (Sym2 V)}
    (hE : ∀ e, e ∈ E ↔ e ∈ G.edgeSet) (hM : IsMatching E M) :
    2 * M.card ≤ Fintype.card V := by
  let ev : Sym2 V → Finset V := fun e => Finset.univ.filter (fun v => v ∈ e)
  have hdisj : (M : Set (Sym2 V)).PairwiseDisjoint ev := by
    intro e₁ he₁ e₂ he₂ hne
    change Disjoint (ev e₁) (ev e₂)
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    rw [Finset.mem_filter] at hv₁ hv₂
    exact hM.2 e₁ he₁ e₂ he₂ hne v hv₁.2 hv₂.2
  have hcard_ev : ∀ e ∈ M, (ev e).card = 2 := by
    intro e he
    obtain ⟨a, b, rfl⟩ := sym2_exists_mk e
    have hab : G.Adj a b := G.mem_edgeSet.mp ((hE _).mp (hM.1 he))
    have heq : ev s(a, b) = {a, b} := by
      ext v
      simp [ev, Sym2.mem_iff]
    rw [heq, Finset.card_pair hab.ne]
  have h1 : (M.biUnion ev).card = 2 * M.card := by
    rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hcard_ev, Finset.sum_const, smul_eq_mul]
    ring
  have h2 : (M.biUnion ev).card ≤ (Finset.univ : Finset V).card :=
    Finset.card_le_card (Finset.subset_univ _)
  rw [h1, Finset.card_univ] at h2
  exact h2

/- Section 3: Connected finite-graph edge-count lower bound and cycle-edge corollary -/

private lemma walk_crosses_finset {α : Type*} {H : SimpleGraph α} {S : Finset α}
    {u v : α} (p : H.Walk u v) (hu : u ∈ S) (hv : v ∉ S) :
    ∃ a b, a ∈ S ∧ b ∉ S ∧ H.Adj a b := by
  induction p with
  | nil => exact absurd hu hv
  | @cons x y z hxy q ih =>
    by_cases hy : y ∈ S
    · exact ih hy hv
    · exact ⟨x, y, hu, hy, hxy⟩

private lemma card_edges_ge_of_connected {α : Type*} [Fintype α] [DecidableEq α]
    (H : SimpleGraph α) (C : Finset α) (hCne : C.Nonempty)
    (hclosed : ∀ x ∈ C, ∀ y, H.Adj x y → y ∈ C)
    (hconn : ∀ x ∈ C, ∀ y ∈ C, H.Reachable x y) :
    C.card - 1 ≤ (Finset.univ.filter (fun e : Sym2 α => e ∈ H.edgeSet ∧ ∀ v ∈ e, v ∈ C)).card := by
  let EC : Finset (Sym2 α) :=
    Finset.univ.filter (fun e : Sym2 α => e ∈ H.edgeSet ∧ ∀ v ∈ e, v ∈ C)
  have hstep : ∀ k : ℕ, ∀ S : Finset α, S ⊆ C → S.Nonempty → C.card - S.card = k →
      k ≤ (EC.filter (fun e => ∃ v ∈ e, v ∉ S)).card := by
    intro k
    induction k with
    | zero => intro _ _ _ _; exact Nat.zero_le _
    | succ k ih =>
      intro S hSC hSne hdiff
      have hlt : S.card < C.card := by omega
      have hne : S ≠ C := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
      have hex : ∃ y ∈ C, y ∉ S := by
        by_contra hall
        push Not at hall
        exact hne (Finset.Subset.antisymm hSC hall)
      obtain ⟨y, hyC, hyS⟩ := hex
      obtain ⟨x₀, hx₀S⟩ := hSne
      obtain ⟨p⟩ := hconn x₀ (hSC hx₀S) y hyC
      obtain ⟨a, b, haS, hbS, hab⟩ := walk_crosses_finset p hx₀S hyS
      have haC : a ∈ C := hSC haS
      have hbC : b ∈ C := hclosed a haC b hab
      let S' : Finset α := insert b S
      have hS'C : S' ⊆ C := Finset.insert_subset_iff.mpr ⟨hbC, hSC⟩
      have hS'ne : S'.Nonempty := ⟨b, Finset.mem_insert_self b S⟩
      have hS'card : S'.card = S.card + 1 := Finset.card_insert_of_notMem hbS
      have hdiff' : C.card - S'.card = k := by omega
      have hih := ih S' hS'C hS'ne hdiff'
      let EoutS := EC.filter (fun e => ∃ v ∈ e, v ∉ S)
      let EoutS' := EC.filter (fun e => ∃ v ∈ e, v ∉ S')
      have hsub : insert s(a, b) EoutS' ⊆ EoutS := by
        intro e he
        rw [Finset.mem_insert] at he
        rcases he with rfl | he'
        · rw [Finset.mem_filter]
          refine ⟨?_, b, Sym2.mem_mk_right a b, hbS⟩
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, H.mem_edgeSet.mpr hab, fun v hv => ?_⟩
          rw [Sym2.mem_iff] at hv
          rcases hv with rfl | rfl <;> assumption
        · rw [Finset.mem_filter] at he' ⊢
          obtain ⟨heEC, v, hve, hvS'⟩ := he'
          exact ⟨heEC, v, hve, fun hvS => hvS' (Finset.mem_insert_of_mem hvS)⟩
      have hnotmem : s(a, b) ∉ EoutS' := by
        intro hm
        rw [Finset.mem_filter] at hm
        obtain ⟨_, v, hve, hvS'⟩ := hm
        rw [Sym2.mem_iff] at hve
        rcases hve with rfl | rfl
        · exact hvS' (Finset.mem_insert_of_mem haS)
        · exact hvS' (Finset.mem_insert_self v S)
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hnotmem] at hcard
      dsimp only [EoutS, EoutS'] at hcard
      omega
  obtain ⟨x₀, hx₀C⟩ := hCne
  have h1 := hstep (C.card - 1) {x₀} (Finset.singleton_subset_iff.mpr hx₀C)
    (Finset.singleton_nonempty x₀) (by simp)
  exact h1.trans (Finset.card_le_card (Finset.filter_subset _ _))

private lemma no_cycle_edge_of_card_eq {α : Type*} [Fintype α] [DecidableEq α]
    (H : SimpleGraph α) (C : Finset α)
    (hclosed : ∀ x ∈ C, ∀ y, H.Adj x y → y ∈ C)
    (hconn : ∀ x ∈ C, ∀ y ∈ C, H.Reachable x y)
    (hcard : (Finset.univ.filter (fun e : Sym2 α => e ∈ H.edgeSet ∧ ∀ v ∈ e, v ∈ C)).card =
      C.card - 1)
    {a b : α} (haC : a ∈ C) (hbC : b ∈ C) (hab : H.Adj a b)
    (hreach' : (H.deleteEdges {s(a, b)}).Reachable a b) : False := by
  let H' : SimpleGraph α := H.deleteEdges {s(a, b)}
  have hclosed' : ∀ x ∈ C, ∀ y, H'.Adj x y → y ∈ C := fun x hx y hxy =>
    hclosed x hx y (SimpleGraph.deleteEdges_le _ hxy)
  have hconn' : ∀ x ∈ C, ∀ y ∈ C, H'.Reachable x y := by
    intro x hx y hy
    obtain ⟨p⟩ := hconn x hx y hy
    have hwalk : ∀ {u w : α}, H.Walk u w → u ∈ C → w ∈ C → H'.Reachable u w := by
      intro u w q
      induction q with
      | nil => intro _ _; exact SimpleGraph.Reachable.rfl
      | @cons u v w huv q ih =>
        intro huC hwC
        have hvC : v ∈ C := hclosed u huC v huv
        by_cases heq : s(u, v) = s(a, b)
        · have hreach_uv : H'.Reachable u v := by
            rw [Sym2.eq_iff] at heq
            rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hreach'
            · exact hreach'.symm
          exact hreach_uv.trans (ih hvC hwC)
        · have huv' : H'.Adj u v :=
            SimpleGraph.deleteEdges_adj.mpr ⟨huv, fun hm => heq (Set.mem_singleton_iff.mp hm)⟩
          exact huv'.reachable.trans (ih hvC hwC)
    exact hwalk p hx hy
  have hge := card_edges_ge_of_connected H' C ⟨a, haC⟩ hclosed' hconn'
  let EC := Finset.univ.filter (fun e : Sym2 α => e ∈ H.edgeSet ∧ ∀ v ∈ e, v ∈ C)
  let EC' := Finset.univ.filter (fun e : Sym2 α => e ∈ H'.edgeSet ∧ ∀ v ∈ e, v ∈ C)
  have hab_mem : s(a, b) ∈ EC := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, H.mem_edgeSet.mpr hab, fun v hv => ?_⟩
    rw [Sym2.mem_iff] at hv
    rcases hv with rfl | rfl <;> assumption
  have hsub : EC' ⊆ EC.erase s(a, b) := by
    intro e he
    rw [Finset.mem_filter] at he
    rw [Finset.mem_erase, Finset.mem_filter]
    have hdel : e ∈ H.edgeSet ∧ e ≠ s(a, b) := by
      simpa [H', SimpleGraph.edgeSet_deleteEdges, Set.mem_singleton_iff] using he.2.1
    exact ⟨hdel.2, Finset.mem_univ _, hdel.1, he.2.2⟩
  have hlt : EC'.card < EC.card :=
    lt_of_le_of_lt (Finset.card_le_card hsub) (Finset.card_erase_lt_of_mem hab_mem)
  have hge' : C.card - 1 ≤ EC'.card := by convert hge
  have hcard' : EC.card = C.card - 1 := by convert hcard
  omega

/- Section 4: Critical non-edges, auxiliary bipartite graph, and switch exits -/

private def IsCommonNeighbor {V : Type*} (G : SimpleGraph V) (f : Sym2 V) (w : V) : Prop :=
  ∃ u v, f = s(u, v) ∧ G.Adj u w ∧ G.Adj w v

private lemma isCommonNeighbor_mk_iff {V : Type*} {G : SimpleGraph V} {u v w : V} :
    IsCommonNeighbor G s(u, v) w ↔ G.Adj u w ∧ G.Adj w v := by
  constructor
  · rintro ⟨a, b, h, ha, hb⟩
    rw [Sym2.eq_iff] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨ha, hb⟩
    · exact ⟨hb.symm, ha.symm⟩
  · intro h
    exact ⟨u, v, rfl, h.1, h.2⟩

private def IsCritEdge {V : Type*} (G : SimpleGraph V) (e f : Sym2 V) : Prop :=
  ∃ u v w : V, f = s(u, v) ∧ f ∈ Gᶜ.edgeSet ∧
    (∀ z, IsCommonNeighbor G f z ↔ z = w) ∧
    (e = s(u, w) ∨ e = s(w, v))

private lemma isCritEdge_iff_of_unique {V : Type*} {G : SimpleGraph V}
    {u v w : V} {e : Sym2 V}
    (hF : s(u, v) ∈ Gᶜ.edgeSet)
    (huniq : ∀ z, IsCommonNeighbor G s(u, v) z ↔ z = w) :
    IsCritEdge G e s(u, v) ↔ e = s(u, w) ∨ e = s(w, v) := by
  constructor
  · rintro ⟨a, b, w', hab, _, huniq', he⟩
    have hww' : w' = w := (huniq w').mp ((huniq' w').mpr rfl)
    subst hww'
    rw [Sym2.eq_iff] at hab
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact he
    · rcases he with rfl | rfl
      · exact Or.inr Sym2.eq_swap
      · exact Or.inl Sym2.eq_swap
  · intro he
    exact ⟨u, v, w, rfl, hF, huniq, he⟩

private def critGraph {V : Type*} (G : SimpleGraph V)
    (E' F_c : Finset (Sym2 V))
    (hdisj : Disjoint E' F_c) : SimpleGraph (Sym2 V) where
  Adj p q := (p ∈ E' ∧ q ∈ F_c ∧ IsCritEdge G p q) ∨
             (q ∈ E' ∧ p ∈ F_c ∧ IsCritEdge G q p)
  symm := { symm := fun _ _ h => h.symm }
  loopless := ⟨fun p h => by
    rcases h with ⟨hpE, hpF, _⟩ | ⟨hpE, hpF, _⟩ <;>
    exact Finset.disjoint_left.mp hdisj hpE hpF⟩

private def IsSwitch {V : Type*} (M : Finset (Sym2 V)) (p g : Sym2 V) : Prop :=
  ∃ x y : V, p = s(x, y) ∧ Matched M x ∧ g = s(partner M x, y)

private noncomputable def swWeight {V : Type*} (M : Finset (Sym2 V)) (g : Sym2 V) : ℕ :=
  if ∀ v ∈ g, Matched M v then 1 else 2

private lemma swWeight_mk {V : Type*} (M : Finset (Sym2 V)) (a b : V) :
    swWeight M s(a, b) = if Matched M a ∧ Matched M b then 1 else 2 := by
  simp only [swWeight, Sym2.mem_iff, forall_eq_or_imp, forall_eq]

private lemma swWeight_pos {V : Type*} (M : Finset (Sym2 V)) (g : Sym2 V) :
    1 ≤ swWeight M g := by
  unfold swWeight
  split_ifs <;> omega

/- Section 5: Core proof of |E \ M| ≤ |F| and the Murty–Simon bound -/

private theorem murty_simon_aux {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : IsDiameter2Critical G)
    (E : Finset (Sym2 V)) (hE : ∀ e, e ∈ E ↔ e ∈ G.edgeSet) :
    E.card ≤ (Fintype.card V) ^ 2 / 4 := by
  let F : Finset (Sym2 V) := Finset.univ.filter (fun f => f ∈ Gᶜ.edgeSet)
  have hF_iff : ∀ f, f ∈ F ↔ f ∈ Gᶜ.edgeSet := fun f => by simp [F]
  have hdisj_EF : Disjoint E F := by
    rw [Finset.disjoint_left]
    intro e heE heF
    obtain ⟨a, b, rfl⟩ := sym2_exists_mk e
    have h1 : G.Adj a b := G.mem_edgeSet.mp ((hE _).mp heE)
    have h2 : a ≠ b ∧ ¬ G.Adj a b := by
      simpa [SimpleGraph.mem_edgeSet, SimpleGraph.compl_adj] using (hF_iff _).mp heF
    exact h2.2 h1
  have hEF_card : E.card + F.card = (Fintype.card V).choose 2 := by
    have hunion : E ∪ F = Finset.univ.filter (fun e : Sym2 V => ¬ e.IsDiag) := by
      ext e
      obtain ⟨a, b, rfl⟩ := sym2_exists_mk e
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        hE, hF_iff, SimpleGraph.mem_edgeSet, SimpleGraph.compl_adj, Sym2.mk_isDiag_iff]
      by_cases hadj : G.Adj a b
      · simp [hadj, hadj.ne]
      · simp [hadj]
    rw [← Finset.card_union_of_disjoint hdisj_EF, hunion, ← Fintype.card_subtype]
    convert Sym2.card_subtype_not_diag
  obtain ⟨M, hM, hMmax⟩ := exists_maximal_matching G E hE
  let E' : Finset (Sym2 V) := E \ M
  let F_c : Finset (Sym2 V) := F.filter (fun f => ∃! w : V, IsCommonNeighbor G f w)
  let F_nc : Finset (Sym2 V) := F \ F_c
  have hE_split : E'.card + M.card = E.card := by
    rw [← Finset.card_union_of_disjoint Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hM.1]
  have hF_split : F_nc.card + F_c.card = F.card := by
    rw [← Finset.card_union_of_disjoint Finset.sdiff_disjoint,
      Finset.sdiff_union_of_subset (Finset.filter_subset _ _)]
  have hdisj_EFc : Disjoint E' F_c :=
    hdisj_EF.mono Finset.sdiff_subset (Finset.filter_subset _ _)
  let I : SimpleGraph (Sym2 V) := critGraph G E' F_c hdisj_EFc
  have hI_adj_iff : ∀ e ∈ E', ∀ f ∈ F_c, I.Adj e f ↔ IsCritEdge G e f := by
    intro e he f hf
    constructor
    · rintro (⟨_, _, h⟩ | ⟨hfE, _, _⟩)
      · exact h
      · exact absurd hfE (Finset.disjoint_right.mp hdisj_EFc hf)
    · intro h
      exact Or.inl ⟨he, hf, h⟩
  let Comps : Finset I.ConnectedComponent := (E' ∪ F_c).image I.connectedComponentMk
  let A_K : I.ConnectedComponent → Finset (Sym2 V) :=
    fun K => E'.filter (fun p => I.connectedComponentMk p = K)
  let B_K : I.ConnectedComponent → Finset (Sym2 V) :=
    fun K => F_c.filter (fun p => I.connectedComponentMk p = K)
  let C_K : I.ConnectedComponent → Finset (Sym2 V) :=
    fun K => (E' ∪ F_c).filter (fun p => I.connectedComponentMk p = K)
  let S_all : Finset (Sym2 V × Sym2 V) :=
    ((E' ∪ F_c) ×ˢ F_nc).filter (fun q => IsSwitch M q.1 q.2)
  let S_K : I.ConnectedComponent → Finset (Sym2 V × Sym2 V) :=
    fun K => S_all.filter (fun q => I.connectedComponentMk q.1 = K)
  have hS_K_mem : ∀ K p g, (p, g) ∈ S_K K ↔ p ∈ C_K K ∧ g ∈ F_nc ∧ IsSwitch M p g := by
    intro K p g
    simp only [S_K, S_all, C_K, Finset.mem_filter, Finset.mem_product]
    tauto
  have hCK_union : ∀ K, C_K K = A_K K ∪ B_K K := by
    intro K; ext p
    simp only [C_K, A_K, B_K, Finset.mem_union, Finset.mem_filter]
    tauto
  have hAB_disj : ∀ K, Disjoint (A_K K) (B_K K) := fun K =>
    hdisj_EFc.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hCK_card : ∀ K, (C_K K).card = (A_K K).card + (B_K K).card := fun K => by
    rw [hCK_union K, Finset.card_union_of_disjoint (hAB_disj K)]
  have hCK_closed : ∀ K, ∀ p ∈ C_K K, ∀ q, I.Adj p q → q ∈ C_K K := by
    intro K p hp q hpq
    rw [Finset.mem_filter] at hp ⊢
    refine ⟨?_, ?_⟩
    · rcases hpq with ⟨_, hqF, _⟩ | ⟨hqE, _, _⟩
      · exact Finset.mem_union_right _ hqF
      · exact Finset.mem_union_left _ hqE
    · rw [← hp.2]
      exact (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hpq).symm
  have hCK_conn : ∀ K, ∀ p ∈ C_K K, ∀ q ∈ C_K K, I.Reachable p q := by
    intro K p hp q hq
    exact SimpleGraph.ConnectedComponent.exact
      ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm)
  have hEC_eq_sum : ∀ K,
      (Finset.univ.filter (fun ε : Sym2 (Sym2 V) => ε ∈ I.edgeSet ∧ ∀ v ∈ ε, v ∈ C_K K)).card =
      ∑ f ∈ B_K K, ((A_K K).filter (fun e => I.Adj e f)).card := by
    intro K
    let EC := Finset.univ.filter (fun ε : Sym2 (Sym2 V) => ε ∈ I.edgeSet ∧ ∀ v ∈ ε, v ∈ C_K K)
    let Pairs := (A_K K ×ˢ B_K K).filter (fun ef => I.Adj ef.1 ef.2)
    have himg : EC = Pairs.image (fun ef => s(ef.1, ef.2)) := by
      ext ε
      obtain ⟨p, q, rfl⟩ := sym2_exists_mk ε
      simp only [EC, Pairs, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_image, Finset.mem_product, Prod.exists, SimpleGraph.mem_edgeSet]
      constructor
      · intro ⟨hpq, hverts⟩
        have hpC : p ∈ C_K K := hverts p (Sym2.mem_mk_left _ _)
        have hqC : q ∈ C_K K := hverts q (Sym2.mem_mk_right _ _)
        rcases hpq with ⟨hpE, hqF, hcrit⟩ | ⟨hqE, hpF, hcrit⟩
        · exact ⟨p, q, ⟨⟨Finset.mem_filter.mpr ⟨hpE, (Finset.mem_filter.mp hpC).2⟩,
            Finset.mem_filter.mpr ⟨hqF, (Finset.mem_filter.mp hqC).2⟩⟩,
            Or.inl ⟨hpE, hqF, hcrit⟩⟩, rfl⟩
        · exact ⟨q, p, ⟨⟨Finset.mem_filter.mpr ⟨hqE, (Finset.mem_filter.mp hqC).2⟩,
            Finset.mem_filter.mpr ⟨hpF, (Finset.mem_filter.mp hpC).2⟩⟩,
            Or.inl ⟨hqE, hpF, hcrit⟩⟩, Sym2.eq_swap⟩
      · rintro ⟨e, f, ⟨⟨heA, hfB⟩, hef⟩, hseq⟩
        have heC : e ∈ C_K K := hCK_union K ▸ Finset.mem_union_left _ heA
        have hfC : f ∈ C_K K := hCK_union K ▸ Finset.mem_union_right _ hfB
        rw [Sym2.eq_iff] at hseq
        rcases hseq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · refine ⟨hef, fun v hv => ?_⟩
          rw [Sym2.mem_iff] at hv; rcases hv with rfl | rfl <;> assumption
        · refine ⟨hef.symm, fun v hv => ?_⟩
          rw [Sym2.mem_iff] at hv; rcases hv with rfl | rfl <;> assumption
    have hinj : Set.InjOn (fun ef : Sym2 V × Sym2 V => s(ef.1, ef.2)) (Pairs : Set _) := by
      rintro ⟨e₁, f₁⟩ h₁ ⟨e₂, f₂⟩ h₂ hseq
      simp only [Finset.mem_coe, Pairs, Finset.mem_filter, Finset.mem_product] at h₁ h₂
      rw [Sym2.eq_iff] at hseq
      rcases hseq with ⟨rfl, rfl⟩ | ⟨h12, _⟩
      · rfl
      · exfalso
        have he₁E : e₁ ∈ E' := (Finset.mem_filter.mp h₁.1.1).1
        have hf₂F : f₂ ∈ F_c := (Finset.mem_filter.mp h₂.1.2).1
        dsimp only at h12
        rw [h12] at he₁E
        exact Finset.disjoint_left.mp hdisj_EFc he₁E hf₂F
    change EC.card = _
    rw [himg, Finset.card_image_of_injOn hinj]
    simp only [Pairs, Finset.card_filter, Finset.sum_product]
    rw [Finset.sum_comm]
  have hdeg_le_two : ∀ K, ∀ f ∈ B_K K, ((A_K K).filter (fun e => I.Adj e f)).card ≤ 2 := by
    intro K f hf
    have hfFc : f ∈ F_c := (Finset.mem_filter.mp hf).1
    obtain ⟨hfF, w, hw, hwuniq⟩ := Finset.mem_filter.mp hfFc
    obtain ⟨u, v, rfl⟩ := sym2_exists_mk f
    have huniq : ∀ z, IsCommonNeighbor G s(u, v) z ↔ z = w := fun z =>
      ⟨fun hz => hwuniq z hz, fun h => h ▸ hw⟩
    have hsub : (A_K K).filter (fun e => I.Adj e s(u, v)) ⊆ {s(u, w), s(w, v)} := by
      intro e he
      rw [Finset.mem_filter] at he
      have heE' : e ∈ E' := (Finset.mem_filter.mp he.1).1
      have hcrit : IsCritEdge G e s(u, v) := (hI_adj_iff e heE' _ hfFc).mp he.2
      rw [isCritEdge_iff_of_unique ((hF_iff _).mp hfF) huniq] at hcrit
      rcases hcrit with rfl | rfl <;> simp
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  have hA_le_B_add_one : ∀ K ∈ Comps, (A_K K).card ≤ (B_K K).card + 1 := by
    intro K hK
    obtain ⟨p₀, hp₀, rfl⟩ := Finset.mem_image.mp hK
    have hCne : (C_K (I.connectedComponentMk p₀)).Nonempty :=
      ⟨p₀, Finset.mem_filter.mpr ⟨hp₀, rfl⟩⟩
    have hge := card_edges_ge_of_connected I (C_K (I.connectedComponentMk p₀))
      hCne (hCK_closed _) (hCK_conn _)
    rw [hEC_eq_sum, hCK_card] at hge
    have hle : ∑ f ∈ B_K (I.connectedComponentMk p₀),
        ((A_K (I.connectedComponentMk p₀)).filter (fun e => I.Adj e f)).card ≤
        2 * (B_K (I.connectedComponentMk p₀)).card := by
      calc ∑ f ∈ B_K (I.connectedComponentMk p₀),
            ((A_K (I.connectedComponentMk p₀)).filter (fun e => I.Adj e f)).card
          ≤ ∑ _f ∈ B_K (I.connectedComponentMk p₀), 2 := Finset.sum_le_sum (hdeg_le_two _)
        _ = 2 * (B_K (I.connectedComponentMk p₀)).card := by
            rw [Finset.sum_const, smul_eq_mul]; ring
    omega
  /- Excess components and weighted charging -/
  let Excess : Finset I.ConnectedComponent :=
    Comps.filter (fun K => (A_K K).card = (B_K K).card + 1)
  have hExcess_weight : ∀ K ∈ Excess, 2 ≤ ∑ q ∈ S_K K, swWeight M q.2 := by
    intro K hK
    have hK_comp : K ∈ Comps := (Finset.mem_filter.mp hK).1
    have hK_ex : (A_K K).card = (B_K K).card + 1 := (Finset.mem_filter.mp hK).2
    have hEC_eq : (Finset.univ.filter (fun ε : Sym2 (Sym2 V) =>
        ε ∈ I.edgeSet ∧ ∀ v ∈ ε, v ∈ C_K K)).card = (C_K K).card - 1 := by
      obtain ⟨p₀, hp₀, hKeq⟩ := Finset.mem_image.mp hK_comp
      have hCne : (C_K K).Nonempty := ⟨p₀, Finset.mem_filter.mpr ⟨hp₀, hKeq⟩⟩
      have hge := card_edges_ge_of_connected I (C_K K) hCne (hCK_closed K) (hCK_conn K)
      have hle : ∑ f ∈ B_K K, ((A_K K).filter (fun e => I.Adj e f)).card ≤ 2 * (B_K K).card := by
        calc ∑ f ∈ B_K K, ((A_K K).filter (fun e => I.Adj e f)).card
            ≤ ∑ _f ∈ B_K K, 2 := Finset.sum_le_sum (hdeg_le_two K)
          _ = 2 * (B_K K).card := by rw [Finset.sum_const, smul_eq_mul]; ring
      have hsum := hEC_eq_sum K
      have hCcard := hCK_card K
      omega
    have hexcess_both_edges : ∀ u v w : V, s(u, v) ∈ B_K K →
        (∀ z, IsCommonNeighbor G s(u, v) z ↔ z = w) →
        s(u, w) ∈ A_K K ∧ s(w, v) ∈ A_K K := by
      intro u v w hfB huniq
      have hfFc : s(u, v) ∈ F_c := (Finset.mem_filter.mp hfB).1
      have hfF : s(u, v) ∈ F := (Finset.mem_filter.mp hfFc).1
      have huv_compl : u ≠ v ∧ ¬ G.Adj u v := by
        simpa [SimpleGraph.mem_edgeSet, SimpleGraph.compl_adj] using (hF_iff _).mp hfF
      have hw_adj : G.Adj u w ∧ G.Adj w v :=
        isCommonNeighbor_mk_iff.mp ((huniq w).mpr rfl)
      have hdeg2 : ((A_K K).filter (fun e => I.Adj e s(u, v))).card = 2 := by
        have hsum_eq : ∑ f ∈ B_K K, ((A_K K).filter (fun e => I.Adj e f)).card =
            ∑ _f ∈ B_K K, 2 := by
          rw [← hEC_eq_sum K, hEC_eq, hCK_card K, Finset.sum_const, smul_eq_mul]
          omega
        have hsplit1 := Finset.add_sum_erase (B_K K)
          (fun f => ((A_K K).filter (fun e => I.Adj e f)).card) hfB
        have hsplit2 := Finset.add_sum_erase (B_K K) (fun _ => 2) hfB
        have hrest : ∑ f ∈ (B_K K).erase s(u, v),
            ((A_K K).filter (fun e => I.Adj e f)).card ≤
            ∑ _f ∈ (B_K K).erase s(u, v), 2 :=
          Finset.sum_le_sum fun f hf => hdeg_le_two K f (Finset.mem_of_mem_erase hf)
        have hle0 := hdeg_le_two K s(u, v) hfB
        omega
      have hsub : (A_K K).filter (fun e => I.Adj e s(u, v)) ⊆ {s(u, w), s(w, v)} := by
        intro e he
        rw [Finset.mem_filter] at he
        have hcrit := (hI_adj_iff e (Finset.mem_filter.mp he.1).1 _ hfFc).mp he.2
        rw [isCritEdge_iff_of_unique ((hF_iff _).mp hfF) huniq] at hcrit
        rcases hcrit with rfl | rfl <;> simp
      have hne_edges : s(u, w) ≠ s(w, v) := by
        intro heq
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hw_adj.1.ne h1
        · exact huv_compl.1 h1
      have heq_set : (A_K K).filter (fun e => I.Adj e s(u, v)) = {s(u, w), s(w, v)} :=
        Finset.eq_of_subset_of_card_le hsub (by rw [hdeg2, Finset.card_pair hne_edges])
      have h1 : s(u, w) ∈ (A_K K).filter (fun e => I.Adj e s(u, v)) := by rw [heq_set]; simp
      have h2 : s(w, v) ∈ (A_K K).filter (fun e => I.Adj e s(u, v)) := by rw [heq_set]; simp
      exact ⟨(Finset.mem_filter.mp h1).1, (Finset.mem_filter.mp h2).1⟩
    /- Assume for contradiction that total exit weight from K is < 2 -/
    by_contra hlt2
    push Not at hlt2
    have hno_w2 : ∀ q ∈ S_K K, ∀ v ∈ q.2, Matched M v := by
      intro q hq
      have hle : swWeight M q.2 ≤ ∑ r ∈ S_K K, swWeight M r.2 :=
        Finset.single_le_sum (f := fun r => swWeight M r.2) (fun _ _ => Nat.zero_le _) hq
      by_contra hnotall
      have hw2 : swWeight M q.2 = 2 := by simp [swWeight, hnotall]
      omega
    have hat_most_one : ∀ q₁ ∈ S_K K, ∀ q₂ ∈ S_K K, q₁ = q₂ := by
      intro q₁ hq₁ q₂ hq₂
      by_contra hne
      have hsplit := Finset.add_sum_erase (S_K K) (fun q => swWeight M q.2) hq₁
      have hq₂' : q₂ ∈ (S_K K).erase q₁ := Finset.mem_erase.mpr ⟨Ne.symm hne, hq₂⟩
      have hle₂ : swWeight M q₂.2 ≤ ∑ q ∈ (S_K K).erase q₁, swWeight M q.2 :=
        Finset.single_le_sum (f := fun q => swWeight M q.2) (fun _ _ => Nat.zero_le _) hq₂'
      have hw1 := swWeight_pos M q₁.2
      have hw2 := swWeight_pos M q₂.2
      omega
    /- Helper Fact A: edge switch -/
    have hFactA : ∀ x y : V, s(x, y) ∈ A_K K → Matched M x →
        G.Adj y (partner M x) ∨ (s(x, y), s(partner M x, y)) ∈ S_K K := by
      intro x y hxyA hxM
      by_cases hadj : G.Adj y (partner M x)
      · exact Or.inl hadj
      right
      have hxyE' : s(x, y) ∈ E' := (Finset.mem_filter.mp hxyA).1
      have hxyE : s(x, y) ∈ E := (Finset.mem_sdiff.mp hxyE').1
      have hxy_notM : s(x, y) ∉ M := (Finset.mem_sdiff.mp hxyE').2
      have hxy_adj : G.Adj x y := G.mem_edgeSet.mp ((hE _).mp hxyE)
      have hne_yz : partner M x ≠ y := fun h => hxy_notM (h ▸ partner_mem hxM)
      have hgF : s(partner M x, y) ∈ F := (hF_iff _).mpr <|
        Gᶜ.mem_edgeSet.mpr ⟨hne_yz, fun h => hadj h.symm⟩
      have hg_notFc : s(partner M x, y) ∉ F_c := by
        intro hgFc
        obtain ⟨_, w, hw, hwuniq⟩ := Finset.mem_filter.mp hgFc
        have hx_cn : IsCommonNeighbor G s(partner M x, y) x :=
          isCommonNeighbor_mk_iff.mpr ⟨(partner_adj hE hM hxM).symm, hxy_adj⟩
        have hwx : x = w := hwuniq x hx_cn
        have huniq : ∀ z, IsCommonNeighbor G s(partner M x, y) z ↔ z = x := by
          intro z
          exact ⟨fun hz => (hwuniq z hz).trans hwx.symm, fun h => h ▸ hx_cn⟩
        have hcrit : IsCritEdge G s(x, y) s(partner M x, y) :=
          (isCritEdge_iff_of_unique ((hF_iff _).mp hgF) huniq).mpr (Or.inr rfl)
        have hIadj : I.Adj s(x, y) s(partner M x, y) := (hI_adj_iff _ hxyE' _ hgFc).mpr hcrit
        have hgB : s(partner M x, y) ∈ B_K K := Finset.mem_filter.mpr
          ⟨hgFc, (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hIadj).symm.trans
            (Finset.mem_filter.mp hxyA).2⟩
        have hboth := hexcess_both_edges (partner M x) y x hgB huniq
        have hmemE' : s(partner M x, x) ∈ E' := (Finset.mem_filter.mp hboth.1).1
        exact (Finset.mem_sdiff.mp hmemE').2 (Sym2.eq_swap ▸ partner_mem hxM)
      rw [hS_K_mem]
      exact ⟨hCK_union K ▸ Finset.mem_union_left _ hxyA,
        Finset.mem_sdiff.mpr ⟨hgF, hg_notFc⟩, x, y, rfl, hxM, rfl⟩
    /- Helper Fact B: non-edge switch -/
    have hFactB : ∀ u v w : V, s(u, v) ∈ B_K K →
        (∀ z, IsCommonNeighbor G s(u, v) z ↔ z = w) →
        Matched M u → G.Adj w (partner M u) →
        (s(u, v), s(partner M u, v)) ∈ S_K K ∨
        (s(partner M u, v) ∈ B_K K ∧
          (∀ z, IsCommonNeighbor G s(partner M u, v) z ↔ z = w) ∧
          s(w, partner M u) ∈ A_K K) := by
      intro u v w hfB huniq huM hwu'
      have hboth := hexcess_both_edges u v w hfB huniq
      have hfFc : s(u, v) ∈ F_c := (Finset.mem_filter.mp hfB).1
      have hfF : s(u, v) ∈ F := (Finset.mem_filter.mp hfFc).1
      have huv_compl : u ≠ v ∧ ¬ G.Adj u v := by
        simpa [SimpleGraph.mem_edgeSet, SimpleGraph.compl_adj] using (hF_iff _).mp hfF
      have hw_adj : G.Adj u w ∧ G.Adj w v :=
        isCommonNeighbor_mk_iff.mp ((huniq w).mpr rfl)
      have huu' : G.Adj u (partner M u) := partner_adj hE hM huM
      have hu'_ne_v : partner M u ≠ v := fun h => huv_compl.2 (h ▸ huu')
      have hu'_nadj_v : ¬ G.Adj (partner M u) v := by
        intro hadj
        have hcn : IsCommonNeighbor G s(u, v) (partner M u) :=
          isCommonNeighbor_mk_iff.mpr ⟨huu', hadj⟩
        have heq : partner M u = w := (huniq _).mp hcn
        have hmemE' : s(u, w) ∈ E' := (Finset.mem_filter.mp hboth.1).1
        exact (Finset.mem_sdiff.mp hmemE').2 (heq ▸ partner_mem huM)
      have hgF : s(partner M u, v) ∈ F := (hF_iff _).mpr <|
        Gᶜ.mem_edgeSet.mpr ⟨hu'_ne_v, hu'_nadj_v⟩
      by_cases hgFc : s(partner M u, v) ∈ F_c
      · right
        obtain ⟨_, w', _, hw'uniq⟩ := Finset.mem_filter.mp hgFc
        have hw_cn : IsCommonNeighbor G s(partner M u, v) w :=
          isCommonNeighbor_mk_iff.mpr ⟨hwu'.symm, hw_adj.2⟩
        have hww' : w = w' := hw'uniq w hw_cn
        have huniq' : ∀ z, IsCommonNeighbor G s(partner M u, v) z ↔ z = w := fun z =>
          ⟨fun hz => (hw'uniq z hz).trans hww'.symm, fun h => h ▸ hw_cn⟩
        have hcrit : IsCritEdge G s(w, v) s(partner M u, v) :=
          (isCritEdge_iff_of_unique ((hF_iff _).mp hgF) huniq').mpr (Or.inr rfl)
        have hIadj : I.Adj s(w, v) s(partner M u, v) :=
          (hI_adj_iff _ (Finset.mem_filter.mp hboth.2).1 _ hgFc).mpr hcrit
        have hgB : s(partner M u, v) ∈ B_K K := Finset.mem_filter.mpr
          ⟨hgFc, (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hIadj).symm.trans
            (Finset.mem_filter.mp hboth.2).2⟩
        have hboth' := hexcess_both_edges (partner M u) v w hgB huniq'
        exact ⟨hgB, huniq', Sym2.eq_swap ▸ hboth'.1⟩
      · left
        rw [hS_K_mem]
        exact ⟨hCK_union K ▸ Finset.mem_union_right _ hfB,
          Finset.mem_sdiff.mpr ⟨hgF, hgFc⟩, u, v, rfl, huM, rfl⟩
    /- Helper Fact C: matched midpoint exit -/
    have hFactC : ∀ u v w : V, s(u, v) ∈ B_K K →
        (∀ z, IsCommonNeighbor G s(u, v) z ↔ z = w) → Matched M w →
        (s(u, w), s(u, partner M w)) ∈ S_K K ∨ (s(v, w), s(v, partner M w)) ∈ S_K K := by
      intro u v w hfB huniq hwM
      have hboth := hexcess_both_edges u v w hfB huniq
      have hnotboth : ¬ (G.Adj u (partner M w) ∧ G.Adj v (partner M w)) := by
        intro ⟨h1, h2⟩
        have hcn : IsCommonNeighbor G s(u, v) (partner M w) :=
          isCommonNeighbor_mk_iff.mpr ⟨h1, h2.symm⟩
        exact partner_ne hE hM hwM ((huniq _).mp hcn)
      by_cases huw' : G.Adj u (partner M w)
      · have hvw' : ¬ G.Adj v (partner M w) := fun h => hnotboth ⟨huw', h⟩
        rcases hFactA w v hboth.2 hwM with h | h
        · exact absurd h hvw'
        · right
          simpa [Sym2.eq_swap] using h
      · rcases hFactA w u (Sym2.eq_swap ▸ hboth.1) hwM with h | h
        · exact absurd h huw'
        · left
          simpa [Sym2.eq_swap] using h
    /- Case split on whether B_K K is empty -/
    by_cases hBemp : B_K K = ∅
    · /- Case 0: isolated non-matching edge (no triangle on e) -/
      have hA1 : (A_K K).card = 1 := by rw [hK_ex, hBemp]; simp
      obtain ⟨e, heA⟩ := Finset.card_pos.mp (by omega : 0 < (A_K K).card)
      obtain ⟨x, y, rfl⟩ := sym2_exists_mk e
      have hxyE' : s(x, y) ∈ E' := (Finset.mem_filter.mp heA).1
      have hxy_adj : G.Adj x y :=
        G.mem_edgeSet.mp ((hE _).mp (Finset.mem_sdiff.mp hxyE').1)
      have hnotri : ∀ z, ¬ (G.Adj x z ∧ G.Adj z y) := by
        rcases edge_no_common_neighbor_or_critical hG hxy_adj with h | ⟨u, v, w, huv, hnadj, huniq, hedge⟩
        · exact h
        · exfalso
          have hfF : s(u, v) ∈ F := (hF_iff _).mpr (Gᶜ.mem_edgeSet.mpr ⟨huv, hnadj⟩)
          have huniq' : ∀ z, IsCommonNeighbor G s(u, v) z ↔ z = w := fun z => by
            rw [isCommonNeighbor_mk_iff]; exact huniq z
          have hfFc : s(u, v) ∈ F_c := Finset.mem_filter.mpr
            ⟨hfF, w, (huniq' w).mpr rfl, fun z hz => (huniq' z).mp hz⟩
          have hcrit : IsCritEdge G s(x, y) s(u, v) :=
            (isCritEdge_iff_of_unique ((hF_iff _).mp hfF) huniq').mpr hedge
          have hIadj : I.Adj s(x, y) s(u, v) := (hI_adj_iff _ hxyE' _ hfFc).mpr hcrit
          have hfB : s(u, v) ∈ B_K K := Finset.mem_filter.mpr
            ⟨hfFc, (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hIadj).symm.trans
              (Finset.mem_filter.mp heA).2⟩
          rw [hBemp] at hfB
          exact Finset.notMem_empty _ hfB
      have hcase0_exit : ∀ a b : V, s(a, b) = s(x, y) → Matched M a →
          (s(x, y), s(partner M a, b)) ∈ S_K K := by
        intro a b hab haM
        have habA : s(a, b) ∈ A_K K := hab ▸ heA
        have hnotadj : ¬ G.Adj b (partner M a) := by
          intro hba'
          have haa' : G.Adj a (partner M a) := partner_adj hE hM haM
          rw [Sym2.eq_iff] at hab
          rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hnotri (partner M a) ⟨haa', hba'.symm⟩
          · exact hnotri (partner M a) ⟨hba', haa'.symm⟩
        rcases hFactA a b habA haM with h | h
        · exact absurd h hnotadj
        · rwa [hab] at h
      have hbothM : Matched M x ∧ Matched M y := by
        rcases hMmax x y hxy_adj with hxM | hyM
        · have hex := hcase0_exit x y rfl hxM
          exact ⟨hxM, hno_w2 _ hex y (Sym2.mem_mk_right _ _)⟩
        · have hex := hcase0_exit y x Sym2.eq_swap hyM
          exact ⟨hno_w2 _ hex x (Sym2.mem_mk_right _ _), hyM⟩
      have hex1 := hcase0_exit x y rfl hbothM.1
      have hex2 := hcase0_exit y x Sym2.eq_swap hbothM.2
      have heq := congrArg Prod.snd (hat_most_one _ hex1 _ hex2)
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, h⟩ | ⟨h, _⟩
      · exact hxy_adj.ne h.symm
      · exact partner_ne hE hM hbothM.1 h
    · /- B_K K is nonempty: pick one f₀ = s(u, v) ∈ B_K K with unique common neighbor w -/
      obtain ⟨f₀, hf₀B⟩ := Finset.nonempty_iff_ne_empty.mpr hBemp
      obtain ⟨u, v, rfl⟩ := sym2_exists_mk f₀
      have hf₀Fc : s(u, v) ∈ F_c := (Finset.mem_filter.mp hf₀B).1
      obtain ⟨hf₀F, w, hw, hwuniq⟩ := Finset.mem_filter.mp hf₀Fc
      have huniq0 : ∀ z, IsCommonNeighbor G s(u, v) z ↔ z = w := fun z =>
        ⟨fun hz => hwuniq z hz, fun h => h ▸ hw⟩
      have huv_compl : u ≠ v ∧ ¬ G.Adj u v := by
        simpa [SimpleGraph.mem_edgeSet, SimpleGraph.compl_adj] using (hF_iff _).mp hf₀F
      have hw_adj : G.Adj u w ∧ G.Adj w v :=
        isCommonNeighbor_mk_iff.mp ((huniq0 w).mpr rfl)
      have hboth0 := hexcess_both_edges u v w hf₀B huniq0
      by_cases hwM : Matched M w
      · /- Subcase II: w is matched -/
        have hsub2 : ∀ a b : V, s(a, b) ∈ B_K K →
            (∀ z, IsCommonNeighbor G s(a, b) z ↔ z = w) →
            (s(a, w), s(a, partner M w)) ∈ S_K K → False := by
          intro a b habB huniq_ab hExit
          have habFc : s(a, b) ∈ F_c := (Finset.mem_filter.mp habB).1
          have habF : s(a, b) ∈ F := (Finset.mem_filter.mp habFc).1
          have hab_ne : a ≠ b :=
            (by simpa [SimpleGraph.mem_edgeSet, SimpleGraph.compl_adj] using (hF_iff _).mp habF :
              a ≠ b ∧ ¬ G.Adj a b).1
          have haw_adj : G.Adj a w := (isCommonNeighbor_mk_iff.mp ((huniq_ab w).mpr rfl)).1
          have haM : Matched M a := hno_w2 _ hExit a (Sym2.mem_mk_left _ _)
          have hboth_ab := hexcess_both_edges a b w habB huniq_ab
          have hwa' : G.Adj w (partner M a) := by
            rcases hFactA a w hboth_ab.1 haM with h | h
            · exact h
            · exfalso
              have heq := congrArg Prod.snd (hat_most_one _ h _ hExit)
              rw [Sym2.eq_iff] at heq
              rcases heq with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact partner_ne hE hM haM h1
              · exact haw_adj.ne h2.symm
          rcases hFactB a b w habB huniq_ab haM hwa' with hBexit | ⟨ha'bB, huniq_a'b, _⟩
          · have heq := congrArg Prod.fst (hat_most_one _ hBexit _ hExit)
            dsimp only at heq
            have h1 : s(a, b) ∈ F_c := habFc
            have h2 : s(a, w) ∈ E' := (Finset.mem_filter.mp hboth_ab.1).1
            rw [heq] at h1
            exact Finset.disjoint_left.mp hdisj_EFc h2 h1
          · rcases hFactC (partner M a) b w ha'bB huniq_a'b hwM with h1 | h2
            · have heq := congrArg Prod.fst (hat_most_one _ h1 _ hExit)
              rw [Sym2.eq_iff] at heq
              rcases heq with ⟨h, _⟩ | ⟨_, h⟩
              · exact partner_ne hE hM haM h
              · exact haw_adj.ne h.symm
            · have heq := congrArg Prod.fst (hat_most_one _ h2 _ hExit)
              rw [Sym2.eq_iff] at heq
              rcases heq with ⟨h, _⟩ | ⟨_, h⟩
              · exact hab_ne h.symm
              · exact haw_adj.ne h.symm
        rcases hFactC u v w hf₀B huniq0 hwM with h1 | h2
        · exact hsub2 u v hf₀B huniq0 h1
        · exact hsub2 v u (Sym2.eq_swap ▸ hf₀B)
            (fun z => by simpa [Sym2.eq_swap] using huniq0 z) h2
      · /- Subcase I: w is unmatched — 4-square / 8-cycle -/
        have huM : Matched M u := (hMmax u w hw_adj.1).resolve_right hwM
        have hvM : Matched M v := (hMmax w v hw_adj.2).resolve_left hwM
        let u' := partner M u
        let v' := partner M v
        have hu'M : Matched M u' := partner_matched huM
        have hv'M : Matched M v' := partner_matched hvM
        have hu'_eq : partner M u' = u := partner_partner hE hM huM
        have hv'_eq : partner M v' = v := partner_partner hE hM hvM
        have hu'_ne_u : u' ≠ u := partner_ne hE hM huM
        have hv'_ne_v : v' ≠ v := partner_ne hE hM hvM
        have hu'_ne_v : u' ≠ v := by
          intro h
          have ha : G.Adj u u' := partner_adj hE hM huM
          rw [h] at ha
          exact huv_compl.2 ha
        have hv'_ne_u : v' ≠ u := by
          intro h
          have ha : G.Adj v v' := partner_adj hE hM hvM
          rw [h] at ha
          exact huv_compl.2 ha.symm
        have hu'_ne_v' : u' ≠ v' := fun h => by
          have : u = v := by rw [← hu'_eq, h, hv'_eq]
          exact huv_compl.1 this
        have hwu' : G.Adj w u' := by
          rcases hFactA u w hboth0.1 huM with h | h
          · exact h
          · exact absurd (hno_w2 _ h w (Sym2.mem_mk_right _ _)) hwM
        have hwv' : G.Adj w v' := by
          rcases hFactA v w (Sym2.eq_swap ▸ hboth0.2) hvM with h | h
          · exact h
          · exact absurd (hno_w2 _ h w (Sym2.mem_mk_right _ _)) hwM
        let P₁ : Sym2 V := s(u, v)
        let P₂ : Sym2 V := s(u', v)
        let P₃ : Sym2 V := s(u', v')
        let P₄ : Sym2 V := s(u, v')
        have hP₁_ne_P₂ : P₁ ≠ P₂ := by
          intro h; rw [Sym2.eq_iff] at h
          rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hu'_ne_u h1.symm
          · exact huv_compl.1 h1
        have hP₁_ne_P₃ : P₁ ≠ P₃ := by
          intro h; rw [Sym2.eq_iff] at h
          rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hu'_ne_u h1.symm
          · exact hv'_ne_u h1.symm
        have hP₁_ne_P₄ : P₁ ≠ P₄ := by
          intro h; rw [Sym2.eq_iff] at h
          rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact hv'_ne_v h2.symm
          · exact hv'_ne_u h1.symm
        have hP₂_ne_P₄ : P₂ ≠ P₄ := by
          intro h; rw [Sym2.eq_iff] at h
          rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hu'_ne_u h1
          · exact hu'_ne_v' h1
        have h12 := hFactB u v w hf₀B huniq0 huM hwu'
        have h14_raw := hFactB v u w (Sym2.eq_swap ▸ hf₀B)
          (fun z => by simpa [Sym2.eq_swap] using huniq0 z) hvM hwv'
        have h14 : (P₁, P₄) ∈ S_K K ∨
            (P₄ ∈ B_K K ∧ (∀ z, IsCommonNeighbor G P₄ z ↔ z = w) ∧ s(w, v') ∈ A_K K) := by
          simpa only [P₁, P₄, Sym2.eq_swap] using h14_raw
        rcases h12 with h12_ex | ⟨hP₂B, huniq2, he_u'A⟩ <;>
        rcases h14 with h14_ex | ⟨hP₄B, huniq4, he_v'A⟩
        · exact hP₂_ne_P₄ (congrArg Prod.snd (hat_most_one _ h12_ex _ h14_ex))
        · have h43 := hFactB u v' w hP₄B huniq4 huM hwu'
          rcases h43 with h43_ex | ⟨hP₃B, huniq3, _⟩
          · exact hP₁_ne_P₄ (congrArg Prod.fst (hat_most_one _ h12_ex _ h43_ex))
          · have h32_raw := hFactB v' u' w (Sym2.eq_swap ▸ hP₃B)
              (fun z => by simpa [Sym2.eq_swap] using huniq3 z) hv'M (hv'_eq ▸ hw_adj.2)
            have h32 : (P₃, P₂) ∈ S_K K ∨ P₂ ∈ B_K K := by
              rcases h32_raw with h | ⟨h, _, _⟩
              · left; simpa only [P₃, P₂, hv'_eq, Sym2.eq_swap] using h
              · right; simpa only [P₂, hv'_eq, Sym2.eq_swap] using h
            rcases h32 with h32_ex | hP₂B'
            · exact hP₁_ne_P₃ (congrArg Prod.fst (hat_most_one _ h12_ex _ h32_ex))
            · have hP₂nc : P₂ ∈ F_nc := ((hS_K_mem K P₁ P₂).mp h12_ex).2.1
              exact (Finset.mem_sdiff.mp hP₂nc).2 (Finset.mem_filter.mp hP₂B').1
        · have h23_raw := hFactB v u' w (Sym2.eq_swap ▸ hP₂B)
            (fun z => by simpa [Sym2.eq_swap] using huniq2 z) hvM hwv'
          have h23 : (P₂, P₃) ∈ S_K K ∨
              (P₃ ∈ B_K K ∧ (∀ z, IsCommonNeighbor G P₃ z ↔ z = w) ∧ s(w, v') ∈ A_K K) := by
            simpa only [P₂, P₃, Sym2.eq_swap] using h23_raw
          rcases h23 with h23_ex | ⟨hP₃B, huniq3, _⟩
          · exact hP₁_ne_P₂ (congrArg Prod.fst (hat_most_one _ h14_ex _ h23_ex))
          · have h34_raw := hFactB u' v' w hP₃B huniq3 hu'M (hu'_eq ▸ hw_adj.1.symm)
            have h34 : (P₃, P₄) ∈ S_K K ∨ P₄ ∈ B_K K := by
              rcases h34_raw with h | ⟨h, _, _⟩
              · left; simpa only [P₃, P₄, hu'_eq] using h
              · right; simpa only [P₄, hu'_eq] using h
            rcases h34 with h34_ex | hP₄B'
            · exact hP₁_ne_P₃ (congrArg Prod.fst (hat_most_one _ h14_ex _ h34_ex))
            · have hP₄nc : P₄ ∈ F_nc := ((hS_K_mem K P₁ P₄).mp h14_ex).2.1
              exact (Finset.mem_sdiff.mp hP₄nc).2 (Finset.mem_filter.mp hP₄B').1
        · have h23_raw := hFactB v u' w (Sym2.eq_swap ▸ hP₂B)
            (fun z => by simpa [Sym2.eq_swap] using huniq2 z) hvM hwv'
          have h23 : (P₂, P₃) ∈ S_K K ∨
              (P₃ ∈ B_K K ∧ (∀ z, IsCommonNeighbor G P₃ z ↔ z = w) ∧ s(w, v') ∈ A_K K) := by
            simpa only [P₂, P₃, Sym2.eq_swap] using h23_raw
          rcases h23 with h23_ex | ⟨hP₃B, huniq3, _⟩
          · have h43 := hFactB u v' w hP₄B huniq4 huM hwu'
            rcases h43 with h43_ex | ⟨hP₃B', _, _⟩
            · exact hP₂_ne_P₄ (congrArg Prod.fst (hat_most_one _ h23_ex _ h43_ex))
            · have hP₃nc : P₃ ∈ F_nc := ((hS_K_mem K P₂ P₃).mp h23_ex).2.1
              exact (Finset.mem_sdiff.mp hP₃nc).2 (Finset.mem_filter.mp hP₃B').1
          · /- All four P₁, P₂, P₃, P₄ ∈ B_K K form an 8-cycle in K: contradiction! -/
            let e_u : Sym2 V := s(w, u)
            let e_v : Sym2 V := s(w, v)
            let e_u' : Sym2 V := s(w, u')
            let e_v' : Sym2 V := s(w, v')
            have he_uA : e_u ∈ A_K K := by
              show s(w, u) ∈ A_K K
              rw [Sym2.eq_swap]
              exact hboth0.1
            have he_vA : e_v ∈ A_K K := hboth0.2
            have he_v_ne : e_v ≠ e_u := by
              intro h; rw [Sym2.eq_iff] at h
              rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
              · exact huv_compl.1 h2.symm
              · exact hw_adj.1.ne h1.symm
            have he_u'_ne : e_u' ≠ e_u := by
              intro h; rw [Sym2.eq_iff] at h
              rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
              · exact hu'_ne_u h2
              · exact hw_adj.1.ne h1.symm
            have he_v'_ne : e_v' ≠ e_u := by
              intro h; rw [Sym2.eq_iff] at h
              rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
              · exact hv'_ne_u h2
              · exact hw_adj.1.ne h1.symm
            let I' := I.deleteEdges {s(e_u, P₁)}
            have hadj_I' : ∀ e ∈ A_K K, ∀ P ∈ B_K K, IsCritEdge G e P →
                (e ≠ e_u ∨ P ≠ P₁) → I'.Adj e P := by
              intro e he P hP hcrit hne
              have heE' : e ∈ E' := (Finset.mem_filter.mp he).1
              have hPFc : P ∈ F_c := (Finset.mem_filter.mp hP).1
              have hadj : I.Adj e P := (hI_adj_iff e heE' P hPFc).mpr hcrit
              refine SimpleGraph.deleteEdges_adj.mpr ⟨hadj, fun hm => ?_⟩
              have hseq : s(e, P) = s(e_u, P₁) := Set.mem_singleton_iff.mp hm
              rw [Sym2.eq_iff] at hseq
              rcases hseq with ⟨rfl, rfl⟩ | ⟨h1, _⟩
              · rcases hne with h | h <;> exact h rfl
              · rw [h1] at heE'
                exact Finset.disjoint_left.mp hdisj_EFc heE' hf₀Fc
            have hP₂F : P₂ ∈ Gᶜ.edgeSet := (hF_iff _).mp (Finset.mem_filter.mp (Finset.mem_filter.mp hP₂B).1).1
            have hP₃F : P₃ ∈ Gᶜ.edgeSet := (hF_iff _).mp (Finset.mem_filter.mp (Finset.mem_filter.mp hP₃B).1).1
            have hP₄F : P₄ ∈ Gᶜ.edgeSet := (hF_iff _).mp (Finset.mem_filter.mp (Finset.mem_filter.mp hP₄B).1).1
            have hP₁F : P₁ ∈ Gᶜ.edgeSet := (hF_iff _).mp hf₀F
            have hs1 : I'.Adj e_u P₄ := hadj_I' e_u he_uA P₄ hP₄B
              ((isCritEdge_iff_of_unique hP₄F huniq4).mpr (Or.inl Sym2.eq_swap)) (Or.inr hP₁_ne_P₄.symm)
            have hs2 : I'.Adj e_v' P₄ := hadj_I' e_v' he_v'A P₄ hP₄B
              ((isCritEdge_iff_of_unique hP₄F huniq4).mpr (Or.inr rfl)) (Or.inr hP₁_ne_P₄.symm)
            have hs3 : I'.Adj e_v' P₃ := hadj_I' e_v' he_v'A P₃ hP₃B
              ((isCritEdge_iff_of_unique hP₃F huniq3).mpr (Or.inr rfl)) (Or.inl he_v'_ne)
            have hs4 : I'.Adj e_u' P₃ := hadj_I' e_u' he_u'A P₃ hP₃B
              ((isCritEdge_iff_of_unique hP₃F huniq3).mpr (Or.inl Sym2.eq_swap)) (Or.inl he_u'_ne)
            have hs5 : I'.Adj e_u' P₂ := hadj_I' e_u' he_u'A P₂ hP₂B
              ((isCritEdge_iff_of_unique hP₂F huniq2).mpr (Or.inl Sym2.eq_swap)) (Or.inl he_u'_ne)
            have hs6 : I'.Adj e_v P₂ := hadj_I' e_v he_vA P₂ hP₂B
              ((isCritEdge_iff_of_unique hP₂F huniq2).mpr (Or.inr rfl)) (Or.inl he_v_ne)
            have hs7 : I'.Adj e_v P₁ := hadj_I' e_v he_vA P₁ hf₀B
              ((isCritEdge_iff_of_unique hP₁F huniq0).mpr (Or.inr rfl)) (Or.inl he_v_ne)
            have hreach' : I'.Reachable e_u P₁ :=
              hs1.reachable.trans (hs2.symm.reachable.trans (hs3.reachable.trans
                (hs4.symm.reachable.trans (hs5.reachable.trans
                  (hs6.symm.reachable.trans hs7.reachable)))))
            have hI_eu_P1 : I.Adj e_u P₁ :=
              (hI_adj_iff e_u (Finset.mem_filter.mp he_uA).1 P₁ hf₀Fc).mpr
                ((isCritEdge_iff_of_unique hP₁F huniq0).mpr (Or.inl Sym2.eq_swap))
            exact no_cycle_edge_of_card_eq I (C_K K) (hCK_closed K) (hCK_conn K) hEC_eq
              (hCK_union K ▸ Finset.mem_union_left _ he_uA)
              (hCK_union K ▸ Finset.mem_union_right _ hf₀B)
              hI_eu_P1 hreach'
  /- Upper bound on total switch-exit weight: ≤ 2 * F_nc.card -/
  have hS_upper : ∑ q ∈ S_all, swWeight M q.2 ≤ 2 * F_nc.card := by
    have hrewrite : ∑ q ∈ S_all, swWeight M q.2 =
        ∑ g ∈ F_nc, ((E' ∪ F_c).filter (fun p => IsSwitch M p g)).card * swWeight M g := by
      simp only [S_all, Finset.sum_filter, Finset.sum_product]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [Finset.card_filter, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      split_ifs <;> simp
    rw [hrewrite]
    have hterm : ∀ g ∈ F_nc,
        ((E' ∪ F_c).filter (fun p => IsSwitch M p g)).card * swWeight M g ≤ 2 := by
      intro g _
      obtain ⟨a, b, rfl⟩ := sym2_exists_mk g
      let Pg := (E' ∪ F_c).filter (fun p => IsSwitch M p s(a, b))
      change Pg.card * swWeight M s(a, b) ≤ 2
      have hmem_Pg : ∀ p ∈ Pg,
          (Matched M a ∧ p = s(partner M a, b)) ∨ (Matched M b ∧ p = s(a, partner M b)) := by
        intro p hp
        obtain ⟨_, x, y, rfl, hx, hsw⟩ := Finset.mem_filter.mp hp
        rw [Sym2.eq_iff] at hsw
        rcases hsw with ⟨ha_eq, hb_eq⟩ | ⟨ha_eq, hb_eq⟩
        · left
          rw [ha_eq, hb_eq, partner_partner hE hM hx]
          exact ⟨partner_matched hx, rfl⟩
        · right
          rw [ha_eq, hb_eq, partner_partner hE hM hx, Sym2.eq_swap]
          exact ⟨partner_matched hx, rfl⟩
      by_cases ha : Matched M a <;> by_cases hb : Matched M b
      · have hw : swWeight M s(a, b) = 1 := by rw [swWeight_mk, if_pos ⟨ha, hb⟩]
        have hsub : Pg ⊆ {s(partner M a, b), s(a, partner M b)} := by
          intro p hp
          rcases hmem_Pg p hp with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
        have hcard : Pg.card ≤ 2 := (Finset.card_le_card hsub).trans Finset.card_le_two
        rw [hw]; omega
      · have hw : swWeight M s(a, b) = 2 := by rw [swWeight_mk, if_neg (fun h => hb h.2)]
        have hsub : Pg ⊆ {s(partner M a, b)} := by
          intro p hp
          rcases hmem_Pg p hp with ⟨_, rfl⟩ | ⟨hb', _⟩
          · simp
          · exact absurd hb' hb
        have hcard : Pg.card ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
        rw [hw]; omega
      · have hw : swWeight M s(a, b) = 2 := by rw [swWeight_mk, if_neg (fun h => ha h.1)]
        have hsub : Pg ⊆ {s(a, partner M b)} := by
          intro p hp
          rcases hmem_Pg p hp with ⟨ha', _⟩ | ⟨_, rfl⟩
          · exact absurd ha' ha
          · simp
        have hcard : Pg.card ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
        rw [hw]; omega
      · have hemp : Pg = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro p hp
          rcases hmem_Pg p hp with ⟨ha', _⟩ | ⟨hb', _⟩
          · exact ha ha'
          · exact hb hb'
        rw [hemp]; simp
    calc ∑ g ∈ F_nc, ((E' ∪ F_c).filter (fun p => IsSwitch M p g)).card * swWeight M g
        ≤ ∑ _g ∈ F_nc, 2 := Finset.sum_le_sum hterm
      _ = 2 * F_nc.card := by rw [Finset.sum_const, smul_eq_mul]; ring
  /- Final assembly: Excess.card ≤ F_nc.card → E'.card ≤ F.card → E.card ≤ n^2 / 4 -/
  have hExcess_le_Fnc : Excess.card ≤ F_nc.card := by
    have h1 : 2 * Excess.card ≤ ∑ K ∈ Excess, ∑ q ∈ S_K K, swWeight M q.2 := by
      calc 2 * Excess.card = ∑ _K ∈ Excess, 2 := by rw [Finset.sum_const, smul_eq_mul]; ring
        _ ≤ ∑ K ∈ Excess, ∑ q ∈ S_K K, swWeight M q.2 := Finset.sum_le_sum hExcess_weight
    have h2 : ∑ K ∈ Excess, ∑ q ∈ S_K K, swWeight M q.2 ≤
        ∑ K ∈ Comps, ∑ q ∈ S_K K, swWeight M q.2 := by
      rw [Finset.sum_filter]
      exact Finset.sum_le_sum fun K _ => by split_ifs <;> omega
    have h3 : ∑ K ∈ Comps, ∑ q ∈ S_K K, swWeight M q.2 = ∑ q ∈ S_all, swWeight M q.2 :=
      sum_fiberwise_nat S_all Comps (fun q => I.connectedComponentMk q.1)
        (fun q => swWeight M q.2) (fun q hq =>
          Finset.mem_image_of_mem _ (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).1)
    omega
  have hE'_le_F : E'.card ≤ F.card := by
    have hsumA : ∑ K ∈ Comps, (A_K K).card = E'.card :=
      card_fiberwise_nat E' Comps I.connectedComponentMk
        (fun p hp => Finset.mem_image_of_mem _ (Finset.mem_union_left _ hp))
    have hsumB : ∑ K ∈ Comps, (B_K K).card = F_c.card :=
      card_fiberwise_nat F_c Comps I.connectedComponentMk
        (fun p hp => Finset.mem_image_of_mem _ (Finset.mem_union_right _ hp))
    have hcomp_le : ∑ K ∈ Comps, (A_K K).card ≤
        ∑ K ∈ Comps, ((B_K K).card + if (A_K K).card = (B_K K).card + 1 then 1 else 0) := by
      refine Finset.sum_le_sum fun K hK => ?_
      have hle := hA_le_B_add_one K hK
      split_ifs <;> omega
    rw [Finset.sum_add_distrib, hsumA, hsumB] at hcomp_le
    have hsum_ind : ∑ K ∈ Comps, (if (A_K K).card = (B_K K).card + 1 then 1 else 0) = Excess.card := by
      simp only [Excess, Finset.card_filter]
    omega
  have h4 : 4 * E.card ≤ (Fintype.card V) ^ 2 := by
    have hchoose : 2 * (E.card + F.card) = Fintype.card V * (Fintype.card V - 1) := by
      rw [hEF_card, two_mul_choose_two]
    have hMle : 2 * M.card ≤ Fintype.card V := two_mul_card_matching_le hE hM
    have hsq : Fintype.card V * (Fintype.card V - 1) + Fintype.card V = (Fintype.card V) ^ 2 := by
      cases hcardV : Fintype.card V with
      | zero => simp
      | succ m =>
        simp only [Nat.add_sub_cancel]
        ring
    omega
  exact (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr (by omega)

end MurtySimon

theorem erdos_742 :
    ∀ (V : Type*) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj], IsDiameter2Critical G →
    G.edgeFinset.card ≤ (Fintype.card V) ^ 2 / 4 := by
  intro V _ _ G _ hG
  exact MurtySimon.murty_simon_aux G hG G.edgeFinset (fun _ => SimpleGraph.mem_edgeFinset)

end OpenProofs.Erdos742
