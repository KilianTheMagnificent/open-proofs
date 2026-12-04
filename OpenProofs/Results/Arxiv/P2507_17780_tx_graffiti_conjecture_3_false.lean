import FormalConjectures.Arxiv.«2507.17780».«3»

/-!
# Disproof of `Arxiv.«2507.17780».tx_graffiti_conjecture_3`

We disprove TxGraffiti Conjecture 3 (`i(G) ≤ μ*(G)` for every finite `r`-regular graph, `r ≥ 1`)
by formalizing Andrew Butz's 50-vertex cubic graph `R6 + R6` (`Bool × Fin 25`): two copies of a
25-vertex half-graph joined by a single bridge between the two vertices indexed `24`.

- Every vertex has degree `3`.
- The `14` variable edges plus the bridge form a maximal matching of size `15`, so `μ*(G) ≤ 15`.
- Every dominating set must contain at least `8` vertices in each half (certified via kernel
  `decide +kernel` on a depth-7 hitting-set search over the `24` interior closed neighborhoods),
  and `{1, 3, 5, 7, 8, 11, 13, 14}` in each half is an independent dominating set of size `16`,
  so `i(G) = 16 > 15 ≥ μ*(G)`.
-/

namespace OpenProofs.Arxiv.«2507.17780»

/-- Whether at most `k` numbers can meet every list of candidates (using `Nat.rec` so no `_unsafe_rec` is generated). -/
private def txg3_canHit : Nat → List (List Nat) → Bool :=
  Nat.rec
    (fun cs => cs.isEmpty)
    (fun _ ih cs =>
      match cs with
      | [] => true
      | c :: cs' => c.any fun x => ih (cs'.filter fun row => !(row.contains x)))

private theorem txg3_canHit_of_cover {k : Nat} {cs : List (List Nat)} {s : Finset Nat}
    (size : s.card ≤ k) (hits : ∀ row ∈ cs, ∃ x ∈ row, x ∈ s) :
    txg3_canHit k cs = true := by
  induction k generalizing cs s with
  | zero =>
    cases cs with
    | nil => rfl
    | cons c cs =>
      obtain ⟨x, _, hxs⟩ := hits c (by simp)
      have := Finset.card_pos.mpr ⟨x, hxs⟩
      omega
  | succ k ih =>
    cases cs with
    | nil => rfl
    | cons c cs =>
      obtain ⟨x, hxc, hxs⟩ := hits c (by simp)
      apply List.any_eq_true.mpr
      refine ⟨x, hxc, ih (s := s.erase x) ?_ ?_⟩
      · rw [Finset.card_erase_of_mem hxs]
        omega
      · intro row hr
        obtain ⟨hin, hmiss⟩ := List.mem_filter.mp hr
        obtain ⟨y, hyr, hys⟩ := hits row (List.mem_cons_of_mem _ hin)
        refine ⟨y, hyr, Finset.mem_erase.mpr ⟨?_, hys⟩⟩
        rintro rfl
        simp [hyr] at hmiss

/-- Closed neighborhoods of the `24` interior vertices, in vertex order (`24` is the bridge). -/
private def txg3_interiorNeighborhoods : List (List Nat) := [
  [0, 1, 14, 17], [0, 1, 15, 16], [2, 3, 14, 16], [2, 3, 18, 19],
  [4, 5, 15, 17], [4, 5, 20, 21], [6, 7, 16, 18], [6, 7, 22, 23],
  [8, 9, 17, 20], [8, 9, 19, 22], [10, 11, 18, 23], [10, 11, 19, 21],
  [12, 13, 20, 22], [12, 13, 21, 23], [0, 2, 14, 24], [1, 4, 15, 24],
  [1, 2, 6, 16], [0, 4, 8, 17], [3, 6, 10, 18], [3, 9, 11, 19],
  [5, 8, 12, 20], [5, 11, 13, 21], [7, 9, 12, 22], [7, 10, 13, 23]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem txg3_localCheck : txg3_canHit 7 txg3_interiorNeighborhoods = false := by
  decide +kernel

private theorem txg3_eight_per_half (s : Finset Nat)
    (hits : ∀ row ∈ txg3_interiorNeighborhoods, ∃ x ∈ row, x ∈ s) : 8 ≤ s.card := by
  by_contra! h
  have hc := txg3_canHit_of_cover (k := 7) (s := s) (by omega) hits
  rw [txg3_localCheck] at hc
  contradiction

private abbrev txg3_V := Bool × Fin 25

private def txg3_relation (a b : txg3_V) : Bool :=
  if a.1 == b.1 then (txg3_interiorNeighborhoods[a.2.val]?.getD []).contains b.2.val
  else a.2.val == 24 && b.2.val == 24

private abbrev txg3_graph : SimpleGraph txg3_V :=
  SimpleGraph.fromRel fun a b => txg3_relation a b = true

set_option maxHeartbeats 10000000
set_option maxRecDepth 100000

private theorem txg3_graph_regular : ∀ v, txg3_graph.degree v = 3 := by
  decide +kernel

private theorem txg3_row_link (a : Bool) :
    ∀ row ∈ txg3_interiorNeighborhoods, ∃ v : Fin 25, ∀ w : txg3_V,
      w = (a, v) ∨ txg3_graph.Adj (a, v) w → w.1 = a ∧ w.2.val ∈ row := by
  cases a <;> decide +kernel

private theorem txg3_half_bound (D : Finset txg3_V) (dom : txg3_graph.IsDominating D) (a : Bool) :
    8 ≤ (D.filter fun v => v.1 = a).card := by
  let A := D.filter fun v => v.1 = a
  have h := txg3_eight_per_half (A.image fun v => v.2.val)
  apply le_trans (h ?_) Finset.card_image_le
  intro row hr
  obtain ⟨v, hv⟩ := txg3_row_link a row hr
  have hdom : ∃ w ∈ D, w = (a, v) ∨ txg3_graph.Adj (a, v) w := by
    rcases dom (a, v) with hd | ⟨w, hw, adj⟩
    · exact ⟨_, hd, Or.inl rfl⟩
    · exact ⟨_, hw, Or.inr adj⟩
  obtain ⟨w, hw, hd⟩ := hdom
  obtain ⟨ha, hrw⟩ := hv w hd
  exact ⟨_, hrw, Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, ha⟩, rfl⟩⟩

private theorem txg3_domination_lower (D : Finset txg3_V) (dom : txg3_graph.IsDominating D) :
    16 ≤ D.card := by
  have ht := txg3_half_bound D dom true
  have hf := txg3_half_bound D dom false
  have split := Finset.card_filter_add_card_filter_not (s := D) (fun v : txg3_V => v.1 = true)
  simp only [Bool.not_eq_true] at split
  omega

private def txg3_independentWitness : Finset txg3_V :=
  Finset.univ ×ˢ ({1, 3, 5, 7, 8, 11, 13, 14} : Finset (Fin 25))

private theorem txg3_witness_card : txg3_independentWitness.card = 16 := by
  decide +kernel

private theorem txg3_witness_independent :
    txg3_graph.IsIndepSet (↑txg3_independentWitness : Set txg3_V) := by
  change ∀ x ∈ txg3_independentWitness, ∀ y ∈ txg3_independentWitness, x ≠ y → ¬ txg3_graph.Adj x y
  decide +kernel

private theorem txg3_witness_dominates : txg3_graph.IsDominating txg3_independentWitness := by
  change ∀ x : txg3_V, x ∈ txg3_independentWitness ∨ ∃ y ∈ txg3_independentWitness, txg3_graph.Adj x y
  decide +kernel

private theorem txg3_independent_exact : txg3_graph.indepDominationNumber = 16 := by
  let S := {n | ∃ D : Finset txg3_V, txg3_graph.IsNIndepDominatingSet n D}
  have mem : 16 ∈ S :=
    ⟨txg3_independentWitness, txg3_witness_independent, txg3_witness_dominates, txg3_witness_card⟩
  change sInf S = 16
  apply le_antisymm (Nat.sInf_le mem)
  obtain ⟨D, hD⟩ := Nat.sInf_mem (show S.Nonempty from ⟨16, mem⟩)
  exact hD.card_eq ▸ txg3_domination_lower D hD.isDominating

open scoped Sym2

private def txg3_matchingWitness : Finset (Sym2 txg3_V) := {
  s((false, 0), (false, 1)),
  s((false, 2), (false, 3)),
  s((false, 4), (false, 5)),
  s((false, 6), (false, 7)),
  s((false, 8), (false, 9)),
  s((false, 10), (false, 11)),
  s((false, 12), (false, 13)),
  s((true, 0), (true, 1)),
  s((true, 2), (true, 3)),
  s((true, 4), (true, 5)),
  s((true, 6), (true, 7)),
  s((true, 8), (true, 9)),
  s((true, 10), (true, 11)),
  s((true, 12), (true, 13)),
  s((false, 24), (true, 24))}

private theorem txg3_matching_card : txg3_matchingWitness.card = 15 := by
  decide +kernel

private theorem txg3_witness_matching : txg3_graph.IsEdgeMatching txg3_matchingWitness := by
  decide +kernel

private theorem txg3_meets_all_edges : ∀ a b : txg3_V, txg3_graph.Adj a b →
    ∃ m ∈ txg3_matchingWitness, a ∈ m ∨ b ∈ m := by
  decide +kernel

private theorem txg3_matching_maximal : txg3_graph.IsMaximalEdgeMatching txg3_matchingWitness := by
  refine ⟨txg3_witness_matching, ?_⟩
  intro e he hnew hmatch
  induction e using Sym2.inductionOn with
  | _ a b =>
    obtain ⟨m, hm, htouch⟩ := txg3_meets_all_edges a b he
    have hne : s(a, b) ≠ m := fun eq => hnew (eq ▸ hm)
    have hdis := (hmatch.2 s(a, b) (Finset.mem_insert_self ..) m
      (Finset.mem_insert_of_mem hm)).resolve_left hne
    rcases htouch with ha | hb
    · exact hdis a ⟨by simp, ha⟩
    · exact hdis b ⟨by simp, hb⟩

private theorem txg3_saturation_upper : txg3_graph.saturationNumber ≤ 15 := by
  exact Nat.sInf_le ⟨txg3_matchingWitness, txg3_matching_maximal, txg3_matching_card⟩

private theorem txg3_counterexample :
    txg3_graph.saturationNumber < txg3_graph.indepDominationNumber := by
  rw [txg3_independent_exact]
  exact Nat.lt_succ_of_le txg3_saturation_upper

/-- Disproof of `Arxiv.«2507.17780».tx_graffiti_conjecture_3`. -/
theorem tx_graffiti_conjecture_3_false :
    ¬ (∀ (V : Type) [Fintype V] [DecidableEq V]
        (G : SimpleGraph V) [DecidableRel G.Adj]
        (r : ℕ), (∀ v, G.degree v = r) → 1 ≤ r →
        G.indepDominationNumber ≤ G.saturationNumber) := by
  intro h
  exact (Nat.not_le_of_lt txg3_counterexample)
    (h txg3_V txg3_graph 3 txg3_graph_regular (by decide))

end OpenProofs.Arxiv.«2507.17780»
