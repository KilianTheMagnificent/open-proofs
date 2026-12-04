import FormalConjectures.Wikipedia.RamseyNumbers

/-!
# Small graph Ramsey bounds

Reusable lemmas for `RamseyNumbers.IsGraphRamsey` and `SimpleGraph.classicalRamsey`:
- Monotonicity and exact-value helper (`isGraphRamsey_mono`, `classicalRamsey_eq_of_bounds`).
- Base cases (`isGraphRamsey_one_left`, `isGraphRamsey_one_right`,
  `isGraphRamsey_two_left`, `isGraphRamsey_two_right`).
- Degree bound from smaller Ramsey numbers (`degree_lt_of_isGraphRamsey_left`).
- General Ramsey recurrence (`isGraphRamsey_step`) and parity refinement when both
  preceding bounds are even (`isGraphRamsey_step_even`).
- Small upper bounds: `IsGraphRamsey 6 3 3`, `IsGraphRamsey 9 3 4`, `IsGraphRamsey 9 4 3`,
  `IsGraphRamsey 14 3 5`, and `IsGraphRamsey 18 4 4`.
-/

open RamseyNumbers

namespace OpenProofs.Lib

/-- Monotonicity of `IsGraphRamsey` in the number of vertices. -/
theorem isGraphRamsey_mono {n m k l : ℕ} (hnm : n ≤ m) (h : IsGraphRamsey n k l) :
    IsGraphRamsey m k l :=
  Nat.le_induction h (fun r _ ih => IsGraphRamsey.succ r k l ih) m hnm

/-- Contrapositive monotonicity: failure at `m` implies failure for all `n ≤ m`. -/
theorem not_isGraphRamsey_of_le {n m k l : ℕ} (hnm : n ≤ m) (h : ¬ IsGraphRamsey m k l) :
    ¬ IsGraphRamsey n k l :=
  fun hn => h (isGraphRamsey_mono hnm hn)

/-- Exact classical Ramsey number from a matching upper bound and a witness graph on `n - 1`
vertices. -/
theorem classicalRamsey_eq_of_bounds {n k l : ℕ} (hn : 1 ≤ n)
    (hupper : IsGraphRamsey n k l)
    (hlower : ∃ G : SimpleGraph (Fin (n - 1)), G.CliqueFree k ∧ (Gᶜ).CliqueFree l) :
    SimpleGraph.classicalRamsey k l = n := by
  rw [classicalRamsey_eq_sInf]
  apply le_antisymm (Nat.sInf_le hupper)
  refine le_csInf ⟨n, hupper⟩ fun m hm => ?_
  by_contra hlt
  have hle : m ≤ n - 1 := by omega
  obtain ⟨G, hG, hGc⟩ := hlower
  exact isGraphRamsey_mono hle hm G ⟨hG, hGc⟩

/-- Every graph on 1 vertex contains a 1-clique. -/
theorem isGraphRamsey_one_left (l : ℕ) : IsGraphRamsey 1 1 l := by
  rintro G ⟨hG, -⟩
  apply hG {0}
  rw [SimpleGraph.isNClique_iff]
  refine ⟨?_, by simp⟩
  intro x hx y hy hxy
  simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx hy
  exact (hxy (hx.trans hy.symm)).elim

/-- Every graph on 1 vertex has a 1-clique in its complement. -/
theorem isGraphRamsey_one_right (k : ℕ) : IsGraphRamsey 1 k 1 :=
  (IsGraphRamsey.symm 1 1 k).1 (isGraphRamsey_one_left k)

/-- Every graph on `l` vertices contains an edge (2-clique) or an independent set of size `l`. -/
theorem isGraphRamsey_two_left (l : ℕ) : IsGraphRamsey l 2 l := by
  rintro G ⟨hG, hGc⟩
  apply hGc Finset.univ
  refine (SimpleGraph.isNClique_iff _).2 ⟨?_, by simp⟩
  intro x _ y _ hxy
  rw [SimpleGraph.compl_adj]
  refine ⟨hxy, fun hadj => hG {x, y} ?_⟩
  rw [SimpleGraph.isNClique_iff]
  refine ⟨?_, Finset.card_pair hxy⟩
  intro a ha b hb hab
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact (hab rfl).elim
  · exact hadj
  · exact hadj.symm
  · exact (hab rfl).elim

/-- Every graph on `k` vertices contains a `k`-clique or an independent pair. -/
theorem isGraphRamsey_two_right (k : ℕ) : IsGraphRamsey k k 2 :=
  (IsGraphRamsey.symm k 2 k).1 (isGraphRamsey_two_left k)

/-- In a simple graph on `Fin n`, a vertex's degree plus its complement degree equals `n - 1`. -/
theorem degree_add_compl_degree {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    [DecidableRel (Gᶜ).Adj] (v : Fin n) :
    G.degree v + (Gᶜ).degree v = n - 1 := by
  have h1 := Finset.card_filter_add_card_filter_not (s := Finset.univ.erase v) (G.Adj v)
  have hN : (Finset.univ.erase v).filter (G.Adj v) = G.neighborFinset v := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
      SimpleGraph.mem_neighborFinset]
    exact ⟨fun h => h.2, fun h => ⟨(G.ne_of_adj h).symm, h⟩⟩
  have hM : (Finset.univ.erase v).filter (fun w => ¬ G.Adj v w) = (Gᶜ).neighborFinset v := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
      SimpleGraph.mem_neighborFinset, SimpleGraph.compl_adj, ne_comm]
  rw [hN, hM, SimpleGraph.card_neighborFinset_eq_degree,
    SimpleGraph.card_neighborFinset_eq_degree, Finset.card_erase_of_mem (Finset.mem_univ v),
    Finset.card_univ, Fintype.card_fin] at h1
  exact h1

/-- If `G` has no `(k + 1)`-clique and `Gᶜ` has no `(l + 1)`-clique, and `IsGraphRamsey a k (l + 1)`,
then every vertex of `G` has degree strictly less than `a`. -/
theorem degree_lt_of_isGraphRamsey_left {n a k l : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj]
    (hG : G.CliqueFree (k + 1)) (hGc : (Gᶜ).CliqueFree (l + 1))
    (ha : IsGraphRamsey a k (l + 1)) (v : Fin n) :
    G.degree v < a := by
  by_contra hlt
  have hge : a ≤ (G.neighborFinset v).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]; omega
  obtain ⟨t, htN, htcard⟩ := Finset.exists_subset_card_eq hge
  let e : Fin a ↪ Fin n := (t.orderEmbOfFin htcard).toEmbedding
  have he : ∀ i, G.Adj v (e i) := fun i =>
    (SimpleGraph.mem_neighborFinset G v (e i)).1 (htN (Finset.orderEmbOfFin_mem t htcard i))
  let H : SimpleGraph (Fin a) := G.comap e
  have emb : H ↪g G := SimpleGraph.Embedding.comap e G
  have embc : (Hᶜ) ↪g (Gᶜ) := (SimpleGraph.Embedding.complEquiv (G := H) (H := G)).toFun emb
  apply ha H
  refine ⟨?_, hGc.comap embc.isContained⟩
  intro s hs
  apply hG (insert v (s.map e))
  refine SimpleGraph.IsNClique.insert ((SimpleGraph.isNClique_iff _).2 ⟨?_, ?_⟩) ?_
  · intro x hx y hy hxy
    simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at hx hy
    obtain ⟨i, hi, rfl⟩ := hx
    obtain ⟨j, hj, rfl⟩ := hy
    have hij : i ≠ j := fun h => hxy (h ▸ rfl)
    exact hs.isClique hi hj hij
  · rw [Finset.card_map, hs.card_eq]
  · intro b hb
    simp only [Finset.mem_map] at hb
    obtain ⟨i, -, rfl⟩ := hb
    exact he i

/-- Standard Ramsey recurrence: `R(k + 1, l + 1) ≤ a + b` whenever `R(k, l + 1) ≤ a` and
`R(k + 1, l) ≤ b` (with `1 ≤ a + b`). -/
theorem isGraphRamsey_step {a b k l : ℕ} (hab : 1 ≤ a + b)
    (ha : IsGraphRamsey a k (l + 1)) (hb : IsGraphRamsey b (k + 1) l) :
    IsGraphRamsey (a + b) (k + 1) (l + 1) := by
  classical
  rintro G ⟨hG, hGc⟩
  let v : Fin (a + b) := ⟨0, by omega⟩
  have h1 : G.degree v < a := degree_lt_of_isGraphRamsey_left G hG hGc ha v
  have h2 : (Gᶜ).degree v < b := by
    have hGc' : ((Gᶜ)ᶜ).CliqueFree (k + 1) := by simpa using hG
    have hb' : IsGraphRamsey b l (k + 1) := (IsGraphRamsey.symm b (k + 1) l).1 hb
    exact degree_lt_of_isGraphRamsey_left (Gᶜ) hGc hGc' hb' v
  have hsum := degree_add_compl_degree G v
  omega

/-- Parity refinement of the Ramsey recurrence: if both `a` and `b` are even, then
`R(k + 1, l + 1) ≤ a + b - 1` by the handshaking lemma. -/
theorem isGraphRamsey_step_even {a b k l : ℕ} (hab : 2 ≤ a + b)
    (hea : Even a) (heb : Even b)
    (ha : IsGraphRamsey a k (l + 1)) (hb : IsGraphRamsey b (k + 1) l) :
    IsGraphRamsey (a + b - 1) (k + 1) (l + 1) := by
  classical
  rintro G ⟨hG, hGc⟩
  have hb' : IsGraphRamsey b l (k + 1) := (IsGraphRamsey.symm b (k + 1) l).1 hb
  have hGc' : ((Gᶜ)ᶜ).CliqueFree (k + 1) := by simpa using hG
  have hdeg : ∀ v : Fin (a + b - 1), G.degree v = a - 1 := by
    intro v
    have h1 : G.degree v < a := degree_lt_of_isGraphRamsey_left G hG hGc ha v
    have h2 : (Gᶜ).degree v < b := degree_lt_of_isGraphRamsey_left (Gᶜ) hGc hGc' hb' v
    have hsum := degree_add_compl_degree G v
    omega
  have hhand := G.sum_degrees_eq_twice_card_edges
  have hprod : ∑ v : Fin (a + b - 1), G.degree v = (a + b - 1) * (a - 1) := by
    rw [Finset.sum_congr rfl fun v _ => hdeg v]
    simp
  have hne : a ≠ 0 := by
    have h1 := degree_lt_of_isGraphRamsey_left G hG hGc ha ⟨0, by omega⟩
    omega
  have hne2 : b ≠ 0 := by
    have h2 := degree_lt_of_isGraphRamsey_left (Gᶜ) hGc hGc' hb' ⟨0, by omega⟩
    omega
  obtain ⟨a', rfl⟩ := hea
  obtain ⟨b', rfl⟩ := heb
  have hmod : ((a' + a' + (b' + b') - 1) * (a' + a' - 1)) % 2 = 1 := by
    have h1 : (a' + a' + (b' + b') - 1) % 2 = 1 := by omega
    have h2 : (a' + a' - 1) % 2 = 1 := by omega
    rw [Nat.mul_mod, h1, h2]
  omega

/-- Upper bound `R(3, 3) ≤ 6`. -/
theorem isGraphRamsey_3_3 : IsGraphRamsey 6 3 3 :=
  isGraphRamsey_step (by omega) (isGraphRamsey_two_left 3) (isGraphRamsey_two_right 3)

/-- Upper bound `R(3, 4) ≤ 9`. -/
theorem isGraphRamsey_3_4 : IsGraphRamsey 9 3 4 :=
  isGraphRamsey_step_even (by omega) ⟨2, rfl⟩ ⟨3, rfl⟩
    (isGraphRamsey_two_left 4) isGraphRamsey_3_3

/-- Upper bound `R(4, 3) ≤ 9`. -/
theorem isGraphRamsey_4_3 : IsGraphRamsey 9 4 3 :=
  (IsGraphRamsey.symm 9 3 4).1 isGraphRamsey_3_4

/-- Upper bound `R(3, 5) ≤ 14`. -/
theorem isGraphRamsey_3_5 : IsGraphRamsey 14 3 5 :=
  isGraphRamsey_step (by omega) (isGraphRamsey_two_left 5) isGraphRamsey_3_4

/-- Upper bound `R(4, 4) ≤ 18`. -/
theorem isGraphRamsey_4_4 : IsGraphRamsey 18 4 4 :=
  isGraphRamsey_step (by omega) isGraphRamsey_3_4 isGraphRamsey_4_3

end OpenProofs.Lib
