import FormalConjectures.Wikipedia.RamseyNumbers
import OpenProofs.Lib.SmallRamsey

/-!
# `RamseyNumbers.ramsey_number_three_six`

Upstream: `RamseyNumbers.ramsey_number_three_six` (category research solved), `FormalConjectures/Wikipedia/RamseyNumbers.lean` line 144.
Proof idea: For the lower bound `R(3, 6) ≥ 18`, we exhibit an explicit triangle-free graph on
`Fin 17` (with 14 vertices of degree 5 and 3 of degree 4, encoded by 17-bit adjacency masks) and
verify by kernel `decide` that it has no triangle and no independent set of size 6 (via a
length-pruned recursive search over sorted lists of vertices). For the upper bound
`IsGraphRamsey 18 3 6`, assume `G` on `Fin 18` is triangle-free with no independent 6-set.
Using the triangle-free degree-sum identity
`degSum(M(v)) + 2 ∑_{u ∈ N(v)} d(u) = degSum(s)` summed over all `v ∈ s`, we deduce in turn
minimum degree sums on triangle-free induced subsets: `degSum ≥ 4` for `(3, 3, 4)`, `degSum = 10`
for `(3, 3, 5)`, `degSum ≥ 12` for `(3, 4, 7)` (with equality forcing an isolated edge `{x, y}` of
degree 1), `degSum ≥ 20` for `(3, 4, 8)`, `degSum ≥ 40` for `(3, 5, 12)`, and `degSum = 52` for
`(3, 5, 13)`. Applying the summed identity to `G` forces `G` to be 5-regular with every
non-neighborhood `M(v)` having degree sum 40 (and every non-adjacent pair having at most 2 common
neighbors in `G`). Fixing `v = 0` and a vertex `w₀` of degree 4 in `H = M(v)`, the 7-vertex
non-neighborhood `L = M_H(w₀)` attains equality `degSum(L) = 12`, giving an edge `{x, y}` with
`deg_L(x) = deg_L(y) = 1`. The unique neighbor `u₀` of `w₀` in `N_G(v)` has 3 neighbors
`S ⊆ L` forming an independent 3-set; neither `x` nor `y` can lie in `S` (otherwise `w₀` and that
vertex would have at least 3 common neighbors in `G`), so `S` lies in `M_L(x)`, contradicting
`NoIndep G (M_L(x)) 3`. Combining both bounds yields `R(3, 6) = 18`.
-/

open RamseyNumbers

namespace OpenProofs.RamseyNumbers

namespace R36

/- ## Lower bound: a triangle-free graph on 17 vertices with no independent 6-set -/

/-- Row bitmasks of a triangle-free graph on `Fin 17` with no independent set of size 6. -/
private def adjMask17 : Nat → Nat
  | 0 => 34400
  | 1 => 44160
  | 2 => 68680
  | 3 => 45316
  | 4 => 49984
  | 5 => 92161
  | 6 => 8341
  | 7 => 69954
  | 8 => 3224
  | 9 => 77841
  | 10 => 16647
  | 11 => 4390
  | 12 => 19080
  | 13 => 618
  | 14 => 5168
  | 15 => 27
  | 16 => 676
  | _ => 0

private def adj17 (i j : Nat) : Bool := (adjMask17 i).testBit j

private def nonAdj17 (i j : Nat) : Bool := !(adj17 i j)

/-- A triangle-free graph on `Fin 17` with independence number 5. -/
def graph17 : SimpleGraph (Fin 17) where
  Adj i j := adj17 i.val j.val = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

theorem graph17_cliqueFree : graph17.CliqueFree 3 := by
  intro t ht
  obtain ⟨a, b, c, hab, hac, hbc, -⟩ := SimpleGraph.is3Clique_iff.1 ht
  have key : ∀ a b : Fin 17, adj17 a.val b.val = true →
      ∀ c : Fin 17, adj17 a.val c.val = true → adj17 b.val c.val ≠ true := by
    decide
  exact key a b hab c hac hbc

/-- Non-recursive step (via `List.rec`) for searching a `(k + 1)`-clique sublist with length pruning. -/
private def hasCliqueStep (rec : List Nat → Bool) (adj : Nat → Nat → Bool) (k : Nat)
    (l : List Nat) : Bool :=
  @List.rec Nat (fun _ => Bool) false
    (fun x xs ih => if xs.length < k then false else rec (xs.filter (adj x)) || ih) l

/-- Non-recursive (via `Nat.rec`) length-pruned search for a `k`-clique sublist of `l`. -/
private def hasCliqueOf (adj : Nat → Nat → Bool) (k : Nat) : List Nat → Bool :=
  @Nat.rec (fun _ => List Nat → Bool) (fun _ => true)
    (fun k ih => hasCliqueStep ih adj k) k

private lemma sublist_filter_of_forall {α : Type*} {p : α → Bool} {s l : List α}
    (hsub : s.Sublist l) (hp : ∀ x ∈ s, p x = true) : s.Sublist (l.filter p) := by
  induction hsub with
  | slnil => simp
  | cons a _ ih =>
    rw [List.filter_cons]
    split
    · exact List.Sublist.cons a (ih hp)
    · exact ih hp
  | cons_cons a _ ih =>
    have ha : p a = true := hp a List.mem_cons_self
    rw [List.filter_cons, ha]
    exact List.Sublist.cons_cons a (ih fun x hx => hp x (List.mem_cons_of_mem a hx))

private lemma hasCliqueStep_eq_true_of_sublist {adj : Nat → Nat → Bool}
    {rec : List Nat → Bool} {k : Nat}
    (hrec : ∀ l s : List Nat, s.Sublist l → s.length = k →
      s.Pairwise (fun x y => adj x y = true) → rec l = true) :
    ∀ (l s : List Nat), s.Sublist l → s.length = k + 1 →
      s.Pairwise (fun x y => adj x y = true) →
      hasCliqueStep rec adj k l = true
  | [], s, hsub, hlen, _ => by
    cases hsub
    simp at hlen
  | x :: xs, s, hsub, hlen, hpw => by
    have hle : ¬ xs.length < k := by
      have h1 := hsub.length_le
      simp only [List.length_cons] at h1
      omega
    cases hsub with
    | cons _ hsub' =>
      have ih := hasCliqueStep_eq_true_of_sublist hrec xs s hsub' hlen hpw
      change (if xs.length < k then false
        else rec (xs.filter (adj x)) || hasCliqueStep rec adj k xs) = true
      simp [hle, ih]
    | cons_cons _ hsub' =>
      rw [List.pairwise_cons] at hpw
      have hlen' := Nat.succ.inj hlen
      have hfilt := sublist_filter_of_forall hsub' hpw.1
      have ih := hrec (xs.filter (adj x)) _ hfilt hlen' hpw.2
      change (if xs.length < k then false
        else rec (xs.filter (adj x)) || hasCliqueStep rec adj k xs) = true
      simp [hle, ih]

private lemma hasCliqueOf_eq_true_of_sublist {adj : Nat → Nat → Bool} :
    ∀ (k : Nat) (l s : List Nat), s.Sublist l → s.length = k →
      s.Pairwise (fun x y => adj x y = true) →
      hasCliqueOf adj k l = true
  | 0, _, _, _, _, _ => rfl
  | k + 1, l, s, hsub, hlen, hpw =>
    hasCliqueStep_eq_true_of_sublist (hasCliqueOf_eq_true_of_sublist k) l s hsub hlen hpw

private lemma sublist_of_pairwise_lt {s l : List Nat}
    (hs : s.Pairwise (· < ·)) (hl : l.Pairwise (· < ·))
    (hmem : ∀ x ∈ s, x ∈ l) : s.Sublist l := by
  induction l generalizing s with
  | nil =>
    cases s with
    | nil => exact List.Sublist.slnil
    | cons a _ => exact absurd (hmem a List.mem_cons_self) (by simp)
  | cons x xs ih =>
    rw [List.pairwise_cons] at hl
    cases s with
    | nil => exact List.nil_sublist _
    | cons a as =>
      rw [List.pairwise_cons] at hs
      have ha := hmem a List.mem_cons_self
      rcases List.mem_cons.mp ha with rfl | haxs
      · refine List.Sublist.cons_cons a (ih hs.2 hl.2 ?_)
        intro y hy
        have hy' := hmem y (List.mem_cons_of_mem a hy)
        rcases List.mem_cons.mp hy' with rfl | hyxs
        · exact absurd (hs.1 y hy) (lt_irrefl _)
        · exact hyxs
      · refine List.Sublist.cons x (ih (List.pairwise_cons.mpr hs) hl.2 ?_)
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hyas
        · exact haxs
        · have hy' := hmem y (List.mem_cons_of_mem a hyas)
          rcases List.mem_cons.mp hy' with hyx | hyxs
          · have hxa : x < a := hl.1 a haxs
            have hay : a < y := hs.1 y hyas
            omega
          · exact hyxs

private def verts17 : List Nat :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]

private lemma verts17_pairwise_lt : verts17.Pairwise (· < ·) := by decide

private lemma mem_verts17 (x : Fin 17) : x.val ∈ verts17 := by
  revert x
  decide

private lemma graph17_no_indep6 : hasCliqueOf nonAdj17 6 verts17 = false := by decide

theorem graph17_compl_cliqueFree : (graph17ᶜ).CliqueFree 6 := by
  intro t ht
  let f := t.orderEmbOfFin ht.card_eq
  have hf_mem : ∀ i : Fin 6, f i ∈ t := fun i => Finset.orderEmbOfFin_mem t ht.card_eq i
  have hf_lt : ∀ i j : Fin 6, i < j → (f i).val < (f j).val := fun _ _ h => f.strictMono h
  have hf_nonAdj : ∀ i j : Fin 6, i < j → nonAdj17 (f i).val (f j).val = true := by
    intro i j hij
    have hcl := (ht.isClique (hf_mem i) (hf_mem j) (f.strictMono hij).ne).2
    simp only [nonAdj17, Bool.not_eq_true']
    cases h : adj17 (f i).val (f j).val
    · rfl
    · exact absurd h hcl
  let s : List Nat := [(f 0).val, (f 1).val, (f 2).val, (f 3).val, (f 4).val, (f 5).val]
  have hs_lt : s.Pairwise (· < ·) := by
    simp only [s, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.Pairwise.nil, false_imp_iff, implies_true, and_true]
    exact ⟨⟨hf_lt 0 1 (by decide), hf_lt 0 2 (by decide), hf_lt 0 3 (by decide),
        hf_lt 0 4 (by decide), hf_lt 0 5 (by decide)⟩,
      ⟨hf_lt 1 2 (by decide), hf_lt 1 3 (by decide), hf_lt 1 4 (by decide),
        hf_lt 1 5 (by decide)⟩,
      ⟨hf_lt 2 3 (by decide), hf_lt 2 4 (by decide), hf_lt 2 5 (by decide)⟩,
      ⟨hf_lt 3 4 (by decide), hf_lt 3 5 (by decide)⟩,
      hf_lt 4 5 (by decide)⟩
  have hs_mem : ∀ n ∈ s, n ∈ verts17 := by
    intro n hn
    simp only [s, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl <;> exact mem_verts17 _
  have hs_adj : s.Pairwise (fun a b => nonAdj17 a b = true) := by
    simp only [s, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.Pairwise.nil, false_imp_iff, implies_true, and_true]
    exact ⟨⟨hf_nonAdj 0 1 (by decide), hf_nonAdj 0 2 (by decide), hf_nonAdj 0 3 (by decide),
        hf_nonAdj 0 4 (by decide), hf_nonAdj 0 5 (by decide)⟩,
      ⟨hf_nonAdj 1 2 (by decide), hf_nonAdj 1 3 (by decide), hf_nonAdj 1 4 (by decide),
        hf_nonAdj 1 5 (by decide)⟩,
      ⟨hf_nonAdj 2 3 (by decide), hf_nonAdj 2 4 (by decide), hf_nonAdj 2 5 (by decide)⟩,
      ⟨hf_nonAdj 3 4 (by decide), hf_nonAdj 3 5 (by decide)⟩,
      hf_nonAdj 4 5 (by decide)⟩
  have hsub : s.Sublist verts17 := sublist_of_pairwise_lt hs_lt verts17_pairwise_lt hs_mem
  have htrue : hasCliqueOf nonAdj17 6 verts17 = true :=
    hasCliqueOf_eq_true_of_sublist 6 verts17 s hsub rfl hs_adj
  rw [graph17_no_indep6] at htrue
  exact Bool.false_ne_true htrue

/- ## Upper bound: every graph on 18 vertices has a triangle or an independent 6-set -/

section UpperBound

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

private def nbrIn (s : Finset (Fin n)) (v : Fin n) : Finset (Fin n) :=
  s.filter (G.Adj v)

private def nonNbrIn (s : Finset (Fin n)) (v : Fin n) : Finset (Fin n) :=
  (s.erase v).filter (fun w => ¬ G.Adj v w)

private def degIn (s : Finset (Fin n)) (v : Fin n) : ℕ :=
  (nbrIn G s v).card

private def degSumIn (s : Finset (Fin n)) : ℕ :=
  ∑ v ∈ s, degIn G s v

private def NoIndep (s : Finset (Fin n)) (l : ℕ) : Prop :=
  ∀ t ⊆ s, ¬ (Gᶜ).IsNClique l t

private lemma mem_nbrIn {s : Finset (Fin n)} {v w : Fin n} :
    w ∈ nbrIn G s v ↔ w ∈ s ∧ G.Adj v w :=
  Finset.mem_filter

private lemma mem_nonNbrIn {s : Finset (Fin n)} {v w : Fin n} :
    w ∈ nonNbrIn G s v ↔ w ∈ s ∧ w ≠ v ∧ ¬ G.Adj v w := by
  simp only [nonNbrIn, Finset.mem_filter, Finset.mem_erase]
  tauto

private lemma nbrIn_subset (s : Finset (Fin n)) (v : Fin n) : nbrIn G s v ⊆ s :=
  Finset.filter_subset _ _

private lemma nonNbrIn_subset (s : Finset (Fin n)) (v : Fin n) : nonNbrIn G s v ⊆ s :=
  fun _ hw => (Finset.mem_erase.1 (Finset.mem_filter.1 hw).1).2

private lemma degIn_add_nonNbrIn_card {s : Finset (Fin n)} {v : Fin n} (hv : v ∈ s) :
    degIn G s v + (nonNbrIn G s v).card = s.card - 1 := by
  have h1 := Finset.card_filter_add_card_filter_not (s := s.erase v) (G.Adj v)
  have hN : (s.erase v).filter (G.Adj v) = nbrIn G s v := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_erase, nbrIn]
    exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨(G.ne_of_adj h.2).symm, h.1⟩, h.2⟩⟩
  rw [hN, Finset.card_erase_of_mem hv] at h1
  exact h1

private lemma sum_card_filter_adj_comm (A B : Finset (Fin n)) :
    ∑ a ∈ A, (B.filter (G.Adj a)).card = ∑ b ∈ B, (A.filter (G.Adj b)).card := by
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  by_cases h : G.Adj a b
  · simp [h, h.symm]
  · have h' : ¬ G.Adj b a := fun hba => h hba.symm
    simp [h, h']

private lemma sum_sum_nbrIn (s : Finset (Fin n)) (f : Fin n → ℕ) :
    ∑ v ∈ s, ∑ u ∈ nbrIn G s v, f u = ∑ u ∈ s, degIn G s u * f u := by
  simp_rw [nbrIn, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  have h1 : (∑ v ∈ s, if G.Adj v u then f u else 0) =
      ∑ v ∈ s, if G.Adj u v then f u else 0 := by
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases h : G.Adj v u
    · simp [h, h.symm]
    · have h' : ¬ G.Adj u v := fun huv => h huv.symm
      simp [h, h']
  rw [h1, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  rfl

omit [DecidableRel G.Adj] in
private lemma tri_false (hG : G.CliqueFree 3) {a b c : Fin n}
    (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c) : False :=
  hG {a, b, c} (SimpleGraph.is3Clique_triple_iff.2 ⟨hab, hac, hbc⟩)

/-- Fundamental degree-sum identity in a triangle-free graph:
`degSum(M(v)) + 2 * ∑_{u ∈ N(v)} d(u) = degSum(s)`. -/
private lemma degSumIn_nonNbrIn_add (hG : G.CliqueFree 3) {s : Finset (Fin n)} {v : Fin n}
    (hv : v ∈ s) :
    degSumIn G (nonNbrIn G s v) + 2 * ∑ u ∈ nbrIn G s v, degIn G s u = degSumIn G s := by
  let N := nbrIn G s v
  let M := nonNbrIn G s v
  have hdisj : Disjoint N M := by
    rw [Finset.disjoint_left]
    intro x hxN hxM
    exact (mem_nonNbrIn G).1 hxM |>.2.2 ((mem_nbrIn G).1 hxN).2
  have hunion : N ∪ M = s.erase v := by
    ext x
    simp only [Finset.mem_union, Finset.mem_erase, N, M, mem_nbrIn, mem_nonNbrIn]
    constructor
    · rintro (⟨hxs, hadj⟩ | ⟨hxs, hne, _⟩)
      · exact ⟨(G.ne_of_adj hadj).symm, hxs⟩
      · exact ⟨hne, hxs⟩
    · rintro ⟨hne, hxs⟩
      by_cases hadj : G.Adj v x
      · exact Or.inl ⟨hxs, hadj⟩
      · exact Or.inr ⟨hxs, hne, hadj⟩
  have hsplit : degSumIn G s =
      degIn G s v + (∑ u ∈ N, degIn G s u) + ∑ w ∈ M, degIn G s w := by
    unfold degSumIn
    rw [← Finset.add_sum_erase s _ hv, ← hunion, Finset.sum_union hdisj, add_assoc]
  have hM : ∑ w ∈ M, degIn G s w = degSumIn G M + ∑ w ∈ M, (N.filter (G.Adj w)).card := by
    unfold degSumIn
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w hw => ?_
    have hwM := (mem_nonNbrIn G).1 hw
    have hdisj' : Disjoint (nbrIn G M w) (N.filter (G.Adj w)) :=
      hdisj.symm.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have heq : nbrIn G s w = nbrIn G M w ∪ N.filter (G.Adj w) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter, mem_nbrIn, N, M, mem_nonNbrIn]
      constructor
      · rintro ⟨hxs, hwx⟩
        have hxv : x ≠ v := fun h => hwM.2.2 (h ▸ hwx.symm)
        by_cases hvx : G.Adj v x
        · exact Or.inr ⟨⟨hxs, hvx⟩, hwx⟩
        · exact Or.inl ⟨⟨hxs, hxv, hvx⟩, hwx⟩
      · rintro (⟨⟨hxs, _, _⟩, hwx⟩ | ⟨⟨hxs, _⟩, hwx⟩) <;> exact ⟨hxs, hwx⟩
    unfold degIn
    rw [heq, Finset.card_union_of_disjoint hdisj']
  have hcomm : ∑ w ∈ M, (N.filter (G.Adj w)).card = ∑ u ∈ N, (M.filter (G.Adj u)).card :=
    sum_card_filter_adj_comm G M N
  have hN : ∑ u ∈ N, degIn G s u = (∑ u ∈ N, (M.filter (G.Adj u)).card) + degIn G s v := by
    have hdegN : ∀ u ∈ N, degIn G s u = (M.filter (G.Adj u)).card + 1 := by
      intro u hu
      have huN := (mem_nbrIn G).1 hu
      have hvnot : v ∉ M.filter (G.Adj u) := fun h =>
        ((mem_nonNbrIn G).1 (Finset.mem_filter.1 h).1).2.1 rfl
      have heq : nbrIn G s u = insert v (M.filter (G.Adj u)) := by
        ext x
        simp only [Finset.mem_insert, Finset.mem_filter, mem_nbrIn, M, mem_nonNbrIn]
        constructor
        · rintro ⟨hxs, hux⟩
          by_cases hxv : x = v
          · exact Or.inl hxv
          · refine Or.inr ⟨⟨hxs, hxv, fun hvx => tri_false G hG huN.2 hvx hux⟩, hux⟩
        · rintro (rfl | ⟨⟨hxs, _, _⟩, hux⟩)
          · exact ⟨hv, huN.2.symm⟩
          · exact ⟨hxs, hux⟩
      unfold degIn
      rw [heq, Finset.card_insert_of_notMem hvnot]
    rw [Finset.sum_congr rfl hdegN, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
    rfl
  change degSumIn G M + 2 * ∑ u ∈ N, degIn G s u = degSumIn G s
  omega

/-- Summed triangle-free identity over all vertices of `s`. -/
private lemma sum_degSumIn_nonNbrIn (hG : G.CliqueFree 3) (s : Finset (Fin n)) :
    ∑ v ∈ s, degSumIn G (nonNbrIn G s v) + 2 * ∑ u ∈ s, degIn G s u * degIn G s u =
      s.card * degSumIn G s := by
  have h1 : ∑ v ∈ s, (degSumIn G (nonNbrIn G s v) + 2 * ∑ u ∈ nbrIn G s v, degIn G s u) =
      ∑ _v ∈ s, degSumIn G s :=
    Finset.sum_congr rfl fun v hv => degSumIn_nonNbrIn_add G hG hv
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_sum_nbrIn, Finset.sum_const, smul_eq_mul] at h1
  exact h1

private lemma noIndep_nonNbrIn {s : Finset (Fin n)} {v : Fin n} {l : ℕ}
    (hs : NoIndep G s (l + 1)) (hv : v ∈ s) : NoIndep G (nonNbrIn G s v) l := by
  intro t ht hcl
  apply hs (insert v t)
  · intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hxt
    · exact hv
    · exact nonNbrIn_subset G s v (ht hxt)
  · refine SimpleGraph.IsNClique.insert hcl ?_
    intro w hw
    have hwM := (mem_nonNbrIn G).1 (ht hw)
    rw [SimpleGraph.compl_adj]
    exact ⟨hwM.2.1.symm, hwM.2.2⟩

private lemma degIn_lt_of_noIndep (hG : G.CliqueFree 3) {s : Finset (Fin n)} {v : Fin n} {l : ℕ}
    (hs : NoIndep G s l) : degIn G s v < l := by
  by_contra hlt
  have hge : l ≤ (nbrIn G s v).card := by unfold degIn at hlt; omega
  obtain ⟨t, htN, htcard⟩ := Finset.exists_subset_card_eq hge
  apply hs t (htN.trans (nbrIn_subset G s v))
  refine (SimpleGraph.isNClique_iff _).2 ⟨?_, htcard⟩
  intro x hx y hy hxy
  rw [SimpleGraph.compl_adj]
  exact ⟨hxy, fun hxy' =>
    tri_false G hG ((mem_nbrIn G).1 (htN hx)).2 ((mem_nbrIn G).1 (htN hy)).2 hxy'⟩

omit [DecidableRel G.Adj] in
private lemma card_lt_of_isGraphRamsey {m l : ℕ} (hm : IsGraphRamsey m 3 l)
    (hG : G.CliqueFree 3) {s : Finset (Fin n)} (hs : NoIndep G s l) : s.card < m := by
  by_contra hlt
  obtain ⟨t, hts, htcard⟩ := Finset.exists_subset_card_eq (by omega : m ≤ s.card)
  let e : Fin m ↪ Fin n := (t.orderEmbOfFin htcard).toEmbedding
  let H : SimpleGraph (Fin m) := G.comap e
  apply hm H
  refine ⟨hG.comap (SimpleGraph.Embedding.comap e G).isContained, ?_⟩
  intro u hu
  apply hs (u.map e)
  · intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.1 hx
    exact hts (Finset.orderEmbOfFin_mem t htcard i)
  · refine (SimpleGraph.isNClique_iff _).2 ⟨?_, by rw [Finset.card_map, hu.card_eq]⟩
    intro x hx y hy hxy
    simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at hx hy
    obtain ⟨i, hi, rfl⟩ := hx
    obtain ⟨j, hj, rfl⟩ := hy
    have hij : i ≠ j := fun h => hxy (h ▸ rfl)
    have hcl := hu.isClique hi hj hij
    rw [SimpleGraph.compl_adj] at hcl ⊢
    exact ⟨hxy, hcl.2⟩

private lemma degIn_ge_of_isGraphRamsey {m l : ℕ} (hm : IsGraphRamsey m 3 l)
    (hG : G.CliqueFree 3) {s : Finset (Fin n)} {v : Fin n}
    (hs : NoIndep G s (l + 1)) (hv : v ∈ s) : s.card ≤ degIn G s v + m := by
  have h1 : (nonNbrIn G s v).card < m :=
    card_lt_of_isGraphRamsey G hm hG (noIndep_nonNbrIn G hs hv)
  have h2 := degIn_add_nonNbrIn_card G hv
  omega

/-- Every `(3, 3, 4)` subset has degree sum at least 4. -/
private lemma degSumIn_3_3_4 (hG : G.CliqueFree 3) {s : Finset (Fin n)}
    (hs : NoIndep G s 3) (hcard : s.card = 4) : 4 ≤ degSumIn G s := by
  have hdeg : ∀ v ∈ s, 1 ≤ degIn G s v := by
    intro v hv
    have hge := degIn_ge_of_isGraphRamsey G (OpenProofs.Lib.isGraphRamsey_two_right 3) hG hs hv
    omega
  calc 4 = ∑ _v ∈ s, 1 := by simp [hcard]
    _ ≤ ∑ v ∈ s, degIn G s v := Finset.sum_le_sum hdeg

/-- Every `(3, 3, 5)` subset is 2-regular and hence has degree sum 10. -/
private lemma degSumIn_3_3_5 (hG : G.CliqueFree 3) {s : Finset (Fin n)}
    (hs : NoIndep G s 3) (hcard : s.card = 5) : degSumIn G s = 10 := by
  have hdeg : ∀ v ∈ s, degIn G s v = 2 := by
    intro v hv
    have hlt := degIn_lt_of_noIndep G hG hs (v := v)
    have hge := degIn_ge_of_isGraphRamsey G (OpenProofs.Lib.isGraphRamsey_two_right 3) hG hs hv
    omega
  unfold degSumIn
  rw [Finset.sum_congr rfl hdeg]
  simp [hcard]

/-- Every `(3, 4, 7)` subset has degree sum at least 12; if it equals 12, it contains an edge
whose endpoints both have degree 1 inside the subset. -/
private lemma degSumIn_3_4_7 (hG : G.CliqueFree 3) {s : Finset (Fin n)}
    (hs : NoIndep G s 4) (hcard : s.card = 7) :
    12 ≤ degSumIn G s ∧
      (degSumIn G s = 12 →
        ∃ x ∈ s, ∃ y ∈ s, G.Adj x y ∧ degIn G s x = 1 ∧ degIn G s y = 1) := by
  have hge1 : ∀ v ∈ s, 1 ≤ degIn G s v := by
    intro v hv
    have h := degIn_ge_of_isGraphRamsey G OpenProofs.Lib.isGraphRamsey_3_3 hG hs hv
    omega
  by_cases hall : ∀ v ∈ s, 2 ≤ degIn G s v
  · have h14 : 14 ≤ degSumIn G s := by
      calc 14 = ∑ _v ∈ s, 2 := by simp [hcard]
        _ ≤ ∑ v ∈ s, degIn G s v := Finset.sum_le_sum hall
    exact ⟨by omega, fun heq => by omega⟩
  · push Not at hall
    obtain ⟨x, hx, hdx_lt⟩ := hall
    have hdx1 : degIn G s x = 1 := by have := hge1 x hx; omega
    obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.1 hdx1
    have hy_mem : y ∈ nbrIn G s x := by rw [hy_eq]; exact Finset.mem_singleton_self y
    have hy := (mem_nbrIn G).1 hy_mem
    have hMx_card : (nonNbrIn G s x).card = 5 := by
      have := degIn_add_nonNbrIn_card G hx; omega
    have hMx_sum : degSumIn G (nonNbrIn G s x) = 10 :=
      degSumIn_3_3_5 G hG (noIndep_nonNbrIn G hs hx) hMx_card
    have hid := degSumIn_nonNbrIn_add G hG hx
    have hsumN : ∑ u ∈ nbrIn G s x, degIn G s u = degIn G s y := by
      rw [hy_eq, Finset.sum_singleton]
    rw [hMx_sum, hsumN] at hid
    have hdy1 := hge1 y hy.1
    refine ⟨by omega, fun heq => ⟨x, hx, y, hy.1, hy.2, hdx1, by omega⟩⟩

/-- Every `(3, 4, 8)` subset has degree sum at least 20. -/
private lemma degSumIn_3_4_8 (hG : G.CliqueFree 3) {s : Finset (Fin n)}
    (hs : NoIndep G s 4) (hcard : s.card = 8) : 20 ≤ degSumIn G s := by
  have hdeg : ∀ v ∈ s, 2 ≤ degIn G s v ∧ degIn G s v ≤ 3 := by
    intro v hv
    have hlt := degIn_lt_of_noIndep G hG hs (v := v)
    have hge := degIn_ge_of_isGraphRamsey G OpenProofs.Lib.isGraphRamsey_3_3 hG hs hv
    omega
  have hM : ∀ v ∈ s, 22 ≤ degSumIn G (nonNbrIn G s v) + 6 * degIn G s v := by
    intro v hv
    have hdv := hdeg v hv
    have hMc := degIn_add_nonNbrIn_card G hv
    have hMni := noIndep_nonNbrIn G hs hv
    by_cases h2 : degIn G s v = 2
    · have := degSumIn_3_3_5 G hG hMni (by omega)
      omega
    · have h3 : degIn G s v = 3 := by omega
      have := degSumIn_3_3_4 G hG hMni (by omega)
      omega
  have hQ : ∀ v ∈ s, degIn G s v * degIn G s v + 6 = 5 * degIn G s v := by
    intro v hv
    have hdv := hdeg v hv
    have : degIn G s v = 2 ∨ degIn G s v = 3 := by omega
    rcases this with h | h <;> simp [h]
  have hsumM : 8 * 22 ≤
      ∑ v ∈ s, degSumIn G (nonNbrIn G s v) + 6 * degSumIn G s := by
    calc 8 * 22 = ∑ _v ∈ s, 22 := by simp [hcard]
      _ ≤ ∑ v ∈ s, (degSumIn G (nonNbrIn G s v) + 6 * degIn G s v) := Finset.sum_le_sum hM
      _ = ∑ v ∈ s, degSumIn G (nonNbrIn G s v) + 6 * degSumIn G s := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]; rfl
  have hsumQ : (∑ v ∈ s, degIn G s v * degIn G s v) + 8 * 6 = 5 * degSumIn G s := by
    have h1 := Finset.sum_congr rfl hQ
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hcard, ← Finset.mul_sum] at h1
    exact h1
  have hid := sum_degSumIn_nonNbrIn G hG s
  rw [hcard] at hid
  omega

/-- Every `(3, 5, 12)` subset has degree sum at least 40; if it equals 40, then every vertex
attains `degSum(M(v)) + 8 * d(v) = 44`. -/
private lemma degSumIn_3_5_12 (hG : G.CliqueFree 3) {s : Finset (Fin n)}
    (hs : NoIndep G s 5) (hcard : s.card = 12) :
    40 ≤ degSumIn G s ∧
      (degSumIn G s = 40 →
        ∀ v ∈ s, degSumIn G (nonNbrIn G s v) + 8 * degIn G s v = 44) := by
  have hdeg : ∀ v ∈ s, 3 ≤ degIn G s v ∧ degIn G s v ≤ 4 := by
    intro v hv
    have hlt := degIn_lt_of_noIndep G hG hs (v := v)
    have hge := degIn_ge_of_isGraphRamsey G OpenProofs.Lib.isGraphRamsey_3_4 hG hs hv
    omega
  have hM : ∀ v ∈ s, 44 ≤ degSumIn G (nonNbrIn G s v) + 8 * degIn G s v := by
    intro v hv
    have hdv := hdeg v hv
    have hMc := degIn_add_nonNbrIn_card G hv
    have hMni := noIndep_nonNbrIn G hs hv
    by_cases h3 : degIn G s v = 3
    · have := degSumIn_3_4_8 G hG hMni (by omega)
      omega
    · have h4 : degIn G s v = 4 := by omega
      have := (degSumIn_3_4_7 G hG hMni (by omega)).1
      omega
  have hQ : ∀ v ∈ s, degIn G s v * degIn G s v + 12 = 7 * degIn G s v := by
    intro v hv
    have hdv := hdeg v hv
    have : degIn G s v = 3 ∨ degIn G s v = 4 := by omega
    rcases this with h | h <;> simp [h]
  have hsumM : 12 * 44 ≤
      ∑ v ∈ s, degSumIn G (nonNbrIn G s v) + 8 * degSumIn G s := by
    calc 12 * 44 = ∑ _v ∈ s, 44 := by simp [hcard]
      _ ≤ ∑ v ∈ s, (degSumIn G (nonNbrIn G s v) + 8 * degIn G s v) := Finset.sum_le_sum hM
      _ = ∑ v ∈ s, degSumIn G (nonNbrIn G s v) + 8 * degSumIn G s := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]; rfl
  have hsumQ : (∑ v ∈ s, degIn G s v * degIn G s v) + 12 * 12 = 7 * degSumIn G s := by
    have h1 := Finset.sum_congr rfl hQ
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hcard, ← Finset.mul_sum] at h1
    exact h1
  have hid := sum_degSumIn_nonNbrIn G hG s
  rw [hcard] at hid
  refine ⟨by omega, fun h40 => ?_⟩
  have heq_sum : ∑ _v ∈ s, 44 =
      ∑ v ∈ s, (degSumIn G (nonNbrIn G s v) + 8 * degIn G s v) := by
    have hL : ∑ _v ∈ s, 44 = 12 * 44 := by simp [hcard]
    have hR : ∑ v ∈ s, (degSumIn G (nonNbrIn G s v) + 8 * degIn G s v) =
        ∑ v ∈ s, degSumIn G (nonNbrIn G s v) + 8 * degSumIn G s := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]; rfl
    omega
  intro v hv
  exact ((Finset.sum_eq_sum_iff_of_le hM).1 heq_sum v hv).symm

/-- Every `(3, 5, 13)` subset is 4-regular and hence has degree sum 52. -/
private lemma degSumIn_3_5_13 (hG : G.CliqueFree 3) {s : Finset (Fin n)}
    (hs : NoIndep G s 5) (hcard : s.card = 13) : degSumIn G s = 52 := by
  have hdeg : ∀ v ∈ s, degIn G s v = 4 := by
    intro v hv
    have hlt := degIn_lt_of_noIndep G hG hs (v := v)
    have hge := degIn_ge_of_isGraphRamsey G OpenProofs.Lib.isGraphRamsey_3_4 hG hs hv
    omega
  unfold degSumIn
  rw [Finset.sum_congr rfl hdeg]
  simp [hcard]

end UpperBound

/-- Upper bound `R(3, 6) ≤ 18`: every graph on 18 vertices has a triangle or an independent 6-set. -/
theorem eighteen_forces_triangle_or_indep_six : IsGraphRamsey 18 3 6 := by
  classical
  rintro G ⟨hG, hGc⟩
  let U : Finset (Fin 18) := Finset.univ
  have hUcard : U.card = 18 := by simp [U]
  have hUni : NoIndep G U 6 := fun t _ ht => hGc t ht
  -- Every vertex has degree 4 or 5.
  have hdeg : ∀ v ∈ U, 4 ≤ degIn G U v ∧ degIn G U v ≤ 5 := by
    intro v hv
    have hlt := degIn_lt_of_noIndep G hG hUni (v := v)
    have hge := degIn_ge_of_isGraphRamsey G OpenProofs.Lib.isGraphRamsey_3_5 hG hUni hv
    omega
  -- For every vertex v, degSum(M(v)) + 12 * d(v) ≥ 100.
  have hM : ∀ v ∈ U, 100 ≤ degSumIn G (nonNbrIn G U v) + 12 * degIn G U v := by
    intro v hv
    have hdv := hdeg v hv
    have hMc := degIn_add_nonNbrIn_card G hv
    have hMni := noIndep_nonNbrIn G hUni hv
    by_cases h4 : degIn G U v = 4
    · have := degSumIn_3_5_13 G hG hMni (by omega)
      omega
    · have h5 : degIn G U v = 5 := by omega
      have := (degSumIn_3_5_12 G hG hMni (by omega)).1
      omega
  have hQ : ∀ v ∈ U, degIn G U v * degIn G U v + 20 = 9 * degIn G U v := by
    intro v hv
    have hdv := hdeg v hv
    have : degIn G U v = 4 ∨ degIn G U v = 5 := by omega
    rcases this with h | h <;> simp [h]
  have hsumM : 18 * 100 ≤
      ∑ v ∈ U, degSumIn G (nonNbrIn G U v) + 12 * degSumIn G U := by
    calc 18 * 100 = ∑ _v ∈ U, 100 := by simp [hUcard]
      _ ≤ ∑ v ∈ U, (degSumIn G (nonNbrIn G U v) + 12 * degIn G U v) := Finset.sum_le_sum hM
      _ = ∑ v ∈ U, degSumIn G (nonNbrIn G U v) + 12 * degSumIn G U := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]; rfl
  have hsumQ : (∑ v ∈ U, degIn G U v * degIn G U v) + 18 * 20 = 9 * degSumIn G U := by
    have h1 := Finset.sum_congr rfl hQ
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hUcard, ← Finset.mul_sum] at h1
    exact h1
  have hid := sum_degSumIn_nonNbrIn G hG U
  rw [hUcard] at hid
  have hsum_le90 : degSumIn G U ≤ 90 := by
    calc degSumIn G U = ∑ v ∈ U, degIn G U v := rfl
      _ ≤ ∑ _v ∈ U, 5 := Finset.sum_le_sum fun v hv => (hdeg v hv).2
      _ = 90 := by simp [hUcard]
  have hsum90 : degSumIn G U = 90 := by omega
  -- Hence G is 5-regular and every non-neighborhood has degree sum 40.
  have hdeg5 : ∀ v ∈ U, degIn G U v = 5 := by
    have heq : ∑ v ∈ U, degIn G U v = ∑ _v ∈ U, 5 := by
      have h90 : ∑ _v ∈ U, 5 = 90 := by simp [hUcard]
      exact hsum90.trans h90.symm
    exact (Finset.sum_eq_sum_iff_of_le fun v hv => (hdeg v hv).2).1 heq
  have hM40 : ∀ v ∈ U, degSumIn G (nonNbrIn G U v) = 40 := by
    have heq : ∑ _v ∈ U, 100 =
        ∑ v ∈ U, (degSumIn G (nonNbrIn G U v) + 12 * degIn G U v) := by
      have hL : ∑ _v ∈ U, 100 = 18 * 100 := by simp [hUcard]
      have hR : ∑ v ∈ U, (degSumIn G (nonNbrIn G U v) + 12 * degIn G U v) =
          ∑ v ∈ U, degSumIn G (nonNbrIn G U v) + 12 * degSumIn G U := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]; rfl
      omega
    intro v hv
    have h1 := ((Finset.sum_eq_sum_iff_of_le hM).1 heq v hv).symm
    have h5 := hdeg5 v hv
    omega
  -- Any two distinct non-adjacent vertices have at most 2 common neighbors in G.
  have hcn_le2 : ∀ a b : Fin 18, a ≠ b → ¬ G.Adj a b →
      (nbrIn G U a ∩ nbrIn G U b).card ≤ 2 := by
    intro a b hab hnab
    let Ma := nonNbrIn G U a
    have haU : a ∈ U := Finset.mem_univ a
    have hbU : b ∈ U := Finset.mem_univ b
    have hbMa : b ∈ Ma := (mem_nonNbrIn G).2 ⟨hbU, hab.symm, hnab⟩
    have hMacard : Ma.card = 12 := by
      have h1 : degIn G U a + Ma.card = U.card - 1 := degIn_add_nonNbrIn_card G haU
      have h2 := hdeg5 a haU
      omega
    have hMani : NoIndep G Ma 5 := noIndep_nonNbrIn G hUni haU
    have hdbMa : 3 ≤ degIn G Ma b := by
      have := degIn_ge_of_isGraphRamsey G OpenProofs.Lib.isGraphRamsey_3_4 hG hMani hbMa
      omega
    have hdisj : Disjoint (nbrIn G U a ∩ nbrIn G U b) (nbrIn G Ma b) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      have hza := ((mem_nbrIn G).1 (Finset.mem_inter.1 hz1).1).2
      have hzMa := (mem_nonNbrIn G).1 ((mem_nbrIn G).1 hz2).1
      exact hzMa.2.2 hza
    have hunion : (nbrIn G U a ∩ nbrIn G U b) ∪ nbrIn G Ma b = nbrIn G U b := by
      ext z
      simp only [Finset.mem_union, Finset.mem_inter, mem_nbrIn, Ma, mem_nonNbrIn]
      constructor
      · rintro (⟨_, hzU, hbz⟩ | ⟨⟨hzU, _, _⟩, hbz⟩) <;> exact ⟨hzU, hbz⟩
      · rintro ⟨hzU, hbz⟩
        have hza_ne : z ≠ a := fun h => hnab (h ▸ hbz.symm)
        by_cases haz : G.Adj a z
        · exact Or.inl ⟨⟨hzU, haz⟩, ⟨hzU, hbz⟩⟩
        · exact Or.inr ⟨⟨hzU, hza_ne, haz⟩, hbz⟩
    have hcard_eq : (nbrIn G U a ∩ nbrIn G U b).card + degIn G Ma b = degIn G U b := by
      unfold degIn
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hdb5 := hdeg5 b hbU
    omega
  -- Fix v = 0 and consider its 12-vertex non-neighborhood H.
  let v : Fin 18 := 0
  have hvU : v ∈ U := Finset.mem_univ v
  let H := nonNbrIn G U v
  have hHcard : H.card = 12 := by
    have h1 : degIn G U v + H.card = U.card - 1 := degIn_add_nonNbrIn_card G hvU
    have h2 := hdeg5 v hvU
    omega
  have hHni : NoIndep G H 5 := noIndep_nonNbrIn G hUni hvU
  have hHsum : degSumIn G H = 40 := hM40 v hvU
  have hHdeg : ∀ w ∈ H, 3 ≤ degIn G H w ∧ degIn G H w ≤ 4 := by
    intro w hw
    have hlt := degIn_lt_of_noIndep G hG hHni (v := w)
    have hge := degIn_ge_of_isGraphRamsey G OpenProofs.Lib.isGraphRamsey_3_4 hG hHni hw
    omega
  -- Pick a vertex w₀ ∈ H with deg_H(w₀) = 4.
  have hex_w0 : ∃ w₀ ∈ H, degIn G H w₀ = 4 := by
    by_contra hall
    push Not at hall
    have hle36 : degSumIn G H ≤ 36 := by
      calc degSumIn G H = ∑ w ∈ H, degIn G H w := rfl
        _ ≤ ∑ _w ∈ H, 3 := Finset.sum_le_sum fun w hw => by
          have := hHdeg w hw; have := hall w hw; omega
        _ = 36 := by simp [hHcard]
    omega
  obtain ⟨w₀, hw0H, hdw0H⟩ := hex_w0
  have hw0U : w₀ ∈ U := Finset.mem_univ w₀
  have hw0_nv : w₀ ≠ v ∧ ¬ G.Adj v w₀ := ((mem_nonNbrIn G).1 hw0H).2
  -- Its 7-vertex non-neighborhood L in H has degree sum 12, hence an isolated edge {x, y}.
  let L := nonNbrIn G H w₀
  have hLcard : L.card = 7 := by
    have h1 : degIn G H w₀ + L.card = H.card - 1 := degIn_add_nonNbrIn_card G hw0H
    omega
  have hLni : NoIndep G L 4 := noIndep_nonNbrIn G hHni hw0H
  have hLsum : degSumIn G L = 12 := by
    have h1 : degSumIn G L + 8 * degIn G H w₀ = 44 :=
      (degSumIn_3_5_12 G hG hHni hHcard).2 hHsum w₀ hw0H
    omega
  obtain ⟨x, hxL, y, hyL, hxy, hdxL, hdyL⟩ := (degSumIn_3_4_7 G hG hLni hLcard).2 hLsum
  -- Since deg_G(w₀) = 5 and deg_H(w₀) = 4, w₀ has a neighbor u₀ outside H, which lies in N_G(v).
  have hsub_w0 : nbrIn G H w₀ ⊆ nbrIn G U w₀ :=
    fun z hz => (mem_nbrIn G).2 ⟨Finset.mem_univ z, ((mem_nbrIn G).1 hz).2⟩
  have hex_u0 : ∃ u₀ ∈ nbrIn G U w₀, u₀ ∉ nbrIn G H w₀ := by
    by_contra h
    push Not at h
    have heq : nbrIn G U w₀ = nbrIn G H w₀ := Finset.Subset.antisymm h hsub_w0
    have h5 : (nbrIn G U w₀).card = 5 := hdeg5 w₀ hw0U
    have h4 : (nbrIn G H w₀).card = 4 := hdw0H
    rw [heq] at h5
    omega
  obtain ⟨u₀, hu0N, hu0notH⟩ := hex_u0
  have hu0_adj_w0 : G.Adj w₀ u₀ := ((mem_nbrIn G).1 hu0N).2
  have hu0_not_in_H : u₀ ∉ H := fun h => hu0notH ((mem_nbrIn G).2 ⟨h, hu0_adj_w0⟩)
  have hu0_ne_v : u₀ ≠ v := fun h => hw0_nv.2 (h ▸ hu0_adj_w0.symm)
  have hu0_adj_v : G.Adj v u₀ := by
    by_contra hnv
    exact hu0_not_in_H ((mem_nonNbrIn G).2 ⟨Finset.mem_univ u₀, hu0_ne_v, hnv⟩)
  -- The remaining 3 neighbors S of u₀ lie in L and form an independent 3-set.
  let S : Finset (Fin 18) := ((nbrIn G U u₀).erase v).erase w₀
  have hv_in_Nu0 : v ∈ nbrIn G U u₀ := (mem_nbrIn G).2 ⟨hvU, hu0_adj_v.symm⟩
  have hw0_in_Nu0 : w₀ ∈ nbrIn G U u₀ := (mem_nbrIn G).2 ⟨hw0U, hu0_adj_w0.symm⟩
  have hScard : S.card = 3 := by
    have h1 : w₀ ∈ (nbrIn G U u₀).erase v := Finset.mem_erase.2 ⟨hw0_nv.1, hw0_in_Nu0⟩
    have h2 : (nbrIn G U u₀).card = 5 := hdeg5 u₀ (Finset.mem_univ u₀)
    dsimp only [S]
    rw [Finset.card_erase_of_mem h1, Finset.card_erase_of_mem hv_in_Nu0, h2]
  have hS_sub_L : S ⊆ L := by
    intro z hz
    have hzw0 : z ≠ w₀ := (Finset.mem_erase.1 hz).1
    have h1 := Finset.mem_erase.1 (Finset.mem_erase.1 hz).2
    have hzv : z ≠ v := h1.1
    have hu0z : G.Adj u₀ z := ((mem_nbrIn G).1 h1.2).2
    have hnvz : ¬ G.Adj v z := fun h => tri_false G hG hu0_adj_v h hu0z
    have hnw0z : ¬ G.Adj w₀ z := fun h => tri_false G hG hu0_adj_w0 h hu0z
    have hzH : z ∈ H := (mem_nonNbrIn G).2 ⟨Finset.mem_univ z, hzv, hnvz⟩
    exact (mem_nonNbrIn G).2 ⟨hzH, hzw0, hnw0z⟩
  -- Any vertex z ∈ L with deg_L(z) = 1 cannot lie in S (else w₀ and z have ≥ 3 common neighbors).
  have hnot_in_S : ∀ z ∈ L, degIn G L z = 1 → z ∉ S := by
    intro z hzL hdzL hzS
    have hzM := (mem_nonNbrIn G).1 hzL
    have hzH : z ∈ H := hzM.1
    have hzw0 : z ≠ w₀ := hzM.2.1
    have hnw0z : ¬ G.Adj w₀ z := hzM.2.2
    have hdzH : 3 ≤ degIn G H z := (hHdeg z hzH).1
    have hu0z : G.Adj u₀ z :=
      ((mem_nbrIn G).1 (Finset.mem_erase.1 (Finset.mem_erase.1 hzS).2).2).2
    -- Neighbors of z in H split disjointly into (N_H(w₀) ∩ N_H(z)) and N_L(z).
    have hdisj : Disjoint (nbrIn G H w₀ ∩ nbrIn G H z) (nbrIn G L z) := by
      rw [Finset.disjoint_left]
      intro a ha1 ha2
      have haw0 := ((mem_nbrIn G).1 (Finset.mem_inter.1 ha1).1).2
      have haL := (mem_nonNbrIn G).1 ((mem_nbrIn G).1 ha2).1
      exact haL.2.2 haw0
    have hunion : (nbrIn G H w₀ ∩ nbrIn G H z) ∪ nbrIn G L z = nbrIn G H z := by
      ext a
      simp only [Finset.mem_union, Finset.mem_inter, mem_nbrIn, L, mem_nonNbrIn]
      constructor
      · rintro (⟨_, haH, hza⟩ | ⟨⟨haH, _, _⟩, hza⟩) <;> exact ⟨haH, hza⟩
      · rintro ⟨haH, hza⟩
        have haw0_ne : a ≠ w₀ := fun h => hnw0z (h ▸ hza.symm)
        by_cases haw0 : G.Adj w₀ a
        · exact Or.inl ⟨⟨haH, haw0⟩, ⟨haH, hza⟩⟩
        · exact Or.inr ⟨⟨haH, haw0_ne, haw0⟩, hza⟩
    have hcnH : 2 ≤ (nbrIn G H w₀ ∩ nbrIn G H z).card := by
      have hcard_eq : (nbrIn G H w₀ ∩ nbrIn G H z).card + degIn G L z = degIn G H z := by
        unfold degIn
        rw [← Finset.card_union_of_disjoint hdisj, hunion]
      omega
    -- u₀ is an extra common neighbor of w₀ and z outside H.
    have hu0_cn : u₀ ∈ nbrIn G U w₀ ∩ nbrIn G U z :=
      Finset.mem_inter.2 ⟨hu0N, (mem_nbrIn G).2 ⟨Finset.mem_univ u₀, hu0z.symm⟩⟩
    have hsub_cn : nbrIn G H w₀ ∩ nbrIn G H z ⊆ (nbrIn G U w₀ ∩ nbrIn G U z).erase u₀ := by
      intro a ha
      have ha1 := (mem_nbrIn G).1 (Finset.mem_inter.1 ha).1
      have ha2 := (mem_nbrIn G).1 (Finset.mem_inter.1 ha).2
      refine Finset.mem_erase.2 ⟨fun h => hu0_not_in_H (h ▸ ha1.1), Finset.mem_inter.2 ?_⟩
      exact ⟨(mem_nbrIn G).2 ⟨Finset.mem_univ a, ha1.2⟩,
        (mem_nbrIn G).2 ⟨Finset.mem_univ a, ha2.2⟩⟩
    have hcnU_ge3 : 3 ≤ (nbrIn G U w₀ ∩ nbrIn G U z).card := by
      have h1 := Finset.card_le_card hsub_cn
      rw [Finset.card_erase_of_mem hu0_cn] at h1
      omega
    have hcnU_le2 := hcn_le2 w₀ z hzw0.symm hnw0z
    omega
  have hx_not_S : x ∉ S := hnot_in_S x hxL hdxL
  have hy_not_S : y ∉ S := hnot_in_S y hyL hdyL
  -- Therefore S ⊆ nonNbrIn G L x, contradicting NoIndep G (nonNbrIn G L x) 3.
  have hS_sub_C : S ⊆ nonNbrIn G L x := by
    intro z hzS
    have hzL : z ∈ L := hS_sub_L hzS
    have hzx : z ≠ x := fun h => hx_not_S (h ▸ hzS)
    refine (mem_nonNbrIn G).2 ⟨hzL, hzx, ?_⟩
    intro hxz
    have hy_in : y ∈ nbrIn G L x := (mem_nbrIn G).2 ⟨hyL, hxy⟩
    have hz_in : z ∈ nbrIn G L x := (mem_nbrIn G).2 ⟨hzL, hxz⟩
    obtain ⟨w, hw⟩ := Finset.card_eq_one.1 hdxL
    rw [hw, Finset.mem_singleton] at hy_in hz_in
    exact hy_not_S (hz_in.trans hy_in.symm ▸ hzS)
  have hCni : NoIndep G (nonNbrIn G L x) 3 := noIndep_nonNbrIn G hLni hxL
  apply hCni S hS_sub_C
  refine (SimpleGraph.isNClique_iff _).2 ⟨?_, hScard⟩
  intro a ha b hb hab
  have ha' : G.Adj u₀ a :=
    ((mem_nbrIn G).1 (Finset.mem_erase.1 (Finset.mem_erase.1 ha).2).2).2
  have hb' : G.Adj u₀ b :=
    ((mem_nbrIn G).1 (Finset.mem_erase.1 (Finset.mem_erase.1 hb).2).2).2
  rw [SimpleGraph.compl_adj]
  exact ⟨hab, fun h => tri_false G hG ha' hb' h⟩

end R36

theorem ramsey_number_three_six : SimpleGraph.classicalRamsey 3 6 = 18 :=
  OpenProofs.Lib.classicalRamsey_eq_of_bounds (by omega)
    R36.eighteen_forces_triangle_or_indep_six
    ⟨R36.graph17, R36.graph17_cliqueFree, R36.graph17_compl_cliqueFree⟩

end OpenProofs.RamseyNumbers
