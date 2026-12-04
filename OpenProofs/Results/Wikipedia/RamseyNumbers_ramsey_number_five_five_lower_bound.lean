import FormalConjectures.Wikipedia.RamseyNumbers

/-!
# `RamseyNumbers.ramsey_number_five_five_lower_bound`

Upstream: `RamseyNumbers.ramsey_number_five_five_lower_bound` (category research solved), `FormalConjectures/Wikipedia/RamseyNumbers.lean` line 107.
Proof idea: We witness $R(5,5) \ge 43$ using an Exoo-style modification of the cyclic graph on
$\mathbb{Z}/43\mathbb{Z}$ with blue distance set
$B = \{3, 4, 5, 6, 8, 9, 11, 15, 17, 19, 24, 26, 28, 32, 34, 35, 37, 38, 39, 40\}$.
Restricting to $\{0, \dots, 41\}$ (omitting vertex $42$) yields a symmetric graph whose adjacency
depends only on $|b - a| \in B$ (since $B = 43 - B$). We then flip $17$ unit-distance edges
$\{u, u + 1\}$ for $u \in F_0 = \{0, 1, 2, 8, 9, 10, 11, 17, 18, 25, 26, 27, 28, 34, 35, 36, 37\}$
from red to blue. For red $5$-clique-freeness, shifting any sorted red $5$-clique by its minimum
vertex $v_0$ yields a red $4$-clique in $\{1, \dots, 41\} \setminus B$; a pruned kernel `decide`
check shows the only two such $4$-cliques are $\{1, 2, 22, 23\}$ and $\{1, 21, 22, 23\}$, forcing
$v_0 \le 18$, and for every $v_0 \le 18$ both patterns contain a flipped edge from $F_0$. For blue
$5$-clique-freeness, a blue $5$-clique using no flipped edge translates to a blue $4$-clique in $B$
(ruled out by pruned `decide`), while one using a flipped edge $\{u, u+1\}$ gives a triangle in the
common neighborhood of $u$ and $u+1$ (of size at most $8$), ruled out across all $17$ choices of
$u \in F_0$ by pruned `decide`.
-/

open RamseyNumbers

namespace OpenProofs.RamseyNumbers

namespace Exoo42

/-- Bitmask of the symmetric blue distance set `B ⊆ {1..42}` for `Cyclic(43)`:
`{3, 4, 5, 6, 8, 9, 11, 15, 17, 19, 24, 26, 28, 32, 34, 35, 37, 38, 39, 40}`. -/
private def blueMask : Nat := 2117771889528

/-- Bitmask of the 17 starting vertices `u` whose unit edge `{u, u + 1}` is flipped from red to
blue: `{0, 1, 2, 8, 9, 10, 11, 17, 18, 25, 26, 27, 28, 34, 35, 36, 37}`. -/
private def flipMask : Nat := 258201751303

private def isBlueDiff (d : Nat) : Bool := blueMask.testBit d

private def isFlip (u : Nat) : Bool := flipMask.testBit u

private def distNat (a b : Nat) : Nat :=
  if a ≤ b then b - a else a - b

private def baseBlue (a b : Nat) : Bool := isBlueDiff (distNat a b)

private def flipEdge (a b : Nat) : Bool :=
  (b == a + 1 && isFlip a) || (a == b + 1 && isFlip b)

private def exooAdj (a b : Nat) : Bool :=
  baseBlue a b || flipEdge a b

private lemma distNat_symm (a b : Nat) : distNat a b = distNat b a := by
  unfold distNat
  split <;> split <;> omega

private lemma distNat_self (a : Nat) : distNat a a = 0 := by
  simp [distNat]

private lemma distNat_of_lt {a b : Nat} (h : a < b) : distNat a b = b - a := by
  simp [distNat, Nat.le_of_lt h]

private lemma exooAdj_symm (a b : Nat) : exooAdj a b = exooAdj b a := by
  simp only [exooAdj, baseBlue, flipEdge, distNat_symm a b, Bool.or_comm]

private lemma exooAdj_irrefl (a : Nat) : exooAdj a a = false := by
  have h0 : isBlueDiff 0 = false := by decide
  have h1 : (a == a + 1) = false := by
    simp only [beq_eq_false_iff_ne]
    omega
  simp [exooAdj, baseBlue, flipEdge, distNat_self, h0, h1]

/-- The 42-vertex Exoo-style graph witnessing `R(5, 5) ≥ 43`. -/
private def exooGraph : SimpleGraph (Fin 42) where
  Adj u v := exooAdj u.val v.val = true
  symm := ⟨fun _ _ h => by rwa [exooAdj_symm]⟩
  loopless := ⟨fun u h => by rw [exooAdj_irrefl] at h; exact Bool.false_ne_true h⟩

/-- Sorted list of the 20 blue distances in `B`. -/
private def nbVals : List Nat :=
  [3, 4, 5, 6, 8, 9, 11, 15, 17, 19, 24, 26, 28, 32, 34, 35, 37, 38, 39, 40]

/-- Sorted list of the 21 nonzero red distances in `{1..41} \ B`. -/
private def nr41Vals : List Nat :=
  [1, 2, 7, 10, 12, 13, 14, 16, 18, 20, 21, 22, 23, 25, 27, 29, 30, 31, 33, 36, 41]

/-- Sorted list of the 17 flipped unit-edge starting vertices. -/
private def f0Vals : List Nat :=
  [0, 1, 2, 8, 9, 10, 11, 17, 18, 25, 26, 27, 28, 34, 35, 36, 37]

private def blueDiff (a b : Nat) : Bool := isBlueDiff (b - a)

private def redDiff (a b : Nat) : Bool := !isBlueDiff (b - a)

/-- Non-recursive tail scan using `List.rec`. -/
private def existsTail (p : Nat → List Nat → Bool) (l : List Nat) : Bool :=
  List.rec false (fun x xs ih => p x xs || ih) l

/-- Pruned non-recursive checkers for cliques of sizes 1 through 4 in a sorted list. -/
private def hasClique1 (_adj : Nat → Nat → Bool) (l : List Nat) : Bool := !l.isEmpty

private def hasClique2 (adj : Nat → Nat → Bool) (l : List Nat) : Bool :=
  existsTail (fun x xs => hasClique1 adj (xs.filter (adj x))) l

private def hasClique3 (adj : Nat → Nat → Bool) (l : List Nat) : Bool :=
  existsTail (fun x xs => hasClique2 adj (xs.filter (adj x))) l

private def hasClique4 (adj : Nat → Nat → Bool) (l : List Nat) : Bool :=
  existsTail (fun x xs => hasClique3 adj (xs.filter (adj x))) l

/-- The two red 4-cliques in `nr41Vals`. -/
private def isAllowedRed4 (a b c d : Nat) : Bool :=
  (a == 1 && b == 2 && c == 22 && d == 23) ||
  (a == 1 && b == 21 && c == 22 && d == 23)

/-- Pruned check for any red 4-clique in `l` other than the two allowed ones. -/
private def hasOtherRedClique4 (l : List Nat) : Bool :=
  existsTail (fun a l1 =>
    existsTail (fun b l2 =>
      existsTail (fun c l3 =>
        (l3.filter (redDiff c)).any (fun d => !isAllowedRed4 a b c d)
      ) (l2.filter (redDiff b))
    ) (l1.filter (redDiff a))
  ) l

/-- Common `exooAdj`-neighborhood of `u` and `u + 1` in `{0..41}`, sorted ascending. -/
private def commonNbr (u : Nat) : List Nat :=
  (List.range 42).filter (fun w => exooAdj u w && exooAdj (u + 1) w)

private lemma nbVals_pairwise_lt : nbVals.Pairwise (· < ·) := by decide

private lemma nr41Vals_pairwise_lt : nr41Vals.Pairwise (· < ·) := by decide

private lemma range42_pairwise_lt : (List.range 42).Pairwise (· < ·) := by decide

private lemma mem_nbVals_of_isBlueDiff (d : Fin 42) (h : isBlueDiff d.val = true) :
    d.val ∈ nbVals := by
  have hall : ∀ x : Fin 42, isBlueDiff x.val = true → x.val ∈ nbVals := by decide
  exact hall d h

private lemma mem_nr41Vals_of_not_isBlueDiff (d : Fin 42) (h0 : d.val ≠ 0)
    (h : isBlueDiff d.val = false) : d.val ∈ nr41Vals := by
  have hall : ∀ x : Fin 42, x.val ≠ 0 → isBlueDiff x.val = false → x.val ∈ nr41Vals := by decide
  exact hall d h0 h

private lemma mem_f0Vals_of_isFlip (u : Fin 42) (h : isFlip u.val = true) :
    u.val ∈ f0Vals := by
  have hall : ∀ x : Fin 42, isFlip x.val = true → x.val ∈ f0Vals := by decide
  exact hall u h

/-- `Cyclic(43)` has no blue 4-clique inside the blue neighborhood of `0`. -/
private lemma blue_no_4clique : hasClique4 blueDiff nbVals = false := by decide

/-- Every red 4-clique in `{1..41} \ B` is `[1, 2, 22, 23]` or `[1, 21, 22, 23]`. -/
private lemma red_only_two_4cliques : hasOtherRedClique4 nr41Vals = false := by decide

/-- Every translate of `{0, 1, 2, 22, 23}` inside `{0..41}` contains a flipped unit edge. -/
private lemma red_pattern1_hits_flip :
    ∀ u : Fin 19, isFlip u.val = true ∨ isFlip (u.val + 1) = true ∨ isFlip (u.val + 22) = true := by
  decide

/-- Every translate of `{0, 1, 21, 22, 23}` inside `{0..41}` contains a flipped unit edge. -/
private lemma red_pattern2_hits_flip :
    ∀ u : Fin 19, isFlip u.val = true ∨ isFlip (u.val + 21) = true ∨ isFlip (u.val + 22) = true := by
  decide

/-- None of the 17 flipped unit edges `{u, u + 1}` has a triangle in its common neighborhood. -/
private lemma flipped_no_common_triangle :
    f0Vals.all (fun u => !hasClique3 exooAdj (commonNbr u)) = true := by
  decide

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

private lemma existsTail_eq_true_of_sublist {p : Nat → List Nat → Bool}
    {a : Nat} {as l : List Nat} (hsub : (a :: as).Sublist l)
    (hp : ∀ xs, as.Sublist xs → p a xs = true) :
    existsTail p l = true := by
  induction l with
  | nil => cases hsub
  | cons x xs ih =>
    cases hsub with
    | cons _ hsub' =>
      show (p x xs || existsTail p xs) = true
      simp [ih hsub']
    | cons_cons _ hsub' =>
      show (p a xs || existsTail p xs) = true
      simp [hp xs hsub']

private lemma hasClique1_eq_true_of_sublist {adj : Nat → Nat → Bool} {a : Nat} {l : List Nat}
    (hsub : [a].Sublist l) : hasClique1 adj l = true := by
  cases hsub with
  | cons _ _ => rfl
  | cons_cons _ _ => rfl

private lemma hasClique3_eq_true_of_sublist {adj : Nat → Nat → Bool} {a b c : Nat} {l : List Nat}
    (hsub : [a, b, c].Sublist l)
    (hab : adj a b = true) (hac : adj a c = true) (hbc : adj b c = true) :
    hasClique3 adj l = true := by
  refine existsTail_eq_true_of_sublist hsub fun xs₁ h1 => ?_
  have h1' : [b, c].Sublist (xs₁.filter (adj a)) :=
    sublist_filter_of_forall h1 (by simp [hab, hac])
  refine existsTail_eq_true_of_sublist h1' fun xs₂ h2 => ?_
  have h2' : [c].Sublist (xs₂.filter (adj b)) :=
    sublist_filter_of_forall h2 (by simp [hbc])
  exact hasClique1_eq_true_of_sublist h2'

private lemma hasClique4_eq_true_of_sublist {adj : Nat → Nat → Bool}
    {a b c d : Nat} {l : List Nat}
    (hsub : [a, b, c, d].Sublist l)
    (hab : adj a b = true) (hac : adj a c = true) (had : adj a d = true)
    (hbc : adj b c = true) (hbd : adj b d = true) (hcd : adj c d = true) :
    hasClique4 adj l = true := by
  refine existsTail_eq_true_of_sublist hsub fun xs₁ h1 => ?_
  have h1' : [b, c, d].Sublist (xs₁.filter (adj a)) :=
    sublist_filter_of_forall h1 (by simp [hab, hac, had])
  exact hasClique3_eq_true_of_sublist h1' hbc hbd hcd

private lemma hasOtherRedClique4_eq_true_of_sublist {a b c d : Nat} {l : List Nat}
    (hsub : [a, b, c, d].Sublist l)
    (hab : redDiff a b = true) (hac : redDiff a c = true) (had : redDiff a d = true)
    (hbc : redDiff b c = true) (hbd : redDiff b d = true) (hcd : redDiff c d = true)
    (hnot : isAllowedRed4 a b c d = false) :
    hasOtherRedClique4 l = true := by
  refine existsTail_eq_true_of_sublist hsub fun xs₁ h1 => ?_
  have h1' : [b, c, d].Sublist (xs₁.filter (redDiff a)) :=
    sublist_filter_of_forall h1 (by simp [hab, hac, had])
  refine existsTail_eq_true_of_sublist h1' fun xs₂ h2 => ?_
  have h2' : [c, d].Sublist (xs₂.filter (redDiff b)) :=
    sublist_filter_of_forall h2 (by simp [hbc, hbd])
  refine existsTail_eq_true_of_sublist h2' fun xs₃ h3 => ?_
  have h3' : [d].Sublist (xs₃.filter (redDiff c)) :=
    sublist_filter_of_forall h3 (by simp [hcd])
  have hd_mem : d ∈ xs₃.filter (redDiff c) := h3'.subset List.mem_cons_self
  exact List.any_eq_true.mpr ⟨d, hd_mem, by simp [hnot]⟩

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
        rcases List.mem_cons.mp hy' with hyx | hyxs
        · subst hyx
          exact absurd (hs.1 y hy) (lt_irrefl _)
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

private lemma exists_three_other {i j : Fin 5} (hij : i < j) :
    ∃ a b c : Fin 5, a < b ∧ b < c ∧ a ≠ i ∧ a ≠ j ∧ b ≠ i ∧ b ≠ j ∧ c ≠ i ∧ c ≠ j := by
  have hall : ∀ i j : Fin 5, i < j →
      ∃ a b c : Fin 5, a < b ∧ b < c ∧ a ≠ i ∧ a ≠ j ∧ b ≠ i ∧ b ≠ j ∧ c ≠ i ∧ c ≠ j := by
    decide
  exact hall i j hij

/-- Extract five strictly increasing vertex indices in `{0..41}` from a `5`-element finset. -/
private lemma extract_sorted_five {S : Finset (Fin 42)} (hcard : S.card = 5) :
    ∃ f : Fin 5 → Fin 42,
      (∀ i : Fin 5, f i ∈ S) ∧
      (∀ i j : Fin 5, i < j → (f i).val < (f j).val) := by
  let f := S.orderEmbOfFin hcard
  refine ⟨fun i => f i, fun i => Finset.orderEmbOfFin_mem S hcard i, fun i j hij => f.strictMono hij⟩

/-- `exooGraph` contains no blue `5`-clique. -/
private lemma exooGraph_cliqueFree : exooGraph.CliqueFree 5 := by
  intro S hS
  obtain ⟨f, hf_mem, hf_lt⟩ := extract_sorted_five hS.card_eq
  have hf_adj : ∀ i j : Fin 5, i ≠ j → exooAdj (f i).val (f j).val = true := by
    intro i j hij
    have hne : f i ≠ f j := by
      intro heq
      rcases lt_or_gt_of_ne hij with h | h
      · exact Nat.ne_of_lt (hf_lt i j h) (congrArg Fin.val heq)
      · exact Nat.ne_of_gt (hf_lt j i h) (congrArg Fin.val heq)
    exact hS.isClique (hf_mem i) (hf_mem j) hne
  by_cases hflip : ∃ i j : Fin 5, i < j ∧ flipEdge (f i).val (f j).val = true
  · -- Case B: some edge `{f i, f j}` is a flipped unit edge `{u, u + 1}` with `u ∈ F0`.
    obtain ⟨i, j, hij, hfe⟩ := hflip
    have hlt_ij : (f i).val < (f j).val := hf_lt i j hij
    simp only [flipEdge, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hfe
    have hsucc : (f j).val = (f i).val + 1 ∧ isFlip (f i).val = true := by
      rcases hfe with h | h
      · exact h
      · omega
    have hu_mem : (f i).val ∈ f0Vals := mem_f0Vals_of_isFlip (f i) hsucc.2
    obtain ⟨a, b, c, hab, hbc, hai, haj, hbi, hbj, hci, hcj⟩ := exists_three_other hij
    have hmem_cn : ∀ k : Fin 5, k ≠ i → k ≠ j → (f k).val ∈ commonNbr (f i).val := by
      intro k hki hkj
      simp only [commonNbr, List.mem_filter, List.mem_range, Bool.and_eq_true]
      refine ⟨(f k).isLt, hf_adj i k hki.symm, ?_⟩
      rw [← hsucc.1]
      exact hf_adj j k hkj.symm
    let s : List Nat := [(f a).val, (f b).val, (f c).val]
    have hs_lt : s.Pairwise (· < ·) := by
      simp only [s, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, false_implies, implies_true, List.Pairwise.nil, and_true]
      exact ⟨⟨hf_lt a b hab, hf_lt a c (lt_trans hab hbc)⟩, hf_lt b c hbc⟩
    have hcn_lt : (commonNbr (f i).val).Pairwise (· < ·) :=
      range42_pairwise_lt.filter _
    have hs_mem : ∀ x ∈ s, x ∈ commonNbr (f i).val := by
      intro x hx
      simp only [s, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact hmem_cn a hai haj
      · exact hmem_cn b hbi hbj
      · exact hmem_cn c hci hcj
    have hsub : s.Sublist (commonNbr (f i).val) :=
      sublist_of_pairwise_lt hs_lt hcn_lt hs_mem
    have htri : hasClique3 exooAdj (commonNbr (f i).val) = true :=
      hasClique3_eq_true_of_sublist hsub
        (hf_adj a b (ne_of_lt hab))
        (hf_adj a c (ne_of_lt (lt_trans hab hbc)))
        (hf_adj b c (ne_of_lt hbc))
    have hno := List.all_eq_true.mp flipped_no_common_triangle (f i).val hu_mem
    simp [htri] at hno
  · -- Case A: no edge in `S` is flipped, so every pair is a base blue edge.
    have hblue : ∀ i j : Fin 5, i < j → isBlueDiff ((f j).val - (f i).val) = true := by
      intro i j hij
      have hadj := hf_adj i j (ne_of_lt hij)
      have hnf : flipEdge (f i).val (f j).val = false :=
        Bool.eq_false_iff.mpr fun h => hflip ⟨i, j, hij, h⟩
      simp only [exooAdj, baseBlue, distNat_of_lt (hf_lt i j hij), hnf, Bool.or_false] at hadj
      exact hadj
    let d1 : Nat := (f 1).val - (f 0).val
    let d2 : Nat := (f 2).val - (f 0).val
    let d3 : Nat := (f 3).val - (f 0).val
    let d4 : Nat := (f 4).val - (f 0).val
    have h01 : (f 0).val < (f 1).val := hf_lt 0 1 (by decide)
    have h12 : (f 1).val < (f 2).val := hf_lt 1 2 (by decide)
    have h23 : (f 2).val < (f 3).val := hf_lt 2 3 (by decide)
    have h34 : (f 3).val < (f 4).val := hf_lt 3 4 (by decide)
    have h4lt : (f 4).val < 42 := (f 4).isLt
    have hs_lt : [d1, d2, d3, d4].Pairwise (· < ·) := by
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, false_implies, implies_true, List.Pairwise.nil, and_true]
      refine ⟨⟨by omega, by omega, by omega⟩, ⟨by omega, by omega⟩, by omega⟩
    have hmem_nb : ∀ k : Fin 5, (0 : Fin 5) < k → (f k).val - (f 0).val ∈ nbVals := by
      intro k hk
      have hlt : (f k).val - (f 0).val < 42 := by
        have := (f k).isLt
        omega
      exact mem_nbVals_of_isBlueDiff ⟨(f k).val - (f 0).val, hlt⟩ (hblue 0 k hk)
    have hs_mem : ∀ x ∈ [d1, d2, d3, d4], x ∈ nbVals := by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact hmem_nb 1 (by decide)
      · exact hmem_nb 2 (by decide)
      · exact hmem_nb 3 (by decide)
      · exact hmem_nb 4 (by decide)
    have hsub : [d1, d2, d3, d4].Sublist nbVals :=
      sublist_of_pairwise_lt hs_lt nbVals_pairwise_lt hs_mem
    have hdiff_eq : ∀ i j : Fin 5, (0 : Fin 5) < i → i < j →
        ((f j).val - (f 0).val) - ((f i).val - (f 0).val) = (f j).val - (f i).val := by
      intro i j hi hij
      have h1 := hf_lt 0 i hi
      have h2 := hf_lt i j hij
      omega
    have hbd : ∀ i j : Fin 5, (0 : Fin 5) < i → i < j →
        blueDiff ((f i).val - (f 0).val) ((f j).val - (f 0).val) = true := by
      intro i j hi hij
      simp only [blueDiff, hdiff_eq i j hi hij]
      exact hblue i j hij
    have htrue : hasClique4 blueDiff nbVals = true :=
      hasClique4_eq_true_of_sublist hsub
        (hbd 1 2 (by decide) (by decide))
        (hbd 1 3 (by decide) (by decide))
        (hbd 1 4 (by decide) (by decide))
        (hbd 2 3 (by decide) (by decide))
        (hbd 2 4 (by decide) (by decide))
        (hbd 3 4 (by decide) (by decide))
    rw [blue_no_4clique] at htrue
    exact Bool.false_ne_true htrue

/-- The complement of `exooGraph` contains no red `5`-clique. -/
private lemma exooGraph_compl_cliqueFree : (exooGraphᶜ).CliqueFree 5 := by
  intro S hS
  obtain ⟨f, hf_mem, hf_lt⟩ := extract_sorted_five hS.card_eq
  have hf_nadj : ∀ i j : Fin 5, i < j → exooAdj (f i).val (f j).val = false := by
    intro i j hij
    have hne : f i ≠ f j := fun heq => Nat.ne_of_lt (hf_lt i j hij) (congrArg Fin.val heq)
    have hc := hS.isClique (hf_mem i) (hf_mem j) hne
    rw [SimpleGraph.compl_adj] at hc
    exact Bool.eq_false_iff.mpr hc.2
  have hred : ∀ i j : Fin 5, i < j → isBlueDiff ((f j).val - (f i).val) = false := by
    intro i j hij
    have h := hf_nadj i j hij
    simp only [exooAdj, baseBlue, distNat_of_lt (hf_lt i j hij), Bool.or_eq_false_iff] at h
    exact h.1
  have hnoflip : ∀ i j : Fin 5, i < j → (f j).val = (f i).val + 1 → isFlip (f i).val = false := by
    intro i j hij hsucc
    have h := hf_nadj i j hij
    simp only [exooAdj, flipEdge, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
      beq_eq_false_iff_ne] at h
    rcases h.2.1 with hne | hfl
    · exact absurd hsucc hne
    · exact hfl
  let d1 : Nat := (f 1).val - (f 0).val
  let d2 : Nat := (f 2).val - (f 0).val
  let d3 : Nat := (f 3).val - (f 0).val
  let d4 : Nat := (f 4).val - (f 0).val
  have h01 : (f 0).val < (f 1).val := hf_lt 0 1 (by decide)
  have h12 : (f 1).val < (f 2).val := hf_lt 1 2 (by decide)
  have h23 : (f 2).val < (f 3).val := hf_lt 2 3 (by decide)
  have h34 : (f 3).val < (f 4).val := hf_lt 3 4 (by decide)
  have h4lt : (f 4).val < 42 := (f 4).isLt
  have hs_lt : [d1, d2, d3, d4].Pairwise (· < ·) := by
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, false_implies, implies_true, List.Pairwise.nil, and_true]
    refine ⟨⟨by omega, by omega, by omega⟩, ⟨by omega, by omega⟩, by omega⟩
  have hmem_nr : ∀ k : Fin 5, (0 : Fin 5) < k → (f k).val - (f 0).val ∈ nr41Vals := by
    intro k hk
    have h0k := hf_lt 0 k hk
    have hklt := (f k).isLt
    exact mem_nr41Vals_of_not_isBlueDiff ⟨(f k).val - (f 0).val, by omega⟩ (by dsimp; omega) (hred 0 k hk)
  have hs_mem : ∀ x ∈ [d1, d2, d3, d4], x ∈ nr41Vals := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact hmem_nr 1 (by decide)
    · exact hmem_nr 2 (by decide)
    · exact hmem_nr 3 (by decide)
    · exact hmem_nr 4 (by decide)
  have hsub : [d1, d2, d3, d4].Sublist nr41Vals :=
    sublist_of_pairwise_lt hs_lt nr41Vals_pairwise_lt hs_mem
  have hdiff_eq : ∀ i j : Fin 5, (0 : Fin 5) < i → i < j →
      ((f j).val - (f 0).val) - ((f i).val - (f 0).val) = (f j).val - (f i).val := by
    intro i j hi hij
    have h1 := hf_lt 0 i hi
    have h2 := hf_lt i j hij
    omega
  have hrd : ∀ i j : Fin 5, (0 : Fin 5) < i → i < j →
      redDiff ((f i).val - (f 0).val) ((f j).val - (f 0).val) = true := by
    intro i j hi hij
    simp only [redDiff, hdiff_eq i j hi hij, hred i j hij, Bool.not_false]
  have hallow : isAllowedRed4 d1 d2 d3 d4 = true := by
    by_contra hnot
    have hfalse : isAllowedRed4 d1 d2 d3 d4 = false := Bool.eq_false_iff.mpr hnot
    have htrue : hasOtherRedClique4 nr41Vals = true :=
      hasOtherRedClique4_eq_true_of_sublist hsub
        (hrd 1 2 (by decide) (by decide))
        (hrd 1 3 (by decide) (by decide))
        (hrd 1 4 (by decide) (by decide))
        (hrd 2 3 (by decide) (by decide))
        (hrd 2 4 (by decide) (by decide))
        (hrd 3 4 (by decide) (by decide))
        hfalse
    rw [red_only_two_4cliques] at htrue
    exact Bool.false_ne_true htrue
  simp only [isAllowedRed4, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hallow
  rcases hallow with ⟨⟨⟨hd1, hd2⟩, hd3⟩, hd4⟩ | ⟨⟨⟨hd1, hd2⟩, hd3⟩, hd4⟩
  · -- Pattern 1: `[d1, d2, d3, d4] = [1, 2, 22, 23]`.
    have hv0 : (f 0).val < 19 := by omega
    have hf0 : isFlip (f 0).val = false := hnoflip 0 1 (by decide) (by omega)
    have hf1 : isFlip ((f 0).val + 1) = false := by
      have h1eq : (f 1).val = (f 0).val + 1 := by omega
      rw [← h1eq]
      exact hnoflip 1 2 (by decide) (by omega)
    have hf22 : isFlip ((f 0).val + 22) = false := by
      have h3eq : (f 3).val = (f 0).val + 22 := by omega
      rw [← h3eq]
      exact hnoflip 3 4 (by decide) (by omega)
    rcases red_pattern1_hits_flip ⟨(f 0).val, hv0⟩ with h | h | h
    · rw [hf0] at h; exact Bool.false_ne_true h
    · rw [hf1] at h; exact Bool.false_ne_true h
    · rw [hf22] at h; exact Bool.false_ne_true h
  · -- Pattern 2: `[d1, d2, d3, d4] = [1, 21, 22, 23]`.
    have hv0 : (f 0).val < 19 := by omega
    have hf0 : isFlip (f 0).val = false := hnoflip 0 1 (by decide) (by omega)
    have hf21 : isFlip ((f 0).val + 21) = false := by
      have h2eq : (f 2).val = (f 0).val + 21 := by omega
      rw [← h2eq]
      exact hnoflip 2 3 (by decide) (by omega)
    have hf22 : isFlip ((f 0).val + 22) = false := by
      have h3eq : (f 3).val = (f 0).val + 22 := by omega
      rw [← h3eq]
      exact hnoflip 3 4 (by decide) (by omega)
    rcases red_pattern2_hits_flip ⟨(f 0).val, hv0⟩ with h | h | h
    · rw [hf0] at h; exact Bool.false_ne_true h
    · rw [hf21] at h; exact Bool.false_ne_true h
    · rw [hf22] at h; exact Bool.false_ne_true h

end Exoo42

theorem ramsey_number_five_five_lower_bound :
    ∃ G : SimpleGraph (Fin 42), G.CliqueFree 5 ∧ (Gᶜ).CliqueFree 5 :=
  ⟨Exoo42.exooGraph, Exoo42.exooGraph_cliqueFree, Exoo42.exooGraph_compl_cliqueFree⟩

end OpenProofs.RamseyNumbers
