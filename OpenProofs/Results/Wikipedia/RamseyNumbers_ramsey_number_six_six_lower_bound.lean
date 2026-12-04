import FormalConjectures.Wikipedia.RamseyNumbers

/-!
# `RamseyNumbers.ramsey_number_six_six_lower_bound`

Upstream: `RamseyNumbers.ramsey_number_six_six_lower_bound` (category research solved), `FormalConjectures/Wikipedia/RamseyNumbers.lean` line 187.
Proof idea: We witness $R(6,6) \ge 102$ with the Paley graph $P(101)$ on $\mathbb{Z}/101\mathbb{Z}$
(definitionally `Fin 101`), where two distinct vertices $x, y$ are adjacent iff $(x - y)^{50} = 1$
(equivalently, $x - y$ is a nonzero quadratic residue modulo $101$). Since $50$ is even, adjacency
is symmetric; since $2^{50} = -1$ in $\mathbb{Z}/101\mathbb{Z}$ and every nonzero $d$ satisfies
$d^{50} \in \{1, -1\}$ by Fermat's little theorem, multiplication by $2$ maps any $6$-clique of
$P(101)^c$ to a $6$-clique of $P(101)$, so clique-freeness of $P(101)$ implies clique-freeness of
its complement. To prove $P(101)$ has no $6$-clique, given any $6$-clique $S$ with two distinct
vertices $u, v \in S$, the affine automorphism $x \mapsto (v - u)^{-1}(x - u)$ maps $u, v$ to
$0, 1$ and the remaining four vertices to a $4$-clique inside the $24$-element common neighborhood
$N_{0,1}$ of $0$ and $1$. A pruned search over the sorted $24$-element list of $N_{0,1}$,
discharged by kernel `decide`, shows that $N_{0,1}$ contains no $4$-clique.
-/

open RamseyNumbers

namespace OpenProofs.RamseyNumbers

namespace Paley101

private lemma prime101 : Nat.Prime 101 := by decide

/-- Fast modular exponentiation `a ↦ a ^ 50 mod 101` via repeated squaring. -/
private def pow50Nat (a : Nat) : Nat :=
  let a2 := (a * a) % 101
  let a4 := (a2 * a2) % 101
  let a8 := (a4 * a4) % 101
  let a16 := (a8 * a8) % 101
  let a32 := (a16 * a16) % 101
  (((a32 * a16) % 101) * a2) % 101

private lemma pow50_eq_cast (x : ZMod 101) : x ^ 50 = (pow50Nat x.val : ZMod 101) := by
  have hval : (x.val : ZMod 101) = x := ZMod.natCast_zmod_val x
  simp only [pow50Nat, ZMod.natCast_mod, Nat.cast_mul, hval]
  ring

private lemma val_pow50 (x : ZMod 101) : (x ^ 50).val = pow50Nat x.val := by
  rw [pow50_eq_cast, ZMod.val_natCast_of_lt]
  exact Nat.mod_lt _ (by decide)

private lemma two_pow_50 : (2 : ZMod 101) ^ 50 = -1 := by
  rw [pow50_eq_cast]
  decide

private lemma neg_one_ne_one : (-1 : ZMod 101) ≠ 1 := by decide

private lemma fiftyone_mul_two : (51 : ZMod 101) * 2 = 1 := by decide

private lemma hundred_eq_neg_one : (100 : ZMod 101) = -1 := by decide

/-- The Paley graph on `ZMod 101`: distinct vertices are adjacent iff their difference is a
nonzero quadratic residue (`d ^ 50 = 1`). -/
private def paleyZ : SimpleGraph (ZMod 101) where
  Adj x y := x ≠ y ∧ (x - y) ^ 50 = 1
  symm := ⟨by
    rintro x y ⟨hne, hpow⟩
    refine ⟨hne.symm, ?_⟩
    have hneg : y - x = -(x - y) := by ring
    rw [hneg, Even.neg_pow (by decide : Even 50), hpow]⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Multiplication by `2` swaps nonzero squares and non-squares in `ZMod 101`. -/
private lemma mul_two_pow_50 (d : ZMod 101) (hd : d ≠ 0) :
    ((2 * d) ^ 50 = 1) ↔ d ^ 50 ≠ 1 := by
  have : Fact (Nat.Prime 101) := ⟨prime101⟩
  have h100 : d ^ 100 = 1 := ZMod.pow_card_sub_one_eq_one hd
  have hsq : (d ^ 50) ^ 2 = 1 := by
    rw [← pow_mul]
    exact h100
  have hpm : d ^ 50 = 1 ∨ d ^ 50 = -1 := sq_eq_one_iff.mp hsq
  rw [mul_pow, two_pow_50]
  rcases hpm with h | h <;> simp [h, neg_one_ne_one]

/-- Self-complementarity via `x ↦ 2 * x`: if `paleyZ` has no `6`-clique, neither does `paleyZᶜ`. -/
private lemma paleyZ_compl_cliqueFree (hcf : paleyZ.CliqueFree 6) :
    (paleyZᶜ).CliqueFree 6 := by
  intro s hs
  have h2inj : Function.Injective (fun x : ZMod 101 => (2 : ZMod 101) * x) := by
    intro a b hab
    dsimp only at hab
    calc
      a = 1 * a := (one_mul a).symm
      _ = (51 * 2) * a := by rw [fiftyone_mul_two]
      _ = 51 * (2 * a) := by ring
      _ = 51 * (2 * b) := by rw [hab]
      _ = (51 * 2) * b := by ring
      _ = 1 * b := by rw [fiftyone_mul_two]
      _ = b := one_mul b
  let emb : ZMod 101 ↪ ZMod 101 := ⟨fun x => 2 * x, h2inj⟩
  apply hcf (s.map emb)
  refine (SimpleGraph.isNClique_iff _).2 ⟨?_, ?_⟩
  · intro x hx y hy hxy
    simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at hx hy
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    have hab : a ≠ b := fun h => hxy (h ▸ rfl)
    have hc := hs.isClique ha hb hab
    rw [SimpleGraph.compl_adj] at hc
    refine ⟨hxy, ?_⟩
    change ((2 : ZMod 101) * a - 2 * b) ^ 50 = 1
    have hsub : (2 : ZMod 101) * a - 2 * b = 2 * (a - b) := by ring
    rw [hsub, mul_two_pow_50 (a - b) (sub_ne_zero.mpr hab)]
    intro hpow
    exact hc.2 ⟨hab, hpow⟩
  · rw [Finset.card_map, hs.card_eq]

/-- Bitmask of nonzero quadratic residues modulo `101`. -/
private def qrMask101 : Nat := 1550432784880709368503235994226

private def isQR101 (n : Nat) : Bool := qrMask101.testBit n

/-- The `24` elements of the common neighborhood of `0` and `1` in `paleyZ`, sorted ascending. -/
private def n01Vals : List Nat :=
  [5, 6, 14, 17, 20, 21, 22, 23, 24, 25, 31, 37, 65, 71, 77, 78, 79, 80, 81, 82, 85, 88, 96, 97]

private def adjDiff (a b : Nat) : Bool := isQR101 (b - a)

/-- Non-recursive tail scan using `List.rec`. -/
private def existsTail (p : Nat → List Nat → Bool) (l : List Nat) : Bool :=
  List.rec false (fun x xs ih => p x xs || ih) l

/-- Pruned non-recursive checkers for cliques of sizes `1` through `4` in a sorted list. -/
private def hasClique1 (l : List Nat) : Bool := !l.isEmpty

private def hasClique2 (l : List Nat) : Bool :=
  existsTail (fun x xs => hasClique1 (xs.filter (adjDiff x))) l

private def hasClique3 (l : List Nat) : Bool :=
  existsTail (fun x xs => hasClique2 (xs.filter (adjDiff x))) l

private def hasClique4 (l : List Nat) : Bool :=
  existsTail (fun x xs => hasClique3 (xs.filter (adjDiff x))) l

private lemma apply_grid110 {f : Nat → Bool}
    (h : ((List.range 11).all fun q => (List.range 10).all fun r => f (10 * q + r)) = true)
    {a : Nat} (ha : a < 101) : f a = true := by
  have hq : a / 10 ∈ List.range 11 := List.mem_range.mpr (by omega)
  have hr : a % 10 ∈ List.range 10 := List.mem_range.mpr (by omega)
  have h1 := List.all_eq_true.mp h (a / 10) hq
  have h2 := List.all_eq_true.mp h1 (a % 10) hr
  have heq : 10 * (a / 10) + a % 10 = a := by omega
  rwa [heq] at h2

private def isQRCheck (a : Nat) : Bool :=
  !(a < 101 && pow50Nat a == 1) || isQR101 a

private def memN01Check (a : Nat) : Bool :=
  !(a < 101 && pow50Nat a == 1 && pow50Nat ((a + 100) % 101) == 1) || n01Vals.contains a

private lemma check_isQR101 :
    ((List.range 11).all fun q => (List.range 10).all fun r => isQRCheck (10 * q + r)) = true := by
  decide

private lemma check_mem_n01Vals :
    ((List.range 11).all fun q => (List.range 10).all fun r => memN01Check (10 * q + r)) = true := by
  decide

private lemma isQR101_of_pow (x : ZMod 101) (hpow : x ^ 50 = 1) :
    isQR101 x.val = true := by
  have hxlt : x.val < 101 := ZMod.val_lt x
  have hp : pow50Nat x.val = 1 := by
    rw [← val_pow50, hpow]
    rfl
  have hcheck := apply_grid110 check_isQR101 hxlt
  simp only [isQRCheck, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_false_iff_not, beq_eq_false_iff_ne] at hcheck
  rcases hcheck with (h1 | h2) | h3
  · exact absurd hxlt h1
  · exact absurd hp h2
  · exact h3

private lemma val_sub_one (x : ZMod 101) : (x - 1).val = (x.val + 100) % 101 := by
  have hcast : (((x.val + 100) % 101 : Nat) : ZMod 101) = x - 1 := by
    rw [ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_ofNat,
      hundred_eq_neg_one, sub_eq_add_neg]
  rw [← hcast, ZMod.val_natCast_of_lt (Nat.mod_lt _ (by decide))]

private lemma mem_n01Vals (x : ZMod 101) (hx0 : x ^ 50 = 1) (hx1 : (x - 1) ^ 50 = 1) :
    x.val ∈ n01Vals := by
  have hxlt : x.val < 101 := ZMod.val_lt x
  have hp0 : pow50Nat x.val = 1 := by
    rw [← val_pow50, hx0]
    rfl
  have hp1 : pow50Nat ((x.val + 100) % 101) = 1 := by
    rw [← val_sub_one, ← val_pow50, hx1]
    rfl
  have hcheck := apply_grid110 check_mem_n01Vals hxlt
  simp only [memN01Check, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_false_iff_not, beq_eq_false_iff_ne] at hcheck
  rcases hcheck with ((h1 | h2) | h3) | h4
  · exact absurd hxlt h1
  · exact absurd hp0 h2
  · exact absurd hp1 h3
  · exact List.contains_iff_mem.mp h4

private lemma n01Vals_pairwise_lt : n01Vals.Pairwise (· < ·) := by decide

private lemma n01_no_4clique : hasClique4 n01Vals = false := by decide

private lemma val_sub_of_lt {a b : ZMod 101} (h : a.val < b.val) :
    (b - a).val = b.val - a.val := by
  have hlt : b.val - a.val < 101 := by
    have hb : b.val < 101 := ZMod.val_lt b
    omega
  have hcast : ((b.val - a.val : Nat) : ZMod 101) = b - a := by
    rw [Nat.cast_sub (Nat.le_of_lt h), ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [← hcast, ZMod.val_natCast_of_lt hlt]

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

private lemma hasClique1_eq_true_of_sublist {a : Nat} {l : List Nat}
    (hsub : [a].Sublist l) : hasClique1 l = true := by
  cases hsub with
  | cons _ _ => rfl
  | cons_cons _ _ => rfl

private lemma hasClique4_eq_true_of_sublist {a b c d : Nat} {l : List Nat}
    (hsub : [a, b, c, d].Sublist l)
    (hab : adjDiff a b = true) (hac : adjDiff a c = true) (had : adjDiff a d = true)
    (hbc : adjDiff b c = true) (hbd : adjDiff b d = true)
    (hcd : adjDiff c d = true) :
    hasClique4 l = true := by
  refine existsTail_eq_true_of_sublist hsub fun xs₁ h1 => ?_
  have h1' : [b, c, d].Sublist (xs₁.filter (adjDiff a)) :=
    sublist_filter_of_forall h1 (by simp [hab, hac, had])
  refine existsTail_eq_true_of_sublist h1' fun xs₂ h2 => ?_
  have h2' : [c, d].Sublist (xs₂.filter (adjDiff b)) :=
    sublist_filter_of_forall h2 (by simp [hbc, hbd])
  refine existsTail_eq_true_of_sublist h2' fun xs₃ h3 => ?_
  have h3' : [d].Sublist (xs₃.filter (adjDiff c)) :=
    sublist_filter_of_forall h3 (by simp [hcd])
  exact hasClique1_eq_true_of_sublist h3'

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

/-- `paleyZ` contains no `6`-clique: affine automorphisms reduce any `6`-clique to a `4`-clique
in `n01Vals`, ruled out by `n01_no_4clique`. -/
private lemma paleyZ_cliqueFree : paleyZ.CliqueFree 6 := by
  have : Fact (Nat.Prime 101) := ⟨prime101⟩
  intro S hS
  have hScard : S.card = 6 := hS.card_eq
  obtain ⟨u, hu⟩ : S.Nonempty := Finset.card_pos.mp (by omega)
  have hSu_card : (S.erase u).card = 5 := by
    rw [Finset.card_erase_of_mem hu, hScard]
  obtain ⟨v, hv⟩ : (S.erase u).Nonempty := Finset.card_pos.mp (by omega)
  have hvu_ne : v ≠ u := (Finset.mem_erase.mp hv).1
  have hvS : v ∈ S := (Finset.mem_erase.mp hv).2
  have hvu_adj : paleyZ.Adj v u := hS.isClique hvS hu hvu_ne
  have hvu_sub_ne : v - u ≠ 0 := sub_ne_zero.mpr hvu_ne
  let c : ZMod 101 := (v - u)⁻¹
  have hc_ne : c ≠ 0 := inv_ne_zero hvu_sub_ne
  have hc_pow : c ^ 50 = 1 := by
    change (v - u)⁻¹ ^ 50 = 1
    rw [inv_pow, hvu_adj.2, inv_one]
  let φ : ZMod 101 → ZMod 101 := fun x => c * (x - u)
  have hφ_inj : Function.Injective φ := by
    intro a b hab
    have h1 : a - u = b - u := mul_left_cancel₀ hc_ne hab
    exact sub_left_inj.mp h1
  have hφ_adj : ∀ {x y : ZMod 101}, paleyZ.Adj x y → paleyZ.Adj (φ x) (φ y) := by
    intro x y hxy
    refine ⟨fun h => hxy.1 (hφ_inj h), ?_⟩
    have hsub : φ x - φ y = c * (x - y) := by
      simp only [φ]
      ring
    rw [hsub, mul_pow, hc_pow, one_mul, hxy.2]
  have hφ_u : φ u = 0 := by simp [φ]
  have hφ_v : φ v = 1 := by simp [φ, c, inv_mul_cancel₀ hvu_sub_ne]
  let T : Finset (ZMod 101) := (S.erase u).erase v
  have hTcard : T.card = 4 := by
    rw [Finset.card_erase_of_mem hv, hSu_card]
  let U : Finset (ZMod 101) := T.map ⟨φ, hφ_inj⟩
  have hUcard : U.card = 4 := by
    rw [Finset.card_map, hTcard]
  have hU_n01 : ∀ x ∈ U, x.val ∈ n01Vals := by
    intro x hx
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hx
    have hwv : w ≠ v := (Finset.mem_erase.mp hw).1
    have hwu : w ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
    have hwS : w ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).2
    have hadj0 : paleyZ.Adj (φ w) 0 := hφ_u ▸ hφ_adj (hS.isClique hwS hu hwu)
    have hadj1 : paleyZ.Adj (φ w) 1 := hφ_v ▸ hφ_adj (hS.isClique hwS hvS hwv)
    exact mem_n01Vals (φ w) (by simpa using hadj0.2) hadj1.2
  have hU_clique : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → paleyZ.Adj y x := by
    intro x hx y hy hxy
    obtain ⟨wx, hwx, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨wy, hwy, rfl⟩ := Finset.mem_map.mp hy
    have hwyx : wy ≠ wx := fun h => hxy (h ▸ rfl)
    have hwxS : wx ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hwx).2).2
    have hwyS : wy ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hwy).2).2
    exact hφ_adj (hS.isClique hwyS hwxS hwyx)
  let V : Finset Nat := U.map ⟨ZMod.val, ZMod.val_injective 101⟩
  have hVcard : V.card = 4 := by
    rw [Finset.card_map, hUcard]
  have hV_n01 : ∀ n ∈ V, n ∈ n01Vals := by
    intro n hn
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hn
    exact hU_n01 x hx
  have hV_adj : ∀ a ∈ V, ∀ b ∈ V, a < b → adjDiff a b = true := by
    intro a ha b hb hab
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hb
    have hxy : x ≠ y := fun h => Nat.ne_of_lt hab (h ▸ rfl)
    have hadj : paleyZ.Adj y x := hU_clique x hx y hy hxy
    have hqr := isQR101_of_pow (y - x) hadj.2
    rw [val_sub_of_lt hab] at hqr
    exact hqr
  let f := V.orderEmbOfFin hVcard
  have hf_mem : ∀ i : Fin 4, f i ∈ V := fun i => Finset.orderEmbOfFin_mem V hVcard i
  have hf_lt : ∀ i j : Fin 4, i < j → f i < f j := fun _ _ h => f.strictMono h
  have hf_adj : ∀ i j : Fin 4, i < j → adjDiff (f i) (f j) = true := fun i j h =>
    hV_adj (f i) (hf_mem i) (f j) (hf_mem j) (hf_lt i j h)
  let s : List Nat := [f 0, f 1, f 2, f 3]
  have hs_lt : s.Pairwise (· < ·) := by
    simp only [s, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, false_implies, implies_true, List.Pairwise.nil, and_true]
    exact ⟨⟨hf_lt 0 1 (by decide), hf_lt 0 2 (by decide), hf_lt 0 3 (by decide)⟩,
      ⟨hf_lt 1 2 (by decide), hf_lt 1 3 (by decide)⟩, hf_lt 2 3 (by decide)⟩
  have hs_mem : ∀ n ∈ s, n ∈ n01Vals := by
    intro n hn
    simp only [s, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl <;> exact hV_n01 _ (hf_mem _)
  have hsub : s.Sublist n01Vals := sublist_of_pairwise_lt hs_lt n01Vals_pairwise_lt hs_mem
  have htrue : hasClique4 n01Vals = true :=
    hasClique4_eq_true_of_sublist hsub
      (hf_adj 0 1 (by decide)) (hf_adj 0 2 (by decide)) (hf_adj 0 3 (by decide))
      (hf_adj 1 2 (by decide)) (hf_adj 1 3 (by decide)) (hf_adj 2 3 (by decide))
  rw [n01_no_4clique] at htrue
  exact Bool.false_ne_true htrue

end Paley101

theorem ramsey_number_six_six_lower_bound :
    ∃ G : SimpleGraph (Fin 101), G.CliqueFree 6 ∧ (Gᶜ).CliqueFree 6 :=
  ⟨Paley101.paleyZ, Paley101.paleyZ_cliqueFree,
    Paley101.paleyZ_compl_cliqueFree Paley101.paleyZ_cliqueFree⟩

end OpenProofs.RamseyNumbers
