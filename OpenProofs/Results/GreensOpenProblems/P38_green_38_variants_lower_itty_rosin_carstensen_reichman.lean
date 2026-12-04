import FormalConjectures.GreensOpenProblems.«38»

/-!
# `Green38.green_38.variants.lower_itty_rosin_carstensen_reichman`

Upstream: `Green38.green_38.variants.lower_itty_rosin_carstensen_reichman` (category research solved),
`FormalConjectures/GreensOpenProblems/38.lean` line 125.
Proof idea: Apply the one-step rich-port-system lift to the Polak–Schrijver 367-word independent set
with 8 private pairs and 367-word auxiliary set `X` in `C_7^⊠5` to obtain an independent set of size
`(367 - 8)^2 + 367 * 8 + 8 * 367 = 134753` in `𝔽₇ 10`, verified purely by kernel `decide` via
non-recursive list combinators. Cartesian products and zero-padding yield
`134753 ^ (n / 10) ≤ LargestAdmissibleCardinality n` for every `n`.
-/

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

open Filter Set
open scoped Pointwise
open Green38

namespace OpenProofs.Green38

private abbrev Word5 := ℕ × ℕ × ℕ × ℕ × ℕ

private def wordToVec (w : Word5) : 𝔽₇ 5 :=
  ![(w.1 : ZMod 7), (w.2.1 : ZMod 7), (w.2.2.1 : ZMod 7), (w.2.2.2.1 : ZMod 7), (w.2.2.2.2 : ZMod 7)]

private def wordValidB (w : Word5) : Bool :=
  decide (w.1 < 7) && decide (w.2.1 < 7) && decide (w.2.2.1 < 7) &&
    decide (w.2.2.2.1 < 7) && decide (w.2.2.2.2 < 7)

private def beq5 (u v : Word5) : Bool :=
  u.1 == v.1 && u.2.1 == v.2.1 && u.2.2.1 == v.2.2.1 &&
    u.2.2.2.1 == v.2.2.2.1 && u.2.2.2.2 == v.2.2.2.2

private def near7 (a b : ℕ) : Bool :=
  let d := if a ≤ b then b - a else a - b
  d ≤ 1 || d == 6

private def wconf5 (u v : Word5) : Bool :=
  near7 u.1 v.1 && near7 u.2.1 v.2.1 && near7 u.2.2.1 v.2.2.1 &&
    near7 u.2.2.2.1 v.2.2.2.1 && near7 u.2.2.2.2 v.2.2.2.2

private def conf5 (u v : Word5) : Prop := wconf5 u v = true

private instance (u v : Word5) : Decidable (conf5 u v) :=
  inferInstanceAs (Decidable (wconf5 u v = true))

private def Indep5 (S : Finset Word5) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, conf5 u v → u = v

private def pairwiseOK5 (l : List Word5) : Bool :=
  l.tails.all fun tail =>
    match tail with
    | [] => true
    | u :: us => us.all (fun v => !(wconf5 u v))

private def crossOK5 (a b : List Word5) : Bool :=
  a.all fun u => b.all fun v => !(wconf5 u v)

private def blocksOK5 (bs : List (List Word5)) : Bool :=
  bs.tails.all fun tail =>
    match tail with
    | [] => true
    | b :: rest => pairwiseOK5 b && rest.all (crossOK5 b)

private lemma beq5_iff (u v : Word5) : beq5 u v = true ↔ u = v := by
  rcases u with ⟨u0, u1, u2, u3, u4⟩
  rcases v with ⟨v0, v1, v2, v3, v4⟩
  simp [beq5, Bool.and_eq_true, beq_iff_eq, and_assoc]

private lemma wordValidB_iff (w : Word5) :
    wordValidB w = true ↔
      w.1 < 7 ∧ w.2.1 < 7 ∧ w.2.2.1 < 7 ∧ w.2.2.2.1 < 7 ∧ w.2.2.2.2 < 7 := by
  simp [wordValidB, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

private lemma bool_eq_or_eq_not (c b : Bool) : c = b ∨ c = !b := by
  cases c <;> cases b <;> simp

private lemma near7_refl (a : ℕ) : near7 a a = true := by simp [near7]

private lemma near7_symm (a b : ℕ) : near7 a b = near7 b a := by
  unfold near7
  split_ifs
  · have : a = b := by omega
    subst this; rfl
  · rfl
  · rfl
  · omega

private lemma near7_of_zmod_mem {a b : ℕ} (ha : a < 7) (hb : b < 7)
    (h : (a : ZMod 7) - (b : ZMod 7) ∈ ({-1, 0, 1} : Finset (ZMod 7))) :
    near7 a b = true := by
  interval_cases a <;> interval_cases b <;> revert h <;> decide

private lemma wconf5_refl (u : Word5) : wconf5 u u = true := by simp [wconf5, near7_refl]

private lemma wconf5_symm (u v : Word5) : wconf5 u v = wconf5 v u := by
  simp [wconf5, near7_symm]

private lemma conf5_refl (u : Word5) : conf5 u u := wconf5_refl u

private lemma conf5_symm {u v : Word5} (h : conf5 u v) : conf5 v u := by
  unfold conf5 at *; rw [wconf5_symm]; exact h

private lemma not_conf5_of_indep {S : Finset Word5} (hS : Indep5 S) {x y : Word5}
    (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) : ¬ conf5 x y :=
  fun h => hne (hS x hx y hy h)

private lemma zmod7_natCast_inj {a b : ℕ} (ha : a < 7) (hb : b < 7)
    (h : (a : ZMod 7) = (b : ZMod 7)) : a = b := by
  have hv := congrArg ZMod.val h
  rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hv

private lemma wordToVec_inj {u v : Word5}
    (hu : wordValidB u = true) (hv : wordValidB v = true)
    (heq : wordToVec u = wordToVec v) : u = v := by
  obtain ⟨hu0, hu1, hu2, hu3, hu4⟩ := (wordValidB_iff u).mp hu
  obtain ⟨hv0, hv1, hv2, hv3, hv4⟩ := (wordValidB_iff v).mp hv
  have h0 : u.1 = v.1 := zmod7_natCast_inj hu0 hv0 (by simpa [wordToVec] using congr_fun heq 0)
  have h1 : u.2.1 = v.2.1 := zmod7_natCast_inj hu1 hv1 (by simpa [wordToVec] using congr_fun heq 1)
  have h2 : u.2.2.1 = v.2.2.1 := zmod7_natCast_inj hu2 hv2 (by simpa [wordToVec] using congr_fun heq 2)
  have h3 : u.2.2.2.1 = v.2.2.2.1 := zmod7_natCast_inj hu3 hv3 (by simpa [wordToVec] using congr_fun heq 3)
  have h4 : u.2.2.2.2 = v.2.2.2.2 := zmod7_natCast_inj hu4 hv4 (by simpa [wordToVec] using congr_fun heq 4)
  rcases u with ⟨u0, u1, u2, u3, u4⟩
  rcases v with ⟨v0, v1, v2, v3, v4⟩
  simp_all

private lemma conf5_of_vec_sub {u v : Word5}
    (hu : wordValidB u = true) (hv : wordValidB v = true)
    (hsub : ∀ i : Fin 5, (wordToVec u - wordToVec v) i ∈ ({-1, 0, 1} : Finset (ZMod 7))) :
    conf5 u v := by
  obtain ⟨hu0, hu1, hu2, hu3, hu4⟩ := (wordValidB_iff u).mp hu
  obtain ⟨hv0, hv1, hv2, hv3, hv4⟩ := (wordValidB_iff v).mp hv
  have hn0 := near7_of_zmod_mem hu0 hv0 (by simpa [wordToVec] using hsub 0)
  have hn1 := near7_of_zmod_mem hu1 hv1 (by simpa [wordToVec] using hsub 1)
  have hn2 := near7_of_zmod_mem hu2 hv2 (by simpa [wordToVec] using hsub 2)
  have hn3 := near7_of_zmod_mem hu3 hv3 (by simpa [wordToVec] using hsub 3)
  have hn4 := near7_of_zmod_mem hu4 hv4 (by simpa [wordToVec] using hsub 4)
  simp [conf5, wconf5, hn0, hn1, hn2, hn3, hn4]

private lemma pairwiseOK5_cons {x : Word5} {xs : List Word5} :
    pairwiseOK5 (x :: xs) = (xs.all (fun v => !(wconf5 x v)) && pairwiseOK5 xs) := by
  simp [pairwiseOK5, List.tails_cons]

private lemma pairwiseOK5_append {a b : List Word5}
    (ha : pairwiseOK5 a = true) (hb : pairwiseOK5 b = true) (hab : crossOK5 a b = true) :
    pairwiseOK5 (a ++ b) = true := by
  induction a with
  | nil => simpa using hb
  | cons x xs ih =>
    rw [List.cons_append, pairwiseOK5_cons, Bool.and_eq_true]
    rw [pairwiseOK5_cons, Bool.and_eq_true] at ha
    simp only [crossOK5, List.all_cons, Bool.and_eq_true] at hab
    refine ⟨?_, ih ha.2 hab.2⟩
    rw [List.all_append, Bool.and_eq_true]
    exact ⟨ha.1, hab.1⟩

private lemma crossOK5_flatten {b : List Word5} {rest : List (List Word5)}
    (h : rest.all (crossOK5 b) = true) : crossOK5 b rest.flatten = true := by
  rw [crossOK5, List.all_eq_true]
  intro u hu
  rw [List.all_eq_true]
  intro v hv
  obtain ⟨c, hc, hvc⟩ := List.mem_flatten.mp hv
  have hbc : crossOK5 b c = true := List.all_eq_true.mp h c hc
  exact List.all_eq_true.mp (List.all_eq_true.mp hbc u hu) v hvc

private lemma pairwiseOK5_flatten {bs : List (List Word5)} (h : blocksOK5 bs = true) :
    pairwiseOK5 bs.flatten = true := by
  induction bs with
  | nil => simp [pairwiseOK5]
  | cons b rest ih =>
    simp only [blocksOK5, List.tails_cons, List.all_cons, Bool.and_eq_true] at h
    rw [List.flatten_cons]
    exact pairwiseOK5_append h.1.1 (ih h.2) (crossOK5_flatten h.1.2)

private lemma pairwiseOK5_eq_of_conf5 {l : List Word5} (hl : pairwiseOK5 l = true)
    {u v : Word5} (hu : u ∈ l) (hv : v ∈ l) (hc : conf5 u v) : u = v := by
  induction l with
  | nil => simp at hu
  | cons x xs ih =>
    rw [pairwiseOK5_cons, Bool.and_eq_true, List.all_eq_true] at hl
    rcases List.mem_cons.mp hu with rfl | hu'
    · rcases List.mem_cons.mp hv with rfl | hv'
      · rfl
      · have := hl.1 v hv'; unfold conf5 at hc; simp [hc] at this
    · rcases List.mem_cons.mp hv with rfl | hv'
      · have := hl.1 u hu'; have hc' := conf5_symm hc; unfold conf5 at hc'; simp [hc'] at this
      · exact ih hl.2 hu' hv'

private lemma pairwiseOK5_nodup {l : List Word5} (hl : pairwiseOK5 l = true) : l.Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [pairwiseOK5_cons, Bool.and_eq_true, List.all_eq_true] at hl
    rw [List.nodup_cons]
    refine ⟨fun hx => ?_, ih hl.2⟩
    have := hl.1 x hx
    simp [wconf5_refl] at this

/-! ### Abstract one-step port-system lift on `Word5` -/

private def epO5 (ep : Bool → Word5 → Word5) (o : Option Bool) (r : Word5) : Word5 :=
  match o with
  | none => r
  | some c => ep c r

private def Xc5 (X P : Finset Word5) (ep : Bool → Word5 → Word5) (c : Bool) : Finset Word5 :=
  X.filter fun x => ∃ r ∈ P, conf5 x (ep c r)

private def cls5 (X P : Finset Word5) (ep : Bool → Word5 → Word5) (x : Word5) : Option Bool :=
  if x ∈ Xc5 X P ep false then some false
  else if x ∈ Xc5 X P ep true then some true
  else none

private def core5 (I P : Finset Word5) : Finset (Word5 × Word5) :=
  (I \ P) ×ˢ (I \ P)

private def hstrip5 (X P : Finset Word5) (ep : Bool → Word5 → Word5) (r : Word5) :
    Finset (Word5 × Word5) :=
  X.image fun x => (x, epO5 ep (cls5 X P ep x) r)

private def vstrip5 (X P : Finset Word5) (ep : Bool → Word5 → Word5) (t : Word5) :
    Finset (Word5 × Word5) :=
  X.image fun y => (epO5 ep ((cls5 X P ep y).map Bool.not) t, y)

private def liftSet5 (I X P : Finset Word5) (ep : Bool → Word5 → Word5) :
    Finset (Word5 × Word5) :=
  core5 I P ∪ P.biUnion (hstrip5 X P ep) ∪ P.biUnion (vstrip5 X P ep)

private lemma epO5_eq_ep {P : Finset Word5} {ep : Bool → Word5 → Word5} {side : Word5 → Bool}
    (hep_parent : ∀ r ∈ P, ep (side r) r = r) {r : Word5} (hr : r ∈ P) (o : Option Bool) :
    epO5 ep o r = ep (o.getD (side r)) r := by
  cases o with
  | none => exact (hep_parent r hr).symm
  | some c => rfl

private lemma Xc5_disjoint {X P : Finset Word5} {ep : Bool → Word5 → Word5}
    (hsep : ∀ x ∈ X, ¬ ((∃ r ∈ P, conf5 x (ep false r)) ∧ (∃ r ∈ P, conf5 x (ep true r)))) :
    Disjoint (Xc5 X P ep false) (Xc5 X P ep true) := by
  rw [Finset.disjoint_left]
  intro x h0 h1
  obtain ⟨hx, hr0⟩ := Finset.mem_filter.mp h0
  obtain ⟨-, hr1⟩ := Finset.mem_filter.mp h1
  exact hsep x hx ⟨hr0, hr1⟩

private lemma cls5_eq_some_of_mem_Xc5 {X P : Finset Word5} {ep : Bool → Word5 → Word5}
    (hsep : ∀ x ∈ X, ¬ ((∃ r ∈ P, conf5 x (ep false r)) ∧ (∃ r ∈ P, conf5 x (ep true r))))
    {c : Bool} {x : Word5} (hx : x ∈ Xc5 X P ep c) :
    cls5 X P ep x = some c := by
  cases c
  · rw [cls5, if_pos hx]
  · have h0 : x ∉ Xc5 X P ep false := fun h => Finset.disjoint_left.mp (Xc5_disjoint hsep) h hx
    rw [cls5, if_neg h0, if_pos hx]

private lemma mem_Xc5_of_conf5_epO5 {X P : Finset Word5} {ep : Bool → Word5 → Word5}
    {side : Word5 → Bool} (hep_parent : ∀ r ∈ P, ep (side r) r = r)
    {x : Word5} (hx : x ∈ X) {o : Option Bool} {r : Word5} (hr : r ∈ P)
    (h : conf5 x (epO5 ep o r)) : x ∈ Xc5 X P ep (o.getD (side r)) := by
  rw [epO5_eq_ep hep_parent hr] at h
  exact Finset.mem_filter.mpr ⟨hx, r, hr, h⟩

private lemma not_conf5_core_epO5 {I P : Finset Word5} {ep : Bool → Word5 → Word5}
    {side : Word5 → Bool} (hI : Indep5 I) (hP : P ⊆ I)
    (hep_parent : ∀ r ∈ P, ep (side r) r = r)
    (hprivate : ∀ r ∈ P, ∀ w ∈ I, conf5 (ep (!side r) r) w → w = r)
    {w : Word5} (hw : w ∈ I) (hwp : w ∉ P) (o : Option Bool) {r : Word5} (hr : r ∈ P) :
    ¬ conf5 w (epO5 ep o r) := by
  rw [epO5_eq_ep hep_parent hr]
  rcases bool_eq_or_eq_not (o.getD (side r)) (side r) with hc | hc
  · rw [hc, hep_parent r hr]
    exact not_conf5_of_indep hI hw (hP hr) (fun he => hwp (he ▸ hr))
  · rw [hc]
    intro h
    exact hwp ((hprivate r hr w hw (conf5_symm h)) ▸ hr)

private lemma not_conf5_epO5_epO5 {I P : Finset Word5} {ep : Bool → Word5 → Word5}
    (hI : Indep5 I) (hP : P ⊆ I)
    (hP_indep : ∀ c : Bool, ∀ r ∈ P, ∀ s ∈ P, r ≠ s → ¬ conf5 (ep c r) (ep c s))
    (o : Option Bool) {r s : Word5} (hr : r ∈ P) (hs : s ∈ P) (hrs : r ≠ s) :
    ¬ conf5 (epO5 ep o r) (epO5 ep o s) := by
  cases o with
  | none => exact not_conf5_of_indep hI (hP hr) (hP hs) hrs
  | some c => exact hP_indep c r hr s hs hrs

private lemma mem_hstrip5 (X P : Finset Word5) (ep : Bool → Word5 → Word5) (r : Word5)
    {p : Word5 × Word5} :
    p ∈ hstrip5 X P ep r ↔ p.1 ∈ X ∧ p.2 = epO5 ep (cls5 X P ep p.1) r := by
  constructor
  · intro hp
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨hx, rfl⟩
  · rintro ⟨h1, h2⟩
    exact Finset.mem_image.mpr ⟨p.1, h1, Prod.ext rfl h2.symm⟩

private lemma mem_vstrip5 (X P : Finset Word5) (ep : Bool → Word5 → Word5) (t : Word5)
    {p : Word5 × Word5} :
    p ∈ vstrip5 X P ep t ↔ p.2 ∈ X ∧ p.1 = epO5 ep ((cls5 X P ep p.2).map Bool.not) t := by
  constructor
  · intro hp
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨hy, rfl⟩
  · rintro ⟨h1, h2⟩
    exact Finset.mem_image.mpr ⟨p.2, h1, Prod.ext h2.symm rfl⟩

private lemma not_conf5_hstrip_vstrip {X P : Finset Word5} {ep : Bool → Word5 → Word5}
    {side : Word5 → Bool} (hep_parent : ∀ r ∈ P, ep (side r) r = r)
    (hsep : ∀ x ∈ X, ¬ ((∃ r ∈ P, conf5 x (ep false r)) ∧ (∃ r ∈ P, conf5 x (ep true r))))
    {r t : Word5} (hr : r ∈ P) (ht : t ∈ P) {p q : Word5 × Word5}
    (hp : p ∈ hstrip5 X P ep r) (hq : q ∈ vstrip5 X P ep t) :
    ¬ conf5 p.1 q.1 ∨ ¬ conf5 p.2 q.2 := by
  obtain ⟨hpX, hp2⟩ := (mem_hstrip5 X P ep r).mp hp
  obtain ⟨hqX, hq1⟩ := (mem_vstrip5 X P ep t).mp hq
  by_cases hc1 : conf5 p.1 q.1
  · right
    intro hc2
    have hy : q.2 ∈ Xc5 X P ep ((cls5 X P ep p.1).getD (side r)) := by
      refine mem_Xc5_of_conf5_epO5 hep_parent hqX hr ?_
      rw [← hp2]
      exact conf5_symm hc2
    have hclsy : cls5 X P ep q.2 = some ((cls5 X P ep p.1).getD (side r)) :=
      cls5_eq_some_of_mem_Xc5 hsep hy
    have hx : p.1 ∈ Xc5 X P ep (((cls5 X P ep q.2).map Bool.not).getD (side t)) := by
      refine mem_Xc5_of_conf5_epO5 hep_parent hpX ht ?_
      rw [← hq1]
      exact hc1
    have hclsx : cls5 X P ep p.1 = some (((cls5 X P ep q.2).map Bool.not).getD (side t)) :=
      cls5_eq_some_of_mem_Xc5 hsep hx
    rw [hclsy, Option.map_some, Option.getD_some] at hclsx
    cases hA : cls5 X P ep p.1 with
    | none => rw [hA] at hclsx; simp at hclsx
    | some b => rw [hA] at hclsx; simp at hclsx
  · left
    exact hc1

private lemma disjoint_of_not_conf5 {A B : Finset (Word5 × Word5)}
    (h : ∀ p ∈ A, ∀ q ∈ B, ¬ conf5 p.1 q.1 ∨ ¬ conf5 p.2 q.2) : Disjoint A B := by
  rw [Finset.disjoint_left]
  intro a ha hb
  rcases h a ha a hb with hc | hc
  · exact hc (conf5_refl a.1)
  · exact hc (conf5_refl a.2)

private lemma validCard10_of_lift (I X P : Finset Word5)
    (ep : Bool → Word5 → Word5) (side : Word5 → Bool)
    (hI : Indep5 I) (hX : Indep5 X) (hP : P ⊆ I)
    (hep_parent : ∀ r ∈ P, ep (side r) r = r)
    (hprivate : ∀ r ∈ P, ∀ w ∈ I, conf5 (ep (!side r) r) w → w = r)
    (hP_indep : ∀ c : Bool, ∀ r ∈ P, ∀ s ∈ P, r ≠ s → ¬ conf5 (ep c r) (ep c s))
    (hsep : ∀ x ∈ X, ¬ ((∃ r ∈ P, conf5 x (ep false r)) ∧ (∃ r ∈ P, conf5 x (ep true r))))
    (hIv : ∀ w ∈ I, wordValidB w = true)
    (hXv : ∀ w ∈ X, wordValidB w = true)
    (hEpv : ∀ c : Bool, ∀ r ∈ P, wordValidB (ep c r) = true) :
    (I.card - P.card) * (I.card - P.card) + X.card * P.card + P.card * X.card ∈
      ValidCardinalities 10 := by
  let L := liftSet5 I X P ep
  have hmemL : ∀ p : Word5 × Word5, p ∈ L ↔
      p ∈ core5 I P ∨ (∃ r ∈ P, p ∈ hstrip5 X P ep r) ∨ (∃ t ∈ P, p ∈ vstrip5 X P ep t) := by
    intro p
    simp only [L, liftSet5, Finset.mem_union, Finset.mem_biUnion, or_assoc]
  have hcore_h : ∀ r ∈ P, ∀ p ∈ core5 I P, ∀ q ∈ hstrip5 X P ep r, ¬ conf5 p.2 q.2 := by
    intro r hr p hp q hq
    have hp2 := Finset.mem_sdiff.mp (Finset.mem_product.mp hp).2
    obtain ⟨-, hq2⟩ := (mem_hstrip5 X P ep r).mp hq
    rw [hq2]
    exact not_conf5_core_epO5 hI hP hep_parent hprivate hp2.1 hp2.2 _ hr
  have hcore_v : ∀ t ∈ P, ∀ p ∈ core5 I P, ∀ q ∈ vstrip5 X P ep t, ¬ conf5 p.1 q.1 := by
    intro t ht p hp q hq
    have hp1 := Finset.mem_sdiff.mp (Finset.mem_product.mp hp).1
    obtain ⟨-, hq1⟩ := (mem_vstrip5 X P ep t).mp hq
    rw [hq1]
    exact not_conf5_core_epO5 hI hP hep_parent hprivate hp1.1 hp1.2 _ ht
  have hh_diff : ∀ r ∈ P, ∀ s ∈ P, r ≠ s → ∀ p ∈ hstrip5 X P ep r, ∀ q ∈ hstrip5 X P ep s,
      ¬ conf5 p.1 q.1 ∨ ¬ conf5 p.2 q.2 := by
    intro r hr s hs hrs p hp q hq
    obtain ⟨hpX, hp2⟩ := (mem_hstrip5 X P ep r).mp hp
    obtain ⟨hqX, hq2⟩ := (mem_hstrip5 X P ep s).mp hq
    by_cases h1 : p.1 = q.1
    · right; rw [hp2, hq2, ← h1]; exact not_conf5_epO5_epO5 hI hP hP_indep _ hr hs hrs
    · left; exact not_conf5_of_indep hX hpX hqX h1
  have hv_diff : ∀ t ∈ P, ∀ u ∈ P, t ≠ u → ∀ p ∈ vstrip5 X P ep t, ∀ q ∈ vstrip5 X P ep u,
      ¬ conf5 p.1 q.1 ∨ ¬ conf5 p.2 q.2 := by
    intro t ht u hu htu p hp q hq
    obtain ⟨hpX, hp1⟩ := (mem_vstrip5 X P ep t).mp hp
    obtain ⟨hqX, hq1⟩ := (mem_vstrip5 X P ep u).mp hq
    by_cases h2 : p.2 = q.2
    · left; rw [hp1, hq1, ← h2]; exact not_conf5_epO5_epO5 hI hP hP_indep _ ht hu htu
    · right; exact not_conf5_of_indep hX hpX hqX h2
  have hLindep : ∀ p ∈ L, ∀ q ∈ L, conf5 p.1 q.1 → conf5 p.2 q.2 → p = q := by
    intro p hp q hq hc1 hc2
    rw [hmemL] at hp hq
    rcases hp with hp | ⟨s₁, hs₁, hp⟩ | ⟨t₁, ht₁, hp⟩ <;>
      rcases hq with hq | ⟨s₂, hs₂, hq⟩ | ⟨t₂, ht₂, hq⟩
    · have hp1 := (Finset.mem_sdiff.mp (Finset.mem_product.mp hp).1).1
      have hp2 := (Finset.mem_sdiff.mp (Finset.mem_product.mp hp).2).1
      have hq1 := (Finset.mem_sdiff.mp (Finset.mem_product.mp hq).1).1
      have hq2 := (Finset.mem_sdiff.mp (Finset.mem_product.mp hq).2).1
      exact Prod.ext (hI _ hp1 _ hq1 hc1) (hI _ hp2 _ hq2 hc2)
    · exact (hcore_h s₂ hs₂ p hp q hq hc2).elim
    · exact (hcore_v t₂ ht₂ p hp q hq hc1).elim
    · exact (hcore_h s₁ hs₁ q hq p hp (conf5_symm hc2)).elim
    · by_cases hss : s₁ = s₂
      · subst hss
        obtain ⟨hpX, hp2⟩ := (mem_hstrip5 X P ep s₁).mp hp
        obtain ⟨hqX, hq2⟩ := (mem_hstrip5 X P ep s₁).mp hq
        have h1 : p.1 = q.1 := hX _ hpX _ hqX hc1
        exact Prod.ext h1 (by rw [hp2, hq2, h1])
      · rcases hh_diff s₁ hs₁ s₂ hs₂ hss p hp q hq with h | h
        · exact (h hc1).elim
        · exact (h hc2).elim
    · rcases not_conf5_hstrip_vstrip hep_parent hsep hs₁ ht₂ hp hq with h | h
      · exact (h hc1).elim
      · exact (h hc2).elim
    · exact (hcore_v t₁ ht₁ q hq p hp (conf5_symm hc1)).elim
    · rcases not_conf5_hstrip_vstrip hep_parent hsep hs₂ ht₁ hq hp with h | h
      · exact (h (conf5_symm hc1)).elim
      · exact (h (conf5_symm hc2)).elim
    · by_cases htt : t₁ = t₂
      · subst htt
        obtain ⟨hpX, hp1⟩ := (mem_vstrip5 X P ep t₁).mp hp
        obtain ⟨hqX, hq1⟩ := (mem_vstrip5 X P ep t₁).mp hq
        have h2 : p.2 = q.2 := hX _ hpX _ hqX hc2
        exact Prod.ext (by rw [hp1, hq1, h2]) h2
      · rcases hv_diff t₁ ht₁ t₂ ht₂ htt p hp q hq with h | h
        · exact (h hc1).elim
        · exact (h hc2).elim
  have hLval : ∀ p ∈ L, wordValidB p.1 = true ∧ wordValidB p.2 = true := by
    intro p hp
    rw [hmemL] at hp
    rcases hp with hp | ⟨r, hr, hp⟩ | ⟨t, ht, hp⟩
    · exact ⟨hIv _ (Finset.mem_sdiff.mp (Finset.mem_product.mp hp).1).1,
        hIv _ (Finset.mem_sdiff.mp (Finset.mem_product.mp hp).2).1⟩
    · obtain ⟨hpX, hp2⟩ := (mem_hstrip5 X P ep r).mp hp
      rw [hp2, epO5_eq_ep hep_parent hr]
      exact ⟨hXv _ hpX, hEpv _ r hr⟩
    · obtain ⟨hpX, hp1⟩ := (mem_vstrip5 X P ep t).mp hp
      rw [hp1, epO5_eq_ep hep_parent ht]
      exact ⟨hEpv _ t ht, hXv _ hpX⟩
  have hLcard : L.card = (I.card - P.card) * (I.card - P.card) + X.card * P.card + P.card * X.card := by
    have hsdiff : (I \ P).card = I.card - P.card := by
      have hu : (I \ P) ∪ P = I := Finset.sdiff_union_of_subset hP
      have hc := Finset.card_union_of_disjoint (Finset.sdiff_disjoint (s := P) (t := I))
      rw [hu] at hc
      omega
    have hch : Disjoint (core5 I P) (P.biUnion (hstrip5 X P ep)) := by
      rw [Finset.disjoint_biUnion_right]
      intro r hr
      exact disjoint_of_not_conf5 fun p hp q hq => Or.inr (hcore_h r hr p hp q hq)
    have hcv : Disjoint (core5 I P) (P.biUnion (vstrip5 X P ep)) := by
      rw [Finset.disjoint_biUnion_right]
      intro t ht
      exact disjoint_of_not_conf5 fun p hp q hq => Or.inl (hcore_v t ht p hp q hq)
    have hhv : Disjoint (P.biUnion (hstrip5 X P ep)) (P.biUnion (vstrip5 X P ep)) := by
      rw [Finset.disjoint_biUnion_left]
      intro r hr
      rw [Finset.disjoint_biUnion_right]
      intro t ht
      exact disjoint_of_not_conf5 fun p hp q hq => not_conf5_hstrip_vstrip hep_parent hsep hr ht hp hq
    have hcard_h : (P.biUnion (hstrip5 X P ep)).card = P.card * X.card := by
      rw [Finset.card_biUnion (fun r hr s hs hrs => disjoint_of_not_conf5 (hh_diff r hr s hs hrs))]
      have h1 : ∀ r ∈ P, (hstrip5 X P ep r).card = X.card := fun r _ =>
        Finset.card_image_of_injective _ (fun a b hab => by simpa using congrArg Prod.fst hab)
      rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul]
    have hcard_v : (P.biUnion (vstrip5 X P ep)).card = P.card * X.card := by
      rw [Finset.card_biUnion (fun t ht u hu htu => disjoint_of_not_conf5 (hv_diff t ht u hu htu))]
      have h1 : ∀ t ∈ P, (vstrip5 X P ep t).card = X.card := fun t _ =>
        Finset.card_image_of_injective _ (fun a b hab => by simpa using congrArg Prod.snd hab)
      rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul]
    rw [show L = core5 I P ∪ P.biUnion (hstrip5 X P ep) ∪ P.biUnion (vstrip5 X P ep) from rfl,
      Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hcv, hhv⟩),
      Finset.card_union_of_disjoint hch, core5, Finset.card_product, hsdiff, hcard_h, hcard_v,
      Nat.mul_comm P.card X.card]
  let enc : Word5 × Word5 → 𝔽₇ 10 := fun p => Fin.append (wordToVec p.1) (wordToVec p.2)
  have henc_inj : Set.InjOn enc ↑L := by
    intro p hp q hq heq
    have hpv := hLval p hp
    have hqv := hLval q hq
    have h1 : wordToVec p.1 = wordToVec q.1 := funext fun i => by
      have := congr_fun heq (Fin.castAdd 5 i)
      simpa [enc, Fin.append_left] using this
    have h2 : wordToVec p.2 = wordToVec q.2 := funext fun i => by
      have := congr_fun heq (Fin.natAdd 5 i)
      dsimp only [enc] at this
      rwa [Fin.append_right, Fin.append_right] at this
    exact Prod.ext (wordToVec_inj hpv.1 hqv.1 h1) (wordToVec_inj hpv.2 hqv.2 h2)
  refine ⟨L.image enc, ?_, ?_⟩
  · intro d hd hsmall
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_sub.mp hd
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
    have hpv := hLval p hp
    have hqv := hLval q hq
    have hc1 : conf5 p.1 q.1 := conf5_of_vec_sub hpv.1 hqv.1 fun i => by
      simpa [enc, Fin.append_left] using hsmall (Fin.castAdd 5 i)
    have hc2 : conf5 p.2 q.2 := conf5_of_vec_sub hpv.2 hqv.2 fun i => by
      have := hsmall (Fin.natAdd 5 i)
      dsimp only [enc, Pi.sub_apply] at this
      rwa [Fin.append_right, Fin.append_right] at this
    have hpq : p = q := hLindep p hp q hq hc1 hc2
    rw [hpq, sub_self]
  · rw [Finset.card_image_of_injOn henc_inj, hLcard]

private lemma validCard10_of_lists (Ibs Xbs : List (List Word5)) (Ps : List Word5)
    (ep : Bool → Word5 → Word5) (side : Word5 → Bool)
    (hIok : blocksOK5 Ibs = true) (hXok : blocksOK5 Xbs = true) (hPnd : Ps.Nodup)
    (hPsub : Ps.all (fun r => Ibs.any (fun b => b.any (beq5 r))) = true)
    (hEpPar : Ps.all (fun r => beq5 (ep (side r) r) r) = true)
    (hPriv : Ps.all (fun r => Ibs.all (fun b => b.all (fun w => !(wconf5 (ep (!side r) r) w) || beq5 w r))) = true)
    (hPindF : Ps.all (fun r => Ps.all (fun s => beq5 r s || !(wconf5 (ep false r) (ep false s)))) = true)
    (hPindT : Ps.all (fun r => Ps.all (fun s => beq5 r s || !(wconf5 (ep true r) (ep true s)))) = true)
    (hSep : Xbs.all (fun b => b.all (fun x =>
      !((Ps.any (fun r => wconf5 x (ep false r))) && (Ps.any (fun r => wconf5 x (ep true r)))))) = true)
    (hIval : Ibs.all (fun b => b.all wordValidB) = true)
    (hXval : Xbs.all (fun b => b.all wordValidB) = true)
    (hEpval : Ps.all (fun r => wordValidB (ep false r) && wordValidB (ep true r)) = true) :
    (Ibs.flatten.length - Ps.length) * (Ibs.flatten.length - Ps.length) +
      Xbs.flatten.length * Ps.length + Ps.length * Xbs.flatten.length ∈ ValidCardinalities 10 := by
  have hIpw : pairwiseOK5 Ibs.flatten = true := pairwiseOK5_flatten hIok
  have hXpw : pairwiseOK5 Xbs.flatten = true := pairwiseOK5_flatten hXok
  have hIcard : Ibs.flatten.toFinset.card = Ibs.flatten.length :=
    List.toFinset_card_of_nodup (pairwiseOK5_nodup hIpw)
  have hXcard : Xbs.flatten.toFinset.card = Xbs.flatten.length :=
    List.toFinset_card_of_nodup (pairwiseOK5_nodup hXpw)
  have hPcard : Ps.toFinset.card = Ps.length := List.toFinset_card_of_nodup hPnd
  rw [← hIcard, ← hXcard, ← hPcard]
  refine validCard10_of_lift Ibs.flatten.toFinset Xbs.flatten.toFinset Ps.toFinset ep side
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro u hu v hv hc
    exact pairwiseOK5_eq_of_conf5 hIpw (List.mem_toFinset.mp hu) (List.mem_toFinset.mp hv) hc
  · intro u hu v hv hc
    exact pairwiseOK5_eq_of_conf5 hXpw (List.mem_toFinset.mp hu) (List.mem_toFinset.mp hv) hc
  · intro r hr
    have h1 := List.all_eq_true.mp hPsub r (List.mem_toFinset.mp hr)
    obtain ⟨b, hb, hb'⟩ := List.any_eq_true.mp h1
    obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp hb'
    have hreq : r = w := (beq5_iff r w).mp hwr
    exact List.mem_toFinset.mpr (hreq ▸ List.mem_flatten.mpr ⟨b, hb, hw⟩)
  · intro r hr
    exact (beq5_iff _ _).mp (List.all_eq_true.mp hEpPar r (List.mem_toFinset.mp hr))
  · intro r hr w hw hc
    obtain ⟨b, hb, hwb⟩ := List.mem_flatten.mp (List.mem_toFinset.mp hw)
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp
      (List.all_eq_true.mp hPriv r (List.mem_toFinset.mp hr)) b hb) w hwb
    unfold conf5 at hc
    rw [hc] at h1
    exact (beq5_iff w r).mp (by simpa using h1)
  · intro c r hr s hs hrs hc
    cases c
    · have h1 := List.all_eq_true.mp (List.all_eq_true.mp hPindF r (List.mem_toFinset.mp hr))
        s (List.mem_toFinset.mp hs)
      unfold conf5 at hc; rw [hc] at h1
      exact hrs ((beq5_iff r s).mp (by simpa using h1))
    · have h1 := List.all_eq_true.mp (List.all_eq_true.mp hPindT r (List.mem_toFinset.mp hr))
        s (List.mem_toFinset.mp hs)
      unfold conf5 at hc; rw [hc] at h1
      exact hrs ((beq5_iff r s).mp (by simpa using h1))
  · rintro x hx ⟨⟨r, hr, hcr⟩, ⟨s, hs, hcs⟩⟩
    obtain ⟨b, hb, hxb⟩ := List.mem_flatten.mp (List.mem_toFinset.mp hx)
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp hSep b hb) x hxb
    have ha0 : Ps.any (fun r => wconf5 x (ep false r)) = true :=
      List.any_eq_true.mpr ⟨r, List.mem_toFinset.mp hr, hcr⟩
    have ha1 : Ps.any (fun r => wconf5 x (ep true r)) = true :=
      List.any_eq_true.mpr ⟨s, List.mem_toFinset.mp hs, hcs⟩
    rw [ha0, ha1] at h1
    exact absurd h1 (by decide)
  · intro w hw
    obtain ⟨b, hb, hwb⟩ := List.mem_flatten.mp (List.mem_toFinset.mp hw)
    exact List.all_eq_true.mp (List.all_eq_true.mp hIval b hb) w hwb
  · intro w hw
    obtain ⟨b, hb, hwb⟩ := List.mem_flatten.mp (List.mem_toFinset.mp hw)
    exact List.all_eq_true.mp (List.all_eq_true.mp hXval b hb) w hwb
  · intro c r hr
    have h1 := List.all_eq_true.mp hEpval r (List.mem_toFinset.mp hr)
    simp only [Bool.and_eq_true] at h1
    cases c
    · exact h1.1
    · exact h1.2

/-! ### Explicit Polak–Schrijver port-system data (pre-unpacked base-7 digits) -/

private def polakI1 : List Word5 :=
  [(0, 2, 0, 2, 0), (0, 2, 1, 1, 2), (0, 2, 2, 0, 4), (0, 2, 3, 0, 6), (0, 2, 4, 6, 1),
   (0, 2, 5, 5, 3), (0, 3, 6, 4, 5), (0, 3, 0, 4, 0), (0, 3, 0, 3, 2), (0, 3, 1, 2, 4),
   (0, 3, 2, 2, 6), (0, 3, 3, 1, 1), (0, 3, 4, 0, 3), (1, 4, 1, 4, 4), (1, 4, 2, 3, 1),
   (1, 4, 3, 2, 3), (1, 4, 4, 1, 5), (1, 4, 5, 1, 0), (1, 5, 6, 0, 2), (1, 5, 0, 6, 4),
   (1, 5, 1, 6, 6), (1, 5, 2, 5, 1), (1, 5, 3, 4, 3), (1, 5, 4, 3, 0), (1, 5, 5, 2, 2),
   (1, 6, 6, 1, 4), (1, 6, 0, 1, 6), (1, 6, 1, 0, 1), (1, 6, 2, 6, 3), (1, 6, 3, 5, 5),
   (1, 6, 4, 5, 0), (1, 6, 5, 4, 2), (1, 0, 6, 3, 6), (1, 0, 0, 2, 1), (1, 0, 1, 1, 3),
   (1, 0, 2, 0, 5), (1, 0, 3, 0, 0), (1, 0, 4, 6, 2), (1, 0, 5, 5, 4), (1, 1, 6, 5, 6),
   (1, 1, 0, 4, 1), (1, 1, 0, 3, 3), (1, 1, 1, 2, 5), (1, 1, 2, 2, 0), (1, 1, 3, 1, 2),
   (1, 1, 4, 0, 4), (1, 1, 5, 0, 6), (1, 2, 6, 6, 1), (1, 2, 0, 5, 3), (1, 2, 1, 4, 5),
   (1, 2, 2, 4, 0), (1, 2, 2, 3, 2), (1, 2, 3, 2, 4), (1, 2, 4, 2, 6), (1, 2, 5, 1, 1),
   (1, 3, 6, 0, 3), (1, 3, 0, 6, 5), (1, 3, 1, 6, 0), (1, 3, 2, 5, 2), (1, 3, 3, 4, 4),
   (1, 3, 4, 4, 6), (1, 3, 4, 3, 1), (2, 4, 0, 1, 0), (2, 4, 1, 0, 2), (2, 4, 2, 6, 4),
   (2, 4, 3, 6, 6), (2, 4, 4, 5, 1), (2, 4, 5, 4, 3), (2, 5, 6, 3, 0), (2, 5, 0, 2, 2),
   (2, 5, 1, 1, 4), (2, 5, 2, 1, 6), (2, 5, 3, 0, 1), (2, 5, 4, 6, 3), (2, 5, 5, 5, 5),
   (2, 6, 6, 5, 0), (2, 6, 0, 4, 2), (2, 6, 0, 3, 4), (2, 6, 1, 3, 6), (2, 6, 2, 2, 1),
   (2, 6, 3, 1, 3), (2, 6, 4, 0, 5), (2, 6, 5, 0, 0), (2, 0, 6, 6, 2), (2, 0, 0, 5, 4),
   (2, 0, 1, 5, 6), (2, 0, 2, 4, 1), (2, 0, 2, 3, 3), (2, 0, 3, 2, 5), (2, 0, 4, 2, 0),
   (2, 0, 5, 1, 2), (2, 1, 6, 0, 4)]

private def polakI2 : List Word5 :=
  [(2, 1, 0, 0, 6), (2, 1, 1, 6, 1), (2, 1, 2, 5, 3), (2, 1, 3, 4, 5), (2, 1, 4, 4, 0),
   (2, 1, 4, 3, 2), (2, 2, 6, 2, 6), (2, 2, 0, 1, 1), (2, 2, 1, 0, 3), (2, 2, 2, 6, 5),
   (2, 2, 3, 6, 0), (2, 2, 4, 5, 2), (2, 2, 5, 4, 4), (2, 3, 6, 3, 1), (2, 3, 0, 2, 3),
   (2, 3, 1, 1, 5), (2, 3, 2, 1, 0), (2, 3, 3, 0, 2), (2, 3, 4, 6, 4), (2, 3, 5, 6, 6),
   (3, 4, 1, 3, 0), (3, 4, 2, 2, 2), (3, 4, 3, 1, 4), (3, 4, 4, 1, 6), (3, 4, 5, 0, 1),
   (3, 5, 6, 6, 3), (3, 5, 0, 5, 5), (3, 5, 1, 5, 0), (3, 5, 2, 4, 2), (3, 5, 2, 3, 4),
   (3, 5, 3, 3, 6), (3, 5, 4, 2, 1), (3, 5, 5, 1, 3), (3, 6, 6, 0, 5), (3, 6, 0, 0, 0),
   (3, 6, 1, 6, 2), (3, 6, 2, 5, 4), (3, 6, 3, 5, 6), (3, 6, 4, 4, 1), (3, 6, 4, 3, 3),
   (3, 0, 6, 2, 0), (3, 0, 0, 1, 2), (3, 0, 1, 0, 4), (3, 0, 2, 0, 6), (3, 0, 3, 6, 1),
   (3, 0, 4, 5, 3), (3, 0, 5, 4, 5), (3, 1, 6, 3, 2), (3, 1, 0, 2, 4), (3, 1, 1, 2, 6),
   (3, 1, 2, 1, 1), (3, 1, 3, 0, 3), (3, 1, 4, 6, 5), (3, 1, 5, 6, 0), (3, 2, 6, 5, 2),
   (3, 2, 0, 4, 4), (3, 2, 1, 3, 1), (3, 2, 2, 2, 3), (3, 2, 3, 1, 5), (3, 2, 4, 1, 0),
   (3, 2, 5, 0, 2), (3, 3, 6, 6, 4), (3, 3, 0, 6, 6), (3, 3, 1, 5, 1), (3, 3, 2, 4, 3),
   (3, 3, 2, 3, 5), (3, 3, 3, 3, 0), (3, 3, 4, 2, 2), (4, 4, 6, 1, 6), (4, 4, 0, 0, 1),
   (4, 4, 1, 6, 3), (4, 4, 2, 5, 5), (4, 4, 3, 5, 0), (4, 4, 4, 4, 2), (4, 4, 4, 3, 4),
   (4, 4, 5, 3, 6), (4, 5, 6, 2, 1), (4, 5, 0, 1, 3), (4, 5, 1, 0, 5), (4, 5, 2, 0, 0),
   (4, 5, 3, 6, 2), (4, 5, 4, 5, 4), (4, 5, 5, 5, 6), (4, 6, 6, 3, 3), (4, 6, 0, 2, 5),
   (4, 6, 1, 2, 0), (4, 6, 2, 1, 2), (4, 6, 3, 0, 4), (4, 6, 4, 0, 6), (4, 6, 5, 6, 1),
   (4, 0, 6, 5, 3), (4, 0, 0, 4, 5)]

private def polakI3 : List Word5 :=
  [(4, 0, 1, 3, 2), (4, 0, 2, 2, 4), (4, 0, 3, 2, 6), (4, 0, 4, 1, 1), (4, 0, 5, 0, 3),
   (4, 1, 6, 6, 5), (4, 1, 0, 6, 0), (4, 1, 1, 5, 2), (4, 1, 2, 4, 4), (4, 1, 3, 3, 1),
   (4, 1, 4, 2, 3), (4, 1, 5, 1, 5), (4, 2, 6, 1, 0), (4, 2, 0, 0, 2), (4, 2, 1, 6, 4),
   (4, 2, 2, 6, 6), (4, 2, 3, 5, 1), (4, 2, 4, 4, 3), (4, 2, 4, 3, 5), (4, 3, 6, 2, 2),
   (4, 3, 0, 1, 4), (4, 3, 1, 1, 6), (4, 3, 2, 0, 1), (4, 3, 3, 6, 3), (4, 3, 4, 5, 5),
   (4, 3, 5, 5, 0), (5, 4, 6, 3, 4), (5, 4, 0, 3, 6), (5, 4, 1, 2, 1), (5, 4, 2, 1, 3),
   (5, 4, 3, 0, 5), (5, 4, 4, 0, 0), (5, 4, 5, 6, 2), (5, 5, 6, 5, 4), (5, 5, 0, 5, 6),
   (5, 5, 1, 4, 1), (5, 5, 1, 3, 3), (5, 5, 2, 2, 5), (5, 5, 3, 2, 0), (5, 5, 4, 1, 2),
   (5, 5, 5, 0, 4), (5, 6, 6, 0, 6), (5, 6, 0, 6, 1), (5, 6, 1, 5, 3), (5, 6, 2, 4, 5),
   (5, 6, 3, 3, 2), (5, 6, 4, 2, 4), (5, 6, 5, 2, 6), (5, 0, 6, 1, 1), (5, 0, 0, 0, 3),
   (5, 0, 1, 6, 5), (5, 0, 2, 6, 0), (5, 0, 3, 5, 2), (5, 0, 4, 4, 4), (5, 1, 6, 2, 3),
   (5, 1, 0, 1, 5), (5, 1, 1, 1, 0), (5, 1, 2, 0, 2), (5, 1, 3, 6, 4), (5, 1, 5, 5, 1),
   (5, 2, 6, 4, 3), (5, 2, 6, 3, 5), (5, 2, 0, 3, 0), (5, 2, 1, 2, 2), (5, 2, 2, 1, 4),
   (5, 3, 6, 5, 5), (5, 3, 1, 3, 4), (6, 4, 3, 3, 2), (6, 4, 4, 2, 4), (6, 4, 5, 2, 6),
   (6, 5, 6, 1, 1), (6, 5, 0, 0, 3), (6, 5, 2, 6, 0), (6, 5, 3, 5, 2), (6, 5, 4, 4, 4),
   (6, 5, 5, 4, 6), (6, 6, 6, 2, 3), (6, 6, 1, 1, 0), (6, 6, 2, 0, 2), (6, 6, 3, 6, 4),
   (6, 6, 4, 6, 6), (6, 6, 5, 5, 1), (6, 0, 6, 4, 3), (6, 0, 6, 4, 5), (6, 0, 0, 3, 0),
   (6, 0, 1, 2, 2), (6, 0, 2, 1, 4), (6, 0, 3, 1, 6), (6, 0, 4, 0, 1), (6, 0, 5, 6, 3),
   (6, 1, 0, 5, 0), (6, 1, 1, 4, 2)]

private def polakI4 : List Word5 :=
  [(6, 1, 1, 3, 4), (6, 1, 2, 3, 6), (6, 1, 3, 2, 1), (6, 1, 4, 1, 3), (6, 2, 6, 0, 0),
   (6, 2, 0, 6, 2), (6, 2, 1, 5, 4), (6, 2, 2, 5, 6), (6, 2, 3, 4, 1), (6, 2, 3, 3, 3),
   (6, 2, 5, 2, 0), (6, 3, 6, 1, 2), (6, 3, 0, 0, 4), (6, 3, 1, 0, 6), (6, 3, 2, 6, 1),
   (6, 3, 3, 5, 3), (6, 3, 4, 4, 5), (6, 3, 5, 4, 0), (6, 4, 5, 3, 2), (0, 4, 0, 2, 6),
   (0, 4, 1, 1, 1), (0, 4, 2, 0, 3), (0, 4, 4, 6, 0), (0, 4, 5, 5, 2), (0, 5, 6, 4, 4),
   (0, 5, 0, 3, 1), (0, 5, 1, 2, 3), (0, 5, 3, 1, 0), (0, 5, 4, 0, 2), (0, 5, 5, 6, 4),
   (0, 6, 6, 6, 6), (0, 6, 0, 5, 1), (0, 6, 1, 4, 3), (0, 6, 2, 3, 0), (0, 6, 3, 2, 2),
   (0, 6, 4, 1, 4), (0, 6, 5, 1, 6), (0, 0, 6, 0, 1), (0, 0, 0, 6, 3), (0, 0, 1, 5, 5),
   (0, 0, 2, 5, 0), (0, 0, 3, 4, 2), (0, 0, 3, 3, 4), (0, 0, 4, 3, 6), (0, 1, 6, 1, 3),
   (0, 1, 1, 0, 0), (0, 1, 2, 6, 2), (0, 1, 3, 5, 4), (0, 1, 4, 5, 6), (0, 1, 5, 4, 1),
   (0, 2, 6, 2, 5), (0, 0, 5, 2, 1), (0, 1, 0, 0, 5), (0, 2, 5, 3, 3), (0, 3, 5, 6, 5),
   (0, 4, 0, 5, 2), (0, 4, 3, 6, 5), (0, 4, 6, 2, 4), (0, 4, 6, 6, 0), (0, 5, 0, 4, 6),
   (0, 5, 2, 2, 5), (1, 0, 5, 3, 4), (1, 4, 2, 4, 6), (1, 5, 4, 3, 5), (2, 2, 5, 2, 4),
   (2, 4, 6, 1, 5), (2, 4, 6, 5, 1), (3, 2, 0, 4, 6), (3, 4, 0, 3, 5), (3, 4, 0, 4, 3),
   (3, 6, 5, 2, 5), (4, 0, 0, 4, 0), (4, 1, 2, 4, 6), (4, 2, 5, 3, 0), (4, 3, 5, 1, 4),
   (4, 5, 6, 4, 1), (5, 0, 5, 3, 1), (5, 1, 4, 5, 6), (5, 2, 4, 0, 0), (5, 2, 5, 6, 3),
   (5, 3, 0, 5, 0), (5, 3, 1, 4, 2), (5, 3, 3, 2, 0), (5, 3, 4, 1, 2), (5, 6, 3, 4, 0),
   (6, 1, 5, 0, 5), (6, 2, 4, 2, 5), (6, 4, 1, 5, 4), (6, 4, 3, 4, 0), (6, 5, 1, 0, 5),
   (6, 6, 0, 2, 5)]

private def polakX1 : List Word5 :=
  [(0, 2, 0, 2, 0), (0, 1, 0, 1, 2), (0, 0, 0, 0, 4), (0, 0, 0, 6, 6), (0, 6, 0, 5, 1),
   (0, 5, 0, 4, 3), (6, 4, 0, 3, 5), (6, 4, 0, 2, 0), (6, 3, 0, 2, 2), (6, 2, 0, 1, 4),
   (6, 2, 0, 0, 6), (6, 1, 0, 6, 1), (6, 0, 0, 5, 3), (5, 4, 1, 1, 4), (5, 3, 1, 0, 1),
   (5, 2, 1, 6, 3), (5, 1, 1, 5, 5), (5, 1, 1, 4, 0), (4, 0, 1, 3, 2), (4, 6, 1, 2, 4),
   (4, 6, 1, 1, 6), (4, 5, 1, 0, 1), (4, 4, 1, 6, 3), (4, 3, 1, 5, 0), (4, 2, 1, 4, 2),
   (3, 1, 1, 3, 4), (3, 1, 1, 2, 6), (3, 0, 1, 1, 1), (3, 6, 1, 0, 3), (3, 5, 1, 6, 5),
   (3, 5, 1, 5, 0), (3, 4, 1, 4, 2), (2, 3, 1, 3, 6), (2, 2, 1, 2, 1), (2, 1, 1, 1, 3),
   (2, 0, 1, 0, 5), (2, 0, 1, 6, 0), (2, 6, 1, 5, 2), (2, 5, 1, 4, 4), (1, 5, 1, 3, 6),
   (1, 4, 1, 2, 1), (1, 3, 1, 2, 3), (1, 2, 1, 1, 5), (1, 2, 1, 0, 0), (1, 1, 1, 6, 2),
   (1, 0, 1, 5, 4), (1, 0, 1, 4, 6), (0, 6, 1, 3, 1), (0, 5, 1, 2, 3), (0, 4, 1, 1, 5),
   (0, 4, 1, 0, 0), (0, 3, 1, 0, 2), (0, 2, 1, 6, 4), (0, 2, 1, 5, 6), (0, 1, 1, 4, 1),
   (6, 0, 1, 3, 3), (6, 6, 1, 2, 5), (6, 6, 1, 1, 0), (6, 5, 1, 0, 2), (6, 4, 1, 6, 4),
   (6, 4, 1, 5, 6), (6, 3, 1, 5, 1), (5, 1, 2, 2, 0), (5, 0, 2, 1, 2), (5, 6, 2, 0, 4),
   (5, 6, 2, 6, 6), (5, 5, 2, 5, 1), (5, 4, 2, 4, 3), (4, 3, 2, 3, 0), (4, 2, 2, 2, 2),
   (4, 1, 2, 1, 4), (4, 1, 2, 0, 6), (4, 0, 2, 6, 1), (4, 6, 2, 5, 3), (4, 5, 2, 4, 5),
   (3, 5, 2, 3, 0), (3, 4, 2, 2, 2), (3, 3, 2, 2, 4), (3, 3, 2, 1, 6), (3, 2, 2, 0, 1),
   (3, 1, 2, 6, 3), (3, 0, 2, 5, 5), (3, 0, 2, 4, 0), (2, 6, 2, 3, 2), (2, 5, 2, 2, 4),
   (2, 5, 2, 1, 6), (2, 4, 2, 0, 1), (2, 3, 2, 0, 3), (2, 2, 2, 6, 5), (2, 2, 2, 5, 0),
   (2, 1, 2, 4, 2), (1, 0, 2, 3, 4)]

private def polakX2 : List Word5 :=
  [(1, 0, 2, 2, 6), (1, 6, 2, 1, 1), (1, 5, 2, 0, 3), (1, 4, 2, 6, 5), (1, 4, 2, 5, 0),
   (1, 3, 2, 5, 2), (0, 2, 2, 3, 6), (0, 1, 2, 2, 1), (0, 0, 2, 1, 3), (0, 6, 2, 0, 5),
   (0, 6, 2, 6, 0), (0, 5, 2, 5, 2), (0, 4, 2, 4, 4), (6, 3, 2, 3, 1), (6, 2, 2, 2, 3),
   (6, 1, 2, 1, 5), (6, 1, 2, 0, 0), (6, 0, 2, 6, 2), (6, 6, 2, 5, 4), (6, 6, 2, 4, 6),
   (5, 3, 3, 1, 0), (5, 2, 3, 0, 2), (5, 1, 3, 6, 4), (5, 1, 3, 5, 6), (5, 0, 3, 4, 1),
   (4, 6, 3, 3, 3), (4, 5, 3, 2, 5), (4, 5, 3, 1, 0), (4, 4, 3, 0, 2), (4, 3, 3, 0, 4),
   (4, 3, 3, 6, 6), (4, 2, 3, 5, 1), (4, 1, 3, 4, 3), (3, 0, 3, 3, 5), (3, 0, 3, 2, 0),
   (3, 6, 3, 1, 2), (3, 5, 3, 0, 4), (3, 5, 3, 6, 6), (3, 4, 3, 5, 1), (3, 3, 3, 5, 3),
   (2, 2, 3, 3, 0), (2, 1, 3, 2, 2), (2, 0, 3, 1, 4), (2, 0, 3, 0, 6), (2, 6, 3, 6, 1),
   (2, 5, 3, 5, 3), (2, 4, 3, 4, 5), (1, 3, 3, 3, 2), (1, 2, 3, 2, 4), (1, 2, 3, 1, 6),
   (1, 1, 3, 0, 1), (1, 0, 3, 6, 3), (1, 6, 3, 5, 5), (1, 6, 3, 4, 0), (0, 5, 3, 3, 2),
   (0, 4, 3, 2, 4), (0, 3, 3, 1, 1), (0, 2, 3, 0, 3), (0, 1, 3, 6, 5), (0, 1, 3, 5, 0),
   (0, 0, 3, 4, 2), (6, 6, 3, 3, 4), (6, 6, 3, 2, 6), (6, 5, 3, 1, 1), (6, 4, 3, 0, 3),
   (6, 3, 3, 0, 5), (6, 3, 3, 6, 0), (6, 2, 3, 5, 2), (5, 1, 4, 3, 6), (5, 0, 4, 2, 1),
   (5, 6, 4, 1, 3), (5, 5, 4, 0, 5), (5, 5, 4, 6, 0), (5, 4, 4, 5, 2), (5, 3, 4, 5, 4),
   (5, 3, 4, 4, 6), (4, 2, 4, 3, 1), (4, 1, 4, 2, 3), (4, 0, 4, 1, 5), (4, 0, 4, 0, 0),
   (4, 6, 4, 6, 2), (4, 5, 4, 5, 4), (4, 5, 4, 4, 6), (3, 3, 4, 3, 3), (3, 2, 4, 2, 5),
   (3, 2, 4, 1, 0), (3, 1, 4, 0, 2), (3, 0, 4, 6, 4), (3, 0, 4, 5, 6), (3, 6, 4, 4, 1),
   (2, 5, 4, 3, 3), (2, 4, 4, 2, 5)]

private def polakX3 : List Word5 :=
  [(2, 3, 4, 1, 2), (2, 2, 4, 0, 4), (2, 2, 4, 6, 6), (2, 1, 4, 5, 1), (2, 0, 4, 4, 3),
   (1, 6, 4, 3, 5), (1, 6, 4, 2, 0), (1, 5, 4, 1, 2), (1, 4, 4, 0, 4), (1, 3, 4, 6, 1),
   (1, 2, 4, 5, 3), (1, 1, 4, 4, 5), (0, 1, 4, 3, 0), (0, 0, 4, 2, 2), (0, 6, 4, 1, 4),
   (0, 6, 4, 0, 6), (0, 5, 4, 6, 1), (0, 4, 4, 5, 3), (0, 3, 4, 5, 5), (6, 2, 4, 3, 2),
   (6, 1, 4, 2, 4), (6, 1, 4, 1, 6), (6, 0, 4, 0, 1), (6, 6, 4, 6, 3), (6, 5, 4, 5, 5),
   (6, 5, 4, 4, 0), (5, 3, 5, 3, 4), (5, 3, 5, 2, 6), (5, 2, 5, 1, 1), (5, 1, 5, 0, 3),
   (5, 0, 5, 6, 5), (5, 0, 5, 5, 0), (5, 6, 5, 4, 2), (4, 5, 5, 3, 4), (4, 5, 5, 2, 6),
   (4, 4, 5, 1, 1), (4, 3, 5, 1, 3), (4, 2, 5, 0, 5), (4, 2, 5, 6, 0), (4, 1, 5, 5, 2),
   (4, 0, 5, 4, 4), (3, 0, 5, 3, 6), (3, 6, 5, 2, 1), (3, 5, 5, 1, 3), (3, 4, 5, 0, 5),
   (3, 3, 5, 6, 2), (3, 2, 5, 5, 4), (3, 2, 5, 4, 6), (2, 1, 5, 3, 1), (2, 0, 5, 2, 3),
   (2, 6, 5, 1, 5), (2, 6, 5, 0, 0), (2, 5, 5, 6, 2), (2, 4, 5, 5, 4), (1, 2, 5, 3, 3),
   (1, 1, 5, 2, 5), (1, 1, 5, 1, 0), (1, 0, 5, 0, 2), (1, 6, 5, 6, 4), (1, 5, 5, 4, 1),
   (0, 4, 5, 3, 3), (0, 3, 5, 3, 5), (0, 3, 5, 2, 0), (0, 2, 5, 1, 2), (0, 1, 5, 0, 4),
   (6, 5, 5, 3, 5), (6, 3, 5, 1, 4), (5, 3, 6, 6, 2), (5, 2, 6, 5, 4), (5, 2, 6, 4, 6),
   (4, 1, 6, 3, 1), (4, 0, 6, 2, 3), (4, 6, 6, 0, 0), (4, 5, 6, 6, 2), (4, 4, 6, 5, 4),
   (4, 4, 6, 4, 6), (3, 2, 6, 3, 3), (3, 1, 6, 1, 0), (3, 0, 6, 0, 2), (3, 6, 6, 6, 4),
   (3, 6, 6, 5, 6), (3, 5, 6, 4, 1), (2, 4, 6, 3, 3), (1, 5, 6, 3, 5), (2, 3, 6, 2, 0),
   (2, 2, 6, 1, 2), (2, 1, 6, 0, 4), (2, 1, 6, 6, 6), (2, 0, 6, 5, 1), (2, 6, 6, 4, 3),
   (1, 5, 6, 2, 0), (1, 4, 6, 1, 2)]

private def polakX4 : List Word5 :=
  [(1, 3, 6, 1, 4), (1, 3, 6, 0, 6), (1, 2, 6, 6, 1), (1, 1, 6, 5, 3), (0, 0, 6, 3, 0),
   (0, 6, 6, 2, 2), (0, 5, 6, 1, 4), (0, 5, 6, 0, 6), (0, 4, 6, 6, 1), (0, 3, 6, 6, 3),
   (0, 2, 6, 4, 0), (6, 1, 6, 3, 2), (6, 0, 6, 2, 4), (6, 0, 6, 1, 6), (6, 6, 6, 0, 1),
   (6, 5, 6, 6, 3), (6, 4, 6, 5, 5), (6, 4, 6, 4, 0), (4, 3, 6, 4, 1), (5, 2, 0, 2, 6),
   (5, 1, 0, 1, 1), (5, 0, 0, 0, 3), (5, 6, 0, 5, 0), (5, 5, 0, 4, 2), (4, 4, 0, 3, 4),
   (4, 3, 0, 2, 1), (4, 2, 0, 1, 3), (4, 1, 0, 6, 0), (4, 0, 0, 5, 2), (4, 6, 0, 4, 4),
   (3, 6, 0, 3, 6), (3, 5, 0, 2, 1), (3, 4, 0, 1, 3), (3, 3, 0, 0, 0), (3, 2, 0, 6, 2),
   (3, 1, 0, 5, 4), (3, 1, 0, 4, 6), (2, 0, 0, 3, 1), (2, 6, 0, 2, 3), (2, 5, 0, 1, 5),
   (2, 5, 0, 0, 0), (2, 4, 0, 6, 2), (2, 3, 0, 6, 4), (2, 3, 0, 5, 6), (1, 1, 0, 3, 3),
   (1, 0, 0, 1, 0), (1, 6, 0, 0, 2), (1, 5, 0, 6, 4), (1, 5, 0, 5, 6), (1, 4, 0, 4, 1),
   (0, 2, 0, 3, 5), (2, 2, 0, 4, 1), (1, 0, 0, 2, 5), (0, 3, 0, 4, 3), (6, 6, 0, 4, 5),
   (5, 5, 0, 2, 2), (5, 6, 0, 6, 5), (5, 2, 0, 3, 4), (5, 6, 0, 3, 0), (4, 4, 0, 2, 6),
   (4, 2, 0, 0, 5), (2, 3, 1, 4, 4), (5, 4, 1, 0, 6), (4, 3, 1, 5, 5), (0, 2, 2, 4, 4),
   (5, 1, 2, 3, 5), (5, 5, 2, 3, 1), (0, 4, 3, 2, 6), (5, 3, 3, 2, 5), (5, 4, 3, 2, 3),
   (3, 2, 3, 4, 5), (2, 4, 4, 2, 0), (1, 4, 4, 0, 6), (0, 3, 4, 4, 0), (6, 1, 4, 4, 4),
   (4, 4, 4, 3, 1), (2, 3, 5, 4, 1), (1, 5, 5, 5, 6), (0, 0, 5, 5, 0), (0, 6, 5, 4, 3),
   (6, 5, 5, 2, 0), (6, 4, 5, 1, 2), (6, 2, 5, 6, 0), (6, 1, 5, 5, 2), (3, 4, 5, 6, 0),
   (1, 0, 6, 4, 5), (0, 2, 6, 5, 5), (5, 5, 6, 1, 4), (5, 4, 6, 6, 0), (4, 0, 6, 1, 5),
   (3, 2, 6, 2, 5)]

private def polakP : List Word5 :=
  [(1, 3, 4, 4, 6), (3, 4, 0, 3, 5), (5, 3, 1, 3, 4), (4, 4, 6, 1, 6), (6, 0, 6, 4, 5),
   (0, 3, 5, 6, 5), (6, 4, 3, 4, 0), (6, 4, 5, 3, 2)]

private def polakSide (r : Word5) : Bool :=
  if beq5 r (1, 3, 4, 4, 6) then true
  else if beq5 r (3, 4, 0, 3, 5) then false
  else if beq5 r (5, 3, 1, 3, 4) then false
  else if beq5 r (4, 4, 6, 1, 6) then false
  else if beq5 r (6, 0, 6, 4, 5) then false
  else if beq5 r (0, 3, 5, 6, 5) then true
  else if beq5 r (6, 4, 3, 4, 0) then true
  else if beq5 r (6, 4, 5, 3, 2) then false
  else false

private def polakEp (c : Bool) (r : Word5) : Word5 :=
  if beq5 r (1, 3, 4, 4, 6) then (if c == true then (1, 3, 4, 4, 6) else (2, 3, 5, 4, 6))
  else if beq5 r (3, 4, 0, 3, 5) then (if c == false then (3, 4, 0, 3, 5) else (2, 4, 6, 3, 5))
  else if beq5 r (5, 3, 1, 3, 4) then (if c == false then (5, 3, 1, 3, 4) else (5, 3, 2, 3, 5))
  else if beq5 r (4, 4, 6, 1, 6) then (if c == false then (4, 4, 6, 1, 6) else (5, 4, 6, 0, 6))
  else if beq5 r (6, 0, 6, 4, 5) then (if c == false then (6, 0, 6, 4, 5) else (6, 1, 6, 5, 5))
  else if beq5 r (0, 3, 5, 6, 5) then (if c == true then (0, 3, 5, 6, 5) else (6, 3, 5, 0, 5))
  else if beq5 r (6, 4, 3, 4, 0) then (if c == true then (6, 4, 3, 4, 0) else (6, 4, 2, 4, 6))
  else if beq5 r (6, 4, 5, 3, 2) then (if c == false then (6, 4, 5, 3, 2) else (6, 5, 5, 3, 1))
  else r


private theorem ok_I1 : pairwiseOK5 polakI1 = true := by decide
private theorem ok_I2 : pairwiseOK5 polakI2 = true := by decide
private theorem ok_I3 : pairwiseOK5 polakI3 = true := by decide
private theorem ok_I4 : pairwiseOK5 polakI4 = true := by decide
private theorem ok_I12 : crossOK5 polakI1 polakI2 = true := by decide
private theorem ok_I13 : crossOK5 polakI1 polakI3 = true := by decide
private theorem ok_I14 : crossOK5 polakI1 polakI4 = true := by decide
private theorem ok_I23 : crossOK5 polakI2 polakI3 = true := by decide
private theorem ok_I24 : crossOK5 polakI2 polakI4 = true := by decide
private theorem ok_I34 : crossOK5 polakI3 polakI4 = true := by decide
private theorem ok_X1 : pairwiseOK5 polakX1 = true := by decide
private theorem ok_X2 : pairwiseOK5 polakX2 = true := by decide
private theorem ok_X3 : pairwiseOK5 polakX3 = true := by decide
private theorem ok_X4 : pairwiseOK5 polakX4 = true := by decide
private theorem ok_X12 : crossOK5 polakX1 polakX2 = true := by decide
private theorem ok_X13 : crossOK5 polakX1 polakX3 = true := by decide
private theorem ok_X14 : crossOK5 polakX1 polakX4 = true := by decide
private theorem ok_X23 : crossOK5 polakX2 polakX3 = true := by decide
private theorem ok_X24 : crossOK5 polakX2 polakX4 = true := by decide
private theorem ok_X34 : crossOK5 polakX3 polakX4 = true := by decide

private theorem ok_Iblocks : blocksOK5 [polakI1, polakI2, polakI3, polakI4] = true := by
  simp only [blocksOK5, List.tails, List.all_cons, List.all_nil,
    ok_I1, ok_I2, ok_I3, ok_I4, ok_I12, ok_I13, ok_I14, ok_I23, ok_I24, ok_I34]
  rfl

private theorem ok_Xblocks : blocksOK5 [polakX1, polakX2, polakX3, polakX4] = true := by
  simp only [blocksOK5, List.tails, List.all_cons, List.all_nil,
    ok_X1, ok_X2, ok_X3, ok_X4, ok_X12, ok_X13, ok_X14, ok_X23, ok_X24, ok_X34]
  rfl

private theorem ok_Pnd : polakP.Nodup := by decide
private theorem ok_Psub : polakP.all (fun r => [polakI1, polakI2, polakI3, polakI4].any (fun b => b.any (beq5 r))) = true := by decide
private theorem ok_EpPar : polakP.all (fun r => beq5 (polakEp (polakSide r) r) r) = true := by decide
private theorem ok_Priv : polakP.all (fun r => [polakI1, polakI2, polakI3, polakI4].all (fun b => b.all (fun w => !(wconf5 (polakEp (!polakSide r) r) w) || beq5 w r))) = true := by decide
private theorem ok_PindF : polakP.all (fun r => polakP.all (fun s => beq5 r s || !(wconf5 (polakEp false r) (polakEp false s)))) = true := by decide
private theorem ok_PindT : polakP.all (fun r => polakP.all (fun s => beq5 r s || !(wconf5 (polakEp true r) (polakEp true s)))) = true := by decide
private theorem ok_Sep : [polakX1, polakX2, polakX3, polakX4].all (fun b => b.all (fun x => !((polakP.any (fun r => wconf5 x (polakEp false r))) && (polakP.any (fun r => wconf5 x (polakEp true r)))))) = true := by decide
private theorem ok_Ival : [polakI1, polakI2, polakI3, polakI4].all (fun b => b.all wordValidB) = true := by decide
private theorem ok_Xval : [polakX1, polakX2, polakX3, polakX4].all (fun b => b.all wordValidB) = true := by decide
private theorem ok_Epval : polakP.all (fun r => wordValidB (polakEp false r) && wordValidB (polakEp true r)) = true := by decide
private theorem len_I : [polakI1, polakI2, polakI3, polakI4].flatten.length = 367 := by decide
private theorem len_X : [polakX1, polakX2, polakX3, polakX4].flatten.length = 367 := by decide
private theorem len_P : polakP.length = 8 := by decide

private theorem validCard_134753 : 134753 ∈ ValidCardinalities 10 := by
  have h := validCard10_of_lists [polakI1, polakI2, polakI3, polakI4]
    [polakX1, polakX2, polakX3, polakX4] polakP polakEp polakSide
    ok_Iblocks ok_Xblocks ok_Pnd ok_Psub ok_EpPar ok_Priv ok_PindF ok_PindT
    ok_Sep ok_Ival ok_Xval ok_Epval
  rw [len_I, len_X, len_P] at h
  exact h

private lemma one_mem_validCard (n : ℕ) : 1 ∈ ValidCardinalities n := by
  refine ⟨{0}, ?_, by simp⟩
  intro a ha _
  obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_sub.mp ha
  simp only [Finset.mem_singleton] at hx hy
  rw [hx, hy, sub_self]

private lemma validCard_mul {m k a b : ℕ}
    (ha : a ∈ ValidCardinalities m) (hb : b ∈ ValidCardinalities k) :
    a * b ∈ ValidCardinalities (m + k) := by
  obtain ⟨A, hA, rfl⟩ := ha
  obtain ⟨B, hB, rfl⟩ := hb
  let cat : 𝔽₇ m × 𝔽₇ k → 𝔽₇ (m + k) := fun p => Fin.append p.1 p.2
  have hcat_inj : Function.Injective cat := by
    intro p q h
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · simpa [cat, Fin.append_left] using congr_fun h (Fin.castAdd k i)
    · simpa [cat, Fin.append_right] using congr_fun h (Fin.natAdd m i)
  refine ⟨(A ×ˢ B).image cat, ?_, ?_⟩
  · intro d hd hsmall
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_sub.mp hd
    obtain ⟨⟨a₁, b₁⟩, hp1, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨⟨a₂, b₂⟩, hp2, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨ha₁, hb₁⟩ := Finset.mem_product.mp hp1
    obtain ⟨ha₂, hb₂⟩ := Finset.mem_product.mp hp2
    have ha_eq : a₁ - a₂ = 0 := hA (a₁ - a₂) (Finset.sub_mem_sub ha₁ ha₂) fun i => by
      simpa [cat, Fin.append_left] using hsmall (Fin.castAdd k i)
    have hb_eq : b₁ - b₂ = 0 := hB (b₁ - b₂) (Finset.sub_mem_sub hb₁ hb₂) fun i => by
      simpa [cat, Fin.append_right] using hsmall (Fin.natAdd m i)
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa [cat, Fin.append_left] using congr_fun ha_eq j
    · simpa [cat, Fin.append_right] using congr_fun hb_eq j
  · rw [Finset.card_image_of_injective _ hcat_inj, Finset.card_product]

private lemma validCard_mono {m n a : ℕ} (hmn : m ≤ n) (ha : a ∈ ValidCardinalities m) :
    a ∈ ValidCardinalities n := by
  have h := validCard_mul ha (one_mem_validCard (n - m))
  rw [mul_one, Nat.add_sub_of_le hmn] at h
  exact h

private lemma validCard_134753_pow (q : ℕ) : 134753 ^ q ∈ ValidCardinalities (10 * q) := by
  induction q with
  | zero => simpa using one_mem_validCard 0
  | succ q ih =>
    have h := validCard_mul ih validCard_134753
    rw [← pow_succ, ← Nat.mul_succ] at h
    exact h

theorem green_38.variants.lower_itty_rosin_carstensen_reichman (n : ℕ) :
    (134753 : ℝ) ^ (n / 10) ≤ LargestAdmissibleCardinality n := by
  have hmem : 134753 ^ (n / 10) ∈ ValidCardinalities n :=
    validCard_mono (by omega : 10 * (n / 10) ≤ n) (validCard_134753_pow (n / 10))
  have hle : 134753 ^ (n / 10) ≤ sSup (ValidCardinalities n) :=
    le_csSup green_38.test_bound_above hmem
  unfold LargestAdmissibleCardinality
  exact_mod_cast hle

end OpenProofs.Green38
