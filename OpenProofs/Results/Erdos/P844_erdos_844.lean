import FormalConjectures.ErdosProblems.«844»

/-!
# `Erdos844.erdos_844`

Upstream: `Erdos844.erdos_844` (category research solved), `FormalConjectures/ErdosProblems/844.lean` line 61.
Proof idea: Weisenberg's reduction to Chvátal's theorem (1974) for shifted simplicial complexes.
Every pair `a, b ∈ evenOrOddNonSquarefree N` has non-squarefree product (either one factor is
non-squarefree, or both are even so `2 * 2 ∣ a * b`). Conversely, given `A ⊆ Icc 1 N` with
pairwise non-squarefree products, split `A` into squarefree and non-squarefree parts. The
non-squarefree part is at most all non-squarefree elements of `Icc 1 N`. Encoding squarefree
numbers in `Icc 1 N` as subsets `S : Finset (Fin (N + 1))` via
`S ↦ ∏ i ∈ S, Nat.nth Nat.Prime i.val` gives a bijection onto a downward-closed, left-compressed
(shifted) family `F`, sending even squarefree numbers to `{S ∈ F | 0 ∈ S}` and the squarefree
part of `A` to an intersecting subfamily `I ⊆ F`. We prove Chvátal's bound
`I.card ≤ (F.filter (0 ∈ ·)).card` on `Fin (m + 1)` by induction on `m`: apply Erdős–Ko–Rado
`(i, j)`-shifting (strong induction on element-sum weight) to obtain a shifted intersecting family
`K ⊆ F` of the same size; split on membership of `Fin.last m` into `K'` and `K''`, set
`J = {X ∈ K'' | 0 ∉ X ∧ Xᶜ ∈ K''}`, verify `K'' \ J` and `K' ∪ Jᶜ` are both intersecting with
`K'` disjoint from `Jᶜ`, and apply the induction hypothesis to both slices.
-/

open Erdos844

namespace OpenProofs.Erdos844

/- ### Section 1: Chvátal's theorem for shifted simplicial complexes -/

private def Erdos844IsDown {n : ℕ} (F : Finset (Finset (Fin n))) : Prop :=
  ∀ S ∈ F, ∀ T : Finset (Fin n), T ⊆ S → T ∈ F

private def Erdos844IsShifted {n : ℕ} (F : Finset (Finset (Fin n))) : Prop :=
  ∀ S ∈ F, ∀ i j : Fin n, i < j → j ∈ S → i ∉ S → insert i (S.erase j) ∈ F

private def Erdos844IsIntersecting {n : ℕ} (I : Finset (Finset (Fin n))) : Prop :=
  ∀ S ∈ I, ∀ T ∈ I, (S ∩ T).Nonempty

private def erdos844_shiftSet {n : ℕ} (I : Finset (Finset (Fin n))) (i j : Fin n)
    (S : Finset (Fin n)) : Finset (Fin n) :=
  if j ∈ S ∧ i ∉ S ∧ insert i (S.erase j) ∉ I then insert i (S.erase j) else S

private def erdos844_shiftFam {n : ℕ} (I : Finset (Finset (Fin n))) (i j : Fin n) :
    Finset (Finset (Fin n)) :=
  I.image (erdos844_shiftSet I i j)

private def erdos844_weight {n : ℕ} (I : Finset (Finset (Fin n))) : ℕ :=
  ∑ S ∈ I, ∑ x ∈ S, x.val

private lemma erdos844_shiftSet_injOn {n : ℕ} (I : Finset (Finset (Fin n))) (i j : Fin n) :
    Set.InjOn (erdos844_shiftSet I i j) (I : Set (Finset (Fin n))) := by
  intro S hS T hT hEq
  rw [Finset.mem_coe] at hS hT
  by_cases h1 : j ∈ S ∧ i ∉ S ∧ insert i (S.erase j) ∉ I <;>
    by_cases h2 : j ∈ T ∧ i ∉ T ∧ insert i (T.erase j) ∉ I
  · simp only [erdos844_shiftSet, if_pos h1, if_pos h2] at hEq
    have herase : (insert i (S.erase j)).erase i = (insert i (T.erase j)).erase i :=
      congrArg (fun U => U.erase i) hEq
    have hiS : i ∉ S.erase j := fun h => h1.2.1 (Finset.mem_of_mem_erase h)
    have hiT : i ∉ T.erase j := fun h => h2.2.1 (Finset.mem_of_mem_erase h)
    rw [Finset.erase_insert hiS, Finset.erase_insert hiT] at herase
    have hins : insert j (S.erase j) = insert j (T.erase j) := congrArg (insert j) herase
    rwa [Finset.insert_erase h1.1, Finset.insert_erase h2.1] at hins
  · simp only [erdos844_shiftSet, if_pos h1, if_neg h2] at hEq
    exact absurd (hEq ▸ hT) h1.2.2
  · simp only [erdos844_shiftSet, if_neg h1, if_pos h2] at hEq
    exact absurd (hEq.symm ▸ hS) h2.2.2
  · simp only [erdos844_shiftSet, if_neg h1, if_neg h2] at hEq
    exact hEq

private lemma erdos844_shiftFam_card {n : ℕ} (I : Finset (Finset (Fin n))) (i j : Fin n) :
    (erdos844_shiftFam I i j).card = I.card :=
  Finset.card_image_of_injOn (erdos844_shiftSet_injOn I i j)

private lemma erdos844_shiftFam_subset {n : ℕ} {F I : Finset (Finset (Fin n))}
    (hF : Erdos844IsShifted F) (hIF : I ⊆ F) {i j : Fin n} (hij : i < j) :
    erdos844_shiftFam I i j ⊆ F := by
  intro U hU
  obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hU
  unfold erdos844_shiftSet
  by_cases h : j ∈ S ∧ i ∉ S ∧ insert i (S.erase j) ∉ I
  · rw [if_pos h]
    exact hF S (hIF hS) i j hij h.1 h.2.1
  · rw [if_neg h]
    exact hIF hS

private lemma erdos844_shiftFam_inter_aux {n : ℕ} {I : Finset (Finset (Fin n))}
    (hI : Erdos844IsIntersecting I) {i j : Fin n}
    {S T : Finset (Fin n)} (hS : S ∈ I) (hT : T ∈ I)
    (h1 : j ∈ S ∧ i ∉ S ∧ insert i (S.erase j) ∉ I)
    (h2 : ¬ (j ∈ T ∧ i ∉ T ∧ insert i (T.erase j) ∉ I)) :
    (insert i (S.erase j) ∩ T).Nonempty := by
  obtain ⟨x, hx⟩ := hI S hS T hT
  rw [Finset.mem_inter] at hx
  by_cases hxj : x = j
  · subst hxj
    by_cases hiT : i ∈ T
    · exact ⟨i, Finset.mem_inter.mpr ⟨Finset.mem_insert_self i _, hiT⟩⟩
    · have hT' : insert i (T.erase x) ∈ I := by
        by_contra hnot
        exact h2 ⟨hx.2, hiT, hnot⟩
      obtain ⟨y, hy⟩ := hI S hS (insert i (T.erase x)) hT'
      rw [Finset.mem_inter, Finset.mem_insert] at hy
      rcases hy.2 with rfl | hyT
      · exact absurd hy.1 h1.2.1
      · rw [Finset.mem_erase] at hyT
        exact ⟨y, Finset.mem_inter.mpr
          ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hyT.1, hy.1⟩), hyT.2⟩⟩
  · exact ⟨x, Finset.mem_inter.mpr
      ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxj, hx.1⟩), hx.2⟩⟩

private lemma erdos844_shiftFam_intersecting {n : ℕ} {I : Finset (Finset (Fin n))}
    (hI : Erdos844IsIntersecting I) (i j : Fin n) :
    Erdos844IsIntersecting (erdos844_shiftFam I i j) := by
  intro U hU V hV
  obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hU
  obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hV
  by_cases h1 : j ∈ S ∧ i ∉ S ∧ insert i (S.erase j) ∉ I <;>
    by_cases h2 : j ∈ T ∧ i ∉ T ∧ insert i (T.erase j) ∉ I
  · simp only [erdos844_shiftSet, if_pos h1, if_pos h2]
    exact ⟨i, Finset.mem_inter.mpr ⟨Finset.mem_insert_self i _, Finset.mem_insert_self i _⟩⟩
  · simp only [erdos844_shiftSet, if_pos h1, if_neg h2]
    exact erdos844_shiftFam_inter_aux hI hS hT h1 h2
  · simp only [erdos844_shiftSet, if_neg h1, if_pos h2]
    rw [Finset.inter_comm]
    exact erdos844_shiftFam_inter_aux hI hT hS h2 h1
  · simp only [erdos844_shiftSet, if_neg h1, if_neg h2]
    exact hI S hS T hT

private lemma erdos844_sum_shift_lt {n : ℕ} {S : Finset (Fin n)} {i j : Fin n}
    (hij : i < j) (hj : j ∈ S) (hi : i ∉ S) :
    ∑ x ∈ insert i (S.erase j), x.val < ∑ x ∈ S, x.val := by
  have hi' : i ∉ S.erase j := fun h => hi (Finset.mem_of_mem_erase h)
  rw [Finset.sum_insert hi']
  have hS : ∑ x ∈ S, x.val = j.val + ∑ x ∈ S.erase j, x.val :=
    (Finset.add_sum_erase S (fun x : Fin n => x.val) hj).symm
  rw [hS]
  have hval : i.val < j.val := hij
  omega

private lemma erdos844_weight_shiftFam_lt {n : ℕ} {I : Finset (Finset (Fin n))}
    {S₀ : Finset (Fin n)} (hS₀ : S₀ ∈ I) {i j : Fin n} (hij : i < j)
    (hj : j ∈ S₀) (hi : i ∉ S₀) (hnot : insert i (S₀.erase j) ∉ I) :
    erdos844_weight (erdos844_shiftFam I i j) < erdos844_weight I := by
  unfold erdos844_weight erdos844_shiftFam
  rw [Finset.sum_image (fun x hx y hy h => erdos844_shiftSet_injOn I i j hx hy h)]
  refine Finset.sum_lt_sum ?_ ⟨S₀, hS₀, ?_⟩
  · intro S _
    unfold erdos844_shiftSet
    by_cases h : j ∈ S ∧ i ∉ S ∧ insert i (S.erase j) ∉ I
    · rw [if_pos h]
      exact (erdos844_sum_shift_lt hij h.1 h.2.1).le
    · rw [if_neg h]
  · unfold erdos844_shiftSet
    rw [if_pos ⟨hj, hi, hnot⟩]
    exact erdos844_sum_shift_lt hij hj hi

private lemma erdos844_exists_shifted_intersecting {n : ℕ}
    {F : Finset (Finset (Fin n))} (hF : Erdos844IsShifted F)
    (I : Finset (Finset (Fin n))) (hIF : I ⊆ F) (hI : Erdos844IsIntersecting I) :
    ∃ K : Finset (Finset (Fin n)),
      K ⊆ F ∧ Erdos844IsIntersecting K ∧ Erdos844IsShifted K ∧ K.card = I.card := by
  generalize hw : erdos844_weight I = w
  induction w using Nat.strong_induction_on generalizing I with
  | h w ih =>
    by_cases hsh : Erdos844IsShifted I
    · exact ⟨I, hIF, hI, hsh, rfl⟩
    · unfold Erdos844IsShifted at hsh
      push Not at hsh
      obtain ⟨S₀, hS₀, i, j, hij, hj, hi, hnot⟩ := hsh
      have hlt : erdos844_weight (erdos844_shiftFam I i j) < w := by
        rw [← hw]
        exact erdos844_weight_shiftFam_lt hS₀ hij hj hi hnot
      obtain ⟨K, hKF, hKint, hKsh, hKcard⟩ :=
        ih _ hlt (erdos844_shiftFam I i j)
          (erdos844_shiftFam_subset hF hIF hij)
          (erdos844_shiftFam_intersecting hI i j) rfl
      exact ⟨K, hKF, hKint, hKsh, hKcard.trans (erdos844_shiftFam_card I i j)⟩

private lemma erdos844_fin_eq_last_or_castSucc {m : ℕ} (y : Fin (m + 1)) :
    y = Fin.last m ∨ ∃ x : Fin m, y = Fin.castSucc x := by
  by_cases h : y.val = m
  · exact Or.inl (Fin.ext h)
  · have := y.isLt
    exact Or.inr ⟨⟨y.val, by omega⟩, Fin.ext rfl⟩

private lemma erdos844_castSucc_inj {m : ℕ} {x y : Fin m}
    (h : Fin.castSucc x = Fin.castSucc y) : x = y :=
  Fin.ext (show x.val = y.val from congrArg (fun z : Fin (m + 1) => z.val) h)

private lemma erdos844_castSucc_ne_last {m : ℕ} (x : Fin m) :
    Fin.castSucc x ≠ Fin.last m := by
  intro h
  have hv : x.val = m := congrArg Fin.val h
  have := x.isLt
  omega

private def erdos844_comp {n : ℕ} (X : Finset (Fin n)) : Finset (Fin n) :=
  Finset.univ \ X

private lemma erdos844_mem_comp {n : ℕ} (x : Fin n) (X : Finset (Fin n)) :
    x ∈ erdos844_comp X ↔ x ∉ X := by
  simp only [erdos844_comp, Finset.mem_sdiff, Finset.mem_univ, true_and]

private lemma erdos844_comp_comp {n : ℕ} (X : Finset (Fin n)) :
    erdos844_comp (erdos844_comp X) = X := by
  ext x
  simp only [erdos844_mem_comp, not_not]

private lemma erdos844_comp_inj {n : ℕ} : Function.Injective (@erdos844_comp n) := by
  intro X Y h
  rw [← erdos844_comp_comp X, ← erdos844_comp_comp Y, h]

private def erdos844_lift {m : ℕ} (X : Finset (Fin m)) : Finset (Fin (m + 1)) :=
  X.image Fin.castSucc

private def erdos844_liftIns {m : ℕ} (X : Finset (Fin m)) : Finset (Fin (m + 1)) :=
  insert (Fin.last m) (erdos844_lift X)

private lemma erdos844_last_notMem_lift {m : ℕ} (X : Finset (Fin m)) :
    Fin.last m ∉ erdos844_lift X := by
  intro h
  obtain ⟨x, _, hx⟩ := Finset.mem_image.mp h
  exact erdos844_castSucc_ne_last x hx

private lemma erdos844_mem_lift {m : ℕ} (x : Fin m) (X : Finset (Fin m)) :
    Fin.castSucc x ∈ erdos844_lift X ↔ x ∈ X := by
  simp only [erdos844_lift, Finset.mem_image]
  exact ⟨fun ⟨y, hy, hxy⟩ => erdos844_castSucc_inj hxy ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩

private lemma erdos844_mem_liftIns {m : ℕ} (x : Fin m) (X : Finset (Fin m)) :
    Fin.castSucc x ∈ erdos844_liftIns X ↔ x ∈ X := by
  simp only [erdos844_liftIns, Finset.mem_insert, erdos844_mem_lift]
  exact ⟨fun h => h.resolve_left (erdos844_castSucc_ne_last x), Or.inr⟩

private lemma erdos844_lift_inj {m : ℕ} : Function.Injective (@erdos844_lift m) := by
  intro X Y h
  ext x
  rw [← erdos844_mem_lift x X, ← erdos844_mem_lift x Y, h]

private lemma erdos844_liftIns_inj {m : ℕ} : Function.Injective (@erdos844_liftIns m) := by
  intro X Y h
  ext x
  rw [← erdos844_mem_liftIns x X, ← erdos844_mem_liftIns x Y, h]

private lemma erdos844_lift_restrict_eq {m : ℕ} {S : Finset (Fin (m + 1))}
    (hlast : Fin.last m ∉ S) :
    erdos844_lift (Finset.univ.filter (fun x : Fin m => Fin.castSucc x ∈ S)) = S := by
  ext y
  rcases erdos844_fin_eq_last_or_castSucc y with rfl | ⟨x, rfl⟩
  · exact ⟨fun h => absurd h (erdos844_last_notMem_lift _), fun h => absurd h hlast⟩
  · simp only [erdos844_mem_lift, Finset.mem_filter, Finset.mem_univ, true_and]

private lemma erdos844_liftIns_restrict_eq {m : ℕ} {S : Finset (Fin (m + 1))}
    (hlast : Fin.last m ∈ S) :
    erdos844_liftIns (Finset.univ.filter (fun x : Fin m => Fin.castSucc x ∈ S)) = S := by
  ext y
  rcases erdos844_fin_eq_last_or_castSucc y with rfl | ⟨x, rfl⟩
  · exact ⟨fun _ => hlast, fun _ => Finset.mem_insert_self _ _⟩
  · simp only [erdos844_mem_liftIns, Finset.mem_filter, Finset.mem_univ, true_and]

private lemma erdos844_lift_shift {m : ℕ} (X : Finset (Fin m)) (i j : Fin m) :
    erdos844_lift (insert i (X.erase j)) =
      insert (Fin.castSucc i) ((erdos844_lift X).erase (Fin.castSucc j)) := by
  ext y
  rcases erdos844_fin_eq_last_or_castSucc y with rfl | ⟨x, rfl⟩
  · constructor
    · intro h; exact absurd h (erdos844_last_notMem_lift _)
    · intro h
      rcases Finset.mem_insert.mp h with h1 | h2
      · exact absurd h1.symm (erdos844_castSucc_ne_last i)
      · exact absurd (Finset.mem_of_mem_erase h2) (erdos844_last_notMem_lift _)
  · simp only [erdos844_mem_lift, Finset.mem_insert, Finset.mem_erase]
    have hi : Fin.castSucc x = Fin.castSucc i ↔ x = i :=
      ⟨erdos844_castSucc_inj, congrArg Fin.castSucc⟩
    have hj : Fin.castSucc x = Fin.castSucc j ↔ x = j :=
      ⟨erdos844_castSucc_inj, congrArg Fin.castSucc⟩
    simp only [hi, ne_eq, hj]

private lemma erdos844_liftIns_shift {m : ℕ} (X : Finset (Fin m)) (i j : Fin m) :
    erdos844_liftIns (insert i (X.erase j)) =
      insert (Fin.castSucc i) ((erdos844_liftIns X).erase (Fin.castSucc j)) := by
  ext y
  rcases erdos844_fin_eq_last_or_castSucc y with rfl | ⟨x, rfl⟩
  · exact ⟨fun _ => Finset.mem_insert_of_mem (Finset.mem_erase.mpr
      ⟨(erdos844_castSucc_ne_last j).symm, Finset.mem_insert_self _ _⟩),
      fun _ => Finset.mem_insert_self _ _⟩
  · simp only [erdos844_mem_liftIns, Finset.mem_insert, Finset.mem_erase]
    have hi : Fin.castSucc x = Fin.castSucc i ↔ x = i :=
      ⟨erdos844_castSucc_inj, congrArg Fin.castSucc⟩
    have hj : Fin.castSucc x = Fin.castSucc j ↔ x = j :=
      ⟨erdos844_castSucc_inj, congrArg Fin.castSucc⟩
    simp only [hi, ne_eq, hj]

private def erdos844_delLast {m : ℕ} (G : Finset (Finset (Fin (m + 1)))) :
    Finset (Finset (Fin m)) :=
  Finset.univ.filter (fun X => erdos844_lift X ∈ G)

private def erdos844_linkLast {m : ℕ} (G : Finset (Finset (Fin (m + 1)))) :
    Finset (Finset (Fin m)) :=
  Finset.univ.filter (fun X => erdos844_liftIns X ∈ G)

private lemma erdos844_card_split {m : ℕ} (G : Finset (Finset (Fin (m + 1)))) :
    G.card = (erdos844_delLast G).card + (erdos844_linkLast G).card := by
  have h1 : (erdos844_delLast G).image erdos844_lift =
      G.filter (fun S => Fin.last m ∉ S) := by
    ext S
    simp only [Finset.mem_image, erdos844_delLast, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨X, hX, rfl⟩
      exact ⟨hX, erdos844_last_notMem_lift X⟩
    · rintro ⟨hSG, hlast⟩
      let X : Finset (Fin m) := Finset.univ.filter (fun x => Fin.castSucc x ∈ S)
      have hXS : erdos844_lift X = S := erdos844_lift_restrict_eq hlast
      exact ⟨X, by rwa [hXS], hXS⟩
  have h2 : (erdos844_linkLast G).image erdos844_liftIns =
      G.filter (fun S => Fin.last m ∈ S) := by
    ext S
    simp only [Finset.mem_image, erdos844_linkLast, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨X, hX, rfl⟩
      exact ⟨hX, Finset.mem_insert_self _ _⟩
    · rintro ⟨hSG, hlast⟩
      let X : Finset (Fin m) := Finset.univ.filter (fun x => Fin.castSucc x ∈ S)
      have hXS : erdos844_liftIns X = S := erdos844_liftIns_restrict_eq hlast
      exact ⟨X, by rwa [hXS], hXS⟩
  have hc1 : (erdos844_delLast G).card = (G.filter (fun S => Fin.last m ∉ S)).card := by
    rw [← h1, Finset.card_image_of_injective _ erdos844_lift_inj]
  have hc2 : (erdos844_linkLast G).card = (G.filter (fun S => Fin.last m ∈ S)).card := by
    rw [← h2, Finset.card_image_of_injective _ erdos844_liftIns_inj]
  have hu : G.filter (fun S => Fin.last m ∉ S) ∪ G.filter (fun S => Fin.last m ∈ S) = G := by
    ext S
    simp only [Finset.mem_union, Finset.mem_filter]
    tauto
  have hd : Disjoint (G.filter (fun S => Fin.last m ∉ S))
      (G.filter (fun S => Fin.last m ∈ S)) := by
    rw [Finset.disjoint_left]
    intro S ha hb
    simp only [Finset.mem_filter] at ha hb
    exact ha.2 hb.2
  rw [hc1, hc2, ← Finset.card_union_of_disjoint hd, hu]

private lemma erdos844_delLast_filter_zero {m : ℕ} (G : Finset (Finset (Fin (m + 2)))) :
    erdos844_delLast (G.filter (fun S => (0 : Fin (m + 2)) ∈ S)) =
      (erdos844_delLast G).filter (fun X => (0 : Fin (m + 1)) ∈ X) := by
  ext X
  simp only [erdos844_delLast, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [show (0 : Fin (m + 2)) = Fin.castSucc (0 : Fin (m + 1)) from Fin.ext rfl, erdos844_mem_lift]

private lemma erdos844_linkLast_filter_zero {m : ℕ} (G : Finset (Finset (Fin (m + 2)))) :
    erdos844_linkLast (G.filter (fun S => (0 : Fin (m + 2)) ∈ S)) =
      (erdos844_linkLast G).filter (fun X => (0 : Fin (m + 1)) ∈ X) := by
  ext X
  simp only [erdos844_linkLast, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [show (0 : Fin (m + 2)) = Fin.castSucc (0 : Fin (m + 1)) from Fin.ext rfl,
    erdos844_mem_liftIns]

private lemma erdos844_delLast_down {m : ℕ} {F : Finset (Finset (Fin (m + 1)))}
    (hF : Erdos844IsDown F) : Erdos844IsDown (erdos844_delLast F) := by
  intro X hX Y hYX
  simp only [erdos844_delLast, Finset.mem_filter, Finset.mem_univ, true_and] at hX ⊢
  exact hF _ hX _ (Finset.image_subset_image hYX)

private lemma erdos844_linkLast_down {m : ℕ} {F : Finset (Finset (Fin (m + 1)))}
    (hF : Erdos844IsDown F) : Erdos844IsDown (erdos844_linkLast F) := by
  intro X hX Y hYX
  simp only [erdos844_linkLast, Finset.mem_filter, Finset.mem_univ, true_and] at hX ⊢
  exact hF _ hX _ (Finset.insert_subset_insert _ (Finset.image_subset_image hYX))

private lemma erdos844_delLast_shifted {m : ℕ} {F : Finset (Finset (Fin (m + 1)))}
    (hF : Erdos844IsShifted F) : Erdos844IsShifted (erdos844_delLast F) := by
  intro X hX i j hij hj hi
  simp only [erdos844_delLast, Finset.mem_filter, Finset.mem_univ, true_and] at hX ⊢
  rw [erdos844_lift_shift]
  exact hF _ hX (Fin.castSucc i) (Fin.castSucc j) hij
    ((erdos844_mem_lift j X).mpr hj) (fun h => hi ((erdos844_mem_lift i X).mp h))

private lemma erdos844_linkLast_shifted {m : ℕ} {F : Finset (Finset (Fin (m + 1)))}
    (hF : Erdos844IsShifted F) : Erdos844IsShifted (erdos844_linkLast F) := by
  intro X hX i j hij hj hi
  simp only [erdos844_linkLast, Finset.mem_filter, Finset.mem_univ, true_and] at hX ⊢
  rw [erdos844_liftIns_shift]
  exact hF _ hX (Fin.castSucc i) (Fin.castSucc j) hij
    ((erdos844_mem_liftIns j X).mpr hj) (fun h => hi ((erdos844_mem_liftIns i X).mp h))

private lemma erdos844_chvatal :
    ∀ (m : ℕ) (F I : Finset (Finset (Fin (m + 1)))),
      Erdos844IsDown F → Erdos844IsShifted F →
      I ⊆ F → Erdos844IsIntersecting I →
      I.card ≤ (F.filter (fun S => (0 : Fin (m + 1)) ∈ S)).card
  | 0, F, I, _, _, hIF, hI => by
    refine Finset.card_le_card fun S hS => Finset.mem_filter.mpr ⟨hIF hS, ?_⟩
    obtain ⟨x, hx⟩ := hI S hS S hS
    rw [Finset.inter_self] at hx
    have hx0 : x = (0 : Fin (0 + 1)) := Fin.ext (by have := x.isLt; omega)
    rwa [hx0] at hx
  | m + 1, F, I, hF_down, hF_sh, hIF, hI => by
    obtain ⟨K, hKF, hKint, hKsh, hKcard⟩ :=
      erdos844_exists_shifted_intersecting hF_sh I hIF hI
    rw [← hKcard]
    let F' := erdos844_delLast F
    let F'' := erdos844_linkLast F
    let K' := erdos844_delLast K
    let K'' := erdos844_linkLast K
    let J : Finset (Finset (Fin (m + 1))) :=
      K''.filter (fun X => (0 : Fin (m + 1)) ∉ X ∧ erdos844_comp X ∈ K'')
    let Jc : Finset (Finset (Fin (m + 1))) := J.image erdos844_comp
    have hK'_sub : K' ⊆ F' := fun X hX => by
      simp only [K', F', erdos844_delLast, Finset.mem_filter, Finset.mem_univ, true_and] at hX ⊢
      exact hKF hX
    have hK''_sub : K'' \ J ⊆ F'' := fun X hX => by
      have hXK : X ∈ K'' := (Finset.mem_sdiff.mp hX).1
      simp only [K'', F'', erdos844_linkLast, Finset.mem_filter, Finset.mem_univ, true_and] at hXK ⊢
      exact hKF hXK
    have hK''_int : Erdos844IsIntersecting (K'' \ J) := by
      intro X hX Y hY
      rw [Finset.mem_sdiff] at hX hY
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hdisjXY : ∀ z : Fin (m + 1), ¬ (z ∈ X ∧ z ∈ Y) := by
        intro z ⟨hzX, hzY⟩
        have : z ∈ X ∩ Y := Finset.mem_inter.mpr ⟨hzX, hzY⟩
        simp [hempty] at this
      have hcover : ∀ z : Fin (m + 1), z ∈ X ∨ z ∈ Y := by
        intro z
        by_contra hz
        push Not at hz
        have hXK : erdos844_liftIns X ∈ K := (Finset.mem_filter.mp hX.1).2
        have hYK : erdos844_liftIns Y ∈ K := (Finset.mem_filter.mp hY.1).2
        have hshX : insert (Fin.castSucc z)
            ((erdos844_liftIns X).erase (Fin.last (m + 1))) ∈ K :=
          hKsh _ hXK (Fin.castSucc z) (Fin.last (m + 1)) z.isLt
            (Finset.mem_insert_self _ _)
            (fun h => hz.1 ((erdos844_mem_liftIns z X).mp h))
        rw [erdos844_liftIns, Finset.erase_insert (erdos844_last_notMem_lift X)] at hshX
        obtain ⟨w, hw⟩ := hKint _ hshX _ hYK
        rw [Finset.mem_inter, Finset.mem_insert] at hw
        rcases hw.1 with rfl | hwX
        · exact hz.2 ((erdos844_mem_liftIns z Y).mp hw.2)
        · unfold erdos844_lift at hwX
          obtain ⟨x, hxX, rfl⟩ := Finset.mem_image.mp hwX
          exact hdisjXY x ⟨hxX, (erdos844_mem_liftIns x Y).mp hw.2⟩
      have hYeq : Y = erdos844_comp X := by
        ext z
        rw [erdos844_mem_comp]
        exact ⟨fun hzY hzX => hdisjXY z ⟨hzX, hzY⟩, fun hnzX => (hcover z).resolve_left hnzX⟩
      have hXeq : X = erdos844_comp Y := by
        rw [hYeq, erdos844_comp_comp]
      by_cases h0 : (0 : Fin (m + 1)) ∈ X
      · have h0Y : (0 : Fin (m + 1)) ∉ Y := fun h => hdisjXY 0 ⟨h0, h⟩
        exact hY.2 (Finset.mem_filter.mpr ⟨hY.1, h0Y, hXeq ▸ hX.1⟩)
      · exact hX.2 (Finset.mem_filter.mpr ⟨hX.1, h0, hYeq ▸ hY.1⟩)
    have hJc_sub : Jc ⊆ F' := by
      intro U hU
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hU
      have hAcK'' : erdos844_comp A ∈ K'' := (Finset.mem_filter.mp hA).2.2
      have hAcK : erdos844_liftIns (erdos844_comp A) ∈ K := (Finset.mem_filter.mp hAcK'').2
      simp only [F', erdos844_delLast, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hF_down _ (hKF hAcK) _ (Finset.subset_insert _ _)
    have hdisj : Disjoint K' Jc := by
      rw [Finset.disjoint_left]
      intro X hXK' hXJc
      obtain ⟨A, hAJ, rfl⟩ := Finset.mem_image.mp hXJc
      have h1 : erdos844_lift (erdos844_comp A) ∈ K := (Finset.mem_filter.mp hXK').2
      have hAK'' : A ∈ K'' := (Finset.mem_filter.mp hAJ).1
      have h2 : erdos844_liftIns A ∈ K := (Finset.mem_filter.mp hAK'').2
      obtain ⟨w, hw⟩ := hKint _ h1 _ h2
      rw [Finset.mem_inter] at hw
      have hw1 := hw.1
      unfold erdos844_lift at hw1
      obtain ⟨x, hxAc, rfl⟩ := Finset.mem_image.mp hw1
      exact ((erdos844_mem_comp x A).mp hxAc) ((erdos844_mem_liftIns x A).mp hw.2)
    have hK'_int : Erdos844IsIntersecting (K' ∪ Jc) := by
      intro X hX Y hY
      rw [Finset.mem_union] at hX hY
      rcases hX with hXK' | hXJc <;> rcases hY with hYK' | hYJc
      · obtain ⟨w, hw⟩ := hKint _ (Finset.mem_filter.mp hXK').2 _ (Finset.mem_filter.mp hYK').2
        rw [Finset.mem_inter] at hw
        have hw1 := hw.1
        unfold erdos844_lift at hw1
        obtain ⟨x, hxX, rfl⟩ := Finset.mem_image.mp hw1
        exact ⟨x, Finset.mem_inter.mpr ⟨hxX, (erdos844_mem_lift x Y).mp hw.2⟩⟩
      · obtain ⟨A, hAJ, rfl⟩ := Finset.mem_image.mp hYJc
        have hAcK'' : erdos844_comp A ∈ K'' := (Finset.mem_filter.mp hAJ).2.2
        obtain ⟨w, hw⟩ :=
          hKint _ (Finset.mem_filter.mp hXK').2 _ (Finset.mem_filter.mp hAcK'').2
        rw [Finset.mem_inter] at hw
        have hw1 := hw.1
        unfold erdos844_lift at hw1
        obtain ⟨x, hxX, rfl⟩ := Finset.mem_image.mp hw1
        exact ⟨x, Finset.mem_inter.mpr ⟨hxX, (erdos844_mem_liftIns x _).mp hw.2⟩⟩
      · obtain ⟨A, hAJ, rfl⟩ := Finset.mem_image.mp hXJc
        have hAcK'' : erdos844_comp A ∈ K'' := (Finset.mem_filter.mp hAJ).2.2
        obtain ⟨w, hw⟩ :=
          hKint _ (Finset.mem_filter.mp hYK').2 _ (Finset.mem_filter.mp hAcK'').2
        rw [Finset.mem_inter] at hw
        have hw1 := hw.1
        unfold erdos844_lift at hw1
        obtain ⟨x, hxY, rfl⟩ := Finset.mem_image.mp hw1
        exact ⟨x, Finset.mem_inter.mpr ⟨(erdos844_mem_liftIns x _).mp hw.2, hxY⟩⟩
      · obtain ⟨A, hAJ, rfl⟩ := Finset.mem_image.mp hXJc
        obtain ⟨B, hBJ, rfl⟩ := Finset.mem_image.mp hYJc
        have h0A : (0 : Fin (m + 1)) ∉ A := (Finset.mem_filter.mp hAJ).2.1
        have h0B : (0 : Fin (m + 1)) ∉ B := (Finset.mem_filter.mp hBJ).2.1
        exact ⟨0, Finset.mem_inter.mpr
          ⟨(erdos844_mem_comp 0 A).mpr h0A, (erdos844_mem_comp 0 B).mpr h0B⟩⟩
    have h1 := erdos844_chvatal m F' (K' ∪ Jc)
      (erdos844_delLast_down hF_down) (erdos844_delLast_shifted hF_sh)
      (Finset.union_subset hK'_sub hJc_sub) hK'_int
    have h2 := erdos844_chvatal m F'' (K'' \ J)
      (erdos844_linkLast_down hF_down) (erdos844_linkLast_shifted hF_sh)
      hK''_sub hK''_int
    have hK_split : K.card = K'.card + K''.card := erdos844_card_split K
    have hF_split : (F.filter (fun S => (0 : Fin (m + 2)) ∈ S)).card =
        (F'.filter (fun X => (0 : Fin (m + 1)) ∈ X)).card +
        (F''.filter (fun X => (0 : Fin (m + 1)) ∈ X)).card := by
      rw [erdos844_card_split, erdos844_delLast_filter_zero, erdos844_linkLast_filter_zero]
    have hunion : (K' ∪ Jc).card = K'.card + Jc.card := Finset.card_union_of_disjoint hdisj
    have hJc_card : Jc.card = J.card := Finset.card_image_of_injective J erdos844_comp_inj
    have hJsub : J ⊆ K'' := Finset.filter_subset _ _
    have hsd_eq : (K'' \ J) ∪ J = K'' := by
      ext X
      simp only [Finset.mem_union, Finset.mem_sdiff]
      exact ⟨fun h => h.elim And.left (fun hJ => hJsub hJ),
        fun hX => by by_cases hJ : X ∈ J <;> [exact Or.inr hJ; exact Or.inl ⟨hX, hJ⟩]⟩
    have hsd_disj : Disjoint (K'' \ J) J := by
      rw [Finset.disjoint_left]
      intro X h1 h2
      exact (Finset.mem_sdiff.mp h1).2 h2
    have hsdiff : (K'' \ J).card + J.card = K''.card := by
      rw [← Finset.card_union_of_disjoint hsd_disj, hsd_eq]
    omega

/- ### Section 2: Prime encoding of squarefree numbers -/

private noncomputable def erdos844_prime (i : ℕ) : ℕ :=
  Nat.nth Nat.Prime i

private lemma erdos844_prime_zero : erdos844_prime 0 = 2 :=
  Nat.nth_prime_zero_eq_two

private lemma erdos844_prime_isPrime (i : ℕ) : (erdos844_prime i).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i

private lemma erdos844_prime_strictMono : StrictMono erdos844_prime :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

private lemma erdos844_prime_pos (i : ℕ) : 0 < erdos844_prime i :=
  (erdos844_prime_isPrime i).pos

private lemma erdos844_exists_prime_idx {N q : ℕ} (hq : q.Prime) (hqN : q ≤ N) :
    ∃ i : Fin (N + 1), erdos844_prime i.val = q := by
  obtain ⟨k, _, hk⟩ := Nat.exists_lt_card_nth_eq (p := Nat.Prime) hq
  have hk_le : k ≤ q := (erdos844_prime_strictMono.id_le k).trans_eq hk
  exact ⟨⟨k, by omega⟩, hk⟩

private noncomputable def erdos844_prod {N : ℕ} (S : Finset (Fin (N + 1))) : ℕ :=
  ∏ i ∈ S, erdos844_prime i.val

private lemma erdos844_prod_pos {N : ℕ} (S : Finset (Fin (N + 1))) :
    0 < erdos844_prod S :=
  Finset.prod_pos fun i _ => erdos844_prime_pos i.val

private lemma erdos844_prime_dvd_prod_iff {N : ℕ} (i : Fin (N + 1))
    (S : Finset (Fin (N + 1))) :
    erdos844_prime i.val ∣ erdos844_prod S ↔ i ∈ S := by
  constructor
  · intro hdvd
    induction S using Finset.induction_on with
    | empty =>
      simp only [erdos844_prod, Finset.prod_empty] at hdvd
      exact absurd (Nat.eq_one_of_dvd_one hdvd) (erdos844_prime_isPrime i.val).ne_one
    | @insert a s ha ih =>
      simp only [erdos844_prod, Finset.prod_insert ha] at hdvd
      rcases (erdos844_prime_isPrime i.val).dvd_mul.mp hdvd with h | h
      · have heq := (Nat.prime_dvd_prime_iff_eq (erdos844_prime_isPrime i.val)
          (erdos844_prime_isPrime a.val)).mp h
        exact Finset.mem_insert.mpr (Or.inl (Fin.ext (erdos844_prime_strictMono.injective heq)))
      · exact Finset.mem_insert.mpr (Or.inr (ih h))
  · intro hi
    exact Finset.dvd_prod_of_mem (fun j : Fin (N + 1) => erdos844_prime j.val) hi

private lemma erdos844_prod_inj {N : ℕ} : Function.Injective (@erdos844_prod N) := by
  intro S T h
  ext i
  rw [← erdos844_prime_dvd_prod_iff, ← erdos844_prime_dvd_prod_iff, h]

private lemma erdos844_prime_sq_dvd_of_not_dvd_left {q a b : ℕ}
    (hq : q.Prime) (hna : ¬ q ∣ a) (hqq : q * q ∣ a * b) : q * q ∣ b := by
  have hqb : q ∣ b :=
    (hq.dvd_mul.mp (dvd_trans (dvd_mul_right q q) hqq)).resolve_left hna
  rcases hqb with ⟨b', rfl⟩
  have heq : a * (q * b') = q * (a * b') := by ring
  rw [heq] at hqq
  have hqab' : q ∣ a * b' := Nat.dvd_of_mul_dvd_mul_left hq.pos hqq
  have hqb' : q ∣ b' := (hq.dvd_mul.mp hqab').resolve_left hna
  exact mul_dvd_mul_left q hqb'

private lemma erdos844_prod_squarefree {N : ℕ} (S : Finset (Fin (N + 1))) :
    Squarefree (erdos844_prod S) := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro q hq
  induction S using Finset.induction_on with
  | empty =>
    intro hdvd
    simp only [erdos844_prod, Finset.prod_empty] at hdvd
    exact hq.ne_one (Nat.eq_one_of_dvd_one (dvd_trans (dvd_mul_right q q) hdvd))
  | @insert a s ha ih =>
    intro hdvd
    simp only [erdos844_prod, Finset.prod_insert ha] at hdvd
    change q * q ∣ erdos844_prime a.val * erdos844_prod s at hdvd
    by_cases hqa : q ∣ erdos844_prime a.val
    · have heq : q = erdos844_prime a.val :=
        (Nat.prime_dvd_prime_iff_eq hq (erdos844_prime_isPrime a.val)).mp hqa
      rw [heq] at hdvd
      have hdvd' : erdos844_prime a.val ∣ erdos844_prod s :=
        Nat.dvd_of_mul_dvd_mul_left (erdos844_prime_pos a.val) hdvd
      exact ha ((erdos844_prime_dvd_prod_iff a s).mp hdvd')
    · exact ih (erdos844_prime_sq_dvd_of_not_dvd_left hq hqa hdvd)

private lemma erdos844_exists_prod_eq {N n : ℕ} (h1 : 1 ≤ n) (hn : n ≤ N) (hsq : Squarefree n) :
    ∃ S : Finset (Fin (N + 1)), erdos844_prod S = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn1 : n = 1
    · subst hn1
      exact ⟨∅, by simp [erdos844_prod]⟩
    · let q := n.minFac
      have hq : q.Prime := Nat.minFac_prime hn1
      have hqn : q ∣ n := Nat.minFac_dvd n
      have hq_le : q ≤ n := Nat.le_of_dvd (by omega) hqn
      obtain ⟨i, hi⟩ := erdos844_exists_prime_idx hq (hq_le.trans hn)
      rcases hqn with ⟨k, hk⟩
      have hq2 : 2 ≤ q := hq.two_le
      have hk_pos : 1 ≤ k := by
        rcases eq_or_ne k 0 with rfl | hne
        · simp at hk; omega
        · omega
      have hk_lt : k < n := by nlinarith
      have hsqk : Squarefree k := hsq.squarefree_of_dvd ⟨q, by rw [hk, mul_comm]⟩
      have hndvd : ¬ q ∣ k := by
        rintro ⟨r, rfl⟩
        exact Nat.squarefree_iff_prime_squarefree.mp hsq q hq ⟨r, by rw [hk]; ring⟩
      obtain ⟨T, hT⟩ := ih k hk_lt hk_pos (by omega) hsqk
      have hiT : i ∉ T := fun h => hndvd (by
        rw [← hi, ← hT]
        exact (erdos844_prime_dvd_prod_iff i T).mpr h)
      refine ⟨insert i T, ?_⟩
      change ∏ j ∈ insert i T, erdos844_prime j.val = n
      rw [Finset.prod_insert hiT]
      change erdos844_prime i.val * erdos844_prod T = n
      rw [hi, hT, ← hk]

private lemma erdos844_not_squarefree_mul_exists_prime {a b : ℕ}
    (ha : Squarefree a) (hb : Squarefree b) (hab : ¬ Squarefree (a * b)) :
    ∃ q, q.Prime ∧ q ∣ a ∧ q ∣ b := by
  rw [Nat.squarefree_iff_prime_squarefree] at ha hb hab
  push Not at hab
  obtain ⟨q, hq, hqq⟩ := hab
  refine ⟨q, hq, ?_, ?_⟩
  · by_contra hna
    exact hb q hq (erdos844_prime_sq_dvd_of_not_dvd_left hq hna hqq)
  · by_contra hnb
    rw [mul_comm a b] at hqq
    exact ha q hq (erdos844_prime_sq_dvd_of_not_dvd_left hq hnb hqq)

/- ### Section 3: Main theorem -/

theorem erdos_844 : ∀ N : ℕ,
    IsGreatest {k : ℕ | ∃ A ⊆ Finset.Icc 1 N,
      (∀ a ∈ A, ∀ b ∈ A, ¬ Squarefree (a * b)) ∧ A.card = k}
      (evenOrOddNonSquarefree N).card := by
  intro N
  classical
  refine ⟨?_, ?_⟩
  · refine ⟨evenOrOddNonSquarefree N, Finset.filter_subset _ _, ?_, rfl⟩
    intro a ha b hb
    simp only [evenOrOddNonSquarefree, Finset.mem_filter] at ha hb
    rcases ha.2 with ha2 | hansq
    · rcases hb.2 with hb2 | hbnsq
      · intro hsq
        exact Nat.squarefree_iff_prime_squarefree.mp hsq 2 Nat.prime_two
          (mul_dvd_mul ha2 hb2)
      · exact fun hsq => hbnsq (hsq.squarefree_of_dvd (dvd_mul_left b a))
    · exact fun hsq => hansq (hsq.squarefree_of_dvd (dvd_mul_right a b))
  · rintro k ⟨A, hAsub, hAint, rfl⟩
    let F : Finset (Finset (Fin (N + 1))) :=
      Finset.univ.filter (fun S => erdos844_prod S ≤ N)
    have hF_down : Erdos844IsDown F := by
      intro S hS T hTS
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
      have hmul : erdos844_prod (S \ T) * erdos844_prod T = erdos844_prod S :=
        Finset.prod_sdiff hTS
      have hdvd : erdos844_prod T ∣ erdos844_prod S :=
        ⟨erdos844_prod (S \ T), by rw [mul_comm, hmul]⟩
      exact (Nat.le_of_dvd (erdos844_prod_pos S) hdvd).trans hS
    have hF_sh : Erdos844IsShifted F := by
      intro S hS i j hij hj hi
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
      have hi' : i ∉ S.erase j := fun h => hi (Finset.mem_of_mem_erase h)
      have h1 : erdos844_prod (insert i (S.erase j)) =
          erdos844_prime i.val * erdos844_prod (S.erase j) := by
        unfold erdos844_prod
        exact Finset.prod_insert hi'
      have h2 : erdos844_prime j.val * erdos844_prod (S.erase j) = erdos844_prod S := by
        unfold erdos844_prod
        exact Finset.mul_prod_erase S (fun x : Fin (N + 1) => erdos844_prime x.val) hj
      have hpij : erdos844_prime i.val ≤ erdos844_prime j.val :=
        (erdos844_prime_strictMono hij).le
      calc erdos844_prod (insert i (S.erase j))
          = erdos844_prime i.val * erdos844_prod (S.erase j) := h1
        _ ≤ erdos844_prime j.val * erdos844_prod (S.erase j) := Nat.mul_le_mul_right _ hpij
        _ = erdos844_prod S := h2
        _ ≤ N := hS
    let Asqf := A.filter Squarefree
    let Ansqf := A.filter (fun n => ¬ Squarefree n)
    let I : Finset (Finset (Fin (N + 1))) :=
      F.filter (fun S => erdos844_prod S ∈ Asqf)
    have hI_sub : I ⊆ F := Finset.filter_subset _ _
    have hI_int : Erdos844IsIntersecting I := by
      intro S hS T hT
      simp only [I, F, Asqf, Finset.mem_filter, Finset.mem_univ, true_and] at hS hT
      have hnsq := hAint _ hS.2.1 _ hT.2.1
      obtain ⟨q, hq, hqS, hqT⟩ := erdos844_not_squarefree_mul_exists_prime
        (erdos844_prod_squarefree S) (erdos844_prod_squarefree T) hnsq
      have hqN : q ≤ N := (Nat.le_of_dvd (erdos844_prod_pos S) hqS).trans hS.1
      obtain ⟨i, hi⟩ := erdos844_exists_prime_idx hq hqN
      rw [← hi] at hqS hqT
      exact ⟨i, Finset.mem_inter.mpr
        ⟨(erdos844_prime_dvd_prod_iff i S).mp hqS,
         (erdos844_prime_dvd_prod_iff i T).mp hqT⟩⟩
    have hI_card : I.card = Asqf.card := by
      have himg : I.image erdos844_prod = Asqf := by
        ext n
        simp only [Finset.mem_image, I, F, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨S, ⟨_, hSn⟩, rfl⟩; exact hSn
        · intro hn
          have hnA : n ∈ A := (Finset.mem_filter.mp hn).1
          have hnsq : Squarefree n := (Finset.mem_filter.mp hn).2
          have hnIcc := Finset.mem_Icc.mp (hAsub hnA)
          obtain ⟨S, hS⟩ := erdos844_exists_prod_eq hnIcc.1 hnIcc.2 hnsq
          exact ⟨S, ⟨by rw [hS]; exact hnIcc.2, by rwa [hS]⟩, hS⟩
      rw [← himg]
      exact (Finset.card_image_of_injective I erdos844_prod_inj).symm
    let Esqf := (Finset.Icc 1 N).filter (fun n => 2 ∣ n ∧ Squarefree n)
    let Nsqf := (Finset.Icc 1 N).filter (fun n => ¬ Squarefree n)
    have hF0_card : (F.filter (fun S => (0 : Fin (N + 1)) ∈ S)).card = Esqf.card := by
      have himg : (F.filter (fun S => (0 : Fin (N + 1)) ∈ S)).image erdos844_prod = Esqf := by
        ext n
        simp only [Finset.mem_image, F, Esqf, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_Icc]
        constructor
        · rintro ⟨S, ⟨hSN, h0S⟩, rfl⟩
          refine ⟨⟨erdos844_prod_pos S, hSN⟩, ?_, erdos844_prod_squarefree S⟩
          have hdvd := (erdos844_prime_dvd_prod_iff (0 : Fin (N + 1)) S).mpr h0S
          rwa [show (0 : Fin (N + 1)).val = 0 from rfl, erdos844_prime_zero] at hdvd
        · rintro ⟨⟨h1n, hnN⟩, h2n, hnsq⟩
          obtain ⟨S, hS⟩ := erdos844_exists_prod_eq h1n hnN hnsq
          refine ⟨S, ⟨by rwa [hS], ?_⟩, hS⟩
          apply (erdos844_prime_dvd_prod_iff (0 : Fin (N + 1)) S).mp
          rw [hS, show (0 : Fin (N + 1)).val = 0 from rfl, erdos844_prime_zero]
          exact h2n
      rw [← himg]
      exact (Finset.card_image_of_injective _ erdos844_prod_inj).symm
    have hsqf_le : Asqf.card ≤ Esqf.card := by
      rw [← hI_card, ← hF0_card]
      exact erdos844_chvatal N F I hF_down hF_sh hI_sub hI_int
    have hnsqf_le : Ansqf.card ≤ Nsqf.card := by
      refine Finset.card_le_card fun n hn => ?_
      simp only [Ansqf, Nsqf, Finset.mem_filter] at hn ⊢
      exact ⟨hAsub hn.1, hn.2⟩
    have hA_eq : Asqf ∪ Ansqf = A := by
      ext n
      simp only [Asqf, Ansqf, Finset.mem_union, Finset.mem_filter]
      tauto
    have hA_disj : Disjoint Asqf Ansqf := by
      rw [Finset.disjoint_left]
      intro n h1 h2
      simp only [Asqf, Ansqf, Finset.mem_filter] at h1 h2
      exact h2.2 h1.2
    have hA_split : Asqf.card + Ansqf.card = A.card := by
      rw [← Finset.card_union_of_disjoint hA_disj, hA_eq]
    have hE_eq : Esqf ∪ Nsqf = evenOrOddNonSquarefree N := by
      ext n
      simp only [Esqf, Nsqf, evenOrOddNonSquarefree, Finset.mem_union, Finset.mem_filter]
      tauto
    have hE_disj : Disjoint Esqf Nsqf := by
      rw [Finset.disjoint_left]
      intro n h1 h2
      simp only [Esqf, Nsqf, Finset.mem_filter] at h1 h2
      exact h2.2 h1.2.2
    have hE_split : (evenOrOddNonSquarefree N).card = Esqf.card + Nsqf.card := by
      rw [← hE_eq, Finset.card_union_of_disjoint hE_disj]
    omega

end OpenProofs.Erdos844
