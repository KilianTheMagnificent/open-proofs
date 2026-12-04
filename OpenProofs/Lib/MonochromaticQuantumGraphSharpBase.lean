import FormalConjectures.Paper.MonochromaticQuantumGraph

/-!
# Sharp color bound base lemmas for `MonochromaticQuantumGraph.EqSystemN`

Part 1 of the integral-domain sharp color bound `D ≤ N - 2`:
product-vector contraction, polynomial root-moment kernel vectors, the full-column theorem at
vertex `0`, and vertex-relabeling invariance of `EqSystemN`.
-/

open scoped BigOperators Polynomial Matrix NNReal
open MonochromaticQuantumGraph

namespace OpenProofs.Lib.MonochromaticQuantumGraphSharp

def mqgs_coordinateVector {F : Type} [Zero F] [One F] {D : Nat}
    (c : Fin D) : Fin D → F :=
  fun d => if d = c then 1 else 0

@[simp]
theorem mqgs_coordinateVector_apply_same {F : Type} [Zero F] [One F] {D : Nat}
    (c : Fin D) : mqgs_coordinateVector (F := F) c c = 1 := by
  simp [mqgs_coordinateVector]

@[simp]
theorem mqgs_coordinateVector_apply_ne {F : Type} [Zero F] [One F] {D : Nat}
    {c d : Fin D} (h : d ≠ c) : mqgs_coordinateVector (F := F) c d = 0 := by
  simp [mqgs_coordinateVector, h]

@[simp]
theorem mqgs_vertices_length : ∀ N : Nat, (vertices N).length = N := by
  intro N
  induction N with
  | zero => rfl
  | succ N ih => simp [vertices, ih]

theorem mqgs_vertices_nodup : ∀ N : Nat, (vertices N).Nodup := by
  intro N
  induction N with
  | zero => simp [vertices]
  | succ N ih =>
      simp only [vertices, List.nodup_cons]
      constructor
      · simp
      · exact ih.map (Fin.succ_injective N)

theorem mqgs_vertices_pairwise_lt : ∀ N : Nat, (vertices N).Pairwise (· < ·) := by
  intro N
  induction N with
  | zero => simp [vertices]
  | succ N ih =>
      simp only [vertices, List.pairwise_cons]
      constructor
      · intro x hx
        obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
        simp
      · rw [List.pairwise_map]
        exact ih.imp (fun hab => Fin.succ_lt_succ_iff.mpr hab)

@[simp]
theorem mqgs_mem_vertices {N : Nat} (v : V N) : v ∈ vertices N := by
  induction N with
  | zero => exact Fin.elim0 v
  | succ N ih =>
      by_cases hv : v = 0
      · subst v
        simp [vertices]
      · have hpos : 0 < v.val := Nat.pos_of_ne_zero (fun hzero => hv (Fin.ext hzero))
        let w : Fin N := ⟨v.val - 1, by omega⟩
        have hvw : Fin.succ w = v := by
          apply Fin.ext
          simp [w]
          omega
        rw [← hvw]
        simp [vertices, ih w]

theorem mqgs_allEqual_iff_forall_eq {N D : Nat} (ι : V N → Fin D) :
    allEqual ι ↔ ∀ u v, ι u = ι v := by
  constructor
  · intro h u v
    let R : V N → V N → Prop := fun x y => ι x = ι y
    letI : Std.Refl R := ⟨fun _ => rfl⟩
    letI : Trans R R R := ⟨fun hxy hyz => hxy.trans hyz⟩
    have hPairwise : (vertices N).Pairwise R :=
      (show (vertices N).IsChain R from h).pairwise
    have hu := hPairwise.rel_head (mqgs_mem_vertices u)
    have hv := hPairwise.rel_head (mqgs_mem_vertices v)
    exact hu.symm.trans hv
  · intro h
    unfold allEqual allEqualList
    induction vertices N with
    | nil => simp
    | cons a L ih =>
        cases L with
        | nil => simp
        | cons b bs =>
            exact List.IsChain.cons_cons (h a b) ih

def mqgs_mapWeights {A B : Type} [Semiring A] [Semiring B]
    {N D : Nat} (f : A →+* B) (W : WeightsN N D A) : WeightsN N D B :=
  fun edge => f (W edge)

theorem mqgs_pmSumListAux_mapWeights
    {A B : Type} [Semiring A] [Semiring B]
    {N D : Nat} (f : A →+* B) (W : WeightsN N D A)
    (ι : V N → Fin D) :
    ∀ fuel L,
      pmSumListAux (mqgs_mapWeights f W) ι fuel L =
        f (pmSumListAux W ι fuel L) := by
  intro fuel
  induction fuel using Nat.twoStepInduction with
  | zero =>
      intro L
      simp [pmSumListAux]
  | one =>
      intro L
      simp [pmSumListAux]
  | more fuel ih _ =>
      intro L
      cases L with
      | nil => simp [pmSumListAux]
      | cons vertex rest =>
          cases rest with
          | nil => simp [pmSumListAux]
          | cons partner tail =>
              simp only [pmSumListAux, List.map_cons, List.sum_cons]
              rw [map_add, map_mul]
              rw [map_list_sum f]
              simp only [mqgs_mapWeights, ih]
              congr 1
              apply congrArg List.sum
              rw [List.map_map]
              apply List.map_congr_left
              intro u _
              simp [Function.comp_apply]

theorem mqgs_eqSystemN_mapWeights
    {A B : Type} [Semiring A] [Semiring B]
    {N D : Nat} {W : WeightsN N D A}
    (hW : EqSystemN N D W) (f : A →+* B) :
    EqSystemN N D (mqgs_mapWeights f W) := by
  intro ι
  change pmSumListAux (mqgs_mapWeights f W) ι (vertices N).length (vertices N) = _
  rw [mqgs_pmSumListAux_mapWeights f W ι]
  change f (pmSumN N D W ι) = _
  rw [hW ι]
  by_cases hEqual : allEqual ι
  · simp [hEqual]
  · simp [hEqual]

theorem mqgs_sum_fun_splitAt_mul {R α β : Type} [CommSemiring R]
    [Fintype α] [DecidableEq α] [Fintype β]
    (v : α) (A : β → R) (G : ({x : α // x ≠ v} → β) → R) :
    (∑ f : α → β, A (f v) * G (fun x => f x)) =
      (∑ a : β, A a) * ∑ g : {x : α // x ≠ v} → β, G g := by
  rw [← (Equiv.funSplitAt v β).symm.sum_comp]
  rw [Fintype.sum_prod_type]
  simp only [Equiv.funSplitAt_symm_apply]
  have hrest :
      ∀ (a : β) (g : {x : α // x ≠ v} → β),
        (fun x : {x : α // x ≠ v} =>
          if h : (x : α) = v then a else g ⟨x, h⟩) = g := by
    intro a g
    funext x
    rw [dif_neg x.2]
  simp_rw [hrest]
  simp only [dif_pos trivial]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul]

theorem mqgs_sum_fun_splitAt_two_mul
    {R α β : Type} [CommSemiring R]
    [Fintype α] [DecidableEq α] [Fintype β]
    (v u : α) (hvu : u ≠ v) (A : β → β → R)
    (G : ({x : {y : α // y ≠ v} // x ≠ ⟨u, hvu⟩} → β) → R) :
    (∑ f : α → β,
      A (f v) (f u) * G (fun x => f x.1.1)) =
      (∑ a : β, ∑ b : β, A a b) *
        ∑ g : {x : {y : α // y ≠ v} // x ≠ ⟨u, hvu⟩} → β, G g := by
  rw [← (Equiv.funSplitAt v β).symm.sum_comp]
  rw [Fintype.sum_prod_type]
  simp only [Equiv.funSplitAt_symm_apply]
  simp only [dif_pos trivial]
  have hu :
      ∀ (a : β) (g : {x : α // x ≠ v} → β),
        (if h : u = v then a else g ⟨u, h⟩) = g ⟨u, hvu⟩ := by
    intro a g
    rw [dif_neg hvu]
  simp_rw [hu]
  have hrestTwo :
      ∀ (a : β) (g : {x : α // x ≠ v} → β),
        (fun x : {x : {y : α // y ≠ v} // x ≠ ⟨u, hvu⟩} =>
          if h : (x.1 : α) = v then a else g ⟨x.1, h⟩) =
            fun x => g x.1 := by
    intro a g
    funext x
    rw [dif_neg x.1.2]
  simp_rw [hrestTwo]
  have hinner :
      ∀ a : β,
        (∑ g : {x : α // x ≠ v} → β,
          A a (g ⟨u, hvu⟩) * G (fun x => g x)) =
          (∑ b : β, A a b) *
            ∑ g : {x : {y : α // y ≠ v} // x ≠ ⟨u, hvu⟩} → β, G g := by
    intro a
    exact mqgs_sum_fun_splitAt_mul (⟨u, hvu⟩ : {x : α // x ≠ v}) (A a) G
  simp_rw [hinner]
  rw [← Finset.sum_mul]

theorem mqgs_sum_mul_eq_zero_of_invariant_two
    {R α β : Type} [CommSemiring R]
    [Fintype α] [DecidableEq α] [Fintype β] [Inhabited β]
    (v u : α) (hvu : u ≠ v) (A : β → β → R)
    (B : (α → β) → R)
    (hB : ∀ f κ : α → β,
      (∀ y, y ≠ v → y ≠ u → f y = κ y) → B f = B κ)
    (hA : (∑ a : β, ∑ b : β, A a b) = 0) :
    (∑ f : α → β, A (f v) (f u) * B f) = 0 := by
  let u' : {y : α // y ≠ v} := ⟨u, hvu⟩
  let extend :
      ({x : {y : α // y ≠ v} // x ≠ u'} → β) → α → β :=
    fun g =>
      (Equiv.funSplitAt v β).symm
        (default, (Equiv.funSplitAt u' β).symm (default, g))
  let restrict :
      (α → β) → ({x : {y : α // y ≠ v} // x ≠ u'} → β) :=
    fun f x => f x.1.1
  let G :
      ({x : {y : α // y ≠ v} // x ≠ u'} → β) → R :=
    fun g => B (extend g)
  have hExtend :
      ∀ (f : α → β) y, y ≠ v → y ≠ u →
        f y = extend (restrict f) y := by
    intro f y hyv hyu
    simp [extend, restrict, u', Equiv.funSplitAt_symm_apply, hyv, hyu]
  have hBG : ∀ f : α → β, B f = G (restrict f) := by
    intro f
    exact hB f (extend (restrict f)) (hExtend f)
  calc
    (∑ f : α → β, A (f v) (f u) * B f) =
        ∑ f : α → β, A (f v) (f u) * G (restrict f) := by
          apply Finset.sum_congr rfl
          intro f _
          rw [hBG f]
    _ = (∑ a : β, ∑ b : β, A a b) *
        ∑ g : {x : {y : α // y ≠ v} // x ≠ u'} → β, G g := by
          exact mqgs_sum_fun_splitAt_two_mul v u hvu A G
    _ = 0 := by rw [hA, zero_mul]

theorem mqgs_sum_list_map_sum_comm {R α β : Type} [AddCommMonoid R] [Fintype α]
    (F : α → β → R) (L : List β) :
    (∑ a : α, (L.map (F a)).sum) =
      (L.map (fun b => ∑ a : α, F a b)).sum := by
  induction L with
  | nil => simp
  | cons b bs ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [Finset.sum_add_distrib, ih]

abbrev mqgs_VertexVectors (N D : Nat) (R : Type) := V N → Fin D → R

def mqgs_productAmplitude {R : Type} [CommSemiring R] {N D : Nat}
    (W : WeightsN N D R) (z : mqgs_VertexVectors N D R) : R :=
  ∑ ι : V N → Fin D, pmSumN N D W ι * ∏ v : V N, z v (ι v)

def mqgs_ghzAmplitude {R : Type} [CommSemiring R] {N D : Nat}
    (z : mqgs_VertexVectors N D R) : R :=
  ∑ c : Fin D, ∏ v : V N, z v c

def mqgs_constantColor {N D : Nat} (c : Fin D) : V N → Fin D := fun _ => c

@[simp]
theorem mqgs_allEqual_constantColor {N D : Nat} (c : Fin D) :
    allEqual (mqgs_constantColor (N := N) c) := by
  rw [mqgs_allEqual_iff_forall_eq]
  simp [mqgs_constantColor]

theorem mqgs_eq_constantColor_of_allEqual {N D : Nat} (ι : V N → Fin D)
    (root : V N) (hι : allEqual ι) :
    ι = mqgs_constantColor (ι root) := by
  funext v
  exact (mqgs_allEqual_iff_forall_eq ι).mp hι v root

def mqgs_constantColorEquiv {N D : Nat} (root : V N) :
    Fin D ≃ {ι : V N → Fin D // allEqual ι} where
  toFun c := ⟨mqgs_constantColor c, mqgs_allEqual_constantColor c⟩
  invFun ι := ι.1 root
  left_inv _ := rfl
  right_inv ι := by
    apply Subtype.ext
    exact (mqgs_eq_constantColor_of_allEqual ι.1 root ι.2).symm

theorem mqgs_sum_indicator_allEqual {R : Type} [CommSemiring R] {N D : Nat}
    (root : V N) (f : (V N → Fin D) → R) :
    (∑ ι : V N → Fin D, if allEqual ι then f ι else 0) =
      ∑ c : Fin D, f (mqgs_constantColor c) := by
  classical
  calc
    (∑ ι : V N → Fin D, if allEqual ι then f ι else 0) =
        ∑ ι ∈ Finset.univ.filter allEqual, f ι := by
          rw [Finset.sum_filter]
    _ = ∑ ι : {ι : V N → Fin D // allEqual ι}, f ι.1 := by
      exact Finset.sum_subtype _ (by simp) f
    _ = ∑ c : Fin D, f (mqgs_constantColor c) := by
      exact (Equiv.sum_comp (mqgs_constantColorEquiv root) (fun ι => f ι.1)).symm

theorem mqgs_productAmplitude_eq_ghz_of_eqSystem {R : Type} [CommSemiring R]
    {N D : Nat} (W : WeightsN N D R) (hW : EqSystemN N D W)
    (z : mqgs_VertexVectors N D R) (root : V N) :
    mqgs_productAmplitude W z = mqgs_ghzAmplitude z := by
  unfold mqgs_productAmplitude mqgs_ghzAmplitude
  calc
    (∑ ι : V N → Fin D, pmSumN N D W ι * ∏ v : V N, z v (ι v)) =
        ∑ ι : V N → Fin D,
          (if allEqual ι then 1 else 0) * ∏ v : V N, z v (ι v) := by
            apply Finset.sum_congr rfl
            intro ι _
            rw [hW ι]
    _ = ∑ ι : V N → Fin D,
        if allEqual ι then (∏ v : V N, z v (ι v)) else 0 := by
          apply Finset.sum_congr rfl
          intro ι _
          split <;> simp_all
    _ = ∑ c : Fin D, ∏ v : V N, z v c :=
      mqgs_sum_indicator_allEqual root (fun ι => ∏ v : V N, z v (ι v))

theorem mqgs_pmSumListAux_coloring_congr {R : Type} [Semiring R] {N D : Nat}
    (W : WeightsN N D R) (ι κ : V N → Fin D) :
    ∀ n L, (∀ v ∈ L, ι v = κ v) →
      pmSumListAux W ι n L = pmSumListAux W κ n L := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro L hColor
      cases n with
      | zero => rfl
      | succ n =>
          cases n with
          | zero => rfl
          | succ n =>
              cases L with
              | nil => rfl
              | cons v vs =>
                  cases vs with
                  | nil => rfl
                  | cons u us =>
                      simp only [pmSumListAux]
                      apply congrArg List.sum
                      apply List.map_congr_left
                      intro x hx
                      rw [hColor v (by simp), hColor x (by simp [hx])]
                      congr 1
                      apply ih n (by omega)
                      intro y hy
                      apply hColor y
                      simp only [List.mem_cons]
                      right
                      simpa only [List.mem_cons] using List.mem_of_mem_erase hy

def mqgs_incidentContraction {R : Type} [CommSemiring R] {N D : Nat}
    (W : WeightsN N D R) (z : mqgs_VertexVectors N D R)
    (root neighbor : V N) : R :=
  ∑ a : Fin D, ∑ b : Fin D,
    z root a * W (mkEdge root neighbor a b) * z neighbor b

def mqgs_productExceptTwo {R : Type} [CommMonoid R] {N D : Nat}
    (z : mqgs_VertexVectors N D R) (root neighbor : V N)
    (ι : V N → Fin D) : R :=
  ∏ v ∈ (Finset.univ.erase root).erase neighbor, z v (ι v)

theorem mqgs_vertexProduct_eq_mul_productExceptTwo
    {R : Type} [CommMonoid R] {N D : Nat}
    (z : mqgs_VertexVectors N D R) (root neighbor : V N)
    (hne : neighbor ≠ root) (ι : V N → Fin D) :
    (∏ v : V N, z v (ι v)) =
      z root (ι root) * z neighbor (ι neighbor) *
        mqgs_productExceptTwo z root neighbor ι := by
  have hroot : root ∈ (Finset.univ : Finset (V N)) := Finset.mem_univ root
  have hneighbor : neighbor ∈ (Finset.univ.erase root : Finset (V N)) :=
    Finset.mem_erase.mpr ⟨hne, Finset.mem_univ neighbor⟩
  calc
    (∏ v : V N, z v (ι v)) =
        z root (ι root) *
          ∏ v ∈ (Finset.univ.erase root : Finset (V N)), z v (ι v) :=
      (Finset.mul_prod_erase Finset.univ (fun v => z v (ι v)) hroot).symm
    _ = z root (ι root) *
        (z neighbor (ι neighbor) *
          ∏ v ∈ (Finset.univ.erase root).erase neighbor, z v (ι v)) := by
      rw [Finset.mul_prod_erase (Finset.univ.erase root)
        (fun v => z v (ι v)) hneighbor]
    _ = z root (ι root) * z neighbor (ι neighbor) *
        mqgs_productExceptTwo z root neighbor ι := by
      simp only [mqgs_productExceptTwo, mul_assoc]

def mqgs_residualMatchingFactor {R : Type} [CommSemiring R] {N D : Nat}
    (W : WeightsN N D R) (z : mqgs_VertexVectors N D R)
    (root neighbor : V N) (fuel : Nat) (L : List (V N))
    (ι : V N → Fin D) : R :=
  pmSumListAux W ι fuel L * mqgs_productExceptTwo z root neighbor ι

theorem mqgs_residualMatchingFactor_invariant
    {R : Type} [CommSemiring R] {N D : Nat}
    (W : WeightsN N D R) (z : mqgs_VertexVectors N D R)
    (root neighbor : V N) (fuel : Nat) (L : List (V N))
    (hL : ∀ v ∈ L, v ≠ root ∧ v ≠ neighbor)
    (f κ : V N → Fin D)
    (hColor : ∀ y, y ≠ root → y ≠ neighbor → f y = κ y) :
    mqgs_residualMatchingFactor W z root neighbor fuel L f =
      mqgs_residualMatchingFactor W z root neighbor fuel L κ := by
  unfold mqgs_residualMatchingFactor
  congr 1
  · apply mqgs_pmSumListAux_coloring_congr W f κ fuel L
    intro v hv
    exact hColor v (hL v hv).1 (hL v hv).2
  · unfold mqgs_productExceptTwo
    apply Finset.prod_congr rfl
    intro v hv
    have hvNeighbor : v ≠ neighbor := (Finset.mem_erase.mp hv).1
    have hvRoot : v ≠ root :=
      (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
    rw [hColor v hvRoot hvNeighbor]

theorem mqgs_sum_edge_matching_term_eq_zero
    {R : Type} [CommSemiring R] {N D : Nat} [NeZero D]
    (W : WeightsN N D R) (z : mqgs_VertexVectors N D R)
    (root neighbor : V N) (hne : neighbor ≠ root)
    (fuel : Nat) (L : List (V N))
    (hL : ∀ v ∈ L, v ≠ root ∧ v ≠ neighbor)
    (hEdge : mqgs_incidentContraction W z root neighbor = 0) :
    (∑ ι : V N → Fin D,
      (z root (ι root) * W (mkEdge root neighbor (ι root) (ι neighbor)) *
        z neighbor (ι neighbor)) *
          mqgs_residualMatchingFactor W z root neighbor fuel L ι) = 0 := by
  apply mqgs_sum_mul_eq_zero_of_invariant_two root neighbor hne
    (fun a b => z root a * W (mkEdge root neighbor a b) * z neighbor b)
    (mqgs_residualMatchingFactor W z root neighbor fuel L)
  · exact mqgs_residualMatchingFactor_invariant W z root neighbor fuel L hL
  · exact hEdge

theorem mqgs_productAmplitude_eq_zero_of_root_incident_zero
    {R : Type} [CommSemiring R] {n D : Nat} [NeZero D]
    (W : WeightsN (n + 2) D R) (z : mqgs_VertexVectors (n + 2) D R)
    (hEdge : ∀ u : V (n + 2), u ≠ 0 → mqgs_incidentContraction W z 0 u = 0) :
    mqgs_productAmplitude W z = 0 := by
  let us : List (V (n + 2)) := (vertices (n + 1)).map Fin.succ
  have hVertices : vertices (n + 2) = (0 : V (n + 2)) :: us := rfl
  have husLength : us.length = n + 1 := by simp [us, mqgs_vertices_length]
  have husNodup : us.Nodup := (mqgs_vertices_nodup (n + 1)).map (Fin.succ_injective (n + 1))
  unfold mqgs_productAmplitude pmSumN pmSumList
  rw [hVertices]
  rw [show ((0 : V (n + 2)) :: us).length = n + 2 by simp [husLength]]
  change (∑ ι : V (n + 2) → Fin D,
    (us.map (fun u =>
      W (mkEdge 0 u (ι 0) (ι u)) *
        pmSumListAux W ι n (us.erase u))).sum *
          ∏ v : V (n + 2), z v (ι v)) = 0
  have hDistribute : ∀ ι : V (n + 2) → Fin D,
      (us.map (fun u =>
        W (mkEdge 0 u (ι 0) (ι u)) *
          pmSumListAux W ι n (us.erase u))).sum *
            (∏ v : V (n + 2), z v (ι v)) =
        (us.map (fun u =>
          (W (mkEdge 0 u (ι 0) (ι u)) *
            pmSumListAux W ι n (us.erase u)) *
              ∏ v : V (n + 2), z v (ι v))).sum := by
    intro ι
    exact (List.sum_map_mul_right us
      (fun u => W (mkEdge 0 u (ι 0) (ι u)) *
        pmSumListAux W ι n (us.erase u))
      (∏ v : V (n + 2), z v (ι v))).symm
  simp_rw [hDistribute]
  rw [mqgs_sum_list_map_sum_comm]
  apply List.sum_eq_zero
  intro term hterm
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hterm
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp (show u ∈ us from hu)
  let neighbor : V (n + 2) := Fin.succ q
  have hne : neighbor ≠ 0 := Fin.succ_ne_zero q
  have hL : ∀ v ∈ us.erase neighbor, v ≠ 0 ∧ v ≠ neighbor := by
    intro v hv
    have hvErase := husNodup.mem_erase_iff.mp hv
    constructor
    · obtain ⟨r, _, hvr⟩ := List.mem_map.mp hvErase.2
      subst v
      exact Fin.succ_ne_zero r
    · exact hvErase.1
  calc
    (∑ ι : V (n + 2) → Fin D,
      (W (mkEdge 0 neighbor (ι 0) (ι neighbor)) *
        pmSumListAux W ι n (us.erase neighbor)) *
          ∏ v : V (n + 2), z v (ι v)) =
        ∑ ι : V (n + 2) → Fin D,
          (z 0 (ι 0) * W (mkEdge 0 neighbor (ι 0) (ι neighbor)) *
            z neighbor (ι neighbor)) *
              mqgs_residualMatchingFactor W z 0 neighbor n (us.erase neighbor) ι := by
                apply Finset.sum_congr rfl
                intro ι _
                rw [mqgs_vertexProduct_eq_mul_productExceptTwo z 0 neighbor hne ι]
                unfold mqgs_residualMatchingFactor
                ring
    _ = 0 := by
      exact mqgs_sum_edge_matching_term_eq_zero W z 0 neighbor hne n
        (us.erase neighbor) hL (hEdge neighbor hne)

def mqgs_FullColumnAtZero {K : Type} [Zero K] {N D : Nat} [NeZero N]
    (W : WeightsN N D K) (output : Fin D) (neighbor : V N) : Prop :=
  (∃ rootColor : Fin D,
      W (mkEdge 0 neighbor rootColor output) ≠ 0) ∧
    ∀ rootColor other : Fin D, other ≠ output →
      W (mkEdge 0 neighbor rootColor other) = 0

def mqgs_contractedColumn {R : Type} [CommSemiring R] {N D : Nat}
    (W : WeightsN N D R) (rootVector : Fin D → R)
    (root neighbor : V N) (neighborColor : Fin D) : R :=
  ∑ rootColor : Fin D,
    rootVector rootColor * W (mkEdge root neighbor rootColor neighborColor)

theorem mqgs_incidentContraction_eq_sum_contractedColumn
    {R : Type} [CommSemiring R] {N D : Nat}
    (W : WeightsN N D R) (z : mqgs_VertexVectors N D R)
    (root neighbor : V N) :
    mqgs_incidentContraction W z root neighbor =
      ∑ neighborColor : Fin D,
        mqgs_contractedColumn W (z root) root neighbor neighborColor *
          z neighbor neighborColor := by
  unfold mqgs_incidentContraction mqgs_contractedColumn
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]

theorem mqgs_ghzAmplitude_eq_zero_of_root_incident_zero
    {R : Type} [CommSemiring R] {n D : Nat} [NeZero D]
    (W : WeightsN (n + 2) D R) (hW : EqSystemN (n + 2) D W)
    (z : mqgs_VertexVectors (n + 2) D R)
    (hEdge : ∀ u : V (n + 2), u ≠ 0 → mqgs_incidentContraction W z 0 u = 0) :
    mqgs_ghzAmplitude z = 0 := by
  rw [← mqgs_productAmplitude_eq_ghz_of_eqSystem W hW z (0 : V (n + 2))]
  exact mqgs_productAmplitude_eq_zero_of_root_incident_zero W z hEdge

noncomputable def mqgs_polynomialWeights {K : Type} [CommSemiring K] {N D : Nat}
    (W : WeightsN N D K) : WeightsN N D K[X] :=
  mqgs_mapWeights Polynomial.C W

noncomputable def mqgs_rootMoment {K : Type} [CommSemiring K] {D : Nat}
    (color : Fin D) : K[X] :=
  Polynomial.X ^ color.val

noncomputable def mqgs_momentColumn {K : Type} [CommSemiring K] {n D : Nat}
    (W : WeightsN (n + 2) D K) (neighbor : V (n + 2))
    (neighborColor : Fin D) : K[X] :=
  ∑ rootColor : Fin D,
    mqgs_rootMoment rootColor *
      Polynomial.C (W (mkEdge 0 neighbor rootColor neighborColor))

theorem mqgs_momentColumn_coeff
    {K : Type} [CommSemiring K] {n D : Nat}
    (W : WeightsN (n + 2) D K) (neighbor : V (n + 2))
    (neighborColor rootColor : Fin D) :
    (mqgs_momentColumn W neighbor neighborColor).coeff rootColor.val =
      W (mkEdge 0 neighbor rootColor neighborColor) := by
  classical
  simp [mqgs_momentColumn, mqgs_rootMoment, Polynomial.coeff_sum]
  rw [Finset.sum_eq_single rootColor]
  · simp
  · intro color _ hne
    have hval : color.val ≠ rootColor.val := fun h => hne (Fin.ext h)
    simp [hval, Ne.symm hval]
  · simp

theorem mqgs_momentColumn_ne_zero_of_weight_ne_zero
    {K : Type} [CommSemiring K] {n D : Nat}
    (W : WeightsN (n + 2) D K) (neighbor : V (n + 2))
    (neighborColor rootColor : Fin D)
    (hWeight : W (mkEdge 0 neighbor rootColor neighborColor) ≠ 0) :
    mqgs_momentColumn W neighbor neighborColor ≠ 0 := by
  intro hColumn
  have hCoeff := congrArg (fun p : K[X] => p.coeff rootColor.val) hColumn
  change (mqgs_momentColumn W neighbor neighborColor).coeff rootColor.val = 0 at hCoeff
  rw [mqgs_momentColumn_coeff] at hCoeff
  exact hWeight hCoeff

theorem mqgs_exists_weight_ne_zero_of_momentColumn_ne_zero
    {K : Type} [CommSemiring K] {n D : Nat}
    (W : WeightsN (n + 2) D K) (neighbor : V (n + 2))
    (neighborColor : Fin D)
    (hColumn : mqgs_momentColumn W neighbor neighborColor ≠ 0) :
    ∃ rootColor : Fin D,
      W (mkEdge 0 neighbor rootColor neighborColor) ≠ 0 := by
  by_contra h
  apply hColumn
  simp only [mqgs_momentColumn]
  apply Finset.sum_eq_zero
  intro rootColor _
  have hZero : W (mkEdge 0 neighbor rootColor neighborColor) = 0 :=
    not_ne_iff.mp (not_exists.mp h rootColor)
  rw [hZero, map_zero, mul_zero]

@[simp]
theorem mqgs_contractedColumn_polynomialWeights_rootMoment
    {K : Type} [CommSemiring K] {n D : Nat}
    (W : WeightsN (n + 2) D K) (neighbor : V (n + 2))
    (neighborColor : Fin D) :
    mqgs_contractedColumn (mqgs_polynomialWeights W) mqgs_rootMoment 0 neighbor neighborColor =
      mqgs_momentColumn W neighbor neighborColor := rfl

noncomputable def mqgs_twoColumnKernel {K : Type} [CommRing K] {n D : Nat}
    (W : WeightsN (n + 2) D K) (neighbor : V (n + 2))
    (a b : Fin D) (color : Fin D) : K[X] :=
  if color = a then mqgs_momentColumn W neighbor b
  else if color = b then -mqgs_momentColumn W neighbor a
  else 0

theorem mqgs_momentColumn_dot_twoColumnKernel_eq_zero
    {K : Type} [CommRing K] {n D : Nat}
    (W : WeightsN (n + 2) D K) (neighbor : V (n + 2))
    (a b : Fin D) (hba : b ≠ a) :
    (∑ color : Fin D,
      mqgs_momentColumn W neighbor color *
        mqgs_twoColumnKernel W neighbor a b color) = 0 := by
  classical
  rw [Fintype.sum_eq_add_sum_subtype_ne _ a]
  rw [Fintype.sum_eq_add_sum_subtype_ne _ ⟨b, hba⟩]
  simp [mqgs_twoColumnKernel, hba, mul_comm]
  apply Finset.sum_eq_zero
  intro color _
  have hca : color.1.1 ≠ a := color.1.2
  have hcb : color.1.1 ≠ b := fun h => color.2 (Subtype.ext h)
  simp [hca, hcb]

theorem mqgs_incidentContraction_twoColumnKernel_eq_zero
    {K : Type} [CommRing K] {n D : Nat}
    (W : WeightsN (n + 2) D K) (neighbor : V (n + 2))
    (a b : Fin D) (hba : b ≠ a)
    (z : mqgs_VertexVectors (n + 2) D K[X])
    (hRoot : z 0 = mqgs_rootMoment)
    (hNeighbor : z neighbor = mqgs_twoColumnKernel W neighbor a b) :
    mqgs_incidentContraction (mqgs_polynomialWeights W) z 0 neighbor = 0 := by
  rw [mqgs_incidentContraction_eq_sum_contractedColumn, hRoot, hNeighbor]
  simp_rw [mqgs_contractedColumn_polynomialWeights_rootMoment]
  exact mqgs_momentColumn_dot_twoColumnKernel_eq_zero W neighbor a b hba

theorem mqgs_incidentContraction_coordinateVector_eq_momentColumn
    {K : Type} [CommRing K] {n D : Nat}
    (W : WeightsN (n + 2) D K) (neighbor : V (n + 2))
    (a : Fin D) (z : mqgs_VertexVectors (n + 2) D K[X])
    (hRoot : z 0 = mqgs_rootMoment)
    (hNeighbor : z neighbor = mqgs_coordinateVector a) :
    mqgs_incidentContraction (mqgs_polynomialWeights W) z 0 neighbor =
      mqgs_momentColumn W neighbor a := by
  rw [mqgs_incidentContraction_eq_sum_contractedColumn, hRoot, hNeighbor]
  simp_rw [mqgs_contractedColumn_polynomialWeights_rootMoment]
  classical
  simp [mqgs_coordinateVector]

theorem mqgs_exists_external_momentColumn_ne_zero_of_not_fullColumn
    {K : Type} [CommRing K] {n D : Nat}
    (W : WeightsN (n + 2) D K) (a : Fin D)
    (neighbor : V (n + 2))
    (hColumn : mqgs_momentColumn W neighbor a ≠ 0)
    (hNotFull : ¬ mqgs_FullColumnAtZero W a neighbor) :
    ∃ b : Fin D, b ≠ a ∧ mqgs_momentColumn W neighbor b ≠ 0 := by
  obtain ⟨rootColor, hWeight⟩ :=
    mqgs_exists_weight_ne_zero_of_momentColumn_ne_zero W neighbor a hColumn
  have hNotZeroOutside :
      ¬ ∀ rootColor other : Fin D, other ≠ a →
        W (mkEdge 0 neighbor rootColor other) = 0 := by
    intro hZeroOutside
    exact hNotFull ⟨⟨rootColor, hWeight⟩, hZeroOutside⟩
  push Not at hNotZeroOutside
  obtain ⟨otherRoot, b, hba, hOtherWeight⟩ := hNotZeroOutside
  exact ⟨b, hba,
    mqgs_momentColumn_ne_zero_of_weight_ne_zero W neighbor b otherRoot hOtherWeight⟩

noncomputable def mqgs_preliminaryKernelVectors
    {K : Type} [CommRing K] {n D : Nat}
    (W : WeightsN (n + 2) D K) (a : Fin D)
    (b : V (n + 2) → Fin D) : mqgs_VertexVectors (n + 2) D K[X] := by
  classical
  exact fun v =>
    if v = 0 then mqgs_rootMoment
    else if mqgs_momentColumn W v a = 0 then mqgs_coordinateVector a
    else mqgs_twoColumnKernel W v a (b v)

@[simp]
theorem mqgs_preliminaryKernelVectors_zero
    {K : Type} [CommRing K] {n D : Nat}
    (W : WeightsN (n + 2) D K) (a : Fin D)
    (b : V (n + 2) → Fin D) :
    mqgs_preliminaryKernelVectors W a b 0 = mqgs_rootMoment := by
  simp [mqgs_preliminaryKernelVectors]

theorem mqgs_momentColumn_ne_zero_of_no_fullColumn
    {K : Type} [CommRing K] [IsDomain K] {n D : Nat}
    (W : WeightsN (n + 2) D K) (hW : EqSystemN (n + 2) D W)
    (a : Fin D)
    (hNoFull : ∀ v : V (n + 2), v ≠ 0 → ¬ mqgs_FullColumnAtZero W a v) :
    ∀ v : V (n + 2), v ≠ 0 → mqgs_momentColumn W v a ≠ 0 := by
  intro u hu hUa
  have hExistsChoice : ∀ v : V (n + 2),
      ∃ b : Fin D, v ≠ 0 → mqgs_momentColumn W v a ≠ 0 →
        b ≠ a ∧ mqgs_momentColumn W v b ≠ 0 := by
    intro v
    by_cases hv : v = 0
    · exact ⟨a, fun h => (h hv).elim⟩
    · by_cases hA : mqgs_momentColumn W v a = 0
      · exact ⟨a, fun _ h => (h hA).elim⟩
      · obtain ⟨b, hba, hb⟩ :=
          mqgs_exists_external_momentColumn_ne_zero_of_not_fullColumn
            W a v hA (hNoFull v hv)
        exact ⟨b, fun _ _ => ⟨hba, hb⟩⟩
  choose b hb using hExistsChoice
  let z : mqgs_VertexVectors (n + 2) D K[X] := mqgs_preliminaryKernelVectors W a b
  have hEdge : ∀ w : V (n + 2), w ≠ 0 →
      mqgs_incidentContraction (mqgs_polynomialWeights W) z 0 w = 0 := by
    intro w hw
    by_cases hA : mqgs_momentColumn W w a = 0
    · rw [mqgs_incidentContraction_coordinateVector_eq_momentColumn W w a z]
      · exact hA
      · exact mqgs_preliminaryKernelVectors_zero W a b
      · simp [z, mqgs_preliminaryKernelVectors, hw, hA]
    · apply mqgs_incidentContraction_twoColumnKernel_eq_zero W w a (b w)
        (hb w hw hA).1 z
      · exact mqgs_preliminaryKernelVectors_zero W a b
      · simp [z, mqgs_preliminaryKernelVectors, hw, hA]
  have hMapped : EqSystemN (n + 2) D (mqgs_polynomialWeights W) :=
    mqgs_eqSystemN_mapWeights hW Polynomial.C
  letI : NeZero D := ⟨by intro hD; subst D; exact Fin.elim0 a⟩
  have hZero : mqgs_ghzAmplitude z = 0 :=
    mqgs_ghzAmplitude_eq_zero_of_root_incident_zero (mqgs_polynomialWeights W) hMapped z hEdge
  have hSingle : mqgs_ghzAmplitude z = ∏ w : V (n + 2), z w a := by
    unfold mqgs_ghzAmplitude
    rw [Fintype.sum_eq_single a]
    intro c hca
    apply Finset.prod_eq_zero (Finset.mem_univ u)
    simp [z, mqgs_preliminaryKernelVectors, hu, hUa, mqgs_coordinateVector, hca]
  have hNonzero : (∏ w : V (n + 2), z w a) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro w _
    by_cases hw : w = 0
    · subst w
      simp [z, mqgs_preliminaryKernelVectors, mqgs_rootMoment]
    · by_cases hA : mqgs_momentColumn W w a = 0
      · simp [z, mqgs_preliminaryKernelVectors, hw, hA, mqgs_coordinateVector]
      · simpa [z, mqgs_preliminaryKernelVectors, hw, hA, mqgs_twoColumnKernel,
          (hb w hw hA).1] using (hb w hw hA).2
  exact hNonzero (hSingle ▸ hZero)

noncomputable def mqgs_varyingKernelVectors
    {K : Type} [CommRing K] {n D : Nat}
    (W : WeightsN (n + 2) D K) (a : Fin D)
    (b : V (n + 2) → Fin D) : mqgs_VertexVectors (n + 2) D K[X] :=
  fun v => if v = 0 then mqgs_rootMoment else mqgs_twoColumnKernel W v a (b v)

@[simp]
theorem mqgs_varyingKernelVectors_zero
    {K : Type} [CommRing K] {n D : Nat}
    (W : WeightsN (n + 2) D K) (a : Fin D)
    (b : V (n + 2) → Fin D) :
    mqgs_varyingKernelVectors W a b 0 = mqgs_rootMoment := by
  simp [mqgs_varyingKernelVectors]

@[simp]
theorem mqgs_varyingKernelVectors_ne_zero
    {K : Type} [CommRing K] {n D : Nat}
    (W : WeightsN (n + 2) D K) (a : Fin D)
    (b : V (n + 2) → Fin D) (v : V (n + 2)) (hv : v ≠ 0) :
    mqgs_varyingKernelVectors W a b v = mqgs_twoColumnKernel W v a (b v) := by
  simp [mqgs_varyingKernelVectors, hv]

theorem mqgs_varyingKernelVectors_apply_a_ne_zero
    {K : Type} [CommRing K] [IsDomain K] {n D : Nat}
    (W : WeightsN (n + 2) D K) (a : Fin D)
    (b : V (n + 2) → Fin D)
    (hba : ∀ v, v ≠ 0 → b v ≠ a)
    (hColumn : ∀ v, v ≠ 0 → mqgs_momentColumn W v (b v) ≠ 0) :
    ∀ v : V (n + 2), mqgs_varyingKernelVectors W a b v a ≠ 0 := by
  intro v
  by_cases hv : v = 0
  · subst v
    simp [mqgs_varyingKernelVectors, mqgs_rootMoment]
  · simp [mqgs_varyingKernelVectors, hv, mqgs_twoColumnKernel, hba v hv, hColumn v hv]

theorem mqgs_varyingKernelVectors_other_coordinate_zero
    {K : Type} [CommRing K] {n D : Nat}
    (W : WeightsN (n + 2) D K) (a : Fin D)
    (b : V (n + 2) → Fin D)
    {u v : V (n + 2)} (hu : u ≠ 0) (hv : v ≠ 0)
    (huv : b u ≠ b v) {c : Fin D} (hca : c ≠ a) :
    ∃ w : V (n + 2), mqgs_varyingKernelVectors W a b w c = 0 := by
  by_cases hcu : c = b u
  · refine ⟨v, ?_⟩
    have hcv : c ≠ b v := by simpa [hcu] using huv
    simp [mqgs_varyingKernelVectors, hv, mqgs_twoColumnKernel, hca, hcv]
  · refine ⟨u, ?_⟩
    simp [mqgs_varyingKernelVectors, hu, mqgs_twoColumnKernel, hca, hcu]

theorem mqgs_externalColumnChoice_constant
    {K : Type} [CommRing K] [IsDomain K] {n D : Nat}
    (W : WeightsN (n + 2) D K) (hW : EqSystemN (n + 2) D W)
    (a : Fin D) (b : V (n + 2) → Fin D)
    (hba : ∀ v, v ≠ 0 → b v ≠ a)
    (hColumn : ∀ v, v ≠ 0 → mqgs_momentColumn W v (b v) ≠ 0) :
    ∀ u v : V (n + 2), u ≠ 0 → v ≠ 0 → b u = b v := by
  intro u v hu hv
  by_contra huv
  let z : mqgs_VertexVectors (n + 2) D K[X] := mqgs_varyingKernelVectors W a b
  have hEdge : ∀ w : V (n + 2), w ≠ 0 →
      mqgs_incidentContraction (mqgs_polynomialWeights W) z 0 w = 0 := by
    intro w hw
    apply mqgs_incidentContraction_twoColumnKernel_eq_zero W w a (b w) (hba w hw) z
    · exact mqgs_varyingKernelVectors_zero W a b
    · exact mqgs_varyingKernelVectors_ne_zero W a b w hw
  have hMapped : EqSystemN (n + 2) D (mqgs_polynomialWeights W) :=
    mqgs_eqSystemN_mapWeights hW Polynomial.C
  letI : NeZero D := ⟨by intro hD; subst D; exact Fin.elim0 a⟩
  have hZero : mqgs_ghzAmplitude z = 0 :=
    mqgs_ghzAmplitude_eq_zero_of_root_incident_zero (mqgs_polynomialWeights W) hMapped z hEdge
  have hSingle : mqgs_ghzAmplitude z = ∏ w : V (n + 2), z w a := by
    unfold mqgs_ghzAmplitude
    rw [Fintype.sum_eq_single a]
    intro c hca
    obtain ⟨w, hw⟩ :=
      mqgs_varyingKernelVectors_other_coordinate_zero W a b hu hv huv hca
    exact Finset.prod_eq_zero (Finset.mem_univ w) hw
  have hNonzero : (∏ w : V (n + 2), z w a) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro w _
    exact mqgs_varyingKernelVectors_apply_a_ne_zero W a b hba hColumn w
  exact hNonzero (hSingle ▸ hZero)

noncomputable def mqgs_singleColorKernelVectors
    {K : Type} [CommRing K] {n D : Nat} (q : Fin D) :
    mqgs_VertexVectors (n + 2) D K[X] :=
  fun v => if v = 0 then mqgs_rootMoment else mqgs_coordinateVector q

theorem mqgs_exists_incident_momentColumn_ne_zero
    {K : Type} [CommRing K] [IsDomain K] {n D : Nat}
    (W : WeightsN (n + 2) D K) (hW : EqSystemN (n + 2) D W)
    (q : Fin D) :
    ∃ v : V (n + 2), v ≠ 0 ∧ mqgs_momentColumn W v q ≠ 0 := by
  by_contra hExists
  push Not at hExists
  let z : mqgs_VertexVectors (n + 2) D K[X] := mqgs_singleColorKernelVectors q
  have hEdge : ∀ v : V (n + 2), v ≠ 0 →
      mqgs_incidentContraction (mqgs_polynomialWeights W) z 0 v = 0 := by
    intro v hv
    rw [mqgs_incidentContraction_coordinateVector_eq_momentColumn W v q z]
    · exact hExists v hv
    · simp [z, mqgs_singleColorKernelVectors]
    · simp [z, mqgs_singleColorKernelVectors, hv]
  have hMapped : EqSystemN (n + 2) D (mqgs_polynomialWeights W) :=
    mqgs_eqSystemN_mapWeights hW Polynomial.C
  letI : NeZero D := ⟨by intro hD; subst D; exact Fin.elim0 q⟩
  have hZero : mqgs_ghzAmplitude z = 0 :=
    mqgs_ghzAmplitude_eq_zero_of_root_incident_zero (mqgs_polynomialWeights W) hMapped z hEdge
  have hOne : (1 : V (n + 2)) ≠ 0 := by
    intro h
    have hval := congrArg Fin.val h
    norm_num at hval
  have hSingle : mqgs_ghzAmplitude z = ∏ v : V (n + 2), z v q := by
    unfold mqgs_ghzAmplitude
    rw [Fintype.sum_eq_single q]
    intro c hcq
    apply Finset.prod_eq_zero (Finset.mem_univ (1 : V (n + 2)))
    simp [z, mqgs_singleColorKernelVectors, hOne, mqgs_coordinateVector, hcq]
  have hNonzero : (∏ v : V (n + 2), z v q) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro v _
    by_cases hv : v = 0
    · subst v
      simp [z, mqgs_singleColorKernelVectors, mqgs_rootMoment]
    · simp [z, mqgs_singleColorKernelVectors, hv, mqgs_coordinateVector]
  exact hNonzero (hSingle ▸ hZero)

theorem mqgs_exists_fullColumnAtZero_domain
    {K : Type} [CommRing K] [IsDomain K] {n D : Nat}
    (hn : 2 ≤ n) (hD : 3 ≤ D)
    (W : WeightsN (n + 2) D K) (hW : EqSystemN (n + 2) D W)
    (a : Fin D) :
    ∃ v : V (n + 2), v ≠ 0 ∧ mqgs_FullColumnAtZero W a v := by
  by_contra hFull
  push Not at hFull
  have hA : ∀ v : V (n + 2), v ≠ 0 → mqgs_momentColumn W v a ≠ 0 :=
    mqgs_momentColumn_ne_zero_of_no_fullColumn W hW a hFull
  have hExistsChoice : ∀ v : V (n + 2),
      ∃ b : Fin D, v ≠ 0 → b ≠ a ∧ mqgs_momentColumn W v b ≠ 0 := by
    intro v
    by_cases hv : v = 0
    · exact ⟨a, fun h => (h hv).elim⟩
    · obtain ⟨b, hba, hb⟩ :=
        mqgs_exists_external_momentColumn_ne_zero_of_not_fullColumn
          W a v (hA v hv) (hFull v hv)
      exact ⟨b, fun _ => ⟨hba, hb⟩⟩
  choose b hb using hExistsChoice
  have hba : ∀ v : V (n + 2), v ≠ 0 → b v ≠ a := fun v hv => (hb v hv).1
  have hbNonzero : ∀ v : V (n + 2), v ≠ 0 → mqgs_momentColumn W v (b v) ≠ 0 :=
    fun v hv => (hb v hv).2
  have hConstant := mqgs_externalColumnChoice_constant W hW a b hba hbNonzero
  have hOne : (1 : V (n + 2)) ≠ 0 := by
    intro h
    have hval := congrArg Fin.val h
    norm_num at hval
  obtain ⟨q, hqa, hqb⟩ :=
    Fin.exists_ne_and_ne_of_two_lt a (b (1 : V (n + 2))) (by omega : 2 < D)
  have hQZero : ∀ v : V (n + 2), v ≠ 0 → mqgs_momentColumn W v q = 0 := by
    intro v hv
    by_contra hQ
    obtain ⟨t, htZero, htv⟩ :=
      Fin.exists_ne_and_ne_of_two_lt (0 : V (n + 2)) v (by omega : 2 < n + 2)
    let b' : V (n + 2) → Fin D := fun w => if w = v then q else b w
    have hb'a : ∀ w : V (n + 2), w ≠ 0 → b' w ≠ a := by
      intro w hw
      by_cases hwv : w = v
      · simp [b', hwv, hqa]
      · simp [b', hwv, hba w hw]
    have hb'Nonzero : ∀ w : V (n + 2), w ≠ 0 → mqgs_momentColumn W w (b' w) ≠ 0 := by
      intro w hw
      by_cases hwv : w = v
      · subst w; simpa [b'] using hQ
      · simpa [b', hwv] using hbNonzero w hw
    have hEqual :=
      mqgs_externalColumnChoice_constant W hW a b' hb'a hb'Nonzero v t hv htZero
    have hqt : q = b t := by simpa [b', htv] using hEqual
    have htOne : b t = b (1 : V (n + 2)) := hConstant t 1 htZero hOne
    exact hqb (hqt.trans htOne)
  obtain ⟨v, hv, hqNonzero⟩ := mqgs_exists_incident_momentColumn_ne_zero W hW q
  exact hqNonzero (hQZero v hv)

def mqgs_orderedWeight {K : Type} [Zero K] {N D : Nat}
    (W : WeightsN N D K) (u v : V N) (i j : Fin D) : K :=
  if u < v then W (mkEdge u v i j)
  else if v < u then W (mkEdge v u j i)
  else 0

@[simp]
theorem mqgs_orderedWeight_of_lt {K : Type} [Zero K] {N D : Nat}
    (W : WeightsN N D K) (u v : V N) (i j : Fin D) (h : u < v) :
    mqgs_orderedWeight W u v i j = W (mkEdge u v i j) := by
  simp [mqgs_orderedWeight, h]

@[simp]
theorem mqgs_orderedWeight_of_gt {K : Type} [Zero K] {N D : Nat}
    (W : WeightsN N D K) (u v : V N) (i j : Fin D) (h : v < u) :
    mqgs_orderedWeight W u v i j = W (mkEdge v u j i) := by
  have hnot : ¬ u < v := not_lt_of_ge (le_of_lt h)
  simp [mqgs_orderedWeight, h, hnot]

theorem mqgs_orderedWeight_swap {K : Type} [Zero K] {N D : Nat}
    (W : WeightsN N D K) (u v : V N) (i j : Fin D) :
    mqgs_orderedWeight W u v i j = mqgs_orderedWeight W v u j i := by
  by_cases huv : u < v
  · have hvu : ¬ v < u := not_lt_of_ge (le_of_lt huv)
    simp [mqgs_orderedWeight, huv, hvu]
  · by_cases hvu : v < u
    · simp [mqgs_orderedWeight, huv, hvu]
    · have huvEq : u = v := le_antisymm (not_lt.mp hvu) (not_lt.mp huv)
      rw [huvEq]
      simp [mqgs_orderedWeight]

def mqgs_orderedWeights {K : Type} [Zero K] {N D : Nat}
    (W : WeightsN N D K) : WeightsN N D K :=
  fun e => mqgs_orderedWeight W e.u e.v e.i e.j

theorem mqgs_orderedWeights_sym {K : Type} [Zero K] {N D : Nat}
    (W : WeightsN N D K) (ι : V N → Fin D) (u v : V N) :
    mqgs_orderedWeights W (mkEdge u v (ι u) (ι v)) =
      mqgs_orderedWeights W (mkEdge v u (ι v) (ι u)) :=
  mqgs_orderedWeight_swap W u v (ι u) (ι v)

theorem mqgs_pmSumList_cons {K : Type} [Semiring K] {N D : Nat}
    (W : WeightsN N D K) (ι : V N → Fin D)
    (v : V N) (vs : List (V N)) :
    pmSumList W ι (v :: vs) =
      (vs.map (fun x => W (mkEdge v x (ι v) (ι x)) *
        pmSumList W ι (vs.erase x))).sum := by
  cases vs with
  | nil => rfl
  | cons u us =>
      simp only [pmSumList, List.length_cons, pmSumListAux]
      apply congrArg List.sum
      apply List.map_congr_left
      intro x hx
      have hLength : ((u :: us).erase x).length = us.length := by
        have hErase := List.length_erase_add_one hx
        simp only [List.length_cons] at hErase
        omega
      rw [hLength]

theorem mqgs_mul_list_sum {K : Type} [Semiring K] (a : K) (L : List K) :
    a * L.sum = (L.map (fun x => a * x)).sum := by
  induction L with
  | nil => simp
  | cons x xs ih => simp [ih, mul_add]

theorem mqgs_list_sum_map_add_distrib
    {K A : Type} [AddCommMonoid K] (F G : A → K) (L : List A) :
    (L.map (fun x => F x + G x)).sum = (L.map F).sum + (L.map G).sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      abel

theorem mqgs_list_sum_erase_transpose
    {K A : Type} [AddCommMonoid K] [DecidableEq A]
    (F : A → A → K) : ∀ L : List A, L.Nodup →
      (L.map (fun x => ((L.erase x).map (fun y => F x y)).sum)).sum =
        (L.map (fun y => ((L.erase y).map (fun x => F x y)).sum)).sum := by
  intro L hL
  induction L with
  | nil => simp
  | cons a L ih =>
      have ha : a ∉ L := (List.nodup_cons.mp hL).1
      have hTail : L.Nodup := (List.nodup_cons.mp hL).2
      have hErase : ∀ x ∈ L, (a :: L).erase x = a :: L.erase x := by
        intro x hx
        apply List.erase_cons_tail
        intro hbeq
        have hax : a = x := by simpa only [beq_iff_eq] using hbeq
        subst x
        exact ha hx
      have hLeft :
          (L.map (fun x => (((a :: L).erase x).map (fun y => F x y)).sum)).sum =
            (L.map (fun x => F x a + ((L.erase x).map (fun y => F x y)).sum)).sum := by
        apply congrArg List.sum
        apply List.map_congr_left
        intro x hx
        rw [hErase x hx]
        rfl
      have hRight :
          (L.map (fun y => (((a :: L).erase y).map (fun x => F x y)).sum)).sum =
            (L.map (fun y => F a y + ((L.erase y).map (fun x => F x y)).sum)).sum := by
        apply congrArg List.sum
        apply List.map_congr_left
        intro y hy
        rw [hErase y hy]
        rfl
      simp only [List.map_cons, List.sum_cons, List.erase_cons_head]
      rw [hLeft, hRight, mqgs_list_sum_map_add_distrib, mqgs_list_sum_map_add_distrib, ih hTail]
      abel

theorem mqgs_pmSumList_orderedWeights_eq_of_pairwise_lt
    {K : Type} [CommSemiring K] {N D : Nat}
    (W : WeightsN N D K) (ι : V N → Fin D) :
    ∀ L : List (V N), L.Pairwise (· < ·) →
      pmSumList (mqgs_orderedWeights W) ι L = pmSumList W ι L := by
  intro L
  generalize hn : L.length = n
  induction n using Nat.strong_induction_on generalizing L with
  | h n ih =>
      intro hPair
      cases L with
      | nil => rfl
      | cons v S =>
          rw [mqgs_pmSumList_cons, mqgs_pmSumList_cons]
          apply congrArg List.sum
          apply List.map_congr_left
          intro x hx
          have hvx : v < x := (List.pairwise_cons.mp hPair).1 x hx
          change mqgs_orderedWeight W v x (ι v) (ι x) *
              pmSumList (mqgs_orderedWeights W) ι (S.erase x) =
            W (mkEdge v x (ι v) (ι x)) * pmSumList W ι (S.erase x)
          rw [mqgs_orderedWeight_of_lt W v x (ι v) (ι x) hvx]
          apply congrArg (fun z => W (mkEdge v x (ι v) (ι x)) * z)
          have hRestLength : (S.erase x).length < n := by
            have hErase := List.length_erase_add_one hx
            simp only [List.length_cons] at hn
            omega
          exact ih (S.erase x).length hRestLength (S.erase x) rfl
            ((List.pairwise_cons.mp hPair).2.erase x)

theorem mqgs_pmSumList_swap_head
    {K : Type} [CommSemiring K] {N D : Nat}
    (W : WeightsN N D K) (ι : V N → Fin D)
    (a b : V N) (L : List (V N)) (hFull : (a :: b :: L).Nodup)
    (hSym : ∀ u v, W (mkEdge u v (ι u) (ι v)) =
      W (mkEdge v u (ι v) (ι u))) :
    pmSumList W ι (a :: b :: L) = pmSumList W ι (b :: a :: L) := by
  have hL : L.Nodup := hFull.tail.tail
  have haL : a ∉ L := fun ha => (List.nodup_cons.mp hFull).1 (by simp [ha])
  have hbL : b ∉ L := (List.nodup_cons.mp hFull.tail).1
  have hEraseB : ∀ x ∈ L, (b :: L).erase x = b :: L.erase x := by
    intro x hx
    apply List.erase_cons_tail
    intro hbeq
    have hbx : b = x := by simpa only [beq_iff_eq] using hbeq
    subst x
    exact hbL hx
  have hEraseA : ∀ x ∈ L, (a :: L).erase x = a :: L.erase x := by
    intro x hx
    apply List.erase_cons_tail
    intro hbeq
    have hax : a = x := by simpa only [beq_iff_eq] using hbeq
    subst x
    exact haL hx
  have hExpandB : ∀ x ∈ L,
      pmSumList W ι (b :: L.erase x) =
        ((L.erase x).map (fun y => W (mkEdge b y (ι b) (ι y)) *
          pmSumList W ι ((L.erase x).erase y))).sum := fun x _ =>
    mqgs_pmSumList_cons W ι b (L.erase x)
  have hExpandA : ∀ y ∈ L,
      pmSumList W ι (a :: L.erase y) =
        ((L.erase y).map (fun x => W (mkEdge a x (ι a) (ι x)) *
          pmSumList W ι ((L.erase y).erase x))).sum := fun y _ =>
    mqgs_pmSumList_cons W ι a (L.erase y)
  have hDouble :
      (L.map (fun x => W (mkEdge a x (ι a) (ι x)) *
        ((L.erase x).map (fun y => W (mkEdge b y (ι b) (ι y)) *
          pmSumList W ι ((L.erase x).erase y))).sum)).sum =
      (L.map (fun y => W (mkEdge b y (ι b) (ι y)) *
        ((L.erase y).map (fun x => W (mkEdge a x (ι a) (ι x)) *
          pmSumList W ι ((L.erase y).erase x))).sum)).sum := by
    calc
      _ = (L.map (fun x => ((L.erase x).map (fun y =>
          W (mkEdge a x (ι a) (ι x)) *
            (W (mkEdge b y (ι b) (ι y)) *
              pmSumList W ι ((L.erase x).erase y)))).sum)).sum := by
        apply congrArg List.sum
        apply List.map_congr_left
        intro x _
        rw [mqgs_mul_list_sum]
        apply congrArg List.sum
        simp only [List.map_map, Function.comp_def]
      _ = (L.map (fun y => ((L.erase y).map (fun x =>
          W (mkEdge a x (ι a) (ι x)) *
            (W (mkEdge b y (ι b) (ι y)) *
              pmSumList W ι ((L.erase x).erase y)))).sum)).sum :=
        mqgs_list_sum_erase_transpose _ L hL
      _ = _ := by
        apply congrArg List.sum
        apply List.map_congr_left
        intro y _
        rw [mqgs_mul_list_sum]
        apply congrArg List.sum
        simp only [List.map_map, Function.comp_def]
        apply List.map_congr_left
        intro x _
        rw [List.erase_comm]
        ac_rfl
  rw [mqgs_pmSumList_cons, mqgs_pmSumList_cons]
  simp only [List.map_cons, List.sum_cons, List.erase_cons_head]
  have hCleanA :
      (L.map (fun x => W (mkEdge a x (ι a) (ι x)) *
        pmSumList W ι ((b :: L).erase x))).sum =
      (L.map (fun x => W (mkEdge a x (ι a) (ι x)) *
        pmSumList W ι (b :: L.erase x))).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro x hx
    rw [hEraseB x hx]
  have hCleanB :
      (L.map (fun x => W (mkEdge b x (ι b) (ι x)) *
        pmSumList W ι ((a :: L).erase x))).sum =
      (L.map (fun x => W (mkEdge b x (ι b) (ι x)) *
        pmSumList W ι (a :: L.erase x))).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro x hx
    rw [hEraseA x hx]
  rw [hCleanA, hCleanB]
  have hExpandSumB :
      (L.map (fun x => W (mkEdge a x (ι a) (ι x)) *
        pmSumList W ι (b :: L.erase x))).sum =
      (L.map (fun x => W (mkEdge a x (ι a) (ι x)) *
        ((L.erase x).map (fun y => W (mkEdge b y (ι b) (ι y)) *
          pmSumList W ι ((L.erase x).erase y))).sum)).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro x hx
    rw [hExpandB x hx]
  have hExpandSumA :
      (L.map (fun y => W (mkEdge b y (ι b) (ι y)) *
        pmSumList W ι (a :: L.erase y))).sum =
      (L.map (fun y => W (mkEdge b y (ι b) (ι y)) *
        ((L.erase y).map (fun x => W (mkEdge a x (ι a) (ι x)) *
          pmSumList W ι ((L.erase y).erase x))).sum)).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro y hy
    rw [hExpandA y hy]
  rw [hExpandSumB, hExpandSumA, hDouble, hSym a b]

theorem mqgs_pmSumList_perm
    {K : Type} [CommSemiring K] {N D : Nat}
    (W : WeightsN N D K) (ι : V N → Fin D)
    (hSym : ∀ u v, W (mkEdge u v (ι u) (ι v)) =
      W (mkEdge v u (ι v) (ι u))) :
    ∀ L K' : List (V N), L.Nodup → L.Perm K' →
      pmSumList W ι L = pmSumList W ι K' := by
  intro L
  generalize hn : L.length = n
  induction n using Nat.strong_induction_on generalizing L with
  | h n ih =>
      intro K' hL hPerm
      induction hPerm with
      | nil => rfl
      | @cons a L K' hPerm _ =>
          have hTailL : L.Nodup := hL.tail
          rw [mqgs_pmSumList_cons, mqgs_pmSumList_cons]
          let F : V N → K := fun x => W (mkEdge a x (ι a) (ι x)) *
            pmSumList W ι (K'.erase x)
          calc
            (L.map (fun x => W (mkEdge a x (ι a) (ι x)) *
              pmSumList W ι (L.erase x))).sum = (L.map F).sum := by
                apply congrArg List.sum
                apply List.map_congr_left
                intro x hx
                apply congrArg (fun z => W (mkEdge a x (ι a) (ι x)) * z)
                have hErasePerm : (L.erase x).Perm (K'.erase x) := hPerm.erase x
                have hEraseLength : (L.erase x).length < n := by
                  have hLength := List.length_erase_add_one hx
                  simp only [List.length_cons] at hn
                  omega
                exact ih (L.erase x).length hEraseLength (L.erase x) rfl
                  (K'.erase x) (hTailL.erase x) hErasePerm
            _ = (K'.map F).sum := (hPerm.map F).sum_eq
      | @swap a b L => exact mqgs_pmSumList_swap_head W ι b a L hL hSym
      | @trans L K' M h₁ h₂ ih₁ ih₂ =>
          have hnK : K'.length = n := h₁.length_eq.symm.trans hn
          exact (ih₁ hn hL).trans (ih₂ hnK (h₁.nodup_iff.mp hL))

def mqgs_pullbackWeights {K : Type} {M N D : Nat}
    (W : WeightsN N D K) (f : V M → V N) : WeightsN M D K :=
  fun e => W (mkEdge (f e.u) (f e.v) e.i e.j)

theorem mqgs_pmSumList_pullback
    {K : Type} [Semiring K] {M N D : Nat}
    (W : WeightsN N D K) (f : V M → V N) (hf : Function.Injective f)
    (ι : V M → Fin D) (κ : V N → Fin D)
    (hColor : ∀ u, κ (f u) = ι u) : ∀ L : List (V M),
      pmSumList (mqgs_pullbackWeights W f) ι L = pmSumList W κ (L.map f) := by
  intro L
  generalize hn : L.length = m
  induction m using Nat.strong_induction_on generalizing L with
  | h m ih =>
      cases L with
      | nil => rfl
      | cons v S =>
          rw [mqgs_pmSumList_cons]
          simp only [List.map_cons]
          rw [mqgs_pmSumList_cons]
          simp only [List.map_map, Function.comp_def]
          apply congrArg List.sum
          apply List.map_congr_left
          intro x hx
          change W (mkEdge (f v) (f x) (ι v) (ι x)) *
              pmSumList (mqgs_pullbackWeights W f) ι (S.erase x) =
            W (mkEdge (f v) (f x) (κ (f v)) (κ (f x))) *
              pmSumList W κ ((S.map f).erase (f x))
          rw [hColor v, hColor x, ← List.map_erase hf]
          apply congrArg (fun z => W (mkEdge (f v) (f x) (ι v) (ι x)) * z)
          have hRestLength : (S.erase x).length < m := by
            have hErase := List.length_erase_add_one hx
            simp only [List.length_cons] at hn
            omega
          exact ih (S.erase x).length hRestLength (S.erase x) rfl

def mqgs_relabelWeights {K : Type} [Zero K] {N D : Nat}
    (W : WeightsN N D K) (σ : Equiv.Perm (V N)) : WeightsN N D K :=
  mqgs_pullbackWeights (mqgs_orderedWeights W) σ

theorem mqgs_orderedWeight_relabelWeights
    {K : Type} [Zero K] {N D : Nat}
    (W : WeightsN N D K) (σ : Equiv.Perm (V N))
    (u v : V N) (i j : Fin D) :
    mqgs_orderedWeight (mqgs_relabelWeights W σ) u v i j =
      mqgs_orderedWeight W (σ u) (σ v) i j := by
  rcases lt_trichotomy u v with huv | huv | huv
  · rw [mqgs_orderedWeight_of_lt _ _ _ _ _ huv]
    rfl
  · subst v
    simp [mqgs_orderedWeight]
  · rw [mqgs_orderedWeight_of_gt _ _ _ _ _ huv]
    change mqgs_orderedWeight W (σ v) (σ u) j i = _
    exact mqgs_orderedWeight_swap W (σ v) (σ u) j i

theorem mqgs_vertices_map_perm {N : Nat} (σ : Equiv.Perm (V N)) :
    ((vertices N).map σ).Perm (vertices N) := by
  apply (List.perm_ext_iff_of_nodup
    ((mqgs_vertices_nodup N).map σ.injective) (mqgs_vertices_nodup N)).2
  intro vertex
  simp only [List.mem_map, mqgs_mem_vertices, iff_true]
  exact ⟨σ.symm vertex, by simp⟩

theorem mqgs_pmSumN_relabelWeights
    {K : Type} [CommSemiring K] {N D : Nat}
    (W : WeightsN N D K) (σ : Equiv.Perm (V N)) (ι : V N → Fin D) :
    pmSumN N D (mqgs_relabelWeights W σ) ι =
      pmSumN N D W (fun vertex => ι (σ.symm vertex)) := by
  let κ : V N → Fin D := fun vertex => ι (σ.symm vertex)
  have hPull := mqgs_pmSumList_pullback (mqgs_orderedWeights W) σ σ.injective ι κ
    (fun vertex => by simp [κ]) (vertices N)
  have hPerm := mqgs_pmSumList_perm (mqgs_orderedWeights W) κ (mqgs_orderedWeights_sym W κ)
    ((vertices N).map σ) (vertices N)
    ((mqgs_vertices_nodup N).map σ.injective) (mqgs_vertices_map_perm σ)
  have hCanonical := mqgs_pmSumList_orderedWeights_eq_of_pairwise_lt
    W κ (vertices N) (mqgs_vertices_pairwise_lt N)
  unfold pmSumN
  change pmSumList (mqgs_pullbackWeights (mqgs_orderedWeights W) σ) ι (vertices N) =
    pmSumList W κ (vertices N)
  exact hPull.trans (hPerm.trans hCanonical)

theorem mqgs_relabelWeights_eqSystem
    {K : Type} [CommSemiring K] {N D : Nat}
    (W : WeightsN N D K) (σ : Equiv.Perm (V N))
    (hW : EqSystemN N D W) : EqSystemN N D (mqgs_relabelWeights W σ) := by
  intro ι
  let κ : V N → Fin D := fun vertex => ι (σ.symm vertex)
  rw [mqgs_pmSumN_relabelWeights, hW κ]
  have hMono : allEqual κ ↔ allEqual ι := by
    rw [mqgs_allEqual_iff_forall_eq, mqgs_allEqual_iff_forall_eq]
    constructor
    · intro h u v; simpa [κ] using h (σ u) (σ v)
    · intro h u v; exact h (σ.symm u) (σ.symm v)
  by_cases hι : allEqual ι
  · have hκ : allEqual κ := hMono.mpr hι; simp [hι, hκ]
  · have hκ : ¬ allEqual κ := fun h => hι (hMono.mp h); simp [hι, hκ]

end OpenProofs.Lib.MonochromaticQuantumGraphSharp
