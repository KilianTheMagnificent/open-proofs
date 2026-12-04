import FormalConjectures.Paper.MonochromaticQuantumGraph
import OpenProofs.Lib.MonochromaticQuantumGraphSharpBase

/-!
# Sharp color bound `D ≤ N - 2` for `MonochromaticQuantumGraph.EqSystemN`

Over every integral domain `K`, any solution `W : WeightsN N D K` to `EqSystemN N D W` on an even
number `N ≥ 6` of vertices with `D ≥ 3` colors satisfies `D ≤ N - 2`.

Part 2: transports full columns to every root, deduces `D ≤ N - 1`, shows boundary `D = N - 1`
forces diagonal matrix-unit edges and a fixed-point-free partner involution per color, and derives
a mixed-matching contradiction on even `N ≥ 6` vertices.
-/

open scoped BigOperators Polynomial Matrix NNReal
open MonochromaticQuantumGraph

namespace OpenProofs.Lib.MonochromaticQuantumGraphSharp

private def mqgs_FullColumnAt {K : Type} [Zero K] {N D : Nat}
    (W : WeightsN N D K) (root : V N) (output : Fin D)
    (neighbor : V N) : Prop :=
  (∃ rootColor : Fin D,
      mqgs_orderedWeight W root neighbor rootColor output ≠ 0) ∧
    ∀ rootColor other : Fin D, other ≠ output →
      mqgs_orderedWeight W root neighbor rootColor other = 0

private theorem mqgs_exists_fullColumnAt_domain
    {K : Type} [CommRing K] [IsDomain K] {n D : Nat}
    (hn : 2 ≤ n) (hD : 3 ≤ D)
    (W : WeightsN (n + 2) D K) (hW : EqSystemN (n + 2) D W)
    (root : V (n + 2)) (output : Fin D) :
    ∃ neighbor : V (n + 2), neighbor ≠ root ∧
      mqgs_FullColumnAt W root output neighbor := by
  let σ : Equiv.Perm (V (n + 2)) := Equiv.swap 0 root
  have hσ0 : σ 0 = root := by simp [σ]
  have hRelabeled : EqSystemN (n + 2) D (mqgs_relabelWeights W σ) :=
    mqgs_relabelWeights_eqSystem W σ hW
  obtain ⟨v, hv, hFull⟩ :=
    mqgs_exists_fullColumnAtZero_domain hn hD (mqgs_relabelWeights W σ) hRelabeled output
  have h0v : (0 : V (n + 2)) < v := Fin.pos_iff_ne_zero.mpr hv
  refine ⟨σ v, ?_, ?_⟩
  · intro hEqual
    apply hv
    apply σ.injective
    rw [hσ0]
    exact hEqual
  · constructor
    · obtain ⟨rootColor, hNonzero⟩ := hFull.1
      refine ⟨rootColor, ?_⟩
      rw [← hσ0, ← mqgs_orderedWeight_relabelWeights, mqgs_orderedWeight_of_lt _ _ _ _ _ h0v]
      exact hNonzero
    · intro rootColor other hOther
      rw [← hσ0, ← mqgs_orderedWeight_relabelWeights, mqgs_orderedWeight_of_lt _ _ _ _ _ h0v]
      exact hFull.2 rootColor other hOther

private def mqgs_FullColumnsAt {K : Type} [Zero K] {N D : Nat}
    (W : WeightsN N D K) (root : V N) : Prop :=
  ∀ output : Fin D, ∃ neighbor : V N, neighbor ≠ root ∧
    mqgs_FullColumnAt W root output neighbor

private theorem mqgs_fullColumnsAt_of_eqSystem_domain
    {K : Type} [CommRing K] [IsDomain K] {n D : Nat}
    (hn : 2 ≤ n) (hD : 3 ≤ D)
    (W : WeightsN (n + 2) D K) (hW : EqSystemN (n + 2) D W)
    (root : V (n + 2)) : mqgs_FullColumnsAt W root :=
  fun output => mqgs_exists_fullColumnAt_domain hn hD W hW root output

private theorem mqgs_fullColumnAt_outputs_eq_of_same_neighbor
    {K : Type} [Zero K] {N D : Nat}
    (W : WeightsN N D K) (root neighbor : V N)
    (a b : Fin D) (ha : mqgs_FullColumnAt W root a neighbor)
    (hb : mqgs_FullColumnAt W root b neighbor) : a = b := by
  by_contra hab
  obtain ⟨rootColor, hNonzero⟩ := ha.1
  exact hNonzero (hb.2 rootColor a hab)

private noncomputable def mqgs_fullColumnNeighborAt
    {K : Type} [Zero K] {N D : Nat}
    (W : WeightsN N D K) (root : V N)
    (hFull : mqgs_FullColumnsAt W root) (output : Fin D) :
    {neighbor : V N // neighbor ≠ root} :=
  ⟨Classical.choose (hFull output), (Classical.choose_spec (hFull output)).1⟩

private theorem mqgs_fullColumnNeighborAt_spec
    {K : Type} [Zero K] {N D : Nat}
    (W : WeightsN N D K) (root : V N)
    (hFull : mqgs_FullColumnsAt W root) (output : Fin D) :
    mqgs_FullColumnAt W root output (mqgs_fullColumnNeighborAt W root hFull output).1 :=
  (Classical.choose_spec (hFull output)).2

private theorem mqgs_fullColumnNeighborAt_injective
    {K : Type} [Zero K] {N D : Nat}
    (W : WeightsN N D K) (root : V N)
    (hFull : mqgs_FullColumnsAt W root) :
    Function.Injective (mqgs_fullColumnNeighborAt W root hFull) := by
  intro a b hab
  have hNeighbor :
      (mqgs_fullColumnNeighborAt W root hFull a).1 =
        (mqgs_fullColumnNeighborAt W root hFull b).1 := congrArg Subtype.val hab
  apply mqgs_fullColumnAt_outputs_eq_of_same_neighbor W root
    (mqgs_fullColumnNeighborAt W root hFull a).1 a b
  · exact mqgs_fullColumnNeighborAt_spec W root hFull a
  · rw [hNeighbor]; exact mqgs_fullColumnNeighborAt_spec W root hFull b

private theorem mqgs_fullColumnNeighborAt_surjective
    {K : Type} [Zero K] {n D : Nat}
    (hBoundary : D = n + 1)
    (W : WeightsN (n + 2) D K) (root : V (n + 2))
    (hFull : mqgs_FullColumnsAt W root) :
    Function.Surjective (mqgs_fullColumnNeighborAt W root hFull) := by
  have hCard :
      Fintype.card (Fin D) =
        Fintype.card {neighbor : V (n + 2) // neighbor ≠ root} := by
    simp only [Fintype.card_fin, Fintype.card_congr (finSuccAboveEquiv root).symm]
    exact hBoundary
  exact ((Fintype.bijective_iff_injective_and_card
    (mqgs_fullColumnNeighborAt W root hFull)).2
      ⟨mqgs_fullColumnNeighborAt_injective W root hFull, hCard⟩).2

private noncomputable def mqgs_boundaryOutputColor
    {K : Type} [Zero K] {n D : Nat}
    (hBoundary : D = n + 1)
    (W : WeightsN (n + 2) D K) (root neighbor : V (n + 2))
    (hne : neighbor ≠ root) (hFull : mqgs_FullColumnsAt W root) : Fin D :=
  Classical.choose (mqgs_fullColumnNeighborAt_surjective hBoundary W root hFull ⟨neighbor, hne⟩)

private theorem mqgs_boundaryOutputColor_neighbor
    {K : Type} [Zero K] {n D : Nat}
    (hBoundary : D = n + 1)
    (W : WeightsN (n + 2) D K) (root neighbor : V (n + 2))
    (hne : neighbor ≠ root) (hFull : mqgs_FullColumnsAt W root) :
    (mqgs_fullColumnNeighborAt W root hFull
      (mqgs_boundaryOutputColor hBoundary W root neighbor hne hFull)).1 = neighbor :=
  congrArg Subtype.val (Classical.choose_spec
    (mqgs_fullColumnNeighborAt_surjective hBoundary W root hFull ⟨neighbor, hne⟩))

private theorem mqgs_boundaryOutputColor_fullColumn
    {K : Type} [Zero K] {n D : Nat}
    (hBoundary : D = n + 1)
    (W : WeightsN (n + 2) D K) (root neighbor : V (n + 2))
    (hne : neighbor ≠ root) (hFull : mqgs_FullColumnsAt W root) :
    mqgs_FullColumnAt W root
      (mqgs_boundaryOutputColor hBoundary W root neighbor hne hFull) neighbor := by
  let output := mqgs_boundaryOutputColor hBoundary W root neighbor hne hFull
  have hSpec := mqgs_fullColumnNeighborAt_spec W root hFull output
  have hNeighbor := mqgs_boundaryOutputColor_neighbor hBoundary W root neighbor hne hFull
  rw [hNeighbor] at hSpec
  exact hSpec

private noncomputable def mqgs_edgeOutputColor
    {K : Type} [CommRing K] [IsDomain K] {n D : Nat}
    (hn : 2 ≤ n) (hD : 3 ≤ D) (hBoundary : D = n + 1)
    (W : WeightsN (n + 2) D K) (hW : EqSystemN (n + 2) D W)
    (root neighbor : V (n + 2)) (hne : neighbor ≠ root) : Fin D :=
  mqgs_boundaryOutputColor hBoundary W root neighbor hne
    (mqgs_fullColumnsAt_of_eqSystem_domain hn hD W hW root)

private theorem mqgs_edgeOutputColor_fullColumn
    {K : Type} [CommRing K] [IsDomain K] {n D : Nat}
    (hn : 2 ≤ n) (hD : 3 ≤ D) (hBoundary : D = n + 1)
    (W : WeightsN (n + 2) D K) (hW : EqSystemN (n + 2) D W)
    (root neighbor : V (n + 2)) (hne : neighbor ≠ root) :
    mqgs_FullColumnAt W root
      (mqgs_edgeOutputColor hn hD hBoundary W hW root neighbor hne) neighbor :=
  mqgs_boundaryOutputColor_fullColumn hBoundary W root neighbor hne
    (mqgs_fullColumnsAt_of_eqSystem_domain hn hD W hW root)

private theorem mqgs_edgeOutputColor_neighbor
    {K : Type} [CommRing K] [IsDomain K] {n D : Nat}
    (hn : 2 ≤ n) (hD : 3 ≤ D) (hBoundary : D = n + 1)
    (W : WeightsN (n + 2) D K) (hW : EqSystemN (n + 2) D W)
    (root neighbor : V (n + 2)) (hne : neighbor ≠ root) :
    (mqgs_fullColumnNeighborAt W root
      (mqgs_fullColumnsAt_of_eqSystem_domain hn hD W hW root)
      (mqgs_edgeOutputColor hn hD hBoundary W hW root neighbor hne)).1 = neighbor :=
  mqgs_boundaryOutputColor_neighbor hBoundary W root neighbor hne
    (mqgs_fullColumnsAt_of_eqSystem_domain hn hD W hW root)

private theorem mqgs_neighbors_eq_of_edgeOutputColors_eq
    {K : Type} [CommRing K] [IsDomain K] {n D : Nat}
    (hn : 2 ≤ n) (hD : 3 ≤ D) (hBoundary : D = n + 1)
    (W : WeightsN (n + 2) D K) (hW : EqSystemN (n + 2) D W)
    (root u v : V (n + 2)) (hu : u ≠ root) (hv : v ≠ root)
    (hColor : mqgs_edgeOutputColor hn hD hBoundary W hW root u hu =
      mqgs_edgeOutputColor hn hD hBoundary W hW root v hv) : u = v := by
  rw [← mqgs_edgeOutputColor_neighbor hn hD hBoundary W hW root u hu,
    ← mqgs_edgeOutputColor_neighbor hn hD hBoundary W hW root v hv, hColor]

private theorem mqgs_boundary_edge_unit_entry_ne_zero
    {K : Type} [CommRing K] [IsDomain K] {n D : Nat}
    (hn : 2 ≤ n) (hD : 3 ≤ D) (hBoundary : D = n + 1)
    (W : WeightsN (n + 2) D K) (hW : EqSystemN (n + 2) D W)
    (root neighbor : V (n + 2)) (hne : neighbor ≠ root) :
    mqgs_orderedWeight W root neighbor
      (mqgs_edgeOutputColor hn hD hBoundary W hW neighbor root hne.symm)
      (mqgs_edgeOutputColor hn hD hBoundary W hW root neighbor hne) ≠ 0 := by
  let left := mqgs_edgeOutputColor hn hD hBoundary W hW neighbor root hne.symm
  let right := mqgs_edgeOutputColor hn hD hBoundary W hW root neighbor hne
  have hRight := mqgs_edgeOutputColor_fullColumn hn hD hBoundary W hW root neighbor hne
  have hLeft := mqgs_edgeOutputColor_fullColumn hn hD hBoundary W hW neighbor root hne.symm
  obtain ⟨i, hi⟩ := hRight.1
  have hil : i = left := by
    by_contra hil
    have hZero : mqgs_orderedWeight W neighbor root right i = 0 := hLeft.2 right i hil
    rw [mqgs_orderedWeight_swap] at hZero
    exact hi hZero
  simpa [left, right, hil] using hi

private theorem mqgs_boundary_edge_eq_zero_of_right_ne
    {K : Type} [CommRing K] [IsDomain K] {n D : Nat}
    (hn : 2 ≤ n) (hD : 3 ≤ D) (hBoundary : D = n + 1)
    (W : WeightsN (n + 2) D K) (hW : EqSystemN (n + 2) D W)
    (root neighbor : V (n + 2)) (hne : neighbor ≠ root)
    (left right : Fin D)
    (hRight : right ≠ mqgs_edgeOutputColor hn hD hBoundary W hW root neighbor hne) :
    mqgs_orderedWeight W root neighbor left right = 0 :=
  (mqgs_edgeOutputColor_fullColumn hn hD hBoundary W hW root neighbor hne).2 left right hRight

private theorem mqgs_boundary_edge_eq_zero_of_left_ne
    {K : Type} [CommRing K] [IsDomain K] {n D : Nat}
    (hn : 2 ≤ n) (hD : 3 ≤ D) (hBoundary : D = n + 1)
    (W : WeightsN (n + 2) D K) (hW : EqSystemN (n + 2) D W)
    (root neighbor : V (n + 2)) (hne : neighbor ≠ root)
    (left right : Fin D)
    (hLeft : left ≠ mqgs_edgeOutputColor hn hD hBoundary W hW neighbor root hne.symm) :
    mqgs_orderedWeight W root neighbor left right = 0 := by
  rw [mqgs_orderedWeight_swap]
  exact (mqgs_edgeOutputColor_fullColumn
    hn hD hBoundary W hW neighbor root hne.symm).2 right left hLeft

private theorem mqgs_exists_incident_diagonal_ne_zero
    {K : Type} [CommRing K] [IsDomain K] {n D : Nat}
    (W : WeightsN (n + 2) D K) (hW : EqSystemN (n + 2) D W)
    (root : V (n + 2)) (color : Fin D) :
    ∃ neighbor : V (n + 2), neighbor ≠ root ∧
      mqgs_orderedWeight W root neighbor color color ≠ 0 := by
  let σ : Equiv.Perm (V (n + 2)) := Equiv.swap 0 root
  have hσ0 : σ 0 = root := by simp [σ]
  let W' : WeightsN (n + 2) D K := mqgs_relabelWeights W σ
  have hW' : EqSystemN (n + 2) D W' := mqgs_relabelWeights_eqSystem W σ hW
  by_contra hExists
  push Not at hExists
  let z : mqgs_VertexVectors (n + 2) D K := fun _ => mqgs_coordinateVector color
  have hEdge : ∀ v : V (n + 2), v ≠ 0 → mqgs_incidentContraction W' z 0 v = 0 := by
    intro v hv
    have h0v : (0 : V (n + 2)) < v := Fin.pos_iff_ne_zero.mpr hv
    have hNeighbor : σ v ≠ root := by
      intro hEqual
      apply hv
      apply σ.injective
      rw [hσ0]
      exact hEqual
    have hZero := hExists (σ v) hNeighbor
    rw [← hσ0, ← mqgs_orderedWeight_relabelWeights, mqgs_orderedWeight_of_lt _ _ _ _ _ h0v] at hZero
    simpa [W', z, mqgs_incidentContraction, mqgs_coordinateVector] using hZero
  letI : NeZero D := ⟨by intro hD; subst D; exact Fin.elim0 color⟩
  have hZero : mqgs_ghzAmplitude z = 0 :=
    mqgs_ghzAmplitude_eq_zero_of_root_incident_zero W' hW' z hEdge
  have hOne : mqgs_ghzAmplitude z = 1 := by
    unfold mqgs_ghzAmplitude
    rw [Fintype.sum_eq_single color]
    · simp [z, mqgs_coordinateVector]
    · intro c hc
      apply Finset.prod_eq_zero (Finset.mem_univ (0 : V (n + 2)))
      simp [z, mqgs_coordinateVector, hc]
  exact one_ne_zero (hOne ▸ hZero)

private theorem mqgs_edgeOutputColor_eq_of_diagonal_ne_zero
    {K : Type} [CommRing K] [IsDomain K] {n D : Nat}
    (hn : 2 ≤ n) (hD : 3 ≤ D) (hBoundary : D = n + 1)
    (W : WeightsN (n + 2) D K) (hW : EqSystemN (n + 2) D W)
    (root neighbor : V (n + 2)) (hne : neighbor ≠ root)
    (color : Fin D) (hNonzero : mqgs_orderedWeight W root neighbor color color ≠ 0) :
    mqgs_edgeOutputColor hn hD hBoundary W hW root neighbor hne = color := by
  by_contra hColor
  exact hNonzero (mqgs_boundary_edge_eq_zero_of_right_ne hn hD hBoundary W hW
    root neighbor hne color color (Ne.symm hColor))

private theorem mqgs_boundary_edge_outputColors_eq
    {K : Type} [CommRing K] [IsDomain K] {n D : Nat}
    (hn : 2 ≤ n) (hD : 3 ≤ D) (hBoundary : D = n + 1)
    (W : WeightsN (n + 2) D K) (hW : EqSystemN (n + 2) D W)
    (root neighbor : V (n + 2)) (hne : neighbor ≠ root) :
    mqgs_edgeOutputColor hn hD hBoundary W hW neighbor root hne.symm =
      mqgs_edgeOutputColor hn hD hBoundary W hW root neighbor hne := by
  let color := mqgs_edgeOutputColor hn hD hBoundary W hW root neighbor hne
  obtain ⟨v, hv, hDiagonal⟩ := mqgs_exists_incident_diagonal_ne_zero W hW root color
  have hVColor : mqgs_edgeOutputColor hn hD hBoundary W hW root v hv = color :=
    mqgs_edgeOutputColor_eq_of_diagonal_ne_zero hn hD hBoundary W hW root v hv color hDiagonal
  have hvn : v = neighbor := by
    apply mqgs_neighbors_eq_of_edgeOutputColors_eq hn hD hBoundary W hW root v neighbor hv hne
    simpa [color] using hVColor
  subst v
  by_contra hColors
  apply hDiagonal
  apply mqgs_boundary_edge_eq_zero_of_left_ne hn hD hBoundary W hW root neighbor hne color color
  intro hColorLeft
  exact hColors hColorLeft.symm

private theorem mqgs_boundary_edge_diagonal_entry_ne_zero
    {K : Type} [CommRing K] [IsDomain K] {n D : Nat}
    (hn : 2 ≤ n) (hD : 3 ≤ D) (hBoundary : D = n + 1)
    (W : WeightsN (n + 2) D K) (hW : EqSystemN (n + 2) D W)
    (root neighbor : V (n + 2)) (hne : neighbor ≠ root) :
    mqgs_orderedWeight W root neighbor
      (mqgs_edgeOutputColor hn hD hBoundary W hW root neighbor hne)
      (mqgs_edgeOutputColor hn hD hBoundary W hW root neighbor hne) ≠ 0 := by
  have hUnit := mqgs_boundary_edge_unit_entry_ne_zero hn hD hBoundary W hW root neighbor hne
  rw [mqgs_boundary_edge_outputColors_eq hn hD hBoundary W hW root neighbor hne] at hUnit
  exact hUnit

private noncomputable def mqgs_boundaryPartner
    {K : Type} [CommRing K] [IsDomain K] {n D : Nat}
    (hn : 2 ≤ n) (hD : 3 ≤ D)
    (W : WeightsN (n + 2) D K) (hW : EqSystemN (n + 2) D W)
    (root : V (n + 2)) (color : Fin D) : V (n + 2) :=
  (mqgs_fullColumnNeighborAt W root
    (mqgs_fullColumnsAt_of_eqSystem_domain hn hD W hW root) color).1

private theorem mqgs_boundaryPartner_ne
    {K : Type} [CommRing K] [IsDomain K] {n D : Nat}
    (hn : 2 ≤ n) (hD : 3 ≤ D)
    (W : WeightsN (n + 2) D K) (hW : EqSystemN (n + 2) D W)
    (root : V (n + 2)) (color : Fin D) :
    mqgs_boundaryPartner hn hD W hW root color ≠ root :=
  (mqgs_fullColumnNeighborAt W root
    (mqgs_fullColumnsAt_of_eqSystem_domain hn hD W hW root) color).2

private theorem mqgs_edgeOutputColor_boundaryPartner
    {K : Type} [CommRing K] [IsDomain K] {n D : Nat}
    (hn : 2 ≤ n) (hD : 3 ≤ D) (hBoundary : D = n + 1)
    (W : WeightsN (n + 2) D K) (hW : EqSystemN (n + 2) D W)
    (root : V (n + 2)) (color : Fin D) :
    mqgs_edgeOutputColor hn hD hBoundary W hW root
      (mqgs_boundaryPartner hn hD W hW root color)
      (mqgs_boundaryPartner_ne hn hD W hW root color) = color := by
  apply mqgs_fullColumnNeighborAt_injective W root
    (mqgs_fullColumnsAt_of_eqSystem_domain hn hD W hW root)
  apply Subtype.ext
  rw [mqgs_edgeOutputColor_neighbor hn hD hBoundary W hW root
    (mqgs_boundaryPartner hn hD W hW root color)
    (mqgs_boundaryPartner_ne hn hD W hW root color)]
  rfl

private theorem mqgs_boundaryPartner_partner
    {K : Type} [CommRing K] [IsDomain K] {n D : Nat}
    (hn : 2 ≤ n) (hD : 3 ≤ D) (hBoundary : D = n + 1)
    (W : WeightsN (n + 2) D K) (hW : EqSystemN (n + 2) D W)
    (root : V (n + 2)) (color : Fin D) :
    mqgs_boundaryPartner hn hD W hW
      (mqgs_boundaryPartner hn hD W hW root color) color = root := by
  let neighbor := mqgs_boundaryPartner hn hD W hW root color
  have hne : neighbor ≠ root := mqgs_boundaryPartner_ne hn hD W hW root color
  have hForward := mqgs_edgeOutputColor_boundaryPartner hn hD hBoundary W hW root color
  have hBackward :
      mqgs_edgeOutputColor hn hD hBoundary W hW neighbor root hne.symm = color := by
    rw [mqgs_boundary_edge_outputColors_eq hn hD hBoundary W hW root neighbor hne]
    exact hForward
  apply mqgs_neighbors_eq_of_edgeOutputColors_eq hn hD hBoundary W hW neighbor
    (mqgs_boundaryPartner hn hD W hW neighbor color) root
    (mqgs_boundaryPartner_ne hn hD W hW neighbor color) hne.symm
  rw [mqgs_edgeOutputColor_boundaryPartner hn hD hBoundary W hW neighbor color]
  exact hBackward.symm

private theorem mqgs_boundary_pair_step
    {K : Type} [CommRing K] [IsDomain K] {n D : Nat}
    (hn : 2 ≤ n) (hD : 3 ≤ D) (hBoundary : D = n + 1)
    (W : WeightsN (n + 2) D K) (hW : EqSystemN (n + 2) D W)
    (u v : V (n + 2)) (hvu : v ≠ u) (L : List (V (n + 2)))
    (hNodup : (u :: v :: L).Nodup)
    (κ : V (n + 2) → Fin D)
    (hκ : pmSumList (mqgs_orderedWeights W) κ L ≠ 0) :
    ∃ ι : V (n + 2) → Fin D,
      ι u = mqgs_edgeOutputColor hn hD hBoundary W hW u v hvu ∧
      ι v = mqgs_edgeOutputColor hn hD hBoundary W hW u v hvu ∧
      (∀ x ∈ L, ι x = κ x) ∧
      pmSumList (mqgs_orderedWeights W) ι (u :: v :: L) ≠ 0 := by
  have huL : u ∉ L := fun hu => (List.nodup_cons.mp hNodup).1 (by simp [hu])
  have hvL : v ∉ L := (List.nodup_cons.mp hNodup.tail).1
  let color := mqgs_edgeOutputColor hn hD hBoundary W hW u v hvu
  let ι : V (n + 2) → Fin D := Function.update (Function.update κ u color) v color
  have hColorU : ι u = color := by simp [ι, Ne.symm hvu]
  have hColorV : ι v = color := by simp [ι]
  have hColorRest : ∀ x ∈ L, ι x = κ x := by
    intro x hx
    have hxu : x ≠ u := fun h => huL (h ▸ hx)
    have hxv : x ≠ v := fun h => hvL (h ▸ hx)
    simp [ι, hxu, hxv]
  refine ⟨ι, hColorU, hColorV, hColorRest, ?_⟩
  have hEdge : mqgs_orderedWeight W u v (ι u) (ι v) ≠ 0 := by
    simpa [hColorU, hColorV, color] using
      mqgs_boundary_edge_diagonal_entry_ne_zero hn hD hBoundary W hW u v hvu
  have hLater : ∀ x ∈ L, mqgs_orderedWeight W u x (ι u) (ι x) = 0 := by
    intro x hx
    have hxu : x ≠ u := fun h => huL (h ▸ hx)
    have hxv : x ≠ v := fun h => hvL (h ▸ hx)
    apply mqgs_boundary_edge_eq_zero_of_left_ne hn hD hBoundary W hW u x hxu (ι u) (ι x)
    rw [mqgs_boundary_edge_outputColors_eq hn hD hBoundary W hW u x hxu, hColorU]
    intro hColor
    have hvx : v = x := mqgs_neighbors_eq_of_edgeOutputColors_eq
      hn hD hBoundary W hW u v x hvu hxu (by simpa [color] using hColor)
    exact hxv hvx.symm
  have hRestEq :
      pmSumList (mqgs_orderedWeights W) ι L = pmSumList (mqgs_orderedWeights W) κ L :=
    mqgs_pmSumListAux_coloring_congr (mqgs_orderedWeights W) ι κ L.length L hColorRest
  rw [mqgs_pmSumList_cons]
  simp only [List.map_cons, List.sum_cons, List.erase_cons_head]
  change mqgs_orderedWeight W u v (ι u) (ι v) * pmSumList (mqgs_orderedWeights W) ι L +
    (L.map (fun x => mqgs_orderedWeight W u x (ι u) (ι x) *
      pmSumList (mqgs_orderedWeights W) ι ((v :: L).erase x))).sum ≠ 0
  have hTail :
      (L.map (fun x => mqgs_orderedWeight W u x (ι u) (ι x) *
        pmSumList (mqgs_orderedWeights W) ι ((v :: L).erase x))).sum = 0 := by
    apply List.sum_eq_zero
    intro term hTerm
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hTerm
    rw [hLater x hx, zero_mul]
  rw [hTail, add_zero, hRestEq]
  exact mul_ne_zero hEdge hκ

private theorem mqgs_exists_boundary_nonzero
    {K : Type} [CommRing K] [IsDomain K] {n D : Nat}
    (hn : 2 ≤ n) (hD : 3 ≤ D) (hBoundary : D = n + 1)
    (W : WeightsN (n + 2) D K) (hW : EqSystemN (n + 2) D W) :
    ∀ L : List (V (n + 2)), L.Nodup → Even L.length →
      ∃ ι : V (n + 2) → Fin D, pmSumList (mqgs_orderedWeights W) ι L ≠ 0 := by
  intro L
  induction L using List.twoStepInduction with
  | nil =>
      intro _ _
      exact ⟨fun _ => ⟨0, by omega⟩, by change (1 : K) ≠ 0; exact one_ne_zero⟩
  | singleton u =>
      intro _ hEven
      obtain ⟨k, hk⟩ := hEven
      simp only [List.length_cons, List.length_nil] at hk
      omega
  | cons_cons u v L ih _ =>
      intro hNodup hEven
      have hRestNodup : L.Nodup := hNodup.tail.tail
      have hRestEven : Even L.length := by
        obtain ⟨k, hk⟩ := hEven
        simp only [List.length_cons] at hk
        exact ⟨k - 1, by omega⟩
      obtain ⟨κ, hκ⟩ := ih hRestNodup hRestEven
      have hvu : v ≠ u := by
        intro hvu
        subst v
        exact (List.nodup_cons.mp hNodup).1 (by simp)
      obtain ⟨ι, _, _, _, hNonzero⟩ :=
        mqgs_boundary_pair_step hn hD hBoundary W hW u v hvu L hNodup κ hκ
      exact ⟨ι, hNonzero⟩

private theorem mqgs_exists_fin_avoiding_four {N : Nat} (hN : 6 ≤ N)
    (a b c d : Fin N) :
    ∃ x : Fin N, x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ d := by
  classical
  let s : Finset (Fin N) := {a, b, c, d}
  have hsCard : s.card ≤ 4 := by
    dsimp [s]
    calc
      ({a, b, c, d} : Finset (Fin N)).card ≤ ({b, c, d} : Finset (Fin N)).card + 1 :=
        Finset.card_insert_le a {b, c, d}
      _ ≤ ({c, d} : Finset (Fin N)).card + 2 := by
        have := Finset.card_insert_le b ({c, d} : Finset (Fin N)); omega
      _ ≤ ({d} : Finset (Fin N)).card + 3 := by
        have := Finset.card_insert_le c ({d} : Finset (Fin N)); omega
      _ ≤ 4 := by simp
  have hsLt : s.card < ENat.card (Fin N) := by
    rw [ENat.card_eq_coe_fintype_card]
    simp only [Fintype.card_fin]
    exact_mod_cast (show s.card < N by omega)
  obtain ⟨x, hx⟩ := Finset.exists_not_mem_of_card_lt_enatCard hsLt
  exact ⟨x, by simpa [s] using hx⟩

private theorem mqgs_vertices_perm_four_cons_remainder {N : Nat}
    (a b c d : V N) (hDistinct : [a, b, c, d].Nodup) :
    let R := ((((vertices N).erase a).erase b).erase c).erase d
    (vertices N).Perm (a :: b :: c :: d :: R) := by
  dsimp
  have hab : a ≠ b := by intro h; subst b; simpa using hDistinct
  have hac : a ≠ c := by intro h; subst c; simpa using hDistinct
  have had : a ≠ d := by intro h; subst d; simpa using hDistinct
  have hbc : b ≠ c := by intro h; subst c; simpa using hDistinct
  have hbd : b ≠ d := by intro h; subst d; simpa using hDistinct
  have hcd : c ≠ d := by intro h; subst d; simpa using hDistinct
  have ha : a ∈ vertices N := mqgs_mem_vertices a
  have hb : b ∈ (vertices N).erase a := by simpa [hab.symm] using mqgs_mem_vertices b
  have hc : c ∈ ((vertices N).erase a).erase b := by
    simpa [hac.symm, hbc.symm] using mqgs_mem_vertices c
  have hd : d ∈ (((vertices N).erase a).erase b).erase c := by
    simpa [had.symm, hbd.symm, hcd.symm] using mqgs_mem_vertices d
  exact (List.perm_cons_erase ha).trans
    ((List.perm_cons_erase hb).cons a |>.trans
      ((List.perm_cons_erase hc).cons b |>.cons a |>.trans
        ((List.perm_cons_erase hd).cons c |>.cons b |>.cons a)))

private theorem mqgs_no_boundary_eqSystem_domain
    {K : Type} [CommRing K] [IsDomain K] {n D : Nat}
    (hn : 4 ≤ n) (hEven : Even (n + 2))
    (hD : 3 ≤ D) (hBoundary : D = n + 1)
    (W : WeightsN (n + 2) D K) :
    ¬ EqSystemN (n + 2) D W := by
  intro hW
  have hnTwo : 2 ≤ n := by omega
  let colorA : Fin D := ⟨0, by omega⟩
  let colorB : Fin D := ⟨1, by omega⟩
  have hColors : colorA ≠ colorB := by
    intro h
    have := congrArg Fin.val h
    simp [colorA, colorB] at this
  let root : V (n + 2) := ⟨0, by omega⟩
  let u := mqgs_boundaryPartner hnTwo hD W hW root colorA
  have huRoot : u ≠ root := mqgs_boundaryPartner_ne hnTwo hD W hW root colorA
  let forbiddenRoot := mqgs_boundaryPartner hnTwo hD W hW root colorB
  let forbiddenU := mqgs_boundaryPartner hnTwo hD W hW u colorB
  obtain ⟨v, hvRoot, hvU, hvForbiddenRoot, hvForbiddenU⟩ :=
    mqgs_exists_fin_avoiding_four (N := n + 2) (by omega)
      root u forbiddenRoot forbiddenU
  let w := mqgs_boundaryPartner hnTwo hD W hW v colorB
  have hwV : w ≠ v := mqgs_boundaryPartner_ne hnTwo hD W hW v colorB
  have hwRoot : w ≠ root := by
    intro hwr
    have hInv := mqgs_boundaryPartner_partner hnTwo hD hBoundary W hW v colorB
    change mqgs_boundaryPartner hnTwo hD W hW w colorB = v at hInv
    rw [hwr] at hInv
    exact hvForbiddenRoot (by simpa [forbiddenRoot] using hInv.symm)
  have hwU : w ≠ u := by
    intro hwu
    have hInv := mqgs_boundaryPartner_partner hnTwo hD hBoundary W hW v colorB
    change mqgs_boundaryPartner hnTwo hD W hW w colorB = v at hInv
    rw [hwu] at hInv
    exact hvForbiddenU (by simpa [forbiddenU] using hInv.symm)
  have hFour : [root, u, v, w].Nodup := by
    simp [huRoot, huRoot.symm, hvRoot, hvRoot.symm, hvU, hvU.symm,
      hwRoot, hwRoot.symm, hwU, hwU.symm, hwV, hwV.symm]
  let R := ((((vertices (n + 2)).erase root).erase u).erase v).erase w
  let P := root :: u :: v :: w :: R
  have hPerm : (vertices (n + 2)).Perm P := by
    simpa [R, P] using mqgs_vertices_perm_four_cons_remainder root u v w hFour
  have hPNodup : P.Nodup := hPerm.nodup_iff.mp (mqgs_vertices_nodup (n + 2))
  have hREven : Even R.length := by
    have hLength : n + 2 = R.length + 4 := by
      simpa [P, mqgs_vertices_length] using hPerm.length_eq
    obtain ⟨k, hk⟩ := hEven
    exact ⟨k - 2, by omega⟩
  have hRNodup : R.Nodup := hPNodup.tail.tail.tail.tail
  have hVWPNodup : (v :: w :: R).Nodup := hPNodup.tail.tail
  obtain ⟨κR, hκR⟩ := mqgs_exists_boundary_nonzero hnTwo hD hBoundary W hW R hRNodup hREven
  obtain ⟨κVW, hκVW_v, _, _, hκVW⟩ :=
    mqgs_boundary_pair_step hnTwo hD hBoundary W hW v w hwV R hVWPNodup κR hκR
  obtain ⟨ι, hι_root, _, hι_rest, hNonzeroP⟩ :=
    mqgs_boundary_pair_step hnTwo hD hBoundary W hW root u huRoot (v :: w :: R) hPNodup κVW hκVW
  have hOutputA : mqgs_edgeOutputColor hnTwo hD hBoundary W hW root u huRoot = colorA := by
    simpa [u] using mqgs_edgeOutputColor_boundaryPartner hnTwo hD hBoundary W hW root colorA
  have hOutputB : mqgs_edgeOutputColor hnTwo hD hBoundary W hW v w hwV = colorB := by
    simpa [w] using mqgs_edgeOutputColor_boundaryPartner hnTwo hD hBoundary W hW v colorB
  have hRootColor : ι root = colorA := hι_root.trans hOutputA
  have hVColor : ι v = colorB := (hι_rest v (by simp)).trans (hκVW_v.trans hOutputB)
  have hNotMono : ¬ allEqual ι := by
    rw [mqgs_allEqual_iff_forall_eq]
    push Not
    exact ⟨root, v, by simpa [hRootColor, hVColor] using hColors⟩
  have hZero : pmSumN (n + 2) D W ι = 0 := by
    rw [hW ι]
    simp [hNotMono]
  have hPermSum :
      pmSumList (mqgs_orderedWeights W) ι (vertices (n + 2)) =
        pmSumList (mqgs_orderedWeights W) ι P :=
    mqgs_pmSumList_perm (mqgs_orderedWeights W) ι (mqgs_orderedWeights_sym W ι)
      (vertices (n + 2)) P (mqgs_vertices_nodup (n + 2)) hPerm
  have hCanonical :
      pmSumList (mqgs_orderedWeights W) ι (vertices (n + 2)) =
        pmSumList W ι (vertices (n + 2)) :=
    mqgs_pmSumList_orderedWeights_eq_of_pairwise_lt
      W ι (vertices (n + 2)) (mqgs_vertices_pairwise_lt (n + 2))
  have hNonzero : pmSumN (n + 2) D W ι ≠ 0 := by
    unfold pmSumN
    rw [← hCanonical, hPermSum]
    exact hNonzeroP
  exact hNonzero hZero

private theorem mqgs_fullColumnAtZero_outputs_eq_of_same_neighbor
    {K : Type} [Zero K] {n D : Nat}
    (W : WeightsN (n + 2) D K) (a b : Fin D) (u : V (n + 2))
    (ha : mqgs_FullColumnAtZero W a u) (hb : mqgs_FullColumnAtZero W b u) : a = b := by
  by_contra hab
  obtain ⟨rootColor, hNonzero⟩ := ha.1
  exact hNonzero (hb.2 rootColor a hab)

private noncomputable def mqgs_fullColumnNeighbor
    {K : Type} [Zero K] {n D : Nat}
    (W : WeightsN (n + 2) D K)
    (hFull : ∀ output : Fin D,
      ∃ neighbor : V (n + 2), neighbor ≠ 0 ∧ mqgs_FullColumnAtZero W output neighbor)
    (output : Fin D) : {neighbor : V (n + 2) // neighbor ≠ 0} :=
  ⟨Classical.choose (hFull output), (Classical.choose_spec (hFull output)).1⟩

private theorem mqgs_fullColumnNeighbor_injective
    {K : Type} [Zero K] {n D : Nat}
    (W : WeightsN (n + 2) D K)
    (hFull : ∀ output : Fin D,
      ∃ neighbor : V (n + 2), neighbor ≠ 0 ∧ mqgs_FullColumnAtZero W output neighbor) :
    Function.Injective (mqgs_fullColumnNeighbor W hFull) := by
  intro a b hab
  have hNeighbor :
      (mqgs_fullColumnNeighbor W hFull a).1 =
        (mqgs_fullColumnNeighbor W hFull b).1 := congrArg Subtype.val hab
  apply mqgs_fullColumnAtZero_outputs_eq_of_same_neighbor W a b
    (mqgs_fullColumnNeighbor W hFull a).1
  · exact (Classical.choose_spec (hFull a)).2
  · rw [hNeighbor]; exact (Classical.choose_spec (hFull b)).2

private theorem mqgs_colorCount_le_neighbors_of_eqSystem_domain
    {K : Type} [CommRing K] [IsDomain K] {n D : Nat}
    (hn : 2 ≤ n) (hD : 3 ≤ D)
    (W : WeightsN (n + 2) D K) (hW : EqSystemN (n + 2) D W) :
    D ≤ n + 1 := by
  have hFull : ∀ output : Fin D,
      ∃ neighbor : V (n + 2), neighbor ≠ 0 ∧ mqgs_FullColumnAtZero W output neighbor :=
    fun output => mqgs_exists_fullColumnAtZero_domain hn hD W hW output
  have hCard :
      Fintype.card (Fin D) ≤ Fintype.card {neighbor : V (n + 2) // neighbor ≠ 0} :=
    Fintype.card_le_of_injective (mqgs_fullColumnNeighbor W hFull)
      (mqgs_fullColumnNeighbor_injective W hFull)
  simpa only [Fintype.card_fin,
    Fintype.card_congr (finSuccAboveEquiv (0 : Fin (n + 2))).symm] using hCard

theorem colorCount_le_sub_two
    {K : Type} [CommRing K] [IsDomain K] {N D : Nat}
    (hN : 6 ≤ N) (hEven : Even N) (hD : 3 ≤ D)
    (W : WeightsN N D K) (hW : EqSystemN N D W) :
    D ≤ N - 2 := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
  have hNeighbors : D ≤ n + 1 :=
    mqgs_colorCount_le_neighbors_of_eqSystem_domain (by omega) hD W hW
  by_contra hNot
  have hBoundary : D = n + 1 := by omega
  exact mqgs_no_boundary_eqSystem_domain (by omega) hEven hD hBoundary W hW

theorem no_solution_domain_of_gt_sub_two
    {K : Type} [CommRing K] [IsDomain K] {N D : Nat}
    (hN : 6 ≤ N) (hEven : Even N) (hD : 3 ≤ D) (hLarge : N - 2 < D) :
    ¬ ∃ W : WeightsN N D K, EqSystemN N D W := by
  rintro ⟨W, hW⟩
  have hBound := colorCount_le_sub_two hN hEven hD W hW
  omega

end OpenProofs.Lib.MonochromaticQuantumGraphSharp
