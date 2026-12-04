import OpenProofs.Lib.MonochromaticQuantumGraph6x3Edges

/-! The support of the fifteen perfect matchings in a solution with single-entry edges. -/

noncomputable section
open MonochromaticQuantumGraph
open OpenProofs.Lib.MonochromaticQuantumGraphSharp

namespace OpenProofs.Lib.MonochromaticQuantumGraph6x3.Matchings

abbrev MId := Fin 15
abbrev Vtx := Fin 6
abbrev Coloring := Vtx → Fin 3

/-- The three edges of each matching, in the order of the upstream recurrence. -/
def links : MId → Fin 3 → Vtx × Vtx :=
  ![![(0,1), (2,3), (4,5)],
    ![(0,1), (2,4), (3,5)],
    ![(0,1), (2,5), (3,4)],
    ![(0,2), (1,3), (4,5)],
    ![(0,2), (1,4), (3,5)],
    ![(0,2), (1,5), (3,4)],
    ![(0,3), (1,2), (4,5)],
    ![(0,3), (1,4), (2,5)],
    ![(0,3), (1,5), (2,4)],
    ![(0,4), (1,2), (3,5)],
    ![(0,4), (1,3), (2,5)],
    ![(0,4), (1,5), (2,3)],
    ![(0,5), (1,2), (3,4)],
    ![(0,5), (1,3), (2,4)],
    ![(0,5), (1,4), (2,3)]]

/-- The other endpoint of the matching edge at a vertex. -/
def partner : MId → Vtx → Vtx :=
  ![![1, 0, 3, 2, 5, 4],
    ![1, 0, 4, 5, 2, 3],
    ![1, 0, 5, 4, 3, 2],
    ![2, 3, 0, 1, 5, 4],
    ![2, 4, 0, 5, 1, 3],
    ![2, 5, 0, 4, 3, 1],
    ![3, 2, 1, 0, 5, 4],
    ![3, 4, 5, 0, 1, 2],
    ![3, 5, 4, 0, 2, 1],
    ![4, 2, 1, 5, 0, 3],
    ![4, 3, 5, 1, 0, 2],
    ![4, 5, 3, 2, 0, 1],
    ![5, 2, 1, 4, 3, 0],
    ![5, 3, 4, 1, 2, 0],
    ![5, 4, 3, 2, 1, 0]]

theorem noLoop : ∀ m v, partner m v ≠ v := by decide

structure Record where
  recordMatching : MId
  color : Coloring

def mono (m : MId) (c : Fin 3) : Record := ⟨m, fun _ => c⟩

abbrev agrees (a b : Record) := ∀ v, partner a.recordMatching v = partner b.recordMatching v → a.color v = b.color v

abbrev disjoint (a b : MId) := ∀ v, partner a v ≠ partner b v

def active (W : WeightsN 6 3 ℂ) (p : Record) : Prop :=
  ∀ v, mqgs_orderedWeight W v (partner p.recordMatching v) (p.color v) (p.color (partner p.recordMatching v)) ≠ 0

private def value (W : WeightsN 6 3 ℂ) (p : Record) : ℂ :=
  ∏ i : Fin 3, let e := links p.recordMatching i
               mqgs_orderedWeight W e.1 e.2 (p.color e.1) (p.color e.2)

private theorem value_ne_iff (W : WeightsN 6 3 ℂ) (p : Record) : value W p ≠ 0 ↔ active W p := by
  have atVertex : ∀ m v, ∃ i : Fin 3, links m i = (v, partner m v) ∨ links m i = (partner m v, v) := by decide
  have atEdge : ∀ m i, partner m (links m i).1 = (links m i).2 := by decide
  rw [value, Finset.prod_ne_zero_iff]
  constructor
  · intro nz v
    obtain ⟨i, hi | hi⟩ := atVertex p.recordMatching v
    · simpa only [hi] using nz i (Finset.mem_univ i)
    · rw [mqgs_orderedWeight_swap]
      simpa only [hi] using nz i (Finset.mem_univ i)
  · intro ac i _
    simpa only [atEdge] using ac (links p.recordMatching i).1

private theorem total (W : WeightsN 6 3 ℂ) (c : Coloring) :
    ∑ m, value W ⟨m, c⟩ = pmSumN 6 3 W c := by
  rw [← Fin.sum_ofFn, ← sixEntriesEq]
  let E (i j : Fin 6) := mqgs_orderedWeight W i j (c i) (c j)
  have unpack (m : MId) : value W ⟨m,c⟩ =
      E (links m 0).1 (links m 0).2 * E (links m 1).1 (links m 1).2 * E (links m 2).1 (links m 2).2 := by
    simp [value, Fin.prod_univ_three, E, mul_assoc]
  simp_rw [unpack]
  change E 0 1 * E 2 3 * E 4 5 +
    (E 0 1 * E 2 4 * E 3 5 +
    (E 0 1 * E 2 5 * E 3 4 +
    (E 0 2 * E 1 3 * E 4 5 +
    (E 0 2 * E 1 4 * E 3 5 +
    (E 0 2 * E 1 5 * E 3 4 +
    (E 0 3 * E 1 2 * E 4 5 +
    (E 0 3 * E 1 4 * E 2 5 +
    (E 0 3 * E 1 5 * E 2 4 +
    (E 0 4 * E 1 2 * E 3 5 +
    (E 0 4 * E 1 3 * E 2 5 +
    (E 0 4 * E 1 5 * E 2 3 +
    (E 0 5 * E 1 2 * E 3 4 +
    (E 0 5 * E 1 3 * E 2 4 +
    (E 0 5 * E 1 4 * E 2 3 + 0)))))))))))))) = _
  have compare : ∀ i j : Fin 6, i < j → W (mkEdge i j (c i) (c j)) = E i j :=
    fun i j hij => (mqgs_orderedWeight_of_lt W _ _ _ _ hij).symm
  unfold sixEntries
  simp only [compare _ _ (by decide : (0 : Fin 6) < 1)]
  rw [compare 0 2 (by decide)]
  rw [compare 0 3 (by decide)]
  rw [compare 0 4 (by decide)]
  rw [compare 0 5 (by decide)]
  rw [compare 1 2 (by decide)]
  rw [compare 1 3 (by decide)]
  rw [compare 1 4 (by decide)]
  rw [compare 1 5 (by decide)]
  rw [compare 2 3 (by decide)]
  rw [compare 2 4 (by decide)]
  rw [compare 2 5 (by decide)]
  rw [compare 3 4 (by decide)]
  rw [compare 3 5 (by decide)]
  rw [compare 4 5 (by decide)]
  ring

theorem existsMono (W : WeightsN 6 3 ℂ) (hW : EqSystemN 6 3 W) (c : Fin 3) :
    ∃ m, active W (mono m c) := by
  by_contra! no
  have zero (m : MId) : value W (mono m c) = 0 := not_ne_iff.mp (fun hn => no m ((value_ne_iff _ _).mp hn))
  have hsum : (∑ m, value W (mono m c)) = 1 := by
    rw [show (∑ m, value W (mono m c)) = pmSumN 6 3 W (fun _ => c) from total W _, hW]
    simp [mqgs_allEqual_iff_forall_eq]
  simp [zero] at hsum

theorem agreeOfActive (W : WeightsN 6 3 ℂ) (hW : EqSystemN 6 3 W) {a b : Record}
    (ha : active W a) (hb : active W b) : agrees a b := by
  intro v he
  have h := hb v
  rw [← he] at h
  exact (uniqueEndpointColors W hW (noLoop _ _).symm (ha v) h).1

theorem disjointOfColors {W : WeightsN 6 3 ℂ} (hW : EqSystemN 6 3 W) {m n : MId} {a b : Fin 3}
    (ha : active W (mono m a)) (hb : active W (mono n b)) (hne : a ≠ b) : disjoint m n :=
  fun v h => hne (agreeOfActive W hW ha hb v h)

theorem alternative (W : WeightsN 6 3 ℂ) (hW : EqSystemN 6 3 W) (p : Record)
    (ha : active W p) (hm : ¬ ∀ v, p.color v = p.color 0) :
    ∃ m, m ≠ p.recordMatching ∧ active W ⟨m,p.color⟩ := by
  by_contra! hn
  have z (m : MId) (hm' : m ≠ p.recordMatching) : value W ⟨m,p.color⟩ = 0 :=
    not_ne_iff.mp (fun hv => hn m hm' ((value_ne_iff _ _).mp hv))
  have only := Finset.sum_eq_single_of_mem p.recordMatching (Finset.mem_univ p.recordMatching) (fun m _ h => z m h)
  have neq : ¬ allEqual p.color := fun he => hm (fun v => (mqgs_allEqual_iff_forall_eq _).mp he v 0)
  rw [total, hW, if_neg neq] at only
  exact ((value_ne_iff _ _).mpr ha) only.symm

theorem transfer {W : WeightsN 6 3 ℂ} (σ : Equiv.Perm Vtx) {m n : MId} {c : Fin 3}
    (ha : active W (mono m c)) (intertwine : ∀ v, σ (partner n v) = partner m (σ v)) :
    active (mqgs_relabelWeights W σ) (mono n c) := by
  intro v
  simpa only [mono, mqgs_orderedWeight_relabelWeights, intertwine] using ha (σ v)

end OpenProofs.Lib.MonochromaticQuantumGraph6x3.Matchings
