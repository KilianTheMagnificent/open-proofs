import FormalConjectures.Paper.DegreeSequencesTriangleFree

/-!
# `SimpleGraph.theorem1`

Upstream: `SimpleGraph.theorem1` (category research solved), `FormalConjectures/Paper/DegreeSequencesTriangleFree.lean` line 254.
Proof idea: Order the `p = Fintype.card α` vertices of `G` by nondecreasing degree using `Tuple.sort` to obtain `e : Fin p ≃ α` with `g k = (degreeSequence G).getD k 0 = G.degree (e ⟨k, _⟩)`. Connectedness and multiplicity `2` force `p ≥ 2`, `g k ≥ 1`, and `g k + 1 ≤ g (k + 2)`. Splitting `V` into the `a` lowest-degree vertices `A` and the `b = p - a` highest-degree vertices `B` gives `∑_{B} deg + 2e(A) = ∑_{A} deg + 2e(B)`, while Mantel's bound with equality characterization gives `2e(B) ≤ 2 * (b / 2) * ((b + 1) / 2)` with equality forcing `G[B]` to be a balanced complete bipartite graph `B₁ ⊔ B₂`. Taking `a = 2n, 2n, 2n+1, 2n+1` for `p = 4n, 4n+1, 4n+2, 4n+3` respectively rules out `p = 4n + 1` and forces equality throughout in the other three cases: `A` is independent, `G[B]` is complete bipartite (making `G` bipartite and bounding degrees in `A` by `(b + 1) / 2`, which forces `G.minDegree = g 0 = 1`), and every step inequality `g (k + 2) ≥ g k + 1` is tight, proving `HasCompactdegreeSequence G`.
-/

open BigOperators
open scoped Finset
open SimpleGraph

namespace OpenProofs.SimpleGraph

private lemma t1_le_max?_getD {l : List ℕ} {x : ℕ} (hx : x ∈ l) : x ≤ l.max?.getD 0 := by
  rw [List.getD_max?_eq_unbotD_maximum]
  cases hmax : l.maximum with
  | bot => exact absurd hx (by simp [List.maximum_eq_bot.mp hmax])
  | coe y =>
    simp only [WithBot.unbotD_coe]
    exact (List.maximum_eq_coe_iff.mp hmax).2 x hx

private lemma t1_card_degree_le_mult {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (d : ℕ) :
    (Finset.univ.filter fun v : α => G.degree v = d).card ≤ degreeSequenceMultiplicity G := by
  by_cases hne : (Finset.univ.filter fun v : α => G.degree v = d).Nonempty
  · obtain ⟨v₀, hv₀⟩ := hne
    have hv₀d : G.degree v₀ = d := (Finset.mem_filter.mp hv₀).2
    let ds := degreeSequence G
    have hcoeds : (↑ds : Multiset ℕ) = Finset.univ.val.map (fun v : α => G.degree v) := by
      simp [ds, degreeSequence]
    have hd_mem : d ∈ ds := by
      have hm : d ∈ Finset.univ.val.map (fun v : α => G.degree v) :=
        Multiset.mem_map.mpr ⟨v₀, Finset.mem_univ v₀, hv₀d⟩
      simpa [ds, degreeSequence] using hm
    have hcount_eq : ds.count d = (Finset.univ.filter fun v : α => G.degree v = d).card := by
      rw [← Multiset.coe_count, hcoeds, Multiset.count_map]
      have hfilt : Multiset.filter (fun v : α => d = G.degree v) Finset.univ.val =
          (Finset.univ.filter fun v : α => G.degree v = d).val := by
        rw [Finset.filter_val]
        exact Multiset.filter_congr fun _ _ => eq_comm
      rw [hfilt, Finset.card_val]
    rw [← hcount_eq]
    unfold degreeSequenceMultiplicity
    exact t1_le_max?_getD (List.mem_map.mpr ⟨d, hd_mem, rfl⟩)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le _

private lemma t1_eq_of_sum_le {ι : Type*} [DecidableEq ι] {s : Finset ι} {f g : ι → ℕ}
    (hle : ∀ i ∈ s, f i ≤ g i) (heq : ∑ i ∈ s, f i = ∑ i ∈ s, g i) :
    ∀ i ∈ s, f i = g i := by
  intro i hi
  have h1 : ∑ j ∈ s.erase i, f j ≤ ∑ j ∈ s.erase i, g j :=
    Finset.sum_le_sum fun j hj => hle j (Finset.mem_of_mem_erase hj)
  have hf := Finset.add_sum_erase s f hi
  have hg := Finset.add_sum_erase s g hi
  have hi_le := hle i hi
  omega

private lemma t1_sum_Ico_eq_range (g : ℕ → ℕ) (a m : ℕ) :
    ∑ i ∈ Finset.Ico a (a + m), g i = ∑ k ∈ Finset.range m, g (a + k) := by
  refine Finset.sum_nbij (fun i => i - a) ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_Ico] at hi
    exact Finset.mem_range.mpr (by omega)
  · intro i₁ hi₁ i₂ hi₂ h
    rw [Finset.mem_coe, Finset.mem_Ico] at hi₁ hi₂
    dsimp only at h
    omega
  · intro k hk
    rw [Finset.mem_coe, Finset.mem_range] at hk
    exact ⟨a + k, Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, by omega⟩), by dsimp only; omega⟩
  · intro i hi
    rw [Finset.mem_Ico] at hi
    congr 1
    omega

private lemma t1_step_mul {g : ℕ → ℕ} {p : ℕ}
    (hstep : ∀ k, k + 2 < p → g k + 1 ≤ g (k + 2)) :
    ∀ m k, k + 2 * m < p → g k + m ≤ g (k + 2 * m) := by
  intro m
  induction m with
  | zero =>
    intro k _
    simp
  | succ m ih =>
    intro k hk
    have h1 := ih k (by omega)
    have h2 := hstep (k + 2 * m) (by omega)
    have heq : k + 2 * (m + 1) = k + 2 * m + 2 := by omega
    rw [heq]
    omega

private lemma t1_step_mul_eq {g : ℕ → ℕ} {p : ℕ}
    (hstep : ∀ k, k + 2 < p → g k + 1 ≤ g (k + 2)) :
    ∀ m k, k + 2 * m < p → g (k + 2 * m) = g k + m →
      ∀ j < m, g (k + 2 * j + 2) = g (k + 2 * j) + 1 := by
  intro m
  induction m with
  | zero =>
    intro _ _ _ j hj
    omega
  | succ m ih =>
    intro k hk heq j hj
    have h1 : g k + m ≤ g (k + 2 * m) := t1_step_mul hstep m k (by omega)
    have h2 : g (k + 2 * m) + 1 ≤ g (k + 2 * m + 2) := hstep (k + 2 * m) (by omega)
    have hrw : k + 2 * (m + 1) = k + 2 * m + 2 := by omega
    rw [hrw] at heq
    have hm_eq : g (k + 2 * m) = g k + m := by omega
    have htop_eq : g (k + 2 * m + 2) = g (k + 2 * m) + 1 := by omega
    by_cases hjm : j < m
    · exact ih k (by omega) hm_eq j hjm
    · have hjeq : j = m := by omega
      subst hjeq
      exact htop_eq

private lemma t1_mul_sub_le (b Δ : ℕ) (h : Δ ≤ b) :
    (b - Δ) * Δ ≤ (b / 2) * ((b + 1) / 2) := by
  have hsq : 0 ≤ ((b : ℤ) - 2 * (Δ : ℤ)) ^ 2 := sq_nonneg _
  have h1 : 4 * (((b - Δ : ℕ) : ℤ) * (Δ : ℤ)) + ((b : ℤ) - 2 * (Δ : ℤ)) ^ 2 = (b : ℤ) ^ 2 := by
    rw [Nat.cast_sub h]
    ring
  have hpar : ∃ q, b = 2 * q ∨ b = 2 * q + 1 := ⟨b / 2, by omega⟩
  rcases hpar with ⟨q, rfl | rfl⟩
  · have hq1 : (2 * q) / 2 = q := by omega
    have hq2 : (2 * q + 1) / 2 = q := by omega
    rw [hq1, hq2]
    zify [h] at h1 ⊢
    nlinarith
  · have hq1 : (2 * q + 1) / 2 = q := by omega
    have hq2 : (2 * q + 1 + 1) / 2 = q + 1 := by omega
    rw [hq1, hq2]
    have hcases : 1 ≤ (2 * (q : ℤ) + 1 - 2 * (Δ : ℤ)) ∨
        (2 * (q : ℤ) + 1 - 2 * (Δ : ℤ)) ≤ -1 := by omega
    have hge1 : 1 ≤ (2 * (q : ℤ) + 1 - 2 * (Δ : ℤ)) ^ 2 := by
      rcases hcases with h' | h' <;> nlinarith
    zify [h] at h1 ⊢
    push_cast at h1
    nlinarith

private lemma t1_mul_sub_eq_bounds {b Δ : ℕ} (h : Δ ≤ b)
    (heq : (b - Δ) * Δ = (b / 2) * ((b + 1) / 2)) :
    Δ ≤ (b + 1) / 2 ∧ b - Δ ≤ (b + 1) / 2 := by
  have h1 : 4 * (((b - Δ : ℕ) : ℤ) * (Δ : ℤ)) + ((b : ℤ) - 2 * (Δ : ℤ)) ^ 2 = (b : ℤ) ^ 2 := by
    rw [Nat.cast_sub h]
    ring
  have hpar : ∃ q, b = 2 * q ∨ b = 2 * q + 1 := ⟨b / 2, by omega⟩
  rcases hpar with ⟨q, rfl | rfl⟩
  · have hq1 : (2 * q) / 2 = q := by omega
    have hq2 : (2 * q + 1) / 2 = q := by omega
    rw [hq1, hq2] at heq; rw [hq2]
    have hsq0 : ((2 * (q : ℤ) - 2 * (Δ : ℤ)) ^ 2) = 0 := by
      have heqZ : (((2 * q - Δ : ℕ) : ℤ) * (Δ : ℤ)) = (q : ℤ) * (q : ℤ) := by exact_mod_cast heq
      push_cast at h1
      linarith
    have hΔ : (2 * (q : ℤ) - 2 * (Δ : ℤ)) = 0 := sq_eq_zero_iff.mp hsq0
    omega
  · have hq1 : (2 * q + 1) / 2 = q := by omega
    have hq2 : (2 * q + 1 + 1) / 2 = q + 1 := by omega
    rw [hq1, hq2] at heq; rw [hq2]
    have hsq1 : (2 * (q : ℤ) + 1 - 2 * (Δ : ℤ)) ^ 2 = 1 := by
      have heqZ : (((2 * q + 1 - Δ : ℕ) : ℤ) * (Δ : ℤ)) = (q : ℤ) * ((q : ℤ) + 1) := by
        exact_mod_cast heq
      push_cast at h1
      linarith
    have hcases : (2 * (q : ℤ) + 1 - 2 * (Δ : ℤ)) = 1 ∨
        (2 * (q : ℤ) + 1 - 2 * (Δ : ℤ)) = -1 := by
      have hfac : ((2 * (q : ℤ) + 1 - 2 * (Δ : ℤ)) - 1) *
          ((2 * (q : ℤ) + 1 - 2 * (Δ : ℤ)) + 1) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with h' | h' <;> [left; right] <;> linarith
    omega

private def t1_crossSum {α : Type*} [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (S T : Finset α) : ℕ :=
  ∑ u ∈ S, ∑ w ∈ T, if G.Adj u w then 1 else 0

private lemma t1_crossSum_comm {α : Type*} [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (S T : Finset α) : t1_crossSum G S T = t1_crossSum G T S := by
  unfold t1_crossSum
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun u _ => ?_
  simp [G.adj_comm]

private lemma t1_crossSum_eq_sum_card_filter {α : Type*} [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (S T : Finset α) :
    t1_crossSum G S T = ∑ u ∈ S, (T.filter (G.Adj u)).card := by
  unfold t1_crossSum
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.card_filter]

private lemma t1_crossSum_eq_zero_iff {α : Type*} [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (S T : Finset α) :
    t1_crossSum G S T = 0 ↔ ∀ u ∈ S, ∀ w ∈ T, ¬ G.Adj u w := by
  unfold t1_crossSum
  simp [Finset.sum_eq_zero_iff]

private lemma t1_crossSum_union_left {α : Type*} [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] {S₁ S₂ : Finset α} (h : Disjoint S₁ S₂)
    (T : Finset α) :
    t1_crossSum G (S₁ ∪ S₂) T = t1_crossSum G S₁ T + t1_crossSum G S₂ T := by
  unfold t1_crossSum
  exact Finset.sum_union h

private lemma t1_crossSum_union_right {α : Type*} [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (S : Finset α) {T₁ T₂ : Finset α}
    (h : Disjoint T₁ T₂) :
    t1_crossSum G S (T₁ ∪ T₂) = t1_crossSum G S T₁ + t1_crossSum G S T₂ := by
  rw [t1_crossSum_comm, t1_crossSum_union_left G h S, t1_crossSum_comm, t1_crossSum_comm G T₂ S]

private lemma t1_crossSum_univ_right {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (S : Finset α) :
    t1_crossSum G S Finset.univ = ∑ u ∈ S, G.degree u := by
  rw [t1_crossSum_eq_sum_card_filter]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]

private lemma t1_partition_sum_eq {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] {A B : Finset α}
    (hAB : A ∪ B = Finset.univ) (hdisj : Disjoint A B) :
    (∑ u ∈ B, G.degree u) + t1_crossSum G A A =
      (∑ u ∈ A, G.degree u) + t1_crossSum G B B := by
  have hA : ∑ u ∈ A, G.degree u = t1_crossSum G A A + t1_crossSum G A B := by
    rw [← t1_crossSum_univ_right, ← hAB, t1_crossSum_union_right G A hdisj]
  have hB : ∑ u ∈ B, G.degree u = t1_crossSum G B A + t1_crossSum G B B := by
    rw [← t1_crossSum_univ_right, ← hAB, t1_crossSum_union_right G B hdisj]
  rw [hA, hB, t1_crossSum_comm G B A]
  omega

private lemma t1_mantel {α : Type*} [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (hcf : G.CliqueFree 3) (B : Finset α) :
    t1_crossSum G B B ≤ 2 * (B.card / 2) * ((B.card + 1) / 2) ∧
    (t1_crossSum G B B = 2 * (B.card / 2) * ((B.card + 1) / 2) →
      ∃ B₁ B₂ : Finset α,
        B₁ ∪ B₂ = B ∧ Disjoint B₁ B₂ ∧
        B₁.card ≤ (B.card + 1) / 2 ∧ B₂.card ≤ (B.card + 1) / 2 ∧
        (∀ x ∈ B₁, ∀ y ∈ B₁, ¬ G.Adj x y) ∧
        (∀ x ∈ B₂, ∀ y ∈ B₂, ¬ G.Adj x y) ∧
        (∀ x ∈ B₁, ∀ y ∈ B₂, G.Adj x y)) := by
  by_cases hBne : B.Nonempty
  · obtain ⟨v, hvB, hvmax⟩ := Finset.exists_max_image B (fun u => (B.filter (G.Adj u)).card) hBne
    let B₁ : Finset α := B.filter (G.Adj v)
    let B₂ : Finset α := B \ B₁
    have hB1_sub : B₁ ⊆ B := Finset.filter_subset _ _
    have hB12_disj : Disjoint B₁ B₂ := Finset.disjoint_sdiff
    have hB12_union : B₁ ∪ B₂ = B := by
      ext z
      simp only [B₂, Finset.mem_union, Finset.mem_sdiff]
      by_cases hz : z ∈ B₁
      · simp [hz, hB1_sub hz]
      · simp [hz]
    have hB12_card : B₁.card + B₂.card = B.card := by
      rw [← Finset.card_union_of_disjoint hB12_disj, hB12_union]
    have hB1_ind : ∀ x ∈ B₁, ∀ y ∈ B₁, ¬ G.Adj x y := fun x hx y hy hxy =>
      hcf {v, x, y} (SimpleGraph.is3Clique_triple_iff.mpr
        ⟨(Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hy).2, hxy⟩)
    have hB11 : t1_crossSum G B₁ B₁ = 0 :=
      (t1_crossSum_eq_zero_iff G B₁ B₁).mpr hB1_ind
    have hsplit : t1_crossSum G B B + t1_crossSum G B₂ B₂ =
        2 * ∑ u ∈ B₂, (B.filter (G.Adj u)).card := by
      have hBB : t1_crossSum G B B =
          t1_crossSum G B₁ B₁ + t1_crossSum G B₁ B₂ +
          t1_crossSum G B₂ B₁ + t1_crossSum G B₂ B₂ := by
        rw [← hB12_union, t1_crossSum_union_left G hB12_disj,
          t1_crossSum_union_right G B₁ hB12_disj, t1_crossSum_union_right G B₂ hB12_disj]
        omega
      have hB2B : ∑ u ∈ B₂, (B.filter (G.Adj u)).card =
          t1_crossSum G B₂ B₁ + t1_crossSum G B₂ B₂ := by
        rw [← t1_crossSum_eq_sum_card_filter, ← hB12_union, t1_crossSum_union_right G B₂ hB12_disj]
      rw [hBB, hB11, hB2B, t1_crossSum_comm G B₁ B₂]
      omega
    have hle_each : ∀ u ∈ B₂, (B.filter (G.Adj u)).card ≤ B₁.card := fun u hu =>
      hvmax u (Finset.mem_sdiff.mp hu).1
    have hsum_le : ∑ u ∈ B₂, (B.filter (G.Adj u)).card ≤ B₂.card * B₁.card := by
      calc ∑ u ∈ B₂, (B.filter (G.Adj u)).card
          ≤ ∑ _ ∈ B₂, B₁.card := Finset.sum_le_sum hle_each
        _ = B₂.card * B₁.card := by rw [Finset.sum_const, smul_eq_mul]
    have hprod_le : B₂.card * B₁.card ≤ (B.card / 2) * ((B.card + 1) / 2) := by
      have hB2_eq : B₂.card = B.card - B₁.card := by omega
      rw [hB2_eq]
      exact t1_mul_sub_le B.card B₁.card (by omega)
    have h2prod : 2 * (B.card / 2) * ((B.card + 1) / 2) =
        2 * ((B.card / 2) * ((B.card + 1) / 2)) := mul_assoc _ _ _
    constructor
    · rw [h2prod]; omega
    · intro heq
      rw [h2prod] at heq
      have hB22 : t1_crossSum G B₂ B₂ = 0 := by omega
      have hB2_ind : ∀ x ∈ B₂, ∀ y ∈ B₂, ¬ G.Adj x y :=
        (t1_crossSum_eq_zero_iff G B₂ B₂).mp hB22
      have hprod_eq : (B.card - B₁.card) * B₁.card = (B.card / 2) * ((B.card + 1) / 2) := by
        have hB2_eq : B₂.card = B.card - B₁.card := by omega
        rw [← hB2_eq]
        omega
      have hbounds := t1_mul_sub_eq_bounds (by omega : B₁.card ≤ B.card) hprod_eq
      have hsum_eq : ∑ u ∈ B₂, (B.filter (G.Adj u)).card = ∑ _ ∈ B₂, B₁.card := by
        rw [Finset.sum_const, smul_eq_mul]
        omega
      have heach_eq : ∀ u ∈ B₂, (B.filter (G.Adj u)).card = B₁.card :=
        t1_eq_of_sum_le hle_each hsum_eq
      have hcomplete : ∀ x ∈ B₁, ∀ y ∈ B₂, G.Adj x y := by
        intro x hx y hy
        have hsub : B.filter (G.Adj y) ⊆ B₁ := by
          intro z hz
          have hzB : z ∈ B := (Finset.mem_filter.mp hz).1
          have hyz : G.Adj y z := (Finset.mem_filter.mp hz).2
          rw [← hB12_union, Finset.mem_union] at hzB
          rcases hzB with hz1 | hz2
          · exact hz1
          · exact absurd hyz (hB2_ind y hy z hz2)
        have hfilt_eq : B.filter (G.Adj y) = B₁ :=
          Finset.eq_of_subset_of_card_le hsub (by rw [heach_eq y hy])
        have hx' : x ∈ B.filter (G.Adj y) := hfilt_eq.symm ▸ hx
        exact (Finset.mem_filter.mp hx').2.symm
      refine ⟨B₁, B₂, hB12_union, hB12_disj, hbounds.1, ?_, hB1_ind, hB2_ind, hcomplete⟩
      omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hBne]
    constructor
    · simp [t1_crossSum]
    · intro _
      exact ⟨∅, ∅, by simp, Finset.disjoint_empty_left _, by simp, by simp,
        by simp, by simp, by simp⟩

private lemma t1_bipartite_and_deg_bound {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (hcf : G.CliqueFree 3)
    {A B B₁ B₂ : Finset α}
    (hAB : A ∪ B = Finset.univ) (hAB_disj : Disjoint A B)
    (hB12 : B₁ ∪ B₂ = B) (hB12_disj : Disjoint B₁ B₂)
    (hA_ind : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y)
    (hB1_ind : ∀ x ∈ B₁, ∀ y ∈ B₁, ¬ G.Adj x y)
    (hB2_ind : ∀ x ∈ B₂, ∀ y ∈ B₂, ¬ G.Adj x y)
    (hcomplete : ∀ x ∈ B₁, ∀ y ∈ B₂, G.Adj x y) :
    G.IsBipartite ∧ ∀ u ∈ A, G.degree u ≤ max B₁.card B₂.card := by
  have hB1_sub : B₁ ⊆ B := by rw [← hB12]; exact Finset.subset_union_left
  have hB2_sub : B₂ ⊆ B := by rw [← hB12]; exact Finset.subset_union_right
  have hA_disj_B1 : Disjoint A B₁ := hAB_disj.mono_right hB1_sub
  have hA_disj_B2 : Disjoint A B₂ := hAB_disj.mono_right hB2_sub
  have hnot_both : ∀ u ∈ A, ¬ ((∃ x ∈ B₁, G.Adj u x) ∧ (∃ y ∈ B₂, G.Adj u y)) := by
    rintro u _ ⟨⟨x, hx, hux⟩, ⟨y, hy, huy⟩⟩
    exact hcf {u, x, y} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hux, huy, hcomplete x hx y hy⟩)
  have hpart : ∀ z : α, z ∈ A ∨ z ∈ B₁ ∨ z ∈ B₂ := by
    intro z
    have hz : z ∈ A ∪ B := by rw [hAB]; exact Finset.mem_univ z
    rcases Finset.mem_union.mp hz with hzA | hzB
    · exact Or.inl hzA
    · rw [← hB12] at hzB
      exact Or.inr (Finset.mem_union.mp hzB)
  constructor
  · refine ⟨SimpleGraph.Coloring.mk
      (fun u =>
        if u ∈ B₁ then (0 : Fin 2)
        else if u ∈ B₂ then 1
        else if ∃ x ∈ B₁, G.Adj u x then 1
        else 0) ?_⟩
    intro u w huw
    rcases hpart u with huA | hu1 | hu2 <;> rcases hpart w with hwA | hw1 | hw2
    · exact absurd huw (hA_ind u huA w hwA)
    · have hu1' : u ∉ B₁ := Finset.disjoint_left.mp hA_disj_B1 huA
      have hu2' : u ∉ B₂ := Finset.disjoint_left.mp hA_disj_B2 huA
      have hex : ∃ x ∈ B₁, G.Adj u x := ⟨w, hw1, huw⟩
      simp [hu1', hu2', hex, hw1]
    · have hu1' : u ∉ B₁ := Finset.disjoint_left.mp hA_disj_B1 huA
      have hu2' : u ∉ B₂ := Finset.disjoint_left.mp hA_disj_B2 huA
      have hnex : ¬ ∃ x ∈ B₁, G.Adj u x := fun hx => hnot_both u huA ⟨hx, ⟨w, hw2, huw⟩⟩
      have hw1' : w ∉ B₁ := Finset.disjoint_right.mp hB12_disj hw2
      simp [hu1', hu2', hnex, hw1', hw2]
    · have hw1' : w ∉ B₁ := Finset.disjoint_left.mp hA_disj_B1 hwA
      have hw2' : w ∉ B₂ := Finset.disjoint_left.mp hA_disj_B2 hwA
      have hex : ∃ x ∈ B₁, G.Adj w x := ⟨u, hu1, huw.symm⟩
      simp [hu1, hw1', hw2', hex]
    · exact absurd huw (hB1_ind u hu1 w hw1)
    · have hw1' : w ∉ B₁ := Finset.disjoint_right.mp hB12_disj hw2
      simp [hu1, hw1', hw2]
    · have hw1' : w ∉ B₁ := Finset.disjoint_left.mp hA_disj_B1 hwA
      have hw2' : w ∉ B₂ := Finset.disjoint_left.mp hA_disj_B2 hwA
      have hnex : ¬ ∃ x ∈ B₁, G.Adj w x := fun hx => hnot_both w hwA ⟨hx, ⟨u, hu2, huw.symm⟩⟩
      have hu1' : u ∉ B₁ := Finset.disjoint_right.mp hB12_disj hu2
      simp [hu1', hu2, hw1', hw2', hnex]
    · have hu1' : u ∉ B₁ := Finset.disjoint_right.mp hB12_disj hu2
      simp [hu1', hu2, hw1]
    · exact absurd huw (hB2_ind u hu2 w hw2)
  · intro u huA
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    by_cases hex1 : ∃ x ∈ B₁, G.Adj u x
    · have hsub : G.neighborFinset u ⊆ B₁ := by
        intro w hw
        have huw : G.Adj u w := (G.mem_neighborFinset u w).mp hw
        rcases hpart w with hwA | hw1 | hw2
        · exact absurd huw (hA_ind u huA w hwA)
        · exact hw1
        · exact absurd ⟨hex1, ⟨w, hw2, huw⟩⟩ (hnot_both u huA)
      exact (Finset.card_le_card hsub).trans (le_max_left _ _)
    · have hsub : G.neighborFinset u ⊆ B₂ := by
        intro w hw
        have huw : G.Adj u w := (G.mem_neighborFinset u w).mp hw
        rcases hpart w with hwA | hw1 | hw2
        · exact absurd huw (hA_ind u huA w hwA)
        · exact absurd ⟨w, hw1, huw⟩ hex1
        · exact hw2
      exact (Finset.card_le_card hsub).trans (le_max_right _ _)

private lemma t1_sorted_equiv {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] :
    ∃ e : Fin (Fintype.card α) ≃ α,
      Monotone (fun i => G.degree (e i)) ∧
      ∀ k (hk : k < Fintype.card α), (degreeSequence G).getD k 0 = G.degree (e ⟨k, hk⟩) := by
  let p := Fintype.card α
  let e₀ : Fin p ≃ α := (Fintype.equivFin α).symm
  let f : Fin p → ℕ := fun i => G.degree (e₀ i)
  let e : Fin p ≃ α := (Tuple.sort f).trans e₀
  have hmono : Monotone (fun i : Fin p => G.degree (e i)) := Tuple.monotone_sort f
  let L : List ℕ := List.ofFn (fun i : Fin p => G.degree (e i))
  have hL_pw : L.Pairwise (· ≤ ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [L, List.getElem_ofFn]
    exact hmono (show (⟨i, by simpa [L] using hi⟩ : Fin p) ≤ ⟨j, by simpa [L] using hj⟩ from
      le_of_lt hij)
  have hds_pw : (degreeSequence G).Pairwise (· ≤ ·) := Multiset.pairwise_sort _ _
  have huniv_fin : (Finset.univ : Finset (Fin p)).val = ↑(List.finRange p) := by
    have h : (Finset.univ : Finset (Fin p)) = ⟨↑(List.finRange p), List.nodup_finRange p⟩ := by
      ext x
      simp only [Finset.mem_univ, true_iff]
      exact List.mem_finRange x
    exact congrArg Finset.val h
  have hmap_equiv : (Finset.univ : Finset (Fin p)).val.map (fun i => G.degree (e i)) =
      (Finset.univ : Finset α).val.map (fun v => G.degree v) := by
    have h1 : (Finset.univ : Finset (Fin p)).map e.toEmbedding = Finset.univ := by
      ext x
      simp only [Finset.mem_map, Finset.mem_univ, true_and, iff_true, Equiv.coe_toEmbedding]
      exact ⟨e.symm x, e.apply_symm_apply x⟩
    have h2 : (Finset.univ : Finset (Fin p)).val.map e = (Finset.univ : Finset α).val := by
      simpa [Finset.map_val] using congrArg Finset.val h1
    rw [← h2, Multiset.map_map]
    rfl
  have hperm : L.Perm (degreeSequence G) := by
    rw [← Multiset.coe_eq_coe]
    have hL_coe : (↑L : Multiset ℕ) = (Finset.univ : Finset (Fin p)).val.map (fun i => G.degree (e i)) := by
      rw [huniv_fin, Multiset.map_coe]
      exact congrArg Multiset.ofList (List.ofFn_eq_map)
    rw [hL_coe, hmap_equiv]
    exact (Multiset.sort_eq (Finset.univ.val.map fun v : α => G.degree v) (· ≤ ·)).symm
  have hL_eq : L = degreeSequence G := hperm.eq_of_pairwise' hL_pw hds_pw
  refine ⟨e, hmono, fun k hk => ?_⟩
  rw [← hL_eq, List.getD_eq_getElem _ _ (by simpa [L] using hk)]
  simp [L]

private lemma t1_partition_of_equiv {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj]
    (e : Fin (Fintype.card α) ≃ α)
    (hgetD : ∀ k (hk : k < Fintype.card α), (degreeSequence G).getD k 0 = G.degree (e ⟨k, hk⟩))
    (a : ℕ) (ha : a ≤ Fintype.card α) :
    ∃ A B : Finset α,
      A ∪ B = Finset.univ ∧ Disjoint A B ∧
      A.card = a ∧ B.card = Fintype.card α - a ∧
      (∑ v ∈ A, G.degree v = ∑ k ∈ Finset.range a, (degreeSequence G).getD k 0) ∧
      (∑ v ∈ B, G.degree v = ∑ k ∈ Finset.Ico a (Fintype.card α), (degreeSequence G).getD k 0) ∧
      (∀ k (hk : k < a), e ⟨k, by omega⟩ ∈ A) := by
  let p := Fintype.card α
  let IA : Finset (Fin p) := Finset.univ.filter fun i : Fin p => i.1 < a
  let IB : Finset (Fin p) := Finset.univ.filter fun i : Fin p => a ≤ i.1
  let A : Finset α := IA.map e.toEmbedding
  let B : Finset α := IB.map e.toEmbedding
  have hAB_union : A ∪ B = Finset.univ := by
    ext v
    simp only [A, B, IA, IB, Finset.mem_union, Finset.mem_map, Finset.mem_filter,
      Finset.mem_univ, true_and, iff_true, Equiv.coe_toEmbedding]
    by_cases h : (e.symm v).1 < a
    · exact Or.inl ⟨e.symm v, h, e.apply_symm_apply v⟩
    · exact Or.inr ⟨e.symm v, by omega, e.apply_symm_apply v⟩
  have hAB_disj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro v hvA hvB
    rcases Finset.mem_map.mp hvA with ⟨i, hi, rfl⟩
    rcases Finset.mem_map.mp hvB with ⟨j, hj, hij⟩
    have h1 := (Finset.mem_filter.mp hi).2
    have h2 := (Finset.mem_filter.mp hj).2
    have heq : i = j := e.injective hij.symm
    subst heq
    omega
  have hIA_card : IA.card = a := by
    have hsum : ∑ _ ∈ IA, (1 : ℕ) = ∑ _ ∈ Finset.range a, (1 : ℕ) := by
      refine Finset.sum_nbij (fun i : Fin p => i.1) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro i hi
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
      · intro i₁ _ i₂ _ h
        exact Fin.ext h
      · intro k hk
        rw [Finset.mem_coe, Finset.mem_range] at hk
        exact ⟨⟨k, by omega⟩,
          Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩), rfl⟩
    simpa using hsum
  have hIB_card : IB.card = p - a := by
    have hsum : ∑ _ ∈ IB, (1 : ℕ) = ∑ _ ∈ Finset.Ico a p, (1 : ℕ) := by
      refine Finset.sum_nbij (fun i : Fin p => i.1) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro i hi
        exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hi).2, i.2⟩
      · intro i₁ _ i₂ _ h
        exact Fin.ext h
      · intro k hk
        rw [Finset.mem_coe, Finset.mem_Ico] at hk
        exact ⟨⟨k, hk.2⟩,
          Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk.1⟩), rfl⟩
    simpa [Nat.card_Ico] using hsum
  have hA_card : A.card = a := by
    dsimp only [A]
    rw [Finset.card_map, hIA_card]
  have hB_card : B.card = p - a := by
    dsimp only [B]
    rw [Finset.card_map, hIB_card]
  have hsumA : ∑ v ∈ A, G.degree v = ∑ k ∈ Finset.range a, (degreeSequence G).getD k 0 := by
    dsimp only [A]
    rw [Finset.sum_map]
    refine Finset.sum_nbij (fun i : Fin p => i.1) ?_ ?_ ?_ ?_
    · intro i hi
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    · intro i₁ _ i₂ _ h
      exact Fin.ext h
    · intro k hk
      rw [Finset.mem_coe, Finset.mem_range] at hk
      exact ⟨⟨k, by omega⟩,
        Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩), rfl⟩
    · intro i _
      exact (hgetD i.1 i.2).symm
  have hsumB : ∑ v ∈ B, G.degree v = ∑ k ∈ Finset.Ico a p, (degreeSequence G).getD k 0 := by
    dsimp only [B]
    rw [Finset.sum_map]
    refine Finset.sum_nbij (fun i : Fin p => i.1) ?_ ?_ ?_ ?_
    · intro i hi
      exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hi).2, i.2⟩
    · intro i₁ _ i₂ _ h
      exact Fin.ext h
    · intro k hk
      rw [Finset.mem_coe, Finset.mem_Ico] at hk
      exact ⟨⟨k, hk.2⟩,
        Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk.1⟩), rfl⟩
    · intro i _
      exact (hgetD i.1 i.2).symm
  have hmemA : ∀ k (hk : k < a), e ⟨k, by omega⟩ ∈ A := by
    intro k hk
    exact Finset.mem_map.mpr ⟨⟨k, by omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩, rfl⟩
  exact ⟨A, B, hAB_union, hAB_disj, hA_card, hB_card, hsumA, hsumB, hmemA⟩

variable {α : Type*} [Fintype α] [DecidableEq α]
variable (d : ℕ → ℕ) (n k r : ℕ)
variable {α : Type*} [Fintype α] [DecidableEq α]

theorem theorem1 (G : SimpleGraph α) (h_conn: G.Connected) [DecidableRel G.Adj]
    (h₁ : G.CliqueFree 3) (h₂ : degreeSequenceMultiplicity G = 2) :
    G.IsBipartite ∧ G.minDegree = 1 ∧ HasCompactdegreeSequence G := by
  haveI : Nonempty α := h_conn.nonempty
  set p : ℕ := Fintype.card α
  have hp_pos : 1 ≤ p := Fintype.card_pos
  have hp_ge2 : 2 ≤ p := by
    by_contra hlt
    have hp1 : p = 1 := by omega
    have hsub : Subsingleton α := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    obtain ⟨v₀⟩ := ‹Nonempty α›
    have huniv1 : (Finset.univ : Finset α) = {v₀} := by
      ext v
      simp [Subsingleton.elim v v₀]
    have hds1 : degreeSequence G = [G.degree v₀] := by
      unfold degreeSequence
      rw [huniv1]
      simp
    have hmult1 : degreeSequenceMultiplicity G = 1 := by
      unfold degreeSequenceMultiplicity
      rw [hds1]
      simp
    omega
  haveI : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hdeg_pos : ∀ v : α, 1 ≤ G.degree v := by
    intro v
    obtain ⟨w, hw⟩ := exists_ne v
    obtain ⟨walk⟩ := h_conn v w
    cases walk with
    | nil => exact absurd rfl hw
    | cons hadj _ => exact hadj.degree_pos_left
  obtain ⟨e, he_mono, hgetD⟩ := t1_sorted_equiv G
  let g : ℕ → ℕ := fun k => (degreeSequence G).getD k 0
  have hg_mono : ∀ i j, i ≤ j → j < p → g i ≤ g j := by
    intro i j hij hjp
    change (degreeSequence G).getD i 0 ≤ (degreeSequence G).getD j 0
    rw [hgetD i (by omega), hgetD j hjp]
    exact he_mono (show (⟨i, by omega⟩ : Fin p) ≤ ⟨j, hjp⟩ from hij)
  have hg_pos : ∀ k, k < p → 1 ≤ g k := by
    intro k hk
    change 1 ≤ (degreeSequence G).getD k 0
    rw [hgetD k hk]
    exact hdeg_pos _
  have hg_step : ∀ k, k + 2 < p → g k + 1 ≤ g (k + 2) := by
    intro k hk
    have h01 : g k ≤ g (k + 1) := hg_mono k (k + 1) (by omega) (by omega)
    have h12 : g (k + 1) ≤ g (k + 2) := hg_mono (k + 1) (k + 2) (by omega) hk
    by_contra hlt
    have heq02 : g (k + 2) = g k := by omega
    have heq01 : g (k + 1) = g k := by omega
    let v0 := e ⟨k, by omega⟩
    let v1 := e ⟨k + 1, by omega⟩
    let v2 := e ⟨k + 2, hk⟩
    have hv0 : G.degree v0 = g k := (hgetD k (by omega)).symm
    have hv1 : G.degree v1 = g k := (hgetD (k + 1) (by omega)).symm.trans heq01
    have hv2 : G.degree v2 = g k := (hgetD (k + 2) hk).symm.trans heq02
    have hne01 : v0 ≠ v1 := fun h => by have := e.injective h; simp at this
    have hne02 : v0 ≠ v2 := fun h => by have := e.injective h; simp at this
    have hne12 : v1 ≠ v2 := fun h => by have := e.injective h; simp at this
    have hsub : ({v0, v1, v2} : Finset α) ⊆ Finset.univ.filter (fun v : α => G.degree v = g k) := by
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;> simp [hv0, hv1, hv2]
    have hcard3 : ({v0, v1, v2} : Finset α).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hne01, hne02]), Finset.card_pair hne12]
    have hle := (hcard3 ▸ Finset.card_le_card hsub).trans (t1_card_degree_le_mult G (g k))
    omega
  have hminDeg : G.minDegree = g 0 := by
    apply le_antisymm
    · have h0 : G.degree (e ⟨0, by omega⟩) = g 0 := (hgetD 0 (by omega)).symm
      rw [← h0]
      exact G.minDegree_le_degree _
    · apply G.le_minDegree_of_forall_le_degree
      intro v
      have hv : G.degree v = g (e.symm v).1 := by
        have h := hgetD (e.symm v).1 (e.symm v).2
        rw [Fin.eta, e.apply_symm_apply] at h
        exact h.symm
      rw [hv]
      exact hg_mono 0 (e.symm v).1 (Nat.zero_le _) (e.symm v).2
  have hmod : ∃ n, p = 4 * n ∨ p = 4 * n + 1 ∨ p = 4 * n + 2 ∨ p = 4 * n + 3 :=
    ⟨p / 4, by omega⟩
  rcases hmod with ⟨n, hp_eq | hp_eq | hp_eq | hp_eq⟩
  · -- Case p = 4 * n (with n ≥ 1)
    have hn_pos : 1 ≤ n := by omega
    obtain ⟨A, B, hAB, hAB_disj, hA_card, hB_card, hsumA, hsumB, hmemA⟩ :=
      t1_partition_of_equiv G e hgetD (2 * n) (by omega)
    have hpart_eq := t1_partition_sum_eq G hAB hAB_disj
    rw [hsumA, hsumB] at hpart_eq
    have ⟨hmantel_le, hmantel_eq⟩ := t1_mantel G h₁ B
    have hB_card_eq : B.card = 2 * n :=
      hB_card.trans (by change p - 2 * n = 2 * n; rw [hp_eq]; exact Nat.sub_eq_of_eq_add (by ring))
    have hB_mantel : 2 * (B.card / 2) * ((B.card + 1) / 2) = 2 * n * n := by
      rw [hB_card_eq]
      have h1 : (2 * n) / 2 = n := by omega
      have h2 : (2 * n + 1) / 2 = n := by omega
      rw [h1, h2]
    have hsumB_rw : ∑ k ∈ Finset.Ico (2 * n) p, g k = ∑ k ∈ Finset.range (2 * n), g (2 * n + k) := by
      have hp' : p = 2 * n + 2 * n := by omega
      rw [hp']
      exact t1_sum_Ico_eq_range g (2 * n) (2 * n)
    have hpt : ∀ k ∈ Finset.range (2 * n), g k + n ≤ g (2 * n + k) := by
      intro k hk
      rw [Finset.mem_range] at hk
      have h := t1_step_mul hg_step n k (by omega)
      rwa [show k + 2 * n = 2 * n + k by omega] at h
    have hlow : (∑ k ∈ Finset.range (2 * n), g k) + 2 * n * n ≤
        ∑ k ∈ Finset.range (2 * n), g (2 * n + k) := by
      have h1 : ∑ k ∈ Finset.range (2 * n), (g k + n) ≤
          ∑ k ∈ Finset.range (2 * n), g (2 * n + k) := Finset.sum_le_sum hpt
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul] at h1
      exact h1
    change (∑ k ∈ Finset.Ico (2 * n) p, g k) + t1_crossSum G A A =
      (∑ k ∈ Finset.range (2 * n), g k) + t1_crossSum G B B at hpart_eq
    rw [hsumB_rw] at hpart_eq
    have hAA0 : t1_crossSum G A A = 0 := by omega
    have hBB_eq : t1_crossSum G B B = 2 * (B.card / 2) * ((B.card + 1) / 2) := by omega
    have hA_ind : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y := (t1_crossSum_eq_zero_iff G A A).mp hAA0
    obtain ⟨B₁, B₂, hB12, hB12_disj, hB1_le, hB2_le, hB1_ind, hB2_ind, hcomplete⟩ :=
      hmantel_eq hBB_eq
    obtain ⟨hbip, hA_deg⟩ :=
      t1_bipartite_and_deg_bound G h₁ hAB hAB_disj hB12 hB12_disj hA_ind hB1_ind hB2_ind hcomplete
    have hmin1 : G.minDegree = 1 := by
      have hmem : e ⟨2 * n - 1, by omega⟩ ∈ A := hmemA (2 * n - 1) (by omega)
      have hdeg_le : g (2 * n - 1) ≤ n := by
        have h1 : G.degree (e ⟨2 * n - 1, by omega⟩) ≤ max B₁.card B₂.card := hA_deg _ hmem
        have h2 : max B₁.card B₂.card ≤ n := by
          rw [max_le_iff]
          omega
        have h3 : g (2 * n - 1) = G.degree (e ⟨2 * n - 1, by omega⟩) := hgetD (2 * n - 1) (by omega)
        omega
      have hstep1 : g 1 + (n - 1) ≤ g (2 * n - 1) := by
        have h := t1_step_mul hg_step (n - 1) 1 (by omega)
        rwa [show 1 + 2 * (n - 1) = 2 * n - 1 by omega] at h
      have h01 : g 0 ≤ g 1 := hg_mono 0 1 (by omega) (by omega)
      have h0_pos : 1 ≤ g 0 := hg_pos 0 (by omega)
      rw [hminDeg]
      omega
    have hcompact : HasCompactdegreeSequence G := by
      have hsum_eq : ∑ k ∈ Finset.range (2 * n), (g k + n) =
          ∑ k ∈ Finset.range (2 * n), g (2 * n + k) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
        omega
      have heach : ∀ k ∈ Finset.range (2 * n), g k + n = g (2 * n + k) :=
        t1_eq_of_sum_le hpt hsum_eq
      intro t ht
      change g (t + 2) = g t + 1
      have ht_lt : t + 2 < 4 * n := by simpa [p, hp_eq] using ht
      by_cases hlt2n : t < 2 * n
      · have h := heach t (Finset.mem_range.mpr hlt2n)
        have hstep_eq := t1_step_mul_eq hg_step n t (by omega)
          (by rw [show t + 2 * n = 2 * n + t by omega]; exact h.symm) 0 (by omega)
        simpa using hstep_eq
      · let k := t - 2 * (n - 1)
        have hk_lt : k < 2 * n := by omega
        have h := heach k (Finset.mem_range.mpr hk_lt)
        have hstep_eq := t1_step_mul_eq hg_step n k (by omega)
          (by rw [show k + 2 * n = 2 * n + k by omega]; exact h.symm) (n - 1) (by omega)
        have hkt : k + 2 * (n - 1) = t := by omega
        rwa [hkt] at hstep_eq
    exact ⟨hbip, hmin1, hcompact⟩
  · -- Case p = 4 * n + 1 (impossible!)
    obtain ⟨A, B, hAB, hAB_disj, hA_card, hB_card, hsumA, hsumB, _⟩ :=
      t1_partition_of_equiv G e hgetD (2 * n) (by omega)
    have hpart_eq := t1_partition_sum_eq G hAB hAB_disj
    rw [hsumA, hsumB] at hpart_eq
    have ⟨hmantel_le, _⟩ := t1_mantel G h₁ B
    have hB_card_eq : B.card = 2 * n + 1 :=
      hB_card.trans (by change p - 2 * n = 2 * n + 1; rw [hp_eq]; exact Nat.sub_eq_of_eq_add (by ring))
    have hB_mantel : 2 * (B.card / 2) * ((B.card + 1) / 2) = 2 * n * n + 2 * n := by
      rw [hB_card_eq]
      have h1 : (2 * n + 1) / 2 = n := by omega
      have h2 : (2 * n + 1 + 1) / 2 = n + 1 := by omega
      rw [h1, h2]
      ring
    have hsplit : ∑ i ∈ Finset.Ico (2 * n) p, g i =
        (∑ i ∈ Finset.Ico (2 * n) (4 * n), g i) + g (4 * n) := by
      have hset : Finset.Ico (2 * n) p = insert (4 * n) (Finset.Ico (2 * n) (4 * n)) := by
        ext x
        simp only [Finset.mem_Ico, Finset.mem_insert]
        omega
      rw [hset, Finset.sum_insert (by simp), add_comm]
    have hsum_mid : ∑ i ∈ Finset.Ico (2 * n) (4 * n), g i =
        ∑ k ∈ Finset.range (2 * n), g (2 * n + k) := by
      rw [show 4 * n = 2 * n + 2 * n by omega]
      exact t1_sum_Ico_eq_range g (2 * n) (2 * n)
    have hpt : ∀ k ∈ Finset.range (2 * n), g k + n ≤ g (2 * n + k) := by
      intro k hk
      rw [Finset.mem_range] at hk
      have h := t1_step_mul hg_step n k (by omega)
      rwa [show k + 2 * n = 2 * n + k by omega] at h
    have hlow : (∑ k ∈ Finset.range (2 * n), g k) + 2 * n * n ≤
        ∑ k ∈ Finset.range (2 * n), g (2 * n + k) := by
      have h1 : ∑ k ∈ Finset.range (2 * n), (g k + n) ≤
          ∑ k ∈ Finset.range (2 * n), g (2 * n + k) := Finset.sum_le_sum hpt
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul] at h1
      exact h1
    have hlast : 2 * n + 1 ≤ g (4 * n) := by
      have h1 := t1_step_mul hg_step (2 * n) 0 (by omega)
      have h0 := hg_pos 0 (by omega)
      rw [show 0 + 2 * (2 * n) = 4 * n by omega] at h1
      omega
    change (∑ i ∈ Finset.Ico (2 * n) p, g i) + t1_crossSum G A A =
      (∑ k ∈ Finset.range (2 * n), g k) + t1_crossSum G B B at hpart_eq
    rw [hsplit, hsum_mid] at hpart_eq
    omega
  · -- Case p = 4 * n + 2
    obtain ⟨A, B, hAB, hAB_disj, hA_card, hB_card, hsumA, hsumB, hmemA⟩ :=
      t1_partition_of_equiv G e hgetD (2 * n + 1) (by omega)
    have hpart_eq := t1_partition_sum_eq G hAB hAB_disj
    rw [hsumA, hsumB] at hpart_eq
    have ⟨hmantel_le, hmantel_eq⟩ := t1_mantel G h₁ B
    have hB_card_eq : B.card = 2 * n + 1 :=
      hB_card.trans (by change p - (2 * n + 1) = 2 * n + 1; rw [hp_eq]; exact Nat.sub_eq_of_eq_add (by ring))
    have hB_mantel : 2 * (B.card / 2) * ((B.card + 1) / 2) = 2 * n * (n + 1) := by
      rw [hB_card_eq]
      have h1 : (2 * n + 1) / 2 = n := by omega
      have h2 : (2 * n + 1 + 1) / 2 = n + 1 := by omega
      rw [h1, h2]
    have hsplitA : ∑ k ∈ Finset.range (2 * n + 1), g k =
        (∑ k ∈ Finset.range (2 * n), g k) + g (2 * n) := Finset.sum_range_succ g (2 * n)
    have hsplitB : ∑ i ∈ Finset.Ico (2 * n + 1) p, g i =
        g (2 * n + 1) + ∑ i ∈ Finset.Ico (2 * n + 2) p, g i := by
      have hset : Finset.Ico (2 * n + 1) p =
          insert (2 * n + 1) (Finset.Ico (2 * n + 2) p) := by
        ext x
        simp only [Finset.mem_Ico, Finset.mem_insert]
        omega
      rw [hset, Finset.sum_insert (by simp)]
    have hsumB_rw : ∑ i ∈ Finset.Ico (2 * n + 2) p, g i =
        ∑ k ∈ Finset.range (2 * n), g ((2 * n + 2) + k) := by
      have hp' : p = (2 * n + 2) + 2 * n := by omega
      rw [hp']
      exact t1_sum_Ico_eq_range g (2 * n + 2) (2 * n)
    have hpt : ∀ k ∈ Finset.range (2 * n), g k + (n + 1) ≤ g ((2 * n + 2) + k) := by
      intro k hk
      rw [Finset.mem_range] at hk
      have h := t1_step_mul hg_step (n + 1) k (by omega)
      rwa [show k + 2 * (n + 1) = (2 * n + 2) + k by omega] at h
    have hlow : (∑ k ∈ Finset.range (2 * n), g k) + 2 * n * (n + 1) ≤
        ∑ k ∈ Finset.range (2 * n), g ((2 * n + 2) + k) := by
      have h1 : ∑ k ∈ Finset.range (2 * n), (g k + (n + 1)) ≤
          ∑ k ∈ Finset.range (2 * n), g ((2 * n + 2) + k) := Finset.sum_le_sum hpt
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul] at h1
      exact h1
    have hmid : g (2 * n) ≤ g (2 * n + 1) := hg_mono (2 * n) (2 * n + 1) (by omega) (by omega)
    change (∑ i ∈ Finset.Ico (2 * n + 1) p, g i) + t1_crossSum G A A =
      (∑ k ∈ Finset.range (2 * n + 1), g k) + t1_crossSum G B B at hpart_eq
    rw [hsplitA, hsplitB, hsumB_rw] at hpart_eq
    have hAA0 : t1_crossSum G A A = 0 := by omega
    have hBB_eq : t1_crossSum G B B = 2 * (B.card / 2) * ((B.card + 1) / 2) := by omega
    have hA_ind : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y := (t1_crossSum_eq_zero_iff G A A).mp hAA0
    obtain ⟨B₁, B₂, hB12, hB12_disj, hB1_le, hB2_le, hB1_ind, hB2_ind, hcomplete⟩ :=
      hmantel_eq hBB_eq
    obtain ⟨hbip, hA_deg⟩ :=
      t1_bipartite_and_deg_bound G h₁ hAB hAB_disj hB12 hB12_disj hA_ind hB1_ind hB2_ind hcomplete
    have hmin1 : G.minDegree = 1 := by
      have hmem : e ⟨2 * n, by omega⟩ ∈ A := hmemA (2 * n) (by omega)
      have hdeg_le : g (2 * n) ≤ n + 1 := by
        have h1 : G.degree (e ⟨2 * n, by omega⟩) ≤ max B₁.card B₂.card := hA_deg _ hmem
        have h2 : max B₁.card B₂.card ≤ n + 1 := by
          rw [max_le_iff]
          omega
        have h3 : g (2 * n) = G.degree (e ⟨2 * n, by omega⟩) := hgetD (2 * n) (by omega)
        omega
      have hstep0 : g 0 + n ≤ g (2 * n) := by
        have h := t1_step_mul hg_step n 0 (by omega)
        rwa [show 0 + 2 * n = 2 * n by omega] at h
      have h0_pos : 1 ≤ g 0 := hg_pos 0 (by omega)
      rw [hminDeg]
      omega
    have hcompact : HasCompactdegreeSequence G := by
      have hsum_eq : ∑ k ∈ Finset.range (2 * n), (g k + (n + 1)) =
          ∑ k ∈ Finset.range (2 * n), g ((2 * n + 2) + k) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
        omega
      have heach : ∀ k ∈ Finset.range (2 * n), g k + (n + 1) = g ((2 * n + 2) + k) :=
        t1_eq_of_sum_le hpt hsum_eq
      intro t ht
      change g (t + 2) = g t + 1
      have ht_lt : t + 2 < 4 * n + 2 := by simpa [p, hp_eq] using ht
      by_cases hlt2n : t < 2 * n
      · have h := heach t (Finset.mem_range.mpr hlt2n)
        have hstep_eq := t1_step_mul_eq hg_step (n + 1) t (by omega)
          (by rw [show t + 2 * (n + 1) = (2 * n + 2) + t by omega]; exact h.symm) 0 (by omega)
        simpa using hstep_eq
      · let k := t - 2 * n
        have hk_lt : k < 2 * n := by omega
        have h := heach k (Finset.mem_range.mpr hk_lt)
        have hstep_eq := t1_step_mul_eq hg_step (n + 1) k (by omega)
          (by rw [show k + 2 * (n + 1) = (2 * n + 2) + k by omega]; exact h.symm) n (by omega)
        have hkt : k + 2 * n = t := by omega
        rwa [hkt] at hstep_eq
    exact ⟨hbip, hmin1, hcompact⟩
  · -- Case p = 4 * n + 3
    obtain ⟨A, B, hAB, hAB_disj, hA_card, hB_card, hsumA, hsumB, _⟩ :=
      t1_partition_of_equiv G e hgetD (2 * n + 1) (by omega)
    have hpart_eq := t1_partition_sum_eq G hAB hAB_disj
    rw [hsumA, hsumB] at hpart_eq
    have ⟨hmantel_le, hmantel_eq⟩ := t1_mantel G h₁ B
    have hB_card_eq : B.card = 2 * n + 2 :=
      hB_card.trans (by change p - (2 * n + 1) = 2 * n + 2; rw [hp_eq]; exact Nat.sub_eq_of_eq_add (by ring))
    have hB_mantel : 2 * (B.card / 2) * ((B.card + 1) / 2) =
        (n + 1) + (2 * n + 1) * (n + 1) := by
      rw [hB_card_eq]
      have h1 : (2 * n + 2) / 2 = n + 1 := by omega
      have h2 : (2 * n + 2 + 1) / 2 = n + 1 := by omega
      rw [h1, h2]
      ring
    have hsplitB : ∑ i ∈ Finset.Ico (2 * n + 1) p, g i =
        g (2 * n + 1) + ∑ i ∈ Finset.Ico (2 * n + 2) p, g i := by
      have hset : Finset.Ico (2 * n + 1) p =
          insert (2 * n + 1) (Finset.Ico (2 * n + 2) p) := by
        ext x
        simp only [Finset.mem_Ico, Finset.mem_insert]
        omega
      rw [hset, Finset.sum_insert (by simp)]
    have hsumB_rw : ∑ i ∈ Finset.Ico (2 * n + 2) p, g i =
        ∑ k ∈ Finset.range (2 * n + 1), g ((2 * n + 2) + k) := by
      have hp' : p = (2 * n + 2) + (2 * n + 1) := by omega
      rw [hp']
      exact t1_sum_Ico_eq_range g (2 * n + 2) (2 * n + 1)
    have hpt : ∀ k ∈ Finset.range (2 * n + 1), g k + (n + 1) ≤ g ((2 * n + 2) + k) := by
      intro k hk
      rw [Finset.mem_range] at hk
      have h := t1_step_mul hg_step (n + 1) k (by omega)
      rwa [show k + 2 * (n + 1) = (2 * n + 2) + k by omega] at h
    have hlow : (∑ k ∈ Finset.range (2 * n + 1), g k) + (2 * n + 1) * (n + 1) ≤
        ∑ k ∈ Finset.range (2 * n + 1), g ((2 * n + 2) + k) := by
      have h1 : ∑ k ∈ Finset.range (2 * n + 1), (g k + (n + 1)) ≤
          ∑ k ∈ Finset.range (2 * n + 1), g ((2 * n + 2) + k) := Finset.sum_le_sum hpt
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul] at h1
      exact h1
    have hmid_step : g 1 + n ≤ g (2 * n + 1) := by
      have h := t1_step_mul hg_step n 1 (by omega)
      rwa [show 1 + 2 * n = 2 * n + 1 by omega] at h
    have h1_pos : 1 ≤ g 1 := hg_pos 1 (by omega)
    change (∑ i ∈ Finset.Ico (2 * n + 1) p, g i) + t1_crossSum G A A =
      (∑ k ∈ Finset.range (2 * n + 1), g k) + t1_crossSum G B B at hpart_eq
    rw [hsplitB, hsumB_rw] at hpart_eq
    have hAA0 : t1_crossSum G A A = 0 := by omega
    have hBB_eq : t1_crossSum G B B = 2 * (B.card / 2) * ((B.card + 1) / 2) := by omega
    have hA_ind : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y := (t1_crossSum_eq_zero_iff G A A).mp hAA0
    obtain ⟨B₁, B₂, hB12, hB12_disj, _, _, hB1_ind, hB2_ind, hcomplete⟩ :=
      hmantel_eq hBB_eq
    obtain ⟨hbip, _⟩ :=
      t1_bipartite_and_deg_bound G h₁ hAB hAB_disj hB12 hB12_disj hA_ind hB1_ind hB2_ind hcomplete
    have hmin1 : G.minDegree = 1 := by
      have h01 : g 0 ≤ g 1 := hg_mono 0 1 (by omega) (by omega)
      have h0_pos : 1 ≤ g 0 := hg_pos 0 (by omega)
      rw [hminDeg]
      omega
    have hcompact : HasCompactdegreeSequence G := by
      have hsum_eq : ∑ k ∈ Finset.range (2 * n + 1), (g k + (n + 1)) =
          ∑ k ∈ Finset.range (2 * n + 1), g ((2 * n + 2) + k) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
        omega
      have heach : ∀ k ∈ Finset.range (2 * n + 1), g k + (n + 1) = g ((2 * n + 2) + k) :=
        t1_eq_of_sum_le hpt hsum_eq
      intro t ht
      change g (t + 2) = g t + 1
      have ht_lt : t + 2 < 4 * n + 3 := by simpa [p, hp_eq] using ht
      by_cases hlt : t < 2 * n + 1
      · have h := heach t (Finset.mem_range.mpr hlt)
        have hstep_eq := t1_step_mul_eq hg_step (n + 1) t (by omega)
          (by rw [show t + 2 * (n + 1) = (2 * n + 2) + t by omega]; exact h.symm) 0 (by omega)
        simpa using hstep_eq
      · let k := t - 2 * n
        have hk_lt : k < 2 * n + 1 := by omega
        have h := heach k (Finset.mem_range.mpr hk_lt)
        have hstep_eq := t1_step_mul_eq hg_step (n + 1) k (by omega)
          (by rw [show k + 2 * (n + 1) = (2 * n + 2) + k by omega]; exact h.symm) n (by omega)
        have hkt : k + 2 * n = t := by omega
        rwa [hkt] at hstep_eq
    exact ⟨hbip, hmin1, hcompact⟩

end OpenProofs.SimpleGraph
