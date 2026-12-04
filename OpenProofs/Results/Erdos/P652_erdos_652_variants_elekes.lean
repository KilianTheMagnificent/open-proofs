import FormalConjectures.ErdosProblems.«652»
import OpenProofs.Results.Erdos.P652_erdos_652_variants_first

/-!
# `Erdos652.erdos_652.variants.elekes`

Upstream: `Erdos652.erdos_652.variants.elekes` (category research solved), `FormalConjectures/ErdosProblems/652.lean` line 93.
Proof idea: Given `k : ℕ`, set `a = 2 * k + 4 > 0`. For every `n ≥ (k + 1)²`, let
`M = Nat.sqrt n + 1` (so `n < M²` and `M ≤ √n + 1`) and `L = M + k + 1`. Place `k` base points
`p j = (j, 0)` (`0 ≤ j < k`) on the x-axis together with `n - k` distinct upper points
`q r = (x, √(L² + s - x²))` (`0 ≤ r < n - k`, where `x = r / M < M` and `s = r % M < M`).
Since every `q r` has strictly positive second coordinate, `P` and `Q` are disjoint of total size
`n`. For each `j < k`, every squared distance `dist (q r) (p j)² = L² + j² + s - 2 * j * x` is a
natural number in `[L² + j² - 2 * k * M, L² + j² + M)` of size `(2 * k + 1) * M`, while `P` adds
at most `k` distances. Hence `distinctDistancesFrom points (p j) ≤ k + (2 * k + 1) * M < a * √n`
for all `n ≥ (k + 1)²`, giving at least `k` such points.
-/

open Filter
open scoped EuclideanGeometry
open Erdos652

namespace OpenProofs.Erdos652

private lemma erdos652_distinctDistancesFrom_le
    (points : Finset ℝ²) (pt : ℝ²) (U : Finset ℝ)
    (hU : ∀ v ∈ points, v ≠ pt → dist v pt ∈ U) :
    distinctDistancesFrom points pt ≤ U.card := by
  unfold distinctDistancesFrom
  refine Finset.card_le_card fun d hd => ?_
  simp only [Finset.mem_image, Finset.mem_erase] at hd
  obtain ⟨v, ⟨hvne, hvmem⟩, rfl⟩ := hd
  exact hU v hvmem hvne

theorem erdos_652.variants.elekes :
    ∀ k : ℕ, ∃ a : ℝ, AdmissibleConstant k a := by
  classical
  intro k
  let a : ℝ := 2 * (k : ℝ) + 4
  have ha_pos : 0 < a := by dsimp only [a]; positivity
  refine ⟨a, ha_pos, ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨(k + 1) ^ 2, fun n hn => ?_⟩
  have hk_le_n : k ≤ n := by
    have h1 : k + 1 ≤ (k + 1) ^ 2 := by rw [sq]; exact Nat.le_mul_self (k + 1)
    omega
  let M : ℕ := Nat.sqrt n + 1
  have hM_pos : 0 < M := Nat.succ_pos _
  have hn_lt_M2 : n < M * M := Nat.lt_succ_sqrt n
  let L : ℕ := M + k + 1
  let p : ℕ → ℝ² := fun j => erdos652_pt (j : ℝ) 0
  let q : ℕ → ℝ² := fun r =>
    erdos652_pt ((r / M : ℕ) : ℝ)
      (Real.sqrt ((L : ℝ) ^ 2 + ((r % M : ℕ) : ℝ) - ((r / M : ℕ) : ℝ) ^ 2))
  have hrad_pos : ∀ r : ℕ, r < n - k →
      0 < (L : ℝ) ^ 2 + ((r % M : ℕ) : ℝ) - ((r / M : ℕ) : ℝ) ^ 2 := by
    intro r hr
    have hx_lt : r / M < M := Nat.div_lt_of_lt_mul (by omega)
    have hL_gt : ((r / M : ℕ) : ℝ) < (L : ℝ) := by exact_mod_cast (show r / M < L by omega)
    have hx_nn : (0 : ℝ) ≤ ((r / M : ℕ) : ℝ) := Nat.cast_nonneg _
    have hs_nn : (0 : ℝ) ≤ ((r % M : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hp_inj : Set.InjOn p (Finset.range k : Set ℕ) := by
    intro j₁ _ j₂ _ heq
    have h0 : p j₁ 0 = p j₂ 0 := congrArg (fun v : ℝ² => v 0) heq
    dsimp only [p] at h0
    rw [erdos652_pt_zero, erdos652_pt_zero] at h0
    exact Nat.cast_injective h0
  have hq_inj : Set.InjOn q (Finset.range (n - k) : Set ℕ) := by
    intro r₁ hr₁ r₂ hr₂ heq
    have h0 : q r₁ 0 = q r₂ 0 := congrArg (fun v : ℝ² => v 0) heq
    dsimp only [q] at h0
    rw [erdos652_pt_zero, erdos652_pt_zero] at h0
    have hdiv_eq : r₁ / M = r₂ / M := Nat.cast_injective h0
    have h1 : q r₁ 1 ^ 2 = q r₂ 1 ^ 2 := congrArg (fun v : ℝ² => v 1 ^ 2) heq
    dsimp only [q] at h1
    rw [erdos652_pt_one, erdos652_pt_one,
      Real.sq_sqrt (hrad_pos r₁ (Finset.mem_range.mp hr₁)).le,
      Real.sq_sqrt (hrad_pos r₂ (Finset.mem_range.mp hr₂)).le, hdiv_eq] at h1
    have hmod_cast : ((r₁ % M : ℕ) : ℝ) = ((r₂ % M : ℕ) : ℝ) := by linarith
    have hmod_eq : r₁ % M = r₂ % M := Nat.cast_injective hmod_cast
    have hm1 := Nat.div_add_mod r₁ M
    have hm2 := Nat.div_add_mod r₂ M
    rw [← hm1, ← hm2, hdiv_eq, hmod_eq]
  let P : Finset ℝ² := (Finset.range k).image p
  let Q : Finset ℝ² := (Finset.range (n - k)).image q
  have hP_card : P.card = k := by rw [Finset.card_image_of_injOn hp_inj, Finset.card_range]
  have hQ_card : Q.card = n - k := by rw [Finset.card_image_of_injOn hq_inj, Finset.card_range]
  have hdisj : Disjoint P Q := by
    refine Finset.disjoint_left.mpr fun v hvP hvQ => ?_
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hvP
    obtain ⟨r, hr, hqr⟩ := Finset.mem_image.mp hvQ
    have h1 : q r 1 = p j 1 := congrArg (fun u : ℝ² => u 1) hqr
    dsimp only [q, p] at h1
    rw [erdos652_pt_one, erdos652_pt_one] at h1
    have hpos : 0 < Real.sqrt ((L : ℝ) ^ 2 + ((r % M : ℕ) : ℝ) - ((r / M : ℕ) : ℝ) ^ 2) :=
      Real.sqrt_pos.mpr (hrad_pos r (Finset.mem_range.mp hr))
    linarith
  let points : Finset ℝ² := P ∪ Q
  have hpts_card : points.card = n := by
    rw [Finset.card_union_of_disjoint hdisj, hP_card, hQ_card]
    omega
  have hsqrt_ge : (k : ℝ) + 1 ≤ Real.sqrt (n : ℝ) := by
    have hsq : ((k : ℝ) + 1) ^ 2 ≤ (n : ℝ) := by exact_mod_cast hn
    exact Real.le_sqrt_of_sq_le hsq
  have hM_le : (M : ℝ) ≤ Real.sqrt (n : ℝ) + 1 := by
    have hsq : ((Nat.sqrt n : ℕ) : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast Nat.sqrt_le' n
    have hs : ((Nat.sqrt n : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) := Real.le_sqrt_of_sq_le hsq
    dsimp only [M]
    rw [Nat.cast_add, Nat.cast_one]
    linarith
  have hbound_lt : ((k + (2 * k + 1) * M : ℕ) : ℝ) < a * Real.sqrt (n : ℝ) := by
    push_cast
    dsimp only [a]
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hmul : (2 * (k : ℝ) + 1) * (M : ℝ) ≤ (2 * (k : ℝ) + 1) * (Real.sqrt (n : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left hM_le (by linarith)
    have hexp1 : (2 * (k : ℝ) + 1) * (Real.sqrt (n : ℝ) + 1) =
        (2 * (k : ℝ) + 1) * Real.sqrt (n : ℝ) + 2 * (k : ℝ) + 1 := by ring
    have hexp2 : (2 * (k : ℝ) + 4) * Real.sqrt (n : ℝ) =
        (2 * (k : ℝ) + 1) * Real.sqrt (n : ℝ) + 3 * Real.sqrt (n : ℝ) := by ring
    linarith
  have h2kM_le : 2 * k * M ≤ L ^ 2 := by
    have hLsq : L ^ 2 = M ^ 2 + k ^ 2 + 2 * k * M + 2 * M + 2 * k + 1 := by
      dsimp only [L]
      ring
    omega
  have hP_good : ∀ v ∈ P, (distinctDistancesFrom points v : ℝ) < a * Real.sqrt (n : ℝ) := by
    intro v hv
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    have hj_lt : j < k := Finset.mem_range.mp hj
    let lo : ℕ := L ^ 2 + j ^ 2 - 2 * k * M
    let hi : ℕ := L ^ 2 + j ^ 2 + M
    let U₁ : Finset ℝ := (Finset.range k).image fun j' => dist (p j') (p j)
    let U₂ : Finset ℝ := (Finset.Ico lo hi).image fun m : ℕ => Real.sqrt (m : ℝ)
    have hdist_le : distinctDistancesFrom points (p j) ≤ (U₁ ∪ U₂).card := by
      refine erdos652_distinctDistancesFrom_le points (p j) (U₁ ∪ U₂) fun u hu _ => ?_
      rcases Finset.mem_union.mp hu with huP | huQ
      · obtain ⟨j', hj', rfl⟩ := Finset.mem_image.mp huP
        exact Finset.mem_union_left U₂ (Finset.mem_image.mpr ⟨j', hj', rfl⟩)
      · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp huQ
        have hr_lt : r < n - k := Finset.mem_range.mp hr
        let x : ℕ := r / M
        let s : ℕ := r % M
        have hx_lt : x < M := Nat.div_lt_of_lt_mul (by omega)
        have hs_lt : s < M := Nat.mod_lt r hM_pos
        have h2jx_le : 2 * j * x ≤ 2 * k * M :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 2 hj_lt.le) hx_lt.le
        let m : ℕ := L ^ 2 + j ^ 2 + s - 2 * j * x
        have hm_mem : m ∈ Finset.Ico lo hi := by
          rw [Finset.mem_Ico]
          dsimp only [lo, hi, m]
          omega
        have hm_cast : (m : ℝ) = (L : ℝ) ^ 2 + (j : ℝ) ^ 2 + (s : ℝ) - 2 * (j : ℝ) * (x : ℝ) := by
          have hle : 2 * j * x ≤ L ^ 2 + j ^ 2 + s := by omega
          dsimp only [m]
          rw [Nat.cast_sub hle]
          push_cast
          ring
        have hdist_sq : dist (q r) (p j) ^ 2 = (m : ℝ) := by
          rw [erdos652_dist_sq]
          dsimp only [q, p]
          rw [erdos652_pt_zero, erdos652_pt_one, erdos652_pt_zero, erdos652_pt_one, sub_zero,
            Real.sq_sqrt (hrad_pos r hr_lt).le, hm_cast]
          dsimp only [x, s]
          ring
        have hdist_eq : Real.sqrt (m : ℝ) = dist (q r) (p j) := by
          rw [← hdist_sq, Real.sqrt_sq dist_nonneg]
        exact Finset.mem_union_right U₁ (Finset.mem_image.mpr ⟨m, hm_mem, hdist_eq⟩)
    have hU_card : (U₁ ∪ U₂).card ≤ k + (2 * k + 1) * M := by
      have hU1 : U₁.card ≤ k := (Finset.card_image_le).trans (by rw [Finset.card_range])
      have hIco : (Finset.Ico lo hi).card = (2 * k + 1) * M := by
        rw [Nat.card_Ico]
        have h1 : hi - lo = 2 * k * M + M := by dsimp only [lo, hi]; omega
        rw [h1]
        ring
      have hU2 : U₂.card ≤ (2 * k + 1) * M := (Finset.card_image_le).trans hIco.le
      exact (Finset.card_union_le U₁ U₂).trans (Nat.add_le_add hU1 hU2)
    have hnat_le : distinctDistancesFrom points (p j) ≤ k + (2 * k + 1) * M :=
      hdist_le.trans hU_card
    exact lt_of_le_of_lt (Nat.cast_le.mpr hnat_le) hbound_lt
  refine ⟨points, hpts_card, ?_⟩
  calc k = P.card := hP_card.symm
    _ ≤ (points.filter fun point => (distinctDistancesFrom points point : ℝ) <
          a * Real.sqrt (n : ℝ)).card := by
        refine Finset.card_le_card fun v hv => ?_
        simp only [Finset.mem_filter]
        exact ⟨Finset.mem_union_left Q hv, hP_good v hv⟩

end OpenProofs.Erdos652
