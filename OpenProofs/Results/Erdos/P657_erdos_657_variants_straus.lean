import FormalConjectures.ErdosProblems.«657»

/-!
# `Erdos657.erdos_657.variants.straus`

Upstream: `Erdos657.erdos_657.variants.straus` (category research solved), `FormalConjectures/ErdosProblems/657.lean` line 118.
Proof idea: Straus's binary-weighted box `A = { (if b i then 2^i else 0)_i : b : Fin k → Bool } ⊂ ℝ^k`.
The map `b ↦ pt b` is injective since `2^i ≠ 0`, so `|A| = 2^k`. For `b₁, b₂ : Fin k → Bool`,
`dist(pt b₁, pt b₂)^2 = ∑_{i ∈ diff b₁ b₂} 4^i` where `diff b₁ b₂ = {i : Fin k | b₁ i ≠ b₂ i}`.
Distinct points give nonempty subsets of `Fin k`, so `distanceSet A` lies in the image of
`Finset.univ.erase ∅`, yielding `distinctDistances A ≤ 2^k - 1`. Uniqueness of base-4 subset sums
(from `∑_{i < m} 4^i < 4^m`) shows `dist(pt b₁, pt b₂) = dist(pt b₁, pt b₃)` implies
`diff b₁ b₂ = diff b₁ b₃` and hence `b₂ = b₃`, so `A` is isosceles-free.
-/

open Filter
open scoped EuclideanGeometry
open Erdos657

namespace OpenProofs.Erdos657

private lemma erdos657_sum_four_pow_lt (m : ℕ) :
    ∑ i ∈ Finset.range m, 4 ^ i < 4 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

private lemma erdos657_sum_four_pow_lt_of_max {k : ℕ} {D₁ D₂ : Finset (Fin k)} {m : Fin k}
    (hm1 : m ∈ D₁) (hm2 : m ∉ D₂)
    (hhi : ∀ i : Fin k, m < i → (i ∈ D₁ ↔ i ∈ D₂)) :
    ∑ i ∈ D₂, 4 ^ (i : ℕ) < ∑ i ∈ D₁, 4 ^ (i : ℕ) := by
  have hsplit : ∀ D : Finset (Fin k),
      ∑ i ∈ D, 4 ^ (i : ℕ) =
        (∑ i ∈ D.filter (fun i => m < i), 4 ^ (i : ℕ)) +
          (∑ i ∈ D.filter (fun i => ¬ m < i), 4 ^ (i : ℕ)) :=
    fun D => (Finset.sum_filter_add_sum_filter_not D (fun i => m < i) (fun i => 4 ^ (i : ℕ))).symm
  have htop : D₁.filter (fun i => m < i) = D₂.filter (fun i => m < i) := by
    ext i
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hi1, hmi⟩; exact ⟨(hhi i hmi).mp hi1, hmi⟩
    · rintro ⟨hi2, hmi⟩; exact ⟨(hhi i hmi).mpr hi2, hmi⟩
  have hlow1 : 4 ^ (m : ℕ) ≤ ∑ i ∈ D₁.filter (fun i => ¬ m < i), 4 ^ (i : ℕ) :=
    Finset.single_le_sum (f := fun i : Fin k => 4 ^ (i : ℕ)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_filter.mpr ⟨hm1, lt_irrefl m⟩)
  have hlow2 : ∑ i ∈ D₂.filter (fun i => ¬ m < i), 4 ^ (i : ℕ) < 4 ^ (m : ℕ) := by
    let img : Finset ℕ := (D₂.filter (fun i => ¬ m < i)).image Fin.val
    have heq : ∑ i ∈ D₂.filter (fun i => ¬ m < i), 4 ^ (i : ℕ) = ∑ j ∈ img, 4 ^ j := by
      dsimp only [img]
      rw [Finset.sum_image (f := fun j : ℕ => 4 ^ j) (fun a _ b _ hab => Fin.ext hab)]
    have hsub : img ⊆ Finset.range (m : ℕ) := by
      intro j hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
      obtain ⟨hi2, hnotlt⟩ := Finset.mem_filter.mp hi
      have hne : i ≠ m := fun h => hm2 (h ▸ hi2)
      have hlt : i < m := lt_of_le_of_ne (not_lt.mp hnotlt) hne
      exact Finset.mem_range.mpr hlt
    calc ∑ i ∈ D₂.filter (fun i => ¬ m < i), 4 ^ (i : ℕ)
        = ∑ j ∈ img, 4 ^ j := heq
      _ ≤ ∑ j ∈ Finset.range (m : ℕ), 4 ^ j :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _
      _ < 4 ^ (m : ℕ) := erdos657_sum_four_pow_lt (m : ℕ)
  rw [hsplit D₁, hsplit D₂, htop]
  omega

private lemma erdos657_sum_four_pow_inj {k : ℕ} {D₁ D₂ : Finset (Fin k)}
    (h : ∑ i ∈ D₁, 4 ^ (i : ℕ) = ∑ i ∈ D₂, 4 ^ (i : ℕ)) : D₁ = D₂ := by
  by_contra hne
  let Δ : Finset (Fin k) := Finset.univ.filter fun i => decide (i ∈ D₁) ≠ decide (i ∈ D₂)
  have hΔ : Δ.Nonempty := by
    by_contra hempty
    apply hne
    ext i
    have hi : i ∉ Δ := fun hi => hempty ⟨i, hi⟩
    simp only [Δ, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
    by_cases h1 : i ∈ D₁ <;> by_cases h2 : i ∈ D₂ <;> simp [h1, h2] at hi ⊢
  let m : Fin k := Δ.max' hΔ
  have hm_mem : m ∈ Δ := Finset.max'_mem Δ hΔ
  have hm_diff : decide (m ∈ D₁) ≠ decide (m ∈ D₂) := (Finset.mem_filter.mp hm_mem).2
  have hhi : ∀ i : Fin k, m < i → (i ∈ D₁ ↔ i ∈ D₂) := by
    intro i hmi
    have hi : i ∉ Δ := fun hi => not_le_of_gt hmi (Finset.le_max' Δ i hi)
    simp only [Δ, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
    by_cases h1 : i ∈ D₁ <;> by_cases h2 : i ∈ D₂ <;> simp [h1, h2] at hi ⊢
  by_cases hm1 : m ∈ D₁
  · have hm2 : m ∉ D₂ := fun hm2 => hm_diff (by simp [hm1, hm2])
    exact absurd h (ne_of_gt (erdos657_sum_four_pow_lt_of_max hm1 hm2 hhi))
  · have hm2 : m ∈ D₂ := by
      by_contra hm2
      exact hm_diff (by simp [hm1, hm2])
    exact absurd h (ne_of_lt (erdos657_sum_four_pow_lt_of_max hm2 hm1
      (fun i hmi => (hhi i hmi).symm)))

private noncomputable def erdos657Pt {k : ℕ} (b : Fin k → Bool) : ℝ^k :=
  WithLp.toLp 2 fun i : Fin k => if b i then (2 : ℝ) ^ (i : ℕ) else 0

private def erdos657Diff {k : ℕ} (b₁ b₂ : Fin k → Bool) : Finset (Fin k) :=
  Finset.univ.filter fun i => b₁ i ≠ b₂ i

private lemma erdos657Pt_injective (k : ℕ) : Function.Injective (erdos657Pt (k := k)) := by
  intro b₁ b₂ h
  funext i
  have hi : (erdos657Pt b₁) i = (erdos657Pt b₂) i := congrArg (fun x : ℝ^k => x i) h
  change (if b₁ i then (2 : ℝ) ^ (i : ℕ) else 0) =
    (if b₂ i then (2 : ℝ) ^ (i : ℕ) else 0) at hi
  have hpos : (2 : ℝ) ^ (i : ℕ) ≠ 0 := by positivity
  cases hb1 : b₁ i <;> cases hb2 : b₂ i <;> simp_all

private lemma erdos657_dist_sq {k : ℕ} (b₁ b₂ : Fin k → Bool) :
    dist (erdos657Pt b₁) (erdos657Pt b₂) ^ 2 =
      ((∑ i ∈ erdos657Diff b₁ b₂, 4 ^ (i : ℕ) : ℕ) : ℝ) := by
  rw [EuclideanSpace.dist_sq_eq]
  push_cast
  rw [erdos657Diff, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.dist_eq, sq_abs]
  change ((if b₁ i then (2 : ℝ) ^ (i : ℕ) else 0) -
      (if b₂ i then (2 : ℝ) ^ (i : ℕ) else 0)) ^ 2 =
    if b₁ i ≠ b₂ i then (4 : ℝ) ^ (i : ℕ) else 0
  have h24 : ((2 : ℝ) ^ (i : ℕ)) ^ 2 = (4 : ℝ) ^ (i : ℕ) := by
    rw [← pow_mul, mul_comm (i : ℕ) 2, pow_mul]
    norm_num
  cases b₁ i <;> cases b₂ i <;> simp [h24]

private lemma erdos657_dist_eq {k : ℕ} (b₁ b₂ : Fin k → Bool) :
    dist (erdos657Pt b₁) (erdos657Pt b₂) =
      Real.sqrt ((∑ i ∈ erdos657Diff b₁ b₂, 4 ^ (i : ℕ) : ℕ) : ℝ) := by
  rw [← erdos657_dist_sq b₁ b₂, Real.sqrt_sq dist_nonneg]

private lemma erdos657_eq_of_dist_eq {k : ℕ} {b₁ b₂ b₃ : Fin k → Bool}
    (h : dist (erdos657Pt b₁) (erdos657Pt b₂) = dist (erdos657Pt b₁) (erdos657Pt b₃)) :
    b₂ = b₃ := by
  have hsq : dist (erdos657Pt b₁) (erdos657Pt b₂) ^ 2 =
      dist (erdos657Pt b₁) (erdos657Pt b₃) ^ 2 := by rw [h]
  rw [erdos657_dist_sq, erdos657_dist_sq] at hsq
  have hnat : ∑ i ∈ erdos657Diff b₁ b₂, 4 ^ (i : ℕ) =
      ∑ i ∈ erdos657Diff b₁ b₃, 4 ^ (i : ℕ) := Nat.cast_injective hsq
  have hdiff : erdos657Diff b₁ b₂ = erdos657Diff b₁ b₃ := erdos657_sum_four_pow_inj hnat
  funext i
  have hi : i ∈ erdos657Diff b₁ b₂ ↔ i ∈ erdos657Diff b₁ b₃ := by rw [hdiff]
  simp only [erdos657Diff, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  cases hb1 : b₁ i <;> cases hb2 : b₂ i <;> cases hb3 : b₃ i <;> simp_all

theorem erdos_657.variants.straus (k : ℕ) :
    ∃ A : Finset (ℝ^k), A.card = 2 ^ k ∧ (A : Set (ℝ^k)).IsIsoscelesFree ∧
      distinctDistances A ≤ 2 ^ k - 1 := by
  classical
  let A : Finset (ℝ^k) := (Finset.univ : Finset (Fin k → Bool)).image erdos657Pt
  refine ⟨A, ?_, ?_, ?_⟩
  · dsimp only [A]
    rw [Finset.card_image_of_injective _ (erdos657Pt_injective k), Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  · intro x hx y hy z hz hxy hyz hxz hiso
    obtain ⟨b₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    obtain ⟨b₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    obtain ⟨b₃, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz)
    rcases hiso with h1 | h2 | h3
    · rw [dist_comm (erdos657Pt b₁) (erdos657Pt b₂)] at h1
      exact hxz (congrArg erdos657Pt (erdos657_eq_of_dist_eq h1))
    · rw [dist_comm (erdos657Pt b₂) (erdos657Pt b₃)] at h2
      exact hxy (congrArg erdos657Pt (erdos657_eq_of_dist_eq h2)).symm
    · rw [dist_comm (erdos657Pt b₃) (erdos657Pt b₁)] at h3
      exact hyz (congrArg erdos657Pt (erdos657_eq_of_dist_eq h3)).symm
  · let T : Finset (Finset (Fin k)) := (Finset.univ : Finset (Finset (Fin k))).erase ∅
    let g : Finset (Fin k) → ℝ := fun D => Real.sqrt ((∑ i ∈ D, 4 ^ (i : ℕ) : ℕ) : ℝ)
    have hsub : distanceSet A ⊆ T.image g := by
      intro d hd
      unfold distanceSet at hd
      obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp hd
      obtain ⟨hx, hy, hne⟩ := Finset.mem_offDiag.mp hxy
      obtain ⟨b₁, _, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨b₂, _, rfl⟩ := Finset.mem_image.mp hy
      have hDne : erdos657Diff b₁ b₂ ≠ ∅ := by
        intro hemp
        have hbeq : b₁ = b₂ := by
          funext i
          have hi : i ∉ erdos657Diff b₁ b₂ := by rw [hemp]; exact Finset.notMem_empty i
          simp only [erdos657Diff, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
          exact hi
        dsimp only at hne
        exact hne (congrArg erdos657Pt hbeq)
      exact Finset.mem_image.mpr
        ⟨erdos657Diff b₁ b₂, Finset.mem_erase.mpr ⟨hDne, Finset.mem_univ _⟩,
          (erdos657_dist_eq b₁ b₂).symm⟩
    calc distinctDistances A
        = (distanceSet A).card := rfl
      _ ≤ (T.image g).card := Finset.card_le_card hsub
      _ ≤ T.card := Finset.card_image_le
      _ = 2 ^ k - 1 := by
          dsimp only [T]
          rw [Finset.card_erase_of_mem (Finset.mem_univ ∅), Finset.card_univ,
            Fintype.card_finset, Fintype.card_fin]

end OpenProofs.Erdos657
