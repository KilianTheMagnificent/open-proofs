import FormalConjectures.ErdosProblems.«503»

/-!
# `Erdos503.erdos_503.variants.upper_bound`

Upstream: `Erdos503.erdos_503.variants.upper_bound` (category research solved), `FormalConjectures/ErdosProblems/503.lean` line 74.
Proof idea: Infinite sets have `ncard = 0`, so we reduce to finite isosceles subsets of `ℝ^n` and
prove simultaneously by lexicographic induction on `(n, |A|)` that any finite isosceles set `A ⊆ ℝ^n`
has `|A| ≤ (n + 2).choose 2`, and `|A| ≤ (n + 2).choose 2 - 1` if `A` lies on a sphere of positive
radius. For 2-distance sets, Blokhuis's polynomial method gives the general bound by showing that
`{(‖x - a‖² - r₁²)(‖x - a‖² - r₂²) : a ∈ A} ∪ {1, x₁, ..., xₙ}` is linearly independent inside a space
of dimension `(n + 2).choose 2 + (n + 1)`, and gives the spherical bound by working on `A` directly
where `∑ xᵢ² = R²` eliminates the constant generator. For a general finite isosceles set with at
least two points, Gallai's theorem for rainbow-triangle-free edge-colorings partitions `A` into at
least two nonempty parts with constant inter-part distances taking at most two values. The difference
spans of the parts of size at least 2 are pairwise orthogonal and orthogonal to the union `Y` of all
singleton parts; each large part lies on a sphere centered at a point outside it and has strictly
smaller cardinality, so the induction hypothesis bounds it by `f(dᵢ) = (dᵢ + 2).choose 2 - 1`, while
`Y` is a 2-distance set in the orthogonal complement of dimension `d₀` (and when `A` is spherical and
`|Y| = 1`, the vector from the sphere center to the unique point of `Y` forces `d₀ ≥ 1`). Combining
the bounds via super-additivity of `f(d) = d(d + 3)/2` closes the induction.
-/

open scoped EuclideanGeometry RealInnerProductSpace
open Erdos503

namespace OpenProofs.Erdos503

/- ### Section 1: Arithmetic for `f(d) = (d + 2).choose 2 - 1` -/

private def p503_fBound (d : ℕ) : ℕ :=
  (d + 2).choose 2 - 1

private lemma p503_choose_two_add_two (d : ℕ) :
    (d + 2).choose 2 = d * (d + 3) / 2 + 1 := by
  rw [Nat.choose_two_right]
  have h1 : (d + 2) * (d + 2 - 1) = d * (d + 3) + 2 := by
    change (d + 2) * (d + 1) = d * (d + 3) + 2
    ring
  rw [h1]
  omega

private lemma p503_fBound_eq (d : ℕ) :
    p503_fBound d = d * (d + 3) / 2 := by
  unfold p503_fBound
  rw [p503_choose_two_add_two]
  omega

private lemma p503_choose_two_eq_fBound_add_one (d : ℕ) :
    (d + 2).choose 2 = p503_fBound d + 1 := by
  rw [p503_choose_two_add_two, p503_fBound_eq]

private lemma p503_two_mul_fBound (d : ℕ) :
    2 * p503_fBound d = d * (d + 3) := by
  rw [p503_fBound_eq]
  have heven : 2 ∣ d * (d + 3) := by
    rcases Nat.even_or_odd d with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (2 * k + 3), by ring⟩
    · exact ⟨(2 * k + 1) * (k + 2), by ring⟩
  exact Nat.mul_div_cancel' heven

private lemma p503_fBound_zero : p503_fBound 0 = 0 := by
  rw [p503_fBound_eq]

private lemma p503_fBound_add (a b : ℕ) :
    p503_fBound a + p503_fBound b ≤ p503_fBound (a + b) := by
  have h2 : 2 * (p503_fBound a + p503_fBound b) ≤ 2 * p503_fBound (a + b) := by
    rw [mul_add, p503_two_mul_fBound, p503_two_mul_fBound, p503_two_mul_fBound]
    nlinarith
  omega

private lemma p503_fBound_mono {a b : ℕ} (h : a ≤ b) :
    p503_fBound a ≤ p503_fBound b := by
  have h2 : 2 * p503_fBound a ≤ 2 * p503_fBound b := by
    rw [p503_two_mul_fBound, p503_two_mul_fBound]
    nlinarith
  omega

private lemma p503_sum_fBound_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (d : ι → ℕ) :
    ∑ i ∈ s, p503_fBound (d i) ≤ p503_fBound (∑ i ∈ s, d i) := by
  induction s using Finset.induction with
  | empty => simp [p503_fBound_zero]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact le_trans (Nat.add_le_add_left ih _) (p503_fBound_add (d a) (∑ i ∈ t, d i))

private lemma p503_one_le_fBound_of_pos {d : ℕ} (hd : 1 ≤ d) :
    1 ≤ p503_fBound d := by
  have h1 : p503_fBound 1 ≤ p503_fBound d := p503_fBound_mono hd
  have h2 : p503_fBound 1 = 2 := by rw [p503_fBound_eq]
  omega

/- ### Section 2: Blokhuis's 2-distance set bounds -/

private def p503_IsTwoDist {n : ℕ} (S : Finset (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ r₁ r₂ : ℝ, 0 < r₁ ∧ 0 < r₂ ∧
    ∀ x ∈ S, ∀ y ∈ S, x ≠ y → dist x y = r₁ ∨ dist x y = r₂

private lemma p503_poly4_leading_zero {a4 a3 a2 a1 a0 : ℝ}
    (h : ∀ t : ℝ, a4 * t ^ 4 + a3 * t ^ 3 + a2 * t ^ 2 + a1 * t + a0 = 0) :
    a4 = 0 ∧ a3 = 0 := by
  have h0 := h 0
  have h1 := h 1
  have hm1 := h (-1)
  have h2 := h 2
  have hm2 := h (-2)
  constructor <;> linarith

private lemma p503_euclidean_norm_sq {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ‖x‖ ^ 2 = ∑ i : Fin n, (x i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  congr 1
  ext i
  rw [Real.norm_eq_abs, sq_abs]

private lemma p503_euclidean_inner {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪x, y⟫ = ∑ i : Fin n, x i * y i := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, mul_comm]

private lemma p503_euclidean_sub_norm_sq {n : ℕ} (x a : EuclideanSpace ℝ (Fin n)) :
    ‖x - a‖ ^ 2 = ‖x‖ ^ 2 - 2 * (∑ i : Fin n, a i * x i) + ‖a‖ ^ 2 := by
  rw [norm_sub_sq_real, p503_euclidean_inner]
  have hcomm : ∑ i : Fin n, x i * a i = ∑ i : Fin n, a i * x i := by
    congr 1; ext i; ring
  rw [hcomm]

private lemma p503_norm_sq_smul_single_sub {n : ℕ} (i : Fin n) (t : ℝ)
    (a : EuclideanSpace ℝ (Fin n)) :
    ‖t • EuclideanSpace.single i (1 : ℝ) - a‖ ^ 2 =
      t ^ 2 - 2 * a i * t + ‖a‖ ^ 2 := by
  rw [p503_euclidean_sub_norm_sq]
  have hnorm : ‖t • EuclideanSpace.single i (1 : ℝ)‖ ^ 2 = t ^ 2 := by
    rw [norm_smul, EuclideanSpace.single, PiLp.norm_single, Real.norm_eq_abs, norm_one, mul_one,
      sq_abs]
  have hsum : ∑ j : Fin n, a j * (t • EuclideanSpace.single i (1 : ℝ)) j = a i * t := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [hji]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [hnorm, hsum]
  ring

private lemma p503_two_dist_general {n : ℕ} (S : Finset (EuclideanSpace ℝ (Fin n)))
    (hS : p503_IsTwoDist S) :
    S.card ≤ (n + 2).choose 2 := by
  classical
  by_cases hn : n = 0
  · subst hn
    have hle : S.card ≤ 1 := by
      by_contra hgt
      push Not at hgt
      obtain ⟨x, _, y, _, hxy⟩ := Finset.one_lt_card.mp hgt
      apply hxy
      ext i
      exact Fin.elim0 i
    have hch : (0 + 2).choose 2 = 1 := by decide
    omega
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
  obtain ⟨r₁, r₂, hr₁, hr₂, hdist⟩ := hS
  let E := EuclideanSpace ℝ (Fin n)
  let f : E → E → ℝ := fun a x => (‖x - a‖ ^ 2 - r₁ ^ 2) * (‖x - a‖ ^ 2 - r₂ ^ 2)
  let ι := (↥S) ⊕ Unit ⊕ Fin n
  let g : ι → (E → ℝ) := fun k =>
    match k with
    | Sum.inl a => f a.1
    | Sum.inr (Sum.inl ()) => fun _ => (1 : ℝ)
    | Sum.inr (Sum.inr i) => fun x => x i
  -- Step 1: Linear independence of g
  have hli : LinearIndependent ℝ g := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hpt : ∀ x : E,
        (∑ a : ↥S, c (Sum.inl a) * f a.1 x) +
        c (Sum.inr (Sum.inl ())) +
        (∑ i : Fin n, c (Sum.inr (Sum.inr i)) * x i) = 0 := by
      intro x
      have hx := congr_fun hc x
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hx
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at hx
      simp only [Fintype.sum_unique, g, mul_one] at hx
      linarith
    -- Extract sum of ca = 0 and sum of ca * a_i = 0 using rays t • e_i
    have hray : ∀ i : Fin n,
        (∑ a : ↥S, c (Sum.inl a)) = 0 ∧
        (∑ a : ↥S, c (Sum.inl a) * a.1 i) = 0 := by
      intro i
      have hpoly : ∀ t : ℝ,
          (∑ a : ↥S, c (Sum.inl a)) * t ^ 4 +
          (-4 * ∑ a : ↥S, c (Sum.inl a) * a.1 i) * t ^ 3 +
          (∑ a : ↥S, c (Sum.inl a) *
            (4 * a.1 i ^ 2 + (‖a.1‖ ^ 2 - r₁ ^ 2) + (‖a.1‖ ^ 2 - r₂ ^ 2))) * t ^ 2 +
          (c (Sum.inr (Sum.inr i)) + ∑ a : ↥S, c (Sum.inl a) *
            (-2 * a.1 i * ((‖a.1‖ ^ 2 - r₁ ^ 2) + (‖a.1‖ ^ 2 - r₂ ^ 2)))) * t +
          (c (Sum.inr (Sum.inl ())) + ∑ a : ↥S, c (Sum.inl a) *
            ((‖a.1‖ ^ 2 - r₁ ^ 2) * (‖a.1‖ ^ 2 - r₂ ^ 2))) = 0 := by
        intro t
        have ht := hpt (t • EuclideanSpace.single i (1 : ℝ))
        have hlin : ∑ j : Fin n, c (Sum.inr (Sum.inr j)) *
            (t • EuclideanSpace.single i (1 : ℝ)) j = c (Sum.inr (Sum.inr i)) * t := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hji
            simp [hji]
          · intro hi
            exact absurd (Finset.mem_univ i) hi
        rw [hlin] at ht
        have hfexp : ∀ a : ↥S,
            c (Sum.inl a) * f a.1 (t • EuclideanSpace.single i (1 : ℝ)) =
            c (Sum.inl a) * t ^ 4 +
            (-4 * (c (Sum.inl a) * a.1 i)) * t ^ 3 +
            (c (Sum.inl a) *
              (4 * a.1 i ^ 2 + (‖a.1‖ ^ 2 - r₁ ^ 2) + (‖a.1‖ ^ 2 - r₂ ^ 2))) * t ^ 2 +
            (c (Sum.inl a) *
              (-2 * a.1 i * ((‖a.1‖ ^ 2 - r₁ ^ 2) + (‖a.1‖ ^ 2 - r₂ ^ 2)))) * t +
            c (Sum.inl a) * ((‖a.1‖ ^ 2 - r₁ ^ 2) * (‖a.1‖ ^ 2 - r₂ ^ 2)) := by
          intro a
          dsimp only [f]
          rw [p503_norm_sq_smul_single_sub]
          ring
        have hsum_exp : ∑ a : ↥S, c (Sum.inl a) * f a.1 (t • EuclideanSpace.single i (1 : ℝ)) =
            (∑ a : ↥S, c (Sum.inl a)) * t ^ 4 +
            (-4 * ∑ a : ↥S, c (Sum.inl a) * a.1 i) * t ^ 3 +
            (∑ a : ↥S, c (Sum.inl a) *
              (4 * a.1 i ^ 2 + (‖a.1‖ ^ 2 - r₁ ^ 2) + (‖a.1‖ ^ 2 - r₂ ^ 2))) * t ^ 2 +
            (∑ a : ↥S, c (Sum.inl a) *
              (-2 * a.1 i * ((‖a.1‖ ^ 2 - r₁ ^ 2) + (‖a.1‖ ^ 2 - r₂ ^ 2)))) * t +
            ∑ a : ↥S, c (Sum.inl a) * ((‖a.1‖ ^ 2 - r₁ ^ 2) * (‖a.1‖ ^ 2 - r₂ ^ 2)) := by
          simp_rw [hfexp, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
        rw [hsum_exp] at ht
        linarith
      have ⟨h4, h3⟩ := p503_poly4_leading_zero hpoly
      exact ⟨h4, by linarith⟩
    have hsum_ca : ∑ a : ↥S, c (Sum.inl a) = 0 := (hray ⟨0, hn_pos⟩).1
    have hcoord_ca : ∀ i : Fin n, ∑ a : ↥S, c (Sum.inl a) * a.1 i = 0 := fun i => (hray i).2
    -- Multiply hpt b by c (Sum.inl b) and sum over b : ↥S
    have hdiag : ∀ b : ↥S, ∑ a : ↥S, c (Sum.inl a) * f a.1 b.1 =
        c (Sum.inl b) * (r₁ ^ 2 * r₂ ^ 2) := by
      intro b
      rw [Finset.sum_eq_single b]
      · simp only [f, sub_self, norm_zero, zero_pow two_ne_zero]
        ring
      · intro a _ hab
        have hne : b.1 ≠ a.1 := fun h => hab (Subtype.ext h.symm)
        have hba := hdist b.1 b.2 a.1 a.2 hne
        rw [dist_eq_norm] at hba
        have hf0 : f a.1 b.1 = 0 := by
          simp only [f]
          rcases hba with h1 | h2
          · rw [h1]; ring
          · rw [h2]; ring
        rw [hf0, mul_zero]
      · intro hb
        exact absurd (Finset.mem_univ b) hb
    have hsq_sum : ∑ b : ↥S, (c (Sum.inl b)) ^ 2 * (r₁ ^ 2 * r₂ ^ 2) = 0 := by
      have htot : ∑ b : ↥S, c (Sum.inl b) *
          ((∑ a : ↥S, c (Sum.inl a) * f a.1 b.1) +
           c (Sum.inr (Sum.inl ())) +
           (∑ i : Fin n, c (Sum.inr (Sum.inr i)) * b.1 i)) = 0 := by
        apply Finset.sum_eq_zero
        intro b _
        rw [hpt b.1, mul_zero]
      have hexp : ∑ b : ↥S, c (Sum.inl b) *
          ((∑ a : ↥S, c (Sum.inl a) * f a.1 b.1) +
           c (Sum.inr (Sum.inl ())) +
           (∑ i : Fin n, c (Sum.inr (Sum.inr i)) * b.1 i)) =
          (∑ b : ↥S, (c (Sum.inl b)) ^ 2 * (r₁ ^ 2 * r₂ ^ 2)) +
          c (Sum.inr (Sum.inl ())) * (∑ b : ↥S, c (Sum.inl b)) +
          ∑ i : Fin n, c (Sum.inr (Sum.inr i)) * (∑ b : ↥S, c (Sum.inl b) * b.1 i) := by
        have h1 : ∀ b : ↥S, c (Sum.inl b) *
            ((∑ a : ↥S, c (Sum.inl a) * f a.1 b.1) +
             c (Sum.inr (Sum.inl ())) +
             (∑ i : Fin n, c (Sum.inr (Sum.inr i)) * b.1 i)) =
            (c (Sum.inl b)) ^ 2 * (r₁ ^ 2 * r₂ ^ 2) +
            c (Sum.inr (Sum.inl ())) * c (Sum.inl b) +
            ∑ i : Fin n, c (Sum.inr (Sum.inr i)) * (c (Sum.inl b) * b.1 i) := by
          intro b
          rw [hdiag b, mul_add, mul_add, Finset.mul_sum]
          congr 1
          · ring
          · congr 1; ext i; ring
        simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        congr 1; ext i
        rw [← Finset.mul_sum]
      rw [hexp, hsum_ca, mul_zero, add_zero] at htot
      have hzero_lin : ∑ i : Fin n, c (Sum.inr (Sum.inr i)) *
          (∑ b : ↥S, c (Sum.inl b) * b.1 i) = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        rw [hcoord_ca i, mul_zero]
      rw [hzero_lin, add_zero] at htot
      exact htot
    have hr_pos : 0 < r₁ ^ 2 * r₂ ^ 2 := mul_pos (sq_pos_of_pos hr₁) (sq_pos_of_pos hr₂)
    have hca_zero : ∀ a : ↥S, c (Sum.inl a) = 0 := by
      have hsq_zero : ∀ b : ↥S, (c (Sum.inl b)) ^ 2 * (r₁ ^ 2 * r₂ ^ 2) = 0 := by
        have := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ =>
          mul_nonneg (sq_nonneg _) (le_of_lt hr_pos))).mp hsq_sum
        intro b
        exact this b (Finset.mem_univ b)
      intro a
      have ha := hsq_zero a
      have : (c (Sum.inl a)) ^ 2 = 0 := by
        rcases mul_eq_zero.mp ha with h | h
        · exact h
        · linarith
      exact sq_eq_zero_iff.mp this
    have hpt_lin : ∀ x : E,
        c (Sum.inr (Sum.inl ())) + ∑ i : Fin n, c (Sum.inr (Sum.inr i)) * x i = 0 := by
      intro x
      have hx := hpt x
      have h0 : ∑ a : ↥S, c (Sum.inl a) * f a.1 x = 0 := by
        apply Finset.sum_eq_zero
        intro a _
        rw [hca_zero a, zero_mul]
      rw [h0, zero_add] at hx
      exact hx
    have hbeta0 : c (Sum.inr (Sum.inl ())) = 0 := by
      have h0 := hpt_lin 0
      simp at h0
      exact h0
    have hbeta : ∀ i : Fin n, c (Sum.inr (Sum.inr i)) = 0 := by
      intro i
      have hi := hpt_lin (EuclideanSpace.single i (1 : ℝ))
      rw [hbeta0, zero_add, Finset.sum_eq_single i] at hi
      · simpa using hi
      · intro j _ hji
        simp [hji]
      · intro hi'
        exact absurd (Finset.mem_univ i) hi'
    intro k
    rcases k with a | ⟨⟨⟩ | i⟩
    · exact hca_zero a
    · exact hbeta0
    · exact hbeta i
  -- Step 2: Spanning family of size (n + 2).choose 2 + (n + 1)
  let κ := Unit ⊕ Fin n ⊕ Sym2 (Fin n) ⊕ Fin n ⊕ Unit
  let quadFn : Sym2 (Fin n) → (E → ℝ) :=
    Sym2.lift ⟨fun i j x => x i * x j, fun i j => by ext x; ring⟩
  let B : κ → (E → ℝ) := fun k =>
    match k with
    | Sum.inl () => fun _ => (1 : ℝ)
    | Sum.inr (Sum.inl i) => fun x => x i
    | Sum.inr (Sum.inr (Sum.inl s)) => quadFn s
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl i))) => fun x => ‖x‖ ^ 2 * x i
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))) => fun x => ‖x‖ ^ 4
  let Bfin : Finset (E → ℝ) := Finset.univ.image B
  let M : Submodule ℝ (E → ℝ) := Submodule.span ℝ (Bfin : Set (E → ℝ))
  have hB_mem : ∀ k : κ, B k ∈ M := fun k =>
    Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem B (Finset.mem_univ k)))
  have hmem_const : (fun _ : E => (1 : ℝ)) ∈ M := hB_mem (Sum.inl ())
  have hmem_lin : ∀ i : Fin n, (fun x : E => x i) ∈ M := fun i =>
    hB_mem (Sum.inr (Sum.inl i))
  have hmem_quad : ∀ i j : Fin n, (fun x : E => x i * x j) ∈ M := fun i j =>
    hB_mem (Sum.inr (Sum.inr (Sum.inl s(i, j))))
  have hmem_cubic : ∀ i : Fin n, (fun x : E => ‖x‖ ^ 2 * x i) ∈ M := fun i =>
    hB_mem (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))
  have hmem_quartic : (fun x : E => ‖x‖ ^ 4) ∈ M :=
    hB_mem (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))
  have hg_mem : ∀ k : ι, g k ∈ M := by
    intro k
    rcases k with a | ⟨⟨⟩ | i⟩
    · -- f a.1 ∈ M
      let c1 : ℝ := ‖a.1‖ ^ 2 - r₁ ^ 2
      let c2 : ℝ := ‖a.1‖ ^ 2 - r₂ ^ 2
      have hdecomp : f a.1 =
          (fun x : E => ‖x‖ ^ 4) +
          (∑ i : Fin n, (-4 * a.1 i) • (fun x : E => ‖x‖ ^ 2 * x i)) +
          (∑ i : Fin n, ∑ j : Fin n, (4 * a.1 i * a.1 j) • (fun x : E => x i * x j)) +
          (∑ i : Fin n, (c1 + c2) • (fun x : E => x i * x i)) +
          (∑ i : Fin n, (-2 * (c1 + c2) * a.1 i) • (fun x : E => x i)) +
          (c1 * c2) • (fun _ : E => (1 : ℝ)) := by
        ext x
        simp only [f, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
        rw [p503_euclidean_sub_norm_sq]
        have hL2 : (∑ i : Fin n, a.1 i * x i) ^ 2 =
            ∑ i : Fin n, ∑ j : Fin n, (a.1 i * a.1 j) * (x i * x j) := by
          rw [sq, Finset.sum_mul]
          congr 1; ext i
          rw [Finset.mul_sum]
          congr 1; ext j
          ring
        have hN2 : ‖x‖ ^ 2 = ∑ i : Fin n, x i * x i := by
          rw [p503_euclidean_norm_sq]
          congr 1; ext i; ring
        have hterm2 : ∑ i : Fin n, -4 * a.1 i * (‖x‖ ^ 2 * x i) =
            -4 * ‖x‖ ^ 2 * ∑ i : Fin n, a.1 i * x i := by
          rw [Finset.mul_sum]
          congr 1; ext i; ring
        have hterm3 : ∑ i : Fin n, ∑ j : Fin n, 4 * a.1 i * a.1 j * (x i * x j) =
            4 * (∑ i : Fin n, a.1 i * x i) ^ 2 := by
          rw [hL2, Finset.mul_sum]
          congr 1; ext i
          rw [Finset.mul_sum]
          congr 1; ext j; ring
        have hterm4 : ∑ i : Fin n, (c1 + c2) * (x i * x i) = (c1 + c2) * ‖x‖ ^ 2 := by
          rw [hN2, Finset.mul_sum]
        have hterm5 : ∑ i : Fin n, -2 * (c1 + c2) * a.1 i * x i =
            -2 * (c1 + c2) * ∑ i : Fin n, a.1 i * x i := by
          rw [Finset.mul_sum]
          congr 1; ext i; ring
        rw [hterm2, hterm3, hterm4, hterm5]
        change (‖x‖ ^ 2 - 2 * (∑ i : Fin n, a.1 i * x i) + ‖a.1‖ ^ 2 - r₁ ^ 2) *
            (‖x‖ ^ 2 - 2 * (∑ i : Fin n, a.1 i * x i) + ‖a.1‖ ^ 2 - r₂ ^ 2) = _
        dsimp only [c1, c2]
        ring
      change f a.1 ∈ M
      rw [hdecomp]
      refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.add_mem _ (Submodule.add_mem _ hmem_quartic ?_) ?_) ?_) ?_) ?_
      · exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (hmem_cubic i))
      · exact Submodule.sum_mem _ (fun i _ => Submodule.sum_mem _ (fun j _ =>
          Submodule.smul_mem _ _ (hmem_quad i j)))
      · exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (hmem_quad i i))
      · exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (hmem_lin i))
      · exact Submodule.smul_mem _ _ hmem_const
    · exact hmem_const
    · exact hmem_lin i
  -- Step 3: Cardinality comparison via finrank of M
  have hfinM : Module.Finite ℝ M :=
    Module.Finite.span_of_finite ℝ (Finset.finite_toSet Bfin)
  let g' : ι → M := fun k => ⟨g k, hg_mem k⟩
  have hli' : LinearIndependent ℝ g' := LinearIndependent.of_comp M.subtype hli
  have hcard_le : Fintype.card ι ≤ Module.finrank ℝ M :=
    hli'.fintype_card_le_finrank
  have hfinrank_le : Module.finrank ℝ M ≤ Fintype.card κ := by
    have h1 : Module.finrank ℝ M ≤ (Bfin : Set (E → ℝ)).toFinset.card :=
      finrank_span_le_card (R := ℝ) (Bfin : Set (E → ℝ))
    have h2 : (Bfin : Set (E → ℝ)).toFinset.card ≤ Fintype.card κ := by
      have htf : (Bfin : Set (E → ℝ)).toFinset = Bfin := by ext; simp
      rw [htf]
      exact Finset.card_image_le.trans (by simp)
    exact le_trans h1 h2
  have hcard_i : Fintype.card ι = S.card + (1 + n) := by
    simp [ι]
  have hcard_k : Fintype.card κ = (n + 2).choose 2 + (n + 1) := by
    simp only [κ, Fintype.card_sum, Fintype.card_unique, Fintype.card_fin, Sym2.card]
    have hchoose : (n + 2).choose 2 = (n + 1).choose 2 + (n + 1) := by
      rw [Nat.choose_succ_succ (n + 1) 1, Nat.choose_one_right]
      ring
    omega
  omega

private lemma p503_two_dist_spherical {n : ℕ} (S : Finset (EuclideanSpace ℝ (Fin n)))
    (hS : p503_IsTwoDist S)
    (hsph : ∃ c : EuclideanSpace ℝ (Fin n), ∃ R : ℝ, 0 < R ∧ ∀ a ∈ S, ‖a - c‖ = R) :
    S.card ≤ (n + 2).choose 2 - 1 := by
  classical
  obtain ⟨r₁, r₂, hr₁, hr₂, hdist⟩ := hS
  obtain ⟨c, R, hR, hnorm_c⟩ := hsph
  let E := EuclideanSpace ℝ (Fin n)
  -- Translate S by -c so every point has norm R
  let S' : Finset E := S.image (fun x => x - c)
  have hcard_eq : S'.card = S.card := by
    apply Finset.card_image_of_injective
    intro x y hxy
    exact sub_left_inj.mp hxy
  have hnorm : ∀ a ∈ S', ‖a‖ = R := by
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨x, hx, rfl⟩
    exact hnorm_c x hx
  have hdist' : ∀ x ∈ S', ∀ y ∈ S', x ≠ y → dist x y = r₁ ∨ dist x y = r₂ := by
    intro x hx y hy hxy
    rcases Finset.mem_image.mp hx with ⟨x₀, hx₀, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨y₀, hy₀, rfl⟩
    have hne : x₀ ≠ y₀ := fun h => hxy (by rw [h])
    have hd := hdist x₀ hx₀ y₀ hy₀ hne
    simpa [dist_eq_norm, sub_sub_sub_cancel_right] using hd
  -- Define polynomials h_a on S'
  let h : ↥S' → (↥S' → ℝ) := fun a x =>
    (2 * R ^ 2 - r₁ ^ 2 - 2 * ∑ i : Fin n, x.1 i * a.1 i) *
    (2 * R ^ 2 - r₂ ^ 2 - 2 * ∑ i : Fin n, x.1 i * a.1 i)
  have hh_eq : ∀ a x : ↥S',
      h a x = (‖x.1 - a.1‖ ^ 2 - r₁ ^ 2) * (‖x.1 - a.1‖ ^ 2 - r₂ ^ 2) := by
    intro a x
    have hsub : ‖x.1 - a.1‖ ^ 2 = 2 * R ^ 2 - 2 * ∑ i : Fin n, x.1 i * a.1 i := by
      rw [norm_sub_sq_real, hnorm x.1 x.2, hnorm a.1 a.2, p503_euclidean_inner]
      ring
    simp only [h, hsub]
    ring
  -- Step 1: Linear independence of h
  have hli : LinearIndependent ℝ h := by
    rw [Fintype.linearIndependent_iff]
    intro coeff hc b
    have hb := congr_fun hc b
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hb
    rw [Finset.sum_eq_single b] at hb
    · rw [hh_eq b b] at hb
      simp only [sub_self, norm_zero, zero_pow two_ne_zero] at hb
      have hr_pos : 0 < r₁ ^ 2 * r₂ ^ 2 := mul_pos (sq_pos_of_pos hr₁) (sq_pos_of_pos hr₂)
      have hb' : coeff b * (r₁ ^ 2 * r₂ ^ 2) = 0 := by linarith
      rcases mul_eq_zero.mp hb' with h0 | h0
      · exact h0
      · linarith
    · intro a _ hab
      rw [hh_eq a b]
      have hne : b.1 ≠ a.1 := fun h => hab (Subtype.ext h.symm)
      have hd := hdist' b.1 b.2 a.1 a.2 hne
      rw [dist_eq_norm] at hd
      rcases hd with h1 | h2
      · rw [h1]; ring
      · rw [h2]; ring
    · intro hb'
      exact absurd (Finset.mem_univ b) hb'
  -- Step 2: Spanning family on S' of size n + (n + 1).choose 2 = (n + 2).choose 2 - 1
  let κ' := Fin n ⊕ Sym2 (Fin n)
  let quadFn' : Sym2 (Fin n) → (↥S' → ℝ) :=
    Sym2.lift ⟨fun i j x => x.1 i * x.1 j, fun i j => by ext x; ring⟩
  let B' : κ' → (↥S' → ℝ) := fun k =>
    match k with
    | Sum.inl i => fun x => x.1 i
    | Sum.inr s => quadFn' s
  let B'fin : Finset (↥S' → ℝ) := Finset.univ.image B'
  let M' : Submodule ℝ (↥S' → ℝ) := Submodule.span ℝ (B'fin : Set (↥S' → ℝ))
  have hB'_mem : ∀ k : κ', B' k ∈ M' := fun k =>
    Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem B' (Finset.mem_univ k)))
  have hmem_lin' : ∀ i : Fin n, (fun x : ↥S' => x.1 i) ∈ M' := fun i =>
    hB'_mem (Sum.inl i)
  have hmem_quad' : ∀ i j : Fin n, (fun x : ↥S' => x.1 i * x.1 j) ∈ M' := fun i j =>
    hB'_mem (Sum.inr s(i, j))
  -- Key spherical relation: constant 1 is in M' because ∑ x_i^2 = R^2 > 0 on S'
  have hmem_const' : (fun _ : ↥S' => (1 : ℝ)) ∈ M' := by
    have hR2 : R ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hR)
    have h1 : (fun _ : ↥S' => (1 : ℝ)) =
        ∑ i : Fin n, (R ^ 2)⁻¹ • (fun x : ↥S' => x.1 i * x.1 i) := by
      ext x
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [← Finset.mul_sum]
      have hx : ∑ i : Fin n, x.1 i * x.1 i = R ^ 2 := by
        have := p503_euclidean_norm_sq x.1
        rw [hnorm x.1 x.2] at this
        simpa [sq] using this.symm
      rw [hx, inv_mul_cancel₀ hR2]
    rw [h1]
    exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (hmem_quad' i i))
  have hh_mem : ∀ a : ↥S', h a ∈ M' := by
    intro a
    let c1 : ℝ := 2 * R ^ 2 - r₁ ^ 2
    let c2 : ℝ := 2 * R ^ 2 - r₂ ^ 2
    have hdecomp : h a =
        (c1 * c2) • (fun _ : ↥S' => (1 : ℝ)) +
        (∑ i : Fin n, (-2 * (c1 + c2) * a.1 i) • (fun x : ↥S' => x.1 i)) +
        (∑ i : Fin n, ∑ j : Fin n, (4 * a.1 i * a.1 j) • (fun x : ↥S' => x.1 i * x.1 j)) := by
      ext x
      simp only [h, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
      have hL2 : (∑ i : Fin n, x.1 i * a.1 i) ^ 2 =
          ∑ i : Fin n, ∑ j : Fin n, (a.1 i * a.1 j) * (x.1 i * x.1 j) := by
        rw [sq, Finset.sum_mul]
        congr 1; ext i
        rw [Finset.mul_sum]
        congr 1; ext j
        ring
      have hterm2 : ∑ i : Fin n, -2 * (c1 + c2) * a.1 i * x.1 i =
          -2 * (c1 + c2) * ∑ i : Fin n, x.1 i * a.1 i := by
        rw [Finset.mul_sum]
        congr 1; ext i; ring
      have hterm3 : ∑ i : Fin n, ∑ j : Fin n, 4 * a.1 i * a.1 j * (x.1 i * x.1 j) =
          4 * (∑ i : Fin n, x.1 i * a.1 i) ^ 2 := by
        rw [hL2, Finset.mul_sum]
        congr 1; ext i
        rw [Finset.mul_sum]
        congr 1; ext j; ring
      rw [hterm2, hterm3]
      dsimp only [c1, c2]
      ring
    rw [hdecomp]
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ hmem_const') ?_) ?_
    · exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (hmem_lin' i))
    · exact Submodule.sum_mem _ (fun i _ => Submodule.sum_mem _ (fun j _ =>
        Submodule.smul_mem _ _ (hmem_quad' i j)))
  -- Step 3: Dimension comparison
  have hfinM' : Module.Finite ℝ M' :=
    Module.Finite.span_of_finite ℝ (Finset.finite_toSet B'fin)
  let h' : ↥S' → M' := fun a => ⟨h a, hh_mem a⟩
  have hli' : LinearIndependent ℝ h' := LinearIndependent.of_comp M'.subtype hli
  have hcard_le : Fintype.card (↥S') ≤ Module.finrank ℝ M' := hli'.fintype_card_le_finrank
  have hfinrank_le : Module.finrank ℝ M' ≤ Fintype.card κ' := by
    have h1 : Module.finrank ℝ M' ≤ (B'fin : Set (↥S' → ℝ)).toFinset.card :=
      finrank_span_le_card (R := ℝ) (B'fin : Set (↥S' → ℝ))
    have h2 : (B'fin : Set (↥S' → ℝ)).toFinset.card ≤ Fintype.card κ' := by
      have htf : (B'fin : Set (↥S' → ℝ)).toFinset = B'fin := by ext; simp
      rw [htf]
      exact Finset.card_image_le.trans (by simp)
    exact le_trans h1 h2
  have hcard_k' : Fintype.card κ' = (n + 2).choose 2 - 1 := by
    simp only [κ', Fintype.card_sum, Fintype.card_fin, Sym2.card]
    have hchoose : (n + 2).choose 2 = (n + 1).choose 2 + (n + 1) := by
      rw [Nat.choose_succ_succ (n + 1) 1, Nat.choose_one_right]
      ring
    omega
  rw [Fintype.card_coe, hcard_eq] at hcard_le
  omega

/- ### Section 3: Gallai's Theorem for rainbow-triangle-free edge-colorings -/

private def p503_NoRainbow {α β : Type*} (V : Finset α) (col : α → α → β) : Prop :=
  ∀ x ∈ V, ∀ y ∈ V, ∀ z ∈ V, x ≠ y → y ≠ z → x ≠ z →
    col x y = col y z ∨ col y z = col z x ∨ col z x = col x y

private structure p503_GallaiPart {α β : Type*} [DecidableEq α]
    (V : Finset α) (col : α → α → β) where
  parts : Finset (Finset α)
  c₁ : β
  c₂ : β
  two_le_card : 2 ≤ parts.card
  nonempty : ∀ X ∈ parts, X.Nonempty
  biUnion_eq : parts.biUnion id = V
  disjoint : ∀ X ∈ parts, ∀ Y ∈ parts, X ≠ Y → Disjoint X Y
  const_between : ∀ X ∈ parts, ∀ Y ∈ parts, X ≠ Y →
    ∀ x₁ ∈ X, ∀ x₂ ∈ X, ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, col x₁ y₁ = col x₂ y₂
  two_colors : ∀ X ∈ parts, ∀ Y ∈ parts, X ≠ Y →
    ∀ x ∈ X, ∀ y ∈ Y, col x y = c₁ ∨ col x y = c₂

private lemma p503_gallai_of_cut {α β : Type*} [DecidableEq α]
    (V : Finset α) (col : α → α → β)
    (hsym : ∀ x y, col x y = col y x)
    (hnr : p503_NoRainbow V col)
    (c₁ c₂ : β) (A : Finset α)
    (hAV : A ⊆ V) (hAne : A.Nonempty) (hBne : (V \ A).Nonempty)
    (hcut : ∀ a ∈ A, ∀ b ∈ V \ A, col a b = c₁ ∨ col a b = c₂) :
    Nonempty (p503_GallaiPart V col) := by
  classical
  let R : α → α → Prop := fun x y =>
    x ∈ V ∧ y ∈ V ∧ x ≠ y ∧ col x y ≠ c₁ ∧ col x y ≠ c₂
  have hR_sym : ∀ {x y}, R x y → R y x := by
    intro x y ⟨hx, hy, hne, h1, h2⟩
    refine ⟨hy, hx, hne.symm, ?_, ?_⟩
    · rwa [hsym]
    · rwa [hsym]
  let E : α → α → Prop := Relation.ReflTransGen R
  have hE_refl : ∀ x, E x x := fun x => Relation.ReflTransGen.refl
  have hE_trans : ∀ {x y z}, E x y → E y z → E x z := fun h1 h2 =>
    Relation.ReflTransGen.trans h1 h2
  have hE_sym : ∀ {x y}, E x y → E y x := by
    intro x y h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
      exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single (hR_sym hstep)) ih
  let cls : α → Finset α := fun x => V.filter (fun y => E x y)
  let P : Finset (Finset α) := V.image cls
  have hcls_eq : ∀ {x y}, E x y → cls x = cls y := by
    intro x y hxy
    ext z
    simp only [cls, Finset.mem_filter]
    exact ⟨fun ⟨hz, hxz⟩ => ⟨hz, hE_trans (hE_sym hxy) hxz⟩,
           fun ⟨hz, hyz⟩ => ⟨hz, hE_trans hxy hyz⟩⟩
  -- Every vertex connected by E to a ∈ A stays in A
  have hE_stay_A : ∀ {x y}, E x y → x ∈ A → y ∈ A := by
    intro x y hxy hxA
    induction hxy with
    | refl => exact hxA
    | @tail u w _ hstep ih =>
      have huA : u ∈ A := ih
      by_contra hwA
      have hwB : w ∈ V \ A := Finset.mem_sdiff.mpr ⟨hstep.2.1, hwA⟩
      rcases hcut u huA w hwB with h1 | h2
      · exact hstep.2.2.2.1 h1
      · exact hstep.2.2.2.2 h2
  have hP_nonempty : ∀ X ∈ P, X.Nonempty := by
    intro X hX
    rcases Finset.mem_image.mp hX with ⟨x, hxV, rfl⟩
    exact ⟨x, Finset.mem_filter.mpr ⟨hxV, hE_refl x⟩⟩
  have hP_biUnion : P.biUnion id = V := by
    ext z
    simp only [Finset.mem_biUnion, id_eq, P, Finset.mem_image]
    constructor
    · rintro ⟨X, ⟨x, _, rfl⟩, hz⟩
      exact (Finset.mem_filter.mp hz).1
    · intro hzV
      exact ⟨cls z, ⟨z, hzV, rfl⟩, Finset.mem_filter.mpr ⟨hzV, hE_refl z⟩⟩
  have hP_disj : ∀ X ∈ P, ∀ Y ∈ P, X ≠ Y → Disjoint X Y := by
    intro X hX Y hY hXY
    rcases Finset.mem_image.mp hX with ⟨x, _, rfl⟩
    rcases Finset.mem_image.mp hY with ⟨y, _, rfl⟩
    rw [Finset.disjoint_left]
    intro z hzX hzY
    have hxz : E x z := (Finset.mem_filter.mp hzX).2
    have hyz : E y z := (Finset.mem_filter.mp hzY).2
    exact hXY (hcls_eq (hE_trans hxz (hE_sym hyz)))
  have hP_card : 2 ≤ P.card := by
    obtain ⟨a, haA⟩ := hAne
    obtain ⟨b, hbB⟩ := hBne
    have haV : a ∈ V := hAV haA
    have hbV : b ∈ V := (Finset.mem_sdiff.mp hbB).1
    have hbA : b ∉ A := (Finset.mem_sdiff.mp hbB).2
    have hne : cls a ≠ cls b := by
      intro heq
      have hb_in : b ∈ cls a := by
        rw [heq]
        exact Finset.mem_filter.mpr ⟨hbV, hE_refl b⟩
      have hab : E a b := (Finset.mem_filter.mp hb_in).2
      exact hbA (hE_stay_A hab haA)
    have hsub : ({cls a, cls b} : Finset (Finset α)) ⊆ P := by
      intro X hX
      simp only [Finset.mem_insert, Finset.mem_singleton] at hX
      rcases hX with rfl | rfl
      · exact Finset.mem_image_of_mem cls haV
      · exact Finset.mem_image_of_mem cls hbV
    have h2 : ({cls a, cls b} : Finset (Finset α)).card = 2 := Finset.card_pair hne
    exact h2 ▸ Finset.card_le_card hsub
  have hP_two_colors : ∀ X ∈ P, ∀ Y ∈ P, X ≠ Y →
      ∀ x ∈ X, ∀ y ∈ Y, col x y = c₁ ∨ col x y = c₂ := by
    intro X hX Y hY hXY x hx y hy
    rcases Finset.mem_image.mp hX with ⟨x₀, _, rfl⟩
    rcases Finset.mem_image.mp hY with ⟨y₀, _, rfl⟩
    have hxV : x ∈ V := (Finset.mem_filter.mp hx).1
    have hyV : y ∈ V := (Finset.mem_filter.mp hy).1
    have hxE : E x₀ x := (Finset.mem_filter.mp hx).2
    have hyE : E y₀ y := (Finset.mem_filter.mp hy).2
    have hne : x ≠ y := by
      intro h
      subst h
      exact hXY (hcls_eq (hE_trans hxE (hE_sym hyE)))
    by_contra hnot
    push Not at hnot
    have hRxy : R x y := ⟨hxV, hyV, hne, hnot.1, hnot.2⟩
    have hExy : E x y := Relation.ReflTransGen.single hRxy
    exact hXY (hcls_eq (hE_trans (hE_trans hxE hExy) (hE_sym hyE)))
  -- One-sided constancy along E-paths
  have hconst_left : ∀ X ∈ P, ∀ Y ∈ P, X ≠ Y →
      ∀ x₁ ∈ X, ∀ x₂ ∈ X, ∀ y ∈ Y, col x₁ y = col x₂ y := by
    intro X hX Y hY hXY x₁ hx₁ x₂ hx₂ y hy
    rcases Finset.mem_image.mp hX with ⟨x₀, _, rfl⟩
    have hx₁E : E x₀ x₁ := (Finset.mem_filter.mp hx₁).2
    have hx₂E : E x₀ x₂ := (Finset.mem_filter.mp hx₂).2
    have hpath : E x₁ x₂ := hE_trans (hE_sym hx₁E) hx₂E
    have hstep_lemma : ∀ {u w}, E x₁ u → R u w → col u y = col w y := by
      intro u w hx₁u hRuw
      have huX : u ∈ cls x₀ := Finset.mem_filter.mpr ⟨hRuw.1, hE_trans hx₁E hx₁u⟩
      have hwX : w ∈ cls x₀ := Finset.mem_filter.mpr
        ⟨hRuw.2.1, hE_trans (hE_trans hx₁E hx₁u) (Relation.ReflTransGen.single hRuw)⟩
      have hyV : y ∈ V := by
        rcases Finset.mem_image.mp hY with ⟨y₀, _, rfl⟩
        exact (Finset.mem_filter.mp hy).1
      have hdisj := hP_disj (cls x₀) hX Y hY hXY
      have huy : u ≠ y := fun h => Finset.disjoint_left.mp hdisj huX (h ▸ hy)
      have hwy : w ≠ y := fun h => Finset.disjoint_left.mp hdisj hwX (h ▸ hy)
      have hc_uy := hP_two_colors (cls x₀) hX Y hY hXY u huX y hy
      have hc_wy := hP_two_colors (cls x₀) hX Y hY hXY w hwX y hy
      have htri := hnr u hRuw.1 w hRuw.2.1 y hyV hRuw.2.2.1 hwy huy
      rcases htri with h1 | h2 | h3
      · exfalso
        rcases hc_wy with hc1 | hc2
        · exact hRuw.2.2.2.1 (h1.trans hc1)
        · exact hRuw.2.2.2.2 (h1.trans hc2)
      · rw [hsym y u] at h2
        exact h2.symm
      · exfalso
        rw [hsym y u] at h3
        rcases hc_uy with hc1 | hc2
        · exact hRuw.2.2.2.1 (h3.symm.trans hc1)
        · exact hRuw.2.2.2.2 (h3.symm.trans hc2)
    clear hx₂ hx₂E
    induction hpath with
    | refl => rfl
    | @tail u w hpath_u hRuw ih =>
      exact ih.trans (hstep_lemma hpath_u hRuw)
  have hP_const : ∀ X ∈ P, ∀ Y ∈ P, X ≠ Y →
      ∀ x₁ ∈ X, ∀ x₂ ∈ X, ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, col x₁ y₁ = col x₂ y₂ := by
    intro X hX Y hY hXY x₁ hx₁ x₂ hx₂ y₁ hy₁ y₂ hy₂
    calc
      col x₁ y₁ = col x₂ y₁ := hconst_left X hX Y hY hXY x₁ hx₁ x₂ hx₂ y₁ hy₁
      _ = col y₁ x₂ := hsym x₂ y₁
      _ = col y₂ x₂ := hconst_left Y hY X hX hXY.symm y₁ hy₁ y₂ hy₂ x₂ hx₂
      _ = col x₂ y₂ := hsym y₂ x₂
  exact ⟨⟨P, c₁, c₂, hP_card, hP_nonempty, hP_biUnion, hP_disj, hP_const, hP_two_colors⟩⟩

private lemma p503_gallai {α β : Type*} [DecidableEq α]
    (V : Finset α) (col : α → α → β)
    (hsym : ∀ x y, col x y = col y x)
    (hnr : p503_NoRainbow V col)
    (hcard : 2 ≤ V.card) :
    Nonempty (p503_GallaiPart V col) := by
  classical
  induction hN : V.card using Nat.strong_induction_on generalizing V with
  | _ N ih =>
    by_cases h2 : N = 2
    · subst h2
      obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hN
      refine p503_gallai_of_cut {u, v} col hsym hnr (col u v) (col u v) {u} ?_ ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_singleton] at hx
        simp [hx]
      · exact ⟨u, Finset.mem_singleton_self u⟩
      · refine ⟨v, Finset.mem_sdiff.mpr ⟨by simp, by simp [huv.symm]⟩⟩
      · intro a ha b hb
        simp only [Finset.mem_singleton] at ha
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hb
        have hbv : b = v := by
          rcases hb.1 with rfl | rfl
          · exact absurd rfl hb.2
          · rfl
        rw [ha, hbv]
        exact Or.inl rfl
    · have hge3 : 3 ≤ N := by omega
      have hVne : V.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨v, hvV⟩ := hVne
      let V' : Finset α := V.erase v
      have hV'card : V'.card = N - 1 := by
        rw [Finset.card_erase_of_mem hvV, hN]
      have hV'lt : V'.card < N := by omega
      have hV'ge2 : 2 ≤ V'.card := by omega
      have hV'nr : p503_NoRainbow V' col := by
        intro x hx y hy z hz hxy hyz hxz
        exact hnr x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy)
          z (Finset.mem_of_mem_erase hz) hxy hyz hxz
      obtain ⟨Q⟩ := ih V'.card hV'lt V' hV'nr hV'ge2 rfl
      -- Case 1: all edges from v to V' use Q.c₁ or Q.c₂
      by_cases hcase1 : ∀ x ∈ V', col v x = Q.c₁ ∨ col v x = Q.c₂
      · refine p503_gallai_of_cut V col hsym hnr Q.c₁ Q.c₂ {v} ?_ ?_ ?_ ?_
        · exact Finset.singleton_subset_iff.mpr hvV
        · exact Finset.singleton_nonempty v
        · have hsub : V \ {v} = V' := by
            ext x; simp [V', and_comm]
          rw [hsub]
          exact Finset.card_pos.mp (by omega)
        · intro a ha b hb
          have hav : a = v := Finset.mem_singleton.mp ha
          have hbV' : b ∈ V' := by
            rw [Finset.mem_sdiff, Finset.mem_singleton] at hb
            exact Finset.mem_erase.mpr ⟨hb.2, hb.1⟩
          rw [hav]
          exact hcase1 b hbV'
      · -- Case 2: some x₀ ∈ V' has color c₃ ∉ {Q.c₁, Q.c₂}
        push Not at hcase1
        obtain ⟨x₀, hx₀V', hx₀c1, hx₀c2⟩ := hcase1
        let c₃ : β := col v x₀
        let SQ : Finset (Finset α) := Q.parts.filter (fun X => ∃ x ∈ X, col v x = c₃)
        -- Find the part X₀ containing x₀
        have hx₀_biU : x₀ ∈ Q.parts.biUnion id := by rw [Q.biUnion_eq]; exact hx₀V'
        obtain ⟨X₀, hX₀Q, hx₀X₀⟩ := Finset.mem_biUnion.mp hx₀_biU
        have hX₀SQ : X₀ ∈ SQ :=
          Finset.mem_filter.mpr ⟨hX₀Q, ⟨x₀, hx₀X₀, rfl⟩⟩
        -- Subcase 2a: SQ ≠ Q.parts
        by_cases hSQ : SQ ≠ Q.parts
        · have hexZ : ∃ Z ∈ Q.parts, Z ∉ SQ := by
            by_contra hall
            push Not at hall
            apply hSQ
            ext Z
            simp only [SQ, Finset.mem_filter]
            exact ⟨fun h => h.1, fun h => by
              have := hall Z h
              exact (Finset.mem_filter.mp this)⟩
          obtain ⟨Z₀, hZ₀Q, hZ₀nSQ⟩ := hexZ
          let U : Finset α := insert v (SQ.biUnion id)
          have hUV : U ⊆ V := by
            intro u hu
            rcases Finset.mem_insert.mp hu with rfl | hu'
            · exact hvV
            · obtain ⟨X, hXSQ, huX⟩ := Finset.mem_biUnion.mp hu'
              have hXQ : X ∈ Q.parts := (Finset.mem_filter.mp hXSQ).1
              have huV' : u ∈ V' := by
                rw [← Q.biUnion_eq]
                exact Finset.mem_biUnion.mpr ⟨X, hXQ, huX⟩
              exact Finset.mem_of_mem_erase huV'
          have hUne : U.Nonempty := ⟨v, Finset.mem_insert_self v _⟩
          have hVminusU_ne : (V \ U).Nonempty := by
            obtain ⟨z₀, hz₀Z₀⟩ := Q.nonempty Z₀ hZ₀Q
            have hz₀V' : z₀ ∈ V' := by
              rw [← Q.biUnion_eq]
              exact Finset.mem_biUnion.mpr ⟨Z₀, hZ₀Q, show z₀ ∈ id Z₀ from hz₀Z₀⟩
            refine ⟨z₀, Finset.mem_sdiff.mpr ⟨Finset.mem_of_mem_erase hz₀V', ?_⟩⟩
            intro hz₀U
            rcases Finset.mem_insert.mp hz₀U with hzv | hz₀'
            · exact (Finset.mem_erase.mp hz₀V').1 hzv
            · obtain ⟨X, hXSQ, hz₀X⟩ := Finset.mem_biUnion.mp hz₀'
              have hXQ : X ∈ Q.parts := (Finset.mem_filter.mp hXSQ).1
              have hXZ : X ≠ Z₀ := fun h => hZ₀nSQ (h ▸ hXSQ)
              exact Finset.disjoint_left.mp (Q.disjoint X hXQ Z₀ hZ₀Q hXZ) hz₀X hz₀Z₀
          refine p503_gallai_of_cut V col hsym hnr Q.c₁ Q.c₂ U hUV hUne hVminusU_ne ?_
          intro a haU b hbVU
          have hbV : b ∈ V := (Finset.mem_sdiff.mp hbVU).1
          have hbU : b ∉ U := (Finset.mem_sdiff.mp hbVU).2
          have hbv : b ≠ v := fun h => hbU (h ▸ Finset.mem_insert_self v _)
          have hbV' : b ∈ V' := Finset.mem_erase.mpr ⟨hbv, hbV⟩
          obtain ⟨Z, hZQ, hbZ⟩ := Finset.mem_biUnion.mp (Q.biUnion_eq ▸ hbV')
          have hZnSQ : Z ∉ SQ := by
            intro hZSQ
            exact hbU (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨Z, hZSQ, hbZ⟩))
          rcases Finset.mem_insert.mp haU with hav | ha'
          · -- a = v
            rw [hav]
            have hvb_ne_c3 : col v b ≠ c₃ := fun h =>
              hZnSQ (Finset.mem_filter.mpr ⟨hZQ, ⟨b, hbZ, h⟩⟩)
            have hX₀Z : X₀ ≠ Z := fun h => hZnSQ (h ▸ hX₀SQ)
            have hx₀b_cols : col x₀ b = Q.c₁ ∨ col x₀ b = Q.c₂ :=
              Q.two_colors X₀ hX₀Q Z hZQ hX₀Z x₀ hx₀X₀ b hbZ
            have hvx₀ : v ≠ x₀ := (Finset.mem_erase.mp hx₀V').1.symm
            have hx₀b : x₀ ≠ b := fun h =>
              Finset.disjoint_left.mp (Q.disjoint X₀ hX₀Q Z hZQ hX₀Z) hx₀X₀ (h ▸ hbZ)
            have htri := hnr v hvV x₀ (Finset.mem_of_mem_erase hx₀V') b hbV
              hvx₀ hx₀b hbv.symm
            rcases htri with h1 | h2 | h3
            · exfalso
              rcases hx₀b_cols with hc1 | hc2
              · exact hx₀c1 (h1.trans hc1)
              · exact hx₀c2 (h1.trans hc2)
            · rw [hsym b v] at h2
              rw [← h2]
              exact hx₀b_cols
            · rw [hsym b v] at h3
              exact absurd h3 hvb_ne_c3
          · -- a ∈ X for some X ∈ SQ
            obtain ⟨X, hXSQ, haX⟩ := Finset.mem_biUnion.mp ha'
            have hXQ : X ∈ Q.parts := (Finset.mem_filter.mp hXSQ).1
            have hXZ : X ≠ Z := fun h => hZnSQ (h ▸ hXSQ)
            exact Q.two_colors X hXQ Z hZQ hXZ a haX b hbZ
        · -- Subcase 2b: SQ = Q.parts, i.e., every part in Q has a c₃-neighbor of v
          push Not at hSQ
          have hallSQ : ∀ X ∈ Q.parts, ∃ x ∈ X, col v x = c₃ := by
            intro X hXQ
            have hXSQ : X ∈ SQ := hSQ ▸ hXQ
            exact (Finset.mem_filter.mp hXSQ).2
          by_cases hall_c3 : ∀ z ∈ V', col v z = c₃
          · refine p503_gallai_of_cut V col hsym hnr c₃ c₃ {v}
              (Finset.singleton_subset_iff.mpr hvV)
              (Finset.singleton_nonempty v) ?_ ?_
            · have hsub : V \ {v} = V' := by ext x; simp [V', and_comm]
              rw [hsub]
              exact Finset.card_pos.mp (by omega)
            · intro a ha b hb
              have hav : a = v := Finset.mem_singleton.mp ha
              have hbV' : b ∈ V' := by
                rw [Finset.mem_sdiff, Finset.mem_singleton] at hb
                exact Finset.mem_erase.mpr ⟨hb.2, hb.1⟩
              rw [hav]
              exact Or.inl (hall_c3 b hbV')
          · push Not at hall_c3
            obtain ⟨z₀, hz₀V', hz₀_ne⟩ := hall_c3
            let c : β := col v z₀
            have hc_ne_c3 : c ≠ c₃ := hz₀_ne
            obtain ⟨X, hXQ, hz₀X⟩ := Finset.mem_biUnion.mp (Q.biUnion_eq ▸ hz₀V')
            -- Claim 1: every edge between X and any Y ∈ Q \ {X} has color c
            have hclaim1 : ∀ Y ∈ Q.parts, Y ≠ X → ∀ x ∈ X, ∀ y ∈ Y, col x y = c := by
              intro Y hYQ hYX x hxX y hyY
              obtain ⟨y₀, hy₀Y, hvy₀⟩ := hallSQ Y hYQ
              have hy₀V' : y₀ ∈ V' := by
                rw [← Q.biUnion_eq]
                exact Finset.mem_biUnion.mpr ⟨Y, hYQ, show y₀ ∈ id Y from hy₀Y⟩
              have hvz₀ : v ≠ z₀ := (Finset.mem_erase.mp hz₀V').1.symm
              have hvy₀_ne : v ≠ y₀ := (Finset.mem_erase.mp hy₀V').1.symm
              have hz₀y₀ : z₀ ≠ y₀ := fun h =>
                Finset.disjoint_left.mp (Q.disjoint X hXQ Y hYQ hYX.symm) hz₀X (h ▸ hy₀Y)
              have hz₀y₀_cols : col z₀ y₀ = Q.c₁ ∨ col z₀ y₀ = Q.c₂ :=
                Q.two_colors X hXQ Y hYQ hYX.symm z₀ hz₀X y₀ hy₀Y
              have htri := hnr v hvV z₀ (Finset.mem_of_mem_erase hz₀V')
                y₀ (Finset.mem_of_mem_erase hy₀V') hvz₀ hz₀y₀ hvy₀_ne
              have hcol_z₀y₀ : col z₀ y₀ = c := by
                rcases htri with h1 | h2 | h3
                · exact h1.symm
                · exfalso
                  rw [hsym y₀ v] at h2
                  rcases hz₀y₀_cols with hc1 | hc2
                  · exact hx₀c1 ((h2.symm.trans hc1).symm.trans hvy₀).symm
                  · exact hx₀c2 ((h2.symm.trans hc2).symm.trans hvy₀).symm
                · exfalso
                  rw [hsym y₀ v] at h3
                  exact hc_ne_c3 (h3.symm.trans hvy₀)
              rw [Q.const_between X hXQ Y hYQ hYX.symm x hxX z₀ hz₀X y hyY y₀ hy₀Y]
              exact hcol_z₀y₀
            -- Claim 2: every edge from v to V' has color c₃ or c
            have hclaim2 : ∀ u ∈ V', col v u = c₃ ∨ col v u = c := by
              intro u huV'
              obtain ⟨Y, hYQ, huY⟩ := Finset.mem_biUnion.mp (Q.biUnion_eq ▸ huV')
              have hvu : v ≠ u := (Finset.mem_erase.mp huV').1.symm
              by_cases hYX : Y = X
              · subst hYX
                -- Pick another part Y' ∈ Q with Y' ≠ X
                have hexY' : ∃ Y' ∈ Q.parts, Y' ≠ Y := by
                  have hlt : 1 < Q.parts.card := by have := Q.two_le_card; omega
                  obtain ⟨A1, hA1, A2, hA2, hne⟩ := Finset.one_lt_card.mp hlt
                  by_cases h1 : A1 = Y
                  · exact ⟨A2, hA2, h1 ▸ hne.symm⟩
                  · exact ⟨A1, hA1, h1⟩
                obtain ⟨Y', hY'Q, hY'Y⟩ := hexY'
                obtain ⟨y₁, hy₁Y', hvy₁⟩ := hallSQ Y' hY'Q
                have hy₁V' : y₁ ∈ V' := by
                  rw [← Q.biUnion_eq]
                  exact Finset.mem_biUnion.mpr ⟨Y', hY'Q, show y₁ ∈ id Y' from hy₁Y'⟩
                have hvy₁_ne : v ≠ y₁ := (Finset.mem_erase.mp hy₁V').1.symm
                have huy₁ : u ≠ y₁ := fun h =>
                  Finset.disjoint_left.mp (Q.disjoint Y hYQ Y' hY'Q hY'Y.symm) huY (h ▸ hy₁Y')
                have hcuy₁ : col u y₁ = c := hclaim1 Y' hY'Q hY'Y u huY y₁ hy₁Y'
                have htri := hnr v hvV u (Finset.mem_of_mem_erase huV')
                  y₁ (Finset.mem_of_mem_erase hy₁V') hvu huy₁ hvy₁_ne
                rcases htri with h1 | h2 | h3
                · exact Or.inr (h1.trans hcuy₁)
                · exfalso
                  rw [hsym y₁ v, hvy₁, hcuy₁] at h2
                  exact hc_ne_c3 h2
                · rw [hsym y₁ v, hvy₁] at h3
                  exact Or.inl h3.symm
              · obtain ⟨x₁, hx₁X, hvx₁⟩ := hallSQ X hXQ
                have hx₁V' : x₁ ∈ V' := by
                  rw [← Q.biUnion_eq]
                  exact Finset.mem_biUnion.mpr ⟨X, hXQ, show x₁ ∈ id X from hx₁X⟩
                have hvx₁_ne : v ≠ x₁ := (Finset.mem_erase.mp hx₁V').1.symm
                have hx₁u : x₁ ≠ u := fun h =>
                  Finset.disjoint_left.mp (Q.disjoint X hXQ Y hYQ (Ne.symm hYX)) hx₁X (h ▸ huY)
                have hcx₁u : col x₁ u = c := hclaim1 Y hYQ hYX x₁ hx₁X u huY
                have htri := hnr v hvV x₁ (Finset.mem_of_mem_erase hx₁V')
                  u (Finset.mem_of_mem_erase huV') hvx₁_ne hx₁u hvu
                rcases htri with h1 | h2 | h3
                · exfalso
                  rw [hvx₁, hcx₁u] at h1
                  exact hc_ne_c3 h1.symm
                · rw [hsym u v, hcx₁u] at h2
                  exact Or.inr h2.symm
                · rw [hsym u v, hvx₁] at h3
                  exact Or.inl h3
            refine p503_gallai_of_cut V col hsym hnr c₃ c {v}
              (Finset.singleton_subset_iff.mpr hvV)
              (Finset.singleton_nonempty v) ?_ ?_
            · have hsub : V \ {v} = V' := by ext x; simp [V', and_comm]
              rw [hsub]
              exact Finset.card_pos.mp (by omega)
            · intro a ha b hb
              have hav : a = v := Finset.mem_singleton.mp ha
              have hbV' : b ∈ V' := by
                rw [Finset.mem_sdiff, Finset.mem_singleton] at hb
                exact Finset.mem_erase.mpr ⟨hb.2, hb.1⟩
              rw [hav]
              exact hclaim2 b hbV'

/- ### Section 4: Subspace orthogonality, sphere projection, and main induction -/

private def p503_IsIsoscelesFinset {n : ℕ} (S : Finset (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ y → y ≠ z → x ≠ z →
    dist x y = dist y z ∨ dist y z = dist z x ∨ dist z x = dist x y

private lemma p503_inner_sub_eq_zero_of_dist_eq {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x x' y y' : E} (h1 : ‖x - y‖ = ‖x' - y‖) (h2 : ‖x - y'‖ = ‖x' - y'‖) :
    ⟪x - x', y - y'⟫ = 0 := by
  have h1sq : ‖x - y‖ ^ 2 = ‖x' - y‖ ^ 2 := by rw [h1]
  have h2sq : ‖x - y'‖ ^ 2 = ‖x' - y'‖ ^ 2 := by rw [h2]
  rw [norm_sub_sq_real, norm_sub_sq_real] at h1sq h2sq
  rw [inner_sub_left, inner_sub_right, inner_sub_right]
  linarith

private lemma p503_finrank_iSup_of_pairwise_ortho {ι : Type*} [DecidableEq ι]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (s : Finset ι) (V : ι → Submodule ℝ E)
    (hortho : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ u ∈ V i, ∀ w ∈ V j, ⟪u, w⟫ = 0) :
    Module.finrank ℝ (⨆ i ∈ s, V i : Submodule ℝ E) = ∑ i ∈ s, Module.finrank ℝ (V i) := by
  induction s using Finset.induction with
  | empty => simp
  | insert a t ha ih =>
    have hsup : (⨆ i ∈ insert a t, V i : Submodule ℝ E) = V a ⊔ (⨆ i ∈ t, V i) := by
      simp [Finset.mem_insert, iSup_or, iSup_sup_eq]
    have hortho_t : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → ∀ u ∈ V i, ∀ w ∈ V j, ⟪u, w⟫ = 0 := by
      intro i hi j hj hij u hu w hw
      exact hortho i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij u hu w hw
    have hle_perp : (⨆ i ∈ t, V i : Submodule ℝ E) ≤ (V a)ᗮ := by
      refine iSup₂_le ?_
      intro i hi w hw u hu
      have hai : a ≠ i := fun h => ha (h ▸ hi)
      exact hortho a (Finset.mem_insert_self a t) i (Finset.mem_insert_of_mem hi) hai u hu w hw
    have hinf_bot : V a ⊓ (⨆ i ∈ t, V i : Submodule ℝ E) = ⊥ := by
      rw [eq_bot_iff]
      intro u hu
      have hu1 : u ∈ V a := hu.1
      have hu2 : u ∈ (V a)ᗮ := hle_perp hu.2
      have h0 : ⟪u, u⟫ = 0 := hu2 u hu1
      exact (Submodule.mem_bot ℝ).mpr (inner_self_eq_zero.mp h0)
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq (V a) (⨆ i ∈ t, V i)
    rw [hinf_bot, finrank_bot, add_zero] at hadd
    rw [hsup, hadd, Finset.sum_insert ha, ih hortho_t]

private lemma p503_embed_subspace {n : ℕ}
    (X : Finset (EuclideanSpace ℝ (Fin n)))
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (x₀ : EuclideanSpace ℝ (Fin n))
    (hXV : ∀ x ∈ X, x - x₀ ∈ V) :
    ∃ (X' : Finset (EuclideanSpace ℝ (Fin (Module.finrank ℝ V)))),
      X'.card = X.card ∧
      (p503_IsIsoscelesFinset X → p503_IsIsoscelesFinset X') ∧
      (p503_IsTwoDist X → p503_IsTwoDist X') ∧
      (2 ≤ X.card →
        (∃ c : EuclideanSpace ℝ (Fin n), ∃ R : ℝ, ∀ x ∈ X, ‖x - c‖ = R) →
        ∃ c' : EuclideanSpace ℝ (Fin (Module.finrank ℝ V)), ∃ R' : ℝ,
          0 < R' ∧ ∀ u ∈ X', ‖u - c'‖ = R') := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  let d := Module.finrank ℝ V
  let φ : V ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) := (stdOrthonormalBasis ℝ V).repr
  let proj : E → EuclideanSpace ℝ (Fin d) := fun x =>
    if hx : x - x₀ ∈ V then φ ⟨x - x₀, hx⟩ else 0
  have hdist_proj : ∀ x ∈ X, ∀ y ∈ X, dist (proj x) (proj y) = dist x y := by
    intro x hx y hy
    simp only [proj, hXV x hx, hXV y hy, dite_true, dist_eq_norm]
    rw [← map_sub, φ.norm_map]
    change ‖(x - x₀) - (y - x₀)‖ = ‖x - y‖
    rw [sub_sub_sub_cancel_right]
  have hinj : Set.InjOn proj (X : Set E) := by
    intro x hx y hy hxy
    have h0 : dist x y = 0 := by
      rw [← hdist_proj x hx y hy, hxy, dist_self]
    exact dist_eq_zero.mp h0
  let X' : Finset (EuclideanSpace ℝ (Fin d)) := X.image proj
  refine ⟨X', Finset.card_image_of_injOn hinj, ?_, ?_, ?_⟩
  · -- Preserves IsIsoscelesFinset
    intro hiso u hu v hv w hw huv hvw huw
    rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨y, hy, rfl⟩
    rcases Finset.mem_image.mp hw with ⟨z, hz, rfl⟩
    have hxy : x ≠ y := fun h => huv (by rw [h])
    have hyz : y ≠ z := fun h => hvw (by rw [h])
    have hxz : x ≠ z := fun h => huw (by rw [h])
    rw [hdist_proj x hx y hy, hdist_proj y hy z hz, hdist_proj z hz x hx]
    exact hiso x hx y hy z hz hxy hyz hxz
  · -- Preserves IsTwoDist
    rintro ⟨r₁, r₂, hr₁, hr₂, hd⟩
    refine ⟨r₁, r₂, hr₁, hr₂, ?_⟩
    intro u hu v hv huv
    rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨y, hy, rfl⟩
    have hxy : x ≠ y := fun h => huv (by rw [h])
    rw [hdist_proj x hx y hy]
    exact hd x hx y hy hxy
  · -- Projects sphere onto positive-radius sphere when 2 ≤ X.card
    rintro hcard2 ⟨c, R, hR⟩
    let p : E := V.starProjection (c - x₀)
    have hpV : p ∈ V := V.starProjection_apply_mem (c - x₀)
    let pV : V := ⟨p, hpV⟩
    have hpyth : ∀ (x : E) (hx : x ∈ X),
        ‖(⟨x - x₀, hXV x hx⟩ : V) - pV‖ ^ 2 + ‖(c - x₀) - p‖ ^ 2 = R ^ 2 := by
      intro x hx
      have horth : ⟪(c - x₀) - p, (x - x₀) - p⟫ = 0 :=
        V.starProjection_inner_eq_zero (c - x₀) ((x - x₀) - p) (V.sub_mem (hXV x hx) hpV)
      have hsub_eq : x - c = ((x - x₀) - p) - ((c - x₀) - p) := by abel
      have hsq : ‖x - c‖ ^ 2 = ‖(x - x₀) - p‖ ^ 2 + ‖(c - x₀) - p‖ ^ 2 := by
        rw [hsub_eq, norm_sub_sq_real, real_inner_comm, horth]
        ring
      rw [hR x hx] at hsq
      have hcoe : ‖(⟨x - x₀, hXV x hx⟩ : V) - pV‖ = ‖(x - x₀) - p‖ := rfl
      rw [hcoe]
      linarith
    obtain ⟨x₁, hx₁, x₂, hx₂, hx₁₂⟩ := Finset.one_lt_card.mp (by omega : 1 < X.card)
    let R' : ℝ := ‖(⟨x₁ - x₀, hXV x₁ hx₁⟩ : V) - pV‖
    have hR'_eq : ∀ (x : E) (hx : x ∈ X), ‖(⟨x - x₀, hXV x hx⟩ : V) - pV‖ = R' := by
      intro x hx
      have hsq1 := hpyth x hx
      have hsq2 := hpyth x₁ hx₁
      have hsq_eq : ‖(⟨x - x₀, hXV x hx⟩ : V) - pV‖ ^ 2 = R' ^ 2 := by
        dsimp only [R']; linarith
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq_eq
    have hR'_pos : 0 < R' := by
      by_contra hle
      have h0 : R' = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg _)
      have h1 : (⟨x₁ - x₀, hXV x₁ hx₁⟩ : V) - pV = 0 :=
        norm_eq_zero.mp (by rw [hR'_eq x₁ hx₁, h0])
      have h2 : (⟨x₂ - x₀, hXV x₂ hx₂⟩ : V) - pV = 0 :=
        norm_eq_zero.mp (by rw [hR'_eq x₂ hx₂, h0])
      have hv1 : x₁ - x₀ = p := sub_eq_zero.mp (congr_arg Subtype.val h1)
      have hv2 : x₂ - x₀ = p := sub_eq_zero.mp (congr_arg Subtype.val h2)
      exact hx₁₂ (sub_left_inj.mp (hv1.trans hv2.symm))
    refine ⟨φ pV, R', hR'_pos, ?_⟩
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
    simp only [proj, hXV x hx, dite_true]
    rw [← map_sub, φ.norm_map]
    exact hR'_eq x hx

private lemma p503_apply_ih_eq_dim {m n k : ℕ} (h : m = n)
    (ih : ∀ m' < k, ∀ (A : Finset (EuclideanSpace ℝ (Fin n))),
      A.card = m' → p503_IsIsoscelesFinset A →
      A.card ≤ (n + 2).choose 2 ∧
      ((∃ c : EuclideanSpace ℝ (Fin n), ∃ R : ℝ, 0 < R ∧ ∀ x ∈ A, ‖x - c‖ = R) →
        A.card ≤ (n + 2).choose 2 - 1))
    (X' : Finset (EuclideanSpace ℝ (Fin m)))
    (hlt : X'.card < k) (hiso : p503_IsIsoscelesFinset X')
    (hsph : ∃ c' : EuclideanSpace ℝ (Fin m), ∃ R' : ℝ, 0 < R' ∧ ∀ u ∈ X', ‖u - c'‖ = R') :
    X'.card ≤ p503_fBound m := by
  subst h
  exact (ih X'.card hlt X' rfl hiso).2 hsph

private lemma p503_main_ind (n : ℕ) :
    ∀ (k : ℕ) (A : Finset (EuclideanSpace ℝ (Fin n))),
      A.card = k →
      p503_IsIsoscelesFinset A →
      A.card ≤ (n + 2).choose 2 ∧
      ((∃ c : EuclideanSpace ℝ (Fin n), ∃ R : ℝ, 0 < R ∧ ∀ x ∈ A, ‖x - c‖ = R) →
        A.card ≤ (n + 2).choose 2 - 1) := by
  induction n using Nat.strong_induction_on with
  | _ n ih_n =>
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih_k =>
      intro A hcard hiso
      -- Base case: A.card ≤ 1
      by_cases hle1 : A.card ≤ 1
      · constructor
        · have h1 : 1 ≤ (n + 2).choose 2 := by
            rw [p503_choose_two_eq_fBound_add_one]; omega
          omega
        · rintro ⟨c, R, hR, hnorm⟩
          by_cases hn0 : n = 0
          · subst hn0
            have hAempty : A = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]
              intro x hx
              have hxc : x - c = 0 := by ext i; exact Fin.elim0 i
              have := hnorm x hx
              rw [hxc, norm_zero] at this
              linarith
            simp [hAempty]
          · have hd1 : 1 ≤ p503_fBound n := p503_one_le_fBound_of_pos (Nat.pos_of_ne_zero hn0)
            change A.card ≤ p503_fBound n
            omega
      -- Main case: 2 ≤ A.card
      have hge2 : 2 ≤ A.card := by omega
      let E := EuclideanSpace ℝ (Fin n)
      -- Apply Gallai's theorem to A colored by dist
      obtain ⟨P⟩ := p503_gallai A (fun x y => dist x y) dist_comm hiso hge2
      -- Upgrade P.c₁, P.c₂ to strictly positive radii r₁, r₂
      have hex_pos : 0 < P.c₁ ∨ 0 < P.c₂ := by
        have hP2 : 1 < P.parts.card := by have := P.two_le_card; omega
        obtain ⟨X₁, hX₁, X₂, hX₂, hne⟩ := Finset.one_lt_card.mp hP2
        obtain ⟨x₁, hx₁⟩ := P.nonempty X₁ hX₁
        obtain ⟨x₂, hx₂⟩ := P.nonempty X₂ hX₂
        have hx12 : x₁ ≠ x₂ := fun h =>
          Finset.disjoint_left.mp (P.disjoint X₁ hX₁ X₂ hX₂ hne) hx₁ (h ▸ hx₂)
        have hpos : 0 < dist x₁ x₂ := dist_pos.mpr hx12
        rcases P.two_colors X₁ hX₁ X₂ hX₂ hne x₁ hx₁ x₂ hx₂ with hc1 | hc2
        · exact Or.inl (hc1 ▸ hpos)
        · exact Or.inr (hc2 ▸ hpos)
      let r₁ : ℝ := if 0 < P.c₁ then P.c₁ else P.c₂
      let r₂ : ℝ := if 0 < P.c₂ then P.c₂ else P.c₁
      have hr₁ : 0 < r₁ := by
        dsimp only [r₁]; split_ifs with h
        · exact h
        · exact hex_pos.resolve_left h
      have hr₂ : 0 < r₂ := by
        dsimp only [r₂]; split_ifs with h
        · exact h
        · exact hex_pos.resolve_right h
      have htwo_pos : ∀ X ∈ P.parts, ∀ Y ∈ P.parts, X ≠ Y →
          ∀ x ∈ X, ∀ y ∈ Y, dist x y = r₁ ∨ dist x y = r₂ := by
        intro X hX Y hY hXY x hx y hy
        have hxy : x ≠ y := fun h =>
          Finset.disjoint_left.mp (P.disjoint X hX Y hY hXY) hx (h ▸ hy)
        have hpos : 0 < dist x y := dist_pos.mpr hxy
        rcases P.two_colors X hX Y hY hXY x hx y hy with h1 | h2
        · left
          dsimp only [r₁]
          rw [if_pos (h1 ▸ hpos)]
          exact h1
        · right
          dsimp only [r₂]
          rw [if_pos (h2 ▸ hpos)]
          exact h2
      -- Split parts into Big (card ≥ 2) and Small (card = 1)
      let Big : Finset (Finset E) := P.parts.filter (fun X => 2 ≤ X.card)
      let Small : Finset (Finset E) := P.parts.filter (fun X => ¬ 2 ≤ X.card)
      let Y : Finset E := Small.biUnion id
      have hA_card_split : A.card = (∑ X ∈ Big, X.card) + Y.card := by
        have hA_sum : A.card = ∑ X ∈ P.parts, X.card := by
          have h1 := Finset.card_biUnion (s := P.parts) (t := id)
            (fun X hX Y hY hXY => P.disjoint X hX Y hY hXY)
          simpa [P.biUnion_eq] using h1
        have hY_sum : Y.card = ∑ X ∈ Small, X.card := by
          exact Finset.card_biUnion (fun X hX Y hY hXY =>
            P.disjoint X (Finset.mem_filter.mp hX).1 Y (Finset.mem_filter.mp hY).1 hXY)
        rw [hA_sum, hY_sum]
        exact (Finset.sum_filter_add_sum_filter_not P.parts (fun X => 2 ≤ X.card)
          (fun X => X.card)).symm
      have hY_two_dist : p503_IsTwoDist Y := by
        refine ⟨r₁, r₂, hr₁, hr₂, ?_⟩
        intro y₁ hy₁ y₂ hy₂ hne
        obtain ⟨Z₁, hZ₁S, hy₁Z₁⟩ := Finset.mem_biUnion.mp hy₁
        obtain ⟨Z₂, hZ₂S, hy₂Z₂⟩ := Finset.mem_biUnion.mp hy₂
        have hZ₁P : Z₁ ∈ P.parts := (Finset.mem_filter.mp hZ₁S).1
        have hZ₂P : Z₂ ∈ P.parts := (Finset.mem_filter.mp hZ₂S).1
        have hZ₁lt : Z₁.card < 2 := Nat.lt_of_not_ge (Finset.mem_filter.mp hZ₁S).2
        have hZ12 : Z₁ ≠ Z₂ := by
          intro heq
          subst heq
          have h1lt : 1 < Z₁.card := Finset.one_lt_card.mpr ⟨y₁, hy₁Z₁, y₂, hy₂Z₂, hne⟩
          omega
        exact htwo_pos Z₁ hZ₁P Z₂ hZ₂P hZ12 y₁ hy₁Z₁ y₂ hy₂Z₂
      -- Case 1a: Big = ∅, so A = Y is a 2-distance set
      by_cases hBig_empty : Big = ∅
      · have hYA : Y = A := by
          have hSP : Small = P.parts := by
            ext X
            simp only [Small, Finset.mem_filter]
            refine ⟨fun h => h.1, fun hX => ⟨hX, fun h2 => ?_⟩⟩
            have : X ∈ Big := Finset.mem_filter.mpr ⟨hX, h2⟩
            rw [hBig_empty] at this
            exact Finset.notMem_empty X this
          dsimp only [Y]
          rw [hSP]
          exact P.biUnion_eq
        rw [← hYA]
        exact ⟨p503_two_dist_general Y hY_two_dist,
               fun hsph => p503_two_dist_spherical Y hY_two_dist hsph⟩
      -- Case 1b: Big is nonempty
      -- Define difference spans V(X) for X ∈ Big
      let V : Finset E → Submodule ℝ E := fun X =>
        Submodule.span ℝ {z : E | ∃ x ∈ X, ∃ x' ∈ X, z = x - x'}
      let d : Finset E → ℕ := fun X => Module.finrank ℝ (V X)
      let U : Submodule ℝ E := ⨆ X ∈ Big, V X
      let W : Submodule ℝ E := Uᗮ
      let d₀ : ℕ := Module.finrank ℝ W
      -- Helper: if X ∈ Big and y, y' both have constant distance to X, then y - y' ∈ (V X)ᗮ
      have hortho_vec : ∀ X ∈ Big, ∀ y y' : E,
          (∀ x ∈ X, ∀ x' ∈ X, ‖x - y‖ = ‖x' - y‖) →
          (∀ x ∈ X, ∀ x' ∈ X, ‖x - y'‖ = ‖x' - y'‖) →
          ∀ u ∈ V X, ⟪u, y - y'⟫ = 0 := by
        intro X _ y y' hy hy' u hu
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
        · rintro _ ⟨x, hx, x', hx', rfl⟩
          exact p503_inner_sub_eq_zero_of_dist_eq (hy x hx x' hx') (hy' x hx x' hx')
        · exact inner_zero_left _
        · intro u₁ u₂ _ _ ih₁ ih₂
          rw [inner_add_left, ih₁, ih₂, add_zero]
        · intro r u₁ _ ih₁
          rw [inner_smul_left, ih₁, mul_zero]
      -- Pairwise orthogonality of V X for distinct X ∈ Big
      have hV_ortho : ∀ X₁ ∈ Big, ∀ X₂ ∈ Big, X₁ ≠ X₂ →
          ∀ u ∈ V X₁, ∀ w ∈ V X₂, ⟪u, w⟫ = 0 := by
        intro X₁ hX₁ X₂ hX₂ hne u hu w hw
        have hX₁P : X₁ ∈ P.parts := (Finset.mem_filter.mp hX₁).1
        have hX₂P : X₂ ∈ P.parts := (Finset.mem_filter.mp hX₂).1
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
        · rintro _ ⟨y, hy, y', hy', rfl⟩
          refine hortho_vec X₁ hX₁ y y' ?_ ?_ u hu
          · intro x hx x' hx'
            simpa [dist_eq_norm] using P.const_between X₁ hX₁P X₂ hX₂P hne x hx x' hx' y hy y hy
          · intro x hx x' hx'
            simpa [dist_eq_norm] using P.const_between X₁ hX₁P X₂ hX₂P hne x hx x' hx' y' hy' y' hy'
        · exact inner_zero_right _
        · intro w₁ w₂ _ _ ih₁ ih₂
          rw [inner_add_right, ih₁, ih₂, add_zero]
        · intro r w₁ _ ih₁
          rw [inner_smul_right, ih₁, mul_zero]
      have hdim_sum : (∑ X ∈ Big, d X) + d₀ = n := by
        have hU : Module.finrank ℝ U = ∑ X ∈ Big, d X :=
          p503_finrank_iSup_of_pairwise_ortho Big V hV_ortho
        have hUW := Submodule.finrank_add_finrank_orthogonal U
        have hE : Module.finrank ℝ E = n := finrank_euclideanSpace_fin
        change (∑ X ∈ Big, d X) + Module.finrank ℝ Uᗮ = n
        omega
      -- Bound each X ∈ Big by p503_fBound (d X) using lexicographic IH
      have hBig_bound : ∀ X ∈ Big, X.card ≤ p503_fBound (d X) := by
        intro X hX
        have hXP : X ∈ P.parts := (Finset.mem_filter.mp hX).1
        have hX2 : 2 ≤ X.card := (Finset.mem_filter.mp hX).2
        -- Find another part Z ∈ P.parts with Z ≠ X
        have hexZ : ∃ Z ∈ P.parts, Z ≠ X := by
          have hP2 : 1 < P.parts.card := by have := P.two_le_card; omega
          obtain ⟨A1, hA1, A2, hA2, hne⟩ := Finset.one_lt_card.mp hP2
          by_cases h1 : A1 = X
          · exact ⟨A2, hA2, h1 ▸ hne.symm⟩
          · exact ⟨A1, hA1, h1⟩
        obtain ⟨Z, hZP, hZX⟩ := hexZ
        obtain ⟨z₀, hz₀Z⟩ := P.nonempty Z hZP
        have hXA : X ⊆ A := by
          intro x hx
          rw [← P.biUnion_eq]
          exact Finset.mem_biUnion.mpr ⟨X, hXP, show x ∈ id X from hx⟩
        have hz₀A : z₀ ∈ A := by
          rw [← P.biUnion_eq]
          exact Finset.mem_biUnion.mpr ⟨Z, hZP, show z₀ ∈ id Z from hz₀Z⟩
        have hz₀nX : z₀ ∉ X := fun h =>
          Finset.disjoint_left.mp (P.disjoint X hXP Z hZP hZX.symm) h hz₀Z
        have hXltA : X.card < A.card := Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr ⟨hXA, fun h => hz₀nX (h ▸ hz₀A)⟩)
        obtain ⟨x₀, hx₀X⟩ := P.nonempty X hXP
        have hXV : ∀ x ∈ X, x - x₀ ∈ V X := fun x hx =>
          Submodule.subset_span ⟨x, hx, x₀, hx₀X, rfl⟩
        have hXiso : p503_IsIsoscelesFinset X := fun x hx y hy z hz hxy hyz hxz =>
          hiso x (hXA hx) y (hXA hy) z (hXA hz) hxy hyz hxz
        have hXsph : ∃ c : E, ∃ R : ℝ, ∀ x ∈ X, ‖x - c‖ = R := by
          refine ⟨z₀, dist x₀ z₀, fun x hx => ?_⟩
          simpa [dist_eq_norm] using P.const_between X hXP Z hZP hZX.symm x hx x₀ hx₀X z₀ hz₀Z z₀ hz₀Z
        obtain ⟨X', hX'card, hX'iso, _, hX'sph⟩ := p503_embed_subspace X (V X) x₀ hXV
        have hdle : d X ≤ n := by
          have : d X ≤ ∑ Y ∈ Big, d Y :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) hX
          omega
        have hX'bound : X'.card ≤ p503_fBound (d X) := by
          by_cases hlt : d X < n
          · exact (ih_n (d X) hlt X'.card X' rfl (hX'iso hXiso)).2 (hX'sph hX2 hXsph)
          · have heq : Module.finrank ℝ (V X) = n := by change d X = n; omega
            have hX'lt : X'.card < k := by omega
            exact p503_apply_ih_eq_dim heq ih_k X' hX'lt (hX'iso hXiso) (hX'sph hX2 hXsph)
        omega
      -- Show Y lies in an affine translate of W
      have hY_in_W : ∀ y₀ ∈ Y, ∀ y ∈ Y, y - y₀ ∈ W := by
        intro y₀ hy₀ y hy
        obtain ⟨Z₀, hZ₀S, hy₀Z₀⟩ := Finset.mem_biUnion.mp hy₀
        obtain ⟨Z, hZS, hyZ⟩ := Finset.mem_biUnion.mp hy
        have hZ₀P : Z₀ ∈ P.parts := (Finset.mem_filter.mp hZ₀S).1
        have hZP : Z ∈ P.parts := (Finset.mem_filter.mp hZS).1
        have hZ₀lt : ¬ 2 ≤ Z₀.card := (Finset.mem_filter.mp hZ₀S).2
        have hZlt : ¬ 2 ≤ Z.card := (Finset.mem_filter.mp hZS).2
        have hmem_perp : ∀ X ∈ Big, y - y₀ ∈ (V X)ᗮ := by
          intro X hX u hu
          have hXP : X ∈ P.parts := (Finset.mem_filter.mp hX).1
          have hX2 : 2 ≤ X.card := (Finset.mem_filter.mp hX).2
          have hXZ : X ≠ Z := fun h => hZlt (h ▸ hX2)
          have hXZ₀ : X ≠ Z₀ := fun h => hZ₀lt (h ▸ hX2)
          refine hortho_vec X hX y y₀ ?_ ?_ u hu
          · intro x hx x' hx'
            simpa [dist_eq_norm] using P.const_between X hXP Z hZP hXZ x hx x' hx' y hyZ y hyZ
          · intro x hx x' hx'
            simpa [dist_eq_norm] using P.const_between X hXP Z₀ hZ₀P hXZ₀ x hx x' hx' y₀ hy₀Z₀ y₀ hy₀Z₀
        have hU_le : U ≤ (ℝ ∙ (y - y₀))ᗮ := by
          refine iSup₂_le ?_
          intro X hX u hu w hw
          rcases Submodule.mem_span_singleton.mp hw with ⟨r, rfl⟩
          rw [inner_smul_left, real_inner_comm, hmem_perp X hX u hu, mul_zero]
        intro u hu
        have := hU_le hu (y - y₀) (Submodule.subset_span (Set.mem_singleton _))
        rwa [real_inner_comm] at this
      -- Now prove both (A) general bound and (B) spherical bound!
      constructor
      · -- (A) General bound
        have hY_gen : Y.card ≤ (d₀ + 2).choose 2 := by
          by_cases hYne : Y.Nonempty
          · obtain ⟨y₀, hy₀⟩ := hYne
            obtain ⟨Y', hY'card, _, hY'2d, _⟩ := p503_embed_subspace Y W y₀ (hY_in_W y₀ hy₀)
            rw [← hY'card]
            exact p503_two_dist_general Y' (hY'2d hY_two_dist)
          · have hY0 : Y.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hYne)
            omega
        have hsum_f : (∑ X ∈ Big, X.card) ≤ p503_fBound (∑ X ∈ Big, d X) :=
          le_trans (Finset.sum_le_sum hBig_bound) (p503_sum_fBound_le Big d)
        have hadd_f : p503_fBound (∑ X ∈ Big, d X) + p503_fBound d₀ ≤ p503_fBound n := by
          rw [← hdim_sum]
          exact p503_fBound_add (∑ X ∈ Big, d X) d₀
        rw [hA_card_split, p503_choose_two_eq_fBound_add_one n]
        rw [p503_choose_two_eq_fBound_add_one d₀] at hY_gen
        omega
      · -- (B) Spherical bound
        rintro ⟨c, R, hR, hnorm⟩
        have hY_sph : Y.card ≤ p503_fBound d₀ := by
          by_cases hY0 : Y.card = 0
          · omega
          by_cases hY1 : Y.card = 1
          · obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp hY1
            have hyY : y ∈ Y := by rw [hy_eq]; exact Finset.mem_singleton_self y
            obtain ⟨Z, hZS, hyZ⟩ := Finset.mem_biUnion.mp hyY
            have hZP : Z ∈ P.parts := (Finset.mem_filter.mp hZS).1
            have hZlt : ¬ 2 ≤ Z.card := (Finset.mem_filter.mp hZS).2
            have hyA : y ∈ A := by
              rw [← P.biUnion_eq]
              exact Finset.mem_biUnion.mpr ⟨Z, hZP, hyZ⟩
            have hyc_ne : y - c ≠ 0 := by
              intro h0
              have := hnorm y hyA
              rw [h0, norm_zero] at this
              linarith
            have hyc_W : y - c ∈ W := by
              have hmem_perp : ∀ X ∈ Big, y - c ∈ (V X)ᗮ := by
                intro X hX u hu
                have hXP : X ∈ P.parts := (Finset.mem_filter.mp hX).1
                have hX2 : 2 ≤ X.card := (Finset.mem_filter.mp hX).2
                have hXZ : X ≠ Z := fun h => hZlt (h ▸ hX2)
                have hXA : X ⊆ A := by
                  intro x hx
                  rw [← P.biUnion_eq]
                  exact Finset.mem_biUnion.mpr ⟨X, hXP, show x ∈ id X from hx⟩
                refine hortho_vec X hX y c ?_ ?_ u hu
                · intro x hx x' hx'
                  simpa [dist_eq_norm] using P.const_between X hXP Z hZP hXZ x hx x' hx' y hyZ y hyZ
                · intro x hx x' hx'
                  rw [hnorm x (hXA hx), hnorm x' (hXA hx')]
              have hU_le : U ≤ (ℝ ∙ (y - c))ᗮ := by
                refine iSup₂_le ?_
                intro X hX u hu w hw
                rcases Submodule.mem_span_singleton.mp hw with ⟨r, rfl⟩
                rw [inner_smul_left, real_inner_comm, hmem_perp X hX u hu, mul_zero]
              intro u hu
              have := hU_le hu (y - c) (Submodule.subset_span (Set.mem_singleton _))
              rwa [real_inner_comm] at this
            have hd0_pos : 1 ≤ d₀ := by
              exact Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨y - c, hyc_W⟩,
                fun h => hyc_ne (congr_arg Subtype.val h)⟩
            have h1le := p503_one_le_fBound_of_pos hd0_pos
            omega
          · have hYge2 : 2 ≤ Y.card := by omega
            have hYne : Y.Nonempty := Finset.card_pos.mp (by omega)
            obtain ⟨y₀, hy₀⟩ := hYne
            obtain ⟨Y', hY'card, _, hY'2d, hY'sph⟩ := p503_embed_subspace Y W y₀ (hY_in_W y₀ hy₀)
            have hYA : Y ⊆ A := by
              intro y hy
              obtain ⟨Z, hZS, hyZ⟩ := Finset.mem_biUnion.mp hy
              rw [← P.biUnion_eq]
              exact Finset.mem_biUnion.mpr ⟨Z, (Finset.mem_filter.mp hZS).1, hyZ⟩
            have hYsph : ∃ c' : E, ∃ R' : ℝ, ∀ y ∈ Y, ‖y - c'‖ = R' :=
              ⟨c, R, fun y hy => hnorm y (hYA hy)⟩
            rw [← hY'card]
            exact p503_two_dist_spherical Y' (hY'2d hY_two_dist) (hY'sph hYge2 hYsph)
        have hsum_f : (∑ X ∈ Big, X.card) ≤ p503_fBound (∑ X ∈ Big, d X) :=
          le_trans (Finset.sum_le_sum hBig_bound) (p503_sum_fBound_le Big d)
        have hadd_f : p503_fBound (∑ X ∈ Big, d X) + p503_fBound d₀ ≤ p503_fBound n := by
          rw [← hdim_sum]
          exact p503_fBound_add (∑ X ∈ Big, d X) d₀
        change A.card ≤ p503_fBound n
        rw [hA_card_split]
        omega

/- ### Section 5: Main Theorem -/

theorem erdos_503.variants.upper_bound (n : ℕ) :
    ∀ m ∈ {(A.ncard) | (A : Set (ℝ^n)) (hA : A.IsIsosceles)}, m ≤ (n + 2).choose 2 := by
  rintro m ⟨A, hA, rfl⟩
  by_cases hfin : A.Finite
  · rw [Set.ncard_eq_toFinset_card A hfin]
    have hiso : p503_IsIsoscelesFinset hfin.toFinset := by
      intro x hx y hy z hz hxy hyz hxz
      exact hA.2 (hfin.mem_toFinset.mp hx) (hfin.mem_toFinset.mp hy) (hfin.mem_toFinset.mp hz)
        hxy hyz hxz
    exact (p503_main_ind n hfin.toFinset.card hfin.toFinset rfl hiso).1
  · rw [Set.Infinite.ncard hfin]
    exact Nat.zero_le _

end OpenProofs.Erdos503
