import FormalConjectures.Mathoverflow.«10799»

/-!
# `Mathoverflow10799.discrete_isoperimetric_inequality`

Upstream: `Mathoverflow10799.discrete_isoperimetric_inequality` (category textbook), `FormalConjectures/Mathoverflow/10799.lean` line 236.
Proof idea: Induction on `n` by splitting along the last coordinate `Fin.last n` into the lower
and upper fibers `F₀ ⊆ F₁ ⊆ 2^{[n]}` with measures `0 ≤ a ≤ b ≤ 1`. Both fibers are monotone
increasing, `μFamily p F = (1 - p) a + p b`, and
`edgeBoundary (n + 1) p F = (1 - p) edgeBoundary n p F₀ + p edgeBoundary n p F₁ + (b - a)`.
The induction step reduces by homogeneity to showing
`φ(u) = (1 - p) u log u - ((1 - p) u + p) log ((1 - p) u + p) + p (1 - u) log p ≤ 0` on `[0, 1]`,
which vanishes at `0` and `1` and has strictly increasing derivative
`φ'(u) = (1 - p) log (u / ((1 - p) u + p)) - p log p` on `(0, 1)` (checked via Rolle's theorem).
-/

open Finset Real
open Mathoverflow10799

namespace OpenProofs.Mathoverflow10799

private lemma m10799_mvt {f f' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hfc : ContinuousOn f (Set.Icc a b))
    (hff' : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x) :
    ∃ c ∈ Set.Ioo a b, f' c = (f b - f a) / (b - a) := by
  let s := (f b - f a) / (b - a)
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  obtain ⟨c, hc, hcz⟩ := exists_hasDerivAt_eq_zero
    (f := fun x => f x - s * (x - a)) (f' := fun x => f' x - s) hab
    (hfc.sub (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)))
    (by
      dsimp only [s]
      rw [sub_self, mul_zero, sub_zero, div_mul_cancel₀ _ hba]
      ring)
    (fun x hx => by
      have hd := (hff' x hx).sub (((hasDerivAt_id x).sub_const a).const_mul s)
      rw [mul_one] at hd
      exact hd)
  exact ⟨c, hc, sub_eq_zero.mp hcz⟩

private lemma m10799_sum_split {n : ℕ} (g : Finset (Fin (n + 1)) → ℝ) :
    ∑ S : Finset (Fin (n + 1)), g S =
      ∑ A : Finset (Fin n),
        (g (A.image Fin.castSucc) + g (insert (Fin.last n) (A.image Fin.castSucc))) := by
  rw [Finset.sum_add_distrib]
  have hpart := (Finset.sum_filter_add_sum_filter_not
    (Finset.univ : Finset (Finset (Fin (n + 1)))) (fun S => Fin.last n ∉ S) g).symm
  rw [hpart]
  congr 1
  · refine (Finset.sum_bij (fun A (_ : A ∈ Finset.univ) => A.image Fin.castSucc)
      ?_ ?_ ?_ (fun _ _ => rfl)).symm
    · intro A _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hmem => ?_⟩
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
      exact Fin.castSucc_ne_last i hi
    · intro A _ B _ heq
      ext i
      have := eq_iff_iff.mp (congrArg (fun S : Finset (Fin (n + 1)) => Fin.castSucc i ∈ S) heq)
      simpa only [Finset.mem_image, (Fin.castSucc_injective n).eq_iff, exists_eq_right] using this
    · intro S hS
      have hnot : Fin.last n ∉ S := (Finset.mem_filter.mp hS).2
      refine ⟨Finset.univ.filter (fun i : Fin n => Fin.castSucc i ∈ S), Finset.mem_univ _, ?_⟩
      ext x
      cases x using Fin.lastCases with
      | last =>
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨i, _, hi⟩ => absurd hi (Fin.castSucc_ne_last i), fun h => absurd h hnot⟩
      | cast i =>
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          (Fin.castSucc_injective n).eq_iff, exists_eq_right]
  · refine (Finset.sum_bij (fun A (_ : A ∈ Finset.univ) =>
        insert (Fin.last n) (A.image Fin.castSucc)) ?_ ?_ ?_ (fun _ _ => rfl)).symm
    · intro A _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_not.mpr (Finset.mem_insert_self _ _)⟩
    · intro A _ B _ heq
      ext i
      have := eq_iff_iff.mp (congrArg (fun S : Finset (Fin (n + 1)) => Fin.castSucc i ∈ S) heq)
      simpa only [Finset.mem_insert, Fin.castSucc_ne_last, false_or, Finset.mem_image,
        (Fin.castSucc_injective n).eq_iff, exists_eq_right] using this
    · intro S hS
      have hmem : Fin.last n ∈ S := not_not.mp (Finset.mem_filter.mp hS).2
      refine ⟨Finset.univ.filter (fun i : Fin n => Fin.castSucc i ∈ S), Finset.mem_univ _, ?_⟩
      ext x
      cases x using Fin.lastCases with
      | last =>
        simp only [Finset.mem_insert, true_or, hmem]
      | cast i =>
        simp only [Finset.mem_insert, Fin.castSucc_ne_last, false_or, Finset.mem_image,
          Finset.mem_filter, Finset.mem_univ, true_and,
          (Fin.castSucc_injective n).eq_iff, exists_eq_right]

private lemma m10799_notMem_image_last {n : ℕ} (A : Finset (Fin n)) :
    Fin.last n ∉ A.image Fin.castSucc := fun h => by
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
  exact Fin.castSucc_ne_last i hi

private lemma m10799_μ_cast {n : ℕ} (p : ℝ) (A : Finset (Fin n)) :
    μ p (A.image Fin.castSucc) = (1 - p) * μ p A := by
  have hcard : #(A.image Fin.castSucc) = #A :=
    Finset.card_image_of_injective A (Fin.castSucc_injective n)
  have hle : #A ≤ n := A.card_le_univ.trans_eq (Fintype.card_fin n)
  unfold μ
  rw [hcard, show n + 1 - #A = (n - #A) + 1 by omega, pow_succ]
  ring

private lemma m10799_μ_insert {n : ℕ} (p : ℝ) (A : Finset (Fin n)) :
    μ p (insert (Fin.last n) (A.image Fin.castSucc)) = p * μ p A := by
  have hcard : #(insert (Fin.last n) (A.image Fin.castSucc)) = #A + 1 := by
    rw [Finset.card_insert_of_notMem (m10799_notMem_image_last A),
      Finset.card_image_of_injective A (Fin.castSucc_injective n)]
  unfold μ
  rw [hcard, show n + 1 - (#A + 1) = n - #A by omega, pow_succ]
  ring

private lemma m10799_μFamily_split {n : ℕ} (p : ℝ) (F : Finset (Finset (Fin (n + 1)))) :
    let F₀ := Finset.univ.filter (fun A : Finset (Fin n) => A.image Fin.castSucc ∈ F)
    let F₁ := Finset.univ.filter (fun A : Finset (Fin n) =>
      insert (Fin.last n) (A.image Fin.castSucc) ∈ F)
    μFamily p F = (1 - p) * μFamily p F₀ + p * μFamily p F₁ := by
  intro F₀ F₁
  have hrewrite : ∀ {m : ℕ} (G : Finset (Finset (Fin m))),
      μFamily p G = ∑ S : Finset (Fin m), if S ∈ G then μ p S else 0 := fun G => by
    unfold μFamily
    rw [← Finset.sum_filter]
    congr 1; ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hrewrite F, hrewrite F₀, hrewrite F₁, m10799_sum_split,
    Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun A _ => ?_
    have hiff : A ∈ F₀ ↔ A.image Fin.castSucc ∈ F := by
      simp only [F₀, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h : A.image Fin.castSucc ∈ F
    · rw [if_pos h, if_pos (hiff.mpr h), m10799_μ_cast]
    · rw [if_neg h, if_neg (mt hiff.mp h), mul_zero]
  · refine Finset.sum_congr rfl fun A _ => ?_
    have hiff : A ∈ F₁ ↔ insert (Fin.last n) (A.image Fin.castSucc) ∈ F := by
      simp only [F₁, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h : insert (Fin.last n) (A.image Fin.castSucc) ∈ F
    · rw [if_pos h, if_pos (hiff.mpr h), m10799_μ_insert]
    · rw [if_neg h, if_neg (mt hiff.mp h), mul_zero]

private lemma m10799_edgeBoundary_split {n : ℕ} (p : ℝ) {F : Finset (Finset (Fin (n + 1)))}
    (hF : IsMonotoneIncreasing F) :
    let F₀ := Finset.univ.filter (fun A : Finset (Fin n) => A.image Fin.castSucc ∈ F)
    let F₁ := Finset.univ.filter (fun A : Finset (Fin n) =>
      insert (Fin.last n) (A.image Fin.castSucc) ∈ F)
    edgeBoundary (n + 1) p F =
      (1 - p) * edgeBoundary n p F₀ + p * edgeBoundary n p F₁ +
        (μFamily p F₁ - μFamily p F₀) := by
  intro F₀ F₁
  have hsub : F₀ ⊆ F₁ := fun A hA => by
    simp only [F₀, F₁, Finset.mem_filter, Finset.mem_univ, true_and] at hA ⊢
    exact hF (Finset.subset_insert _ _) hA
  have hsd_cast : ∀ (A : Finset (Fin n)) (i : Fin n),
      symmDiff (A.image Fin.castSucc) {Fin.castSucc i} = (symmDiff A {i}).image Fin.castSucc := by
    intro A i; ext x
    cases x using Fin.lastCases with
    | last =>
      simp only [Finset.mem_symmDiff, Finset.mem_singleton]
      exact ⟨fun h => by
        rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact (m10799_notMem_image_last A h1).elim
        · exact ((Fin.castSucc_ne_last i).symm h1).elim,
        fun h => (m10799_notMem_image_last _ h).elim⟩
    | cast j =>
      simp only [Finset.mem_symmDiff, Finset.mem_image, Finset.mem_singleton,
        (Fin.castSucc_injective n).eq_iff, exists_eq_right]
  have hsd_ins : ∀ (A : Finset (Fin n)) (i : Fin n),
      symmDiff (insert (Fin.last n) (A.image Fin.castSucc)) {Fin.castSucc i} =
        insert (Fin.last n) ((symmDiff A {i}).image Fin.castSucc) := by
    intro A i; ext x
    cases x using Fin.lastCases with
    | last =>
      have hne : Fin.last n ≠ Fin.castSucc i := (Fin.castSucc_ne_last i).symm
      simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton, true_or, hne,
        not_false_eq_true, and_self, false_and, or_false]
    | cast j =>
      simp only [Finset.mem_symmDiff, Finset.mem_insert, Fin.castSucc_ne_last, false_or,
        Finset.mem_image, Finset.mem_singleton, (Fin.castSucc_injective n).eq_iff, exists_eq_right]
  have hsd_last0 : ∀ A : Finset (Fin n),
      symmDiff (A.image Fin.castSucc) {Fin.last n} =
        insert (Fin.last n) (A.image Fin.castSucc) := fun A => by
    ext x; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
    by_cases hx : x = Fin.last n
    · subst hx; simp
    · tauto
  have hsd_last1 : ∀ A : Finset (Fin n),
      symmDiff (insert (Fin.last n) (A.image Fin.castSucc)) {Fin.last n} =
        A.image Fin.castSucc := fun A => by
    ext x; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
    by_cases hx : x = Fin.last n
    · subst hx; simp
    · tauto
  have hbc0 : ∀ A : Finset (Fin n),
      (boundaryCount (n + 1) F (A.image Fin.castSucc) : ℝ) =
        boundaryCount n F₀ A + if A ∈ F₁ \ F₀ then 1 else 0 := fun A => by
    have hnat : boundaryCount (n + 1) F (A.image Fin.castSucc) =
        boundaryCount n F₀ A + if A ∈ F₁ \ F₀ then 1 else 0 := by
      unfold boundaryCount
      rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [hsd_cast]
        simp only [F₀, Finset.mem_filter, Finset.mem_univ, true_and]
      · rw [hsd_last0]
        refine if_congr ?_ rfl rfl
        have h01 : A.image Fin.castSucc ∈ F → insert (Fin.last n) (A.image Fin.castSucc) ∈ F :=
          fun h => hF (Finset.subset_insert _ _) h
        simp only [Finset.mem_sdiff, F₀, F₁, Finset.mem_filter, Finset.mem_univ, true_and, Xor]
        tauto
    exact_mod_cast hnat
  have hbc1 : ∀ A : Finset (Fin n),
      (boundaryCount (n + 1) F (insert (Fin.last n) (A.image Fin.castSucc)) : ℝ) =
        boundaryCount n F₁ A + if A ∈ F₁ \ F₀ then 1 else 0 := fun A => by
    have hnat : boundaryCount (n + 1) F (insert (Fin.last n) (A.image Fin.castSucc)) =
        boundaryCount n F₁ A + if A ∈ F₁ \ F₀ then 1 else 0 := by
      unfold boundaryCount
      rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [hsd_ins]
        simp only [F₁, Finset.mem_filter, Finset.mem_univ, true_and]
      · rw [hsd_last1]
        refine if_congr ?_ rfl rfl
        have h01 : A.image Fin.castSucc ∈ F → insert (Fin.last n) (A.image Fin.castSucc) ∈ F :=
          fun h => hF (Finset.subset_insert _ _) h
        simp only [Finset.mem_sdiff, F₀, F₁, Finset.mem_filter, Finset.mem_univ, true_and, Xor]
        tauto
    exact_mod_cast hnat
  have hsdiff : ∑ A : Finset (Fin n), μ p A * (if A ∈ F₁ \ F₀ then (1 : ℝ) else 0) =
      μFamily p F₁ - μFamily p F₀ := by
    have hsum : ∑ A : Finset (Fin n), μ p A * (if A ∈ F₁ \ F₀ then (1 : ℝ) else 0) =
        ∑ A ∈ F₁ \ F₀, μ p A := by
      have hite : ∀ A : Finset (Fin n),
          μ p A * (if A ∈ F₁ \ F₀ then (1 : ℝ) else 0) = if A ∈ F₁ \ F₀ then μ p A else 0 :=
        fun A => by split_ifs <;> ring
      rw [Finset.sum_congr rfl fun A _ => hite A, ← Finset.sum_filter]
      congr 1; ext A; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hs : ∑ A ∈ F₁ \ F₀, μ p A + μFamily p F₀ = μFamily p F₁ :=
      Finset.sum_sdiff hsub
    linarith
  unfold edgeBoundary
  rw [m10799_sum_split, ← hsdiff, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [m10799_μ_cast, m10799_μ_insert, hbc0, hbc1]
  ring

private lemma m10799_two_point {p a b : ℝ} (hp : 0 < p) (hp' : p < 1) (ha : 0 ≤ a) (hab : a ≤ b) :
    (1 - p) * (a * Real.log a) + p * (b * Real.log b) -
      ((1 - p) * a + p * b) * Real.log ((1 - p) * a + p * b) +
      p * (b - a) * Real.log p ≤ 0 := by
  rcases eq_or_lt_of_le (ha.trans hab) with rfl | hb
  · have ha0 : a = 0 := le_antisymm hab ha
    subst ha0; simp
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp only [zero_mul, mul_zero, zero_add, sub_zero]
    rw [Real.log_mul hp.ne' hb.ne']
    linarith
  let φ : ℝ → ℝ := fun x =>
    (1 - p) * (x * Real.log x) -
      ((1 - p) * x + p) * Real.log ((1 - p) * x + p) + p * (1 - x) * Real.log p
  have hφ_le : ∀ u ∈ Set.Icc (0 : ℝ) 1, φ u ≤ 0 := by
    intro u ⟨hu0, hu1⟩
    have hφ0 : φ 0 = 0 := by simp [φ]
    have hφ1 : φ 1 = 0 := by simp [φ]
    rcases eq_or_lt_of_le hu0 with rfl | hu0'
    · exact hφ0.le
    rcases eq_or_lt_of_le hu1 with rfl | hu1'
    · exact hφ1.le
    by_contra hpos
    push Not at hpos
    have hcont : Continuous φ := by
      refine ((continuous_const.mul Real.continuous_mul_log).sub
        (Real.continuous_mul_log.comp
          ((continuous_const.mul continuous_id).add continuous_const))).add
        ((continuous_const.mul (continuous_const.sub continuous_id)).mul continuous_const)
    let φ' : ℝ → ℝ := fun x =>
      (1 - p) * Real.log (x / ((1 - p) * x + p)) - p * Real.log p
    have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt φ (φ' x) x := by
      intro x ⟨hx0, _⟩
      have hmx : 0 < (1 - p) * x + p := by nlinarith
      have hd1 : HasDerivAt (fun t => (1 - p) * (t * Real.log t))
          ((1 - p) * (Real.log x + 1)) x :=
        (Real.hasDerivAt_mul_log hx0.ne').const_mul (1 - p)
      have hlin : HasDerivAt (fun t => (1 - p) * t + p) (1 - p) x := by
        have h := ((hasDerivAt_id x).const_mul (1 - p)).add_const p
        rw [mul_one] at h
        exact h
      have hd2 : HasDerivAt (fun t => ((1 - p) * t + p) * Real.log ((1 - p) * t + p))
          ((Real.log ((1 - p) * x + p) + 1) * (1 - p)) x := by
        change HasDerivAt ((fun u => u * Real.log u) ∘ fun t => (1 - p) * t + p) _ x
        exact (Real.hasDerivAt_mul_log hmx.ne').comp x hlin
      have hd3 : HasDerivAt (fun t => p * (1 - t) * Real.log p) (-p * Real.log p) x := by
        have h := (((hasDerivAt_id x).const_sub 1).const_mul p).mul_const (Real.log p)
        rw [show p * (-1) * Real.log p = -p * Real.log p by ring] at h
        exact h
      have heq : (1 - p) * (Real.log x + 1) -
          (Real.log ((1 - p) * x + p) + 1) * (1 - p) + (-p * Real.log p) = φ' x := by
        dsimp only [φ']
        rw [Real.log_div hx0.ne' hmx.ne']
        ring
      rw [← heq]
      exact (hd1.sub hd2).add hd3
    obtain ⟨c₁, ⟨hc₁0, hc₁u⟩, hφ'1⟩ := m10799_mvt hu0' hcont.continuousOn
      (fun x ⟨hx0, hxu⟩ => hderiv x ⟨hx0, hxu.trans hu1'⟩)
    obtain ⟨c₂, ⟨hc₂u, hc₂1⟩, hφ'2⟩ := m10799_mvt hu1' hcont.continuousOn
      (fun x ⟨hxu, hx1⟩ => hderiv x ⟨hu0'.trans hxu, hx1⟩)
    have h1_pos : 0 < φ' c₁ := by rw [hφ'1, hφ0, sub_zero, sub_zero]; exact div_pos hpos hu0'
    have h2_neg : φ' c₂ < 0 := by
      rw [hφ'2, hφ1, zero_sub]
      exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hpos) (sub_pos.mpr hu1')
    have hm1 : 0 < (1 - p) * c₁ + p := by nlinarith
    have hm2 : 0 < (1 - p) * c₂ + p := by nlinarith
    have hfrac_lt : c₁ / ((1 - p) * c₁ + p) < c₂ / ((1 - p) * c₂ + p) := by
      rw [div_lt_div_iff₀ hm1 hm2]
      nlinarith
    have hlog_lt : Real.log (c₁ / ((1 - p) * c₁ + p)) < Real.log (c₂ / ((1 - p) * c₂ + p)) :=
      Real.log_lt_log (div_pos hc₁0 hm1) hfrac_lt
    have hmono : φ' c₁ < φ' c₂ := by dsimp only [φ']; nlinarith
    linarith
  let u := a / b
  have hu_pos : 0 < u := div_pos ha_pos hb
  have hu_le : u ≤ 1 := (div_le_one hb).mpr hab
  have ha_eq : a = b * u := by dsimp only [u]; field_simp [hb.ne']
  have hwu : 0 < (1 - p) * u + p := by nlinarith
  have hm_eq : (1 - p) * a + p * b = b * ((1 - p) * u + p) := by rw [ha_eq]; ring
  have hscale : (1 - p) * (a * Real.log a) + p * (b * Real.log b) -
      ((1 - p) * a + p * b) * Real.log ((1 - p) * a + p * b) +
      p * (b - a) * Real.log p = b * φ u := by
    rw [hm_eq, ha_eq, Real.log_mul hb.ne' hu_pos.ne', Real.log_mul hb.ne' hwu.ne']
    dsimp only [φ]; ring
  rw [hscale]
  exact mul_nonpos_of_nonneg_of_nonpos hb.le (hφ_le u ⟨hu_pos.le, hu_le⟩)

theorem discrete_isoperimetric_inequality (n : ℕ) (p : ℝ) (hp : 0 < p) (hp' : p < 1)
    (F : Finset (Finset (Fin n))) (hF : IsMonotoneIncreasing F) :
    let m := μFamily p F
    edgeBoundary n p F ≥ m * Real.logb p m / p := by
  induction n with
  | zero =>
    dsimp only
    have heb : edgeBoundary 0 p F = 0 := by
      unfold edgeBoundary boundaryCount
      simp
    rw [heb]
    by_cases hmem : (∅ : Finset (Fin 0)) ∈ F
    · have hFeq : F = Finset.univ := by
        ext S
        have hS : S = ∅ := Subsingleton.elim S ∅
        subst hS
        exact ⟨fun _ => Finset.mem_univ _, fun _ => hmem⟩
      rw [hFeq, μFamily_univ, Real.logb_one, mul_zero, zero_div]
    · have hFeq : F = ∅ := by
        ext S
        have hS : S = ∅ := Subsingleton.elim S ∅
        subst hS
        exact ⟨fun h => absurd h hmem, fun h => (Finset.notMem_empty _ h).elim⟩
      rw [hFeq]
      simp [μFamily]
  | succ n ih =>
    dsimp only
    let F₀ := Finset.univ.filter (fun A : Finset (Fin n) => A.image Fin.castSucc ∈ F)
    let F₁ := Finset.univ.filter (fun A : Finset (Fin n) =>
      insert (Fin.last n) (A.image Fin.castSucc) ∈ F)
    have hF₀ : IsMonotoneIncreasing F₀ := fun A B hAB hA => by
      simp only [Finset.mem_coe, F₀, Finset.mem_filter, Finset.mem_univ, true_and] at hA ⊢
      exact hF (Finset.image_subset_image hAB) hA
    have hF₁ : IsMonotoneIncreasing F₁ := fun A B hAB hA => by
      simp only [Finset.mem_coe, F₁, Finset.mem_filter, Finset.mem_univ, true_and] at hA ⊢
      exact hF (Finset.insert_subset_insert _ (Finset.image_subset_image hAB)) hA
    have hsub : F₀ ⊆ F₁ := fun A hA => by
      simp only [F₀, F₁, Finset.mem_filter, Finset.mem_univ, true_and] at hA ⊢
      exact hF (Finset.subset_insert _ _) hA
    have hμ_nn : ∀ A : Finset (Fin n), 0 ≤ μ p A := fun A =>
      mul_nonneg (pow_nonneg hp.le _) (pow_nonneg (by linarith) _)
    have ha_nn : 0 ≤ μFamily p F₀ := Finset.sum_nonneg fun A _ => hμ_nn A
    have hab : μFamily p F₀ ≤ μFamily p F₁ :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun A _ _ => hμ_nn A
    have ih₀ := ih F₀ hF₀
    have ih₁ := ih F₁ hF₁
    rw [m10799_edgeBoundary_split p hF, m10799_μFamily_split p F]
    change (1 - p) * edgeBoundary n p F₀ + p * edgeBoundary n p F₁ +
        (μFamily p F₁ - μFamily p F₀) ≥
      ((1 - p) * μFamily p F₀ + p * μFamily p F₁) *
        Real.logb p ((1 - p) * μFamily p F₀ + p * μFamily p F₁) / p
    have hlogp : Real.log p < 0 := Real.log_neg hp hp'
    have hpl_neg : p * Real.log p < 0 := mul_neg_of_pos_of_neg hp hlogp
    have h2pt := m10799_two_point hp hp' ha_nn hab
    have hstep : ((1 - p) * (μFamily p F₀ * Real.logb p (μFamily p F₀) / p) +
        p * (μFamily p F₁ * Real.logb p (μFamily p F₁) / p) +
        (μFamily p F₁ - μFamily p F₀)) -
      ((1 - p) * μFamily p F₀ + p * μFamily p F₁) *
        Real.logb p ((1 - p) * μFamily p F₀ + p * μFamily p F₁) / p ≥ 0 := by
      have hid : ((1 - p) * (μFamily p F₀ * Real.logb p (μFamily p F₀) / p) +
          p * (μFamily p F₁ * Real.logb p (μFamily p F₁) / p) +
          (μFamily p F₁ - μFamily p F₀)) -
        ((1 - p) * μFamily p F₀ + p * μFamily p F₁) *
          Real.logb p ((1 - p) * μFamily p F₀ + p * μFamily p F₁) / p =
        ((1 - p) * (μFamily p F₀ * Real.log (μFamily p F₀)) +
          p * (μFamily p F₁ * Real.log (μFamily p F₁)) -
          ((1 - p) * μFamily p F₀ + p * μFamily p F₁) *
            Real.log ((1 - p) * μFamily p F₀ + p * μFamily p F₁) +
          p * (μFamily p F₁ - μFamily p F₀) * Real.log p) / (p * Real.log p) := by
        simp only [Real.logb]
        field_simp [hp.ne', hlogp.ne]
        ring
      rw [hid]
      exact div_nonneg_of_nonpos h2pt hpl_neg.le
    nlinarith

end OpenProofs.Mathoverflow10799
