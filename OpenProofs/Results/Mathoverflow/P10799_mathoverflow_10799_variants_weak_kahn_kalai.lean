import FormalConjectures.Mathoverflow.«10799»

/-!
# `Mathoverflow10799.mathoverflow_10799.variants.weak_kahn_kalai`

Upstream: `Mathoverflow10799.mathoverflow_10799.variants.weak_kahn_kalai` (category research solved), `FormalConjectures/Mathoverflow/10799.lean` line 216.
Proof idea: Prove the Margulis–Russo formula `d/dp (μFamily p F) = edgeBoundary n p F` for monotone
increasing families `F ⊆ 2^{[n]}` by induction on `n` via splitting on the last coordinate
`Fin.last n`. Given `ε > 0`, pick `K : ℕ` with `1 + ε ≤ (log 2) * 2^K` and set `C = (K + 2) / ε`.
For `n ≥ 2`, `0 < t < 1`, `μFamily t F = 1/2`, and `s = n^{-ε} t < t`, pointwise comparison gives
`μFamily s F ≥ (1/2) * (n^{-ε})^n`, so `-log (μFamily s F) ≤ log 2 + ε n log n ≤ (log 2) * n^{K+2}`.
By monotonicity (`edgeBoundary ≥ 0`), `0 < μFamily q F ≤ 1/2` on `[s, t]`. Applying the Mean Value
Theorem to `h(q) = -log (-log (μFamily q F)) - C log q` on `[s, t]` yields `p ∈ (s, t)` with
`h'(p) = (h(t) - h(s)) / (t - s) ≤ 0`, i.e. `edgeBoundary n p F ≤ (C / p) μFamily p F (-log (μFamily p F))`,
which equals `C log (1/p) * (μFamily p F * logb p (μFamily p F) / p)`.
-/

open Finset Real
open Mathoverflow10799

namespace OpenProofs.Mathoverflow10799

private lemma wk10799_mvt {f f' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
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

private lemma wk10799_sum_split {n : ℕ} (g : Finset (Fin (n + 1)) → ℝ) :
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

private lemma wk10799_notMem_image_last {n : ℕ} (A : Finset (Fin n)) :
    Fin.last n ∉ A.image Fin.castSucc := fun h => by
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
  exact Fin.castSucc_ne_last i hi

private lemma wk10799_μ_cast {n : ℕ} (p : ℝ) (A : Finset (Fin n)) :
    μ p (A.image Fin.castSucc) = (1 - p) * μ p A := by
  have hcard : #(A.image Fin.castSucc) = #A :=
    Finset.card_image_of_injective A (Fin.castSucc_injective n)
  have hle : #A ≤ n := A.card_le_univ.trans_eq (Fintype.card_fin n)
  unfold μ
  rw [hcard, show n + 1 - #A = (n - #A) + 1 by omega, pow_succ]
  ring

private lemma wk10799_μ_insert {n : ℕ} (p : ℝ) (A : Finset (Fin n)) :
    μ p (insert (Fin.last n) (A.image Fin.castSucc)) = p * μ p A := by
  have hcard : #(insert (Fin.last n) (A.image Fin.castSucc)) = #A + 1 := by
    rw [Finset.card_insert_of_notMem (wk10799_notMem_image_last A),
      Finset.card_image_of_injective A (Fin.castSucc_injective n)]
  unfold μ
  rw [hcard, show n + 1 - (#A + 1) = n - #A by omega, pow_succ]
  ring

private lemma wk10799_μFamily_split {n : ℕ} (p : ℝ) (F : Finset (Finset (Fin (n + 1)))) :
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
  rw [hrewrite F, hrewrite F₀, hrewrite F₁, wk10799_sum_split,
    Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun A _ => ?_
    have hiff : A ∈ F₀ ↔ A.image Fin.castSucc ∈ F := by
      simp only [F₀, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h : A.image Fin.castSucc ∈ F
    · rw [if_pos h, if_pos (hiff.mpr h), wk10799_μ_cast]
    · rw [if_neg h, if_neg (mt hiff.mp h), mul_zero]
  · refine Finset.sum_congr rfl fun A _ => ?_
    have hiff : A ∈ F₁ ↔ insert (Fin.last n) (A.image Fin.castSucc) ∈ F := by
      simp only [F₁, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h : insert (Fin.last n) (A.image Fin.castSucc) ∈ F
    · rw [if_pos h, if_pos (hiff.mpr h), wk10799_μ_insert]
    · rw [if_neg h, if_neg (mt hiff.mp h), mul_zero]

private lemma wk10799_edgeBoundary_split {n : ℕ} (p : ℝ) {F : Finset (Finset (Fin (n + 1)))}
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
        · exact (wk10799_notMem_image_last A h1).elim
        · exact ((Fin.castSucc_ne_last i).symm h1).elim,
        fun h => (wk10799_notMem_image_last _ h).elim⟩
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
  rw [wk10799_sum_split, ← hsdiff, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [wk10799_μ_cast, wk10799_μ_insert, hbc0, hbc1]
  ring

private lemma wk10799_russo (n : ℕ) (F : Finset (Finset (Fin n)))
    (hF : IsMonotoneIncreasing F) (q : ℝ) :
    HasDerivAt (fun x => μFamily x F) (edgeBoundary n q F) q := by
  induction n with
  | zero =>
    have heb : edgeBoundary 0 q F = 0 := by unfold edgeBoundary boundaryCount; simp
    rw [heb]
    by_cases hmem : (∅ : Finset (Fin 0)) ∈ F
    · have hFeq : F = Finset.univ := by
        ext S; rw [Subsingleton.elim S ∅]
        exact ⟨fun _ => Finset.mem_univ _, fun _ => hmem⟩
      rw [hFeq]
      simpa only [μFamily_univ] using hasDerivAt_const q (1 : ℝ)
    · have hFeq : F = ∅ := by
        ext S; rw [Subsingleton.elim S ∅]
        exact ⟨fun h => absurd h hmem, fun h => (Finset.notMem_empty _ h).elim⟩
      rw [hFeq]
      have h0 : (fun x : ℝ => μFamily x (∅ : Finset (Finset (Fin 0)))) = fun _ => 0 := by
        ext x; simp [μFamily]
      rw [h0]
      exact hasDerivAt_const q (0 : ℝ)
  | succ n ih =>
    let F₀ := Finset.univ.filter (fun A : Finset (Fin n) => A.image Fin.castSucc ∈ F)
    let F₁ := Finset.univ.filter (fun A : Finset (Fin n) =>
      insert (Fin.last n) (A.image Fin.castSucc) ∈ F)
    have hF₀ : IsMonotoneIncreasing F₀ := fun A B hAB hA => by
      simp only [Finset.mem_coe, F₀, Finset.mem_filter, Finset.mem_univ, true_and] at hA ⊢
      exact hF (Finset.image_subset_image hAB) hA
    have hF₁ : IsMonotoneIncreasing F₁ := fun A B hAB hA => by
      simp only [Finset.mem_coe, F₁, Finset.mem_filter, Finset.mem_univ, true_and] at hA ⊢
      exact hF (Finset.insert_subset_insert _ (Finset.image_subset_image hAB)) hA
    have hfun : (fun x : ℝ => μFamily x F) =
        fun x => (1 - x) * μFamily x F₀ + x * μFamily x F₁ := funext fun x =>
      wk10799_μFamily_split x F
    rw [hfun, wk10799_edgeBoundary_split q hF]
    have hd := (((hasDerivAt_id q).const_sub 1).mul (ih F₀ hF₀)).add
      ((hasDerivAt_id q).mul (ih F₁ hF₁))
    simp only [id_eq] at hd
    rw [show (-1) * μFamily q F₀ + (1 - q) * edgeBoundary n q F₀ +
        (1 * μFamily q F₁ + q * edgeBoundary n q F₁) =
        (1 - q) * edgeBoundary n q F₀ + q * edgeBoundary n q F₁ +
          (μFamily q F₁ - μFamily q F₀) by ring] at hd
    exact hd

theorem mathoverflow_10799.variants.weak_kahn_kalai :
    ∀ ε > (0 : ℝ), ∃ C > (0 : ℝ), ∀ (n : ℕ) (_ : 2 ≤ n)
    (F : Finset (Finset (Fin n))) (_ : IsMonotoneIncreasing F)
    (t : ℝ) (_ : 0 < t) (_ : t < 1) (_ : μFamily t F = 1 / 2),
    ∃ p, (n : ℝ) ^ (-ε) * t ≤ p ∧ p ≤ t ∧ IsOptimalWith C p F := by
  intro ε hε
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨K, hK⟩ := exists_nat_gt ((1 + ε) / Real.log 2)
  have hK2 : (K : ℝ) ≤ (2 : ℝ) ^ K := by exact_mod_cast Nat.lt_two_pow_self.le
  have hK_mul : 1 + ε ≤ Real.log 2 * (2 : ℝ) ^ K := by
    have h1 : (1 + ε) / Real.log 2 ≤ (2 : ℝ) ^ K := hK.le.trans hK2
    exact (div_le_iff₀ hlog2_pos).mp h1 |>.trans_eq (mul_comm _ _)
  let C : ℝ := ((K + 2 : ℕ) : ℝ) / ε
  have hC_pos : 0 < C := div_pos (by positivity) hε
  have hCε : C * ε = ((K + 2 : ℕ) : ℝ) := div_mul_cancel₀ _ hε.ne'
  refine ⟨C, hC_pos, fun n hn F hF t ht0 ht1 ht_half => ?_⟩
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by linarith
  let r : ℝ := (n : ℝ) ^ (-ε)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hn_pos (-ε)
  have hr_lt1 : r < 1 := by
    dsimp only [r]
    rw [Real.rpow_neg hn_pos.le]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hn_gt1 hε)
  let s : ℝ := r * t
  have hs_pos : 0 < s := mul_pos hr_pos ht0
  have hs_lt_t : s < t := by nlinarith
  have hms_lb : r ^ n * (1 / 2 : ℝ) ≤ μFamily s F := by
    rw [← ht_half]
    unfold μFamily
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun S _ => ?_
    have hS : #S ≤ n := S.card_le_univ.trans_eq (Fintype.card_fin n)
    unfold μ
    have hpow1 : r ^ n ≤ r ^ #S := pow_le_pow_of_le_one hr_pos.le hr_lt1.le hS
    have hpow2 : (1 - t) ^ (n - #S) ≤ (1 - s) ^ (n - #S) :=
      pow_le_pow_left₀ (by linarith) (by linarith) _
    have hmul : s ^ #S = r ^ #S * t ^ #S := mul_pow r t #S
    rw [hmul]
    calc r ^ n * (t ^ #S * (1 - t) ^ (n - #S))
        = (r ^ n * t ^ #S) * (1 - t) ^ (n - #S) := by ring
      _ ≤ (r ^ #S * t ^ #S) * (1 - t) ^ (n - #S) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hpow1 (pow_nonneg ht0.le _))
            (pow_nonneg (by linarith) _)
      _ ≤ (r ^ #S * t ^ #S) * (1 - s) ^ (n - #S) :=
          mul_le_mul_of_nonneg_left hpow2 (mul_nonneg (pow_nonneg hr_pos.le _) (pow_nonneg ht0.le _))
  have hms_pos : 0 < μFamily s F := lt_of_lt_of_le (by positivity) hms_lb
  have hm_mono : ∀ {a b : ℝ}, s ≤ a → a ≤ b → b ≤ t → μFamily a F ≤ μFamily b F := by
    intro a b hsa hab hbt
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    obtain ⟨c, ⟨hac, hcb⟩, hc⟩ := wk10799_mvt hlt
      (fun x _ => (wk10799_russo n F hF x).continuousAt.continuousWithinAt)
      (fun x _ => wk10799_russo n F hF x)
    have heb_nn : 0 ≤ edgeBoundary n c F :=
      Finset.sum_nonneg fun S _ =>
        mul_nonneg
          (mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _))
          (Nat.cast_nonneg _)
    have hdiv : 0 ≤ (μFamily b F - μFamily a F) / (b - a) := hc ▸ heb_nn
    have := (div_nonneg_iff.mp hdiv).resolve_right (fun h => by linarith)
    linarith
  let h : ℝ → ℝ := fun q => -Real.log (-Real.log (μFamily q F)) - C * Real.log q
  let h' : ℝ → ℝ := fun q =>
    edgeBoundary n q F / (μFamily q F * (-Real.log (μFamily q F))) - C / q
  have hq_bounds : ∀ q ∈ Set.Icc s t,
      0 < q ∧ 0 < μFamily q F ∧ 0 < -Real.log (μFamily q F) := by
    intro q ⟨hsq, hqt⟩
    have hmq_pos : 0 < μFamily q F := hms_pos.trans_le (hm_mono le_rfl hsq (hqt.trans le_rfl))
    have hmq_le : μFamily q F ≤ 1 / 2 := (hm_mono hsq hqt le_rfl).trans_eq ht_half
    have hlog_le : Real.log (μFamily q F) ≤ -Real.log 2 := by
      calc Real.log (μFamily q F) ≤ Real.log (1 / 2) := Real.log_le_log hmq_pos hmq_le
        _ = -Real.log 2 := by rw [one_div, Real.log_inv]
    exact ⟨by linarith, hmq_pos, by linarith⟩
  have hh_deriv : ∀ q ∈ Set.Icc s t, HasDerivAt h (h' q) q := by
    intro q hq
    obtain ⟨hq_pos, hmq_pos, hneg_pos⟩ := hq_bounds q hq
    have hd := (((wk10799_russo n F hF q).log hmq_pos.ne').neg.log hneg_pos.ne').neg.sub
      ((Real.hasDerivAt_log hq_pos.ne').const_mul C)
    have hder : -(-(edgeBoundary n q F / μFamily q F) / -Real.log (μFamily q F)) - C * q⁻¹ =
        h' q := by
      dsimp only [h']
      field_simp [hq_pos.ne', hmq_pos.ne', hneg_pos.ne']
    simp only [Pi.neg_apply] at hd
    rw [hder] at hd
    exact hd
  obtain ⟨p, ⟨hsp, hpt⟩, hp_eq⟩ := wk10799_mvt hs_lt_t
    (fun q hq => (hh_deriv q hq).continuousAt.continuousWithinAt)
    (fun q ⟨hsq, hqt⟩ => hh_deriv q ⟨hsq.le, hqt.le⟩)
  have hneg_s_le : -Real.log (μFamily s F) ≤ Real.log 2 * (n : ℝ) ^ (K + 2) := by
    have hlog_lb : Real.log (r ^ n * (1 / 2 : ℝ)) ≤ Real.log (μFamily s F) :=
      Real.log_le_log (by positivity) hms_lb
    rw [Real.log_mul (pow_pos hr_pos n).ne' (by norm_num), Real.log_pow,
      one_div, Real.log_inv, Real.log_rpow hn_pos] at hlog_lb
    have hlogn_le : Real.log (n : ℝ) ≤ (n : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos hn_pos]
    have hlog2_le : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h1_le_n2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have hpow_le : (2 : ℝ) ^ K ≤ (n : ℝ) ^ K := pow_le_pow_left₀ (by norm_num) hn_ge2 K
    calc -Real.log (μFamily s F)
        ≤ Real.log 2 + ε * (n : ℝ) * Real.log (n : ℝ) := by linarith
      _ ≤ 1 * (n : ℝ) ^ 2 + ε * (n : ℝ) * (n : ℝ) :=
          add_le_add (by linarith)
            (mul_le_mul_of_nonneg_left hlogn_le (mul_nonneg hε.le hn_pos.le))
      _ = (1 + ε) * (n : ℝ) ^ 2 := by ring
      _ ≤ (Real.log 2 * (2 : ℝ) ^ K) * (n : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right hK_mul (sq_nonneg (n : ℝ))
      _ ≤ (Real.log 2 * (n : ℝ) ^ K) * (n : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpow_le hlog2_pos.le) (sq_nonneg (n : ℝ))
      _ = Real.log 2 * (n : ℝ) ^ (K + 2) := by rw [pow_add]; ring
  have hts_le : h t ≤ h s := by
    have hlogs : Real.log s = -ε * Real.log (n : ℝ) + Real.log t := by
      dsimp only [s, r]
      rw [Real.log_mul hr_pos.ne' ht0.ne', Real.log_rpow hn_pos]
    have hCdiff : C * (Real.log t - Real.log s) = Real.log ((n : ℝ) ^ (K + 2)) := by
      rw [hlogs, show Real.log t - (-ε * Real.log (n : ℝ) + Real.log t) =
            ε * Real.log (n : ℝ) by ring,
          ← mul_assoc, hCε, Real.log_pow]
    have hneg_s_pos : 0 < -Real.log (μFamily s F) := (hq_bounds s ⟨le_rfl, hs_lt_t.le⟩).2.2
    have hll : Real.log (-Real.log (μFamily s F)) ≤
        Real.log (Real.log 2) + C * (Real.log t - Real.log s) := by
      rw [hCdiff, ← Real.log_mul hlog2_pos.ne' (by positivity)]
      exact Real.log_le_log hneg_s_pos hneg_s_le
    dsimp only [h]
    rw [ht_half, one_div, Real.log_inv, neg_neg]
    linarith
  have hp'_le : h' p ≤ 0 := by
    rw [hp_eq]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hts_le) (sub_nonneg.mpr hs_lt_t.le)
  obtain ⟨hp_pos, hmp_pos, hneg_p_pos⟩ := hq_bounds p ⟨hsp.le, hpt.le⟩
  have hp_lt1 : p < 1 := hpt.trans ht1
  have hlogp_ne : Real.log p ≠ 0 := (Real.log_neg hp_pos hp_lt1).ne
  have heb_le : edgeBoundary n p F ≤ C / p * (μFamily p F * (-Real.log (μFamily p F))) :=
    (div_le_iff₀ (mul_pos hmp_pos hneg_p_pos)).mp (sub_nonpos.mp hp'_le)
  refine ⟨p, hsp.le, hpt.le, ?_⟩
  unfold IsOptimalWith
  dsimp only
  have hrhs : C * Real.log (1 / p) * (μFamily p F * Real.logb p (μFamily p F) / p) =
      C / p * (μFamily p F * (-Real.log (μFamily p F))) := by
    rw [one_div, Real.log_inv, Real.logb]
    field_simp [hp_pos.ne', hlogp_ne]
  rw [hrhs]
  exact heb_le

end OpenProofs.Mathoverflow10799
