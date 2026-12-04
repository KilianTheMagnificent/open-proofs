import OpenProofs.Lib.BarrierSieveCore

/-!
# Prime restriction and shift operators for the K-dimensional barrier sieve

Provides:
1. `restrictPrime` / `restrictFinset` and the exact upper bound for `sieveWeightSum`
   at coprime squarefree moduli `q = ∏ p ∈ S, p` (used for medium/large prime moments).
2. `shiftPrime` and the double-shift second-moment upper bound for `sieveWeightSum`
   at pairs of distinct primes `p₁, p₂ ∈ (W₀, R k]` dividing `n - (k + 1)`.
-/

namespace OpenProofs.Lib.BarrierSieveOps

open Finset Real ArithmeticFunction OpenProofs.Lib.BarrierMertens OpenProofs.Lib.BarrierSieveCore

/-! ## Basic helpers for single-coordinate prime multiplication `Function.update r m (p * r m)` -/

lemma update_pos {K : ℕ} {r : Fin K → ℕ} {m : Fin K} {p : ℕ}
    (hr : ∀ j, 1 ≤ r j) (hp : 1 ≤ p) :
    ∀ j, 1 ≤ Function.update r m (p * r m) j := by
  intro j
  by_cases h : j = m
  · subst h; simp only [Function.update_self]; exact Nat.mul_pos hp (hr j)
  · simp only [Function.update_of_ne h]; exact hr j

lemma update_mem_admissible_iff {K W₀ : ℕ} {R : Fin K → ℕ} {r : Fin K → ℕ} {m : Fin K} {p : ℕ}
    (hr : r ∈ admissible K (primorial W₀) R) (hp : p.Prime) (hpW : W₀ < p)
    (hp_free : ∀ j : Fin K, ¬ p ∣ r j) :
    Function.update r m (p * r m) ∈ admissible K (primorial W₀) R ↔ p * r m ≤ R m := by
  rw [mem_admissible] at hr ⊢
  constructor
  · intro h; simpa using (h.1 m).2.1
  · intro hle
    have hcopW : Nat.Coprime p (primorial W₀) :=
      hp.coprime_iff_not_dvd.mpr fun hdvd =>
        absurd (hp.dvd_primorial_iff.mp hdvd) (by omega)
    have hcop_all : ∀ j : Fin K, Nat.Coprime p (r j) := fun j =>
      hp.coprime_iff_not_dvd.mpr (hp_free j)
    refine ⟨fun j => ?_, fun i j hij => ?_⟩
    · by_cases hjm : j = m
      · subst hjm
        simp only [Function.update_self]
        have hm := hr.1 j
        refine ⟨Nat.mul_pos hp.pos hm.1, hle, ?_, hcopW.mul_left hm.2.2.2⟩
        exact (Nat.squarefree_mul (hcop_all j)).mpr ⟨hp.squarefree, hm.2.2.1⟩
      · simp only [Function.update_of_ne hjm]; exact hr.1 j
    · by_cases him : i = m
      · subst him
        have hjm : j ≠ i := hij.symm
        simp only [Function.update_self, Function.update_of_ne hjm]
        exact (hcop_all j).mul_left (hr.2 i j hij)
      · by_cases hjm : j = m
        · subst hjm
          simp only [Function.update_self, Function.update_of_ne him]
          exact ((hcop_all i).symm).mul_right (hr.2 i j hij)
        · simp only [Function.update_of_ne him, Function.update_of_ne hjm]
          exact hr.2 i j hij

lemma yTuple_update_eq_prod {K W₀ : ℕ} {R : Fin K → ℕ} (hR : ∀ j, 2 ≤ R j)
    {r : Fin K → ℕ} (hr : r ∈ admissible K (primorial W₀) R)
    {m : Fin K} {p : ℕ} (hp : p.Prime) (hpW : W₀ < p)
    (hp_free : ∀ j : Fin K, ¬ p ∣ r j) :
    yTuple K (primorial W₀) R (Function.update r m (p * r m)) =
      ∏ j : Fin K, yCoord (R j) ((Function.update r m (p * r m)) j) := by
  unfold yTuple
  by_cases hle : p * r m ≤ R m
  · rw [if_pos ((update_mem_admissible_iff hr hp hpW hp_free).mpr hle)]
  · rw [if_neg ((update_mem_admissible_iff hr hp hpW hp_free).not.mpr hle)]
    symm
    refine Finset.prod_eq_zero (Finset.mem_univ m) ?_
    simp only [Function.update_self]
    exact yCoord_eq_zero_of_gt (hR m) (Nat.lt_of_not_ge hle)

lemma yTuple_double_update_eq_prod {K W₀ : ℕ} {R : Fin K → ℕ} (hR : ∀ j, 2 ≤ R j)
    {r : Fin K → ℕ} (hr : r ∈ admissible K (primorial W₀) R)
    {m₁ m₂ : Fin K} {p₁ p₂ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime)
    (hp₁W : W₀ < p₁) (hp₂W : W₀ < p₂) (hpne : p₁ ≠ p₂)
    (hp₁_free : ∀ j : Fin K, ¬ p₁ ∣ r j) (hp₂_free : ∀ j : Fin K, ¬ p₂ ∣ r j) :
    let r₁ := Function.update r m₁ (p₁ * r m₁)
    let r₁₂ := Function.update r₁ m₂ (p₂ * r₁ m₂)
    yTuple K (primorial W₀) R r₁₂ = ∏ j : Fin K, yCoord (R j) (r₁₂ j) := by
  intro r₁ r₁₂
  have hp₂_free₁ : ∀ j : Fin K, ¬ p₂ ∣ r₁ j := by
    intro j
    by_cases hj : j = m₁
    · subst hj
      simp only [r₁, Function.update_self]
      intro hdvd
      rcases hp₂.dvd_mul.mp hdvd with h1 | h2
      · exact hpne ((Nat.prime_dvd_prime_iff_eq hp₂ hp₁).mp h1).symm
      · exact hp₂_free j h2
    · simp only [r₁, Function.update_of_ne hj]; exact hp₂_free j
  by_cases hle₁ : p₁ * r m₁ ≤ R m₁
  · have hr₁_mem : r₁ ∈ admissible K (primorial W₀) R :=
      (update_mem_admissible_iff hr hp₁ hp₁W hp₁_free).mpr hle₁
    exact yTuple_update_eq_prod hR hr₁_mem hp₂ hp₂W hp₂_free₁
  · have hr₁₂_not : r₁₂ ∉ admissible K (primorial W₀) R := by
      intro hmem
      have hm₁ := (mem_admissible.mp hmem).1 m₁
      by_cases h12 : m₁ = m₂
      · subst h12
        simp only [r₁₂, r₁, Function.update_self] at hm₁
        have : p₁ * r m₁ ≤ p₂ * (p₁ * r m₁) := Nat.le_mul_of_pos_left _ hp₂.pos
        omega
      · simp only [r₁₂, r₁, Function.update_of_ne h12, Function.update_self] at hm₁
        omega
    unfold yTuple
    rw [if_neg hr₁₂_not]
    symm
    refine Finset.prod_eq_zero (Finset.mem_univ m₁) ?_
    by_cases h12 : m₁ = m₂
    · subst h12
      simp only [r₁₂, r₁, Function.update_self]
      have : R m₁ < p₂ * (p₁ * r m₁) := by
        have h1 : p₁ * r m₁ ≤ p₂ * (p₁ * r m₁) := Nat.le_mul_of_pos_left _ hp₂.pos
        omega
      exact yCoord_eq_zero_of_gt (hR m₁) this
    · simp only [r₁₂, r₁, Function.update_of_ne h12, Function.update_self]
      exact yCoord_eq_zero_of_gt (hR m₁) (Nat.lt_of_not_ge hle₁)

/-! ## Single-prime restriction operator `restrictPrime` -/

def restrictPrime {K : ℕ} (p : ℕ) (α : (Fin K → ℕ) → ℝ) (d : Fin K → ℕ) : ℝ :=
  if ∀ j : Fin K, ¬ p ∣ d j then α d else 0

lemma sum_abs_restrictPrime_le {K W : ℕ} {R : Fin K → ℕ} (p : ℕ) (α : (Fin K → ℕ) → ℝ) :
    ∑ d ∈ admissible K W R, |restrictPrime p α d| ≤ ∑ d ∈ admissible K W R, |α d| := by
  apply Finset.sum_le_sum
  intro d _
  unfold restrictPrime
  split_ifs
  · exact le_rfl
  · rw [abs_zero]; exact abs_nonneg _

lemma maynardTransform_restrictPrime_of_dvd {K W : ℕ} {R : Fin K → ℕ}
    {p : ℕ} {α : (Fin K → ℕ) → ℝ} {r : Fin K → ℕ} (hdvd : ∃ j : Fin K, p ∣ r j) :
    maynardTransform K W R (restrictPrime p α) r = 0 := by
  unfold maynardTransform
  suffices h0 : ∑ d ∈ (admissible K W R).filter (fun d => ∀ j, r j ∣ d j),
      restrictPrime p α d / (∏ j : Fin K, (d j : ℝ)) = 0 by
    rw [h0, mul_zero]
  apply Finset.sum_eq_zero
  intro d hd
  obtain ⟨j₀, hj₀⟩ := hdvd
  have hp_d : p ∣ d j₀ := dvd_trans hj₀ ((Finset.mem_filter.mp hd).2 j₀)
  have hnot : ¬ (∀ j : Fin K, ¬ p ∣ d j) := fun h => h j₀ hp_d
  simp [restrictPrime, hnot]

/-- Key helper: for a prime `p` not dividing any `r j`, relate the `p ∣ d m` subsum to
`maynardTransform α (Function.update r m (p * r m))`. -/
lemma sum_div_filter_dvd_prime {K W : ℕ} {R : Fin K → ℕ}
    {p : ℕ} (hp : p.Prime) {α : (Fin K → ℕ) → ℝ}
    {r : Fin K → ℕ} (hr : r ∈ admissible K W R) (hp_free : ∀ j : Fin K, ¬ p ∣ r j)
    (m : Fin K) :
    (∏ j : Fin K, ((ArithmeticFunction.moebius (r j) : ℝ) * ((r j).totient : ℝ))) *
      ∑ d ∈ ((admissible K W R).filter (fun d => ∀ j, r j ∣ d j)).filter (fun d => p ∣ d m),
        α d / (∏ j : Fin K, (d j : ℝ)) =
      -((1 : ℝ) / ((p : ℝ) - 1)) *
        maynardTransform K W R α (Function.update r m (p * r m)) := by
  set r' := Function.update r m (p * r m)
  have hfilter_eq : ((admissible K W R).filter (fun d => ∀ j, r j ∣ d j)).filter (fun d => p ∣ d m) =
      (admissible K W R).filter (fun d => ∀ j, r' j ∣ d j) := by
    ext d
    simp only [mem_filter]
    constructor
    · rintro ⟨⟨hd, hrd⟩, hpd⟩
      refine ⟨hd, fun j => ?_⟩
      by_cases hjm : j = m
      · subst hjm
        simp only [r', Function.update_self]
        have hcop : Nat.Coprime p (r j) := hp.coprime_iff_not_dvd.mpr (hp_free j)
        exact hcop.mul_dvd_of_dvd_of_dvd hpd (hrd j)
      · simp only [r', Function.update_of_ne hjm]; exact hrd j
    · rintro ⟨hd, hr'd⟩
      have hm' : p * r m ∣ d m := by simpa [r'] using hr'd m
      refine ⟨⟨hd, fun j => ?_⟩, dvd_trans (dvd_mul_right p (r m)) hm'⟩
      by_cases hjm : j = m
      · subst hjm; exact dvd_trans (dvd_mul_left (r j) p) hm'
      · simpa [r', hjm] using hr'd j
  rw [hfilter_eq]
  by_cases hr'_mem : r' ∈ admissible K W R
  · rw [sum_div_eq_maynardTransform_div hr'_mem]
    have hcop_pm : Nat.Coprime p (r m) := hp.coprime_iff_not_dvd.mpr (hp_free m)
    have hmu_pm : (ArithmeticFunction.moebius (p * r m) : ℝ) =
        -(ArithmeticFunction.moebius (r m) : ℝ) := by
      have hm := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_pm
      have hcast : (ArithmeticFunction.moebius (p * r m) : ℝ) =
          (ArithmeticFunction.moebius p : ℝ) * (ArithmeticFunction.moebius (r m) : ℝ) := by
        exact_mod_cast hm
      rw [hcast, ArithmeticFunction.moebius_apply_prime hp]
      norm_num
    have htot_pm : ((p * r m).totient : ℝ) = ((p : ℝ) - 1) * ((r m).totient : ℝ) := by
      have ht : (p * r m).totient = (p - 1) * (r m).totient := by
        rw [Nat.totient_mul hcop_pm, Nat.totient_prime hp]
      have hcast : ((p * r m).totient : ℝ) = ((p - 1 : ℕ) : ℝ) * ((r m).totient : ℝ) := by
        exact_mod_cast ht
      rw [hcast, Nat.cast_sub hp.one_le, Nat.cast_one]
    have hprod_rel : (∏ j : Fin K, ((ArithmeticFunction.moebius (r' j) : ℝ) * ((r' j).totient : ℝ))) =
        -(((p : ℝ) - 1) * ∏ j : Fin K, ((ArithmeticFunction.moebius (r j) : ℝ) * ((r j).totient : ℝ))) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ m)]
      conv_rhs => rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ m)]
      have hrest : ∏ j ∈ Finset.univ.erase m,
          ((ArithmeticFunction.moebius (r' j) : ℝ) * ((r' j).totient : ℝ)) =
          ∏ j ∈ Finset.univ.erase m,
          ((ArithmeticFunction.moebius (r j) : ℝ) * ((r j).totient : ℝ)) := by
        apply Finset.prod_congr rfl
        intro j hj
        have hne : j ≠ m := (Finset.mem_erase.mp hj).1
        simp [r', hne]
      rw [hrest]
      simp only [r', Function.update_self, hmu_pm, htot_pm]
      ring
    have hprod_ne : (∏ j : Fin K, ((ArithmeticFunction.moebius (r j) : ℝ) * ((r j).totient : ℝ))) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro j _
      have hj := (mem_admissible.mp hr).1 j
      exact mul_ne_zero (moebius_ne_zero_real_of_squarefree hj.2.2.1) (totient_pos_of_pos hj.1).ne'
    have hp1_ne : (p : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
      linarith
    rw [hprod_rel]
    field_simp
  · have hr'1 : ∀ j, 1 ≤ r' j := update_pos (fun j => ((mem_admissible.mp hr).1 j).1) hp.one_le
    rw [maynardTransform_eq_zero_of_not_mem hr'1 hr'_mem, mul_zero]
    have hemp : (admissible K W R).filter (fun d => ∀ j, r' j ∣ d j) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro d hd hdiv
      exact hr'_mem (admissible_of_dvd hd hr'1 hdiv)
    rw [hemp, Finset.sum_empty, mul_zero]

lemma maynardTransform_restrictPrime {K W : ℕ} {R : Fin K → ℕ}
    {p : ℕ} (hp : p.Prime) (α : (Fin K → ℕ) → ℝ)
    {r : Fin K → ℕ} (hr : r ∈ admissible K W R) (hp_free : ∀ j : Fin K, ¬ p ∣ r j) :
    maynardTransform K W R (restrictPrime p α) r =
      maynardTransform K W R α r +
      (1 : ℝ) / ((p : ℝ) - 1) * ∑ m : Fin K,
        maynardTransform K W R α (Function.update r m (p * r m)) := by
  let D := (admissible K W R).filter (fun d => ∀ j, r j ∣ d j)
  let Dfree := D.filter (fun d => ∀ j, ¬ p ∣ d j)
  let Ddiv : Fin K → Finset (Fin K → ℕ) := fun m => D.filter (fun d => p ∣ d m)
  have hpart : D = Dfree ∪ Finset.univ.biUnion Ddiv := by
    ext d
    simp only [Dfree, Ddiv, mem_union, mem_filter, mem_biUnion, mem_univ, true_and]
    constructor
    · intro hd
      by_cases h : ∀ j : Fin K, ¬ p ∣ d j
      · left; exact ⟨hd, h⟩
      · right; push Not at h; obtain ⟨m, hm⟩ := h; exact ⟨m, hd, hm⟩
    · rintro (⟨hd, _⟩ | ⟨_, hd, _⟩) <;> exact hd
  have hdisj1 : Disjoint Dfree (Finset.univ.biUnion Ddiv) := by
    rw [Finset.disjoint_left]
    intro d h1 h2
    simp only [Dfree, Ddiv, mem_filter, mem_biUnion, mem_univ, true_and] at h1 h2
    obtain ⟨m, _, hm⟩ := h2
    exact h1.2 m hm
  have hdisj2 : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin K)) : Set (Fin K)) Ddiv := by
    intro m₁ _ m₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro d h1 h2
    simp only [Ddiv, D, mem_filter] at h1 h2
    have hcop : Nat.Coprime (d m₁) (d m₂) := (mem_admissible.mp h1.1.1).2 m₁ m₂ hne
    have h1' : p ∣ Nat.gcd (d m₁) (d m₂) := Nat.dvd_gcd h1.2 h2.2
    rw [hcop.gcd_eq_one] at h1'
    exact hp.ne_one (Nat.dvd_one.mp h1')
  have hsum_split : ∑ d ∈ D, α d / (∏ j : Fin K, (d j : ℝ)) =
      (∑ d ∈ Dfree, α d / (∏ j : Fin K, (d j : ℝ))) +
      ∑ m : Fin K, ∑ d ∈ Ddiv m, α d / (∏ j : Fin K, (d j : ℝ)) := by
    conv_lhs => rw [hpart]
    rw [Finset.sum_union hdisj1, Finset.sum_biUnion hdisj2]
  have hfree_eq : ∑ d ∈ D, restrictPrime p α d / (∏ j : Fin K, (d j : ℝ)) =
      ∑ d ∈ Dfree, α d / (∏ j : Fin K, (d j : ℝ)) := by
    dsimp [Dfree]
    conv_rhs => rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro d _
    unfold restrictPrime
    split_ifs <;> simp
  set C := ∏ j : Fin K, ((ArithmeticFunction.moebius (r j) : ℝ) * ((r j).totient : ℝ))
  have h1 : maynardTransform K W R (restrictPrime p α) r =
      maynardTransform K W R α r -
      ∑ m : Fin K, C * ∑ d ∈ Ddiv m, α d / (∏ j : Fin K, (d j : ℝ)) := by
    unfold maynardTransform
    change C * ∑ d ∈ D, restrictPrime p α d / (∏ j : Fin K, (d j : ℝ)) =
      C * (∑ d ∈ D, α d / (∏ j : Fin K, (d j : ℝ))) -
      ∑ m : Fin K, C * ∑ d ∈ Ddiv m, α d / (∏ j : Fin K, (d j : ℝ))
    rw [hfree_eq, hsum_split, mul_add]
    have hmul_div : C * ∑ m : Fin K, ∑ d ∈ Ddiv m, α d / (∏ j : Fin K, (d j : ℝ)) =
        ∑ m : Fin K, C * ∑ d ∈ Ddiv m, α d / (∏ j : Fin K, (d j : ℝ)) :=
      Finset.mul_sum _ _ _
    rw [hmul_div]
    ring
  rw [h1]
  have hdiv_eval : ∀ m : Fin K,
      C * ∑ d ∈ Ddiv m, α d / (∏ j : Fin K, (d j : ℝ)) =
      -((1 : ℝ) / ((p : ℝ) - 1)) * maynardTransform K W R α (Function.update r m (p * r m)) :=
    fun m => sum_div_filter_dvd_prime hp hr hp_free m
  simp_rw [hdiv_eval]
  rw [← Finset.mul_sum]
  ring

/-! ## Iterated prime restriction `restrictFinset` (Cases 2B and 2C) -/

def restrictFinset {K : ℕ} (S : Finset ℕ) (α : (Fin K → ℕ) → ℝ) (d : Fin K → ℕ) : ℝ :=
  if ∀ p ∈ S, ∀ j : Fin K, ¬ p ∣ d j then α d else 0

lemma restrictFinset_empty {K : ℕ} (α : (Fin K → ℕ) → ℝ) :
    restrictFinset ∅ α = α := by
  ext d; simp [restrictFinset]

lemma restrictFinset_insert {K : ℕ} (p : ℕ) (S : Finset ℕ) (α : (Fin K → ℕ) → ℝ) :
    restrictFinset (insert p S) α = restrictPrime p (restrictFinset S α) := by
  ext d
  simp only [restrictFinset, restrictPrime, Finset.mem_insert, forall_eq_or_imp]
  by_cases h1 : ∀ j : Fin K, ¬ p ∣ d j <;> simp [h1]

lemma sum_abs_restrictFinset_le {K W : ℕ} {R : Fin K → ℕ}
    (S : Finset ℕ) (α : (Fin K → ℕ) → ℝ) :
    ∑ d ∈ admissible K W R, |restrictFinset S α d| ≤ ∑ d ∈ admissible K W R, |α d| := by
  apply Finset.sum_le_sum
  intro d _
  unfold restrictFinset
  split_ifs
  · exact le_rfl
  · rw [abs_zero]; exact abs_nonneg _

lemma restrictFinset_eq_zero_of_not_coprime {K W : ℕ} {R : Fin K → ℕ}
    {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (α : (Fin K → ℕ) → ℝ) :
    ∀ d ∈ admissible K W R, (∃ j, ¬ Nat.Coprime (d j) (∏ p ∈ S, p)) →
      restrictFinset S α d = 0 := by
  intro d _ ⟨j, hnc⟩
  have hex : ∃ p ∈ S, p ∣ d j := by
    by_contra hall
    push Not at hall
    apply hnc
    refine Nat.Coprime.prod_right fun p hp => ?_
    exact ((hS p hp).coprime_iff_not_dvd.mpr (hall p hp)).symm
  obtain ⟨p, hpS, hpd⟩ := hex
  unfold restrictFinset
  rw [if_neg (fun h => h p hpS j hpd)]

lemma sieveEval_restrictFinset_eq {K W : ℕ} {R : Fin K → ℕ}
    {S : Finset ℕ} (α : (Fin K → ℕ) → ℝ) {n : ℕ}
    (hfree : ∀ p ∈ S, ∀ j : Fin K, p ≤ R j → ¬ p ∣ n - (j.1 + 1)) :
    sieveEval K W R (restrictFinset S α) n = sieveEval K W R α n := by
  unfold sieveEval
  apply Finset.sum_congr rfl
  intro d hd
  by_cases hdiv : ∀ j : Fin K, d j ∣ n - (j.1 + 1)
  · rw [if_pos hdiv, if_pos hdiv]
    unfold restrictFinset
    rw [if_pos]
    intro p hpS j hpd
    have hdj := (mem_admissible.mp hd).1 j
    have hpR : p ≤ R j := le_trans (Nat.le_of_dvd (by omega) hpd) hdj.2.1
    exact hfree p hpS j hpR (dvd_trans hpd (hdiv j))
  · rw [if_neg hdiv, if_neg hdiv]

lemma restrictFinset_transform_props {K W₀ : ℕ} {R : Fin K → ℕ}
    (hW₀ : 2 ≤ W₀) (hR : ∀ j, 2 ≤ R j)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ W₀ < p) :
    let W := primorial W₀
    let z := maynardTransform K W R (restrictFinset S (lamFromY K W R (yTuple K W R)))
    (∀ r ∈ admissible K W R, 0 ≤ z r) ∧
    (∀ r t, r ∈ admissible K W R → t ∈ admissible K W R → (∀ j, r j ∣ t j) → z t ≤ z r) ∧
    (∀ r ∈ admissible K W R, z r ≤ (1 + (K : ℝ) / (W₀ : ℝ)) ^ S.card * yTuple K W R r) := by
  set W := primorial W₀
  dsimp only
  induction S using Finset.induction_on with
  | empty =>
    have heq : ∀ r ∈ admissible K W R,
        maynardTransform K W R (restrictFinset ∅ (lamFromY K W R (yTuple K W R))) r =
        yTuple K W R r := by
      intro r hr
      rw [restrictFinset_empty, maynardTransform_lamFromY _ hr]
    refine ⟨fun r hr => by rw [heq r hr]; exact yTuple_nonneg K W R r,
            fun r t hr ht hdvd => by rw [heq r hr, heq t ht]; exact yTuple_antitone_dvd hR hr ht hdvd,
            fun r hr => by rw [heq r hr]; simp⟩
  | insert p S hpS ih =>
    have hS' : ∀ q ∈ S, q.Prime ∧ W₀ < q := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have ⟨hp_prime, hp_gt⟩ := hS p (Finset.mem_insert_self p S)
    obtain ⟨hnonneg, hmono, hbound⟩ := ih hS'
    set αS := restrictFinset S (lamFromY K W R (yTuple K W R))
    set zS := maynardTransform K W R αS
    set zP := maynardTransform K W R (restrictPrime p αS)
    have hzP_eq : maynardTransform K W R (restrictFinset (insert p S) (lamFromY K W R (yTuple K W R))) = zP := by
      rw [restrictFinset_insert]
    rw [hzP_eq]
    have hzS_nonneg_all : ∀ r : Fin K → ℕ, (∀ j, 1 ≤ r j) → 0 ≤ zS r := by
      intro r hr1
      by_cases hmem : r ∈ admissible K W R
      · exact hnonneg r hmem
      · dsimp [zS]; rw [maynardTransform_eq_zero_of_not_mem hr1 hmem]
    have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
      linarith
    have hinv_le : (1 : ℝ) / ((p : ℝ) - 1) ≤ 1 / (W₀ : ℝ) := by
      have hWpos : (0 : ℝ) < (W₀ : ℝ) := by exact_mod_cast (show 0 < W₀ by omega)
      have hle : (W₀ : ℝ) ≤ (p : ℝ) - 1 := by
        have hnat : W₀ + 1 ≤ p := hp_gt
        have hcast : (W₀ : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hnat
        linarith
      exact one_div_le_one_div_of_le hWpos hle
    have hP_nonneg : ∀ r ∈ admissible K W R, 0 ≤ zP r := by
      intro r hr
      by_cases hfree : ∀ j : Fin K, ¬ p ∣ r j
      · dsimp [zP]
        rw [maynardTransform_restrictPrime hp_prime αS hr hfree]
        refine add_nonneg (hnonneg r hr) (mul_nonneg (by positivity) (Finset.sum_nonneg fun m _ => ?_))
        exact hzS_nonneg_all _ (update_pos (fun j => ((mem_admissible.mp hr).1 j).1) hp_prime.one_le)
      · push Not at hfree
        dsimp [zP]
        rw [maynardTransform_restrictPrime_of_dvd hfree]
    refine ⟨hP_nonneg, ?_, ?_⟩
    · intro r t hr ht hdvd
      by_cases ht_free : ∀ j : Fin K, ¬ p ∣ t j
      · have hr_free : ∀ j : Fin K, ¬ p ∣ r j := fun j hpr => ht_free j (dvd_trans hpr (hdvd j))
        dsimp [zP]
        rw [maynardTransform_restrictPrime hp_prime αS hr hr_free,
            maynardTransform_restrictPrime hp_prime αS ht ht_free]
        refine add_le_add (hmono r t hr ht hdvd)
          (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => ?_) (by positivity))
        set r' := Function.update r m (p * r m)
        set t' := Function.update t m (p * t m)
        have hdvd' : ∀ j, r' j ∣ t' j := by
          intro j
          by_cases hjm : j = m
          · subst hjm; simp only [r', t', Function.update_self]; exact mul_dvd_mul_left p (hdvd j)
          · simp only [r', t', Function.update_of_ne hjm]; exact hdvd j
        have hr'1 : ∀ j, 1 ≤ r' j := update_pos (fun j => ((mem_admissible.mp hr).1 j).1) hp_prime.one_le
        have ht'1 : ∀ j, 1 ≤ t' j := update_pos (fun j => ((mem_admissible.mp ht).1 j).1) hp_prime.one_le
        by_cases ht'_mem : t' ∈ admissible K W R
        · exact hmono r' t' (admissible_of_dvd ht'_mem hr'1 hdvd') ht'_mem hdvd'
        · rw [maynardTransform_eq_zero_of_not_mem ht'1 ht'_mem]
          exact hzS_nonneg_all r' hr'1
      · push Not at ht_free
        have ht0 : zP t = 0 := maynardTransform_restrictPrime_of_dvd ht_free
        rw [ht0]
        exact hP_nonneg r hr
    · intro r hr
      rw [Finset.card_insert_of_notMem hpS, pow_succ']
      by_cases hfree : ∀ j : Fin K, ¬ p ∣ r j
      · dsimp [zP]
        rw [maynardTransform_restrictPrime hp_prime αS hr hfree]
        have hsum_le : ∑ m : Fin K, zS (Function.update r m (p * r m)) ≤ (K : ℝ) * zS r := by
          calc ∑ m : Fin K, zS (Function.update r m (p * r m))
              ≤ ∑ _m : Fin K, zS r := by
                apply Finset.sum_le_sum
                intro m _
                set r' := Function.update r m (p * r m)
                have hr'1 : ∀ j, 1 ≤ r' j :=
                  update_pos (fun j => ((mem_admissible.mp hr).1 j).1) hp_prime.one_le
                by_cases hr'_mem : r' ∈ admissible K W R
                · apply hmono r r' hr hr'_mem
                  intro j
                  by_cases hjm : j = m
                  · subst hjm; simp only [r', Function.update_self]; exact dvd_mul_left _ _
                  · simp only [r', Function.update_of_ne hjm]; exact dvd_refl _
                · dsimp [zS]; rw [maynardTransform_eq_zero_of_not_mem hr'1 hr'_mem]
                  exact hnonneg r hr
            _ = (K : ℝ) * zS r := by simp [Finset.sum_const, nsmul_eq_mul]
        have hstep : zS r + (1 : ℝ) / ((p : ℝ) - 1) * ∑ m : Fin K, zS (Function.update r m (p * r m)) ≤
            (1 + (K : ℝ) / (W₀ : ℝ)) * zS r := by
          have h1 : (1 : ℝ) / ((p : ℝ) - 1) * ∑ m : Fin K, zS (Function.update r m (p * r m)) ≤
              (1 : ℝ) / (W₀ : ℝ) * ((K : ℝ) * zS r) :=
            mul_le_mul hinv_le hsum_le
              (Finset.sum_nonneg fun m _ =>
                hzS_nonneg_all _ (update_pos (fun j => ((mem_admissible.mp hr).1 j).1) hp_prime.one_le))
              (by positivity)
          have hEq : (1 : ℝ) / (W₀ : ℝ) * ((K : ℝ) * zS r) = ((K : ℝ) / (W₀ : ℝ)) * zS r := by ring
          linarith
        calc zS r + (1 : ℝ) / ((p : ℝ) - 1) * ∑ m : Fin K, zS (Function.update r m (p * r m))
            ≤ (1 + (K : ℝ) / (W₀ : ℝ)) * zS r := hstep
          _ ≤ (1 + (K : ℝ) / (W₀ : ℝ)) *
              ((1 + (K : ℝ) / (W₀ : ℝ)) ^ S.card * yTuple K W R r) :=
              mul_le_mul_of_nonneg_left (hbound r hr) (by positivity)
          _ = (1 + (K : ℝ) / (W₀ : ℝ)) * (1 + (K : ℝ) / (W₀ : ℝ)) ^ S.card * yTuple K W R r := by ring
      · push Not at hfree
        have hr0 : zP r = 0 := maynardTransform_restrictPrime_of_dvd hfree
        rw [hr0]
        have := yTuple_nonneg K W R r
        positivity

/-- Master upper bound for `sieveWeightSum` at squarefree moduli `q = ∏ p ∈ S, p` (Cases 2B and 2C). -/
lemma sieveWeightSum_restrictFinset_le {K W₀ X k : ℕ} {R : Fin K → ℕ}
    (hKW : K ≤ W₀) (hW₀ : 2 ≤ W₀) (hR : ∀ j, 2 ≤ R j) (hX : max K k ≤ X)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ W₀ < p)
    (hfree : ∀ n ∈ (Finset.Ioc X (2 * X)).filter (fun n => primorial W₀ ∣ n ∧ (∏ p ∈ S, p) ∣ n - k),
      ∀ p ∈ S, ∀ j : Fin K, p ≤ R j → ¬ p ∣ n - (j.1 + 1)) :
    let W := primorial W₀
    let q := ∏ p ∈ S, p
    let lam := lamFromY K W R (yTuple K W R)
    sieveWeightSum K W R lam X k q ≤
      ((X : ℝ) / ((W : ℝ) * (q : ℝ))) *
        Real.exp ((K : ℝ) ^ 2 / ((W₀ : ℝ) - 1)) *
        (1 + (K : ℝ) / (W₀ : ℝ)) ^ (2 * S.card) *
        diagSum K W R (yTuple K W R) +
      (∏ j : Fin K, (R j : ℝ)) ^ 6 := by
  intro W q lam
  set αS := restrictFinset S lam
  have hS_prime : ∀ p ∈ S, p.Prime := fun p hp => (hS p hp).1
  have hq_pos : 1 ≤ q := Finset.one_le_prod' fun p hp => (hS p hp).1.one_le
  have hqW : Nat.Coprime q W := by
    refine Nat.Coprime.prod_left fun p hp => ?_
    exact (hS p hp).1.coprime_iff_not_dvd.mpr fun hdvd =>
      absurd ((hS p hp).1.dvd_primorial_iff.mp hdvd) (by have := (hS p hp).2; omega)
  have heval_eq : sieveWeightSum K W R lam X k q = sieveWeightSum K W R αS X k q := by
    unfold sieveWeightSum
    apply Finset.sum_congr rfl
    intro n hn
    rw [sieveEval_restrictFinset_eq lam (hfree n hn)]
  rw [heval_eq]
  have happrox := sieveWeightSum_approx (R := R) hKW hX hq_pos hqW
    (restrictFinset_eq_zero_of_not_coprime (W := W) (R := R) hS_prime lam)
  obtain ⟨hnonneg, hmono, hbound⟩ := restrictFinset_transform_props hW₀ hR S hS
  have hquad := quadForm_bounds_of_monotone hW₀ hnonneg hmono
  have hdiag_le : diagSum K W R (maynardTransform K W R αS) ≤
      (1 + (K : ℝ) / (W₀ : ℝ)) ^ (2 * S.card) * diagSum K W R (yTuple K W R) := by
    unfold diagSum
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro u hu
    have h1 : (maynardTransform K W R αS u) ^ 2 ≤
        ((1 + (K : ℝ) / (W₀ : ℝ)) ^ S.card * yTuple K W R u) ^ 2 :=
      pow_le_pow_left₀ (hnonneg u hu) (hbound u hu) 2
    have h2 : ((1 + (K : ℝ) / (W₀ : ℝ)) ^ S.card * yTuple K W R u) ^ 2 =
        (1 + (K : ℝ) / (W₀ : ℝ)) ^ (2 * S.card) * (yTuple K W R u) ^ 2 := by
      rw [mul_pow, ← pow_mul, mul_comm S.card 2]
    have hden_pos : (0 : ℝ) < ∏ j : Fin K, ((u j).totient : ℝ) :=
      Finset.prod_pos fun j _ => totient_pos_of_pos ((mem_admissible.mp hu).1 j).1
    calc (maynardTransform K W R αS u) ^ 2 / (∏ j : Fin K, ((u j).totient : ℝ))
        ≤ ((1 + (K : ℝ) / (W₀ : ℝ)) ^ (2 * S.card) * (yTuple K W R u) ^ 2) /
          (∏ j : Fin K, ((u j).totient : ℝ)) :=
          div_le_div_of_nonneg_right (h2 ▸ h1) hden_pos.le
      _ = (1 + (K : ℝ) / (W₀ : ℝ)) ^ (2 * S.card) *
          ((yTuple K W R u) ^ 2 / (∏ j : Fin K, ((u j).totient : ℝ))) := by ring
  have hquad_le : quadForm K W R αS ≤
      Real.exp ((K : ℝ) ^ 2 / ((W₀ : ℝ) - 1)) *
      (1 + (K : ℝ) / (W₀ : ℝ)) ^ (2 * S.card) *
      diagSum K W R (yTuple K W R) := by
    have h1 : quadForm K W R αS ≤
        Real.exp ((K : ℝ) ^ 2 / ((W₀ : ℝ) - 1)) * diagSum K W R (maynardTransform K W R αS) := by
      have := (abs_le.mp hquad).2
      linarith
    calc quadForm K W R αS
        ≤ Real.exp ((K : ℝ) ^ 2 / ((W₀ : ℝ) - 1)) * diagSum K W R (maynardTransform K W R αS) := h1
      _ ≤ Real.exp ((K : ℝ) ^ 2 / ((W₀ : ℝ) - 1)) *
          ((1 + (K : ℝ) / (W₀ : ℝ)) ^ (2 * S.card) * diagSum K W R (yTuple K W R)) :=
          mul_le_mul_of_nonneg_left hdiag_le (Real.exp_pos _).le
      _ = _ := by ring
  have hL1 : (∑ d ∈ admissible K W R, |αS d|) ^ 2 ≤ (∏ j : Fin K, (R j : ℝ)) ^ 6 := by
    have h1 : ∑ d ∈ admissible K W R, |αS d| ≤ (∏ j : Fin K, (R j : ℝ)) ^ 3 :=
      (sum_abs_restrictFinset_le S lam).trans
        (sum_abs_lamFromY_le fun r _ => by
          rw [abs_of_nonneg (yTuple_nonneg K W R r)]; exact yTuple_le_one hR r)
    have h2 : ((∏ j : Fin K, (R j : ℝ)) ^ 3) ^ 2 = (∏ j : Fin K, (R j : ℝ)) ^ 6 := by ring
    exact h2 ▸ pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) h1 2
  have h3 := (abs_le.mp happrox).2
  have h4 : ((X : ℝ) / ((W : ℝ) * (q : ℝ))) * quadForm K W R αS ≤
      ((X : ℝ) / ((W : ℝ) * (q : ℝ))) *
        (Real.exp ((K : ℝ) ^ 2 / ((W₀ : ℝ) - 1)) *
         (1 + (K : ℝ) / (W₀ : ℝ)) ^ (2 * S.card) *
         diagSum K W R (yTuple K W R)) :=
    mul_le_mul_of_nonneg_left hquad_le (by positivity)
  linarith

/-! ## Single-prime shift operator `shiftPrime` and double-shift bound (Case 2A) -/

def shiftPrime {K : ℕ} (k : Fin K) (p : ℕ) (α : (Fin K → ℕ) → ℝ) (d : Fin K → ℕ) : ℝ :=
  if ∀ j : Fin K, ¬ p ∣ d j then α d + α (Function.update d k (p * d k)) else 0

lemma sum_abs_shiftPrime_le {K W : ℕ} {R : Fin K → ℕ}
    (k : Fin K) {p : ℕ} (hp : p.Prime) {α : (Fin K → ℕ) → ℝ}
    (hsupp : ∀ d, d ∉ admissible K W R → α d = 0) :
    ∑ d ∈ admissible K W R, |shiftPrime k p α d| ≤ ∑ d ∈ admissible K W R, |α d| := by
  let Dfree := (admissible K W R).filter (fun d => ∀ j : Fin K, ¬ p ∣ d j)
  let Ddiv := (admissible K W R).filter (fun d => p ∣ d k)
  have hdisj : Disjoint Dfree Ddiv := by
    rw [Finset.disjoint_left]
    intro d h1 h2
    exact (Finset.mem_filter.mp h1).2 k (Finset.mem_filter.mp h2).2
  have h1 : ∑ d ∈ admissible K W R, |shiftPrime k p α d| ≤
      (∑ d ∈ Dfree, |α d|) + ∑ d ∈ Dfree, |α (Function.update d k (p * d k))| := by
    calc ∑ d ∈ admissible K W R, |shiftPrime k p α d|
        = ∑ d ∈ Dfree, |α d + α (Function.update d k (p * d k))| := by
          dsimp [Dfree]; rw [Finset.sum_filter]
          apply Finset.sum_congr rfl; intro d _
          unfold shiftPrime; split_ifs <;> simp
      _ ≤ ∑ d ∈ Dfree, (|α d| + |α (Function.update d k (p * d k))|) :=
          Finset.sum_le_sum fun d _ => abs_add_le _ _
      _ = _ := Finset.sum_add_distrib
  have h2 : ∑ d ∈ Dfree, |α (Function.update d k (p * d k))| ≤ ∑ d ∈ Ddiv, |α d| := by
    let Dfree_in := Dfree.filter (fun d => Function.update d k (p * d k) ∈ admissible K W R)
    have hcut : ∑ d ∈ Dfree, |α (Function.update d k (p * d k))| =
        ∑ d ∈ Dfree_in, |α (Function.update d k (p * d k))| := by
      dsimp [Dfree_in]
      conv_rhs => rw [Finset.sum_filter]
      apply Finset.sum_congr rfl; intro d _
      split_ifs with hm
      · rfl
      · rw [hsupp _ hm, abs_zero]
    rw [hcut]
    refine sum_le_sum_of_maps_to_injOn (fun d => Function.update d k (p * d k))
      ?_ ?_ (fun _ _ => abs_nonneg _) (fun _ _ => le_rfl)
    · intro d hd
      have hmem := (Finset.mem_filter.mp hd).2
      exact Finset.mem_filter.mpr ⟨hmem, by simp⟩
    · intro d₁ hd₁ d₂ hd₂ heq
      ext j
      by_cases hjk : j = k
      · subst hjk
        have h := congr_fun heq j
        simp only [Function.update_self] at h
        exact Nat.eq_of_mul_eq_mul_left hp.pos h
      · have h := congr_fun heq j
        simpa [Function.update_of_ne hjk] using h
  have hsub : Dfree ∪ Ddiv ⊆ admissible K W R :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  calc ∑ d ∈ admissible K W R, |shiftPrime k p α d|
      ≤ (∑ d ∈ Dfree, |α d|) + ∑ d ∈ Ddiv, |α d| := by linarith
    _ = ∑ d ∈ Dfree ∪ Ddiv, |α d| := (Finset.sum_union hdisj).symm
    _ ≤ ∑ d ∈ admissible K W R, |α d| :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _

lemma sieveEval_shiftPrime_eq {K W : ℕ} {R : Fin K → ℕ}
    (k : Fin K) {p : ℕ} (hp : p.Prime) {α : (Fin K → ℕ) → ℝ}
    (hsupp : ∀ d, d ∉ admissible K W R → α d = 0)
    {n : ℕ} (hpnk : p ∣ n - (k.1 + 1)) (hp_other : ∀ m : Fin K, m ≠ k → ¬ p ∣ n - (m.1 + 1)) :
    sieveEval K W R (shiftPrime k p α) n = sieveEval K W R α n := by
  let S_n := (admissible K W R).filter (fun d => ∀ j : Fin K, d j ∣ n - (j.1 + 1))
  let S_free := S_n.filter (fun d => ∀ j : Fin K, ¬ p ∣ d j)
  let S_div := S_n.filter (fun d => p ∣ d k)
  have hpart : S_n = S_free ∪ S_div := by
    ext d
    simp only [S_free, S_div, mem_union, mem_filter]
    constructor
    · intro hd
      by_cases h : ∀ j : Fin K, ¬ p ∣ d j
      · left; exact ⟨hd, h⟩
      · right
        push Not at h
        obtain ⟨m, hm⟩ := h
        have hmk : m = k := by
          by_contra hne
          exact hp_other m hne (dvd_trans hm ((Finset.mem_filter.mp hd).2 m))
        exact ⟨hd, hmk ▸ hm⟩
    · rintro (⟨hd, _⟩ | ⟨hd, _⟩) <;> exact hd
  have hdisj : Disjoint S_free S_div := by
    rw [Finset.disjoint_left]
    intro d h1 h2
    exact (Finset.mem_filter.mp h1).2 k (Finset.mem_filter.mp h2).2
  have hlhs : sieveEval K W R (shiftPrime k p α) n =
      (∑ d ∈ S_free, α d) + ∑ d ∈ S_free, α (Function.update d k (p * d k)) := by
    unfold sieveEval
    rw [← Finset.sum_filter]
    change ∑ d ∈ S_n, shiftPrime k p α d = _
    have hfilt : ∑ d ∈ S_n, shiftPrime k p α d =
        ∑ d ∈ S_free, (α d + α (Function.update d k (p * d k))) := by
      dsimp [S_free]
      conv_rhs => rw [Finset.sum_filter]
      apply Finset.sum_congr rfl; intro d _
      unfold shiftPrime; split_ifs <;> simp
    rw [hfilt, Finset.sum_add_distrib]
  have hbij : ∑ d ∈ S_free, α (Function.update d k (p * d k)) = ∑ d ∈ S_div, α d := by
    let S_free_in := S_free.filter (fun d => Function.update d k (p * d k) ∈ admissible K W R)
    have hcut : ∑ d ∈ S_free, α (Function.update d k (p * d k)) =
        ∑ d ∈ S_free_in, α (Function.update d k (p * d k)) := by
      dsimp [S_free_in]
      conv_rhs => rw [Finset.sum_filter]
      apply Finset.sum_congr rfl; intro d _
      split_ifs with hm
      · rfl
      · exact hsupp _ hm
    rw [hcut]
    refine Finset.sum_bij (fun d _ => Function.update d k (p * d k)) ?_ ?_ ?_ ?_
    · intro d hd
      have hd_free := (Finset.mem_filter.mp hd).1
      have hd_adm := (Finset.mem_filter.mp hd).2
      have hd_Sn := (Finset.mem_filter.mp hd_free).1
      have hd_np := (Finset.mem_filter.mp hd_free).2
      have hd_div := (Finset.mem_filter.mp hd_Sn).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hd_adm, fun j => ?_⟩, by simp⟩
      by_cases hjk : j = k
      · subst hjk
        simp only [Function.update_self]
        exact (hp.coprime_iff_not_dvd.mpr (hd_np j)).mul_dvd_of_dvd_of_dvd hpnk (hd_div j)
      · simp only [Function.update_of_ne hjk]; exact hd_div j
    · intro d₁ _ d₂ _ heq
      ext j
      by_cases hjk : j = k
      · subst hjk
        have h := congr_fun heq j; simp only [Function.update_self] at h
        exact Nat.eq_of_mul_eq_mul_left hp.pos h
      · have h := congr_fun heq j; simpa [Function.update_of_ne hjk] using h
    · intro d hd
      have hd_Sn := (Finset.mem_filter.mp hd).1
      have hpd : p ∣ d k := (Finset.mem_filter.mp hd).2
      have hd_adm := (Finset.mem_filter.mp hd_Sn).1
      have hd_div := (Finset.mem_filter.mp hd_Sn).2
      let d' := Function.update d k (d k / p)
      have hd'_upd : Function.update d' k (p * d' k) = d := by
        ext j
        by_cases hjk : j = k
        · subst hjk; simp only [d', Function.update_self]; exact Nat.mul_div_cancel' hpd
        · simp only [d', Function.update_of_ne hjk]
      have hd'_dvd : ∀ j, d' j ∣ d j := by
        intro j
        by_cases hjk : j = k
        · subst hjk; simp only [d', Function.update_self]; exact Nat.div_dvd_of_dvd hpd
        · simp only [d', Function.update_of_ne hjk]; exact dvd_refl _
      have hd'_pos : ∀ j, 1 ≤ d' j := by
        intro j
        have hj := (mem_admissible.mp hd_adm).1 j
        by_cases hjk : j = k
        · subst hjk; simp only [d', Function.update_self]
          exact Nat.div_pos (Nat.le_of_dvd (by omega) hpd) hp.pos
        · simp only [d', Function.update_of_ne hjk]; exact hj.1
      have hd'_adm : d' ∈ admissible K W R := admissible_of_dvd hd_adm hd'_pos hd'_dvd
      have hd'_np : ∀ j : Fin K, ¬ p ∣ d' j := by
        intro j hpj
        by_cases hjk : j = k
        · subst hjk
          simp only [d', Function.update_self] at hpj
          have hcop := coprime_div_of_squarefree ((mem_admissible.mp hd_adm).1 j).2.2.1 hpd
          have h1 : p ∣ Nat.gcd p (d j / p) := Nat.dvd_gcd (dvd_refl p) hpj
          rw [hcop.gcd_eq_one] at h1
          exact hp.ne_one (Nat.dvd_one.mp h1)
        · simp only [d', Function.update_of_ne hjk] at hpj
          have hcop := (mem_admissible.mp hd_adm).2 k j (Ne.symm hjk)
          have h1 : p ∣ Nat.gcd (d k) (d j) := Nat.dvd_gcd hpd hpj
          rw [hcop.gcd_eq_one] at h1
          exact hp.ne_one (Nat.dvd_one.mp h1)
      refine ⟨d', ?_, hd'_upd⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨hd'_adm, fun j => dvd_trans (hd'_dvd j) (hd_div j)⟩, hd'_np⟩, hd'_upd.symm ▸ hd_adm⟩
    · intro _ _; rfl
  have hrhs : sieveEval K W R α n = (∑ d ∈ S_free, α d) + ∑ d ∈ S_div, α d := by
    unfold sieveEval
    rw [← Finset.sum_filter]
    change ∑ d ∈ S_n, α d = _
    rw [hpart, Finset.sum_union hdisj]
  rw [hlhs, hbij, hrhs]

lemma maynardTransform_shiftPrime_of_dvd {K W : ℕ} {R : Fin K → ℕ}
    (k : Fin K) {p : ℕ} {α : (Fin K → ℕ) → ℝ} {r : Fin K → ℕ} (hdvd : ∃ j : Fin K, p ∣ r j) :
    maynardTransform K W R (shiftPrime k p α) r = 0 := by
  unfold maynardTransform
  suffices h0 : ∑ d ∈ (admissible K W R).filter (fun d => ∀ j, r j ∣ d j),
      shiftPrime k p α d / (∏ j : Fin K, (d j : ℝ)) = 0 by
    rw [h0, mul_zero]
  apply Finset.sum_eq_zero
  intro d hd
  obtain ⟨j₀, hj₀⟩ := hdvd
  have hp_d : p ∣ d j₀ := dvd_trans hj₀ ((Finset.mem_filter.mp hd).2 j₀)
  have hnot : ¬ (∀ j : Fin K, ¬ p ∣ d j) := fun h => h j₀ hp_d
  simp [shiftPrime, hnot]

lemma maynardTransform_shiftPrime {K W : ℕ} {R : Fin K → ℕ}
    (k : Fin K) {p : ℕ} (hp : p.Prime) {α : (Fin K → ℕ) → ℝ}
    (hsupp : ∀ d, d ∉ admissible K W R → α d = 0)
    {r : Fin K → ℕ} (hr : r ∈ admissible K W R) (hp_free : ∀ j : Fin K, ¬ p ∣ r j) :
    maynardTransform K W R (shiftPrime k p α) r =
      (maynardTransform K W R α r -
        maynardTransform K W R α (Function.update r k (p * r k))) +
      (1 : ℝ) / ((p : ℝ) - 1) * ∑ m ∈ Finset.univ.erase k,
        maynardTransform K W R α (Function.update r m (p * r m)) := by
  let D := (admissible K W R).filter (fun d => ∀ j, r j ∣ d j)
  let Dfree := D.filter (fun d => ∀ j, ¬ p ∣ d j)
  let Ddivk := D.filter (fun d => p ∣ d k)
  have hsplit : maynardTransform K W R (shiftPrime k p α) r =
      maynardTransform K W R (restrictPrime p α) r +
      (∏ j : Fin K, ((ArithmeticFunction.moebius (r j) : ℝ) * ((r j).totient : ℝ))) *
        ∑ d ∈ Dfree, α (Function.update d k (p * d k)) / (∏ j : Fin K, (d j : ℝ)) := by
    unfold maynardTransform
    rw [← mul_add]
    congr 1
    have hsum : ∑ d ∈ D, shiftPrime k p α d / (∏ j : Fin K, (d j : ℝ)) =
        (∑ d ∈ D, restrictPrime p α d / (∏ j : Fin K, (d j : ℝ))) +
        ∑ d ∈ Dfree, α (Function.update d k (p * d k)) / (∏ j : Fin K, (d j : ℝ)) := by
      dsimp [Dfree]
      conv_rhs => arg 2; rw [Finset.sum_filter]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro d _
      unfold shiftPrime restrictPrime
      split_ifs <;> ring
    exact hsum
  have hbij : ∑ d ∈ Dfree, α (Function.update d k (p * d k)) / (∏ j : Fin K, (d j : ℝ)) =
      (p : ℝ) * ∑ d ∈ Ddivk, α d / (∏ j : Fin K, (d j : ℝ)) := by
    let Dfree_in := Dfree.filter (fun d => Function.update d k (p * d k) ∈ admissible K W R)
    have hcut : ∑ d ∈ Dfree, α (Function.update d k (p * d k)) / (∏ j : Fin K, (d j : ℝ)) =
        ∑ d ∈ Dfree_in, α (Function.update d k (p * d k)) / (∏ j : Fin K, (d j : ℝ)) := by
      dsimp [Dfree_in]
      conv_rhs => rw [Finset.sum_filter]
      apply Finset.sum_congr rfl; intro d _
      split_ifs with hm
      · rfl
      · rw [hsupp _ hm, zero_div]
    rw [hcut, Finset.mul_sum]
    refine Finset.sum_bij (fun d _ => Function.update d k (p * d k)) ?_ ?_ ?_ ?_
    · intro d hd
      have hd_free := (Finset.mem_filter.mp hd).1
      have hd_adm := (Finset.mem_filter.mp hd).2
      have hd_D := (Finset.mem_filter.mp hd_free).1
      have hd_rd := (Finset.mem_filter.mp hd_D).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hd_adm, fun j => ?_⟩, by simp⟩
      by_cases hjk : j = k
      · subst hjk; simp only [Function.update_self]; exact dvd_mul_of_dvd_right (hd_rd j) p
      · simp only [Function.update_of_ne hjk]; exact hd_rd j
    · intro d₁ _ d₂ _ heq
      ext j
      by_cases hjk : j = k
      · subst hjk
        have h := congr_fun heq j; simp only [Function.update_self] at h
        exact Nat.eq_of_mul_eq_mul_left hp.pos h
      · have h := congr_fun heq j; simpa [Function.update_of_ne hjk] using h
    · intro d hd
      have hd_D := (Finset.mem_filter.mp hd).1
      have hpd : p ∣ d k := (Finset.mem_filter.mp hd).2
      have hd_adm := (Finset.mem_filter.mp hd_D).1
      have hd_rd := (Finset.mem_filter.mp hd_D).2
      let d' := Function.update d k (d k / p)
      have hd'_upd : Function.update d' k (p * d' k) = d := by
        ext j
        by_cases hjk : j = k
        · subst hjk; simp only [d', Function.update_self]; exact Nat.mul_div_cancel' hpd
        · simp only [d', Function.update_of_ne hjk]
      have hd'_dvd : ∀ j, d' j ∣ d j := by
        intro j
        by_cases hjk : j = k
        · subst hjk; simp only [d', Function.update_self]; exact Nat.div_dvd_of_dvd hpd
        · simp only [d', Function.update_of_ne hjk]; exact dvd_refl _
      have hd'_pos : ∀ j, 1 ≤ d' j := by
        intro j
        have hj := (mem_admissible.mp hd_adm).1 j
        by_cases hjk : j = k
        · subst hjk; simp only [d', Function.update_self]
          exact Nat.div_pos (Nat.le_of_dvd (by omega) hpd) hp.pos
        · simp only [d', Function.update_of_ne hjk]; exact hj.1
      have hd'_adm : d' ∈ admissible K W R := admissible_of_dvd hd_adm hd'_pos hd'_dvd
      have hd'_rd : ∀ j, r j ∣ d' j := by
        intro j
        by_cases hjk : j = k
        · subst hjk
          simp only [d', Function.update_self]
          have hcop : Nat.Coprime (r j) p := (hp.coprime_iff_not_dvd.mpr (hp_free j)).symm
          have hr_mul : r j ∣ p * (d j / p) := by rw [Nat.mul_div_cancel' hpd]; exact hd_rd j
          exact hcop.dvd_of_dvd_mul_left hr_mul
        · simp only [d', Function.update_of_ne hjk]; exact hd_rd j
      have hd'_np : ∀ j : Fin K, ¬ p ∣ d' j := by
        intro j hpj
        by_cases hjk : j = k
        · subst hjk
          simp only [d', Function.update_self] at hpj
          have hcop := coprime_div_of_squarefree ((mem_admissible.mp hd_adm).1 j).2.2.1 hpd
          have h1 : p ∣ Nat.gcd p (d j / p) := Nat.dvd_gcd (dvd_refl p) hpj
          rw [hcop.gcd_eq_one] at h1
          exact hp.ne_one (Nat.dvd_one.mp h1)
        · simp only [d', Function.update_of_ne hjk] at hpj
          have hcop := (mem_admissible.mp hd_adm).2 k j (Ne.symm hjk)
          have h1 : p ∣ Nat.gcd (d k) (d j) := Nat.dvd_gcd hpd hpj
          rw [hcop.gcd_eq_one] at h1
          exact hp.ne_one (Nat.dvd_one.mp h1)
      refine ⟨d', ?_, hd'_upd⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hd'_adm, hd'_rd⟩, hd'_np⟩,
        hd'_upd.symm ▸ hd_adm⟩
    · intro d hd
      have hprod : ∏ j : Fin K, ((Function.update d k (p * d k) j : ℕ) : ℝ) =
          (p : ℝ) * ∏ j : Fin K, (d j : ℝ) := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
        conv_rhs => rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
        have hrest : ∏ j ∈ Finset.univ.erase k, ((Function.update d k (p * d k) j : ℕ) : ℝ) =
            ∏ j ∈ Finset.univ.erase k, (d j : ℝ) := by
          apply Finset.prod_congr rfl
          intro j hj; simp [(Finset.mem_erase.mp hj).1]
        rw [hrest, Function.update_self]; push_cast; ring
      rw [hprod]
      have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
      field_simp
  rw [hsplit, hbij, ← mul_assoc, mul_comm _ (p : ℝ), mul_assoc,
      sum_div_filter_dvd_prime hp hr hp_free k,
      maynardTransform_restrictPrime hp α hr hp_free]
  have hsum_k : ∑ m : Fin K, maynardTransform K W R α (Function.update r m (p * r m)) =
      maynardTransform K W R α (Function.update r k (p * r k)) +
      ∑ m ∈ Finset.univ.erase k, maynardTransform K W R α (Function.update r m (p * r m)) :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ k)).symm
  rw [hsum_k]
  have hp1_ne : (p : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    linarith
  field_simp
  ring

/-! ## Double-shift transform properties and Case 2A pair bound -/

lemma doubleShift_transform_props {K W₀ : ℕ} {R : Fin K → ℕ}
    (_hW₀ : 2 ≤ W₀) (hR : ∀ j, 2 ≤ R j)
    (k : Fin K) {p₁ p₂ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime)
    (hp₁W : W₀ < p₁) (hp₂W : W₀ < p₂) (hpne : p₁ ≠ p₂) :
    let W := primorial W₀
    let α₂ := shiftPrime k p₂ (shiftPrime k p₁ (lamFromY K W R (yTuple K W R)))
    let z₂ := maynardTransform K W R α₂
    (∀ r ∈ admissible K W R, 0 ≤ z₂ r) ∧
    (∀ r t, r ∈ admissible K W R → t ∈ admissible K W R → (∀ j, r j ∣ t j) → z₂ t ≤ z₂ r) ∧
    (∀ r ∈ admissible K W R,
      z₂ r ≤ 2 * (Real.log (p₁ : ℝ) / Real.log (R k : ℝ) + (K : ℝ) / ((p₁ : ℝ) - 1)) *
        (Real.log (p₂ : ℝ) / Real.log (R k : ℝ) + (K : ℝ) / ((p₂ : ℝ) - 1)) *
        ∏ j ∈ Finset.univ.erase k, yCoord (R j) (r j)) := by
  intro W α₂ z₂
  set lam := lamFromY K W R (yTuple K W R)
  set α₁ := shiftPrime k p₁ lam
  set z₁ := maynardTransform K W R α₁
  have hsupp_lam : ∀ d, d ∉ admissible K W R → lam d = 0 := fun d hd => by
    unfold lam lamFromY; rw [if_neg hd]
  have hsupp_α₁ : ∀ d, d ∉ admissible K W R → α₁ d = 0 := by
    intro d hd
    unfold α₁ shiftPrime
    split_ifs with hfree
    · rw [hsupp_lam d hd, zero_add]
      have hnot : Function.update d k (p₁ * d k) ∉ admissible K W R := by
        intro hmem
        by_cases hdk0 : d k = 0
        · have := (mem_admissible.mp hmem).1 k
          simp [hdk0] at this
        · have hpos : ∀ j, 1 ≤ d j := by
            intro j
            by_cases hjk : j = k
            · subst hjk; omega
            · have := (mem_admissible.mp hmem).1 j; simpa [hjk] using this.1
          have hdvd : ∀ j, d j ∣ Function.update d k (p₁ * d k) j := by
            intro j
            by_cases hjk : j = k
            · subst hjk; simp
            · simp [hjk]
          exact hd (admissible_of_dvd hmem hpos hdvd)
      exact hsupp_lam _ hnot
    · rfl
  have hlogRk_pos : 0 < Real.log (R k : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < R k by have := hR k; omega))
  have h₁_pos : 0 ≤ Real.log (p₁ : ℝ) / Real.log (R k : ℝ) := by
    have : 0 ≤ Real.log (p₁ : ℝ) := Real.log_natCast_nonneg p₁
    positivity
  have h₂_pos : 0 ≤ Real.log (p₂ : ℝ) / Real.log (R k : ℝ) := by
    have : 0 ≤ Real.log (p₂ : ℝ) := Real.log_natCast_nonneg p₂
    positivity
  have hp₁1_pos : (0 : ℝ) < (p₁ : ℝ) - 1 := by
    have hp12 : (2 : ℝ) ≤ (p₁ : ℝ) := by exact_mod_cast hp₁.two_le
    linarith
  have hp₂1_pos : (0 : ℝ) < (p₂ : ℝ) - 1 := by
    have hp22 : (2 : ℝ) ≤ (p₂ : ℝ) := by exact_mod_cast hp₂.two_le
    linarith
  -- Helper: evaluate z₁ on any r ∈ admissible free of p₁
  have hz₁_eval : ∀ r : Fin K → ℕ, (∀ j, 1 ≤ r j) → (∀ j, ¬ p₁ ∣ r j) →
      z₁ r =
        (if r ∈ admissible K W R then
          (∏ j ∈ Finset.univ.erase k, yCoord (R j) (r j)) *
            (yCoord (R k) (r k) - yCoord (R k) (p₁ * r k)) +
          (1 : ℝ) / ((p₁ : ℝ) - 1) * ∑ m ∈ Finset.univ.erase k,
            ∏ j : Fin K, yCoord (R j) (Function.update r m (p₁ * r m) j)
        else 0) := by
    intro r hr1 hp₁_free
    by_cases hrmem : r ∈ admissible K W R
    · rw [if_pos hrmem]
      dsimp [z₁, α₁]
      rw [maynardTransform_shiftPrime k hp₁ hsupp_lam hrmem hp₁_free]
      have hlam_r : maynardTransform K W R lam r = yTuple K W R r :=
        maynardTransform_lamFromY _ hrmem
      have hlam_upd : ∀ m : Fin K,
          maynardTransform K W R lam (Function.update r m (p₁ * r m)) =
          ∏ j : Fin K, yCoord (R j) (Function.update r m (p₁ * r m) j) := by
        intro m
        by_cases hmem' : Function.update r m (p₁ * r m) ∈ admissible K W R
        · rw [maynardTransform_lamFromY _ hmem', yTuple_update_eq_prod hR hrmem hp₁ hp₁W hp₁_free]
        · rw [maynardTransform_eq_zero_of_not_mem (update_pos hr1 hp₁.one_le) hmem']
          have hy0 : yTuple K W R (Function.update r m (p₁ * r m)) = 0 := by
            unfold yTuple; rw [if_neg hmem']
          rw [← yTuple_update_eq_prod hR hrmem hp₁ hp₁W hp₁_free, hy0]
      rw [hlam_r]
      simp_rw [hlam_upd]
      have hy_r : yTuple K W R r =
          (∏ j ∈ Finset.univ.erase k, yCoord (R j) (r j)) * yCoord (R k) (r k) := by
        unfold yTuple; rw [if_pos hrmem, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]; ring
      have hy_rk : ∏ j : Fin K, yCoord (R j) (Function.update r k (p₁ * r k) j) =
          (∏ j ∈ Finset.univ.erase k, yCoord (R j) (r j)) * yCoord (R k) (p₁ * r k) := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k), Function.update_self]
        have hrest : ∏ j ∈ Finset.univ.erase k, yCoord (R j) (Function.update r k (p₁ * r k) j) =
            ∏ j ∈ Finset.univ.erase k, yCoord (R j) (r j) := by
          apply Finset.prod_congr rfl
          intro j hj; simp [(Finset.mem_erase.mp hj).1]
        rw [hrest]; ring
      rw [hy_r, hy_rk]; ring
    · rw [if_neg hrmem]
      exact maynardTransform_eq_zero_of_not_mem hr1 hrmem
  -- Express z₂ on r ∈ admissible free of p₁ and p₂ as sum of 4 manifestly nonneg monotone terms
  let T₁ : (Fin K → ℕ) → ℝ := fun r =>
    (∏ j ∈ Finset.univ.erase k, yCoord (R j) (r j)) *
      (yCoord (R k) (r k) - yCoord (R k) (p₁ * r k) -
       yCoord (R k) (p₂ * r k) + yCoord (R k) (p₁ * p₂ * r k))
  let T₂ : (Fin K → ℕ) → ℝ := fun r =>
    (1 : ℝ) / ((p₁ : ℝ) - 1) * ∑ m ∈ Finset.univ.erase k,
      (∏ j ∈ Finset.univ.erase k, yCoord (R j) (Function.update r m (p₁ * r m) j)) *
        (yCoord (R k) (r k) - yCoord (R k) (p₂ * r k))
  let T₃ : (Fin K → ℕ) → ℝ := fun r =>
    (1 : ℝ) / ((p₂ : ℝ) - 1) * ∑ m ∈ Finset.univ.erase k,
      (∏ j ∈ Finset.univ.erase k, yCoord (R j) (Function.update r m (p₂ * r m) j)) *
        (yCoord (R k) (r k) - yCoord (R k) (p₁ * r k))
  let T₄ : (Fin K → ℕ) → ℝ := fun r =>
    (1 : ℝ) / (((p₁ : ℝ) - 1) * ((p₂ : ℝ) - 1)) *
      ∑ m₂ ∈ Finset.univ.erase k, ∑ m₁ ∈ Finset.univ.erase k,
        ∏ j : Fin K, yCoord (R j)
          (Function.update (Function.update r m₂ (p₂ * r m₂)) m₁
            (p₁ * (Function.update r m₂ (p₂ * r m₂)) m₁) j)
  have hz₂_formula : ∀ r ∈ admissible K W R,
      (∀ j : Fin K, ¬ p₁ ∣ r j) → (∀ j : Fin K, ¬ p₂ ∣ r j) →
      z₂ r = T₁ r + T₂ r + T₃ r + T₄ r := by
    intro r hr hp₁_free hp₂_free
    have hr1 : ∀ j, 1 ≤ r j := fun j => ((mem_admissible.mp hr).1 j).1
    have hp₁_free_upd : ∀ m : Fin K, ∀ j : Fin K, ¬ p₁ ∣ Function.update r m (p₂ * r m) j := by
      intro m j
      by_cases hjm : j = m
      · subst hjm; simp only [Function.update_self]
        intro hdvd
        rcases hp₁.dvd_mul.mp hdvd with h1 | h2
        · exact hpne ((Nat.prime_dvd_prime_iff_eq hp₁ hp₂).mp h1)
        · exact hp₁_free j h2
      · simp only [Function.update_of_ne hjm]; exact hp₁_free j
    -- Key helper: evaluate z₁(update r m (p₂ * r m)) WITHOUT needing membership in admissible
    have hz₁_upd : ∀ m : Fin K,
        z₁ (Function.update r m (p₂ * r m)) =
          let r' := Function.update r m (p₂ * r m)
          (∏ j ∈ Finset.univ.erase k, yCoord (R j) (r' j)) *
            (yCoord (R k) (r' k) - yCoord (R k) (p₁ * r' k)) +
          (1 : ℝ) / ((p₁ : ℝ) - 1) * ∑ m₁ ∈ Finset.univ.erase k,
            ∏ j : Fin K, yCoord (R j) (Function.update r' m₁ (p₁ * r' m₁) j) := by
      intro m
      set r' := Function.update r m (p₂ * r m)
      rw [hz₁_eval r' (update_pos hr1 hp₂.one_le) (hp₁_free_upd m)]
      by_cases hm : r' ∈ admissible K W R
      · rw [if_pos hm]
      · rw [if_neg hm]
        have hgt : R m < p₂ * r m := by
          have := (update_mem_admissible_iff hr hp₂ hp₂W hp₂_free).not.mp hm
          omega
        have hy0 : yCoord (R m) (r' m) = 0 := by
          simp only [r', Function.update_self]; exact yCoord_eq_zero_of_gt (hR m) hgt
        have hy0_p₁ : yCoord (R m) (p₁ * r' m) = 0 := by
          simp only [r', Function.update_self]
          have : R m < p₁ * (p₂ * r m) :=
            lt_of_lt_of_le hgt (Nat.le_mul_of_pos_left _ hp₁.pos)
          exact yCoord_eq_zero_of_gt (hR m) this
        symm
        have hA : (∏ j ∈ Finset.univ.erase k, yCoord (R j) (r' j)) *
            (yCoord (R k) (r' k) - yCoord (R k) (p₁ * r' k)) = 0 := by
          by_cases hmk : m = k
          · subst hmk; rw [hy0, hy0_p₁, sub_self, mul_zero]
          · rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hmk, Finset.mem_univ m⟩) hy0, zero_mul]
        have hB : ∑ m₁ ∈ Finset.univ.erase k,
            ∏ j : Fin K, yCoord (R j) (Function.update r' m₁ (p₁ * r' m₁) j) = 0 := by
          apply Finset.sum_eq_zero
          intro m₁ _
          refine Finset.prod_eq_zero (Finset.mem_univ m) ?_
          by_cases hmm : m = m₁
          · subst hmm; simp only [Function.update_self]; exact hy0_p₁
          · simp only [Function.update_of_ne hmm]; exact hy0
        dsimp only
        rw [hA, hB, mul_zero, add_zero]
    dsimp [z₂, α₂]
    rw [maynardTransform_shiftPrime k hp₂ hsupp_α₁ hr hp₂_free]
    change (z₁ r - z₁ (Function.update r k (p₂ * r k))) +
      (1 : ℝ) / ((p₂ : ℝ) - 1) * ∑ m₂ ∈ Finset.univ.erase k,
        z₁ (Function.update r m₂ (p₂ * r m₂)) = T₁ r + T₂ r + T₃ r + T₄ r
    rw [hz₁_eval r hr1 hp₁_free, if_pos hr, hz₁_upd k]
    simp_rw [hz₁_upd]
    -- Simplify the k-update terms
    have hk_erase : ∏ j ∈ Finset.univ.erase k, yCoord (R j) (Function.update r k (p₂ * r k) j) =
        ∏ j ∈ Finset.univ.erase k, yCoord (R j) (r j) := by
      apply Finset.prod_congr rfl; intro j hj; simp [(Finset.mem_erase.mp hj).1]
    have hk_self : Function.update r k (p₂ * r k) k = p₂ * r k := Function.update_self _ _ _
    have hk_sum : ∑ m₁ ∈ Finset.univ.erase k,
        ∏ j : Fin K, yCoord (R j)
          (Function.update (Function.update r k (p₂ * r k)) m₁
            (p₁ * Function.update r k (p₂ * r k) m₁) j) =
        ∑ m₁ ∈ Finset.univ.erase k,
          (∏ j ∈ Finset.univ.erase k, yCoord (R j) (Function.update r m₁ (p₁ * r m₁) j)) *
            yCoord (R k) (p₂ * r k) := by
      apply Finset.sum_congr rfl
      intro m₁ hm₁
      have hm₁k : m₁ ≠ k := (Finset.mem_erase.mp hm₁).1
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
      have h_at_k : Function.update (Function.update r k (p₂ * r k)) m₁
          (p₁ * Function.update r k (p₂ * r k) m₁) k = p₂ * r k := by
        simp [hm₁k.symm]
      have h_other : ∏ j ∈ Finset.univ.erase k,
          yCoord (R j) (Function.update (Function.update r k (p₂ * r k)) m₁
            (p₁ * Function.update r k (p₂ * r k) m₁) j) =
          ∏ j ∈ Finset.univ.erase k, yCoord (R j) (Function.update r m₁ (p₁ * r m₁) j) := by
        apply Finset.prod_congr rfl
        intro j hj
        have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
        by_cases hjm : j = m₁
        · subst hjm; simp [hjk]
        · simp [hjk, hjm]
      rw [h_at_k, h_other]; ring
    have hr_sum : ∑ m₁ ∈ Finset.univ.erase k,
        ∏ j : Fin K, yCoord (R j) (Function.update r m₁ (p₁ * r m₁) j) =
        ∑ m₁ ∈ Finset.univ.erase k,
          (∏ j ∈ Finset.univ.erase k, yCoord (R j) (Function.update r m₁ (p₁ * r m₁) j)) *
            yCoord (R k) (r k) := by
      apply Finset.sum_congr rfl
      intro m₁ hm₁
      have hm₁k : m₁ ≠ k := (Finset.mem_erase.mp hm₁).1
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k),
          Function.update_of_ne hm₁k.symm]
      ring
    have hm₂_term : ∀ m₂ ∈ Finset.univ.erase k,
        Function.update r m₂ (p₂ * r m₂) k = r k := fun m₂ hm₂ =>
      Function.update_of_ne (Finset.mem_erase.mp hm₂).1.symm _ _
    rw [hk_erase, hk_self, hk_sum, hr_sum]
    have hmul_p : p₁ * (p₂ * r k) = p₁ * p₂ * r k := by ring
    rw [hmul_p]
    have hm₂_split : ∑ m₂ ∈ Finset.univ.erase k,
        ((∏ j ∈ Finset.univ.erase k, yCoord (R j) (Function.update r m₂ (p₂ * r m₂) j)) *
          (yCoord (R k) (Function.update r m₂ (p₂ * r m₂) k) -
           yCoord (R k) (p₁ * Function.update r m₂ (p₂ * r m₂) k)) +
         (1 : ℝ) / ((p₁ : ℝ) - 1) * ∑ m₁ ∈ Finset.univ.erase k,
          ∏ j : Fin K, yCoord (R j)
            (Function.update (Function.update r m₂ (p₂ * r m₂)) m₁
              (p₁ * Function.update r m₂ (p₂ * r m₂) m₁) j)) =
        (∑ m₂ ∈ Finset.univ.erase k,
          (∏ j ∈ Finset.univ.erase k, yCoord (R j) (Function.update r m₂ (p₂ * r m₂) j)) *
            (yCoord (R k) (r k) - yCoord (R k) (p₁ * r k))) +
        (1 : ℝ) / ((p₁ : ℝ) - 1) * ∑ m₂ ∈ Finset.univ.erase k, ∑ m₁ ∈ Finset.univ.erase k,
          ∏ j : Fin K, yCoord (R j)
            (Function.update (Function.update r m₂ (p₂ * r m₂)) m₁
              (p₁ * Function.update r m₂ (p₂ * r m₂) m₁) j) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro m₂ hm₂
      rw [hm₂_term m₂ hm₂]
    rw [hm₂_split]
    have hT₂_eq : (1 : ℝ) / ((p₁ : ℝ) - 1) *
        (∑ m₁ ∈ Finset.univ.erase k,
          (∏ j ∈ Finset.univ.erase k, yCoord (R j) (Function.update r m₁ (p₁ * r m₁) j)) *
            yCoord (R k) (r k)) -
        (1 : ℝ) / ((p₁ : ℝ) - 1) *
        (∑ m₁ ∈ Finset.univ.erase k,
          (∏ j ∈ Finset.univ.erase k, yCoord (R j) (Function.update r m₁ (p₁ * r m₁) j)) *
            yCoord (R k) (p₂ * r k)) = T₂ r := by
      dsimp [T₂]
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1; apply Finset.sum_congr rfl; intro m₁ _; ring
    dsimp [T₁, T₃, T₄] at hT₂_eq ⊢
    rw [← hT₂_eq]
    have hdiv_mul : (1 : ℝ) / (((p₁ : ℝ) - 1) * ((p₂ : ℝ) - 1)) =
        (1 : ℝ) / ((p₂ : ℝ) - 1) * ((1 : ℝ) / ((p₁ : ℝ) - 1)) := by
      field_simp
    rw [hdiv_mul]
    ring
  -- Helper: relate yCoord differences to sqRamp differences
  have hdiff1_eq : ∀ (p r₀ : ℕ), 1 ≤ p → 1 ≤ r₀ →
      yCoord (R k) r₀ - yCoord (R k) (p * r₀) =
        sqRamp (Real.log (r₀ : ℝ) / Real.log (R k : ℝ)) -
        sqRamp (Real.log (r₀ : ℝ) / Real.log (R k : ℝ) + Real.log (p : ℝ) / Real.log (R k : ℝ)) := by
    intro p r₀ hp1 hr0
    unfold yCoord
    rw [if_pos hr0, if_pos (Nat.succ_le_of_lt (Nat.mul_pos hp1 hr0))]
    have hlog : Real.log ((p * r₀ : ℕ) : ℝ) / Real.log (R k : ℝ) =
        Real.log (r₀ : ℝ) / Real.log (R k : ℝ) + Real.log (p : ℝ) / Real.log (R k : ℝ) := by
      push_cast
      rw [Real.log_mul (by exact_mod_cast (show p ≠ 0 by omega)) (by exact_mod_cast (show r₀ ≠ 0 by omega))]
      ring
    rw [hlog]
  have hdiff2_eq : ∀ (r₀ : ℕ), 1 ≤ r₀ →
      yCoord (R k) r₀ - yCoord (R k) (p₁ * r₀) - yCoord (R k) (p₂ * r₀) + yCoord (R k) (p₁ * p₂ * r₀) =
        sqRamp (Real.log (r₀ : ℝ) / Real.log (R k : ℝ)) -
        sqRamp (Real.log (r₀ : ℝ) / Real.log (R k : ℝ) + Real.log (p₁ : ℝ) / Real.log (R k : ℝ)) -
        sqRamp (Real.log (r₀ : ℝ) / Real.log (R k : ℝ) + Real.log (p₂ : ℝ) / Real.log (R k : ℝ)) +
        sqRamp (Real.log (r₀ : ℝ) / Real.log (R k : ℝ) + Real.log (p₁ : ℝ) / Real.log (R k : ℝ) +
                Real.log (p₂ : ℝ) / Real.log (R k : ℝ)) := by
    intro r₀ hr0
    unfold yCoord
    rw [if_pos hr0, if_pos (Nat.succ_le_of_lt (Nat.mul_pos hp₁.pos hr0)),
        if_pos (Nat.succ_le_of_lt (Nat.mul_pos hp₂.pos hr0)),
        if_pos (Nat.succ_le_of_lt (Nat.mul_pos (Nat.mul_pos hp₁.pos hp₂.pos) hr0))]
    have hl1 : Real.log ((p₁ * r₀ : ℕ) : ℝ) / Real.log (R k : ℝ) =
        Real.log (r₀ : ℝ) / Real.log (R k : ℝ) + Real.log (p₁ : ℝ) / Real.log (R k : ℝ) := by
      push_cast; rw [Real.log_mul (by exact_mod_cast hp₁.ne_zero) (by exact_mod_cast (show r₀ ≠ 0 by omega))]; ring
    have hl2 : Real.log ((p₂ * r₀ : ℕ) : ℝ) / Real.log (R k : ℝ) =
        Real.log (r₀ : ℝ) / Real.log (R k : ℝ) + Real.log (p₂ : ℝ) / Real.log (R k : ℝ) := by
      push_cast; rw [Real.log_mul (by exact_mod_cast hp₂.ne_zero) (by exact_mod_cast (show r₀ ≠ 0 by omega))]; ring
    have hl12 : Real.log ((p₁ * p₂ * r₀ : ℕ) : ℝ) / Real.log (R k : ℝ) =
        Real.log (r₀ : ℝ) / Real.log (R k : ℝ) + Real.log (p₁ : ℝ) / Real.log (R k : ℝ) +
        Real.log (p₂ : ℝ) / Real.log (R k : ℝ) := by
      push_cast
      rw [Real.log_mul (by exact_mod_cast mul_ne_zero hp₁.ne_zero hp₂.ne_zero) (by exact_mod_cast (show r₀ ≠ 0 by omega)),
          Real.log_mul (by exact_mod_cast hp₁.ne_zero) (by exact_mod_cast hp₂.ne_zero)]
      ring
    rw [hl1, hl2, hl12]
  -- Check nonnegativity, monotonicity, and upper bound on T₁, T₂, T₃, T₄
  have hT_nonneg : ∀ r : Fin K → ℕ, (∀ j, 1 ≤ r j) →
      0 ≤ T₁ r ∧ 0 ≤ T₂ r ∧ 0 ≤ T₃ r ∧ 0 ≤ T₄ r := by
    intro r hr1
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp [T₁]; rw [hdiff2_eq (r k) (hr1 k)]
      exact mul_nonneg (Finset.prod_nonneg fun _ _ => yCoord_nonneg _ _)
        (sqRamp_diff2_nonneg h₁_pos h₂_pos)
    · dsimp [T₂]; rw [hdiff1_eq p₂ (r k) hp₂.one_le (hr1 k)]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
        mul_nonneg (Finset.prod_nonneg fun _ _ => yCoord_nonneg _ _) (sqRamp_diff1_nonneg h₂_pos))
    · dsimp [T₃]; rw [hdiff1_eq p₁ (r k) hp₁.one_le (hr1 k)]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
        mul_nonneg (Finset.prod_nonneg fun _ _ => yCoord_nonneg _ _) (sqRamp_diff1_nonneg h₁_pos))
    · dsimp [T₄]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => yCoord_nonneg _ _)
  have hT_mono : ∀ r t : Fin K → ℕ, (∀ j, 1 ≤ r j) → (∀ j, r j ≤ t j) →
      T₁ t ≤ T₁ r ∧ T₂ t ≤ T₂ r ∧ T₃ t ≤ T₃ r ∧ T₄ t ≤ T₄ r := by
    intro r t hr1 hle
    have ht1 : ∀ j, 1 ≤ t j := fun j => le_trans (hr1 j) (hle j)
    have hlog_le : Real.log (r k : ℝ) / Real.log (R k : ℝ) ≤ Real.log (t k : ℝ) / Real.log (R k : ℝ) :=
      div_le_div_of_nonneg_right
        (Real.log_le_log (by exact_mod_cast hr1 k) (by exact_mod_cast hle k)) hlogRk_pos.le
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp [T₁]
      rw [hdiff2_eq (r k) (hr1 k), hdiff2_eq (t k) (ht1 k)]
      exact mul_le_mul
        (Finset.prod_le_prod (fun _ _ => yCoord_nonneg _ _)
          fun j _ => yCoord_antitone_pos (hR j) (hr1 j) (hle j))
        (sqRamp_diff2_antitone hlog_le h₁_pos h₂_pos)
        (sqRamp_diff2_nonneg h₁_pos h₂_pos)
        (Finset.prod_nonneg fun _ _ => yCoord_nonneg _ _)
    · dsimp [T₂]
      rw [hdiff1_eq p₂ (r k) hp₂.one_le (hr1 k), hdiff1_eq p₂ (t k) hp₂.one_le (ht1 k)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum; intro m _
      exact mul_le_mul
        (Finset.prod_le_prod (fun _ _ => yCoord_nonneg _ _) fun j _ => by
          by_cases hjm : j = m
          · subst hjm; simp only [Function.update_self]
            exact yCoord_antitone_pos (hR j) (Nat.mul_pos hp₁.pos (hr1 j)) (Nat.mul_le_mul_left p₁ (hle j))
          · simp only [Function.update_of_ne hjm]; exact yCoord_antitone_pos (hR j) (hr1 j) (hle j))
        (sqRamp_diff1_antitone hlog_le h₂_pos)
        (sqRamp_diff1_nonneg h₂_pos)
        (Finset.prod_nonneg fun _ _ => yCoord_nonneg _ _)
    · dsimp [T₃]
      rw [hdiff1_eq p₁ (r k) hp₁.one_le (hr1 k), hdiff1_eq p₁ (t k) hp₁.one_le (ht1 k)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum; intro m _
      exact mul_le_mul
        (Finset.prod_le_prod (fun _ _ => yCoord_nonneg _ _) fun j _ => by
          by_cases hjm : j = m
          · subst hjm; simp only [Function.update_self]
            exact yCoord_antitone_pos (hR j) (Nat.mul_pos hp₂.pos (hr1 j)) (Nat.mul_le_mul_left p₂ (hle j))
          · simp only [Function.update_of_ne hjm]; exact yCoord_antitone_pos (hR j) (hr1 j) (hle j))
        (sqRamp_diff1_antitone hlog_le h₁_pos)
        (sqRamp_diff1_nonneg h₁_pos)
        (Finset.prod_nonneg fun _ _ => yCoord_nonneg _ _)
    · dsimp [T₄]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum; intro m₂ _
      apply Finset.sum_le_sum; intro m₁ _
      apply Finset.prod_le_prod (fun _ _ => yCoord_nonneg _ _)
      intro j _
      have h_upd_le : ∀ (a b : Fin K → ℕ) (m : Fin K) (p : ℕ), 1 ≤ p → (∀ i, 1 ≤ a i) → (∀ i, a i ≤ b i) →
          ∀ i, Function.update a m (p * a m) i ≤ Function.update b m (p * b m) i := by
        intro a b m p _ _ hab i
        by_cases him : i = m
        · subst him; simp only [Function.update_self]; exact Nat.mul_le_mul_left p (hab i)
        · simp only [Function.update_of_ne him]; exact hab i
      have h1 := h_upd_le r t m₂ p₂ hp₂.one_le hr1 hle
      have h1pos := update_pos hr1 hp₂.one_le (m := m₂)
      have h2 := h_upd_le _ _ m₁ p₁ hp₁.one_le h1pos h1
      have h2pos := update_pos h1pos hp₁.one_le (m := m₁)
      exact yCoord_antitone_pos (hR j) (h2pos j) (h2 j)
  -- Helper: z₂ r = 0 whenever some r j is divisible by p₁ or p₂
  have hz₂_zero_of_dvd : ∀ r : Fin K → ℕ, (∃ j, p₁ ∣ r j) ∨ (∃ j, p₂ ∣ r j) → z₂ r = 0 := by
    intro r hor
    rcases hor with hd₁ | hd₂
    · dsimp only [z₂]
      unfold maynardTransform
      suffices h0 : ∑ d ∈ (admissible K W R).filter (fun d => ∀ j, r j ∣ d j),
          α₂ d / (∏ j : Fin K, (d j : ℝ)) = 0 by rw [h0, mul_zero]
      apply Finset.sum_eq_zero
      intro d hd
      obtain ⟨j₀, hj₀⟩ := hd₁
      have hp₁d : p₁ ∣ d j₀ := dvd_trans hj₀ ((Finset.mem_filter.mp hd).2 j₀)
      have hα₂0 : α₂ d = 0 := by
        change shiftPrime k p₂ α₁ d = 0
        unfold shiftPrime
        split_ifs with hfree₂
        · have h1 : α₁ d = 0 := by unfold α₁ shiftPrime; rw [if_neg (fun h => h j₀ hp₁d)]
          have h2 : α₁ (Function.update d k (p₂ * d k)) = 0 := by
            unfold α₁ shiftPrime
            rw [if_neg]
            intro hall
            apply hall j₀
            by_cases hjk : j₀ = k
            · subst hjk; simp only [Function.update_self]; exact dvd_mul_of_dvd_right hp₁d p₂
            · simp only [Function.update_of_ne hjk]; exact hp₁d
          rw [h1, h2, add_zero]
        · rfl
      rw [hα₂0, zero_div]
    · exact maynardTransform_shiftPrime_of_dvd k hd₂
  -- Now prove the three conclusions!
  have hz₂_nonneg : ∀ r ∈ admissible K W R, 0 ≤ z₂ r := by
    intro r hr
    by_cases h1 : ∀ j, ¬ p₁ ∣ r j
    · by_cases h2 : ∀ j, ¬ p₂ ∣ r j
      · rw [hz₂_formula r hr h1 h2]
        obtain ⟨a, b, c, d⟩ := hT_nonneg r (fun j => ((mem_admissible.mp hr).1 j).1)
        linarith
      · push Not at h2; rw [hz₂_zero_of_dvd r (Or.inr h2)]
    · push Not at h1; rw [hz₂_zero_of_dvd r (Or.inl h1)]
  refine ⟨hz₂_nonneg, ?_, ?_⟩
  · intro r t hr ht hdvd
    by_cases ht1 : ∀ j, ¬ p₁ ∣ t j
    · by_cases ht2 : ∀ j, ¬ p₂ ∣ t j
      · have hr1 : ∀ j, ¬ p₁ ∣ r j := fun j h => ht1 j (dvd_trans h (hdvd j))
        have hr2 : ∀ j, ¬ p₂ ∣ r j := fun j h => ht2 j (dvd_trans h (hdvd j))
        rw [hz₂_formula r hr hr1 hr2, hz₂_formula t ht ht1 ht2]
        have hle : ∀ j, r j ≤ t j := fun j =>
          Nat.le_of_dvd (by have := ((mem_admissible.mp ht).1 j).1; omega) (hdvd j)
        obtain ⟨a, b, c, d⟩ := hT_mono r t (fun j => ((mem_admissible.mp hr).1 j).1) hle
        linarith
      · push Not at ht2; rw [hz₂_zero_of_dvd t (Or.inr ht2)]; exact hz₂_nonneg r hr
    · push Not at ht1; rw [hz₂_zero_of_dvd t (Or.inl ht1)]; exact hz₂_nonneg r hr
  · intro r hr
    set P_er := ∏ j ∈ Finset.univ.erase k, yCoord (R j) (r j)
    have hP_nonneg : 0 ≤ P_er := Finset.prod_nonneg fun _ _ => yCoord_nonneg _ _
    by_cases h1 : ∀ j, ¬ p₁ ∣ r j
    · by_cases h2 : ∀ j, ¬ p₂ ∣ r j
      · rw [hz₂_formula r hr h1 h2]
        have hr1 : ∀ j, 1 ≤ r j := fun j => ((mem_admissible.mp hr).1 j).1
        have ht0 : 0 ≤ Real.log (r k : ℝ) / Real.log (R k : ℝ) :=
          div_nonneg (Real.log_natCast_nonneg _) hlogRk_pos.le
        have hT₁_le : T₁ r ≤ 2 * (Real.log (p₁ : ℝ) / Real.log (R k : ℝ)) *
            (Real.log (p₂ : ℝ) / Real.log (R k : ℝ)) * P_er := by
          dsimp [T₁]; rw [hdiff2_eq (r k) (hr1 k)]
          have hd2 := sqRamp_diff2_le (t := Real.log (r k : ℝ) / Real.log (R k : ℝ)) h₁_pos h₂_pos
          have := mul_le_mul_of_nonneg_left hd2 hP_nonneg
          linarith
        have hcard_er : ((Finset.univ.erase k : Finset (Fin K)).card : ℝ) ≤ (K : ℝ) := by
          have hnat : (Finset.univ.erase k : Finset (Fin K)).card ≤ K := by
            calc (Finset.univ.erase k : Finset (Fin K)).card
                ≤ (Finset.univ : Finset (Fin K)).card := Finset.card_le_card (Finset.erase_subset _ _)
              _ = K := by simp
          exact_mod_cast hnat
        have hprod_upd : ∀ (m : Fin K) (p : ℕ), 1 ≤ p →
            ∏ j ∈ Finset.univ.erase k, yCoord (R j) (Function.update r m (p * r m) j) ≤ P_er := by
          intro m p hp1
          apply Finset.prod_le_prod (fun _ _ => yCoord_nonneg _ _)
          intro j _
          by_cases hjm : j = m
          · subst hjm; simp only [Function.update_self]
            exact yCoord_antitone_pos (hR j) (hr1 j) (Nat.le_mul_of_pos_left _ hp1)
          · simp only [Function.update_of_ne hjm]; exact le_rfl
        have hT₂_le : T₂ r ≤ (2 * ((K : ℝ) / ((p₁ : ℝ) - 1)) * (Real.log (p₂ : ℝ) / Real.log (R k : ℝ))) * P_er := by
          dsimp [T₂]; rw [hdiff1_eq p₂ (r k) hp₂.one_le (hr1 k)]
          have hd1 := sqRamp_diff1_le ht0 h₂_pos
          have hsum : ∑ m ∈ Finset.univ.erase k,
              (∏ j ∈ Finset.univ.erase k, yCoord (R j) (Function.update r m (p₁ * r m) j)) *
              (sqRamp (Real.log (r k : ℝ) / Real.log (R k : ℝ)) -
               sqRamp (Real.log (r k : ℝ) / Real.log (R k : ℝ) + Real.log (p₂ : ℝ) / Real.log (R k : ℝ))) ≤
              (K : ℝ) * (P_er * (2 * (Real.log (p₂ : ℝ) / Real.log (R k : ℝ)))) := by
            calc _ ≤ ∑ _m ∈ Finset.univ.erase k, P_er * (2 * (Real.log (p₂ : ℝ) / Real.log (R k : ℝ))) :=
                  Finset.sum_le_sum fun m _ =>
                    mul_le_mul (hprod_upd m p₁ hp₁.one_le) hd1 (sqRamp_diff1_nonneg h₂_pos) hP_nonneg
              _ = ((Finset.univ.erase k : Finset (Fin K)).card : ℝ) *
                    (P_er * (2 * (Real.log (p₂ : ℝ) / Real.log (R k : ℝ)))) := by
                  simp [Finset.sum_const, nsmul_eq_mul]
              _ ≤ (K : ℝ) * (P_er * (2 * (Real.log (p₂ : ℝ) / Real.log (R k : ℝ)))) :=
                  mul_le_mul_of_nonneg_right hcard_er (by positivity)
          calc _ ≤ (1 : ℝ) / ((p₁ : ℝ) - 1) * ((K : ℝ) * (P_er * (2 * (Real.log (p₂ : ℝ) / Real.log (R k : ℝ))))) :=
                mul_le_mul_of_nonneg_left hsum (by positivity)
            _ = _ := by ring
        have hT₃_le : T₃ r ≤ (2 * (Real.log (p₁ : ℝ) / Real.log (R k : ℝ)) * ((K : ℝ) / ((p₂ : ℝ) - 1))) * P_er := by
          dsimp [T₃]; rw [hdiff1_eq p₁ (r k) hp₁.one_le (hr1 k)]
          have hd1 := sqRamp_diff1_le ht0 h₁_pos
          have hsum : ∑ m ∈ Finset.univ.erase k,
              (∏ j ∈ Finset.univ.erase k, yCoord (R j) (Function.update r m (p₂ * r m) j)) *
              (sqRamp (Real.log (r k : ℝ) / Real.log (R k : ℝ)) -
               sqRamp (Real.log (r k : ℝ) / Real.log (R k : ℝ) + Real.log (p₁ : ℝ) / Real.log (R k : ℝ))) ≤
              (K : ℝ) * (P_er * (2 * (Real.log (p₁ : ℝ) / Real.log (R k : ℝ)))) := by
            calc _ ≤ ∑ _m ∈ Finset.univ.erase k, P_er * (2 * (Real.log (p₁ : ℝ) / Real.log (R k : ℝ))) :=
                  Finset.sum_le_sum fun m _ =>
                    mul_le_mul (hprod_upd m p₂ hp₂.one_le) hd1 (sqRamp_diff1_nonneg h₁_pos) hP_nonneg
              _ = ((Finset.univ.erase k : Finset (Fin K)).card : ℝ) *
                    (P_er * (2 * (Real.log (p₁ : ℝ) / Real.log (R k : ℝ)))) := by
                  simp [Finset.sum_const, nsmul_eq_mul]
              _ ≤ (K : ℝ) * (P_er * (2 * (Real.log (p₁ : ℝ) / Real.log (R k : ℝ)))) :=
                  mul_le_mul_of_nonneg_right hcard_er (by positivity)
          calc _ ≤ (1 : ℝ) / ((p₂ : ℝ) - 1) * ((K : ℝ) * (P_er * (2 * (Real.log (p₁ : ℝ) / Real.log (R k : ℝ))))) :=
                mul_le_mul_of_nonneg_left hsum (by positivity)
            _ = _ := by ring
        have hT₄_le : T₄ r ≤ (((K : ℝ) / ((p₁ : ℝ) - 1)) * ((K : ℝ) / ((p₂ : ℝ) - 1))) * P_er := by
          dsimp [T₄]
          have hterm4 : ∀ m₂ ∈ Finset.univ.erase k, ∀ m₁ ∈ Finset.univ.erase k,
              ∏ j : Fin K, yCoord (R j)
                (Function.update (Function.update r m₂ (p₂ * r m₂)) m₁
                  (p₁ * (Function.update r m₂ (p₂ * r m₂)) m₁) j) ≤ P_er := by
            intro m₂ hm₂ m₁ hm₁
            rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
            have hk1 : yCoord (R k)
                (Function.update (Function.update r m₂ (p₂ * r m₂)) m₁
                  (p₁ * (Function.update r m₂ (p₂ * r m₂)) m₁) k) ≤ 1 := yCoord_le_one (hR k) _
            have hrest : ∏ j ∈ Finset.univ.erase k,
                yCoord (R j) (Function.update (Function.update r m₂ (p₂ * r m₂)) m₁
                  (p₁ * (Function.update r m₂ (p₂ * r m₂)) m₁) j) ≤ P_er := by
              apply Finset.prod_le_prod (fun _ _ => yCoord_nonneg _ _)
              intro j _
              have hle_j : r j ≤ Function.update (Function.update r m₂ (p₂ * r m₂)) m₁
                  (p₁ * (Function.update r m₂ (p₂ * r m₂)) m₁) j := by
                have h1' : r j ≤ Function.update r m₂ (p₂ * r m₂) j := by
                  by_cases hjm₂ : j = m₂
                  · subst hjm₂; simp only [Function.update_self]; exact Nat.le_mul_of_pos_left _ hp₂.pos
                  · simp only [Function.update_of_ne hjm₂]; exact le_rfl
                by_cases hjm₁ : j = m₁
                · subst hjm₁; simp only [Function.update_self]
                  exact le_trans h1' (Nat.le_mul_of_pos_left _ hp₁.pos)
                · simp only [Function.update_of_ne hjm₁]; exact h1'
              exact yCoord_antitone_pos (hR j) (hr1 j) hle_j
            have h0 : 0 ≤ ∏ j ∈ Finset.univ.erase k,
                yCoord (R j) (Function.update (Function.update r m₂ (p₂ * r m₂)) m₁
                  (p₁ * (Function.update r m₂ (p₂ * r m₂)) m₁) j) :=
              Finset.prod_nonneg fun _ _ => yCoord_nonneg _ _
            nlinarith
          have hsum4 : ∑ m₂ ∈ Finset.univ.erase k, ∑ m₁ ∈ Finset.univ.erase k,
              ∏ j : Fin K, yCoord (R j)
                (Function.update (Function.update r m₂ (p₂ * r m₂)) m₁
                  (p₁ * (Function.update r m₂ (p₂ * r m₂)) m₁) j) ≤ (K : ℝ) * ((K : ℝ) * P_er) := by
            calc _ ≤ ∑ _m₂ ∈ Finset.univ.erase k, ∑ _m₁ ∈ Finset.univ.erase k, P_er :=
                  Finset.sum_le_sum fun m₂ hm₂ => Finset.sum_le_sum fun m₁ hm₁ => hterm4 m₂ hm₂ m₁ hm₁
              _ = ((Finset.univ.erase k : Finset (Fin K)).card : ℝ) *
                    (((Finset.univ.erase k : Finset (Fin K)).card : ℝ) * P_er) := by
                  simp [Finset.sum_const, nsmul_eq_mul]
              _ ≤ (K : ℝ) * ((K : ℝ) * P_er) := by
                  refine mul_le_mul hcard_er (mul_le_mul_of_nonneg_right hcard_er hP_nonneg)
                    (by positivity) (by positivity)
          have hmul := mul_le_mul_of_nonneg_left hsum4
            (show (0 : ℝ) ≤ 1 / (((p₁ : ℝ) - 1) * ((p₂ : ℝ) - 1)) by positivity)
          have hEq : (1 : ℝ) / (((p₁ : ℝ) - 1) * ((p₂ : ℝ) - 1)) * ((K : ℝ) * ((K : ℝ) * P_er)) =
              (((K : ℝ) / ((p₁ : ℝ) - 1)) * ((K : ℝ) / ((p₂ : ℝ) - 1))) * P_er := by
            field_simp
          linarith
        have hKK_nonneg : 0 ≤ ((K : ℝ) / ((p₁ : ℝ) - 1)) * ((K : ℝ) / ((p₂ : ℝ) - 1)) * P_er := by
          positivity
        nlinarith
      · push Not at h2; rw [hz₂_zero_of_dvd r (Or.inr h2)]; positivity
    · push Not at h1; rw [hz₂_zero_of_dvd r (Or.inl h1)]; positivity

/-- Case 2A master bound: upper bound on `sieveWeightSum` at `q = p₁ * p₂` for `k : Fin K`. -/
lemma sieveWeightSum_pair_le {K W₀ X : ℕ} {R : Fin K → ℕ}
    (hKW : K ≤ W₀) (hW₀ : 2 ≤ W₀) (hR : ∀ j, 2 ≤ R j) (hX : K ≤ X)
    (k : Fin K) {p₁ p₂ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime)
    (hp₁W : W₀ < p₁) (hp₂W : W₀ < p₂) (hpne : p₁ ≠ p₂) :
    let W := primorial W₀
    let lam := lamFromY K W R (yTuple K W R)
    sieveWeightSum K W R lam X (k.1 + 1) (p₁ * p₂) ≤
      ((X : ℝ) / ((W : ℝ) * ((p₁ * p₂ : ℕ) : ℝ))) *
        Real.exp ((K : ℝ) ^ 2 / ((W₀ : ℝ) - 1)) *
        4 * (Real.log (p₁ : ℝ) / Real.log (R k : ℝ) + (K : ℝ) / ((p₁ : ℝ) - 1)) ^ 2 *
        (Real.log (p₂ : ℝ) / Real.log (R k : ℝ) + (K : ℝ) / ((p₂ : ℝ) - 1)) ^ 2 *
        coprimeU W (R k) * (∏ j ∈ Finset.univ.erase k, coordI W (R j)) +
      (∏ j : Fin K, (R j : ℝ)) ^ 6 := by
  intro W lam
  set α₁ := shiftPrime k p₁ lam
  set α₂ := shiftPrime k p₂ α₁
  have hsupp_lam : ∀ d, d ∉ admissible K W R → lam d = 0 := fun d hd => by
    unfold lam lamFromY; rw [if_neg hd]
  have hsupp_α₁ : ∀ d, d ∉ admissible K W R → α₁ d = 0 := by
    intro d hd; unfold α₁ shiftPrime
    split_ifs with hfree
    · rw [hsupp_lam d hd, zero_add]
      have hnot : Function.update d k (p₁ * d k) ∉ admissible K W R := by
        intro hmem
        by_cases hdk0 : d k = 0
        · have := (mem_admissible.mp hmem).1 k; simp [hdk0] at this
        · have hpos : ∀ j, 1 ≤ d j := fun j => by
            by_cases hjk : j = k
            · subst hjk; omega
            · have := (mem_admissible.mp hmem).1 j; simpa [hjk] using this.1
          have hdvd : ∀ j, d j ∣ Function.update d k (p₁ * d k) j := fun j => by
            by_cases hjk : j = k
            · subst hjk; simp
            · simp [hjk]
          exact hd (admissible_of_dvd hmem hpos hdvd)
      exact hsupp_lam _ hnot
    · rfl
  -- Step 1: sieveEval lam n = sieveEval α₂ n for every n in the sum
  have heval_eq : sieveWeightSum K W R lam X (k.1 + 1) (p₁ * p₂) =
      sieveWeightSum K W R α₂ X (k.1 + 1) (p₁ * p₂) := by
    unfold sieveWeightSum
    apply Finset.sum_congr rfl
    intro n hn
    simp only [mem_filter, mem_Ioc] at hn
    have hlo : X < n := hn.1.1
    have hp₁nk : p₁ ∣ n - (k.1 + 1) := dvd_trans (dvd_mul_right p₁ p₂) hn.2.2
    have hp₂nk : p₂ ∣ n - (k.1 + 1) := dvd_trans (dvd_mul_left p₂ p₁) hn.2.2
    have hother : ∀ p : ℕ, p.Prime → W₀ < p → p ∣ n - (k.1 + 1) →
        ∀ m : Fin K, m ≠ k → ¬ p ∣ n - (m.1 + 1) := by
      intro p _ hpW hpnk m hmk hpnm
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hmk) with hlt | hgt
      · have hsub : (n - (m.1 + 1)) - (n - (k.1 + 1)) = k.1 - m.1 := by
          have := m.2; have := k.2; omega
        have hpd : p ∣ k.1 - m.1 := hsub ▸ Nat.dvd_sub hpnm hpnk
        have hle : p ≤ k.1 - m.1 := Nat.le_of_dvd (by omega) hpd
        have := k.2; omega
      · have hsub : (n - (k.1 + 1)) - (n - (m.1 + 1)) = m.1 - k.1 := by
          have := m.2; have := k.2; omega
        have hpd : p ∣ m.1 - k.1 := hsub ▸ Nat.dvd_sub hpnk hpnm
        have hle : p ≤ m.1 - k.1 := Nat.le_of_dvd (by omega) hpd
        have := m.2; omega
    have h1 := sieveEval_shiftPrime_eq (W := W) (R := R) k hp₁ hsupp_lam hp₁nk
      (hother p₁ hp₁ hp₁W hp₁nk)
    have h2 := sieveEval_shiftPrime_eq (W := W) (R := R) k hp₂ hsupp_α₁ hp₂nk
      (hother p₂ hp₂ hp₂W hp₂nk)
    rw [h2, h1]
  rw [heval_eq]
  -- Step 2: CRT approximation for α₂
  have hα₂_cop : ∀ d ∈ admissible K W R, (∃ j, ¬ Nat.Coprime (d j) (p₁ * p₂)) → α₂ d = 0 := by
    intro d _ ⟨j, hnc⟩
    have hor : p₁ ∣ d j ∨ p₂ ∣ d j := by
      by_contra hboth
      push Not at hboth
      exact hnc (((hp₁.coprime_iff_not_dvd.mpr hboth.1).symm).mul_right
        ((hp₂.coprime_iff_not_dvd.mpr hboth.2).symm))
    unfold α₂ shiftPrime
    rcases hor with hd₁ | hd₂
    · split_ifs with hfree₂
      · have h1 : α₁ d = 0 := by unfold α₁ shiftPrime; rw [if_neg (fun h => h j hd₁)]
        have h2 : α₁ (Function.update d k (p₂ * d k)) = 0 := by
          unfold α₁ shiftPrime
          rw [if_neg]
          intro hall; apply hall j
          by_cases hjk : j = k
          · subst hjk; simp only [Function.update_self]; exact dvd_mul_of_dvd_right hd₁ p₂
          · simp only [Function.update_of_ne hjk]; exact hd₁
        rw [h1, h2, add_zero]
      · rfl
    · rw [if_neg (fun h => h j hd₂)]
  have hqW : Nat.Coprime (p₁ * p₂) W := by
    refine Nat.Coprime.mul_left ?_ ?_
    · exact hp₁.coprime_iff_not_dvd.mpr fun hd => absurd (hp₁.dvd_primorial_iff.mp hd) (by omega)
    · exact hp₂.coprime_iff_not_dvd.mpr fun hd => absurd (hp₂.dvd_primorial_iff.mp hd) (by omega)
  have hX' : max K (k.1 + 1) ≤ X := max_le hX (by have := k.2; omega)
  have happrox := sieveWeightSum_approx hKW hX' (Nat.mul_pos hp₁.pos hp₂.pos) hqW hα₂_cop
  -- Step 3: Monotonicity sandwich + diagSum bound
  obtain ⟨hnonneg, hmono, hbound⟩ := doubleShift_transform_props hW₀ hR k hp₁ hp₂ hp₁W hp₂W hpne
  have hquad := quadForm_bounds_of_monotone hW₀ hnonneg hmono
  set F₁ := Real.log (p₁ : ℝ) / Real.log (R k : ℝ) + (K : ℝ) / ((p₁ : ℝ) - 1)
  set F₂ := Real.log (p₂ : ℝ) / Real.log (R k : ℝ) + (K : ℝ) / ((p₂ : ℝ) - 1)
  have hdiag_le : diagSum K W R (maynardTransform K W R α₂) ≤
      4 * F₁ ^ 2 * F₂ ^ 2 * coprimeU W (R k) * ∏ j ∈ Finset.univ.erase k, coordI W (R j) := by
    have hstep1 : diagSum K W R (maynardTransform K W R α₂) ≤
        4 * F₁ ^ 2 * F₂ ^ 2 * ∑ u ∈ admissibleBox K W R,
          ((1 : ℝ) / ((u k).totient : ℝ)) *
          ∏ j ∈ Finset.univ.erase k, (yCoord (R j) (u j)) ^ 2 / ((u j).totient : ℝ) := by
      unfold diagSum
      rw [Finset.mul_sum]
      calc ∑ u ∈ admissible K W R,
              (maynardTransform K W R α₂ u) ^ 2 / (∏ j : Fin K, ((u j).totient : ℝ))
          ≤ ∑ u ∈ admissible K W R,
              4 * F₁ ^ 2 * F₂ ^ 2 *
              (((1 : ℝ) / ((u k).totient : ℝ)) *
               ∏ j ∈ Finset.univ.erase k, (yCoord (R j) (u j)) ^ 2 / ((u j).totient : ℝ)) := by
            apply Finset.sum_le_sum
            intro u hu
            have hbu := hbound u hu
            have hsq : (maynardTransform K W R α₂ u) ^ 2 ≤
                4 * F₁ ^ 2 * F₂ ^ 2 * ∏ j ∈ Finset.univ.erase k, (yCoord (R j) (u j)) ^ 2 := by
              have h1 := pow_le_pow_left₀ (hnonneg u hu) hbu 2
              have h2 : (2 * F₁ * F₂ * ∏ j ∈ Finset.univ.erase k, yCoord (R j) (u j)) ^ 2 =
                  4 * F₁ ^ 2 * F₂ ^ 2 * ∏ j ∈ Finset.univ.erase k, (yCoord (R j) (u j)) ^ 2 := by
                rw [mul_pow, mul_pow, mul_pow, Finset.prod_pow]; ring
              linarith
            have hden_pos : (0 : ℝ) < ∏ j : Fin K, ((u j).totient : ℝ) :=
              Finset.prod_pos fun j _ => totient_pos_of_pos ((mem_admissible.mp hu).1 j).1
            calc (maynardTransform K W R α₂ u) ^ 2 / (∏ j : Fin K, ((u j).totient : ℝ))
                ≤ (4 * F₁ ^ 2 * F₂ ^ 2 * ∏ j ∈ Finset.univ.erase k, (yCoord (R j) (u j)) ^ 2) /
                  (∏ j : Fin K, ((u j).totient : ℝ)) :=
                  div_le_div_of_nonneg_right hsq hden_pos.le
              _ = 4 * F₁ ^ 2 * F₂ ^ 2 *
                  (((1 : ℝ) / ((u k).totient : ℝ)) *
                   ∏ j ∈ Finset.univ.erase k, (yCoord (R j) (u j)) ^ 2 / ((u j).totient : ℝ)) := by
                  rw [Finset.prod_div_distrib, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
                  simp only [div_eq_mul_inv, mul_inv]; ring
        _ ≤ ∑ u ∈ admissibleBox K W R,
              4 * F₁ ^ 2 * F₂ ^ 2 *
              (((1 : ℝ) / ((u k).totient : ℝ)) *
               ∏ j ∈ Finset.univ.erase k, (yCoord (R j) (u j)) ^ 2 / ((u j).totient : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
              mul_nonneg (by positivity)
                (mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => by positivity))
    have hbox_eq : ∑ u ∈ admissibleBox K W R,
        ((1 : ℝ) / ((u k).totient : ℝ)) *
        ∏ j ∈ Finset.univ.erase k, (yCoord (R j) (u j)) ^ 2 / ((u j).totient : ℝ) =
        coprimeU W (R k) * ∏ j ∈ Finset.univ.erase k, coordI W (R j) := by
      let g : Fin K → ℕ → ℝ := fun j v =>
        if j = k then (1 : ℝ) / (v.totient : ℝ) else (yCoord (R j) v) ^ 2 / (v.totient : ℝ)
      have hterm : ∀ u : Fin K → ℕ,
          ((1 : ℝ) / ((u k).totient : ℝ)) *
          ∏ j ∈ Finset.univ.erase k, (yCoord (R j) (u j)) ^ 2 / ((u j).totient : ℝ) =
          ∏ j : Fin K, g j (u j) := by
        intro u
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
        congr 1
        · simp [g]
        · apply Finset.prod_congr rfl
          intro j hj; simp [g, (Finset.mem_erase.mp hj).1]
      simp_rw [hterm]
      unfold admissibleBox
      rw [← Finset.prod_univ_sum (t := fun j : Fin K => sqfreeCoprime W (R j)) (f := g)]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
      congr 1
      · simp [g, coprimeU]
      · apply Finset.prod_congr rfl
        intro j hj; simp [g, coordI, (Finset.mem_erase.mp hj).1]
    rw [hbox_eq] at hstep1
    linarith
  have hL1 : (∑ d ∈ admissible K W R, |α₂ d|) ^ 2 ≤ (∏ j : Fin K, (R j : ℝ)) ^ 6 := by
    have h1 : ∑ d ∈ admissible K W R, |α₂ d| ≤ ∑ d ∈ admissible K W R, |lam d| :=
      (sum_abs_shiftPrime_le k hp₂ hsupp_α₁).trans (sum_abs_shiftPrime_le k hp₁ hsupp_lam)
    have h2 : ∑ d ∈ admissible K W R, |lam d| ≤ (∏ j : Fin K, (R j : ℝ)) ^ 3 :=
      sum_abs_lamFromY_le fun r _ => by
        rw [abs_of_nonneg (yTuple_nonneg K W R r)]; exact yTuple_le_one hR r
    have h3 : ((∏ j : Fin K, (R j : ℝ)) ^ 3) ^ 2 = (∏ j : Fin K, (R j : ℝ)) ^ 6 := by ring
    exact h3 ▸ pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) (h1.trans h2) 2
  have hquad_le : quadForm K W R α₂ ≤
      Real.exp ((K : ℝ) ^ 2 / ((W₀ : ℝ) - 1)) *
      (4 * F₁ ^ 2 * F₂ ^ 2 * coprimeU W (R k) * ∏ j ∈ Finset.univ.erase k, coordI W (R j)) := by
    have h1 : quadForm K W R α₂ ≤
        Real.exp ((K : ℝ) ^ 2 / ((W₀ : ℝ) - 1)) * diagSum K W R (maynardTransform K W R α₂) := by
      have := (abs_le.mp hquad).2; linarith
    exact h1.trans (mul_le_mul_of_nonneg_left hdiag_le (Real.exp_pos _).le)
  have h3 := (abs_le.mp happrox).2
  have h4 : ((X : ℝ) / ((W : ℝ) * ((p₁ * p₂ : ℕ) : ℝ))) * quadForm K W R α₂ ≤
      ((X : ℝ) / ((W : ℝ) * ((p₁ * p₂ : ℕ) : ℝ))) *
        (Real.exp ((K : ℝ) ^ 2 / ((W₀ : ℝ) - 1)) *
         (4 * F₁ ^ 2 * F₂ ^ 2 * coprimeU W (R k) * ∏ j ∈ Finset.univ.erase k, coordI W (R j))) :=
    mul_le_mul_of_nonneg_left hquad_le (by positivity)
  linarith

end OpenProofs.Lib.BarrierSieveOps
