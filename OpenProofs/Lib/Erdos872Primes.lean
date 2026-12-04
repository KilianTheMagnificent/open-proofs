import Mathlib
import OpenProofs.Lib.Erdos872Cones

/-!
# Elementary Prime Sum, CRT, and Smooth-Part Bounds for Erdős Problem #872

Self-contained elementary number-theory toolkit supporting `OpenProofs.Lib.Erdos872Coverage`:
- `sum_prime_log_div_le`: `∑_{p ≤ Y} log p / p ≤ 2 log Y` via `∏_{p ≤ Y} p^(Y / p) ∣ Y!`.
- `prod_one_sub_inv_ge`: `∏_{B < p ≤ B^12} (1 - 1/p) ≥ exp (-48)`.
- `exists_prod_one_sub_inv_le`: `∏_{a < p ≤ b} (1 - 1/p)` becomes arbitrarily small.
- Pure-`Finset` CRT periodicity & product counting (`card_filter_range_mul_of_coprime`).
- Smooth/band/rough factorizations and first-moment Markov bounds.
-/

namespace OpenProofs.Lib.Erdos872Primes

open Finset OpenProofs.Lib.Erdos872Cones

lemma prime_dvd_finset_prod_iff {ι : Type*} {s : Finset ι} {f : ι → ℕ} {p : ℕ} (hp : p.Prime) :
    p ∣ ∏ i ∈ s, f i ↔ ∃ i ∈ s, p ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hp.not_dvd_one]
  | @insert a s has ih =>
    rw [Finset.prod_insert has, hp.dvd_mul, ih]
    simp only [mem_insert, exists_eq_or_imp]

lemma gcd_add_of_dvd {x y M : ℕ} (hM : y ∣ M) : Nat.gcd (x + M) y = Nat.gcd x y := by
  apply Nat.dvd_antisymm
  · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
    have h1 := Nat.gcd_dvd_left (x + M) y
    have h2 := dvd_trans (Nat.gcd_dvd_right (x + M) y) hM
    exact (Nat.dvd_add_left h2).mp h1
  · exact Nat.dvd_gcd (dvd_add (Nat.gcd_dvd_left x y) (dvd_trans (Nat.gcd_dvd_right x y) hM))
      (Nat.gcd_dvd_right x y)

private lemma prod_Icc_one_eq_factorial (Y : ℕ) : ∏ x ∈ Icc 1 Y, x = Y.factorial := by
  induction Y with
  | zero => simp
  | succ k ih =>
    rw [show Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) by
      ext x; simp only [mem_Icc, mem_insert]; omega]
    rw [prod_insert (by simp), ih, Nat.factorial_succ]

private lemma factorial_le_pow (Y : ℕ) : Y.factorial ≤ Y ^ Y := by
  induction Y with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, pow_succ']
    exact Nat.mul_le_mul_left (k + 1) (le_trans ih (Nat.pow_le_pow_left (Nat.le_succ k) k))

/-- Elementary prime logarithmic sum bound: `∑_{p ≤ Y} log p / p ≤ 2 log Y`. -/
lemma sum_prime_log_div_le (Y : ℕ) (hY : 2 ≤ Y) :
    ∑ p ∈ (Icc 2 Y).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) ≤ 2 * Real.log (Y : ℝ) := by
  set S := (Icc 2 Y).filter Nat.Prime
  have hdvd_all : ∏ p ∈ S, p ^ (Y / p) ∣ Y.factorial := by
    apply Finset.prod_dvd_of_isRelPrime
    · intro p hp q hq hne
      have hp' := (mem_filter.mp hp).2
      have hq' := (mem_filter.mp hq).2
      exact Nat.coprime_iff_isRelPrime.mp (((Nat.coprime_primes hp' hq').mpr hne).pow _ _)
    · intro p hp
      have hp' := (mem_filter.mp hp).2
      let T := (Icc 1 (Y / p)).image (fun k => k * p)
      have hTsub : T ⊆ Icc 1 Y := by
        intro x hx
        obtain ⟨k, hk, rfl⟩ := mem_image.mp hx
        obtain ⟨hk1, hkq⟩ := mem_Icc.mp hk
        exact mem_Icc.mpr ⟨by nlinarith [hp'.pos],
          le_trans (Nat.mul_le_mul_right p hkq) (Nat.div_mul_le_self Y p)⟩
      have hTprod : ∏ x ∈ T, x = (∏ k ∈ Icc 1 (Y / p), k) * p ^ (Y / p) := by
        rw [Finset.prod_image (fun a _ b _ hab => mul_right_cancel₀ hp'.ne_zero hab),
          Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc]
        simp
      have hd1 : ∏ x ∈ T, x ∣ ∏ x ∈ Icc 1 Y, x := Finset.prod_dvd_prod_of_subset _ _ _ hTsub
      rw [hTprod, prod_Icc_one_eq_factorial, prod_Icc_one_eq_factorial] at hd1
      exact dvd_trans (dvd_mul_left _ _) hd1
  have hprod_le : ∏ p ∈ S, p ^ (Y / p) ≤ Y ^ Y :=
    le_trans (Nat.le_of_dvd (Nat.factorial_pos Y) hdvd_all) (factorial_le_pow Y)
  have hprod_pos : (0 : ℝ) < (∏ p ∈ S, p ^ (Y / p) : ℕ) := by
    exact_mod_cast (Finset.prod_pos (s := S) (f := fun p => p ^ (Y / p)) fun p hp => pow_pos (Nat.Prime.pos (mem_filter.mp hp).2) _)
  have hlog_le : ∑ p ∈ S, ((Y / p : ℕ) : ℝ) * Real.log (p : ℝ) ≤ (Y : ℝ) * Real.log (Y : ℝ) := by
    have h1 : Real.log ((∏ p ∈ S, p ^ (Y / p) : ℕ) : ℝ) ≤ Real.log ((Y ^ Y : ℕ) : ℝ) :=
      Real.log_le_log hprod_pos (by exact_mod_cast hprod_le)
    rw [Nat.cast_prod, Real.log_prod (fun p hp => by
      exact_mod_cast (pow_pos (mem_filter.mp hp).2.pos _).ne'), Nat.cast_pow, Real.log_pow] at h1
    simpa only [Nat.cast_pow, Real.log_pow] using h1
  have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
  have hlogY_nonneg : 0 ≤ Real.log (Y : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Y))
  have hstep : (Y : ℝ) * ∑ p ∈ S, Real.log (p : ℝ) / (p : ℝ) ≤
      ∑ p ∈ S, ((Y / p : ℕ) : ℝ) * Real.log (p : ℝ) + ∑ p ∈ S, Real.log (p : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p hp => ?_
    have hp' := (mem_filter.mp hp).2
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp'.pos
    have hlogp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp'.one_lt.le)
    have hdiv : (Y : ℝ) / (p : ℝ) ≤ ((Y / p : ℕ) : ℝ) + 1 := by
      rw [div_le_iff₀ hp_pos]
      have hlt : Y < (Y / p + 1) * p := by linarith [Nat.lt_mul_div_succ Y hp'.pos]
      have hle : (Y : ℝ) ≤ ((Y / p + 1 : ℕ) : ℝ) * (p : ℝ) := by exact_mod_cast hlt.le
      push_cast at hle; linarith
    calc (Y : ℝ) * (Real.log (p : ℝ) / (p : ℝ))
        = ((Y : ℝ) / (p : ℝ)) * Real.log (p : ℝ) := by ring
      _ ≤ (((Y / p : ℕ) : ℝ) + 1) * Real.log (p : ℝ) := mul_le_mul_of_nonneg_right hdiv hlogp
      _ = ((Y / p : ℕ) : ℝ) * Real.log (p : ℝ) + Real.log (p : ℝ) := by ring
  have hsum_log : ∑ p ∈ S, Real.log (p : ℝ) ≤ (Y : ℝ) * Real.log (Y : ℝ) := by
    have hcard : S.card ≤ Y := le_trans (card_filter_le _ _) (by rw [Nat.card_Icc]; omega)
    calc ∑ p ∈ S, Real.log (p : ℝ)
        ≤ ∑ _p ∈ S, Real.log (Y : ℝ) := Finset.sum_le_sum fun p hp =>
          Real.log_le_log (by exact_mod_cast (mem_filter.mp hp).2.pos)
            (by exact_mod_cast (mem_Icc.mp (mem_filter.mp hp).1).2)
      _ = (S.card : ℝ) * Real.log (Y : ℝ) := by simp
      _ ≤ (Y : ℝ) * Real.log (Y : ℝ) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hlogY_nonneg
  nlinarith

lemma sum_prime_log_div_sub_one_le (Y : ℕ) (hY : 2 ≤ Y) :
    ∑ p ∈ (Icc 2 Y).filter Nat.Prime, Real.log (p : ℝ) / ((p : ℝ) - 1) ≤ 4 * Real.log (Y : ℝ) := by
  have h1 := sum_prime_log_div_le Y hY
  have h2 : ∑ p ∈ (Icc 2 Y).filter Nat.Prime, Real.log (p : ℝ) / ((p : ℝ) - 1) ≤
      2 * ∑ p ∈ (Icc 2 Y).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (mem_filter.mp hp).2.two_le
    have hlogp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by linarith)
    have hinv : 1 / ((p : ℝ) - 1) ≤ 2 / (p : ℝ) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
    calc Real.log (p : ℝ) / ((p : ℝ) - 1) = Real.log (p : ℝ) * (1 / ((p : ℝ) - 1)) := by ring
      _ ≤ Real.log (p : ℝ) * (2 / (p : ℝ)) := mul_le_mul_of_nonneg_left hinv hlogp
      _ = 2 * (Real.log (p : ℝ) / (p : ℝ)) := by ring
  linarith

lemma prod_one_sub_inv_ge (B : ℕ) (hB : 2 ≤ B) :
    Real.exp (-48) ≤ ∏ p ∈ (Ioc B (B ^ 12)).filter Nat.Prime, (1 - 1 / (p : ℝ)) := by
  set S := (Ioc B (B ^ 12)).filter Nat.Prime
  have hlogB : 0 < Real.log (B : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < B))
  have hsum_inv : ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ≤ 24 := by
    have hsub : S ⊆ (Icc 2 (B ^ 12)).filter Nat.Prime := fun p hp => by
      obtain ⟨hIoc, hpr⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hpr.two_le, (mem_Ioc.mp hIoc).2⟩, hpr⟩
    have hB12 : 2 ≤ B ^ 12 := le_trans hB (Nat.le_self_pow (by omega) B)
    have hbound := sum_prime_log_div_le (B ^ 12) hB12
    have hlog12 : Real.log ((B ^ 12 : ℕ) : ℝ) = 12 * Real.log (B : ℝ) := by
      rw [Nat.cast_pow, Real.log_pow]; ring
    rw [hlog12] at hbound
    have hle : Real.log (B : ℝ) * ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ≤
        ∑ p ∈ (Icc 2 (B ^ 12)).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) := by
      calc Real.log (B : ℝ) * ∑ p ∈ S, (1 : ℝ) / (p : ℝ)
          = ∑ p ∈ S, Real.log (B : ℝ) / (p : ℝ) := by rw [Finset.mul_sum]; congr 1; ext p; ring
        _ ≤ ∑ p ∈ S, Real.log (p : ℝ) / (p : ℝ) := Finset.sum_le_sum fun p hp => by
            have hpB : (B : ℝ) ≤ (p : ℝ) := by exact_mod_cast (mem_Ioc.mp (mem_filter.mp hp).1).1.le
            exact div_le_div_of_nonneg_right (Real.log_le_log (by exact_mod_cast (by omega : 0 < B)) hpB)
              (by exact_mod_cast (mem_filter.mp hp).2.pos.le)
        _ ≤ ∑ p ∈ (Icc 2 (B ^ 12)).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ =>
              div_nonneg (Real.log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.one_lt.le))
                (by exact_mod_cast (mem_filter.mp hp).2.pos.le)
    nlinarith
  have hprod_exp : ∏ p ∈ S, Real.exp (-(2 / (p : ℝ))) ≤ ∏ p ∈ S, (1 - 1 / (p : ℝ)) := by
    refine Finset.prod_le_prod (fun _ _ => (Real.exp_pos _).le) fun p hp => ?_
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (mem_filter.mp hp).2.two_le
    have hpos : 0 < 1 - 1 / (p : ℝ) := by
      have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2; linarith
    have h1 : 1 / (1 - 1 / (p : ℝ)) ≤ 1 + 2 / (p : ℝ) := by
      rw [div_le_iff₀ hpos]
      have : (1 + 2 / (p : ℝ)) * (1 - 1 / (p : ℝ)) = 1 + (p - 2) / ((p : ℝ) ^ 2) := by
        field_simp; ring
      rw [this]
      linarith [div_nonneg (show (0 : ℝ) ≤ (p : ℝ) - 2 by linarith) (sq_nonneg (p : ℝ))]
    have h2 : 1 / (1 - 1 / (p : ℝ)) ≤ Real.exp (2 / (p : ℝ)) :=
      le_trans h1 (by linarith [Real.add_one_le_exp (2 / (p : ℝ))])
    rw [Real.exp_neg]
    exact (inv_le_comm₀ (Real.exp_pos _) hpos).mpr (by simpa [one_div] using h2)
  calc Real.exp (-48)
      ≤ Real.exp (-(2 * ∑ p ∈ S, (1 : ℝ) / (p : ℝ))) := Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp (∑ p ∈ S, -(2 / (p : ℝ))) := by
        congr 1; rw [Finset.mul_sum, ← Finset.sum_neg_distrib]; congr 1; ext p; ring
    _ = ∏ p ∈ S, Real.exp (-(2 / (p : ℝ))) := Real.exp_sum _ _
    _ ≤ ∏ p ∈ S, (1 - 1 / (p : ℝ)) := hprod_exp

private lemma harmonic_pow_two_ge (m : ℕ) :
    1 + (m : ℝ) / 2 ≤ ∑ k ∈ Icc (1 : ℕ) (2 ^ m), (1 : ℝ) / (k : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : Icc (1 : ℕ) (2 ^ (m + 1)) = Icc (1 : ℕ) (2 ^ m) ∪ Icc ((2 : ℕ) ^ m + 1) (2 ^ (m + 1)) := by
      ext k; simp only [mem_Icc, mem_union]
      have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
      have h2 : 2 ^ m < 2 ^ (m + 1) := by rw [pow_succ]; omega
      omega
    have hdisj : Disjoint (Icc (1 : ℕ) (2 ^ m)) (Icc ((2 : ℕ) ^ m + 1) (2 ^ (m + 1))) :=
      Finset.disjoint_left.mpr fun k hk1 hk2 => by rw [mem_Icc] at hk1 hk2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have htail : (1 : ℝ) / 2 ≤ ∑ k ∈ Icc ((2 : ℕ) ^ m + 1) (2 ^ (m + 1)), (1 : ℝ) / (k : ℝ) := by
      have hcard : (Icc ((2 : ℕ) ^ m + 1) (2 ^ (m + 1))).card = 2 ^ m := by
        rw [Nat.card_Icc, pow_succ]; omega
      calc (1 : ℝ) / 2
          = ((2 ^ m : ℕ) : ℝ) * (1 / ((2 ^ (m + 1) : ℕ) : ℝ)) := by
            push_cast [pow_succ]; field_simp
        _ = ∑ _k ∈ Icc ((2 : ℕ) ^ m + 1) (2 ^ (m + 1)), (1 : ℝ) / ((2 ^ (m + 1) : ℕ) : ℝ) := by
            rw [Finset.sum_const, hcard, nsmul_eq_mul]
        _ ≤ ∑ k ∈ Icc ((2 : ℕ) ^ m + 1) (2 ^ (m + 1)), (1 : ℝ) / (k : ℝ) :=
            Finset.sum_le_sum fun k hk =>
              one_div_le_one_div_of_le (by exact_mod_cast (by have := (mem_Icc.mp hk).1; omega : 0 < k))
                (by exact_mod_cast (mem_Icc.mp hk).2)
    push_cast; linarith

private lemma geom_sum_inv_prime_le (q n : ℕ) (hq : q.Prime) :
    ∑ j ∈ range n, (1 / (q : ℝ)) ^ j ≤ (1 - 1 / (q : ℝ))⁻¹ := by
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.two_le
  have hle : 1 / (q : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hq2
  have hden : 0 < 1 - 1 / (q : ℝ) := by linarith
  rw [← one_div, le_div_iff₀ hden, geom_sum_mul_neg]
  exact sub_le_self _ (by positivity)

private lemma sum_smooth_inv_le_euler (b : ℕ) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ∑ k ∈ (Icc 1 b).filter (fun k => k.primeFactors ⊆ S), (1 : ℝ) / (k : ℝ) ≤
      ∏ p ∈ S, (1 - 1 / (p : ℝ))⁻¹ := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have hsub : (Icc 1 b).filter (fun k => k.primeFactors ⊆ ∅) ⊆ {1} := fun k hk => by
      obtain ⟨hkIcc, hpf⟩ := mem_filter.mp hk
      have hk1 : 1 ≤ k := (mem_Icc.mp hkIcc).1
      rw [Finset.mem_singleton]
      by_contra hne
      have hmin : k.minFac ∈ k.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd k, by omega⟩
      exact Finset.notMem_empty _ (hpf hmin)
    calc ∑ k ∈ (Icc 1 b).filter (fun k => k.primeFactors ⊆ ∅), (1 : ℝ) / (k : ℝ)
        ≤ ∑ k ∈ ({1} : Finset ℕ), (1 : ℝ) / (k : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = 1 := by simp
      _ = ∏ p ∈ (∅ : Finset ℕ), (1 - 1 / (p : ℝ))⁻¹ := by simp
  | @insert q S hqS ih =>
    have hq : q.Prime := hS q (mem_insert_self q S)
    have hS' : ∀ p ∈ S, p.Prime := fun p hp => hS p (mem_insert_of_mem hp)
    rw [Finset.prod_insert hqS]
    set A := (Icc 1 b).filter (fun k => k.primeFactors ⊆ insert q S)
    set B := (Icc 1 b).filter (fun m => m.primeFactors ⊆ S)
    have himg : A ⊆ ((range (b + 1)) ×ˢ B).image (fun jm : ℕ × ℕ => q ^ jm.1 * jm.2) := by
      intro k hk
      obtain ⟨hkIcc, hpf⟩ := mem_filter.mp hk
      obtain ⟨hk1, hkb⟩ := mem_Icc.mp hkIcc
      set j := k.factorization q
      have hdvd : q ^ j ∣ k := Nat.ordProj_dvd k q
      set m := k / q ^ j
      have hm_eq : q ^ j * m = k := Nat.mul_div_cancel' hdvd
      have hm1 : 1 ≤ m := by by_contra hm0; push Not at hm0; interval_cases m; simp at hm_eq; omega
      have hj_le : j ≤ b := by
        have h1 : 2 ^ j ≤ q ^ j := Nat.pow_le_pow_left hq.two_le j
        have h2 : j < 2 ^ j := Nat.lt_two_pow_self
        have h3 : q ^ j ≤ k := Nat.le_of_dvd (by omega) hdvd
        omega
      have hmpf : m.primeFactors ⊆ S := fun p hp => by
        have hpm_dvd := Nat.dvd_of_mem_primeFactors hp
        have hpr := Nat.prime_of_mem_primeFactors hp
        have hpk : p ∈ k.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hpr, dvd_trans hpm_dvd (by rw [← hm_eq]; exact dvd_mul_left _ _), by omega⟩
        rcases mem_insert.mp (hpf hpk) with heq | hpS
        · subst p
          exfalso
          have hq_dvd : q ^ (j + 1) ∣ k := by rw [pow_succ, ← hm_eq]; exact Nat.mul_dvd_mul_left _ hpm_dvd
          have := (hq.pow_dvd_iff_le_factorization (by omega)).mp hq_dvd
          omega
        · exact hpS
      exact mem_image.mpr ⟨(j, m), mem_product.mpr ⟨mem_range.mpr (by omega),
        mem_filter.mpr ⟨mem_Icc.mpr ⟨hm1, le_trans (Nat.div_le_self k _) hkb⟩, hmpf⟩⟩, hm_eq⟩
    calc ∑ k ∈ A, (1 : ℝ) / (k : ℝ)
        ≤ ∑ k ∈ ((range (b + 1)) ×ˢ B).image (fun jm : ℕ × ℕ => q ^ jm.1 * jm.2), (1 : ℝ) / (k : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ => by positivity
      _ ≤ ∑ jm ∈ (range (b + 1)) ×ˢ B, (1 : ℝ) / ((q ^ jm.1 * jm.2 : ℕ) : ℝ) :=
          Finset.sum_image_le_of_nonneg (f := fun k : ℕ => (1 : ℝ) / k) (g := fun jm : ℕ × ℕ => q ^ jm.1 * jm.2) fun _ _ => by positivity
      _ = (∑ j ∈ range (b + 1), (1 / (q : ℝ)) ^ j) * ∑ m ∈ B, (1 : ℝ) / (m : ℝ) := by
          rw [Finset.sum_product, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by push_cast; rw [one_div_pow]; ring
      _ ≤ (1 - 1 / (q : ℝ))⁻¹ * ∏ p ∈ S, (1 - 1 / (p : ℝ))⁻¹ :=
          mul_le_mul (geom_sum_inv_prime_le q (b + 1) hq) (ih hS')
            (Finset.sum_nonneg fun _ _ => by positivity)
            (inv_nonneg.mpr (by
              have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.two_le
              have : 1 / (q : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hq2; linarith))

lemma exists_prod_one_sub_inv_le (a : ℕ) (η : ℝ) (hη : 0 < η) :
    ∃ b > a, ∏ p ∈ (Ioc a b).filter Nat.Prime, (1 - 1 / (p : ℝ)) ≤ η := by
  set Pa := ∏ p ∈ (Icc 2 a).filter Nat.Prime, (1 - 1 / (p : ℝ))
  have hPa_pos : 0 < Pa := Finset.prod_pos fun p hp => by
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (mem_filter.mp hp).2.two_le
    have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2; linarith
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / (η * Pa) + (a : ℝ))
  set b := max (a + 1) (2 ^ m)
  refine ⟨b, lt_of_lt_of_le (Nat.lt_succ_self a) (le_max_left _ _), ?_⟩
  have hharm : 1 + (m : ℝ) / 2 ≤ ∑ k ∈ Icc 1 b, (1 : ℝ) / (k : ℝ) :=
    le_trans (harmonic_pow_two_ge m)
      (Finset.sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (le_max_right _ _)) fun _ _ _ => by positivity)
  have hfil_eq : (Icc 1 b).filter (fun k => k.primeFactors ⊆ (Icc 2 b).filter Nat.Prime) = Icc 1 b := by
    rw [Finset.filter_eq_self]
    intro k hk p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hpr.two_le,
      le_trans (Nat.le_of_dvd (by have := (mem_Icc.mp hk).1; omega) (Nat.dvd_of_mem_primeFactors hp))
        (mem_Icc.mp hk).2⟩, hpr⟩
  have heuler := sum_smooth_inv_le_euler b ((Icc 2 b).filter Nat.Prime) (fun p hp => (mem_filter.mp hp).2)
  rw [hfil_eq, Finset.prod_inv_distrib] at heuler
  have hPb_le : ∏ p ∈ (Icc 2 b).filter Nat.Prime, (1 - 1 / (p : ℝ)) ≤ η * Pa := by
    have h1 : ∏ p ∈ (Icc 2 b).filter Nat.Prime, (1 - 1 / (p : ℝ)) ≤ (1 + (m : ℝ) / 2)⁻¹ := by
      rw [← inv_inv (∏ p ∈ (Icc 2 b).filter Nat.Prime, (1 - 1 / (p : ℝ)))]
      exact inv_anti₀ (by positivity) (le_trans hharm heuler)
    have h2 : (1 + (m : ℝ) / 2)⁻¹ ≤ η * Pa := by
      rw [inv_le_comm₀ (by positivity) (mul_pos hη hPa_pos)]
      have : (1 : ℝ) / (η * Pa) < (m : ℝ) / 2 := by
        rw [show 2 / (η * Pa) = 2 * (1 / (η * Pa)) by ring] at hm
        linarith only [hm, (Nat.cast_nonneg a : (0 : ℝ) ≤ a)]
      linarith [show (η * Pa)⁻¹ = 1 / (η * Pa) from (one_div _).symm]
    exact le_trans h1 h2
  have hsplit : (Icc 2 b).filter Nat.Prime =
      (Icc 2 a).filter Nat.Prime ∪ (Ioc a b).filter Nat.Prime := by
    ext p; simp only [mem_filter, mem_Icc, mem_Ioc, mem_union]
    have hab : a < b := lt_of_lt_of_le (Nat.lt_succ_self a) (le_max_left _ _)
    constructor
    · rintro ⟨⟨h2, hpb⟩, hpr⟩
      by_cases hpa : p ≤ a
      · exact Or.inl ⟨⟨h2, hpa⟩, hpr⟩
      · exact Or.inr ⟨⟨by omega, hpb⟩, hpr⟩
    · rintro (⟨⟨h2, hpa⟩, hpr⟩ | ⟨⟨hpa, hpb⟩, hpr⟩)
      · exact ⟨⟨h2, le_trans hpa hab.le⟩, hpr⟩
      · exact ⟨⟨hpr.two_le, hpb⟩, hpr⟩
  have hdisj : Disjoint ((Icc 2 a).filter Nat.Prime) ((Ioc a b).filter Nat.Prime) :=
    Finset.disjoint_left.mpr fun p h1 h2 => by
      have := (mem_Icc.mp (mem_filter.mp h1).1).2; have := (mem_Ioc.mp (mem_filter.mp h2).1).1; omega
  rw [hsplit, Finset.prod_union hdisj] at hPb_le
  change Pa * _ ≤ η * Pa at hPb_le
  exact le_of_mul_le_mul_left (by simpa only [mul_comm η Pa] using hPb_le) hPa_pos

/-- `M`-periodicity of a predicate on `ℕ`. -/
def Periodic (M : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ x, P (x + M) ↔ P x

lemma periodic_mod {M : ℕ} {P : ℕ → Prop} (hM : 0 < M) (hP : Periodic M P) :
    ∀ x, P x ↔ P (x % M) := by
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases hlt : x < M
    · rw [Nat.mod_eq_of_lt hlt]
    · have hsub : x - M + M = x := Nat.sub_add_cancel (by omega)
      calc
        P x ↔ P (x - M) := by simpa only [hsub] using hP (x - M)
        _ ↔ P ((x - M) % M) := ih _ (by omega)
        _ ↔ P (x % M) := by
          have h := Nat.add_mod_right (x - M) M
          rw [hsub] at h
          rw [h]

lemma card_filter_range_mul_of_coprime {M₁ M₂ : ℕ} {P₁ P₂ : ℕ → Prop}
    [DecidablePred P₁] [DecidablePred P₂]
    (h₁ : 0 < M₁) (h₂ : 0 < M₂) (hcop : Nat.Coprime M₁ M₂)
    (hP₁ : Periodic M₁ P₁) (hP₂ : Periodic M₂ P₂) :
    ((range (M₁ * M₂)).filter (fun x => P₁ x ∧ P₂ x)).card =
      ((range M₁).filter P₁).card * ((range M₂).filter P₂).card := by
  let f : ℕ → ℕ × ℕ := fun x => (x % M₁, x % M₂)
  have hf_inj : Set.InjOn f (range (M₁ * M₂) : Set ℕ) := by
    intro x hx y hy hxy
    simp only [mem_coe, mem_range] at hx hy
    have h1 : x % M₁ = y % M₁ := congrArg Prod.fst hxy
    have h2 : x % M₂ = y % M₂ := congrArg Prod.snd hxy
    have h := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h1,h2⟩
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] using h
  have himg_eq : (range (M₁ * M₂)).image f = range M₁ ×ˢ range M₂ := by
    apply Finset.eq_of_subset_of_card_le
    · intro p hp
      obtain ⟨x, _, rfl⟩ := mem_image.mp hp
      exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt x h₁), mem_range.mpr (Nat.mod_lt x h₂)⟩
    · rw [Finset.card_image_of_injOn hf_inj, card_range, card_product, card_range, card_range]
  have hfil_img : ((range (M₁ * M₂)).filter (fun x => P₁ x ∧ P₂ x)).image f =
      ((range M₁).filter P₁) ×ˢ ((range M₂).filter P₂) := by
    ext ⟨a, b⟩
    simp only [mem_image, mem_filter, mem_product, mem_range]
    constructor
    · rintro ⟨x, ⟨_, hp1, hp2⟩, hfx⟩
      have h1 : x % M₁ = a := congrArg Prod.fst hfx
      have h2 : x % M₂ = b := congrArg Prod.snd hfx
      exact ⟨⟨h1 ▸ Nat.mod_lt x h₁, h1 ▸ (periodic_mod h₁ hP₁ x).mp hp1⟩,
        ⟨h2 ▸ Nat.mod_lt x h₂, h2 ▸ (periodic_mod h₂ hP₂ x).mp hp2⟩⟩
    · rintro ⟨⟨ha, hpa⟩, ⟨hb, hpb⟩⟩
      have hab : (a, b) ∈ (range (M₁ * M₂)).image f := by
        rw [himg_eq]; exact mem_product.mpr ⟨mem_range.mpr ha, mem_range.mpr hb⟩
      obtain ⟨x, hx, hfx⟩ := mem_image.mp hab
      have h1 : x % M₁ = a := congrArg Prod.fst hfx
      have h2 : x % M₂ = b := congrArg Prod.snd hfx
      exact ⟨x, ⟨mem_range.mp hx, (periodic_mod h₁ hP₁ x).mpr (h1 ▸ hpa),
        (periodic_mod h₂ hP₂ x).mpr (h2 ▸ hpb)⟩, hfx⟩
  rw [← card_product, ← hfil_img, Finset.card_image_of_injOn (hf_inj.mono fun x hx =>
    mem_coe.mpr (mem_filter.mp (mem_coe.mp hx)).1)]

lemma card_filter_range_mul_periodic {M : ℕ} {P : ℕ → Prop} [DecidablePred P]
    (hP : Periodic M P) (k : ℕ) :
    ((range (k * M)).filter P).card = k * ((range M).filter P).card := by
  have hmul_per : ∀ m r, P (m * M + r) ↔ P r := by
    intro m r; induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_mul, show m * M + M + r = (m * M + r) + M by omega]
      exact (hP _).trans ih
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : range ((k + 1) * M) = range (k * M) ∪ (range M).image (fun r => k * M + r) := by
      ext x; simp only [mem_range, mem_union, mem_image, Nat.succ_mul]
      exact ⟨fun hx => if h : x < k * M then Or.inl h else Or.inr ⟨x - k * M, by omega, by omega⟩,
        fun h => by rcases h with hx | ⟨r, hr, rfl⟩ <;> omega⟩
    have hdisj : Disjoint (range (k * M)) ((range M).image (fun r => k * M + r)) :=
      Finset.disjoint_left.mpr fun x h1 h2 => by
        obtain ⟨r, _, rfl⟩ := mem_image.mp h2; rw [mem_range] at h1; omega
    have hshift : (((range M).image (fun r => k * M + r)).filter P).card =
        ((range M).filter P).card := by
      have heq : ((range M).image (fun r => k * M + r)).filter P =
          ((range M).filter P).image (fun r => k * M + r) := by
        ext x; simp only [mem_filter, mem_image]
        exact ⟨fun ⟨⟨r, hr, hrx⟩, hPx⟩ => ⟨r, ⟨hr, (hmul_per k r).mp (hrx ▸ hPx)⟩, hrx⟩,
          fun ⟨r, ⟨hr, hPr⟩, hrx⟩ => ⟨⟨r, hr, hrx⟩, hrx ▸ (hmul_per k r).mpr hPr⟩⟩
      rw [heq, Finset.card_image_of_injective _ (fun _ _ hab => by omega)]
    rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint (hdisj.mono (filter_subset _ _)
      (filter_subset _ _)), ih, hshift, Nat.succ_mul]

lemma card_filter_Icc_le_of_periodic {M n : ℕ} {P : ℕ → Prop} [DecidablePred P]
    (hM : 0 < M) (hP : Periodic M P) :
    ((Icc 1 n).filter P).card ≤ (n / M + 1) * ((range M).filter P).card := by
  have hsub : (Icc 1 n).filter P ⊆ (range ((n / M + 1) * M)).filter P := fun x hx => by
    obtain ⟨hIcc, hPx⟩ := mem_filter.mp hx
    have hlt : n < (n / M + 1) * M := by linarith [Nat.lt_mul_div_succ n hM]
    exact mem_filter.mpr ⟨mem_range.mpr (by have := (mem_Icc.mp hIcc).2; omega), hPx⟩
  exact le_trans (Finset.card_le_card hsub) (by rw [card_filter_range_mul_periodic hP])

lemma card_coprime_prod_primes (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ((range (∏ p ∈ S, p)).filter (fun x => Nat.Coprime x (∏ p ∈ S, p))).card =
      ∏ p ∈ S, (p - 1) := by
  classical
  have hcard (t : ℕ) : ((range t).filter (fun x => Nat.Coprime x t)).card = t.totient := by
    rw [Nat.totient_eq_card_coprime]
    congr 1
    ext x
    simp only [mem_filter]; exact and_congr_right fun _ => Nat.coprime_comm
  rw [hcard]
  induction S using Finset.induction_on with
  | empty => simp
  | @insert q S hqS ih =>
    have hq := hS q (mem_insert_self _ _)
    have ht : ∀ p ∈ S, p.Prime := fun p hp => hS p (mem_insert_of_mem hp)
    have hc : Nat.Coprime q (∏ p ∈ S, p) := Nat.Coprime.prod_right fun p hp =>
      (Nat.coprime_primes hq (ht p hp)).mpr (fun h => hqS (h ▸ hp))
    rw [prod_insert hqS, prod_insert hqS, Nat.totient_mul hc, Nat.totient_prime hq, ih ht]

/-- Product of prime powers `p^{v_p(x)}` for primes `p ≤ w`. -/
def smoothPart (w x : ℕ) : ℕ :=
  ∏ p ∈ x.primeFactors.filter (· ≤ w), p ^ (x.factorization p)

/-- Product of prime powers `p^{v_p(x)}` for primes `a < p ≤ b`. -/
def bandPart (a b x : ℕ) : ℕ :=
  ∏ p ∈ x.primeFactors.filter (fun p => a < p ∧ p ≤ b), p ^ (x.factorization p)

/-- Product of prime powers `p^{v_p(x)}` for primes `p > w`. -/
def roughPart (w x : ℕ) : ℕ :=
  ∏ p ∈ x.primeFactors.filter (fun p => w < p), p ^ (x.factorization p)

lemma smoothPart_mul_roughPart {w x : ℕ} (hx : x ≠ 0) :
    smoothPart w x * roughPart w x = x := by
  have h1 := Nat.prod_factorization_pow_eq_self hx
  rw [Finsupp.prod, Nat.support_factorization] at h1
  unfold smoothPart roughPart
  have hnot : (fun p => ¬ p ≤ w) = (fun p => w < p) := by funext p; exact propext (not_le : ¬ p ≤ w ↔ w < p)
  simpa only [← hnot, Finset.prod_filter_mul_prod_filter_not] using h1

lemma smoothPart_pos (w x : ℕ) : 0 < smoothPart w x :=
  Finset.prod_pos fun _ hp => pow_pos (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos _

lemma smoothPart_dvd_of_le {w₁ w₂ x : ℕ} (hw : w₁ ≤ w₂) :
    smoothPart w₁ x ∣ smoothPart w₂ x :=
  Finset.prod_dvd_prod_of_subset _ _ _ fun _ hp =>
    mem_filter.mpr ⟨(mem_filter.mp hp).1, le_trans (mem_filter.mp hp).2 hw⟩

lemma smoothPart_split_of_coprime {a b c x : ℕ} (hab : a ≤ b) (hbc : b ≤ c)
    (hcop : Nat.Coprime x (∏ p ∈ (Ioc b c).filter Nat.Prime, p)) :
    smoothPart c x = smoothPart a x * bandPart a b x := by
  unfold smoothPart bandPart
  rw [← Finset.prod_union (Finset.disjoint_left.mpr fun p h1 h2 => by
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega)]
  congr 1; ext p; simp only [mem_filter, mem_union]
  constructor
  · rintro ⟨hpf, hpc⟩
    by_cases hpa : p ≤ a
    · exact Or.inl ⟨hpf, hpa⟩
    · right; refine ⟨hpf, by omega, ?_⟩
      by_contra hpb
      have hpr := Nat.prime_of_mem_primeFactors hpf
      have hpmem : p ∈ (Ioc b c).filter Nat.Prime := mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, hpc⟩, hpr⟩
      exact hpr.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hpf)
        (Finset.dvd_prod_of_mem _ hpmem))
  · rintro (⟨hpf, hpa⟩ | ⟨hpf, _, hpb⟩)
    · exact ⟨hpf, le_trans hpa (le_trans hab hbc)⟩
    · exact ⟨hpf, le_trans hpb hbc⟩

lemma list_split_gt {z : ℕ} :
    ∀ {l : List ℕ}, l.Pairwise (· ≥ ·) →
      l = l.filter (fun p => decide (z < p)) ++ l.filter (fun p => decide (¬ z < p))
  | [], _ => rfl
  | a :: t, hpw => by
    obtain ⟨ha, ht⟩ := List.pairwise_cons.mp hpw
    by_cases hza : z < a
    · simp only [List.filter_cons, decide_eq_true hza, decide_eq_false (not_not.mpr hza)]
      congr 1; exact list_split_gt ht
    · have ht_gt : t.filter (fun p => decide (z < p)) = [] :=
        List.filter_eq_nil_iff.mpr fun b hb => by have := ha b hb; simp only [decide_eq_true_eq]; omega
      have ht_le : t.filter (fun p => decide (¬ z < p)) = t :=
        List.filter_eq_self.mpr fun b hb => by have := ha b hb; simp only [decide_eq_true_eq]; omega
      simp only [List.filter_cons, decide_eq_false hza, decide_eq_true hza, Bool.false_eq_true, if_false, if_true, ht_gt, ht_le, List.nil_append]

lemma prod_filter_gt_eq_roughPart {z x : ℕ} (hx : x ≠ 0) :
    ((descPrimes x).filter (fun p => decide (z < p))).prod = roughPart z x := by
  set l₁ := (descPrimes x).filter (fun p => decide (z < p))
  have hl₁_pr : ∀ p ∈ l₁, p.Prime := fun p hp => descPrimes_prime (List.mem_of_mem_filter hp)
  have hl₁_pos : l₁.prod ≠ 0 := fun h0 => by
    exact (hl₁_pr 0 (List.prod_eq_zero_iff.mp h0)).ne_zero rfl
  have hr_pos : roughPart z x ≠ 0 :=
    (Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos _).ne'
  apply Nat.eq_of_factorization_eq hl₁_pos hr_pos
  intro q
  rw [factorization_list_prod_primes l₁ hl₁_pr q]
  have h1 : l₁.count q = if z < q then (descPrimes x).count q else 0 := by
    unfold l₁
    by_cases hzq : z < q
    · rw [if_pos hzq]
      exact List.count_filter (p := fun p : ℕ => decide (z < p)) (decide_eq_true hzq)
    · rw [if_neg hzq]; apply List.count_eq_zero.mpr
      intro h; exact hzq (of_decide_eq_true (List.mem_filter.mp h).2)
  have h2 : (descPrimes x).count q = x.factorization q := by
    have := factorization_list_prod_primes (descPrimes x) (fun p hp => descPrimes_prime hp) q
    rw [descPrimes_prod hx] at this; exact this.symm
  rw [h1, h2]
  unfold roughPart
  rw [Nat.factorization_prod (fun p hp => (pow_pos (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos _).ne'),
    Finset.sum_apply']
  simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  by_cases hzq : z < q
  · simp only [hzq, ite_true]
    by_cases hqpf : q ∈ x.primeFactors
    · rw [Finset.sum_eq_single q]
      · rw [(Nat.prime_of_mem_primeFactors hqpf).factorization_self, mul_one]
      · intro p hp hne
        rw [(Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).factorization,
          Finsupp.single_eq_of_ne hne.symm, mul_zero]
      · intro h; exact absurd (mem_filter.mpr ⟨hqpf, hzq⟩) h
    · have hfz : x.factorization q = 0 := Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
      rw [hfz]
      exact (Finset.sum_eq_zero fun p hp => by
        have hne : p ≠ q := fun h => hqpf (h ▸ (mem_filter.mp hp).1)
        rw [(Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).factorization,
          Finsupp.single_eq_of_ne hne.symm, mul_zero]).symm
  · simp only [hzq, ite_false]
    exact (Finset.sum_eq_zero fun p hp => by
      have hne : p ≠ q := fun h => hzq (h ▸ (mem_filter.mp hp).2)
      rw [(Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).factorization,
        Finsupp.single_eq_of_ne hne.symm, mul_zero]).symm

lemma card_bad_smoothPart_le (w A n : ℕ) (hw : 2 ≤ w) (hA : 1 ≤ A) :
    (((Icc 1 n).filter (fun x => w ^ A < smoothPart w x)).card : ℝ) ≤
      (4 : ℝ) / (A : ℝ) * (n : ℝ) := by
  have hlogw : 0 < Real.log (w : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < w))
  have hsum_x : ∑ x ∈ Icc 1 n, Real.log ((smoothPart w x : ℕ) : ℝ) ≤
      4 * (n : ℝ) * Real.log (w : ℝ) := by
    have hrewrite : ∀ x ∈ Icc 1 n, Real.log ((smoothPart w x : ℕ) : ℝ) =
        ∑ p ∈ (Icc 2 w).filter Nat.Prime, (x.factorization p : ℝ) * Real.log (p : ℝ) := by
      intro x _
      unfold smoothPart
      rw [Nat.cast_prod, Real.log_prod (fun p hp => by
        exact_mod_cast (pow_pos (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos _).ne')]
      simp only [Nat.cast_pow, Real.log_pow]
      have hsub : x.primeFactors.filter (· ≤ w) ⊆ (Icc 2 w).filter Nat.Prime := fun p hp => by
        have hpr := Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hpr.two_le, (mem_filter.mp hp).2⟩, hpr⟩
      exact Finset.sum_subset hsub fun p hp hnot => by
        have hnotpf : p ∉ x.primeFactors := fun hpf =>
          hnot (mem_filter.mpr ⟨hpf, (mem_Icc.mp (mem_filter.mp hp).1).2⟩)
        have hfz : x.factorization p = 0 := Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
        simp [hfz]
    rw [Finset.sum_congr rfl hrewrite, Finset.sum_comm]
    have hinner : ∀ p ∈ (Icc 2 w).filter Nat.Prime,
        ∑ x ∈ Icc 1 n, (x.factorization p : ℝ) * Real.log (p : ℝ) ≤
          (n : ℝ) * (Real.log (p : ℝ) / ((p : ℝ) - 1)) := by
      intro p hp
      have hpr := (mem_filter.mp hp).2
      have hlogp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpr.one_lt.le)
      rw [← Finset.sum_mul]
      have hsum : ∑ x ∈ Icc 1 n, x.factorization p = n.factorial.factorization p := by
        rw [← prod_Icc_one_eq_factorial n]
        exact (Nat.factorization_prod_apply (g := id) (p := p)
          fun x (hx : x ∈ Icc 1 n) => Nat.ne_of_gt (mem_Icc.mp hx).1).symm
      have hfac_sum : ∑ x ∈ Icc 1 n, (x.factorization p : ℝ) ≤ (n : ℝ) / ((p : ℝ) - 1) := by
        rw [← Nat.cast_sum, hsum, le_div_iff₀ (sub_pos.mpr (by exact_mod_cast hpr.one_lt))]
        rw [← Nat.cast_one, ← Nat.cast_sub hpr.one_lt.le, ← Nat.cast_mul]
        exact_mod_cast (Nat.div_mul_le_self n (p - 1) |> le_trans
          (Nat.mul_le_mul_right (p - 1) (Nat.factorization_factorial_le_div_pred hpr n)))
      calc (∑ x ∈ Icc 1 n, (x.factorization p : ℝ)) * Real.log (p : ℝ)
          ≤ ((n : ℝ) / ((p : ℝ) - 1)) * Real.log (p : ℝ) := mul_le_mul_of_nonneg_right hfac_sum hlogp
        _ = (n : ℝ) * (Real.log (p : ℝ) / ((p : ℝ) - 1)) := by ring
    calc ∑ p ∈ (Icc 2 w).filter Nat.Prime, ∑ x ∈ Icc 1 n, (x.factorization p : ℝ) * Real.log (p : ℝ)
        ≤ ∑ p ∈ (Icc 2 w).filter Nat.Prime, (n : ℝ) * (Real.log (p : ℝ) / ((p : ℝ) - 1)) :=
          Finset.sum_le_sum hinner
      _ = (n : ℝ) * ∑ p ∈ (Icc 2 w).filter Nat.Prime, Real.log (p : ℝ) / ((p : ℝ) - 1) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (n : ℝ) * (4 * Real.log (w : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_prime_log_div_sub_one_le w hw) (Nat.cast_nonneg n)
      _ = 4 * (n : ℝ) * Real.log (w : ℝ) := by ring
  set Bad := (Icc 1 n).filter (fun x => w ^ A < smoothPart w x)
  have hmarkov : (Bad.card : ℝ) * ((A : ℝ) * Real.log (w : ℝ)) ≤
      ∑ x ∈ Icc 1 n, Real.log ((smoothPart w x : ℕ) : ℝ) := by
    calc (Bad.card : ℝ) * ((A : ℝ) * Real.log (w : ℝ))
        = ∑ _x ∈ Bad, ((A : ℝ) * Real.log (w : ℝ)) := by simp
      _ ≤ ∑ x ∈ Bad, Real.log ((smoothPart w x : ℕ) : ℝ) := Finset.sum_le_sum fun x hx => by
          have h1 : Real.log ((w ^ A : ℕ) : ℝ) ≤ Real.log ((smoothPart w x : ℕ) : ℝ) :=
            Real.log_le_log (by exact_mod_cast pow_pos (by omega : 0 < w) A)
              (by exact_mod_cast (mem_filter.mp hx).2.le)
          simpa [Nat.cast_pow, Real.log_pow] using h1
      _ ≤ ∑ x ∈ Icc 1 n, Real.log ((smoothPart w x : ℕ) : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x _ _ =>
            Real.log_nonneg (by exact_mod_cast smoothPart_pos w x)
  have hApos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (by omega : 0 < A)
  rw [div_mul_eq_mul_div, le_div_iff₀ hApos]; nlinarith

lemma card_low_good_ge (w B : ℕ) (hB : 2 ≤ B) :
    let Slow := (Ioc w B).filter Nat.Prime
    let Plow := ∏ p ∈ Slow, p ^ (Nat.log p (B ^ 8) + 1)
    (Plow : ℝ) / 2 ≤ ((range Plow).filter (fun x => Nat.gcd x Plow < B ^ 8)).card := by
  intro Slow Plow
  have hPlow_pos : 0 < Plow := Finset.prod_pos fun p hp => pow_pos (mem_filter.mp hp).2.pos _
  have hswap : ((range Plow).filter (fun x => Nat.gcd x Plow < B ^ 8)).card =
      ((Icc 1 Plow).filter (fun x => Nat.gcd x Plow < B ^ 8)).card := by
    have h1 : range Plow = insert 0 (Icc 1 (Plow - 1)) := by
      ext x; simp only [mem_range, mem_insert, mem_Icc]; omega
    have h2 : Icc 1 Plow = insert Plow (Icc 1 (Plow - 1)) := by
      ext x; simp only [mem_insert, mem_Icc]; omega
    rw [h1, h2, Finset.filter_insert, Finset.filter_insert]
    simp only [Nat.gcd_zero_left, Nat.gcd_self]
    by_cases hlt : Plow < B ^ 8
    · have hn : Plow ∉ (Icc 1 (Plow - 1)).filter (fun x => Nat.gcd x Plow < B ^ 8) := by
        intro hx; have := (mem_Icc.mp (mem_filter.mp hx).1).2; omega
      simp [hlt, hn]
    · simp [hlt]
  rw [hswap]
  have hPfac : ∀ p, Plow.factorization p = if p ∈ Slow then Nat.log p (B ^ 8) + 1 else 0 := by
    intro p; unfold Plow
    rw [Nat.factorization_prod (fun q hq => (pow_pos (mem_filter.mp hq).2.pos _).ne'), Finset.sum_apply']
    simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    by_cases hp : p ∈ Slow
    · rw [Finset.sum_eq_single p]
      · rw [(mem_filter.mp hp).2.factorization_self, mul_one, if_pos hp]
      · intro q hq hne; rw [(mem_filter.mp hq).2.factorization, Finsupp.single_eq_of_ne hne.symm, mul_zero]
      · intro h; exact absurd hp h
    · rw [if_neg hp]
      exact Finset.sum_eq_zero fun q hq => by
        have hne : q ≠ p := fun h => hp (h ▸ hq)
        rw [(mem_filter.mp hq).2.factorization, Finsupp.single_eq_of_ne hne.symm, mul_zero]
  have hsum_gcd : ∑ x ∈ Icc 1 Plow, Real.log ((Nat.gcd x Plow : ℕ) : ℝ) ≤
      4 * (Plow : ℝ) * Real.log (B : ℝ) := by
    have hrewrite : ∀ x ∈ Icc 1 Plow, Real.log ((Nat.gcd x Plow : ℕ) : ℝ) =
        ∑ p ∈ Slow, (((Icc 1 (Nat.log p (B ^ 8) + 1)).filter (fun j => p ^ j ∣ x)).card : ℝ) *
          Real.log (p : ℝ) := by
      intro x hx
      have hx0 : x ≠ 0 := by have := (mem_Icc.mp hx).1; omega
      have hg0 : Nat.gcd x Plow ≠ 0 := (Nat.gcd_pos_of_pos_right x hPlow_pos).ne'
      have hg_fac : ∀ p, (Nat.gcd x Plow).factorization p =
          if p ∈ Slow then min (x.factorization p) (Nat.log p (B ^ 8) + 1) else 0 := fun p => by
        rw [Nat.factorization_gcd hx0 hPlow_pos.ne', Finsupp.inf_apply, hPfac p]
        split_ifs <;> simp
      have hg_prod : Nat.gcd x Plow = ∏ p ∈ Slow, p ^ ((Nat.gcd x Plow).factorization p) := by
        have h1 := (Nat.prod_factorization_pow_eq_self hg0).symm
        rw [Finsupp.prod, Nat.support_factorization] at h1
        refine h1.trans ?_
        refine Finset.prod_subset (fun p hp => by
          by_contra hnot
          exact (Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization])) (by rw [hg_fac p, if_neg hnot]))
          (fun p _ hnot => by
            have : (Nat.gcd x Plow).factorization p = 0 :=
              Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
            rw [this, pow_zero])
      conv_lhs => rw [hg_prod]
      rw [Nat.cast_prod, Real.log_prod (fun p hp => by exact_mod_cast (pow_pos (mem_filter.mp hp).2.pos _).ne')]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [Nat.cast_pow, Real.log_pow, hg_fac p, if_pos hp]
      congr 2
      have hpr := (mem_filter.mp hp).2
      have heq : (Icc 1 (Nat.log p (B ^ 8) + 1)).filter (fun j => p ^ j ∣ x) =
          Icc 1 (min (x.factorization p) (Nat.log p (B ^ 8) + 1)) := by
        ext j; simp only [mem_filter, mem_Icc, hpr.pow_dvd_iff_le_factorization hx0]; omega
      rw [heq, Nat.card_Icc]; omega
    rw [Finset.sum_congr rfl hrewrite, Finset.sum_comm]
    have hinner : ∀ p ∈ Slow,
        ∑ x ∈ Icc 1 Plow,
          (((Icc 1 (Nat.log p (B ^ 8) + 1)).filter (fun j => p ^ j ∣ x)).card : ℝ) * Real.log (p : ℝ) ≤
          (Plow : ℝ) * (Real.log (p : ℝ) / ((p : ℝ) - 1)) := by
      intro p hp
      have hpr := (mem_filter.mp hp).2
      have hlogp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpr.one_lt.le)
      set e := Nat.log p (B ^ 8) + 1
      rw [← Finset.sum_mul]
      have hnat : ∑ x ∈ Icc 1 Plow, ((Icc 1 e).filter (fun j => p ^ j ∣ x)).card =
          ∑ j ∈ Icc 1 e, ((Icc 1 Plow).filter (fun x => p ^ j ∣ x)).card := by
        simp only [Finset.card_filter]; rw [Finset.sum_comm]
      have hdiv : ∀ j ∈ Icc 1 e,
          (((Icc 1 Plow).filter (fun x => p ^ j ∣ x)).card : ℝ) ≤ (Plow : ℝ) * (1 / (p : ℝ)) ^ j := by
        intro j _
        have hpj_pos : 0 < p ^ j := pow_pos hpr.pos j
        have hsub : (Icc 1 Plow).filter (fun x => p ^ j ∣ x) ⊆
            (Icc 1 (Plow / p ^ j)).image (fun k => k * p ^ j) := by
          intro x hx; obtain ⟨hIcc, ⟨k, rfl⟩⟩ := mem_filter.mp hx
          have hk1 : 1 ≤ k := by by_contra hk0; push Not at hk0; interval_cases k; simp at hIcc
          exact mem_image.mpr ⟨k, mem_Icc.mpr ⟨hk1,
            (Nat.le_div_iff_mul_le hpj_pos).mpr (by rw [mul_comm]; exact (mem_Icc.mp hIcc).2)⟩, mul_comm _ _⟩
        have hcard : ((Icc 1 Plow).filter (fun x => p ^ j ∣ x)).card ≤ Plow / p ^ j :=
          le_trans (le_trans (Finset.card_le_card hsub) Finset.card_image_le) (by rw [Nat.card_Icc, Nat.add_sub_cancel])
        calc (((Icc 1 Plow).filter (fun x => p ^ j ∣ x)).card : ℝ)
            ≤ ((Plow / p ^ j : ℕ) : ℝ) := by exact_mod_cast hcard
          _ ≤ (Plow : ℝ) / ((p ^ j : ℕ) : ℝ) := by
              rw [le_div_iff₀ (by exact_mod_cast hpj_pos)]; exact_mod_cast Nat.div_mul_le_self Plow (p ^ j)
          _ = (Plow : ℝ) * (1 / (p : ℝ)) ^ j := by push_cast; rw [one_div_pow]; ring
      have hgeom : ∑ j ∈ Icc 1 e, (Plow : ℝ) * (1 / (p : ℝ)) ^ j ≤ (Plow : ℝ) / ((p : ℝ) - 1) := by
        rw [← Finset.mul_sum]
        have heq : Icc 1 e = (range e).image (· + 1) := by
          ext j; simp only [mem_Icc, mem_image, mem_range]
          exact ⟨fun ⟨h1, h2⟩ => ⟨j - 1, by omega, by omega⟩, by rintro ⟨k, hk, rfl⟩; omega⟩
        rw [heq, Finset.sum_image (fun _ _ _ _ h => by omega)]
        calc (Plow : ℝ) * ∑ k ∈ range e, (1 / (p : ℝ)) ^ (k + 1)
            = (Plow : ℝ) * ((1 / (p : ℝ)) * ∑ k ∈ range e, (1 / (p : ℝ)) ^ k) := by
              congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by rw [pow_succ']
          _ ≤ (Plow : ℝ) * ((1 / (p : ℝ)) * (1 - 1 / (p : ℝ))⁻¹) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (geom_sum_inv_prime_le p e hpr) (by positivity))
                (Nat.cast_nonneg _)
          _ = (Plow : ℝ) / ((p : ℝ) - 1) := by
              have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
              field_simp
      have hcast : ∑ x ∈ Icc 1 Plow, (((Icc 1 e).filter (fun j => p ^ j ∣ x)).card : ℝ) =
          ∑ j ∈ Icc 1 e, (((Icc 1 Plow).filter (fun x => p ^ j ∣ x)).card : ℝ) := by exact_mod_cast hnat
      rw [hcast]
      calc (∑ j ∈ Icc 1 e, (((Icc 1 Plow).filter (fun x => p ^ j ∣ x)).card : ℝ)) * Real.log (p : ℝ)
          ≤ ((Plow : ℝ) / ((p : ℝ) - 1)) * Real.log (p : ℝ) :=
            mul_le_mul_of_nonneg_right (le_trans (Finset.sum_le_sum hdiv) hgeom) hlogp
        _ = (Plow : ℝ) * (Real.log (p : ℝ) / ((p : ℝ) - 1)) := by ring
    have hsub : Slow ⊆ (Icc 2 B).filter Nat.Prime := fun p hp =>
      mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_filter.mp hp).2.two_le, (mem_Ioc.mp (mem_filter.mp hp).1).2⟩,
        (mem_filter.mp hp).2⟩
    calc ∑ p ∈ Slow, ∑ x ∈ Icc 1 Plow,
          (((Icc 1 (Nat.log p (B ^ 8) + 1)).filter (fun j => p ^ j ∣ x)).card : ℝ) * Real.log (p : ℝ)
        ≤ ∑ p ∈ Slow, (Plow : ℝ) * (Real.log (p : ℝ) / ((p : ℝ) - 1)) := Finset.sum_le_sum hinner
      _ = (Plow : ℝ) * ∑ p ∈ Slow, Real.log (p : ℝ) / ((p : ℝ) - 1) := (Finset.mul_sum _ _ _).symm
      _ ≤ (Plow : ℝ) * ∑ p ∈ (Icc 2 B).filter Nat.Prime, Real.log (p : ℝ) / ((p : ℝ) - 1) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ =>
            div_nonneg (Real.log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.one_lt.le))
              (sub_nonneg.mpr (by exact_mod_cast (Nat.Prime.one_lt (mem_filter.mp hp).2).le)))
            (Nat.cast_nonneg _)
      _ ≤ (Plow : ℝ) * (4 * Real.log (B : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_prime_log_div_sub_one_le B hB) (Nat.cast_nonneg _)
      _ = 4 * (Plow : ℝ) * Real.log (B : ℝ) := by ring
  set Bad := (Icc 1 Plow).filter (fun x => ¬ Nat.gcd x Plow < B ^ 8)
  have hlogB : 0 < Real.log (B : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < B))
  have hmarkov : (Bad.card : ℝ) * (8 * Real.log (B : ℝ)) ≤
      ∑ x ∈ Icc 1 Plow, Real.log ((Nat.gcd x Plow : ℕ) : ℝ) := by
    calc (Bad.card : ℝ) * (8 * Real.log (B : ℝ))
        = ∑ _x ∈ Bad, (8 * Real.log (B : ℝ)) := by simp
      _ ≤ ∑ x ∈ Bad, Real.log ((Nat.gcd x Plow : ℕ) : ℝ) := Finset.sum_le_sum fun x hx => by
          have h1 : Real.log ((B ^ 8 : ℕ) : ℝ) ≤ Real.log ((Nat.gcd x Plow : ℕ) : ℝ) :=
            Real.log_le_log (by exact_mod_cast pow_pos (by omega : 0 < B) 8)
              (by exact_mod_cast Nat.le_of_not_lt (mem_filter.mp hx).2)
          simpa [Nat.cast_pow, Real.log_pow] using h1
      _ ≤ ∑ x ∈ Icc 1 Plow, Real.log ((Nat.gcd x Plow : ℕ) : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x _ _ =>
            Real.log_nonneg (by exact_mod_cast Nat.gcd_pos_of_pos_right x hPlow_pos)
  have hbad_le : (Bad.card : ℝ) ≤ (Plow : ℝ) / 2 := by nlinarith
  have hsum_card : ((Icc 1 Plow).filter (fun x => Nat.gcd x Plow < B ^ 8)).card + Bad.card = Plow := by
    have := Finset.card_filter_add_card_filter_not (s := Icc 1 Plow) (p := fun x => Nat.gcd x Plow < B ^ 8)
    simpa only [Bad, Nat.card_Icc, Nat.add_sub_cancel] using this
  have hsum_r : (((Icc 1 Plow).filter (fun x => Nat.gcd x Plow < B ^ 8)).card : ℝ) + (Bad.card : ℝ) =
      (Plow : ℝ) := by exact_mod_cast hsum_card
  linarith

lemma bandPart_eq_gcd_of_lt {w B x : ℕ} (hx : x ≠ 0)
    (hlt : Nat.gcd x (∏ p ∈ (Ioc w B).filter Nat.Prime, p ^ (Nat.log p (B ^ 8) + 1)) < B ^ 8) :
    bandPart w B x = Nat.gcd x (∏ p ∈ (Ioc w B).filter Nat.Prime, p ^ (Nat.log p (B ^ 8) + 1)) := by
  set Slow := (Ioc w B).filter Nat.Prime
  set Plow := ∏ p ∈ Slow, p ^ (Nat.log p (B ^ 8) + 1)
  have hPlow_pos : 0 < Plow := Finset.prod_pos fun p hp => pow_pos (mem_filter.mp hp).2.pos _
  have hg0 : Nat.gcd x Plow ≠ 0 := (Nat.gcd_pos_of_pos_right x hPlow_pos).ne'
  have hb0 : bandPart w B x ≠ 0 :=
    (Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos _).ne'
  apply Nat.eq_of_factorization_eq hb0 hg0
  intro q
  have hPfac : Plow.factorization q = if q ∈ Slow then Nat.log q (B ^ 8) + 1 else 0 := by
    unfold Plow
    rw [Nat.factorization_prod (fun p hp => (pow_pos (mem_filter.mp hp).2.pos _).ne'), Finset.sum_apply']
    simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    by_cases hq : q ∈ Slow
    · rw [Finset.sum_eq_single q]
      · rw [(mem_filter.mp hq).2.factorization_self, mul_one, if_pos hq]
      · intro p hp hne; rw [(mem_filter.mp hp).2.factorization, Finsupp.single_eq_of_ne hne.symm, mul_zero]
      · intro h; exact absurd hq h
    · rw [if_neg hq]
      exact Finset.sum_eq_zero fun p hp => by
        have hne : p ≠ q := fun h => hq (h ▸ hp)
        rw [(mem_filter.mp hp).2.factorization, Finsupp.single_eq_of_ne hne.symm, mul_zero]
  rw [Nat.factorization_gcd hx hPlow_pos.ne', Finsupp.inf_apply, hPfac]
  unfold bandPart
  rw [Nat.factorization_prod (fun p hp => (pow_pos (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos _).ne'),
    Finset.sum_apply']
  simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  by_cases hq : q ∈ Slow
  · rw [if_pos hq]
    have hqpr := (mem_filter.mp hq).2; have hqIoc := mem_Ioc.mp (mem_filter.mp hq).1
    have hlt_exp : x.factorization q < Nat.log q (B ^ 8) + 1 := by
      by_contra hge; push Not at hge
      have hpow_gt : B ^ 8 < q ^ (Nat.log q (B ^ 8) + 1) := Nat.lt_pow_succ_log_self hqpr.one_lt _
      have hdg : q ^ (Nat.log q (B ^ 8) + 1) ∣ Nat.gcd x Plow :=
        Nat.dvd_gcd ((hqpr.pow_dvd_iff_le_factorization hx).mpr hge) (Finset.dvd_prod_of_mem _ hq)
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero hg0) hdg; omega
    rw [inf_eq_left.mpr (le_of_lt hlt_exp)]
    by_cases hqpf : q ∈ x.primeFactors
    · rw [Finset.sum_eq_single q]
      · rw [hqpr.factorization_self, mul_one]
      · intro p hp hne; rw [(Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).factorization,
          Finsupp.single_eq_of_ne hne.symm, mul_zero]
      · intro h; exact absurd (mem_filter.mpr ⟨hqpf, hqIoc.1, hqIoc.2⟩) h
    · have hfz : x.factorization q = 0 := Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
      rw [hfz]
      exact Finset.sum_eq_zero fun p hp => by
        have hne : p ≠ q := fun h => hqpf (h ▸ (mem_filter.mp hp).1)
        rw [(Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).factorization,
          Finsupp.single_eq_of_ne hne.symm, mul_zero]
  · rw [if_neg hq, inf_eq_right.mpr (Nat.zero_le _)]
    exact Finset.sum_eq_zero fun p hp => by
      have hne : p ≠ q := fun h => by
        subst h; obtain ⟨hpf, hw, hB'⟩ := mem_filter.mp hp
        exact hq (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hw, hB'⟩, Nat.prime_of_mem_primeFactors hpf⟩)
      rw [(Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).factorization,
        Finsupp.single_eq_of_ne hne.symm, mul_zero]

end OpenProofs.Lib.Erdos872Primes
