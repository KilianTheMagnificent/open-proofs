import FormalConjectures.Wikipedia.CollatzConjecture
import OpenProofs.Lib.CollatzTerras

/-!
# Parity-vector theorem and exact stopping-time statistics for the Collatz map

Machine-checked proofs of the classical parity-vector and stopping-time theorems of Terras (1976),
Everett (1977), and Lagarias (1985, section 2), building on `OpenProofs.Lib.CollatzTerras`:

1. **Parity-vector bijection**: sending a residue `a < 2 ^ k` to the `k`-tuple of parities of its
   first `k` accelerated iterates is a bijection `Fin (2 ^ k) → (Fin k → Fin 2)`.
2. **Exact binomial distribution**: exactly `Nat.choose k j` residues modulo `2 ^ k` have `j` odd
   terms among their first `k` accelerated iterates.
3. **Exact natural densities**: every `k`-step parity vector has density `1 / 2 ^ k`; having `j`
   odd terms in `k` steps has density `Nat.choose k j / 2 ^ k`; the coefficient stopping time and
   the actual accelerated stopping time both have exact dyadic-rational density `c_k / 2 ^ k` at
   each `k`; the ordinary `collatzStep` stopping time has dyadic-rational density `c / 2 ^ m` at
   each `m`; the set of numbers with no iterate below themselves has natural density `0`; and the
   dyadic-rational stopping-time probabilities `p(k)` sum to `1` (`HasSum p 1`), with cumulative
   sums giving the natural density of accelerated stopping time at most `k`.
4. **Finite 2-adic isometry and shift conjugacy**: `m ≡ n [MOD 2 ^ k]` holds iff `m` and `n` share
   the same first `k` parities, and the binary encoding `Q_k(n) = ∑ i < k, (T^[i] n % 2) * 2 ^ i`
   induces a bijection on `{0, ..., 2 ^ k - 1}`, commutes with reduction modulo `2 ^ k`, preserves
   congruences modulo `2 ^ j` for all `j ≤ k`, and conjugates `T` to division by `2`.
-/

namespace OpenProofs.Lib.CollatzParity

open CollatzConjecture
open OpenProofs.Lib.CollatzTerras

/- ### Bridge to `ctT` and modular invariance of parities -/

lemma cp_T_eq_ctT :
    (fun m : ℕ => if Even m then collatzStep m else collatzStep (collatzStep m)) = ctT := by
  funext m
  rcases Nat.mod_two_eq_zero_or_one m with hm | hm
  · have hev : Even m := Nat.even_iff.mpr hm
    rw [if_pos hev, collatzStep, if_pos hev, ctT_even m hm]
  · have hodd : ¬ Even m := by rw [Nat.even_iff]; omega
    have h1 : collatzStep m = 3 * m + 1 := by rw [collatzStep, if_neg hodd]
    have hev1 : Even (3 * m + 1) := by rw [Nat.even_iff]; omega
    rw [if_neg hodd, h1, collatzStep, if_pos hev1, ctT_odd m hm]

lemma cp_T_apply (m : ℕ) :
    (if Even m then collatzStep m else collatzStep (collatzStep m)) = ctT m :=
  congrFun cp_T_eq_ctT m

lemma cp_ctT_iterate_mod_two_shift (k i n j : ℕ) (hi : i < k) :
    ctT^[i] (n + 2 ^ k * j) % 2 = ctT^[i] n % 2 := by
  have hk : k = i + (k - i) := by omega
  have hdiff : 1 ≤ k - i := by omega
  have heq : 2 ^ k * j = 2 ^ i * (2 ^ (k - i) * j) := by
    conv_lhs => rw [hk, pow_add]
    ring
  rw [heq, (ctT_iterate_shift i n (2 ^ (k - i) * j)).1]
  have h2 : 2 ^ (k - i) = 2 * 2 ^ (k - i - 1) := by
    conv_lhs => rw [show k - i = (k - i - 1) + 1 by omega, pow_succ]
    ring
  rw [h2]
  have hmul : 3 ^ ctOdds i n * (2 * 2 ^ (k - i - 1) * j) =
      2 * (3 ^ ctOdds i n * (2 ^ (k - i - 1) * j)) := by ring
  rw [hmul]
  omega

lemma cp_ctT_iterate_mod_two_of_mod (k i n : ℕ) (hi : i < k) :
    ctT^[i] (n % 2 ^ k) % 2 = ctT^[i] n % 2 := by
  have h := cp_ctT_iterate_mod_two_shift k i (n % 2 ^ k) (n / 2 ^ k) hi
  rw [Nat.mod_add_div] at h
  exact h.symm

lemma cp_ctT_iterate_mod_two_of_modEq (k i m n : ℕ) (hi : i < k) (h : m ≡ n [MOD 2 ^ k]) :
    ctT^[i] m % 2 = ctT^[i] n % 2 := by
  rw [← cp_ctT_iterate_mod_two_of_mod k i m hi, ← cp_ctT_iterate_mod_two_of_mod k i n hi]
  exact congrArg (fun x => ctT^[i] x % 2) h

lemma cp_ctOdds_mod_of_le (j k n : ℕ) (hjk : j ≤ k) :
    ctOdds j (n % 2 ^ k) = ctOdds j n := by
  unfold ctOdds
  apply Finset.sum_congr rfl
  intro i hi
  exact cp_ctT_iterate_mod_two_of_mod k i n (lt_of_lt_of_le (Finset.mem_range.mp hi) hjk)

lemma cp_ctOdds_succ_right (k n : ℕ) :
    ctOdds (k + 1) n = ctOdds k n + ctT^[k] n % 2 := by
  rw [ctOdds, Finset.sum_range_succ, ctOdds]

/- ### Parity-vector bijection -/

/-- The `k`-step parity vector of a residue modulo `2 ^ k`. -/
def cpParityVec (k : ℕ) (a : Fin (2 ^ k)) : Fin k → Fin 2 :=
  fun i => ⟨ctT^[i.1] a.1 % 2, Nat.mod_lt _ Nat.zero_lt_two⟩

lemma cp_parity_inj : ∀ k a b : ℕ, a < 2 ^ k → b < 2 ^ k →
    (∀ i < k, ctT^[i] a % 2 = ctT^[i] b % 2) → a = b := by
  intro k
  induction k with
  | zero =>
    intro a b ha hb _
    simp at ha hb
    omega
  | succ k ih =>
    intro a b ha hb h
    have h0 : a % 2 = b % 2 := by simpa using h 0 (Nat.zero_lt_succ k)
    have hstep : ∀ j < k, ctT^[j] (ctT a) % 2 = ctT^[j] (ctT b) % 2 := by
      intro j hj
      have hj' := h (j + 1) (Nat.succ_lt_succ hj)
      simpa [Function.iterate_succ_apply] using hj'
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    rw [hpow] at ha hb
    rcases Nat.mod_two_eq_zero_or_one a with ha2 | ha2
    · have hb2 : b % 2 = 0 := by omega
      have hTa : ctT a = a / 2 := ctT_even a ha2
      have hTb : ctT b = b / 2 := ctT_even b hb2
      rw [hTa, hTb] at hstep
      have hdiv : a / 2 = b / 2 := ih (a / 2) (b / 2) (by omega) (by omega) hstep
      omega
    · have hb2 : b % 2 = 1 := by omega
      have hTa : ctT a = 3 * (a / 2) + 2 := by rw [ctT_odd a ha2]; omega
      have hTb : ctT b = 3 * (b / 2) + 2 := by rw [ctT_odd b hb2]; omega
      rw [hTa, hTb] at hstep
      have hmod : ∀ j < k,
          ctT^[j] ((3 * (a / 2) + 2) % 2 ^ k) % 2 =
            ctT^[j] ((3 * (b / 2) + 2) % 2 ^ k) % 2 := by
        intro j hj
        rw [cp_ctT_iterate_mod_two_of_mod k j _ hj, cp_ctT_iterate_mod_two_of_mod k j _ hj]
        exact hstep j hj
      have hq : 0 < 2 ^ k := by positivity
      have heqMod : (3 * (a / 2) + 2) % 2 ^ k = (3 * (b / 2) + 2) % 2 ^ k :=
        ih _ _ (Nat.mod_lt _ hq) (Nat.mod_lt _ hq) hmod
      have hdiv : a / 2 = b / 2 :=
        ct_affine_injOn k (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)))
          (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))) heqMod
      omega

lemma cp_parityVec_injective (k : ℕ) : Function.Injective (cpParityVec k) := by
  intro a b hab
  apply Fin.ext
  apply cp_parity_inj k a.1 b.1 a.2 b.2
  intro i hi
  have h := congrFun hab ⟨i, hi⟩
  exact congrArg Fin.val h

lemma cp_parityVec_bijective (k : ℕ) : Function.Bijective (cpParityVec k) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨cp_parityVec_injective k, ?_⟩
  simp [Fintype.card_fin]

lemma cp_parity_modEq_iff (k m n : ℕ) :
    m ≡ n [MOD 2 ^ k] ↔ ∀ i < k, ctT^[i] m % 2 = ctT^[i] n % 2 := by
  constructor
  · intro h i hi
    exact cp_ctT_iterate_mod_two_of_modEq k i m n hi h
  · intro h
    change m % 2 ^ k = n % 2 ^ k
    have hq : 0 < 2 ^ k := by positivity
    apply cp_parity_inj k (m % 2 ^ k) (n % 2 ^ k) (Nat.mod_lt _ hq) (Nat.mod_lt _ hq)
    intro i hi
    rw [cp_ctT_iterate_mod_two_of_mod k i m hi, cp_ctT_iterate_mod_two_of_mod k i n hi]
    exact h i hi

/- ### Exact binomial distribution of odd steps -/

lemma cp_odd_count_card (k : ℕ) : ∀ j : ℕ,
    ((Finset.range (2 ^ k)).filter (fun a => ctOdds k a = j)).card = Nat.choose k j := by
  induction k with
  | zero =>
    intro j
    cases j with
    | zero => simp [ctOdds]
    | succ j => simp [ctOdds]
  | succ k ih =>
    intro j
    rw [Finset.card_filter]
    have e : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    rw [e, ct_sum_range_two_mul]
    have hterm_even : ∀ b : ℕ, ctOdds (k + 1) (2 * b) = ctOdds k b := by
      intro b
      have h0 : ctT (2 * b) = b := by rw [ctT_even _ (by omega)]; omega
      rw [ctOdds_succ, h0]
      omega
    have hterm_odd : ∀ b : ℕ, ctOdds (k + 1) (2 * b + 1) = 1 + ctOdds k ((3 * b + 2) % 2 ^ k) := by
      intro b
      have h1 : ctT (2 * b + 1) = 3 * b + 2 := by rw [ctT_odd _ (by omega)]; omega
      have p1 : (2 * b + 1) % 2 = 1 := by omega
      rw [ctOdds_succ, h1, ctOdds_mod, p1]
    cases j with
    | zero =>
      have hsum : ∀ b : ℕ,
          (if ctOdds (k + 1) (2 * b) = 0 then 1 else 0) +
            (if ctOdds (k + 1) (2 * b + 1) = 0 then 1 else 0) =
            (if ctOdds k b = 0 then 1 else 0) := by
        intro b
        rw [hterm_even b, hterm_odd b]
        simp
      rw [Finset.sum_congr rfl (fun b _ => hsum b), ← Finset.card_filter, ih 0]
      simp
    | succ j =>
      have hsum : ∀ b : ℕ,
          (if ctOdds (k + 1) (2 * b) = j + 1 then 1 else 0) +
            (if ctOdds (k + 1) (2 * b + 1) = j + 1 then 1 else 0) =
            (if ctOdds k b = j + 1 then 1 else 0) +
              (if ctOdds k ((3 * b + 2) % 2 ^ k) = j then 1 else 0) := by
        intro b
        rw [hterm_even b, hterm_odd b]
        have hiff : 1 + ctOdds k ((3 * b + 2) % 2 ^ k) = j + 1 ↔
            ctOdds k ((3 * b + 2) % 2 ^ k) = j := by omega
        simp [hiff]
      rw [Finset.sum_congr rfl (fun b _ => hsum b), Finset.sum_add_distrib,
        ct_sum_affine k (fun x => if ctOdds k x = j then 1 else 0),
        ← Finset.card_filter, ← Finset.card_filter, ih (j + 1), ih j,
        Nat.choose_succ_succ, add_comm]

/- ### General natural-density tools -/

lemma cp_ncard_inter_Iio_mod (q b : ℕ) (A : Finset ℕ) :
    ({n : ℕ | n % q ∈ A} ∩ Set.Iio b).ncard =
      ((Finset.range b).filter (fun n => n % q ∈ A)).card := by
  have hset : ({n : ℕ | n % q ∈ A} ∩ Set.Iio b) =
      ↑((Finset.range b).filter (fun n => n % q ∈ A)) := by
    ext n
    simp [Finset.mem_range, and_comm]
  rw [hset, Set.ncard_coe_finset]

lemma cp_card_mod_le (q b : ℕ) (A : Finset ℕ) :
    ((Finset.range b).filter (fun n => n % q ∈ A)).card ≤ (b / q + 1) * A.card := by
  rw [← Finset.card_range (b / q + 1), ← Finset.card_product]
  apply Finset.card_le_card_of_injOn (fun n => (n / q, n % q))
  · intro n hn
    have hn' := Finset.mem_filter.mp (Finset.mem_coe.mp hn)
    rw [Finset.mem_coe, Finset.mem_product]
    exact ⟨Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Nat.div_le_div_right (Finset.mem_range.mp hn'.1).le)), hn'.2⟩
  · intro x _ y _ hxy
    simp only [Prod.mk.injEq] at hxy
    rw [← Nat.div_add_mod x q, ← Nat.div_add_mod y q, hxy.1, hxy.2]

lemma cp_card_mod_ge (q b : ℕ) (hq : 0 < q) (A : Finset ℕ) (hA : ∀ a ∈ A, a < q) :
    (b / q) * A.card ≤ ((Finset.range b).filter (fun n => n % q ∈ A)).card := by
  rw [← Finset.card_range (b / q), ← Finset.card_product]
  apply Finset.card_le_card_of_injOn (fun p : ℕ × ℕ => q * p.1 + p.2)
  · intro p hp
    rcases Finset.mem_product.mp (Finset.mem_coe.mp hp) with ⟨hp1, hp2⟩
    have ht : p.1 < b / q := Finset.mem_range.mp hp1
    have ha : p.2 < q := hA p.2 hp2
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, ?_⟩
    · have hle : q * (p.1 + 1) ≤ q * (b / q) := Nat.mul_le_mul_left q ht
      have hdiv : q * (b / q) ≤ b := Nat.mul_div_le b q
      calc q * p.1 + p.2 < q * p.1 + q := Nat.add_lt_add_left ha _
        _ = q * (p.1 + 1) := by ring
        _ ≤ q * (b / q) := hle
        _ ≤ b := hdiv
    · rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt ha]
      exact hp2
  · intro x hx y hy hxy
    rcases Finset.mem_product.mp (Finset.mem_coe.mp hx) with ⟨_, hx2⟩
    rcases Finset.mem_product.mp (Finset.mem_coe.mp hy) with ⟨_, hy2⟩
    have hxa : x.2 < q := hA x.2 hx2
    have hya : y.2 < q := hA y.2 hy2
    dsimp only at hxy
    have hmod : x.2 = y.2 := by
      have hm := congrArg (· % q) hxy
      rwa [Nat.mul_add_mod_self_left, Nat.mul_add_mod_self_left,
        Nat.mod_eq_of_lt hxa, Nat.mod_eq_of_lt hya] at hm
    have hmul : q * x.1 = q * y.1 := by omega
    have hdiv : x.1 = y.1 := Nat.eq_of_mul_eq_mul_left hq hmul
    exact Prod.ext hdiv hmod

/-- Any set defined by membership modulo `q > 0` has exact natural density `A.card / q`. -/
lemma cp_hasDensity_mod (q : ℕ) (hq : 0 < q) (A : Finset ℕ) (hA : ∀ a ∈ A, a < q) :
    {n : ℕ | n % q ∈ A}.HasDensity ((A.card : ℝ) / q) := by
  rw [Set.HasDensity, Metric.tendsto_atTop]
  intro ε hε
  refine ⟨⌈(A.card : ℝ) / ε⌉₊ + 1, fun b hb => ?_⟩
  have hbpos : 0 < b := by omega
  have hbR : (0 : ℝ) < b := by exact_mod_cast hbpos
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hA0 : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
  have hlowN := cp_card_mod_ge q b hq A hA
  have hupN := cp_card_mod_le q b A
  have hlowR : ((b / q : ℕ) : ℝ) * A.card ≤
      (({n : ℕ | n % q ∈ A} ∩ Set.Iio b).ncard : ℝ) := by
    rw [cp_ncard_inter_Iio_mod]
    exact_mod_cast hlowN
  have hupR : (({n : ℕ | n % q ∈ A} ∩ Set.Iio b).ncard : ℝ) ≤
      (((b / q : ℕ) : ℝ) + 1) * A.card := by
    rw [cp_ncard_inter_Iio_mod]
    exact_mod_cast hupN
  have hdiv_le : ((b / q : ℕ) : ℝ) ≤ (b : ℝ) / q := by
    rw [le_div_iff₀ hqR]
    exact_mod_cast (show (b / q) * q ≤ b by rw [mul_comm]; exact Nat.mul_div_le b q)
  have hdiv_ge : (b : ℝ) / q - 1 ≤ ((b / q : ℕ) : ℝ) := by
    have hlt : b < q * (b / q) + q := by
      have h1 := Nat.div_add_mod b q
      have h2 := Nat.mod_lt b hq
      omega
    have hltR : (b : ℝ) < (q : ℝ) * ((b / q : ℕ) : ℝ) + q := by exact_mod_cast hlt
    rw [sub_le_iff_le_add, div_le_iff₀ hqR]
    nlinarith
  have hpd_low : (A.card : ℝ) / q - (A.card : ℝ) / b ≤
      {n : ℕ | n % q ∈ A}.partialDensity Set.univ b := by
    simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter, Nat.ncard_Iio]
    rw [le_div_iff₀ hbR]
    have h1 : ((b : ℝ) / q - 1) * A.card ≤ ((b / q : ℕ) : ℝ) * A.card :=
      mul_le_mul_of_nonneg_right hdiv_ge hA0
    have e1 : ((A.card : ℝ) / q - (A.card : ℝ) / b) * b = ((b : ℝ) / q - 1) * A.card := by
      field_simp [hbR.ne', hqR.ne']
    rw [e1]
    exact le_trans h1 hlowR
  have hpd_up : {n : ℕ | n % q ∈ A}.partialDensity Set.univ b ≤
      (A.card : ℝ) / q + (A.card : ℝ) / b := by
    simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter, Nat.ncard_Iio]
    rw [div_le_iff₀ hbR]
    have h1 : (((b / q : ℕ) : ℝ) + 1) * A.card ≤ ((b : ℝ) / q + 1) * A.card :=
      mul_le_mul_of_nonneg_right (by linarith) hA0
    have e1 : ((A.card : ℝ) / q + (A.card : ℝ) / b) * b = ((b : ℝ) / q + 1) * A.card := by
      field_simp [hbR.ne', hqR.ne']
    rw [e1]
    exact le_trans hupR h1
  have hAb : (A.card : ℝ) / b < ε := by
    have h1 : (A.card : ℝ) / ε < b := by
      calc (A.card : ℝ) / ε ≤ ⌈(A.card : ℝ) / ε⌉₊ := Nat.le_ceil _
        _ < b := by exact_mod_cast (by omega : ⌈(A.card : ℝ) / ε⌉₊ < b)
    rw [div_lt_iff₀ hε] at h1
    rwa [div_lt_iff₀ hbR, mul_comm]
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Two sets that agree from some point onward have the same natural density. -/
lemma cp_hasDensity_congr_eventually {S T : Set ℕ} {α : ℝ} (B : ℕ)
    (heq : ∀ n, B ≤ n → (n ∈ S ↔ n ∈ T)) (hS : S.HasDensity α) : T.HasDensity α := by
  rw [Set.HasDensity, Metric.tendsto_atTop] at hS ⊢
  intro ε hε
  obtain ⟨N0, hN0⟩ := hS (ε / 2) (by linarith)
  refine ⟨max N0 (⌈2 * (B : ℝ) / ε⌉₊ + 1), fun b hb => ?_⟩
  have hb0 : N0 ≤ b := le_trans (le_max_left _ _) hb
  have hb1 : ⌈2 * (B : ℝ) / ε⌉₊ + 1 ≤ b := le_trans (le_max_right _ _) hb
  have hbpos : 0 < b := by omega
  have hbR : (0 : ℝ) < b := by exact_mod_cast hbpos
  have hsubST : S ∩ Set.Iio b ⊆ (T ∩ Set.Iio b) ∪ Set.Iio B := by
    intro n hn
    by_cases hB : B ≤ n
    · left; exact ⟨(heq n hB).mp hn.1, hn.2⟩
    · right; exact Nat.lt_of_not_le hB
  have hsubTS : T ∩ Set.Iio b ⊆ (S ∩ Set.Iio b) ∪ Set.Iio B := by
    intro n hn
    by_cases hB : B ≤ n
    · left; exact ⟨(heq n hB).mpr hn.1, hn.2⟩
    · right; exact Nat.lt_of_not_le hB
  have hcardST : (S ∩ Set.Iio b).ncard ≤ (T ∩ Set.Iio b).ncard + B := by
    calc (S ∩ Set.Iio b).ncard
        ≤ ((T ∩ Set.Iio b) ∪ Set.Iio B).ncard :=
          Set.ncard_le_ncard hsubST (((Set.finite_Iio b).inter_of_right T).union (Set.finite_Iio B))
      _ ≤ (T ∩ Set.Iio b).ncard + (Set.Iio B).ncard := Set.ncard_union_le _ _
      _ = (T ∩ Set.Iio b).ncard + B := by rw [Nat.ncard_Iio]
  have hcardTS : (T ∩ Set.Iio b).ncard ≤ (S ∩ Set.Iio b).ncard + B := by
    calc (T ∩ Set.Iio b).ncard
        ≤ ((S ∩ Set.Iio b) ∪ Set.Iio B).ncard :=
          Set.ncard_le_ncard hsubTS (((Set.finite_Iio b).inter_of_right S).union (Set.finite_Iio B))
      _ ≤ (S ∩ Set.Iio b).ncard + (Set.Iio B).ncard := Set.ncard_union_le _ _
      _ = (S ∩ Set.Iio b).ncard + B := by rw [Nat.ncard_Iio]
  have hST_R : ((S ∩ Set.Iio b).ncard : ℝ) ≤ ((T ∩ Set.Iio b).ncard : ℝ) + B := by
    exact_mod_cast hcardST
  have hTS_R : ((T ∩ Set.Iio b).ncard : ℝ) ≤ ((S ∩ Set.Iio b).ncard : ℝ) + B := by
    exact_mod_cast hcardTS
  have hdiff1 : T.partialDensity Set.univ b - S.partialDensity Set.univ b ≤ (B : ℝ) / b := by
    simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter, Nat.ncard_Iio]
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) hbR.le
  have hdiff2 : S.partialDensity Set.univ b - T.partialDensity Set.univ b ≤ (B : ℝ) / b := by
    simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter, Nat.ncard_Iio]
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) hbR.le
  have hBb : (B : ℝ) / b < ε / 2 := by
    have h1 : 2 * (B : ℝ) / ε < b := by
      calc 2 * (B : ℝ) / ε ≤ ⌈2 * (B : ℝ) / ε⌉₊ := Nat.le_ceil _
        _ < b := by exact_mod_cast (by omega : ⌈2 * (B : ℝ) / ε⌉₊ < b)
    rw [div_lt_iff₀ hε] at h1
    rw [div_lt_iff₀ hbR]
    linarith
  have hSclose := hN0 b hb0
  rw [Real.dist_eq, abs_lt] at hSclose ⊢
  constructor <;> linarith

/-- The complement of a set of natural density `α` has natural density `1 - α`. -/
lemma cp_hasDensity_compl {S : Set ℕ} {α : ℝ} (hS : S.HasDensity α) :
    Sᶜ.HasDensity (1 - α) := by
  rw [Set.HasDensity, Metric.tendsto_atTop] at hS ⊢
  intro ε hε
  obtain ⟨N0, hN0⟩ := hS ε hε
  refine ⟨max N0 1, fun b hb => ?_⟩
  have hb0 : N0 ≤ b := le_trans (le_max_left _ _) hb
  have hbpos : 0 < b := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ _) hb)
  have hbR : (0 : ℝ) < b := by exact_mod_cast hbpos
  have hU : (S ∩ Set.Iio b) ∪ (Sᶜ ∩ Set.Iio b) = Set.Iio b := by
    rw [← Set.union_inter_distrib_right, Set.union_compl_self, Set.univ_inter]
  have hD : Disjoint (S ∩ Set.Iio b) (Sᶜ ∩ Set.Iio b) :=
    disjoint_compl_right.mono Set.inter_subset_left Set.inter_subset_left
  have hsplit := Set.ncard_union_eq hD ((Set.finite_Iio b).inter_of_right S)
    ((Set.finite_Iio b).inter_of_right Sᶜ)
  rw [hU, Nat.ncard_Iio] at hsplit
  have hsplitR : ((Sᶜ ∩ Set.Iio b).ncard : ℝ) = b - ((S ∩ Set.Iio b).ncard : ℝ) := by
    have : (b : ℝ) = ((S ∩ Set.Iio b).ncard : ℝ) + ((Sᶜ ∩ Set.Iio b).ncard : ℝ) := by
      exact_mod_cast hsplit
    linarith
  have hpd : Sᶜ.partialDensity Set.univ b = 1 - S.partialDensity Set.univ b := by
    simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter, Nat.ncard_Iio]
    rw [hsplitR, sub_div, div_self hbR.ne']
  rw [hpd]
  have hSclose := hN0 b hb0
  rw [Real.dist_eq, abs_lt] at hSclose ⊢
  constructor <;> linarith

/-- The disjoint union of sets with densities `α` and `β` has density `α + β`. -/
lemma cp_hasDensity_union_disjoint {S T : Set ℕ} {α β : ℝ} (hD : Disjoint S T)
    (hS : S.HasDensity α) (hT : T.HasDensity β) : (S ∪ T).HasDensity (α + β) := by
  have hpd : ∀ b : ℕ, (S ∪ T).partialDensity Set.univ b =
      S.partialDensity Set.univ b + T.partialDensity Set.univ b := by
    intro b
    simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter, Nat.ncard_Iio]
    rw [Set.union_inter_distrib_right]
    have hDb : Disjoint (S ∩ Set.Iio b) (T ∩ Set.Iio b) :=
      hD.mono Set.inter_subset_left Set.inter_subset_left
    rw [Set.ncard_union_eq hDb ((Set.finite_Iio b).inter_of_right S)
      ((Set.finite_Iio b).inter_of_right T), Nat.cast_add, add_div]
  change Filter.Tendsto (fun b => (S ∪ T).partialDensity Set.univ b) Filter.atTop (nhds (α + β))
  simp_rw [hpd]
  exact hS.add hT

/- ### Stopping-time comparison and exact densities -/

/-- If `2 ^ j ≤ 3 ^ ctOdds j n` and `n ≥ 8 ^ j`, then `n ≤ ctT^[j] n`. -/
lemma cp_no_drop (j n : ℕ) (hge : 2 ^ j ≤ 3 ^ ctOdds j n) (hn : 8 ^ j ≤ n) :
    n ≤ ctT^[j] n := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  · have hne : 2 ^ j ≠ 3 ^ ctOdds j n := by
      intro heq
      have h2 : 2 ∣ 3 ^ ctOdds j n := by
        rw [← heq]
        exact dvd_pow_self 2 (by omega)
      have h3 : 2 ∣ 3 := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2
      omega
    have hgt : 2 ^ j + 1 ≤ 3 ^ ctOdds j n := by omega
    have hq : 0 < 2 ^ j := by positivity
    set a := n % 2 ^ j with ha
    set q := n / 2 ^ j with hqdef
    have hdecomp : a + 2 ^ j * q = n := Nat.mod_add_div n (2 ^ j)
    have halt : a < 2 ^ j := Nat.mod_lt _ hq
    have h8 : (8 : ℕ) ^ j = 4 ^ j * 2 ^ j := by rw [← Nat.mul_pow]
    have hq4 : 4 ^ j ≤ q := by
      rw [hqdef, Nat.le_div_iff_mul_le hq, ← h8]
      exact hn
    have h24 : 2 ^ j ≤ 4 ^ j := Nat.pow_le_pow_left (by norm_num) j
    have haq : a < q := lt_of_lt_of_le halt (le_trans h24 hq4)
    obtain ⟨hit, hodd⟩ := ctT_iterate_shift j a q
    rw [hdecomp] at hit hodd
    rw [hit, ← hodd]
    calc n = a + 2 ^ j * q := hdecomp.symm
      _ ≤ q + 2 ^ j * q := by omega
      _ = (2 ^ j + 1) * q := by ring
      _ ≤ 3 ^ ctOdds j n * q := Nat.mul_le_mul_right q hgt
      _ ≤ ctT^[j] a + 3 ^ ctOdds j n * q := Nat.le_add_left _ _

/-- For `n ≥ 8 ^ j`, the accelerated drop `ctT^[j] n < n` is equivalent to `3 ^ ctOdds j n < 2 ^ j`. -/
lemma cp_drop_iff (j n : ℕ) (hn : 8 ^ j ≤ n) :
    ctT^[j] n < n ↔ 3 ^ ctOdds j n < 2 ^ j := by
  constructor
  · intro hlt
    by_contra hle
    exact absurd hlt (not_lt.mpr (cp_no_drop j n (Nat.le_of_not_lt hle) hn))
  · intro hgood
    exact ct_drop j n hgood hn

/-- Every ordinary `collatzStep` iterate is either an accelerated iterate `ctT^[j] n` or the
immediate `3 * x + 1` step after an odd accelerated iterate. -/
lemma cp_collatz_decomp (r n : ℕ) :
    ∃ j ≤ r,
      (r = j + ctOdds j n) ∨
        (r = j + ctOdds j n + 1 ∧ ctT^[j] n % 2 = 1) := by
  induction r with
  | zero =>
    exact ⟨0, le_rfl, Or.inl (by simp [ctOdds])⟩
  | succ r ih =>
    obtain ⟨j, hjr, hcase⟩ := ih
    rcases hcase with h1 | ⟨h2, hodd⟩
    · rcases Nat.mod_two_eq_zero_or_one (ctT^[j] n) with hev | hodd
      · refine ⟨j + 1, by omega, Or.inl ?_⟩
        rw [cp_ctOdds_succ_right, hev]
        omega
      · exact ⟨j, by omega, Or.inr ⟨by omega, hodd⟩⟩
    · refine ⟨j + 1, by omega, Or.inl ?_⟩
      rw [cp_ctOdds_succ_right, hodd]
      omega

lemma cp_stepIndex_strictMono (n : ℕ) :
    StrictMono (fun j => j + ctOdds j n) := by
  refine strictMono_nat_of_lt_succ fun j => ?_
  rw [cp_ctOdds_succ_right]
  omega

/-- For `n ≥ 8 ^ m`, having exact ordinary `collatzStep` stopping time `m` depends only on the
parity vectors up to length `m`. -/
lemma cp_ordinary_stopping_iff (m n : ℕ) (hn : 8 ^ m ≤ n) :
    (collatzStep^[m] n < n ∧ ∀ r < m, n ≤ collatzStep^[r] n) ↔
      ∃ k ≤ m, k + ctOdds k n = m ∧
        3 ^ ctOdds k n < 2 ^ k ∧ ∀ j < k, 2 ^ j ≤ 3 ^ ctOdds j n := by
  have hpow_mono : ∀ j ≤ m, 8 ^ j ≤ n := fun j hj =>
    le_trans (Nat.pow_le_pow_right (by norm_num) hj) hn
  constructor
  · rintro ⟨hlt, hmin⟩
    obtain ⟨k, hkm, hcase⟩ := cp_collatz_decomp m n
    rcases hcase with hm | ⟨hm, hodd⟩
    · have hk_lt : ctT^[k] n < n := by
        rw [← collatz_iterate_ctT k n, ← hm]
        exact hlt
      have hk_good : 3 ^ ctOdds k n < 2 ^ k :=
        (cp_drop_iff k n (hpow_mono k hkm)).mp hk_lt
      refine ⟨k, hkm, hm.symm, hk_good, ?_⟩
      intro j hjk
      have hr_lt : j + ctOdds j n < m := by
        rw [hm]
        exact cp_stepIndex_strictMono n hjk
      have hge : n ≤ ctT^[j] n := by
        rw [← collatz_iterate_ctT j n]
        exact hmin _ hr_lt
      exact Nat.le_of_not_lt (fun hbad => absurd ((cp_drop_iff j n (hpow_mono j (by omega))).mpr hbad) (not_lt.mpr hge))
    · exfalso
      have hr_lt : k + ctOdds k n < m := by omega
      have hge : n ≤ ctT^[k] n := by
        rw [← collatz_iterate_ctT k n]
        exact hmin _ hr_lt
      have hstep : collatzStep^[m] n = 3 * ctT^[k] n + 1 := by
        rw [hm, Function.iterate_succ_apply', collatz_iterate_ctT k n, collatzStep,
          if_neg (by rw [Nat.even_iff]; omega)]
      omega
  · rintro ⟨k, hkm, hm, hgood, hmin⟩
    constructor
    · rw [← hm, collatz_iterate_ctT k n]
      exact (cp_drop_iff k n (hpow_mono k hkm)).mpr hgood
    · intro r hr
      obtain ⟨j, _, hcase⟩ := cp_collatz_decomp r n
      rcases hcase with hr1 | ⟨hr2, hodd⟩
      · have hjk : j < k := by
          by_contra hge
          have hle : m ≤ r := by
            rw [← hm, hr1]
            exact (cp_stepIndex_strictMono n).monotone (Nat.le_of_not_lt hge)
          omega
        rw [hr1, collatz_iterate_ctT j n]
        exact cp_no_drop j n (hmin j hjk) (hpow_mono j (by omega))
      · have hjk : j < k := by
          by_contra hge
          have hle : m ≤ j + ctOdds j n := by
            rw [← hm]
            exact (cp_stepIndex_strictMono n).monotone (Nat.le_of_not_lt hge)
          omega
        have hge : n ≤ ctT^[j] n := cp_no_drop j n (hmin j hjk) (hpow_mono j (by omega))
        have hstep : collatzStep^[r] n = 3 * ctT^[j] n + 1 := by
          rw [hr2, Function.iterate_succ_apply', collatz_iterate_ctT j n, collatzStep,
            if_neg (by rw [Nat.even_iff]; omega)]
        omega

/- ### Binary parity encoding: 2-adic isometry and shift conjugacy -/

/-- Binary encoding of the first `k` parities of `n`:
`cpQ k n = ∑ i ∈ Finset.range k, (ctT^[i] n % 2) * 2 ^ i`. -/
def cpQ (k n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range k, (ctT^[i] n % 2) * 2 ^ i

lemma cpQ_lt (k n : ℕ) : cpQ k n < 2 ^ k := by
  induction k with
  | zero => simp [cpQ]
  | succ k ih =>
    rw [cpQ, Finset.sum_range_succ, ← cpQ]
    have hbit : ctT^[k] n % 2 ≤ 1 := by omega
    have hmul : (ctT^[k] n % 2) * 2 ^ k ≤ 1 * 2 ^ k := Nat.mul_le_mul_right _ hbit
    have hpow : 2 ^ (k + 1) = 2 ^ k + 1 * 2 ^ k := by ring
    omega

lemma cpQ_add (k m n : ℕ) :
    cpQ (k + m) n = cpQ k n + 2 ^ k * cpQ m (ctT^[k] n) := by
  unfold cpQ
  rw [Finset.sum_range_add, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [add_comm k j, Function.iterate_add_apply, pow_add]
  ring

lemma cpQ_mod_of_le (j k n : ℕ) (hjk : j ≤ k) :
    cpQ k n % 2 ^ j = cpQ j n := by
  have hk : k = j + (k - j) := by omega
  conv_lhs => rw [hk, cpQ_add]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (cpQ_lt j n)]

lemma cpQ_div (k m n : ℕ) :
    cpQ (k + m) n / 2 ^ k = cpQ m (ctT^[k] n) := by
  rw [cpQ_add, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (cpQ_lt k n), zero_add]

lemma cpQ_shift (k n : ℕ) :
    cpQ k (ctT n) = cpQ (k + 1) n / 2 := by
  have h := cpQ_div 1 k n
  rw [pow_one, Function.iterate_one, add_comm 1 k] at h
  exact h.symm

lemma cpQ_eq_iff (k m n : ℕ) :
    cpQ k m = cpQ k n ↔ ∀ i < k, ctT^[i] m % 2 = ctT^[i] n % 2 := by
  constructor
  · induction k with
    | zero => intro _ i hi; omega
    | succ k ih =>
      intro heq
      have hlo : cpQ k m = cpQ k n := by
        have hm := congrArg (· % 2 ^ k) heq
        rwa [cpQ_mod_of_le k (k + 1) m (Nat.le_succ k),
          cpQ_mod_of_le k (k + 1) n (Nat.le_succ k)] at hm
      have hhi : ctT^[k] m % 2 = ctT^[k] n % 2 := by
        have hd := congrArg (· / 2 ^ k) heq
        have h1 : cpQ (k + 1) m / 2 ^ k = ctT^[k] m % 2 := by
          simpa [cpQ] using cpQ_div k 1 m
        have h2 : cpQ (k + 1) n / 2 ^ k = ctT^[k] n % 2 := by
          simpa [cpQ] using cpQ_div k 1 n
        rwa [h1, h2] at hd
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hilt | rfl
      · exact ih hlo i hilt
      · exact hhi
  · intro h
    unfold cpQ
    apply Finset.sum_congr rfl
    intro i hi
    rw [h i (Finset.mem_range.mp hi)]

lemma cpQ_compat (k l n : ℕ) (hkl : k ≤ l) :
    cpQ l n % 2 ^ k = cpQ k (n % 2 ^ k) := by
  rw [cpQ_mod_of_le k l n hkl, cpQ_eq_iff]
  intro i hi
  exact (cp_ctT_iterate_mod_two_of_mod k i n hi).symm

lemma cpQ_isometry (j k m n : ℕ) (hjk : j ≤ k) :
    cpQ k m ≡ cpQ k n [MOD 2 ^ j] ↔ m ≡ n [MOD 2 ^ j] := by
  change cpQ k m % 2 ^ j = cpQ k n % 2 ^ j ↔ m ≡ n [MOD 2 ^ j]
  rw [cpQ_mod_of_le j k m hjk, cpQ_mod_of_le j k n hjk, cpQ_eq_iff, ← cp_parity_modEq_iff]

lemma cpQ_bijective (k r : ℕ) (hr : r < 2 ^ k) :
    ∃! a, a < 2 ^ k ∧ cpQ k a = r := by
  let f : Fin (2 ^ k) → Fin (2 ^ k) := fun a => ⟨cpQ k a.1, cpQ_lt k a.1⟩
  have hinj : Function.Injective f := by
    intro a b hab
    have hval : cpQ k a.1 = cpQ k b.1 := congrArg Fin.val hab
    have hmod : a.1 ≡ b.1 [MOD 2 ^ k] := (cpQ_isometry k k a.1 b.1 le_rfl).mp (by rw [hval])
    exact Fin.ext (Nat.ModEq.eq_of_lt_of_lt hmod a.2 b.2)
  have hbij : Function.Bijective f := Finite.injective_iff_bijective.mp hinj
  obtain ⟨a, ha⟩ := hbij.2 ⟨r, hr⟩
  refine ⟨a.1, ⟨a.2, congrArg Fin.val ha⟩, ?_⟩
  rintro b ⟨hb, hbr⟩
  have hfb : f ⟨b, hb⟩ = f a := by
    rw [ha]
    exact Fin.ext hbr
  exact congrArg Fin.val (hinj hfb)

/- ### Main theorems matching `OpenProofs.Statements.CollatzParity` -/

theorem cp_parity_vector_bijective (k : ℕ) :
    let T : ℕ → ℕ := fun m =>
      if Even m then CollatzConjecture.collatzStep m
      else CollatzConjecture.collatzStep (CollatzConjecture.collatzStep m)
    Function.Bijective
      (fun (a : Fin (2 ^ k)) (i : Fin k) =>
        (⟨T^[i.1] a.1 % 2, Nat.mod_lt _ Nat.zero_lt_two⟩ : Fin 2)) := by
  dsimp only
  rw [cp_T_eq_ctT]
  exact cp_parityVec_bijective k

theorem cp_odd_count_card_eq_choose (k j : ℕ) :
    let T : ℕ → ℕ := fun m =>
      if Even m then CollatzConjecture.collatzStep m
      else CollatzConjecture.collatzStep (CollatzConjecture.collatzStep m)
    ((Finset.range (2 ^ k)).filter
      (fun a => (∑ i ∈ Finset.range k, T^[i] a % 2) = j)).card = Nat.choose k j := by
  dsimp only
  rw [cp_T_eq_ctT]
  exact cp_odd_count_card k j

theorem cp_parity_vector_density (k : ℕ) (v : Fin k → Fin 2) :
    let T : ℕ → ℕ := fun m =>
      if Even m then CollatzConjecture.collatzStep m
      else CollatzConjecture.collatzStep (CollatzConjecture.collatzStep m)
    {n : ℕ | ∀ i : Fin k, T^[i.1] n % 2 = (v i).1}.HasDensity (1 / 2 ^ k) := by
  dsimp only
  rw [cp_T_eq_ctT]
  obtain ⟨a, ha⟩ := (cp_parityVec_bijective k).2 v
  have hset : {n : ℕ | ∀ i : Fin k, ctT^[i.1] n % 2 = (v i).1} =
      {n : ℕ | n % 2 ^ k ∈ ({a.1} : Finset ℕ)} := by
    ext n
    simp only [Set.mem_ofPred_eq, Finset.mem_singleton]
    have hmod : n % 2 ^ k = a.1 ↔ n ≡ a.1 [MOD 2 ^ k] := by
      change n % 2 ^ k = a.1 ↔ n % 2 ^ k = a.1 % 2 ^ k
      rw [Nat.mod_eq_of_lt a.2]
    rw [hmod, cp_parity_modEq_iff]
    constructor
    · intro h i hi
      have hv := congrArg Fin.val (congrFun ha ⟨i, hi⟩)
      simp only [cpParityVec] at hv
      rw [hv]
      exact h ⟨i, hi⟩
    · intro h i
      have hv := congrArg Fin.val (congrFun ha i)
      simp only [cpParityVec] at hv
      rw [← hv]
      exact h i.1 i.2
  rw [hset]
  have hd := cp_hasDensity_mod (2 ^ k) (by positivity) {a.1} (by simp [a.2])
  simpa using hd

theorem cp_odd_count_density (k j : ℕ) :
    let T : ℕ → ℕ := fun m =>
      if Even m then CollatzConjecture.collatzStep m
      else CollatzConjecture.collatzStep (CollatzConjecture.collatzStep m)
    {n : ℕ | (∑ i ∈ Finset.range k, T^[i] n % 2) = j}.HasDensity
      ((Nat.choose k j : ℝ) / 2 ^ k) := by
  dsimp only
  rw [cp_T_eq_ctT]
  set A := (Finset.range (2 ^ k)).filter (fun a => ctOdds k a = j) with hAdef
  have hset : {n : ℕ | (∑ i ∈ Finset.range k, ctT^[i] n % 2) = j} =
      {n : ℕ | n % 2 ^ k ∈ A} := by
    ext n
    simp only [Set.mem_ofPred_eq, hAdef, Finset.mem_filter, Finset.mem_range]
    change ctOdds k n = j ↔ n % 2 ^ k < 2 ^ k ∧ ctOdds k (n % 2 ^ k) = j
    rw [ctOdds_mod]
    exact ⟨fun h => ⟨Nat.mod_lt _ (by positivity), h⟩, fun h => h.2⟩
  rw [hset]
  have hd := cp_hasDensity_mod (2 ^ k) (by positivity) A
    (fun a ha => Finset.mem_range.mp (Finset.mem_filter.mp ha).1)
  have hcard : A.card = Nat.choose k j := cp_odd_count_card k j
  rw [hcard] at hd
  simpa using hd

theorem cp_coeff_stopping_time_density (k : ℕ) :
    let T : ℕ → ℕ := fun m =>
      if Even m then CollatzConjecture.collatzStep m
      else CollatzConjecture.collatzStep (CollatzConjecture.collatzStep m)
    let odds : ℕ → ℕ → ℕ := fun t n => ∑ i ∈ Finset.range t, T^[i] n % 2
    {n : ℕ | 3 ^ odds k n < 2 ^ k ∧ ∀ j < k, 2 ^ j ≤ 3 ^ odds j n}.HasDensity
      ((((Finset.range (2 ^ k)).filter
        (fun a => 3 ^ odds k a < 2 ^ k ∧ ∀ j < k, 2 ^ j ≤ 3 ^ odds j a)).card : ℝ) / 2 ^ k) := by
  dsimp only
  rw [cp_T_eq_ctT]
  set A := (Finset.range (2 ^ k)).filter
    (fun a => 3 ^ ctOdds k a < 2 ^ k ∧ ∀ j < k, 2 ^ j ≤ 3 ^ ctOdds j a) with hAdef
  have hset : {n : ℕ | 3 ^ ctOdds k n < 2 ^ k ∧ ∀ j < k, 2 ^ j ≤ 3 ^ ctOdds j n} =
      {n : ℕ | n % 2 ^ k ∈ A} := by
    ext n
    simp only [Set.mem_ofPred_eq, hAdef, Finset.mem_filter, Finset.mem_range]
    have hlt : n % 2 ^ k < 2 ^ k := Nat.mod_lt _ (by positivity)
    have hiff : (3 ^ ctOdds k (n % 2 ^ k) < 2 ^ k ∧
        ∀ j < k, 2 ^ j ≤ 3 ^ ctOdds j (n % 2 ^ k)) ↔
        (3 ^ ctOdds k n < 2 ^ k ∧ ∀ j < k, 2 ^ j ≤ 3 ^ ctOdds j n) := by
      rw [ctOdds_mod]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨h1, fun j hj => ?_⟩
        rw [← cp_ctOdds_mod_of_le j k n hj.le]
        exact h2 j hj
      · rintro ⟨h1, h2⟩
        refine ⟨h1, fun j hj => ?_⟩
        rw [cp_ctOdds_mod_of_le j k n hj.le]
        exact h2 j hj
    exact ⟨fun h => ⟨hlt, hiff.mpr h⟩, fun h => hiff.mp h.2⟩
  change {n : ℕ | 3 ^ ctOdds k n < 2 ^ k ∧ ∀ j < k, 2 ^ j ≤ 3 ^ ctOdds j n}.HasDensity
    ((A.card : ℝ) / 2 ^ k)
  rw [hset]
  have hd := cp_hasDensity_mod (2 ^ k) (by positivity) A
    (fun a ha => Finset.mem_range.mp (Finset.mem_filter.mp ha).1)
  simpa using hd

theorem cp_accel_stopping_time_density (k : ℕ) :
    let T : ℕ → ℕ := fun m =>
      if Even m then CollatzConjecture.collatzStep m
      else CollatzConjecture.collatzStep (CollatzConjecture.collatzStep m)
    let odds : ℕ → ℕ → ℕ := fun t n => ∑ i ∈ Finset.range t, T^[i] n % 2
    {n : ℕ | T^[k] n < n ∧ ∀ j < k, n ≤ T^[j] n}.HasDensity
      ((((Finset.range (2 ^ k)).filter
        (fun a => 3 ^ odds k a < 2 ^ k ∧ ∀ j < k, 2 ^ j ≤ 3 ^ odds j a)).card : ℝ) / 2 ^ k) := by
  have hcoeff := cp_coeff_stopping_time_density k
  dsimp only at hcoeff ⊢
  rw [cp_T_eq_ctT] at hcoeff ⊢
  apply cp_hasDensity_congr_eventually (8 ^ k) _ hcoeff
  intro n hn
  simp only [Set.mem_ofPred_eq]
  change (3 ^ ctOdds k n < 2 ^ k ∧ ∀ j < k, 2 ^ j ≤ 3 ^ ctOdds j n) ↔
    (ctT^[k] n < n ∧ ∀ j < k, n ≤ ctT^[j] n)
  have hpow : ∀ j ≤ k, 8 ^ j ≤ n := fun j hj =>
    le_trans (Nat.pow_le_pow_right (by norm_num) hj) hn
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(cp_drop_iff k n hn).mpr h1, fun j hj => ?_⟩
    exact cp_no_drop j n (h2 j hj) (hpow j hj.le)
  · rintro ⟨h1, h2⟩
    refine ⟨(cp_drop_iff k n hn).mp h1, fun j hj => ?_⟩
    by_contra hlt
    exact absurd ((cp_drop_iff j n (hpow j hj.le)).mpr (Nat.lt_of_not_le hlt))
      (not_lt.mpr (h2 j hj))

theorem cp_stopping_time_density (m : ℕ) :
    ∃ c : ℕ, c ≤ 2 ^ m ∧
      {n : ℕ | CollatzConjecture.collatzStep^[m] n < n ∧
        ∀ r < m, n ≤ CollatzConjecture.collatzStep^[r] n}.HasDensity ((c : ℝ) / 2 ^ m) := by
  set A := (Finset.range (2 ^ m)).filter (fun a =>
    ∃ k ≤ m, k + ctOdds k a = m ∧
      3 ^ ctOdds k a < 2 ^ k ∧ ∀ j < k, 2 ^ j ≤ 3 ^ ctOdds j a) with hAdef
  refine ⟨A.card, ?_, ?_⟩
  · calc A.card ≤ (Finset.range (2 ^ m)).card := Finset.card_filter_le _ _
      _ = 2 ^ m := Finset.card_range _
  · have hmod_dens := cp_hasDensity_mod (2 ^ m) (by positivity) A
      (fun a ha => Finset.mem_range.mp (Finset.mem_filter.mp ha).1)
    have hmod_dens' : {n : ℕ | n % 2 ^ m ∈ A}.HasDensity ((A.card : ℝ) / 2 ^ m) := by
      simpa using hmod_dens
    apply cp_hasDensity_congr_eventually (8 ^ m) _ hmod_dens'
    intro n hn
    simp only [Set.mem_ofPred_eq, hAdef, Finset.mem_filter, Finset.mem_range]
    rw [cp_ordinary_stopping_iff m n hn]
    have hlt : n % 2 ^ m < 2 ^ m := Nat.mod_lt _ (by positivity)
    have hiff : (∃ k ≤ m, k + ctOdds k (n % 2 ^ m) = m ∧
        3 ^ ctOdds k (n % 2 ^ m) < 2 ^ k ∧ ∀ j < k, 2 ^ j ≤ 3 ^ ctOdds j (n % 2 ^ m)) ↔
        (∃ k ≤ m, k + ctOdds k n = m ∧
          3 ^ ctOdds k n < 2 ^ k ∧ ∀ j < k, 2 ^ j ≤ 3 ^ ctOdds j n) := by
      constructor
      · rintro ⟨k, hkm, h1, h2, h3⟩
        refine ⟨k, hkm, ?_, ?_, ?_⟩
        · rwa [cp_ctOdds_mod_of_le k m n hkm] at h1
        · rwa [cp_ctOdds_mod_of_le k m n hkm] at h2
        · intro j hj
          have h3' := h3 j hj
          rwa [cp_ctOdds_mod_of_le j m n (le_trans hj.le hkm)] at h3'
      · rintro ⟨k, hkm, h1, h2, h3⟩
        refine ⟨k, hkm, ?_, ?_, ?_⟩
        · rwa [cp_ctOdds_mod_of_le k m n hkm]
        · rwa [cp_ctOdds_mod_of_le k m n hkm]
        · intro j hj
          rw [cp_ctOdds_mod_of_le j m n (le_trans hj.le hkm)]
          exact h3 j hj
    exact ⟨fun h => hiff.mp h.2, fun h => ⟨hlt, hiff.mpr h⟩⟩

theorem cp_infinite_stopping_time_density_zero :
    {n : ℕ | ∀ m, n ≤ CollatzConjecture.collatzStep^[m] n}.HasDensity 0 := by
  have hset : {n : ℕ | ∀ m, n ≤ collatzStep^[m] n} =
      {n : ℕ | ∃ m, collatzStep^[m] n < n}ᶜ := by
    ext n
    simp [not_lt]
  rw [hset]
  simpa using cp_hasDensity_compl ct_terras

theorem cp_stopping_time_distribution_hasSum_one :
    let T : ℕ → ℕ := fun m =>
      if Even m then CollatzConjecture.collatzStep m
      else CollatzConjecture.collatzStep (CollatzConjecture.collatzStep m)
    let odds : ℕ → ℕ → ℕ := fun t n => ∑ i ∈ Finset.range t, T^[i] n % 2
    let p : ℕ → ℝ := fun k =>
      (((Finset.range (2 ^ k)).filter
        (fun a => 3 ^ odds k a < 2 ^ k ∧ ∀ j < k, 2 ^ j ≤ 3 ^ odds j a)).card : ℝ) / 2 ^ k
    HasSum p 1 ∧
      ∀ k : ℕ, {n : ℕ | ∃ j ≤ k, T^[j] n < n}.HasDensity (∑ i ∈ Finset.range (k + 1), p i) := by
  dsimp only
  rw [cp_T_eq_ctT]
  let S : ℕ → Set ℕ := fun i =>
    {n : ℕ | 3 ^ ctOdds i n < 2 ^ i ∧ ∀ j < i, 2 ^ j ≤ 3 ^ ctOdds j n}
  let p : ℕ → ℝ := fun i =>
    (((Finset.range (2 ^ i)).filter
      (fun a => 3 ^ ctOdds i a < 2 ^ i ∧ ∀ j < i, 2 ^ j ≤ 3 ^ ctOdds j a)).card : ℝ) / 2 ^ i
  let U : ℕ → Set ℕ := fun k => {n : ℕ | ∃ j ≤ k, 3 ^ ctOdds j n < 2 ^ j}
  have hS_dens : ∀ i, (S i).HasDensity (p i) := by
    intro i
    have h := cp_coeff_stopping_time_density i
    dsimp only at h
    rw [cp_T_eq_ctT] at h
    exact h
  have hU_dens : ∀ k, (U k).HasDensity (∑ i ∈ Finset.range (k + 1), p i) := by
    intro k
    induction k with
    | zero =>
      have hU0 : U 0 = S 0 := by
        ext n
        simp [U, S]
      rw [hU0, Finset.sum_range_one]
      exact hS_dens 0
    | succ k ih =>
      have hDisj : Disjoint (U k) (S (k + 1)) := by
        rw [Set.disjoint_left]
        rintro n ⟨j, hjk, hjlt⟩ ⟨_, hge⟩
        exact absurd hjlt (not_lt.mpr (hge j (Nat.lt_succ_of_le hjk)))
      have hEq : U (k + 1) = U k ∪ S (k + 1) := by
        ext n
        constructor
        · rintro ⟨j, hjk1, hjlt⟩
          by_cases hU : n ∈ U k
          · exact Or.inl hU
          · right
            have hall : ∀ r ≤ k, 2 ^ r ≤ 3 ^ ctOdds r n := by
              intro r hr
              by_contra hlt
              exact hU ⟨r, hr, Nat.lt_of_not_le hlt⟩
            have hjk : j = k + 1 := by
              by_contra hne
              have hle : j ≤ k := by omega
              exact absurd hjlt (not_lt.mpr (hall j hle))
            subst hjk
            exact ⟨hjlt, fun r hr => hall r (Nat.lt_succ_iff.mp hr)⟩
        · rintro (⟨j, hjk, hjlt⟩ | ⟨hlt, _⟩)
          · exact ⟨j, Nat.le_succ_of_le hjk, hjlt⟩
          · exact ⟨k + 1, le_rfl, hlt⟩
      rw [hEq, Finset.sum_range_succ]
      exact cp_hasDensity_union_disjoint hDisj ih (hS_dens (k + 1))
  have hV_dens : ∀ k, {n : ℕ | ∃ j ≤ k, ctT^[j] n < n}.HasDensity
      (∑ i ∈ Finset.range (k + 1), p i) := by
    intro k
    apply cp_hasDensity_congr_eventually (8 ^ k) _ (hU_dens k)
    intro n hn
    simp only [Set.mem_ofPred_eq, U]
    constructor <;> rintro ⟨j, hjk, hj⟩ <;> refine ⟨j, hjk, ?_⟩
    · exact (cp_drop_iff j n (le_trans (Nat.pow_le_pow_right (by norm_num) hjk) hn)).mpr hj
    · exact (cp_drop_iff j n (le_trans (Nat.pow_le_pow_right (by norm_num) hjk) hn)).mp hj
  have hp_nonneg : ∀ i, 0 ≤ p i := fun i => div_nonneg (Nat.cast_nonneg _) (by positivity)
  have hsum_le_one : ∀ k, ∑ i ∈ Finset.range (k + 1), p i ≤ 1 := fun k =>
    Set.HasDensity.mono (Set.subset_univ _) (hU_dens k) Set.HasDensity.univ_nat_hasDensity_one
  have hsum_mono : Monotone (fun k => ∑ i ∈ Finset.range k, p i) :=
    fun a b hab => Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab)
      (fun i _ _ => hp_nonneg i)
  have hlow : ∀ t : ℕ, 0 < t →
      1 - ((6561 : ℝ) / 8192) ^ t / 2 ≤ ∑ i ∈ Finset.range (8 * t + 1), p i := by
    intro t ht
    let G : Finset ℕ := (Finset.range (2 ^ (8 * t))) \ ctBad t
    have hG_sub : ∀ a ∈ G, a < 2 ^ (8 * t) := fun a ha =>
      Finset.mem_range.mp (Finset.mem_sdiff.mp ha).1
    have hW_sub : {n : ℕ | n % 2 ^ (8 * t) ∈ G} ⊆ U (8 * t) := by
      intro n hn
      simp only [Set.mem_ofPred_eq, G, Finset.mem_sdiff, ctBad, Finset.mem_filter,
        Finset.mem_range] at hn
      have hlt : n % 2 ^ (8 * t) < 2 ^ (8 * t) := hn.1
      have hnotbad : ¬ (5 * t + 1 ≤ ctOdds (8 * t) (n % 2 ^ (8 * t))) := fun h => hn.2 ⟨hlt, h⟩
      rw [ctOdds_mod] at hnotbad
      exact ⟨8 * t, le_rfl, ct_pow_good t ht _ (by omega)⟩
    have hW_dens : {n : ℕ | n % 2 ^ (8 * t) ∈ G}.HasDensity ((G.card : ℝ) / 2 ^ (8 * t)) := by
      simpa using cp_hasDensity_mod (2 ^ (8 * t)) (by positivity) G hG_sub
    have hG_card : G.card = 2 ^ (8 * t) - (ctBad t).card := by
      have hsub : ctBad t ⊆ Finset.range (2 ^ (8 * t)) := Finset.filter_subset _ _
      rw [Finset.card_sdiff_of_subset hsub, Finset.card_range]
    have hbad_le : (ctBad t).card ≤ 2 ^ (8 * t) := ctBad_card_le t
    have hG_ratio : (G.card : ℝ) / 2 ^ (8 * t) = 1 - ((ctBad t).card : ℝ) / 2 ^ (8 * t) := by
      rw [hG_card, Nat.cast_sub hbad_le, sub_div]
      push_cast
      rw [div_self (by positivity)]
    have hmono := Set.HasDensity.mono hW_sub hW_dens (hU_dens (8 * t))
    rw [hG_ratio] at hmono
    linarith [ctBad_ratio t]
  have hhasSum : HasSum p 1 := by
    rw [hasSum_iff_tendsto_nat_of_nonneg hp_nonneg, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨t0, ht0⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (6561 : ℝ) / 8192 < 1)
    have hρ : ((6561 : ℝ) / 8192) ^ (t0 + 1) < ε :=
      lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ t0)) ht0
    refine ⟨8 * (t0 + 1) + 1, fun k hk => ?_⟩
    have h1 : 1 - ((6561 : ℝ) / 8192) ^ (t0 + 1) / 2 ≤ ∑ i ∈ Finset.range k, p i :=
      le_trans (hlow (t0 + 1) (Nat.succ_pos t0)) (hsum_mono hk)
    have h2 : ∑ i ∈ Finset.range k, p i ≤ 1 := by
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      exact hsum_le_one k'
    have hρpos : 0 < ((6561 : ℝ) / 8192) ^ (t0 + 1) := by positivity
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  exact ⟨hhasSum, hV_dens⟩

theorem cp_parity_vector_modEq_iff (k m n : ℕ) :
    let T : ℕ → ℕ := fun x =>
      if Even x then CollatzConjecture.collatzStep x
      else CollatzConjecture.collatzStep (CollatzConjecture.collatzStep x)
    m ≡ n [MOD 2 ^ k] ↔ ∀ i < k, T^[i] m % 2 = T^[i] n % 2 := by
  dsimp only
  rw [cp_T_eq_ctT]
  exact cp_parity_modEq_iff k m n

theorem cp_parity_encoding_isometry (k : ℕ) :
    let T : ℕ → ℕ := fun x =>
      if Even x then CollatzConjecture.collatzStep x
      else CollatzConjecture.collatzStep (CollatzConjecture.collatzStep x)
    let Q : ℕ → ℕ → ℕ := fun t n => ∑ i ∈ Finset.range t, (T^[i] n % 2) * 2 ^ i
    (∀ n, Q k n < 2 ^ k) ∧
    (∀ r < 2 ^ k, ∃! a, a < 2 ^ k ∧ Q k a = r) ∧
    (∀ n l, k ≤ l → Q l n % 2 ^ k = Q k (n % 2 ^ k)) ∧
    (∀ j ≤ k, ∀ m n, Q k m ≡ Q k n [MOD 2 ^ j] ↔ m ≡ n [MOD 2 ^ j]) ∧
    (∀ n, Q k (T n) = Q (k + 1) n / 2) := by
  dsimp only
  rw [cp_T_eq_ctT]
  exact ⟨fun n => cpQ_lt k n,
    fun r hr => cpQ_bijective k r hr,
    fun n l hkl => cpQ_compat k l n hkl,
    fun j hj m n => cpQ_isometry j k m n hj,
    fun n => by rw [cp_T_apply n]; exact cpQ_shift k n⟩

end OpenProofs.Lib.CollatzParity
