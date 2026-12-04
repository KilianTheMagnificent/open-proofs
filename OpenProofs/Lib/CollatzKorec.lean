import FormalConjectures.Wikipedia.CollatzConjecture
import OpenProofs.Lib.CollatzTerras

/-!
# Korec's theorem for the Collatz map

For every real `θ > log 3 / log 4`, almost every natural number `n` has a Collatz iterate below
`n ^ θ` (Korec 1994).  The proof reuses the parity-vector machinery of `CollatzTerras`:

* the weighted count `∑ a < 2 ^ k, x ^ ctOdds k a = (1 + x) ^ k` for real `x`, which with
  `x = exp (4 ε)` gives the Hoeffding-type bound: at most `2 ^ k * exp (-2 ε ^ 2 k)` residues
  modulo `2 ^ k` have at least `(1 / 2 + ε) k` odd terms;
* the bound `2 ^ k * ctT^[k] n ≤ 3 ^ ctOdds k n * (n + 2 ^ k)`, so that for `n < 2 ^ (k + 2)` the
  `k`-th accelerated iterate is below `5 * 3 ^ ctOdds k n`.
-/

namespace OpenProofs.Lib.CollatzKorec

open CollatzConjecture
open OpenProofs.Lib.CollatzTerras

lemma ck_sum_range_two_mul (f : ℕ → ℝ) (q : ℕ) :
    ∑ a ∈ Finset.range (2 * q), f a = ∑ b ∈ Finset.range q, (f (2 * b) + f (2 * b + 1)) := by
  induction q with
  | zero => simp
  | succ q ih =>
    have e : 2 * (q + 1) = 2 * q + 1 + 1 := by ring
    rw [e, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ring

lemma ck_sum_affine (k : ℕ) (g : ℕ → ℝ) :
    ∑ b ∈ Finset.range (2 ^ k), g ((3 * b + 2) % 2 ^ k) = ∑ b ∈ Finset.range (2 ^ k), g b := by
  have himg : (Finset.range (2 ^ k)).image (fun b : ℕ => (3 * b + 2) % 2 ^ k) =
      Finset.range (2 ^ k) := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨b, _, rfl⟩
      exact Finset.mem_range.mpr (Nat.mod_lt _ (by positivity))
    · rw [Finset.card_image_of_injOn (ct_affine_injOn k)]
  conv_rhs => rw [← himg]
  rw [Finset.sum_image (ct_affine_injOn k)]

/-- The real weighted count of parity vectors. -/
lemma ck_weighted_sum (x : ℝ) (k : ℕ) :
    ∑ a ∈ Finset.range (2 ^ k), x ^ ctOdds k a = (1 + x) ^ k := by
  induction k with
  | zero => simp [ctOdds]
  | succ k ih =>
    have e : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    rw [e, ck_sum_range_two_mul]
    have hterm : ∀ b : ℕ, x ^ ctOdds (k + 1) (2 * b) + x ^ ctOdds (k + 1) (2 * b + 1) =
        x ^ ctOdds k b + x * x ^ ctOdds k ((3 * b + 2) % 2 ^ k) := by
      intro b
      have h0 : ctT (2 * b) = b := by rw [ctT_even _ (by omega)]; omega
      have h1 : ctT (2 * b + 1) = 3 * b + 2 := by rw [ctT_odd _ (by omega)]; omega
      rw [ctOdds_succ, ctOdds_succ, h0, h1, ctOdds_mod]
      have p0 : 2 * b % 2 = 0 := by omega
      have p1 : (2 * b + 1) % 2 = 1 := by omega
      rw [p0, p1, zero_add, pow_add, pow_one]
    rw [Finset.sum_congr rfl (fun b _ => hterm b), Finset.sum_add_distrib, ← Finset.mul_sum,
      ck_sum_affine k (fun y => x ^ ctOdds k y), ih]
    ring

/-- Exponential-moment tail bound for the number of odd terms. -/
lemma ck_tail (x : ℝ) (hx : 1 ≤ x) (k m : ℕ) :
    (((Finset.range (2 ^ k)).filter (fun a => m ≤ ctOdds k a)).card : ℝ) * x ^ m ≤
      (1 + x) ^ k := by
  have hx0 : 0 ≤ x := by linarith
  calc (((Finset.range (2 ^ k)).filter (fun a => m ≤ ctOdds k a)).card : ℝ) * x ^ m
      = ∑ _a ∈ (Finset.range (2 ^ k)).filter (fun a => m ≤ ctOdds k a), x ^ m := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ a ∈ (Finset.range (2 ^ k)).filter (fun a => m ≤ ctOdds k a), x ^ ctOdds k a := by
        apply Finset.sum_le_sum
        intro a ha
        exact pow_le_pow_right₀ hx (Finset.mem_filter.mp ha).2
    _ ≤ ∑ a ∈ Finset.range (2 ^ k), x ^ ctOdds k a :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => pow_nonneg hx0 _)
    _ = (1 + x) ^ k := ck_weighted_sum x k

lemma ck_one_add_exp (ε : ℝ) :
    1 + Real.exp (4 * ε) ≤ 2 * Real.exp (2 * ε + 2 * ε ^ 2) := by
  have h1 := Real.cosh_le_exp_half_sq (2 * ε)
  rw [Real.cosh_eq] at h1
  have e2 : (2 * ε) ^ 2 / 2 = 2 * ε ^ 2 := by ring
  rw [e2] at h1
  have h2 : 1 + Real.exp (4 * ε) =
      Real.exp (2 * ε) * (Real.exp (2 * ε) + Real.exp (-(2 * ε))) := by
    rw [mul_add, ← Real.exp_add, ← Real.exp_add]
    have a1 : 2 * ε + 2 * ε = 4 * ε := by ring
    have a2 : 2 * ε + -(2 * ε) = 0 := by ring
    rw [a1, a2, Real.exp_zero]
    ring
  rw [h2, Real.exp_add]
  have h3 : Real.exp (2 * ε) + Real.exp (-(2 * ε)) ≤ 2 * Real.exp (2 * ε ^ 2) := by linarith
  have hpos : 0 < Real.exp (2 * ε) := Real.exp_pos _
  nlinarith [mul_le_mul_of_nonneg_left h3 hpos.le]

/-- Hoeffding-type bound: few residues have at least `(1 / 2 + ε) k` odd terms. -/
lemma ck_tail_exp (ε : ℝ) (hε : 0 < ε) (k m : ℕ) (hm : (1 / 2 + ε) * k ≤ m) :
    (((Finset.range (2 ^ k)).filter (fun a => m ≤ ctOdds k a)).card : ℝ) ≤
      2 ^ k * Real.exp (-(2 * ε ^ 2) * k) := by
  set C : ℝ := (((Finset.range (2 ^ k)).filter (fun a => m ≤ ctOdds k a)).card : ℝ) with hC
  have h := ck_tail (Real.exp (4 * ε)) (Real.one_le_exp (by positivity)) k m
  rw [← hC] at h
  have hpow : (1 + Real.exp (4 * ε)) ^ k ≤ (2 * Real.exp (2 * ε + 2 * ε ^ 2)) ^ k :=
    pow_le_pow_left₀ (by positivity) (ck_one_add_exp ε) k
  have e1 : Real.exp (4 * ε) ^ m = Real.exp (4 * ε * m) := by
    rw [← Real.exp_nat_mul]; ring_nf
  have e2 : (2 * Real.exp (2 * ε + 2 * ε ^ 2)) ^ k =
      2 ^ k * Real.exp ((2 * ε + 2 * ε ^ 2) * k) := by
    rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
  rw [e1] at h
  have h' : C * Real.exp (4 * ε * m) ≤ 2 ^ k * Real.exp ((2 * ε + 2 * ε ^ 2) * k) := by
    rw [← e2]; exact le_trans h hpow
  calc C = C * Real.exp (4 * ε * m) * Real.exp (-(4 * ε * m)) := by
        rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    _ ≤ 2 ^ k * Real.exp ((2 * ε + 2 * ε ^ 2) * k) * Real.exp (-(4 * ε * m)) :=
        mul_le_mul_of_nonneg_right h' (Real.exp_pos _).le
    _ = 2 ^ k * Real.exp ((2 * ε + 2 * ε ^ 2) * k + -(4 * ε * m)) := by
        rw [mul_assoc, ← Real.exp_add]
    _ ≤ 2 ^ k * Real.exp (-(2 * ε ^ 2) * k) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Real.exp_le_exp.mpr
        have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        nlinarith [mul_le_mul_of_nonneg_left hm hε.le]

/-- The accelerated iterate is controlled by the number of odd terms. -/
lemma ck_iterate_bound (k : ℕ) : ∀ n : ℕ,
    2 ^ k * ctT^[k] n ≤ 3 ^ ctOdds k n * (n + 2 ^ k) := by
  induction k with
  | zero => intro n; simp [ctOdds]
  | succ k ih =>
    intro n
    rw [Function.iterate_succ_apply, ctOdds_succ]
    have h := ih (ctT n)
    rcases Nat.mod_two_eq_zero_or_one n with hpar | hpar
    · rw [hpar, zero_add]
      have h2 : 2 * ctT n = n := by rw [ctT_even n hpar]; omega
      calc 2 ^ (k + 1) * ctT^[k] (ctT n) = 2 * (2 ^ k * ctT^[k] (ctT n)) := by ring
        _ ≤ 2 * (3 ^ ctOdds k (ctT n) * (ctT n + 2 ^ k)) := Nat.mul_le_mul_left _ h
        _ = 3 ^ ctOdds k (ctT n) * (2 * ctT n + 2 ^ (k + 1)) := by ring
        _ = 3 ^ ctOdds k (ctT n) * (n + 2 ^ (k + 1)) := by rw [h2]
    · rw [hpar]
      have h2 : 2 * ctT n = 3 * n + 1 := by rw [ctT_odd n hpar]; omega
      have h3 : 3 * n + 1 + 2 ^ (k + 1) ≤ 3 * (n + 2 ^ (k + 1)) := by
        have hq : 0 < 2 ^ (k + 1) := by positivity
        generalize 2 ^ (k + 1) = q at hq ⊢
        omega
      calc 2 ^ (k + 1) * ctT^[k] (ctT n) = 2 * (2 ^ k * ctT^[k] (ctT n)) := by ring
        _ ≤ 2 * (3 ^ ctOdds k (ctT n) * (ctT n + 2 ^ k)) := Nat.mul_le_mul_left _ h
        _ = 3 ^ ctOdds k (ctT n) * (2 * ctT n + 2 ^ (k + 1)) := by ring
        _ = 3 ^ ctOdds k (ctT n) * (3 * n + 1 + 2 ^ (k + 1)) := by rw [h2]
        _ ≤ 3 ^ ctOdds k (ctT n) * (3 * (n + 2 ^ (k + 1))) := Nat.mul_le_mul_left _ h3
        _ = 3 ^ (1 + ctOdds k (ctT n)) * (n + 2 ^ (k + 1)) := by ring

lemma ck_iterate_lt (k n : ℕ) (hn : n < 2 ^ (k + 2)) :
    ctT^[k] n < 5 * 3 ^ ctOdds k n := by
  have h := ck_iterate_bound k n
  have hq : 0 < 2 ^ k := by positivity
  have hn' : n + 2 ^ k < 5 * 2 ^ k := by
    have e : 2 ^ (k + 2) = 4 * 2 ^ k := by ring
    rw [e] at hn
    generalize 2 ^ k = q at hn hq ⊢
    omega
  have h1 : 3 ^ ctOdds k n * (n + 2 ^ k) < 3 ^ ctOdds k n * (5 * 2 ^ k) :=
    Nat.mul_lt_mul_of_pos_left hn' (by positivity)
  have h2 : 2 ^ k * ctT^[k] n < 2 ^ k * (5 * 3 ^ ctOdds k n) := by
    calc 2 ^ k * ctT^[k] n ≤ 3 ^ ctOdds k n * (n + 2 ^ k) := h
      _ < 3 ^ ctOdds k n * (5 * 2 ^ k) := h1
      _ = 2 ^ k * (5 * 3 ^ ctOdds k n) := by ring
  exact Nat.lt_of_mul_lt_mul_left h2

/- ### The size comparison -/

lemma ck_real_ineq (θ ε : ℝ) (hθ : 0 < θ)
    (hγ : (1 / 2 + ε) * Real.log 3 < θ * Real.log 2) (c : ℕ) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∀ o n : ℕ, (o : ℝ) ≤ (1 / 2 + ε) * k → 2 ^ k ≤ n * 2 ^ c →
      (5 : ℝ) * 3 ^ o ≤ (n : ℝ) ^ θ := by
  have hγpos : 0 < θ * Real.log 2 - (1 / 2 + ε) * Real.log 3 := by linarith
  refine ⟨⌈(Real.log 5 + θ * c * Real.log 2) / (θ * Real.log 2 - (1 / 2 + ε) * Real.log 3)⌉₊,
    fun k hk o n ho hn => ?_⟩
  have hkR : (Real.log 5 + θ * c * Real.log 2) / (θ * Real.log 2 - (1 / 2 + ε) * Real.log 3) ≤
      k := le_trans (Nat.le_ceil _) (by exact_mod_cast hk)
  have hkγ : Real.log 5 + θ * c * Real.log 2 ≤
      k * (θ * Real.log 2 - (1 / 2 + ε) * Real.log 3) := by
    rwa [div_le_iff₀ hγpos] at hkR
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hnR : (2 : ℝ) ^ k / 2 ^ c ≤ n := by
    rw [div_le_iff₀ (by positivity)]
    exact_mod_cast hn
  have hpos : (0 : ℝ) < 2 ^ k / 2 ^ c := by positivity
  have h1 : ((2 : ℝ) ^ k / 2 ^ c) ^ θ ≤ (n : ℝ) ^ θ :=
    Real.rpow_le_rpow hpos.le hnR hθ.le
  have h2 : ((2 : ℝ) ^ k / 2 ^ c) ^ θ = Real.exp ((k * Real.log 2 - c * Real.log 2) * θ) := by
    rw [Real.rpow_def_of_pos hpos, Real.log_div (by positivity) (by positivity), Real.log_pow,
      Real.log_pow]
  have h3 : (5 : ℝ) * 3 ^ o = Real.exp (Real.log 5 + o * Real.log 3) := by
    rw [Real.exp_add, Real.exp_log (by norm_num), Real.exp_nat_mul, Real.exp_log (by norm_num)]
  rw [h3]
  refine le_trans ?_ h1
  rw [h2]
  apply Real.exp_le_exp.mpr
  have ho' : (o : ℝ) * Real.log 3 ≤ (1 / 2 + ε) * k * Real.log 3 :=
    mul_le_mul_of_nonneg_right ho hlog3.le
  nlinarith

/- ### Counting the exceptions -/

lemma ck_class_card (q b : ℕ) (B : Finset ℕ) :
    ((Finset.range b).filter (fun n => n % q ∈ B)).card ≤ (b / q + 1) * B.card := by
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

lemma ck_density_of_exceptions (S : Set ℕ) (b : ℕ) (hb : 0 < b) (F : Finset ℕ)
    (hF : Sᶜ ∩ Set.Iio b ⊆ ↑F) : 1 - (F.card : ℝ) / b ≤ S.partialDensity Set.univ b := by
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hU : (S ∩ Set.Iio b) ∪ (Sᶜ ∩ Set.Iio b) = Set.Iio b := by
    rw [← Set.union_inter_distrib_right, Set.union_compl_self, Set.univ_inter]
  have hD : Disjoint (S ∩ Set.Iio b) (Sᶜ ∩ Set.Iio b) :=
    disjoint_compl_right.mono Set.inter_subset_left Set.inter_subset_left
  have hsplit := Set.ncard_union_eq hD ((Set.finite_Iio b).inter_of_right S)
    ((Set.finite_Iio b).inter_of_right Sᶜ)
  rw [hU, Nat.ncard_Iio] at hsplit
  have hE : (Sᶜ ∩ Set.Iio b).ncard ≤ F.card := by
    calc (Sᶜ ∩ Set.Iio b).ncard ≤ (↑F : Set ℕ).ncard :=
          Set.ncard_le_ncard hF (Finset.finite_toSet _)
      _ = F.card := Set.ncard_coe_finset _
  have hsplitR : ((S ∩ Set.Iio b).ncard : ℝ) = b - ((Sᶜ ∩ Set.Iio b).ncard : ℝ) := by
    have : (b : ℝ) = ((S ∩ Set.Iio b).ncard : ℝ) + ((Sᶜ ∩ Set.Iio b).ncard : ℝ) := by
      exact_mod_cast hsplit
    linarith
  have hER : ((Sᶜ ∩ Set.Iio b).ncard : ℝ) ≤ F.card := by exact_mod_cast hE
  simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter, Nat.ncard_Iio]
  rw [hsplitR, le_div_iff₀ hbR, sub_mul, one_mul, div_mul_cancel₀ _ hbR.ne']
  linarith

lemma ck_exceptions_subset (θ ε : ℝ) (hε : 0 < ε) (c k N : ℕ)
    (hgood : ∀ o n : ℕ, (o : ℝ) ≤ (1 / 2 + ε) * k → 2 ^ k ≤ n * 2 ^ c →
      (5 : ℝ) * 3 ^ o ≤ (n : ℝ) ^ θ)
    (hN : N ≤ 2 ^ (k + 2)) :
    {n : ℕ | ∃ m, ((collatzStep^[m] n : ℕ) : ℝ) < (n : ℝ) ^ θ}ᶜ ∩ Set.Iio N ⊆
      ↑(Finset.range (2 ^ k / 2 ^ c + 1) ∪
        (Finset.range N).filter (fun n => n % 2 ^ k ∈
          (Finset.range (2 ^ k)).filter
            (fun a => ⌊(1 / 2 + ε) * k⌋₊ + 1 ≤ ctOdds k a))) := by
  intro n hn
  obtain ⟨hnot, hnN⟩ := hn
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at hnot
  rw [Finset.mem_coe, Finset.mem_union]
  by_cases hsmall : n < 2 ^ k / 2 ^ c + 1
  · left; exact Finset.mem_range.mpr hsmall
  · right
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_range.mpr hnN, ?_⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by positivity)), ?_⟩
    rw [ctOdds_mod]
    by_contra hlt
    apply hnot
    have ho : ctOdds k n ≤ ⌊(1 / 2 + ε) * k⌋₊ := by omega
    have hoR : (ctOdds k n : ℝ) ≤ (1 / 2 + ε) * k :=
      le_trans (by exact_mod_cast ho) (Nat.floor_le (by positivity))
    have hn2 : 2 ^ k ≤ n * 2 ^ c := by
      have h1 : 2 ^ k / 2 ^ c < n := by omega
      exact ((Nat.div_lt_iff_lt_mul (by positivity)).mp h1).le
    have hlt5 := ck_iterate_lt k n (lt_of_lt_of_le hnN hN)
    refine ⟨k + ctOdds k n, ?_⟩
    rw [collatz_iterate_ctT]
    calc ((ctT^[k] n : ℕ) : ℝ) < ((5 * 3 ^ ctOdds k n : ℕ) : ℝ) := by exact_mod_cast hlt5
      _ = 5 * 3 ^ ctOdds k n := by push_cast; ring
      _ ≤ (n : ℝ) ^ θ := hgood _ _ hoR hn2

/-- Size of the exceptional set below `N`, for `2 ^ (k + 1) ≤ N < 2 ^ (k + 2)`. -/
lemma ck_exceptions_card (ε : ℝ) (hε : 0 < ε) (c k N : ℕ) (hN : N < 2 ^ (k + 2)) :
    (((Finset.range (2 ^ k / 2 ^ c + 1) ∪
        (Finset.range N).filter (fun n => n % 2 ^ k ∈
          (Finset.range (2 ^ k)).filter
            (fun a => ⌊(1 / 2 + ε) * k⌋₊ + 1 ≤ ctOdds k a))).card : ℕ) : ℝ) ≤
      (2 : ℝ) ^ k / 2 ^ c + 1 + 4 * (2 ^ k * Real.exp (-(2 * ε ^ 2) * k)) := by
  set Bad := (Finset.range (2 ^ k)).filter
    (fun a => ⌊(1 / 2 + ε) * k⌋₊ + 1 ≤ ctOdds k a) with hBad
  have hq : 0 < 2 ^ k := by positivity
  have h4 : N / 2 ^ k + 1 ≤ 4 := by
    have e : 2 ^ (k + 2) = 4 * 2 ^ k := by ring
    rw [e] at hN
    have : N / 2 ^ k < 4 := (Nat.div_lt_iff_lt_mul hq).mpr hN
    omega
  have hnat : (Finset.range (2 ^ k / 2 ^ c + 1) ∪
      (Finset.range N).filter (fun n => n % 2 ^ k ∈ Bad)).card ≤
      2 ^ k / 2 ^ c + 1 + 4 * Bad.card := by
    calc (Finset.range (2 ^ k / 2 ^ c + 1) ∪
          (Finset.range N).filter (fun n => n % 2 ^ k ∈ Bad)).card
        ≤ (Finset.range (2 ^ k / 2 ^ c + 1)).card +
          ((Finset.range N).filter (fun n => n % 2 ^ k ∈ Bad)).card := Finset.card_union_le _ _
      _ ≤ 2 ^ k / 2 ^ c + 1 + (N / 2 ^ k + 1) * Bad.card := by
          rw [Finset.card_range]
          exact Nat.add_le_add_left (ck_class_card _ _ _) _
      _ ≤ 2 ^ k / 2 ^ c + 1 + 4 * Bad.card :=
          Nat.add_le_add_left (Nat.mul_le_mul_right _ h4) _
  have hm : (1 / 2 + ε) * k ≤ ((⌊(1 / 2 + ε) * k⌋₊ + 1 : ℕ) : ℝ) := by
    push_cast
    exact (Nat.lt_floor_add_one _).le
  have hbad : (Bad.card : ℝ) ≤ 2 ^ k * Real.exp (-(2 * ε ^ 2) * k) :=
    ck_tail_exp ε hε k _ hm
  have hdiv : ((2 ^ k / 2 ^ c : ℕ) : ℝ) ≤ (2 : ℝ) ^ k / 2 ^ c := by
    have h := Nat.cast_div_le (α := ℝ) (m := 2 ^ k) (n := 2 ^ c)
    push_cast at h
    exact h
  have hnatR : (((Finset.range (2 ^ k / 2 ^ c + 1) ∪
      (Finset.range N).filter (fun n => n % 2 ^ k ∈ Bad)).card : ℕ) : ℝ) ≤
      ((2 ^ k / 2 ^ c : ℕ) : ℝ) + 1 + 4 * (Bad.card : ℝ) := by
    exact_mod_cast hnat
  linarith

/-- **Korec's theorem**: for `θ > log 3 / log 4`, the numbers `n` with a Collatz iterate below
`n ^ θ` have density one. -/
theorem ck_korec (θ : ℝ) (hθ : Real.log 3 / Real.log 4 < θ) :
    {n : ℕ | ∃ m, ((collatzStep^[m] n : ℕ) : ℝ) < (n : ℝ) ^ θ}.HasDensity 1 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have hθpos : 0 < θ := lt_trans (div_pos hlog3 (by rw [hlog4]; positivity)) hθ
  have hθ2 : Real.log 3 / 2 < θ * Real.log 2 := by
    rw [hlog4, div_lt_iff₀ (by positivity)] at hθ
    linarith
  obtain ⟨ε, hε, hγ⟩ : ∃ ε : ℝ, 0 < ε ∧ (1 / 2 + ε) * Real.log 3 < θ * Real.log 2 := by
    refine ⟨(θ * Real.log 2 - Real.log 3 / 2) / (2 * Real.log 3),
      div_pos (by linarith) (by positivity), ?_⟩
    have e : (θ * Real.log 2 - Real.log 3 / 2) / (2 * Real.log 3) * Real.log 3 =
        (θ * Real.log 2 - Real.log 3 / 2) / 2 := by
      field_simp
    rw [add_mul, e]
    linarith
  rw [Set.HasDensity, Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨c, hc⟩ := exists_pow_lt_of_lt_one (show 0 < δ / 3 by positivity)
    (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨K, hK⟩ := ck_real_ineq θ ε hθpos hγ c
  have hρ1 : Real.exp (-(2 * ε ^ 2)) < 1 := by
    have hneg : -(2 * ε ^ 2) < 0 := by
      have := sq_pos_of_pos hε
      linarith
    have h := Real.exp_lt_exp.mpr hneg
    rwa [Real.exp_zero] at h
  obtain ⟨k0, hk0⟩ := exists_pow_lt_of_lt_one (show 0 < δ / 6 by positivity) hρ1
  refine ⟨max (2 ^ (max K k0 + 1)) (⌈3 / δ⌉₊ + 1), fun N hN => ?_⟩
  have hN1 : 2 ^ (max K k0 + 1) ≤ N := le_trans (le_max_left _ _) hN
  have hN2 : ⌈3 / δ⌉₊ + 1 ≤ N := le_trans (le_max_right _ _) hN
  have hNpos : 0 < N := by omega
  have hLge : max K k0 + 1 ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by norm_num) hN1
  have hL1 : 2 ^ Nat.log 2 N ≤ N := Nat.pow_log_le_self 2 hNpos.ne'
  have hL2 : N < 2 ^ (Nat.log 2 N + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
  obtain ⟨k, hk⟩ : ∃ k, Nat.log 2 N = k + 1 := ⟨Nat.log 2 N - 1, by omega⟩
  rw [hk] at hL1 hL2 hLge
  have hkK : K ≤ k := by
    have := le_max_left K k0
    omega
  have hkk0 : k0 ≤ k := by
    have := le_max_right K k0
    omega
  have hsub := ck_exceptions_subset θ ε hε c k N (hK k hkK) hL2.le
  have hdens := ck_density_of_exceptions _ N hNpos _ hsub
  have hcard := ck_exceptions_card ε hε c k N hL2
  have hup := Set.partialDensity_le_one
    {n : ℕ | ∃ m, ((collatzStep^[m] n : ℕ) : ℝ) < (n : ℝ) ^ θ} Set.univ N
  have hNR : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hA : 2 * (2 : ℝ) ^ k ≤ N := by
    have : 2 ^ (k + 1) ≤ N := hL1
    have h' : ((2 ^ (k + 1) : ℕ) : ℝ) ≤ N := by exact_mod_cast this
    push_cast at h'
    rw [pow_succ] at h'
    linarith
  have hApos : (0 : ℝ) < 2 ^ k := by positivity
  have hc' : (2 : ℝ) ^ k / 2 ^ c ≤ 2 ^ k * (δ / 3) := by
    have e : (2 : ℝ) ^ k / 2 ^ c = 2 ^ k * (1 / 2) ^ c := by
      rw [one_div, inv_pow, div_eq_mul_inv]
    rw [e]
    exact mul_le_mul_of_nonneg_left hc.le hApos.le
  have hρk : Real.exp (-(2 * ε ^ 2) * k) < δ / 6 := by
    have e : Real.exp (-(2 * ε ^ 2) * k) = Real.exp (-(2 * ε ^ 2)) ^ k := by
      rw [← Real.exp_nat_mul]; ring_nf
    rw [e]
    exact lt_of_le_of_lt
      (pow_le_pow_of_le_one (Real.exp_pos _).le hρ1.le hkk0) hk0
  have hone : (1 : ℝ) < δ * N / 3 := by
    have h1 : 3 / δ < N := by
      calc 3 / δ ≤ ⌈3 / δ⌉₊ := Nat.le_ceil _
        _ < N := by exact_mod_cast (by omega : ⌈3 / δ⌉₊ < N)
    rw [div_lt_iff₀ hδ] at h1
    linarith
  have hbound : ((((Finset.range (2 ^ k / 2 ^ c + 1) ∪
        (Finset.range N).filter (fun n => n % 2 ^ k ∈
          (Finset.range (2 ^ k)).filter
            (fun a => ⌊(1 / 2 + ε) * k⌋₊ + 1 ≤ ctOdds k a))).card : ℕ) : ℝ)) / N < δ := by
    rw [div_lt_iff₀ hNR]
    have h4 : 4 * ((2 : ℝ) ^ k * Real.exp (-(2 * ε ^ 2) * k)) ≤ 4 * (2 ^ k * (δ / 6)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hρk.le hApos.le) (by norm_num)
    nlinarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end OpenProofs.Lib.CollatzKorec
