import FormalConjectures.Wikipedia.CollatzConjecture

/-!
# Terras's theorem for the Collatz map

Almost every natural number has a Collatz iterate strictly below itself (Terras 1976,
Everett 1977).  The proof follows the classical parity-vector argument:

* the accelerated map `ctT n = n / 2` or `(3 n + 1) / 2` satisfies
  `ctT^[k] (n + 2 ^ k * j) = ctT^[k] n + 3 ^ (ctOdds k n) * j`, where `ctOdds k n` counts the odd
  terms among the first `k` iterates, and `ctOdds k` only depends on `n` modulo `2 ^ k`;
* the weighted count `∑ a < 2 ^ k, 2 ^ ctOdds k a` equals `3 ^ k`, so few residues have many odd
  terms (an exponential-moment tail bound);
* a residue with `3 ^ ctOdds k a < 2 ^ k` forces `ctT^[k] n < n` for every large `n` in its class.
-/

namespace OpenProofs.Lib.CollatzTerras

open CollatzConjecture

/-- The accelerated Collatz map. -/
def ctT (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- Number of odd terms among the first `k` accelerated iterates of `n`. -/
def ctOdds (k n : ℕ) : ℕ := ∑ i ∈ Finset.range k, ctT^[i] n % 2

lemma ctOdds_zero (n : ℕ) : ctOdds 0 n = 0 := by
  simp [ctOdds]

lemma ctOdds_succ (k n : ℕ) : ctOdds (k + 1) n = n % 2 + ctOdds k (ctT n) := by
  rw [ctOdds, Finset.sum_range_succ', ctOdds, add_comm]
  simp [Function.iterate_succ_apply]

lemma ctT_even (n : ℕ) (h : n % 2 = 0) : ctT n = n / 2 := by
  simp [ctT, h]

lemma ctT_odd (n : ℕ) (h : n % 2 = 1) : ctT n = (3 * n + 1) / 2 := by
  simp [ctT, h]

lemma ctT_shift (n j k : ℕ) :
    ctT (n + 2 ^ (k + 1) * j) = ctT n + 2 ^ k * (3 ^ (n % 2) * j) := by
  have hq : 2 ^ (k + 1) * j = 2 * (2 ^ k * j) := by ring
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · have e : 2 ^ k * (3 ^ (n % 2) * j) = 2 ^ k * j := by rw [h]; ring
    rw [e, hq]
    generalize 2 ^ k * j = q
    rw [ctT_even n h, ctT_even _ (by omega)]
    omega
  · have e : 2 ^ k * (3 ^ (n % 2) * j) = 3 * (2 ^ k * j) := by rw [h]; ring
    rw [e, hq]
    generalize 2 ^ k * j = q
    rw [ctT_odd n h, ctT_odd _ (by omega)]
    omega

lemma ctT_iterate_shift (k : ℕ) : ∀ n j : ℕ,
    ctT^[k] (n + 2 ^ k * j) = ctT^[k] n + 3 ^ ctOdds k n * j ∧
      ctOdds k (n + 2 ^ k * j) = ctOdds k n := by
  induction k with
  | zero => intro n j; simp [ctOdds]
  | succ k ih =>
    intro n j
    have hs := ctT_shift n j k
    have hpar : (n + 2 ^ (k + 1) * j) % 2 = n % 2 := by
      have hq : 2 ^ (k + 1) * j = 2 * (2 ^ k * j) := by ring
      rw [hq]; omega
    obtain ⟨h1, h2⟩ := ih (ctT n) (3 ^ (n % 2) * j)
    constructor
    · rw [Function.iterate_succ_apply, hs, h1, Function.iterate_succ_apply, ctOdds_succ, pow_add]
      ring
    · rw [ctOdds_succ, ctOdds_succ, hpar, hs, h2]

lemma ctOdds_mod (k n : ℕ) : ctOdds k (n % 2 ^ k) = ctOdds k n := by
  have h := (ctT_iterate_shift k (n % 2 ^ k) (n / 2 ^ k)).2
  rw [Nat.mod_add_div] at h
  exact h.symm

/-- The accelerated iterate is an ordinary Collatz iterate. -/
lemma collatz_iterate_ctT (k : ℕ) : ∀ n : ℕ,
    collatzStep^[k + ctOdds k n] n = ctT^[k] n := by
  induction k with
  | zero => intro n; simp [ctOdds]
  | succ k ih =>
    intro n
    rw [ctOdds_succ, Function.iterate_succ_apply]
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · have hstep : collatzStep n = ctT n := by
        rw [ctT_even n h, collatzStep, if_pos (Nat.even_iff.mpr h)]
      have e : k + 1 + (n % 2 + ctOdds k (ctT n)) = (k + ctOdds k (ctT n)) + 1 := by omega
      rw [e, Function.iterate_succ_apply, hstep, ih]
    · have hodd : ¬ Even n := by rw [Nat.even_iff]; omega
      have hstep : collatzStep (collatzStep n) = ctT n := by
        rw [ctT_odd n h]
        have h1 : collatzStep n = 3 * n + 1 := by rw [collatzStep, if_neg hodd]
        rw [h1, collatzStep, if_pos (by rw [Nat.even_iff]; omega)]
      have e : k + 1 + (n % 2 + ctOdds k (ctT n)) = (k + ctOdds k (ctT n)) + 1 + 1 := by omega
      rw [e, Function.iterate_succ_apply, Function.iterate_succ_apply, hstep, ih]

lemma ct_sum_range_two_mul (f : ℕ → ℕ) (q : ℕ) :
    ∑ a ∈ Finset.range (2 * q), f a = ∑ b ∈ Finset.range q, (f (2 * b) + f (2 * b + 1)) := by
  induction q with
  | zero => simp
  | succ q ih =>
    have e : 2 * (q + 1) = 2 * q + 1 + 1 := by ring
    rw [e, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ring

lemma ct_affine_injOn (k : ℕ) :
    Set.InjOn (fun b : ℕ => (3 * b + 2) % 2 ^ k) (Finset.range (2 ^ k) : Set ℕ) := by
  intro b hb c hc h
  simp only [Finset.coe_range, Set.mem_Iio] at hb hc
  have h1 : 3 * b + 2 ≡ 3 * c + 2 [MOD 2 ^ k] := h
  have h2 : 3 * b ≡ 3 * c [MOD 2 ^ k] := Nat.ModEq.add_right_cancel' 2 h1
  have hcop : Nat.gcd (2 ^ k) 3 = 1 := by
    apply Nat.Coprime.pow_left
    decide
  have h3 : b ≡ c [MOD 2 ^ k] := Nat.ModEq.cancel_left_of_coprime hcop h2
  exact Nat.ModEq.eq_of_lt_of_lt h3 hb hc

lemma ct_sum_affine (k : ℕ) (g : ℕ → ℕ) :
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

/-- The weighted count of parity vectors. -/
lemma ct_weighted_sum (k : ℕ) :
    ∑ a ∈ Finset.range (2 ^ k), 2 ^ ctOdds k a = 3 ^ k := by
  induction k with
  | zero => simp [ctOdds]
  | succ k ih =>
    have e : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    rw [e, ct_sum_range_two_mul]
    have hterm : ∀ b : ℕ, 2 ^ ctOdds (k + 1) (2 * b) + 2 ^ ctOdds (k + 1) (2 * b + 1) =
        2 ^ ctOdds k b + 2 * 2 ^ ctOdds k ((3 * b + 2) % 2 ^ k) := by
      intro b
      have h0 : ctT (2 * b) = b := by rw [ctT_even _ (by omega)]; omega
      have h1 : ctT (2 * b + 1) = 3 * b + 2 := by rw [ctT_odd _ (by omega)]; omega
      rw [ctOdds_succ, ctOdds_succ, h0, h1, ctOdds_mod]
      have p0 : 2 * b % 2 = 0 := by omega
      have p1 : (2 * b + 1) % 2 = 1 := by omega
      rw [p0, p1, zero_add, pow_add, pow_one]
    rw [Finset.sum_congr rfl (fun b _ => hterm b), Finset.sum_add_distrib, ← Finset.mul_sum,
      ct_sum_affine k (fun x => 2 ^ ctOdds k x), ih]
    ring

/-- Few residues modulo `2 ^ k` have at least `m` odd terms. -/
lemma ct_bad_card (k m : ℕ) :
    ((Finset.range (2 ^ k)).filter (fun a => m ≤ ctOdds k a)).card * 2 ^ m ≤ 3 ^ k := by
  calc ((Finset.range (2 ^ k)).filter (fun a => m ≤ ctOdds k a)).card * 2 ^ m
      = ∑ _a ∈ (Finset.range (2 ^ k)).filter (fun a => m ≤ ctOdds k a), 2 ^ m := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ a ∈ (Finset.range (2 ^ k)).filter (fun a => m ≤ ctOdds k a), 2 ^ ctOdds k a := by
        apply Finset.sum_le_sum
        intro a ha
        exact Nat.pow_le_pow_right (by norm_num) (Finset.mem_filter.mp ha).2
    _ ≤ ∑ a ∈ Finset.range (2 ^ k), 2 ^ ctOdds k a :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = 3 ^ k := ct_weighted_sum k

lemma ctT_le (n : ℕ) : ctT n ≤ 2 * n := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · rw [ctT_even n h]; omega
  · rw [ctT_odd n h]; omega

lemma ctT_iterate_le (k : ℕ) : ∀ n : ℕ, ctT^[k] n ≤ 2 ^ k * n := by
  induction k with
  | zero => intro n; simp
  | succ k ih =>
    intro n
    rw [Function.iterate_succ_apply]
    calc ctT^[k] (ctT n) ≤ 2 ^ k * ctT n := ih _
      _ ≤ 2 ^ k * (2 * n) := Nat.mul_le_mul_left _ (ctT_le n)
      _ = 2 ^ (k + 1) * n := by ring

/-- A residue class whose parity vector contracts sends every large member below itself. -/
lemma ct_drop (k n : ℕ) (hgood : 3 ^ ctOdds k n < 2 ^ k) (hn : 8 ^ k ≤ n) :
    ctT^[k] n < n := by
  have hq : 0 < 2 ^ k := by positivity
  set a := n % 2 ^ k with ha
  set j := n / 2 ^ k with hj
  have hdecomp : a + 2 ^ k * j = n := Nat.mod_add_div n (2 ^ k)
  have halt : a < 2 ^ k := Nat.mod_lt _ hq
  obtain ⟨hit, hodd⟩ := ctT_iterate_shift k a j
  rw [hdecomp] at hit hodd
  have h8 : (8 : ℕ) ^ k = 4 ^ k * 2 ^ k := by
    rw [← Nat.mul_pow]
  have hj4 : 4 ^ k ≤ j := by
    rw [hj, Nat.le_div_iff_mul_le hq, ← h8]
    exact hn
  have hTa : ctT^[k] a < 4 ^ k := by
    have h4 : (4 : ℕ) ^ k = 2 ^ k * 2 ^ k := by
      rw [← Nat.mul_pow]
    calc ctT^[k] a ≤ 2 ^ k * a := ctT_iterate_le k a
      _ < 2 ^ k * 2 ^ k := Nat.mul_lt_mul_of_pos_left halt hq
      _ = 4 ^ k := h4.symm
  rw [hit, ← hodd]
  have hgood' : 3 ^ ctOdds k n + 1 ≤ 2 ^ k := hgood
  calc ctT^[k] a + 3 ^ ctOdds k n * j < j + 3 ^ ctOdds k n * j := by omega
    _ = (3 ^ ctOdds k n + 1) * j := by ring
    _ ≤ 2 ^ k * j := Nat.mul_le_mul_right _ hgood'
    _ ≤ a + 2 ^ k * j := Nat.le_add_left _ _
    _ = n := hdecomp

lemma ct_drop_collatz (k n : ℕ) (hgood : 3 ^ ctOdds k n < 2 ^ k) (hn : 8 ^ k ≤ n) :
    ∃ m, collatzStep^[m] n < n :=
  ⟨k + ctOdds k n, by rw [collatz_iterate_ctT]; exact ct_drop k n hgood hn⟩

/- ### Counting the exceptions -/

lemma ct_pow_good (t : ℕ) (ht : 0 < t) (o : ℕ) (ho : o ≤ 5 * t) : 3 ^ o < 2 ^ (8 * t) := by
  calc 3 ^ o ≤ 3 ^ (5 * t) := Nat.pow_le_pow_right (by norm_num) ho
    _ = 243 ^ t := by rw [pow_mul]; norm_num
    _ < 256 ^ t := Nat.pow_lt_pow_left (by norm_num) (by omega)
    _ = 2 ^ (8 * t) := by rw [pow_mul]; norm_num

/-- The residues modulo `2 ^ (8 t)` with more than `5 t` odd terms. -/
def ctBad (t : ℕ) : Finset ℕ :=
  (Finset.range (2 ^ (8 * t))).filter (fun a => 5 * t + 1 ≤ ctOdds (8 * t) a)

lemma ct_exceptions_subset (t : ℕ) (ht : 0 < t) (b : ℕ) :
    {n : ℕ | ∃ m, collatzStep^[m] n < n}ᶜ ∩ Set.Iio b ⊆
      ↑(Finset.range (8 ^ (8 * t)) ∪
        (Finset.range b).filter (fun n => n % 2 ^ (8 * t) ∈ ctBad t)) := by
  intro n hn
  obtain ⟨hnot, hnb⟩ := hn
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at hnot
  rw [Finset.mem_coe, Finset.mem_union]
  by_cases h8 : n < 8 ^ (8 * t)
  · left; exact Finset.mem_range.mpr h8
  · right
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_range.mpr hnb, ?_⟩
    rw [ctBad, Finset.mem_filter]
    refine ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by positivity)), ?_⟩
    rw [ctOdds_mod]
    by_contra hlt
    exact hnot (ct_drop_collatz (8 * t) n (ct_pow_good t ht _ (by omega)) (by omega))

lemma ct_class_card (t b : ℕ) :
    ((Finset.range b).filter (fun n => n % 2 ^ (8 * t) ∈ ctBad t)).card ≤
      (b / 2 ^ (8 * t) + 1) * (ctBad t).card := by
  rw [← Finset.card_range (b / 2 ^ (8 * t) + 1), ← Finset.card_product]
  apply Finset.card_le_card_of_injOn (fun n => (n / 2 ^ (8 * t), n % 2 ^ (8 * t)))
  · intro n hn
    have hn' := Finset.mem_filter.mp (Finset.mem_coe.mp hn)
    rw [Finset.mem_coe, Finset.mem_product]
    exact ⟨Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Nat.div_le_div_right (Finset.mem_range.mp hn'.1).le)), hn'.2⟩
  · intro x _ y _ hxy
    simp only [Prod.mk.injEq] at hxy
    rw [← Nat.div_add_mod x (2 ^ (8 * t)), ← Nat.div_add_mod y (2 ^ (8 * t)), hxy.1, hxy.2]

lemma ct_exceptions_card (t : ℕ) (ht : 0 < t) (b : ℕ) :
    ({n : ℕ | ∃ m, collatzStep^[m] n < n}ᶜ ∩ Set.Iio b).ncard ≤
      8 ^ (8 * t) + (b / 2 ^ (8 * t) + 1) * (ctBad t).card := by
  calc ({n : ℕ | ∃ m, collatzStep^[m] n < n}ᶜ ∩ Set.Iio b).ncard
      ≤ ((Finset.range (8 ^ (8 * t)) ∪
          (Finset.range b).filter (fun n => n % 2 ^ (8 * t) ∈ ctBad t) : Finset ℕ) :
            Set ℕ).ncard :=
        Set.ncard_le_ncard (ct_exceptions_subset t ht b) (Finset.finite_toSet _)
    _ = (Finset.range (8 ^ (8 * t)) ∪
          (Finset.range b).filter (fun n => n % 2 ^ (8 * t) ∈ ctBad t)).card :=
        Set.ncard_coe_finset _
    _ ≤ (Finset.range (8 ^ (8 * t))).card +
          ((Finset.range b).filter (fun n => n % 2 ^ (8 * t) ∈ ctBad t)).card :=
        Finset.card_union_le _ _
    _ ≤ 8 ^ (8 * t) + (b / 2 ^ (8 * t) + 1) * (ctBad t).card := by
        rw [Finset.card_range]
        exact Nat.add_le_add_left (ct_class_card t b) _

lemma ctBad_ratio (t : ℕ) :
    ((ctBad t).card : ℝ) / 2 ^ (8 * t) ≤ ((6561 : ℝ) / 8192) ^ t / 2 := by
  have h1 : (ctBad t).card * 2 ^ (5 * t + 1) ≤ 3 ^ (8 * t) := ct_bad_card (8 * t) (5 * t + 1)
  have h1' : ((ctBad t).card : ℝ) * 2 ^ (5 * t + 1) ≤ 3 ^ (8 * t) := by exact_mod_cast h1
  have e1 : (3 : ℝ) ^ (8 * t) = 6561 ^ t := by rw [pow_mul]; norm_num
  have e2 : (2 : ℝ) ^ (5 * t + 1) = 32 ^ t * 2 := by rw [pow_succ, pow_mul]; norm_num
  have e3 : (2 : ℝ) ^ (8 * t) = 256 ^ t := by rw [pow_mul]; norm_num
  have e4 : (8192 : ℝ) ^ t = 32 ^ t * 256 ^ t := by rw [← mul_pow]; norm_num
  rw [e1, e2] at h1'
  rw [e3, div_pow, e4, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have h256 : (0 : ℝ) ≤ 256 ^ t := by positivity
  nlinarith [mul_le_mul_of_nonneg_right h1' h256]

lemma ctBad_card_le (t : ℕ) : (ctBad t).card ≤ 2 ^ (8 * t) := by
  calc (ctBad t).card ≤ (Finset.range (2 ^ (8 * t))).card := Finset.card_filter_le _ _
    _ = 2 ^ (8 * t) := Finset.card_range _

lemma ct_partialDensity_ge (t : ℕ) (ht : 0 < t) (b : ℕ) (hb : 0 < b) :
    1 - ((6561 : ℝ) / 8192) ^ t / 2 - ((8 : ℝ) ^ (8 * t) + 2 ^ (8 * t)) / b ≤
      {n : ℕ | ∃ m, collatzStep^[m] n < n}.partialDensity Set.univ b := by
  set S : Set ℕ := {n : ℕ | ∃ m, collatzStep^[m] n < n} with hS
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hU : (S ∩ Set.Iio b) ∪ (Sᶜ ∩ Set.Iio b) = Set.Iio b := by
    rw [← Set.union_inter_distrib_right, Set.union_compl_self, Set.univ_inter]
  have hD : Disjoint (S ∩ Set.Iio b) (Sᶜ ∩ Set.Iio b) :=
    disjoint_compl_right.mono Set.inter_subset_left Set.inter_subset_left
  have hsplit := Set.ncard_union_eq hD ((Set.finite_Iio b).inter_of_right S)
    ((Set.finite_Iio b).inter_of_right Sᶜ)
  rw [hU, Nat.ncard_Iio] at hsplit
  have hsplitR : ((S ∩ Set.Iio b).ncard : ℝ) = b - ((Sᶜ ∩ Set.Iio b).ncard : ℝ) := by
    have : (b : ℝ) = ((S ∩ Set.Iio b).ncard : ℝ) + ((Sᶜ ∩ Set.Iio b).ncard : ℝ) := by
      exact_mod_cast hsplit
    linarith
  have hE := ct_exceptions_card t ht b
  have hdiv : ((b / 2 ^ (8 * t) : ℕ) : ℝ) ≤ (b : ℝ) / 2 ^ (8 * t) := by
    have h := Nat.cast_div_le (α := ℝ) (m := b) (n := 2 ^ (8 * t))
    push_cast at h
    exact h
  have hER : ((Sᶜ ∩ Set.Iio b).ncard : ℝ) ≤
      8 ^ (8 * t) + ((b : ℝ) / 2 ^ (8 * t) + 1) * (ctBad t).card := by
    have h : ((Sᶜ ∩ Set.Iio b).ncard : ℝ) ≤
        8 ^ (8 * t) + (((b / 2 ^ (8 * t) : ℕ) : ℝ) + 1) * (ctBad t).card := by
      exact_mod_cast hE
    have hc : (0 : ℝ) ≤ (ctBad t).card := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_right hdiv hc]
  have hratio := ctBad_ratio t
  have hcard : ((ctBad t).card : ℝ) ≤ 2 ^ (8 * t) := by exact_mod_cast ctBad_card_le t
  have hkey : ((Sᶜ ∩ Set.Iio b).ncard : ℝ) ≤
      b * (((6561 : ℝ) / 8192) ^ t / 2) + ((8 : ℝ) ^ (8 * t) + 2 ^ (8 * t)) := by
    have e : ((b : ℝ) / 2 ^ (8 * t) + 1) * (ctBad t).card =
        b * (((ctBad t).card : ℝ) / 2 ^ (8 * t)) + (ctBad t).card := by
      ring
    rw [e] at hER
    nlinarith [mul_le_mul_of_nonneg_left hratio hbR.le]
  simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter, Nat.ncard_Iio]
  rw [hsplitR, le_div_iff₀ hbR]
  have e : (1 - ((6561 : ℝ) / 8192) ^ t / 2 - ((8 : ℝ) ^ (8 * t) + 2 ^ (8 * t)) / b) * b =
      b - b * (((6561 : ℝ) / 8192) ^ t / 2) - ((8 : ℝ) ^ (8 * t) + 2 ^ (8 * t)) := by
    rw [sub_mul, sub_mul, one_mul, div_mul_cancel₀ _ hbR.ne']
    ring
  rw [e]
  linarith

/-- **Terras's theorem**: the numbers with a Collatz iterate below themselves have density one. -/
theorem ct_terras : {n : ℕ | ∃ m, collatzStep^[m] n < n}.HasDensity 1 := by
  rw [Set.HasDensity, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨t0, ht0⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (6561 : ℝ) / 8192 < 1)
  have hρ : ((6561 : ℝ) / 8192) ^ (t0 + 1) < ε :=
    lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ t0)) ht0
  have hCpos : (0 : ℝ) < (8 : ℝ) ^ (8 * (t0 + 1)) + 2 ^ (8 * (t0 + 1)) := by positivity
  refine ⟨⌈2 * ((8 : ℝ) ^ (8 * (t0 + 1)) + 2 ^ (8 * (t0 + 1))) / ε⌉₊ + 1, fun b hb => ?_⟩
  have hbpos : 0 < b := by omega
  have hbR : 2 * ((8 : ℝ) ^ (8 * (t0 + 1)) + 2 ^ (8 * (t0 + 1))) / ε < b := by
    calc 2 * ((8 : ℝ) ^ (8 * (t0 + 1)) + 2 ^ (8 * (t0 + 1))) / ε
        ≤ ⌈2 * ((8 : ℝ) ^ (8 * (t0 + 1)) + 2 ^ (8 * (t0 + 1))) / ε⌉₊ := Nat.le_ceil _
      _ < b := by exact_mod_cast (by omega :
          ⌈2 * ((8 : ℝ) ^ (8 * (t0 + 1)) + 2 ^ (8 * (t0 + 1))) / ε⌉₊ < b)
  have hlow := ct_partialDensity_ge (t0 + 1) (by omega) b hbpos
  have hup := Set.partialDensity_le_one {n : ℕ | ∃ m, collatzStep^[m] n < n} Set.univ b
  have hbR0 : (0 : ℝ) < b := by exact_mod_cast hbpos
  have hCb : ((8 : ℝ) ^ (8 * (t0 + 1)) + 2 ^ (8 * (t0 + 1))) / b < ε / 2 := by
    rw [div_lt_iff₀ hbR0]
    rw [div_lt_iff₀ hε] at hbR
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end OpenProofs.Lib.CollatzTerras
