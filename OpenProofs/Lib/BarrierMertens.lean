import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Primorial
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Totient
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Elementary Mertens, harmonic, ramp, and CRT bounds for `ω`-barriers

Self-contained elementary estimates used by `OpenProofs.Lib.BarrierSieve` to prove
the existence of infinitely many `ε`-barriers for `ω`.
-/

namespace OpenProofs.Lib.BarrierMertens

open Finset Real

/-! ## General finite-sum helpers -/

lemma sum_le_sum_of_maps_to_injOn {α β : Type*} [DecidableEq β]
    {s : Finset α} {t : Finset β} {f : α → ℝ} {g : β → ℝ} (h : α → β)
    (hmaps : ∀ a ∈ s, h a ∈ t) (hinj : Set.InjOn h s)
    (hnonneg : ∀ b ∈ t, 0 ≤ g b) (hle : ∀ a ∈ s, f a ≤ g (h a)) :
    ∑ a ∈ s, f a ≤ ∑ b ∈ t, g b := by
  calc ∑ a ∈ s, f a ≤ ∑ a ∈ s, g (h a) := Finset.sum_le_sum hle
    _ = ∑ b ∈ s.image h, g b :=
        (Finset.sum_image (fun a₁ ha₁ a₂ ha₂ heq => hinj ha₁ ha₂ heq)).symm
    _ ≤ ∑ b ∈ t, g b := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.image_subset_iff.mpr hmaps) (fun b hb _ => hnonneg b hb)

lemma sum_union_le_of_nonneg {α : Type*} [DecidableEq α] {s t : Finset α} {f : α → ℝ}
    (hf : ∀ x ∈ s ∪ t, 0 ≤ f x) :
    ∑ x ∈ s ∪ t, f x ≤ (∑ x ∈ s, f x) + ∑ x ∈ t, f x := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have hinter : 0 ≤ ∑ x ∈ s ∩ t, f x :=
    Finset.sum_nonneg fun x hx => hf x (Finset.mem_union_left t (Finset.mem_inter.mp hx).1)
  linarith

lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq α] [DecidableEq β]
    {s : Finset α} {t : α → Finset β} {f : β → ℝ}
    (hf : ∀ a ∈ s, ∀ b ∈ t a, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have h1 := sum_union_le_of_nonneg (s := t a) (t := s.biUnion t) (f := f) (by
      intro b hb
      rcases Finset.mem_union.mp hb with hb1 | hb2
      · exact hf a (Finset.mem_insert_self a s) b hb1
      · rcases Finset.mem_biUnion.mp hb2 with ⟨a', ha', hb'⟩
        exact hf a' (Finset.mem_insert_of_mem ha') b hb')
    have h2 := ih (fun a' ha' => hf a' (Finset.mem_insert_of_mem ha'))
    linarith

/-! ## Dyadic prime-sum upper bounds from Chebyshev's `θ(x) ≤ log 4 * x` -/

lemma sum_inv_primes_Ioc_pow_two {m : ℕ} (hm : 1 ≤ m) :
    ∑ p ∈ (Finset.Ioc (2 ^ m) (2 ^ (m + 1))).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
      4 / (m : ℝ) := by
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hpowpos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hdenom : (0 : ℝ) < (2 : ℝ) ^ m * ((m : ℝ) * Real.log 2) := by positivity
  have hterm : ∀ p ∈ (Finset.Ioc (2 ^ m) (2 ^ (m + 1))).filter Nat.Prime,
      (1 : ℝ) / (p : ℝ) ≤ Real.log (p : ℝ) / ((2 : ℝ) ^ m * ((m : ℝ) * Real.log 2)) := by
    intro p hp
    simp only [mem_filter, mem_Ioc] at hp
    have hp_gt : (2 : ℝ) ^ m < (p : ℝ) := by exact_mod_cast hp.1.1
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    have hlogp : (m : ℝ) * Real.log 2 ≤ Real.log (p : ℝ) := by
      calc (m : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ m) := by rw [Real.log_pow]
        _ ≤ Real.log (p : ℝ) := Real.log_le_log hpowpos hp_gt.le
    rw [div_le_div_iff₀ hp_pos hdenom, one_mul]
    calc (2 : ℝ) ^ m * ((m : ℝ) * Real.log 2)
        ≤ (p : ℝ) * ((m : ℝ) * Real.log 2) := by gcongr
      _ ≤ (p : ℝ) * Real.log (p : ℝ) := by gcongr
      _ = Real.log (p : ℝ) * (p : ℝ) := mul_comm _ _
  have hsub : ∑ p ∈ (Finset.Ioc (2 ^ m) (2 ^ (m + 1))).filter Nat.Prime, Real.log (p : ℝ) ≤
      ∑ p ∈ (Finset.Ioc 0 (2 ^ (m + 1))).filter Nat.Prime, Real.log (p : ℝ) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      simp only [mem_filter, mem_Ioc] at hp ⊢
      exact ⟨⟨hp.2.pos, hp.1.2⟩, hp.2⟩
    · intro p _ _
      exact Real.log_natCast_nonneg p
  calc ∑ p ∈ (Finset.Ioc (2 ^ m) (2 ^ (m + 1))).filter Nat.Prime, (1 : ℝ) / (p : ℝ)
      ≤ ∑ p ∈ (Finset.Ioc (2 ^ m) (2 ^ (m + 1))).filter Nat.Prime,
          Real.log (p : ℝ) / ((2 : ℝ) ^ m * ((m : ℝ) * Real.log 2)) :=
        Finset.sum_le_sum hterm
    _ = (∑ p ∈ (Finset.Ioc (2 ^ m) (2 ^ (m + 1))).filter Nat.Prime, Real.log (p : ℝ)) /
          ((2 : ℝ) ^ m * ((m : ℝ) * Real.log 2)) := by
        rw [Finset.sum_div]
    _ ≤ (∑ p ∈ (Finset.Ioc 0 (2 ^ (m + 1))).filter Nat.Prime, Real.log (p : ℝ)) /
          ((2 : ℝ) ^ m * ((m : ℝ) * Real.log 2)) :=
        div_le_div_of_nonneg_right hsub hdenom.le
    _ = Chebyshev.theta ((2 ^ (m + 1) : ℕ) : ℝ) / ((2 : ℝ) ^ m * ((m : ℝ) * Real.log 2)) := by
        rw [Chebyshev.theta, Nat.floor_natCast]
    _ ≤ (Real.log 4 * ((2 ^ (m + 1) : ℕ) : ℝ)) / ((2 : ℝ) ^ m * ((m : ℝ) * Real.log 2)) :=
        div_le_div_of_nonneg_right (Chebyshev.theta_le_log4_mul_x (by positivity)) hdenom.le
    _ = 4 / (m : ℝ) := by
        have hlog4 : Real.log 4 = 2 * Real.log 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
        push_cast
        rw [hlog4, pow_succ]
        field_simp
        ring

lemma sum_inv_Ico_le_one_add_log {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ m ∈ Finset.Ico a b, (1 : ℝ) / (m : ℝ) ≤ 1 + Real.log ((b : ℝ) / (a : ℝ)) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  have hb1 : 1 ≤ b := le_trans ha hab
  have hsplit : ∑ m ∈ Finset.Icc 1 (b - 1), (1 : ℝ) / (m : ℝ) =
      (∑ m ∈ Finset.Icc 1 (a - 1), (1 : ℝ) / (m : ℝ)) +
      ∑ m ∈ Finset.Ico a b, (1 : ℝ) / (m : ℝ) := by
    rw [← Finset.sum_union]
    · congr 1
      ext m
      simp only [mem_Icc, mem_union, mem_Ico]
      omega
    · rw [Finset.disjoint_left]
      intro m hm1 hm2
      simp only [mem_Icc, mem_Ico] at hm1 hm2
      omega
  have hharm : ∀ n : ℕ, ∑ m ∈ Finset.Icc 1 n, (1 : ℝ) / (m : ℝ) = (harmonic n : ℝ) := by
    intro n
    rw [harmonic_eq_sum_Icc]
    push_cast
    simp [one_div]
  rw [hharm, hharm] at hsplit
  have h_upper : (harmonic (b - 1) : ℝ) ≤ 1 + Real.log (b : ℝ) := by
    have h1 := harmonic_le_one_add_log (b - 1)
    have hlog_le : Real.log ((b - 1 : ℕ) : ℝ) ≤ Real.log (b : ℝ) :=
      Real.log_le_log (by exact_mod_cast (show 0 < b - 1 by omega))
        (by exact_mod_cast (Nat.sub_le b 1))
    linarith
  have h_lower : Real.log (a : ℝ) ≤ (harmonic (a - 1) : ℝ) := by
    have h1 := log_add_one_le_harmonic (a - 1)
    have hsub : (a - 1) + 1 = a := Nat.sub_add_cancel ha
    simpa [hsub] using h1
  have hapos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb1
  rw [Real.log_div hbpos.ne' hapos.ne']
  linarith

lemma sum_inv_primes_Ioc_pow_two_range {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ p ∈ (Finset.Ioc (2 ^ a) (2 ^ b)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
      4 * (1 + Real.log ((b : ℝ) / (a : ℝ))) := by
  have hpart : (Finset.Ioc (2 ^ a) (2 ^ b)).filter Nat.Prime =
      (Finset.Ico a b).biUnion (fun m => (Finset.Ioc (2 ^ m) (2 ^ (m + 1))).filter Nat.Prime) := by
    ext p
    simp only [mem_filter, mem_Ioc, mem_biUnion, mem_Ico]
    constructor
    · rintro ⟨⟨hlo, hhi⟩, hp⟩
      let m := Nat.log 2 (p - 1)
      have hp1 : 1 ≤ p - 1 := by
        have : 2 ≤ 2 ^ a := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha
        omega
      have hm_le : 2 ^ m ≤ p - 1 := Nat.pow_log_le_self 2 (by omega)
      have hm_lt : p - 1 < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num) (p - 1)
      have hma : a ≤ m := by
        have : 2 ^ a ≤ p - 1 := by omega
        exact Nat.le_log_of_pow_le (by norm_num) this
      have hmb : m < b := by
        have : 2 ^ m < 2 ^ b := by omega
        exact (Nat.pow_lt_pow_iff_right (by norm_num)).mp this
      exact ⟨m, ⟨hma, hmb⟩, ⟨by omega, by omega⟩, hp⟩
    · rintro ⟨m, ⟨hma, hmb⟩, ⟨hlo, hhi⟩, hp⟩
      have h1 : 2 ^ a ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hma
      have h2 : 2 ^ (m + 1) ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hmb
      exact ⟨⟨by omega, by omega⟩, hp⟩
  have hdisj : Set.PairwiseDisjoint (Finset.Ico a b : Set ℕ)
      (fun m => (Finset.Ioc (2 ^ m) (2 ^ (m + 1))).filter Nat.Prime) := by
    intro m₁ _ m₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [mem_filter, mem_Ioc] at hp1 hp2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : 2 ^ (m₁ + 1) ≤ 2 ^ m₂ := Nat.pow_le_pow_right (by norm_num) hlt
      omega
    · have : 2 ^ (m₂ + 1) ≤ 2 ^ m₁ := Nat.pow_le_pow_right (by norm_num) hgt
      omega
  rw [hpart, Finset.sum_biUnion hdisj]
  calc ∑ m ∈ Finset.Ico a b,
        ∑ p ∈ (Finset.Ioc (2 ^ m) (2 ^ (m + 1))).filter Nat.Prime, (1 : ℝ) / (p : ℝ)
      ≤ ∑ m ∈ Finset.Ico a b, (4 : ℝ) / (m : ℝ) := by
        apply Finset.sum_le_sum
        intro m hm
        exact sum_inv_primes_Ioc_pow_two (le_trans ha (Finset.mem_Ico.mp hm).1)
    _ = 4 * ∑ m ∈ Finset.Ico a b, (1 : ℝ) / (m : ℝ) := by
        rw [Finset.mul_sum]
        congr 1; ext m; ring
    _ ≤ 4 * (1 + Real.log ((b : ℝ) / (a : ℝ))) := by
        gcongr
        exact sum_inv_Ico_le_one_add_log ha hab

lemma sum_log_div_primes_Ioc_pow_two (m : ℕ) :
    ∑ p ∈ (Finset.Ioc (2 ^ m) (2 ^ (m + 1))).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) ≤
      4 * Real.log 2 := by
  have hpowpos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hsub : ∑ p ∈ (Finset.Ioc (2 ^ m) (2 ^ (m + 1))).filter Nat.Prime, Real.log (p : ℝ) ≤
      ∑ p ∈ (Finset.Ioc 0 (2 ^ (m + 1))).filter Nat.Prime, Real.log (p : ℝ) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      simp only [mem_filter, mem_Ioc] at hp ⊢
      exact ⟨⟨hp.2.pos, hp.1.2⟩, hp.2⟩
    · intro p _ _
      exact Real.log_natCast_nonneg p
  calc ∑ p ∈ (Finset.Ioc (2 ^ m) (2 ^ (m + 1))).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)
      ≤ ∑ p ∈ (Finset.Ioc (2 ^ m) (2 ^ (m + 1))).filter Nat.Prime,
          Real.log (p : ℝ) / (2 : ℝ) ^ m := by
        apply Finset.sum_le_sum
        intro p hp
        simp only [mem_filter, mem_Ioc] at hp
        have hgt : (2 : ℝ) ^ m < (p : ℝ) := by exact_mod_cast hp.1.1
        exact div_le_div_of_nonneg_left (Real.log_natCast_nonneg p) hpowpos hgt.le
    _ = (∑ p ∈ (Finset.Ioc (2 ^ m) (2 ^ (m + 1))).filter Nat.Prime, Real.log (p : ℝ)) /
          (2 : ℝ) ^ m := by rw [Finset.sum_div]
    _ ≤ (∑ p ∈ (Finset.Ioc 0 (2 ^ (m + 1))).filter Nat.Prime, Real.log (p : ℝ)) /
          (2 : ℝ) ^ m :=
        div_le_div_of_nonneg_right hsub hpowpos.le
    _ = Chebyshev.theta ((2 ^ (m + 1) : ℕ) : ℝ) / (2 : ℝ) ^ m := by
        rw [Chebyshev.theta, Nat.floor_natCast]
    _ ≤ (Real.log 4 * ((2 ^ (m + 1) : ℕ) : ℝ)) / (2 : ℝ) ^ m :=
        div_le_div_of_nonneg_right (Chebyshev.theta_le_log4_mul_x (by positivity)) hpowpos.le
    _ = 4 * Real.log 2 := by
        have hlog4 : Real.log 4 = 2 * Real.log 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
        push_cast
        rw [hlog4, pow_succ]
        field_simp
        ring

lemma sum_log_div_primes_le_pow_two (e : ℕ) :
    ∑ p ∈ (Finset.Icc 1 (2 ^ e)).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) ≤
      4 * Real.log ((2 ^ e : ℕ) : ℝ) := by
  have hpart : (Finset.Icc 1 (2 ^ e)).filter Nat.Prime =
      (Finset.range e).biUnion (fun m => (Finset.Ioc (2 ^ m) (2 ^ (m + 1))).filter Nat.Prime) := by
    ext p
    simp only [mem_filter, mem_Icc, mem_biUnion, mem_range, mem_Ioc]
    constructor
    · rintro ⟨⟨_, hhi⟩, hp⟩
      have hp2 : 2 ≤ p := hp.two_le
      let m := Nat.log 2 (p - 1)
      have hm_le : 2 ^ m ≤ p - 1 := Nat.pow_log_le_self 2 (by omega)
      have hm_lt : p - 1 < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num) (p - 1)
      have hme : m < e := by
        have : 2 ^ m < 2 ^ e := by omega
        exact (Nat.pow_lt_pow_iff_right (by norm_num)).mp this
      exact ⟨m, hme, ⟨by omega, by omega⟩, hp⟩
    · rintro ⟨m, hme, ⟨hlo, hhi⟩, hp⟩
      have h2 : 2 ^ (m + 1) ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) hme
      exact ⟨⟨hp.one_le, by omega⟩, hp⟩
  have hdisj : Set.PairwiseDisjoint (Finset.range e : Set ℕ)
      (fun m => (Finset.Ioc (2 ^ m) (2 ^ (m + 1))).filter Nat.Prime) := by
    intro m₁ _ m₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [mem_filter, mem_Ioc] at hp1 hp2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : 2 ^ (m₁ + 1) ≤ 2 ^ m₂ := Nat.pow_le_pow_right (by norm_num) hlt
      omega
    · have : 2 ^ (m₂ + 1) ≤ 2 ^ m₁ := Nat.pow_le_pow_right (by norm_num) hgt
      omega
  rw [hpart, Finset.sum_biUnion hdisj]
  calc ∑ m ∈ Finset.range e,
        ∑ p ∈ (Finset.Ioc (2 ^ m) (2 ^ (m + 1))).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)
      ≤ ∑ _m ∈ Finset.range e, (4 * Real.log 2) :=
        Finset.sum_le_sum fun m _ => sum_log_div_primes_Ioc_pow_two m
    _ = 4 * Real.log ((2 ^ e : ℕ) : ℝ) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        rw [Real.log_pow]
        ring

/-! ## Elementary telescoping sums and primorial totient lower bound -/

lemma sum_inv_pred_sq_Ioc_le {a b : ℕ} (ha : 2 ≤ a) :
    ∑ n ∈ Finset.Ioc a b, (1 : ℝ) / ((n : ℝ) - 1) ^ 2 ≤ 1 / ((a : ℝ) - 1) := by
  rcases le_or_gt b a with hba | hab
  · have : Finset.Ioc a b = ∅ := Finset.Ioc_eq_empty (by omega)
    rw [this, Finset.sum_empty]
    have : (0 : ℝ) < (a : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
      linarith
    positivity
  have hterm : ∀ n ∈ Finset.Ioc a b,
      (1 : ℝ) / ((n : ℝ) - 1) ^ 2 ≤ 1 / ((n : ℝ) - 2) - 1 / ((n : ℝ) - 1) := by
    intro n hn
    simp only [mem_Ioc] at hn
    have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 3 ≤ n by omega)
    have h1 : (0 : ℝ) < (n : ℝ) - 2 := by linarith
    have h2 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    have hEq : 1 / ((n : ℝ) - 2) - 1 / ((n : ℝ) - 1) = 1 / (((n : ℝ) - 2) * ((n : ℝ) - 1)) := by
      have h1ne : (n : ℝ) - 2 ≠ 0 := h1.ne'
      have h2ne : (n : ℝ) - 1 ≠ 0 := h2.ne'
      field_simp; ring
    rw [hEq, sq]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  calc ∑ n ∈ Finset.Ioc a b, (1 : ℝ) / ((n : ℝ) - 1) ^ 2
      ≤ ∑ n ∈ Finset.Ioc a b, (1 / ((n : ℝ) - 2) - 1 / ((n : ℝ) - 1)) :=
        Finset.sum_le_sum hterm
    _ = ∑ k ∈ Finset.Ico a b, (1 / ((k : ℝ) - 1) - 1 / (((k + 1 : ℕ) : ℝ) - 1)) := by
        refine Finset.sum_bij (fun n _ => n - 1) ?_ ?_ ?_ ?_
        · intro n hn; simp only [mem_Ioc, mem_Ico] at hn ⊢; omega
        · intro n₁ hn₁ n₂ hn₂ heq; simp only [mem_Ioc] at hn₁ hn₂; omega
        · intro k hk; simp only [mem_Ico] at hk
          exact ⟨k + 1, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro n hn; simp only [mem_Ioc] at hn
          have hsub : (n - 1 : ℕ) + 1 = n := by omega
          have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega), Nat.cast_one]
          rw [hsub, hcast]
          ring
    _ = 1 / ((a : ℝ) - 1) - 1 / ((b : ℝ) - 1) := by
        have htele := Finset.sum_Ico_sub (f := fun k : ℕ => -(1 / ((k : ℝ) - 1))) hab.le
        simpa [sub_neg_eq_add, add_comm, sub_eq_add_neg] using htele
    _ ≤ 1 / ((a : ℝ) - 1) := by
        have hb2 : (0 : ℝ) < (b : ℝ) - 1 := by
          have : (3 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (show 3 ≤ b by omega)
          linarith
        linarith [show (0 : ℝ) ≤ 1 / ((b : ℝ) - 1) by positivity]

lemma sum_inv_mul_pred_Icc_le (b : ℕ) :
    ∑ n ∈ Finset.Icc 2 b, (1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) ≤ 1 := by
  rcases lt_or_ge b 2 with hb | hb
  · have : Finset.Icc 2 b = ∅ := Finset.Icc_eq_empty (by omega)
    rw [this, Finset.sum_empty]; norm_num
  have htele : ∑ n ∈ Finset.Icc 2 b, (1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) =
      1 - 1 / (b : ℝ) := by
    calc ∑ n ∈ Finset.Icc 2 b, (1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))
        = ∑ n ∈ Finset.Icc 2 b, (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) := by
          apply Finset.sum_congr rfl
          intro n hn
          have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
          have hne1 : (n : ℝ) - 1 ≠ 0 := by linarith
          have hne2 : (n : ℝ) ≠ 0 := by linarith
          field_simp; ring
      _ = ∑ k ∈ Finset.Ico 1 b, (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) := by
          refine Finset.sum_bij (fun n _ => n - 1) ?_ ?_ ?_ ?_
          · intro n hn; simp only [mem_Icc, mem_Ico] at hn ⊢; omega
          · intro n₁ hn₁ n₂ hn₂ heq; simp only [mem_Icc] at hn₁ hn₂; omega
          · intro k hk; simp only [mem_Ico] at hk
            exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro n hn; simp only [mem_Icc] at hn
            have hsub : (n - 1 : ℕ) + 1 = n := by omega
            have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
              rw [Nat.cast_sub (by omega), Nat.cast_one]
            rw [hsub, hcast]
      _ = 1 - 1 / (b : ℝ) := by
          have h := Finset.sum_Ico_sub (f := fun k : ℕ => -(1 / (k : ℝ))) (show 1 ≤ b by omega)
          simpa [sub_neg_eq_add, add_comm, sub_eq_add_neg] using h
  rw [htele]
  have : (0 : ℝ) ≤ 1 / (b : ℝ) := by positivity
  linarith

lemma sum_inv_sq_Icc_le (K : ℕ) :
    ∑ j ∈ Finset.Icc 1 K, (1 : ℝ) / ((j : ℝ) ^ 2) ≤ 2 := by
  rcases eq_or_ne K 0 with rfl | hK
  · simp
  have h1 : (1 : ℕ) ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨le_rfl, Nat.one_le_iff_ne_zero.mpr hK⟩
  rw [← Finset.add_sum_erase _ _ h1]
  have herase : (Finset.Icc 1 K).erase 1 = Finset.Icc 2 K := by
    ext x; simp only [mem_erase, mem_Icc]; omega
  rw [herase]
  have hle : ∑ j ∈ Finset.Icc 2 K, (1 : ℝ) / ((j : ℝ) ^ 2) ≤
      ∑ j ∈ Finset.Icc 2 K, (1 : ℝ) / ((j : ℝ) * ((j : ℝ) - 1)) := by
    apply Finset.sum_le_sum
    intro j hj
    have hj2 : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).1
    have hpos : (0 : ℝ) < (j : ℝ) * ((j : ℝ) - 1) := by nlinarith
    exact one_div_le_one_div_of_le hpos (by nlinarith)
  have h2 := sum_inv_mul_pred_Icc_le K
  have hone : (1 : ℝ) / ((1 : ℕ) : ℝ) ^ 2 = 1 := by norm_num
  linarith

private lemma prod_Icc_sub_one_div (n : ℕ) (hn : 1 ≤ n) :
    ∏ m ∈ Finset.Icc 2 n, ((m : ℝ) - 1) / (m : ℝ) = 1 / (n : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hIcc : Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    have hnotmem : k + 1 ∉ Finset.Icc 2 k := by simp
    rw [hIcc, Finset.prod_insert hnotmem, ih]
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    push_cast
    field_simp
    ring

lemma totient_primorial_div_ge {W₀ : ℕ} (hW : 1 ≤ W₀) :
    (1 : ℝ) / (W₀ : ℝ) ≤ ((primorial W₀).totient : ℝ) / (primorial W₀ : ℝ) := by
  have hWpos : (0 : ℝ) < (primorial W₀ : ℝ) := by exact_mod_cast primorial_pos W₀
  have htot := Nat.totient_mul_prod_primeFactors (primorial W₀)
  have hpf := primeFactors_primorial W₀
  have htotR : ((primorial W₀).totient : ℝ) / (primorial W₀ : ℝ) =
      ∏ p ∈ W₀.primesLE, ((p : ℝ) - 1) / (p : ℝ) := by
    have hprod_pos : (0 : ℝ) < ∏ p ∈ (primorial W₀).primeFactors, (p : ℝ) :=
      Finset.prod_pos fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
    rw [← hpf, Finset.prod_div_distrib]
    rw [div_eq_div_iff hWpos.ne' hprod_pos.ne']
    have hcast := congr_arg (Nat.cast (R := ℝ)) htot
    simp only [Nat.cast_mul, Nat.cast_prod] at hcast
    rw [hcast, mul_comm (primorial W₀ : ℝ)]
    congr 1
    apply Finset.prod_congr rfl
    intro p hp
    rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le, Nat.cast_one]
  rw [htotR]
  have hsub : W₀.primesLE ⊆ Finset.Icc 2 W₀ := by
    intro p hp
    rw [Nat.mem_primesLE] at hp
    exact Finset.mem_Icc.mpr ⟨hp.2.two_le, hp.1⟩
  have hprod_le : ∏ n ∈ Finset.Icc 2 W₀, ((n : ℝ) - 1) / (n : ℝ) ≤
      ∏ p ∈ W₀.primesLE, ((p : ℝ) - 1) / (p : ℝ) := by
    have hdisj : Finset.Icc 2 W₀ = W₀.primesLE ∪ (Finset.Icc 2 W₀ \ W₀.primesLE) :=
      (Finset.union_sdiff_of_subset hsub).symm
    rw [hdisj, Finset.prod_union disjoint_sdiff_self_right]
    have h1 : 0 ≤ ∏ p ∈ W₀.primesLE, ((p : ℝ) - 1) / (p : ℝ) := by
      apply Finset.prod_nonneg
      intro p hp
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le
      have : (0 : ℝ) ≤ (p : ℝ) - 1 := by linarith
      positivity
    have h2 : ∏ n ∈ Finset.Icc 2 W₀ \ W₀.primesLE, ((n : ℝ) - 1) / (n : ℝ) ≤ 1 := by
      apply Finset.prod_le_one
      · intro n hn
        have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hn).1).1
        have : (0 : ℝ) ≤ (n : ℝ) - 1 := by linarith
        positivity
      · intro n hn
        have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hn).1).1
        rw [div_le_one (by linarith)]
        linarith
    nlinarith
  linarith [prod_Icc_sub_one_div W₀ hW]

/-! ## Coprime harmonic sums and the Selberg denominator `coprimeU(W, R)` -/

def sqfreeCoprime (W R : ℕ) : Finset ℕ :=
  (Finset.Icc 1 R).filter (fun u => Squarefree u ∧ Nat.Coprime u W)

noncomputable def coprimeU (W R : ℕ) : ℝ :=
  ∑ u ∈ sqfreeCoprime W R, (1 : ℝ) / (u.totient : ℝ)

private lemma coprime_mod_left_iff' (m W : ℕ) : Nat.Coprime (m % W) W ↔ Nat.Coprime m W := by
  simp only [Nat.coprime_iff_gcd_eq_one]
  rw [Nat.gcd_comm m W, Nat.gcd_rec W m]

lemma card_coprime_block (W t : ℕ) (hW : 1 ≤ W) :
    ((Finset.Ioc (t * W) ((t + 1) * W)).filter (fun m => Nat.Coprime m W)).card = W.totient := by
  rw [Nat.totient]
  refine Finset.card_bij (fun m _ => m % W) ?_ ?_ ?_
  · intro m hm
    simp only [mem_filter, mem_Ioc, mem_range] at hm ⊢
    refine ⟨Nat.mod_lt m hW, ?_⟩
    exact ((coprime_mod_left_iff' m W).mpr hm.2).symm
  · intro m₁ hm₁ m₂ hm₂ heq
    simp only [mem_filter, mem_Ioc] at hm₁ hm₂
    have hq₁ : m₁ = (m₁ / W) * W + m₁ % W := (Nat.div_add_mod' m₁ W).symm
    have hq₂ : m₂ = (m₂ / W) * W + m₂ % W := (Nat.div_add_mod' m₂ W).symm
    have hdiv : ∀ m, t * W < m → m ≤ (t + 1) * W →
        (m % W = 0 ∧ m / W = t + 1) ∨ (0 < m % W ∧ m / W = t) := by
      intro m hlo hhi
      by_cases h0 : m % W = 0
      · left
        refine ⟨h0, ?_⟩
        have hmul : (m / W) * W = m := by linarith [Nat.div_add_mod' m W]
        have h1 : t < m / W := by nlinarith
        have h2 : m / W ≤ t + 1 := by nlinarith
        omega
      · right
        have hpos : 0 < m % W := Nat.pos_of_ne_zero h0
        have hlt : m % W < W := Nat.mod_lt m hW
        refine ⟨hpos, ?_⟩
        have hdivmod := Nat.div_add_mod' m W
        have h1 : t ≤ m / W := by nlinarith
        have h2 : m / W < t + 1 := by nlinarith
        omega
    rcases hdiv m₁ hm₁.1.1 hm₁.1.2 with ⟨h10, h1d⟩ | ⟨h1p, h1d⟩ <;>
    rcases hdiv m₂ hm₂.1.1 hm₂.1.2 with ⟨h20, h2d⟩ | ⟨h2p, h2d⟩
    · rw [hq₁, hq₂, h10, h20, h1d, h2d]
    · omega
    · omega
    · rw [hq₁, hq₂, heq, h1d, h2d]
  · intro a ha
    simp only [mem_filter, mem_range] at ha
    rcases eq_or_ne a 0 with rfl | ha0
    · have hW1 : W = 1 := by simpa using ha.2
      refine ⟨(t + 1) * W, ?_, ?_⟩
      · simp only [mem_filter, mem_Ioc]
        exact ⟨⟨by nlinarith, le_rfl⟩, by simp [hW1]⟩
      · simp [hW1, Nat.mod_one]
    · refine ⟨t * W + a, ?_, ?_⟩
      · simp only [mem_filter, mem_Ioc]
        refine ⟨⟨by omega, by nlinarith⟩, ?_⟩
        have hmod : (t * W + a) % W = a := by
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt ha.1]
        exact (coprime_mod_left_iff' (t * W + a) W).mp (by rw [hmod]; exact ha.2.symm)
      · rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt ha.1]

lemma sum_inv_coprime_ge {W Y : ℕ} (hW : 1 ≤ W) :
    ((W.totient : ℝ) / (W : ℝ)) * (Real.log ((Y / W : ℕ) : ℝ) - 1) ≤
      ∑ m ∈ (Finset.Icc 1 Y).filter (fun m => Nat.Coprime m W), (1 : ℝ) / (m : ℝ) := by
  set Q := Y / W
  have hWpos : (0 : ℝ) < (W : ℝ) := by exact_mod_cast hW
  have htot0 : (0 : ℝ) ≤ (W.totient : ℝ) := Nat.cast_nonneg _
  rcases le_or_gt Q 1 with hQ | hQ
  · have hlog : Real.log (Q : ℝ) ≤ 0 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hQ with h0 | h1
      · simp [h0]
      · simp [h1]
    have hlhs : ((W.totient : ℝ) / (W : ℝ)) * (Real.log (Q : ℝ) - 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    exact hlhs.trans (Finset.sum_nonneg fun _ _ => by positivity)
  have hsub : (Finset.Ico 1 Q).biUnion
      (fun t => (Finset.Ioc (t * W) ((t + 1) * W)).filter (fun m => Nat.Coprime m W)) ⊆
      (Finset.Icc 1 Y).filter (fun m => Nat.Coprime m W) := by
    intro m hm
    simp only [mem_biUnion, mem_Ico, mem_filter, mem_Ioc, mem_Icc] at hm ⊢
    rcases hm with ⟨t, ⟨ht1, htQ⟩, ⟨hlo, hhi⟩, hcop⟩
    have hQW : Q * W ≤ Y := Nat.div_mul_le_self Y W
    have htW : (t + 1) * W ≤ Q * W := Nat.mul_le_mul_right W htQ
    exact ⟨⟨by nlinarith, le_trans hhi (le_trans htW hQW)⟩, hcop⟩
  have hdisj : Set.PairwiseDisjoint (Finset.Ico 1 Q : Set ℕ)
      (fun t => (Finset.Ioc (t * W) ((t + 1) * W)).filter (fun m => Nat.Coprime m W)) := by
    intro t₁ _ t₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro m hm₁ hm₂
    simp only [mem_filter, mem_Ioc] at hm₁ hm₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (t₁ + 1) * W ≤ t₂ * W := Nat.mul_le_mul_right W hlt
      omega
    · have : (t₂ + 1) * W ≤ t₁ * W := Nat.mul_le_mul_right W hgt
      omega
  have hblock : ∀ t ∈ Finset.Ico 1 Q,
      ((W.totient : ℝ) / (W : ℝ)) * (1 / ((t + 1 : ℕ) : ℝ)) ≤
      ∑ m ∈ (Finset.Ioc (t * W) ((t + 1) * W)).filter (fun m => Nat.Coprime m W),
        (1 : ℝ) / (m : ℝ) := by
    intro t _
    calc ((W.totient : ℝ) / (W : ℝ)) * (1 / ((t + 1 : ℕ) : ℝ))
        = (W.totient : ℝ) * (1 / (((t + 1) * W : ℕ) : ℝ)) := by
          push_cast; field_simp
      _ = ∑ _m ∈ (Finset.Ioc (t * W) ((t + 1) * W)).filter (fun m => Nat.Coprime m W),
            (1 : ℝ) / (((t + 1) * W : ℕ) : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, card_coprime_block W t hW]
      _ ≤ ∑ m ∈ (Finset.Ioc (t * W) ((t + 1) * W)).filter (fun m => Nat.Coprime m W),
            (1 : ℝ) / (m : ℝ) := by
          apply Finset.sum_le_sum
          intro m hm
          simp only [mem_filter, mem_Ioc] at hm
          have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
          exact one_div_le_one_div_of_le hmpos (by exact_mod_cast hm.1.2)
  have hharm : Real.log (Q : ℝ) - 1 ≤ ∑ t ∈ Finset.Ico 1 Q, (1 : ℝ) / ((t + 1 : ℕ) : ℝ) := by
    have hshift : ∑ t ∈ Finset.Ico 1 Q, (1 : ℝ) / ((t + 1 : ℕ) : ℝ) =
        (harmonic Q : ℝ) - 1 := by
      rw [harmonic_eq_sum_Icc]
      push_cast
      have h1 : (1 : ℕ) ∈ Finset.Icc 1 Q := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
      rw [← Finset.add_sum_erase _ _ h1]
      have hsum : ∑ i ∈ (Finset.Icc 1 Q).erase 1, ((i : ℝ)⁻¹) =
          ∑ t ∈ Finset.Ico 1 Q, (1 : ℝ) / ((t + 1 : ℕ) : ℝ) := by
        refine Finset.sum_bij (fun i _ => i - 1) ?_ ?_ ?_ ?_
        · intro i hi; simp only [mem_erase, mem_Icc, mem_Ico] at hi ⊢; omega
        · intro i₁ hi₁ i₂ hi₂ heq; simp only [mem_erase, mem_Icc] at hi₁ hi₂; omega
        · intro t ht; simp only [mem_Ico] at ht
          exact ⟨t + 1, Finset.mem_erase.mpr ⟨by omega, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩,
            by omega⟩
        · intro i hi; simp only [mem_erase, mem_Icc] at hi
          have hsub : i - 1 + 1 = i := by omega
          rw [hsub, one_div]
      rw [hsum]; simp
    rw [hshift]
    have hlog := log_add_one_le_harmonic Q
    have hle : Real.log (Q : ℝ) ≤ Real.log ((Q + 1 : ℕ) : ℝ) := by
      apply Real.log_le_log (by exact_mod_cast (show 0 < Q by omega))
      exact_mod_cast Nat.le_succ Q
    linarith
  calc ((W.totient : ℝ) / (W : ℝ)) * (Real.log (Q : ℝ) - 1)
      ≤ ((W.totient : ℝ) / (W : ℝ)) * ∑ t ∈ Finset.Ico 1 Q, (1 : ℝ) / ((t + 1 : ℕ) : ℝ) := by
        gcongr
    _ = ∑ t ∈ Finset.Ico 1 Q, ((W.totient : ℝ) / (W : ℝ)) * (1 / ((t + 1 : ℕ) : ℝ)) := by
        rw [Finset.mul_sum]
    _ ≤ ∑ t ∈ Finset.Ico 1 Q,
          ∑ m ∈ (Finset.Ioc (t * W) ((t + 1) * W)).filter (fun m => Nat.Coprime m W),
            (1 : ℝ) / (m : ℝ) := Finset.sum_le_sum hblock
    _ = ∑ m ∈ (Finset.Ico 1 Q).biUnion
          (fun t => (Finset.Ioc (t * W) ((t + 1) * W)).filter (fun m => Nat.Coprime m W)),
          (1 : ℝ) / (m : ℝ) := (Finset.sum_biUnion hdisj).symm
    _ ≤ ∑ m ∈ (Finset.Icc 1 Y).filter (fun m => Nat.Coprime m W), (1 : ℝ) / (m : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity

lemma sum_inv_coprime_le {W Y : ℕ} (hW : 1 ≤ W) (hY : 1 ≤ Y) :
    ∑ m ∈ (Finset.Icc 1 Y).filter (fun m => Nat.Coprime m W), (1 : ℝ) / (m : ℝ) ≤
      (1 + Real.log (W : ℝ)) + ((W.totient : ℝ) / (W : ℝ)) * (1 + Real.log (Y : ℝ)) := by
  have hWpos : (0 : ℝ) < (W : ℝ) := by exact_mod_cast hW
  set Q := Y / W
  have hcover : (Finset.Icc 1 Y).filter (fun m => Nat.Coprime m W) ⊆
      Finset.Icc 1 W ∪ (Finset.Icc 1 Q).biUnion
        (fun t => (Finset.Ioc (t * W) ((t + 1) * W)).filter (fun m => Nat.Coprime m W)) := by
    intro m hm
    simp only [mem_filter, mem_Icc, mem_union, mem_biUnion, mem_Ioc] at hm ⊢
    by_cases hmW : m ≤ W
    · left; exact ⟨hm.1.1, hmW⟩
    · right
      push Not at hmW
      let t := (m - 1) / W
      have ht1 : 1 ≤ t := Nat.div_pos (by omega) hW
      have htQ : t ≤ Q := by
        dsimp [t, Q]
        exact Nat.div_le_div_right (by omega)
      have hdm := Nat.div_add_mod' (m - 1) W
      have hrem := Nat.mod_lt (m - 1) hW
      have hm1 : m - 1 + 1 = m := Nat.sub_add_cancel hm.1.1
      have hlo : t * W < m := by
        dsimp [t]; omega
      have hhi : m ≤ (t + 1) * W := by
        dsimp [t]
        have : ((m - 1) / W + 1) * W = (m - 1) / W * W + W := by ring
        omega
      exact ⟨t, ⟨ht1, htQ⟩, ⟨hlo, hhi⟩, hm.2⟩
  have hfirst : ∑ m ∈ Finset.Icc 1 W, (1 : ℝ) / (m : ℝ) ≤ 1 + Real.log (W : ℝ) := by
    have hharm : ∑ m ∈ Finset.Icc 1 W, (1 : ℝ) / (m : ℝ) = (harmonic W : ℝ) := by
      rw [harmonic_eq_sum_Icc]; push_cast; simp [one_div]
    rw [hharm]
    exact harmonic_le_one_add_log W
  have hrest : ∑ t ∈ Finset.Icc 1 Q,
      ∑ m ∈ (Finset.Ioc (t * W) ((t + 1) * W)).filter (fun m => Nat.Coprime m W),
        (1 : ℝ) / (m : ℝ) ≤
      ((W.totient : ℝ) / (W : ℝ)) * (1 + Real.log (Y : ℝ)) := by
    have hblock : ∀ t ∈ Finset.Icc 1 Q,
        ∑ m ∈ (Finset.Ioc (t * W) ((t + 1) * W)).filter (fun m => Nat.Coprime m W),
          (1 : ℝ) / (m : ℝ) ≤
        ((W.totient : ℝ) / (W : ℝ)) * (1 / (t : ℝ)) := by
      intro t ht
      have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
      calc ∑ m ∈ (Finset.Ioc (t * W) ((t + 1) * W)).filter (fun m => Nat.Coprime m W),
              (1 : ℝ) / (m : ℝ)
          ≤ ∑ _m ∈ (Finset.Ioc (t * W) ((t + 1) * W)).filter (fun m => Nat.Coprime m W),
              (1 : ℝ) / ((t * W : ℕ) : ℝ) := by
            apply Finset.sum_le_sum
            intro m hm
            simp only [mem_filter, mem_Ioc] at hm
            have htWpos : (0 : ℝ) < ((t * W : ℕ) : ℝ) := by
              exact_mod_cast (show 0 < t * W by positivity)
            exact one_div_le_one_div_of_le htWpos (by exact_mod_cast hm.1.1.le)
        _ = (W.totient : ℝ) * (1 / ((t * W : ℕ) : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul, card_coprime_block W t hW]
        _ = ((W.totient : ℝ) / (W : ℝ)) * (1 / (t : ℝ)) := by
            push_cast; field_simp
    have hsumQ : ∑ t ∈ Finset.Icc 1 Q, (1 : ℝ) / (t : ℝ) ≤ 1 + Real.log (Y : ℝ) := by
      have hharm : ∑ t ∈ Finset.Icc 1 Q, (1 : ℝ) / (t : ℝ) = (harmonic Q : ℝ) := by
        rw [harmonic_eq_sum_Icc]; push_cast; simp [one_div]
      rw [hharm]
      rcases eq_or_ne Q 0 with hQ0 | hQ0
      · rw [hQ0]; simp
        linarith [Real.log_nonneg (show (1 : ℝ) ≤ (Y : ℝ) by exact_mod_cast hY)]
      · calc (harmonic Q : ℝ) ≤ 1 + Real.log (Q : ℝ) := harmonic_le_one_add_log Q
          _ ≤ 1 + Real.log (Y : ℝ) := add_le_add_right
              (Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hQ0)
                (by exact_mod_cast Nat.div_le_self Y W)) 1
    calc ∑ t ∈ Finset.Icc 1 Q,
          ∑ m ∈ (Finset.Ioc (t * W) ((t + 1) * W)).filter (fun m => Nat.Coprime m W),
            (1 : ℝ) / (m : ℝ)
        ≤ ∑ t ∈ Finset.Icc 1 Q, ((W.totient : ℝ) / (W : ℝ)) * (1 / (t : ℝ)) :=
          Finset.sum_le_sum hblock
      _ = ((W.totient : ℝ) / (W : ℝ)) * ∑ t ∈ Finset.Icc 1 Q, (1 : ℝ) / (t : ℝ) := by
          rw [Finset.mul_sum]
      _ ≤ ((W.totient : ℝ) / (W : ℝ)) * (1 + Real.log (Y : ℝ)) :=
          mul_le_mul_of_nonneg_left hsumQ (by positivity)
  calc ∑ m ∈ (Finset.Icc 1 Y).filter (fun m => Nat.Coprime m W), (1 : ℝ) / (m : ℝ)
      ≤ ∑ m ∈ Finset.Icc 1 W ∪ (Finset.Icc 1 Q).biUnion
          (fun t => (Finset.Ioc (t * W) ((t + 1) * W)).filter (fun m => Nat.Coprime m W)),
          (1 : ℝ) / (m : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hcover fun _ _ _ => by positivity
    _ ≤ (∑ m ∈ Finset.Icc 1 W, (1 : ℝ) / (m : ℝ)) +
        ∑ m ∈ (Finset.Icc 1 Q).biUnion
          (fun t => (Finset.Ioc (t * W) ((t + 1) * W)).filter (fun m => Nat.Coprime m W)),
          (1 : ℝ) / (m : ℝ) := sum_union_le_of_nonneg fun _ _ => by positivity
    _ ≤ (∑ m ∈ Finset.Icc 1 W, (1 : ℝ) / (m : ℝ)) +
        ∑ t ∈ Finset.Icc 1 Q,
          ∑ m ∈ (Finset.Ioc (t * W) ((t + 1) * W)).filter (fun m => Nat.Coprime m W),
            (1 : ℝ) / (m : ℝ) := by
        gcongr
        exact sum_biUnion_le_of_nonneg fun _ _ _ _ => by positivity
    _ ≤ (1 + Real.log (W : ℝ)) + ((W.totient : ℝ) / (W : ℝ)) * (1 + Real.log (Y : ℝ)) := by
        linarith

lemma squarefree_prod_primes {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    Squarefree (∏ p ∈ S, p) := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons p s hp ih =>
    rw [Finset.prod_cons]
    have hp_prime : p.Prime := hS p (Finset.mem_cons_self p s)
    have hs_prime : ∀ q ∈ s, q.Prime := fun q hq => hS q (Finset.mem_cons_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      exact (hp_prime.coprime_iff_not_dvd).mpr fun hdvd =>
        hp ((Nat.prime_dvd_prime_iff_eq hp_prime (hs_prime q hq)).mp hdvd ▸ hq)
    exact (Nat.squarefree_mul hcop).mpr ⟨hp_prime.squarefree, ih hs_prime⟩

lemma prod_primeFactors_eq_self_of_squarefree {u : ℕ} (hu : Squarefree u) :
    ∏ p ∈ u.primeFactors, p = u := by
  have hu0 : u ≠ 0 := hu.ne_zero
  calc ∏ p ∈ u.primeFactors, p
      = ∏ p ∈ u.primeFactors, p ^ (u.factorization p) := by
        apply Finset.prod_congr rfl
        intro p hp
        have hpos : 1 ≤ u.factorization p :=
          Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization u ▸ hp))
        have hle : u.factorization p ≤ 1 := by
          by_contra hgt
          push Not at hgt
          have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
          have hdvd : p ^ 2 ∣ u := (hp_prime.pow_dvd_iff_le_factorization hu0).mpr hgt
          have hunit : IsUnit p := hu p (by simpa [sq] using hdvd)
          exact hp_prime.ne_one (Nat.isUnit_iff.mp hunit)
        have heq : u.factorization p = 1 := le_antisymm hle hpos
        rw [heq, pow_one]
    _ = u := Nat.prod_factorization_pow_eq_self hu0

lemma totient_eq_prod_sub_one_of_squarefree {u : ℕ} (hu : Squarefree u) :
    u.totient = ∏ p ∈ u.primeFactors, (p - 1) := by
  have h1 := Nat.totient_mul_prod_primeFactors u
  rw [prod_primeFactors_eq_self_of_squarefree hu] at h1
  exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hu.ne_zero) (by linarith)

lemma primeFactors_prod_primes {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, p).primeFactors = S := by
  ext q
  rw [Nat.mem_primeFactors]
  constructor
  · rintro ⟨hq, hdvd, _⟩
    obtain ⟨p, hpS, hqp⟩ := (hq.prime.dvd_finsetProd_iff _).mp hdvd
    rwa [(Nat.prime_dvd_prime_iff_eq hq (hS p hpS)).mp hqp]
  · intro hqS
    refine ⟨hS q hqS, Finset.dvd_prod_of_mem _ hqS, ?_⟩
    exact Finset.prod_ne_zero_iff.mpr fun p hp => (hS p hp).ne_zero

lemma sum_inv_coprime_le_coprimeU (W Y : ℕ) :
    ∑ m ∈ (Finset.Icc 1 Y).filter (fun m => Nat.Coprime m W), (1 : ℝ) / (m : ℝ) ≤
      coprimeU W Y := by
  let rad : ℕ → ℕ := fun m => ∏ p ∈ m.primeFactors, p
  have hmaps : ∀ m ∈ (Finset.Icc 1 Y).filter (fun m => Nat.Coprime m W),
      rad m ∈ sqfreeCoprime W Y := by
    intro m hm
    simp only [mem_filter, mem_Icc, sqfreeCoprime] at hm ⊢
    have hm0 : m ≠ 0 := by omega
    have hdvd : rad m ∣ m := Nat.prod_primeFactors_dvd m
    have hrad_pos : 1 ≤ rad m :=
      Nat.one_le_iff_ne_zero.mpr (ne_zero_of_dvd_ne_zero hm0 hdvd)
    have hrad_le : rad m ≤ Y := le_trans (Nat.le_of_dvd (by omega) hdvd) hm.1.2
    have hsq : Squarefree (rad m) := squarefree_prod_primes fun p hp => Nat.prime_of_mem_primeFactors hp
    have hcop : Nat.Coprime (rad m) W := hm.2.coprime_dvd_left hdvd
    exact ⟨⟨hrad_pos, hrad_le⟩, hsq, hcop⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  unfold coprimeU
  apply Finset.sum_le_sum
  intro u hu
  have hu_mem := hu
  simp only [sqfreeCoprime, mem_filter, mem_Icc] at hu_mem
  have hu_sq : Squarefree u := hu_mem.2.1
  let F := ((Finset.Icc 1 Y).filter (fun m => Nat.Coprime m W)).filter (fun m => rad m = u)
  let E : Finset (∀ _p : u.primeFactors, ℕ) :=
    Fintype.piFinset (fun _ : u.primeFactors => Finset.Icc 1 Y)
  have hF_le : ∑ m ∈ F, (1 : ℝ) / (m : ℝ) ≤
      ∑ f ∈ E, ∏ p : u.primeFactors, ((1 : ℝ) / (p.1 : ℝ)) ^ (f p) := by
    refine sum_le_sum_of_maps_to_injOn (fun m (p : u.primeFactors) => m.factorization p.1)
      ?_ ?_ ?_ ?_
    · intro m hm
      simp only [F, mem_filter, mem_Icc] at hm
      have hpf : m.primeFactors = u.primeFactors := by
        rw [← hm.2]
        exact (primeFactors_prod_primes fun p hp => Nat.prime_of_mem_primeFactors hp).symm
      rw [Fintype.mem_piFinset]
      intro p
      have hp_m : p.1 ∈ m.primeFactors := by rw [hpf]; exact p.2
      have hpos : 1 ≤ m.factorization p.1 :=
        Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization]))
      have hp2 : 2 ≤ p.1 := (Nat.prime_of_mem_primeFactors hp_m).two_le
      have hpow : 2 ^ (m.factorization p.1) ≤ m := by
        calc 2 ^ (m.factorization p.1)
            ≤ p.1 ^ (m.factorization p.1) := Nat.pow_le_pow_left hp2 _
          _ ≤ m := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd m p.1)
      have hle : m.factorization p.1 ≤ Y := by
        have hlt : m.factorization p.1 < 2 ^ (m.factorization p.1) := Nat.lt_two_pow_self
        omega
      exact Finset.mem_Icc.mpr ⟨hpos, hle⟩
    · intro m₁ hm₁ m₂ hm₂ heq
      rw [Finset.mem_coe] at hm₁ hm₂
      simp only [F, mem_filter, mem_Icc] at hm₁ hm₂
      have hm₁0 : m₁ ≠ 0 := by omega
      have hm₂0 : m₂ ≠ 0 := by omega
      have hpf₁ : m₁.primeFactors = u.primeFactors := by
        rw [← hm₁.2]
        exact (primeFactors_prod_primes fun p hp => Nat.prime_of_mem_primeFactors hp).symm
      have hpf₂ : m₂.primeFactors = u.primeFactors := by
        rw [← hm₂.2]
        exact (primeFactors_prod_primes fun p hp => Nat.prime_of_mem_primeFactors hp).symm
      rw [← Nat.prod_factorization_pow_eq_self hm₁0, ← Nat.prod_factorization_pow_eq_self hm₂0]
      simp only [Finsupp.prod, Nat.support_factorization, hpf₁, hpf₂]
      apply Finset.prod_congr rfl
      intro p hp
      have := congr_fun heq ⟨p, hp⟩
      dsimp at this
      rw [this]
    · intro f _
      exact Finset.prod_nonneg fun _ _ => by positivity
    · intro m hm
      simp only [F, mem_filter, mem_Icc] at hm
      have hm0 : m ≠ 0 := by omega
      have hpf : m.primeFactors = u.primeFactors := by
        rw [← hm.2]
        exact (primeFactors_prod_primes fun p hp => Nat.prime_of_mem_primeFactors hp).symm
      have hprod : (m : ℝ) = ∏ p : u.primeFactors, (p.1 : ℝ) ^ (m.factorization p.1) := by
        have hnat : m = ∏ p ∈ u.primeFactors, p ^ (m.factorization p) := by
          conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hm0]
          simp only [Finsupp.prod, Nat.support_factorization, hpf]
        conv_lhs => rw [hnat]
        rw [← Finset.prod_attach]
        push_cast
        rfl
      rw [hprod, one_div, ← Finset.prod_inv_distrib]
      apply le_of_eq
      apply Finset.prod_congr rfl
      intro p _
      rw [one_div, inv_pow]
  have hE_eq : ∑ f ∈ E, ∏ p : u.primeFactors, ((1 : ℝ) / (p.1 : ℝ)) ^ (f p) =
      ∏ p : u.primeFactors, ∑ e ∈ Finset.Icc 1 Y, ((1 : ℝ) / (p.1 : ℝ)) ^ e := by
    dsimp [E]
    exact (Finset.prod_univ_sum (t := fun _ : u.primeFactors => Finset.Icc 1 Y)
      (f := fun p e => ((1 : ℝ) / (p.1 : ℝ)) ^ e)).symm
  have hgeom : ∀ p : u.primeFactors,
      ∑ e ∈ Finset.Icc 1 Y, ((1 : ℝ) / (p.1 : ℝ)) ^ e ≤ (1 : ℝ) / ((p.1 : ℝ) - 1) := by
    intro p
    have hp2 : (2 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors p.2).two_le
    set r : ℝ := 1 / (p.1 : ℝ)
    have hr0 : 0 ≤ r := by positivity
    have hr1 : r < 1 := by
      dsimp [r]; rw [div_lt_one (by linarith)]; linarith
    have hsum : ∑ e ∈ Finset.Icc 1 Y, r ^ e = r * (1 - r ^ Y) / (1 - r) := by
      have hshift : ∑ e ∈ Finset.Icc 1 Y, r ^ e = ∑ j ∈ Finset.range Y, r ^ (j + 1) := by
        refine Finset.sum_bij (fun e _ => e - 1) ?_ ?_ ?_ ?_
        · intro e he; simp only [mem_Icc, mem_range] at he ⊢; omega
        · intro e₁ he₁ e₂ he₂ heq; simp only [mem_Icc] at he₁ he₂; omega
        · intro j hj; simp only [mem_range] at hj
          exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro e he; simp only [mem_Icc] at he
          have : e - 1 + 1 = e := by omega
          rw [this]
      rw [hshift]
      simp_rw [pow_succ']
      rw [← Finset.mul_sum, geom_sum_eq hr1.ne]
      have hne1 : r - 1 ≠ 0 := by linarith
      have hne2 : 1 - r ≠ 0 := by linarith
      field_simp
      ring
    rw [hsum]
    have h1r : 1 - r = ((p.1 : ℝ) - 1) / (p.1 : ℝ) := by
      dsimp [r]; field_simp
    have hnum : r * (1 - r ^ Y) ≤ r := by
      have : 0 ≤ r ^ Y := pow_nonneg hr0 Y
      nlinarith
    calc r * (1 - r ^ Y) / (1 - r) ≤ r / (1 - r) :=
          div_le_div_of_nonneg_right hnum (by linarith)
      _ = 1 / ((p.1 : ℝ) - 1) := by
          rw [h1r]; dsimp [r]; field_simp
  calc ∑ m ∈ F, (1 : ℝ) / (m : ℝ)
      ≤ ∏ p : u.primeFactors, ∑ e ∈ Finset.Icc 1 Y, ((1 : ℝ) / (p.1 : ℝ)) ^ e := by
        rw [← hE_eq]; exact hF_le
    _ ≤ ∏ p : u.primeFactors, (1 : ℝ) / ((p.1 : ℝ) - 1) := by
        apply Finset.prod_le_prod
        · intro _ _; exact Finset.sum_nonneg fun _ _ => by positivity
        · intro p _; exact hgeom p
    _ = (1 : ℝ) / (u.totient : ℝ) := by
        rw [totient_eq_prod_sub_one_of_squarefree hu_sq]
        rw [Finset.prod_div_distrib, Finset.prod_const_one]
        congr 1
        rw [← Finset.prod_attach (s := u.primeFactors)]
        push_cast
        apply Finset.prod_congr rfl
        intro p _
        rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors p.2).one_le, Nat.cast_one]

lemma inv_totient_eq_sum_divisors_of_squarefree {u : ℕ} (hu : Squarefree u) :
    (1 : ℝ) / (u.totient : ℝ) =
      ∑ d ∈ u.divisors, (1 : ℝ) / ((d : ℝ) * (d.totient : ℝ) * ((u / d : ℕ) : ℝ)) := by
  have hu0 : u ≠ 0 := hu.ne_zero
  have hupos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hu0
  have hstep : (u : ℝ) / (u.totient : ℝ) = ∑ d ∈ u.divisors, (1 : ℝ) / (d.totient : ℝ) := by
    have hprod1 : (u : ℝ) / (u.totient : ℝ) =
        ∏ p ∈ u.primeFactors, (1 + (1 : ℝ) / ((p : ℝ) - 1)) := by
      have hu_eq : (u : ℝ) = ∏ p ∈ u.primeFactors, (p : ℝ) := by
        simpa only [Nat.cast_prod] using
          congr_arg (Nat.cast (R := ℝ)) (prod_primeFactors_eq_self_of_squarefree hu).symm
      have htot_eq : (u.totient : ℝ) = ∏ p ∈ u.primeFactors, ((p : ℝ) - 1) := by
        have h1 : (u.totient : ℝ) = ∏ p ∈ u.primeFactors, ((p - 1 : ℕ) : ℝ) := by
          simpa only [Nat.cast_prod] using
            congr_arg (Nat.cast (R := ℝ)) (totient_eq_prod_sub_one_of_squarefree hu)
        rw [h1]
        apply Finset.prod_congr rfl
        intro p hp
        rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le, Nat.cast_one]
      rw [hu_eq, htot_eq, ← Finset.prod_div_distrib]
      apply Finset.prod_congr rfl
      intro p hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      have hne : (p : ℝ) - 1 ≠ 0 := by linarith
      field_simp; ring
    rw [hprod1, Finset.prod_one_add]
    refine Finset.sum_bij (fun S _ => ∏ p ∈ S, p) ?_ ?_ ?_ ?_
    · intro S hS
      rw [Finset.mem_powerset] at hS
      rw [Nat.mem_divisors]
      refine ⟨?_, hu0⟩
      conv_rhs => rw [← prod_primeFactors_eq_self_of_squarefree hu]
      exact Finset.prod_dvd_prod_of_subset _ _ _ hS
    · intro S₁ hS₁ S₂ hS₂ heq
      rw [Finset.mem_powerset] at hS₁ hS₂
      have h1 := primeFactors_prod_primes (fun p hp => Nat.prime_of_mem_primeFactors (hS₁ hp))
      have h2 := primeFactors_prod_primes (fun p hp => Nat.prime_of_mem_primeFactors (hS₂ hp))
      rw [← h1, ← h2, heq]
    · intro d hd
      rw [Nat.mem_divisors] at hd
      have hd_sq : Squarefree d := hu.squarefree_of_dvd hd.1
      refine ⟨d.primeFactors, Finset.mem_powerset.mpr (Nat.primeFactors_mono hd.1 hu0), ?_⟩
      exact prod_primeFactors_eq_self_of_squarefree hd_sq
    · intro S hS
      rw [Finset.mem_powerset] at hS
      have hS_prime : ∀ p ∈ S, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hS hp)
      have hsq : Squarefree (∏ p ∈ S, p) := squarefree_prod_primes hS_prime
      rw [totient_eq_prod_sub_one_of_squarefree hsq, primeFactors_prod_primes hS_prime]
      rw [Finset.prod_div_distrib, Finset.prod_const_one]
      congr 1
      push_cast
      apply Finset.prod_congr rfl
      intro p hp
      rw [Nat.cast_sub (hS_prime p hp).one_le, Nat.cast_one]
  have hdiv := congr_arg (fun x => x / (u : ℝ)) hstep
  rw [div_div, mul_comm (u.totient : ℝ) (u : ℝ), ← div_div, div_self hupos.ne',
      Finset.sum_div] at hdiv
  rw [hdiv]
  apply Finset.sum_congr rfl
  intro d hd
  have hdvd : d ∣ u := (Nat.mem_divisors.mp hd).1
  have hmul : (u : ℝ) = (d : ℝ) * ((u / d : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mul_div_cancel' hdvd).symm
  rw [hmul]
  ring

lemma sum_inv_mul_totient_sqfree_le_three (W R : ℕ) :
    ∑ d ∈ sqfreeCoprime W R, (1 : ℝ) / ((d : ℝ) * (d.totient : ℝ)) ≤ 3 := by
  let P := (Finset.Icc 2 R).filter Nat.Prime
  have hle_pow : ∑ d ∈ sqfreeCoprime W R, (1 : ℝ) / ((d : ℝ) * (d.totient : ℝ)) ≤
      ∑ S ∈ P.powerset, ∏ p ∈ S, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
    refine sum_le_sum_of_maps_to_injOn (fun d => d.primeFactors) ?_ ?_ ?_ ?_
    · intro d hd
      simp only [sqfreeCoprime, mem_filter, mem_Icc] at hd
      rw [Finset.mem_powerset]
      intro p hp
      have hp_prime := Nat.prime_of_mem_primeFactors hp
      have hp_le : p ≤ R := le_trans (Nat.le_of_mem_primeFactors hp) hd.1.2
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_prime.two_le, hp_le⟩, hp_prime⟩
    · intro d₁ hd₁ d₂ hd₂ heq
      rw [Finset.mem_coe] at hd₁ hd₂
      dsimp at heq
      have hsq₁ : Squarefree d₁ := (Finset.mem_filter.mp hd₁).2.1
      have hsq₂ : Squarefree d₂ := (Finset.mem_filter.mp hd₂).2.1
      rw [← prod_primeFactors_eq_self_of_squarefree hsq₁,
          ← prod_primeFactors_eq_self_of_squarefree hsq₂, heq]
    · intro S hS
      apply Finset.prod_nonneg
      intro p hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast (Finset.mem_filter.mp (Finset.mem_powerset.mp hS hp)).2.two_le
      have : (0 : ℝ) ≤ (p : ℝ) - 1 := by linarith
      positivity
    · intro d hd
      have hsq : Squarefree d := (Finset.mem_filter.mp hd).2.1
      have hd_eq : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) := by
        simpa only [Nat.cast_prod] using
          congr_arg (Nat.cast (R := ℝ)) (prod_primeFactors_eq_self_of_squarefree hsq).symm
      have htot_eq : (d.totient : ℝ) = ∏ p ∈ d.primeFactors, ((p : ℝ) - 1) := by
        have h1 : (d.totient : ℝ) = ∏ p ∈ d.primeFactors, ((p - 1 : ℕ) : ℝ) := by
          simpa only [Nat.cast_prod] using
            congr_arg (Nat.cast (R := ℝ)) (totient_eq_prod_sub_one_of_squarefree hsq)
        rw [h1]
        apply Finset.prod_congr rfl
        intro p hp
        rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le, Nat.cast_one]
      rw [hd_eq, htot_eq, ← Finset.prod_mul_distrib, one_div, ← Finset.prod_inv_distrib]
      apply le_of_eq
      apply Finset.prod_congr rfl
      intro p _
      rw [one_div]
  calc ∑ d ∈ sqfreeCoprime W R, (1 : ℝ) / ((d : ℝ) * (d.totient : ℝ))
      ≤ ∑ S ∈ P.powerset, ∏ p ∈ S, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := hle_pow
    _ = ∏ p ∈ P, (1 + (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := (Finset.prod_one_add _).symm
    _ ≤ ∏ p ∈ P, Real.exp ((1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by
        apply Finset.prod_le_prod
        · intro p hp
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
          have : (0 : ℝ) ≤ (p : ℝ) - 1 := by linarith
          positivity
        · intro p _
          linarith [Real.add_one_le_exp ((1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)))]
    _ = Real.exp (∑ p ∈ P, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp 1 := by
        apply Real.exp_le_exp.mpr
        calc ∑ p ∈ P, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))
            ≤ ∑ n ∈ Finset.Icc 2 R, (1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) := by
              apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              intro n hn _
              have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
              have : (0 : ℝ) ≤ (n : ℝ) - 1 := by linarith
              positivity
          _ ≤ 1 := sum_inv_mul_pred_Icc_le R
    _ ≤ 3 := by linarith [Real.exp_one_lt_d9]

lemma coprimeU_le_three_mul_sum_inv_coprime (W R : ℕ) :
    coprimeU W R ≤
      3 * ∑ m ∈ (Finset.Icc 1 R).filter (fun m => Nat.Coprime m W), (1 : ℝ) / (m : ℝ) := by
  have h1 : coprimeU W R =
      ∑ u ∈ sqfreeCoprime W R,
        ∑ d ∈ u.divisors, (1 : ℝ) / ((d : ℝ) * (d.totient : ℝ) * ((u / d : ℕ) : ℝ)) := by
    unfold coprimeU
    apply Finset.sum_congr rfl
    intro u hu
    exact inv_totient_eq_sum_divisors_of_squarefree (Finset.mem_filter.mp hu).2.1
  rw [h1, Finset.sum_sigma']
  let S := (sqfreeCoprime W R).sigma (fun u => u.divisors)
  let T := sqfreeCoprime W R ×ˢ (Finset.Icc 1 R).filter (fun m => Nat.Coprime m W)
  have hle : ∑ x ∈ S, (1 : ℝ) / ((x.2 : ℝ) * (x.2.totient : ℝ) * ((x.1 / x.2 : ℕ) : ℝ)) ≤
      ∑ y ∈ T, ((1 : ℝ) / ((y.1 : ℝ) * (y.1.totient : ℝ))) * ((1 : ℝ) / (y.2 : ℝ)) := by
    refine sum_le_sum_of_maps_to_injOn (fun x => (x.2, x.1 / x.2)) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [S, Finset.mem_sigma, sqfreeCoprime, mem_filter, mem_Icc, Nat.mem_divisors] at hx
      rcases hx with ⟨⟨⟨hu1, huR⟩, husq, hucop⟩, hdvd, hu0⟩
      have hd_pos : 1 ≤ x.2 := Nat.pos_of_dvd_of_pos hdvd (by omega)
      have hd_le : x.2 ≤ R := le_trans (Nat.le_of_dvd (by omega) hdvd) huR
      have hm_dvd : x.1 / x.2 ∣ x.1 := Nat.div_dvd_of_dvd hdvd
      have hm_pos : 1 ≤ x.1 / x.2 := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hd_pos
      have hm_le : x.1 / x.2 ≤ R := le_trans (Nat.div_le_self x.1 x.2) huR
      simp only [T, Finset.mem_product, sqfreeCoprime, mem_filter, mem_Icc]
      exact ⟨⟨⟨hd_pos, hd_le⟩, husq.squarefree_of_dvd hdvd, hucop.coprime_dvd_left hdvd⟩,
             ⟨hm_pos, hm_le⟩, hucop.coprime_dvd_left hm_dvd⟩
    · intro x₁ hx₁ x₂ hx₂ heq
      rw [Finset.mem_coe] at hx₁ hx₂
      simp only [S, Finset.mem_sigma, Nat.mem_divisors] at hx₁ hx₂
      have h2 : x₁.2 = x₂.2 := congr_arg Prod.fst heq
      have hq : x₁.1 / x₁.2 = x₂.1 / x₂.2 := congr_arg Prod.snd heq
      have h1 : x₁.1 = x₂.1 := by
        calc x₁.1 = x₁.2 * (x₁.1 / x₁.2) := (Nat.mul_div_cancel' hx₁.2.1).symm
          _ = x₂.2 * (x₂.1 / x₂.2) := by rw [hq, h2]
          _ = x₂.1 := Nat.mul_div_cancel' hx₂.2.1
      exact Sigma.ext h1 (heq_of_eq h2)
    · intro y _; positivity
    · intro x _; apply le_of_eq; ring
  have hprod : ∑ y ∈ T, ((1 : ℝ) / ((y.1 : ℝ) * (y.1.totient : ℝ))) * ((1 : ℝ) / (y.2 : ℝ)) =
      (∑ d ∈ sqfreeCoprime W R, (1 : ℝ) / ((d : ℝ) * (d.totient : ℝ))) *
      (∑ m ∈ (Finset.Icc 1 R).filter (fun m => Nat.Coprime m W), (1 : ℝ) / (m : ℝ)) := by
    dsimp [T]
    rw [Finset.sum_product]
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul]
  rw [hprod] at hle
  calc ∑ x ∈ S, (1 : ℝ) / ((x.2 : ℝ) * (x.2.totient : ℝ) * ((x.1 / x.2 : ℕ) : ℝ))
      ≤ (∑ d ∈ sqfreeCoprime W R, (1 : ℝ) / ((d : ℝ) * (d.totient : ℝ))) *
        (∑ m ∈ (Finset.Icc 1 R).filter (fun m => Nat.Coprime m W), (1 : ℝ) / (m : ℝ)) := hle
    _ ≤ 3 * ∑ m ∈ (Finset.Icc 1 R).filter (fun m => Nat.Coprime m W), (1 : ℝ) / (m : ℝ) :=
        mul_le_mul_of_nonneg_right (sum_inv_mul_totient_sqfree_le_three W R)
          (Finset.sum_nonneg fun _ _ => by positivity)

/-! ## Combinatorial, prime-factor, and CRT counting helpers -/

lemma factorial_mul_sum_powersetCard_prod_le {α : Type*} [DecidableEq α]
    (P : Finset α) (f : α → ℝ) (hf : ∀ a ∈ P, 0 ≤ f a) (k : ℕ) :
    (k.factorial : ℝ) * ∑ S ∈ P.powersetCard k, ∏ a ∈ S, f a ≤ (∑ a ∈ P, f a) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : ((k + 1 : ℕ) : ℝ) * ∑ S ∈ P.powersetCard (k + 1), ∏ a ∈ S, f a =
        ∑ a ∈ P, f a * ∑ T ∈ (P.erase a).powersetCard k, ∏ b ∈ T, f b := by
      have hcard : ∀ S ∈ P.powersetCard (k + 1),
          ((k + 1 : ℕ) : ℝ) * ∏ b ∈ S, f b =
          ∑ a ∈ S, f a * ∏ b ∈ S.erase a, f b := by
        intro S hS
        have hScard : S.card = k + 1 := (Finset.mem_powersetCard.mp hS).2
        rw [← hScard, ← nsmul_eq_mul, ← Finset.sum_const]
        apply Finset.sum_congr rfl
        intro a ha
        exact (Finset.mul_prod_erase S f ha).symm
      rw [Finset.mul_sum]
      calc ∑ S ∈ P.powersetCard (k + 1), ((k + 1 : ℕ) : ℝ) * ∏ b ∈ S, f b
          = ∑ S ∈ P.powersetCard (k + 1), ∑ a ∈ S, f a * ∏ b ∈ S.erase a, f b :=
            Finset.sum_congr rfl hcard
        _ = ∑ x ∈ (P.powersetCard (k + 1)).sigma (fun S => S),
              f x.2 * ∏ b ∈ x.1.erase x.2, f b :=
            Finset.sum_sigma' (P.powersetCard (k + 1)) (fun S => S)
              (fun S a => f a * ∏ b ∈ S.erase a, f b)
        _ = ∑ y ∈ P.sigma (fun a => (P.erase a).powersetCard k),
              f y.1 * ∏ b ∈ y.2, f b := by
            refine Finset.sum_bij (fun x _ => ⟨x.2, x.1.erase x.2⟩) ?_ ?_ ?_ ?_
            · intro x hx
              simp only [Finset.mem_sigma, Finset.mem_powersetCard] at hx ⊢
              refine ⟨hx.1.1 hx.2, ?_, ?_⟩
              · intro b hb
                simp only [Finset.mem_erase] at hb ⊢
                exact ⟨hb.1, hx.1.1 hb.2⟩
              · rw [Finset.card_erase_of_mem hx.2, hx.1.2]; simp
            · intro x₁ hx₁ x₂ hx₂ heq
              simp only [Finset.mem_sigma] at hx₁ hx₂
              have ha : x₁.2 = x₂.2 := congr_arg Sigma.fst heq
              have hT : x₁.1.erase x₁.2 = x₂.1.erase x₂.2 := by
                have := congr_arg Sigma.snd heq; simpa using this
              have hS : x₁.1 = x₂.1 := by
                rw [← Finset.insert_erase hx₁.2, ← Finset.insert_erase hx₂.2, hT, ha]
              exact Sigma.ext hS (heq_of_eq ha)
            · intro y hy
              simp only [Finset.mem_sigma, Finset.mem_powersetCard] at hy
              have hnot : y.1 ∉ y.2 := fun h => (Finset.mem_erase.mp (hy.2.1 h)).1 rfl
              refine ⟨⟨insert y.1 y.2, y.1⟩, ?_, ?_⟩
              · simp only [Finset.mem_sigma, Finset.mem_powersetCard]
                refine ⟨⟨?_, ?_⟩, Finset.mem_insert_self _ _⟩
                · intro b hb
                  rcases Finset.mem_insert.mp hb with rfl | hb'
                  · exact hy.1
                  · exact (Finset.mem_erase.mp (hy.2.1 hb')).2
                · rw [Finset.card_insert_of_notMem hnot, hy.2.2]
              · simp only [Finset.erase_insert hnot]
            · intro _ _; rfl
        _ = ∑ a ∈ P, f a * ∑ T ∈ (P.erase a).powersetCard k, ∏ b ∈ T, f b := by
            rw [← Finset.sum_sigma' P (fun a => (P.erase a).powersetCard k)
              (fun a T => f a * ∏ b ∈ T, f b)]
            apply Finset.sum_congr rfl
            intro a _
            rw [Finset.mul_sum]
    have hfac : ((k + 1).factorial : ℝ) = (k.factorial : ℝ) * ((k + 1 : ℕ) : ℝ) := by
      rw [Nat.factorial_succ, mul_comm]; push_cast; rfl
    rw [hfac, mul_assoc, hstep]
    have hle : ∑ a ∈ P, f a * ∑ T ∈ (P.erase a).powersetCard k, ∏ b ∈ T, f b ≤
        (∑ a ∈ P, f a) * ∑ T ∈ P.powersetCard k, ∏ b ∈ T, f b := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro a ha
      refine mul_le_mul_of_nonneg_left ?_ (hf a ha)
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro T hT
        rw [Finset.mem_powersetCard] at hT ⊢
        exact ⟨hT.1.trans (Finset.erase_subset a P), hT.2⟩
      · intro T hT _
        exact Finset.prod_nonneg fun b hb => hf b ((Finset.mem_powersetCard.mp hT).1 hb)
    calc (k.factorial : ℝ) * ∑ a ∈ P, f a * ∑ T ∈ (P.erase a).powersetCard k, ∏ b ∈ T, f b
        ≤ (k.factorial : ℝ) * ((∑ a ∈ P, f a) * ∑ T ∈ P.powersetCard k, ∏ b ∈ T, f b) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = (∑ a ∈ P, f a) * ((k.factorial : ℝ) * ∑ T ∈ P.powersetCard k, ∏ b ∈ T, f b) := by ring
      _ ≤ (∑ a ∈ P, f a) * (∑ a ∈ P, f a) ^ k :=
          mul_le_mul_of_nonneg_left ih (Finset.sum_nonneg hf)
      _ = (∑ a ∈ P, f a) ^ (k + 1) := by rw [pow_succ']

lemma omega_gt_pow_two_le {m B f : ℕ} (hm : 1 ≤ m) (hmB : m ≤ 2 ^ B) :
    (m.primeFactors.filter (fun p => 2 ^ f < p)).card * f ≤ B := by
  set S := m.primeFactors.filter (fun p => 2 ^ f < p)
  have h1 : 2 ^ (S.card * f) ≤ m := by
    calc 2 ^ (S.card * f) = (2 ^ f) ^ S.card := by rw [mul_comm, pow_mul]
      _ = ∏ _p ∈ S, 2 ^ f := (Finset.prod_const _).symm
      _ ≤ ∏ p ∈ S, p := Finset.prod_le_prod' fun p hp => (Finset.mem_filter.mp hp).2.le
      _ ≤ ∏ p ∈ m.primeFactors, p := by
          apply Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ _)
          intro p hp _; exact (Nat.prime_of_mem_primeFactors hp).one_le
      _ ≤ m := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd m)
  exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp (le_trans h1 hmB)

lemma card_primeFactors_le_of_le_pow_two {m B : ℕ} (hm : 1 ≤ m) (hmB : m ≤ 2 ^ B) :
    m.primeFactors.card ≤ B := by
  have h1 : 2 ^ m.primeFactors.card ≤ m := by
    calc 2 ^ m.primeFactors.card = ∏ _p ∈ m.primeFactors, 2 := (Finset.prod_const _).symm
      _ ≤ ∏ p ∈ m.primeFactors, p :=
          Finset.prod_le_prod' fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
      _ ≤ m := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd m)
  exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp (le_trans h1 hmB)

lemma card_modEq_range_bounds (N M r : ℕ) (hM : 1 ≤ M) :
    N / M ≤ ((Finset.range N).filter (fun n => n ≡ r [MOD M])).card ∧
    ((Finset.range N).filter (fun n => n ≡ r [MOD M])).card ≤ N / M + 1 := by
  set q := N / M
  set rem := N % M
  have hN : N = q * M + rem := (Nat.div_add_mod' N M).symm
  have hrem : rem < M := Nat.mod_lt N hM
  have hpart : (Finset.range (q * M)).filter (fun n => n ≡ r [MOD M]) =
      (Finset.range q).biUnion
        (fun t => (Finset.Ico (t * M) ((t + 1) * M)).filter (fun n => n ≡ r [MOD M])) := by
    ext n
    simp only [mem_filter, mem_range, mem_biUnion, mem_Ico]
    constructor
    · rintro ⟨hn, hmod⟩
      refine ⟨n / M, Nat.div_lt_of_lt_mul (by linarith), ⟨?_, ?_⟩, hmod⟩
      · exact Nat.div_mul_le_self n M
      · have hdm := Nat.div_add_mod' n M
        have hlt := Nat.mod_lt n hM
        nlinarith
    · rintro ⟨t, ht, ⟨_, hhi⟩, hmod⟩
      have : (t + 1) * M ≤ q * M := Nat.mul_le_mul_right M ht
      exact ⟨by omega, hmod⟩
  have hdisj : Set.PairwiseDisjoint (Finset.range q : Set ℕ)
      (fun t => (Finset.Ico (t * M) ((t + 1) * M)).filter (fun n => n ≡ r [MOD M])) := by
    intro t₁ _ t₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro n hn₁ hn₂
    simp only [mem_filter, mem_Ico] at hn₁ hn₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (t₁ + 1) * M ≤ t₂ * M := Nat.mul_le_mul_right M hlt
      omega
    · have : (t₂ + 1) * M ≤ t₁ * M := Nat.mul_le_mul_right M hgt
      omega
  have hone : ∀ t : ℕ,
      ((Finset.Ico (t * M) ((t + 1) * M)).filter (fun n => n ≡ r [MOD M])).card = 1 := by
    intro t
    have hsingleton : (Finset.Ico (t * M) ((t + 1) * M)).filter (fun n => n ≡ r [MOD M]) =
        {t * M + r % M} := by
      ext n
      simp only [mem_filter, mem_Ico, mem_singleton]
      constructor
      · rintro ⟨⟨hlo, hhi⟩, hmod⟩
        have hrem_n : n % M = r % M := hmod
        have hdiv_n : n / M = t := by
          have hdm := Nat.div_add_mod' n M
          have hlt := Nat.mod_lt n hM
          have h1 : t ≤ n / M := by nlinarith
          have h2 : n / M < t + 1 := Nat.div_lt_of_lt_mul (by linarith)
          omega
        nlinarith [Nat.div_add_mod' n M]
      · rintro rfl
        have hrM : r % M < M := Nat.mod_lt r hM
        refine ⟨⟨by omega, by nlinarith⟩, ?_⟩
        change (t * M + r % M) % M = r % M
        rw [Nat.mul_add_mod_self_right, Nat.mod_mod]
    rw [hsingleton, Finset.card_singleton]
  have hqM : ((Finset.range (q * M)).filter (fun n => n ≡ r [MOD M])).card = q := by
    rw [hpart, Finset.card_biUnion hdisj]
    simp [hone]
  have hqM_le : q * M ≤ N := Nat.div_mul_le_self N M
  have hsplit : (Finset.range N).filter (fun n => n ≡ r [MOD M]) =
      (Finset.range (q * M)).filter (fun n => n ≡ r [MOD M]) ∪
      (Finset.Ico (q * M) N).filter (fun n => n ≡ r [MOD M]) := by
    ext n
    simp only [mem_filter, mem_range, mem_union, mem_Ico]
    constructor
    · rintro ⟨hn, hm⟩
      by_cases h : n < q * M
      · left; exact ⟨h, hm⟩
      · right; exact ⟨⟨Nat.le_of_not_lt h, hn⟩, hm⟩
    · rintro (⟨h1, hm⟩ | ⟨⟨_, h2⟩, hm⟩)
      · exact ⟨lt_of_lt_of_le h1 hqM_le, hm⟩
      · exact ⟨h2, hm⟩
  have hdisj2 : Disjoint ((Finset.range (q * M)).filter (fun n => n ≡ r [MOD M]))
      ((Finset.Ico (q * M) N).filter (fun n => n ≡ r [MOD M])) := by
    rw [Finset.disjoint_left]
    intro n h1 h2
    simp only [mem_filter, mem_range, mem_Ico] at h1 h2
    omega
  rw [hsplit, Finset.card_union_of_disjoint hdisj2, hqM]
  have htail_le : ((Finset.Ico (q * M) N).filter (fun n => n ≡ r [MOD M])).card ≤ 1 := by
    calc ((Finset.Ico (q * M) N).filter (fun n => n ≡ r [MOD M])).card
        ≤ ((Finset.Ico (q * M) ((q + 1) * M)).filter (fun n => n ≡ r [MOD M])).card := by
          apply Finset.card_le_card
          intro n hn
          simp only [mem_filter, mem_Ico] at hn ⊢
          exact ⟨⟨hn.1.1, by nlinarith⟩, hn.2⟩
      _ = 1 := hone q
  omega

lemma card_modEq_Ioc_approx (X M r : ℕ) (hM : 1 ≤ M) :
    |(((Finset.Ioc X (2 * X)).filter (fun n => n ≡ r [MOD M])).card : ℝ) -
      (X : ℝ) / (M : ℝ)| ≤ 1 := by
  let r' := (r + M - (X + 1) % M) % M
  have hbij : ((Finset.Ioc X (2 * X)).filter (fun n => n ≡ r [MOD M])).card =
      ((Finset.range X).filter (fun j => j ≡ r' [MOD M])).card := by
    refine Finset.card_bij (fun n _ => n - (X + 1)) ?_ ?_ ?_
    · intro n hn
      simp only [mem_filter, mem_Ioc, mem_range] at hn ⊢
      refine ⟨by omega, ?_⟩
      have hne : n = (X + 1) + (n - (X + 1)) := by omega
      have hmod : ((X + 1) + (n - (X + 1))) % M = r % M := by
        rw [← hne]; exact hn.2
      change (n - (X + 1)) % M = r' % M
      dsimp [r']
      rw [Nat.mod_mod]
      have hlt : (X + 1) % M < M := Nat.mod_lt _ hM
      have hadd : ((X + 1) % M + (n - (X + 1)) % M) % M = r % M := by
        rw [← Nat.add_mod, hmod]
      have hlt1 : (n - (X + 1)) % M < M := Nat.mod_lt _ hM
      have hlt2 : r % M < M := Nat.mod_lt _ hM
      have hsub : ((r + M - (X + 1) % M) % M) =
          ((r % M + M - (X + 1) % M) % M) := by
        have h1 : r + M - (X + 1) % M = (r / M) * M + (r % M + M - (X + 1) % M) := by
          have := Nat.div_add_mod' r M
          omega
        rw [h1, Nat.mul_add_mod_self_right]
      rw [hsub]
      by_cases hcmp : (X + 1) % M + (n - (X + 1)) % M < M
      · rw [Nat.mod_eq_of_lt hcmp] at hadd
        have hEq : r % M + M - (X + 1) % M = M + (n - (X + 1)) % M := by omega
        rw [hEq, Nat.add_mod_left, Nat.mod_eq_of_lt hlt1]
      · push Not at hcmp
        have hcmp2 : (X + 1) % M + (n - (X + 1)) % M - M < M := by omega
        have hmod2 : ((X + 1) % M + (n - (X + 1)) % M) % M =
            (X + 1) % M + (n - (X + 1)) % M - M := by
          have hEq : M + ((X + 1) % M + (n - (X + 1)) % M - M) =
              (X + 1) % M + (n - (X + 1)) % M := by omega
          conv_lhs => rw [← hEq]
          rw [Nat.add_mod_left, Nat.mod_eq_of_lt hcmp2]
        rw [hmod2] at hadd
        have hEq : r % M + M - (X + 1) % M = (n - (X + 1)) % M := by omega
        rw [hEq, Nat.mod_eq_of_lt hlt1]
    · intro n₁ hn₁ n₂ hn₂ heq
      simp only [mem_filter, mem_Ioc] at hn₁ hn₂
      omega
    · intro j hj
      simp only [mem_filter, mem_range] at hj
      refine ⟨X + 1 + j, ?_, by omega⟩
      simp only [mem_filter, mem_Ioc]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      change (X + 1 + j) % M = r % M
      have hmodj : j % M = r' % M := hj.2
      rw [Nat.add_mod, hmodj]
      dsimp [r']
      rw [Nat.mod_mod]
      have hlt : (X + 1) % M < M := Nat.mod_lt _ hM
      have hEq : (X + 1) % M + (r + M - (X + 1) % M) = r + M := by omega
      calc ((X + 1) % M + (r + M - (X + 1) % M) % M) % M
          = ((X + 1) % M + (r + M - (X + 1) % M)) % M := by rw [Nat.add_mod_mod]
        _ = (r + M) % M := by rw [hEq]
        _ = r % M := Nat.add_mod_right r M
  rw [hbij]
  have ⟨hlo, hhi⟩ := card_modEq_range_bounds X M r' hM
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hdiv_lo : ((X / M : ℕ) : ℝ) ≤ (X : ℝ) / (M : ℝ) := by
    rw [le_div_iff₀ hMpos]
    exact_mod_cast Nat.div_mul_le_self X M
  have hdiv_hi : (X : ℝ) / (M : ℝ) < ((X / M : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ hMpos]
    have hlt := Nat.lt_div_mul_add (a := X) hM
    have hcast : (X : ℝ) < (((X / M) * M + M : ℕ) : ℝ) := by exact_mod_cast hlt
    push_cast at hcast
    linarith
  have hloR : ((X / M : ℕ) : ℝ) ≤
      (((Finset.range X).filter (fun j => j ≡ r' [MOD M])).card : ℝ) := by exact_mod_cast hlo
  have hhiR : (((Finset.range X).filter (fun j => j ≡ r' [MOD M])).card : ℝ) ≤
      ((X / M : ℕ) : ℝ) + 1 := by exact_mod_cast hhi
  rw [abs_le]
  constructor <;> linarith

/-- Existence of a unique residue class for a pairwise coprime system of linear congruences. -/
lemma crt_finset_modEq {ι : Type*} [DecidableEq ι] (t : Finset ι) (a m : ι → ℕ)
    (hcop : Set.Pairwise (t : Set ι) (fun i j => Nat.Coprime (m i) (m j))) :
    ∃ r : ℕ, ∀ n : ℕ,
      (∀ i ∈ t, n ≡ a i [MOD m i]) ↔ n ≡ r [MOD ∏ i ∈ t, m i] := by
  induction t using Finset.cons_induction with
  | empty =>
    refine ⟨0, fun n => by simp [Nat.modEq_one]⟩
  | cons x s hx ih =>
    have hcops : Set.Pairwise (s : Set ι) (fun i j => Nat.Coprime (m i) (m j)) :=
      hcop.mono (Finset.coe_subset.mpr (Finset.subset_cons _))
    obtain ⟨r₁, hr₁⟩ := ih hcops
    have hcop_x : Nat.Coprime (m x) (∏ i ∈ s, m i) :=
      Nat.Coprime.prod_right fun i hi =>
        hcop (Finset.mem_cons_self x s) (Finset.mem_cons_of_mem hi)
          (fun h => hx (h ▸ hi))
    let res := Nat.chineseRemainder hcop_x (a x) r₁
    refine ⟨res.1, fun n => ?_⟩
    rw [Finset.prod_cons, ← Nat.modEq_and_modEq_iff_modEq_mul hcop_x]
    simp only [Finset.mem_cons, forall_eq_or_imp, hr₁]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1.trans res.2.1.symm, h2.trans res.2.2.symm⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1.trans res.2.1, h2.trans res.2.2⟩

/-! ## Exact finite differences of the quadratic ramp `F(t) = max(0, 1 - t)^2` -/

def sqRamp (t : ℝ) : ℝ := (max 0 (1 - t)) ^ 2

lemma sqRamp_nonneg (t : ℝ) : 0 ≤ sqRamp t := sq_nonneg _

lemma sqRamp_le_one {t : ℝ} (ht : 0 ≤ t) : sqRamp t ≤ 1 := by
  unfold sqRamp
  have h1 : 0 ≤ max 0 (1 - t) := le_max_left _ _
  have h2 : max 0 (1 - t) ≤ 1 := max_le (by norm_num) (by linarith)
  nlinarith

lemma sqRamp_eq_zero_of_one_le {t : ℝ} (ht : 1 ≤ t) : sqRamp t = 0 := by
  unfold sqRamp
  rw [max_eq_left (by linarith)]
  norm_num

lemma sqRamp_zero : sqRamp 0 = 1 := by
  unfold sqRamp; norm_num

lemma sqRamp_antitone {t₁ t₂ : ℝ} (h : t₁ ≤ t₂) : sqRamp t₂ ≤ sqRamp t₁ := by
  unfold sqRamp
  have h1 : 0 ≤ max 0 (1 - t₂) := le_max_left _ _
  have h2 : max 0 (1 - t₂) ≤ max 0 (1 - t₁) := max_le_max_left 0 (by linarith)
  nlinarith

lemma sqRamp_diff1_nonneg {t h : ℝ} (hh : 0 ≤ h) : 0 ≤ sqRamp t - sqRamp (t + h) :=
  sub_nonneg.mpr (sqRamp_antitone (by linarith))

lemma sqRamp_diff1_eq_zero_of_one_le {t h : ℝ} (ht : 1 ≤ t) (hh : 0 ≤ h) :
    sqRamp t - sqRamp (t + h) = 0 := by
  rw [sqRamp_eq_zero_of_one_le ht, sqRamp_eq_zero_of_one_le (by linarith), sub_self]

lemma sqRamp_diff1_le {t h : ℝ} (ht : 0 ≤ t) (hh : 0 ≤ h) :
    sqRamp t - sqRamp (t + h) ≤ 2 * h := by
  unfold sqRamp
  set a := max 0 (1 - t)
  set b := max 0 (1 - (t + h))
  have ha0 : 0 ≤ a := le_max_left _ _
  have hb0 : 0 ≤ b := le_max_left _ _
  have ha1 : a ≤ 1 := max_le (by norm_num) (by linarith)
  have hb1 : b ≤ 1 := max_le (by norm_num) (by linarith)
  have hba : b ≤ a := max_le_max_left 0 (by linarith)
  have hab : a - b ≤ h := by
    by_cases h1 : 1 - t ≤ 0
    · have : a = 0 := max_eq_left h1
      linarith
    · push Not at h1
      have ha_eq : a = 1 - t := max_eq_right h1.le
      have hb_ge : 1 - (t + h) ≤ b := le_max_right _ _
      linarith
  nlinarith

lemma sqRamp_diff1_antitone {t₁ t₂ h : ℝ} (ht : t₁ ≤ t₂) (hh : 0 ≤ h) :
    sqRamp t₂ - sqRamp (t₂ + h) ≤ sqRamp t₁ - sqRamp (t₁ + h) := by
  unfold sqRamp
  have hmin : ∀ x : ℝ, max 0 (1 - x) - max 0 (1 - (x + h)) = min h (max 0 (1 - x)) := by
    intro x
    by_cases h1 : 1 - (x + h) ≥ 0
    · rw [max_eq_right (by linarith : 0 ≤ 1 - x), max_eq_right h1,
          min_eq_left (by linarith)]
      ring
    · push Not at h1
      rw [max_eq_left h1.le, sub_zero]
      by_cases h2 : 1 - x ≤ 0
      · rw [max_eq_left h2, min_eq_right hh]
      · push Not at h2
        rw [max_eq_right h2.le, min_eq_right (by linarith)]
  have hf : ∀ x : ℝ, (max 0 (1 - x)) ^ 2 - (max 0 (1 - (x + h))) ^ 2 =
      min h (max 0 (1 - x)) * (max 0 (1 - x) + max 0 (1 - (x + h))) := by
    intro x
    rw [← hmin x]; ring
  rw [hf t₁, hf t₂]
  have hm1 : 0 ≤ min h (max 0 (1 - t₂)) := le_min hh (le_max_left _ _)
  have hm2 : min h (max 0 (1 - t₂)) ≤ min h (max 0 (1 - t₁)) :=
    min_le_min_left h (max_le_max_left 0 (by linarith))
  have hs1 : 0 ≤ max 0 (1 - t₂) + max 0 (1 - (t₂ + h)) :=
    add_nonneg (le_max_left _ _) (le_max_left _ _)
  have hs2 : max 0 (1 - t₂) + max 0 (1 - (t₂ + h)) ≤
      max 0 (1 - t₁) + max 0 (1 - (t₁ + h)) :=
    add_le_add (max_le_max_left 0 (by linarith)) (max_le_max_left 0 (by linarith))
  exact mul_le_mul hm2 hs2 hs1 (le_trans hm1 hm2)

/-- Second forward difference of `sqRamp`, evaluated in piecewise form. -/
private lemma sqRamp_diff2_of_le {t h₁ h₂ : ℝ} (hh₁ : 0 ≤ h₁) (hle : h₁ ≤ h₂) :
    let d := sqRamp t - sqRamp (t + h₁) - sqRamp (t + h₂) + sqRamp (t + h₁ + h₂)
    0 ≤ d ∧ d ≤ 2 * h₁ * h₂ := by
  intro d
  have hd : d = (max 0 (1 - t)) ^ 2 - (max 0 (1 - t - h₁)) ^ 2 -
      (max 0 (1 - t - h₂)) ^ 2 + (max 0 (1 - t - h₁ - h₂)) ^ 2 := by
    dsimp [d, sqRamp]; ring_nf
  rw [hd]
  set a := 1 - t
  by_cases ha0 : a ≤ 0
  · rw [max_eq_left ha0, max_eq_left (by linarith), max_eq_left (by linarith),
        max_eq_left (by linarith)]
    constructor <;> nlinarith
  push Not at ha0
  by_cases ha1 : a ≤ h₁
  · rw [max_eq_right ha0.le, max_eq_left (by linarith), max_eq_left (by linarith),
        max_eq_left (by linarith)]
    constructor <;> nlinarith
  push Not at ha1
  by_cases ha2 : a ≤ h₂
  · rw [max_eq_right ha0.le, max_eq_right (by linarith), max_eq_left (by linarith),
        max_eq_left (by linarith)]
    constructor <;> nlinarith
  push Not at ha2
  by_cases ha12 : a ≤ h₁ + h₂
  · rw [max_eq_right ha0.le, max_eq_right (by linarith), max_eq_right (by linarith),
        max_eq_left (by linarith)]
    constructor <;> nlinarith
  push Not at ha12
  rw [max_eq_right ha0.le, max_eq_right (by linarith), max_eq_right (by linarith),
      max_eq_right (by linarith)]
  constructor <;> nlinarith

lemma sqRamp_diff2_nonneg {t h₁ h₂ : ℝ} (hh₁ : 0 ≤ h₁) (hh₂ : 0 ≤ h₂) :
    0 ≤ sqRamp t - sqRamp (t + h₁) - sqRamp (t + h₂) + sqRamp (t + h₁ + h₂) := by
  rcases le_total h₁ h₂ with hle | hle
  · exact (sqRamp_diff2_of_le hh₁ hle).1
  · have h := (sqRamp_diff2_of_le (t := t) hh₂ hle).1
    have heq : sqRamp t - sqRamp (t + h₁) - sqRamp (t + h₂) + sqRamp (t + h₁ + h₂) =
        sqRamp t - sqRamp (t + h₂) - sqRamp (t + h₁) + sqRamp (t + h₂ + h₁) := by
      rw [show t + h₁ + h₂ = t + h₂ + h₁ by ring]; ring
    linarith

lemma sqRamp_diff2_le {t h₁ h₂ : ℝ} (hh₁ : 0 ≤ h₁) (hh₂ : 0 ≤ h₂) :
    sqRamp t - sqRamp (t + h₁) - sqRamp (t + h₂) + sqRamp (t + h₁ + h₂) ≤ 2 * h₁ * h₂ := by
  rcases le_total h₁ h₂ with hle | hle
  · exact (sqRamp_diff2_of_le hh₁ hle).2
  · have h := (sqRamp_diff2_of_le (t := t) hh₂ hle).2
    have heq : sqRamp t - sqRamp (t + h₁) - sqRamp (t + h₂) + sqRamp (t + h₁ + h₂) =
        sqRamp t - sqRamp (t + h₂) - sqRamp (t + h₁) + sqRamp (t + h₂ + h₁) := by
      rw [show t + h₁ + h₂ = t + h₂ + h₁ by ring]; ring
    linarith

lemma sqRamp_diff2_eq_zero_of_one_le {t h₁ h₂ : ℝ} (ht : 1 ≤ t) (hh₁ : 0 ≤ h₁) (hh₂ : 0 ≤ h₂) :
    sqRamp t - sqRamp (t + h₁) - sqRamp (t + h₂) + sqRamp (t + h₁ + h₂) = 0 := by
  rw [sqRamp_eq_zero_of_one_le ht, sqRamp_eq_zero_of_one_le (by linarith),
      sqRamp_eq_zero_of_one_le (by linarith), sqRamp_eq_zero_of_one_le (by linarith)]
  ring

private lemma sqRamp_diff2_antitone_of_le {t₁ t₂ h₁ h₂ : ℝ} (ht : t₁ ≤ t₂)
    (hh₁ : 0 ≤ h₁) (hle : h₁ ≤ h₂) :
    sqRamp t₂ - sqRamp (t₂ + h₁) - sqRamp (t₂ + h₂) + sqRamp (t₂ + h₁ + h₂) ≤
    sqRamp t₁ - sqRamp (t₁ + h₁) - sqRamp (t₁ + h₂) + sqRamp (t₁ + h₁ + h₂) := by
  let g : ℝ → ℝ := fun a =>
    (max 0 a) ^ 2 - (max 0 (a - h₁)) ^ 2 - (max 0 (a - h₂)) ^ 2 + (max 0 (a - h₁ - h₂)) ^ 2
  have hg_eq : ∀ x : ℝ,
      sqRamp x - sqRamp (x + h₁) - sqRamp (x + h₂) + sqRamp (x + h₁ + h₂) = g (1 - x) := by
    intro x; dsimp [g, sqRamp]; ring_nf
  rw [hg_eq t₁, hg_eq t₂]
  have hg_mono : Monotone g := by
    have hpiece : ∀ a b : ℝ, a ≤ b →
        (a ≤ 0 ∧ b ≤ 0) ∨ (0 ≤ a ∧ b ≤ h₁) ∨ (h₁ ≤ a ∧ b ≤ h₂) ∨
        (h₂ ≤ a ∧ b ≤ h₁ + h₂) ∨ (h₁ + h₂ ≤ a) → g a ≤ g b := by
      intro a b hab hcase
      dsimp [g]
      rcases hcase with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ha
      · rw [max_eq_left ha, max_eq_left (by linarith), max_eq_left (by linarith),
            max_eq_left (by linarith), max_eq_left hb, max_eq_left (by linarith),
            max_eq_left (by linarith), max_eq_left (by linarith)]
      · rw [max_eq_right ha, max_eq_left (by linarith), max_eq_left (by linarith),
            max_eq_left (by linarith), max_eq_right (by linarith), max_eq_left (by linarith),
            max_eq_left (by linarith), max_eq_left (by linarith)]
        nlinarith
      · rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_left (by linarith),
            max_eq_left (by linarith), max_eq_right (by linarith), max_eq_right (by linarith),
            max_eq_left (by linarith), max_eq_left (by linarith)]
        nlinarith
      · rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith),
            max_eq_left (by linarith), max_eq_right (by linarith), max_eq_right (by linarith),
            max_eq_right (by linarith), max_eq_left (by linarith)]
        nlinarith
      · rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith),
            max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith),
            max_eq_right (by linarith), max_eq_right (by linarith)]
        nlinarith
    have hstep0 : ∀ x ≤ 0, g x ≤ g 0 := fun x hx => hpiece x 0 hx (Or.inl ⟨hx, le_rfl⟩)
    have hstep1 : ∀ x, 0 ≤ x → x ≤ h₁ → g 0 ≤ g x ∧ g x ≤ g h₁ := fun x h0 h1 =>
      ⟨hpiece 0 x h0 (Or.inr (Or.inl ⟨le_rfl, h1⟩)),
       hpiece x h₁ h1 (Or.inr (Or.inl ⟨h0, le_rfl⟩))⟩
    have hstep2 : ∀ x, h₁ ≤ x → x ≤ h₂ → g h₁ ≤ g x ∧ g x ≤ g h₂ := fun x h1 h2 =>
      ⟨hpiece h₁ x h1 (Or.inr (Or.inr (Or.inl ⟨le_rfl, h2⟩))),
       hpiece x h₂ h2 (Or.inr (Or.inr (Or.inl ⟨h1, le_rfl⟩)))⟩
    have hstep3 : ∀ x, h₂ ≤ x → x ≤ h₁ + h₂ → g h₂ ≤ g x ∧ g x ≤ g (h₁ + h₂) := fun x h2 h3 =>
      ⟨hpiece h₂ x h2 (Or.inr (Or.inr (Or.inr (Or.inl ⟨le_rfl, h3⟩)))),
       hpiece x (h₁ + h₂) h3 (Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, le_rfl⟩))))⟩
    have hstep4 : ∀ x, h₁ + h₂ ≤ x → g (h₁ + h₂) ≤ g x := fun x h3 =>
      hpiece (h₁ + h₂) x h3 (Or.inr (Or.inr (Or.inr (Or.inr le_rfl))))
    have h01 : g 0 ≤ g h₁ := (hstep1 0 le_rfl hh₁).2
    have h12 : g h₁ ≤ g h₂ := (hstep2 h₁ le_rfl hle).2
    have h23 : g h₂ ≤ g (h₁ + h₂) := (hstep3 h₂ le_rfl (by linarith)).2
    intro a b hab
    by_cases ha0 : a ≤ 0
    · by_cases hb0 : b ≤ 0
      · exact hpiece a b hab (Or.inl ⟨ha0, hb0⟩)
      · push Not at hb0
        have ha' : g a ≤ g 0 := hstep0 a ha0
        by_cases hb1 : b ≤ h₁
        · exact ha'.trans (hstep1 b hb0.le hb1).1
        · push Not at hb1
          by_cases hb2 : b ≤ h₂
          · exact ha'.trans (h01.trans (hstep2 b hb1.le hb2).1)
          · push Not at hb2
            by_cases hb3 : b ≤ h₁ + h₂
            · exact ha'.trans (h01.trans (h12.trans (hstep3 b hb2.le hb3).1))
            · push Not at hb3
              exact ha'.trans (h01.trans (h12.trans (h23.trans (hstep4 b hb3.le))))
    push Not at ha0
    by_cases ha1 : a ≤ h₁
    · by_cases hb1 : b ≤ h₁
      · exact hpiece a b hab (Or.inr (Or.inl ⟨ha0.le, hb1⟩))
      · push Not at hb1
        have ha' : g a ≤ g h₁ := (hstep1 a ha0.le ha1).2
        by_cases hb2 : b ≤ h₂
        · exact ha'.trans (hstep2 b hb1.le hb2).1
        · push Not at hb2
          by_cases hb3 : b ≤ h₁ + h₂
          · exact ha'.trans (h12.trans (hstep3 b hb2.le hb3).1)
          · push Not at hb3
            exact ha'.trans (h12.trans (h23.trans (hstep4 b hb3.le)))
    push Not at ha1
    by_cases ha2 : a ≤ h₂
    · by_cases hb2 : b ≤ h₂
      · exact hpiece a b hab (Or.inr (Or.inr (Or.inl ⟨ha1.le, hb2⟩)))
      · push Not at hb2
        have ha' : g a ≤ g h₂ := (hstep2 a ha1.le ha2).2
        by_cases hb3 : b ≤ h₁ + h₂
        · exact ha'.trans (hstep3 b hb2.le hb3).1
        · push Not at hb3
          exact ha'.trans (h23.trans (hstep4 b hb3.le))
    push Not at ha2
    by_cases ha3 : a ≤ h₁ + h₂
    · by_cases hb3 : b ≤ h₁ + h₂
      · exact hpiece a b hab (Or.inr (Or.inr (Or.inr (Or.inl ⟨ha2.le, hb3⟩))))
      · push Not at hb3
        exact (hstep3 a ha2.le ha3).2.trans (hstep4 b hb3.le)
    push Not at ha3
    exact hpiece a b hab (Or.inr (Or.inr (Or.inr (Or.inr ha3.le))))
  exact hg_mono (by linarith)

lemma sqRamp_diff2_antitone {t₁ t₂ h₁ h₂ : ℝ} (ht : t₁ ≤ t₂) (hh₁ : 0 ≤ h₁) (hh₂ : 0 ≤ h₂) :
    sqRamp t₂ - sqRamp (t₂ + h₁) - sqRamp (t₂ + h₂) + sqRamp (t₂ + h₁ + h₂) ≤
    sqRamp t₁ - sqRamp (t₁ + h₁) - sqRamp (t₁ + h₂) + sqRamp (t₁ + h₁ + h₂) := by
  rcases le_total h₁ h₂ with hle | hle
  · exact sqRamp_diff2_antitone_of_le ht hh₁ hle
  · have h := sqRamp_diff2_antitone_of_le ht hh₂ hle
    have heq : ∀ x : ℝ,
        sqRamp x - sqRamp (x + h₁) - sqRamp (x + h₂) + sqRamp (x + h₁ + h₂) =
        sqRamp x - sqRamp (x + h₂) - sqRamp (x + h₁) + sqRamp (x + h₂ + h₁) := by
      intro x; rw [show x + h₁ + h₂ = x + h₂ + h₁ by ring]; ring
    rw [heq t₁, heq t₂]; exact h

end OpenProofs.Lib.BarrierMertens
