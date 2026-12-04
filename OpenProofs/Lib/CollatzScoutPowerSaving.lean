import FormalConjectures.Wikipedia.CollatzConjecture
import OpenProofs.Lib.CollatzTerras
import OpenProofs.Lib.CollatzKorec

/-!
# Quantitative power-saving Terras theorem

Upgrades Terras's density-one theorem from `o(N)` to an explicit effective power saving:
for every `N : ℕ`, at most `400 * N ^ (24 / 25)` integers `n < N` fail to have a Collatz iterate
strictly below `n`.  The proof combines `OpenProofs.Lib.CollatzTerras.ct_bad_card` with
`OpenProofs.Lib.CollatzKorec.ck_iterate_bound` on dyadic super-shells `[2^(8t+1), 2^(8(t+1)+1))`.
-/

namespace OpenProofs.Lib.CollatzScout

open CollatzConjecture
open OpenProofs.Lib.CollatzTerras
open OpenProofs.Lib.CollatzKorec

/-- Residues modulo `2 ^ (8 * t + 1)` with more than `5 * t` odd accelerated steps. -/
def psBad (t : ℕ) : Finset ℕ :=
  (Finset.range (2 ^ (8 * t + 1))).filter (fun a => 5 * t + 1 ≤ ctOdds (8 * t + 1) a)

lemma ps_bad_card_real (t : ℕ) :
    ((psBad t).card : ℝ) ≤ (3 / 2 : ℝ) * ((6561 : ℝ) / 32) ^ t := by
  have h1 : (psBad t).card * 2 ^ (5 * t + 1) ≤ 3 ^ (8 * t + 1) :=
    ct_bad_card (8 * t + 1) (5 * t + 1)
  have h1R : ((psBad t).card : ℝ) * 2 ^ (5 * t + 1) ≤ 3 ^ (8 * t + 1) := by exact_mod_cast h1
  have e2 : (2 : ℝ) ^ (5 * t + 1) = 2 * 32 ^ t := by rw [pow_succ, pow_mul]; norm_num; ring
  have e3 : (3 : ℝ) ^ (8 * t + 1) = 3 * 6561 ^ t := by rw [pow_succ, pow_mul]; norm_num; ring
  rw [e2, e3] at h1R
  have hpos : (0 : ℝ) < 2 * 32 ^ t := by positivity
  rw [div_pow]
  have hrhs : (3 / 2 : ℝ) * (6561 ^ t / 32 ^ t) = (3 * 6561 ^ t) / (2 * 32 ^ t) := by ring
  rw [hrhs, le_div_iff₀ hpos]
  exact h1R

lemma ps_drop_of_good (t n : ℕ) (hn : 2 ^ (8 * t + 1) ≤ n)
    (hgood : ctOdds (8 * t + 1) n ≤ 5 * t) :
    ∃ m, collatzStep^[m] n < n := by
  rcases eq_or_lt_of_le hn with rfl | hgt
  · refine ⟨1, ?_⟩
    rw [Function.iterate_one]
    have hev : Even (2 ^ (8 * t + 1)) := by
      rw [pow_succ]; exact ⟨2 ^ (8 * t), by ring⟩
    rw [collatzStep, if_pos hev]
    have hpos : 0 < 2 ^ (8 * t + 1) := by positivity
    omega
  · set k := 8 * t + 1
    have hbound := ck_iterate_bound k n
    have h3le : 3 ^ ctOdds k n ≤ 2 ^ (8 * t) := by
      calc 3 ^ ctOdds k n ≤ 3 ^ (5 * t) := Nat.pow_le_pow_right (by norm_num) hgood
        _ = 243 ^ t := by rw [pow_mul]; norm_num
        _ ≤ 256 ^ t := Nat.pow_le_pow_left (by norm_num) t
        _ = 2 ^ (8 * t) := by rw [pow_mul]; norm_num
    have hsum : n + 2 ^ k < 2 * n := by omega
    have h3pos : 0 < 3 ^ ctOdds k n := by positivity
    have hlt : 2 ^ k * ctT^[k] n < 2 ^ k * n := by
      calc 2 ^ k * ctT^[k] n ≤ 3 ^ ctOdds k n * (n + 2 ^ k) := hbound
        _ < 3 ^ ctOdds k n * (2 * n) := Nat.mul_lt_mul_of_pos_left hsum h3pos
        _ ≤ 2 ^ (8 * t) * (2 * n) := Nat.mul_le_mul_right _ h3le
        _ = 2 ^ k * n := by rw [show k = 8 * t + 1 from rfl, pow_succ]; ring
    have hdrop : ctT^[k] n < n := Nat.lt_of_mul_lt_mul_left hlt
    exact ⟨k + ctOdds k n, by rw [collatz_iterate_ctT]; exact hdrop⟩

lemma ps_shell_card (t : ℕ) :
    ({n : ℕ | ∃ m, collatzStep^[m] n < n}ᶜ ∩
      Set.Ico (2 ^ (8 * t + 1)) (2 ^ (8 * (t + 1) + 1))).ncard ≤
        256 * (psBad t).card := by
  set B := 2 ^ (8 * t + 1)
  have hBpos : 0 < B := by positivity
  have hB256 : 2 ^ (8 * (t + 1) + 1) = 256 * B := by
    have e : 8 * (t + 1) + 1 = (8 * t + 1) + 8 := by omega
    rw [e, pow_add]; ring
  set F : Finset ℕ :=
    (Finset.Ico B (256 * B)).filter (fun n => n % B ∈ psBad t)
  have hsub :
      {n : ℕ | ∃ m, collatzStep^[m] n < n}ᶜ ∩
          Set.Ico (2 ^ (8 * t + 1)) (2 ^ (8 * (t + 1) + 1)) ⊆
        (F : Set ℕ) := by
    intro n hn
    obtain ⟨hnot, hlo, hhi⟩ := hn
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at hnot
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨hlo, by rwa [← hB256]⟩, ?_⟩
    rw [psBad, Finset.mem_filter]
    refine ⟨Finset.mem_range.mpr (Nat.mod_lt _ hBpos), ?_⟩
    rw [ctOdds_mod]
    by_contra hlt
    exact hnot (ps_drop_of_good t n hlo (by omega))
  have hcard_F : F.card ≤ 256 * (psBad t).card := by
    rw [← Finset.card_range 256, ← Finset.card_product]
    apply Finset.card_le_card_of_injOn (fun n => (n / B, n % B))
    · intro n hn
      have hn' := Finset.mem_filter.mp (Finset.mem_coe.mp hn)
      have hhi : n < 256 * B := (Finset.mem_Ico.mp hn'.1).2
      rw [Finset.mem_coe, Finset.mem_product]
      exact ⟨Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (by rwa [mul_comm])), hn'.2⟩
    · intro x _ y _ hxy
      simp only [Prod.mk.injEq] at hxy
      rw [← Nat.div_add_mod x B, ← Nat.div_add_mod y B, hxy.1, hxy.2]
  calc ({n : ℕ | ∃ m, collatzStep^[m] n < n}ᶜ ∩
          Set.Ico (2 ^ (8 * t + 1)) (2 ^ (8 * (t + 1) + 1))).ncard
      ≤ (F : Set ℕ).ncard := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = F.card := Set.ncard_coe_finset _
    _ ≤ 256 * (psBad t).card := hcard_F

lemma ps_prefix_sum_bound (T : ℕ) :
    (({n : ℕ | ∃ m, collatzStep^[m] n < n}ᶜ ∩ Set.Iio (2 ^ (8 * T + 1))).ncard : ℝ) ≤
      2 + ∑ t ∈ Finset.range T, 384 * ((6561 : ℝ) / 32) ^ t := by
  induction T with
  | zero =>
    simp only [mul_zero, zero_add, pow_one, Finset.range_zero, Finset.sum_empty, add_zero]
    have hle : ({n : ℕ | ∃ m, collatzStep^[m] n < n}ᶜ ∩ Set.Iio 2).ncard ≤ (Set.Iio 2).ncard :=
      Set.ncard_le_ncard Set.inter_subset_right (Set.finite_Iio 2)
    rw [Nat.ncard_Iio] at hle
    exact_mod_cast hle
  | succ T ih =>
    set E : Set ℕ := {n : ℕ | ∃ m, collatzStep^[m] n < n}ᶜ
    have hsplit : Set.Iio (2 ^ (8 * (T + 1) + 1)) ⊆
        Set.Iio (2 ^ (8 * T + 1)) ∪ Set.Ico (2 ^ (8 * T + 1)) (2 ^ (8 * (T + 1) + 1)) := by
      intro x hx
      rw [Set.mem_Iio] at hx
      by_cases h : x < 2 ^ (8 * T + 1)
      · exact Or.inl h
      · exact Or.inr ⟨Nat.le_of_not_lt h, hx⟩
    have hsub : E ∩ Set.Iio (2 ^ (8 * (T + 1) + 1)) ⊆
        (E ∩ Set.Iio (2 ^ (8 * T + 1))) ∪
          (E ∩ Set.Ico (2 ^ (8 * T + 1)) (2 ^ (8 * (T + 1) + 1))) := by
      rw [← Set.inter_union_distrib_left]
      exact Set.inter_subset_inter_right E hsplit
    have hfin : ((E ∩ Set.Iio (2 ^ (8 * T + 1))) ∪
        (E ∩ Set.Ico (2 ^ (8 * T + 1)) (2 ^ (8 * (T + 1) + 1)))).Finite :=
      ((Set.finite_Iio _).inter_of_right E).union ((Set.finite_Ico _ _).inter_of_right E)
    have hnat : (E ∩ Set.Iio (2 ^ (8 * (T + 1) + 1))).ncard ≤
        (E ∩ Set.Iio (2 ^ (8 * T + 1))).ncard +
          (E ∩ Set.Ico (2 ^ (8 * T + 1)) (2 ^ (8 * (T + 1) + 1))).ncard :=
      le_trans (Set.ncard_le_ncard hsub hfin) (Set.ncard_union_le _ _)
    have hreal : ((E ∩ Set.Iio (2 ^ (8 * (T + 1) + 1))).ncard : ℝ) ≤
        ((E ∩ Set.Iio (2 ^ (8 * T + 1))).ncard : ℝ) +
          ((E ∩ Set.Ico (2 ^ (8 * T + 1)) (2 ^ (8 * (T + 1) + 1))).ncard : ℝ) := by
      exact_mod_cast hnat
    have hsh : ((E ∩ Set.Ico (2 ^ (8 * T + 1)) (2 ^ (8 * (T + 1) + 1))).ncard : ℝ) ≤
        384 * ((6561 : ℝ) / 32) ^ T := by
      have h1 : ((E ∩ Set.Ico (2 ^ (8 * T + 1)) (2 ^ (8 * (T + 1) + 1))).ncard : ℝ) ≤
          256 * ((psBad T).card : ℝ) := by exact_mod_cast ps_shell_card T
      have h2 := ps_bad_card_real T
      linarith
    rw [Finset.sum_range_succ]
    linarith

lemma ps_geom_sum (T : ℕ) :
    ∑ t ∈ Finset.range (T + 1), ((6561 : ℝ) / 32) ^ t ≤
      (205 / 204 : ℝ) * ((6561 : ℝ) / 32) ^ T := by
  induction T with
  | zero => norm_num
  | succ T ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have hpow : (0 : ℝ) ≤ ((6561 : ℝ) / 32) ^ T := by positivity
    nlinarith

lemma ps_base_le_rpow : ((6561 : ℝ) / 32) ≤ (256 : ℝ) ^ ((24 : ℝ) / 25) := by
  have h25 : ((6561 : ℝ) / 32) ^ (25 : ℕ) ≤ (256 : ℝ) ^ (24 : ℕ) := by norm_num
  have h1 := Real.rpow_le_rpow (by positivity) h25 (by norm_num : (0 : ℝ) ≤ 1 / 25)
  rw [← Real.rpow_natCast ((6561 : ℝ) / 32) 25, ← Real.rpow_natCast (256 : ℝ) 24,
    ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)] at h1
  norm_num at h1
  exact h1

/-- Quantitative power-saving Terras theorem: for every `N : ℕ`, at most `400 * N ^ (24 / 25)`
natural numbers below `N` fail to have a Collatz iterate strictly below themselves. -/
theorem ps_terras_power_saving (N : ℕ) :
    (({n : ℕ | ∃ m, collatzStep^[m] n < n}ᶜ ∩ Set.Iio N).ncard : ℝ) ≤
      400 * (N : ℝ) ^ ((24 : ℝ) / 25) := by
  set E : Set ℕ := {n : ℕ | ∃ m, collatzStep^[m] n < n}ᶜ
  by_cases hN2 : N < 2
  · interval_cases N
    · simp
    · have hle : (E ∩ Set.Iio 1).ncard ≤ (Set.Iio 1).ncard :=
        Set.ncard_le_ncard Set.inter_subset_right (Set.finite_Iio 1)
      rw [Nat.ncard_Iio] at hle
      have hleR : ((E ∩ Set.Iio 1).ncard : ℝ) ≤ 1 := by exact_mod_cast hle
      calc ((E ∩ Set.Iio 1).ncard : ℝ) ≤ 1 := hleR
        _ ≤ 400 * ((1 : ℕ) : ℝ) ^ ((24 : ℝ) / 25) := by norm_num
  · have hNge : 2 ≤ N := Nat.le_of_not_lt hN2
    set L := Nat.log 2 N
    have hL1 : 1 ≤ L := by
      calc 1 = Nat.log 2 2 := by decide
        _ ≤ Nat.log 2 N := Nat.log_mono_right hNge
    set T := (L - 1) / 8
    have hTlo : 8 * T + 1 ≤ L := by omega
    have hThi : L + 1 ≤ 8 * (T + 1) + 1 := by omega
    have h256T : 256 ^ T ≤ N := by
      calc 256 ^ T = 2 ^ (8 * T) := by rw [pow_mul]; norm_num
        _ ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ ≤ N := Nat.pow_log_le_self 2 (by omega)
    have hNlt : N < 2 ^ (8 * (T + 1) + 1) := by
      calc N < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
        _ ≤ 2 ^ (8 * (T + 1) + 1) := Nat.pow_le_pow_right (by norm_num) hThi
    have hsub : E ∩ Set.Iio N ⊆ E ∩ Set.Iio (2 ^ (8 * (T + 1) + 1)) :=
      Set.inter_subset_inter_right E (Set.Iio_subset_Iio hNlt.le)
    have hnc : (E ∩ Set.Iio N).ncard ≤ (E ∩ Set.Iio (2 ^ (8 * (T + 1) + 1))).ncard :=
      Set.ncard_le_ncard hsub ((Set.finite_Iio _).inter_of_right E)
    have hncR : ((E ∩ Set.Iio N).ncard : ℝ) ≤
        ((E ∩ Set.Iio (2 ^ (8 * (T + 1) + 1))).ncard : ℝ) := by exact_mod_cast hnc
    have hpref := ps_prefix_sum_bound (T + 1)
    have hgeom := ps_geom_sum T
    have hr1 : (1 : ℝ) ≤ ((6561 : ℝ) / 32) ^ T :=
      one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 6561 / 32)
    have hsum_eq :
        ∑ t ∈ Finset.range (T + 1), 384 * ((6561 : ℝ) / 32) ^ t =
          384 * ∑ t ∈ Finset.range (T + 1), ((6561 : ℝ) / 32) ^ t := by
      rw [Finset.mul_sum]
    have hstep1 : ((E ∩ Set.Iio N).ncard : ℝ) ≤ 400 * ((6561 : ℝ) / 32) ^ T := by
      rw [hsum_eq] at hpref
      linarith
    have hrpow : ((6561 : ℝ) / 32) ^ T ≤ (N : ℝ) ^ ((24 : ℝ) / 25) := by
      calc ((6561 : ℝ) / 32) ^ T
          ≤ ((256 : ℝ) ^ ((24 : ℝ) / 25)) ^ T :=
            pow_le_pow_left₀ (by positivity) ps_base_le_rpow T
        _ = (256 : ℝ) ^ (((24 : ℝ) / 25) * (T : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        _ = ((256 : ℝ) ^ (T : ℕ)) ^ ((24 : ℝ) / 25) := by
            rw [← Real.rpow_natCast (256 : ℝ) T, ← Real.rpow_mul (by positivity), mul_comm]
        _ ≤ (N : ℝ) ^ ((24 : ℝ) / 25) := by
            apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
            exact_mod_cast h256T
    linarith

end OpenProofs.Lib.CollatzScout
