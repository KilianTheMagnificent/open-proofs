import FormalConjectures.ErdosProblems.«535»

/-!
# `Erdos535.erdos_535.variants.lower_bound`

Upstream: `Erdos535.erdos_535.variants.lower_bound` (category research solved), `FormalConjectures/ErdosProblems/535.lean` line 100.
Proof idea: Take `M = ⌊log N / log 4⌋` so `primorial M ≤ 4^M ≤ N` (`primorial_le_four_pow`).
By Chebyshev's elementary lower bound `Chebyshev.pi_ge M`, there are at least `3t` distinct primes
`q (i, j) ≤ M` (`i : Fin t`, `j : Fin 3`) with `t = ⌊π(M) / 3⌋ ≥ log N / (48 log log N)` for
`log N ≥ 1000`. Map each `v : Fin t → Fin 3` to the squarefree product
`a v = ∏ i, ∏_{j ≠ v i} q (i, j)`, which divides `primorial M` and hence lies in `{1, ..., N}`.
Since `q (i, j) ∣ a v ↔ j ≠ v i`, `v ↦ a v` is injective (`|A| = 3^t`), and no three distinct
elements `a v₁, a v₂, a v₃` have equal pairwise GCD: at any coordinate `i` with `v₁ i ≠ v₂ i`,
one of the three primes `q (i, v₁ i), q (i, v₂ i), q (i, v₃ i)` divides two of the three elements
but not the third. Finally `3^t ≥ exp(t) ≥ N^{1 / (48 log log N)}` since `log 3 > 1`.
-/

open ArithmeticFunction
open Filter Real
open scoped omega Omega
open Erdos535

namespace OpenProofs.Erdos535

theorem erdos_535.variants.lower_bound : ∃ c > (0 : ℝ),
    ∀ᶠ (N : ℕ) in atTop,
      (N : ℝ) ^ (c / log (log (N : ℝ))) ≤ (f 3 N : ℝ) := by
  classical
  refine ⟨1 / 48, by norm_num, eventually_atTop.mpr ⟨⌈exp 1000⌉₊, fun N hN => ?_⟩⟩
  have hNe : exp 1000 ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hN)
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (exp_pos 1000) hNe
  let L : ℝ := log (N : ℝ)
  have hL1000 : 1000 ≤ L := by
    have := log_le_log (exp_pos 1000) hNe; rwa [log_exp] at this
  have hlogL_pos : 0 < log L := log_pos (by linarith)
  have hlog2_lo : (1 / 2 : ℝ) < Real.log 2 := by linarith [log_two_gt_d9]
  have hlog2_hi : Real.log 2 < 3 / 4 := by linarith [log_two_lt_d9]
  have hlog4_eq : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, log_pow]; push_cast; ring
  have hlog4_lo : 1 < Real.log 4 := by linarith
  have hlog4_hi : Real.log 4 < 3 / 2 := by linarith
  let M : ℕ := ⌊L / Real.log 4⌋₊
  have hM_le_div : (M : ℝ) ≤ L / Real.log 4 := Nat.floor_le (by positivity)
  have hM_le_L : (M : ℝ) ≤ L := by
    have : L / Real.log 4 ≤ L := by rw [div_le_iff₀ (by linarith)]; nlinarith
    linarith
  have hM_ge_half : L / 2 ≤ (M : ℝ) := by
    have hgt : L / Real.log 4 - 1 < (M : ℝ) := by linarith [Nat.lt_floor_add_one (L / Real.log 4)]
    have h1 : (2 / 3) * L ≤ L / Real.log 4 := by rw [le_div_iff₀ (by linarith)]; nlinarith
    linarith
  have hM_ge48 : (48 : ℝ) ≤ (M : ℝ) := by linarith
  have hlogM_pos : 0 < log (M : ℝ) := log_pos (by linarith)
  have hlogM_le : log (M : ℝ) ≤ log L := log_le_log (by linarith) hM_le_L
  have hlogM1_le : log ((M : ℝ) + 1) ≤ (M : ℝ) / 4 := by
    let w : ℝ := (M : ℝ) / 8
    have hw : 6 ≤ w := by dsimp only [w]; linarith
    have hexp : (M : ℝ) + 1 ≤ exp ((M : ℝ) / 4) := by
      have h1 : w + 1 ≤ exp w := add_one_le_exp w
      have h2 : exp ((M : ℝ) / 4) = (exp w) ^ 2 := by
        rw [sq, ← exp_add]; congr 1; dsimp only [w]; ring
      rw [h2]; nlinarith [show (M : ℝ) = 8 * w by dsimp only [w]; ring]
    have := log_le_log (by linarith : (0 : ℝ) < (M : ℝ) + 1) hexp
    rwa [log_exp] at this
  have hlogL_lt : log L < L / 48 := by
    let z : ℝ := L / 192
    have hz : 5 < z := by dsimp only [z]; linarith
    have h1 : 1 + z ≤ exp z := by linarith [add_one_le_exp z]
    have h2 : exp (L / 48) = (exp z) ^ 4 := by
      rw [← exp_nat_mul]; congr 1; dsimp only [z]; push_cast; ring
    have h3 : (1 + z) ^ 4 ≤ exp (L / 48) := by
      rw [h2]; exact pow_le_pow_left₀ (by linarith) h1 4
    have h4 : L < (1 + z) ^ 4 := by
      have ha : (216 : ℝ) < (1 + z) ^ 3 := by
        have hsq : (36 : ℝ) < (1 + z) ^ 2 := by nlinarith only [hz]
        calc (216 : ℝ) = 36 * 6 := by norm_num
          _ < (1 + z) ^ 2 * 6 := mul_lt_mul_of_pos_right hsq (by norm_num)
          _ < (1 + z) ^ 2 * (1 + z) := mul_lt_mul_of_pos_left (by linarith) (by linarith)
          _ = (1 + z) ^ 3 := by ring
      have hb : 216 * (1 + z) < (1 + z) ^ 4 := by
        calc 216 * (1 + z) < (1 + z) ^ 3 * (1 + z) :=
              mul_lt_mul_of_pos_right ha (by linarith)
          _ = (1 + z) ^ 4 := by ring
      nlinarith [show L = 192 * z by dsimp only [z]; ring]
    have := log_lt_log (by linarith) (lt_of_lt_of_le h4 h3)
    rwa [log_exp] at this
  have hpi_ge : L / 8 / log L ≤ (Nat.primeCounting M : ℝ) := by
    have hcheb := Chebyshev.pi_ge M
    have hnum : L / 8 ≤ (M : ℝ) * Real.log 2 - log ((M : ℝ) + 1) := by nlinarith
    calc L / 8 / log L ≤ L / 8 / log (M : ℝ) :=
          div_le_div_of_nonneg_left (by linarith) hlogM_pos hlogM_le
      _ ≤ ((M : ℝ) * Real.log 2 - log ((M : ℝ) + 1)) / log (M : ℝ) :=
          div_le_div_of_nonneg_right hnum hlogM_pos.le
      _ ≤ (Nat.primeCounting M : ℝ) := by simpa [Nat.cast_add, Nat.cast_one] using hcheb
  let t : ℕ := Nat.primeCounting M / 3
  have ht_ge : L / 48 / log L ≤ (t : ℝ) := by
    have hpi6 : (6 : ℝ) ≤ (Nat.primeCounting M : ℝ) := by
      have : (6 : ℝ) < L / 8 / log L := by rw [lt_div_iff₀ hlogL_pos]; linarith
      linarith
    have hdiv_rem : Nat.primeCounting M ≤ 3 * t + 2 := by omega
    have hdivR : (Nat.primeCounting M : ℝ) ≤ 3 * (t : ℝ) + 2 := by exact_mod_cast hdiv_rem
    have hrel : L / 8 / log L = 6 * (L / 48 / log L) := by ring
    have hu_nn : 0 ≤ L / 48 / log L := div_nonneg (by linarith) hlogL_pos.le
    linarith
  let P : Finset ℕ := (Finset.range (M + 1)).filter Nat.Prime
  have hPcard : P.card = Nat.primeCounting M := by
    rw [Nat.primeCounting_eq_primeCounting'_succ, Nat.primeCounting',
      Nat.count_eq_card_filter_range]
  obtain ⟨Psub, hPsubP, hPsub_card⟩ :=
    Finset.exists_subset_card_eq (show 3 * t ≤ P.card by rw [hPcard]; omega)
  have hcard_eq : Fintype.card Psub = t * 3 := by
    rw [Fintype.card_coe, hPsub_card]; ring
  let eP : Fin t × Fin 3 ≃ Psub :=
    finProdFinEquiv.trans (Fintype.equivFinOfCardEq hcard_eq).symm
  let q : Fin t × Fin 3 → ℕ := fun x => (eP x).val
  have hq_inj : Function.Injective q := fun x y hxy => eP.injective (Subtype.ext hxy)
  have hq_memP : ∀ x, q x ∈ P := fun x => hPsubP (eP x).property
  have hq_prime : ∀ x, (q x).Prime := fun x => (Finset.mem_filter.mp (hq_memP x)).2
  let a : (Fin t → Fin 3) → ℕ := fun v =>
    ∏ i : Fin t, ∏ j ∈ (Finset.univ : Finset (Fin 3)).erase (v i), q (i, j)
  have hdvd_iff : ∀ (v : Fin t → Fin 3) (i : Fin t) (j : Fin 3), q (i, j) ∣ a v ↔ j ≠ v i := by
    intro v i j
    constructor
    · intro hdvd
      obtain ⟨i', _, hi'⟩ := ((hq_prime (i, j)).prime.dvd_finsetProd_iff _).mp hdvd
      obtain ⟨j', hj', hj'dvd⟩ := ((hq_prime (i, j)).prime.dvd_finsetProd_iff _).mp hi'
      have heq : q (i, j) = q (i', j') :=
        (Nat.prime_dvd_prime_iff_eq (hq_prime _) (hq_prime _)).mp hj'dvd
      have hpair : (i, j) = (i', j') := hq_inj heq
      cases hpair
      exact (Finset.mem_erase.mp hj').1
    · intro hne
      exact dvd_trans
        (Finset.dvd_prod_of_mem (fun j' : Fin 3 => q (i, j'))
          (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩))
        (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
  have ha_inj : Function.Injective a := by
    intro v₁ v₂ h
    funext i
    by_contra hne
    have h1 : q (i, v₁ i) ∣ a v₂ := (hdvd_iff v₂ i (v₁ i)).mpr hne
    rw [← h] at h1
    exact (hdvd_iff v₁ i (v₁ i)).mp h1 rfl
  have ha_mem_Icc : ∀ v : Fin t → Fin 3, a v ∈ Finset.Icc 1 N := fun v => by
    have hpos : 1 ≤ a v :=
      Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => (hq_prime (i, j)).pos
    let idx : Finset (Σ _ : Fin t, Fin 3) :=
      Finset.univ.sigma fun i => (Finset.univ : Finset (Fin 3)).erase (v i)
    let Sv : Finset ℕ := idx.image fun x => q (x.1, x.2)
    have ha_eq : a v = ∏ p ∈ Sv, p := by
      dsimp only [Sv]
      rw [Finset.prod_image]
      · dsimp only [a, idx]
        exact (Finset.prod_sigma Finset.univ _ (fun x : Σ _ : Fin t, Fin 3 => q (x.1, x.2))).symm
      · rintro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ heq
        have hp := hq_inj heq; cases hp; rfl
    have hSvP : Sv ⊆ P := by
      intro p hp
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hp
      exact hq_memP (x.1, x.2)
    have hle_prim : a v ≤ primorial M := by
      rw [ha_eq]
      exact Nat.le_of_dvd (primorial_pos M) (Finset.prod_dvd_prod_of_subset Sv P id hSvP)
    have h4M_le : 4 ^ M ≤ N := by
      have hR : ((4 ^ M : ℕ) : ℝ) ≤ (N : ℝ) := by
        calc ((4 ^ M : ℕ) : ℝ) = (4 : ℝ) ^ M := by push_cast; rfl
          _ = (exp (Real.log 4)) ^ M := by rw [exp_log (by norm_num)]
          _ = exp ((M : ℝ) * Real.log 4) := (exp_nat_mul _ _).symm
          _ ≤ exp L := exp_le_exp.mpr ((le_div_iff₀ (by linarith)).mp hM_le_div)
          _ = (N : ℝ) := exp_log hN_pos
      exact_mod_cast hR
    exact Finset.mem_Icc.mpr ⟨hpos, (hle_prim.trans (primorial_le_four_pow M)).trans h4M_le⟩
  let A : Finset ℕ := (Finset.univ : Finset (Fin t → Fin 3)).image a
  have hAcard : A.card = 3 ^ t := by
    rw [Finset.card_image_of_injective _ ha_inj, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin]
  have hAsub : A ⊆ Finset.Icc 1 N := fun x hx => by
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hx; exact ha_mem_Icc v
  have hno_sun : ∀ S ⊆ A, S.card = 3 →
      ¬ (∃ d, (S : Set ℕ).Pairwise fun x y => Nat.gcd x y = d) := by
    intro S hSA hScard ⟨d, hpair⟩
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hScard
    have hxA : x ∈ A := hSA (show x ∈ ({x, y, z} : Finset ℕ) by simp)
    have hyA : y ∈ A := hSA (show y ∈ ({x, y, z} : Finset ℕ) by simp)
    have hzA : z ∈ A := hSA (show z ∈ ({x, y, z} : Finset ℕ) by simp)
    obtain ⟨v₁, _, rfl⟩ := Finset.mem_image.mp hxA
    obtain ⟨v₂, _, rfl⟩ := Finset.mem_image.mp hyA
    obtain ⟨v₃, _, rfl⟩ := Finset.mem_image.mp hzA
    have h12 : Nat.gcd (a v₁) (a v₂) = d := hpair (by simp) (by simp) hxy
    have h13 : Nat.gcd (a v₁) (a v₃) = d := hpair (by simp) (by simp) hxz
    have h23 : Nat.gcd (a v₂) (a v₃) = d := hpair (by simp) (by simp) hyz
    have hv12 : v₁ ≠ v₂ := fun h => hxy (congrArg a h)
    have ⟨i, hi⟩ : ∃ i, v₁ i ≠ v₂ i := by
      by_contra hall; push Not at hall; exact hv12 (funext hall)
    by_cases h31 : v₃ i = v₁ i
    · have hp1 : q (i, v₂ i) ∣ a v₁ := (hdvd_iff v₁ i (v₂ i)).mpr hi.symm
      have hp3 : q (i, v₂ i) ∣ a v₃ := (hdvd_iff v₃ i (v₂ i)).mpr (by rw [h31]; exact hi.symm)
      have hpd : q (i, v₂ i) ∣ d := h13 ▸ Nat.dvd_gcd hp1 hp3
      exact (hdvd_iff v₂ i (v₂ i)).mp (dvd_trans (h12.symm ▸ hpd) (Nat.gcd_dvd_right _ _)) rfl
    · by_cases h32 : v₃ i = v₂ i
      · have hp2 : q (i, v₁ i) ∣ a v₂ := (hdvd_iff v₂ i (v₁ i)).mpr hi
        have hp3 : q (i, v₁ i) ∣ a v₃ := (hdvd_iff v₃ i (v₁ i)).mpr (by rw [h32]; exact hi)
        have hpd : q (i, v₁ i) ∣ d := h23 ▸ Nat.dvd_gcd hp2 hp3
        exact (hdvd_iff v₁ i (v₁ i)).mp (dvd_trans (h12.symm ▸ hpd) (Nat.gcd_dvd_left _ _)) rfl
      · have hp1 : q (i, v₃ i) ∣ a v₁ := (hdvd_iff v₁ i (v₃ i)).mpr h31
        have hp2 : q (i, v₃ i) ∣ a v₂ := (hdvd_iff v₂ i (v₃ i)).mpr h32
        have hpd : q (i, v₃ i) ∣ d := h12 ▸ Nat.dvd_gcd hp1 hp2
        exact (hdvd_iff v₃ i (v₃ i)).mp (dvd_trans (h13.symm ▸ hpd) (Nat.gcd_dvd_right _ _)) rfl
  have hf_ge : 3 ^ t ≤ f 3 N := by
    unfold f
    refine le_csSup ⟨N, ?_⟩ ⟨A, hAsub, hno_sun, hAcard⟩
    rintro k ⟨B, hBsub, _, rfl⟩
    exact (Finset.card_le_card hBsub).trans (by simp [Nat.card_Icc])
  have hlog3 : (1 : ℝ) ≤ Real.log 3 := by
    have : exp 1 < 3 := lt_trans exp_one_lt_d9 (by norm_num)
    have := log_lt_log (exp_pos 1) this
    rw [log_exp] at this; exact this.le
  calc (N : ℝ) ^ ((1 / 48 : ℝ) / log (log (N : ℝ)))
      = exp (L * ((1 / 48 : ℝ) / log L)) := rpow_def_of_pos hN_pos _
    _ = exp (L / 48 / log L) := by congr 1; ring
    _ ≤ exp ((t : ℝ) * Real.log 3) :=
          exp_le_exp.mpr (by nlinarith [show (0 : ℝ) ≤ t from Nat.cast_nonneg t])
    _ = (exp (Real.log 3)) ^ t := exp_nat_mul _ _
    _ = ((3 ^ t : ℕ) : ℝ) := by rw [exp_log (by norm_num)]; push_cast; rfl
    _ ≤ (f 3 N : ℝ) := by exact_mod_cast hf_ge

end OpenProofs.Erdos535
