import FormalConjectures.ErdosProblems.«4»

/-!
# `Erdos4.erdos_4.variants.rankin`

Upstream: `Erdos4.erdos_4.variants.rankin` (category research solved), `FormalConjectures/ErdosProblems/4.lean` line 48.
Proof idea: We give an elementary, self-contained proof of Rankin's 1938 prime gap theorem using
only Chebyshev estimates, Rankin's trick, a finite Euler product, a greedy sieve, and the Chinese
Remainder Theorem. For a large parameter `M` with `x = 4M`, `L₁ = log x`, `L₂ = log L₁`, `L₃ = log L₂`,
we set `Y = ⌊exp((1/100) L₁ L₃ / L₂)⌋₊` and `U = ⌊(1/20000) x L₁ L₃ / L₂²⌋₊`, and cover `[1, U]`
by congruence classes mod primes `p ≤ 4M` in three stages: (1) assign residue `0` for `p ∈ (Y, M]`,
leaving only `Y`-smooth numbers `T₁` and integers `T₂` having a prime factor `> M`; (2) greedily
assign residues for `p ≤ Y` by pigeonhole, shrinking the survivor set by `∏_{p ≤ Y} (1 - 1/p) ≤ 1 / log(Y + 1)`;
(3) cover each remaining survivor individually by a distinct prime in `(M, 4M]`, which suffices
because Rankin's trick over exponential prime shells bounds `|T₁| ≤ x / (8 L₁)`, Chebyshev's upper
bound bounds `|T₂| * ∏_{p ≤ Y} (1 - 1/p) ≤ x / (10 L₁)`, and Chebyshev's lower bound gives at least
`x / (4 L₁)` primes in `(M, 4M]`. CRT then yields `N ∈ [(4M)#, 2 (4M)#)` with `(N, N + U]` composite,
producing arbitrarily large `n` with `p_{n+1} - p_n > U ≥ (1/320000) * log(log n) * log(log(log(log n))) / (log(log(log n)))^2 * log n`.
-/

open Real Finset
open Erdos4

namespace OpenProofs.Erdos4

section RankinHelpers

open scoped Classical

/- ### Section 1: Elementary real, harmonic, and monotonicity bounds -/

private lemma rankin_sum_inv_Icc_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ k ∈ Icc 1 N, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log (N : ℝ) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
    have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
      push_cast
      have hdiv_pos : (0 : ℝ) < (k : ℝ) / ((k : ℝ) + 1) := div_pos hk_pos hk1_pos
      have hlog := Real.log_le_sub_one_of_pos hdiv_pos
      rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at hlog
      have hsub : (k : ℝ) / ((k : ℝ) + 1) - 1 = -(1 / ((k : ℝ) + 1)) := by
        field_simp [hk1_pos.ne']
        ring
      linarith
    linarith

private lemma rankin_log_add_one_le_sum_inv (N : ℕ) :
    Real.log ((N : ℝ) + 1) ≤ ∑ k ∈ Icc 1 N, (1 : ℝ) / (k : ℝ) := by
  induction N with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk2_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hstep : Real.log (((k + 1 : ℕ) : ℝ) + 1) - Real.log ((k : ℝ) + 1) ≤
        (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by
      push_cast
      have hdiv_pos : (0 : ℝ) < ((k : ℝ) + 1 + 1) / ((k : ℝ) + 1) := by positivity
      have hlog := Real.log_le_sub_one_of_pos hdiv_pos
      rw [Real.log_div (by linarith) hk1_pos.ne'] at hlog
      have hsub : ((k : ℝ) + 1 + 1) / ((k : ℝ) + 1) - 1 = 1 / ((k : ℝ) + 1) := by
        field_simp [hk1_pos.ne']
        ring
      linarith
    linarith

private lemma rankin_sum_rpow_neg_three_halves_aux (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Icc 2 N, (n : ℝ) ^ (-(3 : ℝ) / 2) ≤ 2 - 2 / Real.sqrt (N : ℝ) := by
  induction N, hN using Nat.le_induction with
  | base =>
    simp
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ k + 1)]
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    set a : ℝ := Real.sqrt (k : ℝ)
    set b : ℝ := Real.sqrt ((k + 1 : ℕ) : ℝ)
    have ha_pos : 0 < a := Real.sqrt_pos.mpr hk_pos
    have hb_pos : 0 < b := Real.sqrt_pos.mpr hk1_pos
    have ha_sq : a ^ 2 = (k : ℝ) := Real.sq_sqrt hk_pos.le
    have hb_sq : b ^ 2 = ((k + 1 : ℕ) : ℝ) := Real.sq_sqrt hk1_pos.le
    have hab : a ≤ b := Real.sqrt_le_sqrt (by exact_mod_cast (Nat.le_succ k))
    have hb_cube : ((k + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 2) = (b ^ 3)⁻¹ := by
      have hr : ((k + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) = b ^ 3 := by
        have h1 : (3 : ℝ) / 2 = 1 + 1 / 2 := by norm_num
        rw [h1, Real.rpow_add hk1_pos, Real.rpow_one, ← Real.sqrt_eq_rpow]
        change ((k + 1 : ℕ) : ℝ) * b = b ^ 3
        rw [← hb_sq]
        ring
      rw [show (-(3 : ℝ) / 2) = -((3 : ℝ) / 2) by ring, Real.rpow_neg hk1_pos.le, hr]
    have hstep : ((k + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 2) ≤ 2 / a - 2 / b := by
      rw [hb_cube, ← one_div]
      rw [div_sub_div _ _ ha_pos.ne' hb_pos.ne']
      rw [div_le_div_iff₀ (pow_pos hb_pos 3) (mul_pos ha_pos hb_pos)]
      have hdiff : b ^ 2 - a ^ 2 = 1 := by
        rw [hb_sq, ha_sq]
        push_cast
        ring
      have hmul : (2 * b - 2 * a) * (b + a) = 2 := by
        nlinarith [hdiff]
      have hba_pos : 0 < b + a := by linarith
      have hle : a * b * (b + a) ≤ 2 * b ^ 3 := by nlinarith
      have hstep2 : 1 * (a * b) * (b + a) ≤ (2 * b - a * 2) * b ^ 3 * (b + a) := by
        have hre : (2 * b - a * 2) * b ^ 3 * (b + a) = (2 * b - 2 * a) * (b + a) * b ^ 3 := by ring
        rw [hre, hmul]
        linarith
      nlinarith
    linarith

private lemma rankin_sum_rpow_neg_three_halves_le (N : ℕ) :
    ∑ n ∈ Icc 2 N, (n : ℝ) ^ (-(3 : ℝ) / 2) ≤ 2 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have h := rankin_sum_rpow_neg_three_halves_aux N hN
    have hnn : 0 ≤ 2 / Real.sqrt (N : ℝ) := by positivity
    linarith

private lemma rankin_exp_sub_one_div_mono {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    (Real.exp s - 1) / s ≤ (Real.exp t - 1) / t := by
  have ht : 0 < t := lt_of_lt_of_le hs hst
  have hconv := convexOn_exp.2 (Set.mem_univ t) (Set.mem_univ (0 : ℝ))
    (div_nonneg hs.le ht.le) (sub_nonneg.mpr ((div_le_one ht).mpr hst)) (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at hconv
  have hst_eq : s / t * t = s := div_mul_cancel₀ s ht.ne'
  rw [hst_eq] at hconv
  have h1 : Real.exp s - 1 ≤ (s / t) * (Real.exp t - 1) := by linarith
  rw [div_le_iff₀ hs]
  calc
    Real.exp s - 1 ≤ (s / t) * (Real.exp t - 1) := h1
    _ = (Real.exp t - 1) / t * s := by ring

private lemma rankin_div_log_sq_mono {u v : ℝ} (hu : Real.exp 2 ≤ u) (huv : u ≤ v) :
    u / (Real.log u) ^ 2 ≤ v / (Real.log v) ^ 2 := by
  have hu_pos : 0 < u := lt_of_lt_of_le (Real.exp_pos 2) hu
  have hv_pos : 0 < v := lt_of_lt_of_le hu_pos huv
  set a : ℝ := Real.log u
  set b : ℝ := Real.log v
  have ha2 : 2 ≤ a := by
    have := Real.log_le_log (Real.exp_pos 2) hu
    rwa [Real.log_exp] at this
  have hab : a ≤ b := Real.log_le_log hu_pos huv
  have ha_pos : 0 < a := by linarith
  have hb_pos : 0 < b := by linarith
  set d : ℝ := b - a
  have hd_nn : 0 ≤ d := sub_nonneg.mpr hab
  have hba : b / a ≤ 1 + d / 2 := by
    rw [div_le_iff₀ ha_pos]
    dsimp only [d]
    nlinarith
  have hexp_half : 1 + d / 2 ≤ Real.exp (d / 2) := by
    linarith [Real.add_one_le_exp (d / 2)]
  have hsq : (b / a) ^ 2 ≤ Real.exp d := by
    have hle : b / a ≤ Real.exp (d / 2) := hba.trans hexp_half
    have hnn : 0 ≤ b / a := div_nonneg hb_pos.le ha_pos.le
    calc
      (b / a) ^ 2 ≤ (Real.exp (d / 2)) ^ 2 := sq_le_sq' (by linarith) hle
      _ = Real.exp d := by
        rw [sq, ← Real.exp_add]
        congr 1; ring
  have hexp_d : Real.exp d = v / u := by
    dsimp only [d, a, b]
    rw [Real.exp_sub, Real.exp_log hv_pos, Real.exp_log hu_pos]
  rw [hexp_d, div_pow] at hsq
  rw [div_le_div_iff₀ (sq_pos_of_pos ha_pos) (sq_pos_of_pos hb_pos)]
  have hmul := (div_le_div_iff₀ (sq_pos_of_pos ha_pos) hu_pos).mp hsq
  linarith

private lemma rankin_neg_log_one_sub_le {r : ℝ} (hr0 : 0 < r) (hr : r ≤ 2 / 3) :
    -Real.log (1 - r) ≤ r + 3 * r ^ 2 := by
  have h1r_pos : 0 < 1 - r := by linarith
  have h1r_ge : (1 : ℝ) / 3 ≤ 1 - r := by linarith
  have hlog : -Real.log (1 - r) = Real.log ((1 - r)⁻¹) := by rw [Real.log_inv]
  rw [hlog]
  have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr h1r_pos)
  have h2 : (1 - r)⁻¹ - 1 = r + r ^ 2 / (1 - r) := by
    field_simp [h1r_pos.ne']
    ring
  have h3 : r ^ 2 / (1 - r) ≤ 3 * r ^ 2 := by
    rw [div_le_iff₀ h1r_pos]
    nlinarith [sq_nonneg r]
  linarith

private lemma rankin_log_four_le_three_halves : Real.log 4 ≤ 3 / 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  have h2 := Real.log_two_lt_d9
  norm_num at h2 ⊢
  linarith

private lemma rankin_exp_one_mul_log_four_le_four : Real.exp 1 * Real.log 4 ≤ 4 := by
  have he := Real.exp_one_lt_d9
  have h2 := Real.log_two_lt_d9
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    ring
  have he_nn : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
  have h2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  nlinarith

/- ### Section 2: Smooth numbers and finite Euler product -/

private def rankinPrimesIoc (a b : ℕ) : Finset ℕ :=
  (Ioc a b).filter Nat.Prime

private noncomputable def rankinSmooth (U : ℕ) (P : Finset ℕ) : Finset ℕ :=
  (Icc 1 U).filter (fun m => ∀ p, p.Prime → p ∣ m → p ∈ P)

private noncomputable def rankinLargePrime (M U : ℕ) : Finset ℕ :=
  (Icc 1 U).filter (fun m => ∃ q, q.Prime ∧ M < q ∧ q ∣ m)

private lemma rankin_sum_smooth_rpow_le_prod {U : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) {r : ℝ} (hr : 0 < r) :
    ∑ m ∈ rankinSmooth U P, (m : ℝ) ^ (-r) ≤ ∏ p ∈ P, (1 - (p : ℝ) ^ (-r))⁻¹ := by
  classical
  induction P using Finset.induction with
  | empty =>
    rw [Finset.prod_empty]
    have hsub : rankinSmooth U ∅ ⊆ {1} := by
      intro m hm
      simp only [rankinSmooth, mem_filter, mem_Icc, mem_singleton] at hm ⊢
      by_contra hne
      have hm1 : m ≠ 1 := hne
      have hpf : m.minFac.Prime := Nat.minFac_prime hm1
      have hdvd : m.minFac ∣ m := Nat.minFac_dvd m
      exact Finset.notMem_empty _ (hm.2 m.minFac hpf hdvd)
    calc
      ∑ m ∈ rankinSmooth U ∅, (m : ℝ) ^ (-r)
        ≤ ∑ m ∈ ({1} : Finset ℕ), (m : ℝ) ^ (-r) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ => Real.rpow_nonneg (Nat.cast_nonneg m) _)
      _ = 1 := by simp
  | @insert q P hq ih =>
    have hqP : q.Prime := hP q (mem_insert_self q P)
    have hP' : ∀ p ∈ P, p.Prime := fun p hp => hP p (mem_insert_of_mem hp)
    have hih := ih hP'
    rw [Finset.prod_insert hq]
    set f : ℕ → ℕ × ℕ := fun m => (m.factorization q, m / q ^ (m.factorization q))
    have hmaps : ∀ m ∈ rankinSmooth U (insert q P),
        f m ∈ (range (U + 1)) ×ˢ (rankinSmooth U P) := by
      intro m hm
      simp only [rankinSmooth, mem_filter, mem_Icc] at hm
      have hm0 : m ≠ 0 := by omega
      have hdvd : q ^ (m.factorization q) ∣ m := Nat.ordProj_dvd m q
      have hpow_le : q ^ (m.factorization q) ≤ m := Nat.le_of_dvd (by omega) hdvd
      have he_lt : m.factorization q < U + 1 := by
        have h1 : m.factorization q < q ^ (m.factorization q) := Nat.lt_pow_self hqP.one_lt
        omega
      set m' : ℕ := m / q ^ (m.factorization q)
      have hm_eq : q ^ (m.factorization q) * m' = m := Nat.mul_div_cancel' hdvd
      have hm'_pos : 1 ≤ m' :=
        Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hm_eq; exact hm0 hm_eq.symm
      have hm'_le : m' ≤ U := by
        have : m' ≤ m := Nat.div_le_self m _
        omega
      have hnotdvd : ¬ q ∣ m' := by
        intro hqm'
        have hpow_dvd : q ^ (m.factorization q + 1) ∣ m :=
          calc
            q ^ (m.factorization q + 1) = q ^ (m.factorization q) * q := pow_succ _ _
            _ ∣ q ^ (m.factorization q) * m' := Nat.mul_dvd_mul_left _ hqm'
            _ = m := hm_eq
        have hle := (hqP.pow_dvd_iff_le_factorization hm0).mp hpow_dvd
        omega
      have hm'_smooth : ∀ p, p.Prime → p ∣ m' → p ∈ P := by
        intro p hp hpm'
        have hpm : p ∣ m := dvd_trans hpm' ⟨q ^ (m.factorization q), by rw [mul_comm]; exact hm_eq.symm⟩
        have hpin := hm.2 p hp hpm
        rcases mem_insert.mp hpin with rfl | hmem
        · exact False.elim (hnotdvd hpm')
        · exact hmem
      simp only [f, mem_product, mem_range, rankinSmooth, mem_filter, mem_Icc]
      exact ⟨he_lt, ⟨hm'_pos, hm'_le⟩, hm'_smooth⟩
    have hinj : Set.InjOn f (rankinSmooth U (insert q P)) := by
      intro m₁ _ m₂ _ hfeq
      have h1 : q ^ (m₁.factorization q) * (m₁ / q ^ (m₁.factorization q)) = m₁ :=
        Nat.mul_div_cancel' (Nat.ordProj_dvd m₁ q)
      have h2 : q ^ (m₂.factorization q) * (m₂ / q ^ (m₂.factorization q)) = m₂ :=
        Nat.mul_div_cancel' (Nat.ordProj_dvd m₂ q)
      have hfst : m₁.factorization q = m₂.factorization q := congr_arg Prod.fst hfeq
      have hsnd : m₁ / q ^ (m₁.factorization q) = m₂ / q ^ (m₂.factorization q) :=
        congr_arg Prod.snd hfeq
      rw [← h1, ← h2, hsnd, hfst]
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqP.pos
    have hval : ∀ m ∈ rankinSmooth U (insert q P),
        (m : ℝ) ^ (-r) = ((q : ℝ) ^ (-r)) ^ (f m).1 * ((f m).2 : ℝ) ^ (-r) := by
      intro m hm
      have hmul : (m : ℝ) = ((q : ℝ) ^ (f m).1) * ((f m).2 : ℝ) := by
        have := Nat.mul_div_cancel' (Nat.ordProj_dvd m q)
        exact_mod_cast this.symm
      rw [hmul, Real.mul_rpow (by positivity) (Nat.cast_nonneg _)]
      congr 1
      rw [← Real.rpow_natCast (q : ℝ) (f m).1, ← Real.rpow_mul hq_pos.le,
        ← Real.rpow_natCast ((q : ℝ) ^ (-r)) (f m).1, ← Real.rpow_mul hq_pos.le]
      congr 1
      ring
    have hsum_img : ∑ m ∈ rankinSmooth U (insert q P), (m : ℝ) ^ (-r) =
        ∑ x ∈ (rankinSmooth U (insert q P)).image f,
          ((q : ℝ) ^ (-r)) ^ x.1 * (x.2 : ℝ) ^ (-r) := by
      rw [Finset.sum_image hinj]
      exact Finset.sum_congr rfl hval
    have himg_sub : (rankinSmooth U (insert q P)).image f ⊆
        (range (U + 1)) ×ˢ (rankinSmooth U P) := by
      intro x hx
      rcases mem_image.mp hx with ⟨m, hm, rfl⟩
      exact hmaps m hm
    have hqr_pos : (0 : ℝ) < (q : ℝ) ^ (-r) := Real.rpow_pos_of_pos hq_pos (-r)
    have hqr_lt_one : (q : ℝ) ^ (-r) < 1 := by
      have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hqP.one_lt
      exact Real.rpow_lt_one_of_one_lt_of_neg hq1 (neg_lt_zero.mpr hr)
    have hgeom : ∑ e ∈ range (U + 1), ((q : ℝ) ^ (-r)) ^ e ≤ (1 - (q : ℝ) ^ (-r))⁻¹ := by
      rw [geom_sum_eq hqr_lt_one.ne]
      have hden_pos : 0 < 1 - (q : ℝ) ^ (-r) := sub_pos.mpr hqr_lt_one
      have hpow_nn : 0 ≤ ((q : ℝ) ^ (-r)) ^ (U + 1) := pow_nonneg hqr_pos.le _
      rw [show (((q : ℝ) ^ (-r)) ^ (U + 1) - 1) / ((q : ℝ) ^ (-r) - 1) =
          (1 - ((q : ℝ) ^ (-r)) ^ (U + 1)) / (1 - (q : ℝ) ^ (-r)) by
            have hne : (q : ℝ) ^ (-r) - 1 ≠ 0 := sub_ne_zero.mpr hqr_lt_one.ne
            have hne2 : 1 - (q : ℝ) ^ (-r) ≠ 0 := hden_pos.ne'
            field_simp [hne, hne2]; ring]
      rw [inv_eq_one_div]
      exact div_le_div_of_nonneg_right (by linarith) hden_pos.le
    calc
      ∑ m ∈ rankinSmooth U (insert q P), (m : ℝ) ^ (-r)
        = ∑ x ∈ (rankinSmooth U (insert q P)).image f,
            ((q : ℝ) ^ (-r)) ^ x.1 * (x.2 : ℝ) ^ (-r) := hsum_img
      _ ≤ ∑ x ∈ (range (U + 1)) ×ˢ (rankinSmooth U P),
            ((q : ℝ) ^ (-r)) ^ x.1 * (x.2 : ℝ) ^ (-r) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg himg_sub
          intro x _ _
          exact mul_nonneg (pow_nonneg hqr_pos.le _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      _ = (∑ e ∈ range (U + 1), ((q : ℝ) ^ (-r)) ^ e) *
            (∑ m' ∈ rankinSmooth U P, (m' : ℝ) ^ (-r)) := by
          rw [Finset.sum_product]
          dsimp only
          rw [← Finset.sum_mul_sum]
      _ ≤ (1 - (q : ℝ) ^ (-r))⁻¹ * ∏ p ∈ P, (1 - (p : ℝ) ^ (-r))⁻¹ := by
          apply mul_le_mul hgeom hih
          · exact Finset.sum_nonneg (fun m _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
          · exact inv_nonneg.mpr (sub_nonneg.mpr hqr_lt_one.le)

private lemma rankin_prod_one_sub_inv_primes_le (Y : ℕ) (hY : 1 ≤ Y) :
    ∏ p ∈ rankinPrimesIoc 0 Y, (1 - 1 / (p : ℝ)) ≤ 1 / Real.log ((Y : ℝ) + 1) := by
  have hP : ∀ p ∈ rankinPrimesIoc 0 Y, p.Prime := fun p hp => (mem_filter.mp hp).2
  have hsmooth_eq : rankinSmooth Y (rankinPrimesIoc 0 Y) = Icc 1 Y := by
    ext m
    simp only [rankinSmooth, rankinPrimesIoc, mem_filter, mem_Icc, mem_Ioc, and_iff_left_iff_imp]
    intro hm p hp hpm
    exact ⟨⟨hp.pos, Nat.le_trans (Nat.le_of_dvd (by omega) hpm) hm.2⟩, hp⟩
  have heuler := rankin_sum_smooth_rpow_le_prod (U := Y) (P := rankinPrimesIoc 0 Y) hP zero_lt_one
  rw [hsmooth_eq] at heuler
  have hsum_eq : ∑ m ∈ Icc 1 Y, (m : ℝ) ^ (-(1 : ℝ)) = ∑ m ∈ Icc 1 Y, (1 : ℝ) / (m : ℝ) := by
    apply Finset.sum_congr rfl
    intro m _
    rw [Real.rpow_neg_one, one_div]
  have hprod_eq : ∏ p ∈ rankinPrimesIoc 0 Y, (1 - (p : ℝ) ^ (-(1 : ℝ)))⁻¹ =
      (∏ p ∈ rankinPrimesIoc 0 Y, (1 - 1 / (p : ℝ)))⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    apply Finset.prod_congr rfl
    intro p _
    rw [Real.rpow_neg_one, one_div]
  rw [hsum_eq, hprod_eq] at heuler
  have hlog_le : Real.log ((Y : ℝ) + 1) ≤ (∏ p ∈ rankinPrimesIoc 0 Y, (1 - 1 / (p : ℝ)))⁻¹ :=
    (rankin_log_add_one_le_sum_inv Y).trans heuler
  have hlog_pos : 0 < Real.log ((Y : ℝ) + 1) := by
    apply Real.log_pos
    have : (1 : ℝ) ≤ Y := by exact_mod_cast hY
    linarith
  have hprod_pos : 0 < ∏ p ∈ rankinPrimesIoc 0 Y, (1 - 1 / (p : ℝ)) := by
    apply Finset.prod_pos
    intro p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (mem_filter.mp hp).2.two_le
    have : (1 : ℝ) / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    linarith
  rw [le_div_iff₀ hlog_pos]
  have hmul := mul_le_mul_of_nonneg_left hlog_le hprod_pos.le
  rw [mul_inv_cancel₀ hprod_pos.ne'] at hmul
  linarith

private lemma rankin_prod_one_sub_inv_primes_le_one (Y : ℕ) :
    ∏ p ∈ rankinPrimesIoc 0 Y, (1 - 1 / (p : ℝ)) ≤ 1 := by
  apply Finset.prod_le_one
  · intro p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (mem_filter.mp hp).2.two_le
    have : (1 : ℝ) / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    linarith
  · intro p hp
    have hnn : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
    linarith

private lemma rankin_card_smooth_le (U Y : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ((rankinSmooth U (rankinPrimesIoc 0 Y)).card : ℝ) ≤
      (U : ℝ) ^ δ * ∏ p ∈ rankinPrimesIoc 0 Y, (1 - (p : ℝ) ^ (-δ))⁻¹ := by
  have hP : ∀ p ∈ rankinPrimesIoc 0 Y, p.Prime := fun p hp => (mem_filter.mp hp).2
  have h1 : ((rankinSmooth U (rankinPrimesIoc 0 Y)).card : ℝ) ≤
      ∑ m ∈ rankinSmooth U (rankinPrimesIoc 0 Y), (U : ℝ) ^ δ * (m : ℝ) ^ (-δ) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    push_cast
    apply Finset.sum_le_sum
    intro m hm
    simp only [rankinSmooth, mem_filter, mem_Icc] at hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hmu : (m : ℝ) ≤ (U : ℝ) := by exact_mod_cast hm.1.2
    have hpow : (m : ℝ) ^ δ ≤ (U : ℝ) ^ δ := Real.rpow_le_rpow hm_pos.le hmu hδ.le
    have hinv : (m : ℝ) ^ δ * (m : ℝ) ^ (-δ) = 1 := by
      rw [← Real.rpow_add hm_pos, add_neg_cancel, Real.rpow_zero]
    calc
      (1 : ℝ) = (m : ℝ) ^ δ * (m : ℝ) ^ (-δ) := hinv.symm
      _ ≤ (U : ℝ) ^ δ * (m : ℝ) ^ (-δ) :=
        mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hm_pos.le _)
  calc
    ((rankinSmooth U (rankinPrimesIoc 0 Y)).card : ℝ)
      ≤ ∑ m ∈ rankinSmooth U (rankinPrimesIoc 0 Y), (U : ℝ) ^ δ * (m : ℝ) ^ (-δ) := h1
    _ = (U : ℝ) ^ δ * ∑ m ∈ rankinSmooth U (rankinPrimesIoc 0 Y), (m : ℝ) ^ (-δ) := by
        rw [← Finset.mul_sum]
    _ ≤ (U : ℝ) ^ δ * ∏ p ∈ rankinPrimesIoc 0 Y, (1 - (p : ℝ) ^ (-δ))⁻¹ :=
        mul_le_mul_of_nonneg_left (rankin_sum_smooth_rpow_le_prod hP hδ)
          (Real.rpow_nonneg (Nat.cast_nonneg U) _)

/- ### Section 3: Chebyshev bounds and exponential shell sum -/

private lemma rankin_theta_nat_eq_sum (n : ℕ) :
    Chebyshev.theta (n : ℝ) = ∑ p ∈ rankinPrimesIoc 0 n, Real.log (p : ℝ) := by
  simp [Chebyshev.theta, rankinPrimesIoc, Nat.floor_natCast]

private lemma rankin_theta_sub_eq_sum {a b : ℕ} (hab : a ≤ b) :
    Chebyshev.theta (b : ℝ) - Chebyshev.theta (a : ℝ) =
      ∑ p ∈ rankinPrimesIoc a b, Real.log (p : ℝ) := by
  rw [rankin_theta_nat_eq_sum, rankin_theta_nat_eq_sum]
  have hunion : rankinPrimesIoc 0 b = rankinPrimesIoc 0 a ∪ rankinPrimesIoc a b := by
    ext p
    simp only [rankinPrimesIoc, mem_filter, mem_Ioc, mem_union]
    constructor
    · rintro ⟨⟨h0, hpb⟩, hp⟩
      by_cases hpa : p ≤ a
      · exact Or.inl ⟨⟨h0, hpa⟩, hp⟩
      · exact Or.inr ⟨⟨by omega, hpb⟩, hp⟩
    · rintro (⟨⟨h0, hpa⟩, hp⟩ | ⟨⟨hpa, hpb⟩, hp⟩)
      · exact ⟨⟨h0, hpa.trans hab⟩, hp⟩
      · exact ⟨⟨by omega, hpb⟩, hp⟩
  have hdisj : Disjoint (rankinPrimesIoc 0 a) (rankinPrimesIoc a b) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [rankinPrimesIoc, mem_filter, mem_Ioc] at hp1 hp2
    omega
  rw [hunion, Finset.sum_union hdisj, add_sub_cancel_left]

private lemma rankin_card_primesIoc_four_mul_ge {M : ℕ} (hM : 134 ^ 4 ≤ M) :
    (M : ℝ) / Real.log (4 * (M : ℝ)) ≤ ((rankinPrimesIoc M (4 * M)).card : ℝ) := by
  have hM1 : 1 ≤ M := by omega
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hlogpos : 0 < Real.log (4 * (M : ℝ)) := by
    apply Real.log_pos
    have : (1 : ℝ) ≤ M := by exact_mod_cast hM1
    linarith
  have h14 : (134 : ℝ) ≤ (M : ℝ) ^ ((1 : ℝ) / 4) := by
    have hM' : (134 : ℝ) ^ (4 : ℝ) ≤ (M : ℝ) := by
      have : (134 ^ 4 : ℕ) ≤ M := hM
      exact_mod_cast this
    calc
      (134 : ℝ) = ((134 : ℝ) ^ (4 : ℝ)) ^ ((1 : ℝ) / 4) := by
        rw [← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ (M : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow (by positivity) hM' (by norm_num)
  have hlog8 : Real.log (8 * (M : ℝ)) ≤ 8 * (M : ℝ) ^ ((1 : ℝ) / 4) := by
    have h1 := Real.log_le_rpow_div (x := 8 * (M : ℝ)) (ε := 1 / 4) (by positivity) (by norm_num)
    have h8 : (8 : ℝ) ^ ((1 : ℝ) / 4) ≤ 2 := by
      calc
        (8 : ℝ) ^ ((1 : ℝ) / 4) ≤ ((2 : ℝ) ^ (4 : ℝ)) ^ ((1 : ℝ) / 4) :=
          Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
        _ = 2 := by rw [← Real.rpow_mul (by norm_num)]; norm_num
    rw [Real.mul_rpow (by norm_num) hMpos.le] at h1
    have hmp : 0 ≤ (M : ℝ) ^ ((1 : ℝ) / 4) := by positivity
    have hdiv : (8 : ℝ) ^ ((1 : ℝ) / 4) * (M : ℝ) ^ ((1 : ℝ) / 4) / (1 / 4) =
        4 * ((8 : ℝ) ^ ((1 : ℝ) / 4) * (M : ℝ) ^ ((1 : ℝ) / 4)) := by ring
    rw [hdiv] at h1
    nlinarith
  have hlog4M : Real.log (4 * (M : ℝ)) ≤ 8 * (M : ℝ) ^ ((1 : ℝ) / 4) :=
    (Real.log_le_log (by positivity) (by linarith)).trans hlog8
  have hlog4M1 : Real.log (4 * (M : ℝ) + 1) ≤ 8 * (M : ℝ) ^ ((1 : ℝ) / 4) := by
    have hM1r : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
    exact (Real.log_le_log (by positivity) (by linarith)).trans hlog8
  have htheta_ge : (M : ℝ) ≤ Chebyshev.theta ((4 * M : ℕ) : ℝ) - Chebyshev.theta (M : ℝ) := by
    have hge := Chebyshev.theta_ge (4 * M)
    have hle := Chebyshev.theta_le_log4_mul_x (x := (M : ℝ)) hMpos.le
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
    have hlog2 := Real.log_two_gt_d9
    have hsqrt4 : Real.sqrt ((4 * M : ℕ) : ℝ) = 2 * Real.sqrt (M : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_mul (by norm_num),
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hsqrt_rpow : Real.sqrt (M : ℝ) * (M : ℝ) ^ ((1 : ℝ) / 4) = (M : ℝ) ^ ((3 : ℝ) / 4) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hMpos]; norm_num
    have hrpow_mul : (M : ℝ) ^ ((3 : ℝ) / 4) * (M : ℝ) ^ ((1 : ℝ) / 4) = (M : ℝ) := by
      rw [← Real.rpow_add hMpos]; norm_num
    have hm14_le : (M : ℝ) ^ ((1 : ℝ) / 4) ≤ (M : ℝ) ^ ((3 : ℝ) / 4) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hM1) (by norm_num)
    have h40 : 40 * (M : ℝ) ^ ((3 : ℝ) / 4) ≤ (30 / 100 : ℝ) * (M : ℝ) := by
      have h34pos : 0 ≤ (M : ℝ) ^ ((3 : ℝ) / 4) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h14 h34pos]
    rw [hsqrt4] at hge
    have h4cast : ((4 * M : ℕ) : ℝ) = 4 * (M : ℝ) := by push_cast; ring
    rw [h4cast] at hge ⊢
    have hterm : 2 * (2 * Real.sqrt (M : ℝ)) * Real.log (4 * (M : ℝ)) ≤
        32 * (M : ℝ) ^ ((3 : ℝ) / 4) := by
      have hsqnn : 0 ≤ Real.sqrt (M : ℝ) := Real.sqrt_nonneg _
      calc
        2 * (2 * Real.sqrt (M : ℝ)) * Real.log (4 * (M : ℝ))
          ≤ 4 * Real.sqrt (M : ℝ) * (8 * (M : ℝ) ^ ((1 : ℝ) / 4)) := by nlinarith
        _ = 32 * (Real.sqrt (M : ℝ) * (M : ℝ) ^ ((1 : ℝ) / 4)) := by ring
        _ = 32 * (M : ℝ) ^ ((3 : ℝ) / 4) := by rw [hsqrt_rpow]
    rw [hlog4] at hle
    nlinarith
  rw [div_le_iff₀ hlogpos]
  rw [rankin_theta_sub_eq_sum (by omega : M ≤ 4 * M)] at htheta_ge
  have hsum : ∑ p ∈ rankinPrimesIoc M (4 * M), Real.log (p : ℝ) ≤
      ((rankinPrimesIoc M (4 * M)).card : ℝ) * Real.log (4 * (M : ℝ)) := by
    calc
      ∑ p ∈ rankinPrimesIoc M (4 * M), Real.log (p : ℝ)
        ≤ ∑ _p ∈ rankinPrimesIoc M (4 * M), Real.log (4 * (M : ℝ)) := by
          apply Finset.sum_le_sum
          intro p hp
          have hp' := mem_filter.mp hp
          have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp'.2.pos
          have hple : (p : ℝ) ≤ 4 * (M : ℝ) := by exact_mod_cast (mem_Ioc.mp hp'.1).2
          exact Real.log_le_log hppos hple
      _ = ((rankinPrimesIoc M (4 * M)).card : ℝ) * Real.log (4 * (M : ℝ)) := by simp
  linarith

private lemma rankin_primeCounting_le_five_div_log {t : ℝ} (ht : 1 < t) :
    (Nat.primeCounting ⌊t⌋₊ : ℝ) ≤ 5 * t / Real.log t := by
  have ht_pos : 0 < t := zero_lt_one.trans ht
  have hlog_pos : 0 < Real.log t := Real.log_pos ht
  have hcheb := Chebyshev.pi_le_log4_mul_div ht
  have hlog_sqrt : Real.log (Real.sqrt t) = Real.log t / 2 := Real.log_sqrt ht_pos.le
  have h1 : Real.log 4 * t / Real.log (Real.sqrt t) ≤ 3 * t / Real.log t := by
    rw [hlog_sqrt]
    have h4 := rankin_log_four_le_three_halves
    have heq : Real.log 4 * t / (Real.log t / 2) = (2 * Real.log 4) * t / Real.log t := by ring
    rw [heq]
    exact div_le_div_of_nonneg_right (by nlinarith) hlog_pos.le
  have h2 : Real.sqrt t ≤ 2 * t / Real.log t := by
    have hlr := Real.log_le_rpow_div (x := t) (ε := 1 / 2) ht_pos.le (by norm_num)
    rw [← Real.sqrt_eq_rpow] at hlr
    have hlr' : Real.log t ≤ 2 * Real.sqrt t := by linarith
    rw [le_div_iff₀ hlog_pos]
    have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht_pos.le
    nlinarith [Real.sqrt_nonneg t]
  have hsum : 3 * t / Real.log t + 2 * t / Real.log t = 5 * t / Real.log t := by ring
  linarith

private lemma rankin_card_primesIoc_zero_eq_primeCounting (n : ℕ) :
    (rankinPrimesIoc 0 n).card = Nat.primeCounting n := by
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  congr 1
  ext p
  simp only [rankinPrimesIoc, mem_filter, mem_Ioc, mem_range]
  constructor
  · rintro ⟨⟨_, hpn⟩, hp⟩
    exact ⟨by omega, hp⟩
  · rintro ⟨hpn, hp⟩
    exact ⟨⟨hp.pos, by omega⟩, hp⟩

private lemma rankin_card_large_prime_factor_le {M U : ℕ} (hM : 2 ≤ M) (hMU : M ≤ U) :
    ((rankinLargePrime M U).card : ℝ) ≤
      (5 * (U : ℝ) / Real.log (M : ℝ)) * (1 + Real.log ((U / M : ℕ) : ℝ)) := by
  set T₂ : Finset ℕ := rankinLargePrime M U
  have hsub : T₂ ⊆ (Icc 1 (U / M)).biUnion (fun k => (rankinPrimesIoc 0 (U / k)).image (fun q => q * k)) := by
    intro m hm
    simp only [T₂, rankinLargePrime, mem_filter, mem_Icc] at hm
    rcases hm.2 with ⟨q, hqP, hMq, hqm⟩
    rcases hqm with ⟨k, rfl⟩
    have hk_pos : 1 ≤ k := by
      by_contra h0
      have : k = 0 := by omega
      subst this
      simp at hm
    have hk_le : k ≤ U / M := by
      rw [Nat.le_div_iff_mul_le (by omega : 0 < M)]
      have : k * M ≤ k * q := Nat.mul_le_mul_left k (by omega)
      linarith [hm.1.2, mul_comm q k]
    have hq_le : q ≤ U / k := by
      rw [Nat.le_div_iff_mul_le (by omega : 0 < k)]
      exact hm.1.2
    rw [mem_biUnion]
    refine ⟨k, mem_Icc.mpr ⟨hk_pos, hk_le⟩, mem_image.mpr ⟨q, ?_, rfl⟩⟩
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hqP.pos, hq_le⟩, hqP⟩
  have hcard_nat : T₂.card ≤ ∑ k ∈ Icc 1 (U / M), Nat.primeCounting (U / k) := by
    calc
      T₂.card ≤ ((Icc 1 (U / M)).biUnion
          (fun k => (rankinPrimesIoc 0 (U / k)).image (fun q => q * k))).card :=
        Finset.card_le_card hsub
      _ ≤ ∑ k ∈ Icc 1 (U / M), ((rankinPrimesIoc 0 (U / k)).image (fun q => q * k)).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ k ∈ Icc 1 (U / M), (rankinPrimesIoc 0 (U / k)).card :=
        Finset.sum_le_sum (fun k _ => Finset.card_image_le)
      _ = ∑ k ∈ Icc 1 (U / M), Nat.primeCounting (U / k) := by
        apply Finset.sum_congr rfl
        intro k _
        exact rankin_card_primesIoc_zero_eq_primeCounting (U / k)
  have hM_gt1 : (1 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 1 < M)
  have hlogM_pos : 0 < Real.log (M : ℝ) := Real.log_pos hM_gt1
  have hUM_ge1 : 1 ≤ U / M := Nat.div_pos hMU (by omega)
  calc
    (T₂.card : ℝ)
      ≤ ∑ k ∈ Icc 1 (U / M), (Nat.primeCounting (U / k) : ℝ) := by exact_mod_cast hcard_nat
    _ ≤ ∑ k ∈ Icc 1 (U / M), (5 * (U : ℝ) / Real.log (M : ℝ)) * ((1 : ℝ) / (k : ℝ)) := by
        apply Finset.sum_le_sum
        intro k hk
        simp only [mem_Icc] at hk
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
        have hM_le_Uk : M ≤ U / k := by
          rw [Nat.le_div_iff_mul_le (by omega : 0 < k)]
          have h1 : k * M ≤ U := (Nat.le_div_iff_mul_le (by omega : 0 < M)).mp hk.2
          linarith [mul_comm M k]
        have hUk_gt1 : (1 : ℝ) < ((U / k : ℕ) : ℝ) := by
          have : (M : ℝ) ≤ ((U / k : ℕ) : ℝ) := by exact_mod_cast hM_le_Uk
          linarith
        have hpi := rankin_primeCounting_le_five_div_log hUk_gt1
        rw [Nat.floor_natCast] at hpi
        have hUk_le : ((U / k : ℕ) : ℝ) ≤ (U : ℝ) / (k : ℝ) := by
          rw [le_div_iff₀ hk_pos]
          exact_mod_cast Nat.div_mul_le_self U k
        have hlog_ge : Real.log (M : ℝ) ≤ Real.log ((U / k : ℕ) : ℝ) :=
          Real.log_le_log (by linarith) (by exact_mod_cast hM_le_Uk)
        calc
          (Nat.primeCounting (U / k) : ℝ)
            ≤ 5 * ((U / k : ℕ) : ℝ) / Real.log ((U / k : ℕ) : ℝ) := hpi
          _ ≤ 5 * ((U : ℝ) / (k : ℝ)) / Real.log (M : ℝ) := by
              have hnum : 5 * ((U / k : ℕ) : ℝ) ≤ 5 * ((U : ℝ) / (k : ℝ)) := by linarith
              calc
                5 * ((U / k : ℕ) : ℝ) / Real.log ((U / k : ℕ) : ℝ)
                  ≤ 5 * ((U : ℝ) / (k : ℝ)) / Real.log ((U / k : ℕ) : ℝ) :=
                    div_le_div_of_nonneg_right hnum (Real.log_pos hUk_gt1).le
                _ ≤ 5 * ((U : ℝ) / (k : ℝ)) / Real.log (M : ℝ) :=
                    div_le_div_of_nonneg_left (by positivity) hlogM_pos hlog_ge
          _ = (5 * (U : ℝ) / Real.log (M : ℝ)) * ((1 : ℝ) / (k : ℝ)) := by ring
    _ = (5 * (U : ℝ) / Real.log (M : ℝ)) * ∑ k ∈ Icc 1 (U / M), (1 : ℝ) / (k : ℝ) := by
        rw [← Finset.mul_sum]
    _ ≤ (5 * (U : ℝ) / Real.log (M : ℝ)) * (1 + Real.log ((U / M : ℕ) : ℝ)) := by
        exact mul_le_mul_of_nonneg_left (rankin_sum_inv_Icc_le (U / M) hUM_ge1) (by positivity)

private lemma rankin_sum_neg_log_one_sub_le {Y J : ℕ} (hJ : 2 ≤ J)
    (hYJ : (Y : ℝ) < Real.exp (J : ℝ)) {η : ℝ} (hη0 : 0 < η) (hη : η ≤ 1 / 4) :
    ∑ p ∈ rankinPrimesIoc 0 Y, -Real.log (1 - (p : ℝ) ^ (-(1 - η))) ≤
      11 + 4 * Real.log (J : ℝ) + 8 * Real.exp (η * (J : ℝ)) := by
  classical
  set δ : ℝ := 1 - η
  have hδ_ge : (3 : ℝ) / 4 ≤ δ := by dsimp only [δ]; linarith
  have hδ_pos : 0 < δ := by linarith
  have h2_pow : (2 : ℝ) ^ (-δ) ≤ 2 / 3 := by
    have h1 : (2 : ℝ) ^ (-δ) ≤ (2 : ℝ) ^ (-(3 : ℝ) / 4) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h2 : (2 : ℝ) ^ (-(3 : ℝ) / 4) ≤ 2 / 3 := by
      have hpos1 : (0 : ℝ) ≤ (2 : ℝ) ^ (-(3 : ℝ) / 4) := by positivity
      have hpow4 : ((2 : ℝ) ^ (-(3 : ℝ) / 4)) ^ (4 : ℕ) ≤ (2 / 3 : ℝ) ^ (4 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) hpow4
    exact h1.trans h2
  -- Step 1: `-log(1 - p^{-δ}) ≤ p^{-δ} + 3 * p^{-3/2}`
  have hstep1 : ∑ p ∈ rankinPrimesIoc 0 Y, -Real.log (1 - (p : ℝ) ^ (-δ)) ≤
      (∑ p ∈ rankinPrimesIoc 0 Y, (p : ℝ) ^ (-δ)) +
      3 * ∑ p ∈ rankinPrimesIoc 0 Y, (p : ℝ) ^ (-(3 : ℝ) / 2) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro p hp
    have hpP : p.Prime := (mem_filter.mp hp).2
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpP.two_le
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    have hr0 : 0 < (p : ℝ) ^ (-δ) := Real.rpow_pos_of_pos hp_pos (-δ)
    have hr_le : (p : ℝ) ^ (-δ) ≤ 2 / 3 := by
      have : (p : ℝ) ^ (-δ) ≤ (2 : ℝ) ^ (-δ) := by
        rw [Real.rpow_neg hp_pos.le, Real.rpow_neg (by norm_num)]
        exact inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) δ)
          (Real.rpow_le_rpow (by norm_num) hp2 hδ_pos.le)
      exact this.trans h2_pow
    have hlog := rankin_neg_log_one_sub_le hr0 hr_le
    have hsq : ((p : ℝ) ^ (-δ)) ^ 2 ≤ (p : ℝ) ^ (-(3 : ℝ) / 2) := by
      rw [sq, ← Real.rpow_add hp_pos]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    linarith
  -- Step 2: `3 * ∑_{p ≤ Y} p^{-3/2} ≤ 6`
  have htail : 3 * ∑ p ∈ rankinPrimesIoc 0 Y, (p : ℝ) ^ (-(3 : ℝ) / 2) ≤ 6 := by
    have hsub : rankinPrimesIoc 0 Y ⊆ Icc 2 Y := by
      intro p hp
      simp only [rankinPrimesIoc, mem_filter, mem_Ioc, mem_Icc] at hp ⊢
      exact ⟨hp.2.two_le, hp.1.2⟩
    have hle : ∑ p ∈ rankinPrimesIoc 0 Y, (p : ℝ) ^ (-(3 : ℝ) / 2) ≤
        ∑ n ∈ Icc 2 Y, (n : ℝ) ^ (-(3 : ℝ) / 2) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun n _ _ => Real.rpow_nonneg (Nat.cast_nonneg n) (-(3 : ℝ) / 2))
    linarith [rankin_sum_rpow_neg_three_halves_le Y]
  -- Step 3: Partition `primesIoc 0 Y` into shells `j = ⌊log p⌋₊ + 1 ∈ Icc 1 J`
  set shell : ℕ → Finset ℕ := fun j => (rankinPrimesIoc 0 Y).filter (fun p => ⌊Real.log (p : ℝ)⌋₊ + 1 = j)
  have hpart : ∑ p ∈ rankinPrimesIoc 0 Y, (p : ℝ) ^ (-δ) =
      ∑ j ∈ Icc 1 J, ∑ p ∈ shell j, (p : ℝ) ^ (-δ) := by
    dsimp only [shell]
    refine (Finset.sum_fiberwise_of_maps_to (s := rankinPrimesIoc 0 Y) (t := Icc 1 J)
      (g := fun p => ⌊Real.log (p : ℝ)⌋₊ + 1) (f := fun p => (p : ℝ) ^ (-δ)) ?_).symm
    intro p hp
    simp only [rankinPrimesIoc, mem_filter, mem_Ioc] at hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.2.pos
    have hp_lt_exp : (p : ℝ) < Real.exp (J : ℝ) :=
      lt_of_le_of_lt (by exact_mod_cast hp.1.2) hYJ
    have hlog_lt : Real.log (p : ℝ) < (J : ℝ) := by
      have := Real.log_lt_log hp_pos hp_lt_exp
      rwa [Real.log_exp] at this
    have hfl_lt : ⌊Real.log (p : ℝ)⌋₊ < J := (Nat.floor_lt (Real.log_natCast_nonneg p)).mpr hlog_lt
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  -- Shell j = 1: only p = 2 can have `⌊log p⌋₊ = 0`, contributing `≤ 1`
  have hshell1 : ∑ p ∈ shell 1, (p : ℝ) ^ (-δ) ≤ 1 := by
    have hsub1 : shell 1 ⊆ {2} := by
      intro p hp
      simp only [shell, rankinPrimesIoc, mem_filter, mem_Ioc, mem_singleton] at hp ⊢
      have hfl0 : ⌊Real.log (p : ℝ)⌋₊ = 0 := by omega
      have hlog_lt1 : Real.log (p : ℝ) < 1 := by
        by_contra hge
        push Not at hge
        have : 1 ≤ ⌊Real.log (p : ℝ)⌋₊ := Nat.le_floor (by norm_cast)
        omega
      have hp_lt_e : (p : ℝ) < Real.exp 1 := by
        rw [← Real.exp_log (by exact_mod_cast hp.1.2.pos : (0 : ℝ) < (p : ℝ))]
        exact Real.exp_lt_exp.mpr hlog_lt1
      have hp_lt3 : (p : ℝ) < 3 := hp_lt_e.trans Real.exp_one_lt_three
      have hp_lt3_nat : p < 3 := by exact_mod_cast hp_lt3
      have hp2 : 2 ≤ p := hp.1.2.two_le
      omega
    calc
      ∑ p ∈ shell 1, (p : ℝ) ^ (-δ)
        ≤ ∑ p ∈ ({2} : Finset ℕ), (p : ℝ) ^ (-δ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub1
            (fun n _ _ => Real.rpow_nonneg (Nat.cast_nonneg n) _)
      _ = (2 : ℝ) ^ (-δ) := by simp
      _ ≤ 1 := h2_pow.trans (by norm_num)
  -- Shells j ∈ Icc 2 J: each shell contributes `≤ 4 * exp (η * j) / (j - 1)`
  have hshell_ge2 : ∀ j ∈ Icc 2 J,
      ∑ p ∈ shell j, (p : ℝ) ^ (-δ) ≤ 4 * Real.exp (η * (j : ℝ)) / ((j : ℝ) - 1) := by
    intro j hj
    simp only [mem_Icc] at hj
    have hj1_pos : (0 : ℝ) < (j : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj.1
      linarith
    have hsum_shell : ∑ p ∈ shell j, (p : ℝ) ^ (-δ) ≤
        (Real.exp 1 * Real.exp (η * (j : ℝ)) / (((j : ℝ) - 1) * Real.exp (j : ℝ))) *
          ∑ p ∈ shell j, Real.log (p : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro p hp
      simp only [shell, rankinPrimesIoc, mem_filter, mem_Ioc] at hp
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.1.2.pos
      have hfl : ⌊Real.log (p : ℝ)⌋₊ = j - 1 := by omega
      have hlog_ge : (j : ℝ) - 1 ≤ Real.log (p : ℝ) := by
        have h1 : ((j - 1 : ℕ) : ℝ) ≤ Real.log (p : ℝ) := by
          rw [← hfl]
          exact Nat.floor_le (Real.log_natCast_nonneg p)
        have h2 : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one]
        linarith
      have hlog_lt : Real.log (p : ℝ) < (j : ℝ) := by
        have h1 := Nat.lt_floor_add_one (Real.log (p : ℝ))
        rw [hfl] at h1
        have h2 : ((j - 1 : ℕ) : ℝ) + 1 = (j : ℝ) := by
          rw [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one]; ring
        linarith
      have hp_ge_exp : Real.exp ((j : ℝ) - 1) ≤ (p : ℝ) := by
        rw [← Real.exp_log hp_pos]
        exact Real.exp_le_exp.mpr hlog_ge
      have hp_le_exp : (p : ℝ) ≤ Real.exp (j : ℝ) := by
        rw [← Real.exp_log hp_pos]
        exact Real.exp_le_exp.mpr hlog_lt.le
      have hp_rpow : (p : ℝ) ^ (-δ) = (p : ℝ) ^ η / (p : ℝ) := by
        have : -δ = η - 1 := by dsimp only [δ]; ring
        rw [this, Real.rpow_sub hp_pos, Real.rpow_one]
      have hp_eta : (p : ℝ) ^ η ≤ Real.exp (η * (j : ℝ)) := by
        calc
          (p : ℝ) ^ η ≤ (Real.exp (j : ℝ)) ^ η := Real.rpow_le_rpow hp_pos.le hp_le_exp hη0.le
          _ = Real.exp (η * (j : ℝ)) := by rw [← Real.exp_mul]; ring_nf
      have hinv_p : (1 : ℝ) / (p : ℝ) ≤ Real.exp 1 / Real.exp (j : ℝ) := by
        rw [← Real.exp_sub]
        have : (1 : ℝ) - (j : ℝ) = -((j : ℝ) - 1) := by ring
        rw [this, Real.exp_neg, one_div]
        exact inv_anti₀ (Real.exp_pos _) hp_ge_exp
      have hlog_ratio : 1 ≤ Real.log (p : ℝ) / ((j : ℝ) - 1) :=
        (one_le_div hj1_pos).mpr hlog_ge
      calc
        (p : ℝ) ^ (-δ) = (p : ℝ) ^ η * ((1 : ℝ) / (p : ℝ)) := by rw [hp_rpow, mul_one_div]
        _ ≤ Real.exp (η * (j : ℝ)) * (Real.exp 1 / Real.exp (j : ℝ)) :=
          mul_le_mul hp_eta hinv_p (by positivity) (Real.exp_pos _).le
        _ ≤ (Real.exp (η * (j : ℝ)) * (Real.exp 1 / Real.exp (j : ℝ))) *
              (Real.log (p : ℝ) / ((j : ℝ) - 1)) :=
          le_mul_of_one_le_right (by positivity) hlog_ratio
        _ = (Real.exp 1 * Real.exp (η * (j : ℝ)) / (((j : ℝ) - 1) * Real.exp (j : ℝ))) *
              Real.log (p : ℝ) := by
          field_simp [hj1_pos.ne', (Real.exp_pos (j : ℝ)).ne']
    have hsum_theta : ∑ p ∈ shell j, Real.log (p : ℝ) ≤ Real.log 4 * Real.exp (j : ℝ) := by
      have hsub_th : shell j ⊆ (Ioc 0 ⌊Real.exp (j : ℝ)⌋₊).filter Nat.Prime := by
        intro p hp
        simp only [shell, rankinPrimesIoc, mem_filter, mem_Ioc] at hp ⊢
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.1.2.pos
        have hfl : ⌊Real.log (p : ℝ)⌋₊ = j - 1 := by omega
        have hlog_lt : Real.log (p : ℝ) < (j : ℝ) := by
          have h1 := Nat.lt_floor_add_one (Real.log (p : ℝ))
          rw [hfl] at h1
          have h2 : ((j - 1 : ℕ) : ℝ) + 1 = (j : ℝ) := by
            rw [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one]; ring
          linarith
        have hp_le : (p : ℝ) ≤ Real.exp (j : ℝ) := by
          rw [← Real.exp_log hp_pos]
          exact Real.exp_le_exp.mpr hlog_lt.le
        exact ⟨⟨hp.1.2.pos, Nat.le_floor hp_le⟩, hp.1.2⟩
      calc
        ∑ p ∈ shell j, Real.log (p : ℝ)
          ≤ ∑ p ∈ (Ioc 0 ⌊Real.exp (j : ℝ)⌋₊).filter Nat.Prime, Real.log (p : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_th (fun p _ _ => Real.log_natCast_nonneg p)
        _ = Chebyshev.theta (Real.exp (j : ℝ)) := by simp [Chebyshev.theta]
        _ ≤ Real.log 4 * Real.exp (j : ℝ) := Chebyshev.theta_le_log4_mul_x (Real.exp_pos _).le
    calc
      ∑ p ∈ shell j, (p : ℝ) ^ (-δ)
        ≤ (Real.exp 1 * Real.exp (η * (j : ℝ)) / (((j : ℝ) - 1) * Real.exp (j : ℝ))) *
            (Real.log 4 * Real.exp (j : ℝ)) :=
          hsum_shell.trans (mul_le_mul_of_nonneg_left hsum_theta (by positivity))
      _ = (Real.exp 1 * Real.log 4) * (Real.exp (η * (j : ℝ)) / ((j : ℝ) - 1)) := by
          have hexp_ne : Real.exp (j : ℝ) ≠ 0 := (Real.exp_pos _).ne'
          field_simp [hexp_ne, hj1_pos.ne']
      _ ≤ 4 * (Real.exp (η * (j : ℝ)) / ((j : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_right rankin_exp_one_mul_log_four_le_four (by positivity)
      _ = 4 * Real.exp (η * (j : ℝ)) / ((j : ℝ) - 1) := by ring
  -- Step 4: Sum over j ∈ Icc 2 J
  have hsplit : Icc 1 J = insert 1 (Icc 2 J) := by
    ext j
    simp only [mem_Icc, mem_insert]
    omega
  have hsum_shells : ∑ j ∈ Icc 1 J, ∑ p ∈ shell j, (p : ℝ) ^ (-δ) ≤
      1 + 4 * (1 + Real.log (J : ℝ)) + 8 * Real.exp (η * (J : ℝ)) := by
    rw [hsplit, Finset.sum_insert (by simp)]
    have hge2 : ∑ j ∈ Icc 2 J, ∑ p ∈ shell j, (p : ℝ) ^ (-δ) ≤
        4 * (∑ j ∈ Icc 2 J, (1 : ℝ) / ((j : ℝ) - 1)) +
        4 * (∑ j ∈ Icc 2 J, (Real.exp (η * (j : ℝ)) - 1) / ((j : ℝ) - 1)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro j hj
      have h := hshell_ge2 j hj
      have heq : 4 * (1 / ((j : ℝ) - 1)) + 4 * ((Real.exp (η * (j : ℝ)) - 1) / ((j : ℝ) - 1)) =
          4 * Real.exp (η * (j : ℝ)) / ((j : ℝ) - 1) := by ring
      linarith
    have hharm : ∑ j ∈ Icc 2 J, (1 : ℝ) / ((j : ℝ) - 1) ≤ 1 + Real.log (J : ℝ) := by
      have hshift : ∑ j ∈ Icc 2 J, (1 : ℝ) / ((j : ℝ) - 1) =
          ∑ k ∈ Icc 1 (J - 1), (1 : ℝ) / (k : ℝ) := by
        refine Finset.sum_nbij (fun j => j - 1) ?_ ?_ ?_ ?_
        · intro j hj; simp only [mem_Icc] at hj ⊢; omega
        · intro j₁ hj₁ j₂ hj₂ heq; simp only [mem_coe, mem_Icc] at hj₁ hj₂; dsimp only at heq; omega
        · intro k hk; simp only [mem_coe, mem_Icc] at hk ⊢
          exact ⟨k + 1, mem_coe.mpr (mem_Icc.mpr ⟨by omega, by omega⟩), by simp⟩
        · intro j hj; simp only [mem_Icc] at hj
          rw [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one]
      rw [hshift]
      have h1 := rankin_sum_inv_Icc_le (J - 1) (by omega)
      have h2 : Real.log ((J - 1 : ℕ) : ℝ) ≤ Real.log (J : ℝ) :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < J - 1)) (by exact_mod_cast Nat.sub_le J 1)
      linarith
    have hexp_sum : ∑ j ∈ Icc 2 J, (Real.exp (η * (j : ℝ)) - 1) / ((j : ℝ) - 1) ≤
        2 * Real.exp (η * (J : ℝ)) := by
      have hJ_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast (by omega : 0 < J)
      calc
        ∑ j ∈ Icc 2 J, (Real.exp (η * (j : ℝ)) - 1) / ((j : ℝ) - 1)
          ≤ ∑ _j ∈ Icc 2 J, 2 * (Real.exp (η * (J : ℝ)) - 1) / (J : ℝ) := by
            apply Finset.sum_le_sum
            intro j hj
            simp only [mem_Icc] at hj
            have hj_ge2 : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj.1
            have hj_le : (j : ℝ) ≤ (J : ℝ) := by exact_mod_cast hj.2
            have hj_pos : (0 : ℝ) < (j : ℝ) := by linarith
            have hj1_pos : (0 : ℝ) < (j : ℝ) - 1 := by linarith
            have hmono := rankin_exp_sub_one_div_mono (mul_pos hη0 hj_pos)
              (mul_le_mul_of_nonneg_left hj_le hη0.le)
            have hexp_nn : 0 ≤ Real.exp (η * (j : ℝ)) - 1 := by
              linarith [Real.one_le_exp (mul_nonneg hη0.le hj_pos.le)]
            have hinv : (1 : ℝ) / ((j : ℝ) - 1) ≤ 2 / (j : ℝ) := by
              rw [div_le_div_iff₀ hj1_pos hj_pos]; linarith
            calc
              (Real.exp (η * (j : ℝ)) - 1) / ((j : ℝ) - 1)
                = (Real.exp (η * (j : ℝ)) - 1) * (1 / ((j : ℝ) - 1)) := by ring
              _ ≤ (Real.exp (η * (j : ℝ)) - 1) * (2 / (j : ℝ)) :=
                mul_le_mul_of_nonneg_left hinv hexp_nn
              _ = 2 * η * ((Real.exp (η * (j : ℝ)) - 1) / (η * (j : ℝ))) := by
                field_simp [hη0.ne', hj_pos.ne']
              _ ≤ 2 * η * ((Real.exp (η * (J : ℝ)) - 1) / (η * (J : ℝ))) :=
                mul_le_mul_of_nonneg_left hmono (by positivity)
              _ = 2 * (Real.exp (η * (J : ℝ)) - 1) / (J : ℝ) := by
                field_simp [hη0.ne', hJ_pos.ne']
        _ = ((Icc 2 J).card : ℝ) * (2 * (Real.exp (η * (J : ℝ)) - 1) / (J : ℝ)) := by simp
        _ ≤ (J : ℝ) * (2 * (Real.exp (η * (J : ℝ)) - 1) / (J : ℝ)) := by
            have hcard : ((Icc 2 J).card : ℝ) ≤ (J : ℝ) := by
              rw [Nat.card_Icc]
              exact_mod_cast (by omega : J + 1 - 2 ≤ J)
            have hfac_nn : 0 ≤ 2 * (Real.exp (η * (J : ℝ)) - 1) / (J : ℝ) := by
              have : 1 ≤ Real.exp (η * (J : ℝ)) := Real.one_le_exp (by positivity)
              exact div_nonneg (by linarith) hJ_pos.le
            exact mul_le_mul_of_nonneg_right hcard hfac_nn
        _ = 2 * (Real.exp (η * (J : ℝ)) - 1) := by field_simp [hJ_pos.ne']
        _ ≤ 2 * Real.exp (η * (J : ℝ)) := by linarith
    linarith
  linarith

/- ### Section 4: Greedy sieve, Chinese Remainder Theorem, and composite run -/

private lemma rankin_exists_greedy_sieve (S P : Finset ℕ) (hP : ∀ p ∈ P, 0 < p) :
    ∃ a : ℕ → ℕ,
      ((S.filter (fun m => ∀ p ∈ P, m % p ≠ a p % p)).card : ℝ) ≤
        (S.card : ℝ) * ∏ p ∈ P, (1 - 1 / (p : ℝ)) := by
  classical
  induction P using Finset.induction with
  | empty =>
    refine ⟨fun _ => 0, ?_⟩
    simp
  | @insert q P hq ih =>
    have hq_pos : 0 < q := hP q (mem_insert_self q P)
    have hP' : ∀ p ∈ P, 0 < p := fun p hp => hP p (mem_insert_of_mem hp)
    obtain ⟨a, ha⟩ := ih hP'
    set S' : Finset ℕ := S.filter (fun m => ∀ p ∈ P, m % p ≠ a p % p)
    -- Pigeonhole on residues mod q: pick r < q hitting at least |S'| / q elements of S'
    have hsum_fibers : ∑ r ∈ range q, (S'.filter (fun m => m % q = r)).card = S'.card := by
      have h := Finset.card_eq_sum_card_fiberwise (f := fun m => m % q) (s := S') (t := range q)
        (fun m _ => mem_range.mpr (Nat.mod_lt m hq_pos))
      exact h.symm
    have hexists_r : ∃ r ∈ range q, (S'.card : ℝ) / (q : ℝ) ≤ ((S'.filter (fun m => m % q = r)).card : ℝ) := by
      by_contra hnone
      push Not at hnone
      have hlt : ∑ r ∈ range q, ((S'.filter (fun m => m % q = r)).card : ℝ) <
          ∑ _r ∈ range q, (S'.card : ℝ) / (q : ℝ) :=
        Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hq_pos.ne') hnone
      have hlhs : ∑ r ∈ range q, ((S'.filter (fun m => m % q = r)).card : ℝ) = (S'.card : ℝ) := by
        exact_mod_cast hsum_fibers
      have hrhs : ∑ _r ∈ range q, (S'.card : ℝ) / (q : ℝ) = (S'.card : ℝ) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have hq_ne : (q : ℝ) ≠ 0 := by exact_mod_cast hq_pos.ne'
        field_simp [hq_ne]
      linarith
    obtain ⟨r, hr_mem, hr_card⟩ := hexists_r
    have hr_lt : r < q := mem_range.mp hr_mem
    refine ⟨Function.update a q r, ?_⟩
    have hfilt_eq : S.filter (fun m => ∀ p ∈ insert q P, m % p ≠ Function.update a q r p % p) =
        S'.filter (fun m => m % q ≠ r) := by
      ext m
      simp only [S', mem_filter, mem_insert]
      constructor
      · rintro ⟨hmS, hall⟩
        refine ⟨⟨hmS, fun p hp => ?_⟩, ?_⟩
        · have hpne : p ≠ q := fun h => hq (h ▸ hp)
          have := hall p (Or.inr hp)
          rwa [Function.update_of_ne hpne] at this
        · have := hall q (Or.inl rfl)
          rwa [Function.update_self, Nat.mod_eq_of_lt hr_lt] at this
      · rintro ⟨⟨hmS, hallP⟩, hmq⟩
        refine ⟨hmS, fun p hp => ?_⟩
        rcases hp with rfl | hpP
        · rwa [Function.update_self, Nat.mod_eq_of_lt hr_lt]
        · have hpne : p ≠ q := fun h => hq (h ▸ hpP)
          rw [Function.update_of_ne hpne]
          exact hallP p hpP
    rw [hfilt_eq, Finset.prod_insert hq]
    have hpart_card : (S'.filter (fun m => m % q ≠ r)).card + (S'.filter (fun m => m % q = r)).card = S'.card := by
      have hdisj : Disjoint (S'.filter (fun m => m % q ≠ r)) (S'.filter (fun m => m % q = r)) := by
        rw [Finset.disjoint_left]
        intro m h1 h2
        exact (mem_filter.mp h1).2 (mem_filter.mp h2).2
      have hunion : S'.filter (fun m => m % q ≠ r) ∪ S'.filter (fun m => m % q = r) = S' := by
        ext m
        simp only [mem_union, mem_filter]
        tauto
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hcard_le : ((S'.filter (fun m => m % q ≠ r)).card : ℝ) ≤
        (S'.card : ℝ) * (1 - 1 / (q : ℝ)) := by
      have hcast : ((S'.filter (fun m => m % q ≠ r)).card : ℝ) +
          ((S'.filter (fun m => m % q = r)).card : ℝ) = (S'.card : ℝ) := by
        exact_mod_cast hpart_card
      have : (S'.card : ℝ) - (S'.card : ℝ) / (q : ℝ) = (S'.card : ℝ) * (1 - 1 / (q : ℝ)) := by ring
      linarith
    have hq_fac_nn : 0 ≤ 1 - 1 / (q : ℝ) := by
      have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_pos
      have : 1 / (q : ℝ) ≤ 1 := div_le_one_of_le₀ hq1 (by positivity)
      linarith
    calc
      ((S'.filter (fun m => m % q ≠ r)).card : ℝ)
        ≤ (S'.card : ℝ) * (1 - 1 / (q : ℝ)) := hcard_le
      _ ≤ ((S.card : ℝ) * ∏ p ∈ P, (1 - 1 / (p : ℝ))) * (1 - 1 / (q : ℝ)) :=
        mul_le_mul_of_nonneg_right ha hq_fac_nn
      _ = (S.card : ℝ) * ((1 - 1 / (q : ℝ)) * ∏ p ∈ P, (1 - 1 / (p : ℝ))) := by ring

private lemma rankin_exists_crt_finset (P : Finset ℕ) (hpos : ∀ p ∈ P, 0 < p)
    (hcop : (P : Set ℕ).Pairwise Nat.Coprime)
    (a : ℕ → ℕ) : ∃ N₀ : ℕ, ∀ p ∈ P, p ∣ N₀ + a p := by
  classical
  induction P using Finset.induction with
  | empty =>
    exact ⟨0, by simp⟩
  | @insert q P hq ih =>
    have hq_pos : 0 < q := hpos q (mem_insert_self q P)
    have hpos' : ∀ p ∈ P, 0 < p := fun p hp => hpos p (mem_insert_of_mem hp)
    have hcop' : (P : Set ℕ).Pairwise Nat.Coprime :=
      hcop.mono (by intro x hx; exact mem_coe.mpr (mem_insert_of_mem (mem_coe.mp hx)))
    obtain ⟨N₁, hN₁⟩ := ih hpos' hcop'
    have hcop_q : q.Coprime (∏ p ∈ P, p) := by
      refine Nat.Coprime.prod_right fun p hp => ?_
      exact hcop (mem_coe.mpr (mem_insert_self q P))
        (mem_coe.mpr (mem_insert_of_mem hp)) (fun h => hq (h ▸ hp))
    let r : ℕ := q - a q % q
    let sol := Nat.chineseRemainder hcop_q r N₁
    refine ⟨sol.1, fun p hp => ?_⟩
    rcases mem_insert.mp hp with hpq | hpP
    · rw [hpq]
      have hmod1 : sol.1 ≡ r [MOD q] := sol.2.1
      have hmod2 : sol.1 + a q ≡ r + a q [MOD q] := hmod1.add_right (a q)
      have hr_add : r + a q ≡ 0 [MOD q] := by
        have hlt : a q % q ≤ q := le_of_lt (Nat.mod_lt (a q) hq_pos)
        have h1 : a q ≡ a q % q [MOD q] := (Nat.mod_modEq (a q) q).symm
        have h2 : r + a q ≡ r + a q % q [MOD q] := h1.add_left r
        have h3 : r + a q % q = q := Nat.sub_add_cancel hlt
        rw [h3] at h2
        exact h2.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl)
      exact Nat.modEq_zero_iff_dvd.mp (hmod2.trans hr_add)
    · have hpQ : p ∣ ∏ x ∈ P, x := Finset.dvd_prod_of_mem _ hpP
      have hmod1 : sol.1 ≡ N₁ [MOD p] := Nat.ModEq.of_dvd hpQ sol.2.2
      have hmod2 : sol.1 + a p ≡ N₁ + a p [MOD p] := hmod1.add_right (a p)
      exact Nat.modEq_zero_iff_dvd.mp (hmod2.trans (Nat.modEq_zero_iff_dvd.mpr (hN₁ p hpP)))

private lemma rankin_primorial_eq_prod (n : ℕ) :
    primorial n = ∏ p ∈ rankinPrimesIoc 0 n, p := by
  unfold primorial
  congr 1
  ext p
  simp only [rankinPrimesIoc, mem_filter, mem_range, mem_Ioc]
  constructor
  · rintro ⟨hpn, hp⟩
    exact ⟨⟨hp.pos, by omega⟩, hp⟩
  · rintro ⟨⟨_, hpn⟩, hp⟩
    exact ⟨by omega, hp⟩

private lemma rankin_exists_composite_run {M Y U : ℕ} (hYM : Y < M) (hM : 1 ≤ M)
    (hsieve : ((((Icc 1 U).filter (fun m => ∀ p ∈ rankinPrimesIoc Y M, ¬ p ∣ m)).card : ℝ) *
        ∏ p ∈ rankinPrimesIoc 0 Y, (1 - 1 / (p : ℝ))) ≤ ((rankinPrimesIoc M (4 * M)).card : ℝ)) :
    ∃ N : ℕ, primorial (4 * M) ≤ N ∧ N < 2 * primorial (4 * M) ∧ ∀ m ∈ Icc 1 U, ¬ (N + m).Prime := by
  classical
  set P₁ : Finset ℕ := rankinPrimesIoc 0 Y
  set P₂ : Finset ℕ := rankinPrimesIoc Y M
  set P₃ : Finset ℕ := rankinPrimesIoc M (4 * M)
  set P : Finset ℕ := rankinPrimesIoc 0 (4 * M)
  set S₁ : Finset ℕ := (Icc 1 U).filter (fun m => ∀ p ∈ P₂, ¬ p ∣ m)
  -- Stage 2: greedy sieve on S₁ using primes P₁
  have hP₁_pos : ∀ p ∈ P₁, 0 < p := fun p hp => (mem_filter.mp hp).2.pos
  obtain ⟨a₁, ha₁⟩ := rankin_exists_greedy_sieve S₁ P₁ hP₁_pos
  set S₂ : Finset ℕ := S₁.filter (fun m => ∀ p ∈ P₁, m % p ≠ a₁ p % p)
  have hS₂_le : S₂.card ≤ P₃.card := by
    have hreal : (S₂.card : ℝ) ≤ (P₃.card : ℝ) := ha₁.trans hsieve
    exact_mod_cast hreal
  -- Stage 3: assign each remaining survivor in S₂ to a distinct prime in P₃
  let e₂ := S₂.equivFin
  let e₃ := P₃.equivFin
  let a₃ : ℕ → ℕ := fun p =>
    if hp : p ∈ P₃ then
      if h : (e₃ ⟨p, hp⟩).1 < S₂.card then (e₂.symm ⟨(e₃ ⟨p, hp⟩).1, h⟩).1 else 0
    else 0
  have ha₃_cover : ∀ m ∈ S₂, ∃ p ∈ P₃, a₃ p = m := by
    intro m hm
    let i := e₂ ⟨m, hm⟩
    have hi : i.1 < P₃.card := lt_of_lt_of_le i.2 hS₂_le
    let pSub := e₃.symm ⟨i.1, hi⟩
    refine ⟨pSub.1, pSub.2, ?_⟩
    dsimp only [a₃]
    rw [dif_pos pSub.2]
    have heq : e₃ ⟨pSub.1, pSub.2⟩ = ⟨i.1, hi⟩ := e₃.apply_symm_apply ⟨i.1, hi⟩
    have hval : (e₃ ⟨pSub.1, pSub.2⟩).1 = i.1 := congr_arg Fin.val heq
    rw [dif_pos (by rw [hval]; exact i.2)]
    have hfin : (⟨(e₃ ⟨pSub.1, pSub.2⟩).1, by rw [hval]; exact i.2⟩ : Fin S₂.card) = i :=
      Fin.ext hval
    rw [hfin]
    exact congr_arg Subtype.val (e₂.symm_apply_apply ⟨m, hm⟩)
  -- Combine residue assignments on P = P₁ ∪ P₂ ∪ P₃
  let a : ℕ → ℕ := fun p => if p ∈ P₁ then a₁ p else if p ∈ P₂ then 0 else a₃ p
  have ha_P₁ : ∀ p ∈ P₁, a p = a₁ p := fun p hp => if_pos hp
  have ha_P₂ : ∀ p ∈ P₂, a p = 0 := by
    intro p hp
    have hnot1 : p ∉ P₁ := by
      simp only [P₁, P₂, rankinPrimesIoc, mem_filter, mem_Ioc] at hp ⊢
      omega
    simp only [a, if_neg hnot1, if_pos hp]
  have ha_P₃ : ∀ p ∈ P₃, a p = a₃ p := by
    intro p hp
    have hnot1 : p ∉ P₁ := by
      simp only [P₁, P₃, rankinPrimesIoc, mem_filter, mem_Ioc] at hp ⊢
      omega
    have hnot2 : p ∉ P₂ := by
      simp only [P₂, P₃, rankinPrimesIoc, mem_filter, mem_Ioc] at hp ⊢
      omega
    simp only [a, if_neg hnot1, if_neg hnot2]
  -- Stage 4: CRT on P = rankinPrimesIoc 0 (4 * M)
  have hP_pos : ∀ p ∈ P, 0 < p := fun p hp => (mem_filter.mp hp).2.pos
  have hP_cop : (P : Set ℕ).Pairwise Nat.Coprime := by
    intro p hp q hq hpq
    exact (Nat.coprime_primes (mem_filter.mp (mem_coe.mp hp)).2
      (mem_filter.mp (mem_coe.mp hq)).2).mpr hpq
  obtain ⟨N₀, hN₀⟩ := rankin_exists_crt_finset P hP_pos hP_cop a
  set Q : ℕ := primorial (4 * M)
  have hQ_pos : 0 < Q := primorial_pos (4 * M)
  set N : ℕ := N₀ % Q + Q
  refine ⟨N, Nat.le_add_left Q (N₀ % Q), ?_, ?_⟩
  · have hlt : N₀ % Q < Q := Nat.mod_lt N₀ hQ_pos
    omega
  · intro m hm
    have hP_dvd_N : ∀ p ∈ P, p ∣ N + a p := by
      intro p hp
      have hpQ : p ∣ Q := by
        rw [show Q = ∏ x ∈ P, x from rankin_primorial_eq_prod (4 * M)]
        exact Finset.dvd_prod_of_mem _ hp
      have hmodQ : N ≡ N₀ [MOD Q] := by
        dsimp only [N]
        have h1 : N₀ % Q + Q ≡ N₀ % Q + 0 [MOD Q] :=
          (Nat.modEq_zero_iff_dvd.mpr dvd_rfl).add_left (N₀ % Q)
        rw [add_zero] at h1
        exact h1.trans (Nat.mod_modEq N₀ Q)
      have hmodp : N ≡ N₀ [MOD p] := Nat.ModEq.of_dvd hpQ hmodQ
      exact Nat.modEq_zero_iff_dvd.mp
        ((hmodp.add_right (a p)).trans (Nat.modEq_zero_iff_dvd.mpr (hN₀ p hp)))
    have hexists_p : ∃ p ∈ P, p ∣ N + m := by
      by_cases hm₁ : m ∈ S₁
      · by_cases hm₂ : m ∈ S₂
        · obtain ⟨p, hp₃, hap⟩ := ha₃_cover m hm₂
          have hpP : p ∈ P := by
            simp only [P, P₃, rankinPrimesIoc, mem_filter, mem_Ioc] at hp₃ ⊢
            exact ⟨⟨hp₃.2.pos, hp₃.1.2⟩, hp₃.2⟩
          refine ⟨p, hpP, ?_⟩
          have h := hP_dvd_N p hpP
          rwa [ha_P₃ p hp₃, hap] at h
        · have hnot : ¬ ∀ p ∈ P₁, m % p ≠ a₁ p % p := by
            intro hall
            exact hm₂ (mem_filter.mpr ⟨hm₁, hall⟩)
          push Not at hnot
          obtain ⟨p, hp₁, hmod⟩ := hnot
          have hpP : p ∈ P := by
            simp only [P, P₁, rankinPrimesIoc, mem_filter, mem_Ioc] at hp₁ ⊢
            exact ⟨⟨hp₁.2.pos, by omega⟩, hp₁.2⟩
          refine ⟨p, hpP, ?_⟩
          have h := hP_dvd_N p hpP
          rw [ha_P₁ p hp₁] at h
          have hm_mod : m ≡ a₁ p [MOD p] := hmod
          exact Nat.modEq_zero_iff_dvd.mp
            ((hm_mod.add_left N).trans (Nat.modEq_zero_iff_dvd.mpr h))
      · have hnot : ¬ ∀ p ∈ P₂, ¬ p ∣ m := by
          intro hall
          exact hm₁ (mem_filter.mpr ⟨hm, hall⟩)
        push Not at hnot
        obtain ⟨p, hp₂, hpm⟩ := hnot
        have hpP : p ∈ P := by
          simp only [P, P₂, rankinPrimesIoc, mem_filter, mem_Ioc] at hp₂ ⊢
          exact ⟨⟨hp₂.2.pos, by omega⟩, hp₂.2⟩
        refine ⟨p, hpP, ?_⟩
        have h := hP_dvd_N p hpP
        rw [ha_P₂ p hp₂, add_zero] at h
        exact dvd_add h hpm
    obtain ⟨p, hpP, hpdvd⟩ := hexists_p
    have hp_prime : p.Prime := (mem_filter.mp hpP).2
    have hp_le : p ≤ 4 * M := (mem_Ioc.mp (mem_filter.mp hpP).1).2
    have h4M_lt_Q : 4 * M < Q := lt_primorial_self (by omega : 2 < 4 * M)
    have hm1 : 1 ≤ m := (mem_Icc.mp hm).1
    have hp_lt_Nm : p < N + m := by
      have : Q ≤ N := Nat.le_add_left Q (N₀ % Q)
      omega
    intro hprime
    rcases hprime.eq_one_or_self_of_dvd p hpdvd with h1 | heq
    · exact hp_prime.ne_one h1
    · omega

/- ### Section 5: Composite run to prime gap -/

private lemma rankin_exists_prime_gap_of_composite_run {N U : ℕ} (hN : 2 ≤ N)
    (hcomp : ∀ m ∈ Icc 1 U, ¬ (N + m).Prime) :
    ∃ n : ℕ, n.nth Nat.Prime ≤ N ∧ N + U < (n + 1).nth Nat.Prime ∧
      U < (n + 1).nth Nat.Prime - n.nth Nat.Prime := by
  have hcount_pos : 0 < Nat.count Nat.Prime (N + 1) := by
    have h3 : 1 ≤ Nat.count Nat.Prime 3 := by
      rw [Nat.count_succ, Nat.count_succ, Nat.count_succ, Nat.count_zero]
      simp [Nat.prime_two]
    have hmono : Nat.count Nat.Prime 3 ≤ Nat.count Nat.Prime (N + 1) :=
      Nat.count_monotone Nat.Prime (by omega)
    omega
  set n : ℕ := Nat.count Nat.Prime (N + 1) - 1
  have hn1 : n + 1 = Nat.count Nat.Prime (N + 1) := by omega
  have hpn_le : n.nth Nat.Prime ≤ N := by
    have hlt : n.nth Nat.Prime < N + 1 := Nat.nth_lt_of_lt_count (by omega)
    omega
  have hpn1_gt : N < (n + 1).nth Nat.Prime := by
    have hge : N + 1 ≤ (n + 1).nth Nat.Prime := by
      rw [hn1]
      exact Nat.le_nth_count Nat.infinite_setOfPred_prime (N + 1)
    omega
  have hpn1_gtU : N + U < (n + 1).nth Nat.Prime := by
    by_contra hle
    push Not at hle
    set m : ℕ := (n + 1).nth Nat.Prime - N
    have hm_mem : m ∈ Icc 1 U := mem_Icc.mpr ⟨by omega, by omega⟩
    have hm_eq : N + m = (n + 1).nth Nat.Prime := by omega
    have hprime : (N + m).Prime := by
      rw [hm_eq]
      exact Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (n + 1)
    exact hcomp m hm_mem hprime
  exact ⟨n, hpn_le, hpn1_gtU, by omega⟩

private noncomputable def rankinGap (M : ℕ) : ℕ :=
  ⌊(1 : ℝ) / 20000 * (4 * (M : ℝ)) * Real.log (4 * (M : ℝ)) *
      Real.log (Real.log (Real.log (4 * (M : ℝ)))) /
      (Real.log (Real.log (4 * (M : ℝ)))) ^ 2⌋₊

private lemma rankin_composite_run_of_large_M {M : ℕ}
    (hM_ge_exp : Real.exp (Real.exp 40) ≤ (M : ℝ)) :
    ∃ N : ℕ, primorial (4 * M) ≤ N ∧ N < 2 * primorial (4 * M) ∧
      (1 : ℝ) / 40000 * (4 * (M : ℝ)) * Real.log (4 * (M : ℝ)) *
          Real.log (Real.log (Real.log (4 * (M : ℝ)))) /
          (Real.log (Real.log (4 * (M : ℝ)))) ^ 2 ≤ (rankinGap M : ℝ) ∧
      ∀ m ∈ Icc 1 (rankinGap M), ¬ (N + m).Prime := by
  set x : ℝ := 4 * (M : ℝ)
  set L₁ : ℝ := Real.log x
  set L₂ : ℝ := Real.log L₁
  set L₃ : ℝ := Real.log L₂
  set c₁ : ℝ := 1 / 100
  set c : ℝ := 1 / 20000
  have he1_ge2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have he1_lt3 : Real.exp 1 < 3 := Real.exp_one_lt_three
  have hx_ge_exp : Real.exp (Real.exp 40) ≤ x := by
    have hMnn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    dsimp only [x]
    linarith
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx_ge_exp
  have hL₁_ge_exp40 : Real.exp 40 ≤ L₁ := by
    have := Real.log_le_log (Real.exp_pos _) hx_ge_exp
    rwa [Real.log_exp] at this
  have hL₁_ge_pow : (2 : ℝ) ^ (40 : ℕ) ≤ L₁ := by
    have h1 : (2 : ℝ) ^ (40 : ℕ) ≤ (Real.exp 1) ^ (40 : ℕ) :=
      pow_le_pow_left₀ (by norm_num) he1_ge2 40
    have h2 : (Real.exp 1) ^ (40 : ℕ) = Real.exp 40 := by
      rw [← Real.exp_nat_mul]; norm_num
    linarith
  have hL₁_pos : 0 < L₁ := lt_of_lt_of_le (by positivity) hL₁_ge_pow
  have hL₂_ge40 : (40 : ℝ) ≤ L₂ := by
    have := Real.log_le_log (Real.exp_pos 40) hL₁_ge_exp40
    rwa [Real.log_exp] at this
  have hL₂_pos : 0 < L₂ := by linarith
  have hL₃_ge3 : (3 : ℝ) ≤ L₃ := by
    have hexp3 : Real.exp 3 ≤ L₂ := by
      have h1 : Real.exp 3 = (Real.exp 1) ^ (3 : ℕ) := by
        rw [← Real.exp_nat_mul]; norm_num
      have h2 : (Real.exp 1) ^ (3 : ℕ) ≤ (3 : ℝ) ^ (3 : ℕ) :=
        pow_le_pow_left₀ (Real.exp_pos 1).le he1_lt3.le 3
      norm_num at h2
      linarith
    have := Real.log_le_log (Real.exp_pos 3) hexp3
    rwa [Real.log_exp] at this
  have hL₃_pos : 0 < L₃ := by linarith
  have hL₃_le_L₂ : L₃ ≤ L₂ := by
    linarith [Real.log_le_sub_one_of_pos hL₂_pos]
  have hL₂_le_rpow : L₂ ≤ 4 * L₁ ^ ((1 : ℝ) / 4) := by
    have h := Real.log_le_rpow_div (x := L₁) (ε := 1 / 4) hL₁_pos.le (by norm_num)
    linarith
  have hL₁_14 : (2 : ℝ) ^ (10 : ℕ) ≤ L₁ ^ ((1 : ℝ) / 4) := by
    have hpow : ((2 : ℝ) ^ (10 : ℕ)) ^ (4 : ℝ) = (2 : ℝ) ^ (40 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    calc
      (2 : ℝ) ^ (10 : ℕ) = (((2 : ℝ) ^ (10 : ℕ)) ^ (4 : ℝ)) ^ ((1 : ℝ) / 4) := by
        rw [← Real.rpow_mul (by positivity)]; norm_num
      _ = ((2 : ℝ) ^ (40 : ℕ)) ^ ((1 : ℝ) / 4) := by rw [hpow]
      _ ≤ L₁ ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow (by positivity) hL₁_ge_pow (by norm_num)
  have hL₁_12 : (2 : ℝ) ^ (20 : ℕ) ≤ L₁ ^ ((1 : ℝ) / 2) := by
    have hpow : ((2 : ℝ) ^ (20 : ℕ)) ^ (2 : ℝ) = (2 : ℝ) ^ (40 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    calc
      (2 : ℝ) ^ (20 : ℕ) = (((2 : ℝ) ^ (20 : ℕ)) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := by
        rw [← Real.rpow_mul (by positivity)]; norm_num
      _ = ((2 : ℝ) ^ (40 : ℕ)) ^ ((1 : ℝ) / 2) := by rw [hpow]
      _ ≤ L₁ ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow (by positivity) hL₁_ge_pow (by norm_num)
  have hL₁_34 : (2 : ℝ) ^ (30 : ℕ) ≤ L₁ ^ ((3 : ℝ) / 4) := by
    have hsplit : L₁ ^ ((3 : ℝ) / 4) = L₁ ^ ((1 : ℝ) / 2) * L₁ ^ ((1 : ℝ) / 4) := by
      rw [← Real.rpow_add hL₁_pos]; norm_num
    rw [hsplit]
    have hmul := mul_le_mul hL₁_12 hL₁_14 (by positivity) (by positivity)
    norm_num at hmul ⊢
    linarith
  have hM_cheb : 134 ^ 4 ≤ M := by
    have hx_ge_L₁ : L₁ ≤ x := by linarith [Real.log_le_sub_one_of_pos hx_pos]
    have h4M : (2 : ℝ) ^ (40 : ℕ) ≤ 4 * (M : ℝ) := hL₁_ge_pow.trans hx_ge_L₁
    have hM_real : (322417936 : ℝ) ≤ (M : ℝ) := by norm_num at h4M; linarith
    have hM_nat : 322417936 ≤ M := by exact_mod_cast hM_real
    omega
  have hM_ge2 : 2 ≤ M := by omega
  -- Define sieve parameters Y, J, η, δ, U
  set logY_real : ℝ := c₁ * L₁ * L₃ / L₂
  set y_real : ℝ := Real.exp logY_real
  set Y : ℕ := ⌊y_real⌋₊
  set J : ℕ := ⌊logY_real⌋₊ + 1
  set η : ℝ := L₃ / (J : ℝ)
  set δ : ℝ := 1 - η
  set U_real : ℝ := c * x * L₁ * L₃ / L₂ ^ 2
  set U : ℕ := ⌊U_real⌋₊
  -- Inequalities for logY_real, Y, J
  have hL₁_div_L₂ : (200 : ℝ) ≤ L₁ / L₂ := by
    rw [le_div_iff₀ hL₂_pos]
    have hprod : L₁ ^ ((3 : ℝ) / 4) * L₁ ^ ((1 : ℝ) / 4) = L₁ := by
      rw [← Real.rpow_add hL₁_pos]; norm_num
    have h1 : (800 : ℝ) ≤ L₁ ^ ((3 : ℝ) / 4) := by norm_num at hL₁_34; linarith
    have h2 : 0 ≤ L₁ ^ ((1 : ℝ) / 4) := by positivity
    nlinarith only [hprod, hL₂_le_rpow, mul_le_mul_of_nonneg_right h1 h2]
  have hlogY_ge2 : (2 : ℝ) ≤ logY_real := by
    dsimp only [logY_real, c₁]
    have h1 : (200 : ℝ) * 1 ≤ (L₁ / L₂) * L₃ :=
      mul_le_mul hL₁_div_L₂ (by linarith) (by norm_num) (by positivity)
    have heq : (1 : ℝ) / 100 * L₁ * L₃ / L₂ = (1 / 100) * ((L₁ / L₂) * L₃) := by ring
    linarith
  have hlogY_le : logY_real ≤ (1 / 100 : ℝ) * L₁ := by
    dsimp only [logY_real, c₁]
    have hratio : L₃ / L₂ ≤ 1 := (div_le_one hL₂_pos).mpr hL₃_le_L₂
    have heq : (1 : ℝ) / 100 * L₁ * L₃ / L₂ = ((1 : ℝ) / 100 * L₁) * (L₃ / L₂) := by ring
    rw [heq]
    nlinarith only [hratio, hL₁_pos]
  have hY_ge2 : 2 ≤ Y := by
    have hy_ge4 : (4 : ℝ) ≤ y_real := by
      have h1 : Real.exp 2 ≤ y_real := Real.exp_le_exp.mpr hlogY_ge2
      have h2 : (4 : ℝ) ≤ Real.exp 2 := by
        rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
        nlinarith only [he1_ge2]
      linarith
    have : 4 ≤ Y := Nat.le_floor hy_ge4
    omega
  have hY_lt_M : Y < M := by
    have hlogM : Real.log (M : ℝ) = L₁ - Real.log 4 := by
      have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
      dsimp only [L₁, x]
      rw [Real.log_mul (by norm_num) hMpos.ne']
      ring
    have hlt_log : logY_real < Real.log (M : ℝ) := by
      have h4 := rankin_log_four_le_three_halves
      norm_num at hL₁_ge_pow
      linarith
    have hy_lt_M : y_real < (M : ℝ) := by
      have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
      rw [← Real.exp_log hMpos]
      exact Real.exp_lt_exp.mpr hlt_log
    have hY_le_y : (Y : ℝ) ≤ y_real := Nat.floor_le (Real.exp_pos _).le
    have : (Y : ℝ) < (M : ℝ) := lt_of_le_of_lt hY_le_y hy_lt_M
    exact_mod_cast this
  have hJ_ge2 : 2 ≤ J := by
    have : 2 ≤ ⌊logY_real⌋₊ := Nat.le_floor hlogY_ge2
    omega
  have hJ_gt : logY_real < (J : ℝ) := by
    dsimp only [J]
    push_cast
    exact Nat.lt_floor_add_one logY_real
  have hJ_le_2 : (J : ℝ) ≤ 2 * logY_real := by
    dsimp only [J]
    push_cast
    have : (⌊logY_real⌋₊ : ℝ) ≤ logY_real := Nat.floor_le (by linarith)
    linarith
  have hJ_le_L₁ : (J : ℝ) ≤ L₁ := by linarith
  have hYJ : (Y : ℝ) < Real.exp (J : ℝ) := by
    have h1 : (Y : ℝ) ≤ y_real := Nat.floor_le (Real.exp_pos _).le
    exact lt_of_le_of_lt h1 (Real.exp_lt_exp.mpr hJ_gt)
  -- Inequalities for η, δ
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast (by omega : 0 < J)
  have hη_pos : 0 < η := div_pos hL₃_pos hJ_pos
  have hη_le : η ≤ 1 / 4 := by
    have h1 : η ≤ L₃ / logY_real := div_le_div_of_nonneg_left hL₃_pos.le (by linarith) hJ_gt.le
    have h2 : L₃ / logY_real = 100 * L₂ / L₁ := by
      dsimp only [logY_real, c₁]
      field_simp [hL₁_pos.ne', hL₂_pos.ne', hL₃_pos.ne']
    rw [h2] at h1
    have h3 : 100 * L₂ / L₁ ≤ 1 / 4 := by
      rw [div_le_iff₀ hL₁_pos]
      have hprod : L₁ ^ ((3 : ℝ) / 4) * L₁ ^ ((1 : ℝ) / 4) = L₁ := by
        rw [← Real.rpow_add hL₁_pos]; norm_num
      have h34 : (1600 : ℝ) ≤ L₁ ^ ((3 : ℝ) / 4) := by norm_num at hL₁_34; linarith
      have h14nn : 0 ≤ L₁ ^ ((1 : ℝ) / 4) := by positivity
      nlinarith only [hprod, hL₂_le_rpow, mul_le_mul_of_nonneg_right h34 h14nn]
    linarith
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  have hη_L₁ : 50 * L₂ ≤ η * L₁ := by
    dsimp only [η]
    have h1 : L₃ / (2 * logY_real) ≤ L₃ / (J : ℝ) :=
      div_le_div_of_nonneg_left hL₃_pos.le hJ_pos hJ_le_2
    have h2 : L₃ / (2 * logY_real) * L₁ = 50 * L₂ := by
      dsimp only [logY_real, c₁]
      field_simp [hL₁_pos.ne', hL₂_pos.ne', hL₃_pos.ne']
      ring
    nlinarith only [h1, h2, hL₁_pos]
  have hη_J : η * (J : ℝ) = L₃ := div_mul_cancel₀ L₃ hJ_pos.ne'
  -- Inequalities for U_real and U
  have hU_ratio_ge1 : (1 : ℝ) ≤ c * L₁ * L₃ / L₂ ^ 2 := by
    dsimp only [c]
    rw [one_le_div (sq_pos_of_pos hL₂_pos)]
    have hL₂_sq : L₂ ^ 2 ≤ 16 * L₁ ^ ((1 : ℝ) / 2) := by
      have hsq : (L₁ ^ ((1 : ℝ) / 4)) ^ 2 = L₁ ^ ((1 : ℝ) / 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hL₁_pos.le]; norm_num
      have hrp_nn : 0 ≤ L₁ ^ ((1 : ℝ) / 4) := Real.rpow_nonneg hL₁_pos.le _
      have hsq_le : L₂ ^ 2 ≤ (4 * L₁ ^ ((1 : ℝ) / 4)) ^ 2 :=
        sq_le_sq' (by linarith only [hL₂_pos, hrp_nn]) hL₂_le_rpow
      nlinarith only [hsq, hsq_le]
    have hprod : L₁ ^ ((1 : ℝ) / 2) * L₁ ^ ((1 : ℝ) / 2) = L₁ := by
      rw [← Real.rpow_add hL₁_pos]; norm_num
    have h12 : (320000 : ℝ) ≤ L₁ ^ ((1 : ℝ) / 2) := by norm_num at hL₁_12; linarith
    have h12nn : 0 ≤ L₁ ^ ((1 : ℝ) / 2) := by positivity
    have hmul := mul_le_mul_of_nonneg_right h12 h12nn
    nlinarith only [hL₂_sq, hprod, hmul, hL₃_ge3]
  have hx_le_Ureal : x ≤ U_real := by
    have heq : U_real = x * (c * L₁ * L₃ / L₂ ^ 2) := by dsimp only [U_real]; ring
    rw [heq]
    exact le_mul_of_one_le_right hx_pos.le hU_ratio_ge1
  have h4M_le_U : 4 * M ≤ U := by
    have : ((4 * M : ℕ) : ℝ) ≤ U_real := by push_cast; exact hx_le_Ureal
    exact Nat.le_floor this
  have hM_le_U : M ≤ U := by omega
  have hU_ge_x : x ≤ (U : ℝ) := by
    have : ((4 * M : ℕ) : ℝ) ≤ (U : ℝ) := by exact_mod_cast h4M_le_U
    push_cast at this
    exact this
  have hU_pos : (0 : ℝ) < (U : ℝ) := lt_of_lt_of_le hx_pos hU_ge_x
  have hU_le_Ureal : (U : ℝ) ≤ U_real := Nat.floor_le (by linarith)
  have hU_ge_half : U_real / 2 ≤ (U : ℝ) := by
    have hlt := Nat.lt_floor_add_one U_real
    have hx_ge4 : (4 : ℝ) ≤ x := by
      have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge2
      dsimp only [x]; linarith
    linarith only [hlt, hx_le_Ureal, hx_ge4]
  have hU_le_ML₁ : (U : ℝ) ≤ (M : ℝ) * L₁ := by
    have hratio : 4 * c * L₃ / L₂ ^ 2 ≤ 1 := by
      dsimp only [c]
      rw [div_le_one (sq_pos_of_pos hL₂_pos)]
      nlinarith only [hL₂_ge40, hL₃_le_L₂]
    have heq : U_real = ((M : ℝ) * L₁) * (4 * c * L₃ / L₂ ^ 2) := by
      dsimp only [U_real, x]; ring
    have hML₁_nn : 0 ≤ (M : ℝ) * L₁ := by positivity
    calc
      (U : ℝ) ≤ U_real := hU_le_Ureal
      _ = ((M : ℝ) * L₁) * (4 * c * L₃ / L₂ ^ 2) := heq
      _ ≤ (M : ℝ) * L₁ := mul_le_of_le_one_right hML₁_nn hratio
  have hU_le_xL₁ : (U : ℝ) ≤ x * L₁ := by
    dsimp only [x]
    nlinarith only [hU_le_ML₁, hL₁_pos, (Nat.cast_nonneg M : (0 : ℝ) ≤ (M : ℝ))]
  -- Bound on |T₁| (Y-smooth numbers in [1, U])
  set P₁ : Finset ℕ := rankinPrimesIoc 0 Y
  set P₂ : Finset ℕ := rankinPrimesIoc Y M
  set P₃ : Finset ℕ := rankinPrimesIoc M (4 * M)
  set T₁ : Finset ℕ := rankinSmooth U P₁
  set T₂ : Finset ℕ := rankinLargePrime M U
  have hT₁_le : (T₁.card : ℝ) ≤ x / (8 * L₁) := by
    have hcard := rankin_card_smooth_le U Y hδ_pos
    have hU_rpow : (U : ℝ) ^ δ = (U : ℝ) * Real.exp (-η * Real.log (U : ℝ)) := by
      dsimp only [δ]
      rw [Real.rpow_sub hU_pos, Real.rpow_one, Real.rpow_def_of_pos hU_pos,
        div_eq_mul_inv, ← Real.exp_neg]
      congr 2
      ring
    have hprod_pos : 0 < ∏ p ∈ P₁, (1 - (p : ℝ) ^ (-δ))⁻¹ := by
      apply Finset.prod_pos
      intro p hp
      have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (mem_filter.mp hp).2.one_lt
      have hlt1 : (p : ℝ) ^ (-δ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp1 (neg_lt_zero.mpr hδ_pos)
      exact inv_pos.mpr (sub_pos.mpr hlt1)
    have hprod_eq : ∏ p ∈ P₁, (1 - (p : ℝ) ^ (-δ))⁻¹ =
        Real.exp (∑ p ∈ P₁, -Real.log (1 - (p : ℝ) ^ (-δ))) := by
      rw [← Real.exp_log hprod_pos, Real.log_prod]
      · congr 1
        apply Finset.sum_congr rfl
        intro p _
        exact Real.log_inv _
      · intro p hp
        have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (mem_filter.mp hp).2.one_lt
        have hlt1 : (p : ℝ) ^ (-δ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp1 (neg_lt_zero.mpr hδ_pos)
        exact (inv_pos.mpr (sub_pos.mpr hlt1)).ne'
    have hsum_log : ∑ p ∈ P₁, -Real.log (1 - (p : ℝ) ^ (-δ)) ≤ 13 * L₂ := by
      have h1 := rankin_sum_neg_log_one_sub_le hJ_ge2 hYJ hη_pos hη_le
      rw [hη_J, Real.exp_log hL₂_pos] at h1
      have hlogJ : Real.log (J : ℝ) ≤ L₂ := Real.log_le_log hJ_pos hJ_le_L₁
      linarith
    have hlogU_ge : L₁ ≤ Real.log (U : ℝ) := Real.log_le_log hx_pos hU_ge_x
    have hnet : -η * Real.log (U : ℝ) + ∑ p ∈ P₁, -Real.log (1 - (p : ℝ) ^ (-δ)) ≤ -37 * L₂ := by
      have : η * L₁ ≤ η * Real.log (U : ℝ) := mul_le_mul_of_nonneg_left hlogU_ge hη_pos.le
      linarith
    have hexp_37 : Real.exp (-37 * L₂) = (L₁ ^ (37 : ℕ))⁻¹ := by
      rw [show (-37 * L₂ : ℝ) = -((37 : ℕ) * L₂) by norm_num, Real.exp_neg, Real.exp_nat_mul,
        Real.exp_log hL₁_pos]
    calc
      (T₁.card : ℝ)
        ≤ (U : ℝ) * Real.exp (-η * Real.log (U : ℝ)) *
            Real.exp (∑ p ∈ P₁, -Real.log (1 - (p : ℝ) ^ (-δ))) := by
          rw [← hU_rpow, ← hprod_eq]; exact hcard
      _ = (U : ℝ) * Real.exp (-η * Real.log (U : ℝ) +
            ∑ p ∈ P₁, -Real.log (1 - (p : ℝ) ^ (-δ))) := by rw [mul_assoc, ← Real.exp_add]
      _ ≤ (U : ℝ) * Real.exp (-37 * L₂) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hnet) hU_pos.le
      _ = (U : ℝ) * (L₁ ^ (37 : ℕ))⁻¹ := by rw [hexp_37]
      _ ≤ (x * L₁) * (L₁ ^ (37 : ℕ))⁻¹ :=
          mul_le_mul_of_nonneg_right hU_le_xL₁ (by positivity)
      _ ≤ x / (8 * L₁) := by
          have hL₁_pow : (8 : ℝ) ≤ L₁ ^ (35 : ℕ) := by
            have hL₁_2 : (2 : ℝ) ≤ L₁ := by norm_num at hL₁_ge_pow; linarith
            have : (2 : ℝ) ^ (35 : ℕ) ≤ L₁ ^ (35 : ℕ) :=
              pow_le_pow_left₀ (by norm_num) hL₁_2 35
            norm_num at this
            linarith
          rw [← div_eq_mul_inv, div_le_div_iff₀ (pow_pos hL₁_pos 37) (by positivity)]
          have h37 : L₁ ^ (37 : ℕ) = L₁ ^ (35 : ℕ) * (L₁ * L₁) := by ring
          rw [h37]
          nlinarith only [hL₁_pow, mul_pos hx_pos (mul_pos hL₁_pos hL₁_pos)]
  -- Bound on |T₂| (integers in [1, U] with a prime factor > M)
  have hT₂_le : (T₂.card : ℝ) ≤ 20 * c * x * L₃ / L₂ := by
    have h1 := rankin_card_large_prime_factor_le hM_ge2 hM_le_U
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    have hlogM_ge : L₁ / 2 ≤ Real.log (M : ℝ) := by
      have hlogM : Real.log (M : ℝ) = L₁ - Real.log 4 := by
        dsimp only [L₁, x]
        rw [Real.log_mul (by norm_num) hMpos.ne']
        ring
      have h4 := rankin_log_four_le_three_halves
      norm_num at hL₁_ge_pow
      linarith
    have hUM_pos : (0 : ℝ) < ((U / M : ℕ) : ℝ) := by
      have : 1 ≤ U / M := Nat.div_pos hM_le_U (by omega)
      exact_mod_cast (by omega : 0 < U / M)
    have hUM_le : ((U / M : ℕ) : ℝ) ≤ L₁ := by
      have hdiv : ((U / M : ℕ) : ℝ) ≤ (U : ℝ) / (M : ℝ) := by
        rw [le_div_iff₀ hMpos]
        exact_mod_cast Nat.div_mul_le_self U M
      have hle : (U : ℝ) / (M : ℝ) ≤ L₁ := (div_le_iff₀ hMpos).mpr (by rw [mul_comm]; exact hU_le_ML₁)
      linarith
    have hlogUM : 1 + Real.log ((U / M : ℕ) : ℝ) ≤ 2 * L₂ := by
      have : Real.log ((U / M : ℕ) : ℝ) ≤ L₂ := Real.log_le_log hUM_pos hUM_le
      linarith
    have hfrac : 5 * (U : ℝ) / Real.log (M : ℝ) ≤ 10 * U_real / L₁ := by
      calc
        5 * (U : ℝ) / Real.log (M : ℝ)
          ≤ 5 * U_real / Real.log (M : ℝ) :=
            div_le_div_of_nonneg_right (by linarith) (by linarith)
        _ ≤ 5 * U_real / (L₁ / 2) :=
            div_le_div_of_nonneg_left (by positivity) (by linarith) hlogM_ge
        _ = 10 * U_real / L₁ := by ring
    calc
      (T₂.card : ℝ)
        ≤ (5 * (U : ℝ) / Real.log (M : ℝ)) * (1 + Real.log ((U / M : ℕ) : ℝ)) := h1
      _ ≤ (10 * U_real / L₁) * (2 * L₂) := by
          apply mul_le_mul hfrac hlogUM
          · have : 0 ≤ Real.log ((U / M : ℕ) : ℝ) := Real.log_natCast_nonneg _
            linarith
          · positivity
      _ = 20 * c * x * L₃ / L₂ := by
          dsimp only [U_real]
          field_simp [hL₁_pos.ne', hL₂_pos.ne']
          ring
  -- Combine T₁, T₂, and Euler product bound to verify Stage 3 cardinality condition
  have hprod_le_inv : ∏ p ∈ P₁, (1 - 1 / (p : ℝ)) ≤ L₂ / (c₁ * L₁ * L₃) := by
    have h1 := rankin_prod_one_sub_inv_primes_le Y (by omega)
    have hlog_ge : logY_real ≤ Real.log ((Y : ℝ) + 1) := by
      have hy_lt : y_real < (Y : ℝ) + 1 := Nat.lt_floor_add_one y_real
      have := Real.log_le_log (Real.exp_pos _) hy_lt.le
      rwa [Real.log_exp] at this
    have h2 : 1 / Real.log ((Y : ℝ) + 1) ≤ 1 / logY_real :=
      one_div_le_one_div_of_le (by linarith) hlog_ge
    have h3 : 1 / logY_real = L₂ / (c₁ * L₁ * L₃) := by
      dsimp only [logY_real, c₁]
      field_simp [hL₁_pos.ne', hL₂_pos.ne', hL₃_pos.ne']
    linarith
  have hprod_nn : 0 ≤ ∏ p ∈ P₁, (1 - 1 / (p : ℝ)) := by
    apply Finset.prod_nonneg
    intro p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (mem_filter.mp hp).2.two_le
    have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    linarith
  set S₁ : Finset ℕ := (Icc 1 U).filter (fun m => ∀ p ∈ P₂, ¬ p ∣ m)
  have hS₁_sub : S₁ ⊆ T₁ ∪ T₂ := by
    intro m hm
    simp only [S₁, mem_filter] at hm
    rw [mem_union]
    by_cases hsm : ∀ p, p.Prime → p ∣ m → p ≤ Y
    · left
      simp only [T₁, rankinSmooth, P₁, rankinPrimesIoc, mem_filter, mem_Ioc]
      exact ⟨hm.1, fun p hp hpm => ⟨⟨hp.pos, hsm p hp hpm⟩, hp⟩⟩
    · right
      push Not at hsm
      obtain ⟨q, hqP, hqm, hYq⟩ := hsm
      have hMq : M < q := by
        by_contra hle
        push Not at hle
        have hqP₂ : q ∈ P₂ := mem_filter.mpr ⟨mem_Ioc.mpr ⟨hYq, hle⟩, hqP⟩
        exact hm.2 q hqP₂ hqm
      simp only [T₂, rankinLargePrime, mem_filter]
      exact ⟨hm.1, ⟨q, hqP, hMq, hqm⟩⟩
  have hS₁_card : (S₁.card : ℝ) ≤ (T₁.card : ℝ) + (T₂.card : ℝ) := by
    have hnat : S₁.card ≤ T₁.card + T₂.card :=
      (Finset.card_le_card hS₁_sub).trans (Finset.card_union_le T₁ T₂)
    exact_mod_cast hnat
  have hsieve : (S₁.card : ℝ) * ∏ p ∈ P₁, (1 - 1 / (p : ℝ)) ≤ (P₃.card : ℝ) := by
    have hT₁_part : (T₁.card : ℝ) * ∏ p ∈ P₁, (1 - 1 / (p : ℝ)) ≤ x / (8 * L₁) := by
      calc
        (T₁.card : ℝ) * ∏ p ∈ P₁, (1 - 1 / (p : ℝ))
          ≤ (T₁.card : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left (rankin_prod_one_sub_inv_primes_le_one Y) (Nat.cast_nonneg _)
        _ = (T₁.card : ℝ) := mul_one _
        _ ≤ x / (8 * L₁) := hT₁_le
    have hT₂_part : (T₂.card : ℝ) * ∏ p ∈ P₁, (1 - 1 / (p : ℝ)) ≤ x / (10 * L₁) := by
      calc
        (T₂.card : ℝ) * ∏ p ∈ P₁, (1 - 1 / (p : ℝ))
          ≤ (20 * c * x * L₃ / L₂) * (L₂ / (c₁ * L₁ * L₃)) :=
            mul_le_mul hT₂_le hprod_le_inv hprod_nn (by positivity)
        _ = x / (10 * L₁) := by
            dsimp only [c, c₁]
            field_simp [hL₁_pos.ne', hL₂_pos.ne', hL₃_pos.ne']
            ring
    have hP₃_ge : x / (4 * L₁) ≤ (P₃.card : ℝ) := by
      have h := rankin_card_primesIoc_four_mul_ge hM_cheb
      have heq : (M : ℝ) / Real.log (4 * (M : ℝ)) = x / (4 * L₁) := by
        dsimp only [x, L₁]
        field_simp [hL₁_pos.ne']
      linarith
    have hsum_le : x / (8 * L₁) + x / (10 * L₁) ≤ x / (4 * L₁) := by
      have hpos : 0 < x / L₁ := div_pos hx_pos hL₁_pos
      have : x / (8 * L₁) + x / (10 * L₁) = (9 / 40) * (x / L₁) := by ring
      have : x / (4 * L₁) = (10 / 40) * (x / L₁) := by ring
      linarith
    calc
      (S₁.card : ℝ) * ∏ p ∈ P₁, (1 - 1 / (p : ℝ))
        ≤ ((T₁.card : ℝ) + (T₂.card : ℝ)) * ∏ p ∈ P₁, (1 - 1 / (p : ℝ)) :=
          mul_le_mul_of_nonneg_right hS₁_card hprod_nn
      _ = (T₁.card : ℝ) * ∏ p ∈ P₁, (1 - 1 / (p : ℝ)) +
            (T₂.card : ℝ) * ∏ p ∈ P₁, (1 - 1 / (p : ℝ)) := add_mul _ _ _
      _ ≤ x / (8 * L₁) + x / (10 * L₁) := add_le_add hT₁_part hT₂_part
      _ ≤ x / (4 * L₁) := hsum_le
      _ ≤ (P₃.card : ℝ) := hP₃_ge
  -- Produce the composite run (N, N + U]
  obtain ⟨N, hN_ge, hN_lt, hcomp⟩ := rankin_exists_composite_run hY_lt_M (by omega) hsieve
  have hU_eq : U = rankinGap M := rfl
  refine ⟨N, hN_ge, hN_lt, ?_, ?_⟩
  · rw [← hU_eq]
    have hhalf_eq : (1 : ℝ) / 40000 * x * L₁ * L₃ / L₂ ^ 2 = U_real / 2 := by
      dsimp only [U_real, c]; ring
    linarith only [hhalf_eq, hU_ge_half]
  · rwa [← hU_eq]

private lemma rankin_rhs_bound {M n : ℕ}
    (hM_ge_exp : Real.exp (Real.exp 40) ≤ (M : ℝ))
    (hn_ge_eee2 : Real.exp (Real.exp (Real.exp 2)) ≤ (n : ℝ))
    (hn_le_exp : (n : ℝ) ≤ Real.exp (2 * (4 * (M : ℝ)))) :
    (1 : ℝ) / 320000 * Real.log (Real.log (n : ℝ)) *
        Real.log (Real.log (Real.log (Real.log (n : ℝ)))) /
        (Real.log (Real.log (Real.log (n : ℝ)))) ^ 2 * Real.log (n : ℝ) ≤
      (1 : ℝ) / 40000 * (4 * (M : ℝ)) * Real.log (4 * (M : ℝ)) *
        Real.log (Real.log (Real.log (4 * (M : ℝ)))) /
        (Real.log (Real.log (4 * (M : ℝ)))) ^ 2 := by
  set x : ℝ := 4 * (M : ℝ)
  set L₁ : ℝ := Real.log x
  set L₂ : ℝ := Real.log L₁
  set L₃ : ℝ := Real.log L₂
  have he1_ge2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have he1_lt3 : Real.exp 1 < 3 := Real.exp_one_lt_three
  have hx_ge_exp : Real.exp (Real.exp 40) ≤ x := by
    have hMnn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    dsimp only [x]; linarith
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx_ge_exp
  have hL₁_ge_exp40 : Real.exp 40 ≤ L₁ := by
    have := Real.log_le_log (Real.exp_pos _) hx_ge_exp
    rwa [Real.log_exp] at this
  have hL₁_ge_pow : (2 : ℝ) ^ (40 : ℕ) ≤ L₁ := by
    have h1 : (2 : ℝ) ^ (40 : ℕ) ≤ (Real.exp 1) ^ (40 : ℕ) :=
      pow_le_pow_left₀ (by norm_num) he1_ge2 40
    have h2 : (Real.exp 1) ^ (40 : ℕ) = Real.exp 40 := by
      rw [← Real.exp_nat_mul]; norm_num
    linarith
  have hL₁_pos : 0 < L₁ := lt_of_lt_of_le (by positivity) hL₁_ge_pow
  have hL₂_ge40 : (40 : ℝ) ≤ L₂ := by
    have := Real.log_le_log (Real.exp_pos 40) hL₁_ge_exp40
    rwa [Real.log_exp] at this
  have hL₂_pos : 0 < L₂ := by linarith
  have hL₃_ge3 : (3 : ℝ) ≤ L₃ := by
    have hexp3 : Real.exp 3 ≤ L₂ := by
      have h1 : Real.exp 3 = (Real.exp 1) ^ (3 : ℕ) := by
        rw [← Real.exp_nat_mul]; norm_num
      have h2 : (Real.exp 1) ^ (3 : ℕ) ≤ (3 : ℝ) ^ (3 : ℕ) :=
        pow_le_pow_left₀ (Real.exp_pos 1).le he1_lt3.le 3
      norm_num at h2
      linarith
    have := Real.log_le_log (Real.exp_pos 3) hexp3
    rwa [Real.log_exp] at this
  have hL₃_pos : 0 < L₃ := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hn_ge_eee2
  have hlogn_ge : Real.exp (Real.exp 2) ≤ Real.log (n : ℝ) := by
    have := Real.log_le_log (Real.exp_pos _) hn_ge_eee2
    rwa [Real.log_exp] at this
  have hlogn_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hlogn_ge
  have hlln_ge : Real.exp 2 ≤ Real.log (Real.log (n : ℝ)) := by
    have := Real.log_le_log (Real.exp_pos _) hlogn_ge
    rwa [Real.log_exp] at this
  have hlln_pos : 0 < Real.log (Real.log (n : ℝ)) := lt_of_lt_of_le (Real.exp_pos _) hlln_ge
  have hllln_ge2 : (2 : ℝ) ≤ Real.log (Real.log (Real.log (n : ℝ))) := by
    have := Real.log_le_log (Real.exp_pos 2) hlln_ge
    rwa [Real.log_exp] at this
  have hllln_pos : 0 < Real.log (Real.log (Real.log (n : ℝ))) := by linarith
  have hlllln_nn : 0 ≤ Real.log (Real.log (Real.log (Real.log (n : ℝ)))) :=
    Real.log_nonneg (by linarith)
  have hlogn_le : Real.log (n : ℝ) ≤ 2 * x := by
    have := Real.log_le_log hn_pos hn_le_exp
    rwa [Real.log_exp] at this
  have hlln_le : Real.log (Real.log (n : ℝ)) ≤ Real.log (2 * x) :=
    Real.log_le_log hlogn_pos hlogn_le
  have hlog2x_le : Real.log (2 * x) ≤ 2 * L₁ := by
    rw [Real.log_mul (by norm_num) hx_pos.ne']
    have h2 := Real.log_two_lt_d9
    norm_num at hL₁_ge_pow
    linarith
  have hlog2x_ge_L₁ : L₁ ≤ Real.log (2 * x) :=
    Real.log_le_log hx_pos (by linarith)
  have hll2x_ge_L₂ : L₂ ≤ Real.log (Real.log (2 * x)) :=
    Real.log_le_log hL₁_pos hlog2x_ge_L₁
  have hratio_le :
      Real.log (Real.log (n : ℝ)) / (Real.log (Real.log (Real.log (n : ℝ)))) ^ 2 ≤
        2 * L₁ / L₂ ^ 2 := by
    have hmono := rankin_div_log_sq_mono hlln_ge hlln_le
    calc
      Real.log (Real.log (n : ℝ)) / (Real.log (Real.log (Real.log (n : ℝ)))) ^ 2
        ≤ Real.log (2 * x) / (Real.log (Real.log (2 * x))) ^ 2 := hmono
      _ ≤ (2 * L₁) / L₂ ^ 2 := by
          have hsq : L₂ ^ 2 ≤ (Real.log (Real.log (2 * x))) ^ 2 :=
            sq_le_sq' (by linarith) hll2x_ge_L₂
          calc
            Real.log (2 * x) / (Real.log (Real.log (2 * x))) ^ 2
              ≤ (2 * L₁) / (Real.log (Real.log (2 * x))) ^ 2 :=
                div_le_div_of_nonneg_right hlog2x_le (sq_nonneg _)
            _ ≤ (2 * L₁) / L₂ ^ 2 :=
                div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hL₂_pos) hsq
  have hlllln_le : Real.log (Real.log (Real.log (Real.log (n : ℝ)))) ≤ 2 * L₃ := by
    have h1 : Real.log (Real.log (Real.log (n : ℝ))) ≤ Real.log (Real.log (2 * x)) :=
      Real.log_le_log hlln_pos hlln_le
    have h2 : Real.log (Real.log (2 * x)) ≤ Real.log (2 * L₁) :=
      Real.log_le_log (lt_of_lt_of_le hL₁_pos hlog2x_ge_L₁) hlog2x_le
    have h3 : Real.log (2 * L₁) ≤ 2 * L₂ := by
      rw [Real.log_mul (by norm_num) hL₁_pos.ne']
      have h2l := Real.log_two_lt_d9
      linarith
    have h4 : Real.log (Real.log (Real.log (Real.log (n : ℝ)))) ≤ Real.log (2 * L₂) :=
      Real.log_le_log hllln_pos (h1.trans (h2.trans h3))
    have h5 : Real.log (2 * L₂) ≤ 2 * L₃ := by
      rw [Real.log_mul (by norm_num) hL₂_pos.ne']
      have h2l := Real.log_two_lt_d9
      linarith
    exact h4.trans h5
  have hrearr :
      (1 : ℝ) / 320000 * Real.log (Real.log (n : ℝ)) *
          Real.log (Real.log (Real.log (Real.log (n : ℝ)))) /
          (Real.log (Real.log (Real.log (n : ℝ)))) ^ 2 * Real.log (n : ℝ) =
        (1 : ℝ) / 320000 *
          (((Real.log (Real.log (n : ℝ)) / (Real.log (Real.log (Real.log (n : ℝ)))) ^ 2) *
            Real.log (Real.log (Real.log (Real.log (n : ℝ))))) * Real.log (n : ℝ)) := by ring
  rw [hrearr]
  have hprod1 :
      (Real.log (Real.log (n : ℝ)) / (Real.log (Real.log (Real.log (n : ℝ)))) ^ 2) *
          Real.log (Real.log (Real.log (Real.log (n : ℝ)))) ≤
        (2 * L₁ / L₂ ^ 2) * (2 * L₃) :=
    mul_le_mul hratio_le hlllln_le hlllln_nn (by positivity)
  have hprod2 :
      ((Real.log (Real.log (n : ℝ)) / (Real.log (Real.log (Real.log (n : ℝ)))) ^ 2) *
          Real.log (Real.log (Real.log (Real.log (n : ℝ))))) * Real.log (n : ℝ) ≤
        ((2 * L₁ / L₂ ^ 2) * (2 * L₃)) * (2 * x) :=
    mul_le_mul hprod1 hlogn_le hlogn_pos.le (by positivity)
  have hconst : (1 : ℝ) / 320000 * (((2 * L₁ / L₂ ^ 2) * (2 * L₃)) * (2 * x)) =
      (1 : ℝ) / 40000 * x * L₁ * L₃ / L₂ ^ 2 := by ring
  have hmul_c := mul_le_mul_of_nonneg_left hprod2 (by norm_num : (0 : ℝ) ≤ 1 / 320000)
  linarith only [hmul_c, hconst]

end RankinHelpers

theorem erdos_4.variants.rankin :
    ∃ C > 0, Erdos4For C := by
  refine ⟨(1 : ℝ) / 320000, by norm_num, ?_⟩
  rw [Erdos4For, Set.infinite_iff_exists_gt]
  intro N_min
  let N_mono : ℕ := ⌈Real.exp (Real.exp (Real.exp 2))⌉₊ + 1
  let K : ℕ := max N_min N_mono
  let M : ℕ := max (⌈Real.exp (Real.exp 40)⌉₊ + 1) ((K + 1).nth Nat.Prime + 1)
  have hM_ge_exp : Real.exp (Real.exp 40) ≤ (M : ℝ) := by
    have h1 : ⌈Real.exp (Real.exp 40)⌉₊ ≤ M := le_trans (Nat.le_succ _) (le_max_left _ _)
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hM_gt_K : (K + 1).nth Nat.Prime < M :=
    lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
  have hM_ge2 : 2 ≤ M := by
    have h1 : (2 : ℝ) ≤ Real.exp (Real.exp 40) := by
      have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h40 : (1 : ℝ) ≤ Real.exp 40 := Real.one_le_exp (by norm_num)
      exact he1.trans (Real.exp_le_exp.mpr h40)
    have : (2 : ℝ) ≤ (M : ℝ) := h1.trans hM_ge_exp
    exact_mod_cast this
  obtain ⟨N, hN_ge, hN_lt, hU_ge, hcomp⟩ := rankin_composite_run_of_large_M hM_ge_exp
  have h4M_lt : 4 * M < primorial (4 * M) := lt_primorial_self (by omega : 2 < 4 * M)
  have hN_ge2 : 2 ≤ N := by omega
  obtain ⟨n, hpn_le, hpn1_gt, hgap⟩ := rankin_exists_prime_gap_of_composite_run hN_ge2 hcomp
  have hK_lt_n : K < n := by
    have h1 : (K + 1).nth Nat.Prime < (n + 1).nth Nat.Prime := by omega
    have h2 : K + 1 < n + 1 := (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mp h1
    omega
  have hn_gt_min : N_min < n := lt_of_le_of_lt (le_max_left _ _) hK_lt_n
  have hn_ge_mono : N_mono ≤ n := le_of_lt (lt_of_le_of_lt (le_max_right _ _) hK_lt_n)
  have hn_ge_eee2 : Real.exp (Real.exp (Real.exp 2)) ≤ (n : ℝ) := by
    have h1 : ⌈Real.exp (Real.exp (Real.exp 2))⌉₊ ≤ n := by
      dsimp only [N_mono] at hn_ge_mono
      omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hn_le_exp : (n : ℝ) ≤ Real.exp (2 * (4 * (M : ℝ))) := by
    have hn_le_pn : n ≤ n.nth Nat.Prime :=
      Nat.le_nth (fun hf => False.elim (Nat.infinite_setOfPred_prime hf))
    have hN_lt_pow : (N : ℝ) ≤ 2 * (4 : ℝ) ^ (4 * M) := by
      have h1 : N ≤ 2 * primorial (4 * M) := le_of_lt hN_lt
      have h2 : primorial (4 * M) ≤ 4 ^ (4 * M) := primorial_le_four_pow (4 * M)
      have h3 : N ≤ 2 * 4 ^ (4 * M) := le_trans h1 (Nat.mul_le_mul_left 2 h2)
      exact_mod_cast h3
    have hpow_le : (4 : ℝ) ^ (4 * M) ≤ Real.exp ((3 / 2 : ℝ) * (4 * (M : ℝ))) := by
      have heq : (4 : ℝ) ^ (4 * M) = Real.exp (Real.log 4 * (4 * (M : ℝ))) := by
        conv_lhs => rw [← Real.exp_log (by norm_num : (0 : ℝ) < 4), ← Real.exp_nat_mul]
        congr 1; push_cast; ring
      rw [heq]
      exact Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right rankin_log_four_le_three_halves (by positivity))
    have h2_le_exp : (2 : ℝ) ≤ Real.exp ((1 / 2 : ℝ) * (4 * (M : ℝ))) := by
      have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h1 : (1 : ℝ) ≤ (1 / 2 : ℝ) * (4 * (M : ℝ)) := by
        have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge2
        linarith
      exact he1.trans (Real.exp_le_exp.mpr h1)
    have hN_le_exp : (N : ℝ) ≤ Real.exp (2 * (4 * (M : ℝ))) := by
      calc
        (N : ℝ) ≤ 2 * (4 : ℝ) ^ (4 * M) := hN_lt_pow
        _ ≤ Real.exp ((1 / 2 : ℝ) * (4 * (M : ℝ))) * Real.exp ((3 / 2 : ℝ) * (4 * (M : ℝ))) :=
          mul_le_mul h2_le_exp hpow_le (by positivity) (Real.exp_pos _).le
        _ = Real.exp (2 * (4 * (M : ℝ))) := by rw [← Real.exp_add]; congr 1; ring
    have hn_le_N : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast (hn_le_pn.trans hpn_le)
    exact hn_le_N.trans hN_le_exp
  have hrhs := rankin_rhs_bound hM_ge_exp hn_ge_eee2 hn_le_exp
  refine ⟨n, ?_, hn_gt_min⟩
  simp only [Set.mem_ofPred_eq, gt_iff_lt]
  have hgap_real : (rankinGap M : ℝ) < (((n + 1).nth Nat.Prime - n.nth Nat.Prime : ℕ) : ℝ) := by
    exact_mod_cast hgap
  have hcast_sub : (((n + 1).nth Nat.Prime - n.nth Nat.Prime : ℕ) : ℝ) =
      ((n + 1).nth Nat.Prime : ℝ) - (n.nth Nat.Prime : ℝ) :=
    Nat.cast_sub (le_of_lt ((Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mpr (Nat.lt_succ_self n)))
  linarith only [hrhs, hU_ge, hgap_real, hcast_sub]

end OpenProofs.Erdos4
