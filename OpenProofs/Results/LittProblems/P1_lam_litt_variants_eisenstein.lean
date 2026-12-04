import FormalConjectures.LittProblems.«1»

/-!
# `LamLitt.lam_litt.variants.eisenstein`

Upstream: `LamLitt.lam_litt.variants.eisenstein` (category research solved),
`FormalConjectures/LittProblems/1.lean` line 106.

Proof idea (Eisenstein's Theorem, 1852):
Let `P ∈ ℚ[z][Y]` be a nonzero annihilating polynomial of minimal degree `d ≥ 1` for `f ∈ ℚ⟦z⟧`.
By minimality and characteristic zero, `g := P'(f) ≠ 0`, so `g` has finite order `k` with leading
coefficient `c := coeff k g ≠ 0`. Split `f = f_m + X ^ m * h` at `m = 2 * k + 1`, where `f_m` is
the degree-`< m` truncation of `f`. Choose `N ≥ 1` divisible by the denominators of all finitely
many rational coefficients of `P`, of `coeff i f` (`i < m`), and of `c⁻¹`.
By the polynomial Taylor / Hasse-derivative identity,
`0 = P(f) = P(f_m) + P'(f_m) * (X ^ m * h) + ∑_{r ≥ 2} (D^r P)(f_m) * (X ^ m * h)^r`.
Since `m > k`, `P'(f_m)` agrees with `g` through degree `k`, so extracting the `(n + m + k)`-th
coefficient isolates `c * coeff n h` while every other term (both from `P'(f_m) * h` and from
`r ≥ 2`, where `r * m ≥ m + k + 1`) involves only `coeff j h` with `j < n` and coefficients in
`ℤ[1/N]`. Multiplying by `c⁻¹ ∈ ℤ[1/N]` closes the strong induction `coeff n h ∈ ℤ[1/N]`.
-/

open Polynomial PowerSeries LamLitt

namespace OpenProofs.LamLitt

private lemma mem_adjoinInvNat_of_dvd {N : ℕ} (hN : N ≠ 0) {q : ℚ} (hdvd : q.den ∣ N) :
    q ∈ ℤAdjoinInvNat N := by
  obtain ⟨t, ht⟩ := hdvd
  have hden : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
  have ht0 : t ≠ 0 := by
    rintro rfl
    exact hN (by simpa using ht)
  have htq : (t : ℚ) ≠ 0 := by exact_mod_cast ht0
  have hq : q = ((q.num * (t : ℤ) : ℤ) : ℚ) * (1 / (N : ℚ)) := by
    have hNcast : (N : ℚ) = (q.den : ℚ) * (t : ℚ) := by exact_mod_cast ht
    calc
      q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
      _ = ((q.num * (t : ℤ) : ℤ) : ℚ) * (1 / (N : ℚ)) := by
        rw [hNcast, Int.cast_mul, Int.cast_natCast]
        field_simp
  rw [hq]
  refine mul_mem ?_ (Algebra.subset_adjoin (Set.mem_singleton _))
  simpa using (ℤAdjoinInvNat N).algebraMap_mem (q.num * (t : ℤ))

private lemma hasseDeriv_map {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (r : ℕ) (P : R[X]) :
    Polynomial.hasseDeriv r (P.map φ) = (Polynomial.hasseDeriv r P).map φ := by
  ext n
  simp [Polynomial.hasseDeriv_coeff, Polynomial.coeff_map, map_mul, map_natCast]

private lemma aeval_add_eq_sum_hasseDeriv {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (P : R[X]) (a b : S) :
    Polynomial.aeval (a + b) P =
      ∑ r ∈ Finset.range (P.natDegree + 1),
        Polynomial.aeval a (Polynomial.hasseDeriv r P) * b ^ r := by
  have hdeg : (Polynomial.taylor a (P.map (algebraMap R S))).natDegree < P.natDegree + 1 := by
    rw [Polynomial.natDegree_taylor]
    exact Nat.lt_succ_of_le Polynomial.natDegree_map_le
  calc
    Polynomial.aeval (a + b) P
        = (P.map (algebraMap R S)).eval (b + a) := by
          rw [Polynomial.aeval_def, ← Polynomial.eval_map, add_comm]
    _ = (Polynomial.taylor a (P.map (algebraMap R S))).eval b :=
          (Polynomial.taylor_eval a (P.map (algebraMap R S)) b).symm
    _ = ∑ r ∈ Finset.range (P.natDegree + 1),
          (Polynomial.taylor a (P.map (algebraMap R S))).coeff r * b ^ r :=
          (Polynomial.taylor a (P.map (algebraMap R S))).eval_eq_sum_range' hdeg b
    _ = ∑ r ∈ Finset.range (P.natDegree + 1),
          Polynomial.aeval a (Polynomial.hasseDeriv r P) * b ^ r := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Polynomial.taylor_coeff, hasseDeriv_map, Polynomial.eval_map, ← Polynomial.aeval_def]

private lemma aeval_add_eq_split {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (P : R[X]) (hd : 1 ≤ P.natDegree) (a b : S) :
    Polynomial.aeval (a + b) P =
      Polynomial.aeval a P + Polynomial.aeval a P.derivative * b +
        ∑ j ∈ Finset.range (P.natDegree - 1),
          Polynomial.aeval a (Polynomial.hasseDeriv (j + 2) P) * b ^ (j + 2) := by
  rw [aeval_add_eq_sum_hasseDeriv]
  have hlen : P.natDegree + 1 = (P.natDegree - 1) + 1 + 1 := by omega
  rw [hlen, Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [Polynomial.hasseDeriv_zero', Polynomial.hasseDeriv_one', pow_zero, mul_one, pow_one,
    Nat.add_assoc, Nat.reduceAdd]
  ring

private lemma coeff_aeval_add_X_pow_mul (Q : Polynomial (Polynomial ℚ))
    (a h : PowerSeries ℚ) {m i : ℕ} (hi : i < m) :
    PowerSeries.coeff i (Polynomial.aeval (a + PowerSeries.X ^ m * h) Q) =
      PowerSeries.coeff i (Polynomial.aeval a Q) := by
  rw [aeval_add_eq_sum_hasseDeriv, Finset.sum_range_succ']
  simp only [Polynomial.hasseDeriv_zero', pow_zero, mul_one, map_add, map_sum]
  have hzero :
      ∑ r ∈ Finset.range Q.natDegree,
        PowerSeries.coeff i
          (Polynomial.aeval a (Polynomial.hasseDeriv (r + 1) Q) *
            (PowerSeries.X ^ m * h) ^ (r + 1)) = 0 := by
    refine Finset.sum_eq_zero fun r _ => ?_
    have hmul :
        Polynomial.aeval a (Polynomial.hasseDeriv (r + 1) Q) *
            (PowerSeries.X ^ m * h) ^ (r + 1) =
          PowerSeries.X ^ m *
            (Polynomial.aeval a (Polynomial.hasseDeriv (r + 1) Q) *
              (h * (PowerSeries.X ^ m * h) ^ r)) := by
      rw [pow_succ']
      ring
    rw [hmul, PowerSeries.coeff_X_pow_mul', if_neg (not_le.mpr hi)]
  rw [hzero, zero_add]

private lemma coeff_mul_mem_of_lt {S : Subalgebra ℤ ℚ} {n : ℕ} {φ ψ : PowerSeries ℚ}
    (hφ : ∀ i < n, PowerSeries.coeff i φ ∈ S)
    (hψ : ∀ i < n, PowerSeries.coeff i ψ ∈ S) :
    ∀ i < n, PowerSeries.coeff i (φ * ψ) ∈ S := by
  intro i hi
  rw [PowerSeries.coeff_mul]
  refine sum_mem fun p hp => ?_
  have hsum : p.1 + p.2 = i := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  exact mul_mem (hφ p.1 (by omega)) (hψ p.2 (by omega))

private lemma coeff_pow_mem_of_lt {S : Subalgebra ℤ ℚ} {n : ℕ} {φ : PowerSeries ℚ}
    (hφ : ∀ i < n, PowerSeries.coeff i φ ∈ S) (r : ℕ) :
    ∀ i < n, PowerSeries.coeff i (φ ^ r) ∈ S := by
  induction r with
  | zero =>
    intro i _
    rw [pow_zero, PowerSeries.coeff_one]
    split_ifs
    · exact one_mem S
    · exact zero_mem S
  | succ r ih =>
    rw [pow_succ]
    exact coeff_mul_mem_of_lt ih hφ

private lemma coeff_mul_mem {S : Subalgebra ℤ ℚ} {φ ψ : PowerSeries ℚ}
    (hφ : ∀ i, PowerSeries.coeff i φ ∈ S) (hψ : ∀ i, PowerSeries.coeff i ψ ∈ S) :
    ∀ i, PowerSeries.coeff i (φ * ψ) ∈ S := fun i =>
  coeff_mul_mem_of_lt (n := i + 1) (fun j _ => hφ j) (fun j _ => hψ j) i (Nat.lt_succ_self i)

private lemma coeff_pow_mem {S : Subalgebra ℤ ℚ} {φ : PowerSeries ℚ}
    (hφ : ∀ i, PowerSeries.coeff i φ ∈ S) (r : ℕ) :
    ∀ i, PowerSeries.coeff i (φ ^ r) ∈ S := fun i =>
  coeff_pow_mem_of_lt (n := i + 1) (fun j _ => hφ j) r i (Nat.lt_succ_self i)

private lemma coeff_aeval_mem {S : Subalgebra ℤ ℚ} {Q : Polynomial (Polynomial ℚ)}
    (hQ : ∀ i j, (Q.coeff i).coeff j ∈ S) {φ : PowerSeries ℚ}
    (hφ : ∀ i, PowerSeries.coeff i φ ∈ S) :
    ∀ n, PowerSeries.coeff n (Polynomial.aeval φ Q) ∈ S := by
  intro n
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, map_sum]
  refine sum_mem fun i _ => ?_
  refine coeff_mul_mem ?_ (coeff_pow_mem hφ i) n
  intro j
  rw [PowerSeries.algebraMap_apply']
  simpa using hQ i j

private lemma hasseDeriv_coeff_mem {S : Subalgebra ℤ ℚ} {P : Polynomial (Polynomial ℚ)}
    (hP : ∀ i j, (P.coeff i).coeff j ∈ S) (r : ℕ) :
    ∀ i j, ((Polynomial.hasseDeriv r P).coeff i).coeff j ∈ S := by
  intro i j
  rw [Polynomial.hasseDeriv_coeff]
  have hcast : ((Nat.choose (i + r) r : ℕ) : Polynomial ℚ) =
      Polynomial.C ((Nat.choose (i + r) r : ℕ) : ℚ) := by
    simp
  rw [hcast, Polynomial.coeff_C_mul]
  refine mul_mem ?_ (hP (i + r) j)
  simpa using S.algebraMap_mem ((Nat.choose (i + r) r : ℕ) : ℤ)

theorem lam_litt.variants.eisenstein (f : PowerSeries ℚ) (hAlg : IsAlgebraic (Polynomial ℚ) f) :
    ∃ N : ℕ, IsCoeffIntegralAdjointInvNat f N := by
  classical
  have hS : ∃ d : ℕ, ∃ P : Polynomial (Polynomial ℚ),
      P ≠ 0 ∧ P.natDegree = d ∧ Polynomial.aeval f P = 0 := by
    obtain ⟨P, hPne, hPeval⟩ := hAlg
    exact ⟨P.natDegree, P, hPne, rfl, hPeval⟩
  let d : ℕ := Nat.find hS
  obtain ⟨P, hP_ne, hP_deg, hP_eval⟩ := Nat.find_spec hS
  have hP_min : ∀ Q : Polynomial (Polynomial ℚ),
      Q ≠ 0 → Polynomial.aeval f Q = 0 → d ≤ Q.natDegree := by
    intro Q hQne hQeval
    by_contra hlt
    rw [not_le] at hlt
    exact Nat.find_min hS hlt ⟨Q, hQne, rfl, hQeval⟩
  have hd : 1 ≤ d := by
    by_contra h0
    have hd0 : P.natDegree = 0 := by omega
    have hP_eq : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd0
    have hc0 : P.coeff 0 ≠ 0 := by
      intro hc
      apply hP_ne
      rw [hP_eq, hc, map_zero]
    have hev : Polynomial.aeval f P = algebraMap (Polynomial ℚ) (PowerSeries ℚ) (P.coeff 0) := by
      conv_lhs => rw [hP_eq]
      rw [Polynomial.aeval_C]
    rw [hP_eval] at hev
    have hcoe : ((P.coeff 0 : Polynomial ℚ) : PowerSeries ℚ) = 0 := by
      simpa [PowerSeries.algebraMap_apply'] using hev.symm
    exact hc0 (Polynomial.coe_eq_zero_iff.mp hcoe)
  have hP'_ne : P.derivative ≠ 0 := by
    intro h0
    have hcoeff : P.coeff d * (d : Polynomial ℚ) = 0 := by
      have h1 := congrArg (fun q : Polynomial (Polynomial ℚ) => q.coeff (d - 1)) h0
      rw [Polynomial.coeff_derivative, Polynomial.coeff_zero] at h1
      have hd1 : d - 1 + 1 = d := by omega
      have hd2 : ((d - 1 : ℕ) : Polynomial ℚ) + 1 = (d : Polynomial ℚ) := by
        exact_mod_cast hd1
      rwa [hd1, hd2] at h1
    have hlead : P.coeff d ≠ 0 := by
      have hP_deg' : P.natDegree = d := hP_deg
      rw [← hP_deg']
      exact Polynomial.leadingCoeff_ne_zero.mpr hP_ne
    have hcast_ne : ((d : ℕ) : Polynomial ℚ) ≠ 0 := by
      intro hcast0
      have hq0 : (d : ℚ) = 0 := by
        have h1 := congrArg (fun q : Polynomial ℚ => q.coeff 0) hcast0
        simpa using h1
      have hd0 : d = 0 := Nat.cast_eq_zero.mp hq0
      omega
    exact mul_ne_zero hlead hcast_ne hcoeff
  have hg_ne : Polynomial.aeval f P.derivative ≠ 0 := by
    intro hg0
    have hdeg_lt : P.derivative.natDegree < d := by
      have hP_deg' : P.natDegree = d := hP_deg
      rw [← hP_deg']
      exact Polynomial.natDegree_derivative_lt (by omega)
    exact absurd (hP_min P.derivative hP'_ne hg0) (not_le.mpr hdeg_lt)
  set g : PowerSeries ℚ := Polynomial.aeval f P.derivative
  set k : ℕ := g.order.toNat
  set c : ℚ := PowerSeries.coeff k g
  have hc_ne : c ≠ 0 := PowerSeries.coeff_order hg_ne
  have hg_lt : ∀ i < k, PowerSeries.coeff i g = 0 := fun i hi =>
    PowerSeries.coeff_of_lt_order_toNat i hi
  set m : ℕ := 2 * k + 1
  let N_P : ℕ := ∏ i ∈ P.support, ∏ j ∈ (P.coeff i).support, ((P.coeff i).coeff j).den
  let N_f : ℕ := ∏ i ∈ Finset.range m, (PowerSeries.coeff i f).den
  let N_c : ℕ := (c⁻¹).den
  let N : ℕ := N_P * N_f * N_c
  have hN_P_ne : N_P ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ =>
      Finset.prod_ne_zero_iff.mpr fun j _ => ((P.coeff i).coeff j).den_nz
  have hN_f_ne : N_f ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => (PowerSeries.coeff i f).den_nz
  have hN_ne : N ≠ 0 := mul_ne_zero (mul_ne_zero hN_P_ne hN_f_ne) (c⁻¹).den_nz
  have hP_mem : ∀ i j, (P.coeff i).coeff j ∈ ℤAdjoinInvNat N := by
    intro i j
    by_cases hij : (P.coeff i).coeff j = 0
    · rw [hij]; exact zero_mem _
    · have hj_supp : j ∈ (P.coeff i).support := Polynomial.mem_support_iff.mpr hij
      have hi_supp : i ∈ P.support := by
        rw [Polynomial.mem_support_iff]
        intro hi0
        rw [hi0, Polynomial.coeff_zero] at hij
        exact hij rfl
      refine mem_adjoinInvNat_of_dvd hN_ne ?_
      have h1 : ((P.coeff i).coeff j).den ∣ ∏ j' ∈ (P.coeff i).support, ((P.coeff i).coeff j').den :=
        Finset.dvd_prod_of_mem _ hj_supp
      have h2 : (∏ j' ∈ (P.coeff i).support, ((P.coeff i).coeff j').den) ∣ N_P :=
        Finset.dvd_prod_of_mem _ hi_supp
      exact (h1.trans h2).trans ((dvd_mul_right N_P N_f).trans (dvd_mul_right _ N_c))
  have hf_lt_mem : ∀ i < m, PowerSeries.coeff i f ∈ ℤAdjoinInvNat N := by
    intro i hi
    refine mem_adjoinInvNat_of_dvd hN_ne ?_
    have h1 : (PowerSeries.coeff i f).den ∣ N_f :=
      Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hi)
    exact h1.trans ((dvd_mul_left N_f N_P).trans (dvd_mul_right _ N_c))
  have hc_inv_mem : c⁻¹ ∈ ℤAdjoinInvNat N :=
    mem_adjoinInvNat_of_dvd hN_ne (dvd_mul_left N_c (N_P * N_f))
  let f_m : PowerSeries ℚ := (f.trunc m : PowerSeries ℚ)
  let h : PowerSeries ℚ := PowerSeries.mk fun i => PowerSeries.coeff (i + m) f
  have hf_split : f = f_m + PowerSeries.X ^ m * h := by
    rw [add_comm]
    exact PowerSeries.eq_X_pow_mul_shift_add_trunc m f
  have hf_m_mem : ∀ i, PowerSeries.coeff i f_m ∈ ℤAdjoinInvNat N := by
    intro i
    dsimp only [f_m]
    rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
    split_ifs with hi
    · exact hf_lt_mem i hi
    · exact zero_mem _
  let g_m : PowerSeries ℚ := Polynomial.aeval f_m P.derivative
  have hg_m_eq : ∀ i < m, PowerSeries.coeff i g_m = PowerSeries.coeff i g := by
    intro i hi
    dsimp only [g_m, g]
    rw [hf_split, coeff_aeval_add_X_pow_mul P.derivative f_m h hi]
  have hg_m_lt : ∀ i < k, PowerSeries.coeff i g_m = 0 := fun i hi => by
    rw [hg_m_eq i (by omega)]
    exact hg_lt i hi
  have hg_m_k : PowerSeries.coeff k g_m = c := by
    rw [hg_m_eq k (by omega)]
  have hg_m_mem : ∀ i, PowerSeries.coeff i g_m ∈ ℤAdjoinInvNat N := by
    dsimp only [g_m]
    rw [← Polynomial.hasseDeriv_one' P]
    exact coeff_aeval_mem (hasseDeriv_coeff_mem hP_mem 1) hf_m_mem
  have hh_mem : ∀ n, PowerSeries.coeff n h ∈ ℤAdjoinInvNat N := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have heq :
          (0 : PowerSeries ℚ) =
            Polynomial.aeval f_m P + g_m * (PowerSeries.X ^ m * h) +
              ∑ j ∈ Finset.range (P.natDegree - 1),
                Polynomial.aeval f_m (Polynomial.hasseDeriv (j + 2) P) *
                  (PowerSeries.X ^ m * h) ^ (j + 2) := by
        rw [← hP_eval, hf_split]
        exact aeval_add_eq_split P (by omega) f_m (PowerSeries.X ^ m * h)
      have hcoeff0 := congrArg (PowerSeries.coeff (n + m + k)) heq
      simp only [map_zero, map_add, map_sum] at hcoeff0
      have hA : PowerSeries.coeff (n + m + k) (Polynomial.aeval f_m P) ∈ ℤAdjoinInvNat N :=
        coeff_aeval_mem hP_mem hf_m_mem (n + m + k)
      have hB_shift :
          PowerSeries.coeff (n + m + k) (g_m * (PowerSeries.X ^ m * h)) =
            PowerSeries.coeff (n + k) (g_m * h) := by
        have hidx : n + m + k = (n + k) + m := by omega
        have hmul : g_m * (PowerSeries.X ^ m * h) = PowerSeries.X ^ m * (g_m * h) := by ring
        rw [hidx, hmul, PowerSeries.coeff_X_pow_mul]
      have hkn_mem : (k, n) ∈ Finset.HasAntidiagonal.antidiagonal (n + k) :=
        Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega)
      have hB_split :
          PowerSeries.coeff (n + k) (g_m * h) =
            c * PowerSeries.coeff n h +
              ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal (n + k)).erase (k, n),
                PowerSeries.coeff p.1 g_m * PowerSeries.coeff p.2 h := by
        rw [PowerSeries.coeff_mul, ← Finset.add_sum_erase _ _ hkn_mem, hg_m_k]
      have hB_rest :
          (∑ p ∈ (Finset.HasAntidiagonal.antidiagonal (n + k)).erase (k, n),
              PowerSeries.coeff p.1 g_m * PowerSeries.coeff p.2 h) ∈ ℤAdjoinInvNat N := by
        refine sum_mem fun p hp => ?_
        have hp_ne : p ≠ (k, n) := Finset.ne_of_mem_erase hp
        have hp_sum : p.1 + p.2 = n + k :=
          Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_of_mem_erase hp)
        by_cases hp1 : p.1 < k
        · rw [hg_m_lt p.1 hp1, zero_mul]
          exact zero_mem _
        · have hp1_ne : p.1 ≠ k := by
            intro hpk
            apply hp_ne
            exact Prod.ext hpk (by omega)
          exact mul_mem (hg_m_mem p.1) (ih p.2 (by omega))
      have hC :
          (∑ j ∈ Finset.range (P.natDegree - 1),
              PowerSeries.coeff (n + m + k)
                (Polynomial.aeval f_m (Polynomial.hasseDeriv (j + 2) P) *
                  (PowerSeries.X ^ m * h) ^ (j + 2))) ∈ ℤAdjoinInvNat N := by
        refine sum_mem fun j _ => ?_
        set r : ℕ := j + 2
        have hmul :
            Polynomial.aeval f_m (Polynomial.hasseDeriv r P) * (PowerSeries.X ^ m * h) ^ r =
              PowerSeries.X ^ (r * m) *
                (Polynomial.aeval f_m (Polynomial.hasseDeriv r P) * h ^ r) := by
          rw [mul_pow, ← pow_mul, mul_comm m r]
          ring
        rw [hmul, PowerSeries.coeff_X_pow_mul']
        split_ifs with hle
        · have hrm : m + k + 1 ≤ r * m := by
            have hr2 : 2 ≤ r := by omega
            have h2m : 2 * m ≤ r * m := Nat.mul_le_mul_right m hr2
            omega
          have hd_lt : n + m + k - r * m < n := by omega
          have hQr : ∀ i < n,
              PowerSeries.coeff i (Polynomial.aeval f_m (Polynomial.hasseDeriv r P)) ∈
                ℤAdjoinInvNat N := fun i _ =>
            coeff_aeval_mem (hasseDeriv_coeff_mem hP_mem r) hf_m_mem i
          exact coeff_mul_mem_of_lt hQr (coeff_pow_mem_of_lt ih r) _ hd_lt
        · exact zero_mem _
      rw [hB_shift, hB_split] at hcoeff0
      have hsolve :
          PowerSeries.coeff n h =
            c⁻¹ * -(PowerSeries.coeff (n + m + k) (Polynomial.aeval f_m P) +
              (∑ p ∈ (Finset.HasAntidiagonal.antidiagonal (n + k)).erase (k, n),
                PowerSeries.coeff p.1 g_m * PowerSeries.coeff p.2 h) +
              ∑ j ∈ Finset.range (P.natDegree - 1),
                PowerSeries.coeff (n + m + k)
                  (Polynomial.aeval f_m (Polynomial.hasseDeriv (j + 2) P) *
                    (PowerSeries.X ^ m * h) ^ (j + 2))) := by
        have hlin :
            c * PowerSeries.coeff n h =
              -(PowerSeries.coeff (n + m + k) (Polynomial.aeval f_m P) +
                (∑ p ∈ (Finset.HasAntidiagonal.antidiagonal (n + k)).erase (k, n),
                  PowerSeries.coeff p.1 g_m * PowerSeries.coeff p.2 h) +
                ∑ j ∈ Finset.range (P.natDegree - 1),
                  PowerSeries.coeff (n + m + k)
                    (Polynomial.aeval f_m (Polynomial.hasseDeriv (j + 2) P) *
                      (PowerSeries.X ^ m * h) ^ (j + 2))) := by
          linarith
        rw [← hlin, inv_mul_cancel_left₀ hc_ne]
      rw [hsolve]
      exact mul_mem hc_inv_mem (neg_mem (add_mem (add_mem hA hB_rest) hC))
  refine ⟨N, fun n => ?_⟩
  by_cases hn : n < m
  · exact hf_lt_mem n hn
  · have hEq : PowerSeries.coeff n f = PowerSeries.coeff (n - m) h := by
      dsimp only [h]
      rw [PowerSeries.coeff_mk, Nat.sub_add_cancel (not_lt.mp hn)]
    rw [hEq]
    exact hh_mem (n - m)

end OpenProofs.LamLitt
