import FormalConjectures.OEIS.«60841»

/-!
# `OeisA60841.conjecture2`

Upstream: `OeisA60841.conjecture2` (category research solved), `FormalConjectures/OEIS/60841.lean` line 90.
Proof idea: Disprove at `n = 1807`. Using `1 / lcm(i, j) = gcd(i, j) / (i * j)` and
`gcd(i, j) = ∑_{d ∣ i, d ∣ j} φ(d)`, the matrix `lcmMatrix n` factors as `S * L * D * Lᵀ * S` where
`S = diag(1 / (i + 1))`, `D = diag(φ(i + 1))`, and `L_{i, d} = [d + 1 ∣ i + 1]` is unit lower
triangular (`det L = 1`). Hence `((lcmMatrix n).det)⁻¹ = (∏_{k=1}^n k ^ 2) / (∏_{k=1}^n φ(k))`.
At `n = 1807`, Legendre's formula gives `v_3(∏_{k=1}^{1807} k ^ 2) = 2 * 899 = 1798`, whereas
summing `v_3(k) - 1` (total `899 - 602 = 297`) plus `v_3(p - 1) * (1807 / p)` over the 138 primes
`p ≤ 1807` with `p ≡ 1 [MOD 3]` (total `1502`, split into 7 small chunks checked against the 13
primes `≤ 42`) yields `v_3(∏_{k=1}^{1807} φ(k)) ≥ 1799 > 1798`. Therefore `3` divides the reduced
denominator of `((lcmMatrix 1807).det)⁻¹`, so it cannot be a power of `2`.
-/

open Matrix
open OeisA60841

namespace OpenProofs.OeisA60841

private lemma o60841_det_lcmMatrix (n : ℕ) :
    (lcmMatrix n).det =
      ((∏ k ∈ Finset.Icc 1 n, Nat.totient k : ℕ) : ℚ) /
        ((∏ k ∈ Finset.Icc 1 n, k ^ 2 : ℕ) : ℚ) := by
  let S : Matrix (Fin n) (Fin n) ℚ := Matrix.diagonal fun i => ((i.1 + 1 : ℕ) : ℚ)⁻¹
  let L : Matrix (Fin n) (Fin n) ℚ := Matrix.of fun i d => if d.1 + 1 ∣ i.1 + 1 then 1 else 0
  let D : Matrix (Fin n) (Fin n) ℚ := Matrix.diagonal fun d => (Nat.totient (d.1 + 1) : ℚ)
  have hfac : lcmMatrix n = S * L * D * Lᵀ * S := by
    ext i j
    have hSL : ∀ a b : Fin n, (S * L) a b = ((a.1 + 1 : ℕ) : ℚ)⁻¹ * L a b := fun a b => by
      dsimp only [S]
      rw [Matrix.diagonal_mul]
    have hSLD : ∀ a b : Fin n, (S * L * D) a b =
        ((a.1 + 1 : ℕ) : ℚ)⁻¹ * L a b * (Nat.totient (b.1 + 1) : ℚ) := fun a b => by
      dsimp only [D]
      rw [Matrix.mul_diagonal, hSL]
    have hLTS : ∀ a b : Fin n, (Lᵀ * S) a b = L b a * ((b.1 + 1 : ℕ) : ℚ)⁻¹ := fun a b => by
      dsimp only [S]
      rw [Matrix.mul_diagonal, Matrix.transpose_apply]
    have hassoc : S * L * D * Lᵀ * S = (S * L * D) * (Lᵀ * S) := by
      simp only [Matrix.mul_assoc]
    have hentry : (S * L * D * Lᵀ * S) i j =
        ((i.1 + 1 : ℕ) : ℚ)⁻¹ *
          (∑ d : Fin n, (if d.1 + 1 ∣ i.1 + 1 then (1 : ℚ) else 0) *
            (Nat.totient (d.1 + 1) : ℚ) *
            (if d.1 + 1 ∣ j.1 + 1 then (1 : ℚ) else 0)) *
          ((j.1 + 1 : ℕ) : ℚ)⁻¹ := by
      rw [hassoc, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [hSLD, hLTS]
      dsimp only [L, Matrix.of_apply]
      ring
    rw [hentry]
    have hsum_gcd : (∑ d : Fin n, (if d.1 + 1 ∣ i.1 + 1 then (1 : ℚ) else 0) *
          (Nat.totient (d.1 + 1) : ℚ) *
          (if d.1 + 1 ∣ j.1 + 1 then (1 : ℚ) else 0)) =
        (Nat.gcd (i.1 + 1) (j.1 + 1) : ℚ) := by
      have htot : (Nat.gcd (i.1 + 1) (j.1 + 1) : ℚ) =
          ∑ d ∈ (Nat.gcd (i.1 + 1) (j.1 + 1)).divisors, (Nat.totient d : ℚ) := by
        exact_mod_cast (Nat.sum_totient (Nat.gcd (i.1 + 1) (j.1 + 1))).symm
      rw [htot]
      have hfilter : ∑ d : Fin n, (if d.1 + 1 ∣ i.1 + 1 then (1 : ℚ) else 0) *
            (Nat.totient (d.1 + 1) : ℚ) *
            (if d.1 + 1 ∣ j.1 + 1 then (1 : ℚ) else 0) =
          ∑ d ∈ Finset.univ.filter (fun d : Fin n => d.1 + 1 ∣ Nat.gcd (i.1 + 1) (j.1 + 1)),
            (Nat.totient (d.1 + 1) : ℚ) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun d _ => ?_
        by_cases h1 : d.1 + 1 ∣ i.1 + 1 <;> by_cases h2 : d.1 + 1 ∣ j.1 + 1 <;>
          simp [h1, h2, Nat.dvd_gcd_iff]
      rw [hfilter]
      refine Finset.sum_bij (fun d _ => d.1 + 1) ?_ ?_ ?_ ?_
      · intro d hd
        rw [Finset.mem_filter] at hd
        exact Nat.mem_divisors.mpr ⟨hd.2, (Nat.gcd_pos_of_pos_left _ (Nat.succ_pos _)).ne'⟩
      · intro d₁ _ d₂ _ h
        exact Fin.ext (by omega)
      · intro m hm
        have hm_dvd := (Nat.mem_divisors.mp hm).1
        have hm_pos : 0 < m := Nat.pos_of_dvd_of_pos hm_dvd (Nat.gcd_pos_of_pos_left _ (Nat.succ_pos _))
        have hm_le : m ≤ i.1 + 1 :=
          le_trans (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (Nat.succ_pos _)) hm_dvd)
            (Nat.gcd_le_left _ (Nat.succ_pos _))
        refine ⟨⟨m - 1, by omega⟩, ?_, by simp only; omega⟩
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by simpa [show m - 1 + 1 = m by omega] using hm_dvd⟩
      · intro _ _; rfl
    rw [hsum_gcd]
    change 1 / (Nat.lcm (i.1 + 1) (j.1 + 1) : ℚ) = _
    have hgl : (Nat.gcd (i.1 + 1) (j.1 + 1) : ℚ) * (Nat.lcm (i.1 + 1) (j.1 + 1) : ℚ) =
        ((i.1 + 1 : ℕ) : ℚ) * ((j.1 + 1 : ℕ) : ℚ) := by
      exact_mod_cast Nat.gcd_mul_lcm (i.1 + 1) (j.1 + 1)
    have hlcm_ne : (Nat.lcm (i.1 + 1) (j.1 + 1) : ℚ) ≠ 0 := by
      exact_mod_cast (Nat.lcm_pos (Nat.succ_pos i.1) (Nat.succ_pos j.1)).ne'
    have hi_ne : ((i.1 + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have hj_ne : ((j.1 + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    field_simp
    linarith
  have hL_tri : L.IsLowerTriangular := by
    intro i j hij
    change (if j.1 + 1 ∣ i.1 + 1 then (1 : ℚ) else 0) = 0
    have hndvd : ¬ j.1 + 1 ∣ i.1 + 1 := by
      intro hdvd
      have hle := Nat.le_of_dvd (Nat.succ_pos i.1) hdvd
      have hij' : i.1 < j.1 := hij
      omega
    rw [if_neg hndvd]
  have hL_det : L.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular L hL_tri]
    refine Finset.prod_eq_one fun i _ => ?_
    change (if i.1 + 1 ∣ i.1 + 1 then (1 : ℚ) else 0) = 1
    rw [if_pos dvd_rfl]
  have hS_det : S.det = ∏ i : Fin n, ((i.1 + 1 : ℕ) : ℚ)⁻¹ := Matrix.det_diagonal
  have hD_det : D.det = ∏ i : Fin n, (Nat.totient (i.1 + 1) : ℚ) := Matrix.det_diagonal
  have hfin_Icc : ∀ f : ℕ → ℚ, (∏ i : Fin n, f (i.1 + 1)) = ∏ k ∈ Finset.Icc 1 n, f k := by
    intro f
    refine Finset.prod_bij (fun i _ => i.1 + 1) ?_ ?_ ?_ ?_
    · intro i _; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro i₁ _ i₂ _ h; exact Fin.ext (by omega)
    · intro k hk
      rw [Finset.mem_Icc] at hk
      exact ⟨⟨k - 1, by omega⟩, Finset.mem_univ _, by simp only; omega⟩
    · intro _ _; rfl
  rw [hfac, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose, hL_det, hS_det, hD_det,
    hfin_Icc (fun k => (k : ℚ)⁻¹), hfin_Icc (fun k => (Nat.totient k : ℚ))]
  have hprod_tot : ((∏ k ∈ Finset.Icc 1 n, Nat.totient k : ℕ) : ℚ) =
      ∏ k ∈ Finset.Icc 1 n, (Nat.totient k : ℚ) := by push_cast; rfl
  have hprod_sq : ((∏ k ∈ Finset.Icc 1 n, k ^ 2 : ℕ) : ℚ) =
      (∏ k ∈ Finset.Icc 1 n, (k : ℚ)) * (∏ k ∈ Finset.Icc 1 n, (k : ℚ)) := by
    rw [← Finset.prod_mul_distrib]
    push_cast
    refine Finset.prod_congr rfl fun k _ => by ring
  rw [hprod_tot, hprod_sq, Finset.prod_inv_distrib]
  ring

private def o60841_v3Aux : ℕ → ℕ → ℕ :=
  Nat.rec (fun _ => 0) (fun _ f x => if x % 3 = 0 ∧ 0 < x then 1 + f (x / 3) else 0)

private def o60841_v3 (x : ℕ) : ℕ := o60841_v3Aux 8 x

private lemma o60841_v3Aux_le (t x : ℕ) (hx : 0 < x) :
    3 ^ o60841_v3Aux t x ∣ x := by
  induction t generalizing x with
  | zero => simp [o60841_v3Aux]
  | succ t ih =>
    change 3 ^ (if x % 3 = 0 ∧ 0 < x then 1 + o60841_v3Aux t (x / 3) else 0) ∣ x
    by_cases h : x % 3 = 0 ∧ 0 < x
    · rw [if_pos h, pow_add, pow_one]
      have hx3 : 0 < x / 3 := by omega
      have hdiv : x = 3 * (x / 3) := by omega
      have hrec := ih (x / 3) hx3
      conv_rhs => rw [hdiv]
      exact Nat.mul_dvd_mul_left 3 hrec
    · rw [if_neg h, pow_zero]
      exact one_dvd x

private def o60841_smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41]

private lemma o60841_smallPrimes_cover :
    ∀ q ≤ 42, q.Prime → q ∈ o60841_smallPrimes := by decide

private lemma o60841_prime_of_small (p : ℕ) (hp2 : 2 ≤ p) (hple : p ≤ 1848)
    (h : o60841_smallPrimes.all (fun q => decide (q = p ∨ p % q ≠ 0)) = true) : p.Prime := by
  by_contra hnp
  have hmp : p.minFac.Prime := Nat.minFac_prime (by omega)
  have hle : p.minFac ≤ 42 := by
    have hsq : p.minFac ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnp
    nlinarith
  have hmem : p.minFac ∈ o60841_smallPrimes := o60841_smallPrimes_cover p.minFac hle hmp
  have hchk := of_decide_eq_true (List.all_eq_true.mp h p.minFac hmem)
  rcases hchk with heq | hmod
  · exact hnp (heq ▸ hmp)
  · exact hmod (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd p))

private def o60841_chkPrime (lo hi p : ℕ) : Bool :=
  decide (lo ≤ p ∧ p ≤ hi) &&
    o60841_smallPrimes.all (fun q => decide (q = p ∨ p % q ≠ 0))

private def o60841_p1 : List ℕ :=
  [7, 13, 19, 31, 37, 43, 61, 67, 73, 79, 97, 103, 109, 127, 139, 151, 157, 163, 181, 193]
private def o60841_p2 : List ℕ :=
  [199, 211, 223, 229, 241, 271, 277, 283, 307, 313, 331, 337, 349, 367, 373, 379, 397, 409, 421, 433]
private def o60841_p3 : List ℕ :=
  [439, 457, 463, 487, 499, 523, 541, 547, 571, 577, 601, 607, 613, 619, 631, 643, 661, 673, 691, 709]
private def o60841_p4 : List ℕ :=
  [727, 733, 739, 751, 757, 769, 787, 811, 823, 829, 853, 859, 877, 883, 907, 919, 937, 967, 991, 997]
private def o60841_p5 : List ℕ :=
  [1009, 1021, 1033, 1039, 1051, 1063, 1069, 1087, 1093, 1117, 1123, 1129, 1153, 1171, 1201, 1213, 1231, 1237, 1249, 1279]
private def o60841_p6 : List ℕ :=
  [1291, 1297, 1303, 1321, 1327, 1381, 1399, 1423, 1429, 1447, 1453, 1459, 1471, 1483, 1489, 1531, 1543, 1549, 1567, 1579]
private def o60841_p7 : List ℕ :=
  [1597, 1609, 1621, 1627, 1657, 1663, 1669, 1693, 1699, 1723, 1741, 1747, 1753, 1759, 1777, 1783, 1789, 1801]

private lemma o60841_chk_p1 : o60841_p1.Pairwise (· < ·) ∧ o60841_p1.all (o60841_chkPrime 7 193) = true := by decide
private lemma o60841_chk_p2 : o60841_p2.Pairwise (· < ·) ∧ o60841_p2.all (o60841_chkPrime 199 433) = true := by decide
private lemma o60841_chk_p3 : o60841_p3.Pairwise (· < ·) ∧ o60841_p3.all (o60841_chkPrime 439 709) = true := by decide
private lemma o60841_chk_p4 : o60841_p4.Pairwise (· < ·) ∧ o60841_p4.all (o60841_chkPrime 727 997) = true := by decide
private lemma o60841_chk_p5 : o60841_p5.Pairwise (· < ·) ∧ o60841_p5.all (o60841_chkPrime 1009 1279) = true := by decide
private lemma o60841_chk_p6 : o60841_p6.Pairwise (· < ·) ∧ o60841_p6.all (o60841_chkPrime 1291 1579) = true := by decide
private lemma o60841_chk_p7 : o60841_p7.Pairwise (· < ·) ∧ o60841_p7.all (o60841_chkPrime 1597 1801) = true := by decide

private lemma o60841_sum_p1 : (o60841_p1.map (fun p => o60841_v3 (p - 1) * (1807 / p))).sum = 1125 := by decide
private lemma o60841_sum_p2 : (o60841_p2.map (fun p => o60841_v3 (p - 1) * (1807 / p))).sum = 156 := by decide
private lemma o60841_sum_p3 : (o60841_p3.map (fun p => o60841_v3 (p - 1) * (1807 / p))).sum = 80 := by decide
private lemma o60841_sum_p4 : (o60841_p4.map (fun p => o60841_v3 (p - 1) * (1807 / p))).sum = 54 := by decide
private lemma o60841_sum_p5 : (o60841_p5.map (fun p => o60841_v3 (p - 1) * (1807 / p))).sum = 26 := by decide
private lemma o60841_sum_p6 : (o60841_p6.map (fun p => o60841_v3 (p - 1) * (1807 / p))).sum = 33 := by decide
private lemma o60841_sum_p7 : (o60841_p7.map (fun p => o60841_v3 (p - 1) * (1807 / p))).sum = 28 := by decide

private lemma o60841_exists_prime_finset :
    ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ p ≠ 3) ∧
      ∑ p ∈ P, o60841_v3 (p - 1) * (1807 / p) = 1502 := by
  have hmk : ∀ (L : List ℕ) (lo hi s : ℕ), 7 ≤ lo → hi ≤ 1848 →
      L.Pairwise (· < ·) →
      L.all (o60841_chkPrime lo hi) = true →
      (L.map (fun p => o60841_v3 (p - 1) * (1807 / p))).sum = s →
      (∀ p ∈ L.toFinset, p.Prime ∧ lo ≤ p ∧ p ≤ hi) ∧
        ∑ p ∈ L.toFinset, o60841_v3 (p - 1) * (1807 / p) = s := by
    intro L lo hi s hlo hhi hpw hall hsum
    have hnodup : L.Nodup := hpw.imp (fun h => ne_of_lt h)
    refine ⟨fun p hp => ?_, ?_⟩
    · have hchk := List.all_eq_true.mp hall p (List.mem_toFinset.mp hp)
      rw [o60841_chkPrime, Bool.and_eq_true] at hchk
      have hbounds := of_decide_eq_true hchk.1
      exact ⟨o60841_prime_of_small p (by omega) (by omega) hchk.2, hbounds.1, hbounds.2⟩
    · rw [List.sum_toFinset _ hnodup]
      exact hsum
  have ⟨h1, s1⟩ := hmk _ 7 193 1125 (by norm_num) (by norm_num) o60841_chk_p1.1 o60841_chk_p1.2 o60841_sum_p1
  have ⟨h2, s2⟩ := hmk _ 199 433 156 (by norm_num) (by norm_num) o60841_chk_p2.1 o60841_chk_p2.2 o60841_sum_p2
  have ⟨h3, s3⟩ := hmk _ 439 709 80 (by norm_num) (by norm_num) o60841_chk_p3.1 o60841_chk_p3.2 o60841_sum_p3
  have ⟨h4, s4⟩ := hmk _ 727 997 54 (by norm_num) (by norm_num) o60841_chk_p4.1 o60841_chk_p4.2 o60841_sum_p4
  have ⟨h5, s5⟩ := hmk _ 1009 1279 26 (by norm_num) (by norm_num) o60841_chk_p5.1 o60841_chk_p5.2 o60841_sum_p5
  have ⟨h6, s6⟩ := hmk _ 1291 1579 33 (by norm_num) (by norm_num) o60841_chk_p6.1 o60841_chk_p6.2 o60841_sum_p6
  have ⟨h7, s7⟩ := hmk _ 1597 1801 28 (by norm_num) (by norm_num) o60841_chk_p7.1 o60841_chk_p7.2 o60841_sum_p7
  have hmerge : ∀ (A B : Finset ℕ) (loA hiA loB hiB sA sB : ℕ),
      loA ≤ hiA → hiA < loB → loB ≤ hiB →
      (∀ p ∈ A, p.Prime ∧ loA ≤ p ∧ p ≤ hiA) →
      (∀ p ∈ B, p.Prime ∧ loB ≤ p ∧ p ≤ hiB) →
      ∑ p ∈ A, o60841_v3 (p - 1) * (1807 / p) = sA →
      ∑ p ∈ B, o60841_v3 (p - 1) * (1807 / p) = sB →
      (∀ p ∈ A ∪ B, p.Prime ∧ loA ≤ p ∧ p ≤ hiB) ∧
        ∑ p ∈ A ∪ B, o60841_v3 (p - 1) * (1807 / p) = sA + sB := by
    intro A B loA hiA loB hiB sA sB hleA hlt hleB hA hB hsA hsB
    have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun p hpA hpB => by
      have := (hA p hpA).2.2; have := (hB p hpB).2.1; omega
    refine ⟨fun p hp => ?_, ?_⟩
    · rcases Finset.mem_union.mp hp with hpA | hpB
      · have := hA p hpA; exact ⟨this.1, this.2.1, by omega⟩
      · have := hB p hpB; exact ⟨this.1, by omega, this.2.2⟩
    · rw [Finset.sum_union hdisj, hsA, hsB]
  have ⟨h12, s12⟩ := hmerge _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) h1 h2 s1 s2
  have ⟨h123, s123⟩ := hmerge _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) h12 h3 s12 s3
  have ⟨h1234, s1234⟩ := hmerge _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) h123 h4 s123 s4
  have ⟨h12345, s12345⟩ := hmerge _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) h1234 h5 s1234 s5
  have ⟨h123456, s123456⟩ := hmerge _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) h12345 h6 s12345 s6
  have ⟨hAll, sAll⟩ := hmerge _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) h123456 h7 s123456 s7
  refine ⟨_, fun p hp => ?_, by omega⟩
  have := hAll p hp
  exact ⟨this.1, by omega⟩

private lemma o60841_totient_v3_bound (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 3)
    (k : ℕ) (hk : 0 < k) :
    (k.factorization 3 - 1) +
      ∑ p ∈ P.filter (· ∣ k), o60841_v3 (p - 1) ≤
      (Nat.totient k).factorization 3 := by
  have htot_eq : Nat.totient k = ∏ q ∈ k.primeFactors, Nat.totient (q ^ k.factorization q) := by
    have hk_eq := Nat.prod_factorization_pow_eq_self hk.ne'
    conv_lhs => rw [← hk_eq]
    rw [Finsupp.prod]
    have hsupp : k.factorization.support = k.primeFactors := rfl
    rw [hsupp]
    have hcop : ∀ q₁ ∈ k.primeFactors, ∀ q₂ ∈ k.primeFactors, q₁ ≠ q₂ →
        Nat.Coprime (q₁ ^ k.factorization q₁) (q₂ ^ k.factorization q₂) := by
      intro q₁ hq₁ q₂ hq₂ hne
      have hp1 := Nat.prime_of_mem_primeFactors hq₁
      have hp2 := Nat.prime_of_mem_primeFactors hq₂
      exact ((Nat.coprime_primes hp1 hp2).mpr hne).pow _ _
    have hgen : ∀ (s : Finset ℕ),
        (∀ q₁ ∈ s, ∀ q₂ ∈ s, q₁ ≠ q₂ →
          Nat.Coprime (q₁ ^ k.factorization q₁) (q₂ ^ k.factorization q₂)) →
        Nat.totient (∏ q ∈ s, q ^ k.factorization q) =
          ∏ q ∈ s, Nat.totient (q ^ k.factorization q) := by
      intro s
      induction s using Finset.cons_induction with
      | empty => intro _; simp
      | cons a s has ih =>
        intro hcs
        rw [Finset.prod_cons, Finset.prod_cons]
        have hcop_as : Nat.Coprime (a ^ k.factorization a) (∏ q ∈ s, q ^ k.factorization q) :=
          Nat.Coprime.prod_right fun q hq =>
            hcs a (Finset.mem_cons_self _ _) q (Finset.mem_cons_of_mem hq) (fun heq => has (heq ▸ hq))
        rw [Nat.totient_mul hcop_as, ih (fun q₁ h₁ q₂ h₂ =>
          hcs q₁ (Finset.mem_cons_of_mem h₁) q₂ (Finset.mem_cons_of_mem h₂))]
    exact hgen k.primeFactors hcop
  have htot_pos : ∀ q ∈ k.primeFactors, Nat.totient (q ^ k.factorization q) ≠ 0 := by
    intro q hq
    have hq_pos : 0 < q ^ k.factorization q := pow_pos (Nat.prime_of_mem_primeFactors hq).pos _
    exact (Nat.totient_pos.mpr hq_pos).ne'
  rw [htot_eq, Nat.factorization_prod htot_pos, Finsupp.finsetSum_apply]
  let S := P.filter (· ∣ k)
  have hS_sub : S ⊆ k.primeFactors := by
    intro p hp
    rw [Finset.mem_filter] at hp
    exact Nat.mem_primeFactors.mpr ⟨(hP p hp.1).1, hp.2, hk.ne'⟩
  have h3_not_S : 3 ∉ S := by
    intro h3
    rw [Finset.mem_filter] at h3
    exact (hP 3 h3.1).2 rfl
  have hterm_S : ∀ p ∈ S, o60841_v3 (p - 1) ≤ (Nat.totient (p ^ k.factorization p)).factorization 3 := by
    intro p hp
    have hpmem : p ∈ k.primeFactors := hS_sub hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpmem
    have he_pos : 0 < k.factorization p := Nat.Prime.factorization_pos_of_dvd hpp hk.ne'
      (Nat.dvd_of_mem_primeFactors hpmem)
    rw [Nat.totient_prime_pow hpp he_pos]
    have hdvd1 : 3 ^ o60841_v3 (p - 1) ∣ p - 1 := o60841_v3Aux_le 8 (p - 1) (by have := hpp.two_le; omega)
    have hdvd2 : 3 ^ o60841_v3 (p - 1) ∣ p ^ (k.factorization p - 1) * (p - 1) :=
      dvd_mul_of_dvd_right hdvd1 _
    have hpos_rhs : p ^ (k.factorization p - 1) * (p - 1) ≠ 0 := by
      have := hpp.two_le
      exact Nat.mul_ne_zero (pow_ne_zero _ hpp.ne_zero) (by omega)
    exact ((by norm_num : Nat.Prime 3).pow_dvd_iff_le_factorization hpos_rhs).mp hdvd2
  by_cases h3mem : 3 ∈ k.primeFactors
  · have h3_val : k.factorization 3 - 1 ≤ (Nat.totient (3 ^ k.factorization 3)).factorization 3 := by
      have hp3 : Nat.Prime 3 := by norm_num
      have he_pos : 0 < k.factorization 3 := Nat.Prime.factorization_pos_of_dvd hp3 hk.ne'
        (Nat.dvd_of_mem_primeFactors h3mem)
      rw [Nat.totient_prime_pow hp3 he_pos]
      have hdvd : 3 ^ (k.factorization 3 - 1) ∣ 3 ^ (k.factorization 3 - 1) * (3 - 1) :=
        dvd_mul_right _ _
      have hpos_rhs : 3 ^ (k.factorization 3 - 1) * (3 - 1) ≠ 0 := by positivity
      exact (hp3.pow_dvd_iff_le_factorization hpos_rhs).mp hdvd
    have hsub : insert 3 S ⊆ k.primeFactors := Finset.insert_subset h3mem hS_sub
    calc (k.factorization 3 - 1) + ∑ p ∈ S, o60841_v3 (p - 1)
        ≤ (Nat.totient (3 ^ k.factorization 3)).factorization 3 +
            ∑ p ∈ S, (Nat.totient (p ^ k.factorization p)).factorization 3 :=
          Nat.add_le_add h3_val (Finset.sum_le_sum hterm_S)
      _ = ∑ q ∈ insert 3 S, (Nat.totient (q ^ k.factorization q)).factorization 3 := by
          rw [Finset.sum_insert h3_not_S]
      _ ≤ ∑ q ∈ k.primeFactors, (Nat.totient (q ^ k.factorization q)).factorization 3 :=
          Finset.sum_le_sum_of_subset hsub
  · have hk3 : k.factorization 3 = 0 := by
      by_contra hne
      have h3dvd : 3 ∣ k := Nat.dvd_of_factorization_pos (by omega)
      exact h3mem (Nat.mem_primeFactors.mpr ⟨by norm_num, h3dvd, hk.ne'⟩)
    rw [hk3, Nat.zero_sub, zero_add]
    calc ∑ p ∈ S, o60841_v3 (p - 1)
        ≤ ∑ p ∈ S, (Nat.totient (p ^ k.factorization p)).factorization 3 :=
          Finset.sum_le_sum hterm_S
      _ ≤ ∑ q ∈ k.primeFactors, (Nat.totient (q ^ k.factorization q)).factorization 3 :=
          Finset.sum_le_sum_of_subset hS_sub

private lemma o60841_card_multiples (n p : ℕ) (hp : 0 < p) :
    ((Finset.Icc 1 n).filter (p ∣ ·)).card = n / p := by
  have hbij : (Finset.Icc 1 n).filter (p ∣ ·) = (Finset.Icc 1 (n / p)).image (p * ·) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨hk1, hkn⟩, ⟨q, rfl⟩⟩
      refine ⟨q, ⟨?_, ?_⟩, rfl⟩
      · rcases q with _ | q' <;> omega
      · exact (Nat.le_div_iff_mul_le hp).mpr (by linarith)
    · rintro ⟨q, ⟨hq1, hqn⟩, rfl⟩
      have hle : p * q ≤ n := by
        have := (Nat.le_div_iff_mul_le hp).mp hqn
        linarith
      exact ⟨⟨by nlinarith, hle⟩, dvd_mul_right p q⟩
  rw [hbij, Finset.card_image_of_injective _ (fun a b h => Nat.eq_of_mul_eq_mul_left hp h),
    Nat.card_Icc]
  exact Nat.add_sub_cancel _ 1

private lemma o60841_fact_v3 : (Nat.factorial 1807).factorization 3 = 899 := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  rw [Nat.factorization_def _ (by norm_num)]
  have h := padicValNat_factorial (p := 3) (n := 1807) (b := 8) (by decide)
  rw [h]
  decide

private lemma o60841_prod_Icc_eq_fact (n : ℕ) : (∏ k ∈ Finset.Icc 1 n, k) = n.factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.prod_insert (by simp), ih, Nat.factorial_succ]

private lemma o60841_den_ne_pow_two {q : ℚ} {N M e : ℕ}
    (hq : q = (N : ℚ) / (M : ℚ)) (hN_pos : 0 < N) (hM_pos : 0 < M)
    (hN_v3 : N.factorization 3 < M.factorization 3) (he : q.den = 2 ^ e) : False := by
  have hq_pos : 0 < q := by rw [hq]; positivity
  have hq_num_pos : 0 < q.num := Rat.num_pos.mpr hq_pos
  have hM_ne : (M : ℚ) ≠ 0 := by exact_mod_cast hM_pos.ne'
  have hd_ne : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_pos.ne'
  have hnd : (q.num : ℚ) / (q.den : ℚ) = (N : ℚ) / (M : ℚ) := (Rat.num_div_den q).trans hq
  have hcross_q : (N : ℚ) * (q.den : ℚ) = (q.num : ℚ) * (M : ℚ) := by
    have := (div_eq_div_iff hd_ne hM_ne).mp hnd
    linarith
  have hcross_nat : N * q.den = q.num.toNat * M := by
    have hcross_z : (N : ℤ) * (q.den : ℤ) = q.num * (M : ℤ) := by exact_mod_cast hcross_q
    have hnum_eq : (q.num.toNat : ℤ) = q.num := Int.toNat_of_nonneg (le_of_lt hq_num_pos)
    have : ((N * q.den : ℕ) : ℤ) = ((q.num.toNat * M : ℕ) : ℤ) := by
      push_cast; rw [hnum_eq]; exact hcross_z
    exact_mod_cast this
  have hfac_eq := congrArg (fun x : ℕ => x.factorization 3) hcross_nat
  have hnum_ne : q.num.toNat ≠ 0 := by omega
  rw [Nat.factorization_mul hN_pos.ne' q.den_pos.ne',
    Nat.factorization_mul hnum_ne hM_pos.ne', Finsupp.add_apply, Finsupp.add_apply,
    he, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hfac_eq
  have h2_v3 : (2 : ℕ).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
  rw [h2_v3, mul_zero, add_zero] at hfac_eq
  omega

private lemma o60841_main_aux (n : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 3)
    (hlt : 2 * n.factorial.factorization 3 <
      (n.factorial.factorization 3 - n / 3) + ∑ p ∈ P, o60841_v3 (p - 1) * (n / p))
    (e : ℕ) (he : ((lcmMatrix n).det)⁻¹.den = 2 ^ e) : False := by
  have hN_pos : 0 < ∏ k ∈ Finset.Icc 1 n, k ^ 2 := Finset.prod_pos fun k hk => by
    have := (Finset.mem_Icc.mp hk).1; positivity
  have hM_pos : 0 < ∏ k ∈ Finset.Icc 1 n, Nat.totient k := Finset.prod_pos fun k hk =>
    Nat.totient_pos.mpr (by have := (Finset.mem_Icc.mp hk).1; omega)
  have hN_v3 : (∏ k ∈ Finset.Icc 1 n, k ^ 2).factorization 3 = 2 * n.factorial.factorization 3 := by
    have hN_eq : (∏ k ∈ Finset.Icc 1 n, k ^ 2) = n.factorial ^ 2 := by
      rw [Finset.prod_pow, o60841_prod_Icc_eq_fact]
    rw [hN_eq, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  have hsum_k_v3 : ∑ k ∈ Finset.Icc 1 n, k.factorization 3 = n.factorial.factorization 3 := by
    have hne : ∀ k ∈ Finset.Icc 1 n, k ≠ 0 := fun k hk => by
      have := (Finset.mem_Icc.mp hk).1; omega
    have h := congrArg (fun f : ℕ →₀ ℕ => f 3) (Nat.factorization_prod hne)
    rw [o60841_prod_Icc_eq_fact, Finsupp.finsetSum_apply] at h
    exact h.symm
  have hsum_sub : ∑ k ∈ Finset.Icc 1 n, (k.factorization 3 - 1) = n.factorial.factorization 3 - n / 3 := by
    have hadd : ∑ k ∈ Finset.Icc 1 n,
        ((k.factorization 3 - 1) + if 3 ∣ k then 1 else 0) = n.factorial.factorization 3 := by
      rw [← hsum_k_v3]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
      by_cases h3 : 3 ∣ k
      · have hpos : 0 < k.factorization 3 :=
          Nat.Prime.factorization_pos_of_dvd (by norm_num) hk0 h3
        rw [if_pos h3]; omega
      · have h0 : k.factorization 3 = 0 := by
          by_contra hne
          exact h3 (Nat.dvd_of_factorization_pos (by omega))
        rw [if_neg h3, h0]
    rw [Finset.sum_add_distrib] at hadd
    have hcnt : ∑ k ∈ Finset.Icc 1 n, (if 3 ∣ k then 1 else 0) = n / 3 := by
      rw [← Finset.card_filter, o60841_card_multiples n 3 (by norm_num)]
    rw [hcnt] at hadd
    omega
  have hM_v3 : (n.factorial.factorization 3 - n / 3) + ∑ p ∈ P, o60841_v3 (p - 1) * (n / p) ≤
      (∏ k ∈ Finset.Icc 1 n, Nat.totient k).factorization 3 := by
    have hne : ∀ k ∈ Finset.Icc 1 n, Nat.totient k ≠ 0 := fun k hk =>
      (Nat.totient_pos.mpr (by have := (Finset.mem_Icc.mp hk).1; omega)).ne'
    rw [Nat.factorization_prod hne, Finsupp.finsetSum_apply]
    have hle1 : ∑ k ∈ Finset.Icc 1 n,
        ((k.factorization 3 - 1) +
          ∑ p ∈ P.filter (· ∣ k), o60841_v3 (p - 1)) ≤
        ∑ k ∈ Finset.Icc 1 n, (Nat.totient k).factorization 3 := by
      refine Finset.sum_le_sum fun k hk =>
        o60841_totient_v3_bound P hP k (by have := (Finset.mem_Icc.mp hk).1; omega)
    rw [Finset.sum_add_distrib, hsum_sub] at hle1
    have hswap : ∑ k ∈ Finset.Icc 1 n,
        ∑ p ∈ P.filter (· ∣ k), o60841_v3 (p - 1) =
        ∑ p ∈ P, o60841_v3 (p - 1) * (n / p) := by
      have h1 : ∑ k ∈ Finset.Icc 1 n,
          ∑ p ∈ P.filter (· ∣ k), o60841_v3 (p - 1) =
          ∑ k ∈ Finset.Icc 1 n,
            ∑ p ∈ P, if p ∣ k then o60841_v3 (p - 1) else 0 := by
        refine Finset.sum_congr rfl fun k _ => Finset.sum_filter _ _
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm,
        o60841_card_multiples n p (hP p hp).1.pos]
    rw [hswap] at hle1
    exact hle1
  have hq : ((lcmMatrix n).det)⁻¹ =
      ((∏ k ∈ Finset.Icc 1 n, k ^ 2 : ℕ) : ℚ) /
        ((∏ k ∈ Finset.Icc 1 n, Nat.totient k : ℕ) : ℚ) := by
    rw [o60841_det_lcmMatrix n, inv_div]
  exact o60841_den_ne_pow_two hq hN_pos hM_pos (by omega) he

theorem conjecture2 :
    ¬ ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, ((lcmMatrix n).det)⁻¹.den = 2 ^ k := by
  intro hall
  obtain ⟨e, he⟩ := hall 1807 (by norm_num)
  obtain ⟨P, hP, hP_sum⟩ := o60841_exists_prime_finset
  refine o60841_main_aux 1807 P hP ?_ e he
  rw [o60841_fact_v3, hP_sum]
  norm_num

end OpenProofs.OeisA60841
