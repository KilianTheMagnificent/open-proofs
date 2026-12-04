import FormalConjectures.OEIS.«60841»

/-!
# `OeisA60841.conjecture1`

Upstream: `OeisA60841.conjecture1` (category research open), `FormalConjectures/OEIS/60841.lean` line 76.
Proof idea: Using Smith's determinant factorization `lcmMatrix n = S * L * D * Lᵀ * S`, we get
`((lcmMatrix n).det)⁻¹ = (∏_{k=1}^n k^2) / (∏_{k=1}^n φ(k))`, so its reduced denominator is `1`
iff `∏_{k=1}^n φ(k) ∣ ∏_{k=1}^n k^2`.
- For `n ∈ {1..34, 36, 38}` (`integerDetN`), a single incremental pass up to `38` verified by kernel
  `decide` confirms `∏_{k=1}^n φ(k) ∣ ∏_{k=1}^n k^2`.
- For `n ∉ integerDetN`, we show `v_2(∏_{k=1}^n k^2) < v_2(∏_{k=1}^n φ(k))` using the lower bound
  `v_2(∏_{k=1}^n φ(k)) ≥ (v_2(n!) - n / 2) + ∑_{p ∈ P} v_2(p - 1) * (n / p)` for any finite set
  `P` of odd primes:
  - For `n ∈ {35, 37} ∪ [39, 101]`, taking `P` to be the 25 odd primes `≤ 101` and computing
    `v_2(n!) = n/2 + n/4 + n/8 + n/16 + n/32 + n/64` checks every value in `< 5ms` by kernel `decide`.
  - For `n ≥ 102`, taking the 12 primes `P = {3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41}`,
    Legendre's formula gives `v_2(n!) ≤ n - 1`, so `v_2(n!) + n / 2 ≤ (3/2) * n - 1`, whereas
    `∑_{p ∈ P} v_2(p - 1) * (n / p) ≥ ∑_{p ∈ P} v_2(p - 1) * (n - (p - 1)) / p > (3/2) * n - 1`
    for all `n ≥ 102` (slope `> 1.68 > 1.5`).
-/

open Matrix
open OeisA60841

namespace OpenProofs.OeisA60841

private lemma o60841c1_det_lcmMatrix (n : ℕ) :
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

private lemma o60841c1_inv_det_den_eq_one_iff (n : ℕ) :
    ((lcmMatrix n).det)⁻¹.den = 1 ↔
      (∏ k ∈ Finset.Icc 1 n, Nat.totient k) ∣ (∏ k ∈ Finset.Icc 1 n, k ^ 2) := by
  set N : ℕ := ∏ k ∈ Finset.Icc 1 n, k ^ 2
  set M : ℕ := ∏ k ∈ Finset.Icc 1 n, Nat.totient k
  have hM_pos : 0 < M := Finset.prod_pos fun k hk =>
    Nat.totient_pos.mpr (by have := (Finset.mem_Icc.mp hk).1; omega)
  have hM_ne : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
  have hq : ((lcmMatrix n).det)⁻¹ = (N : ℚ) / (M : ℚ) := by
    rw [o60841c1_det_lcmMatrix n, inv_div]
  rw [hq]
  constructor
  · intro hden
    set r : ℚ := (N : ℚ) / (M : ℚ)
    have hnum : (r.num : ℚ) = r := Rat.coe_int_num_of_den_eq_one hden
    have hmul_q : (r.num : ℚ) * (M : ℚ) = (N : ℚ) := by
      rw [hnum]
      exact div_mul_cancel₀ _ hM_ne
    have hmul_z : r.num * (M : ℤ) = (N : ℤ) := by
      apply Rat.intCast_injective
      push_cast
      exact hmul_q
    have hnat := congrArg Int.natAbs hmul_z
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at hnat
    exact ⟨r.num.natAbs, by linarith⟩
  · rintro ⟨q, hq_eq⟩
    have hdiv : (N : ℚ) / (M : ℚ) = (q : ℚ) := by
      have hcast : (N : ℚ) = (M : ℚ) * (q : ℚ) := by exact_mod_cast hq_eq
      rw [hcast, mul_div_cancel_left₀ _ hM_ne]
    rw [hdiv]
    exact Rat.den_natCast q

private def o60841c1_walk : ℕ → ℕ → ℕ → ℕ → Bool :=
  Nat.rec (fun _ _ _ => true) fun _ f k numProd denProd =>
    let num' := numProd * (k * k)
    let den' := denProd * Nat.totient k
    let ok := if k == 35 || k == 37 then true else (num' % den' == 0)
    ok && f (k + 1) num' den'

private lemma o60841c1_walk_spec (steps : ℕ) : ∀ (k numProd denProd : ℕ),
    o60841c1_walk steps k numProd denProd = true →
    ∀ n, k ≤ n → n < k + steps → n ≠ 35 → n ≠ 37 →
      (denProd * ∏ j ∈ Finset.Icc k n, Nat.totient j) ∣
        (numProd * ∏ j ∈ Finset.Icc k n, j ^ 2) := by
  induction steps with
  | zero =>
    intro k _ _ _ n hk hlt _ _
    omega
  | succ steps ih =>
    intro k numProd denProd hwalk n hk hlt hn35 hn37
    change ((if k == 35 || k == 37 then true else (numProd * (k * k) % (denProd * Nat.totient k) == 0)) &&
      o60841c1_walk steps (k + 1) (numProd * (k * k)) (denProd * Nat.totient k)) = true at hwalk
    rw [Bool.and_eq_true] at hwalk
    rcases eq_or_lt_of_le hk with rfl | hlt_k
    · have hcond : (k == 35 || k == 37) = false := by
        simp [hn35, hn37]
      have hok : (numProd * (k * k) % (denProd * Nat.totient k) == 0) = true := by
        simpa [hcond] using hwalk.1
      rw [Finset.Icc_self, Finset.prod_singleton, Finset.prod_singleton, sq]
      exact Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hok)
    · have hih := ih (k + 1) (numProd * (k * k)) (denProd * Nat.totient k)
        hwalk.2 n (by omega) (by omega) hn35 hn37
      have hIcc : Finset.Icc k n = insert k (Finset.Icc (k + 1) n) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : k ∉ Finset.Icc (k + 1) n := by simp
      rw [hIcc, Finset.prod_insert hnotmem, Finset.prod_insert hnotmem]
      simpa [sq, mul_assoc] using hih

private lemma o60841c1_walk_38 : o60841c1_walk 38 1 1 1 = true := by decide

private lemma o60841c1_good_dvd {n : ℕ} (hn : n ∈ integerDetN) :
    (∏ k ∈ Finset.Icc 1 n, Nat.totient k) ∣ (∏ k ∈ Finset.Icc 1 n, k ^ 2) := by
  have hmem : (1 ≤ n ∧ n ≤ 34) ∨ n = 36 ∨ n = 38 := by
    simp only [integerDetN, Set.mem_union, Set.mem_Icc, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hn
    tauto
  have h := o60841c1_walk_spec 38 1 1 1 o60841c1_walk_38 n (by omega) (by omega) (by omega) (by omega)
  simpa using h

private def o60841c1_v2Aux : ℕ → ℕ → ℕ :=
  Nat.rec (fun _ => 0) (fun _ f x => if x % 2 = 0 ∧ 0 < x then 1 + f (x / 2) else 0)

private def o60841c1_v2 (x : ℕ) : ℕ := o60841c1_v2Aux 8 x

private lemma o60841c1_v2Aux_le (t x : ℕ) (hx : 0 < x) :
    2 ^ o60841c1_v2Aux t x ∣ x := by
  induction t generalizing x with
  | zero => simp [o60841c1_v2Aux]
  | succ t ih =>
    change 2 ^ (if x % 2 = 0 ∧ 0 < x then 1 + o60841c1_v2Aux t (x / 2) else 0) ∣ x
    by_cases h : x % 2 = 0 ∧ 0 < x
    · rw [if_pos h, pow_add, pow_one]
      have hx2 : 0 < x / 2 := by omega
      have hdiv : x = 2 * (x / 2) := by omega
      have hrec := ih (x / 2) hx2
      conv_rhs => rw [hdiv]
      exact Nat.mul_dvd_mul_left 2 hrec
    · rw [if_neg h, pow_zero]
      exact one_dvd x

private lemma o60841c1_totient_v2_bound (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (k : ℕ) (hk : 0 < k) :
    (k.factorization 2 - 1) +
      ∑ p ∈ P.filter (· ∣ k), o60841c1_v2 (p - 1) ≤
      (Nat.totient k).factorization 2 := by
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
  have h2_not_S : 2 ∉ S := by
    intro h2
    rw [Finset.mem_filter] at h2
    exact (hP 2 h2.1).2 rfl
  have hterm_S : ∀ p ∈ S, o60841c1_v2 (p - 1) ≤ (Nat.totient (p ^ k.factorization p)).factorization 2 := by
    intro p hp
    have hpmem : p ∈ k.primeFactors := hS_sub hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpmem
    have he_pos : 0 < k.factorization p := Nat.Prime.factorization_pos_of_dvd hpp hk.ne'
      (Nat.dvd_of_mem_primeFactors hpmem)
    rw [Nat.totient_prime_pow hpp he_pos]
    have hdvd1 : 2 ^ o60841c1_v2 (p - 1) ∣ p - 1 := o60841c1_v2Aux_le 8 (p - 1) (by have := hpp.two_le; omega)
    have hdvd2 : 2 ^ o60841c1_v2 (p - 1) ∣ p ^ (k.factorization p - 1) * (p - 1) :=
      dvd_mul_of_dvd_right hdvd1 _
    have hpos_rhs : p ^ (k.factorization p - 1) * (p - 1) ≠ 0 := by
      have := hpp.two_le
      exact Nat.mul_ne_zero (pow_ne_zero _ hpp.ne_zero) (by omega)
    exact (Nat.prime_two.pow_dvd_iff_le_factorization hpos_rhs).mp hdvd2
  by_cases h2mem : 2 ∈ k.primeFactors
  · have h2_val : k.factorization 2 - 1 ≤ (Nat.totient (2 ^ k.factorization 2)).factorization 2 := by
      have he_pos : 0 < k.factorization 2 := Nat.Prime.factorization_pos_of_dvd Nat.prime_two hk.ne'
        (Nat.dvd_of_mem_primeFactors h2mem)
      rw [Nat.totient_prime_pow Nat.prime_two he_pos]
      have hdvd : 2 ^ (k.factorization 2 - 1) ∣ 2 ^ (k.factorization 2 - 1) * (2 - 1) :=
        dvd_mul_right _ _
      have hpos_rhs : 2 ^ (k.factorization 2 - 1) * (2 - 1) ≠ 0 := by positivity
      exact (Nat.prime_two.pow_dvd_iff_le_factorization hpos_rhs).mp hdvd
    have hsub : insert 2 S ⊆ k.primeFactors := Finset.insert_subset h2mem hS_sub
    calc (k.factorization 2 - 1) + ∑ p ∈ S, o60841c1_v2 (p - 1)
        ≤ (Nat.totient (2 ^ k.factorization 2)).factorization 2 +
            ∑ p ∈ S, (Nat.totient (p ^ k.factorization p)).factorization 2 :=
          Nat.add_le_add h2_val (Finset.sum_le_sum hterm_S)
      _ = ∑ q ∈ insert 2 S, (Nat.totient (q ^ k.factorization q)).factorization 2 := by
          rw [Finset.sum_insert h2_not_S]
      _ ≤ ∑ q ∈ k.primeFactors, (Nat.totient (q ^ k.factorization q)).factorization 2 :=
          Finset.sum_le_sum_of_subset hsub
  · have hk2 : k.factorization 2 = 0 := by
      by_contra hne
      have h2dvd : 2 ∣ k := Nat.dvd_of_factorization_pos (by omega)
      exact h2mem (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hk.ne'⟩)
    rw [hk2, Nat.zero_sub, zero_add]
    calc ∑ p ∈ S, o60841c1_v2 (p - 1)
        ≤ ∑ p ∈ S, (Nat.totient (p ^ k.factorization p)).factorization 2 :=
          Finset.sum_le_sum hterm_S
      _ ≤ ∑ q ∈ k.primeFactors, (Nat.totient (q ^ k.factorization q)).factorization 2 :=
          Finset.sum_le_sum_of_subset hS_sub

private lemma o60841c1_card_multiples (n p : ℕ) (hp : 0 < p) :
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

private lemma o60841c1_prod_Icc_eq_fact (n : ℕ) : (∏ k ∈ Finset.Icc 1 n, k) = n.factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.prod_insert (by simp), ih, Nat.factorial_succ]

private lemma o60841c1_not_dvd_of_v2 (n : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hlt : n.factorial.factorization 2 + n / 2 < ∑ p ∈ P, o60841c1_v2 (p - 1) * (n / p)) :
    ¬ (∏ k ∈ Finset.Icc 1 n, Nat.totient k) ∣ (∏ k ∈ Finset.Icc 1 n, k ^ 2) := by
  set N : ℕ := ∏ k ∈ Finset.Icc 1 n, k ^ 2
  set M : ℕ := ∏ k ∈ Finset.Icc 1 n, Nat.totient k
  have hN_pos : 0 < N := Finset.prod_pos fun k hk => by
    have := (Finset.mem_Icc.mp hk).1; positivity
  have hM_pos : 0 < M := Finset.prod_pos fun k hk =>
    Nat.totient_pos.mpr (by have := (Finset.mem_Icc.mp hk).1; omega)
  have hN_v2 : N.factorization 2 = 2 * n.factorial.factorization 2 := by
    have hN_eq : N = n.factorial ^ 2 := by
      dsimp only [N]
      rw [Finset.prod_pow, o60841c1_prod_Icc_eq_fact]
    rw [hN_eq, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  have hsum_k_v2 : ∑ k ∈ Finset.Icc 1 n, k.factorization 2 = n.factorial.factorization 2 := by
    have hne : ∀ k ∈ Finset.Icc 1 n, k ≠ 0 := fun k hk => by
      have := (Finset.mem_Icc.mp hk).1; omega
    have h := congrArg (fun f : ℕ →₀ ℕ => f 2) (Nat.factorization_prod hne)
    rw [o60841c1_prod_Icc_eq_fact, Finsupp.finsetSum_apply] at h
    exact h.symm
  have hadd : (∑ k ∈ Finset.Icc 1 n, (k.factorization 2 - 1)) + n / 2 = n.factorial.factorization 2 := by
    have h1 : ∑ k ∈ Finset.Icc 1 n,
        ((k.factorization 2 - 1) + if 2 ∣ k then 1 else 0) = n.factorial.factorization 2 := by
      rw [← hsum_k_v2]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
      by_cases h2 : 2 ∣ k
      · have hpos : 0 < k.factorization 2 :=
          Nat.Prime.factorization_pos_of_dvd Nat.prime_two hk0 h2
        rw [if_pos h2]; omega
      · have h0 : k.factorization 2 = 0 := by
          by_contra hne
          exact h2 (Nat.dvd_of_factorization_pos (by omega))
        rw [if_neg h2, h0]
    rw [Finset.sum_add_distrib] at h1
    have hcnt : ∑ k ∈ Finset.Icc 1 n, (if 2 ∣ k then 1 else 0) = n / 2 := by
      rw [← Finset.card_filter, o60841c1_card_multiples n 2 (by norm_num)]
    rwa [hcnt] at h1
  have hM_v2 : (n.factorial.factorization 2 - n / 2) + ∑ p ∈ P, o60841c1_v2 (p - 1) * (n / p) ≤
      M.factorization 2 := by
    have hne : ∀ k ∈ Finset.Icc 1 n, Nat.totient k ≠ 0 := fun k hk =>
      (Nat.totient_pos.mpr (by have := (Finset.mem_Icc.mp hk).1; omega)).ne'
    dsimp only [M]
    rw [Nat.factorization_prod hne, Finsupp.finsetSum_apply]
    have hle1 : ∑ k ∈ Finset.Icc 1 n,
        ((k.factorization 2 - 1) +
          ∑ p ∈ P.filter (· ∣ k), o60841c1_v2 (p - 1)) ≤
        ∑ k ∈ Finset.Icc 1 n, (Nat.totient k).factorization 2 :=
      Finset.sum_le_sum fun k hk =>
        o60841c1_totient_v2_bound P hP k (by have := (Finset.mem_Icc.mp hk).1; omega)
    rw [Finset.sum_add_distrib, show ∑ k ∈ Finset.Icc 1 n, (k.factorization 2 - 1) =
        n.factorial.factorization 2 - n / 2 by omega] at hle1
    have hswap : ∑ k ∈ Finset.Icc 1 n,
        ∑ p ∈ P.filter (· ∣ k), o60841c1_v2 (p - 1) =
        ∑ p ∈ P, o60841c1_v2 (p - 1) * (n / p) := by
      have h1 : ∑ k ∈ Finset.Icc 1 n,
          ∑ p ∈ P.filter (· ∣ k), o60841c1_v2 (p - 1) =
          ∑ k ∈ Finset.Icc 1 n,
            ∑ p ∈ P, if p ∣ k then o60841c1_v2 (p - 1) else 0 :=
        Finset.sum_congr rfl fun k _ => Finset.sum_filter _ _
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm,
        o60841c1_card_multiples n p (hP p hp).1.pos]
    rwa [hswap] at hle1
  intro hdvd
  have hle_v2 : M.factorization 2 ≤ N.factorization 2 :=
    (Nat.factorization_le_iff_dvd hM_pos.ne' hN_pos.ne').mpr hdvd 2
  omega

private def o60841c1_factV2_small (n : ℕ) : ℕ :=
  n / 2 + n / 4 + n / 8 + n / 16 + n / 32 + n / 64

private lemma o60841c1_fact_v2_eq_small {n : ℕ} (hn : n ≤ 101) :
    n.factorial.factorization 2 = o60841c1_factV2_small n := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hlog : Nat.log 2 n < 7 := by
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · exact Nat.log_lt_of_lt_pow hn0 (by omega)
  rw [Nat.factorization_def _ Nat.prime_two,
    padicValNat_factorial (p := 2) (n := n) (b := 7) hlog]
  have hico : Finset.Ico 1 7 = {1, 2, 3, 4, 5, 6} := by decide
  rw [hico]
  simp [o60841c1_factV2_small]
  omega

private def o60841c1_P101 : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101]

private lemma o60841c1_small_primes_cover :
    ∀ q ≤ 10, q.Prime → q ∈ ([2, 3, 5, 7] : List ℕ) := by decide

private lemma o60841c1_chk_P101 :
    o60841c1_P101.Pairwise (· < ·) ∧
    o60841c1_P101.all (fun p => decide (3 ≤ p ∧ p ≤ 101) &&
      ([2, 3, 5, 7] : List ℕ).all (fun q => decide (q = p ∨ p % q ≠ 0))) = true := by decide

private lemma o60841c1_P101_prime :
    ∀ p ∈ o60841c1_P101.toFinset, p.Prime ∧ p ≠ 2 := by
  intro p hp
  have hmem := List.mem_toFinset.mp hp
  have hchk := List.all_eq_true.mp o60841c1_chk_P101.2 p hmem
  rw [Bool.and_eq_true] at hchk
  have hb := of_decide_eq_true hchk.1
  refine ⟨?_, by omega⟩
  by_contra hnp
  have hmp : p.minFac.Prime := Nat.minFac_prime (by omega)
  have hle : p.minFac ≤ 10 := by
    have hsq : p.minFac ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnp
    nlinarith
  have hm := o60841c1_small_primes_cover p.minFac hle hmp
  have hc := of_decide_eq_true (List.all_eq_true.mp hchk.2 p.minFac hm)
  rcases hc with heq | hmod
  · exact hnp (heq ▸ hmp)
  · exact hmod (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd p))

private def o60841c1_check_mid : Bool :=
  ((List.range 102).filter (fun n => n == 35 || n == 37 || decide (39 ≤ n))).all fun n =>
    decide (o60841c1_factV2_small n + n / 2 <
      (o60841c1_P101.map (fun p => o60841c1_v2 (p - 1) * (n / p))).sum)

private lemma o60841c1_check_mid_true : o60841c1_check_mid = true := by decide

private lemma o60841c1_mid_not_dvd {n : ℕ} (hn1 : 1 ≤ n) (hn101 : n ≤ 101) (hnot : n ∉ integerDetN) :
    ¬ (∏ k ∈ Finset.Icc 1 n, Nat.totient k) ∣ (∏ k ∈ Finset.Icc 1 n, k ^ 2) := by
  have hcond : n = 35 ∨ n = 37 ∨ 39 ≤ n := by
    by_contra h
    apply hnot
    simp only [integerDetN, Set.mem_union, Set.mem_Icc, Set.mem_insert_iff, Set.mem_singleton_iff]
    omega
  have hmem_filt : n ∈ (List.range 102).filter (fun n => n == 35 || n == 37 || decide (39 ≤ n)) := by
    rw [List.mem_filter, List.mem_range]
    refine ⟨by omega, ?_⟩
    rcases hcond with rfl | rfl | h39
    · decide
    · decide
    · simp [h39]
  have hlt_list : o60841c1_factV2_small n + n / 2 <
      (o60841c1_P101.map (fun p => o60841c1_v2 (p - 1) * (n / p))).sum :=
    of_decide_eq_true (List.all_eq_true.mp o60841c1_check_mid_true n hmem_filt)
  have hnodup : o60841c1_P101.Nodup := o60841c1_chk_P101.1.imp (fun h => ne_of_lt h)
  rw [← List.sum_toFinset _ hnodup] at hlt_list
  refine o60841c1_not_dvd_of_v2 n o60841c1_P101.toFinset o60841c1_P101_prime ?_
  rw [o60841c1_fact_v2_eq_small hn101]
  exact hlt_list

private lemma o60841c1_sum_div_two_pow_bound (n : ℕ) :
    ∀ b : ℕ, 2 ^ b * (∑ i ∈ Finset.Ico 1 (b + 1), n / 2 ^ i) ≤ (2 ^ b - 1) * n := by
  intro b
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ b + 1), mul_add]
    have h1 : 2 ^ (b + 1) * (∑ i ∈ Finset.Ico 1 (b + 1), n / 2 ^ i) ≤
        2 * ((2 ^ b - 1) * n) := by
      rw [pow_succ', mul_assoc]
      exact Nat.mul_le_mul_left 2 ih
    have h2 : 2 ^ (b + 1) * (n / 2 ^ (b + 1)) ≤ n := Nat.mul_div_le n (2 ^ (b + 1))
    have hpow : 1 ≤ 2 ^ b := Nat.one_le_two_pow
    have hcalc : 2 * ((2 ^ b - 1) * n) + n = (2 ^ (b + 1) - 1) * n := by
      zify [hpow, show 1 ≤ 2 ^ (b + 1) from Nat.one_le_two_pow]
      ring
    omega

private lemma o60841c1_fact_v2_lt {n : ℕ} (hn : 1 ≤ n) :
    n.factorial.factorization 2 < n := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hlog : Nat.log 2 n < n + 1 :=
    Nat.lt_succ_of_lt (Nat.log_lt_of_lt_pow (by omega) (Nat.lt_two_pow_self : n < 2 ^ n))
  rw [Nat.factorization_def _ Nat.prime_two,
    padicValNat_factorial (p := 2) (n := n) (b := n + 1) hlog]
  have hbound := o60841c1_sum_div_two_pow_bound n n
  have hpow : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hlt : (2 ^ n - 1) * n < 2 ^ n * n :=
    Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt hbound hlt)

private lemma o60841c1_div_ge_rat (n p : ℕ) (hp : 0 < p) :
    ((n : ℚ) - (p - 1 : ℕ)) / (p : ℚ) ≤ ((n / p : ℕ) : ℚ) := by
  have hnat : n ≤ p * (n / p) + (p - 1) := by
    have h2 := Nat.mod_add_div n p
    have h3 := Nat.mod_lt n hp
    omega
  have hq : (n : ℚ) ≤ (p : ℚ) * ((n / p : ℕ) : ℚ) + ((p - 1 : ℕ) : ℚ) := by
    exact_mod_cast hnat
  have hpq : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr hp
  rw [div_le_iff₀ hpq]
  linarith

private def o60841c1_P12 : Finset ℕ := {3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41}

private lemma o60841c1_P12_prime : ∀ p ∈ o60841c1_P12, p.Prime ∧ p ≠ 2 := by
  intro p hp
  simp only [o60841c1_P12, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by norm_num, by omega⟩

private lemma o60841c1_large_not_dvd {n : ℕ} (hn : 102 ≤ n) :
    ¬ (∏ k ∈ Finset.Icc 1 n, Nat.totient k) ∣ (∏ k ∈ Finset.Icc 1 n, k ^ 2) := by
  refine o60841c1_not_dvd_of_v2 n o60841c1_P12 o60841c1_P12_prime ?_
  have hv2 : n.factorial.factorization 2 ≤ n - 1 := by
    have := o60841c1_fact_v2_lt (by omega : 1 ≤ n)
    omega
  have hsum_eq : ∑ p ∈ o60841c1_P12, o60841c1_v2 (p - 1) * (n / p) =
      1 * (n / 3) + 2 * (n / 5) + 1 * (n / 7) + 1 * (n / 11) + 2 * (n / 13) +
      4 * (n / 17) + 1 * (n / 19) + 1 * (n / 23) + 2 * (n / 29) + 1 * (n / 31) +
      2 * (n / 37) + 3 * (n / 41) := by
    have h3 : o60841c1_v2 2 = 1 := by decide
    have h5 : o60841c1_v2 4 = 2 := by decide
    have h7 : o60841c1_v2 6 = 1 := by decide
    have h11 : o60841c1_v2 10 = 1 := by decide
    have h13 : o60841c1_v2 12 = 2 := by decide
    have h17 : o60841c1_v2 16 = 4 := by decide
    have h19 : o60841c1_v2 18 = 1 := by decide
    have h23 : o60841c1_v2 22 = 1 := by decide
    have h29 : o60841c1_v2 28 = 2 := by decide
    have h31 : o60841c1_v2 30 = 1 := by decide
    have h37 : o60841c1_v2 36 = 2 := by decide
    have h41 : o60841c1_v2 40 = 3 := by decide
    simp [o60841c1_P12, h3, h5, h7, h11, h13, h17, h19, h23, h29, h31, h37, h41]
    ring
  rw [hsum_eq]
  have hlt_q : ((n.factorial.factorization 2 + n / 2 : ℕ) : ℚ) <
      ((1 * (n / 3) + 2 * (n / 5) + 1 * (n / 7) + 1 * (n / 11) + 2 * (n / 13) +
        4 * (n / 17) + 1 * (n / 19) + 1 * (n / 23) + 2 * (n / 29) + 1 * (n / 31) +
        2 * (n / 37) + 3 * (n / 41) : ℕ) : ℚ) := by
    have hnq : (102 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
    have hv2_q : ((n.factorial.factorization 2 : ℕ) : ℚ) ≤ (n : ℚ) - 1 := by
      have : (n.factorial.factorization 2 + 1 : ℕ) ≤ n := by omega
      have hcast : ((n.factorial.factorization 2 : ℕ) : ℚ) + 1 ≤ (n : ℚ) := by exact_mod_cast this
      linarith
    have h2_q : ((n / 2 : ℕ) : ℚ) ≤ (n : ℚ) / 2 := by
      have : 2 * (n / 2) ≤ n := Nat.mul_div_le n 2
      have hcast : (2 : ℚ) * ((n / 2 : ℕ) : ℚ) ≤ (n : ℚ) := by exact_mod_cast this
      linarith
    have d3 := o60841c1_div_ge_rat n 3 (by omega)
    have d5 := o60841c1_div_ge_rat n 5 (by omega)
    have d7 := o60841c1_div_ge_rat n 7 (by omega)
    have d11 := o60841c1_div_ge_rat n 11 (by omega)
    have d13 := o60841c1_div_ge_rat n 13 (by omega)
    have d17 := o60841c1_div_ge_rat n 17 (by omega)
    have d19 := o60841c1_div_ge_rat n 19 (by omega)
    have d23 := o60841c1_div_ge_rat n 23 (by omega)
    have d29 := o60841c1_div_ge_rat n 29 (by omega)
    have d31 := o60841c1_div_ge_rat n 31 (by omega)
    have d37 := o60841c1_div_ge_rat n 37 (by omega)
    have d41 := o60841c1_div_ge_rat n 41 (by omega)
    push_cast at d3 d5 d7 d11 d13 d17 d19 d23 d29 d31 d37 d41 ⊢
    linarith
  exact_mod_cast hlt_q

theorem conjecture1 :
    ∀ n : ℕ, 1 ≤ n → (((lcmMatrix n).det)⁻¹.den = 1 ↔ n ∈ integerDetN) := by
  intro n hn
  rw [o60841c1_inv_det_den_eq_one_iff]
  constructor
  · intro hdvd
    by_contra hnot
    by_cases hle : n ≤ 101
    · exact o60841c1_mid_not_dvd hn hle hnot hdvd
    · exact o60841c1_large_not_dvd (by omega) hdvd
  · exact o60841c1_good_dvd

end OpenProofs.OeisA60841
