import FormalConjectures.OEIS.«91669»

/-!
# `OeisA91669.prime_and_primitive_root_of_dvd`

Upstream: `OeisA91669.prime_and_primitive_root_of_dvd` (category research solved), `FormalConjectures/OEIS/91669.lean` line 83.
Proof idea: First establish exact divisibility `(n - 1)! ∣ 2 ^ (n - 2) * ∏_{k=1}^{n-2} (2^k - 1)`
by comparing `q`-adic valuations at every prime `q`: for `q = 2`, Legendre gives `v_2((n-1)!) =
(n - 1) - s_2(n - 1) ≤ n - 2`; for odd `q`, multiples of `d_q = orderOf (2 : ZMod q) ≤ q - 1` up
to `M * d_q ≤ n - 2` (where `M = (n - 1) / q`) contribute at least `M + v_q(M!) = v_q((n - 1)!)`.
1. If an odd prime `p ∣ n` with `n = p * t` and `t ≥ 2`, then `d_p * t ≤ n - 2` gives a strict
   surplus `v_p(∏ (2^k - 1)) ≥ t + v_p(t!) > (t - 1) + v_p((t - 1)!) = v_p((n - 1)!)`, forcing
   `p ∣ a (n - 1)` and contradicting `p ∣ a (n - 1) + 2 ^ (n - 2)`.
2. If `n = 2 ^ e` with `e ≥ 2`, every `2 ^ k - 1` is odd, so
   `v_2(a (n - 1)) = (n - 2) - (2 ^ e - 1 - e) = e - 1 < e ≤ n - 2`, contradicting
   `2 ^ e ∣ a (n - 1) + 2 ^ (n - 2)`.
3. Thus `n` is an odd prime `p`. If `orderOf (2 : ZMod p) < p - 1`, then `p ∣ 2 ^ d - 1` appears
   in `∏_{k=1}^{p-2} (2^k - 1)`, forcing `p ∣ a (p - 1)` and contradicting `p ∣ a (p - 1) + 2 ^ (p - 2)`.
   Hence `orderOf (2 : ZMod p) = p - 1 = φ(p)`, so `2` is a primitive root modulo `p`.
-/

open Nat BigOperators
open OeisA91669

namespace OpenProofs.OeisA91669

private lemma o91669_pow_sub_one_dvd_pow (p a r : ℕ) (_hp : p.Prime) (ha : 1 ≤ a) (hpa : p ∣ a - 1) :
    p ^ (r + 1) ∣ a ^ (p ^ r) - 1 := by
  induction r with
  | zero => simpa using hpa
  | succ r ih =>
    have ha1 : 1 ≤ a ^ (p ^ r) := Nat.one_le_pow _ a ha
    set x := a ^ (p ^ r)
    have hpow : a ^ (p ^ (r + 1)) = x ^ p := by
      dsimp only [x]; rw [pow_succ, pow_mul]
    rw [hpow]
    have hsum_dvd : p ∣ ∑ j ∈ Finset.range p, x ^ j := by
      have hmod : ∀ j : ℕ, x ^ j ≡ 1 [MOD p] := by
        intro j
        have hx1 : x ≡ 1 [MOD p] := by
          have h1 : p ∣ x - 1 := dvd_trans (dvd_pow_self p (by omega)) ih
          obtain ⟨t, ht⟩ := h1
          have : x = 1 + p * t := by omega
          rw [this]
          exact Nat.ModEq.add_left 1 (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right p t)) |>.trans
            (by simp [Nat.ModEq])
        simpa using hx1.pow j
      have hsum_mod : (∑ j ∈ Finset.range p, x ^ j) ≡ (∑ _j ∈ Finset.range p, 1) [MOD p] := by
        have : ∀ s : Finset ℕ, (∑ j ∈ s, x ^ j) ≡ (∑ _j ∈ s, 1) [MOD p] := by
          intro s
          induction s using Finset.cons_induction with
          | empty => rfl
          | cons b s hb ihs =>
            rw [Finset.sum_cons, Finset.sum_cons]
            exact (hmod b).add ihs
        exact this (Finset.range p)
      rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at hsum_mod
      exact Nat.modEq_zero_iff_dvd.mp (hsum_mod.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl))
    have hfac : x ^ p - 1 = (x - 1) * ∑ j ∈ Finset.range p, x ^ j := by
      zify [ha1, Nat.one_le_pow p x ha1]
      have := mul_geom_sum (x : ℤ) p
      linarith
    rw [hfac, pow_succ]
    exact mul_dvd_mul ih hsum_dvd

private lemma o91669_pow_sub_one_val (p d j : ℕ) (hp : p.Prime) (hd : p ∣ 2 ^ d - 1)
    (hdpos : 0 < d) (hj : 0 < j) :
    1 + j.factorization p ≤ (2 ^ (d * j) - 1).factorization p := by
  set r := j.factorization p
  obtain ⟨u, hu⟩ := Nat.ordProj_dvd j p
  have h1 : p ^ (r + 1) ∣ (2 ^ d) ^ (p ^ r) - 1 :=
    o91669_pow_sub_one_dvd_pow p (2 ^ d) r hp (Nat.one_le_pow d 2 (by norm_num)) hd
  have h2 : (2 ^ d) ^ (p ^ r) - 1 ∣ ((2 ^ d) ^ (p ^ r)) ^ u - 1 := by
    rw [← Int.natCast_dvd_natCast]
    have hge1 : 1 ≤ (2 ^ d) ^ (p ^ r) := Nat.one_le_pow _ _ (Nat.one_le_pow _ _ (by norm_num))
    have hge2 : 1 ≤ ((2 ^ d) ^ (p ^ r)) ^ u := Nat.one_le_pow _ _ hge1
    rw [Nat.cast_sub hge1, Nat.cast_sub hge2, Nat.cast_pow, Nat.cast_one]
    simpa using sub_dvd_pow_sub_pow (((2 ^ d) ^ (p ^ r) : ℕ) : ℤ) 1 u
  have heq : ((2 ^ d) ^ (p ^ r)) ^ u = 2 ^ (d * j) := by
    rw [← pow_mul, ← pow_mul, ← hu]
  rw [heq] at h2
  have hdvd : p ^ (r + 1) ∣ 2 ^ (d * j) - 1 := dvd_trans h1 h2
  have hpos : 0 < 2 ^ (d * j) - 1 := by
    have hdj : 1 ≤ d * j := Nat.mul_pos hdpos hj
    have : 2 ≤ 2 ^ (d * j) := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hdj)
    omega
  have hle := (hp.pow_dvd_iff_le_factorization hpos.ne').mp hdvd
  omega

private lemma o91669_fact_prod (t : ℕ) : t.factorial = (Finset.Icc 1 t).prod id := by
  induction t with
  | zero => simp
  | succ m ihm =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.prod_insert (by simp only [Finset.mem_Icc]; omega), id,
      Nat.factorial_succ, ihm]

private lemma o91669_fact_val_mul_sub_one (p t : ℕ) (hp : p.Prime) (ht : 1 ≤ t) :
    (p * t - 1).factorial.factorization p = (t - 1) + (t - 1).factorial.factorization p := by
  induction t with
  | zero => omega
  | succ t ih =>
    rcases Nat.eq_zero_or_pos t with rfl | htpos
    · simp only [Nat.sub_self, Nat.factorial_zero, Nat.factorization_one,
        Finsupp.coe_zero, Pi.zero_apply, add_zero]
      exact Nat.factorization_eq_zero_of_not_dvd (fun h => by
        have hle := hp.dvd_factorial.mp h
        have := hp.two_le
        omega)
    · have hih := ih htpos
      have hpt_pos : 0 < p * t := Nat.mul_pos hp.pos htpos
      have hsplit : (p * (t + 1) - 1).factorial =
          (p * t - 1).factorial * (Finset.Icc (p * t) (p * t + (p - 1))).prod id := by
        have h1 : p * (t + 1) - 1 = p * t + (p - 1) := by
          have := hp.pos; rw [mul_add, mul_one]; omega
        rw [h1]
        clear h1 hih ih
        suffices ∀ r : ℕ, (p * t + r).factorial =
            (p * t - 1).factorial * (Finset.Icc (p * t) (p * t + r)).prod id by
          exact this (p - 1)
        intro r
        induction r with
        | zero =>
          rw [add_zero, Finset.Icc_self, Finset.prod_singleton, id]
          conv_lhs => rw [show p * t = (p * t - 1) + 1 by omega]
          rw [Nat.factorial_succ, mul_comm]
          congr 1
          omega
        | succ r ihr =>
          have hIcc : Finset.Icc (p * t) (p * t + (r + 1)) =
              insert (p * t + (r + 1)) (Finset.Icc (p * t) (p * t + r)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.prod_insert (by simp only [Finset.mem_Icc]; omega), id,
            show p * t + (r + 1) = (p * t + r) + 1 by omega, Nat.factorial_succ, ihr]
          ring
      have hprod_ne : (Finset.Icc (p * t) (p * t + (p - 1))).prod id ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr fun x hx => ?_
        simp only [Finset.mem_Icc] at hx
        dsimp only [id]; omega
      have hprod_val : ((Finset.Icc (p * t) (p * t + (p - 1))).prod id).factorization p =
          1 + t.factorization p := by
        have hIcc : Finset.Icc (p * t) (p * t + (p - 1)) =
            insert (p * t) (Finset.Icc (p * t + 1) (p * t + (p - 1))) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; have := hp.pos; omega
        rw [hIcc, Finset.prod_insert (by simp only [Finset.mem_Icc]; omega), id,
          Nat.factorization_mul (mul_ne_zero hp.ne_zero htpos.ne') (by
            refine Finset.prod_ne_zero_iff.mpr fun x hx => ?_
            simp only [Finset.mem_Icc] at hx; dsimp only [id]; omega)]
        simp only [Finsupp.coe_add, Pi.add_apply]
        have hpt : (p * t).factorization p = 1 + t.factorization p := by
          rw [Nat.factorization_mul hp.ne_zero htpos.ne']
          simp [hp.factorization_self]
        have hrest : ((Finset.Icc (p * t + 1) (p * t + (p - 1))).prod id).factorization p = 0 := by
          refine Nat.factorization_eq_zero_of_not_dvd ?_
          rw [hp.prime.dvd_finsetProd_iff]
          rintro ⟨x, hx, hpx⟩
          simp only [Finset.mem_Icc, id] at hx hpx
          obtain ⟨c, rfl⟩ := hpx
          have hp_sub : p - 1 < p := by have := hp.pos; omega
          have h1 : t < c := by nlinarith
          have h2 : c < t + 1 := by nlinarith
          omega
        rw [hpt, hrest, add_zero]
      rw [hsplit, Nat.factorization_mul (Nat.factorial_ne_zero _) hprod_ne]
      simp only [Finsupp.coe_add, Pi.add_apply]
      rw [hih, hprod_val, show t + 1 - 1 = t by omega,
        show t = (t - 1) + 1 by omega, Nat.factorial_succ,
        Nat.factorization_mul (by omega) (Nat.factorial_ne_zero _)]
      simp only [Finsupp.coe_add, Pi.add_apply]
      rw [show t - 1 + 1 = t by omega]
      omega

private lemma o91669_val_two_fact_pow2_sub_one (e : ℕ) :
    (2 ^ e - 1).factorial.factorization 2 + e = 2 ^ e - 1 := by
  induction e with
  | zero => simp
  | succ e ih =>
    have hpow : 2 ^ (e + 1) = 2 * 2 ^ e := by rw [_root_.pow_succ']
    have hge : 1 ≤ 2 ^ e := Nat.one_le_pow e 2 (by norm_num)
    rw [hpow, o91669_fact_val_mul_sub_one 2 (2 ^ e) Nat.prime_two hge]
    omega

private lemma o91669_prod_val_ge (n p d t : ℕ) (hp : p.Prime) (hd : p ∣ 2 ^ d - 1)
    (hdpos : 0 < d) (hdt : d * t ≤ n - 2) :
    t + t.factorial.factorization p ≤
      ((Finset.Ico 1 (n - 1)).prod (fun k => 2 ^ k - 1)).factorization p := by
  set P := (Finset.Ico 1 (n - 1)).prod (fun k => 2 ^ k - 1)
  have hP_pos : 0 < P := by
    refine Finset.prod_pos fun k hk => ?_
    simp only [Finset.mem_Ico] at hk
    have : 2 ≤ 2 ^ k := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hk.1)
    omega
  have hsub_set : (Finset.Icc 1 t).image (fun j => d * j) ⊆ Finset.Ico 1 (n - 1) := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    simp only [Finset.mem_Icc, Finset.mem_Ico] at hj ⊢
    have h1 : 1 ≤ d * j := Nat.mul_pos hdpos (by omega)
    have h2 : d * j ≤ d * t := Nat.mul_le_mul_left d hj.2
    omega
  have hdvd_sub := Finset.prod_dvd_prod_of_subset _ _ (fun k => 2 ^ k - 1) hsub_set
  have hsub_pos : 0 < ((Finset.Icc 1 t).image (fun j => d * j)).prod (fun k => 2 ^ k - 1) := by
    refine Finset.prod_pos fun k hk => ?_
    have hk' := hsub_set hk; simp only [Finset.mem_Ico] at hk'
    have : 2 ≤ 2 ^ k := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hk'.1)
    omega
  have hle1 := (Nat.factorization_le_iff_dvd hsub_pos.ne' hP_pos.ne').mpr hdvd_sub p
  have hinj : Set.InjOn (fun j => d * j) (Finset.Icc 1 t : Set ℕ) :=
    fun j₁ _ j₂ _ heq => mul_left_cancel₀ hdpos.ne' heq
  rw [Finset.prod_image hinj] at hle1
  have hprod_val : ((Finset.Icc 1 t).prod (fun j => 2 ^ (d * j) - 1)).factorization p =
      ∑ j ∈ Finset.Icc 1 t, (2 ^ (d * j) - 1).factorization p := by
    rw [Nat.factorization_prod (fun j hj => by
      simp only [Finset.mem_Icc] at hj
      have h1 : 1 ≤ d * j := Nat.mul_pos hdpos (by omega)
      have : 2 ≤ 2 ^ (d * j) := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) h1)
      omega)]
    simp only [Finsupp.coe_finsetSum, Finset.sum_apply]
  rw [hprod_val] at hle1
  have hsum_ge : ∑ j ∈ Finset.Icc 1 t, (1 + j.factorization p) ≤
      ∑ j ∈ Finset.Icc 1 t, (2 ^ (d * j) - 1).factorization p :=
    Finset.sum_le_sum fun j hj => o91669_pow_sub_one_val p d j hp hd hdpos (by
      simp only [Finset.mem_Icc] at hj; omega)
  have htfact_val : t.factorial.factorization p = ∑ j ∈ Finset.Icc 1 t, j.factorization p := by
    rw [o91669_fact_prod t, Nat.factorization_prod (fun j hj => by
      simp only [Finset.mem_Icc] at hj; dsimp only [id]; omega)]
    simp only [Finsupp.coe_finsetSum, Finset.sum_apply, id]
  rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_one,
    show t + 1 - 1 = t by omega, ← htfact_val] at hsum_ge
  omega

private lemma o91669_order_two_props (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    let d := orderOf (2 : ZMod p)
    0 < d ∧ d ≤ p - 1 ∧ p ∣ 2 ^ d - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    rcases (by norm_num : Nat.Prime 2).eq_one_or_self_of_dvd p hd with h1 | h2'
    · exact hp.ne_one h1
    · exact hp2 h2'
  set d := orderOf (2 : ZMod p)
  have hd_dvd : d ∣ p - 1 := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one h2ne)
  have hd_pos : 0 < d := orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr
    ⟨p - 1, by have := hp.two_le; omega, ZMod.pow_card_sub_one_eq_one h2ne⟩)
  have hd_le : d ≤ p - 1 := Nat.le_of_dvd (by have := hp.two_le; omega) hd_dvd
  have hpd : p ∣ 2 ^ d - 1 := by
    have hord : (2 : ZMod p) ^ d = 1 := pow_orderOf_eq_one (2 : ZMod p)
    have h2d_ge : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by norm_num)
    have hz : ((2 ^ d - 1 : ℕ) : ZMod p) = 0 := by
      rw [Nat.cast_sub h2d_ge, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, hord, sub_self]
    exact (ZMod.natCast_eq_zero_iff _ p).mp hz
  exact ⟨hd_pos, hd_le, hpd⟩

private lemma o91669_val_two_fact_lt (m : ℕ) (hm : 1 ≤ m) :
    m.factorial.factorization 2 + 1 ≤ m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm1 : m = 1
    · subst hm1; simp
    · by_cases hev : m % 2 = 0
      · set k := m / 2
        have hk : 1 ≤ k := by omega
        have hm2k : m = 2 * k := by omega
        have hstep : m.factorial = (2 * k) * (2 * k - 1).factorial := by
          rw [hm2k]
          conv_lhs => rw [show 2 * k = (2 * k - 1) + 1 by omega]
          rw [Nat.factorial_succ]
          congr 1; omega
        rw [hstep, Nat.factorization_mul (by omega) (Nat.factorial_ne_zero _)]
        simp only [Finsupp.coe_add, Pi.add_apply]
        rw [Nat.factorization_mul (by norm_num) (by omega),
          o91669_fact_val_mul_sub_one 2 k Nat.prime_two hk]
        simp only [Finsupp.coe_add, Pi.add_apply, Nat.prime_two.factorization_self]
        have hkfact : k.factorial.factorization 2 =
            k.factorization 2 + (k - 1).factorial.factorization 2 := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega]
          rw [Nat.factorial_succ, Nat.factorization_mul (by omega) (Nat.factorial_ne_zero _)]
          simp only [Finsupp.coe_add, Pi.add_apply, show k - 1 + 1 = k by omega]
        have hih := ih k (by omega) hk
        omega
      · have hprev : m.factorial.factorization 2 = (m - 1).factorial.factorization 2 := by
          conv_lhs => rw [show m = (m - 1) + 1 by omega]
          rw [Nat.factorial_succ, Nat.factorization_mul (by omega) (Nat.factorial_ne_zero _)]
          simp only [Finsupp.coe_add, Pi.add_apply, show m - 1 + 1 = m by omega]
          have hodd : m.factorization 2 = 0 :=
            Nat.factorization_eq_zero_of_not_dvd (by omega)
          omega
        have hih := ih (m - 1) (by omega) (by omega)
        omega

private lemma o91669_a_eq_div (m : ℕ) (hm : 1 ≤ m) :
    a m = (2 ^ (m - 1) * (Finset.Ico 1 m).prod (fun k => 2 ^ k - 1)) / m.factorial := by
  have hm0 : m ≠ 0 := by omega
  change (if m = 0 then 0 else (2 ^ m.pred * (Finset.Ico 1 m).prod (fun k => 2 ^ k - 1)) / m.factorial) = _
  rw [if_neg hm0]
  rfl

theorem prime_and_primitive_root_of_dvd (n : ℕ) (hn : n > 2) : n ∣ (a (n - 1) + 2 ^ (n - 2)) →
    Nat.Prime n ∧ IsPrimitiveRoot (2 : ZMod n) (Nat.totient n) := by
  intro hdvd_main
  have ha_def : a (n - 1) =
      (2 ^ (n - 2) * (Finset.Ico 1 (n - 1)).prod (fun k => 2 ^ k - 1)) / (n - 1).factorial := by
    have h := o91669_a_eq_div (n - 1) (by omega)
    rw [show n - 1 - 1 = n - 2 by omega] at h
    exact h
  set P := (Finset.Ico 1 (n - 1)).prod (fun k => 2 ^ k - 1)
  have hP_pos : 0 < P := by
    refine Finset.prod_pos fun k hk => ?_
    simp only [Finset.mem_Ico] at hk
    have : 2 ≤ 2 ^ k := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hk.1)
    omega
  have hnum_ne : 2 ^ (n - 2) * P ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) hP_pos.ne'
  have hfact_ne : (n - 1).factorial ≠ 0 := Nat.factorial_ne_zero _
  have hdiv_exact : (n - 1).factorial ∣ 2 ^ (n - 2) * P := by
    rw [← Nat.factorization_le_iff_dvd hfact_ne hnum_ne]
    intro q
    by_cases hq : q.Prime
    · by_cases hq2 : q = 2
      · subst hq2
        rw [Nat.factorization_mul (pow_ne_zero _ (by norm_num)) hP_pos.ne']
        simp only [Finsupp.coe_add, Pi.add_apply, Nat.Prime.factorization_pow Nat.prime_two,
          Finsupp.single_eq_same]
        have hlt := o91669_val_two_fact_lt (n - 1) (by omega)
        omega
      · obtain ⟨hdq_pos, hdq_le, hqd⟩ := o91669_order_two_props q hq hq2
        set dq := orderOf (2 : ZMod q)
        set M := (n - 1) / q
        rcases Nat.eq_zero_or_pos M with hM0 | hMpos
        · have hlt : n - 1 < q := by
            by_contra hge
            have : 1 ≤ (n - 1) / q := (Nat.le_div_iff_mul_le hq.pos).mpr (by omega)
            omega
          have h0 : (n - 1).factorial.factorization q = 0 :=
            Nat.factorization_eq_zero_of_not_dvd (fun h => by
              have := hq.dvd_factorial.mp h; omega)
          omega
        · have hfact_q : (n - 1).factorial.factorization q = M + M.factorial.factorization q := by
            have hdiv_le : q * M ≤ n - 1 := Nat.mul_div_le (n - 1) q
            have hdiv_lt : n - 1 < q * (M + 1) := by
              have h := Nat.lt_div_mul_add hq.pos (a := n - 1)
              change n - 1 < M * q + q at h
              nlinarith
            have hsplit : (q * (M + 1) - 1).factorial =
                (n - 1).factorial * (Finset.Icc n (q * (M + 1) - 1)).prod id := by
              suffices ∀ k : ℕ, n - 1 ≤ k → k.factorial =
                  (n - 1).factorial * (Finset.Icc n k).prod id by
                exact this (q * (M + 1) - 1) (by omega)
              intro k hk
              induction k with
              | zero => omega
              | succ k ihk =>
                by_cases hkeq : k + 1 = n - 1
                · rw [hkeq, Finset.Icc_eq_empty (by omega), Finset.prod_empty, mul_one]
                · have hIcc : Finset.Icc n (k + 1) = insert (k + 1) (Finset.Icc n k) := by
                    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                  rw [hIcc, Finset.prod_insert (by simp only [Finset.mem_Icc]; omega), id,
                    Nat.factorial_succ, ihk (by omega)]
                  ring
            have hprod_ne : (Finset.Icc n (q * (M + 1) - 1)).prod id ≠ 0 := by
              refine Finset.prod_ne_zero_iff.mpr fun x hx => ?_
              simp only [Finset.mem_Icc] at hx; dsimp only [id]; omega
            have hprod0 : ((Finset.Icc n (q * (M + 1) - 1)).prod id).factorization q = 0 := by
              refine Nat.factorization_eq_zero_of_not_dvd ?_
              rw [hq.prime.dvd_finsetProd_iff]
              rintro ⟨x, hx, ⟨c, rfl⟩⟩
              simp only [Finset.mem_Icc] at hx
              have h1a : q * M < q * c := by omega
              have h1 : M < c := by nlinarith
              have h2a : q * c < q * (M + 1) := by have := hq.pos; omega
              have h2 : c < M + 1 := by nlinarith
              omega
            have hsame : (q * (M + 1) - 1).factorial.factorization q = (n - 1).factorial.factorization q := by
              rw [hsplit, Nat.factorization_mul hfact_ne hprod_ne]
              simp only [Finsupp.coe_add, Pi.add_apply, hprod0, add_zero]
            rw [← hsame, o91669_fact_val_mul_sub_one q (M + 1) hq (by omega),
              show M + 1 - 1 = M by omega]
          have hdM_le : dq * M ≤ n - 2 := by
            have h1 : dq * M ≤ (q - 1) * M := Nat.mul_le_mul_right M hdq_le
            have h2 : (q - 1) * M + M = q * M := by zify [hq.one_lt.le]; ring
            have h3 : q * M ≤ n - 1 := Nat.mul_div_le (n - 1) q
            omega
          have hPq : M + M.factorial.factorization q ≤ P.factorization q :=
            o91669_prod_val_ge n q dq M hq hqd hdq_pos hdM_le
          rw [Nat.factorization_mul (pow_ne_zero _ (by norm_num)) hP_pos.ne']
          simp only [Finsupp.coe_add, Pi.add_apply]
          omega
    · simp [Nat.factorization_eq_zero_of_not_prime _ hq]
  have ha_pos : 0 < a (n - 1) := by
    rw [ha_def]
    exact Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hnum_ne) hdiv_exact) (Nat.factorial_pos _)
  have hmul_eq : (n - 1).factorial * a (n - 1) = 2 ^ (n - 2) * P := by
    rw [ha_def]; exact Nat.mul_div_cancel' hdiv_exact
  have hno_odd_comp : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ n → n = p := by
    intro p hp hp2 hpn
    by_contra hne
    obtain ⟨t, ht⟩ := hpn
    have ht2 : 2 ≤ t := by
      by_contra hlt
      rcases Nat.eq_zero_or_pos t with rfl | ht1
      · rw [mul_zero] at ht; omega
      · have : t = 1 := by omega
        rw [this, mul_one] at ht; exact hne ht
    obtain ⟨hd_pos, hd_le, hpd⟩ := o91669_order_two_props p hp hp2
    set d := orderOf (2 : ZMod p)
    have hdt_le : d * t ≤ n - 2 := by
      have : d * t ≤ (p - 1) * t := Nat.mul_le_mul_right t hd_le
      have hmul : (p - 1) * t + t = p * t := by zify [hp.one_lt.le]; ring
      omega
    have hP_val_ge : t + t.factorial.factorization p ≤ P.factorization p :=
      o91669_prod_val_ge n p d t hp hpd hd_pos hdt_le
    have hfact_val : (n - 1).factorial.factorization p = (t - 1) + (t - 1).factorial.factorization p := by
      rw [ht]; exact o91669_fact_val_mul_sub_one p t hp (by omega)
    have htfact_mono : (t - 1).factorial.factorization p ≤ t.factorial.factorization p :=
      (Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)).mpr
        (Nat.factorial_dvd_factorial (by omega)) p
    have hfac_eq := congrArg (fun x => x.factorization p) hmul_eq
    rw [Nat.factorization_mul hfact_ne ha_pos.ne',
      Nat.factorization_mul (pow_ne_zero _ (by norm_num)) hP_pos.ne'] at hfac_eq
    simp only [Finsupp.coe_add, Pi.add_apply] at hfac_eq
    have hp_dvd_a : p ∣ a (n - 1) := (hp.dvd_iff_one_le_factorization ha_pos.ne').mpr (by omega)
    have hp_dvd_sum : p ∣ a (n - 1) + 2 ^ (n - 2) := dvd_trans ⟨t, ht⟩ hdvd_main
    have hp_dvd_2 : p ∣ 2 := hp.dvd_of_dvd_pow ((Nat.dvd_add_right hp_dvd_a).mp hp_dvd_sum)
    rcases (by norm_num : Nat.Prime 2).eq_one_or_self_of_dvd p hp_dvd_2 with h1 | h2'
    · exact hp.ne_one h1
    · exact hp2 h2'
  have hn_prime : n.Prime := by
    by_cases hodd_fac : ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ∣ n
    · obtain ⟨p, hp, hp2, hpn⟩ := hodd_fac
      rw [hno_odd_comp p hp hp2 hpn]; exact hp
    · exfalso
      push Not at hodd_fac
      set e := n.factorization 2
      have hn_eq : n = 2 ^ e := by
        obtain ⟨u, hu⟩ := Nat.ordProj_dvd n 2
        have hu1 : u = 1 := by
          by_contra hne
          have hu_pos : 0 < u := by
            rcases Nat.eq_zero_or_pos u with rfl | hpos
            · rw [mul_zero] at hu; omega
            · exact hpos
          obtain ⟨q, hq, hqu⟩ := Nat.exists_prime_and_dvd hne
          have hqn : q ∣ n := dvd_trans hqu ⟨2 ^ e, by rw [mul_comm, hu]⟩
          have hq2 : q = 2 := by
            by_contra hne2; exact hodd_fac q hq hne2 hqn
          subst hq2
          have h2e1 : 2 ^ (e + 1) ∣ n := by
            rw [hu, pow_succ]; exact mul_dvd_mul_left (2 ^ e) hqu
          have hle := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp h2e1
          omega
        rw [hu, hu1, mul_one]
      have he2 : 2 ≤ e := by
        by_contra hlt
        have : e = 0 ∨ e = 1 := by omega
        rcases this with h0 | h1
        · rw [h0, pow_zero] at hn_eq; omega
        · rw [h1, pow_one] at hn_eq; omega
      have hP_odd : P.factorization 2 = 0 := by
        refine Nat.factorization_eq_zero_of_not_dvd ?_
        rw [Nat.prime_two.prime.dvd_finsetProd_iff]
        rintro ⟨k, hk, h2k⟩
        simp only [Finset.mem_Ico] at hk
        have h2dvd : 2 ∣ 2 ^ k := dvd_pow_self 2 (by omega)
        have hge : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
        omega
      have hfact2 : (n - 1).factorial.factorization 2 + e = n - 1 := by
        rw [hn_eq]; exact o91669_val_two_fact_pow2_sub_one e
      have ha_v2 : (a (n - 1)).factorization 2 = e - 1 := by
        have hfac_eq := congrArg (fun x => x.factorization 2) hmul_eq
        rw [Nat.factorization_mul hfact_ne ha_pos.ne',
          Nat.factorization_mul (pow_ne_zero _ (by norm_num)) hP_pos.ne'] at hfac_eq
        simp only [Finsupp.coe_add, Pi.add_apply, Nat.Prime.factorization_pow Nat.prime_two,
          Finsupp.single_eq_same, hP_odd, add_zero] at hfac_eq
        omega
      have he_le : e ≤ n - 2 := by
        rw [hn_eq]
        have h1 : ∀ k : ℕ, 2 ≤ k → k + 2 ≤ 2 ^ k := by
          intro k hk
          induction k with
          | zero => omega
          | succ k ihk =>
            by_cases hk1 : k = 1
            · subst hk1; norm_num
            · have := ihk (by omega)
              rw [_root_.pow_succ']; omega
        have := h1 e he2
        omega
      have h2e_pow : 2 ^ e ∣ 2 ^ (n - 2) := Nat.pow_dvd_pow 2 he_le
      have h2e_sum : 2 ^ e ∣ a (n - 1) + 2 ^ (n - 2) := by rw [← hn_eq]; exact hdvd_main
      have h2e_a : 2 ^ e ∣ a (n - 1) := (Nat.dvd_add_left h2e_pow).mp h2e_sum
      have hle_a := (Nat.prime_two.pow_dvd_iff_le_factorization ha_pos.ne').mp h2e_a
      omega
  refine ⟨hn_prime, ?_⟩
  have hn_odd : n ≠ 2 := by omega
  have : Fact n.Prime := ⟨hn_prime⟩
  rw [Nat.totient_prime hn_prime, IsPrimitiveRoot.iff_orderOf]
  obtain ⟨hd_pos, hd_le, hnd⟩ := o91669_order_two_props n hn_prime hn_odd
  set d := orderOf (2 : ZMod n)
  by_contra hne
  have hd_lt : d < n - 1 := by omega
  have hd_mem : d ∈ Finset.Ico 1 (n - 1) := Finset.mem_Ico.mpr ⟨hd_pos, hd_lt⟩
  have hn_dvd_P : n ∣ P := dvd_trans hnd (Finset.dvd_prod_of_mem (fun k => 2 ^ k - 1) hd_mem)
  have hn_ndvd_fact : ¬ n ∣ (n - 1).factorial := fun h => by
    have := hn_prime.dvd_factorial.mp h; omega
  have hn_dvd_mul : n ∣ (n - 1).factorial * a (n - 1) := by
    rw [hmul_eq]; exact dvd_mul_of_dvd_right hn_dvd_P _
  have hn_dvd_a : n ∣ a (n - 1) := (hn_prime.dvd_mul.mp hn_dvd_mul).resolve_left hn_ndvd_fact
  have hn_dvd_2 : n ∣ 2 := hn_prime.dvd_of_dvd_pow ((Nat.dvd_add_right hn_dvd_a).mp hdvd_main)
  rcases (by norm_num : Nat.Prime 2).eq_one_or_self_of_dvd n hn_dvd_2 with h1 | h2'
  · exact hn_prime.ne_one h1
  · exact hn_odd h2'

end OpenProofs.OeisA91669
