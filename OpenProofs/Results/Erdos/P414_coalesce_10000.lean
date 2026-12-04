import FormalConjectures.ErdosProblems.«414»

/-!
# Erdős Problem 414: Kernel-Checked Coalescence Frontier `N = 10000` (tier b)

Reference: `OpenProofs.Statements.Erdos414Frontier.coalesce_10000`.

Proof idea:
1. For every `1 ≤ k < 10000`, every divisor `d ∣ k` satisfies `d ≤ 100 ∨ k / d ≤ 100`, so
   `τ(k) ≤ 200`. Thus any `k ∈ [1, 9799]` steps strictly upward into `(k, 10000]`, reducing
   all of `[1, 10000]` by strong downward induction to the 200-element frontier band `[9800, 10000]`.
2. Compute `τ(n)` for `1 ≤ n < 109^2 = 11881` via `List.foldl` over the 28 primes `≤ 107`,
   build the shifted 1320-bit spine mask of the forward orbit of `1` inside `[9800, 11119]`
   (chunked `40 × 30 = 1200`), and certify in a single 1320-step downward sweep (`40 × 33`) on a
   1320-bit `Nat` mask that every `k ∈ [9800, 10000]` reaches the orbit of `1` by `11119`.
-/

namespace OpenProofs.Erdos414Frontier

private lemma e414_card_divisors_le_200 {k : ℕ} (h1 : 1 ≤ k) (hk : k < 10000) :
    k.divisors.card ≤ 200 := by
  have hsub : k.divisors ⊆ Finset.Icc 1 100 ∪ (Finset.Icc 1 100).image (fun d => k / d) := by
    intro d hd
    rw [Nat.mem_divisors] at hd
    have hdpos : 1 ≤ d := Nat.pos_of_dvd_of_pos hd.1 (by omega)
    rw [Finset.mem_union]
    by_cases hle : d ≤ 100
    · exact Or.inl (Finset.mem_Icc.mpr ⟨hdpos, hle⟩)
    · right
      rw [Finset.mem_image]
      refine ⟨k / d, Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
      · exact Nat.div_pos (Nat.le_of_dvd (by omega) hd.1) (by omega)
      · have hmul : d * (k / d) = k := Nat.mul_div_cancel' hd.1
        by_contra hgt; push_neg at hgt
        have : 100 * 100 ≤ d * (k / d) := Nat.mul_le_mul (by omega) (by omega)
        omega
      · exact Nat.div_div_self hd.1 (by omega)
  calc k.divisors.card
      ≤ (Finset.Icc 1 100 ∪ (Finset.Icc 1 100).image (fun d => k / d)).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.Icc 1 100).card + ((Finset.Icc 1 100).image (fun d => k / d)).card :=
        Finset.card_union_le _ _
    _ ≤ (Finset.Icc 1 100).card + (Finset.Icc 1 100).card :=
        Nat.add_le_add_left Finset.card_image_le _
    _ = 200 := by decide

private lemma e414_card_divisors_mul_of_coprime {a b : ℕ} (hab : Nat.Coprime a b)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * b).divisors.card = a.divisors.card * b.divisors.card := by
  have hne : a * b ≠ 0 := mul_ne_zero ha hb
  rw [← Finset.card_product]
  symm
  refine Finset.card_bij (fun p _ => p.1 * p.2) ?_ ?_ ?_
  · rintro ⟨d1, d2⟩ hp
    rw [Finset.mem_product, Nat.mem_divisors, Nat.mem_divisors] at hp
    exact Nat.mem_divisors.mpr ⟨mul_dvd_mul hp.1.1 hp.2.1, hne⟩
  · rintro ⟨d1, d2⟩ hp ⟨e1, e2⟩ hq hmul
    rw [Finset.mem_product, Nat.mem_divisors, Nat.mem_divisors] at hp hq
    have hcop1 : Nat.Coprime d1 e2 := hab.coprime_dvd_left hp.1.1 |>.coprime_dvd_right hq.2.1
    have hcop2 : Nat.Coprime e1 d2 := hab.coprime_dvd_left hq.1.1 |>.coprime_dvd_right hp.2.1
    have hd1e1 : d1 ∣ e1 := hcop1.dvd_of_dvd_mul_right ⟨d2, hmul.symm⟩
    have he1d1 : e1 ∣ d1 := hcop2.dvd_of_dvd_mul_right ⟨e2, hmul⟩
    have h1 : d1 = e1 := Nat.dvd_antisymm hd1e1 he1d1
    have hd1pos : 0 < d1 := Nat.pos_of_dvd_of_pos hp.1.1 (Nat.pos_of_ne_zero ha)
    have h2 : d2 = e2 := Nat.eq_of_mul_eq_mul_left hd1pos (h1 ▸ hmul)
    exact Prod.ext h1 h2
  · intro d hd
    rw [Nat.mem_divisors] at hd
    let d1 := Nat.gcd d a
    let d2 := Nat.gcd d b
    have hd1a : d1 ∣ a := Nat.gcd_dvd_right d a
    have hd2b : d2 ∣ b := Nat.gcd_dvd_right d b
    have hd1d : d1 ∣ d := Nat.gcd_dvd_left d a
    have hd2d : d2 ∣ d := Nat.gcd_dvd_left d b
    have hcop12 : Nat.Coprime d1 d2 := hab.coprime_dvd_left hd1a |>.coprime_dvd_right hd2b
    have hmul_dvd : d1 * d2 ∣ d := hcop12.mul_dvd_of_dvd_of_dvd hd1d hd2d
    have hd_dvd_mul : d ∣ d1 * d2 := by
      have hdiv : d / d1 ∣ b := by
        have hcop_q : Nat.Coprime (d / d1) (a / d1) :=
          Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right d (Nat.pos_of_ne_zero ha))
        have hmul_eq : d1 * (d / d1) ∣ d1 * ((a / d1) * b) := by
          rw [Nat.mul_div_cancel' hd1d, ← mul_assoc, Nat.mul_div_cancel' hd1a]
          exact hd.1
        have hpos1 : 0 < d1 := Nat.gcd_pos_of_pos_right d (Nat.pos_of_ne_zero ha)
        have hq : d / d1 ∣ (a / d1) * b := (mul_dvd_mul_iff_left hpos1.ne').mp hmul_eq
        exact hcop_q.dvd_of_dvd_mul_left hq
      have hdiv_d : d / d1 ∣ d := Nat.div_dvd_of_dvd hd1d
      have hdiv_d2 : d / d1 ∣ d2 := Nat.dvd_gcd hdiv_d hdiv
      have := mul_dvd_mul_left d1 hdiv_d2
      rwa [Nat.mul_div_cancel' hd1d] at this
    exact ⟨(d1, d2), Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hd1a, ha⟩,
      Nat.mem_divisors.mpr ⟨hd2b, hb⟩⟩, Nat.dvd_antisymm hmul_dvd hd_dvd_mul⟩

private lemma e414_card_divisors_prime_pow {p : ℕ} (hp : Nat.Prime p) (e : ℕ) :
    (p ^ e).divisors.card = e + 1 := by
  rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]

private def e414_primes107 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
   73, 79, 83, 89, 97, 101, 103, 107]

private lemma e414_primes107_prime : ∀ p ∈ e414_primes107, Nat.Prime p := by decide

private lemma e414_primes107_complete (q : ℕ) (hq : Nat.Prime q) (hlt : q < 109) :
    q ∈ e414_primes107 := by
  have hall : ∀ x : Fin 109, Nat.Prime x.1 → x.1 ∈ e414_primes107 := by decide
  exact hall ⟨q, hlt⟩ hq

private def e414_stripStep (p : ℕ) : ℕ × ℕ → ℕ × ℕ
  | (r, e) => if r % p = 0 then (r / p, e + 1) else (r, e)

private def e414_stripPrime (p fuel rem e : ℕ) : ℕ × ℕ :=
  Nat.iterate (e414_stripStep p) fuel (rem, e)

private lemma e414_stripPrime_spec (p : ℕ) (hp : 2 ≤ p) (fuel : ℕ) :
    ∀ rem e, rem < 2 ^ fuel → 1 ≤ rem →
      let res := e414_stripPrime p fuel rem e
      1 ≤ res.1 ∧ ¬ p ∣ res.1 ∧ p ^ e * rem = p ^ res.2 * res.1 := by
  induction fuel with
  | zero => intro rem _ hlt hge; simp at hlt; omega
  | succ fuel ih =>
      intro rem e hlt hge
      have hstep : e414_stripPrime p (fuel + 1) rem e =
          e414_stripPrime p fuel (e414_stripStep p (rem, e)).1 (e414_stripStep p (rem, e)).2 := by
        unfold e414_stripPrime; rw [Function.iterate_succ_apply]
      rw [hstep]
      dsimp only [e414_stripStep]
      split_ifs with hmod
      · have hdvd : p ∣ rem := Nat.dvd_of_mod_eq_zero hmod
        have hrem_eq : p * (rem / p) = rem := Nat.mul_div_cancel' hdvd
        have hq_ge : 1 ≤ rem / p := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) (by omega)
        have hq_lt : rem / p < 2 ^ fuel := by
          have h2le : 2 * (rem / p) ≤ p * (rem / p) := Nat.mul_le_mul_right _ hp
          rw [hrem_eq] at h2le; rw [pow_succ'] at hlt; omega
        have hres := ih (rem / p) (e + 1) hq_lt hq_ge
        refine ⟨hres.1, hres.2.1, ?_⟩
        calc p ^ e * rem = p ^ e * (p * (rem / p)) := by rw [hrem_eq]
          _ = p ^ (e + 1) * (rem / p) := by rw [pow_succ]; ring
          _ = p ^ (e414_stripPrime p fuel (rem / p) (e + 1)).2 *
                (e414_stripPrime p fuel (rem / p) (e + 1)).1 := hres.2.2
      · have hfix : ∀ k, Nat.iterate (e414_stripStep p) k (rem, e) = (rem, e) := by
          intro k
          induction k with
          | zero => rfl
          | succ k ihk => rw [Function.iterate_succ_apply', ihk]; simp [e414_stripStep, hmod]
        have heq : e414_stripPrime p fuel rem e = (rem, e) := hfix fuel
        rw [heq]; exact ⟨hge, fun hd => hmod (Nat.mod_eq_zero_of_dvd hd), rfl⟩

private def e414_tauStep : ℕ × ℕ → ℕ → ℕ × ℕ
  | (r, a), p =>
    if p * p > r then (r, a)
    else if r % p = 0 then
      match e414_stripPrime p 14 (r / p) 1 with
      | (r', e) => (r', a * (e + 1))
    else (r, a)

private lemma e414_tauStep_spec (p : ℕ) (hp : Nat.Prime p) (rem acc : ℕ)
    (h1 : 1 ≤ rem) (hlt : rem < 11881) :
    let st1 := e414_tauStep (rem, acc) p
    1 ≤ st1.1 ∧ st1.1 ≤ rem ∧ st1.1 ∣ rem ∧
    st1.2 * st1.1.divisors.card = acc * rem.divisors.card ∧
    (p * p ≤ st1.1 → ¬ p ∣ st1.1) := by
  dsimp only [e414_tauStep]
  split_ifs with hgt hmod
  · exact ⟨h1, le_refl _, dvd_refl _, rfl, fun hle => by omega⟩
  · have hdvd : p ∣ rem := Nat.dvd_of_mod_eq_zero hmod
    have hrem_eq : p * (rem / p) = rem := Nat.mul_div_cancel' hdvd
    have hq_ge : 1 ≤ rem / p := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hp.pos
    have hq_lt : rem / p < 2 ^ 14 := by
      have hle : rem / p ≤ rem := Nat.div_le_self rem p
      have hpow : 11881 ≤ 2 ^ 14 := by norm_num
      omega
    have hsp := e414_stripPrime_spec p hp.two_le 14 (rem / p) 1 hq_lt hq_ge
    generalize e414_stripPrime p 14 (rem / p) 1 = res at hsp ⊢
    rcases res with ⟨r', e⟩
    obtain ⟨hr1, hr_ndvd, hr_eq⟩ := hsp
    have hfac : rem = p ^ e * r' := by rw [pow_one, hrem_eq] at hr_eq; exact hr_eq
    have hcop : Nat.Coprime (p ^ e) r' := (hp.coprime_iff_not_dvd.mpr hr_ndvd).pow_left e
    have hle_rem : r' ≤ rem := by rw [hfac]; exact Nat.le_mul_of_pos_left _ (pow_pos hp.pos _)
    refine ⟨hr1, hle_rem, ⟨p ^ e, by rw [mul_comm, ← hfac]⟩, ?_, fun _ => hr_ndvd⟩
    rw [hfac, e414_card_divisors_mul_of_coprime hcop (pow_ne_zero _ hp.ne_zero) (by omega),
      e414_card_divisors_prime_pow hp, mul_assoc]
  · exact ⟨h1, le_refl _, dvd_refl _, rfl, fun _ hd => hmod (Nat.mod_eq_zero_of_dvd hd)⟩

private lemma e414_foldl_tauStep (ps : List ℕ) (hps : ∀ p ∈ ps, Nat.Prime p) :
    ∀ rem acc, 1 ≤ rem → rem < 11881 →
      let st := ps.foldl e414_tauStep (rem, acc)
      1 ≤ st.1 ∧ st.1 ≤ rem ∧ st.1 ∣ rem ∧
      st.2 * st.1.divisors.card = acc * rem.divisors.card ∧
      ∀ p ∈ ps, p * p ≤ st.1 → ¬ p ∣ st.1 := by
  induction ps with
  | nil => intro rem acc h1 _; exact ⟨h1, le_refl _, dvd_refl _, rfl, fun _ hp => nomatch hp⟩
  | cons p ps ih =>
      intro rem acc h1 hlt
      have hp : Nat.Prime p := hps p (List.mem_cons_self ..)
      have hps' : ∀ q ∈ ps, Nat.Prime q := fun q hq => hps q (List.mem_cons_of_mem _ hq)
      simp only [List.foldl_cons]
      have hstep := e414_tauStep_spec p hp rem acc h1 hlt
      generalize e414_tauStep (rem, acc) p = st1 at hstep ⊢
      obtain ⟨hs1, hs_le, hs_dvd, hs_card, hs_ndvd⟩ := hstep
      have hfin := ih hps' st1.1 st1.2 hs1 (lt_of_le_of_lt hs_le hlt)
      obtain ⟨hf1, hf_le, hf_dvd, hf_card, hf_ndvd⟩ := hfin
      refine ⟨hf1, le_trans hf_le hs_le, dvd_trans hf_dvd hs_dvd, hf_card.trans hs_card, ?_⟩
      intro q hq hqsq
      rcases List.mem_cons.mp hq with rfl | hqps
      · intro hpdvd; exact hs_ndvd (le_trans hqsq hf_le) (dvd_trans hpdvd hf_dvd)
      · exact hf_ndvd q hqps hqsq

private def e414_fastTau (n : ℕ) : ℕ :=
  match e414_primes107.foldl e414_tauStep (n, 1) with
  | (r, a) => if r > 1 then a * 2 else a

private lemma e414_fastTau_eq (n : ℕ) (h1 : 1 ≤ n) (hlt : n < 11881) :
    e414_fastTau n = n.divisors.card := by
  have hf := e414_foldl_tauStep e414_primes107 e414_primes107_prime n 1 h1 hlt
  unfold e414_fastTau
  generalize e414_primes107.foldl e414_tauStep (n, 1) = st at hf ⊢
  rcases st with ⟨r, a⟩
  obtain ⟨hst1, hst_le, _, hst_card, hst_ndvd⟩ := hf
  dsimp only at hst1 hst_le hst_card hst_ndvd ⊢
  split_ifs with hgt
  · have hpr : Nat.Prime r := by
      by_contra hnp
      have hm_pr : Nat.Prime r.minFac := Nat.minFac_prime (by omega)
      have hm_dvd : r.minFac ∣ r := Nat.minFac_dvd r
      have hm_sq : r.minFac * r.minFac ≤ r := by
        simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
      have hm_lt : r.minFac < 109 := by
        by_contra hge; push_neg at hge
        have : 109 * 109 ≤ r.minFac * r.minFac := Nat.mul_le_mul hge hge
        omega
      exact hst_ndvd _ (e414_primes107_complete _ hm_pr hm_lt) hm_sq hm_dvd
    have hcard : r.divisors.card = 2 := by
      rw [Nat.Prime.divisors hpr, Finset.card_pair hpr.ne_one.symm]
    rw [hcard, one_mul] at hst_card; exact hst_card
  · have hr1 : r = 1 := by omega
    rw [hr1] at hst_card; simpa using hst_card

private lemma e414_testBit_lor_shift (mask x k : ℕ) :
    (mask ||| (1 <<< x)).testBit k = true ↔ mask.testBit k = true ∨ k = x := by
  rw [Nat.testBit_lor, Bool.or_eq_true, Nat.testBit_shiftLeft, Bool.and_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro (h | ⟨hxk, h1⟩)
    · exact Or.inl h
    · right
      have hsub : k - x = 0 := by
        cases hdiff : k - x with
        | zero => rfl
        | succ d =>
            rw [hdiff] at h1
            have hdiv : 1 / 2 ^ (d + 1) = 0 := by
              apply Nat.div_eq_of_lt
              have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 1 ≤ d + 1)
              omega
            simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv] at h1
      omega
  · rintro (h | rfl)
    · exact Or.inl h
    · exact Or.inr ⟨le_refl _, by simp⟩

private def e414_spineStep (base bound : ℕ) : ℕ × ℕ → ℕ × ℕ
  | (x, mask) =>
    if x ≤ bound then
      let mask' := if base ≤ x then mask ||| (1 <<< (x - base)) else mask
      (x + e414_fastTau x, mask')
    else (x, mask)

private def e414_buildSpineBand (base bound inner outer : ℕ) : ℕ :=
  (Nat.iterate (Nat.iterate (e414_spineStep base bound) inner) outer (1, 0)).2

private lemma e414_buildSpine_inv (base bound : ℕ) (hb : bound < 11881) (fuel : ℕ) :
    let st := Nat.iterate (e414_spineStep base bound) fuel (1, 0)
    1 ≤ st.1 ∧ (∃ j0, Erdos414.h^[j0] 1 = st.1) ∧
    (∀ d, st.2.testBit d = true → ∃ j, Erdos414.h^[j] 1 = base + d) := by
  induction fuel with
  | zero => exact ⟨le_refl 1, ⟨0, rfl⟩, fun _ hk => by simp at hk⟩
  | succ fuel ih =>
      have hstep : Nat.iterate (e414_spineStep base bound) (fuel + 1) (1, 0) =
          e414_spineStep base bound (Nat.iterate (e414_spineStep base bound) fuel (1, 0)) :=
        Function.iterate_succ_apply' (e414_spineStep base bound) fuel (1, 0)
      dsimp only at ih ⊢
      rw [hstep]
      generalize Nat.iterate (e414_spineStep base bound) fuel (1, 0) = st at ih ⊢
      rcases st with ⟨x, mask⟩
      obtain ⟨hx1, ⟨j0, hj0⟩, hinv⟩ := ih
      dsimp only [e414_spineStep]
      split_ifs with hle hge
      · have hft : e414_fastTau x = x.divisors.card := e414_fastTau_eq x hx1 (by omega)
        have hnext : Erdos414.h^[j0 + 1] 1 = x + e414_fastTau x := by
          rw [Function.iterate_succ_apply', hj0, hft]; rfl
        refine ⟨by omega, ⟨j0 + 1, hnext⟩, fun d hd => ?_⟩
        rcases (e414_testBit_lor_shift mask (x - base) d).mp hd with h1 | rfl
        · exact hinv d h1
        · exact ⟨j0, by rw [hj0]; omega⟩
      · have hft : e414_fastTau x = x.divisors.card := e414_fastTau_eq x hx1 (by omega)
        have hnext : Erdos414.h^[j0 + 1] 1 = x + e414_fastTau x := by
          rw [Function.iterate_succ_apply', hj0, hft]; rfl
        exact ⟨by omega, ⟨j0 + 1, hnext⟩, hinv⟩
      · exact ⟨hx1, ⟨j0, hj0⟩, hinv⟩

private def e414_Reaches1 (x : ℕ) : Prop :=
  ∃ i j, Erdos414.h^[i] x = Erdos414.h^[j] 1

private def e414_downStep (base bound target spineMask : ℕ) : ℕ × ℕ × Bool → ℕ × ℕ × Bool
  | (k, rmask, good) =>
    if !good then (0, rmask, false)
    else if k < base then (0, rmask, true)
    else
      let d := k - base
      let ok :=
        if spineMask.testBit d then true
        else
          let nxt := k + e414_fastTau k
          decide (nxt ≤ bound) && rmask.testBit (nxt - base)
      if ok then (k - 1, rmask ||| (1 <<< d), true)
      else if k ≤ target then (0, rmask, false)
      else (k - 1, rmask, true)

private def e414_checkBand (base bound target spineMask inner outer : ℕ) : Bool :=
  (Nat.iterate (Nat.iterate (e414_downStep base bound target spineMask) inner) outer
    (bound, 0, true)).2.2

private lemma e414_checkBand_inv (base bound target spineMask : ℕ)
    (h1base : 1 ≤ base) (hbt : base ≤ target) (htb : target ≤ bound) (hb : bound < 11881)
    (hspine : ∀ d, spineMask.testBit d = true → ∃ j, Erdos414.h^[j] 1 = base + d)
    (steps : ℕ) (hs : steps ≤ bound + 1 - base) :
    let st := Nat.iterate (e414_downStep base bound target spineMask) steps (bound, 0, true)
    st.2.2 = true →
      st.1 = bound - steps ∧
      (∀ d, st.2.1.testBit d = true → e414_Reaches1 (base + d)) ∧
      (∀ k, bound - steps < k → base ≤ k → k ≤ target → e414_Reaches1 k) := by
  dsimp only
  induction steps with
  | zero =>
      intro _
      simp only [Function.iterate_zero, id_eq]
      exact ⟨by omega, fun _ hx => by simp at hx, fun k hk1 _ hk2 => by omega⟩
  | succ steps ih =>
      have hstep : Nat.iterate (e414_downStep base bound target spineMask) (steps + 1)
          (bound, 0, true) =
          e414_downStep base bound target spineMask
            (Nat.iterate (e414_downStep base bound target spineMask) steps (bound, 0, true)) :=
        Function.iterate_succ_apply' (e414_downStep base bound target spineMask) steps
          (bound, 0, true)
      rw [hstep]
      generalize Nat.iterate (e414_downStep base bound target spineMask) steps (bound, 0, true) = st
        at ih ⊢
      rcases st with ⟨cur, rmask, good⟩
      intro hgood
      have hgood_prev : good = true := by
        cases good
        · simp [e414_downStep] at hgood
        · rfl
      subst hgood_prev
      obtain ⟨hcur_eq, hinv, hreach⟩ := ih (by omega) rfl
      have hcur_ge : base ≤ cur := by omega
      have hcur_not_lt : ¬ cur < base := by omega
      dsimp only [e414_downStep] at hgood ⊢
      rw [if_neg (by decide : (!true) ≠ true), if_neg hcur_not_lt] at hgood ⊢
      set d := cur - base
      set ok : Bool := if spineMask.testBit d then true
        else decide (cur + e414_fastTau cur ≤ bound) &&
          rmask.testBit (cur + e414_fastTau cur - base)
      have hcur_reaches : ok = true → e414_Reaches1 cur := by
        intro hc
        dsimp only [ok] at hc
        split_ifs at hc with hsp
        · obtain ⟨j, hj⟩ := hspine d hsp
          exact ⟨0, j, by simp only [Function.iterate_zero, id_eq]; rw [hj]; omega⟩
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          obtain ⟨i, j, hij⟩ := hinv (cur + e414_fastTau cur - base) hc.2
          have hft : e414_fastTau cur = cur.divisors.card :=
            e414_fastTau_eq cur (by omega) (by omega)
          have hadd : base + (cur + e414_fastTau cur - base) = Erdos414.h cur := by
            unfold Erdos414.h; rw [← hft]; omega
          rw [hadd] at hij
          exact ⟨i + 1, j, by rw [Function.iterate_succ_apply]; exact hij⟩
      split_ifs at hgood ⊢ with hc hle
      · have hrc := hcur_reaches hc
        refine ⟨by omega, fun x hx => ?_, fun k hk1 hk2 hk3 => ?_⟩
        · rcases (e414_testBit_lor_shift rmask d x).mp hx with h1 | rfl
          · exact hinv x h1
          · have : base + d = cur := by omega
            rwa [this]
        · rcases Nat.lt_or_eq_of_le (show cur ≤ k by omega) with hlt | rfl
          · exact hreach k (by omega) hk2 hk3
          · exact hrc
      · refine ⟨by omega, hinv, fun k hk1 hk2 hk3 => hreach k (by omega) hk2 hk3⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private lemma e414_cert_band :
    e414_checkBand 9800 11119 10000 (e414_buildSpineBand 9800 11119 30 40) 33 40 = true := by
  decide

private lemma e414_band_reach_one (k : ℕ) (h1 : 9800 ≤ k) (hk : k ≤ 10000) :
    e414_Reaches1 k := by
  have hsp_eq : e414_buildSpineBand 9800 11119 30 40 =
      (Nat.iterate (e414_spineStep 9800 11119) 1200 (1, 0)).2 := by
    unfold e414_buildSpineBand
    change ((((e414_spineStep 9800 11119)^[30])^[40]) (1, 0)).2 =
      ((e414_spineStep 9800 11119)^[1200] (1, 0)).2
    rw [← Function.iterate_mul]
  have hspine : ∀ d, (e414_buildSpineBand 9800 11119 30 40).testBit d = true →
      ∃ j, Erdos414.h^[j] 1 = 9800 + d := by
    rw [hsp_eq]; exact (e414_buildSpine_inv 9800 11119 (by omega) 1200).2.2
  have hcert : (Nat.iterate (e414_downStep 9800 11119 10000
      (e414_buildSpineBand 9800 11119 30 40)) 1320 (11119, 0, true)).2.2 = true := by
    have hmul : e414_checkBand 9800 11119 10000 (e414_buildSpineBand 9800 11119 30 40) 33 40 =
        (Nat.iterate (e414_downStep 9800 11119 10000 (e414_buildSpineBand 9800 11119 30 40))
          1320 (11119, 0, true)).2.2 := by
      unfold e414_checkBand
      change ((((e414_downStep 9800 11119 10000 (e414_buildSpineBand 9800 11119 30 40))^[33])^[40])
          (11119, 0, true)).2.2 =
        ((e414_downStep 9800 11119 10000 (e414_buildSpineBand 9800 11119 30 40))^[1320]
          (11119, 0, true)).2.2
      rw [← Function.iterate_mul]
    rw [← hmul]; exact e414_cert_band
  have hchk := e414_checkBand_inv 9800 11119 10000 (e414_buildSpineBand 9800 11119 30 40)
    (by omega) (by omega) (by omega) (by omega) hspine 1320 (by omega) hcert
  exact hchk.2.2 k (by omega) h1 hk

private lemma e414_all_reach_one_10000 : ∀ d : ℕ, d < 10000 → e414_Reaches1 (10000 - d) := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
      intro hd
      set k := 10000 - d
      by_cases hge : 9800 ≤ k
      · exact e414_band_reach_one k hge (by omega)
      · have hk1 : 1 ≤ k := by omega
        have htau_pos : 1 ≤ k.divisors.card :=
          Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
        have htau_le : k.divisors.card ≤ 200 := e414_card_divisors_le_200 hk1 (by omega)
        have hstep_le : Erdos414.h k ≤ 10000 := by unfold Erdos414.h; omega
        have hstep_gt : k < Erdos414.h k := by unfold Erdos414.h; omega
        have hrec := ih (10000 - Erdos414.h k) (by omega) (by omega)
        rw [Nat.sub_sub_self hstep_le] at hrec
        obtain ⟨i, j, hij⟩ := hrec
        exact ⟨i + 1, j, by rw [Function.iterate_succ_apply]; exact hij⟩

theorem coalesce_10000 :
    ∀ m n : ℕ, 1 ≤ m → m ≤ 10000 → 1 ≤ n → n ≤ 10000 →
      ∃ i j, Erdos414.h^[i] m = Erdos414.h^[j] n := by
  intro m n hm1 hm2 hn1 hn2
  have hm : e414_Reaches1 m := by
    have := e414_all_reach_one_10000 (10000 - m) (by omega)
    rwa [Nat.sub_sub_self hm2] at this
  have hn : e414_Reaches1 n := by
    have := e414_all_reach_one_10000 (10000 - n) (by omega)
    rwa [Nat.sub_sub_self hn2] at this
  obtain ⟨i1, j1, h1⟩ := hm
  obtain ⟨i2, j2, h2⟩ := hn
  rcases le_total j1 j2 with hle | hle
  · refine ⟨i1 + (j2 - j1), i2, ?_⟩
    rw [add_comm, Function.iterate_add_apply, h1, ← Function.iterate_add_apply,
      Nat.sub_add_cancel hle, h2]
  · refine ⟨i1, i2 + (j1 - j2), ?_⟩
    rw [add_comm i2, Function.iterate_add_apply, h2, ← Function.iterate_add_apply,
      Nat.sub_add_cancel hle, h1]

end OpenProofs.Erdos414Frontier
