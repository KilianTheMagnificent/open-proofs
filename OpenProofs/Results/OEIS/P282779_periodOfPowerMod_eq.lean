import FormalConjectures.OEIS.«282779»

/-!
# `OeisA282779.periodOfPowerMod_eq`

Upstream: `OeisA282779.periodOfPowerMod_eq` (category research solved), `FormalConjectures/OEIS/282779.lean` line 72.
Proof idea: Let `T₀ = if p ^ 2 ∣ n then n / p else n`.
1. `T₀` is a positive period of `k ↦ k ^ p % n`: if `¬ p ^ 2 ∣ n` then `T₀ = n` is trivially a period;
   if `n = p ^ 2 * m` then `T₀ = p * m`, and in `(k + p * m) ^ p = k ^ p + ∑_{j=1}^p C(p, j) k^(p-j) (p * m)^j`,
   every term with `j = 1` has factor `p * (p * m) = n` and every term with `j ≥ 2` has factor `(p * m)^2 = n * m`.
2. Conversely, for any positive period `T` of `k ↦ k ^ p % n`, setting `k = 0` gives `n ∣ T ^ p` and
   setting `k = 1` gives `n ∣ (1 + T) ^ p - 1`. For every prime `q ∣ n` with `e = n.factorization q ≥ 1`:
   - `q ∣ T` (from `q ^ e ∣ T ^ p`).
   - If `q ≠ p`, then `(1 + T) ^ p - 1 = T * (p + ∑_{j=2}^p C(p, j) T^{j-1})` has the second factor
     `≡ p ≢ 0 [MOD q]`, so `q ^ e ∣ T`.
   - If `q = p`, write `v = T.factorization p ≥ 1`. When `e = 1`, `v ≥ 1 = e`. When `e ≥ 2`, if
     `p = 2` and `v = 1`, then `v_2(T^2) = 2`, so `e = 2` and `v = e - 1`; otherwise `v_p(T^p) = p * v > v + 1`,
     and every middle term `C(p, j) * T ^ j` (`2 ≤ j < p`) has `v_p ≥ 1 + 2 * v > v + 1`, so
     `p ^ (v + 2) ∤ (1 + T) ^ p - 1`, forcing `e ≤ v + 1`, i.e., `e - 1 ≤ v`.
   Hence `T₀ ∣ T`, so `T₀ ≤ T`, and therefore `sInf = T₀`.
-/

open Nat Set
open OeisA282779

namespace OpenProofs.OeisA282779

private lemma o282779_is_period (p n : ℕ) (hp : p.Prime) (hn : 0 < n) :
    let T₀ := if p ^ 2 ∣ n then n / p else n
    0 < T₀ ∧ ∀ k : ℕ, (k + T₀) ^ p % n = k ^ p % n := by
  intro T₀
  by_cases h : p ^ 2 ∣ n
  · obtain ⟨m, rfl⟩ := h
    have hm : 0 < m := by
      rcases Nat.eq_zero_or_pos m with rfl | hpos
      · simp at hn
      · exact hpos
    have hT0 : T₀ = p * m := by
      dsimp only [T₀]
      rw [if_pos (dvd_mul_right (p ^ 2) m), sq, mul_assoc, Nat.mul_div_cancel_left _ hp.pos]
    rw [hT0]
    refine ⟨Nat.mul_pos hp.pos hm, fun k => ?_⟩
    change Nat.ModEq (p ^ 2 * m) ((k + p * m) ^ p) (k ^ p)
    have hdvd : p ^ 2 * m ∣ (k + p * m) ^ p - k ^ p := by
      rw [add_comm k (p * m), add_pow, Finset.sum_range_succ']
      simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_id, mul_one,
        Nat.add_sub_cancel]
      refine Finset.dvd_sum fun j hj => ?_
      simp only [Finset.mem_range] at hj
      rcases j with _ | j
      · simp only [zero_add, pow_one, Nat.choose_one_right]
        refine ⟨k ^ (p - 1), ?_⟩
        ring
      · have h2 : p ^ 2 * m ∣ (p * m) ^ (j + 2) := by
          rw [pow_add, sq]
          refine ⟨m * (p * m) ^ j, ?_⟩
          ring
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h2 _) _
    have hle : k ^ p ≤ (k + p * m) ^ p := Nat.pow_le_pow_left (Nat.le_add_right k (p * m)) p
    have hsub := Nat.sub_add_cancel hle
    obtain ⟨c, hc⟩ := hdvd
    rw [← hsub, hc, add_comm]
    exact Nat.ModEq.add_left (k ^ p) (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ c)) |>.trans
      (by simp [Nat.ModEq])
  · have hT0 : T₀ = n := by dsimp only [T₀]; rw [if_neg h]
    rw [hT0]
    refine ⟨hn, fun k => ?_⟩
    change Nat.ModEq n ((k + n) ^ p) (k ^ p)
    exact (Nat.ModEq.add_left k (Nat.modEq_zero_iff_dvd.mpr dvd_rfl) |>.trans
      (by simp [Nat.ModEq])).pow p

private lemma o282779_dvd_period (p n T : ℕ) (hp : p.Prime) (hn : 0 < n) (hTpos : 0 < T)
    (hper : ∀ k : ℕ, (k + T) ^ p % n = k ^ p % n) :
    (if p ^ 2 ∣ n then n / p else n) ∣ T := by
  set T₀ := if p ^ 2 ∣ n then n / p else n
  have hT0_pos : 0 < T₀ := by
    dsimp only [T₀]
    split_ifs with h
    · obtain ⟨m, rfl⟩ := h
      have hm : 0 < m := by
        rcases Nat.eq_zero_or_pos m with rfl | hpos
        · simp at hn
        · exact hpos
      rw [sq, mul_assoc, Nat.mul_div_cancel_left _ hp.pos]
      exact Nat.mul_pos hp.pos hm
    · exact hn
  have hn_dvd_Tp : n ∣ T ^ p := by
    have h0 := hper 0
    simp only [zero_add, zero_pow hp.ne_zero, Nat.zero_mod] at h0
    exact Nat.dvd_of_mod_eq_zero h0
  have hn_dvd_1pT : n ∣ (1 + T) ^ p - 1 := by
    have h1 := hper 1
    simp only [one_pow] at h1
    have hle : 1 ≤ (1 + T) ^ p := Nat.one_le_pow p (1 + T) (by omega)
    have hsub : (1 + T) ^ p - 1 + 1 = (1 + T) ^ p := Nat.sub_add_cancel hle
    exact Nat.dvd_of_mod_eq_zero (by
      have hm : ((1 + T) ^ p - 1 + 1) % n = 1 % n := by rw [hsub, h1]
      have hmod1 : (((1 + T) ^ p - 1) % n + 1 % n) % n = 1 % n := by
        rw [← Nat.add_mod]; exact hm
      have hlt : ((1 + T) ^ p - 1) % n < n := Nat.mod_lt _ hn
      by_cases hn1 : n = 1
      · subst hn1; exact Nat.mod_one _
      · rw [Nat.mod_eq_of_lt (by omega : 1 < n)] at hmod1
        by_contra hne
        have hpos : 0 < ((1 + T) ^ p - 1) % n := Nat.pos_of_ne_zero hne
        have hle2 : ((1 + T) ^ p - 1) % n + 1 ≤ n := by omega
        rcases eq_or_lt_of_le hle2 with heq | hlt2
        · rw [heq, Nat.mod_self] at hmod1; omega
        · rw [Nat.mod_eq_of_lt hlt2] at hmod1; omega)
  have h1pT_eq : (1 + T) ^ p - 1 = ∑ j ∈ Finset.range p, T ^ (j + 1) * p.choose (j + 1) := by
    rw [add_comm 1 T, add_pow, Finset.sum_range_succ']
    simp only [pow_zero, mul_one, Nat.choose_zero_right, one_pow, Nat.cast_id,
      Nat.add_sub_cancel]
  rw [← Nat.factorization_le_iff_dvd hT0_pos.ne' hTpos.ne']
  intro q
  by_cases hq : q.Prime
  · set e := n.factorization q
    by_cases he0 : e = 0
    · have hT0_val : T₀.factorization q = 0 := by
        have hT0_dvd_n : T₀ ∣ n := by
          dsimp only [T₀]; split_ifs with h
          · exact Nat.div_dvd_of_dvd (dvd_trans (by rw [sq]; exact dvd_mul_right p p) h)
          · exact dvd_rfl
        have hle := (Nat.factorization_le_iff_dvd hT0_pos.ne' hn.ne').mpr hT0_dvd_n q
        omega
      omega
    · have he1 : 1 ≤ e := by omega
      have hqe_n : q ^ e ∣ n := Nat.ordProj_dvd n q
      have hq_dvd_T : q ∣ T := by
        have hq_Tp : q ∣ T ^ p := dvd_trans (dvd_trans (dvd_pow_self q he0) hqe_n) hn_dvd_Tp
        exact hq.dvd_of_dvd_pow hq_Tp
      by_cases hqp : q = p
      · subst hqp
        set v := T.factorization q
        have hv1 : 1 ≤ v := (hq.dvd_iff_one_le_factorization hTpos.ne').mp hq_dvd_T
        by_cases hsq : q ^ 2 ∣ n
        · have hT0_val : T₀.factorization q = e - 1 := by
            dsimp only [T₀]; rw [if_pos hsq]
            have hqn : q ∣ n := dvd_trans (by rw [sq]; exact dvd_mul_right q q) hsq
            rw [Nat.factorization_div hqn]
            simp [hq.factorization_self, e]
          rw [hT0_val]
          have he2 : 2 ≤ e := (hq.pow_dvd_iff_le_factorization hn.ne').mp hsq
          by_cases h2v : q = 2 ∧ v = 1
          · obtain ⟨hq2, hv1'⟩ := h2v
            have hle_Tp : e ≤ (T ^ q).factorization q :=
              (Nat.factorization_le_iff_dvd hn.ne' (pow_ne_zero q hTpos.ne')).mpr hn_dvd_Tp q
            rw [Nat.factorization_pow] at hle_Tp
            simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hle_Tp
            have hv_eq : T.factorization q = 1 := hv1'
            rw [hq2] at hle_Tp hv_eq
            rw [hv_eq] at hle_Tp
            omega
          · have hlt_sum : q ^ (v + 2) ∣
                ∑ j ∈ Finset.Ico 1 q, T ^ (j + 1) * q.choose (j + 1) := by
              refine Finset.dvd_sum fun j hj => ?_
              simp only [Finset.mem_Ico] at hj
              have hTv : q ^ v ∣ T := Nat.ordProj_dvd T q
              by_cases hjtop : j + 1 = q
              · rw [hjtop, Nat.choose_self, mul_one]
                have hpow_dvd : q ^ (v * q) ∣ T ^ q := by
                  rw [pow_mul]; exact pow_dvd_pow_of_dvd hTv q
                have hexp : v + 2 ≤ v * q := by
                  have hq2 := hq.two_le
                  by_cases hq2' : q = 2
                  · have : 2 ≤ v := by omega
                    nlinarith
                  · have : 3 ≤ q := by omega
                    nlinarith
                exact dvd_trans (Nat.pow_dvd_pow q hexp) hpow_dvd
              · have hc_dvd : q ∣ q.choose (j + 1) := hq.dvd_choose_self (by omega) (by omega)
                have hT_dvd : q ^ (v * (j + 1)) ∣ T ^ (j + 1) := by
                  rw [pow_mul]; exact pow_dvd_pow_of_dvd hTv (j + 1)
                have hprod : q ^ (v * (j + 1) + 1) ∣ T ^ (j + 1) * q.choose (j + 1) := by
                  rw [pow_succ]; exact mul_dvd_mul hT_dvd hc_dvd
                have hexp : v + 2 ≤ v * (j + 1) + 1 := by nlinarith
                exact dvd_trans (Nat.pow_dvd_pow q hexp) hprod
            have hsplit : (1 + T) ^ q - 1 = q * T +
                ∑ j ∈ Finset.Ico 1 q, T ^ (j + 1) * q.choose (j + 1) := by
              rw [h1pT_eq]
              have hr : Finset.range q = insert 0 (Finset.Ico 1 q) := by
                ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
                have := hq.pos; omega
              rw [hr, Finset.sum_insert (by simp)]
              simp only [zero_add, pow_one, Nat.choose_one_right, mul_comm T q]
            have hnot_qT : ¬ q ^ (v + 2) ∣ q * T := by
              intro hdvd
              have hle := (hq.pow_dvd_iff_le_factorization (mul_ne_zero hq.ne_zero hTpos.ne')).mp hdvd
              rw [Nat.factorization_mul hq.ne_zero hTpos.ne'] at hle
              simp only [Finsupp.coe_add, Pi.add_apply, hq.factorization_self] at hle
              omega
            have hnot_1pT : ¬ q ^ (v + 2) ∣ (1 + T) ^ q - 1 := by
              intro hdvd
              rw [hsplit] at hdvd
              exact hnot_qT ((Nat.dvd_add_left hlt_sum).mp hdvd)
            have hqe_1pT : q ^ e ∣ (1 + T) ^ q - 1 := dvd_trans hqe_n hn_dvd_1pT
            by_contra hlt
            have hv2_le : v + 2 ≤ e := by
              change ¬ (e - 1 ≤ v) at hlt
              omega
            have : q ^ (v + 2) ∣ q ^ e := Nat.pow_dvd_pow q hv2_le
            exact hnot_1pT (dvd_trans this hqe_1pT)
        · have hT0_val : T₀.factorization q = e := by dsimp only [T₀]; rw [if_neg hsq]
          rw [hT0_val]
          have he_lt : e < 2 := by
            by_contra hge
            exact hsq ((hq.pow_dvd_iff_le_factorization hn.ne').mpr (by omega))
          omega
      · have hT0_val : T₀.factorization q = e := by
          dsimp only [T₀]; split_ifs with hsq
          · have hpn : p ∣ n := dvd_trans (by rw [sq]; exact dvd_mul_right p p) hsq
            rw [Nat.factorization_div hpn]
            simp only [Finsupp.coe_tsub, Pi.sub_apply]
            rw [hp.factorization, Finsupp.single_eq_of_ne hqp, Nat.sub_zero]
          · rfl
        rw [hT0_val]
        have hfac : (1 + T) ^ p - 1 = T * (p + ∑ j ∈ Finset.Ico 1 p, T ^ j * p.choose (j + 1)) := by
          rw [h1pT_eq]
          have hr : Finset.range p = insert 0 (Finset.Ico 1 p) := by
            ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
            have := hp.pos; omega
          rw [hr, Finset.sum_insert (by simp), mul_add, Finset.mul_sum]
          simp only [zero_add, pow_one, Nat.choose_one_right]
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [_root_.pow_succ']; ring
        have hndvd_q : ¬ q ∣ (p + ∑ j ∈ Finset.Ico 1 p, T ^ j * p.choose (j + 1)) := by
          intro hq_all
          have hq_tail : q ∣ ∑ j ∈ Finset.Ico 1 p, T ^ j * p.choose (j + 1) := by
            refine Finset.dvd_sum fun j hj => ?_
            simp only [Finset.mem_Ico] at hj
            exact dvd_mul_of_dvd_left (dvd_trans hq_dvd_T (dvd_pow_self T (by omega))) _
          have hq_p : q ∣ p := (Nat.dvd_add_left hq_tail).mp hq_all
          rcases hp.eq_one_or_self_of_dvd q hq_p with h1 | hsame
          · exact hq.ne_one h1
          · exact hqp hsame
        have hcop : Nat.Coprime (q ^ e) (p + ∑ j ∈ Finset.Ico 1 p, T ^ j * p.choose (j + 1)) :=
          Nat.Coprime.pow_left e (hq.coprime_iff_not_dvd.mpr hndvd_q)
        have hqe_T : q ^ e ∣ T := by
          have hqe_1pT : q ^ e ∣ (1 + T) ^ p - 1 := dvd_trans hqe_n hn_dvd_1pT
          rw [hfac, mul_comm] at hqe_1pT
          exact hcop.dvd_of_dvd_mul_left hqe_1pT
        exact (hq.pow_dvd_iff_le_factorization hTpos.ne').mp hqe_T
  · simp [Nat.factorization_eq_zero_of_not_prime _ hq]

theorem periodOfPowerMod_eq (p n : ℕ) (hp : Nat.Prime p) (hn : n > 0) :
    periodOfPowerMod p n = if p ^ 2 ∣ n then n / p else n := by
  change (if n = 0 then 0 else
    sInf { T : ℕ | 0 < T ∧ ∀ k : ℕ, (k + T) ^ p % n = k ^ p % n }) = _
  rw [if_neg hn.ne']
  set T₀ := if p ^ 2 ∣ n then n / p else n
  have hmem : T₀ ∈ { T : ℕ | 0 < T ∧ ∀ k : ℕ, (k + T) ^ p % n = k ^ p % n } :=
    o282779_is_period p n hp hn
  refine le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨T₀, hmem⟩ fun T hT => ?_)
  exact Nat.le_of_dvd hT.1 (o282779_dvd_period p n T hp hn hT.1 hT.2)

end OpenProofs.OeisA282779
