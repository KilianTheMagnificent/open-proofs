import FormalConjectures.ErdosProblems.«1063»

/-!
# `Erdos1063.erdos_1063.variants.cambie_upper_bound`

Upstream: `Erdos1063.erdos_1063.variants.cambie_upper_bound` (category research solved), `FormalConjectures/ErdosProblems/1063.lean` line 158.
Proof idea: Let `L = (Finset.Icc 1 (k - 1)).lcm id` and `m = k * L` for `k ≥ 3`. Then `2 * k ≤ m`
since `2 ∣ L`. For every `1 ≤ i < k`, `i ∣ L` gives `(k * i) ∣ m` and `j ∣ (m - j)` for all
`1 ≤ j < k`, so multiplying over `j ≠ i` yields `k! ∣ m * ∏_{j ≠ i} (m - j) = (k! * C(m, k)) / (m - i)`,
hence `(m - i) ∣ m.choose k`. Meanwhile, for any prime `p ∣ k` and every `1 ≤ j < k`, `v_p(j) ≤ v_p(L) < v_p(m)`
forces `v_p(m - j) ≤ v_p(j)`, so `v_p((m - 1).choose (k - 1)) = 0`; since `m.choose k = L * (m - 1).choose (k - 1)`,
`m = k * L` does not divide `m.choose k`. Thus `m` lies in the defining set of `n k`, so `n k ≤ m`.
-/

open Filter Real
open scoped Nat Topology
open Erdos1063

namespace OpenProofs.Erdos1063

private lemma prod_Icc_one_eq_factorial (m : ℕ) :
    ∏ j ∈ Finset.Icc 1 m, j = m ! := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ih, Nat.factorial_succ, mul_comm]

private lemma prod_range_sub_eq_factorial_mul_choose (m k : ℕ) :
    ∏ j ∈ Finset.range k, (m - j) = k ! * m.choose k := by
  rw [← Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_factorial_mul_choose]

private lemma padicValNat_finset_prod {ι : Type*} [DecidableEq ι] (p : ℕ) [Fact p.Prime]
    (s : Finset ι) (f : ι → ℕ) (hf : ∀ i ∈ s, f i ≠ 0) :
    padicValNat p (∏ i ∈ s, f i) = ∑ i ∈ s, padicValNat p (f i) := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have ha0 : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hs0 : ∀ i ∈ s, f i ≠ 0 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hprod0 : (∏ i ∈ s, f i) ≠ 0 := Finset.prod_ne_zero_iff.2 hs0
    rw [Finset.prod_insert ha, Finset.sum_insert ha, padicValNat.mul ha0 hprod0, ih hs0]

theorem erdos_1063.variants.cambie_upper_bound {k : ℕ} (hk : 3 ≤ k) :
    n k ≤ k * (Finset.Icc 1 (k - 1)).lcm id := by
  set L : ℕ := (Finset.Icc 1 (k - 1)).lcm id
  set m : ℕ := k * L
  have hL_pos : 0 < L := by
    apply Nat.pos_of_ne_zero
    intro h0
    have hmem : 1 ∈ Finset.Icc 1 (k - 1) := Finset.mem_Icc.2 ⟨le_refl 1, by omega⟩
    have hne : ∀ j ∈ Finset.Icc 1 (k - 1), id j ≠ 0 := fun j hj => by
      have := (Finset.mem_Icc.1 hj).1; dsimp only [id]; omega
    exact (Finset.lcm_ne_zero_iff.2 hne) h0
  have h2_dvd_L : 2 ∣ L := by
    have hmem : 2 ∈ Finset.Icc 1 (k - 1) := Finset.mem_Icc.2 ⟨by omega, by omega⟩
    simpa using Finset.dvd_lcm (f := id) hmem
  have h2_le_L : 2 ≤ L := Nat.le_of_dvd hL_pos h2_dvd_L
  have hm_ge : 2 * k ≤ m := by
    calc 2 * k = k * 2 := by ring
      _ ≤ k * L := Nat.mul_le_mul_left k h2_le_L
  have hdvd_other : ∀ i < k, i ≠ 0 → (m - i) ∣ m.choose k := by
    intro i hik hi0
    have hi_mem : i ∈ Finset.Icc 1 (k - 1) := Finset.mem_Icc.2 ⟨by omega, by omega⟩
    have hi_dvd_L : i ∣ L := by simpa using Finset.dvd_lcm (f := id) hi_mem
    have hki_dvd_m : k * i ∣ m := Nat.mul_dvd_mul_left k hi_dvd_L
    have hprod_dvd : (∏ j ∈ (Finset.Icc 1 (k - 1)).erase i, j) ∣
        ∏ j ∈ (Finset.Icc 1 (k - 1)).erase i, (m - j) := by
      apply Finset.prod_dvd_prod_of_dvd
      intro j hj
      have hj_mem : j ∈ Finset.Icc 1 (k - 1) := Finset.mem_of_mem_erase hj
      have hj_dvd_L : j ∣ L := by simpa using Finset.dvd_lcm (f := id) hj_mem
      have hj_dvd_m : j ∣ m := dvd_mul_of_dvd_right hj_dvd_L k
      exact Nat.dvd_sub hj_dvd_m (dvd_refl j)
    have hfact_eq : k ! = (k * i) * ∏ j ∈ (Finset.Icc 1 (k - 1)).erase i, j := by
      have h1 : i * ∏ j ∈ (Finset.Icc 1 (k - 1)).erase i, j = (k - 1)! := by
        rw [Finset.mul_prod_erase (Finset.Icc 1 (k - 1)) (fun j => j) hi_mem,
          prod_Icc_one_eq_factorial]
      rw [mul_assoc, h1]
      have : k = (k - 1) + 1 := by omega
      conv_lhs => rw [this, Nat.factorial_succ]
      rw [← this]
    have hfact_dvd : k ! ∣ m * ∏ j ∈ (Finset.Icc 1 (k - 1)).erase i, (m - j) := by
      rw [hfact_eq]
      exact Nat.mul_dvd_mul hki_dvd_m hprod_dvd
    obtain ⟨q, hq⟩ := hfact_dvd
    have hsplit_prod : ∏ j ∈ Finset.range k, (m - j) =
        (m - i) * (m * ∏ j ∈ (Finset.Icc 1 (k - 1)).erase i, (m - j)) := by
      have hrange : Finset.range k = insert 0 (Finset.Icc 1 (k - 1)) := by
        ext x
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
        omega
      have h0not : (0 : ℕ) ∉ Finset.Icc 1 (k - 1) := by simp
      rw [hrange, Finset.prod_insert h0not, Nat.sub_zero]
      rw [← Finset.mul_prod_erase (Finset.Icc 1 (k - 1)) (fun j => m - j) hi_mem]
      ring
    have hmul_eq : k ! * m.choose k = k ! * ((m - i) * q) := by
      rw [← prod_range_sub_eq_factorial_mul_choose, hsplit_prod, hq]
      ring
    have hchoose_eq : m.choose k = (m - i) * q :=
      Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos k) hmul_eq
    exact ⟨q, hchoose_eq⟩
  have hnot_dvd_0 : ¬ (m - 0) ∣ m.choose k := by
    rw [Nat.sub_zero]
    intro hdvd
    have hchoose_rel : k * m.choose k = m * (m - 1).choose (k - 1) := by
      have hm1 : m = (m - 1) + 1 := by omega
      have hk1 : k = (k - 1) + 1 := by omega
      have h := Nat.add_one_mul_choose_eq (m - 1) (k - 1)
      rw [← hm1, ← hk1] at h
      linarith
    have hchoose_eq : m.choose k = L * (m - 1).choose (k - 1) := by
      apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < k)
      calc k * m.choose k = m * (m - 1).choose (k - 1) := hchoose_rel
        _ = k * (L * (m - 1).choose (k - 1)) := by dsimp only [m]; ring
    have hk_dvd_sub : k ∣ (m - 1).choose (k - 1) := by
      rw [hchoose_eq] at hdvd
      exact (Nat.mul_dvd_mul_iff_right hL_pos).1 (by simpa [m, mul_comm] using hdvd)
    set p : ℕ := k.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hp_fact : Fact p.Prime := ⟨hp⟩
    have hp_dvd_k : p ∣ k := Nat.minFac_dvd k
    have hp_dvd_sub : p ∣ (m - 1).choose (k - 1) := dvd_trans hp_dvd_k hk_dvd_sub
    have hvp_k : 1 ≤ padicValNat p k :=
      one_le_padicValNat_of_dvd (by omega) hp_dvd_k
    have hvp_m : padicValNat p L + 1 ≤ padicValNat p m := by
      have : padicValNat p m = padicValNat p k + padicValNat p L :=
        padicValNat.mul (by omega) hL_pos.ne'
      omega
    have hvp_term : ∀ j ∈ Finset.Icc 1 (k - 1), padicValNat p (m - j) ≤ padicValNat p j := by
      intro j hj
      have hj1 : 1 ≤ j := (Finset.mem_Icc.1 hj).1
      have hjk : j ≤ k - 1 := (Finset.mem_Icc.1 hj).2
      have hj_dvd_L : j ∣ L := by simpa using Finset.dvd_lcm (f := id) hj
      have hvp_j_le : padicValNat p j ≤ padicValNat p L :=
        (padicValNat_dvd_iff_le hL_pos.ne').1 (dvd_trans pow_padicValNat_dvd hj_dvd_L)
      set e : ℕ := padicValNat p j
      have hpe1_dvd_m : p ^ (e + 1) ∣ m :=
        (padicValNat_dvd_iff_le (by omega : m ≠ 0)).2 (by omega)
      have hpe1_not_j : ¬ p ^ (e + 1) ∣ j := by
        intro hdiv
        have hle := (padicValNat_dvd_iff_le (by omega : j ≠ 0)).1 hdiv
        omega
      have hpe1_not_mj : ¬ p ^ (e + 1) ∣ (m - j) := by
        intro hdiv
        have hsub : m - (m - j) = j := by omega
        exact hpe1_not_j (hsub ▸ Nat.dvd_sub hpe1_dvd_m hdiv)
      by_contra hgt
      push Not at hgt
      exact hpe1_not_mj ((padicValNat_dvd_iff_le (by omega : m - j ≠ 0)).2 hgt)
    have hprod_sub : ∏ j ∈ Finset.Icc 1 (k - 1), (m - j) =
        (k - 1)! * (m - 1).choose (k - 1) := by
      have h := prod_range_sub_eq_factorial_mul_choose (m - 1) (k - 1)
      rw [← h]
      refine Finset.prod_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_Icc] at hj; exact Finset.mem_range.2 (by omega)
      · intro j₁ hj₁ j₂ hj₂ heq
        simp only [Finset.mem_Icc] at hj₁ hj₂; omega
      · intro b hb
        simp only [Finset.mem_range] at hb
        exact ⟨b + 1, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
      · intro j hj; simp only [Finset.mem_Icc] at hj; omega
    have hvp_prod_le : padicValNat p (∏ j ∈ Finset.Icc 1 (k - 1), (m - j)) ≤
        padicValNat p ((k - 1)!) := by
      have hnz1 : ∀ j ∈ Finset.Icc 1 (k - 1), m - j ≠ 0 := fun j hj => by
        simp only [Finset.mem_Icc] at hj; omega
      have hnz2 : ∀ j ∈ Finset.Icc 1 (k - 1), j ≠ 0 := fun j hj => by
        simp only [Finset.mem_Icc] at hj; omega
      rw [padicValNat_finset_prod p _ _ hnz1, ← prod_Icc_one_eq_factorial,
        padicValNat_finset_prod p _ _ hnz2]
      exact Finset.sum_le_sum hvp_term
    have hchoose_pos : 0 < (m - 1).choose (k - 1) := Nat.choose_pos (by omega)
    rw [hprod_sub, padicValNat.mul (Nat.factorial_ne_zero _) hchoose_pos.ne'] at hvp_prod_le
    have hvp_sub_ge : 1 ≤ padicValNat p ((m - 1).choose (k - 1)) :=
      one_le_padicValNat_of_dvd hchoose_pos.ne' hp_dvd_sub
    omega
  exact Nat.sInf_le ⟨hm_ge, 0, by omega, hnot_dvd_0, hdvd_other⟩

end OpenProofs.Erdos1063
