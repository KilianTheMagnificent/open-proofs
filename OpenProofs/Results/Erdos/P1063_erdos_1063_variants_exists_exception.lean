import FormalConjectures.ErdosProblems.«1063»

/-!
# `Erdos1063.erdos_1063.variants.exists_exception`

Upstream: `Erdos1063.erdos_1063.variants.exists_exception` (category research solved), `FormalConjectures/ErdosProblems/1063.lean` line 93.
Proof idea: Assume for contradiction that `(n - i) ∣ n.choose k` for every `i < k`, and let
`M = lcm_{i < k} (n - i)`. Then `M ∣ n.choose k`, so `0 < M ≤ n.choose k`. On the other hand,
for each prime `p`, pick `a < k` maximizing `v_p(n - a)`. Then `v_p(n - a) ≤ v_p(M)`, and for
every `i < k` with `i ≠ a`, `p^{v_p(n - i)}` divides `|(n - i) - (n - a)| = |i - a|`, whence
`∑_{i ≠ a} v_p(n - i) ≤ v_p(a! * (k - 1 - a)!) ≤ v_p((k - 1)!)`. Adding `v_p(n - a)` yields
`v_p(∏_{i < k} (n - i)) = v_p(k * n.choose k * (k - 1)!) ≤ v_p(M) + v_p((k - 1)!)`, so
`v_p(k * n.choose k) ≤ v_p(M)` for every prime `p`. Hence `k * n.choose k ∣ M`, giving
`k * n.choose k ≤ M ≤ n.choose k`, which contradicts `2 ≤ k` and `0 < n.choose k`.
-/

open Filter Real
open scoped Nat Topology
open Erdos1063

namespace OpenProofs.Erdos1063

private lemma erdos1063_prod_range_succ_eq_factorial (m : ℕ) :
    ∏ j ∈ Finset.range m, (j + 1) = m ! := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.prod_range_succ, ih, Nat.factorial_succ, mul_comm]

theorem erdos_1063.variants.exists_exception {n k : ℕ} (hk : 2 ≤ k) (h : 2 * k ≤ n) :
    ∃ i < k, ¬ (n - i) ∣ n.choose k := by
  by_contra hdiv
  have hall : ∀ i < k, (n - i) ∣ n.choose k := fun i hi =>
    Classical.byContradiction fun hnd => hdiv ⟨i, hi, hnd⟩
  let M : ℕ := (Finset.range k).lcm (fun i => n - i)
  have hM_dvd : M ∣ n.choose k := by
    refine Finset.lcm_dvd fun i hi => ?_
    exact hall i (Finset.mem_range.mp hi)
  have hchoose_pos : 0 < n.choose k := Nat.choose_pos (by omega)
  have hM_le : M ≤ n.choose k := Nat.le_of_dvd hchoose_pos hM_dvd
  have hM_ne : M ≠ 0 := ne_zero_of_dvd_ne_zero hchoose_pos.ne' hM_dvd
  have hM_pos : 0 < M := Nat.pos_of_ne_zero hM_ne
  have hkn_ne : k * n.choose k ≠ 0 := mul_ne_zero (by omega) hchoose_pos.ne'
  have hprod : ∏ i ∈ Finset.range k, (n - i) = (k * n.choose k) * (k - 1)! := by
    rw [← Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_factorial_mul_choose,
      ← Nat.mul_factorial_pred (by omega : k ≠ 0), mul_assoc,
      mul_comm ((k - 1)!) (n.choose k), ← mul_assoc]
  have hfac_le : (k * n.choose k).factorization ≤ M.factorization := by
    intro p
    by_cases hp : p.Prime
    · have hS_ne : (Finset.range k).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
      obtain ⟨a, ha_mem, ha_max⟩ :=
        Finset.exists_max_image (Finset.range k) (fun i => (n - i).factorization p) hS_ne
      have ha_lt : a < k := Finset.mem_range.mp ha_mem
      have hna_ne : n - a ≠ 0 := by omega
      have ha_le_M : (n - a).factorization p ≤ M.factorization p := by
        have hdvd : n - a ∣ M := Finset.dvd_lcm ha_mem
        exact (Nat.factorization_le_iff_dvd hna_ne hM_ne).mpr hdvd p
      let shift : ℕ ↪ ℕ := ⟨fun j => a + 1 + j, fun x y hxy => by dsimp only at hxy; omega⟩
      have hshift : ∀ j, shift j = a + 1 + j := fun _ => rfl
      let hi_set : Finset ℕ := (Finset.range (k - 1 - a)).map shift
      have hdisj : Disjoint (Finset.range a) hi_set := by
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        rw [Finset.mem_range] at hx₁
        rw [Finset.mem_map] at hx₂
        rcases hx₂ with ⟨j, _, rfl⟩
        rw [hshift] at hx₁
        omega
      have herase_eq : (Finset.range k).erase a = Finset.range a ∪ hi_set := by
        ext x
        simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_union, Finset.mem_map,
          hi_set, hshift]
        constructor
        · rintro ⟨hne, hxk⟩
          by_cases hxa : x < a
          · exact Or.inl hxa
          · exact Or.inr ⟨x - (a + 1), by omega, by omega⟩
        · rintro (hxa | ⟨j, hj, rfl⟩)
          · exact ⟨by omega, by omega⟩
          · exact ⟨by omega, by omega⟩
      have hlo_bound :
          ∑ i ∈ Finset.range a, (n - i).factorization p ≤ (a !).factorization p := by
        have hstep :
            ∑ i ∈ Finset.range a, (n - i).factorization p ≤
              ∑ i ∈ Finset.range a, (a - i).factorization p := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hia : i < a := Finset.mem_range.mp hi
          have hik : i < k := by omega
          have hni_ne : n - i ≠ 0 := by omega
          have hpow_i : p ^ (n - i).factorization p ∣ n - i :=
            (hp.pow_dvd_iff_le_factorization hni_ne).mpr le_rfl
          have hpow_a : p ^ (n - i).factorization p ∣ n - a :=
            (hp.pow_dvd_iff_le_factorization hna_ne).mpr (ha_max i (Finset.mem_range.mpr hik))
          have hpow_sub : p ^ (n - i).factorization p ∣ a - i := by
            have hsub : (n - i) - (n - a) = a - i := by omega
            rw [← hsub]
            exact Nat.dvd_sub hpow_i hpow_a
          exact (hp.pow_dvd_iff_le_factorization (by omega)).mp hpow_sub
        have hsum_eq :
            ∑ i ∈ Finset.range a, (a - i).factorization p = (a !).factorization p := by
          have hnz : ∀ i ∈ Finset.range a, a - i ≠ 0 := fun i hi => by
            have := Finset.mem_range.mp hi
            omega
          have hfp := Nat.factorization_prod hnz
          have hprod_a : ∏ i ∈ Finset.range a, (a - i) = a ! := by
            rw [← Nat.descFactorial_eq_prod_range, Nat.descFactorial_self]
          rw [← hprod_a, hfp, Finsupp.finsetSum_apply]
        exact hstep.trans_eq hsum_eq
      have hhi_bound :
          ∑ i ∈ hi_set, (n - i).factorization p ≤ ((k - 1 - a)!).factorization p := by
        rw [Finset.sum_map]
        have hstep :
            ∑ j ∈ Finset.range (k - 1 - a), (n - shift j).factorization p ≤
              ∑ j ∈ Finset.range (k - 1 - a), (j + 1).factorization p := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hjlt : j < k - 1 - a := Finset.mem_range.mp hj
          have hs_lt : shift j < k := by rw [hshift]; omega
          have hns_ne : n - shift j ≠ 0 := by omega
          have hpow_s : p ^ (n - shift j).factorization p ∣ n - shift j :=
            (hp.pow_dvd_iff_le_factorization hns_ne).mpr le_rfl
          have hpow_a : p ^ (n - shift j).factorization p ∣ n - a :=
            (hp.pow_dvd_iff_le_factorization hna_ne).mpr
              (ha_max (shift j) (Finset.mem_range.mpr hs_lt))
          have hpow_sub : p ^ (n - shift j).factorization p ∣ j + 1 := by
            have hsub : (n - a) - (n - shift j) = j + 1 := by
              rw [hshift]
              omega
            rw [← hsub]
            exact Nat.dvd_sub hpow_a hpow_s
          exact (hp.pow_dvd_iff_le_factorization (by omega)).mp hpow_sub
        have hsum_eq :
            ∑ j ∈ Finset.range (k - 1 - a), (j + 1).factorization p =
              ((k - 1 - a)!).factorization p := by
          have hnz : ∀ j ∈ Finset.range (k - 1 - a), j + 1 ≠ 0 := fun _ _ => Nat.succ_ne_zero _
          have hfp := Nat.factorization_prod hnz
          rw [← erdos1063_prod_range_succ_eq_factorial (k - 1 - a), hfp, Finsupp.finsetSum_apply]
        exact hstep.trans_eq hsum_eq
      have hfac_dvd : a ! * (k - 1 - a)! ∣ (k - 1)! := by
        refine ⟨(k - 1).choose a, ?_⟩
        have hcm := Nat.choose_mul_factorial_mul_factorial (show a ≤ k - 1 by omega)
        rw [mul_assoc, mul_comm ((k - 1).choose a)] at hcm
        exact hcm.symm
      have hfac_prod_le :
          (a !).factorization p + ((k - 1 - a)!).factorization p ≤ ((k - 1)!).factorization p := by
        have hmul := Nat.factorization_mul (Nat.factorial_ne_zero a) (Nat.factorial_ne_zero (k - 1 - a))
        have hle := (Nat.factorization_le_iff_dvd
          (mul_ne_zero (Nat.factorial_ne_zero a) (Nat.factorial_ne_zero (k - 1 - a)))
          (Nat.factorial_ne_zero (k - 1))).mpr hfac_dvd p
        rw [hmul, Finsupp.add_apply] at hle
        exact hle
      have herase_bound :
          ∑ i ∈ (Finset.range k).erase a, (n - i).factorization p ≤ ((k - 1)!).factorization p := by
        rw [herase_eq, Finset.sum_union hdisj]
        exact (Nat.add_le_add hlo_bound hhi_bound).trans hfac_prod_le
      have hprod_sum :
          (∏ i ∈ Finset.range k, (n - i)).factorization p =
            ∑ i ∈ Finset.range k, (n - i).factorization p := by
        have hnz : ∀ i ∈ Finset.range k, n - i ≠ 0 := fun i hi => by
          have := Finset.mem_range.mp hi
          omega
        rw [Nat.factorization_prod hnz, Finsupp.finsetSum_apply]
      have hprod_lhs :
          (∏ i ∈ Finset.range k, (n - i)).factorization p =
            (k * n.choose k).factorization p + ((k - 1)!).factorization p := by
        rw [hprod, Nat.factorization_mul hkn_ne (Nat.factorial_ne_zero (k - 1)), Finsupp.add_apply]
      have hsum_split :
          (n - a).factorization p + ∑ i ∈ (Finset.range k).erase a, (n - i).factorization p =
            ∑ i ∈ Finset.range k, (n - i).factorization p :=
        Finset.add_sum_erase (Finset.range k) (fun i => (n - i).factorization p) ha_mem
      have hineq :
          (k * n.choose k).factorization p + ((k - 1)!).factorization p ≤
            M.factorization p + ((k - 1)!).factorization p := by
        rw [← hprod_lhs, hprod_sum, ← hsum_split]
        exact Nat.add_le_add ha_le_M herase_bound
      omega
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
      exact Nat.zero_le _
  have hkn_dvd_M : k * n.choose k ∣ M := (Nat.factorization_le_iff_dvd hkn_ne hM_ne).mp hfac_le
  have hkn_le_M : k * n.choose k ≤ M := Nat.le_of_dvd hM_pos hkn_dvd_M
  have h2_le : 2 * n.choose k ≤ k * n.choose k := Nat.mul_le_mul_right (n.choose k) hk
  omega

end OpenProofs.Erdos1063
