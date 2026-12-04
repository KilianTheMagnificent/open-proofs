import FormalConjectures.ErdosProblems.«535»

/-!
# `Erdos535.erdos_535.variants.sunflower_erdos_rado`

Upstream: `Erdos535.erdos_535.variants.sunflower_erdos_rado` (category research solved), `FormalConjectures/ErdosProblems/535.lean` line 133.
Proof idea: Pure-`ℕ` strong induction on `k` proving `A.card ≤ r ^ k * k!` (so `c_r = r > 0`).
For `k = 0`, `a ≥ 1` and `Ω a = 0` forces `a = 1`, hence `A.card ≤ 1`. For `k ≥ 1`, let `M ⊆ A`
be a maximum-cardinality pairwise-coprime subset; `NoConstantPairwiseGcdCoprimeSubsets r A` (with
`d = 1`) forces `M.card ≤ r - 1`, so `P = M.biUnion Nat.primeFactors` has size at most
`M.card * k ≤ (r - 1) * k`. By maximality of `M`, every `a ∈ A` is divisible by some `p ∈ P`,
hence lies in `A_{p, e} = {a ∈ A | a.factorization p = e}` for some `1 ≤ e ≤ k`. Dividing
`A_{p, e}` by `p ^ e` yields `B_{p, e}` of equal cardinality with `AllBigOmega (k - e) B_{p, e}`
and elements coprime to `p ^ e`; any constant-pairwise-gcd `r`-subset of `B_{p, e}` with gcd `d`
and coprime quotients lifts (via multiplication by `p ^ e`) to one in `A` with gcd `p ^ e * d`
and the same coprime quotients (since `c ∣ b` and `Coprime b (p ^ e)` give `Coprime c (p ^ e * d)`).
Applying the induction hypothesis and summing over `p ∈ P` and `1 ≤ e ≤ k` gives
`A.card ≤ (r - 1) * k * (k - 1)! * ∑_{j < k} r ^ j = (r ^ k - 1) * k! ≤ r ^ k * k!`.
-/

open ArithmeticFunction Finset
open Filter Real
open scoped omega Omega
open Erdos535

namespace OpenProofs.Erdos535

private lemma erdos535_geom_sum_nat {q : ℕ} (hq : 1 ≤ q) (k : ℕ) :
    (q - 1) * ∑ j ∈ Finset.range k, q ^ j + 1 = q ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add]
    have hmul : (q - 1) * q ^ k + q ^ k = q ^ (k + 1) := by
      rw [pow_succ, mul_comm (q ^ k) q]
      have h1 : (q - 1) * q ^ k = q * q ^ k - 1 * q ^ k := Nat.sub_mul q 1 (q ^ k)
      have h2 : 1 * q ^ k ≤ q * q ^ k := Nat.mul_le_mul_right _ hq
      omega
    omega

private lemma erdos535_primeFactors_card_le_bigOmega (m : ℕ) :
    m.primeFactors.card ≤ Ω m := by
  rw [ArithmeticFunction.cardFactors_eq_sum_factorization, Finsupp.sum, m.support_factorization]
  calc m.primeFactors.card = ∑ _p ∈ m.primeFactors, 1 := by simp
    _ ≤ ∑ p ∈ m.primeFactors, m.factorization p := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hne : m.factorization p ≠ 0 :=
          Finsupp.mem_support_iff.mp (m.support_factorization.symm ▸ hp)
        omega

private lemma erdos535_sum_sub_range (r k : ℕ) :
    ∑ e ∈ Finset.Icc 1 k, r ^ (k - e) * (k - e).factorial =
      ∑ j ∈ Finset.range k, r ^ j * j.factorial := by
  refine Finset.sum_bij (fun e _ => k - e) ?_ ?_ ?_ ?_
  · intro e he
    rcases Finset.mem_Icc.mp he with ⟨he1, hek⟩
    exact Finset.mem_range.mpr (by omega)
  · intro e₁ he₁ e₂ he₂ heq
    rcases Finset.mem_Icc.mp he₁ with ⟨h1l, h1r⟩
    rcases Finset.mem_Icc.mp he₂ with ⟨h2l, h2r⟩
    omega
  · intro j hj
    have hjlt : j < k := Finset.mem_range.mp hj
    exact ⟨k - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro _ _; rfl

private lemma erdos535_main_nat {r : ℕ} (hr : 1 ≤ r) :
    ∀ k : ℕ, ∀ A : Finset ℕ,
      AllBigOmega k A →
      NoConstantPairwiseGcdCoprimeSubsets r A →
      A.card ≤ r ^ k * k.factorial := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro A hΩ hno
    rcases eq_or_ne k 0 with rfl | hk0
    · have hsub : A ⊆ {1} := by
        intro a ha
        obtain ⟨ha1, haO⟩ := hΩ a ha
        have h01 := ArithmeticFunction.cardFactors_eq_zero_iff_eq_zero_or_one.mp haO
        exact Finset.mem_singleton.mpr (by omega)
      have hc := Finset.card_le_card hsub
      simp only [Finset.card_singleton, pow_zero, Nat.factorial_zero, mul_one] at hc ⊢
      exact hc
    · have hk : 1 ≤ k := Nat.pos_of_ne_zero hk0
      classical
      let F : Finset (Finset ℕ) :=
        A.powerset.filter (fun M => (M : Set ℕ).Pairwise Nat.Coprime)
      have hFne : F.Nonempty :=
        ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset A), by simp⟩⟩
      obtain ⟨M, hMF, hMmax⟩ := Finset.exists_max_image F Finset.card hFne
      have hMsub : M ⊆ A := Finset.mem_powerset.mp (Finset.mem_filter.mp hMF).1
      have hMpair : (M : Set ℕ).Pairwise Nat.Coprime := (Finset.mem_filter.mp hMF).2
      have hMcard : M.card ≤ r - 1 := by
        by_contra hgt
        obtain ⟨S, hSM, hScard⟩ := Finset.exists_subset_card_eq (by omega : r ≤ M.card)
        refine hno S (hSM.trans hMsub) hScard ⟨1, by omega, ?_, ?_⟩
        · intro a ha b hb hab
          exact hMpair (Finset.mem_coe.mpr (hSM (Finset.mem_coe.mp ha)))
            (Finset.mem_coe.mpr (hSM (Finset.mem_coe.mp hb))) hab
        · intro a _
          exact ⟨a, (one_mul a).symm, Nat.gcd_one_right a⟩
      let P : Finset ℕ := M.biUnion Nat.primeFactors
      have hPprime : ∀ p ∈ P, p.Prime := by
        intro p hp
        rcases Finset.mem_biUnion.mp hp with ⟨m, _, hpm⟩
        exact Nat.prime_of_mem_primeFactors hpm
      have hPcard : P.card ≤ (r - 1) * k := by
        calc P.card ≤ ∑ m ∈ M, m.primeFactors.card := Finset.card_biUnion_le
          _ ≤ ∑ _m ∈ M, k := Finset.sum_le_sum fun m hm => by
                have h1 := erdos535_primeFactors_card_le_bigOmega m
                have h2 := (hΩ m (hMsub hm)).2
                omega
          _ = M.card * k := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ (r - 1) * k := Nat.mul_le_mul_right k hMcard
      have hcover_prime : ∀ a ∈ A, ∃ p ∈ P, p ∣ a := by
        intro a ha
        by_contra hnop
        push Not at hnop
        have ha1 : 1 ≤ a := (hΩ a ha).1
        have haO : Ω a = k := (hΩ a ha).2
        have ha_ne1 : a ≠ 1 := by
          intro h1
          rw [h1, ArithmeticFunction.cardFactors_one] at haO
          omega
        have ha_notM : a ∉ M := by
          intro haM
          have hp : a.minFac.Prime := Nat.minFac_prime ha_ne1
          have hdvd : a.minFac ∣ a := Nat.minFac_dvd a
          have hpP : a.minFac ∈ P := Finset.mem_biUnion.mpr
            ⟨a, haM, Nat.mem_primeFactors.mpr ⟨hp, hdvd, by omega⟩⟩
          exact hnop a.minFac hpP hdvd
        have hcop : ∀ m ∈ M, Nat.Coprime a m := by
          intro m hm
          by_contra hnc
          have hg : Nat.gcd a m ≠ 1 := hnc
          let p := (Nat.gcd a m).minFac
          have hp : p.Prime := Nat.minFac_prime hg
          have hpa : p ∣ a := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left a m)
          have hpm : p ∣ m := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right a m)
          have hm0 : m ≠ 0 := by have := (hΩ m (hMsub hm)).1; omega
          have hpP : p ∈ P := Finset.mem_biUnion.mpr
            ⟨m, hm, Nat.mem_primeFactors.mpr ⟨hp, hpm, hm0⟩⟩
          exact hnop p hpP hpa
        have hinsF : insert a M ∈ F := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset ha hMsub), ?_⟩
          intro x hx y hy hxy
          rw [Finset.mem_coe, Finset.mem_insert] at hx hy
          rcases hx with rfl | hxM <;> rcases hy with rfl | hyM
          · exact absurd rfl hxy
          · exact hcop y hyM
          · exact (hcop x hxM).symm
          · exact hMpair hxM hyM hxy
        have hle := hMmax (insert a M) hinsF
        rw [Finset.card_insert_of_notMem ha_notM] at hle
        omega
      let Ape : ℕ → ℕ → Finset ℕ := fun p e => A.filter (fun a => a.factorization p = e)
      have hcover : A ⊆ P.biUnion fun p => (Finset.Icc 1 k).biUnion fun e => Ape p e := by
        intro a ha
        obtain ⟨p, hpP, hpa⟩ := hcover_prime a ha
        have hp : p.Prime := hPprime p hpP
        have ha1 : 1 ≤ a := (hΩ a ha).1
        have ha0 : a ≠ 0 := by omega
        have haO : Ω a = k := (hΩ a ha).2
        let e : ℕ := a.factorization p
        have he1 : 1 ≤ e := (hp.dvd_iff_one_le_factorization ha0).mp hpa
        have hdvd : p ^ e ∣ a := Nat.ordProj_dvd a p
        have hek : e ≤ k := by
          have hmul : p ^ e * (a / p ^ e) = a := Nat.mul_div_cancel' hdvd
          have hq0 : a / p ^ e ≠ 0 := by
            intro h0; rw [h0, mul_zero] at hmul; omega
          have hO := ArithmeticFunction.cardFactors_mul (pow_ne_zero e hp.ne_zero) hq0
          rw [hmul, ArithmeticFunction.cardFactors_apply_prime_pow hp, haO] at hO
          omega
        refine Finset.mem_biUnion.mpr ⟨p, hpP, Finset.mem_biUnion.mpr
          ⟨e, Finset.mem_Icc.mpr ⟨he1, hek⟩, Finset.mem_filter.mpr ⟨ha, rfl⟩⟩⟩
      have hfiber : ∀ p ∈ P, ∀ e ∈ Finset.Icc 1 k,
          (Ape p e).card ≤ r ^ (k - e) * (k - e).factorial := by
        intro p hpP e heI
        have hp : p.Prime := hPprime p hpP
        rcases Finset.mem_Icc.mp heI with ⟨he1, hek⟩
        have hpe_pos : 0 < p ^ e := Nat.pow_pos hp.pos
        have hpe_dvd : ∀ a ∈ Ape p e, p ^ e ∣ a := by
          intro a ha
          have hfac : a.factorization p = e := (Finset.mem_filter.mp ha).2
          have hd : p ^ a.factorization p ∣ a := Nat.ordProj_dvd a p
          rwa [hfac] at hd
        let B : Finset ℕ := (Ape p e).image (fun a => a / p ^ e)
        have hBcard : B.card = (Ape p e).card := by
          refine Finset.card_image_of_injOn ?_
          intro a₁ ha₁ a₂ ha₂ heq
          dsimp only at heq
          have h1 := Nat.mul_div_cancel' (hpe_dvd a₁ (Finset.mem_coe.mp ha₁))
          have h2 := Nat.mul_div_cancel' (hpe_dvd a₂ (Finset.mem_coe.mp ha₂))
          rw [← h1, ← h2, heq]
        have hB_cop : ∀ b ∈ B, Nat.Coprime b (p ^ e) := by
          intro b hb
          rcases Finset.mem_image.mp hb with ⟨a, ha, rfl⟩
          have haA : a ∈ A := (Finset.mem_filter.mp ha).1
          have hfac : a.factorization p = e := (Finset.mem_filter.mp ha).2
          have ha0 : a ≠ 0 := by have := (hΩ a haA).1; omega
          have hc : Nat.Coprime p (a / p ^ a.factorization p) := Nat.coprime_ordCompl hp ha0
          rw [hfac] at hc
          exact hc.symm.pow_right e
        have hB_Ω : AllBigOmega (k - e) B := by
          intro b hb
          rcases Finset.mem_image.mp hb with ⟨a, ha, rfl⟩
          have haA : a ∈ A := (Finset.mem_filter.mp ha).1
          have ha1 : 1 ≤ a := (hΩ a haA).1
          have haO : Ω a = k := (hΩ a haA).2
          have hmul : p ^ e * (a / p ^ e) = a := Nat.mul_div_cancel' (hpe_dvd a ha)
          have hb0 : a / p ^ e ≠ 0 := by intro h0; rw [h0, mul_zero] at hmul; omega
          have hO := ArithmeticFunction.cardFactors_mul (pow_ne_zero e hp.ne_zero) hb0
          rw [hmul, ArithmeticFunction.cardFactors_apply_prime_pow hp, haO] at hO
          exact ⟨Nat.pos_of_ne_zero hb0, by omega⟩
        have hB_no : NoConstantPairwiseGcdCoprimeSubsets r B := by
          rintro T hTB hTcard ⟨d, hd_pos, hTpair, hTquot⟩
          let S : Finset ℕ := T.image (fun b => p ^ e * b)
          have hSsub : S ⊆ A := by
            intro s hs
            rcases Finset.mem_image.mp hs with ⟨b, hbT, rfl⟩
            rcases Finset.mem_image.mp (hTB hbT) with ⟨a, ha, rfl⟩
            rw [Nat.mul_div_cancel' (hpe_dvd a ha)]
            exact (Finset.mem_filter.mp ha).1
          have hScard : S.card = r := by
            rw [← hTcard]
            refine Finset.card_image_of_injOn ?_
            intro b₁ _ b₂ _ heq
            dsimp only at heq
            exact Nat.eq_of_mul_eq_mul_left hpe_pos heq
          refine hno S hSsub hScard ⟨p ^ e * d, Nat.mul_pos hpe_pos hd_pos, ?_, ?_⟩
          · intro s₁ hs₁ s₂ hs₂ hne
            rcases Finset.mem_image.mp (Finset.mem_coe.mp hs₁) with ⟨b₁, hb₁, rfl⟩
            rcases Finset.mem_image.mp (Finset.mem_coe.mp hs₂) with ⟨b₂, hb₂, rfl⟩
            have hbne : b₁ ≠ b₂ := fun h => hne (by rw [h])
            rw [Nat.gcd_mul_left, hTpair hb₁ hb₂ hbne]
          · intro s hs
            rcases Finset.mem_image.mp hs with ⟨b, hbT, rfl⟩
            obtain ⟨c, hbc, hcd⟩ := hTquot b hbT
            refine ⟨c, by rw [hbc]; ring, ?_⟩
            have hcb : c ∣ b := ⟨d, by rw [hbc, mul_comm]⟩
            have hc_pe : Nat.Coprime c (p ^ e) := (hB_cop b (hTB hbT)).coprime_dvd_left hcb
            exact hc_pe.mul_right hcd
        rw [← hBcard]
        exact ih (k - e) (by omega) B hB_Ω hB_no
      have hfac : k * (k - 1).factorial = k.factorial := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
        simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, Nat.factorial_succ]
      calc A.card
          ≤ (P.biUnion fun p => (Finset.Icc 1 k).biUnion fun e => Ape p e).card :=
            Finset.card_le_card hcover
        _ ≤ ∑ p ∈ P, ((Finset.Icc 1 k).biUnion fun e => Ape p e).card := Finset.card_biUnion_le
        _ ≤ ∑ p ∈ P, ∑ e ∈ Finset.Icc 1 k, (Ape p e).card :=
            Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le
        _ ≤ ∑ _p ∈ P, ∑ e ∈ Finset.Icc 1 k, r ^ (k - e) * (k - e).factorial :=
            Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun e he => hfiber p hp e he
        _ = P.card * ∑ j ∈ Finset.range k, r ^ j * j.factorial := by
            rw [Finset.sum_const, smul_eq_mul, erdos535_sum_sub_range]
        _ ≤ P.card * ∑ j ∈ Finset.range k, r ^ j * (k - 1).factorial := by
            refine Nat.mul_le_mul_left _ (Finset.sum_le_sum fun j hj => ?_)
            have hjlt : j < k := Finset.mem_range.mp hj
            exact Nat.mul_le_mul_left _ (Nat.factorial_le (by omega))
        _ = P.card * ((∑ j ∈ Finset.range k, r ^ j) * (k - 1).factorial) := by
            rw [← Finset.sum_mul]
        _ ≤ ((r - 1) * k) * ((∑ j ∈ Finset.range k, r ^ j) * (k - 1).factorial) :=
            Nat.mul_le_mul_right _ hPcard
        _ = ((r - 1) * ∑ j ∈ Finset.range k, r ^ j) * (k * (k - 1).factorial) := by ring
        _ ≤ r ^ k * k.factorial := by
            have hgeo : (r - 1) * ∑ j ∈ Finset.range k, r ^ j ≤ r ^ k := by
              have := erdos535_geom_sum_nat hr k
              omega
            rw [hfac]
            exact Nat.mul_le_mul_right _ hgeo

theorem erdos_535.variants.sunflower_erdos_rado {r : ℕ} (hr : 3 ≤ r) :
    ∃ c_r > (0 : ℝ),
      ∀ k : ℕ, ∀ A : Finset ℕ,
        AllBigOmega k A →
        NoConstantPairwiseGcdCoprimeSubsets r A →
        (A.card : ℝ) ≤ c_r ^ k * (Nat.factorial k) := by
  refine ⟨(r : ℝ), Nat.cast_pos.mpr (by omega), fun k A hΩ hno => ?_⟩
  have hnat := erdos535_main_nat (by omega : 1 ≤ r) k A hΩ hno
  exact_mod_cast hnat

end OpenProofs.Erdos535
