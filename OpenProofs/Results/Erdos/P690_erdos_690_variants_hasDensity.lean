import FormalConjectures.ErdosProblems.«690»
import OpenProofs.Results.Erdos.P692_erdos_692_variants_cambie_three

/-!
# `Erdos690.erdos_690.variants.hasDensity`

Upstream: `Erdos690.erdos_690.variants.hasDensity` (category research solved), `FormalConjectures/ErdosProblems/690.lean` line 71.
Proof idea: For any prime `p` and `k : ℕ`, `kthPrimeFactorSet k p` agrees on all positive integers
with the periodic set `erdos690_periodicSet k p` of integers divisible by `p` and by exactly `k - 1`
primes strictly below `p`. Its period is the primorial `P = p * ∏ q ∈ erdos690_primesLt p, q`.
By `OpenProofs.Erdos692.erdos692_hasDensity_of_periodic`, `erdos690_periodicSet k p` has density
`(erdos690_periodicSet k p ∩ Iio P).ncard / P`, and changing membership at `0` alters partial
densities by at most `1 / n → 0`. By Finset induction on the prime set `F` (Chinese Remainder
Theorem via injectivity and cardinality matching of `n ↦ (n % p, n % M)`), the count of residues
mod `∏ q ∈ F, q` divisible by exactly `A ⊆ F` is `∏ q ∈ F \ A, (q - 1)`, yielding the exact formula
`d_k(p) = (1 / p) * erdos690_prob (erdos690_primesLt p) (k - 1)`.
-/

open Filter
open scoped Topology
open Erdos690

namespace OpenProofs.Erdos690

def erdos690_primesLt (p : ℕ) : Finset ℕ :=
  (Finset.range p).filter Nat.Prime

noncomputable def erdos690_prob (F : Finset ℕ) (r : ℕ) : ℝ :=
  ∑ S ∈ F.powersetCard r,
    (∏ q ∈ S, (1 / (q : ℝ))) * (∏ q ∈ F \ S, (1 - 1 / (q : ℝ)))

def erdos690_periodicSet (k p : ℕ) : Set ℕ :=
  {n : ℕ | p ∣ n ∧ ((erdos690_primesLt p).filter (fun q => q ∣ n)).card = k - 1}

private def erdos690_exactSet (F A : Finset ℕ) : Finset ℕ :=
  (Finset.range (∏ q ∈ F, q)).filter (fun n => ∀ q ∈ F, q ∣ n ↔ q ∈ A)

private lemma erdos690_hasDensity_of_eq_pos {S T : Set ℕ} {d : ℝ}
    (hT : T.HasDensity d) (heq : ∀ n : ℕ, 0 < n → (n ∈ S ↔ n ∈ T)) :
    S.HasDensity d := by
  have hdenS : ∀ n : ℕ, S.partialDensity Set.univ n =
      ((S ∩ Set.Iio n).ncard : ℝ) / (n : ℝ) := by
    intro n
    simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter, Nat.ncard_Iio]
  have hdenT : ∀ n : ℕ, T.partialDensity Set.univ n =
      ((T ∩ Set.Iio n).ncard : ℝ) / (n : ℝ) := by
    intro n
    simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter, Nat.ncard_Iio]
  rw [Set.HasDensity] at hT ⊢
  simp_rw [hdenS]
  simp_rw [hdenT] at hT
  have hlo : Tendsto (fun n : ℕ => ((T ∩ Set.Iio n).ncard : ℝ) / (n : ℝ) - 1 / (n : ℝ))
      atTop (𝓝 d) := by
    have h1 := hT.sub tendsto_one_div_atTop_nhds_zero_nat
    simpa only [sub_zero] using h1
  have hhi : Tendsto (fun n : ℕ => ((T ∩ Set.Iio n).ncard : ℝ) / (n : ℝ) + 1 / (n : ℝ))
      atTop (𝓝 d) := by
    have h1 := hT.add tendsto_one_div_atTop_nhds_zero_nat
    simpa only [add_zero] using h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hsub : T ∩ Set.Iio n ⊆ insert 0 (S ∩ Set.Iio n) := by
      intro x hx
      by_cases hx0 : x = 0
      · subst hx0
        exact Set.mem_insert 0 _
      · exact Set.mem_insert_of_mem 0 ⟨(heq x (by omega)).mpr hx.1, hx.2⟩
    have hfinS : (S ∩ Set.Iio n).Finite := (Set.finite_Iio n).inter_of_right S
    have hins : (insert 0 (S ∩ Set.Iio n)).ncard ≤ (S ∩ Set.Iio n).ncard + 1 := by
      by_cases h0 : 0 ∈ S ∩ Set.Iio n
      · rw [Set.insert_eq_of_mem h0]
        omega
      · rw [Set.ncard_insert_of_notMem h0 hfinS]
    have hle : (T ∩ Set.Iio n).ncard ≤ (S ∩ Set.Iio n).ncard + 1 :=
      le_trans (Set.ncard_le_ncard hsub (hfinS.insert 0)) hins
    have hleR : ((T ∩ Set.Iio n).ncard : ℝ) ≤ ((S ∩ Set.Iio n).ncard : ℝ) + 1 := by
      exact_mod_cast hle
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hn_pos)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hsub : S ∩ Set.Iio n ⊆ insert 0 (T ∩ Set.Iio n) := by
      intro x hx
      by_cases hx0 : x = 0
      · subst hx0
        exact Set.mem_insert 0 _
      · exact Set.mem_insert_of_mem 0 ⟨(heq x (by omega)).mp hx.1, hx.2⟩
    have hfinT : (T ∩ Set.Iio n).Finite := (Set.finite_Iio n).inter_of_right T
    have hins : (insert 0 (T ∩ Set.Iio n)).ncard ≤ (T ∩ Set.Iio n).ncard + 1 := by
      by_cases h0 : 0 ∈ T ∩ Set.Iio n
      · rw [Set.insert_eq_of_mem h0]
        omega
      · rw [Set.ncard_insert_of_notMem h0 hfinT]
    have hle : (S ∩ Set.Iio n).ncard ≤ (T ∩ Set.Iio n).ncard + 1 :=
      le_trans (Set.ncard_le_ncard hsub (hfinT.insert 0)) hins
    have hleR : ((S ∩ Set.Iio n).ncard : ℝ) ≤ ((T ∩ Set.Iio n).ncard : ℝ) + 1 := by
      exact_mod_cast hle
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [← add_div]
    exact div_le_div_of_nonneg_right hleR (le_of_lt hn_pos)

private lemma erdos690_kthPrimeFactorSet_eq_pos (k p : ℕ) (hp : p.Prime) :
    ∀ n : ℕ, 0 < n → (n ∈ kthPrimeFactorSet k p ↔ n ∈ erdos690_periodicSet k p) := by
  intro n hn
  have hn0 : n ≠ 0 := by omega
  have hfilt : n.primeFactors.filter (· < p) =
      (erdos690_primesLt p).filter (fun q => q ∣ n) := by
    ext q
    simp only [Finset.mem_filter, Nat.mem_primeFactors, erdos690_primesLt, Finset.mem_range]
    tauto
  simp only [kthPrimeFactorSet, erdos690_periodicSet, Set.mem_setOf_eq, Nat.mem_primeFactors,
    hfilt]
  exact ⟨fun ⟨_, ⟨_, hpdvd, _⟩, hcard⟩ => ⟨hpdvd, hcard⟩,
    fun ⟨hpdvd, hcard⟩ => ⟨hn, ⟨hp, hpdvd, hn0⟩, hcard⟩⟩

private lemma erdos690_dvd_add_iff {q P x : ℕ} (hqP : q ∣ P) : q ∣ x + P ↔ q ∣ x := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := hqP
    obtain ⟨m, hm⟩ := h
    by_cases hq0 : q = 0
    · subst hq0
      simp only [zero_mul] at hk hm
      have : x = 0 := by omega
      rw [this]
    · refine ⟨m - k, ?_⟩
      have h1 : q * m = x + q * k := by rw [← hk, ← hm]
      have hle : k ≤ m := by
        by_contra hlt
        have hmk : m < k := Nat.lt_of_not_le hlt
        have : q * m < q * k := Nat.mul_lt_mul_of_pos_left hmk (by omega)
        omega
      rw [Nat.mul_sub_left_distrib]
      omega
  · intro h
    exact dvd_add h hqP

private lemma erdos690_dvd_mod_iff {q M n : ℕ} (hqM : q ∣ M) : q ∣ n % M ↔ q ∣ n := by
  have hqmul : q ∣ M * (n / M) := dvd_mul_of_dvd_left hqM (n / M)
  conv_rhs => rw [← Nat.mod_add_div n M]
  exact (erdos690_dvd_add_iff hqmul).symm

private lemma erdos690_exactSet_card (F : Finset ℕ) (hF : ∀ q ∈ F, q.Prime) :
    ∀ A : Finset ℕ, A ⊆ F → (erdos690_exactSet F A).card = ∏ q ∈ F \ A, (q - 1) := by
  induction F using Finset.induction with
  | empty =>
    intro A hA
    have hA0 : A = ∅ := Finset.subset_empty.mp hA
    subst hA0
    simp [erdos690_exactSet]
  | @insert p F hpF ih =>
    intro A hA
    have hp : p.Prime := hF p (Finset.mem_insert_self p F)
    have hF' : ∀ q ∈ F, q.Prime := fun q hq => hF q (Finset.mem_insert_of_mem hq)
    let M : ℕ := ∏ q ∈ F, q
    have hM_pos : 0 < M := Finset.prod_pos fun q hq => (hF' q hq).pos
    have hprod_eq : ∏ q ∈ insert p F, q = p * M := Finset.prod_insert hpF
    have hcop : Nat.Coprime p M := by
      dsimp only [M]
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hne : p ≠ q := fun h => hpF (h ▸ hq)
      exact (Nat.coprime_primes hp (hF' q hq)).mpr hne
    let S : Finset ℕ := Finset.range (p * M)
    let T : Finset (ℕ × ℕ) := Finset.range p ×ˢ Finset.range M
    let φ : ℕ → ℕ × ℕ := fun n => (n % p, n % M)
    have hφ_sub : S.image φ ⊆ T := by
      intro y hy
      obtain ⟨n, -, rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt n hp.pos),
        Finset.mem_range.mpr (Nat.mod_lt n hM_pos)⟩
    have hφ_inj : Set.InjOn φ (S : Set ℕ) := by
      intro n₁ hn₁ n₂ hn₂ hφeq
      have h1 : n₁ < p * M := Finset.mem_range.mp (Finset.mem_coe.mp hn₁)
      have h2 : n₂ < p * M := Finset.mem_range.mp (Finset.mem_coe.mp hn₂)
      have hmp : n₁ % p = n₂ % p := congrArg Prod.fst hφeq
      have hmM : n₁ % M = n₂ % M := congrArg Prod.snd hφeq
      rcases le_total n₁ n₂ with hle | hle
      · have hdp : p ∣ n₂ - n₁ := (Nat.modEq_iff_dvd' hle).mp hmp
        have hdM : M ∣ n₂ - n₁ := (Nat.modEq_iff_dvd' hle).mp hmM
        have hd : p * M ∣ n₂ - n₁ := hcop.mul_dvd_of_dvd_of_dvd hdp hdM
        have hzero : n₂ - n₁ = 0 := Nat.eq_zero_of_dvd_of_lt hd (by omega)
        omega
      · have hdp : p ∣ n₁ - n₂ := (Nat.modEq_iff_dvd' hle).mp hmp.symm
        have hdM : M ∣ n₁ - n₂ := (Nat.modEq_iff_dvd' hle).mp hmM.symm
        have hd : p * M ∣ n₁ - n₂ := hcop.mul_dvd_of_dvd_of_dvd hdp hdM
        have hzero : n₁ - n₂ = 0 := Nat.eq_zero_of_dvd_of_lt hd (by omega)
        omega
    have hφ_surj : S.image φ = T := by
      refine Finset.eq_of_subset_of_card_le hφ_sub ?_
      rw [Finset.card_image_of_injOn hφ_inj]
      simp [S, T]
    have hmem_exact : ∀ n < p * M,
        n ∈ erdos690_exactSet (insert p F) A ↔
          (p ∣ n ↔ p ∈ A) ∧ n % M ∈ erdos690_exactSet F (A.erase p) := by
      intro n hn
      simp only [erdos690_exactSet, hprod_eq, Finset.mem_filter, Finset.mem_range,
        Finset.mem_insert, Finset.mem_erase]
      have hmodlt : n % M < M := Nat.mod_lt n hM_pos
      constructor
      · rintro ⟨-, hall⟩
        refine ⟨hall p (Or.inl rfl), hmodlt, fun q hq => ?_⟩
        have hqp : q ≠ p := fun h => hpF (h ▸ hq)
        have hqM : q ∣ M := Finset.dvd_prod_of_mem (fun x => x) hq
        rw [erdos690_dvd_mod_iff hqM, hall q (Or.inr hq)]
        exact ⟨fun h => ⟨hqp, h⟩, fun h => h.2⟩
      · rintro ⟨hpA, -, hallF⟩
        refine ⟨hn, fun q hq => ?_⟩
        rcases hq with rfl | hq
        · exact hpA
        · have hqp : q ≠ p := fun h => hpF (h ▸ hq)
          have hqM : q ∣ M := Finset.dvd_prod_of_mem (fun x => x) hq
          rw [← erdos690_dvd_mod_iff hqM, hallF q hq]
          exact ⟨fun h => h.2, fun h => ⟨hqp, h⟩⟩
    have hsubS : erdos690_exactSet (insert p F) A ⊆ S := by
      intro n hn
      simp only [erdos690_exactSet, hprod_eq, Finset.mem_filter] at hn
      exact hn.1
    have hA_erase_sub : A.erase p ⊆ F := by
      intro q hq
      have hq' := Finset.mem_erase.mp hq
      rcases Finset.mem_insert.mp (hA hq'.2) with rfl | hqF
      · exact False.elim (hq'.1 rfl)
      · exact hqF
    by_cases hpA : p ∈ A
    · have himg : (erdos690_exactSet (insert p F) A).image φ =
          ({0} : Finset ℕ) ×ˢ erdos690_exactSet F (A.erase p) := by
        ext ⟨a, b⟩
        simp only [Finset.mem_image, Finset.mem_product, Finset.mem_singleton]
        constructor
        · rintro ⟨n, hn, hφn⟩
          have hnlt : n < p * M := Finset.mem_range.mp (hsubS hn)
          have hme := (hmem_exact n hnlt).mp hn
          have hpn : p ∣ n := hme.1.mpr hpA
          have ha : n % p = a := congrArg Prod.fst hφn
          have hb : n % M = b := congrArg Prod.snd hφn
          exact ⟨by rw [← ha, Nat.mod_eq_zero_of_dvd hpn], hb ▸ hme.2⟩
        · rintro ⟨rfl, hb⟩
          have hmemT : (0, b) ∈ T := by
            refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr hp.pos, ?_⟩
            exact (Finset.mem_filter.mp hb).1
          rw [← hφ_surj] at hmemT
          obtain ⟨n, hnS, hφn⟩ := Finset.mem_image.mp hmemT
          have hnlt : n < p * M := Finset.mem_range.mp hnS
          have ha : n % p = 0 := congrArg Prod.fst hφn
          have hbe : n % M = b := congrArg Prod.snd hφn
          refine ⟨n, (hmem_exact n hnlt).mpr ?_, hφn⟩
          exact ⟨⟨fun _ => hpA, fun _ => Nat.dvd_of_mod_eq_zero ha⟩, hbe.symm ▸ hb⟩
      have hcard : (erdos690_exactSet (insert p F) A).card =
          (erdos690_exactSet F (A.erase p)).card := by
        have h1 := Finset.card_image_of_injOn (hφ_inj.mono (Finset.coe_subset.mpr hsubS))
        rw [himg, Finset.card_product, Finset.card_singleton, one_mul] at h1
        exact h1.symm
      have hsdiff : insert p F \ A = F \ A.erase p := by
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
        by_cases hqp : q = p
        · subst hqp
          simp [hpF, hpA]
        · simp [hqp]
      rw [hcard, ih hF' (A.erase p) hA_erase_sub, hsdiff]
    · have himg : (erdos690_exactSet (insert p F) A).image φ =
          Finset.Ico 1 p ×ˢ erdos690_exactSet F (A.erase p) := by
        ext ⟨a, b⟩
        simp only [Finset.mem_image, Finset.mem_product, Finset.mem_Ico]
        constructor
        · rintro ⟨n, hn, hφn⟩
          have hnlt : n < p * M := Finset.mem_range.mp (hsubS hn)
          have hme := (hmem_exact n hnlt).mp hn
          have hpn : ¬ p ∣ n := fun h => hpA (hme.1.mp h)
          have ha : n % p = a := congrArg Prod.fst hφn
          have hb : n % M = b := congrArg Prod.snd hφn
          have ha_pos : 1 ≤ a := by
            have : n % p ≠ 0 := fun h0 => hpn (Nat.dvd_of_mod_eq_zero h0)
            omega
          have ha_lt : a < p := by
            rw [← ha]
            exact Nat.mod_lt n hp.pos
          exact ⟨⟨ha_pos, ha_lt⟩, hb ▸ hme.2⟩
        · rintro ⟨⟨ha1, hap⟩, hb⟩
          have hmemT : (a, b) ∈ T := by
            refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr hap, ?_⟩
            exact (Finset.mem_filter.mp hb).1
          rw [← hφ_surj] at hmemT
          obtain ⟨n, hnS, hφn⟩ := Finset.mem_image.mp hmemT
          have hnlt : n < p * M := Finset.mem_range.mp hnS
          have ha : n % p = a := congrArg Prod.fst hφn
          have hbe : n % M = b := congrArg Prod.snd hφn
          refine ⟨n, (hmem_exact n hnlt).mpr ?_, hφn⟩
          have hpn : ¬ p ∣ n := fun h => by
            have := Nat.mod_eq_zero_of_dvd h
            omega
          exact ⟨⟨fun h => False.elim (hpn h), fun h => False.elim (hpA h)⟩, hbe.symm ▸ hb⟩
      have hcard : (erdos690_exactSet (insert p F) A).card =
          (p - 1) * (erdos690_exactSet F (A.erase p)).card := by
        have h1 := Finset.card_image_of_injOn (hφ_inj.mono (Finset.coe_subset.mpr hsubS))
        rw [himg, Finset.card_product, Nat.card_Ico] at h1
        exact h1.symm
      have hsdiff : insert p F \ A = insert p (F \ A.erase p) := by
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
        by_cases hqp : q = p
        · subst hqp
          simp [hpA]
        · simp [hqp]
      have hp_not_sdiff : p ∉ F \ A.erase p := fun h => hpF (Finset.mem_sdiff.mp h).1
      rw [hcard, ih hF' (A.erase p) hA_erase_sub, hsdiff, Finset.prod_insert hp_not_sdiff]

private lemma erdos690_prob_term_eq {F S : Finset ℕ} (hF : ∀ q ∈ F, q.Prime) (hSF : S ⊆ F) :
    (∏ q ∈ S, (1 / (q : ℝ))) * (∏ q ∈ F \ S, (1 - 1 / (q : ℝ))) =
      ((∏ q ∈ F \ S, (q - 1) : ℕ) : ℝ) / ((∏ q ∈ F, q : ℕ) : ℝ) := by
  have h1 : ∏ q ∈ S, (1 / (q : ℝ)) = 1 / ∏ q ∈ S, (q : ℝ) := by
    rw [Finset.prod_div_distrib, Finset.prod_const_one]
  have h2 : ∏ q ∈ F \ S, (1 - 1 / (q : ℝ)) =
      (∏ q ∈ F \ S, ((q - 1 : ℕ) : ℝ)) / (∏ q ∈ F \ S, (q : ℝ)) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun q hq => ?_
    have hqF : q ∈ F := (Finset.mem_sdiff.mp hq).1
    have hq1 : 1 ≤ q := (hF q hqF).one_le
    have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hF q hqF).ne_zero
    rw [Nat.cast_sub hq1, Nat.cast_one, sub_div, div_self hq_ne]
  rw [h1, h2, div_mul_div_comm, one_mul, mul_comm (∏ q ∈ S, (q : ℝ)),
    Finset.prod_sdiff hSF]
  simp only [Nat.cast_prod]

theorem erdos690_hasDensity_formula (k p : ℕ) (hp : p.Prime) :
    (kthPrimeFactorSet k p).HasDensity
      ((1 / (p : ℝ)) * erdos690_prob (erdos690_primesLt p) (k - 1)) := by
  let F : Finset ℕ := erdos690_primesLt p
  have hpF : p ∉ F := by
    simp [F, erdos690_primesLt]
  have hF : ∀ q ∈ F, q.Prime := fun q hq => (Finset.mem_filter.mp hq).2
  have hFins : ∀ q ∈ insert p F, q.Prime := by
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hqF
    · exact hp
    · exact hF q hqF
  let P : ℕ := ∏ q ∈ insert p F, q
  have hP_eq : P = p * ∏ q ∈ F, q := Finset.prod_insert hpF
  have hP_pos : 0 < P := Finset.prod_pos fun q hq => (hFins q hq).pos
  have hper : ∀ x : ℕ, x + P ∈ erdos690_periodicSet k p ↔ x ∈ erdos690_periodicSet k p := by
    intro x
    have hpdvd : p ∣ P := Finset.dvd_prod_of_mem (fun q => q) (Finset.mem_insert_self p F)
    have hfilt : F.filter (fun q => q ∣ x + P) = F.filter (fun q => q ∣ x) := by
      ext q
      simp only [Finset.mem_filter]
      constructor <;> intro ⟨hqF, hq⟩
      · have hqP : q ∣ P := Finset.dvd_prod_of_mem (fun r => r) (Finset.mem_insert_of_mem hqF)
        exact ⟨hqF, (erdos690_dvd_add_iff hqP).mp hq⟩
      · have hqP : q ∣ P := Finset.dvd_prod_of_mem (fun r => r) (Finset.mem_insert_of_mem hqF)
        exact ⟨hqF, (erdos690_dvd_add_iff hqP).mpr hq⟩
    simp only [erdos690_periodicSet, Set.mem_setOf_eq]
    change (p ∣ x + P ∧ (F.filter (fun q => q ∣ x + P)).card = k - 1) ↔
      (p ∣ x ∧ (F.filter (fun q => q ∣ x)).card = k - 1)
    rw [erdos690_dvd_add_iff hpdvd, hfilt]
  have hper_den : (erdos690_periodicSet k p).HasDensity
      (((erdos690_periodicSet k p ∩ Set.Iio P).ncard : ℝ) / (P : ℝ)) :=
    OpenProofs.Erdos692.erdos692_hasDensity_of_periodic hP_pos hper
  have hcount : (erdos690_periodicSet k p ∩ Set.Iio P).ncard =
      ∑ S ∈ F.powersetCard (k - 1), ∏ q ∈ F \ S, (q - 1) := by
    let U : Finset ℕ := (Finset.range P).filter
      (fun n => p ∣ n ∧ (F.filter (fun q => q ∣ n)).card = k - 1)
    have hset : erdos690_periodicSet k p ∩ Set.Iio P = (U : Set ℕ) := by
      ext n
      simp only [Set.mem_inter_iff, erdos690_periodicSet, Set.mem_setOf_eq, Set.mem_Iio,
        Finset.mem_coe, U, Finset.mem_filter, Finset.mem_range]
      tauto
    rw [hset, Set.ncard_coe_finset]
    have hbiU : U = (F.powersetCard (k - 1)).biUnion
        (fun S => erdos690_exactSet (insert p F) (insert p S)) := by
      ext n
      simp only [U, Finset.mem_filter, Finset.mem_range, Finset.mem_biUnion,
        Finset.mem_powersetCard, erdos690_exactSet]
      constructor
      · intro ⟨hnP, hpn, hcard⟩
        refine ⟨F.filter (fun q => q ∣ n), ⟨Finset.filter_subset _ _, hcard⟩, hnP, fun q hq => ?_⟩
        rcases Finset.mem_insert.mp hq with rfl | hqF
        · exact ⟨fun _ => Finset.mem_insert_self _ _, fun _ => hpn⟩
        · have hqp : q ≠ p := fun h => hpF (h ▸ hqF)
          simp only [Finset.mem_insert, Finset.mem_filter, hqp, false_or]
          exact ⟨fun h => ⟨hqF, h⟩, fun h => h.2⟩
      · rintro ⟨S, ⟨hSF, hScard⟩, hnP, hall⟩
        have hpn : p ∣ n := (hall p (Finset.mem_insert_self p F)).mpr (Finset.mem_insert_self p S)
        have hfeq : F.filter (fun q => q ∣ n) = S := by
          ext q
          simp only [Finset.mem_filter]
          constructor
          · intro ⟨hqF, hqn⟩
            have hqp : q ≠ p := fun h => hpF (h ▸ hqF)
            have hmem := (hall q (Finset.mem_insert_of_mem hqF)).mp hqn
            exact (Finset.mem_insert.mp hmem).resolve_left hqp
          · intro hqS
            have hqF : q ∈ F := hSF hqS
            exact ⟨hqF, (hall q (Finset.mem_insert_of_mem hqF)).mpr (Finset.mem_insert_of_mem hqS)⟩
        exact ⟨hnP, hpn, hfeq ▸ hScard⟩
    have hdisj : Set.PairwiseDisjoint (F.powersetCard (k - 1) : Set (Finset ℕ))
        (fun S => erdos690_exactSet (insert p F) (insert p S)) := by
      intro S₁ hS₁ S₂ hS₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro n hn₁ hn₂
      apply hne
      have hSF₁ : S₁ ⊆ F := (Finset.mem_powersetCard.mp (Finset.mem_coe.mp hS₁)).1
      have hSF₂ : S₂ ⊆ F := (Finset.mem_powersetCard.mp (Finset.mem_coe.mp hS₂)).1
      have hall₁ := (Finset.mem_filter.mp hn₁).2
      have hall₂ := (Finset.mem_filter.mp hn₂).2
      ext q
      constructor
      · intro hq₁
        have hqF : q ∈ F := hSF₁ hq₁
        have hqp : q ≠ p := fun h => hpF (h ▸ hqF)
        have hqn : q ∣ n := (hall₁ q (Finset.mem_insert_of_mem hqF)).mpr (Finset.mem_insert_of_mem hq₁)
        exact (Finset.mem_insert.mp ((hall₂ q (Finset.mem_insert_of_mem hqF)).mp hqn)).resolve_left hqp
      · intro hq₂
        have hqF : q ∈ F := hSF₂ hq₂
        have hqp : q ≠ p := fun h => hpF (h ▸ hqF)
        have hqn : q ∣ n := (hall₂ q (Finset.mem_insert_of_mem hqF)).mpr (Finset.mem_insert_of_mem hq₂)
        exact (Finset.mem_insert.mp ((hall₁ q (Finset.mem_insert_of_mem hqF)).mp hqn)).resolve_left hqp
    rw [hbiU, Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl fun S hS => ?_
    have hSF : S ⊆ F := (Finset.mem_powersetCard.mp hS).1
    have hcardS := erdos690_exactSet_card (insert p F) hFins (insert p S)
      (Finset.insert_subset_insert p hSF)
    have hsdiff : insert p F \ insert p S = F \ S := by
      ext q
      simp only [Finset.mem_sdiff, Finset.mem_insert]
      by_cases hqp : q = p
      · subst hqp
        simp [hpF]
      · simp [hqp]
    rw [hcardS, hsdiff]
  have hd_eq : (((erdos690_periodicSet k p ∩ Set.Iio P).ncard : ℝ) / (P : ℝ)) =
      (1 / (p : ℝ)) * erdos690_prob F (k - 1) := by
    rw [hcount, erdos690_prob, Finset.mul_sum]
    have hPR : (P : ℝ) = (p : ℝ) * ((∏ q ∈ F, q : ℕ) : ℝ) := by
      rw [hP_eq]
      simp only [Nat.cast_mul]
    rw [hPR, Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun S hS => ?_
    have hSF : S ⊆ F := (Finset.mem_powersetCard.mp hS).1
    rw [erdos690_prob_term_eq hF hSF, div_mul_div_comm, one_mul]
  rw [hd_eq] at hper_den
  exact erdos690_hasDensity_of_eq_pos hper_den (erdos690_kthPrimeFactorSet_eq_pos k p hp)

theorem erdos690_prob_empty_zero : erdos690_prob ∅ 0 = 1 := by
  simp [erdos690_prob]

theorem erdos690_prob_empty_succ (r : ℕ) : erdos690_prob ∅ (r + 1) = 0 := by
  have h : (∅ : Finset ℕ).powersetCard (r + 1) = ∅ :=
    Finset.powersetCard_eq_empty.mpr (by simp)
  simp [erdos690_prob, h]

theorem erdos690_prob_insert_zero {q : ℕ} {F : Finset ℕ} (hq : q ∉ F) :
    erdos690_prob (insert q F) 0 = (1 - 1 / (q : ℝ)) * erdos690_prob F 0 := by
  simp [erdos690_prob, Finset.prod_insert hq]

theorem erdos690_prob_insert_succ {q : ℕ} {F : Finset ℕ} (hq : q ∉ F) (r : ℕ) :
    erdos690_prob (insert q F) (r + 1) =
      (1 / (q : ℝ)) * erdos690_prob F r + (1 - 1 / (q : ℝ)) * erdos690_prob F (r + 1) := by
  unfold erdos690_prob
  rw [Finset.powersetCard_succ_insert hq r]
  have hdisj : Disjoint (F.powersetCard (r + 1)) ((F.powersetCard r).image (insert q)) := by
    rw [Finset.disjoint_left]
    intro S hS₁ hS₂
    obtain ⟨T, -, rfl⟩ := Finset.mem_image.mp hS₂
    exact hq ((Finset.mem_powersetCard.mp hS₁).1 (Finset.mem_insert_self q T))
  rw [Finset.sum_union hdisj, add_comm]
  congr 1
  · have hinj : Set.InjOn (insert q) (F.powersetCard r : Set (Finset ℕ)) := by
      intro S₁ hS₁ S₂ hS₂ hEq
      have hq1 : q ∉ S₁ := fun h => hq ((Finset.mem_powersetCard.mp (Finset.mem_coe.mp hS₁)).1 h)
      have hq2 : q ∉ S₂ := fun h => hq ((Finset.mem_powersetCard.mp (Finset.mem_coe.mp hS₂)).1 h)
      ext x
      by_cases hxq : x = q
      · subst hxq
        simp [hq1, hq2]
      · have := Finset.ext_iff.mp hEq x
        simpa [hxq] using this
    rw [Finset.sum_image hinj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS => ?_
    have hqS : q ∉ S := fun h => hq ((Finset.mem_powersetCard.mp hS).1 h)
    have hsdiff : insert q F \ insert q S = F \ S := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_insert]
      by_cases hxq : x = q
      · subst hxq
        simp [hq]
      · simp [hxq]
    rw [Finset.prod_insert hqS, hsdiff]
    ring
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS => ?_
    have hqS : q ∉ S := fun h => hq ((Finset.mem_powersetCard.mp hS).1 h)
    have hsdiff : insert q F \ S = insert q (F \ S) := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_insert]
      by_cases hxq : x = q
      · subst hxq
        simp [hqS]
      · simp [hxq]
    have hq_not_sdiff : q ∉ F \ S := fun h => hq (Finset.mem_sdiff.mp h).1
    rw [hsdiff, Finset.prod_insert hq_not_sdiff]
    ring

theorem erdos_690.variants.hasDensity (k p : ℕ) (hk : 1 ≤ k) (hp : p.Prime) :
    ∃ δ : ℝ, (kthPrimeFactorSet k p).HasDensity δ :=
  ⟨(1 / (p : ℝ)) * erdos690_prob (erdos690_primesLt p) (k - 1),
    erdos690_hasDensity_formula k p hp⟩

end OpenProofs.Erdos690
