import FormalConjectures.ErdosProblems.«947»

/-!
# `Erdos947.erdos_947`

Upstream: `Erdos947.erdos_947` (category research solved), `FormalConjectures/ErdosProblems/947.lean` line 51.
Proof idea: Mirsky–Newman finite root-of-unity argument. Given a strict exact covering system of
`ℤ`, extract the distinct positive integer generators `m i ≥ 2` of the modulus ideals, let `M` be
the maximum modulus (attained uniquely at `i_max`), let `L = ∏ i, m i`, and set
`ζ = exp(2πi / M)`. Evaluating `∑ k ∈ range L, ζ ^ k` directly gives `0` because `ζ ^ L = 1` and
`ζ ≠ 1`. Partitioning `range L` by the pairwise disjoint cosets reduces each coset sum to a finite
geometric sum with ratio `ζ ^ (m i)`: every term with `i ≠ i_max` vanishes because `0 < m i < M`
implies `ζ ^ (m i) ≠ 1` while `(ζ ^ (m i)) ^ (L / m i) = ζ ^ L = 1`, leaving only the nonzero
contribution `ζ ^ (r i_max) * (L / M)` from `i_max`, a contradiction.
-/

open Function
open Erdos947
open scoped Pointwise

namespace OpenProofs.Erdos947

theorem erdos_947 : ¬ ∃ c : StrictCoveringSystem ℤ, Pairwise (Disjoint on c.coset) := by
  rintro ⟨c, hdisj⟩
  let : Fintype c.ι := c.fintypeIndex
  classical
  let m : c.ι → ℕ := fun i => (Submodule.IsPrincipal.generator (c.moduli i)).natAbs
  have hm_span : ∀ i : c.ι, c.moduli i = Ideal.span {(m i : ℤ)} := by
    intro i
    have hgen : Ideal.span {Submodule.IsPrincipal.generator (c.moduli i)} = c.moduli i :=
      Submodule.IsPrincipal.span_singleton_generator (c.moduli i)
    rw [← hgen]
    rcases Int.natAbs_eq (Submodule.IsPrincipal.generator (c.moduli i)) with h | h
    · rw [← h]
    · rw [h, Ideal.span_singleton_neg]
  have hm_ge_two : ∀ i : c.ι, 2 ≤ m i := by
    intro i
    by_contra hlt
    have hcases : m i = 0 ∨ m i = 1 := by omega
    rcases hcases with h0 | h1
    · apply c.ne_bot i
      rw [hm_span i, h0]
      simp
    · apply c.ne_top i
      rw [hm_span i, h1]
      simp
  have hm_inj : Function.Injective m := by
    intro i j hij
    apply c.injective_moduli
    rw [hm_span i, hm_span j, hij]
  have hmem_coset : ∀ (i : c.ι) (x : ℤ), x ∈ c.coset i ↔ (m i : ℤ) ∣ (x - c.residue i) := by
    intro i x
    constructor
    · intro hx
      change x ∈ ({c.residue i} : Set ℤ) + (c.moduli i : Set ℤ) at hx
      rcases Set.mem_add.mp hx with ⟨a, ha, b, hb, hab⟩
      have ha' : a = c.residue i := Set.mem_singleton_iff.mp ha
      have hb' : b ∈ Ideal.span {(m i : ℤ)} := by
        simpa [hm_span i] using hb
      have hdvd : (m i : ℤ) ∣ b := Ideal.mem_span_singleton.mp hb'
      have hsub : x - c.residue i = b := by linarith
      rwa [hsub]
    · intro hdvd
      have hb : x - c.residue i ∈ c.moduli i := by
        rw [hm_span i]
        exact Ideal.mem_span_singleton.mpr hdvd
      change x ∈ ({c.residue i} : Set ℤ) + (c.moduli i : Set ℤ)
      exact Set.mem_add.mpr ⟨c.residue i, Set.mem_singleton _, x - c.residue i, hb, by ring⟩
  have hnonempty : (Finset.univ : Finset c.ι).Nonempty := by
    have h0 : (0 : ℤ) ∈ ⋃ i, c.coset i := by
      rw [c.iUnion_cosets]
      exact Set.mem_univ 0
    rcases Set.mem_iUnion.mp h0 with ⟨i, _⟩
    exact ⟨i, Finset.mem_univ i⟩
  obtain ⟨i_max, -, hi_max⟩ := Finset.exists_max_image (Finset.univ : Finset c.ι) m hnonempty
  set M : ℕ := m i_max
  have hM_ge_two : 2 ≤ M := hm_ge_two i_max
  have hm_lt_M : ∀ i : c.ι, i ≠ i_max → m i < M := by
    intro i hi
    have hle : m i ≤ M := hi_max i (Finset.mem_univ i)
    have hne : m i ≠ M := fun h => hi (hm_inj h)
    omega
  set L : ℕ := ∏ i : c.ι, m i
  have hL_pos : 0 < L := by
    refine Finset.prod_pos fun i _ => ?_
    have := hm_ge_two i
    omega
  have hm_dvd_L : ∀ i : c.ι, m i ∣ L := fun i =>
    Finset.dvd_prod_of_mem m (Finset.mem_univ i)
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (M : ℂ))
  have hM_ne : (M : ℂ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
  have hζ_pow : ∀ k : ℕ, ζ ^ k = Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (M : ℂ)) := by
    intro k
    rw [show ζ ^ k = Complex.exp ((k : ℂ) * (2 * Real.pi * Complex.I / (M : ℂ))) from
      (Complex.exp_nat_mul _ k).symm]
    congr 1
    ring
  have hζ_pow_eq_one : ∀ k : ℕ, ζ ^ k = 1 ↔ M ∣ k := by
    intro k
    rw [hζ_pow k, Complex.exp_eq_one_iff]
    constructor
    · rintro ⟨n, hn⟩
      have h2piI : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      have hmul : (2 : ℂ) * Real.pi * Complex.I * (k : ℂ) =
          (2 : ℂ) * Real.pi * Complex.I * ((n : ℂ) * (M : ℂ)) := by
        have h1 : (2 : ℂ) * Real.pi * Complex.I * (k : ℂ) =
            (n : ℂ) * (2 * Real.pi * Complex.I) * (M : ℂ) := (div_eq_iff hM_ne).mp hn
        rw [h1]
        ring
      have hcast : (k : ℂ) = (n : ℂ) * (M : ℂ) := mul_left_cancel₀ h2piI hmul
      have hint : (k : ℤ) = n * (M : ℤ) := by
        exact_mod_cast hcast
      have hdvd_int : (M : ℤ) ∣ (k : ℤ) := ⟨n, by linarith⟩
      exact Int.natCast_dvd_natCast.mp hdvd_int
    · rintro ⟨d, rfl⟩
      refine ⟨(d : ℤ), ?_⟩
      push_cast
      field_simp [hM_ne]
  have hζ_M : ζ ^ M = 1 := (hζ_pow_eq_one M).mpr dvd_rfl
  have hζ_L : ζ ^ L = 1 := (hζ_pow_eq_one L).mpr (hm_dvd_L i_max)
  have hζ_ne_one : ζ ≠ 1 := by
    intro h
    have hdvd : M ∣ 1 := (hζ_pow_eq_one 1).mp (by simpa using h)
    have hle : M ≤ 1 := Nat.le_of_dvd zero_lt_one hdvd
    omega
  have hζ_mi_ne_one : ∀ i : c.ι, i ≠ i_max → ζ ^ (m i) ≠ 1 := by
    intro i hi h
    have hdvd : M ∣ m i := (hζ_pow_eq_one (m i)).mp h
    have hpos : 0 < m i := by have := hm_ge_two i; omega
    have hle : M ≤ m i := Nat.le_of_dvd hpos hdvd
    have hlt : m i < M := hm_lt_M i hi
    omega
  have hsum_zero : ∑ k ∈ Finset.range L, ζ ^ k = 0 := by
    rw [geom_sum_eq hζ_ne_one L, hζ_L, sub_self, zero_div]
  let S : c.ι → Finset ℕ := fun i =>
    (Finset.range L).filter (fun k : ℕ => (k : ℤ) ∈ c.coset i)
  have hS_disj : ((Finset.univ : Finset c.ι) : Set c.ι).PairwiseDisjoint S := by
    intro i _ j _ hij
    refine Finset.disjoint_left.mpr fun k hki hkj => ?_
    have hi : (k : ℤ) ∈ c.coset i := (Finset.mem_filter.mp hki).2
    have hj : (k : ℤ) ∈ c.coset j := (Finset.mem_filter.mp hkj).2
    exact Set.disjoint_left.mp (hdisj hij) hi hj
  have hS_biUnion : (Finset.univ : Finset c.ι).biUnion S = Finset.range L := by
    ext k
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, S, Finset.mem_filter]
    constructor
    · rintro ⟨_, hk, _⟩
      exact hk
    · intro hk
      have hcov : (k : ℤ) ∈ ⋃ i, c.coset i := by
        rw [c.iUnion_cosets]
        exact Set.mem_univ (k : ℤ)
      rcases Set.mem_iUnion.mp hcov with ⟨i, hi⟩
      exact ⟨i, hk, hi⟩
  let r : c.ι → ℕ := fun i => (c.residue i % (m i : ℤ)).toNat
  let q : c.ι → ℕ := fun i => L / m i
  have hq_mul : ∀ i : c.ι, q i * m i = L := fun i => Nat.div_mul_cancel (hm_dvd_L i)
  have hq_pos : ∀ i : c.ι, 0 < q i := by
    intro i
    have hqm := hq_mul i
    nlinarith
  have hr_cast : ∀ i : c.ι, (r i : ℤ) = c.residue i % (m i : ℤ) := by
    intro i
    have hm_pos : (0 : ℤ) < (m i : ℤ) := by have := hm_ge_two i; omega
    exact Int.toNat_of_nonneg (Int.emod_nonneg (c.residue i) (ne_of_gt hm_pos))
  have hr_lt : ∀ i : c.ι, r i < m i := by
    intro i
    have hm_pos : (0 : ℤ) < (m i : ℤ) := by have := hm_ge_two i; omega
    have hlt : c.residue i % (m i : ℤ) < (m i : ℤ) := Int.emod_lt_of_pos (c.residue i) hm_pos
    have hrc := hr_cast i
    omega
  have hS_eq : ∀ i : c.ι, S i = (Finset.range (q i)).image (fun t => r i + t * m i) := by
    intro i
    have hdiv_mod : (m i : ℤ) * (c.residue i / (m i : ℤ)) + (r i : ℤ) = c.residue i := by
      have hm_ne : (m i : ℤ) ≠ 0 := by have := hm_ge_two i; omega
      have h : c.residue i % (m i : ℤ) + (m i : ℤ) * (c.residue i / (m i : ℤ)) = c.residue i :=
        ((Int.ediv_emod_unique'' (a := c.residue i) hm_ne).mp ⟨rfl, rfl⟩).1
      rw [hr_cast i]
      linarith
    ext k
    simp only [S, Finset.mem_filter, Finset.mem_range, Finset.mem_image, hmem_coset]
    constructor
    · rintro ⟨hkL, ⟨z, hz⟩⟩
      let u : ℤ := z + c.residue i / (m i : ℤ)
      have hku : (k : ℤ) - (r i : ℤ) = (m i : ℤ) * u := by
        dsimp only [u]
        linarith
      have hm_pos : (0 : ℤ) < (m i : ℤ) := by have := hm_ge_two i; omega
      have hr_lt_i : (r i : ℤ) < (m i : ℤ) := by exact_mod_cast hr_lt i
      have hu_nonneg : 0 ≤ u := by nlinarith
      have hut : (u.toNat : ℤ) = u := Int.toNat_of_nonneg hu_nonneg
      have hkeq : k = r i + u.toNat * m i := by
        have hcast : (k : ℤ) = (r i : ℤ) + (u.toNat : ℤ) * (m i : ℤ) := by
          rw [hut, mul_comm u]
          linarith
        exact_mod_cast hcast
      refine ⟨u.toNat, ?_, hkeq.symm⟩
      have hqm := hq_mul i
      have hm_pos_nat : 0 < m i := by have := hm_ge_two i; omega
      nlinarith
    · rintro ⟨t, htq, rfl⟩
      refine ⟨?_, ?_⟩
      · have hqm := hq_mul i
        have hrl := hr_lt i
        nlinarith
      · refine ⟨(t : ℤ) - c.residue i / (m i : ℤ), ?_⟩
        push_cast
        linarith
  have hS_sum : ∀ i : c.ι, ∑ k ∈ S i, ζ ^ k =
      ζ ^ (r i) * ∑ t ∈ Finset.range (q i), (ζ ^ (m i)) ^ t := by
    intro i
    rw [hS_eq i, Finset.sum_image]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [pow_add, mul_comm t (m i), pow_mul]
    · intro a _ b _ hab
      have hm_pos : 0 < m i := by have := hm_ge_two i; omega
      nlinarith
  have hS_sum_ne : ∀ i : c.ι, i ≠ i_max → ∑ k ∈ S i, ζ ^ k = 0 := by
    intro i hi
    rw [hS_sum i, geom_sum_eq (hζ_mi_ne_one i hi) (q i)]
    have hpow : (ζ ^ (m i)) ^ (q i) = 1 := by
      rw [← pow_mul, mul_comm (m i) (q i), hq_mul i, hζ_L]
    rw [hpow, sub_self, zero_div, mul_zero]
  have hS_sum_max : ∑ k ∈ S i_max, ζ ^ k = ζ ^ (r i_max) * (q i_max : ℂ) := by
    rw [hS_sum i_max]
    have hM_eq : ζ ^ (m i_max) = 1 := hζ_M
    simp [hM_eq]
  have htotal : ζ ^ (r i_max) * (q i_max : ℂ) = 0 := by
    calc
      ζ ^ (r i_max) * (q i_max : ℂ) = ∑ k ∈ S i_max, ζ ^ k := hS_sum_max.symm
      _ = ∑ i : c.ι, ∑ k ∈ S i, ζ ^ k :=
        (Finset.sum_eq_single i_max (fun i _ hi => hS_sum_ne i hi)
          (fun h => absurd (Finset.mem_univ i_max) h)).symm
      _ = ∑ k ∈ (Finset.univ : Finset c.ι).biUnion S, ζ ^ k :=
        (Finset.sum_biUnion hS_disj).symm
      _ = ∑ k ∈ Finset.range L, ζ ^ k := by rw [hS_biUnion]
      _ = 0 := hsum_zero
  have hζ_pow_ne : ζ ^ (r i_max) ≠ 0 := pow_ne_zero (r i_max) (Complex.exp_ne_zero _)
  have hq_ne : (q i_max : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hq_pos i_max))
  exact mul_ne_zero hζ_pow_ne hq_ne htotal

end OpenProofs.Erdos947
