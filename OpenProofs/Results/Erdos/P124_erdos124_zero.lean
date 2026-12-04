import FormalConjectures.ErdosProblems.«124»

/-!
# `Erdos124.erdos124.zero`

Upstream: `Erdos124.erdos124.zero` (category research solved), `FormalConjectures/ErdosProblems/124.lean` line 48.
Proof idea: Brown's completeness criterion on the finite sets of power-index pairs
`T x = { (d, j) ∈ D × [0, x] | d ^ j ≤ x }`. For every `x ≥ 1` and `d ∈ D`, setting
`e = Nat.log d x`, the geometric series satisfies
`(d - 1) * ∑_{j ≤ e} d ^ j = d ^ (e + 1) - 1 ≥ x`, so summing over `d ∈ D` yields
`∑_{(d, j) ∈ T x} d ^ j ≥ x * ∑_{d ∈ D} (d - 1)⁻¹ ≥ x`. Induction on `x` then proves that
every `m ≤ ∑_{(d, j) ∈ T x} d ^ j` is a subset sum of `T x` (each new element in
`T (x + 1) \ T x` has value `x + 1 ≤ ∑_{p ∈ T x} p.1 ^ p.2 + 1`). Taking `x = m = n`
represents every `n : ℕ` in `∑ d ∈ D, sumsOfDistinctPowers d 0`.
-/

open Filter
open scoped Pointwise
open Erdos124

namespace OpenProofs.Erdos124

private lemma erdos124_zero_geom_sum_nat {d : ℕ} (hd : 1 ≤ d) (e : ℕ) :
    (d - 1) * ∑ j ∈ Finset.range (e + 1), d ^ j + 1 = d ^ (e + 1) := by
  induction e with
  | zero => simp; omega
  | succ e ih =>
    rw [Finset.sum_range_succ, mul_add]
    have hid : (d - 1) * d ^ (e + 1) + d ^ (e + 1) = d ^ (e + 1 + 1) := by
      have h1 : (d - 1) + 1 = d := Nat.sub_add_cancel hd
      calc (d - 1) * d ^ (e + 1) + d ^ (e + 1) = ((d - 1) + 1) * d ^ (e + 1) := by ring
        _ = d * d ^ (e + 1) := by rw [h1]
        _ = d ^ (e + 1 + 1) := (pow_succ' d (e + 1)).symm
    omega

private lemma erdos124_zero_add_const_complete {α : Type*} [DecidableEq α]
    {B U : Finset α} {w : α → ℕ} {v : ℕ}
    (hdisj : Disjoint B U)
    (hB : ∀ m ≤ ∑ p ∈ B, w p, ∃ A ⊆ B, ∑ p ∈ A, w p = m)
    (hv : v ≤ (∑ p ∈ B, w p) + 1)
    (hw : ∀ u ∈ U, w u = v) :
    ∀ m ≤ ∑ p ∈ B ∪ U, w p, ∃ A ⊆ B ∪ U, ∑ p ∈ A, w p = m := by
  induction U using Finset.induction_on with
  | empty => simpa using hB
  | insert u U' hu ih =>
    have hdisj' : Disjoint B U' :=
      Finset.disjoint_of_subset_right (Finset.subset_insert u U') hdisj
    have huB : u ∉ B := fun h => Finset.disjoint_left.mp hdisj h (Finset.mem_insert_self u U')
    have huBU' : u ∉ B ∪ U' := fun h => by
      rcases Finset.mem_union.mp h with h1 | h2
      · exact huB h1
      · exact hu h2
    have hih := ih hdisj' fun x hx => hw x (Finset.mem_insert_of_mem hx)
    have hwu : w u = v := hw u (Finset.mem_insert_self u U')
    have hsum_eq : ∑ p ∈ B ∪ insert u U', w p = v + ∑ p ∈ B ∪ U', w p := by
      rw [Finset.union_insert, Finset.sum_insert huBU', hwu]
    have hB_le : ∑ p ∈ B, w p ≤ ∑ p ∈ B ∪ U', w p :=
      Finset.sum_le_sum_of_subset Finset.subset_union_left
    intro m hm
    rw [hsum_eq] at hm
    by_cases hle : m ≤ ∑ p ∈ B ∪ U', w p
    · obtain ⟨A, hAsub, hAsum⟩ := hih m hle
      exact ⟨A, hAsub.trans (Finset.union_subset_union_right (Finset.subset_insert u U')), hAsum⟩
    · have hmv_le : m - v ≤ ∑ p ∈ B ∪ U', w p := by omega
      obtain ⟨A, hAsub, hAsum⟩ := hih (m - v) hmv_le
      have huA : u ∉ A := fun h => huBU' (hAsub h)
      refine ⟨insert u A, ?_, ?_⟩
      · rw [Finset.union_insert]
        exact Finset.insert_subset_insert u hAsub
      · rw [Finset.sum_insert huA, hwu, hAsum]
        omega

theorem erdos124.zero :
    ∀ D : Finset ℕ, (∀ d ∈ D, 3 ≤ d) → 1 ≤ ∑ d ∈ D, (d - 1 : ℚ)⁻¹ →
      ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 0 := by
  intro D hD₃ hsum_ge
  let T : ℕ → Finset (ℕ × ℕ) := fun x =>
    (D ×ˢ Finset.range (x + 1)).filter fun p => p.1 ^ p.2 ≤ x
  have hsum_T_ge : ∀ x : ℕ, x ≤ ∑ p ∈ T x, p.1 ^ p.2 := by
    intro x
    rcases eq_or_ne x 0 with rfl | hx0
    · exact Nat.zero_le _
    have hfib : ∑ p ∈ T x, p.1 ^ p.2 =
        ∑ d ∈ D, ∑ j ∈ Finset.range (Nat.log d x + 1), d ^ j := by
      have hmaps : ∀ p ∈ T x, p.1 ∈ D := fun p hp =>
        (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
      rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) hmaps (fun p => p.1 ^ p.2)]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hd1 : 1 < d := by have := hD₃ d hd; omega
      have hfeq : (T x).filter (fun p => p.1 = d) =
          (Finset.range (Nat.log d x + 1)).image (fun j => (d, j)) := by
        ext ⟨d', j⟩
        simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
          Finset.mem_image, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨⟨_, _⟩, hpow⟩, rfl⟩
          exact ⟨j, Nat.lt_succ_of_le (Nat.le_log_of_pow_le hd1 hpow), rfl, rfl⟩
        · rintro ⟨j', hj', rfl, rfl⟩
          have hpow : d ^ j' ≤ x :=
            le_trans (Nat.pow_le_pow_right (by omega) (Nat.lt_succ_iff.mp hj'))
              (Nat.pow_log_le_self d hx0)
          have hjx : j' < x + 1 := by
            have h2 : j' < 2 ^ j' := Nat.lt_two_pow_self
            have h2d : 2 ^ j' ≤ d ^ j' := Nat.pow_le_pow_left (by omega) j'
            omega
          exact ⟨⟨⟨hd, hjx⟩, hpow⟩, rfl⟩
      rw [hfeq, Finset.sum_image fun _ _ _ _ h => (Prod.mk.inj h).2]
    rw [hfib]
    have hq_term : ∀ d ∈ D, (x : ℚ) * (d - 1 : ℚ)⁻¹ ≤
        ((∑ j ∈ Finset.range (Nat.log d x + 1), d ^ j : ℕ) : ℚ) := by
      intro d hd
      have hd3 := hD₃ d hd
      have hgeom := erdos124_zero_geom_sum_nat (show 1 ≤ d by omega) (Nat.log d x)
      have hlt : x < d ^ (Nat.log d x + 1) := Nat.lt_pow_succ_log_self (by omega) x
      have hnat : x ≤ (d - 1) * ∑ j ∈ Finset.range (Nat.log d x + 1), d ^ j := by omega
      have hrat : (x : ℚ) ≤ ((d : ℚ) - 1) *
          ((∑ j ∈ Finset.range (Nat.log d x + 1), d ^ j : ℕ) : ℚ) := by
        have hcast : ((d - 1 : ℕ) : ℚ) = (d : ℚ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
        rw [← hcast]
        exact_mod_cast hnat
      have hdpos : (0 : ℚ) < (d : ℚ) - 1 := by
        have : (3 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd3
        linarith
      rw [← div_eq_mul_inv, div_le_iff₀' hdpos]
      exact hrat
    have hq_sum : (x : ℚ) ≤
        ((∑ d ∈ D, ∑ j ∈ Finset.range (Nat.log d x + 1), d ^ j : ℕ) : ℚ) := calc
      (x : ℚ) = (x : ℚ) * 1 := (mul_one _).symm
      _ ≤ (x : ℚ) * ∑ d ∈ D, (d - 1 : ℚ)⁻¹ :=
          mul_le_mul_of_nonneg_left hsum_ge (Nat.cast_nonneg x)
      _ = ∑ d ∈ D, (x : ℚ) * (d - 1 : ℚ)⁻¹ := Finset.mul_sum _ _ _
      _ ≤ ∑ d ∈ D, ((∑ j ∈ Finset.range (Nat.log d x + 1), d ^ j : ℕ) : ℚ) :=
          Finset.sum_le_sum hq_term
      _ = ((∑ d ∈ D, ∑ j ∈ Finset.range (Nat.log d x + 1), d ^ j : ℕ) : ℚ) := by
          push_cast; rfl
    exact_mod_cast hq_sum
  have hcomp : ∀ x : ℕ, ∀ m ≤ ∑ p ∈ T x, p.1 ^ p.2,
      ∃ A ⊆ T x, ∑ p ∈ A, p.1 ^ p.2 = m := by
    intro x
    induction x with
    | zero =>
      intro m hm
      have hT0 : T 0 = ∅ := by
        ext ⟨d, j⟩
        simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
          Finset.notMem_empty, iff_false, not_and, not_le]
        intro h
        exact Nat.pow_pos (by have := hD₃ d h.1; omega)
      rw [hT0, Finset.sum_empty] at hm
      have : m = 0 := by omega
      subst this
      exact ⟨∅, Finset.empty_subset _, by simp⟩
    | succ x ih =>
      have hsub : T x ⊆ T (x + 1) := by
        intro p hp
        simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
        exact ⟨⟨hp.1.1, by omega⟩, by omega⟩
      rw [← Finset.union_sdiff_of_subset hsub]
      refine erdos124_zero_add_const_complete Finset.disjoint_sdiff ih
        (Nat.add_le_add_right (hsum_T_ge x) 1) ?_
      intro p hp
      rw [Finset.mem_sdiff] at hp
      have hp1 := Finset.mem_filter.mp hp.1
      have hpd : p.1 ∈ D := (Finset.mem_product.mp hp1.1).1
      have hple : p.1 ^ p.2 ≤ x + 1 := hp1.2
      by_contra hne
      apply hp.2
      refine Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hpd, Finset.mem_range.mpr ?_⟩, by omega⟩
      have h2 : p.2 < 2 ^ p.2 := Nat.lt_two_pow_self
      have h2d : 2 ^ p.2 ≤ p.1 ^ p.2 := Nat.pow_le_pow_left (by have := hD₃ p.1 hpd; omega) p.2
      omega
  refine Filter.Eventually.of_forall fun n => ?_
  obtain ⟨A, hAsub, hAsum⟩ := hcomp n n (hsum_T_ge n)
  rw [Set.mem_finsetSum]
  refine ⟨fun d => ∑ j ∈ (A.filter fun p => p.1 = d).image Prod.snd, d ^ j,
    fun {d} _ => ⟨(A.filter fun p => p.1 = d).image Prod.snd, fun _ _ => Nat.zero_le _, rfl⟩, ?_⟩
  have hmaps : ∀ p ∈ A, p.1 ∈ D := fun p hp =>
    (Finset.mem_product.mp (Finset.mem_filter.mp (hAsub hp)).1).1
  calc ∑ d ∈ D, ∑ j ∈ (A.filter fun p => p.1 = d).image Prod.snd, d ^ j
      = ∑ d ∈ D, ∑ p ∈ A.filter (fun p => p.1 = d), p.1 ^ p.2 := by
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [Finset.sum_image]
          · refine Finset.sum_congr rfl fun p hp => ?_
            rw [(Finset.mem_filter.mp hp).2]
          · intro p hp q hq hpq
            exact Prod.ext
              ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm) hpq
    _ = ∑ p ∈ A, p.1 ^ p.2 :=
          Finset.sum_fiberwise_of_maps_to (g := Prod.fst) hmaps (fun p => p.1 ^ p.2)
    _ = n := hAsum

end OpenProofs.Erdos124
