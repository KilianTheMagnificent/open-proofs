import FormalConjectures.ErdosProblems.«338»

/-!
# `Erdos338.erdos_338.variants.bateman`

Upstream: `Erdos338.erdos_338.variants.bateman` (category research solved), `FormalConjectures/ErdosProblems/338.lean` line 148.
Proof idea: Let `A = {1} ∪ {x > 0 | h ∣ x}` for `h ≥ 3`. Every integer `m ≥ h` is written using
`(m % h)` copies of `1` plus the nonzero multiple `(m / h) * h`, giving at most `h` summands and
hence `basisOrder A ≤ h`. Conversely, any multiset from `A` with sum `m = (N + 1) * h + (h - 1)`
has sum congruent to `S.count 1` modulo `h`, forcing at least `h - 1` copies of `1` plus at least
one further element (since `m > h - 1`), so `S.card ≥ h` and `basisOrder A = h`. For restricted
order, any `Finset` subset of `A` contains `1` at most once and all other elements are multiples
of `h`, so its sum is `0` or `1` modulo `h` and can never equal `(N + 1) * h + 2` since `h ≥ 3`.
-/

open Filter
open Erdos338

namespace OpenProofs.Erdos338

private lemma e338Bateman_multiset_decomp {h : ℕ} (S : Multiset ℕ)
    (hS : ∀ x ∈ S, x ∈ insert 1 {x : ℕ | 0 < x ∧ h ∣ x}) :
    ∃ q : ℕ, S.sum = S.count 1 + q * h := by
  classical
  induction S using Multiset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | cons a s ih =>
    have ha : a ∈ insert 1 {x : ℕ | 0 < x ∧ h ∣ x} := hS a (Multiset.mem_cons_self a s)
    obtain ⟨q, hq⟩ := ih (fun x hx => hS x (Multiset.mem_cons_of_mem hx))
    rcases ha with rfl | ⟨_, ⟨k, rfl⟩⟩
    · refine ⟨q, ?_⟩
      simp [Multiset.count_cons_self, hq]
      omega
    · by_cases h1 : h * k = 1
      · refine ⟨q, ?_⟩
        rw [h1]
        simp [Multiset.count_cons_self, hq]
        omega
      · refine ⟨q + k, ?_⟩
        have hne : (1 : ℕ) ≠ h * k := Ne.symm h1
        rw [Multiset.sum_cons, Multiset.count_cons_of_ne hne, hq]
        ring

private lemma e338Bateman_finset_mod {h : ℕ} (hh : 3 ≤ h) (S : Finset ℕ)
    (hS : ∀ x ∈ S, x ∈ insert 1 {x : ℕ | 0 < x ∧ h ∣ x}) :
    (∑ x ∈ S, x) % h = 0 ∨ (∑ x ∈ S, x) % h = 1 := by
  classical
  have hdiv : h ∣ ∑ x ∈ S.erase 1, x := by
    refine Finset.dvd_sum fun x hx => ?_
    have hmem := hS x (Finset.mem_of_mem_erase hx)
    have hne : x ≠ 1 := (Finset.mem_erase.mp hx).1
    rcases hmem with rfl | ⟨_, hdvd⟩
    · exact absurd rfl hne
    · exact hdvd
  obtain ⟨q, hq⟩ := hdiv
  by_cases h1 : 1 ∈ S
  · right
    have hsum : ∑ x ∈ S, x = 1 + h * q := by
      rw [← Finset.add_sum_erase S (fun x => x) h1, hq]
    rw [hsum, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  · left
    have hsum : ∑ x ∈ S, x = h * q := by
      rw [← Finset.erase_eq_of_notMem h1, hq]
    rw [hsum, Nat.mul_mod_right]

theorem erdos_338.variants.bateman (h : ℕ) (hh : 3 ≤ h) :
    basisOrder (insert 1 {x : ℕ | 0 < x ∧ h ∣ x}) = h ∧
      ¬ ∃ t, HasRestrictedOrder (insert 1 {x : ℕ | 0 < x ∧ h ∣ x}) t := by
  let A : Set ℕ := insert 1 {x : ℕ | 0 < x ∧ h ∣ x}
  constructor
  · have hHas : HasOrder A h := by
      refine Filter.eventually_atTop.mpr ⟨h, fun m hm => ?_⟩
      by_cases hr : m % h = 0
      · refine ⟨{m}, ?_, by simp; omega, by simp⟩
        intro x hx
        simp only [Multiset.mem_singleton] at hx
        subst hx
        exact Or.inr ⟨by omega, Nat.dvd_of_mod_eq_zero hr⟩
      · let q := m / h
        let r := m % h
        have hq : 1 ≤ q := Nat.div_pos hm (by omega)
        have hr_lt : r < h := Nat.mod_lt m (by omega)
        refine ⟨Multiset.replicate r 1 + {h * q}, ?_, ?_, ?_⟩
        · intro x hx
          rcases Multiset.mem_add.mp hx with hx1 | hx2
          · rw [Multiset.eq_of_mem_replicate hx1]
            exact Or.inl rfl
          · simp only [Multiset.mem_singleton] at hx2
            subst hx2
            exact Or.inr ⟨by nlinarith, dvd_mul_right h q⟩
        · simp only [Multiset.card_add, Multiset.card_replicate, Multiset.card_singleton]
          omega
        · simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one,
            Multiset.sum_singleton]
          dsimp only [q, r]
          have hdm := Nat.div_add_mod m h
          omega
    apply le_antisymm
    · exact iInf₂_le h hHas
    · refine le_iInf₂ fun k hk => ?_
      rw [Nat.cast_le]
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hk
      let m := (N + 1) * h + (h - 1)
      have hmN : N ≤ m := by dsimp only [m]; nlinarith
      obtain ⟨S, hSA, hScard, hSsum⟩ := hN m hmN
      obtain ⟨q, hq⟩ := e338Bateman_multiset_decomp S hSA
      have hm_mod : m % h = h - 1 := by
        have h1 : (h - 1 + (N + 1) * h) % h = (h - 1) % h := Nat.add_mul_mod_self_right _ _ _
        rw [show m = h - 1 + (N + 1) * h by omega, h1, Nat.mod_eq_of_lt (by omega)]
      have hc_mod : S.count 1 % h = h - 1 := by
        have h1 : (S.count 1 + q * h) % h = S.count 1 % h := Nat.add_mul_mod_self_right _ _ _
        rw [← h1, ← hq, hSsum, hm_mod]
      have hc_ge : h - 1 ≤ S.count 1 := by
        have := Nat.mod_le (S.count 1) h
        omega
      by_cases hq0 : q = 0
      · have hcount_le : S.count 1 ≤ S.card := Multiset.count_le_card 1 S
        have hm_ge : h ≤ m := by dsimp only [m]; nlinarith
        rw [hq0, zero_mul, add_zero] at hq
        omega
      · have hlt : S.count 1 < S.card := by
          have hne : S.count 1 ≠ S.card := by
            intro heq
            have hall : ∀ x ∈ S, x = 1 := by
              intro x hx
              have hcard_eq : (S.filter (fun y => 1 = y)).card = S.card := by
                rw [← Multiset.countP_eq_card_filter]
                simpa [Multiset.count] using heq
              have hfilt : S.filter (fun y => 1 = y) = S :=
                Multiset.eq_of_le_of_card_le (Multiset.filter_le _ _) (by omega)
              have hx' : x ∈ S.filter (fun y => 1 = y) := by rwa [hfilt]
              exact (Multiset.mem_filter.mp hx').2.symm
            have hsum1 : S.sum = S.card := by
              calc
                S.sum = (S.map fun _ => 1).sum := by
                  congr 1
                  exact (Multiset.map_id' S).symm.trans (Multiset.map_congr rfl hall)
                _ = S.card := by simp
            have hqh_pos : 0 < q * h := Nat.mul_pos (Nat.pos_of_ne_zero hq0) (by omega)
            omega
          have hle := Multiset.count_le_card 1 S
          omega
        omega
  · rintro ⟨t, ht⟩
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ht
    let m := (N + 1) * h + 2
    have hmN : N ≤ m := by dsimp only [m]; nlinarith
    obtain ⟨S, hSA, -, hSsum⟩ := hN m hmN
    have hmod := e338Bateman_finset_mod hh S hSA
    have hm2 : m % h = 2 := by
      have h1 : (2 + (N + 1) * h) % h = 2 % h := Nat.add_mul_mod_self_right _ _ _
      rw [show m = 2 + (N + 1) * h by omega, h1, Nat.mod_eq_of_lt (by omega)]
    rw [hSsum, hm2] at hmod
    omega

end OpenProofs.Erdos338
