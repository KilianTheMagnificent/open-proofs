import FormalConjectures.ErdosProblems.«690»
import OpenProofs.Results.Erdos.P690_erdos_690_variants_hasDensity

/-!
# `Erdos690.erdos_690.variants.cambie_unimodal`

Upstream: `Erdos690.erdos_690.variants.cambie_unimodal` (category research solved), `FormalConjectures/ErdosProblems/690.lean` line 78.
Proof idea: By `OpenProofs.Erdos690.erdos690_hasDensity_formula` and uniqueness of limits in `ℝ`,
every prime `p` satisfies `d p = (1 / p) * erdos690_prob (erdos690_primesLt p) (k - 1)`. Using
strong induction on `q - p`, antitonicity on primes `≥ m` reduces to checking adjacent prime pairs
`p < p'` (for which `erdos690_primesLt p' = insert p (erdos690_primesLt p)`).
- `k = 1` (peak `m = 2`): `d p' = (1 / p') * (1 - 1 / p) * prob F 0 ≤ (1 / p) * prob F 0 = d p`.
- `k = 2` (peak `m = 3`): `d 2 = 0 ≤ 1 / 6 = d 3`, and for every `F ∋ 2` the single term `S = {2}`
  gives `prob F 0 ≤ prob F 1`, yielding `d p' ≤ d p` for all adjacent primes `3 ≤ p < p'`.
- `k = 3` (peak `m = 7`): `d 2 = d 3 = 0 ≤ 1 / 30 = d 5 = d 7`, and by Finset induction from
  `{2, 3, 5}` (where `prob 1 = 7 / 15 = 2 * (7 / 30) = 2 * prob 2`), every prime set `F ⊇ {2, 3, 5}`
  satisfies `prob F 1 ≤ 2 * prob F 2`, yielding `d p' ≤ d p` for all adjacent primes `7 ≤ p < p'`.
-/

open Filter
open Erdos690

namespace OpenProofs.Erdos690

private lemma erdos690_prob_nonneg {F : Finset ℕ} (hF : ∀ q ∈ F, 1 ≤ q) (r : ℕ) :
    0 ≤ erdos690_prob F r := by
  unfold erdos690_prob
  refine Finset.sum_nonneg fun S _ => mul_nonneg ?_ ?_
  · refine Finset.prod_nonneg fun q _ => div_nonneg zero_le_one (Nat.cast_nonneg q)
  · refine Finset.prod_nonneg fun q hq => ?_
    have hqF : q ∈ F := (Finset.mem_sdiff.mp hq).1
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hF q hqF
    have hle : 1 / (q : ℝ) ≤ 1 := div_le_one_of_le₀ hq1 (by linarith)
    linarith

private lemma erdos690_prob_zero_le_one {F : Finset ℕ}
    (hF : ∀ q ∈ F, 1 ≤ q) (h2 : 2 ∈ F) :
    erdos690_prob F 0 ≤ erdos690_prob F 1 := by
  have hmem : ({2} : Finset ℕ) ∈ F.powersetCard 1 :=
    Finset.mem_powersetCard.mpr ⟨Finset.singleton_subset_iff.mpr h2, Finset.card_singleton 2⟩
  have hterm : (∏ q ∈ ({2} : Finset ℕ), (1 / (q : ℝ))) *
      (∏ q ∈ F \ {2}, (1 - 1 / (q : ℝ))) = erdos690_prob F 0 := by
    have h0 : erdos690_prob F 0 = ∏ q ∈ F, (1 - 1 / (q : ℝ)) := by
      simp [erdos690_prob]
    have hsdiff : F \ {2} = F.erase 2 := by
      ext x
      simp [Finset.mem_sdiff, Finset.mem_erase, and_comm]
    rw [h0, hsdiff, Finset.prod_singleton]
    conv_rhs => rw [← Finset.insert_erase h2, Finset.prod_insert (Finset.notMem_erase 2 F)]
    congr 1
    norm_num
  rw [← hterm]
  unfold erdos690_prob
  refine Finset.single_le_sum (f := fun S : Finset ℕ =>
      (∏ q ∈ S, (1 / (q : ℝ))) * (∏ q ∈ F \ S, (1 - 1 / (q : ℝ)))) ?_ hmem
  intro S _
  refine mul_nonneg (Finset.prod_nonneg fun q _ => div_nonneg zero_le_one (Nat.cast_nonneg q)) ?_
  refine Finset.prod_nonneg fun q hq => ?_
  have hqF : q ∈ F := (Finset.mem_sdiff.mp hq).1
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hF q hqF
  have hle : 1 / (q : ℝ) ≤ 1 := div_le_one_of_le₀ hq1 (by linarith)
  linarith

private lemma erdos690_prob_one_le_two_mul_two_aux (G : Finset ℕ) :
    (∀ q ∈ G, 1 ≤ q) → Disjoint G ({2, 3, 5} : Finset ℕ) →
      erdos690_prob (G ∪ {2, 3, 5}) 1 ≤ 2 * erdos690_prob (G ∪ {2, 3, 5}) 2 := by
  induction G using Finset.induction with
  | empty =>
    intro _ _
    simp only [Finset.empty_union]
    let F0 : Finset ℕ := ∅
    let F1 : Finset ℕ := insert 2 F0
    let F2 : Finset ℕ := insert 3 F1
    let F3 : Finset ℕ := insert 5 F2
    have hF3 : ({2, 3, 5} : Finset ℕ) = F3 := by decide
    rw [hF3]
    have h00 : erdos690_prob F0 0 = 1 := erdos690_prob_empty_zero
    have h01 : erdos690_prob F0 1 = 0 := erdos690_prob_empty_succ 0
    have h02 : erdos690_prob F0 2 = 0 := erdos690_prob_empty_succ 1
    have h10 : erdos690_prob F1 0 = 1 / 2 :=
      (erdos690_prob_insert_zero (q := 2) (F := F0) (by decide)).trans (by norm_num [h00])
    have h11 : erdos690_prob F1 1 = 1 / 2 :=
      (erdos690_prob_insert_succ (q := 2) (F := F0) (by decide) 0).trans (by norm_num [h00, h01])
    have h12 : erdos690_prob F1 2 = 0 :=
      (erdos690_prob_insert_succ (q := 2) (F := F0) (by decide) 1).trans (by norm_num [h01, h02])
    have h20 : erdos690_prob F2 0 = 1 / 3 :=
      (erdos690_prob_insert_zero (q := 3) (F := F1) (by decide)).trans (by norm_num [h10])
    have h21 : erdos690_prob F2 1 = 1 / 2 :=
      (erdos690_prob_insert_succ (q := 3) (F := F1) (by decide) 0).trans (by norm_num [h10, h11])
    have h22 : erdos690_prob F2 2 = 1 / 6 :=
      (erdos690_prob_insert_succ (q := 3) (F := F1) (by decide) 1).trans (by norm_num [h11, h12])
    have h31 : erdos690_prob F3 1 = 7 / 15 :=
      (erdos690_prob_insert_succ (q := 5) (F := F2) (by decide) 0).trans (by norm_num [h20, h21])
    have h32 : erdos690_prob F3 2 = 7 / 30 :=
      (erdos690_prob_insert_succ (q := 5) (F := F2) (by decide) 1).trans (by norm_num [h21, h22])
    rw [h31, h32]
    norm_num
  | @insert q G hqG ih =>
    intro hG1 hdisj
    have hG1' : ∀ r ∈ G, 1 ≤ r := fun r hr => hG1 r (Finset.mem_insert_of_mem hr)
    have hq1 : 1 ≤ q := hG1 q (Finset.mem_insert_self q G)
    have hdisj' : Disjoint G ({2, 3, 5} : Finset ℕ) :=
      Disjoint.mono_left (Finset.subset_insert q G) hdisj
    have hq_not_235 : q ∉ ({2, 3, 5} : Finset ℕ) :=
      Finset.disjoint_left.mp hdisj (Finset.mem_insert_self q G)
    have hq_not_U : q ∉ G ∪ ({2, 3, 5} : Finset ℕ) :=
      fun h => (Finset.mem_union.mp h).elim hqG hq_not_235
    have hU1 : ∀ r ∈ G ∪ ({2, 3, 5} : Finset ℕ), 1 ≤ r := by
      intro r hr
      rcases Finset.mem_union.mp hr with hrG | hr235
      · exact hG1' r hrG
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hr235
        omega
    have h2U : 2 ∈ G ∪ ({2, 3, 5} : Finset ℕ) :=
      Finset.mem_union_right G (by decide)
    have h01 : erdos690_prob (G ∪ {2, 3, 5}) 0 ≤ erdos690_prob (G ∪ {2, 3, 5}) 1 :=
      erdos690_prob_zero_le_one hU1 h2U
    have h12 : erdos690_prob (G ∪ {2, 3, 5}) 1 ≤ 2 * erdos690_prob (G ∪ {2, 3, 5}) 2 :=
      ih hG1' hdisj'
    have h1_nn : 0 ≤ erdos690_prob (G ∪ {2, 3, 5}) 1 := erdos690_prob_nonneg hU1 1
    have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
    have hinv_nn : (0 : ℝ) ≤ 1 / (q : ℝ) := div_nonneg zero_le_one (by linarith)
    have h1m_nn : (0 : ℝ) ≤ 1 - 1 / (q : ℝ) := by
      have : 1 / (q : ℝ) ≤ 1 := div_le_one_of_le₀ hqR (by linarith)
      linarith
    rw [Finset.insert_union]
    have heq1 := erdos690_prob_insert_succ hq_not_U 0
    have heq2 := erdos690_prob_insert_succ hq_not_U 1
    change erdos690_prob (insert q (G ∪ {2, 3, 5})) (0 + 1) ≤
      2 * erdos690_prob (insert q (G ∪ {2, 3, 5})) (1 + 1)
    rw [heq1, heq2]
    change (1 / (q : ℝ)) * erdos690_prob (G ∪ {2, 3, 5}) 0 +
        (1 - 1 / (q : ℝ)) * erdos690_prob (G ∪ {2, 3, 5}) 1 ≤
      2 * ((1 / (q : ℝ)) * erdos690_prob (G ∪ {2, 3, 5}) 1 +
        (1 - 1 / (q : ℝ)) * erdos690_prob (G ∪ {2, 3, 5}) 2)
    have ha : (1 / (q : ℝ)) * erdos690_prob (G ∪ {2, 3, 5}) 0 ≤
        (1 / (q : ℝ)) * erdos690_prob (G ∪ {2, 3, 5}) 1 :=
      mul_le_mul_of_nonneg_left h01 hinv_nn
    have hb : (1 - 1 / (q : ℝ)) * erdos690_prob (G ∪ {2, 3, 5}) 1 ≤
        (1 - 1 / (q : ℝ)) * (2 * erdos690_prob (G ∪ {2, 3, 5}) 2) :=
      mul_le_mul_of_nonneg_left h12 h1m_nn
    have hc : 0 ≤ (1 / (q : ℝ)) * erdos690_prob (G ∪ {2, 3, 5}) 1 :=
      mul_nonneg hinv_nn h1_nn
    linarith

private lemma erdos690_prob_one_le_two_mul_two {F : Finset ℕ}
    (hF : ∀ q ∈ F, 1 ≤ q) (h235 : ({2, 3, 5} : Finset ℕ) ⊆ F) :
    erdos690_prob F 1 ≤ 2 * erdos690_prob F 2 := by
  have h1 : ∀ q ∈ F \ {2, 3, 5}, 1 ≤ q := fun q hq => hF q (Finset.mem_sdiff.mp hq).1
  have h := erdos690_prob_one_le_two_mul_two_aux (F \ {2, 3, 5}) h1 Finset.sdiff_disjoint
  rwa [Finset.sdiff_union_of_subset h235] at h

private lemma erdos690_antitone_on_primes_of_adj {f : ℕ → ℝ} {m : ℕ}
    (hadj : ∀ p p', p.Prime → p'.Prime → m ≤ p → p < p' →
      (∀ r, p < r → r < p' → ¬ r.Prime) → f p' ≤ f p) :
    ∀ p q, p.Prime → q.Prime → m ≤ p → p ≤ q → f q ≤ f p := by
  intro p q hp hq hmp hpq
  suffices h : ∀ n : ℕ, ∀ p q, q - p = n → p.Prime → q.Prime → m ≤ p → p ≤ q → f q ≤ f p from
    h (q - p) p q rfl hp hq hmp hpq
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro p q hdiff hp hq hmp hpq
    by_cases heq : p = q
    · subst heq
      exact le_rfl
    · have hlt : p < q := lt_of_le_of_ne hpq heq
      let S : Finset ℕ := (Finset.Ioc p q).filter Nat.Prime
      have hSne : S.Nonempty := ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hlt, le_rfl⟩, hq⟩⟩
      let p' : ℕ := S.min' hSne
      have hp'_mem : p' ∈ S := Finset.min'_mem S hSne
      have hp'_Ioc : p' ∈ Finset.Ioc p q := (Finset.mem_filter.mp hp'_mem).1
      have hp'_prime : p'.Prime := (Finset.mem_filter.mp hp'_mem).2
      have hp_lt : p < p' := (Finset.mem_Ioc.mp hp'_Ioc).1
      have hp'_le : p' ≤ q := (Finset.mem_Ioc.mp hp'_Ioc).2
      have hno_between : ∀ r, p < r → r < p' → ¬ r.Prime := by
        intro r hpr hrp' hrprime
        have hrS : r ∈ S :=
          Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hpr, le_trans (le_of_lt hrp') hp'_le⟩, hrprime⟩
        have hmin : p' ≤ r := Finset.min'_le S r hrS
        omega
      have hstep : f p' ≤ f p := hadj p p' hp hp'_prime hmp hp_lt hno_between
      have hrest : f q ≤ f p' :=
        ih (q - p') (by omega) p' q rfl hp'_prime hq (le_trans hmp (le_of_lt hp_lt)) hp'_le
      exact le_trans hrest hstep

private lemma erdos690_primesLt_eq_insert {p p' : ℕ} (hp : p.Prime) (hlt : p < p')
    (hno : ∀ r, p < r → r < p' → ¬ r.Prime) :
    erdos690_primesLt p' = insert p (erdos690_primesLt p) := by
  ext r
  simp only [erdos690_primesLt, Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
  constructor
  · intro ⟨hrlt, hrp⟩
    rcases lt_trichotomy r p with h1 | rfl | h1
    · exact Or.inr ⟨h1, hrp⟩
    · exact Or.inl rfl
    · exact False.elim (hno r h1 hrlt hrp)
  · rintro (rfl | ⟨hrlt, hrp⟩)
    · exact ⟨hlt, hp⟩
    · exact ⟨lt_trans hrlt hlt, hrp⟩

theorem erdos_690.variants.cambie_unimodal (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ 3)
    (d : ℕ → ℝ) (hd : ∀ p, p.Prime → (kthPrimeFactorSet k p).HasDensity (d p)) :
    IsUnimodalOnPrimes d := by
  have hd_eq : ∀ p, p.Prime →
      d p = (1 / (p : ℝ)) * erdos690_prob (erdos690_primesLt p) (k - 1) :=
    fun p hp => tendsto_nhds_unique (hd p hp) (erdos690_hasDensity_formula k p hp)
  have hk123 : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hk123 with rfl | rfl | rfl
  · refine ⟨2, by decide, ?_, ?_⟩
    · intro p q hp hq hpq hq2
      have hp2 : 2 ≤ p := hp.two_le
      have : p = 2 ∧ q = 2 := by omega
      rw [this.1, this.2]
    · refine erdos690_antitone_on_primes_of_adj fun p p' hp hp' _ hlt hno => ?_
      rw [hd_eq p hp, hd_eq p' hp', erdos690_primesLt_eq_insert hp hlt hno]
      have hpF : p ∉ erdos690_primesLt p := by simp [erdos690_primesLt]
      have hF1 : ∀ q ∈ erdos690_primesLt p, 1 ≤ q :=
        fun q hq => (Finset.mem_filter.mp hq).2.one_le
      change (1 / (p' : ℝ)) * erdos690_prob (insert p (erdos690_primesLt p)) 0 ≤
        (1 / (p : ℝ)) * erdos690_prob (erdos690_primesLt p) 0
      rw [erdos690_prob_insert_zero hpF]
      have h0_nn : 0 ≤ erdos690_prob (erdos690_primesLt p) 0 := erdos690_prob_nonneg hF1 0
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
      have hp'_pos : (0 : ℝ) < (p' : ℝ) := Nat.cast_pos.mpr hp'.pos
      have hp_ne : (p : ℝ) ≠ 0 := hp_pos.ne'
      have hp'_ne : (p' : ℝ) ≠ 0 := hp'_pos.ne'
      have hcoef : (1 / (p' : ℝ)) * (1 - 1 / (p : ℝ)) ≤ 1 / (p : ℝ) := by
        have hmul : ((1 / (p' : ℝ)) * (1 - 1 / (p : ℝ))) * ((p : ℝ) * (p' : ℝ)) ≤
            (1 / (p : ℝ)) * ((p : ℝ) * (p' : ℝ)) := by
          have hlhs : ((1 / (p' : ℝ)) * (1 - 1 / (p : ℝ))) * ((p : ℝ) * (p' : ℝ)) =
              (p : ℝ) - 1 := by
            calc ((1 / (p' : ℝ)) * (1 - 1 / (p : ℝ))) * ((p : ℝ) * (p' : ℝ))
                = ((1 / (p' : ℝ)) * (p' : ℝ)) * ((1 - 1 / (p : ℝ)) * (p : ℝ)) := by ring
              _ = (p : ℝ) - 1 := by
                  rw [one_div_mul_cancel hp'_ne, sub_mul, one_div_mul_cancel hp_ne]
                  ring
          have hrhs : (1 / (p : ℝ)) * ((p : ℝ) * (p' : ℝ)) = (p' : ℝ) := by
            calc (1 / (p : ℝ)) * ((p : ℝ) * (p' : ℝ))
                = ((1 / (p : ℝ)) * (p : ℝ)) * (p' : ℝ) := by ring
              _ = (p' : ℝ) := by rw [one_div_mul_cancel hp_ne, one_mul]
          rw [hlhs, hrhs]
          have hltR : (p : ℝ) < (p' : ℝ) := Nat.cast_lt.mpr hlt
          linarith
        exact le_of_mul_le_mul_right hmul (mul_pos hp_pos hp'_pos)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hcoef h0_nn
  · refine ⟨3, by decide, ?_, ?_⟩
    · have hd2 : d 2 = 0 := by
        rw [hd_eq 2 (by decide)]
        have hF : erdos690_primesLt 2 = ∅ := by decide
        rw [hF]
        change (1 / (2 : ℝ)) * erdos690_prob ∅ (0 + 1) = 0
        rw [erdos690_prob_empty_succ 0]
        norm_num
      have hd3 : d 3 = 1 / 6 := by
        rw [hd_eq 3 (by decide)]
        have hF : erdos690_primesLt 3 = insert 2 ∅ := by decide
        rw [hF]
        change (1 / (3 : ℝ)) * erdos690_prob (insert 2 ∅) (0 + 1) = 1 / 6
        rw [erdos690_prob_insert_succ (by decide) 0, erdos690_prob_empty_zero,
          erdos690_prob_empty_succ 0]
        norm_num
      intro p q hp hq hpq hq3
      have hp2 : 2 ≤ p := hp.two_le
      have hq2 : 2 ≤ q := hq.two_le
      have hp23 : p = 2 ∨ p = 3 := by omega
      have hq23 : q = 2 ∨ q = 3 := by omega
      rcases hp23 with rfl | rfl <;> rcases hq23 with rfl | rfl <;>
        first | omega | (simp only [hd2, hd3]; norm_num)
    · refine erdos690_antitone_on_primes_of_adj fun p p' hp hp' hp3 hlt hno => ?_
      rw [hd_eq p hp, hd_eq p' hp', erdos690_primesLt_eq_insert hp hlt hno]
      let F : Finset ℕ := erdos690_primesLt p
      have hpF : p ∉ F := by simp [F, erdos690_primesLt]
      have hF1 : ∀ q ∈ F, 1 ≤ q := fun q hq => (Finset.mem_filter.mp hq).2.one_le
      have h2F : 2 ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by decide⟩
      have h01 : erdos690_prob F 0 ≤ erdos690_prob F 1 := erdos690_prob_zero_le_one hF1 h2F
      have h1_nn : 0 ≤ erdos690_prob F 1 := erdos690_prob_nonneg hF1 1
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
      have hp'_pos : (0 : ℝ) < (p' : ℝ) := Nat.cast_pos.mpr hp'.pos
      have hp_ne : (p : ℝ) ≠ 0 := hp_pos.ne'
      have hp'_ne : (p' : ℝ) ≠ 0 := hp'_pos.ne'
      change (1 / (p' : ℝ)) * erdos690_prob (insert p F) (0 + 1) ≤
        (1 / (p : ℝ)) * erdos690_prob F 1
      rw [erdos690_prob_insert_succ hpF 0]
      change (1 / (p' : ℝ)) * ((1 / (p : ℝ)) * erdos690_prob F 0 +
          (1 - 1 / (p : ℝ)) * erdos690_prob F 1) ≤
        (1 / (p : ℝ)) * erdos690_prob F 1
      have hmul : ((1 / (p' : ℝ)) * ((1 / (p : ℝ)) * erdos690_prob F 0 +
            (1 - 1 / (p : ℝ)) * erdos690_prob F 1)) * ((p : ℝ) * (p' : ℝ)) ≤
          ((1 / (p : ℝ)) * erdos690_prob F 1) * ((p : ℝ) * (p' : ℝ)) := by
        have hlhs : ((1 / (p' : ℝ)) * ((1 / (p : ℝ)) * erdos690_prob F 0 +
              (1 - 1 / (p : ℝ)) * erdos690_prob F 1)) * ((p : ℝ) * (p' : ℝ)) =
            erdos690_prob F 0 + ((p : ℝ) - 1) * erdos690_prob F 1 := by
          calc ((1 / (p' : ℝ)) * ((1 / (p : ℝ)) * erdos690_prob F 0 +
                (1 - 1 / (p : ℝ)) * erdos690_prob F 1)) * ((p : ℝ) * (p' : ℝ))
              = ((1 / (p' : ℝ)) * (p' : ℝ)) *
                  (((1 / (p : ℝ)) * (p : ℝ)) * erdos690_prob F 0 +
                    ((1 - 1 / (p : ℝ)) * (p : ℝ)) * erdos690_prob F 1) := by ring
            _ = erdos690_prob F 0 + ((p : ℝ) - 1) * erdos690_prob F 1 := by
                rw [one_div_mul_cancel hp'_ne, one_div_mul_cancel hp_ne, sub_mul,
                  one_div_mul_cancel hp_ne]
                ring
        have hrhs : ((1 / (p : ℝ)) * erdos690_prob F 1) * ((p : ℝ) * (p' : ℝ)) =
            (p' : ℝ) * erdos690_prob F 1 := by
          calc ((1 / (p : ℝ)) * erdos690_prob F 1) * ((p : ℝ) * (p' : ℝ))
              = ((1 / (p : ℝ)) * (p : ℝ)) * ((p' : ℝ) * erdos690_prob F 1) := by ring
            _ = (p' : ℝ) * erdos690_prob F 1 := by rw [one_div_mul_cancel hp_ne, one_mul]
        rw [hlhs, hrhs]
        have hltR : (p : ℝ) ≤ (p' : ℝ) := Nat.cast_le.mpr (le_of_lt hlt)
        have hgap : 0 ≤ ((p' : ℝ) - (p : ℝ)) * erdos690_prob F 1 :=
          mul_nonneg (by linarith) h1_nn
        linarith
      exact le_of_mul_le_mul_right hmul (mul_pos hp_pos hp'_pos)
  · refine ⟨7, by decide, ?_, ?_⟩
    · let F0 : Finset ℕ := ∅
      let F1 : Finset ℕ := insert 2 F0
      let F2 : Finset ℕ := insert 3 F1
      let F3 : Finset ℕ := insert 5 F2
      have h00 : erdos690_prob F0 0 = 1 := erdos690_prob_empty_zero
      have h01 : erdos690_prob F0 1 = 0 := erdos690_prob_empty_succ 0
      have h02 : erdos690_prob F0 2 = 0 := erdos690_prob_empty_succ 1
      have h10 : erdos690_prob F1 0 = 1 / 2 :=
        (erdos690_prob_insert_zero (q := 2) (F := F0) (by decide)).trans (by norm_num [h00])
      have h11 : erdos690_prob F1 1 = 1 / 2 :=
        (erdos690_prob_insert_succ (q := 2) (F := F0) (by decide) 0).trans (by norm_num [h00, h01])
      have h12 : erdos690_prob F1 2 = 0 :=
        (erdos690_prob_insert_succ (q := 2) (F := F0) (by decide) 1).trans (by norm_num [h01, h02])
      have h21 : erdos690_prob F2 1 = 1 / 2 :=
        (erdos690_prob_insert_succ (q := 3) (F := F1) (by decide) 0).trans (by norm_num [h10, h11])
      have h22 : erdos690_prob F2 2 = 1 / 6 :=
        (erdos690_prob_insert_succ (q := 3) (F := F1) (by decide) 1).trans (by norm_num [h11, h12])
      have h32 : erdos690_prob F3 2 = 7 / 30 :=
        (erdos690_prob_insert_succ (q := 5) (F := F2) (by decide) 1).trans (by norm_num [h21, h22])
      have hd2 : d 2 = 0 := by
        rw [hd_eq 2 (by decide), show erdos690_primesLt 2 = F0 by decide]
        change (1 / (2 : ℝ)) * erdos690_prob F0 2 = 0
        rw [h02]; norm_num
      have hd3 : d 3 = 0 := by
        rw [hd_eq 3 (by decide), show erdos690_primesLt 3 = F1 by decide]
        change (1 / (3 : ℝ)) * erdos690_prob F1 2 = 0
        rw [h12]; norm_num
      have hd5 : d 5 = 1 / 30 := by
        rw [hd_eq 5 (by decide), show erdos690_primesLt 5 = F2 by decide]
        change (1 / (5 : ℝ)) * erdos690_prob F2 2 = 1 / 30
        rw [h22]; norm_num
      have hd7 : d 7 = 1 / 30 := by
        rw [hd_eq 7 (by decide), show erdos690_primesLt 7 = F3 by decide]
        change (1 / (7 : ℝ)) * erdos690_prob F3 2 = 1 / 30
        rw [h32]; norm_num
      have hle7 : ∀ r : ℕ, r ≤ 7 → r.Prime → r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 7 := by
        intro r hr hrp
        interval_cases r <;> first | exact absurd hrp (by decide) | simp
      intro p q hp hq hpq hq7
      rcases hle7 p (le_trans hpq hq7) hp with rfl | rfl | rfl | rfl <;>
        rcases hle7 q hq7 hq with rfl | rfl | rfl | rfl <;>
        first | omega | (simp only [hd2, hd3, hd5, hd7]; norm_num)
    · refine erdos690_antitone_on_primes_of_adj fun p p' hp hp' hp7 hlt hno => ?_
      rw [hd_eq p hp, hd_eq p' hp', erdos690_primesLt_eq_insert hp hlt hno]
      let F : Finset ℕ := erdos690_primesLt p
      have hpF : p ∉ F := by simp [F, erdos690_primesLt]
      have hF1 : ∀ q ∈ F, 1 ≤ q := fun q hq => (Finset.mem_filter.mp hq).2.one_le
      have h235 : ({2, 3, 5} : Finset ℕ) ⊆ F := by
        intro r hr
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by decide⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by decide⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by decide⟩
      have h12 : erdos690_prob F 1 ≤ 2 * erdos690_prob F 2 :=
        erdos690_prob_one_le_two_mul_two hF1 h235
      have h2_nn : 0 ≤ erdos690_prob F 2 := erdos690_prob_nonneg hF1 2
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
      have hp'_pos : (0 : ℝ) < (p' : ℝ) := Nat.cast_pos.mpr hp'.pos
      have hp_ne : (p : ℝ) ≠ 0 := hp_pos.ne'
      have hp'_ne : (p' : ℝ) ≠ 0 := hp'_pos.ne'
      change (1 / (p' : ℝ)) * erdos690_prob (insert p F) (1 + 1) ≤
        (1 / (p : ℝ)) * erdos690_prob F 2
      rw [erdos690_prob_insert_succ hpF 1]
      change (1 / (p' : ℝ)) * ((1 / (p : ℝ)) * erdos690_prob F 1 +
          (1 - 1 / (p : ℝ)) * erdos690_prob F 2) ≤
        (1 / (p : ℝ)) * erdos690_prob F 2
      have hmul : ((1 / (p' : ℝ)) * ((1 / (p : ℝ)) * erdos690_prob F 1 +
            (1 - 1 / (p : ℝ)) * erdos690_prob F 2)) * ((p : ℝ) * (p' : ℝ)) ≤
          ((1 / (p : ℝ)) * erdos690_prob F 2) * ((p : ℝ) * (p' : ℝ)) := by
        have hlhs : ((1 / (p' : ℝ)) * ((1 / (p : ℝ)) * erdos690_prob F 1 +
              (1 - 1 / (p : ℝ)) * erdos690_prob F 2)) * ((p : ℝ) * (p' : ℝ)) =
            erdos690_prob F 1 + ((p : ℝ) - 1) * erdos690_prob F 2 := by
          calc ((1 / (p' : ℝ)) * ((1 / (p : ℝ)) * erdos690_prob F 1 +
                (1 - 1 / (p : ℝ)) * erdos690_prob F 2)) * ((p : ℝ) * (p' : ℝ))
              = ((1 / (p' : ℝ)) * (p' : ℝ)) *
                  (((1 / (p : ℝ)) * (p : ℝ)) * erdos690_prob F 1 +
                    ((1 - 1 / (p : ℝ)) * (p : ℝ)) * erdos690_prob F 2) := by ring
            _ = erdos690_prob F 1 + ((p : ℝ) - 1) * erdos690_prob F 2 := by
                rw [one_div_mul_cancel hp'_ne, one_div_mul_cancel hp_ne, sub_mul,
                  one_div_mul_cancel hp_ne]
                ring
        have hrhs : ((1 / (p : ℝ)) * erdos690_prob F 2) * ((p : ℝ) * (p' : ℝ)) =
            (p' : ℝ) * erdos690_prob F 2 := by
          calc ((1 / (p : ℝ)) * erdos690_prob F 2) * ((p : ℝ) * (p' : ℝ))
              = ((1 / (p : ℝ)) * (p : ℝ)) * ((p' : ℝ) * erdos690_prob F 2) := by ring
            _ = (p' : ℝ) * erdos690_prob F 2 := by rw [one_div_mul_cancel hp_ne, one_mul]
        rw [hlhs, hrhs]
        have hltR : (p : ℝ) + 1 ≤ (p' : ℝ) := by exact_mod_cast (show p + 1 ≤ p' by omega)
        have hgap : 0 ≤ ((p' : ℝ) - (p : ℝ) - 1) * erdos690_prob F 2 :=
          mul_nonneg (by linarith) h2_nn
        linarith
      exact le_of_mul_le_mul_right hmul (mul_pos hp_pos hp'_pos)

end OpenProofs.Erdos690
