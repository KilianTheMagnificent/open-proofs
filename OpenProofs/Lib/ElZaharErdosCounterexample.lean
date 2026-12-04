import FormalConjectures.ErdosProblems.«1111»
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Counterexamples to the El-Zahar–Erdős Conjecture (Erdős Problem #1111)

Upstream `Erdos1111.erdos_1111` (El-Zahar and Erdős, *Combinatorica* 5 (1985), 295–300) asks
whether for all `t, c ≥ 1` there exists `d ≥ 1` such that every finite `K_t`-free graph `G` with
`χ(G) ≥ d` contains anticomplete vertex sets `A, B` with `χ(G[A]) ≥ c` and `χ(G[B]) ≥ c`.

Attribution: The El-Zahar–Erdős conjecture was disproved in November 2026 by Chenghua Liu and
Boning Meng (*A disproof of the El-Zahar–Erdős conjecture*, arXiv:2611.24735).

This library gives a self-contained, elementary, zero-measure-theory clean-room construction
disproving the conjecture at `t = 3`, `c = 9`: for every `d : ℕ`, we construct a finite
triangle-free graph `G` with `χ(G) ≥ d` such that for any two anticomplete vertex subsets `A, B`,
at least one of `G[A]` and `G[B]` is 8-colorable (so its chromatic number is at most `8 < 9`).

Proof outline:
1. Finite product probability space on cross-block edges of `r = max d 2` blocks of size `n`, with
   block-distance-dependent edge probabilities `p(i, j) = D(j - i) / n` where `D(s) = B^(7^s)`.
2. Four finite-sum bad-event bounds (each `< 1/4`):
   - `badEvent1`: few triangles (deleting one vertex per triangle leaves `≥ 3n/4` per block and
     gives a triangle-free induced subgraph `G'`);
   - `badEvent2`: no large empty bipartite pair between any two blocks (forces `χ(G') ≥ d`);
   - `badEvent3`: no heavy empty bipartite pair at jump distance `j - i > s`;
   - `badEvent4`: every nonempty weak subset `S` has `< 2 |S|` edges (via an elementary symmetric
     polynomial Bernoulli tail bound, forcing 3-degeneracy and hence 4-colorability).
3. Deterministic finale: an ordered bipartiteness lemma on the auxiliary heavy-pair graphs
   `F_A, F_B` on `Fin r` shows that if neither `F_A` nor `F_B` is 2-colorable, then there are
   ordered heavy edges `u₁ < t_A ≤ v₁ < v₂`, producing an anticomplete heavy pair forbidden by
   `badEvent3`. Hence WLOG `F_X` is 2-colorable, splitting `X` into two weak parts, each
   4-colorable by 3-degeneracy, so `G'[X]` is 8-colorable.
-/

namespace OpenProofs.Lib.ElZaharErdosCounterexample

open Finset
open scoped Classical Nat

set_option maxHeartbeats 1200000

-- == Section 1: Elementary Sum, Exponential, Geometric, and Binomial Bounds ==

private lemma sum_union_le_of_nonneg {α : Type*} [DecidableEq α]
    (s t : Finset α) (f : α → ℝ) (hf : ∀ x ∈ s ∪ t, 0 ≤ f x) :
    ∑ x ∈ s ∪ t, f x ≤ ∑ x ∈ s, f x + ∑ x ∈ t, f x := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have hnonneg : 0 ≤ ∑ x ∈ s ∩ t, f x :=
    Finset.sum_nonneg fun x hx => hf x (Finset.mem_union_left t (Finset.mem_inter.mp hx).1)
  linarith

private lemma sum_biUnion_le_of_nonneg {ι α : Type*} [DecidableEq α]
    (I : Finset ι) (g : ι → Finset α) (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ I.biUnion g, f x ≤ ∑ i ∈ I, ∑ x ∈ g i, f x := by
  induction I using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have h1 := sum_union_le_of_nonneg (g a) (s.biUnion g) f (fun x _ => hf x)
    linarith

private lemma geom_quarter_sum_eq (K : ℕ) :
    ∑ k ∈ Finset.range K, (1 / 4 : ℝ) ^ k = (4 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ K) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

private lemma geom_quarter_sum_le (K : ℕ) :
    ∑ k ∈ Finset.range K, (1 / 4 : ℝ) ^ k ≤ 2 := by
  rw [geom_quarter_sum_eq]
  have h0 : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ K := by positivity
  linarith

private lemma sum_Icc_quarter_pow_le (M N : ℕ) :
    ∑ m ∈ Finset.Icc M N, (1 / 4 : ℝ) ^ m ≤ 2 * (1 / 4 : ℝ) ^ M := by
  by_cases hMN : M ≤ N
  · have hsum : ∑ m ∈ Finset.Icc M N, (1 / 4 : ℝ) ^ m =
        (1 / 4 : ℝ) ^ M * ∑ k ∈ Finset.range (N - M + 1), (1 / 4 : ℝ) ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun m _ => m - M) ?_ ?_ ?_ ?_
      · intro m hm
        simp only [Finset.mem_Icc, Finset.mem_range] at hm ⊢
        omega
      · intro m₁ hm₁ m₂ hm₂ heq
        simp only [Finset.mem_Icc] at hm₁ hm₂
        omega
      · intro k hk
        simp only [Finset.mem_range] at hk
        refine ⟨M + k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro m hm
        simp only [Finset.mem_Icc] at hm
        rw [← pow_add, Nat.add_sub_of_le hm.1]
    rw [hsum]
    have h1 := geom_quarter_sum_le (N - M + 1)
    have hpos : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ M := by positivity
    nlinarith
  · have hemp : Finset.Icc M N = ∅ := Finset.Icc_eq_empty hMN
    rw [hemp, Finset.sum_empty]
    positivity

private lemma exp_neg_four_mul_le (n : ℕ) {x : ℝ} (hx : 4 * (n : ℝ) ≤ x) :
    Real.exp (-x) ≤ (1 / 16 : ℝ) ^ n := by
  have h1 : Real.exp (-x) ≤ Real.exp (-(4 * (n : ℝ))) := Real.exp_le_exp.mpr (by linarith)
  have h2 : Real.exp (-(4 * (n : ℝ))) = (Real.exp (-4)) ^ n := by
    rw [show -(4 * (n : ℝ)) = (n : ℕ) * (-4 : ℝ) by ring, Real.exp_nat_mul]
  have h4 : (16 : ℝ) ≤ Real.exp 4 := by
    have hgt : (2 : ℝ) ≤ Real.exp 1 := Real.exp_one_gt_two.le
    calc (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
      _ ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) hgt 4
      _ = Real.exp ((4 : ℕ) * (1 : ℝ)) := (Real.exp_nat_mul 1 4).symm
      _ = Real.exp 4 := by norm_num
  have h3 : Real.exp (-4) ≤ 1 / 16 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) h4
  have h5 : (Real.exp (-4)) ^ n ≤ (1 / 16 : ℝ) ^ n :=
    pow_le_pow_left₀ (Real.exp_nonneg _) h3 n
  linarith

private lemma mul_quarter_pow_lt_quarter {K n : ℕ} (h : 4 * K ≤ n) :
    (K : ℝ) * (1 / 4 : ℝ) ^ n < 1 / 4 := by
  have h1 : 4 * K < 2 ^ n := lt_of_le_of_lt h Nat.lt_two_pow_self
  have h2 : (2 : ℕ) ^ n ≤ 4 ^ n := Nat.pow_le_pow_left (by norm_num) n
  have h3 : 4 * K < 4 ^ n := lt_of_lt_of_le h1 h2
  have h4 : (4 : ℝ) * (K : ℝ) < (4 : ℝ) ^ n := by exact_mod_cast h3
  have hpos : (0 : ℝ) < (4 : ℝ) ^ n := by positivity
  rw [one_div, inv_pow, ← div_eq_mul_inv, show (4⁻¹ : ℝ) = 1 / 4 by norm_num,
    div_lt_div_iff₀ hpos (by norm_num : (0 : ℝ) < 4)]
  linarith

private lemma two_mul_quarter_pow_lt_inv {r : ℕ} (hr : 1 ≤ r) :
    2 * (1 / 4 : ℝ) ^ (24 * r) < 1 / (12 * (r : ℝ)) := by
  have h1 : 24 * r < 2 ^ (24 * r) := Nat.lt_two_pow_self
  have h2 : (2 : ℕ) ^ (24 * r) ≤ 4 ^ (24 * r) := Nat.pow_le_pow_left (by norm_num) _
  have h3 : (24 : ℝ) * (r : ℝ) < (4 : ℝ) ^ (24 * r) := by
    exact_mod_cast lt_of_lt_of_le h1 h2
  have hpos1 : (0 : ℝ) < (4 : ℝ) ^ (24 * r) := by positivity
  have hpos2 : (0 : ℝ) < 12 * (r : ℝ) := by positivity
  rw [one_div, inv_pow, ← div_eq_mul_inv, div_lt_div_iff₀ hpos1 hpos2]
  linarith

private lemma pow_div_factorial_le_three_pow (k : ℕ) :
    (k : ℝ) ^ k / (k ! : ℝ) ≤ 3 ^ k := by
  have hsingle : (k : ℝ) ^ k / (k ! : ℝ) ≤ ∑ i ∈ Finset.range (k + 1), (k : ℝ) ^ i / (i ! : ℝ) :=
    Finset.single_le_sum (f := fun i => (k : ℝ) ^ i / (i ! : ℝ))
      (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self k))
  have hexp : ∑ i ∈ Finset.range (k + 1), (k : ℝ) ^ i / (i ! : ℝ) ≤ Real.exp (k : ℝ) :=
    Real.sum_le_exp_of_nonneg (Nat.cast_nonneg k) (k + 1)
  have hpow : Real.exp (k : ℝ) = (Real.exp 1) ^ k := by
    rw [show (k : ℝ) = (k : ℕ) * (1 : ℝ) by ring, Real.exp_nat_mul]
  have h3 : (Real.exp 1) ^ k ≤ 3 ^ k :=
    pow_le_pow_left₀ (Real.exp_nonneg 1) Real.exp_one_lt_three.le k
  linarith

private lemma factorial_mul_sum_powersetCard_prod_le {α : Type*} [DecidableEq α]
    (U : Finset α) (p : α → ℝ) (hp : ∀ e ∈ U, 0 ≤ p e) :
    ∀ k : ℕ, (k ! : ℝ) * ∑ F ∈ U.powersetCard k, ∏ e ∈ F, p e ≤ (∑ e ∈ U, p e) ^ k
  | 0 => by simp
  | k + 1 => by
    have ih := factorial_mul_sum_powersetCard_prod_le U p hp k
    have hstep1 :
        ((k + 1 : ℕ) : ℝ) * ∑ G ∈ U.powersetCard (k + 1), ∏ x ∈ G, p x =
          ∑ G ∈ U.powersetCard (k + 1), ∑ e ∈ G, (∏ x ∈ G.erase e, p x) * p e := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun G hG => ?_
      have hcard : G.card = k + 1 := (Finset.mem_powersetCard.mp hG).2
      have hterm : ∀ e ∈ G, (∏ x ∈ G.erase e, p x) * p e = ∏ x ∈ G, p x :=
        fun e he => Finset.prod_erase_mul G p he
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, hcard]
    let SS : Finset (Σ _ : Finset α, α) := (U.powersetCard (k + 1)).sigma (fun G => G)
    let psi : (Σ _ : Finset α, α) → Finset α × α := fun q => (q.1.erase q.2, q.2)
    have hpsi_inj : ∀ q₁ ∈ SS, ∀ q₂ ∈ SS, psi q₁ = psi q₂ → q₁ = q₂ := by
      intro q₁ hq₁ q₂ hq₂ heq
      have h1 : q₁.2 ∈ q₁.1 := (Finset.mem_sigma.mp hq₁).2
      have h2 : q₂.2 ∈ q₂.1 := (Finset.mem_sigma.mp hq₂).2
      have he : q₁.2 = q₂.2 := congrArg Prod.snd heq
      have her : q₁.1.erase q₁.2 = q₂.1.erase q₂.2 := congrArg Prod.fst heq
      have hG : q₁.1 = q₂.1 := by
        rw [← Finset.insert_erase h1, ← Finset.insert_erase h2, her, he]
      cases q₁
      cases q₂
      simp only at hG he
      subst hG
      subst he
      rfl
    have hpsi_sub : SS.image psi ⊆ U.powersetCard k ×ˢ U := by
      intro z hz
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hz
      have hq1 : q.1 ∈ U.powersetCard (k + 1) := (Finset.mem_sigma.mp hq).1
      have hq2 : q.2 ∈ q.1 := (Finset.mem_sigma.mp hq).2
      have hsub : q.1 ⊆ U := (Finset.mem_powersetCard.mp hq1).1
      have hcard : q.1.card = k + 1 := (Finset.mem_powersetCard.mp hq1).2
      refine Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, hsub hq2⟩
      · exact Finset.Subset.trans (Finset.erase_subset _ _) hsub
      · rw [Finset.card_erase_of_mem hq2, hcard]; omega
    have hstep2 :
        ∑ G ∈ U.powersetCard (k + 1), ∑ e ∈ G, (∏ x ∈ G.erase e, p x) * p e ≤
          (∑ F ∈ U.powersetCard k, ∏ x ∈ F, p x) * (∑ e ∈ U, p e) := by
      calc ∑ G ∈ U.powersetCard (k + 1), ∑ e ∈ G, (∏ x ∈ G.erase e, p x) * p e
          = ∑ q ∈ SS, (∏ x ∈ (psi q).1, p x) * p (psi q).2 := by
              rw [Finset.sum_sigma]
        _ = ∑ z ∈ SS.image psi, (∏ x ∈ z.1, p x) * p z.2 :=
              (Finset.sum_image (f := fun z : Finset α × α => (∏ x ∈ z.1, p x) * p z.2) hpsi_inj).symm
        _ ≤ ∑ z ∈ U.powersetCard k ×ˢ U, (∏ x ∈ z.1, p x) * p z.2 := by
              refine Finset.sum_le_sum_of_subset_of_nonneg hpsi_sub fun z hz _ => ?_
              have hz1 : z.1 ⊆ U := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hz).1).1
              have hz2 : z.2 ∈ U := (Finset.mem_product.mp hz).2
              exact mul_nonneg (Finset.prod_nonneg fun x hx => hp x (hz1 hx)) (hp z.2 hz2)
        _ = (∑ F ∈ U.powersetCard k, ∏ x ∈ F, p x) * (∑ e ∈ U, p e) := by
              rw [Finset.sum_product, Finset.sum_mul_sum]
    have hfac_nonneg : (0 : ℝ) ≤ (k ! : ℝ) := Nat.cast_nonneg _
    have hsum_nonneg : (0 : ℝ) ≤ ∑ e ∈ U, p e := Finset.sum_nonneg hp
    calc ((k + 1)! : ℝ) * ∑ G ∈ U.powersetCard (k + 1), ∏ x ∈ G, p x
        = (k ! : ℝ) * (((k + 1 : ℕ) : ℝ) * ∑ G ∈ U.powersetCard (k + 1), ∏ x ∈ G, p x) := by
            rw [Nat.factorial_succ, Nat.cast_mul]; ring
      _ ≤ (k ! : ℝ) * ((∑ F ∈ U.powersetCard k, ∏ x ∈ F, p x) * (∑ e ∈ U, p e)) := by
            rw [hstep1]
            exact mul_le_mul_of_nonneg_left hstep2 hfac_nonneg
      _ = ((k ! : ℝ) * ∑ F ∈ U.powersetCard k, ∏ x ∈ F, p x) * (∑ e ∈ U, p e) := by ring
      _ ≤ (∑ e ∈ U, p e) ^ k * (∑ e ∈ U, p e) :=
            mul_le_mul_of_nonneg_right ih hsum_nonneg
      _ = (∑ e ∈ U, p e) ^ (k + 1) := by rw [pow_succ]

private lemma sum_powersetCard_prod_le {α : Type*} [DecidableEq α]
    (U : Finset α) (p : α → ℝ) (hp : ∀ e ∈ U, 0 ≤ p e) {k : ℕ} (hk : 1 ≤ k) :
    ∑ F ∈ U.powersetCard k, ∏ e ∈ F, p e ≤ (3 * (∑ e ∈ U, p e) / (k : ℝ)) ^ k := by
  have hfac_pos : (0 : ℝ) < (k ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 := factorial_mul_sum_powersetCard_prod_le U p hp k
  have h2 : ∑ F ∈ U.powersetCard k, ∏ e ∈ F, p e ≤ (∑ e ∈ U, p e) ^ k / (k ! : ℝ) :=
    (le_div_iff₀' hfac_pos).mpr h1
  have h3 : (∑ e ∈ U, p e) ^ k / (k ! : ℝ) =
      ((∑ e ∈ U, p e) / (k : ℝ)) ^ k * ((k : ℝ) ^ k / (k ! : ℝ)) := by
    rw [div_pow]
    have hkne : (k : ℝ) ^ k ≠ 0 := pow_ne_zero k hk_pos.ne'
    field_simp
  have hsum_nonneg : (0 : ℝ) ≤ ∑ e ∈ U, p e := Finset.sum_nonneg hp
  have h4 : ((∑ e ∈ U, p e) / (k : ℝ)) ^ k * ((k : ℝ) ^ k / (k ! : ℝ)) ≤
      ((∑ e ∈ U, p e) / (k : ℝ)) ^ k * 3 ^ k :=
    mul_le_mul_of_nonneg_left (pow_div_factorial_le_three_pow k) (by positivity)
  have h5 : ((∑ e ∈ U, p e) / (k : ℝ)) ^ k * 3 ^ k = (3 * (∑ e ∈ U, p e) / (k : ℝ)) ^ k := by
    rw [← mul_pow]
    congr 1
    ring
  linarith

private lemma choose_le_three_mul_div_pow (N : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (N.choose k : ℝ) ≤ (3 * (N : ℝ) / (k : ℝ)) ^ k := by
  have h := sum_powersetCard_prod_le (Finset.range N) (fun _ => (1 : ℝ)) (fun _ _ => zero_le_one) hk
  simpa [Finset.card_powersetCard] using h

-- == Section 2: Finite Product Probability Space on E → Bool ==

private noncomputable def prodWeight {E : Type*} [Fintype E] (p : E → ℝ) (ω : E → Bool) : ℝ :=
  ∏ e : E, if ω e = true then p e else 1 - p e

private lemma prodWeight_nonneg {E : Type*} [Fintype E] (p : E → ℝ)
    (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1) (ω : E → Bool) : 0 ≤ prodWeight p ω := by
  refine Finset.prod_nonneg fun e _ => ?_
  have ⟨h0, h1⟩ := hp e
  split_ifs <;> linarith

private lemma sum_prodWeight_eq_one {E : Type*} [Fintype E] [DecidableEq E] (p : E → ℝ) :
    ∑ ω : E → Bool, prodWeight p ω = 1 := by
  have hpi : Fintype.piFinset (fun _ : E => (Finset.univ : Finset Bool)) = Finset.univ := by
    ext ω; simp [Fintype.mem_piFinset]
  have hps := Finset.prod_univ_sum (fun _ : E => (Finset.univ : Finset Bool))
    (fun e b => if b = true then p e else 1 - p e)
  rw [hpi] at hps
  have hlhs : ∏ e : E, ∑ b ∈ (Finset.univ : Finset Bool), (if b = true then p e else 1 - p e) = 1 := by
    refine Finset.prod_eq_one fun e _ => ?_
    change ∑ b : Bool, (if b = true then p e else 1 - p e) = 1
    rw [Fintype.sum_bool]
    simp
  unfold prodWeight
  rw [← hps, hlhs]

private lemma prob_all_true {E : Type*} [Fintype E] [DecidableEq E]
    (p : E → ℝ) (F : Finset E) :
    ∑ ω ∈ Finset.univ.filter (fun ω : E → Bool => ∀ e ∈ F, ω e = true), prodWeight p ω =
      ∏ e ∈ F, p e := by
  let f : E → Bool → ℝ := fun e b =>
    if e ∈ F then (if b = true then p e else 0) else (if b = true then p e else 1 - p e)
  have hpi : Fintype.piFinset (fun _ : E => (Finset.univ : Finset Bool)) = Finset.univ := by
    ext ω; simp [Fintype.mem_piFinset]
  have hps := Finset.prod_univ_sum (fun _ : E => (Finset.univ : Finset Bool)) f
  rw [hpi] at hps
  have hlhs : ∏ e : E, ∑ b ∈ (Finset.univ : Finset Bool), f e b = ∏ e ∈ F, p e := by
    calc ∏ e : E, ∑ b ∈ (Finset.univ : Finset Bool), f e b
        = ∏ e : E, (if e ∈ F then p e else 1) := by
            refine Finset.prod_congr rfl fun e _ => ?_
            rw [Fintype.sum_bool]
            dsimp only [f]
            by_cases he : e ∈ F <;> simp [he]
      _ = ∏ e ∈ F, p e := Fintype.prod_extend_by_one F p
  have hrhs : ∑ ω : E → Bool, ∏ e : E, f e (ω e) =
      ∑ ω ∈ Finset.univ.filter (fun ω : E → Bool => ∀ e ∈ F, ω e = true), prodWeight p ω := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases hω : ∀ e ∈ F, ω e = true
    · rw [if_pos hω]
      refine Finset.prod_congr rfl fun e _ => ?_
      dsimp only [f]
      split_ifs with he hbe
      · rfl
      · exfalso; exact hbe (hω e he)
      · rfl
      · rfl
    · rw [if_neg hω]
      push Not at hω
      obtain ⟨e₀, he₀F, hne⟩ := hω
      refine Finset.prod_eq_zero (Finset.mem_univ e₀) ?_
      dsimp only [f]
      simp [he₀F, hne]
  linarith

private lemma prob_all_false {E : Type*} [Fintype E] [DecidableEq E]
    (p : E → ℝ) (F : Finset E) :
    ∑ ω ∈ Finset.univ.filter (fun ω : E → Bool => ∀ e ∈ F, ω e = false), prodWeight p ω =
      ∏ e ∈ F, (1 - p e) := by
  let g : E → Bool → ℝ := fun e b =>
    if e ∈ F then (if b = true then 0 else 1 - p e) else (if b = true then p e else 1 - p e)
  have hpi : Fintype.piFinset (fun _ : E => (Finset.univ : Finset Bool)) = Finset.univ := by
    ext ω; simp [Fintype.mem_piFinset]
  have hps := Finset.prod_univ_sum (fun _ : E => (Finset.univ : Finset Bool)) g
  rw [hpi] at hps
  have hlhs : ∏ e : E, ∑ b ∈ (Finset.univ : Finset Bool), g e b = ∏ e ∈ F, (1 - p e) := by
    calc ∏ e : E, ∑ b ∈ (Finset.univ : Finset Bool), g e b
        = ∏ e : E, (if e ∈ F then 1 - p e else 1) := by
            refine Finset.prod_congr rfl fun e _ => ?_
            rw [Fintype.sum_bool]
            dsimp only [g]
            by_cases he : e ∈ F <;> simp [he]
      _ = ∏ e ∈ F, (1 - p e) := Fintype.prod_extend_by_one F (fun e => 1 - p e)
  have hrhs : ∑ ω : E → Bool, ∏ e : E, g e (ω e) =
      ∑ ω ∈ Finset.univ.filter (fun ω : E → Bool => ∀ e ∈ F, ω e = false), prodWeight p ω := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases hω : ∀ e ∈ F, ω e = false
    · rw [if_pos hω]
      refine Finset.prod_congr rfl fun e _ => ?_
      dsimp only [g]
      split_ifs with he hbe
      · exfalso
        have hfalse := hω e he
        rw [hbe] at hfalse
        exact Bool.noConfusion hfalse
      · rfl
      · rfl
      · rfl
    · rw [if_neg hω]
      push Not at hω
      obtain ⟨e₀, he₀F, hne⟩ := hω
      have htrue : ω e₀ = true := by cases h : ω e₀ <;> simp_all
      refine Finset.prod_eq_zero (Finset.mem_univ e₀) ?_
      dsimp only [g]
      simp [he₀F, htrue]
  linarith

private lemma prob_all_false_le_exp {E : Type*} [Fintype E] [DecidableEq E]
    (p : E → ℝ) (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1) (F : Finset E) :
    ∑ ω ∈ Finset.univ.filter (fun ω : E → Bool => ∀ e ∈ F, ω e = false), prodWeight p ω ≤
      Real.exp (- ∑ e ∈ F, p e) := by
  rw [prob_all_false]
  calc ∏ e ∈ F, (1 - p e)
      ≤ ∏ e ∈ F, Real.exp (-p e) := by
          refine Finset.prod_le_prod (fun e _ => by linarith [(hp e).2]) (fun e _ => ?_)
          have h := Real.add_one_le_exp (-p e)
          linarith
    _ = Real.exp (∑ e ∈ F, -p e) := (Real.exp_sum F (fun e => -p e)).symm
    _ = Real.exp (- ∑ e ∈ F, p e) := by rw [Finset.sum_neg_distrib]

private lemma prob_card_ge_le {E : Type*} [Fintype E] [DecidableEq E]
    (p : E → ℝ) (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1) (U : Finset E) {k : ℕ} (hk : 1 ≤ k) :
    ∑ ω ∈ Finset.univ.filter (fun ω : E → Bool => k ≤ (U.filter (fun e => ω e = true)).card),
        prodWeight p ω ≤
      (3 * (∑ e ∈ U, p e) / (k : ℝ)) ^ k := by
  let ev : Finset (E → Bool) :=
    Finset.univ.filter (fun ω : E → Bool => k ≤ (U.filter (fun e => ω e = true)).card)
  let cov : Finset (E → Bool) :=
    (U.powersetCard k).biUnion
      (fun F => Finset.univ.filter (fun ω : E → Bool => ∀ e ∈ F, ω e = true))
  have hsub : ev ⊆ cov := by
    intro ω hω
    have hkcard : k ≤ (U.filter (fun e => ω e = true)).card := (Finset.mem_filter.mp hω).2
    obtain ⟨F, hFsub, hFcard⟩ := Finset.exists_subset_card_eq hkcard
    refine Finset.mem_biUnion.mpr ⟨F, ?_, ?_⟩
    · exact Finset.mem_powersetCard.mpr ⟨Finset.Subset.trans hFsub (Finset.filter_subset _ _), hFcard⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e he => (Finset.mem_filter.mp (hFsub he)).2⟩
  calc ∑ ω ∈ ev, prodWeight p ω
      ≤ ∑ ω ∈ cov, prodWeight p ω :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun ω _ _ => prodWeight_nonneg p hp ω
    _ ≤ ∑ F ∈ U.powersetCard k,
          ∑ ω ∈ Finset.univ.filter (fun ω : E → Bool => ∀ e ∈ F, ω e = true), prodWeight p ω :=
          sum_biUnion_le_of_nonneg _ _ _ (prodWeight_nonneg p hp)
    _ = ∑ F ∈ U.powersetCard k, ∏ e ∈ F, p e :=
          Finset.sum_congr rfl fun F _ => prob_all_true p F
    _ ≤ (3 * (∑ e ∈ U, p e) / (k : ℝ)) ^ k :=
          sum_powersetCard_prod_le U p (fun e _ => (hp e).1) hk

private lemma exists_avoid_four_events {E : Type*} [Fintype E] [DecidableEq E]
    (p : E → ℝ) (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1)
    (B₁ B₂ B₃ B₄ : Finset (E → Bool))
    (h1 : ∑ ω ∈ B₁, prodWeight p ω < 1 / 4)
    (h2 : ∑ ω ∈ B₂, prodWeight p ω < 1 / 4)
    (h3 : ∑ ω ∈ B₃, prodWeight p ω < 1 / 4)
    (h4 : ∑ ω ∈ B₄, prodWeight p ω < 1 / 4) :
    ∃ ω : E → Bool, ω ∉ B₁ ∧ ω ∉ B₂ ∧ ω ∉ B₃ ∧ ω ∉ B₄ := by
  by_contra h
  push Not at h
  have huniv : Finset.univ ⊆ ((B₁ ∪ B₂) ∪ B₃) ∪ B₄ := by
    intro ω _
    by_cases h1' : ω ∈ B₁
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h1'))
    · by_cases h2' : ω ∈ B₂
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h2'))
      · by_cases h3' : ω ∈ B₃
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ h3')
        · exact Finset.mem_union_right _ (h ω h1' h2' h3')
  have hle : ∑ ω : E → Bool, prodWeight p ω ≤
      ∑ ω ∈ ((B₁ ∪ B₂) ∪ B₃) ∪ B₄, prodWeight p ω :=
    Finset.sum_le_sum_of_subset_of_nonneg huniv fun ω _ _ => prodWeight_nonneg p hp ω
  have hu1 := sum_union_le_of_nonneg ((B₁ ∪ B₂) ∪ B₃) B₄ (prodWeight p)
    (fun ω _ => prodWeight_nonneg p hp ω)
  have hu2 := sum_union_le_of_nonneg (B₁ ∪ B₂) B₃ (prodWeight p)
    (fun ω _ => prodWeight_nonneg p hp ω)
  have hu3 := sum_union_le_of_nonneg B₁ B₂ (prodWeight p)
    (fun ω _ => prodWeight_nonneg p hp ω)
  have hone := sum_prodWeight_eq_one p
  linarith

-- == Section 3: Deterministic Graph-Theoretic Lemmas ==

private lemma exists_min_right_edge_of_not_colorable_two {r : ℕ} (G : SimpleGraph (Fin r))
    (hnc : ¬ G.Colorable 2) :
    ∃ t : Fin r, (∃ u : Fin r, u < t ∧ G.Adj u t) ∧
      (∃ v w : Fin r, t ≤ v ∧ v < w ∧ G.Adj v w) := by
  let R : Finset (Fin r) := Finset.univ.filter (fun y => ∃ x : Fin r, x < y ∧ G.Adj x y)
  have hR : R.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hnc
    refine ⟨SimpleGraph.Coloring.mk (fun _ => (0 : Fin 2)) fun {a b} hab => ?_⟩
    exfalso
    rcases lt_or_gt_of_ne (G.ne_of_adj hab) with hlt | hlt
    · have hb : b ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨a, hlt, hab⟩⟩
      rw [hemp] at hb
      exact Finset.notMem_empty _ hb
    · have ha : a ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨b, hlt, hab.symm⟩⟩
      rw [hemp] at ha
      exact Finset.notMem_empty _ ha
  let t : Fin r := R.min' hR
  have htR : t ∈ R := Finset.min'_mem R hR
  have ht_left : ∃ u : Fin r, u < t ∧ G.Adj u t := (Finset.mem_filter.mp htR).2
  refine ⟨t, ht_left, ?_⟩
  by_contra hno
  push Not at hno
  apply hnc
  refine ⟨SimpleGraph.Coloring.mk (fun x => if x < t then (0 : Fin 2) else 1) ?_⟩
  intro a b hab heq
  have hne : a ≠ b := G.ne_of_adj hab
  have hordered : ∀ x y : Fin r, x < y → G.Adj x y →
      (if x < t then (0 : Fin 2) else 1) ≠ (if y < t then (0 : Fin 2) else 1) := by
    intro x y hxy hxy_adj heq'
    by_cases hxt : x < t
    · by_cases hyt : y < t
      · have hyR : y ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨x, hxy, hxy_adj⟩⟩
        exact not_le_of_gt hyt (Finset.min'_le R y hyR)
      · simp [hxt, hyt] at heq'
    · by_cases hyt : y < t
      · simp [hxt, hyt] at heq'
      · exact hno x y (not_lt.mp hxt) hxy hxy_adj
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact hordered a b hlt hab heq
  · exact hordered b a hlt hab.symm heq.symm

private lemma exists_nested_edges_of_not_colorable_two {r : ℕ}
    (G₁ G₂ : SimpleGraph (Fin r)) (h₁ : ¬ G₁.Colorable 2) (h₂ : ¬ G₂.Colorable 2) :
    (∃ u₁ t₁ v₂ w₂ : Fin r, u₁ < t₁ ∧ t₁ ≤ v₂ ∧ v₂ < w₂ ∧ G₁.Adj u₁ t₁ ∧ G₂.Adj v₂ w₂) ∨
    (∃ u₂ t₂ v₁ w₁ : Fin r, u₂ < t₂ ∧ t₂ ≤ v₁ ∧ v₁ < w₁ ∧ G₂.Adj u₂ t₂ ∧ G₁.Adj v₁ w₁) := by
  obtain ⟨t₁, ⟨u₁, hu₁, hadj1L⟩, ⟨v₁, w₁, hv₁, hvw₁, hadj1R⟩⟩ :=
    exists_min_right_edge_of_not_colorable_two G₁ h₁
  obtain ⟨t₂, ⟨u₂, hu₂, hadj2L⟩, ⟨v₂, w₂, hv₂, hvw₂, hadj2R⟩⟩ :=
    exists_min_right_edge_of_not_colorable_two G₂ h₂
  rcases le_total t₁ t₂ with hle | hle
  · exact Or.inl ⟨u₁, t₁, v₂, w₂, hu₁, le_trans hle hv₂, hvw₂, hadj1L, hadj2R⟩
  · exact Or.inr ⟨u₂, t₂, v₁, w₁, hu₂, le_trans hle hv₁, hvw₁, hadj2L, hadj1R⟩

private lemma exists_coloring_four_on_finset {W : Type*} [DecidableEq W] (H : SimpleGraph W)
    (hsparse : ∀ S : Finset W, S.Nonempty →
      ((S ×ˢ S).filter (fun p => H.Adj p.1 p.2)).card < 4 * S.card) :
    ∀ k : ℕ, ∀ S : Finset W, S.card = k →
      ∃ f : W → Fin 4, ∀ u ∈ S, ∀ v ∈ S, H.Adj u v → f u ≠ f v
  | 0, S, hcard => by
      refine ⟨fun _ => 0, fun u hu => ?_⟩
      rw [Finset.card_eq_zero.mp hcard] at hu
      exact False.elim (Finset.notMem_empty _ hu)
  | k + 1, S, hcard => by
      have hne : S.Nonempty := Finset.card_pos.mp (by omega)
      have hsp := hsparse S hne
      have hsum : ∑ u ∈ S, (S.filter (fun v => H.Adj u v)).card =
          ((S ×ˢ S).filter (fun p => H.Adj p.1 p.2)).card := by
        simp only [Finset.card_filter, Finset.sum_product]
      have hdeg : ∃ u₀ ∈ S, (S.filter (fun v => H.Adj u₀ v)).card < 4 := by
        by_contra h
        push Not at h
        have hge : 4 * S.card ≤ ∑ u ∈ S, (S.filter (fun v => H.Adj u v)).card := by
          calc 4 * S.card = ∑ _u ∈ S, 4 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
            _ ≤ ∑ u ∈ S, (S.filter (fun v => H.Adj u v)).card := Finset.sum_le_sum h
        omega
      obtain ⟨u₀, hu₀S, hdeg_lt⟩ := hdeg
      have her_card : (S.erase u₀).card = k := by
        rw [Finset.card_erase_of_mem hu₀S, hcard]
        omega
      obtain ⟨f', hf'⟩ := exists_coloring_four_on_finset H hsparse k (S.erase u₀) her_card
      let used : Finset (Fin 4) := (S.filter (fun v => H.Adj u₀ v)).image f'
      have hused_lt : used.card < 4 := lt_of_le_of_lt Finset.card_image_le hdeg_lt
      have hc0 : ∃ c₀ : Fin 4, c₀ ∉ used := by
        by_contra h
        push Not at h
        have hsub : (Finset.univ : Finset (Fin 4)) ⊆ used := fun c _ => h c
        have hle := Finset.card_le_card hsub
        simp only [Finset.card_univ, Fintype.card_fin] at hle
        omega
      obtain ⟨c₀, hc₀⟩ := hc0
      refine ⟨fun x => if x = u₀ then c₀ else f' x, fun u hu v hv huv => ?_⟩
      have hne_uv : u ≠ v := H.ne_of_adj huv
      by_cases hu0 : u = u₀
      · subst hu0
        have hv0 : v ≠ u := hne_uv.symm
        simp only [ite_true, hv0, ite_false]
        intro heq
        apply hc₀
        exact Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, huv⟩, heq.symm⟩
      · by_cases hv0 : v = u₀
        · subst hv0
          simp only [hu0, ite_false, ite_true]
          intro heq
          apply hc₀
          exact Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, huv.symm⟩, heq⟩
        · simp only [hu0, hv0, ite_false]
          exact hf' u (Finset.mem_erase.mpr ⟨hu0, hu⟩) v (Finset.mem_erase.mpr ⟨hv0, hv⟩) huv

private lemma colorable_four_of_sparse {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W)
    (hsparse : ∀ S : Finset W, S.Nonempty →
      ((S ×ˢ S).filter (fun p => H.Adj p.1 p.2)).card < 4 * S.card) :
    H.Colorable 4 := by
  obtain ⟨f, hf⟩ :=
    exists_coloring_four_on_finset H hsparse (Finset.univ : Finset W).card Finset.univ rfl
  exact ⟨SimpleGraph.Coloring.mk f fun {u v} huv => hf u (Finset.mem_univ _) v (Finset.mem_univ _) huv⟩

-- == Section 4: Hierarchical Random Graph and Four Bad-Event Bounds ==

private abbrev CrossEdge (r n : ℕ) :=
  { e : (Fin r × Fin n) × (Fin r × Fin n) // e.1.1 < e.2.1 }

private abbrev Tri (r n : ℕ) :=
  { t : (Fin r × Fin n) × (Fin r × Fin n) × (Fin r × Fin n) //
    t.1.1 < t.2.1.1 ∧ t.2.1.1 < t.2.2.1 }

private def triE12 {r n : ℕ} (t : Tri r n) : CrossEdge r n :=
  ⟨(t.1.1, t.1.2.1), t.2.1⟩

private def triE13 {r n : ℕ} (t : Tri r n) : CrossEdge r n :=
  ⟨(t.1.1, t.1.2.2), lt_trans t.2.1 t.2.2⟩

private def triE23 {r n : ℕ} (t : Tri r n) : CrossEdge r n :=
  ⟨(t.1.2.1, t.1.2.2), t.2.2⟩

private def randGraph {r n : ℕ} (ω : CrossEdge r n → Bool) : SimpleGraph (Fin r × Fin n) where
  Adj u v :=
    if h1 : u.1 < v.1 then ω ⟨(u, v), h1⟩ = true
    else if h2 : v.1 < u.1 then ω ⟨(v, u), h2⟩ = true
    else False
  symm := ⟨fun u v h => by
    rcases lt_trichotomy u.1 v.1 with h1 | h1 | h1
    · have h2 : ¬ v.1 < u.1 := not_lt.mpr h1.le
      simp only [h1, h2, dite_true, dite_false] at h ⊢
      exact h
    · simp only [h1, lt_irrefl, dite_false] at h ⊢
    · have h2 : ¬ u.1 < v.1 := not_lt.mpr h1.le
      simp only [h1, h2, dite_true, dite_false] at h ⊢
      exact h⟩
  loopless := ⟨fun u h => by simp at h⟩

private lemma randGraph_adj_of_lt {r n : ℕ} {ω : CrossEdge r n → Bool}
    {u v : Fin r × Fin n} (h : u.1 < v.1) :
    (randGraph ω).Adj u v ↔ ω ⟨(u, v), h⟩ = true := by
  simp [randGraph, h]

private lemma randGraph_ne_block_of_adj {r n : ℕ} {ω : CrossEdge r n → Bool}
    {u v : Fin r × Fin n} (h : (randGraph ω).Adj u v) : u.1 ≠ v.1 := by
  intro heq
  simp [randGraph, heq] at h

private def paramC (r : ℕ) : ℕ := 30 * r ^ 6
private def paramB (r : ℕ) : ℕ := 100 * (paramC r) ^ 2
private def paramD (r s : ℕ) : ℕ := (paramB r) ^ (7 ^ s)
private def paramN (r : ℕ) : ℕ := 54000 * r ^ 8 * (paramD r r) ^ 3 + 1

private noncomputable def edgeProb (r : ℕ) (e : CrossEdge r (paramN r)) : ℝ :=
  (paramD r (e.1.2.1.val - e.1.1.1.val) : ℝ) / (paramN r : ℝ)

private lemma paramC_pos {r : ℕ} (hr : 2 ≤ r) : 1 ≤ paramC r := by
  have h1 : 1 ≤ r ^ 6 := one_le_pow₀ (by omega)
  simp only [paramC]
  omega

private lemma paramB_pos {r : ℕ} (hr : 2 ≤ r) : 1 ≤ paramB r := by
  have h1 : 1 ≤ (paramC r) ^ 2 := one_le_pow₀ (paramC_pos hr)
  simp only [paramB]
  omega

private lemma paramB_ge_1600_sq {r : ℕ} (hr : 2 ≤ r) : 1600 * r ^ 2 ≤ paramB r := by
  have hC : 30 * r ^ 2 ≤ paramC r := by
    simp only [paramC]
    have hpow : r ^ 2 ≤ r ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
    omega
  have hC2 : 900 * r ^ 4 ≤ (paramC r) ^ 2 := by
    calc 900 * r ^ 4 = (30 * r ^ 2) ^ 2 := by ring
      _ ≤ (paramC r) ^ 2 := Nat.pow_le_pow_left hC 2
  have h4 : r ^ 2 ≤ r ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  simp only [paramB]
  omega

private lemma paramD_ge_paramB {r : ℕ} (_hr : 2 ≤ r) (s : ℕ) : paramB r ≤ paramD r s := by
  simp only [paramD]
  exact Nat.le_self_pow (by positivity : 7 ^ s ≠ 0) (paramB r)

private lemma paramD_pos {r : ℕ} (hr : 2 ≤ r) (s : ℕ) : 1 ≤ paramD r s :=
  le_trans (paramB_pos hr) (paramD_ge_paramB hr s)

private lemma paramD_mono {r : ℕ} (hr : 2 ≤ r) {s₁ s₂ : ℕ} (h : s₁ ≤ s₂) :
    paramD r s₁ ≤ paramD r s₂ :=
  Nat.pow_le_pow_right (paramB_pos hr) (Nat.pow_le_pow_right (by norm_num) h)

private lemma paramD_step {r : ℕ} (hr : 2 ≤ r) {s s' : ℕ} (h : s < s') :
    100 * (paramC r) ^ 2 * (paramD r s) ^ 6 ≤ paramD r s' := by
  calc 100 * (paramC r) ^ 2 * (paramD r s) ^ 6
      = paramB r * (paramD r s) ^ 6 := rfl
    _ ≤ paramD r s * (paramD r s) ^ 6 := Nat.mul_le_mul_right _ (paramD_ge_paramB hr s)
    _ = (paramD r s) ^ 7 := by ring
    _ = (paramB r) ^ (7 ^ s * 7) := by simp only [paramD, ← pow_mul]
    _ = paramD r (s + 1) := by simp only [paramD, pow_succ]
    _ ≤ paramD r s' := paramD_mono hr h

private lemma paramN_pos (r : ℕ) : 1 ≤ paramN r := by
  simp [paramN]

private lemma paramD_le_paramN {r : ℕ} (hr : 2 ≤ r) {s : ℕ} (hs : s ≤ r) :
    paramD r s ≤ paramN r := by
  have h1 : paramD r s ≤ paramD r r := paramD_mono hr hs
  have h2 : paramD r r ≤ (paramD r r) ^ 3 :=
    Nat.le_self_pow (by norm_num : 3 ≠ 0) (paramD r r)
  have h3 : 1 ≤ 54000 * r ^ 8 := by
    have : 1 ≤ r ^ 8 := one_le_pow₀ (by omega)
    omega
  simp only [paramN]
  nlinarith

private lemma edgeProb_mem_unit {r : ℕ} (hr : 2 ≤ r) (e : CrossEdge r (paramN r)) :
    0 ≤ edgeProb r e ∧ edgeProb r e ≤ 1 := by
  refine ⟨by unfold edgeProb; positivity, ?_⟩
  unfold edgeProb
  rw [div_le_one (Nat.cast_pos.mpr (paramN_pos r))]
  exact_mod_cast paramD_le_paramN hr (by have := e.1.2.1.isLt; omega)

private lemma four_mul_r_cube_le_paramN {r : ℕ} (hr : 2 ≤ r) : 4 * r ^ 3 ≤ paramN r := by
  have hD : 1 ≤ (paramD r r) ^ 3 := one_le_pow₀ (paramD_pos hr r)
  have hpow : r ^ 3 ≤ r ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h1 : r ^ 3 ≤ r ^ 8 * (paramD r r) ^ 3 := le_trans hpow (Nat.le_mul_of_pos_right _ hD)
  simp only [paramN]
  rw [mul_assoc]
  omega

private lemma four_mul_r_sq_le_paramN {r : ℕ} (hr : 2 ≤ r) : 4 * r ^ 2 ≤ paramN r := by
  have h1 : r ^ 2 ≤ r ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h2 := four_mul_r_cube_le_paramN hr
  omega

private lemma four_mul_r_le_paramN {r : ℕ} (hr : 2 ≤ r) : 4 * r ≤ paramN r := by
  have h1 : r ≤ r ^ 2 := Nat.le_self_pow (by norm_num : 2 ≠ 0) r
  have h2 := four_mul_r_sq_le_paramN hr
  omega

private lemma sixteen_mul_le_paramN {r : ℕ} (hr : 2 ≤ r) :
    16 * r ^ 4 * (paramD r r) ^ 3 < paramN r := by
  have hpow : r ^ 4 ≤ r ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h1 : r ^ 4 * (paramD r r) ^ 3 ≤ r ^ 8 * (paramD r r) ^ 3 := Nat.mul_le_mul_right _ hpow
  simp only [paramN]
  rw [mul_assoc, mul_assoc]
  omega

private lemma two_thousand_Lmax_le_paramN {r : ℕ} (hr : 2 ≤ r) :
    2000 * r ^ 3 * (27 * r ^ 5 * (paramD r r) ^ 2) ≤ paramN r := by
  have hD : (paramD r r) ^ 2 ≤ (paramD r r) ^ 3 :=
    Nat.pow_le_pow_right (paramD_pos hr r) (by norm_num)
  have h1 : 2000 * r ^ 3 * (27 * r ^ 5 * (paramD r r) ^ 2) =
      54000 * r ^ 8 * (paramD r r) ^ 2 := by ring
  have h2 : 54000 * r ^ 8 * (paramD r r) ^ 2 ≤ 54000 * r ^ 8 * (paramD r r) ^ 3 :=
    Nat.mul_le_mul_left _ hD
  rw [h1]
  simp only [paramN]
  omega

private def triCount {r n : ℕ} (ω : CrossEdge r n → Bool) : ℕ :=
  (Finset.univ.filter (fun t : Tri r n =>
    ω (triE12 t) = true ∧ ω (triE13 t) = true ∧ ω (triE23 t) = true)).card

private def blockPairEdges {r n : ℕ} (i j : Fin r) (hij : i < j)
    (X Y : Finset (Fin n)) : Finset (CrossEdge r n) :=
  (X ×ˢ Y).image (fun p => ⟨((i, p.1), (j, p.2)), hij⟩)

private lemma card_blockPairEdges {r n : ℕ} (i j : Fin r) (hij : i < j)
    (X Y : Finset (Fin n)) :
    (blockPairEdges i j hij X Y).card = X.card * Y.card := by
  unfold blockPairEdges
  rw [Finset.card_image_of_injective]
  · exact Finset.card_product X Y
  · rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
    simp only [Subtype.mk.injEq, Prod.mk.injEq] at h
    exact Prod.ext h.1.2 h.2.2

private def edgesIn {r n : ℕ} (S : Finset (Fin r × Fin n)) : Finset (CrossEdge r n) :=
  Finset.univ.filter (fun e => e.1.1 ∈ S ∧ e.1.2 ∈ S)

private def IsWeak (r : ℕ) (S : Finset (Fin r × Fin (paramN r))) : Prop :=
  ∀ (i j : Fin r), i < j →
    paramC r * (paramD r (j.val - i.val)) ^ 3 *
      min (S.filter (fun v => v.1 = i)).card (S.filter (fun v => v.1 = j)).card ≤ paramN r

private def badEvent1 (r : ℕ) : Finset (CrossEdge r (paramN r) → Bool) :=
  Finset.univ.filter (fun ω => paramN r ≤ 4 * r * triCount ω)

private def badEvent2 (r : ℕ) : Finset (CrossEdge r (paramN r) → Bool) :=
  Finset.univ.filter (fun ω =>
    ∃ (i j : Fin r) (hij : i < j) (X Y : Finset (Fin (paramN r))),
      paramN r / (2 * r) ≤ X.card ∧ paramN r / (2 * r) ≤ Y.card ∧
      ∀ x ∈ X, ∀ y ∈ Y, ω ⟨((i, x), (j, y)), hij⟩ = false)

private def badEvent3 (r : ℕ) : Finset (CrossEdge r (paramN r) → Bool) :=
  Finset.univ.filter (fun ω =>
    ∃ (i j : Fin r) (hij : i < j) (s : Fin r),
      s.val < j.val - i.val ∧
      ∃ (X Y : Finset (Fin (paramN r))),
        paramN r < paramC r * (paramD r s.val) ^ 3 * X.card ∧
        paramN r < paramC r * (paramD r s.val) ^ 3 * Y.card ∧
        ∀ x ∈ X, ∀ y ∈ Y, ω ⟨((i, x), (j, y)), hij⟩ = false)

private noncomputable def badEvent4 (r : ℕ) : Finset (CrossEdge r (paramN r) → Bool) :=
  Finset.univ.filter (fun ω =>
    ∃ S : Finset (Fin r × Fin (paramN r)),
      S.Nonempty ∧ IsWeak r S ∧
      2 * S.card ≤ ((edgesIn S).filter (fun e => ω e = true)).card)

private lemma prob_badEvent1_lt {r : ℕ} (hr : 2 ≤ r) :
    ∑ ω ∈ badEvent1 r, prodWeight (edgeProb r) ω < 1 / 4 := by
  let n := paramN r
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (paramN_pos r)
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp := edgeProb_mem_unit hr
  have hexp_eq :
      ∑ ω : CrossEdge r n → Bool, prodWeight (edgeProb r) ω * (triCount ω : ℝ) =
        ∑ t : Tri r n,
          ∑ ω ∈ Finset.univ.filter (fun ω : CrossEdge r n → Bool =>
            ω (triE12 t) = true ∧ ω (triE13 t) = true ∧ ω (triE23 t) = true),
            prodWeight (edgeProb r) ω := by
    calc ∑ ω : CrossEdge r n → Bool, prodWeight (edgeProb r) ω * (triCount ω : ℝ)
        = ∑ ω : CrossEdge r n → Bool,
            ∑ t : Tri r n,
              if (ω (triE12 t) = true ∧ ω (triE13 t) = true ∧ ω (triE23 t) = true)
              then prodWeight (edgeProb r) ω else 0 := by
            refine Finset.sum_congr rfl fun ω _ => ?_
            unfold triCount
            rw [Finset.natCast_card_filter, Finset.mul_sum]
            refine Finset.sum_congr rfl fun t _ => ?_
            split_ifs <;> ring
      _ = ∑ t : Tri r n,
            ∑ ω : CrossEdge r n → Bool,
              if (ω (triE12 t) = true ∧ ω (triE13 t) = true ∧ ω (triE23 t) = true)
              then prodWeight (edgeProb r) ω else 0 := Finset.sum_comm
      _ = ∑ t : Tri r n,
            ∑ ω ∈ Finset.univ.filter (fun ω : CrossEdge r n → Bool =>
              ω (triE12 t) = true ∧ ω (triE13 t) = true ∧ ω (triE23 t) = true),
              prodWeight (edgeProb r) ω := by
            refine Finset.sum_congr rfl fun t _ => (Finset.sum_filter _ _).symm
  have htri_term : ∀ t : Tri r n,
      ∑ ω ∈ Finset.univ.filter (fun ω : CrossEdge r n → Bool =>
        ω (triE12 t) = true ∧ ω (triE13 t) = true ∧ ω (triE23 t) = true),
        prodWeight (edgeProb r) ω ≤ ((paramD r r : ℝ) / (n : ℝ)) ^ 3 := by
    intro t
    let F : Finset (CrossEdge r n) := {triE12 t, triE13 t, triE23 t}
    have heq_filter :
        Finset.univ.filter (fun ω : CrossEdge r n → Bool =>
          ω (triE12 t) = true ∧ ω (triE13 t) = true ∧ ω (triE23 t) = true) =
        Finset.univ.filter (fun ω : CrossEdge r n → Bool => ∀ e ∈ F, ω e = true) := by
      ext ω
      simp [F]
    have hpat :
        ∑ ω ∈ Finset.univ.filter (fun ω : CrossEdge r n → Bool => ∀ e ∈ F, ω e = true),
          prodWeight (edgeProb r) ω = ∏ e ∈ F, edgeProb r e := by
      convert prob_all_true (edgeProb r) F
    rw [heq_filter, hpat]
    have hne12 : triE12 t ≠ triE13 t := by
      intro h
      exact (ne_of_lt t.2.2) (congrArg (fun e : CrossEdge r n => e.1.2.1) h)
    have hne13 : triE12 t ≠ triE23 t := by
      intro h
      exact (ne_of_lt t.2.1) (congrArg (fun e : CrossEdge r n => e.1.1.1) h)
    have hne23 : triE13 t ≠ triE23 t := by
      intro h
      exact (ne_of_lt t.2.1) (congrArg (fun e : CrossEdge r n => e.1.1.1) h)
    have hprod : ∏ e ∈ F, edgeProb r e =
        edgeProb r (triE12 t) * edgeProb r (triE13 t) * edgeProb r (triE23 t) := by
      dsimp only [F]
      rw [Finset.prod_insert (by simp [hne12, hne13]),
        Finset.prod_insert (by simp [hne23]), Finset.prod_singleton]
      ring
    rw [hprod]
    have hle : ∀ e : CrossEdge r n, edgeProb r e ≤ (paramD r r : ℝ) / (n : ℝ) := fun e => by
      unfold edgeProb
      refine div_le_div_of_nonneg_right ?_ hn_pos.le
      exact_mod_cast paramD_mono hr (by have := e.1.2.1.isLt; omega)
    have h12 : edgeProb r (triE12 t) * edgeProb r (triE13 t) ≤
        ((paramD r r : ℝ) / (n : ℝ)) * ((paramD r r : ℝ) / (n : ℝ)) :=
      mul_le_mul (hle _) (hle _) (hp _).1 (by positivity)
    calc edgeProb r (triE12 t) * edgeProb r (triE13 t) * edgeProb r (triE23 t)
        ≤ (((paramD r r : ℝ) / (n : ℝ)) * ((paramD r r : ℝ) / (n : ℝ))) *
            ((paramD r r : ℝ) / (n : ℝ)) :=
          mul_le_mul h12 (hle _) (hp _).1 (by positivity)
      _ = ((paramD r r : ℝ) / (n : ℝ)) ^ 3 := by ring
  have hcard_tri : (Fintype.card (Tri r n) : ℝ) ≤ ((r : ℝ) * (n : ℝ)) ^ 3 := by
    have h1 : Fintype.card (Tri r n) ≤
        Fintype.card ((Fin r × Fin n) × (Fin r × Fin n) × (Fin r × Fin n)) :=
      Fintype.card_subtype_le _
    simp only [Fintype.card_prod, Fintype.card_fin] at h1
    have h2 : Fintype.card (Tri r n) ≤ (r * n) ^ 3 := by
      calc Fintype.card (Tri r n) ≤ (r * n) * ((r * n) * (r * n)) := h1
        _ = (r * n) ^ 3 := by ring
    exact_mod_cast h2
  have hexp_le :
      ∑ ω : CrossEdge r n → Bool, prodWeight (edgeProb r) ω * (triCount ω : ℝ) ≤
        (r : ℝ) ^ 3 * (paramD r r : ℝ) ^ 3 := by
    rw [hexp_eq]
    calc ∑ t : Tri r n,
            ∑ ω ∈ Finset.univ.filter (fun ω : CrossEdge r n → Bool =>
              ω (triE12 t) = true ∧ ω (triE13 t) = true ∧ ω (triE23 t) = true),
              prodWeight (edgeProb r) ω
        ≤ ∑ _t : Tri r n, ((paramD r r : ℝ) / (n : ℝ)) ^ 3 :=
            Finset.sum_le_sum fun t _ => htri_term t
      _ = (Fintype.card (Tri r n) : ℝ) * ((paramD r r : ℝ) / (n : ℝ)) ^ 3 := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ ((r : ℝ) * (n : ℝ)) ^ 3 * ((paramD r r : ℝ) / (n : ℝ)) ^ 3 :=
            mul_le_mul_of_nonneg_right hcard_tri (by positivity)
      _ = (r : ℝ) ^ 3 * (paramD r r : ℝ) ^ 3 := by field_simp
  have hmarkov :
      ((n : ℝ) / (4 * (r : ℝ))) * ∑ ω ∈ badEvent1 r, prodWeight (edgeProb r) ω ≤
        (r : ℝ) ^ 3 * (paramD r r : ℝ) ^ 3 := by
    rw [Finset.mul_sum]
    calc ∑ ω ∈ badEvent1 r, (n : ℝ) / (4 * (r : ℝ)) * prodWeight (edgeProb r) ω
        ≤ ∑ ω ∈ badEvent1 r, prodWeight (edgeProb r) ω * (triCount ω : ℝ) := by
            refine Finset.sum_le_sum fun ω hω => ?_
            have hle_nat : n ≤ 4 * r * triCount ω := (Finset.mem_filter.mp hω).2
            have hle_r : (n : ℝ) ≤ 4 * (r : ℝ) * (triCount ω : ℝ) := by exact_mod_cast hle_nat
            have hdiv : (n : ℝ) / (4 * (r : ℝ)) ≤ (triCount ω : ℝ) :=
              (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (r : ℝ))).mpr (by linarith)
            have hw := prodWeight_nonneg (edgeProb r) hp ω
            nlinarith
      _ ≤ ∑ ω : CrossEdge r n → Bool, prodWeight (edgeProb r) ω * (triCount ω : ℝ) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun ω _ _ => ?_
            exact mul_nonneg (prodWeight_nonneg (edgeProb r) hp ω) (Nat.cast_nonneg _)
      _ ≤ (r : ℝ) ^ 3 * (paramD r r : ℝ) ^ 3 := hexp_le
  have h16 : (16 : ℝ) * (r : ℝ) ^ 4 * (paramD r r : ℝ) ^ 3 < (n : ℝ) := by
    exact_mod_cast sixteen_mul_le_paramN hr
  have h4r_pos : (0 : ℝ) < 4 * (r : ℝ) := by positivity
  have hmul : (n : ℝ) * ∑ ω ∈ badEvent1 r, prodWeight (edgeProb r) ω ≤
      4 * (r : ℝ) ^ 4 * (paramD r r : ℝ) ^ 3 := by
    have h := mul_le_mul_of_nonneg_left hmarkov h4r_pos.le
    have hleft : 4 * (r : ℝ) *
        ((n : ℝ) / (4 * (r : ℝ)) * ∑ ω ∈ badEvent1 r, prodWeight (edgeProb r) ω) =
        (n : ℝ) * ∑ ω ∈ badEvent1 r, prodWeight (edgeProb r) ω := by field_simp
    linarith
  nlinarith

private lemma prob_badEvent2_lt {r : ℕ} (hr : 2 ≤ r) :
    ∑ ω ∈ badEvent2 r, prodWeight (edgeProb r) ω < 1 / 4 := by
  let n := paramN r
  let k0 := n / (2 * r)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (paramN_pos r)
  have hp := edgeProb_mem_unit hr
  have hk0_ge : n ≤ 4 * r * k0 := by
    have h4r : 4 * r ≤ n := four_mul_r_le_paramN hr
    have hdiv := Nat.div_add_mod n (2 * r)
    have hmod : n % (2 * r) < 2 * r := Nat.mod_lt n (by omega)
    have hk0_pos : 1 ≤ k0 := Nat.div_pos (by omega) (by omega)
    have h2r_le : 2 * r ≤ 2 * r * k0 := Nat.le_mul_of_pos_right (2 * r) hk0_pos
    have h4eq : 4 * r * k0 = 2 * r * k0 + 2 * r * k0 := by ring
    dsimp only [k0] at h2r_le h4eq ⊢
    omega
  let Idx := (Finset.univ : Finset ((Fin r × Fin r) × (Finset (Fin n) × Finset (Fin n)))).filter
    (fun q => q.1.1 < q.1.2 ∧ k0 ≤ q.2.1.card ∧ k0 ≤ q.2.2.card)
  let ev (q : (Fin r × Fin r) × (Finset (Fin n) × Finset (Fin n))) :
      Finset (CrossEdge r n → Bool) :=
    if hij : q.1.1 < q.1.2 then
      Finset.univ.filter (fun ω => ∀ e ∈ blockPairEdges q.1.1 q.1.2 hij q.2.1 q.2.2, ω e = false)
    else ∅
  have hsub : badEvent2 r ⊆ Idx.biUnion ev := by
    intro ω hω
    obtain ⟨i, j, hij, X, Y, hX, hY, hno⟩ := (Finset.mem_filter.mp hω).2
    refine Finset.mem_biUnion.mpr ⟨((i, j), (X, Y)), ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, hX, hY⟩
    · simp only [ev, hij, dite_true, Finset.mem_filter, Finset.mem_univ, true_and]
      intro e he
      obtain ⟨p, hpXY, rfl⟩ := Finset.mem_image.mp he
      exact hno p.1 (Finset.mem_product.mp hpXY).1 p.2 (Finset.mem_product.mp hpXY).2
  have hev_bound : ∀ q ∈ Idx, ∑ ω ∈ ev q, prodWeight (edgeProb r) ω ≤ (1 / 16 : ℝ) ^ n := by
    intro q hq
    obtain ⟨hij, hX, hY⟩ := (Finset.mem_filter.mp hq).2
    simp only [ev, hij, dite_true]
    refine le_trans (prob_all_false_le_exp (edgeProb r) hp _) (exp_neg_four_mul_le n ?_)
    have hsum_eq :
        ∑ e ∈ blockPairEdges q.1.1 q.1.2 hij q.2.1 q.2.2, edgeProb r e =
          (q.2.1.card : ℝ) * (q.2.2.card : ℝ) *
            ((paramD r (q.1.2.val - q.1.1.val) : ℝ) / (n : ℝ)) := by
      have hconst : ∀ e ∈ blockPairEdges q.1.1 q.1.2 hij q.2.1 q.2.2,
          edgeProb r e = (paramD r (q.1.2.val - q.1.1.val) : ℝ) / (n : ℝ) := by
        intro e he
        obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp he
        rfl
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, card_blockPairEdges,
        Nat.cast_mul]
    rw [hsum_eq]
    have hD_ge : (1600 : ℝ) * (r : ℝ) ^ 2 ≤ (paramD r (q.1.2.val - q.1.1.val) : ℝ) := by
      exact_mod_cast le_trans (paramB_ge_1600_sq hr) (paramD_ge_paramB hr _)
    have hX_r : (n : ℝ) ≤ 4 * (r : ℝ) * (q.2.1.card : ℝ) := by
      exact_mod_cast le_trans hk0_ge (Nat.mul_le_mul_left (4 * r) hX)
    have hY_r : (n : ℝ) ≤ 4 * (r : ℝ) * (q.2.2.card : ℝ) := by
      exact_mod_cast le_trans hk0_ge (Nat.mul_le_mul_left (4 * r) hY)
    have hXY : (n : ℝ) ^ 2 ≤ 16 * (r : ℝ) ^ 2 * ((q.2.1.card : ℝ) * (q.2.2.card : ℝ)) := by
      have := mul_le_mul hX_r hY_r hn_pos.le (by positivity)
      linarith
    have h1 : (q.2.1.card : ℝ) * (q.2.2.card : ℝ) * (1600 * (r : ℝ) ^ 2) ≤
        (q.2.1.card : ℝ) * (q.2.2.card : ℝ) * (paramD r (q.1.2.val - q.1.1.val) : ℝ) :=
      mul_le_mul_of_nonneg_left hD_ge (by positivity)
    rw [mul_div_assoc', le_div_iff₀ hn_pos]
    nlinarith
  have hcard_Idx : (Idx.card : ℝ) ≤ (r : ℝ) ^ 2 * (4 : ℝ) ^ n := by
    have h1 : Idx.card ≤
        Fintype.card ((Fin r × Fin r) × (Finset (Fin n) × Finset (Fin n))) :=
      le_trans (Finset.card_filter_le _ _) (by simp)
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_finset] at h1
    have h2 : Idx.card ≤ r ^ 2 * 4 ^ n := by
      calc Idx.card ≤ r * r * (2 ^ n * 2 ^ n) := h1
        _ = r ^ 2 * (2 * 2) ^ n := by rw [mul_pow]; ring
        _ = r ^ 2 * 4 ^ n := by norm_num
    exact_mod_cast h2
  calc ∑ ω ∈ badEvent2 r, prodWeight (edgeProb r) ω
      ≤ ∑ ω ∈ Idx.biUnion ev, prodWeight (edgeProb r) ω :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun ω _ _ => prodWeight_nonneg (edgeProb r) hp ω
    _ ≤ ∑ q ∈ Idx, ∑ ω ∈ ev q, prodWeight (edgeProb r) ω :=
          sum_biUnion_le_of_nonneg Idx ev _ (prodWeight_nonneg (edgeProb r) hp)
    _ ≤ ∑ _q ∈ Idx, (1 / 16 : ℝ) ^ n := Finset.sum_le_sum hev_bound
    _ = (Idx.card : ℝ) * (1 / 16 : ℝ) ^ n := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((r : ℝ) ^ 2 * (4 : ℝ) ^ n) * (1 / 16 : ℝ) ^ n :=
          mul_le_mul_of_nonneg_right hcard_Idx (by positivity)
    _ = ((r ^ 2 : ℕ) : ℝ) * (1 / 4 : ℝ) ^ n := by
          push_cast; rw [mul_assoc, ← mul_pow]; norm_num
    _ < 1 / 4 := mul_quarter_pow_lt_quarter (four_mul_r_sq_le_paramN hr)

private lemma prob_badEvent3_lt {r : ℕ} (hr : 2 ≤ r) :
    ∑ ω ∈ badEvent3 r, prodWeight (edgeProb r) ω < 1 / 4 := by
  let n := paramN r
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (paramN_pos r)
  have hp := edgeProb_mem_unit hr
  let Idx :=
    (Finset.univ : Finset (((Fin r × Fin r) × Fin r) × (Finset (Fin n) × Finset (Fin n)))).filter
      (fun q => q.1.1.1 < q.1.1.2 ∧ q.1.2.val < q.1.1.2.val - q.1.1.1.val ∧
        n < paramC r * (paramD r q.1.2.val) ^ 3 * q.2.1.card ∧
        n < paramC r * (paramD r q.1.2.val) ^ 3 * q.2.2.card)
  let ev (q : ((Fin r × Fin r) × Fin r) × (Finset (Fin n) × Finset (Fin n))) :
      Finset (CrossEdge r n → Bool) :=
    if hij : q.1.1.1 < q.1.1.2 then
      Finset.univ.filter (fun ω =>
        ∀ e ∈ blockPairEdges q.1.1.1 q.1.1.2 hij q.2.1 q.2.2, ω e = false)
    else ∅
  have hsub : badEvent3 r ⊆ Idx.biUnion ev := by
    intro ω hω
    obtain ⟨i, j, hij, s, hs, X, Y, hX, hY, hno⟩ := (Finset.mem_filter.mp hω).2
    refine Finset.mem_biUnion.mpr ⟨(((i, j), s), (X, Y)), ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, hs, hX, hY⟩
    · simp only [ev, hij, dite_true, Finset.mem_filter, Finset.mem_univ, true_and]
      intro e he
      obtain ⟨p, hpXY, rfl⟩ := Finset.mem_image.mp he
      exact hno p.1 (Finset.mem_product.mp hpXY).1 p.2 (Finset.mem_product.mp hpXY).2
  have hev_bound : ∀ q ∈ Idx, ∑ ω ∈ ev q, prodWeight (edgeProb r) ω ≤ (1 / 16 : ℝ) ^ n := by
    intro q hq
    obtain ⟨hij, hs, hX, hY⟩ := (Finset.mem_filter.mp hq).2
    simp only [ev, hij, dite_true]
    refine le_trans (prob_all_false_le_exp (edgeProb r) hp _) (exp_neg_four_mul_le n ?_)
    have hsum_eq :
        ∑ e ∈ blockPairEdges q.1.1.1 q.1.1.2 hij q.2.1 q.2.2, edgeProb r e =
          (q.2.1.card : ℝ) * (q.2.2.card : ℝ) *
            ((paramD r (q.1.1.2.val - q.1.1.1.val) : ℝ) / (n : ℝ)) := by
      have hconst : ∀ e ∈ blockPairEdges q.1.1.1 q.1.1.2 hij q.2.1 q.2.2,
          edgeProb r e = (paramD r (q.1.1.2.val - q.1.1.1.val) : ℝ) / (n : ℝ) := by
        intro e he
        obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp he
        rfl
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, card_blockPairEdges,
        Nat.cast_mul]
    rw [hsum_eq]
    have hD_step : (100 : ℝ) * (paramC r : ℝ) ^ 2 * (paramD r q.1.2.val : ℝ) ^ 6 ≤
        (paramD r (q.1.1.2.val - q.1.1.1.val) : ℝ) := by
      exact_mod_cast paramD_step hr hs
    have hX_r : (n : ℝ) ≤ (paramC r : ℝ) * (paramD r q.1.2.val : ℝ) ^ 3 * (q.2.1.card : ℝ) := by
      exact_mod_cast hX.le
    have hY_r : (n : ℝ) ≤ (paramC r : ℝ) * (paramD r q.1.2.val : ℝ) ^ 3 * (q.2.2.card : ℝ) := by
      exact_mod_cast hY.le
    have hXY : (n : ℝ) ^ 2 ≤
        ((paramC r : ℝ) ^ 2 * (paramD r q.1.2.val : ℝ) ^ 6) *
          ((q.2.1.card : ℝ) * (q.2.2.card : ℝ)) := by
      have := mul_le_mul hX_r hY_r hn_pos.le (by positivity)
      linarith
    have h1 : (q.2.1.card : ℝ) * (q.2.2.card : ℝ) *
          (100 * (paramC r : ℝ) ^ 2 * (paramD r q.1.2.val : ℝ) ^ 6) ≤
        (q.2.1.card : ℝ) * (q.2.2.card : ℝ) *
          (paramD r (q.1.1.2.val - q.1.1.1.val) : ℝ) :=
      mul_le_mul_of_nonneg_left hD_step (by positivity)
    rw [mul_div_assoc', le_div_iff₀ hn_pos]
    nlinarith
  have hcard_Idx : (Idx.card : ℝ) ≤ (r : ℝ) ^ 3 * (4 : ℝ) ^ n := by
    have h1 : Idx.card ≤
        Fintype.card (((Fin r × Fin r) × Fin r) × (Finset (Fin n) × Finset (Fin n))) :=
      le_trans (Finset.card_filter_le _ _) (by simp)
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_finset] at h1
    have h2 : Idx.card ≤ r ^ 3 * 4 ^ n := by
      calc Idx.card ≤ r * r * r * (2 ^ n * 2 ^ n) := h1
        _ = r ^ 3 * (2 * 2) ^ n := by rw [mul_pow]; ring
        _ = r ^ 3 * 4 ^ n := by norm_num
    exact_mod_cast h2
  calc ∑ ω ∈ badEvent3 r, prodWeight (edgeProb r) ω
      ≤ ∑ ω ∈ Idx.biUnion ev, prodWeight (edgeProb r) ω :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun ω _ _ => prodWeight_nonneg (edgeProb r) hp ω
    _ ≤ ∑ q ∈ Idx, ∑ ω ∈ ev q, prodWeight (edgeProb r) ω :=
          sum_biUnion_le_of_nonneg Idx ev _ (prodWeight_nonneg (edgeProb r) hp)
    _ ≤ ∑ _q ∈ Idx, (1 / 16 : ℝ) ^ n := Finset.sum_le_sum hev_bound
    _ = (Idx.card : ℝ) * (1 / 16 : ℝ) ^ n := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((r : ℝ) ^ 3 * (4 : ℝ) ^ n) * (1 / 16 : ℝ) ^ n :=
          mul_le_mul_of_nonneg_right hcard_Idx (by positivity)
    _ = ((r ^ 3 : ℕ) : ℝ) * (1 / 4 : ℝ) ^ n := by
          push_cast; rw [mul_assoc, ← mul_pow]; norm_num
    _ < 1 / 4 := mul_quarter_pow_lt_quarter (four_mul_r_cube_le_paramN hr)

private lemma edgesIn_card_bound {r n : ℕ} (S : Finset (Fin r × Fin n)) :
    2 * (edgesIn S).card + S.card ≤ S.card * S.card := by
  let A₁ : Finset ((Fin r × Fin n) × (Fin r × Fin n)) :=
    (edgesIn S).image (fun e => (e.1.1, e.1.2))
  let A₂ : Finset ((Fin r × Fin n) × (Fin r × Fin n)) :=
    (edgesIn S).image (fun e => (e.1.2, e.1.1))
  let A₃ : Finset ((Fin r × Fin n) × (Fin r × Fin n)) :=
    S.image (fun v => (v, v))
  have hA1 : A₁.card = (edgesIn S).card :=
    Finset.card_image_of_injective _ fun _ _ h =>
      Subtype.ext (Prod.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
  have hA2 : A₂.card = (edgesIn S).card :=
    Finset.card_image_of_injective _ fun _ _ h =>
      Subtype.ext (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
  have hA3 : A₃.card = S.card :=
    Finset.card_image_of_injective _ fun _ _ h => congrArg Prod.fst h
  have hd12 : Disjoint A₁ A₂ := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    obtain ⟨e₁, _, rfl⟩ := Finset.mem_image.mp hp1
    obtain ⟨e₂, _, h2⟩ := Finset.mem_image.mp hp2
    have hlt2 := e₂.2
    have hfst : e₂.1.2 = e₁.1.1 := congrArg Prod.fst h2
    have hsnd : e₂.1.1 = e₁.1.2 := congrArg Prod.snd h2
    rw [hfst, hsnd] at hlt2
    exact lt_asymm e₁.2 hlt2
  have hd12_3 : Disjoint (A₁ ∪ A₂) A₃ := by
    rw [Finset.disjoint_left]
    intro p hp12 hp3
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hp3
    rcases Finset.mem_union.mp hp12 with hp1 | hp2
    · obtain ⟨e, _, h⟩ := Finset.mem_image.mp hp1
      have hlt := e.2
      have hfst : e.1.1 = v := congrArg Prod.fst h
      have hsnd : e.1.2 = v := congrArg Prod.snd h
      rw [hfst, hsnd] at hlt
      exact lt_irrefl _ hlt
    · obtain ⟨e, _, h⟩ := Finset.mem_image.mp hp2
      have hlt := e.2
      have hfst : e.1.2 = v := congrArg Prod.fst h
      have hsnd : e.1.1 = v := congrArg Prod.snd h
      rw [hfst, hsnd] at hlt
      exact lt_irrefl _ hlt
  have hsub : (A₁ ∪ A₂) ∪ A₃ ⊆ S ×ˢ S := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp12 | hp3
    · rcases Finset.mem_union.mp hp12 with hp1 | hp2
      · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hp1
        have hm := (Finset.mem_filter.mp he).2
        exact Finset.mem_product.mpr ⟨hm.1, hm.2⟩
      · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hp2
        have hm := (Finset.mem_filter.mp he).2
        exact Finset.mem_product.mpr ⟨hm.2, hm.1⟩
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hp3
      exact Finset.mem_product.mpr ⟨hv, hv⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hd12_3, Finset.card_union_of_disjoint hd12,
    hA1, hA2, hA3, Finset.card_product] at hle
  omega

private lemma sum_edgeProb_edgesIn_le {r : ℕ} (S : Finset (Fin r × Fin (paramN r)))
    (i j : Fin r)
    (hmax : ∀ i' j' : Fin r, i' < j' →
      ((S.filter (fun v => v.1 = i')).card : ℝ) * ((S.filter (fun v => v.1 = j')).card : ℝ) *
        (paramD r (j'.val - i'.val) : ℝ) ≤
      ((S.filter (fun v => v.1 = i)).card : ℝ) * ((S.filter (fun v => v.1 = j)).card : ℝ) *
        (paramD r (j.val - i.val) : ℝ)) :
    ∑ e ∈ edgesIn S, edgeProb r e ≤
      (r : ℝ) ^ 2 *
        (((S.filter (fun v => v.1 = i)).card : ℝ) * ((S.filter (fun v => v.1 = j)).card : ℝ) *
          (paramD r (j.val - i.val) : ℝ) / (paramN r : ℝ)) := by
  let n := paramN r
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (paramN_pos r)
  let P : Finset (Fin r × Fin r) :=
    (Finset.univ : Finset (Fin r × Fin r)).filter (fun q => q.1 < q.2)
  have hmaps : ∀ e ∈ edgesIn S, (e.1.1.1, e.1.2.1) ∈ P := fun e _ =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfiber : ∀ q ∈ P,
      ∑ e ∈ (edgesIn S).filter (fun e => (e.1.1.1, e.1.2.1) = q), edgeProb r e ≤
        ((S.filter (fun v => v.1 = i)).card : ℝ) * ((S.filter (fun v => v.1 = j)).card : ℝ) *
          (paramD r (j.val - i.val) : ℝ) / (n : ℝ) := by
    intro q hq
    have hq_lt : q.1 < q.2 := (Finset.mem_filter.mp hq).2
    have hconst : ∀ e ∈ (edgesIn S).filter (fun e => (e.1.1.1, e.1.2.1) = q),
        edgeProb r e = (paramD r (q.2.val - q.1.val) : ℝ) / (n : ℝ) := by
      intro e he
      have heq := (Finset.mem_filter.mp he).2
      have h1 : e.1.1.1 = q.1 := congrArg Prod.fst heq
      have h2 : e.1.2.1 = q.2 := congrArg Prod.snd heq
      simp only [edgeProb, h1, h2, n]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    have hcard_le :
        ((edgesIn S).filter (fun e => (e.1.1.1, e.1.2.1) = q)).card ≤
          (S.filter (fun v => v.1 = q.1)).card * (S.filter (fun v => v.1 = q.2)).card := by
      rw [← Finset.card_product]
      refine Finset.card_le_card_of_injOn (fun e => (e.1.1, e.1.2)) ?_ ?_
      · intro e he
        have he1 := (Finset.mem_filter.mp he).1
        have he2 := (Finset.mem_filter.mp he).2
        have hmemS := (Finset.mem_filter.mp he1).2
        exact Finset.mem_coe.mpr (Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨hmemS.1, congrArg Prod.fst he2⟩,
           Finset.mem_filter.mpr ⟨hmemS.2, congrArg Prod.snd he2⟩⟩)
      · intro _ _ _ _ heq
        exact Subtype.ext (Prod.ext (congrArg Prod.fst heq) (congrArg Prod.snd heq))
    have hcard_r : (((edgesIn S).filter (fun e => (e.1.1.1, e.1.2.1) = q)).card : ℝ) ≤
        ((S.filter (fun v => v.1 = q.1)).card : ℝ) * ((S.filter (fun v => v.1 = q.2)).card : ℝ) := by
      exact_mod_cast hcard_le
    calc (((edgesIn S).filter (fun e => (e.1.1.1, e.1.2.1) = q)).card : ℝ) *
            ((paramD r (q.2.val - q.1.val) : ℝ) / (n : ℝ))
        ≤ (((S.filter (fun v => v.1 = q.1)).card : ℝ) *
            ((S.filter (fun v => v.1 = q.2)).card : ℝ)) *
            ((paramD r (q.2.val - q.1.val) : ℝ) / (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard_r (by positivity)
      _ = ((S.filter (fun v => v.1 = q.1)).card : ℝ) *
            ((S.filter (fun v => v.1 = q.2)).card : ℝ) *
            (paramD r (q.2.val - q.1.val) : ℝ) / (n : ℝ) := by ring
      _ ≤ ((S.filter (fun v => v.1 = i)).card : ℝ) *
            ((S.filter (fun v => v.1 = j)).card : ℝ) *
            (paramD r (j.val - i.val) : ℝ) / (n : ℝ) :=
          div_le_div_of_nonneg_right (hmax q.1 q.2 hq_lt) hn_pos.le
  have hP_card : (P.card : ℝ) ≤ (r : ℝ) ^ 2 := by
    have h1 : P.card ≤ Fintype.card (Fin r × Fin r) :=
      le_trans (Finset.card_filter_le _ _) (by simp)
    simp only [Fintype.card_prod, Fintype.card_fin] at h1
    have h2 : P.card ≤ r ^ 2 := by simpa [sq] using h1
    exact_mod_cast h2
  calc ∑ q ∈ P, ∑ e ∈ (edgesIn S).filter (fun e => (e.1.1.1, e.1.2.1) = q), edgeProb r e
      ≤ ∑ _q ∈ P,
          ((S.filter (fun v => v.1 = i)).card : ℝ) * ((S.filter (fun v => v.1 = j)).card : ℝ) *
            (paramD r (j.val - i.val) : ℝ) / (n : ℝ) := Finset.sum_le_sum hfiber
    _ = (P.card : ℝ) *
          (((S.filter (fun v => v.1 = i)).card : ℝ) * ((S.filter (fun v => v.1 = j)).card : ℝ) *
            (paramD r (j.val - i.val) : ℝ) / (n : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (r : ℝ) ^ 2 *
          (((S.filter (fun v => v.1 = i)).card : ℝ) * ((S.filter (fun v => v.1 = j)).card : ℝ) *
            (paramD r (j.val - i.val) : ℝ) / (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hP_card (by positivity)

private noncomputable def weakSetsAt (r : ℕ) (s : Fin r) (m : ℕ) :
    Finset (Finset (Fin r × Fin (paramN r))) :=
  ((Finset.univ : Finset (Fin r × Fin (paramN r))).powersetCard m).filter (fun S =>
    IsWeak r S ∧
    ∃ (i j : Fin r), i < j ∧ j.val - i.val = s.val ∧
      ∀ i' j' : Fin r, i' < j' →
        ((S.filter (fun v => v.1 = i')).card : ℝ) * ((S.filter (fun v => v.1 = j')).card : ℝ) *
          (paramD r (j'.val - i'.val) : ℝ) ≤
        ((S.filter (fun v => v.1 = i)).card : ℝ) * ((S.filter (fun v => v.1 = j)).card : ℝ) *
          (paramD r (j.val - i.val) : ℝ))

private lemma prob_weakSetsAt_small_le {r : ℕ} (hr : 2 ≤ r) (s : Fin r) {m : ℕ}
    (hm5 : 5 ≤ m) (hmlt : m < 24 * r) :
    ∑ S ∈ weakSetsAt r s m,
      ∑ ω ∈ Finset.univ.filter (fun ω : CrossEdge r (paramN r) → Bool =>
        2 * m ≤ ((edgesIn S).filter (fun e => ω e = true)).card), prodWeight (edgeProb r) ω ≤
      6 * (r : ℝ) * (27 * (r : ℝ) ^ 5 * (paramD r r : ℝ) ^ 2) / (paramN r : ℝ) := by
  let n := paramN r
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (paramN_pos r)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp := edgeProb_mem_unit hr
  have hterm : ∀ S ∈ weakSetsAt r s m,
      ∑ ω ∈ Finset.univ.filter (fun ω : CrossEdge r n → Bool =>
        2 * m ≤ ((edgesIn S).filter (fun e => ω e = true)).card), prodWeight (edgeProb r) ω ≤
        (3 * ((r : ℝ) ^ 2 * (m : ℝ) ^ 2 * (paramD r s.val : ℝ) / (n : ℝ)) /
          ((2 * m : ℕ) : ℝ)) ^ (2 * m) := by
    intro S hS
    obtain ⟨hSpow, _, i, j, _, hji, hmax⟩ := Finset.mem_filter.mp hS
    have hScard : S.card = m := (Finset.mem_powersetCard.mp hSpow).2
    refine le_trans (prob_card_ge_le (edgeProb r) hp (edgesIn S) (by omega : 1 ≤ 2 * m)) ?_
    refine pow_le_pow_left₀ (div_nonneg (mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun e _ => (hp e).1)) (Nat.cast_nonneg _)) ?_ (2 * m)
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (by positivity)
    refine le_trans (sum_edgeProb_edgesIn_le S i j hmax) ?_
    rw [hji]
    have hSi : ((S.filter (fun v => v.1 = i)).card : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast le_trans (Finset.card_filter_le _ _) hScard.le
    have hSj : ((S.filter (fun v => v.1 = j)).card : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast le_trans (Finset.card_filter_le _ _) hScard.le
    have hSij : ((S.filter (fun v => v.1 = i)).card : ℝ) *
        ((S.filter (fun v => v.1 = j)).card : ℝ) ≤ (m : ℝ) ^ 2 := by
      rw [sq]; exact mul_le_mul hSi hSj (Nat.cast_nonneg _) hm_pos.le
    have hmul : ((S.filter (fun v => v.1 = i)).card : ℝ) *
        ((S.filter (fun v => v.1 = j)).card : ℝ) * (paramD r s.val : ℝ) / (n : ℝ) ≤
        (m : ℝ) ^ 2 * (paramD r s.val : ℝ) / (n : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hSij (Nat.cast_nonneg _)) hn_pos.le
    calc (r : ℝ) ^ 2 *
            (((S.filter (fun v => v.1 = i)).card : ℝ) *
              ((S.filter (fun v => v.1 = j)).card : ℝ) *
              (paramD r s.val : ℝ) / (n : ℝ))
        ≤ (r : ℝ) ^ 2 * ((m : ℝ) ^ 2 * (paramD r s.val : ℝ) / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hmul (by positivity)
      _ = (r : ℝ) ^ 2 * (m : ℝ) ^ 2 * (paramD r s.val : ℝ) / (n : ℝ) := by ring
  have hcard_le : ((weakSetsAt r s m).card : ℝ) ≤ (3 * ((r * n : ℕ) : ℝ) / (m : ℝ)) ^ m := by
    have h1 : (weakSetsAt r s m).card ≤ (r * n).choose m := by
      calc (weakSetsAt r s m).card
          ≤ ((Finset.univ : Finset (Fin r × Fin n)).powersetCard m).card :=
            Finset.card_filter_le _ _
        _ = (r * n).choose m := by simp [Finset.card_powersetCard]
    exact le_trans (by exact_mod_cast h1) (choose_le_three_mul_div_pow (r * n) (by omega))
  have hprod_eq :
      (3 * ((r * n : ℕ) : ℝ) / (m : ℝ)) ^ m *
        (3 * ((r : ℝ) ^ 2 * (m : ℝ) ^ 2 * (paramD r s.val : ℝ) / (n : ℝ)) /
          ((2 * m : ℕ) : ℝ)) ^ (2 * m) =
      (27 * (r : ℝ) ^ 5 * (paramD r s.val : ℝ) ^ 2 * (m : ℝ) / (4 * (n : ℝ))) ^ m := by
    rw [pow_mul, ← mul_pow]; congr 1; push_cast; field_simp; ring
  have hbase_le :
      27 * (r : ℝ) ^ 5 * (paramD r s.val : ℝ) ^ 2 * (m : ℝ) / (4 * (n : ℝ)) ≤
        6 * (r : ℝ) * (27 * (r : ℝ) ^ 5 * (paramD r r : ℝ) ^ 2) / (n : ℝ) := by
    have hDs : (paramD r s.val : ℝ) ≤ (paramD r r : ℝ) := by
      exact_mod_cast paramD_mono hr s.isLt.le
    have hDs2 : (paramD r s.val : ℝ) ^ 2 ≤ (paramD r r : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hDs 2
    have hm_r : (m : ℝ) ≤ 24 * (r : ℝ) := by exact_mod_cast hmlt.le
    have h1 : 27 * (r : ℝ) ^ 5 * (paramD r s.val : ℝ) ^ 2 * (m : ℝ) ≤
        27 * (r : ℝ) ^ 5 * (paramD r r : ℝ) ^ 2 * (24 * (r : ℝ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hDs2 (by positivity)) hm_r (by positivity) (by positivity)
    rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (n : ℝ)) hn_pos]
    nlinarith
  have hle1 : 6 * (r : ℝ) * (27 * (r : ℝ) ^ 5 * (paramD r r : ℝ) ^ 2) / (n : ℝ) ≤ 1 := by
    rw [div_le_one hn_pos]
    have h2000 : (2000 : ℝ) * (r : ℝ) ^ 3 * (27 * (r : ℝ) ^ 5 * (paramD r r : ℝ) ^ 2) ≤ (n : ℝ) := by
      exact_mod_cast two_thousand_Lmax_le_paramN hr
    have hr3 : (6 : ℝ) * (r : ℝ) ≤ 2000 * (r : ℝ) ^ 3 := by
      have : (1 : ℝ) ≤ (r : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ r))
      nlinarith
    have hL : (0 : ℝ) ≤ 27 * (r : ℝ) ^ 5 * (paramD r r : ℝ) ^ 2 := by positivity
    nlinarith
  calc ∑ S ∈ weakSetsAt r s m,
          ∑ ω ∈ Finset.univ.filter (fun ω : CrossEdge r n → Bool =>
            2 * m ≤ ((edgesIn S).filter (fun e => ω e = true)).card), prodWeight (edgeProb r) ω
      ≤ ∑ _S ∈ weakSetsAt r s m,
          (3 * ((r : ℝ) ^ 2 * (m : ℝ) ^ 2 * (paramD r s.val : ℝ) / (n : ℝ)) /
            ((2 * m : ℕ) : ℝ)) ^ (2 * m) := Finset.sum_le_sum hterm
    _ = ((weakSetsAt r s m).card : ℝ) *
          (3 * ((r : ℝ) ^ 2 * (m : ℝ) ^ 2 * (paramD r s.val : ℝ) / (n : ℝ)) /
            ((2 * m : ℕ) : ℝ)) ^ (2 * m) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (3 * ((r * n : ℕ) : ℝ) / (m : ℝ)) ^ m *
          (3 * ((r : ℝ) ^ 2 * (m : ℝ) ^ 2 * (paramD r s.val : ℝ) / (n : ℝ)) /
            ((2 * m : ℕ) : ℝ)) ^ (2 * m) :=
          mul_le_mul_of_nonneg_right hcard_le (by positivity)
    _ = (27 * (r : ℝ) ^ 5 * (paramD r s.val : ℝ) ^ 2 * (m : ℝ) / (4 * (n : ℝ))) ^ m := hprod_eq
    _ ≤ (6 * (r : ℝ) * (27 * (r : ℝ) ^ 5 * (paramD r r : ℝ) ^ 2) / (n : ℝ)) ^ m :=
          pow_le_pow_left₀ (by positivity) hbase_le m
    _ ≤ (6 * (r : ℝ) * (27 * (r : ℝ) ^ 5 * (paramD r r : ℝ) ^ 2) / (n : ℝ)) ^ 1 :=
          pow_le_pow_of_le_one (by positivity) hle1 (by omega : 1 ≤ m)
    _ = 6 * (r : ℝ) * (27 * (r : ℝ) ^ 5 * (paramD r r : ℝ) ^ 2) / (n : ℝ) := pow_one _

private lemma prob_weakSetsAt_large_le {r : ℕ} (hr : 2 ≤ r) (s : Fin r) {m : ℕ}
    (hm5 : 5 ≤ m) :
    ∑ S ∈ weakSetsAt r s m,
      ∑ ω ∈ Finset.univ.filter (fun ω : CrossEdge r (paramN r) → Bool =>
        2 * m ≤ ((edgesIn S).filter (fun e => ω e = true)).card), prodWeight (edgeProb r) ω ≤
      (1 / 4 : ℝ) ^ m := by
  let n := paramN r
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (paramN_pos r)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hC_pos : (0 : ℝ) < (paramC r : ℝ) := Nat.cast_pos.mpr (paramC_pos hr)
  have hDs_pos : (0 : ℝ) < (paramD r s.val : ℝ) := Nat.cast_pos.mpr (paramD_pos hr s.val)
  have hp := edgeProb_mem_unit hr
  have hcard_le : ((weakSetsAt r s m).card : ℝ) ≤ (3 * ((r * n : ℕ) : ℝ) / (m : ℝ)) ^ m := by
    have h1 : (weakSetsAt r s m).card ≤ (r * n).choose m := by
      calc (weakSetsAt r s m).card
          ≤ ((Finset.univ : Finset (Fin r × Fin n)).powersetCard m).card :=
            Finset.card_filter_le _ _
        _ = (r * n).choose m := by simp [Finset.card_powersetCard]
    exact le_trans (by exact_mod_cast h1) (choose_le_three_mul_div_pow (r * n) (by omega))
  by_cases hLm : 27 * (r : ℝ) ^ 5 * (paramD r s.val : ℝ) ^ 2 * (m : ℝ) ≤ (n : ℝ)
  · have hterm : ∀ S ∈ weakSetsAt r s m,
        ∑ ω ∈ Finset.univ.filter (fun ω : CrossEdge r n → Bool =>
          2 * m ≤ ((edgesIn S).filter (fun e => ω e = true)).card), prodWeight (edgeProb r) ω ≤
          (3 * ((r : ℝ) ^ 2 * (m : ℝ) ^ 2 * (paramD r s.val : ℝ) / (n : ℝ)) /
            ((2 * m : ℕ) : ℝ)) ^ (2 * m) := by
      intro S hS
      obtain ⟨hSpow, _, i, j, _, hji, hmax⟩ := Finset.mem_filter.mp hS
      have hScard : S.card = m := (Finset.mem_powersetCard.mp hSpow).2
      refine le_trans (prob_card_ge_le (edgeProb r) hp (edgesIn S) (by omega : 1 ≤ 2 * m)) ?_
      refine pow_le_pow_left₀ (div_nonneg (mul_nonneg (by norm_num)
        (Finset.sum_nonneg fun e _ => (hp e).1)) (Nat.cast_nonneg _)) ?_ (2 * m)
      refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (by positivity)
      refine le_trans (sum_edgeProb_edgesIn_le S i j hmax) ?_
      rw [hji]
      have hSi : ((S.filter (fun v => v.1 = i)).card : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast le_trans (Finset.card_filter_le _ _) hScard.le
      have hSj : ((S.filter (fun v => v.1 = j)).card : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast le_trans (Finset.card_filter_le _ _) hScard.le
      have hSij : ((S.filter (fun v => v.1 = i)).card : ℝ) *
          ((S.filter (fun v => v.1 = j)).card : ℝ) ≤ (m : ℝ) ^ 2 := by
        rw [sq]; exact mul_le_mul hSi hSj (Nat.cast_nonneg _) hm_pos.le
      have hmul : ((S.filter (fun v => v.1 = i)).card : ℝ) *
          ((S.filter (fun v => v.1 = j)).card : ℝ) * (paramD r s.val : ℝ) / (n : ℝ) ≤
          (m : ℝ) ^ 2 * (paramD r s.val : ℝ) / (n : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hSij (Nat.cast_nonneg _)) hn_pos.le
      calc (r : ℝ) ^ 2 *
              (((S.filter (fun v => v.1 = i)).card : ℝ) *
                ((S.filter (fun v => v.1 = j)).card : ℝ) *
                (paramD r s.val : ℝ) / (n : ℝ))
          ≤ (r : ℝ) ^ 2 * ((m : ℝ) ^ 2 * (paramD r s.val : ℝ) / (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hmul (by positivity)
        _ = (r : ℝ) ^ 2 * (m : ℝ) ^ 2 * (paramD r s.val : ℝ) / (n : ℝ) := by ring
    have hprod_eq :
        (3 * ((r * n : ℕ) : ℝ) / (m : ℝ)) ^ m *
          (3 * ((r : ℝ) ^ 2 * (m : ℝ) ^ 2 * (paramD r s.val : ℝ) / (n : ℝ)) /
            ((2 * m : ℕ) : ℝ)) ^ (2 * m) =
        (27 * (r : ℝ) ^ 5 * (paramD r s.val : ℝ) ^ 2 * (m : ℝ) / (4 * (n : ℝ))) ^ m := by
      rw [pow_mul, ← mul_pow]; congr 1; push_cast; field_simp; ring
    have hbase : 27 * (r : ℝ) ^ 5 * (paramD r s.val : ℝ) ^ 2 * (m : ℝ) / (4 * (n : ℝ)) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (n : ℝ)) (by norm_num : (0 : ℝ) < 4)]
      linarith
    calc ∑ S ∈ weakSetsAt r s m,
            ∑ ω ∈ Finset.univ.filter (fun ω : CrossEdge r n → Bool =>
              2 * m ≤ ((edgesIn S).filter (fun e => ω e = true)).card), prodWeight (edgeProb r) ω
        ≤ ∑ _S ∈ weakSetsAt r s m,
            (3 * ((r : ℝ) ^ 2 * (m : ℝ) ^ 2 * (paramD r s.val : ℝ) / (n : ℝ)) /
              ((2 * m : ℕ) : ℝ)) ^ (2 * m) := Finset.sum_le_sum hterm
      _ = ((weakSetsAt r s m).card : ℝ) *
            (3 * ((r : ℝ) ^ 2 * (m : ℝ) ^ 2 * (paramD r s.val : ℝ) / (n : ℝ)) /
              ((2 * m : ℕ) : ℝ)) ^ (2 * m) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (3 * ((r * n : ℕ) : ℝ) / (m : ℝ)) ^ m *
            (3 * ((r : ℝ) ^ 2 * (m : ℝ) ^ 2 * (paramD r s.val : ℝ) / (n : ℝ)) /
              ((2 * m : ℕ) : ℝ)) ^ (2 * m) :=
            mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = (27 * (r : ℝ) ^ 5 * (paramD r s.val : ℝ) ^ 2 * (m : ℝ) / (4 * (n : ℝ))) ^ m := hprod_eq
      _ ≤ (1 / 4 : ℝ) ^ m := pow_le_pow_left₀ (by positivity) hbase m
  · push Not at hLm
    have hterm : ∀ S ∈ weakSetsAt r s m,
        ∑ ω ∈ Finset.univ.filter (fun ω : CrossEdge r n → Bool =>
          2 * m ≤ ((edgesIn S).filter (fun e => ω e = true)).card), prodWeight (edgeProb r) ω ≤
          (3 * ((r : ℝ) ^ 2 * (m : ℝ) / ((paramC r : ℝ) * (paramD r s.val : ℝ) ^ 2)) /
            ((2 * m : ℕ) : ℝ)) ^ (2 * m) := by
      intro S hS
      obtain ⟨hSpow, hweak, i, j, hij, hji, hmax⟩ := Finset.mem_filter.mp hS
      have hScard : S.card = m := (Finset.mem_powersetCard.mp hSpow).2
      refine le_trans (prob_card_ge_le (edgeProb r) hp (edgesIn S) (by omega : 1 ≤ 2 * m)) ?_
      refine pow_le_pow_left₀ (div_nonneg (mul_nonneg (by norm_num)
        (Finset.sum_nonneg fun e _ => (hp e).1)) (Nat.cast_nonneg _)) ?_ (2 * m)
      refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (by positivity)
      refine le_trans (sum_edgeProb_edgesIn_le S i j hmax) ?_
      have hwk := hweak i j hij
      rw [hji] at hwk ⊢
      let a := (S.filter (fun v => v.1 = i)).card
      let b := (S.filter (fun v => v.1 = j)).card
      have hab_eq : a * b = min a b * max a b := by
        rcases le_total a b with h | h
        · rw [min_eq_left h, max_eq_right h]
        · rw [min_eq_right h, max_eq_left h, mul_comm]
      have hmax_le : max a b ≤ m := max_le
        (le_trans (Finset.card_filter_le _ _) hScard.le)
        (le_trans (Finset.card_filter_le _ _) hScard.le)
      have hwk_r : (paramC r : ℝ) * (paramD r s.val : ℝ) ^ 3 * (min a b : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast hwk
      have hab_r : (a : ℝ) * (b : ℝ) * (paramD r s.val : ℝ) / (n : ℝ) ≤
          (m : ℝ) / ((paramC r : ℝ) * (paramD r s.val : ℝ) ^ 2) := by
        have h1 : (a : ℝ) * (b : ℝ) = (min a b : ℝ) * (max a b : ℝ) := by exact_mod_cast hab_eq
        rw [h1, div_le_div_iff₀ hn_pos
          (by positivity : (0 : ℝ) < (paramC r : ℝ) * (paramD r s.val : ℝ) ^ 2)]
        have h2 : (max a b : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmax_le
        have h3 : (min a b : ℝ) * (max a b : ℝ) * (paramD r s.val : ℝ) *
            ((paramC r : ℝ) * (paramD r s.val : ℝ) ^ 2) =
            ((paramC r : ℝ) * (paramD r s.val : ℝ) ^ 3 * (min a b : ℝ)) * (max a b : ℝ) := by ring
        rw [h3]
        exact (mul_le_mul hwk_r h2 (by positivity) hn_pos.le).trans_eq (mul_comm _ _)
      calc (r : ℝ) ^ 2 * ((a : ℝ) * (b : ℝ) * (paramD r s.val : ℝ) / (n : ℝ))
          ≤ (r : ℝ) ^ 2 * ((m : ℝ) / ((paramC r : ℝ) * (paramD r s.val : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left hab_r (by positivity)
        _ = (r : ℝ) ^ 2 * (m : ℝ) / ((paramC r : ℝ) * (paramD r s.val : ℝ) ^ 2) := by ring
    have hbin_le : 3 * ((r * n : ℕ) : ℝ) / (m : ℝ) ≤
        81 * (r : ℝ) ^ 6 * (paramD r s.val : ℝ) ^ 2 := by
      push_cast
      rw [div_le_iff₀ hm_pos]
      nlinarith
    have hcard_le2 : ((weakSetsAt r s m).card : ℝ) ≤
        (81 * (r : ℝ) ^ 6 * (paramD r s.val : ℝ) ^ 2) ^ m :=
      le_trans hcard_le (pow_le_pow_left₀ (by positivity) hbin_le m)
    have hprod_eq :
        (81 * (r : ℝ) ^ 6 * (paramD r s.val : ℝ) ^ 2) ^ m *
          (3 * ((r : ℝ) ^ 2 * (m : ℝ) / ((paramC r : ℝ) * (paramD r s.val : ℝ) ^ 2)) /
            ((2 * m : ℕ) : ℝ)) ^ (2 * m) =
        (729 * (r : ℝ) ^ 10 / (4 * (paramC r : ℝ) ^ 2 * (paramD r s.val : ℝ) ^ 2)) ^ m := by
      rw [pow_mul, ← mul_pow]; congr 1; push_cast; field_simp; ring
    have hbase : 729 * (r : ℝ) ^ 10 / (4 * (paramC r : ℝ) ^ 2 * (paramD r s.val : ℝ) ^ 2) ≤ 1 / 4 := by
      rw [div_le_div_iff₀
        (by positivity : (0 : ℝ) < 4 * (paramC r : ℝ) ^ 2 * (paramD r s.val : ℝ) ^ 2)
        (by norm_num : (0 : ℝ) < 4)]
      have hCeq : (paramC r : ℝ) = 30 * (r : ℝ) ^ 6 := by simp [paramC]
      rw [hCeq]
      have hr2 : (1 : ℝ) ≤ (r : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ r))
      have hD2 : (1 : ℝ) ≤ (paramD r s.val : ℝ) ^ 2 :=
        one_le_pow₀ (by exact_mod_cast paramD_pos hr s.val)
      have hpow10 : (0 : ℝ) ≤ (r : ℝ) ^ 10 := by positivity
      have hmul : (1 : ℝ) ≤ (r : ℝ) ^ 2 * (paramD r s.val : ℝ) ^ 2 := by nlinarith
      have hgoal : 729 * (r : ℝ) ^ 10 * 4 ≤
          3600 * (r : ℝ) ^ 10 * ((r : ℝ) ^ 2 * (paramD r s.val : ℝ) ^ 2) := by nlinarith
      linarith
    calc ∑ S ∈ weakSetsAt r s m,
            ∑ ω ∈ Finset.univ.filter (fun ω : CrossEdge r n → Bool =>
              2 * m ≤ ((edgesIn S).filter (fun e => ω e = true)).card), prodWeight (edgeProb r) ω
        ≤ ∑ _S ∈ weakSetsAt r s m,
            (3 * ((r : ℝ) ^ 2 * (m : ℝ) / ((paramC r : ℝ) * (paramD r s.val : ℝ) ^ 2)) /
              ((2 * m : ℕ) : ℝ)) ^ (2 * m) := Finset.sum_le_sum hterm
      _ = ((weakSetsAt r s m).card : ℝ) *
            (3 * ((r : ℝ) ^ 2 * (m : ℝ) / ((paramC r : ℝ) * (paramD r s.val : ℝ) ^ 2)) /
              ((2 * m : ℕ) : ℝ)) ^ (2 * m) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (81 * (r : ℝ) ^ 6 * (paramD r s.val : ℝ) ^ 2) ^ m *
            (3 * ((r : ℝ) ^ 2 * (m : ℝ) / ((paramC r : ℝ) * (paramD r s.val : ℝ) ^ 2)) /
              ((2 * m : ℕ) : ℝ)) ^ (2 * m) :=
            mul_le_mul_of_nonneg_right hcard_le2 (by positivity)
      _ = (729 * (r : ℝ) ^ 10 / (4 * (paramC r : ℝ) ^ 2 * (paramD r s.val : ℝ) ^ 2)) ^ m :=
            hprod_eq
      _ ≤ (1 / 4 : ℝ) ^ m := pow_le_pow_left₀ (by positivity) hbase m

private lemma prob_badEvent4_lt {r : ℕ} (hr : 2 ≤ r) :
    ∑ ω ∈ badEvent4 r, prodWeight (edgeProb r) ω < 1 / 4 := by
  let n := paramN r
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (paramN_pos r)
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp := edgeProb_mem_unit hr
  let ev (s : Fin r) (m : ℕ) : Finset (CrossEdge r n → Bool) :=
    (weakSetsAt r s m).biUnion fun S =>
      Finset.univ.filter (fun ω : CrossEdge r n → Bool =>
        2 * m ≤ ((edgesIn S).filter (fun e => ω e = true)).card)
  have hsub : badEvent4 r ⊆
      (Finset.univ : Finset (Fin r)).biUnion fun s =>
        (Finset.Icc 5 (r * n)).biUnion (fun m => ev s m) := by
    intro ω hω
    obtain ⟨S, hSne, hSweak, hSedges⟩ := (Finset.mem_filter.mp hω).2
    have hcard_le_edges : ((edgesIn S).filter (fun e => ω e = true)).card ≤ (edgesIn S).card :=
      Finset.card_filter_le _ _
    have hbound := edgesIn_card_bound S
    have hSpos : 1 ≤ S.card := Finset.card_pos.mpr hSne
    have h5 : 5 ≤ S.card := by nlinarith
    have hle_rn : S.card ≤ r * n := by
      calc S.card ≤ Fintype.card (Fin r × Fin n) := Finset.card_le_univ S
        _ = r * n := by simp
    let P : Finset (Fin r × Fin r) :=
      (Finset.univ : Finset (Fin r × Fin r)).filter (fun q => q.1 < q.2)
    have hPne : P.Nonempty :=
      ⟨(⟨0, by omega⟩, ⟨1, by omega⟩),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.mk_lt_mk.mpr (by omega)⟩⟩
    let score : Fin r × Fin r → ℝ := fun q =>
      ((S.filter (fun v => v.1 = q.1)).card : ℝ) * ((S.filter (fun v => v.1 = q.2)).card : ℝ) *
        (paramD r (q.2.val - q.1.val) : ℝ)
    obtain ⟨q₀, hq₀P, hq₀max⟩ := Finset.exists_max_image P score hPne
    have hq₀lt : q₀.1 < q₀.2 := (Finset.mem_filter.mp hq₀P).2
    let s : Fin r := ⟨q₀.2.val - q₀.1.val, by have := q₀.2.isLt; omega⟩
    have hSmem : S ∈ weakSetsAt r s S.card := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩,
        hSweak, q₀.1, q₀.2, hq₀lt, rfl, fun i' j' hij' => ?_⟩
      exact hq₀max (i', j') (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij'⟩)
    refine Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ _, ?_⟩
    refine Finset.mem_biUnion.mpr ⟨S.card, Finset.mem_Icc.mpr ⟨h5, hle_rn⟩, ?_⟩
    refine Finset.mem_biUnion.mpr ⟨S, hSmem, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSedges⟩⟩
  have hs_bound : ∀ s : Fin r,
      ∑ m ∈ Finset.Icc 5 (r * n), ∑ ω ∈ ev s m, prodWeight (edgeProb r) ω < 1 / (6 * (r : ℝ)) := by
    intro s
    have hsplit : Finset.Icc 5 (r * n) ⊆ Finset.Ico 5 (24 * r) ∪ Finset.Icc (24 * r) (r * n) := by
      intro m hm
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico] at hm ⊢
      omega
    have hsum_split :
        ∑ m ∈ Finset.Icc 5 (r * n), ∑ ω ∈ ev s m, prodWeight (edgeProb r) ω ≤
          ∑ m ∈ Finset.Ico 5 (24 * r), ∑ ω ∈ ev s m, prodWeight (edgeProb r) ω +
          ∑ m ∈ Finset.Icc (24 * r) (r * n), ∑ ω ∈ ev s m, prodWeight (edgeProb r) ω := by
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsplit fun m _ _ =>
        Finset.sum_nonneg fun ω _ => prodWeight_nonneg (edgeProb r) hp ω) ?_
      exact sum_union_le_of_nonneg _ _ _ fun m _ =>
        Finset.sum_nonneg fun ω _ => prodWeight_nonneg (edgeProb r) hp ω
    have hpart1 :
        ∑ m ∈ Finset.Ico 5 (24 * r), ∑ ω ∈ ev s m, prodWeight (edgeProb r) ω <
          1 / (12 * (r : ℝ)) := by
      have hcard_Ico : ((Finset.Ico 5 (24 * r)).card : ℝ) ≤ 24 * (r : ℝ) := by
        have h1 : (Finset.Ico 5 (24 * r)).card ≤ 24 * r := by rw [Nat.card_Ico]; omega
        exact_mod_cast h1
      have h1 : ∑ m ∈ Finset.Ico 5 (24 * r), ∑ ω ∈ ev s m, prodWeight (edgeProb r) ω ≤
          144 * (r : ℝ) ^ 2 * (27 * (r : ℝ) ^ 5 * (paramD r r : ℝ) ^ 2) / (n : ℝ) := by
        calc ∑ m ∈ Finset.Ico 5 (24 * r), ∑ ω ∈ ev s m, prodWeight (edgeProb r) ω
            ≤ ∑ _m ∈ Finset.Ico 5 (24 * r),
                6 * (r : ℝ) * (27 * (r : ℝ) ^ 5 * (paramD r r : ℝ) ^ 2) / (n : ℝ) := by
                refine Finset.sum_le_sum fun m hm => ?_
                have hm' := Finset.mem_Ico.mp hm
                exact le_trans (sum_biUnion_le_of_nonneg _ _ _ (prodWeight_nonneg (edgeProb r) hp))
                  (prob_weakSetsAt_small_le hr s hm'.1 hm'.2)
          _ = ((Finset.Ico 5 (24 * r)).card : ℝ) *
                (6 * (r : ℝ) * (27 * (r : ℝ) ^ 5 * (paramD r r : ℝ) ^ 2) / (n : ℝ)) := by
                rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (24 * (r : ℝ)) *
                (6 * (r : ℝ) * (27 * (r : ℝ) ^ 5 * (paramD r r : ℝ) ^ 2) / (n : ℝ)) :=
                mul_le_mul_of_nonneg_right hcard_Ico (by positivity)
          _ = 144 * (r : ℝ) ^ 2 * (27 * (r : ℝ) ^ 5 * (paramD r r : ℝ) ^ 2) / (n : ℝ) := by ring
      have h2 : 144 * (r : ℝ) ^ 2 * (27 * (r : ℝ) ^ 5 * (paramD r r : ℝ) ^ 2) / (n : ℝ) <
          1 / (12 * (r : ℝ)) := by
        rw [div_lt_div_iff₀ hn_pos (by positivity : (0 : ℝ) < 12 * (r : ℝ))]
        have h2000 : (2000 : ℝ) * (r : ℝ) ^ 3 * (27 * (r : ℝ) ^ 5 * (paramD r r : ℝ) ^ 2) ≤
            (n : ℝ) := by exact_mod_cast two_thousand_Lmax_le_paramN hr
        have hLpos : (0 : ℝ) < 27 * (r : ℝ) ^ 5 * (paramD r r : ℝ) ^ 2 := by
          have : (0 : ℝ) < (paramD r r : ℝ) := Nat.cast_pos.mpr (paramD_pos hr r)
          positivity
        nlinarith
      linarith
    have hpart2 :
        ∑ m ∈ Finset.Icc (24 * r) (r * n), ∑ ω ∈ ev s m, prodWeight (edgeProb r) ω <
          1 / (12 * (r : ℝ)) := by
      calc ∑ m ∈ Finset.Icc (24 * r) (r * n), ∑ ω ∈ ev s m, prodWeight (edgeProb r) ω
          ≤ ∑ m ∈ Finset.Icc (24 * r) (r * n), (1 / 4 : ℝ) ^ m := by
              refine Finset.sum_le_sum fun m hm => ?_
              have hm' := Finset.mem_Icc.mp hm
              exact le_trans (sum_biUnion_le_of_nonneg _ _ _ (prodWeight_nonneg (edgeProb r) hp))
                (prob_weakSetsAt_large_le hr s (by omega))
        _ ≤ 2 * (1 / 4 : ℝ) ^ (24 * r) := sum_Icc_quarter_pow_le (24 * r) (r * n)
        _ < 1 / (12 * (r : ℝ)) := two_mul_quarter_pow_lt_inv (by omega)
    have hsum_inv : 1 / (12 * (r : ℝ)) + 1 / (12 * (r : ℝ)) = 1 / (6 * (r : ℝ)) := by
      field_simp; ring
    linarith
  have hfinal :
      ∑ ω ∈ badEvent4 r, prodWeight (edgeProb r) ω < (r : ℝ) * (1 / (6 * (r : ℝ))) := by
    have h1 : ∑ ω ∈ badEvent4 r, prodWeight (edgeProb r) ω ≤
        ∑ s : Fin r, ∑ m ∈ Finset.Icc 5 (r * n), ∑ ω ∈ ev s m, prodWeight (edgeProb r) ω := by
      calc ∑ ω ∈ badEvent4 r, prodWeight (edgeProb r) ω
          ≤ ∑ ω ∈ (Finset.univ : Finset (Fin r)).biUnion (fun s =>
              (Finset.Icc 5 (r * n)).biUnion (fun m => ev s m)), prodWeight (edgeProb r) ω :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun ω _ _ =>
              prodWeight_nonneg (edgeProb r) hp ω
        _ ≤ ∑ s : Fin r, ∑ ω ∈ (Finset.Icc 5 (r * n)).biUnion (fun m => ev s m),
              prodWeight (edgeProb r) ω :=
            sum_biUnion_le_of_nonneg _ _ _ (prodWeight_nonneg (edgeProb r) hp)
        _ ≤ ∑ s : Fin r, ∑ m ∈ Finset.Icc 5 (r * n), ∑ ω ∈ ev s m, prodWeight (edgeProb r) ω :=
            Finset.sum_le_sum fun s _ =>
              sum_biUnion_le_of_nonneg _ _ _ (prodWeight_nonneg (edgeProb r) hp)
    have h2 : ∑ s : Fin r, ∑ m ∈ Finset.Icc 5 (r * n), ∑ ω ∈ ev s m, prodWeight (edgeProb r) ω <
        ∑ _s : Fin r, (1 / (6 * (r : ℝ))) :=
      Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
        (fun s _ => hs_bound s)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    linarith
  have hsixth : (r : ℝ) * (1 / (6 * (r : ℝ))) = 1 / 6 := by field_simp
  linarith

private lemma exists_good_omega {r : ℕ} (hr : 2 ≤ r) :
    ∃ ω : CrossEdge r (paramN r) → Bool,
      ω ∉ badEvent1 r ∧ ω ∉ badEvent2 r ∧ ω ∉ badEvent3 r ∧ ω ∉ badEvent4 r :=
  exists_avoid_four_events (edgeProb r) (edgeProb_mem_unit hr)
    (badEvent1 r) (badEvent2 r) (badEvent3 r) (badEvent4 r)
    (prob_badEvent1_lt hr) (prob_badEvent2_lt hr) (prob_badEvent3_lt hr) (prob_badEvent4_lt hr)

-- == Section 5: Deterministic Properties of the Surviving Graph and Main Theorem ==

private def badVerts {r n : ℕ} (ω : CrossEdge r n → Bool) : Finset (Fin r × Fin n) :=
  (Finset.univ.filter (fun t : Tri r n =>
    ω (triE12 t) = true ∧ ω (triE13 t) = true ∧ ω (triE23 t) = true)).image (fun t => t.1.1)

private def goodVerts {r n : ℕ} (ω : CrossEdge r n → Bool) : Finset (Fin r × Fin n) :=
  Finset.univ \ badVerts ω

private abbrev GoodVert (r : ℕ) (ω : CrossEdge r (paramN r) → Bool) :=
  { v : Fin r × Fin (paramN r) // v ∈ goodVerts ω }

private def goodGraph (r : ℕ) (ω : CrossEdge r (paramN r) → Bool) :
    SimpleGraph (GoodVert r ω) :=
  (randGraph ω).induce (goodVerts ω : Set (Fin r × Fin (paramN r)))

private lemma exists_ordered_triple_of_adj {r n : ℕ} {ω : CrossEdge r n → Bool}
    {a b c : Fin r × Fin n}
    (hab : (randGraph ω).Adj a b) (hac : (randGraph ω).Adj a c) (hbc : (randGraph ω).Adj b c) :
    ∃ (u v w : Fin r × Fin n) (huv : u.1 < v.1) (hvw : v.1 < w.1),
      (u = a ∨ u = b ∨ u = c) ∧
      ω ⟨(u, v), huv⟩ = true ∧ ω ⟨(u, w), lt_trans huv hvw⟩ = true ∧ ω ⟨(v, w), hvw⟩ = true := by
  have h1 : a.1 ≠ b.1 := randGraph_ne_block_of_adj hab
  have h2 : a.1 ≠ c.1 := randGraph_ne_block_of_adj hac
  have h3 : b.1 ≠ c.1 := randGraph_ne_block_of_adj hbc
  rcases lt_or_gt_of_ne h1 with hab' | hba'
  · rcases lt_or_gt_of_ne h3 with hbc' | hcb'
    · exact ⟨a, b, c, hab', hbc', Or.inl rfl,
        (randGraph_adj_of_lt hab').mp hab,
        (randGraph_adj_of_lt (lt_trans hab' hbc')).mp hac,
        (randGraph_adj_of_lt hbc').mp hbc⟩
    · rcases lt_or_gt_of_ne h2 with hac' | hca'
      · exact ⟨a, c, b, hac', hcb', Or.inl rfl,
          (randGraph_adj_of_lt hac').mp hac,
          (randGraph_adj_of_lt (lt_trans hac' hcb')).mp hab,
          (randGraph_adj_of_lt hcb').mp hbc.symm⟩
      · exact ⟨c, a, b, hca', hab', Or.inr (Or.inr rfl),
          (randGraph_adj_of_lt hca').mp hac.symm,
          (randGraph_adj_of_lt (lt_trans hca' hab')).mp hbc.symm,
          (randGraph_adj_of_lt hab').mp hab⟩
  · rcases lt_or_gt_of_ne h2 with hac' | hca'
    · exact ⟨b, a, c, hba', hac', Or.inr (Or.inl rfl),
        (randGraph_adj_of_lt hba').mp hab.symm,
        (randGraph_adj_of_lt (lt_trans hba' hac')).mp hbc,
        (randGraph_adj_of_lt hac').mp hac⟩
    · rcases lt_or_gt_of_ne h3 with hbc' | hcb'
      · exact ⟨b, c, a, hbc', hca', Or.inr (Or.inl rfl),
          (randGraph_adj_of_lt hbc').mp hbc,
          (randGraph_adj_of_lt (lt_trans hbc' hca')).mp hab.symm,
          (randGraph_adj_of_lt hca').mp hac.symm⟩
      · exact ⟨c, b, a, hcb', hba', Or.inr (Or.inr rfl),
          (randGraph_adj_of_lt hcb').mp hbc.symm,
          (randGraph_adj_of_lt (lt_trans hcb' hba')).mp hac.symm,
          (randGraph_adj_of_lt hba').mp hab.symm⟩

private lemma goodGraph_cliqueFree_three {r : ℕ} (ω : CrossEdge r (paramN r) → Bool) :
    (goodGraph r ω).CliqueFree 3 := by
  intro s hs
  obtain ⟨a, b, c, hab, hac, hbc, _⟩ := SimpleGraph.is3Clique_iff.mp hs
  obtain ⟨u, v, w, huv, hvw, hu_mem, he12, he13, he23⟩ :=
    exists_ordered_triple_of_adj hab hac hbc
  have hu_good : u ∈ goodVerts ω := by
    rcases hu_mem with rfl | rfl | rfl
    · exact a.2
    · exact b.2
    · exact c.2
  have hu_bad : u ∈ badVerts ω := by
    refine Finset.mem_image.mpr ⟨⟨(u, v, w), ⟨huv, hvw⟩⟩, ?_, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he12, he13, he23⟩
  exact (Finset.mem_sdiff.mp hu_good).2 hu_bad

private lemma goodGraph_block_card_ge {r : ℕ} (hr : 2 ≤ r)
    {ω : CrossEdge r (paramN r) → Bool} (h1 : ω ∉ badEvent1 r) (i : Fin r) :
    3 * paramN r ≤ 4 * ((Finset.univ : Finset (GoodVert r ω)).filter (fun v => v.1.1 = i)).card := by
  have htri : 4 * r * triCount ω < paramN r := by
    simp only [badEvent1, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at h1
    exact h1
  have hbad_le : (badVerts ω).card ≤ triCount ω := Finset.card_image_le
  have h4bad : 4 * (badVerts ω).card < paramN r := by nlinarith
  have hblock_card :
      ((Finset.univ : Finset (GoodVert r ω)).filter (fun v => v.1.1 = i)).card =
        ((goodVerts ω).filter (fun v => v.1 = i)).card := by
    refine Finset.card_bij (fun v _ => v.1) ?_ ?_ ?_
    · intro v hv
      exact Finset.mem_filter.mpr ⟨v.2, (Finset.mem_filter.mp hv).2⟩
    · intro _ _ _ _ h
      exact Subtype.ext h
    · intro x hx
      obtain ⟨hx1, hx2⟩ := Finset.mem_filter.mp hx
      exact ⟨⟨x, hx1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx2⟩, rfl⟩
  rw [hblock_card]
  have hdisj : Disjoint ((goodVerts ω).filter (fun v => v.1 = i))
      ((badVerts ω).filter (fun v => v.1 = i)) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv1).1).2 (Finset.mem_filter.mp hv2).1
  have hunion :
      (goodVerts ω).filter (fun v => v.1 = i) ∪ (badVerts ω).filter (fun v => v.1 = i) =
        (Finset.univ : Finset (Fin r × Fin (paramN r))).filter (fun v => v.1 = i) := by
    ext v
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, goodVerts,
      Finset.mem_sdiff]
    tauto
  have htot :
      ((Finset.univ : Finset (Fin r × Fin (paramN r))).filter (fun v => v.1 = i)).card =
        paramN r := by
    have hbij :
        ((Finset.univ : Finset (Fin r × Fin (paramN r))).filter (fun v => v.1 = i)).card =
          (Finset.univ : Finset (Fin (paramN r))).card := by
      refine Finset.card_bij (fun v _ => v.2) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro v₁ hv₁ v₂ hv₂ h2
        exact Prod.ext ((Finset.mem_filter.mp hv₁).2.trans (Finset.mem_filter.mp hv₂).2.symm) h2
      · intro x _
        exact ⟨(i, x), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
    simpa using hbij
  have hsum := Finset.card_union_of_disjoint hdisj
  rw [hunion, htot] at hsum
  have hbad_i : ((badVerts ω).filter (fun v => v.1 = i)).card ≤ (badVerts ω).card :=
    Finset.card_filter_le _ _
  omega

private lemma goodGraph_chromaticNumber_ge {r d : ℕ} (hr : 2 ≤ r) (hd : d ≤ r)
    {ω : CrossEdge r (paramN r) → Bool} (h1 : ω ∉ badEvent1 r) (h2 : ω ∉ badEvent2 r) :
    (d : ℕ∞) ≤ (goodGraph r ω).chromaticNumber := by
  rw [SimpleGraph.le_chromaticNumber_iff_colorable]
  intro m hcol
  by_contra hlt
  have hmr : m < r := by omega
  obtain ⟨col⟩ := hcol
  let k0 := paramN r / (2 * r)
  have hex : ∀ i : Fin r, ∃ c : Fin m,
      k0 ≤ (((Finset.univ : Finset (GoodVert r ω)).filter (fun v => v.1.1 = i)).filter
        (fun v => col v = c)).card := by
    intro i
    let Wi := (Finset.univ : Finset (GoodVert r ω)).filter (fun v => v.1.1 = i)
    have hWi := goodGraph_block_card_ge hr h1 i
    by_contra hno
    push Not at hno
    have hsum : Wi.card = ∑ c : Fin m, (Wi.filter (fun v => col v = c)).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext v
        simp [Wi]
      · intro c₁ _ c₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        exact hne ((Finset.mem_filter.mp hv1).2.symm.trans (Finset.mem_filter.mp hv2).2)
    have hle : Wi.card ≤ m * k0 := by
      rw [hsum]
      calc ∑ c : Fin m, (Wi.filter (fun v => col v = c)).card
          ≤ ∑ _c : Fin m, k0 := Finset.sum_le_sum fun c _ => (hno c).le
        _ = m * k0 := by simp
    have h2rk0 : 2 * r * k0 ≤ paramN r := Nat.mul_div_le (paramN r) (2 * r)
    have h4mk0 : 4 * (m * k0) ≤ 2 * paramN r := by
      have : m * k0 ≤ r * k0 := Nat.mul_le_mul_right k0 hmr.le
      nlinarith
    have hn_pos : 0 < paramN r := paramN_pos r
    change 3 * paramN r ≤ 4 * Wi.card at hWi
    omega
  choose f hf using hex
  have hcard_lt : Fintype.card (Fin m) < Fintype.card (Fin r) := by simp [hmr]
  obtain ⟨i₁, i₂, hne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard_lt
  have hordered : ∃ (i j : Fin r) (hij : i < j), f i = f j := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨i₁, i₂, h, hfeq⟩
    · exact ⟨i₂, i₁, h, hfeq.symm⟩
  obtain ⟨i, j, hij, hfij⟩ := hordered
  let ci : Fin m := f i
  let Xi : Finset (GoodVert r ω) :=
    ((Finset.univ : Finset (GoodVert r ω)).filter (fun v => v.1.1 = i)).filter (fun v => col v = ci)
  let Yj : Finset (GoodVert r ω) :=
    ((Finset.univ : Finset (GoodVert r ω)).filter (fun v => v.1.1 = j)).filter (fun v => col v = ci)
  let X : Finset (Fin (paramN r)) := Xi.image (fun v => v.1.2)
  let Y : Finset (Fin (paramN r)) := Yj.image (fun v => v.1.2)
  have hXcard : k0 ≤ X.card := by
    have hinj : Set.InjOn (fun v : GoodVert r ω => v.1.2) (Xi : Set _) := by
      intro v₁ hv₁ v₂ hv₂ heq
      have h1₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp hv₁).1).2
      have h1₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp hv₂).1).2
      exact Subtype.ext (Prod.ext (h1₁.trans h1₂.symm) heq)
    rw [Finset.card_image_of_injOn hinj]
    exact hf i
  have hYcard : k0 ≤ Y.card := by
    have hinj : Set.InjOn (fun v : GoodVert r ω => v.1.2) (Yj : Set _) := by
      intro v₁ hv₁ v₂ hv₂ heq
      have h1₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp hv₁).1).2
      have h1₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp hv₂).1).2
      exact Subtype.ext (Prod.ext (h1₁.trans h1₂.symm) heq)
    rw [Finset.card_image_of_injOn hinj]
    simpa [Yj, ci, hfij] using hf j
  apply h2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, j, hij, X, Y, hXcard, hYcard, ?_⟩
  intro x hx y hy
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
  have hu_block : u.1.1 = i := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2
  have hv_block : v.1.1 = j := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2
  have hu_col : col u = ci := (Finset.mem_filter.mp hu).2
  have hv_col : col v = ci := (Finset.mem_filter.mp hv).2
  have hnot_adj : ¬ (goodGraph r ω).Adj u v := fun hadj =>
    col.valid hadj (hu_col.trans hv_col.symm)
  have hnot_true : ω ⟨((i, u.1.2), (j, v.1.2)), hij⟩ ≠ true := by
    intro htrue
    apply hnot_adj
    change (randGraph ω).Adj u.1 v.1
    have hu_eq : u.1 = (i, u.1.2) := Prod.ext hu_block rfl
    have hv_eq : v.1 = (j, v.1.2) := Prod.ext hv_block rfl
    rw [hu_eq, hv_eq, randGraph_adj_of_lt hij]
    exact htrue
  cases hval : ω ⟨((i, u.1.2), (j, v.1.2)), hij⟩
  · rfl
  · exact False.elim (hnot_true hval)

private noncomputable def blockSet {r : ℕ} {ω : CrossEdge r (paramN r) → Bool}
    (X : Set (GoodVert r ω)) (i : Fin r) : Finset (Fin (paramN r)) :=
  Finset.univ.filter (fun x : Fin (paramN r) =>
    ∃ h : (i, x) ∈ goodVerts ω, (⟨(i, x), h⟩ : GoodVert r ω) ∈ X)

private noncomputable def heavyGraph {r : ℕ} {ω : CrossEdge r (paramN r) → Bool}
    (X : Set (GoodVert r ω)) : SimpleGraph (Fin r) where
  Adj i j :=
    i ≠ j ∧
    paramN r < paramC r * (paramD r (max i.val j.val - min i.val j.val)) ^ 3 *
      min (blockSet X i).card (blockSet X j).card
  symm := ⟨fun i j ⟨hne, hlt⟩ => by
    refine ⟨hne.symm, ?_⟩
    rwa [max_comm, min_comm, min_comm (blockSet X j).card]⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private lemma colorable_eight_of_heavyGraph_colorable_two {r : ℕ}
    {ω : CrossEdge r (paramN r) → Bool} (h4 : ω ∉ badEvent4 r)
    (X : Set (GoodVert r ω)) (hcol2 : (heavyGraph X).Colorable 2) :
    ((goodGraph r ω).induce X).Colorable 8 := by
  obtain ⟨col⟩ := hcol2
  let Xb (b : Fin 2) : Set (GoodVert r ω) := { v | v ∈ X ∧ col v.1.1 = b }
  have hcol4 : ∀ b : Fin 2, ((goodGraph r ω).induce (Xb b)).Colorable 4 := by
    intro b
    refine colorable_four_of_sparse ((goodGraph r ω).induce (Xb b)) fun T hTne => ?_
    let S : Finset (Fin r × Fin (paramN r)) := T.image (fun x => x.1.1)
    have hinj : Function.Injective (fun x : { v : GoodVert r ω // v ∈ Xb b } => x.1.1) :=
      fun _ _ h => Subtype.ext (Subtype.ext h)
    have hScard : S.card = T.card := Finset.card_image_of_injective T hinj
    have hSne : S.Nonempty := hTne.image _
    have hSweak : IsWeak r S := by
      intro i j hij
      by_cases hci : col i = b
      · by_cases hcj : col j = b
        · have hnot_heavy : ¬ (heavyGraph X).Adj i j := fun hadj =>
            col.valid hadj (hci.trans hcj.symm)
          have hdist : max i.val j.val - min i.val j.val = j.val - i.val := by
            have : i.val < j.val := hij; omega
          have hwk_block :
              paramC r * (paramD r (j.val - i.val)) ^ 3 *
                min (blockSet X i).card (blockSet X j).card ≤ paramN r := by
            by_contra hgt
            push Not at hgt
            apply hnot_heavy
            exact ⟨ne_of_lt hij, by rw [hdist]; exact hgt⟩
          have hsub_block : ∀ k : Fin r,
              (S.filter (fun v => v.1 = k)).card ≤ (blockSet X k).card := by
            intro k
            refine Finset.card_le_card_of_injOn (fun v => v.2) ?_ ?_
            · intro v hv
              obtain ⟨hvS, hvk⟩ := Finset.mem_filter.mp hv
              obtain ⟨x, _, hx_eq⟩ := Finset.mem_image.mp hvS
              have hpair : (k, v.2) = x.1.1 := by rw [← hvk, ← hx_eq]
              refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
              refine ⟨hpair ▸ x.1.2, ?_⟩
              have hsub_eq : (⟨(k, v.2), hpair ▸ x.1.2⟩ : GoodVert r ω) = x.1 :=
                Subtype.ext hpair
              rw [hsub_eq]
              exact x.2.1
            · intro v₁ hv₁ v₂ hv₂ h2
              exact Prod.ext ((Finset.mem_filter.mp hv₁).2.trans (Finset.mem_filter.mp hv₂).2.symm) h2
          exact le_trans (Nat.mul_le_mul_left _ (min_le_min (hsub_block i) (hsub_block j))) hwk_block
        · have hemp : (S.filter (fun v => v.1 = j)).card = 0 := by
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro v hvS hvj
            obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hvS
            exact hcj (hvj ▸ x.2.2)
          rw [hemp, Nat.min_zero, Nat.mul_zero]
          exact Nat.zero_le _
      · have hemp : (S.filter (fun v => v.1 = i)).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro v hvS hvi
          obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hvS
          exact hci (hvi ▸ x.2.2)
        rw [hemp, Nat.zero_min, Nat.mul_zero]
        exact Nat.zero_le _
    have hlt_edges : ((edgesIn S).filter (fun e => ω e = true)).card < 2 * S.card := by
      by_contra hge
      push Not at hge
      exact h4 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, S, hSne, hSweak, hge⟩)
    let imgE : Finset ((Fin r × Fin (paramN r)) × (Fin r × Fin (paramN r))) :=
      ((edgesIn S).filter (fun e => ω e = true)).image (fun e => (e.1.1, e.1.2))
    have himgE_le : imgE.card ≤ ((edgesIn S).filter (fun e => ω e = true)).card :=
      Finset.card_image_le
    let P_lt := (T ×ˢ T).filter (fun p =>
      ((goodGraph r ω).induce (Xb b)).Adj p.1 p.2 ∧ p.1.1.1.1 < p.2.1.1.1)
    let P_gt := (T ×ˢ T).filter (fun p =>
      ((goodGraph r ω).induce (Xb b)).Adj p.1 p.2 ∧ p.2.1.1.1 < p.1.1.1.1)
    have hPsub :
        (T ×ˢ T).filter (fun p => ((goodGraph r ω).induce (Xb b)).Adj p.1 p.2) ⊆ P_lt ∪ P_gt := by
      intro p hp
      obtain ⟨hpTT, hadj⟩ := Finset.mem_filter.mp hp
      have hne : p.1.1.1.1 ≠ p.2.1.1.1 := randGraph_ne_block_of_adj hadj
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpTT, hadj, hlt⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpTT, hadj, hgt⟩)
    have hPlt_le : P_lt.card ≤ imgE.card := by
      refine Finset.card_le_card_of_injOn (fun p => (p.1.1.1, p.2.1.1)) ?_ ?_
      · intro p hp
        obtain ⟨hpTT, hadj, hlt⟩ := Finset.mem_filter.mp hp
        refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨(p.1.1.1, p.2.1.1), hlt⟩, ?_, rfl⟩)
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Finset.mem_image_of_mem _ (Finset.mem_product.mp hpTT).1,
          Finset.mem_image_of_mem _ (Finset.mem_product.mp hpTT).2⟩, ?_⟩
        exact (randGraph_adj_of_lt hlt).mp hadj
      · intro _ _ _ _ h
        exact Prod.ext (Subtype.ext (Subtype.ext (congrArg Prod.fst h)))
          (Subtype.ext (Subtype.ext (congrArg Prod.snd h)))
    have hPgt_le : P_gt.card ≤ imgE.card := by
      refine Finset.card_le_card_of_injOn (fun p => (p.2.1.1, p.1.1.1)) ?_ ?_
      · intro p hp
        obtain ⟨hpTT, hadj, hgt⟩ := Finset.mem_filter.mp hp
        refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨(p.2.1.1, p.1.1.1), hgt⟩, ?_, rfl⟩)
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Finset.mem_image_of_mem _ (Finset.mem_product.mp hpTT).2,
          Finset.mem_image_of_mem _ (Finset.mem_product.mp hpTT).1⟩, ?_⟩
        exact (randGraph_adj_of_lt hgt).mp hadj.symm
      · intro _ _ _ _ h
        exact Prod.ext (Subtype.ext (Subtype.ext (congrArg Prod.snd h)))
          (Subtype.ext (Subtype.ext (congrArg Prod.fst h)))
    have hcard_le :
        ((T ×ˢ T).filter (fun p => ((goodGraph r ω).induce (Xb b)).Adj p.1 p.2)).card ≤
          P_lt.card + P_gt.card :=
      le_trans (Finset.card_le_card hPsub) (Finset.card_union_le P_lt P_gt)
    have hlt_final : P_lt.card + P_gt.card < 4 * T.card := by omega
    exact lt_of_le_of_lt (le_of_eq_of_le (by congr 1) hcard_le) hlt_final
  obtain ⟨c0⟩ := hcol4 0
  obtain ⟨c1⟩ := hcol4 1
  have hfin2 : ∀ z : Fin 2, z ≠ 0 → z = 1 := fun z hz =>
    Fin.ext (by have := z.isLt; have h0 : z.val ≠ 0 := fun hv => hz (Fin.ext hv); omega)
  refine ⟨SimpleGraph.Coloring.mk (fun x =>
    if hx : col x.1.1.1 = 0 then
      ⟨(c0 ⟨x.1, x.2, hx⟩).val, by have := (c0 ⟨x.1, x.2, hx⟩).isLt; omega⟩
    else
      ⟨(c1 ⟨x.1, x.2, hfin2 _ hx⟩).val + 4,
        by have := (c1 ⟨x.1, x.2, hfin2 _ hx⟩).isLt; omega⟩) ?_⟩
  intro x y hadj
  by_cases hx : col x.1.1.1 = 0
  · by_cases hy : col y.1.1.1 = 0
    · simp only [hx, hy, dite_true, ne_eq, Fin.mk.injEq]
      intro hval
      exact c0.valid (v := ⟨x.1, x.2, hx⟩) (w := ⟨y.1, y.2, hy⟩) hadj (Fin.ext hval)
    · simp only [hx, hy, dite_true, dite_false, ne_eq, Fin.mk.injEq]
      have := (c0 ⟨x.1, x.2, hx⟩).isLt
      omega
  · by_cases hy : col y.1.1.1 = 0
    · simp only [hx, hy, dite_true, dite_false, ne_eq, Fin.mk.injEq]
      have := (c0 ⟨y.1, y.2, hy⟩).isLt
      omega
    · simp only [hx, hy, dite_false, ne_eq, Fin.mk.injEq]
      intro hval
      exact c1.valid (v := ⟨x.1, x.2, hfin2 _ hx⟩) (w := ⟨y.1, y.2, hfin2 _ hy⟩) hadj
        (Fin.ext (by omega))

private lemma goodGraph_no_two_high_chi_anticomplete {r : ℕ} (hr : 2 ≤ r)
    {ω : CrossEdge r (paramN r) → Bool}
    (h3 : ω ∉ badEvent3 r) (h4 : ω ∉ badEvent4 r)
    (A B : Set (GoodVert r ω)) (hAnti : Erdos1111.Anticomplete (goodGraph r ω) A B) :
    ¬ ((9 : ℕ∞) ≤ ((goodGraph r ω).induce A).chromaticNumber ∧
       (9 : ℕ∞) ≤ ((goodGraph r ω).induce B).chromaticNumber) := by
  rintro ⟨hA9, hB9⟩
  have hncA : ¬ (heavyGraph A).Colorable 2 := by
    intro hcol2
    have h8 : ((goodGraph r ω).induce A).chromaticNumber ≤ (8 : ℕ∞) :=
      (colorable_eight_of_heavyGraph_colorable_two h4 A hcol2).chromaticNumber_le
    have h98 : (9 : ℕ) ≤ 8 := Nat.cast_le.mp (le_trans hA9 h8)
    omega
  have hncB : ¬ (heavyGraph B).Colorable 2 := by
    intro hcol2
    have h8 : ((goodGraph r ω).induce B).chromaticNumber ≤ (8 : ℕ∞) :=
      (colorable_eight_of_heavyGraph_colorable_two h4 B hcol2).chromaticNumber_le
    have h98 : (9 : ℕ) ≤ 8 := Nat.cast_le.mp (le_trans hB9 h8)
    omega
  have hfrom_ordered : ∀ (X Y : Set (GoodVert r ω)),
      Erdos1111.Anticomplete (goodGraph r ω) X Y →
      ∀ (u₁ t₁ v₂ w₂ : Fin r), u₁ < t₁ → t₁ ≤ v₂ → v₂ < w₂ →
      (heavyGraph X).Adj u₁ t₁ → (heavyGraph Y).Adj v₂ w₂ → False := by
    intro X Y hXY u₁ t₁ v₂ w₂ hu₁t₁ ht₁v₂ hv₂w₂ hXadj hYadj
    have hu₁w₂ : u₁ < w₂ := lt_of_lt_of_le hu₁t₁ (le_trans ht₁v₂ hv₂w₂.le)
    let s1 := t₁.val - u₁.val
    let s2 := w₂.val - v₂.val
    let sVal := max s1 s2
    have hsLt : sVal < r := by
      have := t₁.isLt; have := w₂.isLt
      dsimp only [sVal, s1, s2]; omega
    let s : Fin r := ⟨sVal, hsLt⟩
    have hs_jump : s.val < w₂.val - u₁.val := by
      have : u₁.val < t₁.val := hu₁t₁
      have : t₁.val ≤ v₂.val := ht₁v₂
      have : v₂.val < w₂.val := hv₂w₂
      dsimp only [s, sVal, s1, s2]; omega
    have hXheavy : paramN r < paramC r * (paramD r s.val) ^ 3 * (blockSet X u₁).card := by
      have hdist : max u₁.val t₁.val - min u₁.val t₁.val = s1 := by
        have : u₁.val < t₁.val := hu₁t₁; dsimp only [s1]; omega
      have hraw := hXadj.2
      rw [hdist] at hraw
      have hDle : paramD r s1 ≤ paramD r s.val := paramD_mono hr (le_max_left s1 s2)
      have hmin : min (blockSet X u₁).card (blockSet X t₁).card ≤ (blockSet X u₁).card :=
        min_le_left _ _
      exact lt_of_lt_of_le hraw (Nat.mul_le_mul
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hDle 3)) hmin)
    have hYheavy : paramN r < paramC r * (paramD r s.val) ^ 3 * (blockSet Y w₂).card := by
      have hdist : max v₂.val w₂.val - min v₂.val w₂.val = s2 := by
        have : v₂.val < w₂.val := hv₂w₂; dsimp only [s2]; omega
      have hraw := hYadj.2
      rw [hdist] at hraw
      have hDle : paramD r s2 ≤ paramD r s.val := paramD_mono hr (le_max_right s1 s2)
      have hmin : min (blockSet Y v₂).card (blockSet Y w₂).card ≤ (blockSet Y w₂).card :=
        min_le_right _ _
      exact lt_of_lt_of_le hraw (Nat.mul_le_mul
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hDle 3)) hmin)
    apply h3
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, u₁, w₂, hu₁w₂, s, hs_jump,
      blockSet X u₁, blockSet Y w₂, hXheavy, hYheavy, ?_⟩
    intro x hx y hy
    obtain ⟨hxg, hxX⟩ := (Finset.mem_filter.mp hx).2
    obtain ⟨hyg, hyY⟩ := (Finset.mem_filter.mp hy).2
    have hnot_adj : ¬ (goodGraph r ω).Adj ⟨(u₁, x), hxg⟩ ⟨(w₂, y), hyg⟩ :=
      hXY.2 ⟨(u₁, x), hxg⟩ hxX ⟨(w₂, y), hyg⟩ hyY
    have hnot_true : ω ⟨((u₁, x), (w₂, y)), hu₁w₂⟩ ≠ true := by
      intro htrue
      apply hnot_adj
      change (randGraph ω).Adj (u₁, x) (w₂, y)
      rw [randGraph_adj_of_lt hu₁w₂]
      exact htrue
    cases hval : ω ⟨((u₁, x), (w₂, y)), hu₁w₂⟩
    · rfl
    · exact False.elim (hnot_true hval)
  rcases exists_nested_edges_of_not_colorable_two (heavyGraph A) (heavyGraph B) hncA hncB with
    ⟨u₁, t₁, v₂, w₂, hu₁t₁, ht₁v₂, hv₂w₂, hAadj, hBadj⟩ |
    ⟨u₂, t₂, v₁, w₁, hu₂t₂, ht₂v₁, hv₁w₁, hBadj, hAadj⟩
  · exact hfrom_ordered A B hAnti u₁ t₁ v₂ w₂ hu₁t₁ ht₁v₂ hv₂w₂ hAadj hBadj
  · exact hfrom_ordered B A hAnti.symm u₂ t₂ v₁ w₁ hu₂t₂ ht₂v₁ hv₁w₁ hBadj hAadj

/-- For every `d : ℕ`, there exists a finite triangle-free graph with chromatic number at least `d`
such that no two anticomplete vertex subsets both induce subgraphs of chromatic number at least `9`. -/
theorem exists_counterexample (d : ℕ) :
    ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V),
      (d : ℕ∞) ≤ G.chromaticNumber ∧ G.CliqueFree 3 ∧
      ∀ A B : Set V, Erdos1111.Anticomplete G A B →
        ¬ ((9 : ℕ∞) ≤ (G.induce A).chromaticNumber ∧
           (9 : ℕ∞) ≤ (G.induce B).chromaticNumber) := by
  let r := max d 2
  have hr : 2 ≤ r := le_max_right d 2
  have hd : d ≤ r := le_max_left d 2
  obtain ⟨ω, h1, h2, h3, h4⟩ := exists_good_omega hr
  exact ⟨GoodVert r ω, inferInstance, goodGraph r ω,
    goodGraph_chromaticNumber_ge hr hd h1 h2,
    goodGraph_cliqueFree_three ω,
    goodGraph_no_two_high_chi_anticomplete hr h3 h4⟩

end OpenProofs.Lib.ElZaharErdosCounterexample
