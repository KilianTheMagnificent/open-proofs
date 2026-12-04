import FormalConjectures.ErdosProblems.«1202»

/-!
# `Erdos1202.erdos_1202`

Upstream: `Erdos1202.erdos_1202` (category research solved), `FormalConjectures/ErdosProblems/1202.lean` line 46.
Proof idea: Elementary pure-`ℕ` counterexample with `ε = 1 / 4` (Price's interval-of-residues
construction). For any `k ≥ 1`, set `r = max 10 (k + 2)` and `M = 2 ^ (8 * r)`. Combining
`4 ^ M < M * centralBinom M` (`Nat.four_pow_lt_mul_centralBinom`) with Kummer's bound
`p ^ v_p(choose (2 * M) M) ≤ 2 * M` (`Nat.pow_factorization_choose_le`) yields
`2 ^ (8 * r + 1) < 8 * r + (8 * r + 1) * π(< 2 ^ (8 * r + 1))`. Discarding the at most
`2 ^ (7 * r)` primes below `2 ^ (7 * r)` and applying pigeonhole to blocks of length `2 ^ (2 * r)`
produces `k` primes `2 ^ (7 * r) ≤ p_0 < ... < p_{k-1} < 2 ^ (8 * r + 1)` with
`p_i - p_0 < 2 ^ (2 * r)`. Set `n = 2 ^ (11 * r)` (so `p_i ^ 4 < 2 ^ (32 * r + 4) < 2 ^ (33 * r) = n ^ 3`,
giving `p_i < n ^ (3 / 4)`) and `A_i = {1, ..., (p_i - 1) / 2} mod p_i`. Every integer
`m = q * p_0 + t` with `0 ≤ q < n / p_0` and `(5 * p_0) / 8 + 1 ≤ t < p_0` lies in `Icc 1 n` and
satisfies `q * p_i + (p_i - 1) / 2 < m < (q + 1) * p_i` (since `16 * q * (p_i - p_0) < p_0` and
`16 * (p_i - p_0) < p_0`), so `m ∉ A_i (mod p_i)` for all `i`. Counting yields `n < 4 * |Good|`,
contradicting `|remaining| ≤ (1 / 4) * n`.
-/

open Erdos1202

namespace OpenProofs.Erdos1202

private lemma e1202_nine_sq_le_two_pow : ∀ r : ℕ, 10 ≤ r → 9 * r ^ 2 ≤ 2 ^ (r + 1) := by
  intro r hr
  induction r with
  | zero => omega
  | succ r ih =>
    rcases lt_or_ge r 10 with hlt | hge
    · have : r = 9 := by omega
      subst this; norm_num
    · have h1 := ih hge
      have h2 : 9 * (r + 1) ^ 2 ≤ 2 * (9 * r ^ 2) := by nlinarith
      have h3 : 2 ^ (r + 1 + 1) = 2 * 2 ^ (r + 1) := by rw [pow_succ']
      omega

private lemma e1202_prime_count_pow_two {a : ℕ} (ha : 2 ≤ a) :
    2 ^ (a + 1) < a + (a + 1) * ((Finset.range (2 ^ (a + 1))).filter Nat.Prime).card := by
  let M : ℕ := 2 ^ a
  have hM4 : 4 ≤ M := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) ha
  have h2M : 2 * M = 2 ^ (a + 1) := by dsimp only [M]; rw [pow_succ']
  have hcb := Nat.four_pow_lt_mul_centralBinom M hM4
  have h4M : 4 ^ M = 2 ^ (2 ^ (a + 1)) := by
    rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_mul, h2M]
  let S : Finset ℕ := M.centralBinom.factorization.support
  let P : Finset ℕ := (Finset.range (2 ^ (a + 1))).filter Nat.Prime
  have hS_sub : S ⊆ P := by
    intro p hpS
    have hne : M.centralBinom.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hpS
    have hprime : p.Prime := by
      by_contra hnp
      exact hne (Nat.factorization_eq_zero_of_not_prime _ hnp)
    have hle : p ≤ 2 ^ (a + 1) := by
      calc p = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ M.centralBinom.factorization p :=
            Nat.pow_le_pow_right hprime.pos (Nat.pos_of_ne_zero hne)
        _ ≤ 2 * M := by
            rw [Nat.centralBinom_eq_two_mul_choose]
            exact Nat.pow_factorization_choose_le (by omega)
        _ = 2 ^ (a + 1) := h2M
    have hne_top : p ≠ 2 ^ (a + 1) := by
      intro heq
      rw [heq] at hprime
      have hdvd : 2 ∣ 2 ^ (a + 1) := dvd_pow_self 2 (by omega)
      rcases hprime.eq_one_or_self_of_dvd 2 hdvd with h1 | h2
      · omega
      · have : 8 ≤ 2 ^ (a + 1) :=
          calc 8 = 2 ^ 3 := by norm_num
            _ ≤ 2 ^ (a + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_of_le_of_ne hle hne_top), hprime⟩
  have hcb_le : M.centralBinom ≤ (2 ^ (a + 1)) ^ P.card := by
    calc M.centralBinom
        = ∏ p ∈ S, p ^ M.centralBinom.factorization p :=
            (Nat.prod_factorization_pow_eq_self M.centralBinom_ne_zero).symm
      _ ≤ ∏ _p ∈ S, 2 ^ (a + 1) := by
            refine Finset.prod_le_prod' fun p _ => ?_
            rw [← h2M, Nat.centralBinom_eq_two_mul_choose]
            exact Nat.pow_factorization_choose_le (by omega)
      _ = (2 ^ (a + 1)) ^ S.card := Finset.prod_const _
      _ ≤ (2 ^ (a + 1)) ^ P.card :=
            Nat.pow_le_pow_right (by positivity) (Finset.card_le_card hS_sub)
  have hpow_lt : 2 ^ (2 ^ (a + 1)) < 2 ^ (a + (a + 1) * P.card) := by
    calc 2 ^ (2 ^ (a + 1)) = 4 ^ M := h4M.symm
      _ < M * M.centralBinom := hcb
      _ ≤ 2 ^ a * (2 ^ (a + 1)) ^ P.card := Nat.mul_le_mul_left M hcb_le
      _ = 2 ^ (a + (a + 1) * P.card) := by rw [← pow_mul, ← pow_add]
  change 2 ^ (a + 1) < a + (a + 1) * P.card
  by_contra hge
  push Not at hge
  have := Nat.pow_le_pow_right (by decide : 0 < 2) hge
  omega

private lemma e1202_dvd_sub_eq_zero {p : ℕ} (hp : 0 < p) {z : ℤ}
    (hdvd : (p : ℤ) ∣ z) (hlo : -(p : ℤ) < z) (hhi : z < (p : ℤ)) : z = 0 := by
  rcases hdvd with ⟨t, rfl⟩
  have hpz : (0 : ℤ) < (p : ℤ) := by omega
  rcases lt_trichotomy t 0 with htn | rfl | htp
  · exfalso; nlinarith [show t ≤ -1 by omega]
  · exact mul_zero _
  · exfalso; nlinarith [show 1 ≤ t by omega]

theorem erdos_1202 :
    ¬ ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, ∀ (n : ℕ) (p : Fin k → ℕ) (A : (i : Fin k) → Finset (ZMod (p i))),
      (∀ i, (p i).Prime) →
      StrictMono p →
      (∀ i, (p i : ℝ) < (n : ℝ) ^ (1 - ε)) →
      (∀ i, (A i).card = (p i - 1) / 2) →
      ((((Finset.Icc 1 n).filter (fun m => ∀ i, (m : ZMod (p i)) ∉ A i)).card : ℕ) : ℝ) ≤ ε * n := by
  intro H
  obtain ⟨k, hk⟩ := H (1 / 4) (by norm_num)
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · let A0 : (i : Fin 0) → Finset (ZMod (Fin.elim0 i)) := fun i => i.elim0
    have h0 := hk 1 Fin.elim0 A0
      (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
    have hfilt : (Finset.Icc 1 1).filter
        (fun m => ∀ i : Fin 0, (m : ZMod (Fin.elim0 i)) ∉ A0 i) = {1} := by
      ext m; simp
    rw [hfilt, Finset.card_singleton] at h0
    norm_num at h0
  · let r : ℕ := max 10 (k + 2)
    have hr10 : 10 ≤ r := le_max_left _ _
    have hrk : k + 2 ≤ r := le_max_right _ _
    let P : Finset ℕ := (Finset.range (2 ^ (8 * r + 1))).filter Nat.Prime
    let P_hi : Finset ℕ := P.filter (fun q => 2 ^ (7 * r) ≤ q)
    have hP_lb : 2 ^ (8 * r + 1) < 8 * r + (8 * r + 1) * P.card :=
      e1202_prime_count_pow_two (by omega)
    have hP_split : P.card ≤ P_hi.card + 2 ^ (7 * r) := by
      have hsub : P ⊆ P_hi ∪ Finset.range (2 ^ (7 * r)) := by
        intro q hq
        by_cases hge : 2 ^ (7 * r) ≤ q
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hq, hge⟩)
        · exact Finset.mem_union_right _ (Finset.mem_range.mpr (by omega))
      calc P.card ≤ (P_hi ∪ Finset.range (2 ^ (7 * r))).card := Finset.card_le_card hsub
        _ ≤ P_hi.card + (Finset.range (2 ^ (7 * r))).card := Finset.card_union_le _ _
        _ = P_hi.card + 2 ^ (7 * r) := by rw [Finset.card_range]
    have hPhi_lb : 2 ^ (6 * r + 1) * k < P_hi.card := by
      have hpow1 : 2 ^ (6 * r + 1) ≤ 2 ^ (7 * r) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have hpow_pos : 1 ≤ 2 ^ (7 * r) := Nat.one_le_pow _ _ (by decide)
      have h9 : 9 * r ^ 2 ≤ 2 ^ (r + 1) := e1202_nine_sq_le_two_pow r hr10
      have hcoef : (8 * r + 1) * (k + 2) ≤ 2 ^ (r + 1) := by
        calc (8 * r + 1) * (k + 2) ≤ (9 * r) * r := Nat.mul_le_mul (by omega) hrk
          _ = 9 * r ^ 2 := by ring
          _ ≤ 2 ^ (r + 1) := h9
      have hbound : 8 * r + (8 * r + 1) * (2 ^ (6 * r + 1) * k + 2 ^ (7 * r)) ≤ 2 ^ (8 * r + 1) := by
        calc 8 * r + (8 * r + 1) * (2 ^ (6 * r + 1) * k + 2 ^ (7 * r))
            ≤ (8 * r + 1) * 2 ^ (7 * r) + (8 * r + 1) * (2 ^ (7 * r) * k + 2 ^ (7 * r)) :=
              Nat.add_le_add (by nlinarith)
                (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_right k hpow1) _))
          _ = (8 * r + 1) * (k + 2) * 2 ^ (7 * r) := by ring
          _ ≤ 2 ^ (r + 1) * 2 ^ (7 * r) := Nat.mul_le_mul_right _ hcoef
          _ = 2 ^ (8 * r + 1) := by rw [← pow_add, show r + 1 + 7 * r = 8 * r + 1 by omega]
      by_contra hle
      push Not at hle
      have hstep : 8 * r + (8 * r + 1) * P.card ≤
          8 * r + (8 * r + 1) * (2 ^ (6 * r + 1) * k + 2 ^ (7 * r)) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ (hP_split.trans (Nat.add_le_add_right hle _))) _
      omega
    have hmaps : ∀ q ∈ P_hi, q / 2 ^ (2 * r) ∈ Finset.range (2 ^ (6 * r + 1)) := by
      intro q hq
      have hlt : q < 2 ^ (8 * r + 1) :=
        Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
      refine Finset.mem_range.mpr (Nat.div_lt_of_lt_mul ?_)
      rw [← pow_add, show 2 * r + (6 * r + 1) = 8 * r + 1 by omega]
      exact hlt
    have hfib : ∃ c ∈ Finset.range (2 ^ (6 * r + 1)),
        k ≤ (P_hi.filter (fun q => q / 2 ^ (2 * r) = c)).card := by
      by_contra hall
      push Not at hall
      have hsum : P_hi.card = ∑ c ∈ Finset.range (2 ^ (6 * r + 1)),
          (P_hi.filter (fun q => q / 2 ^ (2 * r) = c)).card := by
        calc P_hi.card = ∑ _q ∈ P_hi, (1 : ℕ) := by simp
          _ = ∑ c ∈ Finset.range (2 ^ (6 * r + 1)),
                ∑ _q ∈ P_hi.filter (fun q => q / 2 ^ (2 * r) = c), (1 : ℕ) :=
              (Finset.sum_fiberwise_of_maps_to (g := fun q => q / 2 ^ (2 * r)) hmaps
                (fun _ => (1 : ℕ))).symm
          _ = ∑ c ∈ Finset.range (2 ^ (6 * r + 1)),
                (P_hi.filter (fun q => q / 2 ^ (2 * r) = c)).card := by simp
      have hle : ∑ c ∈ Finset.range (2 ^ (6 * r + 1)),
          (P_hi.filter (fun q => q / 2 ^ (2 * r) = c)).card ≤
          ∑ _c ∈ Finset.range (2 ^ (6 * r + 1)), k :=
        Finset.sum_le_sum fun c hc => (hall c hc).le
      rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at hle
      omega
    obtain ⟨c, _, hB_card⟩ := hfib
    let B : Finset ℕ := P_hi.filter (fun q => q / 2 ^ (2 * r) = c)
    let pe : Fin k ↪o ℕ := B.orderEmbOfCardLe hB_card
    let p : Fin k → ℕ := fun i => pe i
    have hmono : StrictMono p := pe.strictMono
    have hp_mem : ∀ i, p i ∈ B := fun i => Finset.orderEmbOfCardLe_mem B hB_card i
    have hp_prime : ∀ i, (p i).Prime := fun i =>
      (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (hp_mem i)).1).1).2
    have hp_lo : ∀ i, 2 ^ (7 * r) ≤ p i := fun i =>
      (Finset.mem_filter.mp (Finset.mem_filter.mp (hp_mem i)).1).2
    have hp_hi : ∀ i, p i < 2 ^ (8 * r + 1) := fun i =>
      Finset.mem_range.mp
        (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (hp_mem i)).1).1).1
    have hp_div : ∀ i, p i / 2 ^ (2 * r) = c := fun i =>
      (Finset.mem_filter.mp (hp_mem i)).2
    let n : ℕ := 2 ^ (11 * r)
    have hp_rpow : ∀ i, (p i : ℝ) < (n : ℝ) ^ (1 - (1 / 4 : ℝ)) := fun i => by
      have hpow4_nat : (p i) ^ 4 < n ^ 3 := by
        calc (p i) ^ 4 < (2 ^ (8 * r + 1)) ^ 4 :=
              Nat.pow_lt_pow_left (hp_hi i) (by decide)
          _ = 2 ^ (32 * r + 4) := by rw [← pow_mul, show (8 * r + 1) * 4 = 32 * r + 4 by omega]
          _ < 2 ^ (33 * r) := Nat.pow_lt_pow_right (by decide) (by omega)
          _ = (2 ^ (11 * r)) ^ 3 := by rw [← pow_mul, show 11 * r * 3 = 33 * r by omega]
      have hpow4_real : ((p i : ℝ)) ^ 4 < ((n : ℝ) ^ (1 - (1 / 4 : ℝ))) ^ 4 := by
        have hrhs : ((n : ℝ) ^ (1 - (1 / 4 : ℝ))) ^ 4 = (n : ℝ) ^ 3 := by
          rw [← Real.rpow_natCast ((n : ℝ) ^ (1 - (1 / 4 : ℝ))) 4,
            ← Real.rpow_mul (Nat.cast_nonneg n),
            show (1 - (1 / 4 : ℝ)) * ((4 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
            Real.rpow_natCast]
        rw [hrhs]
        exact_mod_cast hpow4_nat
      by_contra hge
      push Not at hge
      have := pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg n) _) hge 4
      linarith
    let A : (i : Fin k) → Finset (ZMod (p i)) := fun i =>
      (Finset.Icc 1 ((p i - 1) / 2)).image (fun x : ℕ => (x : ZMod (p i)))
    have hA_card : ∀ i, (A i).card = (p i - 1) / 2 := fun i => by
      dsimp only [A]
      rw [Finset.card_image_of_injOn]
      · rw [Nat.card_Icc]; omega
      · intro x hx y hy hxy
        have hx' := Finset.mem_Icc.mp hx
        have hy' := Finset.mem_Icc.mp hy
        dsimp only at hxy
        have hxyZ : ((x : ℤ) : ZMod (p i)) = ((y : ℤ) : ZMod (p i)) := by
          rw [Int.cast_natCast, Int.cast_natCast]; exact hxy
        have hdvd : (p i : ℤ) ∣ (y : ℤ) - (x : ℤ) :=
          (ZMod.intCast_eq_intCast_iff_dvd_sub x y (p i)).mp hxyZ
        have hz0 := e1202_dvd_sub_eq_zero (hp_prime i).pos hdvd (by omega) (by omega)
        omega
    have hupper := hk n p A hp_prime hmono hp_rpow hA_card
    let i0 : Fin k := ⟨0, hk_pos⟩
    let p0 : ℕ := p i0
    have hp0_lo : 2 ^ (7 * r) ≤ p0 := hp_lo i0
    have hp0_hi : p0 < 2 ^ (8 * r + 1) := hp_hi i0
    have hp0_pos : 0 < p0 := (hp_prime i0).pos
    have h2r_ge : 1024 ≤ 2 ^ r :=
      calc 1024 = 2 ^ 10 := by norm_num
        _ ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr10
    have hp0_ge16 : 16 ≤ p0 := by
      have : 2 ^ r ≤ 2 ^ (7 * r) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    let Q : ℕ := n / p0
    let lo : ℕ := (5 * p0) / 8 + 1
    let Good : Finset ℕ :=
      (Finset.range Q ×ˢ Finset.Ico lo p0).image (fun qt => qt.1 * p0 + qt.2)
    have hGood_sub : Good ⊆ (Finset.Icc 1 n).filter (fun m => ∀ i, (m : ZMod (p i)) ∉ A i) := by
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨⟨q, t⟩, hqt, rfl⟩
      rcases Finset.mem_product.mp hqt with ⟨hq, ht⟩
      have hqQ : q < Q := Finset.mem_range.mp hq
      rcases Finset.mem_Ico.mp ht with ⟨ht_lo, ht_hi⟩
      dsimp only
      have hqp0_le : q * p0 ≤ n := by
        calc q * p0 ≤ Q * p0 := Nat.mul_le_mul_right p0 hqQ.le
          _ ≤ n := Nat.div_mul_le_self n p0
      have hm_le : q * p0 + t ≤ n :=
        (calc q * p0 + t < q * p0 + p0 := by omega
          _ = (q + 1) * p0 := by ring
          _ ≤ Q * p0 := Nat.mul_le_mul_right p0 hqQ
          _ ≤ n := Nat.div_mul_le_self n p0).le
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hm_le⟩, fun i hmem => ?_⟩
      rcases Finset.mem_image.mp hmem with ⟨x, hx, hxm⟩
      rcases Finset.mem_Icc.mp hx with ⟨hx1, hxu⟩
      have hp0_le_pi : p0 ≤ p i := hmono.monotone (show i0 ≤ i from Nat.zero_le _)
      let δ : ℕ := p i - p0
      have hpi_eq : p i = p0 + δ := (Nat.add_sub_cancel' hp0_le_pi).symm
      have hδ_lt : δ < 2 ^ (2 * r) := by
        have hd1 := Nat.div_add_mod (p i) (2 ^ (2 * r))
        have hd0 := Nat.div_add_mod p0 (2 ^ (2 * r))
        rw [hp_div i] at hd1
        rw [show p0 / 2 ^ (2 * r) = c from hp_div i0] at hd0
        have hmod := Nat.mod_lt (p i) (pow_pos (by decide : 0 < 2) (2 * r))
        omega
      have h16qδ : 16 * (q * δ) < p0 := by
        have hmul : 16 * (q * δ) * p0 < p0 * p0 := by
          calc 16 * (q * δ) * p0 = 16 * (q * p0) * δ := by ring
            _ ≤ 16 * n * 2 ^ (2 * r) :=
                Nat.mul_le_mul (Nat.mul_le_mul_left 16 hqp0_le) hδ_lt.le
            _ = 16 * 2 ^ (13 * r) := by
                dsimp only [n]
                rw [mul_assoc, ← pow_add, show 11 * r + 2 * r = 13 * r by omega]
            _ < 2 ^ r * 2 ^ (13 * r) :=
                Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
            _ = 2 ^ (7 * r) * 2 ^ (7 * r) := by
                rw [← pow_add, ← pow_add, show r + 13 * r = 7 * r + 7 * r by omega]
            _ ≤ p0 * p0 := Nat.mul_le_mul hp0_lo hp0_lo
        nlinarith
      have h16δ : 16 * δ < p0 := by
        calc 16 * δ ≤ 16 * 2 ^ (2 * r) := Nat.mul_le_mul_left 16 hδ_lt.le
          _ < 2 ^ (5 * r) * 2 ^ (2 * r) := by
              have : 2 ^ r ≤ 2 ^ (5 * r) := Nat.pow_le_pow_right (by decide) (by omega)
              exact Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
          _ = 2 ^ (7 * r) := by rw [← pow_add, show 5 * r + 2 * r = 7 * r by omega]
          _ ≤ p0 := hp0_lo
      have h8t : 5 * p0 + 1 ≤ 8 * t := by dsimp only [lo] at ht_lo; omega
      have hm_gt : q * p i + (p i - 1) / 2 < q * p0 + t := by
        have hqpi : q * p i = q * p0 + q * δ := by rw [hpi_eq, mul_add]
        omega
      have hm_lt : q * p0 + t < q * p i + p i := by
        have hqpi : q * p0 ≤ q * p i := Nat.mul_le_mul_left q hp0_le_pi
        omega
      have hgtZ : (q : ℤ) * (p i : ℤ) + (x : ℤ) < (q : ℤ) * (p0 : ℤ) + (t : ℤ) := by
        exact_mod_cast show q * p i + x < q * p0 + t by omega
      have hltZ : (q : ℤ) * (p0 : ℤ) + (t : ℤ) < (q : ℤ) * (p i : ℤ) + (p i : ℤ) := by
        exact_mod_cast hm_lt
      have hxmZ : ((x : ℤ) : ZMod (p i)) = (((q * p0 + t : ℕ) : ℤ) : ZMod (p i)) := by
        rw [Int.cast_natCast, Int.cast_natCast]; exact hxm
      have hdvd1 : (p i : ℤ) ∣ ((q * p0 + t : ℕ) : ℤ) - (x : ℤ) :=
        (ZMod.intCast_eq_intCast_iff_dvd_sub x ((q * p0 + t : ℕ) : ℤ) (p i)).mp hxmZ
      have hdvd2 : (p i : ℤ) ∣ ((q * p0 + t : ℕ) : ℤ) - (q : ℤ) * (p i : ℤ) - (x : ℤ) := by
        rcases hdvd1 with ⟨u, hu⟩
        exact ⟨u - q, by linarith⟩
      have hz0 := e1202_dvd_sub_eq_zero (hp_prime i).pos hdvd2
        (by push_cast; linarith) (by push_cast; linarith)
      push_cast at hz0
      linarith
    have hGood_card : Good.card = Q * (p0 - lo) := by
      dsimp only [Good]
      rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_range, Nat.card_Ico]
      rintro ⟨q₁, t₁⟩ h1 ⟨q₂, t₂⟩ h2 heq
      have ht1 := (Finset.mem_Ico.mp (Finset.mem_product.mp h1).2).2
      have ht2 := (Finset.mem_Ico.mp (Finset.mem_product.mp h2).2).2
      dsimp only at heq
      have hq_eq : q₁ = q₂ := by
        rcases lt_trichotomy q₁ q₂ with hlt | rfl | hgt
        · exfalso; nlinarith
        · rfl
        · exfalso; nlinarith
      subst hq_eq
      exact Prod.ext rfl (by omega)
    have h16p0 : 16 * p0 ≤ n := by
      calc 16 * p0 ≤ 16 * 2 ^ (8 * r + 1) := Nat.mul_le_mul_left 16 hp0_hi.le
        _ ≤ 2 ^ (3 * r - 1) * 2 ^ (8 * r + 1) := by
            have : 2 ^ r ≤ 2 ^ (3 * r - 1) := Nat.pow_le_pow_right (by decide) (by omega)
            exact Nat.mul_le_mul_right _ (by omega)
        _ = 2 ^ (11 * r) := by rw [← pow_add, show 3 * r - 1 + (8 * r + 1) = 11 * r by omega]
    have h16Qp0 : 15 * n < 16 * (Q * p0) := by
      have hdm : Q * p0 + n % p0 = n := by
        dsimp only [Q]; rw [mul_comm]; exact Nat.div_add_mod n p0
      have hmod : n % p0 < p0 := Nat.mod_lt n hp0_pos
      omega
    have h16sub : 5 * p0 ≤ 16 * (p0 - lo) := by dsimp only [lo]; omega
    have h4Good : n < 4 * Good.card := by
      have h256 : 75 * n < 256 * Good.card := by
        calc 75 * n = 5 * (15 * n) := by ring
          _ < 5 * (16 * (Q * p0)) := Nat.mul_lt_mul_of_pos_left h16Qp0 (by decide)
          _ = 16 * Q * (5 * p0) := by ring
          _ ≤ 16 * Q * (16 * (p0 - lo)) := Nat.mul_le_mul_left _ h16sub
          _ = 256 * (Q * (p0 - lo)) := by ring
          _ = 256 * Good.card := by rw [← hGood_card]
      have hn_pos : 0 < n := by positivity
      omega
    have hcard_le : Good.card ≤
        ((Finset.Icc 1 n).filter (fun m => ∀ i, (m : ZMod (p i)) ∉ A i)).card :=
      Finset.card_le_card hGood_sub
    have h4filt : (n : ℝ) < 4 * ((((Finset.Icc 1 n).filter
        (fun m => ∀ i, (m : ZMod (p i)) ∉ A i)).card : ℕ) : ℝ) := by
      exact_mod_cast lt_of_lt_of_le h4Good (Nat.mul_le_mul_left 4 hcard_le)
    linarith

end OpenProofs.Erdos1202
