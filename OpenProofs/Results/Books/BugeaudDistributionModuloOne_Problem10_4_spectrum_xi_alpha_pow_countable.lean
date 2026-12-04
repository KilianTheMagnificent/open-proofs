import FormalConjectures.Books.BugeaudDistributionModuloOne.Problem10_4

/-!
# `Bugeaud04.spectrum_xi_alpha_pow_countable`

Upstream: `Bugeaud04.spectrum_xi_alpha_pow_countable` (category research solved), `FormalConjectures/Books/BugeaudDistributionModuloOne/Problem10_4.lean` line 81.
Proof idea: Construct an explicit counterexample with $\alpha = 64$ and a positive real $\xi$
defined by its base-$64$ expansion. Define an injective family $\theta_u \in (0, 1)$ indexed by
$u : \mathbb{N} \to \mathrm{Bool}$ via sparse octal sums with exponents $e(i) = 4^{i+1} + i + 6$.
Assign each finite binary prefix of length $L$ a distinct block $[5 m_k, 6 m_k)$ with
$m_k = 20 \cdot 8^k$ and $k = 2^L + \sum_{i < L} u(i) 2^i$, and set the $n$-th base-$64$ digit of
$\xi$ on block $k$ to $\lfloor 64 \{n \theta^{(k)}\} \rfloor$, where $\theta^{(k)}$ is the
length-$L$ truncation of $\theta_u$. On block $k$, the combined quantization, base-$64$ tail, and
truncation errors stay strictly below $1/20$, keeping $\{\xi 64^n - n \theta_u\}$ outside
$[1/20, 19/20]$ on the final sixth of $[0, 6 m_k)$. Consequently the frequency of visits to
$[1/20, 19/20]$ drops to at most $5/6$ infinitely often instead of converging to $9/10$, so no
$\theta_u$ is equidistributed modulo one. Thus every irrational $\theta_u$ lies in the spectrum,
and removing the countable set of rationals from the uncountable range of $\theta$ shows that the
spectrum is uncountable.
-/

open Bugeaud04

namespace OpenProofs.Bugeaud04

private def expSeq (i : ℕ) : ℕ :=
  4 ^ (i + 1) + i + 6

private lemma expSeq_ge_add (i : ℕ) : i + 10 ≤ expSeq i := by
  unfold expSeq
  have h4 : 4 ≤ 4 ^ (i + 1) := by
    calc
      4 = 4 ^ 1 := by norm_num
      _ ≤ 4 ^ (i + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

private lemma expSeq_add_ge (i j : ℕ) : expSeq i + j ≤ expSeq (i + j) := by
  unfold expSeq
  have h4 : 4 ^ (i + 1) ≤ 4 ^ (i + j + 1) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

private lemma expSeq_succ_ge (i : ℕ) : expSeq i + 2 ≤ expSeq (i + 1) := by
  unfold expSeq
  have h1 : 1 ≤ 4 ^ (i + 1) := Nat.one_le_pow _ _ (by norm_num)
  have hpow : 4 ^ (i + 1 + 1) = 4 ^ (i + 1) * 4 := pow_succ 4 (i + 1)
  omega

private lemma expSeq_add_succ_ge (i j : ℕ) : expSeq i + 2 + j ≤ expSeq (j + (i + 1)) := by
  have h1 := expSeq_succ_ge i
  have h2 := expSeq_add_ge (i + 1) j
  have hcomm : i + 1 + j = j + (i + 1) := by omega
  rw [hcomm] at h2
  omega

private noncomputable def thetaTerm (u : ℕ → Bool) (i : ℕ) : ℝ :=
  (if u i then (2 : ℝ) else 1) / (8 : ℝ) ^ (expSeq i)

private lemma thetaTerm_nonneg (u : ℕ → Bool) (i : ℕ) : 0 ≤ thetaTerm u i := by
  unfold thetaTerm
  split_ifs <;> positivity

private lemma thetaTerm_le (u : ℕ → Bool) (i : ℕ) :
    thetaTerm u i ≤ 2 / (8 : ℝ) ^ (expSeq i) := by
  unfold thetaTerm
  split_ifs
  · exact le_rfl
  · gcongr
    norm_num

private lemma summable_geom_inv_eight : Summable (fun i : ℕ => (1 / 8 : ℝ) ^ i) :=
  summable_geometric_of_lt_one (by norm_num) (by norm_num)

private lemma tsum_geom_inv_eight : (∑' i : ℕ, (1 / 8 : ℝ) ^ i) = 8 / 7 := by
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

private lemma summable_thetaTerm (u : ℕ → Bool) : Summable (thetaTerm u) := by
  refine Summable.of_nonneg_of_le (thetaTerm_nonneg u) (fun i => ?_)
    (summable_geom_inv_eight.mul_left (2 / (8 : ℝ) ^ 10))
  calc
    thetaTerm u i ≤ 2 / (8 : ℝ) ^ (expSeq i) := thetaTerm_le u i
    _ ≤ 2 / (8 : ℝ) ^ (i + 10) := by
      gcongr
      · norm_num
      · exact expSeq_ge_add i
    _ = 2 / (8 : ℝ) ^ 10 * (1 / 8 : ℝ) ^ i := by
      rw [pow_add, one_div, inv_pow]
      ring

private noncomputable def thetaVal (u : ℕ → Bool) : ℝ :=
  ∑' i : ℕ, thetaTerm u i

private lemma thetaVal_mem_Ioo (u : ℕ → Bool) : thetaVal u ∈ Set.Ioo (0 : ℝ) 1 := by
  constructor
  · have h0 : 0 < thetaTerm u 0 := by
      unfold thetaTerm
      split_ifs <;> positivity
    exact lt_of_lt_of_le h0 ((summable_thetaTerm u).le_tsum 0 (fun i _ => thetaTerm_nonneg u i))
  · have hle : thetaVal u ≤ ∑' i : ℕ, (2 / (8 : ℝ) ^ 10 * (1 / 8 : ℝ) ^ i) := by
      refine (summable_thetaTerm u).tsum_le_tsum (fun i => ?_)
        (summable_geom_inv_eight.mul_left (2 / (8 : ℝ) ^ 10))
      calc
        thetaTerm u i ≤ 2 / (8 : ℝ) ^ (expSeq i) := thetaTerm_le u i
        _ ≤ 2 / (8 : ℝ) ^ (i + 10) := by
          gcongr
          · norm_num
          · exact expSeq_ge_add i
        _ = 2 / (8 : ℝ) ^ 10 * (1 / 8 : ℝ) ^ i := by
          rw [pow_add, one_div, inv_pow]
          ring
    rw [tsum_mul_left, tsum_geom_inv_eight] at hle
    linarith

private lemma thetaVal_lt_of_first_diff (u v : ℕ → Bool) (m : ℕ)
    (hpre : ∀ j < m, u j = v j) (hum : u m = false) (hvm : v m = true) :
    thetaVal u < thetaVal v := by
  have hu := (summable_thetaTerm u).sum_add_tsum_nat_add (m + 1)
  have hv := (summable_thetaTerm v).sum_add_tsum_nat_add (m + 1)
  rw [Finset.sum_range_succ] at hu hv
  have hsum : ∑ i ∈ Finset.range m, thetaTerm u i = ∑ i ∈ Finset.range m, thetaTerm v i := by
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have him : i < m := Finset.mem_range.mp hi
    unfold thetaTerm
    rw [hpre i him]
  have htu : thetaTerm u m = 1 / (8 : ℝ) ^ (expSeq m) := by
    unfold thetaTerm
    rw [hum]
    simp
  have htv : thetaTerm v m = 2 / (8 : ℝ) ^ (expSeq m) := by
    unfold thetaTerm
    rw [hvm]
    simp
  have hv_tail : 0 ≤ ∑' j : ℕ, thetaTerm v (j + (m + 1)) :=
    tsum_nonneg (fun j => thetaTerm_nonneg v _)
  have hu_summable : Summable (fun j : ℕ => thetaTerm u (j + (m + 1))) :=
    (summable_thetaTerm u).comp_injective (add_left_injective (m + 1))
  have hu_tail_le :
      (∑' j : ℕ, thetaTerm u (j + (m + 1))) ≤
        ∑' j : ℕ, (2 / (8 : ℝ) ^ (expSeq m + 2) * (1 / 8 : ℝ) ^ j) := by
    refine hu_summable.tsum_le_tsum (fun j => ?_)
      (summable_geom_inv_eight.mul_left (2 / (8 : ℝ) ^ (expSeq m + 2)))
    calc
      thetaTerm u (j + (m + 1)) ≤ 2 / (8 : ℝ) ^ (expSeq (j + (m + 1))) := thetaTerm_le u _
      _ ≤ 2 / (8 : ℝ) ^ (expSeq m + 2 + j) := by
        gcongr
        · norm_num
        · exact expSeq_add_succ_ge m j
      _ = 2 / (8 : ℝ) ^ (expSeq m + 2) * (1 / 8 : ℝ) ^ j := by
        rw [pow_add, one_div, inv_pow]
        ring
  rw [tsum_mul_left, tsum_geom_inv_eight] at hu_tail_le
  have htail_lt : (∑' j : ℕ, thetaTerm u (j + (m + 1))) < 1 / (8 : ℝ) ^ (expSeq m) := by
    have hpos : (0 : ℝ) < (8 : ℝ) ^ (expSeq m) := by positivity
    have hpow : (8 : ℝ) ^ (expSeq m + 2) = 64 * (8 : ℝ) ^ (expSeq m) := by
      rw [pow_add]
      ring
    have hstrict : 2 / (8 : ℝ) ^ (expSeq m + 2) * (8 / 7 : ℝ) < 1 / (8 : ℝ) ^ (expSeq m) := by
      rw [hpow]
      have h1 : (2 / (64 * (8 : ℝ) ^ (expSeq m))) * (8 / 7) =
          (1 / 28 : ℝ) / (8 : ℝ) ^ (expSeq m) := by ring
      rw [h1]
      gcongr
      norm_num
    exact lt_of_le_of_lt hu_tail_le hstrict
  have h21 : 2 / (8 : ℝ) ^ (expSeq m) = 1 / (8 : ℝ) ^ (expSeq m) + 1 / (8 : ℝ) ^ (expSeq m) := by
    ring
  change (∑' i : ℕ, thetaTerm u i) < (∑' i : ℕ, thetaTerm v i)
  linarith [hu, hv, hsum, htu, htv, hv_tail, htail_lt, h21]

private lemma thetaVal_injective : Function.Injective thetaVal := by
  intro u v huv
  by_contra hne
  have hex : ∃ i : ℕ, u i ≠ v i := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  classical
  let m := Nat.find hex
  have hm : u m ≠ v m := Nat.find_spec hex
  have hpre : ∀ j < m, u j = v j := by
    intro j hj
    by_contra hjne
    exact Nat.find_min hex hj hjne
  cases hum : u m <;> cases hvm : v m
  · exact hm (by rw [hum, hvm])
  · exact ne_of_lt (thetaVal_lt_of_first_diff u v m hpre hum hvm) huv
  · exact ne_of_gt (thetaVal_lt_of_first_diff v u m (fun j hj => (hpre j hj).symm) hvm hum) huv
  · exact hm (by rw [hum, hvm])

private def blockM (k : ℕ) : ℕ :=
  20 * 8 ^ k

private lemma log_eight_block (k n : ℕ) (hn1 : 5 * blockM k ≤ n) (hn2 : n < 6 * blockM k) :
    Nat.log 8 (n / 100) = k := by
  unfold blockM at hn1 hn2
  have hlo : 8 ^ k ≤ n / 100 := by
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    linarith
  have hhi : n / 100 < 8 ^ (k + 1) := by
    apply Nat.div_lt_of_lt_mul
    have hpow : 8 ^ (k + 1) = 8 ^ k * 8 := pow_succ 8 k
    linarith
  have hne : n / 100 ≠ 0 := by
    have hpos : 0 < 8 ^ k := by positivity
    omega
  exact (Nat.log_eq_iff (Or.inr ⟨by norm_num, hne⟩)).mpr ⟨hlo, hhi⟩

private noncomputable def thetaTrunc (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (Nat.log 2 k),
    (if Nat.testBit (k - 2 ^ Nat.log 2 k) i then (2 : ℝ) else 1) / (8 : ℝ) ^ (expSeq i)

private noncomputable def digit (n : ℕ) : ℕ :=
  if n = 0 then 1
  else
    let k := Nat.log 8 (n / 100)
    if 1 ≤ k ∧ 5 * blockM k ≤ n ∧ n < 6 * blockM k then
      ⌊64 * Int.fract ((n : ℝ) * thetaTrunc k)⌋₊
    else 0

private lemma digit_le_63 (n : ℕ) : digit n ≤ 63 := by
  unfold digit
  dsimp only
  split_ifs
  · norm_num
  · have hlt : ⌊64 * Int.fract ((n : ℝ) * thetaTrunc (Nat.log 8 (n / 100)))⌋₊ < 64 := by
      apply (Nat.floor_lt (by have := Int.fract_nonneg ((n : ℝ) * thetaTrunc (Nat.log 8 (n / 100))); positivity)).mpr
      have hf : Int.fract ((n : ℝ) * thetaTrunc (Nat.log 8 (n / 100))) < 1 :=
        Int.fract_lt_one _
      linarith
    omega
  · norm_num

private lemma digit_eq_on_block (k n : ℕ) (hk : 1 ≤ k)
    (hn1 : 5 * blockM k ≤ n) (hn2 : n < 6 * blockM k) :
    digit n = ⌊64 * Int.fract ((n : ℝ) * thetaTrunc k)⌋₊ := by
  have hn0 : n ≠ 0 := by
    unfold blockM at hn1
    have h8 : 8 ≤ 8 ^ k := by
      calc
        8 = 8 ^ 1 := by norm_num
        _ ≤ 8 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    omega
  have hlog : Nat.log 8 (n / 100) = k := log_eight_block k n hn1 hn2
  unfold digit
  simp only [hn0, ↓reduceIte, hlog, hk, hn1, hn2, and_self]

private noncomputable def xiTerm (n : ℕ) : ℝ :=
  (digit n : ℝ) / (64 : ℝ) ^ (n + 1)

private lemma xiTerm_nonneg (n : ℕ) : 0 ≤ xiTerm n := by
  unfold xiTerm
  positivity

private lemma summable_geom_inv_64 : Summable (fun n : ℕ => (1 / 64 : ℝ) ^ n) :=
  summable_geometric_of_lt_one (by norm_num) (by norm_num)

private lemma tsum_geom_inv_64 : (∑' n : ℕ, (1 / 64 : ℝ) ^ n) = 64 / 63 := by
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

private lemma summable_xiTerm : Summable xiTerm := by
  refine Summable.of_nonneg_of_le xiTerm_nonneg (fun n => ?_)
    (summable_geom_inv_64.mul_left (63 / 64 : ℝ))
  have hd : (digit n : ℝ) ≤ 63 := by exact_mod_cast digit_le_63 n
  unfold xiTerm
  calc
    (digit n : ℝ) / (64 : ℝ) ^ (n + 1) ≤ 63 / (64 : ℝ) ^ (n + 1) := by gcongr
    _ = (63 / 64 : ℝ) * (1 / 64 : ℝ) ^ n := by
      rw [pow_succ, one_div, inv_pow]
      ring

private noncomputable def xiVal : ℝ :=
  ∑' n : ℕ, xiTerm n

private lemma xiVal_ne_zero : xiVal ≠ 0 := by
  have h0 : (0 : ℝ) < xiTerm 0 := by
    unfold xiTerm digit
    norm_num
  have hpos : 0 < xiVal :=
    lt_of_lt_of_le h0 (summable_xiTerm.le_tsum 0 (fun n _ => xiTerm_nonneg n))
  exact ne_of_gt hpos

private def prefixCode (u : ℕ → Bool) (L : ℕ) : ℕ :=
  ∑ i ∈ Finset.range L, if u i then 2 ^ i else 0

private lemma prefixCode_lt (u : ℕ → Bool) (L : ℕ) : prefixCode u L < 2 ^ L := by
  induction L with
  | zero =>
    unfold prefixCode
    simp
  | succ L ih =>
    unfold prefixCode at ih ⊢
    rw [Finset.sum_range_succ]
    have hterm : (if u L then 2 ^ L else 0) ≤ 2 ^ L := by split_ifs <;> omega
    have hpow : 2 ^ (L + 1) = 2 ^ L * 2 := pow_succ 2 L
    omega

private lemma testBit_prefixCode (u : ℕ → Bool) (L : ℕ) :
    ∀ i < L, Nat.testBit (prefixCode u L) i = u i := by
  induction L with
  | zero =>
    intro i hi
    omega
  | succ L ih =>
    intro i hi
    have hsplit : prefixCode u (L + 1) = prefixCode u L + if u L then 2 ^ L else 0 := by
      unfold prefixCode
      rw [Finset.sum_range_succ]
    rw [hsplit]
    by_cases hEq : i = L
    · subst hEq
      have hlt : prefixCode u i < 2 ^ i := prefixCode_lt u i
      rw [Nat.testBit_eq_decide_div_mod_eq]
      cases hu : u i
      · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        rw [Nat.div_eq_of_lt hlt]
        simp
      · simp only [↓reduceIte]
        rw [Nat.add_div_right _ (by positivity), Nat.div_eq_of_lt hlt]
        simp
    · have hiL : i < L := by omega
      cases hu : u L
      · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        exact ih i hiL
      · simp only [↓reduceIte]
        rw [Nat.testBit_eq_decide_div_mod_eq, ← ih i hiL, Nat.testBit_eq_decide_div_mod_eq]
        have hpow : 2 ^ L = 2 ^ i * (2 * 2 ^ (L - i - 1)) := by
          have hexp : L = i + (1 + (L - i - 1)) := by omega
          conv_lhs => rw [hexp]
          rw [pow_add, pow_add, pow_one]
        rw [hpow, Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left]

private lemma thetaTrunc_block (u : ℕ → Bool) (L : ℕ) :
    let k := 2 ^ L + prefixCode u L
    1 ≤ k ∧ k < 2 ^ (L + 1) ∧ thetaTrunc k = ∑ i ∈ Finset.range L, thetaTerm u i := by
  intro k
  have hpc : prefixCode u L < 2 ^ L := prefixCode_lt u L
  have h1 : 1 ≤ k := by
    have : 1 ≤ 2 ^ L := Nat.one_le_pow _ _ (by norm_num)
    omega
  have hlt : k < 2 ^ (L + 1) := by
    have hpow : 2 ^ (L + 1) = 2 ^ L * 2 := pow_succ 2 L
    omega
  have hlog : Nat.log 2 k = L := by
    refine (Nat.log_eq_iff (Or.inr ⟨by norm_num, by omega⟩)).mpr ⟨?_, hlt⟩
    omega
  refine ⟨h1, hlt, ?_⟩
  unfold thetaTrunc
  rw [hlog]
  have hsub : k - 2 ^ L = prefixCode u L := by omega
  rw [hsub]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  unfold thetaTerm
  rw [testBit_prefixCode u L i (Finset.mem_range.mp hi)]

private lemma thetaVal_sub_thetaTrunc_bounds (u : ℕ → Bool) (L : ℕ) :
    let k := 2 ^ L + prefixCode u L
    0 ≤ thetaVal u - thetaTrunc k ∧ thetaVal u - thetaTrunc k ≤ 4 / (8 : ℝ) ^ (expSeq L) := by
  intro k
  have htr := (thetaTrunc_block u L).2.2
  have hsplit := (summable_thetaTerm u).sum_add_tsum_nat_add L
  have hdiff : thetaVal u - thetaTrunc k = ∑' j : ℕ, thetaTerm u (j + L) := by
    change (∑' i : ℕ, thetaTerm u i) - thetaTrunc k = _
    rw [htr]
    linarith
  rw [hdiff]
  constructor
  · exact tsum_nonneg (fun j => thetaTerm_nonneg u _)
  · have hsum_tail : Summable (fun j : ℕ => thetaTerm u (j + L)) :=
      (summable_thetaTerm u).comp_injective (add_left_injective L)
    have hle :
        (∑' j : ℕ, thetaTerm u (j + L)) ≤
          ∑' j : ℕ, (2 / (8 : ℝ) ^ (expSeq L) * (1 / 8 : ℝ) ^ j) := by
      refine hsum_tail.tsum_le_tsum (fun j => ?_)
        (summable_geom_inv_eight.mul_left (2 / (8 : ℝ) ^ (expSeq L)))
      calc
        thetaTerm u (j + L) ≤ 2 / (8 : ℝ) ^ (expSeq (j + L)) := thetaTerm_le u _
        _ ≤ 2 / (8 : ℝ) ^ (expSeq L + j) := by
          gcongr
          · norm_num
          · have hcomm : L + j = j + L := by omega
            rw [← hcomm]
            exact expSeq_add_ge L j
        _ = 2 / (8 : ℝ) ^ (expSeq L) * (1 / 8 : ℝ) ^ j := by
          rw [pow_add, one_div, inv_pow]
          ring
    rw [tsum_mul_left, tsum_geom_inv_eight] at hle
    have hpos : (0 : ℝ) < (8 : ℝ) ^ (expSeq L) := by positivity
    have h4 : 2 / (8 : ℝ) ^ (expSeq L) * (8 / 7 : ℝ) ≤ 4 / (8 : ℝ) ^ (expSeq L) := by
      have h1 : 2 / (8 : ℝ) ^ (expSeq L) * (8 / 7 : ℝ) = (16 / 7 : ℝ) / (8 : ℝ) ^ (expSeq L) := by
        ring
      rw [h1]
      gcongr
      norm_num
    exact le_trans hle h4

private lemma xiVal_mul_pow_split (n : ℕ) :
    ∃ (A : ℕ) (R : ℝ), 0 ≤ R ∧ R ≤ 1 / 64 ∧
      xiVal * (64 : ℝ) ^ n = (A : ℝ) + (digit n : ℝ) / 64 + R := by
  have hsplit := summable_xiTerm.sum_add_tsum_nat_add n
  have htail_sum : Summable (fun j : ℕ => xiTerm (j + n)) :=
    summable_xiTerm.comp_injective (add_left_injective n)
  let A : ℕ := ∑ r ∈ Finset.range n, digit r * 64 ^ (n - 1 - r)
  have hhead : (∑ r ∈ Finset.range n, xiTerm r) * (64 : ℝ) ^ n = (A : ℝ) := by
    rw [Finset.sum_mul]
    simp only [A, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    refine Finset.sum_congr rfl (fun r hr => ?_)
    have hrn : r < n := Finset.mem_range.mp hr
    unfold xiTerm
    have hexp : n = (n - 1 - r) + (r + 1) := by omega
    have h64 : (64 : ℝ) ^ n = (64 : ℝ) ^ (n - 1 - r) * (64 : ℝ) ^ (r + 1) := by
      rw [← pow_add, ← hexp]
    rw [h64]
    field_simp
  have htail_mul :
      (∑' j : ℕ, xiTerm (j + n)) * (64 : ℝ) ^ n =
        ∑' j : ℕ, (digit (j + n) : ℝ) / (64 : ℝ) ^ (j + 1) := by
    rw [← tsum_mul_right]
    refine tsum_congr (fun j => ?_)
    unfold xiTerm
    have hexp : j + n + 1 = (j + 1) + n := by omega
    rw [hexp, pow_add]
    field_simp
  have hshifted_sum : Summable (fun j : ℕ => (digit (j + n) : ℝ) / (64 : ℝ) ^ (j + 1)) := by
    have hmul := htail_sum.mul_right ((64 : ℝ) ^ n)
    refine hmul.congr (fun j => ?_)
    unfold xiTerm
    have hexp : j + n + 1 = (j + 1) + n := by omega
    rw [hexp, pow_add]
    field_simp
  have hpeel := hshifted_sum.tsum_eq_zero_add
  let R : ℝ := ∑' j : ℕ, (digit (j + 1 + n) : ℝ) / (64 : ℝ) ^ (j + 1 + 1)
  have hR_nonneg : 0 ≤ R := tsum_nonneg (fun j => by positivity)
  have hR_summable : Summable (fun j : ℕ => (digit (j + 1 + n) : ℝ) / (64 : ℝ) ^ (j + 1 + 1)) :=
    hshifted_sum.comp_injective (add_left_injective 1)
  have hR_le : R ≤ 1 / 64 := by
    have hle : R ≤ ∑' j : ℕ, ((63 / (64 : ℝ) ^ 2) * (1 / 64 : ℝ) ^ j) := by
      refine hR_summable.tsum_le_tsum (fun j => ?_)
        (summable_geom_inv_64.mul_left (63 / (64 : ℝ) ^ 2))
      have hd : (digit (j + 1 + n) : ℝ) ≤ 63 := by exact_mod_cast digit_le_63 _
      calc
        (digit (j + 1 + n) : ℝ) / (64 : ℝ) ^ (j + 1 + 1) ≤ 63 / (64 : ℝ) ^ (j + 2) := by
          gcongr
        _ = (63 / (64 : ℝ) ^ 2) * (1 / 64 : ℝ) ^ j := by
          rw [pow_add, one_div, inv_pow]
          ring
    rw [tsum_mul_left, tsum_geom_inv_64] at hle
    linarith
  refine ⟨A, R, hR_nonneg, hR_le, ?_⟩
  have hxi : xiVal * (64 : ℝ) ^ n =
      (∑ r ∈ Finset.range n, xiTerm r) * (64 : ℝ) ^ n +
        (∑' j : ℕ, xiTerm (j + n)) * (64 : ℝ) ^ n := by
    change (∑' r : ℕ, xiTerm r) * (64 : ℝ) ^ n = _
    rw [← hsplit, add_mul]
  rw [hxi, hhead, htail_mul, hpeel]
  simp only [zero_add, pow_one, R]
  ring

private lemma fract_not_mem_Icc_of_int_add {y δ : ℝ} {Z : ℤ}
    (hy : y = (Z : ℝ) + δ) (hlo : -(1 / 20 : ℝ) < δ) (hhi : δ < 1 / 20) :
    Int.fract y ∉ Set.Icc (1 / 20 : ℝ) (19 / 20) := by
  rw [hy, Int.fract_intCast_add]
  intro hmem
  by_cases h0 : 0 ≤ δ
  · have hf : Int.fract δ = δ := Int.fract_eq_self.mpr ⟨h0, by linarith⟩
    rw [hf] at hmem
    linarith [hmem.1]
  · have hf : Int.fract δ = δ + 1 := by
      rw [← Int.fract_add_one δ]
      exact Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
    rw [hf] at hmem
    linarith [hmem.2]

private lemma fract_not_mem_on_block (u : ℕ → Bool) (L n : ℕ)
    (hn1 : 5 * blockM (2 ^ L + prefixCode u L) ≤ n)
    (hn2 : n < 6 * blockM (2 ^ L + prefixCode u L)) :
    Int.fract (xiVal * (64 : ℝ) ^ n - (n : ℝ) * thetaVal u) ∉
      Set.Icc (1 / 20 : ℝ) (19 / 20) := by
  set k := 2 ^ L + prefixCode u L with hk_def
  obtain ⟨hk1, hklt, _⟩ := thetaTrunc_block u L
  obtain ⟨htail0, htail_le⟩ := thetaVal_sub_thetaTrunc_bounds u L
  obtain ⟨A, R, hR0, hR_le, hxi⟩ := xiVal_mul_pow_split n
  have hdig : digit n = ⌊64 * Int.fract ((n : ℝ) * thetaTrunc k)⌋₊ :=
    digit_eq_on_block k n hk1 hn1 hn2
  have hq_nonneg : 0 ≤ 64 * Int.fract ((n : ℝ) * thetaTrunc k) := by
    have := Int.fract_nonneg ((n : ℝ) * thetaTrunc k)
    positivity
  have hdig_le : (digit n : ℝ) ≤ 64 * Int.fract ((n : ℝ) * thetaTrunc k) := by
    rw [hdig]
    exact Nat.floor_le hq_nonneg
  have hdig_gt : 64 * Int.fract ((n : ℝ) * thetaTrunc k) < (digit n : ℝ) + 1 := by
    rw [hdig]
    exact Nat.lt_floor_add_one _
  have hquant_le : (digit n : ℝ) / 64 - Int.fract ((n : ℝ) * thetaTrunc k) ≤ 0 := by linarith
  have hquant_gt : -(1 / 64 : ℝ) < (digit n : ℝ) / 64 - Int.fract ((n : ℝ) * thetaTrunc k) := by
    linarith
  have hk_le_exp : k + 6 ≤ expSeq L := by
    have h24 : 2 ^ (L + 1) ≤ 4 ^ (L + 1) := Nat.pow_le_pow_left (by norm_num) (L + 1)
    unfold expSeq
    omega
  have hn_le : (n : ℝ) ≤ 120 * (8 : ℝ) ^ k := by
    have hn_nat : n ≤ 120 * 8 ^ k := by
      unfold blockM at hn2
      omega
    exact_mod_cast hn_nat
  have hntail_nonneg : 0 ≤ (n : ℝ) * (thetaVal u - thetaTrunc k) := by positivity
  have hntail_lt : (n : ℝ) * (thetaVal u - thetaTrunc k) < 1 / 100 := by
    have hpow_le : (8 : ℝ) ^ (k + 6) ≤ (8 : ℝ) ^ (expSeq L) := by
      exact pow_le_pow_right₀ (by norm_num) hk_le_exp
    have hstep1 :
        (n : ℝ) * (thetaVal u - thetaTrunc k) ≤
          (120 * (8 : ℝ) ^ k) * (4 / (8 : ℝ) ^ (expSeq L)) := by
      gcongr
    have hstep2 :
        (120 * (8 : ℝ) ^ k) * (4 / (8 : ℝ) ^ (expSeq L)) ≤
          (120 * (8 : ℝ) ^ k) * (4 / (8 : ℝ) ^ (k + 6)) := by
      gcongr
    have hstep3 : (120 * (8 : ℝ) ^ k) * (4 / (8 : ℝ) ^ (k + 6)) = 480 / (8 : ℝ) ^ 6 := by
      rw [pow_add]
      have h8k : (8 : ℝ) ^ k ≠ 0 := by positivity
      field_simp
      ring
    linarith [hstep1, hstep2, hstep3, (by norm_num : (480 : ℝ) / (8 : ℝ) ^ 6 < 1 / 100)]
  set Z : ℤ := (A : ℤ) - ⌊(n : ℝ) * thetaTrunc k⌋
  set δ : ℝ :=
    ((digit n : ℝ) / 64 - Int.fract ((n : ℝ) * thetaTrunc k)) + R -
      (n : ℝ) * (thetaVal u - thetaTrunc k)
  have hy : xiVal * (64 : ℝ) ^ n - (n : ℝ) * thetaVal u = (Z : ℝ) + δ := by
    have hfl : (⌊(n : ℝ) * thetaTrunc k⌋ : ℝ) + Int.fract ((n : ℝ) * thetaTrunc k) =
        (n : ℝ) * thetaTrunc k := Int.floor_add_fract _
    simp only [Z, δ, Int.cast_sub, Int.cast_natCast]
    rw [hxi]
    linarith
  have hδ_lo : -(1 / 20 : ℝ) < δ := by
    dsimp only [δ]
    linarith
  have hδ_hi : δ < 1 / 20 := by
    dsimp only [δ]
    linarith
  exact fract_not_mem_Icc_of_int_add hy hδ_lo hδ_hi

private lemma not_isEquidistributedModuloOne_thetaVal (u : ℕ → Bool) :
    ¬ IsEquidistributedModuloOne (fun n : ℕ => xiVal * (64 : ℝ) ^ n - (n : ℝ) * thetaVal u) := by
  intro heq
  change ∀ c d : ℝ, c ≤ d → Set.Icc c d ⊆ Set.Icc (0 : ℝ) 1 →
    Filter.atTop.Tendsto
      (fun n : ℕ =>
        (((Finset.range n).filter fun m : ℕ =>
          Int.fract (xiVal * (64 : ℝ) ^ m - (m : ℝ) * thetaVal u) ∈ Set.Icc c d).card : ℝ) /
          (n : ℝ))
      (nhds ((d - c) / (1 - 0))) at heq
  have htend :=
    heq (1 / 20) (19 / 20) (by norm_num) (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  obtain ⟨N0, hN0⟩ := Metric.tendsto_atTop.mp htend (1 / 30) (by norm_num)
  set k := 2 ^ N0 + prefixCode u N0
  set N := 6 * blockM k
  have hN_ge : N0 ≤ N := by
    have h1 : N0 ≤ 2 ^ N0 := Nat.lt_two_pow_self.le
    have h2 : 2 ^ N0 ≤ k := Nat.le_add_right _ _
    have h3 : k ≤ 8 ^ k := by
      calc
        k ≤ 2 ^ k := Nat.lt_two_pow_self.le
        _ ≤ 8 ^ k := Nat.pow_le_pow_left (by norm_num) k
    have h4 : 8 ^ k ≤ N := by
      change 8 ^ k ≤ 6 * (20 * 8 ^ k)
      omega
    omega
  have hdist := hN0 N hN_ge
  rw [Real.dist_eq, abs_lt] at hdist
  have hsub :
      ((Finset.range N).filter fun m : ℕ =>
        Int.fract (xiVal * (64 : ℝ) ^ m - (m : ℝ) * thetaVal u) ∈
          Set.Icc (1 / 20 : ℝ) (19 / 20)) ⊆
        Finset.range (5 * blockM k) := by
    intro m hm
    rw [Finset.mem_filter, Finset.mem_range] at hm
    rw [Finset.mem_range]
    by_contra hge
    push Not at hge
    exact fract_not_mem_on_block u N0 m hge hm.1 hm.2
  have hcard :
      (((Finset.range N).filter fun m : ℕ =>
        Int.fract (xiVal * (64 : ℝ) ^ m - (m : ℝ) * thetaVal u) ∈
          Set.Icc (1 / 20 : ℝ) (19 / 20)).card : ℝ) ≤ (5 * blockM k : ℝ) := by
    have hnat := Finset.card_le_card hsub
    rw [Finset.card_range] at hnat
    exact_mod_cast hnat
  have hM_pos : (0 : ℝ) < (blockM k : ℝ) := by
    unfold blockM
    positivity
  have hfreq_le :
      (((Finset.range N).filter fun m : ℕ =>
        Int.fract (xiVal * (64 : ℝ) ^ m - (m : ℝ) * thetaVal u) ∈
          Set.Icc (1 / 20 : ℝ) (19 / 20)).card : ℝ) / (N : ℝ) ≤ 5 / 6 := by
    have hN_cast : (N : ℝ) = 6 * (blockM k : ℝ) := by
      simp only [N, Nat.cast_mul, Nat.cast_ofNat]
    rw [hN_cast]
    have h56 : (5 * (blockM k : ℝ)) / (6 * (blockM k : ℝ)) = 5 / 6 := by
      field_simp
    calc
      (((Finset.range N).filter fun m : ℕ =>
        Int.fract (xiVal * (64 : ℝ) ^ m - (m : ℝ) * thetaVal u) ∈
          Set.Icc (1 / 20 : ℝ) (19 / 20)).card : ℝ) / (6 * (blockM k : ℝ))
          ≤ (5 * (blockM k : ℝ)) / (6 * (blockM k : ℝ)) := by
            gcongr
      _ = 5 / 6 := h56
  linarith [hdist.1, hfreq_le]

theorem spectrum_xi_alpha_pow_countable :
    ¬ ∀ (ξ : ℝ), ξ ≠ 0 → ∀ (α : ℝ), 1 < α → (Spectrum (fun n => ξ * α ^ n)).Countable := by
  intro hall
  have hspec : (Spectrum (fun n => xiVal * (64 : ℝ) ^ n)).Countable :=
    hall xiVal xiVal_ne_zero 64 (by norm_num)
  have hsub :
      Set.range thetaVal ⊆
        Spectrum (fun n => xiVal * (64 : ℝ) ^ n) ∪ Set.range ((↑) : ℚ → ℝ) := by
    rintro x ⟨u, rfl⟩
    by_cases hrat : thetaVal u ∈ Set.range ((↑) : ℚ → ℝ)
    · exact Or.inr hrat
    · refine Or.inl ⟨thetaVal_mem_Ioo u, hrat, not_isEquidistributedModuloOne_thetaVal u⟩
  have hrange_countable : (Set.range thetaVal).Countable :=
    (hspec.union (Set.countable_range ((↑) : ℚ → ℝ))).mono hsub
  have : Countable (Set.range thetaVal) := hrange_countable.to_subtype
  have : Countable (ℕ → Bool) :=
    Countable.of_equiv (Set.range thetaVal) (Equiv.ofInjective thetaVal thetaVal_injective).symm
  obtain ⟨f, hf⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨n, hn⟩ := hf (fun k => !(f k k))
  have hnn : f n n = !(f n n) := congrFun hn n
  cases h : f n n <;> simp [h] at hnn

end OpenProofs.Bugeaud04
