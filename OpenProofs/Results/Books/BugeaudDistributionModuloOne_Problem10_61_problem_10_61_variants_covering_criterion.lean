import FormalConjectures.Books.BugeaudDistributionModuloOne.Problem10_61

/-!
# `Bugeaud61.problem_10_61.variants.covering_criterion`

Upstream: `Bugeaud61.problem_10_61.variants.covering_criterion` (category research solved), `FormalConjectures/Books/BugeaudDistributionModuloOne/Problem10_61.lean` line 116.
Proof idea: Following Stephan (2026, Theorem C(i)), let $\beta = a - \alpha$ be the Galois
conjugate of $\alpha$ with $\rho = |\beta| \in (0, 1)$. By induction, the traces
$(\alpha - 1)\alpha^m + (\beta - 1)\beta^m$ are integers for every $m \ge 0$. Splitting the
series for $\xi = (\alpha - 1)\sum_{k \ge 0} d_k \alpha^{-(k+1)}$ at index $n + 1$ and
subtracting an integer trace combination shows that $\operatorname{fract}(\xi \alpha^{n+1}) =
\operatorname{fract}(T_1(n) + T_2(n))$, where $T_1(n)$ is a forward tail in powers of $\alpha^{-1}$
and $T_2(n)$ is a backward window in powers of $\beta$. Truncating $T_1(n)$ and $T_2(n)$ at depths
$L_1, L_2$ approximates $T_1(n) + T_2(n)$ within $\delta = \alpha^{-L_1} + C \rho^{L_2}$ by one
of $2^{L_1 + L_2}$ values $S_1(u) + S_2(v)$, confining every $\operatorname{fract}(\xi \alpha^{n+1})$
to a finite union $K$ of closed intervals of total Lebesgue measure at most
$6 \cdot 2^{L_1 + L_2} \delta$. Choosing $L_1 = \lceil t / \log \alpha \rceil$ and
$L_2 = \lceil t / \log \rho^{-1} \rceil$ with $t$ large and using $A(\alpha, \rho) < 1$ makes
$\delta < 1/2$ and $\operatorname{vol}(K) < 1$. Thus $(0, 1) \setminus K$ is nonempty and open,
yielding a closed subinterval $[c, d] \subseteq [0, 1]$ with $c < d$ that the fractional-part
orbit avoids completely, contradicting equidistribution modulo one.
-/

open scoped Topology
open Bugeaud61

namespace OpenProofs.Bugeaud61

private def boolDigit (b : Bool) : ℝ :=
  if b then 1 else 0

private lemma boolDigit_nonneg (b : Bool) : 0 ≤ boolDigit b := by
  cases b <;> norm_num [boolDigit]

private lemma boolDigit_le_one (b : Bool) : boolDigit b ≤ 1 := by
  cases b <;> norm_num [boolDigit]

private lemma trace_int {a b : ℤ} {α : ℝ} (hroot : α ^ 2 = a * α + b) (m : ℕ) :
    ∃ z : ℤ, (α - 1) * α ^ m + (((a : ℝ) - α) - 1) * ((a : ℝ) - α) ^ m = (z : ℝ) := by
  set β : ℝ := (a : ℝ) - α
  have hβroot : β ^ 2 = (a : ℝ) * β + (b : ℝ) := by
    dsimp [β]
    nlinarith [hroot]
  have hpair : ∀ k : ℕ,
      (∃ z : ℤ, (α - 1) * α ^ k + (β - 1) * β ^ k = (z : ℝ)) ∧
      (∃ z : ℤ, (α - 1) * α ^ (k + 1) + (β - 1) * β ^ (k + 1) = (z : ℝ)) := by
    intro k
    induction k with
    | zero =>
      refine ⟨⟨a - 2, ?_⟩, ⟨a ^ 2 + 2 * b - a, ?_⟩⟩
      · push_cast
        dsimp [β]
        ring
      · push_cast
        have hsum : α + β = (a : ℝ) := by dsimp [β]; ring
        calc (α - 1) * α ^ 1 + (β - 1) * β ^ 1
            = (α ^ 2 + β ^ 2) - (α + β) := by ring
          _ = ((a : ℝ) * α + (b : ℝ) + ((a : ℝ) * β + (b : ℝ))) - (α + β) := by
              rw [hroot, hβroot]
          _ = (a : ℝ) * (α + β) + 2 * (b : ℝ) - (α + β) := by ring
          _ = (a : ℝ) ^ 2 + 2 * (b : ℝ) - (a : ℝ) := by rw [hsum]; ring
    | succ k ih =>
      rcases ih with ⟨⟨z₀, hz₀⟩, ⟨z₁, hz₁⟩⟩
      refine ⟨⟨z₁, hz₁⟩, ⟨a * z₁ + b * z₀, ?_⟩⟩
      push_cast
      have hrec :
          (α - 1) * α ^ (k + 2) + (β - 1) * β ^ (k + 2) =
          (a : ℝ) * ((α - 1) * α ^ (k + 1) + (β - 1) * β ^ (k + 1)) +
          (b : ℝ) * ((α - 1) * α ^ k + (β - 1) * β ^ k) := by
        have hα2 : α ^ (k + 2) = α ^ 2 * α ^ k := by ring
        have hβ2 : β ^ (k + 2) = β ^ 2 * β ^ k := by ring
        rw [hα2, hβ2, hroot, hβroot]
        ring
      rw [hrec, hz₁, hz₀]
  exact (hpair m).1

private lemma summable_digit_inv_pow {α : ℝ} (hα : 1 < α) (ε : ℕ → Bool) :
    Summable fun k : ℕ => boolDigit (ε k) * α⁻¹ ^ (k + 1) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hinv_nonneg : 0 ≤ α⁻¹ := inv_nonneg.mpr hα0.le
  have hinv_lt : α⁻¹ < 1 := inv_lt_one_of_one_lt₀ hα
  have hgeom : Summable fun k : ℕ => α⁻¹ ^ (k + 1) := by
    have h1 : Summable fun k : ℕ => α⁻¹ * α⁻¹ ^ k :=
      (summable_geometric_of_lt_one hinv_nonneg hinv_lt).mul_left α⁻¹
    exact h1.congr fun k => by rw [pow_succ']
  refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) hgeom
  · exact mul_nonneg (boolDigit_nonneg _) (pow_nonneg hinv_nonneg _)
  · calc boolDigit (ε k) * α⁻¹ ^ (k + 1)
        ≤ 1 * α⁻¹ ^ (k + 1) :=
          mul_le_mul_of_nonneg_right (boolDigit_le_one _) (pow_nonneg hinv_nonneg _)
      _ = α⁻¹ ^ (k + 1) := one_mul _

private lemma fract_orbit_decomp {a b : ℤ} {α : ℝ}
    (hroot : α ^ 2 = a * α + b) (hα : 1 < α) (ε : ℕ → Bool) (n : ℕ) :
    Int.fract (((α - 1) * ∑' k : ℕ, boolDigit (ε k) * α⁻¹ ^ (k + 1)) * α ^ (n + 1)) =
    Int.fract
      (((α - 1) * ∑' j : ℕ, boolDigit (ε (j + (n + 1))) * α⁻¹ ^ (j + 1)) +
       ((1 - ((a : ℝ) - α)) *
         ∑ k ∈ Finset.range (n + 1), boolDigit (ε k) * ((a : ℝ) - α) ^ (n - k))) := by
  set β : ℝ := (a : ℝ) - α
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hαne : α ≠ 0 := hα0.ne'
  have hsum := summable_digit_inv_pow hα ε
  have hsplit :
      (∑' k : ℕ, boolDigit (ε k) * α⁻¹ ^ (k + 1)) =
      (∑ k ∈ Finset.range (n + 1), boolDigit (ε k) * α⁻¹ ^ (k + 1)) +
      (∑' j : ℕ, boolDigit (ε (j + (n + 1))) * α⁻¹ ^ (j + (n + 1) + 1)) :=
    (hsum.sum_add_tsum_nat_add (n + 1)).symm
  have htail :
      (∑' j : ℕ, boolDigit (ε (j + (n + 1))) * α⁻¹ ^ (j + (n + 1) + 1)) * α ^ (n + 1) =
      ∑' j : ℕ, boolDigit (ε (j + (n + 1))) * α⁻¹ ^ (j + 1) := by
    rw [← tsum_mul_right]
    refine tsum_congr fun j => ?_
    have hpow : α⁻¹ ^ (j + (n + 1) + 1) * α ^ (n + 1) = α⁻¹ ^ (j + 1) := by
      have hexp : j + (n + 1) + 1 = (j + 1) + (n + 1) := by omega
      rw [hexp, pow_add, mul_assoc, ← mul_pow, inv_mul_cancel₀ hαne, one_pow, mul_one]
    rw [mul_assoc, hpow]
  have hhead :
      (α - 1) * (∑ k ∈ Finset.range (n + 1), boolDigit (ε k) * α⁻¹ ^ (k + 1)) * α ^ (n + 1) =
      ∑ k ∈ Finset.range (n + 1), boolDigit (ε k) * ((α - 1) * α ^ (n - k)) := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hpow : α⁻¹ ^ (k + 1) * α ^ (n + 1) = α ^ (n - k) := by
      have hexp : n + 1 = (k + 1) + (n - k) := by omega
      rw [hexp, pow_add α (k + 1) (n - k), ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hαne,
        one_pow, one_mul]
    calc (α - 1) * (boolDigit (ε k) * α⁻¹ ^ (k + 1)) * α ^ (n + 1)
        = boolDigit (ε k) * ((α - 1) * (α⁻¹ ^ (k + 1) * α ^ (n + 1))) := by ring
      _ = boolDigit (ε k) * ((α - 1) * α ^ (n - k)) := by rw [hpow]
  have htrace_sum :
      ∃ Z : ℤ,
        ∑ k ∈ Finset.range (n + 1),
          boolDigit (ε k) * ((α - 1) * α ^ (n - k) + (β - 1) * β ^ (n - k)) = (Z : ℝ) := by
    classical
    choose z hz using fun m : ℕ => trace_int hroot m
    refine ⟨∑ k ∈ Finset.range (n + 1), (if ε k then (1 : ℤ) else 0) * z (n - k), ?_⟩
    push_cast
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← hz (n - k)]
    rfl
  rcases htrace_sum with ⟨Z, hZ⟩
  have hdecomp :
      ((α - 1) * ∑' k : ℕ, boolDigit (ε k) * α⁻¹ ^ (k + 1)) * α ^ (n + 1) =
      (((α - 1) * ∑' j : ℕ, boolDigit (ε (j + (n + 1))) * α⁻¹ ^ (j + 1)) +
       ((1 - β) * ∑ k ∈ Finset.range (n + 1), boolDigit (ε k) * β ^ (n - k))) + (Z : ℝ) := by
    have hhead_split :
        ∑ k ∈ Finset.range (n + 1), boolDigit (ε k) * ((α - 1) * α ^ (n - k)) =
        (1 - β) * (∑ k ∈ Finset.range (n + 1), boolDigit (ε k) * β ^ (n - k)) + (Z : ℝ) := by
      rw [← hZ, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    calc ((α - 1) * ∑' k : ℕ, boolDigit (ε k) * α⁻¹ ^ (k + 1)) * α ^ (n + 1)
        = (α - 1) * ((∑ k ∈ Finset.range (n + 1), boolDigit (ε k) * α⁻¹ ^ (k + 1)) +
            (∑' j : ℕ, boolDigit (ε (j + (n + 1))) * α⁻¹ ^ (j + (n + 1) + 1))) * α ^ (n + 1) := by
          rw [hsplit]
      _ = (α - 1) * (∑ k ∈ Finset.range (n + 1), boolDigit (ε k) * α⁻¹ ^ (k + 1)) * α ^ (n + 1) +
          (α - 1) * ((∑' j : ℕ, boolDigit (ε (j + (n + 1))) * α⁻¹ ^ (j + (n + 1) + 1)) * α ^ (n + 1)) := by
          ring
      _ = (∑ k ∈ Finset.range (n + 1), boolDigit (ε k) * ((α - 1) * α ^ (n - k))) +
          (α - 1) * ∑' j : ℕ, boolDigit (ε (j + (n + 1))) * α⁻¹ ^ (j + 1) := by
          rw [hhead, htail]
      _ = (((α - 1) * ∑' j : ℕ, boolDigit (ε (j + (n + 1))) * α⁻¹ ^ (j + 1)) +
           ((1 - β) * ∑ k ∈ Finset.range (n + 1), boolDigit (ε k) * β ^ (n - k))) + (Z : ℝ) := by
          rw [hhead_split]
          ring
  rw [hdecomp, Int.fract_add_intCast]

private noncomputable def approxOne (α : ℝ) (L₁ : ℕ) (u : Fin L₁ → Bool) : ℝ :=
  (α - 1) * ∑ j : Fin L₁, boolDigit (u j) * α⁻¹ ^ (j.1 + 1)

private noncomputable def approxTwo (β : ℝ) (L₂ : ℕ) (v : Fin L₂ → Bool) : ℝ :=
  (1 - β) * ∑ j : Fin L₂, boolDigit (v j) * β ^ j.1

private lemma tailOne_bound {α : ℝ} (hα : 1 < α) (ε : ℕ → Bool) (n L₁ : ℕ) :
    |((α - 1) * ∑' j : ℕ, boolDigit (ε (j + (n + 1))) * α⁻¹ ^ (j + 1)) -
      approxOne α L₁ (fun j => ε (j.1 + (n + 1)))| ≤ α⁻¹ ^ L₁ := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hαne : α ≠ 0 := hα0.ne'
  have hinv_nonneg : 0 ≤ α⁻¹ := inv_nonneg.mpr hα0.le
  have hinv_lt : α⁻¹ < 1 := inv_lt_one_of_one_lt₀ hα
  have hsum : Summable fun j : ℕ => boolDigit (ε (j + (n + 1))) * α⁻¹ ^ (j + 1) :=
    summable_digit_inv_pow hα (fun j => ε (j + (n + 1)))
  have hsplit := (hsum.sum_add_tsum_nat_add L₁).symm
  have hfin :
      (∑ j : Fin L₁, boolDigit (ε (j.1 + (n + 1))) * α⁻¹ ^ (j.1 + 1)) =
      ∑ j ∈ Finset.range L₁, boolDigit (ε (j + (n + 1))) * α⁻¹ ^ (j + 1) :=
    Fin.sum_univ_eq_sum_range (fun j => boolDigit (ε (j + (n + 1))) * α⁻¹ ^ (j + 1)) L₁
  have hdiff :
      ((α - 1) * ∑' j : ℕ, boolDigit (ε (j + (n + 1))) * α⁻¹ ^ (j + 1)) -
      approxOne α L₁ (fun j => ε (j.1 + (n + 1))) =
      (α - 1) * ∑' m : ℕ, boolDigit (ε (m + L₁ + (n + 1))) * α⁻¹ ^ (m + L₁ + 1) := by
    unfold approxOne
    rw [hsplit, hfin]
    ring
  rw [hdiff]
  have hR_nonneg :
      0 ≤ (α - 1) * ∑' m : ℕ, boolDigit (ε (m + L₁ + (n + 1))) * α⁻¹ ^ (m + L₁ + 1) :=
    mul_nonneg (sub_nonneg.mpr hα.le)
      (tsum_nonneg fun m => mul_nonneg (boolDigit_nonneg _) (pow_nonneg hinv_nonneg _))
  rw [abs_of_nonneg hR_nonneg]
  have hsum_tail :
      Summable fun m : ℕ => boolDigit (ε (m + L₁ + (n + 1))) * α⁻¹ ^ (m + L₁ + 1) :=
    (summable_nat_add_iff L₁).mpr hsum
  have hsum_geom : Summable fun m : ℕ => α⁻¹ ^ (L₁ + 1) * α⁻¹ ^ m :=
    (summable_geometric_of_lt_one hinv_nonneg hinv_lt).mul_left (α⁻¹ ^ (L₁ + 1))
  have hle_tsum :
      (∑' m : ℕ, boolDigit (ε (m + L₁ + (n + 1))) * α⁻¹ ^ (m + L₁ + 1)) ≤
      ∑' m : ℕ, α⁻¹ ^ (L₁ + 1) * α⁻¹ ^ m := by
    refine hsum_tail.tsum_le_tsum (fun m => ?_) hsum_geom
    have hexp : α⁻¹ ^ (m + L₁ + 1) = α⁻¹ ^ (L₁ + 1) * α⁻¹ ^ m := by
      rw [← pow_add]
      congr 1
      omega
    rw [hexp]
    calc boolDigit (ε (m + L₁ + (n + 1))) * (α⁻¹ ^ (L₁ + 1) * α⁻¹ ^ m)
        ≤ 1 * (α⁻¹ ^ (L₁ + 1) * α⁻¹ ^ m) :=
          mul_le_mul_of_nonneg_right (boolDigit_le_one _)
            (mul_nonneg (pow_nonneg hinv_nonneg _) (pow_nonneg hinv_nonneg _))
      _ = α⁻¹ ^ (L₁ + 1) * α⁻¹ ^ m := one_mul _
  have hgeom_val :
      (∑' m : ℕ, α⁻¹ ^ (L₁ + 1) * α⁻¹ ^ m) = α⁻¹ ^ (L₁ + 1) * (1 - α⁻¹)⁻¹ := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one hinv_nonneg hinv_lt]
  have halg : (α - 1) * (α⁻¹ ^ (L₁ + 1) * (1 - α⁻¹)⁻¹) = α⁻¹ ^ L₁ := by
    have h1 : 1 - α⁻¹ ≠ 0 := sub_ne_zero.mpr hinv_lt.ne'
    have h2 : (α - 1) * α⁻¹ = 1 - α⁻¹ := by
      rw [sub_mul, mul_inv_cancel₀ hαne, one_mul]
    calc (α - 1) * (α⁻¹ ^ (L₁ + 1) * (1 - α⁻¹)⁻¹)
        = (α - 1) * (α⁻¹ ^ L₁ * α⁻¹ * (1 - α⁻¹)⁻¹) := by rw [pow_succ]
      _ = α⁻¹ ^ L₁ * (((α - 1) * α⁻¹) * (1 - α⁻¹)⁻¹) := by ring
      _ = α⁻¹ ^ L₁ * ((1 - α⁻¹) * (1 - α⁻¹)⁻¹) := by rw [h2]
      _ = α⁻¹ ^ L₁ := by rw [mul_inv_cancel₀ h1, mul_one]
  calc (α - 1) * ∑' m : ℕ, boolDigit (ε (m + L₁ + (n + 1))) * α⁻¹ ^ (m + L₁ + 1)
      ≤ (α - 1) * ∑' m : ℕ, α⁻¹ ^ (L₁ + 1) * α⁻¹ ^ m :=
        mul_le_mul_of_nonneg_left hle_tsum (sub_nonneg.mpr hα.le)
    _ = (α - 1) * (α⁻¹ ^ (L₁ + 1) * (1 - α⁻¹)⁻¹) := by rw [hgeom_val]
    _ = α⁻¹ ^ L₁ := halg

private lemma tailTwo_bound {β : ℝ} (hconj : |β| < 1) (ε : ℕ → Bool) (n L₂ : ℕ) :
    |((1 - β) * ∑ k ∈ Finset.range (n + 1), boolDigit (ε k) * β ^ (n - k)) -
      approxTwo β L₂ (fun j => if j.1 ≤ n then ε (n - j.1) else false)| ≤
      ((1 - β) / (1 - |β|)) * |β| ^ L₂ := by
  set ρ : ℝ := |β|
  have hρ_nonneg : 0 ≤ ρ := abs_nonneg β
  have h1mρ_pos : 0 < 1 - ρ := sub_pos.mpr hconj
  have h1mβ_pos : 0 < 1 - β := by
    have : β ≤ ρ := le_abs_self β
    linarith
  let g : ℕ → ℝ := fun j => if j ≤ n then boolDigit (ε (n - j)) * β ^ j else 0
  have hreflect :
      (∑ k ∈ Finset.range (n + 1), boolDigit (ε k) * β ^ (n - k)) =
      ∑ j ∈ Finset.range (n + 1), g j := by
    rw [← Finset.sum_range_reflect (fun k => boolDigit (ε k) * β ^ (n - k)) (n + 1)]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hsub1 : n + 1 - 1 - j = n - j := by omega
    have hsub2 : n - (n - j) = j := by omega
    simp only [g, if_pos hj_le, hsub1, hsub2]
  have happrox :
      approxTwo β L₂ (fun j => if j.1 ≤ n then ε (n - j.1) else false) =
      (1 - β) * ∑ j ∈ Finset.range L₂, g j := by
    unfold approxTwo
    congr 1
    rw [← Fin.sum_univ_eq_sum_range g L₂]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j.1 ≤ n
    · simp [g, hj]
    · simp [g, hj, boolDigit]
  rw [hreflect, happrox]
  by_cases hle : n + 1 ≤ L₂
  · have hsum_eq : (∑ j ∈ Finset.range (n + 1), g j) = ∑ j ∈ Finset.range L₂, g j := by
      rw [← Finset.sum_range_add_sum_Ico g hle]
      have hzero : ∑ j ∈ Finset.Ico (n + 1) L₂, g j = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hgt : ¬ j ≤ n := by
          have := (Finset.mem_Ico.mp hj).1
          omega
        simp [g, hgt]
      rw [hzero, add_zero]
    rw [hsum_eq, sub_self, abs_zero]
    exact mul_nonneg (div_nonneg h1mβ_pos.le h1mρ_pos.le) (pow_nonneg hρ_nonneg _)
  · have hL₂_le : L₂ ≤ n + 1 := by omega
    have hdiff :
        (1 - β) * (∑ j ∈ Finset.range (n + 1), g j) - (1 - β) * (∑ j ∈ Finset.range L₂, g j) =
        (1 - β) * ∑ j ∈ Finset.Ico L₂ (n + 1), g j := by
      rw [← Finset.sum_range_add_sum_Ico g hL₂_le]
      ring
    rw [hdiff, abs_mul, abs_of_pos h1mβ_pos]
    have habs_g : ∀ j : ℕ, |g j| ≤ ρ ^ j := by
      intro j
      by_cases hj : j ≤ n
      · simp only [g, if_pos hj, abs_mul, abs_pow]
        calc |boolDigit (ε (n - j))| * ρ ^ j
            = boolDigit (ε (n - j)) * ρ ^ j := by rw [abs_of_nonneg (boolDigit_nonneg _)]
          _ ≤ 1 * ρ ^ j :=
              mul_le_mul_of_nonneg_right (boolDigit_le_one _) (pow_nonneg hρ_nonneg _)
          _ = ρ ^ j := one_mul _
      · simp only [g, if_neg hj, abs_zero]
        exact pow_nonneg hρ_nonneg _
    have hsum_le :
        |∑ j ∈ Finset.Ico L₂ (n + 1), g j| ≤ ρ ^ L₂ / (1 - ρ) := by
      calc |∑ j ∈ Finset.Ico L₂ (n + 1), g j|
          ≤ ∑ j ∈ Finset.Ico L₂ (n + 1), |g j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ Finset.Ico L₂ (n + 1), ρ ^ j := Finset.sum_le_sum fun j _ => habs_g j
        _ = ∑ m ∈ Finset.range (n + 1 - L₂), ρ ^ (L₂ + m) :=
            Finset.sum_Ico_eq_sum_range (fun j => ρ ^ j) L₂ (n + 1)
        _ = ρ ^ L₂ * ∑ m ∈ Finset.range (n + 1 - L₂), ρ ^ m := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ => pow_add ρ L₂ m
        _ = ρ ^ L₂ * ((ρ ^ (n + 1 - L₂) - 1) / (ρ - 1)) := by
            rw [geom_sum_eq hconj.ne]
        _ ≤ ρ ^ L₂ * (1 / (1 - ρ)) := by
            refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hρ_nonneg _)
            have hfrac : (ρ ^ (n + 1 - L₂) - 1) / (ρ - 1) = (1 - ρ ^ (n + 1 - L₂)) / (1 - ρ) := by
              rw [← neg_sub 1 (ρ ^ (n + 1 - L₂)), ← neg_sub 1 ρ, neg_div_neg_eq]
            rw [hfrac]
            exact div_le_div_of_nonneg_right
              (sub_le_self 1 (pow_nonneg hρ_nonneg _)) h1mρ_pos.le
        _ = ρ ^ L₂ / (1 - ρ) := by ring
    calc (1 - β) * |∑ j ∈ Finset.Ico L₂ (n + 1), g j|
        ≤ (1 - β) * (ρ ^ L₂ / (1 - ρ)) := mul_le_mul_of_nonneg_left hsum_le h1mβ_pos.le
      _ = ((1 - β) / (1 - ρ)) * ρ ^ L₂ := by ring

private noncomputable def coverPiece (s δ : ℝ) : Set ℝ :=
  Set.Icc (Int.fract s - δ) (Int.fract s + δ) ∪
  Set.Icc (Int.fract s + 1 - δ) (Int.fract s + 1 + δ) ∪
  Set.Icc (Int.fract s - 1 - δ) (Int.fract s - 1 + δ)

private lemma coverPiece_isClosed (s δ : ℝ) : IsClosed (coverPiece s δ) :=
  (isClosed_Icc.union isClosed_Icc).union isClosed_Icc

private lemma coverPiece_volume_le (s : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    MeasureTheory.volume (coverPiece s δ) ≤ ENNReal.ofReal (6 * δ) := by
  unfold coverPiece
  have h1 :
      MeasureTheory.volume
        (Set.Icc (Int.fract s - δ) (Int.fract s + δ) ∪
          Set.Icc (Int.fract s + 1 - δ) (Int.fract s + 1 + δ) ∪
          Set.Icc (Int.fract s - 1 - δ) (Int.fract s - 1 + δ)) ≤
      MeasureTheory.volume (Set.Icc (Int.fract s - δ) (Int.fract s + δ)) +
      MeasureTheory.volume (Set.Icc (Int.fract s + 1 - δ) (Int.fract s + 1 + δ)) +
      MeasureTheory.volume (Set.Icc (Int.fract s - 1 - δ) (Int.fract s - 1 + δ)) := by
    calc MeasureTheory.volume
          (Set.Icc (Int.fract s - δ) (Int.fract s + δ) ∪
            Set.Icc (Int.fract s + 1 - δ) (Int.fract s + 1 + δ) ∪
            Set.Icc (Int.fract s - 1 - δ) (Int.fract s - 1 + δ))
        ≤ MeasureTheory.volume
            (Set.Icc (Int.fract s - δ) (Int.fract s + δ) ∪
              Set.Icc (Int.fract s + 1 - δ) (Int.fract s + 1 + δ)) +
          MeasureTheory.volume (Set.Icc (Int.fract s - 1 - δ) (Int.fract s - 1 + δ)) :=
          MeasureTheory.measure_union_le _ _
      _ ≤ MeasureTheory.volume (Set.Icc (Int.fract s - δ) (Int.fract s + δ)) +
          MeasureTheory.volume (Set.Icc (Int.fract s + 1 - δ) (Int.fract s + 1 + δ)) +
          MeasureTheory.volume (Set.Icc (Int.fract s - 1 - δ) (Int.fract s - 1 + δ)) :=
          add_le_add (MeasureTheory.measure_union_le _ _) le_rfl
  have hv : ∀ c : ℝ,
      MeasureTheory.volume (Set.Icc (c - δ) (c + δ)) = ENNReal.ofReal (2 * δ) := by
    intro c
    rw [Real.volume_Icc]
    congr 1
    ring
  calc MeasureTheory.volume (coverPiece s δ)
      ≤ ENNReal.ofReal (2 * δ) + ENNReal.ofReal (2 * δ) + ENNReal.ofReal (2 * δ) := by
        simpa only [coverPiece, hv] using h1
    _ = ENNReal.ofReal (6 * δ) := by
        rw [← ENNReal.ofReal_add (by linarith) (by linarith),
            ← ENNReal.ofReal_add (by linarith) (by linarith)]
        congr 1
        ring

private lemma fract_mem_coverPiece {y s δ : ℝ} (hδ_lt : δ < 1) (hdist : |y - s| ≤ δ) :
    Int.fract y ∈ coverPiece s δ := by
  set c : ℝ := Int.fract s
  set z : ℝ := c + (y - s)
  have hc0 : 0 ≤ c := Int.fract_nonneg s
  have hc1 : c < 1 := Int.fract_lt_one s
  have hlow : -δ ≤ y - s := (abs_le.mp hdist).1
  have hhigh : y - s ≤ δ := (abs_le.mp hdist).2
  have hy : y = z + (⌊s⌋ : ℝ) := by
    have hcs : c = s - (⌊s⌋ : ℝ) := rfl
    dsimp [z]
    linarith
  have hfy : Int.fract y = Int.fract z := by
    rw [hy, Int.fract_add_intCast]
  have hz_ge : ((-1 : ℤ) : ℝ) ≤ z := by
    push_cast
    dsimp [z]
    linarith
  have hz_lt : z < ((2 : ℤ) : ℝ) := by
    push_cast
    dsimp [z]
    linarith
  have hfl_ge : (-1 : ℤ) ≤ ⌊z⌋ := Int.le_floor.mpr hz_ge
  have hfl_lt : ⌊z⌋ < (2 : ℤ) := Int.floor_lt.mpr hz_lt
  have hcases : ⌊z⌋ = -1 ∨ ⌊z⌋ = 0 ∨ ⌊z⌋ = 1 := by omega
  have hfz : Int.fract z = z - (⌊z⌋ : ℝ) := rfl
  rw [hfy, hfz]
  rcases hcases with h | h | h
  · left
    right
    rw [h]
    push_cast
    constructor <;> dsimp [z] <;> linarith
  · left
    left
    rw [h]
    push_cast
    constructor <;> dsimp [z] <;> linarith
  · right
    rw [h]
    push_cast
    constructor <;> dsimp [z] <;> linarith

theorem problem_10_61.variants.covering_criterion {a b : ℤ} {α : ℝ}
    (hroot : α ^ 2 = a * α + b) (hα : 1 < α) (hβ : (a : ℝ) - α ≠ 0)
    (hconj : |(a : ℝ) - α| < 1) (hA : routeAExponent α |(a : ℝ) - α| < 1) :
    ∀ ξ ∈ pisotCantorSet α, ¬ IsEquidistributedModuloOne fun n : ℕ => ξ * α ^ (n + 1) := by
  change Real.log 2 / Real.log α + Real.log 2 / Real.log |(a : ℝ) - α|⁻¹ < 1 at hA
  set β : ℝ := (a : ℝ) - α
  set ρ : ℝ := |β|
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hρ_pos : 0 < ρ := abs_pos.mpr hβ
  have hρinv_gt1 : 1 < ρ⁻¹ := one_lt_inv_iff₀.mpr ⟨hρ_pos, hconj⟩
  have h1mρ_pos : 0 < 1 - ρ := sub_pos.mpr hconj
  have h1mβ_pos : 0 < 1 - β := by
    have : β ≤ ρ := le_abs_self β
    linarith
  set C : ℝ := (1 - β) / (1 - ρ)
  have hC_pos : 0 < C := div_pos h1mβ_pos h1mρ_pos
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogα_pos : 0 < Real.log α := Real.log_pos hα
  have hlogρ_pos : 0 < Real.log ρ⁻¹ := Real.log_pos hρinv_gt1
  set A : ℝ := Real.log 2 / Real.log α + Real.log 2 / Real.log ρ⁻¹
  have hA_pos : 0 < A := add_pos (div_pos hlog2_pos hlogα_pos) (div_pos hlog2_pos hlogρ_pos)
  have h1mA_pos : 0 < 1 - A := sub_pos.mpr hA
  have h48_gt1 : 1 < 48 * (1 + C) := by linarith
  have h48_pos : 0 < 48 * (1 + C) := by linarith
  have hlog48_pos : 0 < Real.log (48 * (1 + C)) := Real.log_pos h48_gt1
  set t : ℝ := Real.log (48 * (1 + C)) / (1 - A) + 1
  have ht_pos : 0 < t := add_pos (div_pos hlog48_pos h1mA_pos) zero_lt_one
  have ht_mul : Real.log (48 * (1 + C)) < t * (1 - A) := by
    have h1 : Real.log (48 * (1 + C)) / (1 - A) < t := lt_add_one _
    calc Real.log (48 * (1 + C))
        = (Real.log (48 * (1 + C)) / (1 - A)) * (1 - A) := (div_mul_cancel₀ _ h1mA_pos.ne').symm
      _ < t * (1 - A) := mul_lt_mul_of_pos_right h1 h1mA_pos
  have hexp_decay : Real.exp (t * (A - 1)) < (48 * (1 + C))⁻¹ := by
    have hneg : t * (A - 1) < -Real.log (48 * (1 + C)) := by linarith
    calc Real.exp (t * (A - 1))
        < Real.exp (-Real.log (48 * (1 + C))) := Real.exp_lt_exp.mpr hneg
      _ = (Real.exp (Real.log (48 * (1 + C))))⁻¹ := Real.exp_neg _
      _ = (48 * (1 + C))⁻¹ := by rw [Real.exp_log h48_pos]
  have hexp_neg_lt : Real.exp (-t) < (48 * (1 + C))⁻¹ := by
    have h1 : -t < t * (A - 1) := by nlinarith
    exact (Real.exp_lt_exp.mpr h1).trans hexp_decay
  set L₁ : ℕ := ⌈t / Real.log α⌉₊
  set L₂ : ℕ := ⌈t / Real.log ρ⁻¹⌉₊
  have hpow1 : α⁻¹ ^ L₁ ≤ Real.exp (-t) := by
    have hceil : t / Real.log α ≤ (L₁ : ℝ) := Nat.le_ceil _
    have hle : t ≤ (L₁ : ℝ) * Real.log α := (div_le_iff₀ hlogα_pos).mp hceil
    have hpow_eq : α⁻¹ ^ L₁ = Real.exp (-((L₁ : ℝ) * Real.log α)) := by
      rw [inv_pow, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hα0]
    rw [hpow_eq]
    exact Real.exp_le_exp.mpr (by linarith)
  have hpow2 : ρ ^ L₂ ≤ Real.exp (-t) := by
    have hceil : t / Real.log ρ⁻¹ ≤ (L₂ : ℝ) := Nat.le_ceil _
    have hle : t ≤ (L₂ : ℝ) * Real.log ρ⁻¹ := (div_le_iff₀ hlogρ_pos).mp hceil
    have hpow_eq : ρ ^ L₂ = Real.exp (-((L₂ : ℝ) * Real.log ρ⁻¹)) := by
      have hρinv_pos : 0 < ρ⁻¹ := inv_pos.mpr hρ_pos
      rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log hρinv_pos, inv_pow, inv_inv]
    rw [hpow_eq]
    exact Real.exp_le_exp.mpr (by linarith)
  have hcard_bound : (2 : ℝ) ^ L₁ * (2 : ℝ) ^ L₂ ≤ 4 * Real.exp (t * A) := by
    have h1 : (L₁ : ℝ) < t / Real.log α + 1 :=
      Nat.ceil_lt_add_one (div_nonneg ht_pos.le hlogα_pos.le)
    have h2 : (L₂ : ℝ) < t / Real.log ρ⁻¹ + 1 :=
      Nat.ceil_lt_add_one (div_nonneg ht_pos.le hlogρ_pos.le)
    have hexp_le : (((L₁ + L₂ : ℕ) : ℝ) * Real.log 2) ≤ t * A + 2 * Real.log 2 := by
      push_cast
      have hsum_lt : (L₁ : ℝ) + (L₂ : ℝ) ≤ t / Real.log α + t / Real.log ρ⁻¹ + 2 := by linarith
      calc ((L₁ : ℝ) + (L₂ : ℝ)) * Real.log 2
          ≤ (t / Real.log α + t / Real.log ρ⁻¹ + 2) * Real.log 2 :=
            mul_le_mul_of_nonneg_right hsum_lt hlog2_pos.le
        _ = t * A + 2 * Real.log 2 := by
            dsimp [A]
            ring
    have hlhs : (2 : ℝ) ^ L₁ * (2 : ℝ) ^ L₂ = Real.exp (((L₁ + L₂ : ℕ) : ℝ) * Real.log 2) := by
      rw [← pow_add, Real.exp_nat_mul, Real.exp_log (by norm_num)]
    have hrhs : 4 * Real.exp (t * A) = Real.exp (t * A + 2 * Real.log 2) := by
      rw [Real.exp_add, mul_comm]
      congr 1
      have h2exp : Real.exp (2 * Real.log 2) = Real.exp (((2 : ℕ) : ℝ) * Real.log 2) := by
        norm_num
      rw [h2exp, Real.exp_nat_mul, Real.exp_log (by norm_num)]
      norm_num
    rw [hlhs, hrhs]
    exact Real.exp_le_exp.mpr hexp_le
  set δ : ℝ := α⁻¹ ^ L₁ + C * ρ ^ L₂
  have hδ_nonneg : 0 ≤ δ :=
    add_nonneg (pow_nonneg (inv_nonneg.mpr hα0.le) _) (mul_nonneg hC_pos.le (pow_nonneg hρ_pos.le _))
  have hδ_le : δ ≤ (1 + C) * Real.exp (-t) := by
    dsimp [δ]
    have h2 : C * ρ ^ L₂ ≤ C * Real.exp (-t) := mul_le_mul_of_nonneg_left hpow2 hC_pos.le
    linarith
  have hδ_lt_one : δ < 1 := by
    have h1 : (1 + C) * Real.exp (-t) < (1 + C) * (48 * (1 + C))⁻¹ :=
      mul_lt_mul_of_pos_left hexp_neg_lt (by linarith)
    have h2 : (1 + C) * (48 * (1 + C))⁻¹ = 1 / 48 := by
      field_simp [show (1 + C : ℝ) ≠ 0 by linarith]
    linarith
  have hmeas_num_lt : ((2 : ℝ) ^ L₁ * (2 : ℝ) ^ L₂) * (6 * δ) < 1 := by
    have hprod_le :
        ((2 : ℝ) ^ L₁ * (2 : ℝ) ^ L₂) * (6 * δ) ≤
        (4 * Real.exp (t * A)) * (6 * ((1 + C) * Real.exp (-t))) :=
      mul_le_mul hcard_bound (mul_le_mul_of_nonneg_left hδ_le (by norm_num))
        (by positivity) (by positivity)
    have hprod_eq :
        (4 * Real.exp (t * A)) * (6 * ((1 + C) * Real.exp (-t))) =
        24 * (1 + C) * Real.exp (t * (A - 1)) := by
      calc (4 * Real.exp (t * A)) * (6 * ((1 + C) * Real.exp (-t)))
          = 24 * (1 + C) * (Real.exp (t * A) * Real.exp (-t)) := by ring
        _ = 24 * (1 + C) * Real.exp (t * A + (-t)) := by rw [← Real.exp_add]
        _ = 24 * (1 + C) * Real.exp (t * (A - 1)) := by congr 2; ring
    have hprod_lt : 24 * (1 + C) * Real.exp (t * (A - 1)) < 1 := by
      have h1 : 24 * (1 + C) * Real.exp (t * (A - 1)) < 24 * (1 + C) * (48 * (1 + C))⁻¹ :=
        mul_lt_mul_of_pos_left hexp_decay (by positivity)
      have h2 : 24 * (1 + C) * (48 * (1 + C))⁻¹ = 1 / 2 := by
        field_simp [show (1 + C : ℝ) ≠ 0 by linarith]
        norm_num
      linarith
    linarith
  set K : Set ℝ :=
    ⋃ p : (Fin L₁ → Bool) × (Fin L₂ → Bool), coverPiece (approxOne α L₁ p.1 + approxTwo β L₂ p.2) δ
  have hK_closed : IsClosed K :=
    isClosed_iUnion_of_finite fun p => coverPiece_isClosed _ _
  have hK_vol_lt : MeasureTheory.volume K < ENNReal.ofReal 1 := by
    have hvol_le :
        MeasureTheory.volume K ≤
        ENNReal.ofReal (((2 : ℝ) ^ L₁ * (2 : ℝ) ^ L₂) * (6 * δ)) := by
      calc MeasureTheory.volume K
          ≤ ∑' p : (Fin L₁ → Bool) × (Fin L₂ → Bool),
              MeasureTheory.volume (coverPiece (approxOne α L₁ p.1 + approxTwo β L₂ p.2) δ) :=
            MeasureTheory.measure_iUnion_le _
        _ = ∑ p : (Fin L₁ → Bool) × (Fin L₂ → Bool),
              MeasureTheory.volume (coverPiece (approxOne α L₁ p.1 + approxTwo β L₂ p.2) δ) :=
            tsum_fintype _
        _ ≤ ∑ _p : (Fin L₁ → Bool) × (Fin L₂ → Bool), ENNReal.ofReal (6 * δ) :=
            Finset.sum_le_sum fun p _ => coverPiece_volume_le _ hδ_nonneg
        _ = (Fintype.card ((Fin L₁ → Bool) × (Fin L₂ → Bool)) : ENNReal) *
              ENNReal.ofReal (6 * δ) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ = ((2 ^ L₁ * 2 ^ L₂ : ℕ) : ENNReal) * ENNReal.ofReal (6 * δ) := by
            simp [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
        _ = ENNReal.ofReal ((2 ^ L₁ * 2 ^ L₂ : ℕ) : ℝ) * ENNReal.ofReal (6 * δ) := by
            rw [ENNReal.ofReal_natCast]
        _ = ENNReal.ofReal (((2 : ℝ) ^ L₁ * (2 : ℝ) ^ L₂) * (6 * δ)) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1
            push_cast
            ring
    exact hvol_le.trans_lt ((ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hmeas_num_lt)
  have hnot_sub : ¬ (Set.Ioo (0 : ℝ) 1 ⊆ K) := by
    intro hsub
    have hmono : MeasureTheory.volume (Set.Ioo (0 : ℝ) 1) ≤ MeasureTheory.volume K :=
      MeasureTheory.measure_mono hsub
    rw [Real.volume_Ioo, sub_zero] at hmono
    exact not_lt_of_ge hmono hK_vol_lt
  rcases Set.not_subset.mp hnot_sub with ⟨x, hx_Ioo, hx_notK⟩
  have hU_open : IsOpen (Set.Ioo (0 : ℝ) 1 ∩ Kᶜ) :=
    isOpen_Ioo.inter hK_closed.isOpen_compl
  rcases Metric.isOpen_iff.mp hU_open x ⟨hx_Ioo, hx_notK⟩ with ⟨r, hr_pos, hball⟩
  set c : ℝ := x - r / 2
  set d : ℝ := x + r / 2
  have hcd : c < d := by dsimp [c, d]; linarith
  have hIcc_ball : Set.Icc c d ⊆ Metric.ball x r := by
    intro y hy
    rw [Metric.mem_ball, Real.dist_eq]
    have h1 : -(r / 2) ≤ y - x := by dsimp [c] at hy; linarith [hy.1]
    have h2 : y - x ≤ r / 2 := by dsimp [d] at hy; linarith [hy.2]
    have habs : |y - x| ≤ r / 2 := abs_le.mpr ⟨h1, h2⟩
    linarith
  have hIcc_sub : Set.Icc c d ⊆ Set.Icc (0 : ℝ) 1 := fun y hy =>
    Set.Ioo_subset_Icc_self (hball (hIcc_ball hy)).1
  have hIcc_disj : ∀ y ∈ Set.Icc c d, y ∉ K := fun y hy =>
    (hball (hIcc_ball hy)).2
  intro ξ hξ
  change ξ ∈ Set.range (cantorPoint α) at hξ
  rcases hξ with ⟨ε, rfl⟩
  set ξval : ℝ := (α - 1) * ∑' k : ℕ, boolDigit (ε k) * α⁻¹ ^ (k + 1)
  change ¬ IsEquidistributedModuloOne fun n : ℕ => ξval * α ^ (n + 1)
  intro heq
  have hmiss : ∀ m : ℕ, Int.fract (ξval * α ^ (m + 1)) ∉ Set.Icc c d := by
    intro m hm
    refine hIcc_disj _ hm ?_
    have hfrac_eq :
        Int.fract (ξval * α ^ (m + 1)) =
        Int.fract
          (((α - 1) * ∑' j : ℕ, boolDigit (ε (j + (m + 1))) * α⁻¹ ^ (j + 1)) +
           ((1 - β) * ∑ k ∈ Finset.range (m + 1), boolDigit (ε k) * β ^ (m - k))) :=
      fract_orbit_decomp hroot hα ε m
    rw [hfrac_eq]
    refine Set.mem_iUnion.mpr
      ⟨(fun j => ε (j.1 + (m + 1)), fun j => if j.1 ≤ m then ε (m - j.1) else false), ?_⟩
    refine fract_mem_coverPiece hδ_lt_one ?_
    have h1 := tailOne_bound hα ε m L₁
    have h2 := tailTwo_bound hconj ε m L₂
    have hsplit_sub :
        (((α - 1) * ∑' j : ℕ, boolDigit (ε (j + (m + 1))) * α⁻¹ ^ (j + 1)) +
          ((1 - β) * ∑ k ∈ Finset.range (m + 1), boolDigit (ε k) * β ^ (m - k))) -
        (approxOne α L₁ (fun j => ε (j.1 + (m + 1))) +
          approxTwo β L₂ (fun j => if j.1 ≤ m then ε (m - j.1) else false)) =
        (((α - 1) * ∑' j : ℕ, boolDigit (ε (j + (m + 1))) * α⁻¹ ^ (j + 1)) -
          approxOne α L₁ (fun j => ε (j.1 + (m + 1)))) +
        (((1 - β) * ∑ k ∈ Finset.range (m + 1), boolDigit (ε k) * β ^ (m - k)) -
          approxTwo β L₂ (fun j => if j.1 ≤ m then ε (m - j.1) else false)) := by ring
    rw [hsplit_sub]
    calc |(((α - 1) * ∑' j : ℕ, boolDigit (ε (j + (m + 1))) * α⁻¹ ^ (j + 1)) -
            approxOne α L₁ (fun j => ε (j.1 + (m + 1)))) +
          (((1 - β) * ∑ k ∈ Finset.range (m + 1), boolDigit (ε k) * β ^ (m - k)) -
            approxTwo β L₂ (fun j => if j.1 ≤ m then ε (m - j.1) else false))|
        ≤ |((α - 1) * ∑' j : ℕ, boolDigit (ε (j + (m + 1))) * α⁻¹ ^ (j + 1)) -
            approxOne α L₁ (fun j => ε (j.1 + (m + 1)))| +
          |((1 - β) * ∑ k ∈ Finset.range (m + 1), boolDigit (ε k) * β ^ (m - k)) -
            approxTwo β L₂ (fun j => if j.1 ≤ m then ε (m - j.1) else false)| :=
          abs_add_le _ _
      _ ≤ α⁻¹ ^ L₁ + C * ρ ^ L₂ := add_le_add h1 h2
      _ = δ := rfl
  have hlim : Filter.atTop.Tendsto
      (fun n : ℕ => (((Finset.range n).filter
        fun m => Int.fract (ξval * α ^ (m + 1)) ∈ Set.Icc c d).card : ℝ) / (n : ℝ))
      (𝓝 ((d - c) / (1 - 0))) :=
    heq c d hcd.le hIcc_sub
  have hzero_fun :
      (fun n : ℕ => (((Finset.range n).filter
        fun m => Int.fract (ξval * α ^ (m + 1)) ∈ Set.Icc c d).card : ℝ) / (n : ℝ)) =
      fun _ : ℕ => (0 : ℝ) := by
    funext n
    have hempty :
        ((Finset.range n).filter fun m => Int.fract (ξval * α ^ (m + 1)) ∈ Set.Icc c d) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun m _ => hmiss m
    rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]
  rw [hzero_fun] at hlim
  have heq0 : (d - c) / (1 - 0) = 0 := tendsto_nhds_unique hlim tendsto_const_nhds
  linarith

end OpenProofs.Bugeaud61
