import FormalConjectures.Wikipedia.AlgebraicNormality

/-!
# `AlgebraicNormality.isNormalInBase_iff_isEquidistributedModuloOne`

Upstream: `AlgebraicNormality.isNormalInBase_iff_isEquidistributedModuloOne` (category research solved), `FormalConjectures/Wikipedia/AlgebraicNormality.lean` line 68.
Proof idea: Following Wall (1949), we relate the `k`-digit blocks starting at position `i` in the
base-`b` expansion of `x` to membership of `Int.fract (b^i * x)` in the `b`-adic half-open
intervals `[a / b^k, (a + 1) / b^k)` for `a < b^k`, via the identity
`digitSeq b x (i + j) = (⌊b^k * Int.fract (b^i * x)⌋₊ / b^(k - 1 - j)) % b`. If `x` is normal
in base `b`, every finite union of disjoint `b`-adic intervals has asymptotic frequency equal to
its total length, so any closed subinterval `[c, d] ⊆ [0, 1]` can be sandwiched within `ε` between
inner and outer finite unions of `b`-adic intervals of sufficiently fine scale `b^(-k)`.
Conversely, if `(b^n * x)` is equidistributed modulo 1, the frequency of each `[c, d)` is obtained
by subtracting the zero frequency of the singleton `[d, d]` from the frequency of `[c, d]`.
-/

open NormalNumber
open AlgebraicNormality

namespace OpenProofs.AlgebraicNormality

private lemma wall_digitSeq_eq (b : ℕ) (x : ℝ) (n : ℕ) :
    digitSeq b x n = ⌊(b : ℝ) ^ (n + 1) * Int.fract x⌋₊ % b := rfl

private lemma wall_isNormalInBase_iff (b : ℕ) (x : ℝ) :
    IsNormalInBase b x ↔
      ∀ (k : ℕ) (w : Fin k → ℕ), (∀ j, w j < b) →
        Filter.Tendsto
          (fun n : ℕ =>
            (((Finset.range n).filter
              (fun i => ∀ j : Fin k, digitSeq b x (i + j) = w j)).card : ℝ) / n)
          Filter.atTop
          (nhds (1 / (b : ℝ) ^ k)) := Iff.rfl

private lemma wall_isEquidistributedModuloOne_iff (s : ℕ → ℝ) :
    IsEquidistributedModuloOne s ↔
      ∀ c d : ℝ, c ≤ d → Set.Icc c d ⊆ Set.Icc 0 1 →
        Filter.Tendsto
          (fun n : ℕ =>
            (((Finset.range n).filter
              (fun m => Int.fract (s m) ∈ Set.Icc c d)).card : ℝ) / (n : ℝ))
          Filter.atTop
          (nhds ((d - c) / (1 - 0))) := Iff.rfl

private lemma wall_fract_pow_mul_fract (b i : ℕ) (x : ℝ) :
    Int.fract ((b : ℝ) ^ i * Int.fract x) = Int.fract ((b : ℝ) ^ i * x) := by
  have hfx : Int.fract x = x - ⌊x⌋ := rfl
  have h : (b : ℝ) ^ i * Int.fract x =
      (b : ℝ) ^ i * x - (((b : ℤ) ^ i * ⌊x⌋ : ℤ) : ℝ) := by
    rw [hfx]
    push_cast
    ring
  rw [h, Int.fract_sub_intCast]

private lemma wall_digitSeq_shift (b i j : ℕ) (x : ℝ) :
    digitSeq b x (i + j) = ⌊(b : ℝ) ^ (j + 1) * Int.fract ((b : ℝ) ^ i * x)⌋₊ % b := by
  rw [wall_digitSeq_eq]
  set y : ℝ := (b : ℝ) ^ i * Int.fract x
  have hy : 0 ≤ y := mul_nonneg (by positivity) (Int.fract_nonneg x)
  have hfy : Int.fract y = Int.fract ((b : ℝ) ^ i * x) := wall_fract_pow_mul_fract b i x
  have hfloor : ⌊y⌋ = (⌊y⌋₊ : ℤ) := by
    rw [Int.floor_eq_iff]
    exact ⟨by exact_mod_cast Nat.floor_le hy, by exact_mod_cast Nat.lt_floor_add_one y⟩
  have hdecomp : y = Int.fract y + (⌊y⌋₊ : ℝ) := by
    have hfr : Int.fract y = y - ⌊y⌋ := rfl
    rw [hfr, hfloor]
    push_cast
    ring
  have hmul : (b : ℝ) ^ (i + j + 1) * Int.fract x =
      (b : ℝ) ^ (j + 1) * Int.fract y + ((b ^ (j + 1) * ⌊y⌋₊ : ℕ) : ℝ) := by
    have hpow : (b : ℝ) ^ (i + j + 1) * Int.fract x = (b : ℝ) ^ (j + 1) * y := by
      simp only [y]
      rw [← mul_assoc, ← pow_add]
      congr 2
      omega
    calc (b : ℝ) ^ (i + j + 1) * Int.fract x
        = (b : ℝ) ^ (j + 1) * y := hpow
      _ = (b : ℝ) ^ (j + 1) * (Int.fract y + (⌊y⌋₊ : ℝ)) :=
          congrArg (fun t => (b : ℝ) ^ (j + 1) * t) hdecomp
      _ = (b : ℝ) ^ (j + 1) * Int.fract y + ((b ^ (j + 1) * ⌊y⌋₊ : ℕ) : ℝ) := by
          push_cast
          ring
  have hnn : 0 ≤ (b : ℝ) ^ (j + 1) * Int.fract y :=
    mul_nonneg (by positivity) (Int.fract_nonneg y)
  rw [hmul, Nat.floor_add_natCast hnn, ← hfy]
  have hdiv : b ^ (j + 1) * ⌊y⌋₊ = b * (b ^ j * ⌊y⌋₊) := by
    rw [pow_succ']
    ring
  rw [hdiv, Nat.add_mul_mod_self_left]

private lemma wall_floor_mul_div {d : ℕ} (hd : 0 < d) {z : ℝ} (hz : 0 ≤ z) :
    ⌊(d : ℝ) * z⌋₊ / d = ⌊z⌋₊ := by
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have h1 : d * ⌊z⌋₊ ≤ ⌊(d : ℝ) * z⌋₊ := by
    refine Nat.le_floor ?_
    push_cast
    exact mul_le_mul_of_nonneg_left (Nat.floor_le hz) (le_of_lt hdR)
  have h2 : ⌊(d : ℝ) * z⌋₊ < d * (⌊z⌋₊ + 1) := by
    rw [Nat.floor_lt (mul_nonneg (le_of_lt hdR) hz)]
    push_cast
    exact mul_lt_mul_of_pos_left (Nat.lt_floor_add_one z) hdR
  refine le_antisymm ?_ ?_
  · have hlt : ⌊(d : ℝ) * z⌋₊ / d < ⌊z⌋₊ + 1 := by
      rw [Nat.div_lt_iff_lt_mul hd]
      linarith
    omega
  · rw [Nat.le_div_iff_mul_le hd]
    linarith

private def wall_wordVal (b k : ℕ) (w : Fin k → ℕ) : ℕ :=
  ∑ j : Fin k, w j * b ^ (k - 1 - j.val)

private lemma wall_wordVal_zero (b : ℕ) (w : Fin 0 → ℕ) : wall_wordVal b 0 w = 0 := by
  simp [wall_wordVal]

private lemma wall_wordVal_succ (b k : ℕ) (w : Fin (k + 1) → ℕ) :
    wall_wordVal b (k + 1) w =
      wall_wordVal b k (fun j => w j.castSucc) * b + w (Fin.last k) := by
  unfold wall_wordVal
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_last, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one,
    Fin.val_castSucc, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have hsub : k - j.val = (k - 1 - j.val) + 1 := by omega
  rw [hsub, pow_succ, mul_assoc]

private lemma wall_wordVal_lt (b : ℕ) (k : ℕ) (w : Fin k → ℕ) (hw : ∀ j, w j < b) :
    wall_wordVal b k w < b ^ k := by
  induction k with
  | zero =>
    rw [wall_wordVal_zero, pow_zero]
    omega
  | succ k ih =>
    rw [wall_wordVal_succ, pow_succ]
    have hA : wall_wordVal b k (fun j => w j.castSucc) < b ^ k :=
      ih (fun j => w j.castSucc) (fun j => hw j.castSucc)
    have hlast : w (Fin.last k) < b := hw (Fin.last k)
    have hstep : (wall_wordVal b k (fun j => w j.castSucc) + 1) * b ≤ b ^ k * b :=
      Nat.mul_le_mul_right b hA
    linarith

private lemma wall_wordVal_digits (b : ℕ) (hb : 0 < b) :
    ∀ (k a : ℕ), a < b ^ k →
      wall_wordVal b k (fun j => (a / b ^ (k - 1 - j.val)) % b) = a := by
  intro k
  induction k with
  | zero =>
    intro a ha
    rw [wall_wordVal_zero]
    rw [pow_zero] at ha
    omega
  | succ k ih =>
    intro a ha
    rw [wall_wordVal_succ]
    have hdiv_lt : a / b < b ^ k := by
      rw [Nat.div_lt_iff_lt_mul hb]
      rwa [pow_succ] at ha
    have hfun : (fun j : Fin k => (a / b ^ (k + 1 - 1 - j.castSucc.val)) % b) =
        (fun j : Fin k => ((a / b) / b ^ (k - 1 - j.val)) % b) := by
      funext j
      have hsub : k + 1 - 1 - j.castSucc.val = (k - 1 - j.val) + 1 := by
        simp only [Fin.val_castSucc]
        omega
      rw [hsub, pow_succ', Nat.div_div_eq_div_mul]
    rw [hfun, ih (a / b) hdiv_lt]
    simp only [Fin.val_last, Nat.add_sub_cancel, Nat.sub_self, pow_zero, Nat.div_one]
    have hdm := Nat.div_add_mod a b
    linarith

private lemma wall_digits_wordVal (b : ℕ) (hb : 0 < b) :
    ∀ (k : ℕ) (w : Fin k → ℕ), (∀ j, w j < b) →
      ∀ j : Fin k, (wall_wordVal b k w / b ^ (k - 1 - j.val)) % b = w j := by
  intro k
  induction k with
  | zero =>
    intro w _ j
    exact Fin.elim0 j
  | succ k ih =>
    intro w hw j
    rw [wall_wordVal_succ]
    set A := wall_wordVal b k (fun i => w i.castSucc)
    set r := w (Fin.last k)
    have hr : r < b := hw (Fin.last k)
    refine Fin.lastCases ?_ ?_ j
    · simp only [Fin.val_last, Nat.add_sub_cancel, Nat.sub_self, pow_zero, Nat.div_one]
      rw [Nat.mul_comm A b, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
    · intro i
      have hsub : k + 1 - 1 - i.castSucc.val = (k - 1 - i.val) + 1 := by
        simp only [Fin.val_castSucc]
        omega
      rw [hsub, pow_succ', ← Nat.div_div_eq_div_mul]
      have hdiv : (A * b + r) / b = A := by
        rw [Nat.mul_comm A b, Nat.mul_add_div hb, Nat.div_eq_of_lt hr, add_zero]
      rw [hdiv]
      exact ih (fun i => w i.castSucc) (fun i => hw i.castSucc) i

private lemma wall_digits_iff_mem_Ico (b : ℕ) (hb : 2 ≤ b) (x : ℝ)
    (k i : ℕ) (w : Fin k → ℕ) (hw : ∀ j, w j < b) :
    (∀ j : Fin k, digitSeq b x (i + j) = w j) ↔
      Int.fract ((b : ℝ) ^ i * x) ∈
        Set.Ico ((wall_wordVal b k w : ℝ) / (b : ℝ) ^ k)
          (((wall_wordVal b k w + 1 : ℕ) : ℝ) / (b : ℝ) ^ k) := by
  have hbpos : 0 < b := by omega
  have hbk_pos : (0 : ℝ) < (b : ℝ) ^ k := by positivity
  set u : ℝ := Int.fract ((b : ℝ) ^ i * x)
  have hu0 : 0 ≤ u := Int.fract_nonneg _
  have hu1 : u < 1 := Int.fract_lt_one _
  set N : ℕ := ⌊(b : ℝ) ^ k * u⌋₊
  have hN_lt : N < b ^ k := by
    rw [Nat.floor_lt (mul_nonneg (le_of_lt hbk_pos) hu0)]
    have hlt : (b : ℝ) ^ k * u < (b : ℝ) ^ k * 1 := mul_lt_mul_of_pos_left hu1 hbk_pos
    simpa using hlt
  have hdig : ∀ j : Fin k, digitSeq b x (i + j) = (N / b ^ (k - 1 - j.val)) % b := by
    intro j
    rw [wall_digitSeq_shift]
    have hpow : (b : ℝ) ^ k * u =
        ((b ^ (k - 1 - j.val) : ℕ) : ℝ) * ((b : ℝ) ^ (j.val + 1) * u) := by
      push_cast
      rw [← mul_assoc, ← pow_add]
      congr 2
      omega
    have hdiv : N / b ^ (k - 1 - j.val) = ⌊(b : ℝ) ^ (j.val + 1) * u⌋₊ := by
      simp only [N]
      rw [hpow]
      exact wall_floor_mul_div (pow_pos hbpos _) (mul_nonneg (by positivity) hu0)
    rw [hdiv]
  have hstep1 : (∀ j : Fin k, digitSeq b x (i + j) = w j) ↔ N = wall_wordVal b k w := by
    constructor
    · intro h
      have h' : w = fun j => (N / b ^ (k - 1 - j.val)) % b := by
        funext j
        rw [← hdig j, h j]
      rw [h', wall_wordVal_digits b hbpos k N hN_lt]
    · intro hN j
      rw [hdig j, hN]
      exact wall_digits_wordVal b hbpos k w hw j
  rw [hstep1]
  have hstep2 : N = wall_wordVal b k w ↔
      (wall_wordVal b k w : ℝ) ≤ (b : ℝ) ^ k * u ∧
      (b : ℝ) ^ k * u < (wall_wordVal b k w : ℝ) + 1 := by
    exact Nat.floor_eq_iff (mul_nonneg (le_of_lt hbk_pos) hu0)
  rw [hstep2, Set.mem_Ico]
  constructor
  · rintro ⟨hlo, hhi⟩
    refine ⟨(div_le_iff₀ hbk_pos).mpr ?_, (lt_div_iff₀ hbk_pos).mpr ?_⟩
    · linarith
    · push_cast
      linarith
  · rintro ⟨hlo, hhi⟩
    refine ⟨?_, ?_⟩
    · have := (div_le_iff₀ hbk_pos).mp hlo
      linarith
    · have := (lt_div_iff₀ hbk_pos).mp hhi
      push_cast at this
      linarith

private lemma wall_tendsto_dyadic_of_normal (b : ℕ) (hb : 2 ≤ b) (x : ℝ)
    (hnorm : IsNormalInBase b x) (k a : ℕ) (ha : a < b ^ k) :
    Filter.Tendsto
      (fun n : ℕ =>
        (((Finset.range n).filter (fun i =>
          Int.fract ((b : ℝ) ^ i * x) ∈
            Set.Ico ((a : ℝ) / (b : ℝ) ^ k) (((a + 1 : ℕ) : ℝ) / (b : ℝ) ^ k))).card : ℝ) / n)
      Filter.atTop
      (nhds (1 / (b : ℝ) ^ k)) := by
  have hbpos : 0 < b := by omega
  let w : Fin k → ℕ := fun j => (a / b ^ (k - 1 - j.val)) % b
  have hw : ∀ j, w j < b := fun j => Nat.mod_lt _ hbpos
  have hval : wall_wordVal b k w = a := wall_wordVal_digits b hbpos k a ha
  have hlim := (wall_isNormalInBase_iff b x).mp hnorm k w hw
  have heq : ∀ n : ℕ,
      (Finset.range n).filter (fun i => ∀ j : Fin k, digitSeq b x (i + j) = w j) =
      (Finset.range n).filter (fun i =>
        Int.fract ((b : ℝ) ^ i * x) ∈
          Set.Ico ((a : ℝ) / (b : ℝ) ^ k) (((a + 1 : ℕ) : ℝ) / (b : ℝ) ^ k)) := by
    intro n
    ext i
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hi, h⟩
      refine ⟨hi, ?_⟩
      have := (wall_digits_iff_mem_Ico b hb x k i w hw).mp h
      rwa [hval] at this
    · rintro ⟨hi, h⟩
      refine ⟨hi, (wall_digits_iff_mem_Ico b hb x k i w hw).mpr ?_⟩
      rwa [hval]
  simpa only [heq] using hlim

private lemma wall_dyadic_disjoint {M : ℝ} (hM : 0 < M) {a₁ a₂ : ℕ} (hne : a₁ ≠ a₂) :
    Disjoint
      (Set.Ico ((a₁ : ℝ) / M) (((a₁ + 1 : ℕ) : ℝ) / M))
      (Set.Ico ((a₂ : ℝ) / M) (((a₂ + 1 : ℕ) : ℝ) / M)) := by
  rw [Set.disjoint_left]
  intro y hy₁ hy₂
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have hle : ((a₁ + 1 : ℕ) : ℝ) ≤ (a₂ : ℝ) := by exact_mod_cast hlt
    have hdiv : ((a₁ + 1 : ℕ) : ℝ) / M ≤ (a₂ : ℝ) / M :=
      div_le_div_of_nonneg_right hle (le_of_lt hM)
    linarith [hy₁.2, hy₂.1]
  · have hle : ((a₂ + 1 : ℕ) : ℝ) ≤ (a₁ : ℝ) := by exact_mod_cast hgt
    have hdiv : ((a₂ + 1 : ℕ) : ℝ) / M ≤ (a₁ : ℝ) / M :=
      div_le_div_of_nonneg_right hle (le_of_lt hM)
    linarith [hy₂.2, hy₁.1]

private lemma wall_tendsto_dyadic_union (b : ℕ) (hb : 2 ≤ b) (x : ℝ)
    (hnorm : IsNormalInBase b x) (k : ℕ) (S : Finset ℕ) (hS : ∀ a ∈ S, a < b ^ k) :
    Filter.Tendsto
      (fun n : ℕ =>
        (((Finset.range n).filter (fun i =>
          ∃ a ∈ S, Int.fract ((b : ℝ) ^ i * x) ∈
            Set.Ico ((a : ℝ) / (b : ℝ) ^ k) (((a + 1 : ℕ) : ℝ) / (b : ℝ) ^ k))).card : ℝ) / n)
      Filter.atTop
      (nhds ((S.card : ℝ) / (b : ℝ) ^ k)) := by
  have hbk_pos : (0 : ℝ) < (b : ℝ) ^ k := by positivity
  have hcard : ∀ n : ℕ,
      (((Finset.range n).filter (fun i =>
        ∃ a ∈ S, Int.fract ((b : ℝ) ^ i * x) ∈
          Set.Ico ((a : ℝ) / (b : ℝ) ^ k) (((a + 1 : ℕ) : ℝ) / (b : ℝ) ^ k))).card : ℝ) / n =
      ∑ a ∈ S, (((Finset.range n).filter (fun i =>
        Int.fract ((b : ℝ) ^ i * x) ∈
          Set.Ico ((a : ℝ) / (b : ℝ) ^ k) (((a + 1 : ℕ) : ℝ) / (b : ℝ) ^ k))).card : ℝ) / n := by
    intro n
    rw [← Finset.sum_div]
    congr 1
    have hset :
        (Finset.range n).filter (fun i =>
          ∃ a ∈ S, Int.fract ((b : ℝ) ^ i * x) ∈
            Set.Ico ((a : ℝ) / (b : ℝ) ^ k) (((a + 1 : ℕ) : ℝ) / (b : ℝ) ^ k)) =
        S.biUnion (fun a => (Finset.range n).filter (fun i =>
          Int.fract ((b : ℝ) ^ i * x) ∈
            Set.Ico ((a : ℝ) / (b : ℝ) ^ k) (((a + 1 : ℕ) : ℝ) / (b : ℝ) ^ k))) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_biUnion]
      tauto
    have hdisj : Set.PairwiseDisjoint (S : Set ℕ) (fun a => (Finset.range n).filter (fun i =>
        Int.fract ((b : ℝ) ^ i * x) ∈
          Set.Ico ((a : ℝ) / (b : ℝ) ^ k) (((a + 1 : ℕ) : ℝ) / (b : ℝ) ^ k))) := by
      intro a₁ _ a₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro i hi₁ hi₂
      simp only [Finset.mem_filter] at hi₁ hi₂
      exact Set.disjoint_left.mp (wall_dyadic_disjoint hbk_pos hne) hi₁.2 hi₂.2
    rw [hset, Finset.card_biUnion hdisj]
    push_cast
    rfl
  have hsum : Filter.Tendsto
      (fun n : ℕ => ∑ a ∈ S, (((Finset.range n).filter (fun i =>
        Int.fract ((b : ℝ) ^ i * x) ∈
          Set.Ico ((a : ℝ) / (b : ℝ) ^ k) (((a + 1 : ℕ) : ℝ) / (b : ℝ) ^ k))).card : ℝ) / n)
      Filter.atTop
      (nhds (∑ _a ∈ S, (1 / (b : ℝ) ^ k))) :=
    tendsto_finsetSum S fun a ha => wall_tendsto_dyadic_of_normal b hb x hnorm k a (hS a ha)
  have hlim_eq : ∑ _a ∈ S, (1 / (b : ℝ) ^ k) = (S.card : ℝ) / (b : ℝ) ^ k := by
    simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  rw [hlim_eq] at hsum
  exact hsum.congr fun n => (hcard n).symm

private lemma wall_forward (b : ℕ) (hb : 2 ≤ b) (x : ℝ)
    (hnorm : IsNormalInBase b x) :
    IsEquidistributedModuloOne fun n => (b : ℝ) ^ n * x := by
  rw [wall_isEquidistributedModuloOne_iff]
  intro c d hcd hsub
  have hc0 : 0 ≤ c := (hsub ⟨le_rfl, hcd⟩).1
  have hd1 : d ≤ 1 := (hsub ⟨hcd, le_rfl⟩).2
  have hd0 : 0 ≤ d := le_trans hc0 hcd
  have htarget : (d - c) / (1 - 0) = d - c := by ring
  rw [htarget, Metric.tendsto_atTop]
  intro ε hε
  have hb1 : (1 : ℝ) / (b : ℝ) < 1 := by
    rw [div_lt_one (by positivity)]
    exact_mod_cast (by omega : 1 < b)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < ε / 4) hb1
  set M : ℕ := b ^ k
  have hMR : (M : ℝ) = (b : ℝ) ^ k := by push_cast [M]; rfl
  have hMpos : (0 : ℝ) < (M : ℝ) := by rw [hMR]; positivity
  have h2M : 2 / (M : ℝ) < ε / 2 := by
    have h1M : 1 / (M : ℝ) < ε / 4 := by
      rw [hMR]
      simpa [one_div, inv_pow] using hk
    have h2eq : 2 / (M : ℝ) = 2 * (1 / (M : ℝ)) := by ring
    linarith
  set S_hi : Finset ℕ := Finset.Ico ⌊c * (M : ℝ)⌋₊ (min M (⌊d * (M : ℝ)⌋₊ + 1))
  set S_lo : Finset ℕ := Finset.Ico (⌊c * (M : ℝ)⌋₊ + 1) ⌊d * (M : ℝ)⌋₊
  have hS_hi_lt : ∀ a ∈ S_hi, a < b ^ k := by
    intro a ha
    simp only [S_hi, Finset.mem_Ico] at ha
    exact lt_of_lt_of_le ha.2 (min_le_left _ _)
  have hS_lo_lt : ∀ a ∈ S_lo, a < b ^ k := by
    intro a ha
    simp only [S_lo, Finset.mem_Ico] at ha
    have hfl : ⌊d * (M : ℝ)⌋₊ ≤ M := Nat.floor_le_of_le (by nlinarith)
    exact lt_of_lt_of_le ha.2 hfl
  have h_upper_incl : ∀ m : ℕ,
      Int.fract ((b : ℝ) ^ m * x) ∈ Set.Icc c d →
      ∃ a ∈ S_hi, Int.fract ((b : ℝ) ^ m * x) ∈
        Set.Ico ((a : ℝ) / (b : ℝ) ^ k) (((a + 1 : ℕ) : ℝ) / (b : ℝ) ^ k) := by
    intro m hm
    set y : ℝ := Int.fract ((b : ℝ) ^ m * x)
    have hy0 : 0 ≤ y := Int.fract_nonneg _
    have hy1 : y < 1 := Int.fract_lt_one _
    set a : ℕ := ⌊y * (M : ℝ)⌋₊
    refine ⟨a, ?_, ?_⟩
    · simp only [S_hi, Finset.mem_Ico]
      refine ⟨Nat.floor_mono (mul_le_mul_of_nonneg_right hm.1 (le_of_lt hMpos)), lt_min ?_ ?_⟩
      · rw [Nat.floor_lt (mul_nonneg hy0 (le_of_lt hMpos))]
        nlinarith
      · have hle : a ≤ ⌊d * (M : ℝ)⌋₊ :=
          Nat.floor_mono (mul_le_mul_of_nonneg_right hm.2 (le_of_lt hMpos))
        omega
    · rw [← hMR, Set.mem_Ico]
      refine ⟨(div_le_iff₀ hMpos).mpr (Nat.floor_le (mul_nonneg hy0 (le_of_lt hMpos))),
              (lt_div_iff₀ hMpos).mpr ?_⟩
      push_cast
      exact Nat.lt_floor_add_one (y * (M : ℝ))
  have h_lower_incl : ∀ m : ℕ,
      (∃ a ∈ S_lo, Int.fract ((b : ℝ) ^ m * x) ∈
        Set.Ico ((a : ℝ) / (b : ℝ) ^ k) (((a + 1 : ℕ) : ℝ) / (b : ℝ) ^ k)) →
      Int.fract ((b : ℝ) ^ m * x) ∈ Set.Icc c d := by
    rintro m ⟨a, ha, hmem⟩
    simp only [S_lo, Finset.mem_Ico] at ha
    rw [← hMR, Set.mem_Ico] at hmem
    have hlo : c ≤ (a : ℝ) / (M : ℝ) := by
      rw [le_div_iff₀ hMpos]
      have h1 : c * (M : ℝ) < (⌊c * (M : ℝ)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      have h2 : ((⌊c * (M : ℝ)⌋₊ + 1 : ℕ) : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha.1
      push_cast at h2
      linarith
    have hhi : ((a + 1 : ℕ) : ℝ) / (M : ℝ) ≤ d := by
      rw [div_le_iff₀ hMpos]
      have h1 : ((a + 1 : ℕ) : ℝ) ≤ (⌊d * (M : ℝ)⌋₊ : ℝ) := by exact_mod_cast ha.2
      have h2 : (⌊d * (M : ℝ)⌋₊ : ℝ) ≤ d * (M : ℝ) := Nat.floor_le (mul_nonneg hd0 (le_of_lt hMpos))
      linarith
    exact ⟨le_trans hlo hmem.1, le_trans (le_of_lt hmem.2) hhi⟩
  have hcard_hi : (S_hi.card : ℝ) / (b : ℝ) ^ k ≤ (d - c) + 2 / (M : ℝ) := by
    rw [← hMR, div_le_iff₀ hMpos]
    have hlo_le : ⌊c * (M : ℝ)⌋₊ ≤ min M (⌊d * (M : ℝ)⌋₊ + 1) := by
      refine le_min (Nat.floor_le_of_le (by nlinarith)) ?_
      have : ⌊c * (M : ℝ)⌋₊ ≤ ⌊d * (M : ℝ)⌋₊ :=
        Nat.floor_mono (mul_le_mul_of_nonneg_right hcd (le_of_lt hMpos))
      omega
    have hcard_eq : (S_hi.card : ℝ) =
        ((min M (⌊d * (M : ℝ)⌋₊ + 1) : ℕ) : ℝ) - (⌊c * (M : ℝ)⌋₊ : ℝ) := by
      simp only [S_hi, Nat.card_Ico]
      rw [Nat.cast_sub hlo_le]
    have hmin_le : ((min M (⌊d * (M : ℝ)⌋₊ + 1) : ℕ) : ℝ) ≤ (⌊d * (M : ℝ)⌋₊ : ℝ) + 1 := by
      have : min M (⌊d * (M : ℝ)⌋₊ + 1) ≤ ⌊d * (M : ℝ)⌋₊ + 1 := min_le_right _ _
      exact_mod_cast this
    have hd_fl : (⌊d * (M : ℝ)⌋₊ : ℝ) ≤ d * (M : ℝ) := Nat.floor_le (mul_nonneg hd0 (le_of_lt hMpos))
    have hc_fl : c * (M : ℝ) < (⌊c * (M : ℝ)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hdiv_cancel : (2 / (M : ℝ)) * (M : ℝ) = 2 := div_mul_cancel₀ 2 (ne_of_gt hMpos)
    linarith
  have hcard_lo : (d - c) - 2 / (M : ℝ) ≤ (S_lo.card : ℝ) / (b : ℝ) ^ k := by
    rw [← hMR, le_div_iff₀ hMpos]
    have hsub_le : (⌊d * (M : ℝ)⌋₊ : ℝ) - ((⌊c * (M : ℝ)⌋₊ + 1 : ℕ) : ℝ) ≤ (S_lo.card : ℝ) := by
      simp only [S_lo, Nat.card_Ico]
      by_cases hle : ⌊c * (M : ℝ)⌋₊ + 1 ≤ ⌊d * (M : ℝ)⌋₊
      · rw [Nat.cast_sub hle]
      · have hzero : ⌊d * (M : ℝ)⌋₊ - (⌊c * (M : ℝ)⌋₊ + 1) = 0 := Nat.sub_eq_zero_of_le (by omega)
        rw [hzero, Nat.cast_zero]
        have hlt : (⌊d * (M : ℝ)⌋₊ : ℝ) < ((⌊c * (M : ℝ)⌋₊ + 1 : ℕ) : ℝ) := by
          exact_mod_cast (show ⌊d * (M : ℝ)⌋₊ < ⌊c * (M : ℝ)⌋₊ + 1 by omega)
        linarith
    have hd_fl : d * (M : ℝ) < (⌊d * (M : ℝ)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hc_fl : (⌊c * (M : ℝ)⌋₊ : ℝ) ≤ c * (M : ℝ) := Nat.floor_le (mul_nonneg hc0 (le_of_lt hMpos))
    have hdiv_cancel : (2 / (M : ℝ)) * (M : ℝ) = 2 := div_mul_cancel₀ 2 (ne_of_gt hMpos)
    push_cast at hsub_le
    linarith
  have hlim_hi := Metric.tendsto_atTop.mp (wall_tendsto_dyadic_union b hb x hnorm k S_hi hS_hi_lt)
    (ε / 2) (by positivity)
  have hlim_lo := Metric.tendsto_atTop.mp (wall_tendsto_dyadic_union b hb x hnorm k S_lo hS_lo_lt)
    (ε / 2) (by positivity)
  obtain ⟨N₁, hN₁⟩ := hlim_hi
  obtain ⟨N₂, hN₂⟩ := hlim_lo
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have hdist_hi := hN₁ n (le_trans (le_max_left _ _) hn)
  have hdist_lo := hN₂ n (le_trans (le_max_right _ _) hn)
  rw [Real.dist_eq, abs_lt] at hdist_hi hdist_lo ⊢
  have hle_hi :
      (((Finset.range n).filter (fun m => Int.fract ((b : ℝ) ^ m * x) ∈ Set.Icc c d)).card : ℝ) / n ≤
      (((Finset.range n).filter (fun m =>
        ∃ a ∈ S_hi, Int.fract ((b : ℝ) ^ m * x) ∈
          Set.Ico ((a : ℝ) / (b : ℝ) ^ k) (((a + 1 : ℕ) : ℝ) / (b : ℝ) ^ k))).card : ℝ) / n := by
    refine div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (Finset.card_le_card fun m hm => ?_)) (Nat.cast_nonneg n)
    simp only [Finset.mem_filter] at hm ⊢
    exact ⟨hm.1, h_upper_incl m hm.2⟩
  have hle_lo :
      (((Finset.range n).filter (fun m =>
        ∃ a ∈ S_lo, Int.fract ((b : ℝ) ^ m * x) ∈
          Set.Ico ((a : ℝ) / (b : ℝ) ^ k) (((a + 1 : ℕ) : ℝ) / (b : ℝ) ^ k))).card : ℝ) / n ≤
      (((Finset.range n).filter (fun m => Int.fract ((b : ℝ) ^ m * x) ∈ Set.Icc c d)).card : ℝ) / n := by
    refine div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (Finset.card_le_card fun m hm => ?_)) (Nat.cast_nonneg n)
    simp only [Finset.mem_filter] at hm ⊢
    exact ⟨hm.1, h_lower_incl m hm.2⟩
  constructor <;> linarith

private lemma wall_backward (b : ℕ) (hb : 2 ≤ b) (x : ℝ)
    (heq : IsEquidistributedModuloOne fun n => (b : ℝ) ^ n * x) :
    IsNormalInBase b x := by
  rw [wall_isEquidistributedModuloOne_iff] at heq
  rw [wall_isNormalInBase_iff]
  intro k w hw
  have hbk_pos : (0 : ℝ) < (b : ℝ) ^ k := by positivity
  set a : ℕ := wall_wordVal b k w
  have ha_lt : a < b ^ k := wall_wordVal_lt b k w hw
  set c : ℝ := (a : ℝ) / (b : ℝ) ^ k
  set d : ℝ := ((a + 1 : ℕ) : ℝ) / (b : ℝ) ^ k
  have hc0 : 0 ≤ c := by positivity
  have hcd : c ≤ d := by
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hbk_pos)
    push_cast
    linarith
  have hd1 : d ≤ 1 := by
    rw [div_le_one hbk_pos]
    exact_mod_cast (show a + 1 ≤ b ^ k by omega)
  have hsub_cd : Set.Icc c d ⊆ Set.Icc 0 1 := fun y hy => ⟨le_trans hc0 hy.1, le_trans hy.2 hd1⟩
  have hsub_dd : Set.Icc d d ⊆ Set.Icc 0 1 :=
    fun y hy => ⟨le_trans (le_trans hc0 hcd) hy.1, le_trans hy.2 hd1⟩
  have hlim_cd := heq c d hcd hsub_cd
  have hlim_dd := heq d d le_rfl hsub_dd
  have hlim_sub := hlim_cd.sub hlim_dd
  have hval_lim : (d - c) / (1 - 0) - (d - d) / (1 - 0) = 1 / (b : ℝ) ^ k := by
    simp only [c, d]
    field_simp
    push_cast
    ring
  rw [hval_lim] at hlim_sub
  refine hlim_sub.congr fun n => ?_
  have hfilter_eq :
      (Finset.range n).filter (fun i => ∀ j : Fin k, digitSeq b x (i + j) = w j) =
      (Finset.range n).filter (fun i => Int.fract ((b : ℝ) ^ i * x) ∈ Set.Ico c d) := by
    ext i
    simp only [Finset.mem_filter]
    exact and_congr_right fun _ => wall_digits_iff_mem_Ico b hb x k i w hw
  have hdisj : Disjoint
      ((Finset.range n).filter (fun i => Int.fract ((b : ℝ) ^ i * x) ∈ Set.Ico c d))
      ((Finset.range n).filter (fun i => Int.fract ((b : ℝ) ^ i * x) ∈ Set.Icc d d)) := by
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    simp only [Finset.mem_filter, Set.mem_Ico, Set.mem_Icc] at hi₁ hi₂
    linarith [hi₁.2.2, hi₂.2.1]
  have hunion :
      (Finset.range n).filter (fun i => Int.fract ((b : ℝ) ^ i * x) ∈ Set.Icc c d) =
      (Finset.range n).filter (fun i => Int.fract ((b : ℝ) ^ i * x) ∈ Set.Ico c d) ∪
      (Finset.range n).filter (fun i => Int.fract ((b : ℝ) ^ i * x) ∈ Set.Icc d d) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_union, Set.mem_Icc, Set.mem_Ico]
    constructor
    · rintro ⟨hi, hlo, hhi⟩
      rcases lt_or_eq_of_le hhi with hlt | heq_d
      · exact Or.inl ⟨hi, hlo, hlt⟩
      · exact Or.inr ⟨hi, le_of_eq heq_d.symm, hhi⟩
    · rintro (⟨hi, hlo, hlt⟩ | ⟨hi, hlo, hhi⟩)
      · exact ⟨hi, hlo, le_of_lt hlt⟩
      · exact ⟨hi, by linarith, hhi⟩
  have hcard :
      ((Finset.range n).filter (fun i => Int.fract ((b : ℝ) ^ i * x) ∈ Set.Icc c d)).card =
      ((Finset.range n).filter (fun i => Int.fract ((b : ℝ) ^ i * x) ∈ Set.Ico c d)).card +
      ((Finset.range n).filter (fun i => Int.fract ((b : ℝ) ^ i * x) ∈ Set.Icc d d)).card := by
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  rw [hfilter_eq, ← sub_div, hcard]
  push_cast
  ring

theorem isNormalInBase_iff_isEquidistributedModuloOne (b : ℕ) (hb : 2 ≤ b) (x : ℝ) :
    IsNormalInBase b x ↔ IsEquidistributedModuloOne fun n => (b : ℝ) ^ n * x :=
  ⟨wall_forward b hb x, wall_backward b hb x⟩

end OpenProofs.AlgebraicNormality
