import Mathlib
import Mathlib.Data.Nat.Periodic
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Algebra.BigOperators.Field
import Mathlib.NumberTheory.SumPrimeReciprocals

/-! MIT-licensed source draft for the linear-scale divisor-window bound. -/

/- Source unit: Basic.lean; Will Blair, MIT License, commit 4f915a323443bfb1709a6805a013812016dca88a. -/
section
/-!
# Erdős Problem 450: a precise uniform-in-`x` formulation

The 1980 source asks how large `y = y(ε,n)` must be so that the number of
integers in `(x,x+y)` having a divisor in `(n,2n)` is at most `ε y`.  The
source does not write a quantifier on `x`; this file pins down the natural
uniform interpretation `∀ x : ℕ`.  The definitions are intentionally exact:
both intervals are open and the right side is the real number `ε * y`.

Because the published problem is an interrogative rather than a proposition,
`IsSufficientScale Y` is the proposition to prove for any proposed quantitative
answer `Y`.  Lower-bound/optimality claims should be stated separately in terms
of `UniformlySparse`.
-/

namespace OpenProofs.Lib.P450Imported

/-- `m` has a positive natural-number divisor strictly between `n` and `2n`. -/
def HasMediumDivisor (n m : ℕ) : Prop :=
  ∃ d : ℕ, n < d ∧ d < 2 * n ∧ d ∣ m

/-- The integers strictly between `x` and `x+y` that have a divisor in
`(n,2n)`. -/
noncomputable def badIntegers (n x y : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ioo x (x + y)).filter (HasMediumDivisor n)

/-- The exact number of such integers in the open interval `(x,x+y)`. -/
noncomputable def localCount (n x y : ℕ) : ℕ :=
  (badIntegers n x y).card

/-- The requested inequality for one length `y`, uniformly over every
nonnegative integral translate `x`. -/
def UniformlySparse (ε : ℝ) (n y : ℕ) : Prop :=
  ∀ x : ℕ, (localCount n x y : ℝ) ≤ ε * (y : ℝ)

/-- The uniform specification unfolds to the source's exact cardinality
inequality.  This small theorem is the machine-checkable pin for the verifier. -/
theorem uniformlySparse_iff (ε : ℝ) (n y : ℕ) :
    UniformlySparse ε n y ↔
      ∀ x : ℕ, ((badIntegers n x y).card : ℝ) ≤ ε * (y : ℝ) := by
  rfl

/-- A function `Y(ε,n)` is a sufficient asymptotic scale if, for every fixed
positive `ε`, all sufficiently large `n` and every integral length
`y ≥ Y(ε,n)` satisfy the requested estimate uniformly in `x`.

This formalizes the conventional meaning of "how large must `y` be" as a
sufficient threshold.  A sharp answer additionally needs a matching theorem
showing that smaller scales fail. -/
def IsSufficientScale (Y : ℝ → ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ y : ℕ, Y ε n ≤ y → UniformlySparse ε n y

/-- The exact-length version, retained because the original wording can also be
read as asking only for one selected length rather than every larger length. -/
def IsSelectedLengthAnswer (Y : ℝ → ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → UniformlySparse ε n (Y ε n)

end OpenProofs.Lib.P450Imported
end

/- Source unit: PeriodicBounds.lean; Will Blair, MIT License, commit 4f915a323443bfb1709a6805a013812016dca88a. -/
section
namespace OpenProofs.Lib.P450Imported

/-- A convenient common period for all divisibility classes in `(n,2n)`. -/
def commonPeriod (n : ℕ) : ℕ := Nat.factorial (2 * n)

/-- The common period is always positive. -/
theorem commonPeriod_pos (n : ℕ) : 0 < commonPeriod n := by
  exact Nat.factorial_pos _

/-- Having a divisor in `(n,2n)` is periodic with period `(2n)!`. -/
theorem hasMediumDivisor_periodic (n : ℕ) :
    Function.Periodic (HasMediumDivisor n) (commonPeriod n) := by
  intro m
  apply propext
  constructor
  · rintro ⟨d, hnd, hd2, hdiv⟩
    have hdpos : 0 < d := lt_of_le_of_lt (Nat.zero_le n) hnd
    have hdP : d ∣ commonPeriod n :=
      Nat.dvd_factorial hdpos (le_of_lt hd2)
    refine ⟨d, hnd, hd2, ?_⟩
    have hs := Nat.dvd_sub hdiv hdP
    simpa [commonPeriod] using hs
  · rintro ⟨d, hnd, hd2, hdiv⟩
    have hdpos : 0 < d := lt_of_le_of_lt (Nat.zero_le n) hnd
    have hdP : d ∣ commonPeriod n :=
      Nat.dvd_factorial hdpos (le_of_lt hd2)
    exact ⟨d, hnd, hd2, dvd_add hdiv hdP⟩

/-- Exact number of bad residue classes in one common period. -/
noncomputable def periodCount (n : ℕ) : ℕ := by
  classical
  exact Nat.count (HasMediumDivisor n) (commonPeriod n)

/-- A general periodic predicate has exactly `q` times its one-period count in
any half-open interval of length `q*a`. -/
theorem periodic_filter_Ico_mul (p : ℕ → Prop) [DecidablePred p]
    {a : ℕ} (hp : Function.Periodic p a) (q x : ℕ) :
    ((Finset.Ico x (x + q * a)).filter p).card = q * Nat.count p a := by
  induction q with
  | zero => simp
  | succ q ih =>
      let b := x + q * a
      let c := x + (q + 1) * a
      have hxb : x ≤ b := by
        dsimp [b]
        exact Nat.le_add_right x (q * a)
      have hc : c = b + a := by
        dsimp [b, c]
        ring
      have hbc : b ≤ c := by
        rw [hc]
        exact Nat.le_add_right b a
      have hu : Finset.Ico x b ∪ Finset.Ico b c = Finset.Ico x c :=
        Finset.Ico_union_Ico_eq_Ico hxb hbc
      have hd : Disjoint ((Finset.Ico x b).filter p) ((Finset.Ico b c).filter p) :=
        Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive x b c)
      change ((Finset.Ico x c).filter p).card = (q + 1) * Nat.count p a
      rw [← hu, Finset.filter_union, Finset.card_union_of_disjoint hd]
      have hfirst : ((Finset.Ico x b).filter p).card = q * Nat.count p a := by
        simpa [b] using ih
      have hsecond : ((Finset.Ico b c).filter p).card = Nat.count p a := by
        rw [hc]
        exact Nat.filter_Ico_card_eq_of_periodic b a p hp
      rw [hfirst, hsecond]
      simp [Nat.add_mul]

/-- Crude but exact transference bound for any periodic predicate: a length-`l`
block is contained in at most `l/a+1` complete periods. -/
theorem periodic_filter_Ico_le (p : ℕ → Prop) [DecidablePred p]
    {a : ℕ} (ha : 0 < a) (hp : Function.Periodic p a) (x l : ℕ) :
    ((Finset.Ico x (x + l)).filter p).card ≤
      (l / a + 1) * Nat.count p a := by
  let q := l / a + 1
  have hl : l ≤ q * a := by
    have hmod : l % a < a := Nat.mod_lt l ha
    have hdecomp : a * (l / a) + l % a = l := Nat.div_add_mod l a
    have hlt : l < (l / a + 1) * a := by
      calc
        l = a * (l / a) + l % a := hdecomp.symm
        _ < a * (l / a) + a := Nat.add_lt_add_left hmod _
        _ = (l / a + 1) * a := by ring
    dsimp [q]
    exact le_of_lt hlt
  have hsub : Finset.Ico x (x + l) ⊆ Finset.Ico x (x + q * a) := by
    intro z hz
    simp only [Finset.mem_Ico] at hz ⊢
    omega
  have hfsub : (Finset.Ico x (x + l)).filter p ⊆
      (Finset.Ico x (x + q * a)).filter p := by
    intro z hz
    simp only [Finset.mem_filter] at hz ⊢
    exact ⟨hsub hz.1, hz.2⟩
  calc
    ((Finset.Ico x (x + l)).filter p).card
        ≤ ((Finset.Ico x (x + q * a)).filter p).card := Finset.card_le_card hfsub
    _ = q * Nat.count p a := periodic_filter_Ico_mul p hp q x
    _ = (l / a + 1) * Nat.count p a := rfl

/-- Specialized local-count upper bound.  The open interval has `y-1`
interior integral offsets, so it is covered by at most
`(y-1)/(2n)! + 1` complete periods. -/
theorem localCount_le_period_blocks (n x y : ℕ) :
    localCount n x y ≤
      ((y - 1) / commonPeriod n + 1) * periodCount n := by
  classical
  rcases y with _ | y
  · simp [localCount, badIntegers]
  · have heq : Finset.Ioo x (x + (y + 1)) = Finset.Ico (x + 1) (x + 1 + y) := by
      ext z
      simp only [Finset.mem_Ioo, Finset.mem_Ico]
      omega
    unfold localCount badIntegers
    rw [heq]
    simpa [periodCount] using
      periodic_filter_Ico_le (HasMediumDivisor n) (commonPeriod_pos n)
        (hasMediumDivisor_periodic n) (x + 1) y

/-- At the aligned lengths `q*(2n)!+1`, the open interval starting at zero
contains exactly `q` complete periods. -/
theorem localCount_period_aligned (n q : ℕ) :
    localCount n 0 (q * commonPeriod n + 1) = q * periodCount n := by
  classical
  have heq : Finset.Ioo 0 (q * commonPeriod n + 1) =
      Finset.Ico 1 (1 + q * commonPeriod n) := by
    ext z
    simp only [Finset.mem_Ioo, Finset.mem_Ico]
    omega
  unfold localCount badIntegers
  simp only [zero_add]
  rw [heq]
  simpa [periodCount] using
    periodic_filter_Ico_mul (HasMediumDivisor n)
      (hasMediumDivisor_periodic n) q 1

/-- Purely integral eventual upper bound for a rational target `a/b`: if the
period density is strictly below `a/b`, then all lengths beyond the explicit
(very large) threshold `b*A*P` work uniformly. -/
theorem eventually_localCount_fraction_of_periodCount_lt
    (n a b : ℕ)
    (hdensity : b * periodCount n < a * commonPeriod n) :
    ∃ Y : ℕ, ∀ y : ℕ, Y ≤ y → ∀ x : ℕ,
      b * localCount n x y ≤ a * y := by
  let P := commonPeriod n
  let A := periodCount n
  refine ⟨b * A * P, ?_⟩
  intro y hy x
  let Q := (y - 1) / P + 1
  have hcount : localCount n x y ≤ Q * A := by
    simpa [P, A, Q] using localCount_le_period_blocks n x y
  have hQP : P * Q ≤ y + P := by
    have hdiv : ((y - 1) / P) * P ≤ y - 1 := Nat.div_mul_le_self _ _
    calc
      P * Q = ((y - 1) / P) * P + P := by dsimp [Q]; ring
      _ ≤ (y - 1) + P := Nat.add_le_add_right hdiv P
      _ ≤ y + P := Nat.add_le_add_right (Nat.sub_le y 1) P
  have hgap : b * A + 1 ≤ a * P := by
    simpa [A, P] using hdensity
  have htail : b * A * (y + P) ≤ a * P * y := by
    calc
      b * A * (y + P) = b * A * y + b * A * P := by ring
      _ ≤ b * A * y + y := Nat.add_le_add_left hy (b * A * y)
      _ = (b * A + 1) * y := by ring
      _ ≤ (a * P) * y := Nat.mul_le_mul_right y hgap
      _ = a * P * y := rfl
  have hscaled : P * (b * localCount n x y) ≤ P * (a * y) := by
    calc
      P * (b * localCount n x y) = (P * b) * localCount n x y := by ring
      _ ≤ (P * b) * (Q * A) := Nat.mul_le_mul_left (P * b) hcount
      _ = (b * A) * (P * Q) := by ring
      _ ≤ (b * A) * (y + P) := Nat.mul_le_mul_left (b * A) hQP
      _ ≤ a * P * y := htail
      _ = P * (a * y) := by ring
  exact Nat.le_of_mul_le_mul_left hscaled (by simpa [P] using commonPeriod_pos n)

/-- Exact cast bridge for the rational targets used in the dichotomy. -/
theorem natCast_le_rational_mul_iff (a b c y : ℕ) (hb : 0 < b) :
    ((c : ℝ) ≤ (a : ℝ) / (b : ℝ) * (y : ℝ)) ↔ b * c ≤ a * y := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [div_mul_eq_mul_div, le_div_iff₀ hbR]
  norm_cast
  simp [Nat.mul_comm]

/-- Real-valued form of the eventual upper bound: every rational target above
the exact period density eventually works at all larger lengths. -/
theorem eventually_uniformlySparse_rational_of_periodCount_lt
    (n a b : ℕ) (hb : 0 < b)
    (hdensity : b * periodCount n < a * commonPeriod n) :
    ∃ Y : ℕ, ∀ y : ℕ, Y ≤ y →
      UniformlySparse ((a : ℝ) / (b : ℝ)) n y := by
  obtain ⟨Y, hY⟩ :=
    eventually_localCount_fraction_of_periodCount_lt n a b hdensity
  refine ⟨Y, ?_⟩
  intro y hy x
  exact (natCast_le_rational_mul_iff a b (localCount n x y) y hb).2
    (hY y hy x)

/-- If a rational target lies below the exact period density, arbitrarily large
lengths violate its corresponding integral count inequality. -/
theorem arbitrarily_large_fraction_violation_of_lt_periodCount
    (n a b : ℕ)
    (hdensity : a * commonPeriod n < b * periodCount n) :
    ∀ Y : ℕ, ∃ y : ℕ, Y ≤ y ∧
      a * y < b * localCount n 0 y := by
  intro Y
  let P := commonPeriod n
  let A := periodCount n
  let q := Y + a + 1
  let y := q * P + 1
  have hPpos : 0 < P := by simpa [P] using commonPeriod_pos n
  have hPone : 1 ≤ P := by omega
  have hy : Y ≤ y := by
    calc
      Y ≤ q := by dsimp [q]; omega
      _ ≤ q * P := le_mul_of_one_le_right' hPone
      _ ≤ q * P + 1 := Nat.le_add_right _ _
      _ = y := rfl
  have hgap : a * P + 1 ≤ b * A := by
    simpa [P, A] using hdensity
  have hqa : a < q := by dsimp [q]; omega
  have hstrict : a * y < b * (q * A) := by
    calc
      a * y = q * (a * P) + a := by dsimp [y]; ring
      _ < q * (a * P) + q := Nat.add_lt_add_left hqa _
      _ = q * (a * P + 1) := by ring
      _ ≤ q * (b * A) := Nat.mul_le_mul_left q hgap
      _ = b * (q * A) := by ring
  refine ⟨y, hy, ?_⟩
  rw [localCount_period_aligned n q]
  exact hstrict

/-- Real-valued obstruction: every rational target below the exact period
density fails at arbitrarily large lengths, so no sufficient threshold exists. -/
theorem arbitrarily_large_not_uniformlySparse_rational_of_lt_periodCount
    (n a b : ℕ) (hb : 0 < b)
    (hdensity : a * commonPeriod n < b * periodCount n) :
    ∀ Y : ℕ, ∃ y : ℕ, Y ≤ y ∧
      ¬ UniformlySparse ((a : ℝ) / (b : ℝ)) n y := by
  intro Y
  obtain ⟨y, hy, hbad⟩ :=
    arbitrarily_large_fraction_violation_of_lt_periodCount n a b hdensity Y
  refine ⟨y, hy, ?_⟩
  intro huniform
  have hle : b * localCount n 0 y ≤ a * y :=
    (natCast_le_rational_mul_iff a b (localCount n 0 y) y hb).1
      (huniform 0)
  exact (not_lt_of_ge hle) hbad

end OpenProofs.Lib.P450Imported
end

/- Source unit: MobiusDiscrepancy.lean; Will Blair, MIT License, commit 4f915a323443bfb1709a6805a013812016dca88a. -/
section
namespace OpenProofs.Lib.P450Imported

/-- LCM of the actual medium divisors; this is a far smaller common period than
`(2n)!` (though not asserted to be the least possible period). -/
def divisorPeriod (n : ℕ) : ℕ :=
  (Finset.Ioo n (2 * n)).lcm id

/-- The divisor-LCM period is positive, including when the indexing interval is
empty (whose LCM is one). -/
theorem divisorPeriod_pos (n : ℕ) : 0 < divisorPeriod n := by
  apply Nat.pos_of_ne_zero
  intro hzero
  rw [divisorPeriod, Finset.lcm_eq_zero_iff] at hzero
  obtain ⟨d, hdmem, hd0⟩ := hzero
  simp only [Finset.mem_Ioo] at hdmem
  dsimp at hd0
  omega

/-- Every medium divisor divides the divisor-LCM period. -/
theorem dvd_divisorPeriod {n d : ℕ} (hnd : n < d) (hd2 : d < 2 * n) :
    d ∣ divisorPeriod n := by
  apply Finset.dvd_lcm
  simpa only [Finset.mem_Ioo] using And.intro hnd hd2

/-- Exact 0/1 indicator, valued in the integers for Möbius inversion. -/
noncomputable def badIndicator (n m : ℕ) : ℤ := by
  classical
  exact if HasMediumDivisor n m then 1 else 0

/-- Möbius coefficient of the medium-divisor indicator on the divisor lattice. -/
noncomputable def mobiusCoeff (n q : ℕ) : ℤ :=
  ∑ x ∈ q.divisorsAntidiagonal,
    ArithmeticFunction.moebius x.1 * badIndicator n x.2

/-- Möbius inversion recovers the indicator from its coefficients. -/
theorem sum_mobiusCoeff_divisors (n g : ℕ) (hg : 0 < g) :
    (∑ q ∈ g.divisors, mobiusCoeff n q) = badIndicator n g := by
  apply (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq
      (f := mobiusCoeff n) (g := badIndicator n)).2
  · intro q hq
    rfl
  · exact hg

/-- Taking gcd with the common period preserves the bad-divisor predicate. -/
theorem hasMediumDivisor_gcd_divisorPeriod (n m : ℕ) :
    HasMediumDivisor n (Nat.gcd m (divisorPeriod n)) ↔
      HasMediumDivisor n m := by
  constructor
  · rintro ⟨d, hnd, hd2, hdg⟩
    exact ⟨d, hnd, hd2, dvd_trans hdg (Nat.gcd_dvd_left _ _)⟩
  · rintro ⟨d, hnd, hd2, hdm⟩
    exact ⟨d, hnd, hd2,
      (Nat.dvd_gcd_iff).2 ⟨hdm, dvd_divisorPeriod hnd hd2⟩⟩

/-- Expansion of the badness indicator as a signed sum of divisibility
indicators whose moduli divide the common period. -/
theorem badIndicator_eq_mobius_sum (n m : ℕ) :
    badIndicator n m =
      ∑ q ∈ (divisorPeriod n).divisors,
        if q ∣ m then mobiusCoeff n q else 0 := by
  classical
  let P := divisorPeriod n
  let g := Nat.gcd m P
  have hP : 0 < P := by simpa [P] using divisorPeriod_pos n
  have hg : 0 < g := Nat.gcd_pos_of_pos_right m hP
  have hsets : g.divisors = P.divisors.filter (fun q => q ∣ m) := by
    ext q
    constructor
    · intro hq
      have hqg : q ∣ Nat.gcd m P := by
        simpa only [g] using (Nat.mem_divisors.mp hq).1
      obtain ⟨hqm, hqP⟩ := (Nat.dvd_gcd_iff.mp hqg)
      exact Finset.mem_filter.mpr
        ⟨Nat.mem_divisors.mpr ⟨hqP, hP.ne'⟩, hqm⟩
    · intro hq
      obtain ⟨hqPmem, hqm⟩ := Finset.mem_filter.mp hq
      have hqP := (Nat.mem_divisors.mp hqPmem).1
      apply Nat.mem_divisors.mpr
      exact ⟨by simpa only [g] using Nat.dvd_gcd hqm hqP, hg.ne'⟩
  calc
    badIndicator n m = badIndicator n g := by
      simp only [badIndicator]
      rw [if_congr (hasMediumDivisor_gcd_divisorPeriod n m).symm rfl rfl]
    _ = ∑ q ∈ g.divisors, mobiusCoeff n q :=
      (sum_mobiusCoeff_divisors n g hg).symm
    _ = ∑ q ∈ P.divisors with q ∣ m, mobiusCoeff n q := by rw [← hsets]
    _ = ∑ q ∈ P.divisors, if q ∣ m then mobiusCoeff n q else 0 :=
      Finset.sum_filter _ _
    _ = ∑ q ∈ (divisorPeriod n).divisors,
          if q ∣ m then mobiusCoeff n q else 0 := by rfl

/-- Number of multiples of `q` in a half-open natural interval of length `l`. -/
def multipleCount (q x l : ℕ) : ℕ :=
  ((Finset.Ico x (x + l)).filter fun m => q ∣ m).card

/-- Divisibility by a positive modulus is periodic with that modulus. -/
theorem dvd_predicate_periodic (q : ℕ) :
    Function.Periodic (fun m : ℕ => q ∣ m) q := by
  intro m
  exact propext (Nat.dvd_add_iff_left (dvd_refl q)).symm

/-- In the canonical residue interval `[0,q)` there is exactly one multiple of
positive `q`, namely zero. -/
theorem count_dvd_one_period (q : ℕ) (hq : 0 < q) :
    Nat.count (fun m : ℕ => q ∣ m) q = 1 := by
  rw [Nat.count_eq_card_filter_range]
  have heq : (Finset.range q).filter (fun m => q ∣ m) = {0} := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨hmq, hdiv⟩
      exact Nat.eq_zero_of_dvd_of_lt hdiv hmq
    · rintro rfl
      exact ⟨hq, Nat.dvd_zero q⟩
  rw [heq, Finset.card_singleton]

/-- Every interval of length `l` contains either `⌊l/q⌋` or one more multiple
of a positive modulus `q`. -/
theorem multipleCount_floor_bounds (q x l : ℕ) (hq : 0 < q) :
    l / q ≤ multipleCount q x l ∧ multipleCount q x l ≤ l / q + 1 := by
  constructor
  · have hlen : (l / q) * q ≤ l := Nat.div_mul_le_self l q
    have hsub : Finset.Ico x (x + (l / q) * q) ⊆
        Finset.Ico x (x + l) := by
      intro m hm
      simp only [Finset.mem_Ico] at hm ⊢
      omega
    have hfsub :
        (Finset.Ico x (x + (l / q) * q)).filter (fun m => q ∣ m) ⊆
          (Finset.Ico x (x + l)).filter (fun m => q ∣ m) := by
      intro m hm
      exact Finset.mem_filter.mpr
        ⟨hsub (Finset.mem_filter.mp hm).1, (Finset.mem_filter.mp hm).2⟩
    have hcard := Finset.card_le_card hfsub
    rw [periodic_filter_Ico_mul (fun m : ℕ => q ∣ m)
      (dvd_predicate_periodic q) (l / q) x,
      count_dvd_one_period q hq, Nat.mul_one] at hcard
    exact hcard
  · simpa only [multipleCount, count_dvd_one_period q hq, Nat.mul_one] using
      periodic_filter_Ico_le (fun m : ℕ => q ∣ m) hq
        (dvd_predicate_periodic q) x l

/-- After scaling by any common multiple `P` of `q`, the multiple count differs
from its exact density term by at most one scaled unit `P`. -/
theorem multipleCount_scaled_discrepancy
    (P q x l : ℕ) (hP : 0 < P) (hqP : q ∣ P) :
    |(P : ℤ) * (multipleCount q x l : ℤ) -
        (P / q : ℕ) * (l : ℤ)| ≤ (P : ℤ) := by
  have hq : 0 < q := Nat.pos_of_dvd_of_pos hqP hP
  obtain ⟨hfloor, hceil⟩ := multipleCount_floor_bounds q x l hq
  have hqfloor : q * (l / q) ≤ l := by
    simpa [Nat.mul_comm] using Nat.div_mul_le_self l q
  have hlt : l < q * (l / q) + q := by
    have hmod := Nat.mod_lt l hq
    have hdecomp := Nat.div_add_mod l q
    omega
  have hupp : q * multipleCount q x l ≤ l + q := by
    calc
      q * multipleCount q x l ≤ q * (l / q + 1) :=
        Nat.mul_le_mul_left q hceil
      _ = q * (l / q) + q := by ring
      _ ≤ l + q := Nat.add_le_add_right hqfloor q
  have hlow : l ≤ q * multipleCount q x l + q := by
    calc
      l ≤ q * (l / q) + q := le_of_lt hlt
      _ ≤ q * multipleCount q x l + q :=
        Nat.add_le_add_right (Nat.mul_le_mul_left q hfloor) q
  have hbase :
      |(q : ℤ) * (multipleCount q x l : ℤ) - (l : ℤ)| ≤ (q : ℤ) := by
    have hlowZ : (l : ℤ) ≤
        (q : ℤ) * (multipleCount q x l : ℤ) + (q : ℤ) := by
      exact_mod_cast hlow
    have huppZ : (q : ℤ) * (multipleCount q x l : ℤ) ≤
        (l : ℤ) + (q : ℤ) := by
      exact_mod_cast hupp
    rw [abs_le]
    constructor <;> omega
  have hfactor :
      (P : ℤ) * (multipleCount q x l : ℤ) -
          ((P / q : ℕ) : ℤ) * (l : ℤ) =
        ((P / q : ℕ) : ℤ) *
          ((q : ℤ) * (multipleCount q x l : ℤ) - (l : ℤ)) := by
    have hcancel : q * (P / q) = P := Nat.mul_div_cancel' hqP
    have hcancelZ : (P : ℤ) = (q : ℤ) * ((P / q : ℕ) : ℤ) := by
      exact_mod_cast hcancel.symm
    rw [hcancelZ]
    ring
  rw [hfactor, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (P / q : ℕ))]
  calc
    (P / q : ℤ) *
        |(q : ℤ) * (multipleCount q x l : ℤ) - (l : ℤ)|
        ≤ (P / q : ℤ) * (q : ℤ) :=
      mul_le_mul_of_nonneg_left hbase (by positivity)
    _ = (P : ℤ) := by
      norm_cast
      simpa [Nat.mul_comm] using Nat.mul_div_cancel' hqP

/-- Summing the pointwise Möbius expansion and exchanging the two finite sums. -/
theorem sum_badIndicator_Ico (n x l : ℕ) :
    (∑ m ∈ Finset.Ico x (x + l), badIndicator n m) =
      ∑ q ∈ (divisorPeriod n).divisors,
        mobiusCoeff n q * (multipleCount q x l : ℤ) := by
  classical
  simp_rw [badIndicator_eq_mobius_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q hq
  calc
    (∑ m ∈ Finset.Ico x (x + l),
        if q ∣ m then mobiusCoeff n q else 0) =
        ∑ m ∈ Finset.Ico x (x + l),
          mobiusCoeff n q * (if q ∣ m then (1 : ℤ) else 0) := by
      apply Finset.sum_congr rfl
      intro m hm
      by_cases hqm : q ∣ m <;> simp [hqm]
    _ = mobiusCoeff n q *
        (∑ m ∈ Finset.Ico x (x + l), if q ∣ m then (1 : ℤ) else 0) := by
      rw [Finset.mul_sum]
    _ = mobiusCoeff n q * (multipleCount q x l : ℤ) := by
      rw [Finset.sum_boole]
      rfl

/-- Exact number of bad residue classes in the smaller divisor-LCM period. -/
noncomputable def divisorPeriodCount (n : ℕ) : ℕ := by
  classical
  exact Nat.count (HasMediumDivisor n) (divisorPeriod n)

/-- The ℓ¹ norm of the signed Möbius coefficients.  This, rather than the
period itself, controls interval discrepancy. -/
noncomputable def mobiusCoeffNorm (n : ℕ) : ℕ := by
  classical
  exact ∑ q ∈ (divisorPeriod n).divisors, (mobiusCoeff n q).natAbs

/-- Bad elements of a finite set, with classical decidability encapsulated in
a definition so statements do not depend on a choice of `DecidablePred`. -/
noncomputable def badFilter (n : ℕ) (s : Finset ℕ) : Finset ℕ := by
  classical
  exact s.filter (HasMediumDivisor n)

/-- A sum of the integer-valued badness indicator is exactly the cardinality
of the corresponding filtered set. -/
theorem sum_badIndicator_eq_filter_card (n : ℕ) (s : Finset ℕ) :
    (∑ m ∈ s, badIndicator n m) = ((badFilter n s).card : ℤ) := by
  classical
  simp only [badIndicator, badFilter]
  rw [Finset.sum_boole]

/-- A modulus dividing `P` occurs exactly `P/q` times in `[0,P)`. -/
theorem multipleCount_full_divisorPeriod (n q : ℕ)
    (hqmem : q ∈ (divisorPeriod n).divisors) :
    multipleCount q 0 (divisorPeriod n) = divisorPeriod n / q := by
  have hP : 0 < divisorPeriod n := divisorPeriod_pos n
  have hqP : q ∣ divisorPeriod n := (Nat.mem_divisors.mp hqmem).1
  have hq : 0 < q := Nat.pos_of_dvd_of_pos hqP hP
  have hmul := periodic_filter_Ico_mul (fun m : ℕ => q ∣ m)
    (dvd_predicate_periodic q) (divisorPeriod n / q) 0
  rw [count_dvd_one_period q hq, Nat.mul_one] at hmul
  have hcancel : divisorPeriod n / q * q = divisorPeriod n :=
    Nat.div_mul_cancel hqP
  simpa only [multipleCount, zero_add, hcancel] using hmul

/-- The complete-period count is the signed density numerator obtained from
Möbius inversion. -/
theorem divisorPeriodCount_eq_mobius_sum (n : ℕ) :
    (divisorPeriodCount n : ℤ) =
      ∑ q ∈ (divisorPeriod n).divisors,
        mobiusCoeff n q * ((divisorPeriod n / q : ℕ) : ℤ) := by
  classical
  calc
    (divisorPeriodCount n : ℤ) =
        ∑ m ∈ Finset.Ico 0 (divisorPeriod n), badIndicator n m := by
      rw [sum_badIndicator_eq_filter_card]
      simp only [divisorPeriodCount, Nat.count_eq_card_filter_range,
        Finset.range_eq_Ico, badFilter]
    _ = ∑ q ∈ (divisorPeriod n).divisors,
          mobiusCoeff n q * (multipleCount q 0 (divisorPeriod n) : ℤ) := by
      simpa only [zero_add] using sum_badIndicator_Ico n 0 (divisorPeriod n)
    _ = ∑ q ∈ (divisorPeriod n).divisors,
          mobiusCoeff n q * ((divisorPeriod n / q : ℕ) : ℤ) := by
      apply Finset.sum_congr rfl
      intro q hq
      rw [multipleCount_full_divisorPeriod n q hq]

/-- Algebraic identity expressing local discrepancy as the signed sum of the
individual divisibility discrepancies. -/
theorem mobius_discrepancy_identity (n x l : ℕ) :
    (divisorPeriod n : ℤ) *
          (∑ m ∈ Finset.Ico x (x + l), badIndicator n m) -
        (divisorPeriodCount n : ℤ) * (l : ℤ) =
      ∑ q ∈ (divisorPeriod n).divisors,
        mobiusCoeff n q *
          ((divisorPeriod n : ℤ) * (multipleCount q x l : ℤ) -
            ((divisorPeriod n / q : ℕ) : ℤ) * (l : ℤ)) := by
  rw [sum_badIndicator_Ico, divisorPeriodCount_eq_mobius_sum]
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro q hq
  ring

/-- Uniform interval-discrepancy theorem.  The error is the period times the
ℓ¹ norm of the Möbius coefficients; after division by the period, the count is
within `mobiusCoeffNorm n` of exact global-density prediction. -/
theorem mobius_discrepancy_Ico (n x l : ℕ) :
    |(divisorPeriod n : ℤ) * ((badFilter n (Finset.Ico x (x + l))).card : ℤ) -
        (divisorPeriodCount n : ℤ) * (l : ℤ)| ≤
      ((divisorPeriod n * mobiusCoeffNorm n : ℕ) : ℤ) := by
  rw [← sum_badIndicator_eq_filter_card,
    mobius_discrepancy_identity]
  calc
    |∑ q ∈ (divisorPeriod n).divisors,
        mobiusCoeff n q *
          ((divisorPeriod n : ℤ) * (multipleCount q x l : ℤ) -
            ((divisorPeriod n / q : ℕ) : ℤ) * (l : ℤ))| ≤
        ∑ q ∈ (divisorPeriod n).divisors,
          |mobiusCoeff n q *
            ((divisorPeriod n : ℤ) * (multipleCount q x l : ℤ) -
              ((divisorPeriod n / q : ℕ) : ℤ) * (l : ℤ))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ q ∈ (divisorPeriod n).divisors,
          (divisorPeriod n : ℤ) * ((mobiusCoeff n q).natAbs : ℤ) := by
      apply Finset.sum_le_sum
      intro q hq
      rw [abs_mul, ← Int.natCast_natAbs]
      have herr := multipleCount_scaled_discrepancy
        (divisorPeriod n) q x l (divisorPeriod_pos n)
        (Nat.mem_divisors.mp hq).1
      calc
        ((mobiusCoeff n q).natAbs : ℤ) *
            |(divisorPeriod n : ℤ) * (multipleCount q x l : ℤ) -
              ((divisorPeriod n / q : ℕ) : ℤ) * (l : ℤ)|
            ≤ ((mobiusCoeff n q).natAbs : ℤ) * (divisorPeriod n : ℤ) :=
          mul_le_mul_of_nonneg_left herr (by positivity)
        _ = (divisorPeriod n : ℤ) * ((mobiusCoeff n q).natAbs : ℤ) := by
          ring
    _ = ((divisorPeriod n * mobiusCoeffNorm n : ℕ) : ℤ) := by
      rw [← Finset.mul_sum]
      simp only [mobiusCoeffNorm]
      push_cast
      rfl

/-- One-sided natural-number form of the discrepancy estimate. -/
theorem badFilter_Ico_scaled_upper (n x l : ℕ) :
    divisorPeriod n * (badFilter n (Finset.Ico x (x + l))).card ≤
      divisorPeriodCount n * l + divisorPeriod n * mobiusCoeffNorm n := by
  have habs := mobius_discrepancy_Ico n x l
  have hone :
      (divisorPeriod n : ℤ) * ((badFilter n (Finset.Ico x (x + l))).card : ℤ) -
          (divisorPeriodCount n : ℤ) * (l : ℤ) ≤
        ((divisorPeriod n * mobiusCoeffNorm n : ℕ) : ℤ) :=
    le_trans (le_abs_self _) habs
  have hcast :
      ((divisorPeriod n * (badFilter n (Finset.Ico x (x + l))).card : ℕ) : ℤ) ≤
        ((divisorPeriodCount n * l +
          divisorPeriod n * mobiusCoeffNorm n : ℕ) : ℤ) := by
    push_cast
    omega
  exact_mod_cast hcast

/-- The original open interval is the half-open interval beginning at `x+1`
of length `y-1`. -/
theorem localCount_eq_badFilter_Ico (n x y : ℕ) :
    localCount n x y =
      (badFilter n (Finset.Ico (x + 1) (x + 1 + (y - 1)))).card := by
  classical
  have hinter : Finset.Ioo x (x + y) =
      Finset.Ico (x + 1) (x + 1 + (y - 1)) := by
    ext m
    simp only [Finset.mem_Ioo, Finset.mem_Ico]
    omega
  unfold localCount badIntegers badFilter
  rw [hinter]

/-- Main local transference inequality: uniformly in the translate, the local
count is at most its exact global-density term plus `mobiusCoeffNorm n`, after
scaling by the divisor-LCM period. -/
theorem localCount_mobius_scaled_upper (n x y : ℕ) :
    divisorPeriod n * localCount n x y ≤
      divisorPeriodCount n * (y - 1) +
        divisorPeriod n * mobiusCoeffNorm n := by
  rw [localCount_eq_badFilter_Ico]
  exact badFilter_Ico_scaled_upper n (x + 1) (y - 1)

/-- Pointwise form of the doubled-density transference estimate. -/
theorem localCount_fraction_of_twice_periodDensity
    (n a b y x : ℕ) (ha : 0 < a)
    (hdensity : 2 * b * divisorPeriodCount n ≤ a * divisorPeriod n)
    (hy : 2 * b * mobiusCoeffNorm n ≤ y) :
    b * localCount n x y ≤ a * y := by
  let P := divisorPeriod n
  let A := divisorPeriodCount n
  let B := mobiusCoeffNorm n
  have hlocal : P * localCount n x y ≤ A * (y - 1) + P * B := by
    simpa only [P, A, B] using localCount_mobius_scaled_upper n x y
  have hbudget : 2 * b * B ≤ a * y := by
    calc
      2 * b * B ≤ y := by simpa only [B] using hy
      _ ≤ a * y := by
        exact le_mul_of_one_le_left' (by omega : 1 ≤ a)
  have hscaled :
      2 * P * (b * localCount n x y) ≤ 2 * P * (a * y) := by
    calc
      2 * P * (b * localCount n x y) =
          2 * b * (P * localCount n x y) := by ring
      _ ≤ 2 * b * (A * (y - 1) + P * B) :=
        Nat.mul_le_mul_left (2 * b) hlocal
      _ = (2 * b * A) * (y - 1) + P * (2 * b * B) := by ring
      _ ≤ (a * P) * (y - 1) + P * (a * y) :=
        Nat.add_le_add
          (Nat.mul_le_mul_right (y - 1) (by simpa [P, A] using hdensity))
          (Nat.mul_le_mul_left P hbudget)
      _ ≤ (a * P) * y + P * (a * y) :=
        Nat.add_le_add_right
          (Nat.mul_le_mul_left (a * P) (Nat.sub_le y 1)) _
      _ = 2 * P * (a * y) := by ring
  exact Nat.le_of_mul_le_mul_left hscaled (by
    dsimp only [P]
    have := divisorPeriod_pos n
    positivity)

/-- If the target rational density `a/b` is at least twice the exact period
density, then the explicit threshold `2*b*mobiusCoeffNorm n` suffices.  Unlike
the factorial-period threshold, this threshold contains no factor equal to the
period. -/
theorem eventually_localCount_fraction_of_twice_periodDensity
    (n a b : ℕ) (ha : 0 < a)
    (hdensity : 2 * b * divisorPeriodCount n ≤ a * divisorPeriod n) :
    ∃ Y : ℕ, ∀ y : ℕ, Y ≤ y → ∀ x : ℕ,
      b * localCount n x y ≤ a * y := by
  refine ⟨2 * b * mobiusCoeffNorm n, ?_⟩
  intro y hy x
  exact localCount_fraction_of_twice_periodDensity n a b y x ha hdensity hy

/-- Real-valued `UniformlySparse` consequence of the Möbius threshold. -/
theorem eventually_uniformlySparse_rational_of_twice_periodDensity
    (n a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hdensity : 2 * b * divisorPeriodCount n ≤ a * divisorPeriod n) :
    ∃ Y : ℕ, ∀ y : ℕ, Y ≤ y →
      UniformlySparse ((a : ℝ) / (b : ℝ)) n y := by
  obtain ⟨Y, hY⟩ :=
    eventually_localCount_fraction_of_twice_periodDensity n a b ha hdensity
  refine ⟨Y, ?_⟩
  intro y hy x
  exact (natCast_le_rational_mul_iff a b (localCount n x y) y hb).2
    (hY y hy x)

/-- The 0/1 indicator has integer absolute value at most one. -/
theorem badIndicator_natAbs_le_one (n m : ℕ) :
    (badIndicator n m).natAbs ≤ 1 := by
  classical
  by_cases h : HasMediumDivisor n m <;> simp [badIndicator, h]

/-- Natural absolute value of the Möbius function is at most one. -/
theorem moebius_natAbs_le_one (q : ℕ) :
    (ArithmeticFunction.moebius q).natAbs ≤ 1 := by
  have h := ArithmeticFunction.abs_moebius_le_one (n := q)
  rw [← Int.natCast_natAbs] at h
  exact_mod_cast h

/-- Each Möbius coefficient is bounded by the number of divisors of its
index. -/
theorem mobiusCoeff_natAbs_le_card_divisors (n q : ℕ) :
    (mobiusCoeff n q).natAbs ≤ q.divisors.card := by
  classical
  unfold mobiusCoeff
  calc
    (∑ x ∈ q.divisorsAntidiagonal,
        ArithmeticFunction.moebius x.1 * badIndicator n x.2).natAbs ≤
      ∑ x ∈ q.divisorsAntidiagonal,
        (ArithmeticFunction.moebius x.1 * badIndicator n x.2).natAbs :=
      Int.natAbs_sum_le _ _
    _ ≤ ∑ _x ∈ q.divisorsAntidiagonal, 1 := by
      apply Finset.sum_le_sum
      intro x hx
      rw [Int.natAbs_mul]
      calc
        (ArithmeticFunction.moebius x.1).natAbs *
            (badIndicator n x.2).natAbs ≤ 1 * 1 :=
          Nat.mul_le_mul (moebius_natAbs_le_one x.1)
            (badIndicator_natAbs_le_one n x.2)
        _ = 1 := by rfl
    _ = q.divisorsAntidiagonal.card := by simp
    _ = q.divisors.card := by
      have hcard := congrArg Finset.card (Nat.map_div_right_divisors (n := q))
      simpa using hcard.symm

/-- The coefficient norm is at most the square of the divisor count of the
common period.  This converts the abstract exact norm into a standard
arithmetic function. -/
theorem mobiusCoeffNorm_le_card_divisors_sq (n : ℕ) :
    mobiusCoeffNorm n ≤ ((divisorPeriod n).divisors.card) ^ 2 := by
  classical
  have hP : divisorPeriod n ≠ 0 := (divisorPeriod_pos n).ne'
  unfold mobiusCoeffNorm
  calc
    ∑ q ∈ (divisorPeriod n).divisors, (mobiusCoeff n q).natAbs ≤
        ∑ q ∈ (divisorPeriod n).divisors, q.divisors.card := by
      apply Finset.sum_le_sum
      intro q hq
      exact mobiusCoeff_natAbs_le_card_divisors n q
    _ ≤ ∑ _q ∈ (divisorPeriod n).divisors,
          (divisorPeriod n).divisors.card := by
      apply Finset.sum_le_sum
      intro q hq
      exact Finset.card_le_card
        (Nat.divisors_subset_of_dvd hP (Nat.mem_divisors.mp hq).1)
    _ = ((divisorPeriod n).divisors.card) ^ 2 := by
      simp [pow_two]

/-- Fully standard explicit version: under the same doubled-density hypothesis,
`2*b*τ(P)^2` is a sufficient threshold, where `τ(P)` is the number of divisors
of the divisor-LCM period. -/
theorem eventually_localCount_fraction_of_twice_periodDensity_tauSq
    (n a b : ℕ) (ha : 0 < a)
    (hdensity : 2 * b * divisorPeriodCount n ≤ a * divisorPeriod n) :
    ∃ Y : ℕ, ∀ y : ℕ, Y ≤ y → ∀ x : ℕ,
      b * localCount n x y ≤ a * y := by
  refine ⟨2 * b * ((divisorPeriod n).divisors.card ^ 2), ?_⟩
  intro y hy x
  apply localCount_fraction_of_twice_periodDensity n a b y x ha hdensity
  calc
    2 * b * mobiusCoeffNorm n ≤
        2 * b * ((divisorPeriod n).divisors.card ^ 2) :=
      Nat.mul_le_mul_left (2 * b) (mobiusCoeffNorm_le_card_divisors_sq n)
    _ ≤ y := hy

end OpenProofs.Lib.P450Imported
end

/- Source unit: TuranScores.lean; Will Blair, MIT License, commit 4f915a323443bfb1709a6805a013812016dca88a. -/
section
namespace OpenProofs.Lib.P450Imported

/-- Number of selected primes dividing `m`. -/
def primeScore (S : Finset ℕ) (m : ℕ) : ℕ :=
  (S.filter fun p => p ∣ m).card

/-- The two-level score, counting divisibility by `p` and by `p²`. -/
def primeSquareExtraScore (S : Finset ℕ) (m : ℕ) : ℕ :=
  ∑ p ∈ S, if p ^ 2 ∣ m then 1 else 0

def primeSquareScore (S : Finset ℕ) (m : ℕ) : ℕ :=
  primeScore S m + primeSquareExtraScore S m

/-- A common period for both selected-prime scores. -/
def primeSquarePeriod (S : Finset ℕ) : ℕ :=
  ∏ p ∈ S, p ^ 2

/-- Real reciprocal-prime mean of the one-level score. -/
noncomputable def primeReciprocalMean (S : Finset ℕ) : ℝ :=
  ∑ p ∈ S, (1 : ℝ) / p

/-- Sum of reciprocal prime squares. -/
noncomputable def primeReciprocalSqMean (S : Finset ℕ) : ℝ :=
  ∑ p ∈ S, (1 : ℝ) / p ^ 2

/-- Numerator of the mean of `primeScore` over its common period. -/
def primeScoreMeanNum (S : Finset ℕ) : ℕ :=
  ∑ p ∈ S, primeSquarePeriod S / p

/-- Extra numerator contributed by prime-square divisibility. -/
def primeSquareExtraNum (S : Finset ℕ) : ℕ :=
  ∑ p ∈ S, primeSquarePeriod S / p ^ 2

lemma primeScore_eq_sum (S : Finset ℕ) (m : ℕ) :
    primeScore S m = ∑ p ∈ S, if p ∣ m then 1 else 0 := by
  classical
  rw [primeScore, Finset.card_eq_sum_ones]
  exact Finset.sum_filter _ _

lemma primeSquarePeriod_pos (S : Finset ℕ)
    (hprime : ∀ p ∈ S, Nat.Prime p) : 0 < primeSquarePeriod S := by
  rw [primeSquarePeriod]
  exact Finset.prod_pos fun p hp => pow_pos (hprime p hp).pos 2

lemma pow_dvd_primeSquarePeriod (S : Finset ℕ) {p : ℕ} (hp : p ∈ S) :
    p ^ 2 ∣ primeSquarePeriod S := by
  unfold primeSquarePeriod
  exact Finset.dvd_prod_of_mem (fun q => q ^ 2) hp

lemma dvd_primeSquarePeriod (S : Finset ℕ) {p : ℕ} (hp : p ∈ S) :
    p ∣ primeSquarePeriod S :=
  dvd_trans (dvd_pow_self p (by omega : (2 : ℕ) ≠ 0))
    (pow_dvd_primeSquarePeriod S hp)

/-- The two-level score of a product dominates the sum of the one-level scores
of its factors; a prime occurring in both factors is then counted at level two. -/
theorem primeScore_product_le_squareScore (S : Finset ℕ) (a b : ℕ) :
    primeScore S a + primeScore S b ≤ primeSquareScore S (a * b) := by
  classical
  rw [primeScore_eq_sum, primeScore_eq_sum, primeSquareScore,
    primeScore_eq_sum, primeSquareExtraScore]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro p hp
  by_cases hpa : p ∣ a <;> by_cases hpb : p ∣ b
  · have hp2 : p ^ 2 ∣ a * b := by
      obtain ⟨a', rfl⟩ := hpa
      obtain ⟨b', rfl⟩ := hpb
      refine ⟨a' * b', ?_⟩
      ring
    simp [hpa, hpb, dvd_mul_of_dvd_left hpa b, hp2]
  · have hpab : p ∣ a * b := dvd_mul_of_dvd_left hpa b
    simp [hpa, hpb, hpab]
  · have hpab : p ∣ a * b := dvd_mul_of_dvd_right hpb a
    simp [hpa, hpb, hpab]
  · simp [hpa, hpb]

/-- Both score functions have the advertised period. -/
theorem primeScore_periodic (S : Finset ℕ) :
    Function.Periodic (primeScore S) (primeSquarePeriod S) := by
  intro m
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro p hp
  exact (Nat.dvd_add_iff_left (dvd_primeSquarePeriod S hp)).symm

theorem primeSquareScore_periodic (S : Finset ℕ) :
    Function.Periodic (primeSquareScore S) (primeSquarePeriod S) := by
  intro m
  unfold primeSquareScore
  rw [primeScore_periodic S]
  congr 1
  unfold primeSquareExtraScore
  apply Finset.sum_congr rfl
  intro p hp
  have h2 : p ^ 2 ∣ m + primeSquarePeriod S ↔ p ^ 2 ∣ m :=
    (Nat.dvd_add_iff_left (pow_dvd_primeSquarePeriod S hp)).symm
  simp only [h2]

/-- Exact full-period count of multiples for a positive divisor of the period. -/
lemma multipleCount_zero_full_period (q Q : ℕ) (hq : 0 < q) (hqQ : q ∣ Q) :
    multipleCount q 0 Q = Q / q := by
  have hcancel : (Q / q) * q = Q := Nat.div_mul_cancel hqQ
  have h := periodic_filter_Ico_mul (fun m : ℕ => q ∣ m)
    (dvd_predicate_periodic q) (Q / q) 0
  rw [zero_add, hcancel, count_dvd_one_period q hq, Nat.mul_one] at h
  simpa only [multipleCount, zero_add] using h

/-- The sum of the one-level score over one period is its stated numerator. -/
theorem sum_primeScore_one_period (S : Finset ℕ)
    (hprime : ∀ p ∈ S, Nat.Prime p) :
    (∑ m ∈ Finset.range (primeSquarePeriod S), primeScore S m) =
      primeScoreMeanNum S := by
  classical
  simp_rw [primeScore_eq_sum]
  rw [Finset.sum_comm]
  unfold primeScoreMeanNum
  apply Finset.sum_congr rfl
  intro p hp
  have hpQ := dvd_primeSquarePeriod S hp
  have hp0 := (hprime p hp).pos
  calc
    (∑ m ∈ Finset.range (primeSquarePeriod S), if p ∣ m then 1 else 0) =
        multipleCount p 0 (primeSquarePeriod S) := by
      rw [Finset.sum_boole]
      simp only [multipleCount, zero_add, Finset.range_eq_Ico]
      norm_cast
    _ = primeSquarePeriod S / p :=
      multipleCount_zero_full_period p _ hp0 hpQ

/-- Pair correlation of distinct selected prime-divisibility indicators. -/
lemma sum_prime_dvd_pair_one_period (S : Finset ℕ)
    (hprime : ∀ p ∈ S, Nat.Prime p) {p r : ℕ}
    (hp : p ∈ S) (hr : r ∈ S) (hne : p ≠ r) :
    (∑ m ∈ Finset.range (primeSquarePeriod S),
      (if p ∣ m then 1 else 0) * (if r ∣ m then 1 else 0)) =
      primeSquarePeriod S / (p * r) := by
  classical
  have hcop : p.Coprime r :=
    (Nat.coprime_primes (hprime p hp) (hprime r hr)).2 hne
  have hprQ : p * r ∣ primeSquarePeriod S :=
    hcop.mul_dvd_of_dvd_of_dvd (dvd_primeSquarePeriod S hp)
      (dvd_primeSquarePeriod S hr)
  have hiff (m : ℕ) : (p ∣ m ∧ r ∣ m) ↔ p * r ∣ m := by
    constructor
    · rintro ⟨hpm, hrm⟩
      exact hcop.mul_dvd_of_dvd_of_dvd hpm hrm
    · intro h
      exact ⟨dvd_trans (dvd_mul_right p r) h,
        dvd_trans (dvd_mul_left r p) (by simpa [Nat.mul_comm] using h)⟩
  calc
    (∑ m ∈ Finset.range (primeSquarePeriod S),
      (if p ∣ m then 1 else 0) * (if r ∣ m then 1 else 0)) =
        ∑ m ∈ Finset.range (primeSquarePeriod S),
          if p * r ∣ m then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro m hm
      by_cases hpm : p ∣ m <;> by_cases hrm : r ∣ m <;>
        simp [hpm, hrm, ← hiff]
    _ = multipleCount (p * r) 0 (primeSquarePeriod S) := by
      rw [Finset.sum_boole]
      simp only [multipleCount, zero_add, Finset.range_eq_Ico]
      norm_cast
    _ = primeSquarePeriod S / (p * r) := by
      apply multipleCount_zero_full_period _ _
      · exact Nat.mul_pos (hprime p hp).pos (hprime r hr).pos
      · exact hprQ

/-- Exact second moment of the selected-prime score. -/
theorem sum_primeScore_sq_one_period (S : Finset ℕ)
    (hprime : ∀ p ∈ S, Nat.Prime p) :
    (∑ m ∈ Finset.range (primeSquarePeriod S), (primeScore S m) ^ 2) =
      ∑ p ∈ S, ∑ r ∈ S,
        if p = r then primeSquarePeriod S / p
        else primeSquarePeriod S / (p * r) := by
  classical
  simp_rw [primeScore_eq_sum, pow_two, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p hp
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r hr
  by_cases hpr : p = r
  · subst r
    simp only [↓reduceIte]
    calc
      (∑ m ∈ Finset.range (primeSquarePeriod S),
        (if p ∣ m then 1 else 0) * if p ∣ m then 1 else 0) =
          ∑ m ∈ Finset.range (primeSquarePeriod S),
            if p ∣ m then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro m hm
        by_cases h : p ∣ m <;> simp [h]
      _ = primeSquarePeriod S / p := by
        rw [Finset.sum_boole]
        norm_cast
        simpa only [multipleCount, zero_add, Finset.range_eq_Ico] using
          multipleCount_zero_full_period p _ (hprime p hp).pos
            (dvd_primeSquarePeriod S hp)
  · simp only [hpr, ↓reduceIte]
    exact sum_prime_dvd_pair_one_period S hprime hp hr hpr

/-- Cast of the integral mean numerator. -/
lemma primeScoreMeanNum_cast (S : Finset ℕ)
    (hprime : ∀ p ∈ S, Nat.Prime p) :
    (primeScoreMeanNum S : ℝ) =
      (primeSquarePeriod S : ℝ) * primeReciprocalMean S := by
  unfold primeScoreMeanNum primeReciprocalMean
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  rw [Nat.cast_div_charZero (dvd_primeSquarePeriod S hp)]
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (hprime p hp).ne_zero
  field_simp

lemma primeSquareExtraNum_cast (S : Finset ℕ)
    (hprime : ∀ p ∈ S, Nat.Prime p) :
    (primeSquareExtraNum S : ℝ) =
      (primeSquarePeriod S : ℝ) * primeReciprocalSqMean S := by
  unfold primeSquareExtraNum primeReciprocalSqMean
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  rw [Nat.cast_div_charZero (pow_dvd_primeSquarePeriod S hp)]
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (hprime p hp).ne_zero
  field_simp
  norm_num

/-- Exact real second moment, in independent Bernoulli form. -/
theorem sum_primeScore_sq_one_period_real (S : Finset ℕ)
    (hprime : ∀ p ∈ S, Nat.Prime p) :
    (∑ m ∈ Finset.range (primeSquarePeriod S), (primeScore S m : ℝ) ^ 2) =
      (primeSquarePeriod S : ℝ) *
        (primeReciprocalMean S ^ 2 + primeReciprocalMean S -
          primeReciprocalSqMean S) := by
  have hnat := sum_primeScore_sq_one_period S hprime
  have hnatR := congrArg (fun z : ℕ => (z : ℝ)) hnat
  simp only [Nat.cast_sum, Nat.cast_pow] at hnatR
  classical
  unfold primeReciprocalMean primeReciprocalSqMean
  calc
    (∑ m ∈ Finset.range (primeSquarePeriod S), (primeScore S m : ℝ) ^ 2) =
        ∑ p ∈ S, ∑ r ∈ S,
          (((if p = r then primeSquarePeriod S / p
            else primeSquarePeriod S / (p * r)) : ℕ) : ℝ) := hnatR
    _ = (primeSquarePeriod S : ℝ) *
        ((∑ p ∈ S, (1 : ℝ) / p) ^ 2 +
          ∑ p ∈ S, (1 : ℝ) / p - ∑ p ∈ S, (1 : ℝ) / p ^ 2) := by
      let Q : ℝ := primeSquarePeriod S
      have hterm (p : ℕ) (hp : p ∈ S) (r : ℕ) (hr : r ∈ S) :
          (((if p = r then primeSquarePeriod S / p
            else primeSquarePeriod S / (p * r)) : ℕ) : ℝ) =
          Q * ((1 / (p : ℝ)) * (1 / (r : ℝ)) +
            if p = r then (1 / (p : ℝ) - 1 / (p : ℝ) ^ 2) else 0) := by
        by_cases hpr : p = r
        · subst r
          simp only [↓reduceIte]
          rw [Nat.cast_div_charZero (dvd_primeSquarePeriod S hp)]
          dsimp only [Q]
          field_simp [(hprime p hp).ne_zero]
          ring
        · simp only [hpr, ↓reduceIte, add_zero]
          have hc : p.Coprime r :=
            (Nat.coprime_primes (hprime p hp) (hprime r hr)).2 hpr
          have hd : p * r ∣ primeSquarePeriod S :=
            hc.mul_dvd_of_dvd_of_dvd (dvd_primeSquarePeriod S hp)
              (dvd_primeSquarePeriod S hr)
          dsimp only [Q]
          field_simp [(hprime p hp).ne_zero, (hprime r hr).ne_zero]
          exact_mod_cast (by
            simpa only [Nat.mul_assoc] using Nat.div_mul_cancel hd)
      have hmain :
          (∑ p ∈ S, ∑ r ∈ S,
            Q * ((1 / (p : ℝ)) * (1 / (r : ℝ)))) =
            Q * (∑ p ∈ S, (1 : ℝ) / p) ^ 2 := by
        calc
          (∑ p ∈ S, ∑ r ∈ S,
            Q * ((1 / (p : ℝ)) * (1 / (r : ℝ)))) =
              ∑ p ∈ S, (Q * (1 / (p : ℝ))) *
                (∑ r ∈ S, (1 : ℝ) / r) := by
            apply Finset.sum_congr rfl
            intro p hp
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro r hr
            ring
          _ = Q * (∑ p ∈ S, (1 : ℝ) / p) *
              (∑ r ∈ S, (1 : ℝ) / r) := by
            rw [← Finset.sum_mul, ← Finset.mul_sum]
          _ = Q * (∑ p ∈ S, (1 : ℝ) / p) ^ 2 := by ring
      have hdiag :
          (∑ p ∈ S, ∑ r ∈ S,
            Q * (if p = r then
              (1 / (p : ℝ) - 1 / (p : ℝ) ^ 2) else 0)) =
            Q * ((∑ p ∈ S, (1 : ℝ) / p) -
              ∑ p ∈ S, (1 : ℝ) / p ^ 2) := by
        calc
          (∑ p ∈ S, ∑ r ∈ S,
            Q * (if p = r then
              (1 / (p : ℝ) - 1 / (p : ℝ) ^ 2) else 0)) =
              ∑ p ∈ S, Q *
                (1 / (p : ℝ) - 1 / (p : ℝ) ^ 2) := by
            apply Finset.sum_congr rfl
            intro p hp
            rw [← Finset.mul_sum, Finset.sum_ite_eq S p]
            simp only [hp, ↓reduceIte]
          _ = Q * ((∑ p ∈ S, (1 : ℝ) / p) -
              ∑ p ∈ S, (1 : ℝ) / p ^ 2) := by
            rw [← Finset.mul_sum, Finset.sum_sub_distrib]
      calc
        (∑ p ∈ S, ∑ r ∈ S,
          (((if p = r then primeSquarePeriod S / p
            else primeSquarePeriod S / (p * r)) : ℕ) : ℝ)) =
            ∑ p ∈ S, ∑ r ∈ S,
              Q * ((1 / (p : ℝ)) * (1 / (r : ℝ)) +
                if p = r then (1 / (p : ℝ) - 1 / (p : ℝ) ^ 2) else 0) := by
          apply Finset.sum_congr rfl
          intro p hp
          apply Finset.sum_congr rfl
          intro r hr
          exact hterm p hp r hr
        _ = Q * ((∑ p ∈ S, (1 : ℝ) / p) ^ 2 +
            ∑ p ∈ S, (1 : ℝ) / p - ∑ p ∈ S, (1 : ℝ) / p ^ 2) := by
          simp_rw [mul_add, Finset.sum_add_distrib]
          rw [hmain, hdiag]
          ring
        _ = (primeSquarePeriod S : ℝ) *
            ((∑ p ∈ S, (1 : ℝ) / p) ^ 2 +
              ∑ p ∈ S, (1 : ℝ) / p - ∑ p ∈ S, (1 : ℝ) / p ^ 2) := by
          simp only [Q]
  


/-- Variance bound for the one-level selected-prime score. -/
theorem sum_primeScore_deviation_sq_le (S : Finset ℕ)
    (hprime : ∀ p ∈ S, Nat.Prime p) :
    (∑ m ∈ Finset.range (primeSquarePeriod S),
      ((primeScore S m : ℝ) - primeReciprocalMean S) ^ 2) ≤
      (primeSquarePeriod S : ℝ) * primeReciprocalMean S := by
  have hmeanN := sum_primeScore_one_period S hprime
  have hmean :
      (∑ m ∈ Finset.range (primeSquarePeriod S), (primeScore S m : ℝ)) =
        (primeSquarePeriod S : ℝ) * primeReciprocalMean S := by
    have hmeanR := congrArg (fun z : ℕ => (z : ℝ)) hmeanN
    push_cast at hmeanR
    rw [hmeanR, primeScoreMeanNum_cast S hprime]
  have hsquare := sum_primeScore_sq_one_period_real S hprime
  have hsqnonneg : 0 ≤ primeReciprocalSqMean S := by
    unfold primeReciprocalSqMean
    positivity
  have hcross :
      (∑ m ∈ Finset.range (primeSquarePeriod S),
        2 * (primeScore S m : ℝ) * primeReciprocalMean S) =
      2 * primeReciprocalMean S *
        (∑ m ∈ Finset.range (primeSquarePeriod S), (primeScore S m : ℝ)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m hm
    ring
  calc
    (∑ m ∈ Finset.range (primeSquarePeriod S),
        ((primeScore S m : ℝ) - primeReciprocalMean S) ^ 2) =
        (∑ m ∈ Finset.range (primeSquarePeriod S),
          (primeScore S m : ℝ) ^ 2) -
        2 * primeReciprocalMean S *
          (∑ m ∈ Finset.range (primeSquarePeriod S), (primeScore S m : ℝ)) +
        (primeSquarePeriod S : ℝ) * primeReciprocalMean S ^ 2 := by
      simp_rw [sub_sq]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [hcross]
    _ = (primeSquarePeriod S : ℝ) *
        (primeReciprocalMean S - primeReciprocalSqMean S) := by
      rw [hsquare, hmean]
      ring
    _ ≤ (primeSquarePeriod S : ℝ) * primeReciprocalMean S := by
      exact mul_le_mul_of_nonneg_left (sub_le_self _ hsqnonneg)
        (by positivity)

/-- The extra square-divisibility score has the analogous exact mean. -/
theorem sum_primeSquareExtra_one_period (S : Finset ℕ)
    (hprime : ∀ p ∈ S, Nat.Prime p) :
    (∑ m ∈ Finset.range (primeSquarePeriod S),
      primeSquareExtraScore S m) = primeSquareExtraNum S := by
  simp only [primeSquareExtraScore]
  classical
  rw [Finset.sum_comm]
  unfold primeSquareExtraNum
  apply Finset.sum_congr rfl
  intro p hp
  have hpQ := pow_dvd_primeSquarePeriod S hp
  have hp0 : 0 < p ^ 2 := pow_pos (hprime p hp).pos 2
  calc
    (∑ m ∈ Finset.range (primeSquarePeriod S), if p ^ 2 ∣ m then 1 else 0) =
        multipleCount (p ^ 2) 0 (primeSquarePeriod S) := by
      rw [Finset.sum_boole]
      simp only [multipleCount, zero_add, Finset.range_eq_Ico]
      norm_cast
    _ = primeSquarePeriod S / p ^ 2 :=
      multipleCount_zero_full_period (p ^ 2) _ hp0 hpQ

/-- A finite Markov inequality in cardinal form. -/
lemma filter_card_mul_le_sum_of_pointwise
    {α : Type*} [DecidableEq α] (s : Finset α) (p : α → Prop)
    [DecidablePred p] (f : α → ℝ) (c : ℝ)
    (hf : ∀ x ∈ s, 0 ≤ f x)
    (hpoint : ∀ x ∈ s, p x → c ≤ f x) :
    (((s.filter p).card : ℝ) * c) ≤ ∑ x ∈ s, f x := by
  calc
    ((s.filter p).card : ℝ) * c = ∑ _x ∈ s.filter p, c := by simp
    _ ≤ ∑ x ∈ s.filter p, f x := by
      apply Finset.sum_le_sum
      intro x hx
      have hx' := Finset.mem_filter.mp hx
      exact hpoint x hx'.1 hx'.2
    _ ≤ ∑ x ∈ s, f x := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact Finset.filter_subset _ _
      · intro x hxs hnot
        exact hf x hxs

/-- Selected primes at least five contribute at most one fifth as much at
square level as at first level. -/
theorem reciprocalSqMean_le_one_fifth (S : Finset ℕ)
    (hfive : ∀ p ∈ S, 5 ≤ p) :
    primeReciprocalSqMean S ≤ (1 / 5 : ℝ) * primeReciprocalMean S := by
  unfold primeReciprocalSqMean primeReciprocalMean
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  have hpR : (5 : ℝ) ≤ p := by exact_mod_cast hfive p hp
  have hp0 : (0 : ℝ) < p := lt_of_lt_of_le (by norm_num) hpR
  field_simp
  nlinarith

/-- Lower-tail Chebyshev bound in one complete period. -/
theorem low_primeScore_period_bound (S : Finset ℕ)
    (hprime : ∀ p ∈ S, Nat.Prime p)
    (hmu : 0 < primeReciprocalMean S) :
    (((Finset.range (primeSquarePeriod S)).filter (fun m =>
        (primeScore S m : ℝ) ≤ (3 / 4 : ℝ) * primeReciprocalMean S)).card : ℝ) *
        primeReciprocalMean S ≤ 16 * primeSquarePeriod S := by
  classical
  have hpoint (m : ℕ) (hm : m ∈ Finset.range (primeSquarePeriod S))
      (hlow : (primeScore S m : ℝ) ≤ (3 / 4 : ℝ) * primeReciprocalMean S) :
      (primeReciprocalMean S / 4) ^ 2 ≤
        ((primeScore S m : ℝ) - primeReciprocalMean S) ^ 2 := by
    nlinarith [sq_nonneg ((primeScore S m : ℝ) -
      (3 / 4 : ℝ) * primeReciprocalMean S)]
  have hmark := filter_card_mul_le_sum_of_pointwise
    (Finset.range (primeSquarePeriod S))
    (fun m => (primeScore S m : ℝ) ≤
      (3 / 4 : ℝ) * primeReciprocalMean S)
    (fun m => ((primeScore S m : ℝ) - primeReciprocalMean S) ^ 2)
    ((primeReciprocalMean S / 4) ^ 2)
    (fun _ _ => sq_nonneg _) hpoint
  have hvar := sum_primeScore_deviation_sq_le S hprime
  have hQ : (0 : ℝ) ≤ primeSquarePeriod S := by positivity
  nlinarith

/-- The same Chebyshev argument controls the upper tail of the one-level score. -/
theorem high_primeScore_period_bound (S : Finset ℕ)
    (hprime : ∀ p ∈ S, Nat.Prime p)
    (hmu : 0 < primeReciprocalMean S) :
    (((Finset.range (primeSquarePeriod S)).filter (fun m =>
        (5 / 4 : ℝ) * primeReciprocalMean S ≤ (primeScore S m : ℝ))).card : ℝ) *
        primeReciprocalMean S ≤ 16 * primeSquarePeriod S := by
  classical
  have hpoint (m : ℕ) (hm : m ∈ Finset.range (primeSquarePeriod S))
      (hhigh : (5 / 4 : ℝ) * primeReciprocalMean S ≤ (primeScore S m : ℝ)) :
      (primeReciprocalMean S / 4) ^ 2 ≤
        ((primeScore S m : ℝ) - primeReciprocalMean S) ^ 2 := by
    nlinarith [sq_nonneg ((primeScore S m : ℝ) -
      (5 / 4 : ℝ) * primeReciprocalMean S)]
  have hmark := filter_card_mul_le_sum_of_pointwise
    (Finset.range (primeSquarePeriod S))
    (fun m => (5 / 4 : ℝ) * primeReciprocalMean S ≤ (primeScore S m : ℝ))
    (fun m => ((primeScore S m : ℝ) - primeReciprocalMean S) ^ 2)
    ((primeReciprocalMean S / 4) ^ 2)
    (fun _ _ => sq_nonneg _) hpoint
  have hvar := sum_primeScore_deviation_sq_le S hprime
  have hQ : (0 : ℝ) ≤ primeSquarePeriod S := by positivity
  nlinarith

/-- Markov bound for unusually many selected prime squares. -/
theorem high_primeSquareExtra_period_bound (S : Finset ℕ)
    (hprime : ∀ p ∈ S, Nat.Prime p)
    (_hmu : 0 < primeReciprocalMean S) :
    (((Finset.range (primeSquarePeriod S)).filter (fun m =>
        primeReciprocalMean S / 4 ≤ (primeSquareExtraScore S m : ℝ))).card : ℝ) *
        primeReciprocalMean S ≤
      4 * primeSquarePeriod S * primeReciprocalSqMean S := by
  classical
  have hpoint (m : ℕ) (hm : m ∈ Finset.range (primeSquarePeriod S))
      (hhigh : primeReciprocalMean S / 4 ≤ (primeSquareExtraScore S m : ℝ)) :
      primeReciprocalMean S / 4 ≤ (primeSquareExtraScore S m : ℝ) := hhigh
  have hmark := filter_card_mul_le_sum_of_pointwise
    (Finset.range (primeSquarePeriod S))
    (fun m => primeReciprocalMean S / 4 ≤ (primeSquareExtraScore S m : ℝ))
    (fun m => (primeSquareExtraScore S m : ℝ))
    (primeReciprocalMean S / 4)
    (fun _ _ => Nat.cast_nonneg _) hpoint
  have hsumN := sum_primeSquareExtra_one_period S hprime
  have hsumR := congrArg (fun z : ℕ => (z : ℝ)) hsumN
  push_cast at hsumR
  rw [hsumR, primeSquareExtraNum_cast S hprime] at hmark
  nlinarith

/-- The reciprocal-square contribution of any finite prime set is absolutely bounded. -/
theorem reciprocalSqMean_le_three (S : Finset ℕ) :
    primeReciprocalSqMean S ≤ 3 := by
  unfold primeReciprocalSqMean
  have hsumm : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) :=
    hasSum_zeta_two.summable
  calc
    (∑ p ∈ S, (1 : ℝ) / (p : ℝ) ^ 2) ≤
        ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 2 := by
      exact hsumm.sum_le_tsum S (fun _ _ => by positivity)
    _ = Real.pi ^ 2 / 6 := hasSum_zeta_two.tsum_eq
    _ ≤ 3 := by
      have hpipos : 0 ≤ Real.pi := Real.pi_pos.le
      have hpile := Real.pi_le_four
      nlinarith

/-- Upper-tail bound for the two-level score.  If it is at least `3μ/2`,
either the first-level score is `≥5μ/4` or the extra square score is `≥μ/4`. -/
theorem high_primeSquareScore_period_bound (S : Finset ℕ)
    (hprime : ∀ p ∈ S, Nat.Prime p)
    (_hfive : ∀ p ∈ S, 5 ≤ p)
    (hmu : 0 < primeReciprocalMean S) :
    (((Finset.range (primeSquarePeriod S)).filter (fun m =>
        (3 / 2 : ℝ) * primeReciprocalMean S ≤
          (primeSquareScore S m : ℝ))).card : ℝ) *
        primeReciprocalMean S ≤ 28 * primeSquarePeriod S := by
  classical
  let R := Finset.range (primeSquarePeriod S)
  let H := R.filter (fun m => (3 / 2 : ℝ) * primeReciprocalMean S ≤
    (primeSquareScore S m : ℝ))
  let H₁ := R.filter (fun m => (5 / 4 : ℝ) * primeReciprocalMean S ≤
    (primeScore S m : ℝ))
  let H₂ := R.filter (fun m => primeReciprocalMean S / 4 ≤
    (primeSquareExtraScore S m : ℝ))
  have hsub : H ⊆ H₁ ∪ H₂ := by
    intro m hm
    have hm' := Finset.mem_filter.mp hm
    have hmR : m ∈ R := hm'.1
    have hhigh := hm'.2
    by_cases h1 : (5 / 4 : ℝ) * primeReciprocalMean S ≤ (primeScore S m : ℝ)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hmR, h1⟩)
    · apply Finset.mem_union_right
      apply Finset.mem_filter.mpr
      refine ⟨hmR, ?_⟩
      rw [primeSquareScore] at hhigh
      push_cast at hhigh
      nlinarith
  have hcard : H.card ≤ H₁.card + H₂.card :=
    le_trans (Finset.card_le_card hsub) (Finset.card_union_le H₁ H₂)
  have h1bound := high_primeScore_period_bound S hprime hmu
  have h2bound := high_primeSquareExtra_period_bound S hprime hmu
  have hnubound := reciprocalSqMean_le_three S
  have h2simple : (H₂.card : ℝ) * primeReciprocalMean S ≤
      12 * primeSquarePeriod S := by
    dsimp only [H₂, R]
    calc
      (((Finset.range (primeSquarePeriod S)).filter (fun m =>
          primeReciprocalMean S / 4 ≤
            (primeSquareExtraScore S m : ℝ))).card : ℝ) *
          primeReciprocalMean S
          ≤ 4 * primeSquarePeriod S * primeReciprocalSqMean S := h2bound
      _ ≤ 12 * primeSquarePeriod S := by
        have hQ : (0 : ℝ) ≤ primeSquarePeriod S := by positivity
        nlinarith
  have hcardR : (H.card : ℝ) ≤ H₁.card + H₂.card := by exact_mod_cast hcard
  dsimp only [H, H₁, H₂, R] at hcardR h2simple ⊢
  have hmu0 := hmu.le
  nlinarith

/-- A period proportion bound transfers to every interval, with one period of
boundary loss. -/
theorem periodic_filter_interval_weighted_bound
    (p : ℕ → Prop) [DecidablePred p] (Q x l : ℕ) (μ C : ℝ)
    (hQ : 0 < Q) (hμ : 0 ≤ μ) (hC : 0 ≤ C)
    (hp : Function.Periodic p Q)
    (hperiod : (Nat.count p Q : ℝ) * μ ≤ C * Q) :
    ((((Finset.Ico x (x + l)).filter p).card : ℝ) * μ) ≤
      C * (l + Q) := by
  have hcard := periodic_filter_Ico_le p hQ hp x l
  have hcardR :
      ((((Finset.Ico x (x + l)).filter p).card : ℝ)) ≤
        ((l / Q + 1) * Nat.count p Q : ℕ) := by
    exact_mod_cast hcard
  have hmul :
      ((((Finset.Ico x (x + l)).filter p).card : ℝ) * μ) ≤
        (((l / Q + 1) * Nat.count p Q : ℕ) : ℝ) * μ :=
    mul_le_mul_of_nonneg_right hcardR hμ
  have hfloor : Q * (l / Q) ≤ l := by
    simpa only [Nat.mul_comm] using Nat.div_mul_le_self l Q
  have hfloorR : (Q : ℝ) * (l / Q : ℕ) ≤ l := by exact_mod_cast hfloor
  calc
    ((((Finset.Ico x (x + l)).filter p).card : ℝ) * μ)
        ≤ (((l / Q + 1) * Nat.count p Q : ℕ) : ℝ) * μ := hmul
    _ = ((l / Q : ℕ) + 1 : ℝ) * ((Nat.count p Q : ℝ) * μ) := by
      push_cast
      ring
    _ ≤ ((l / Q : ℕ) + 1 : ℝ) * (C * Q) := by
      gcongr
    _ ≤ C * (l + Q) := by
      nlinarith

/-- Uniform interval count for the low one-level score. -/
theorem low_primeScore_interval_bound (S : Finset ℕ)
    (hprime : ∀ p ∈ S, Nat.Prime p)
    (hmu : 0 < primeReciprocalMean S) (x l : ℕ) :
    ((((Finset.Ico x (x + l)).filter (fun m =>
        (primeScore S m : ℝ) ≤ (3 / 4 : ℝ) * primeReciprocalMean S)).card : ℝ) *
      primeReciprocalMean S) ≤
        16 * (l + primeSquarePeriod S) := by
  classical
  apply periodic_filter_interval_weighted_bound _ _ _ _ _ 16
    (primeSquarePeriod_pos S hprime) hmu.le (by norm_num)
  · intro m
    apply propext
    change (primeScore S (m + primeSquarePeriod S) : ℝ) ≤ _ ↔
      (primeScore S m : ℝ) ≤ _
    rw [primeScore_periodic S m]
  · simpa only [Nat.count_eq_card_filter_range] using
      low_primeScore_period_bound S hprime hmu

/-- Uniform interval count for the high two-level score. -/
theorem high_primeSquareScore_interval_bound (S : Finset ℕ)
    (hprime : ∀ p ∈ S, Nat.Prime p) (hfive : ∀ p ∈ S, 5 ≤ p)
    (hmu : 0 < primeReciprocalMean S) (x l : ℕ) :
    ((((Finset.Ico x (x + l)).filter (fun m =>
        (3 / 2 : ℝ) * primeReciprocalMean S ≤
          (primeSquareScore S m : ℝ))).card : ℝ) *
      primeReciprocalMean S) ≤
        28 * (l + primeSquarePeriod S) := by
  classical
  apply periodic_filter_interval_weighted_bound _ _ _ _ _ 28
    (primeSquarePeriod_pos S hprime) hmu.le (by norm_num)
  · intro m
    apply propext
    change _ ≤ (primeSquareScore S (m + primeSquarePeriod S) : ℝ) ↔
      _ ≤ (primeSquareScore S m : ℝ)
    rw [primeSquareScore_periodic S m]
  · simpa only [Nat.count_eq_card_filter_range] using
      high_primeSquareScore_period_bound S hprime hfive hmu

end OpenProofs.Lib.P450Imported
end

/- Source unit: TuranLocal.lean; Will Blair, MIT License, commit 4f915a323443bfb1709a6805a013812016dca88a. -/
section
namespace OpenProofs.Lib.P450Imported

noncomputable def lowScoreSet (S : Finset ℕ) (s : Finset ℕ) : Finset ℕ := by
  classical
  exact s.filter fun m =>
    (primeScore S m : ℝ) ≤ (3 / 4 : ℝ) * primeReciprocalMean S

noncomputable def highSquareScoreSet (S : Finset ℕ) (s : Finset ℕ) : Finset ℕ := by
  classical
  exact s.filter fun m =>
    (3 / 2 : ℝ) * primeReciprocalMean S ≤ (primeSquareScore S m : ℝ)

noncomputable def lowMediumDivisors (S : Finset ℕ) (n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ioo n (2 * n)).filter fun d =>
    (primeScore S d : ℝ) ≤ (3 / 4 : ℝ) * primeReciprocalMean S

noncomputable def lowDivisorCovered (S : Finset ℕ) (n x y : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ico x (x + y)).filter fun m =>
    ∃ d ∈ lowMediumDivisors S n, d ∣ m

noncomputable def lowQuotientCovered (S : Finset ℕ) (n x y : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ico x (x + y)).filter fun m =>
    ∃ d ∈ Finset.Ioo n (2 * n),
      d ∣ m ∧
      ¬(primeScore S d : ℝ) ≤ (3 / 4 : ℝ) * primeReciprocalMean S ∧
      (primeScore S (m / d) : ℝ) ≤ (3 / 4 : ℝ) * primeReciprocalMean S

/-- Every bad point falls into the low-divisor class, the low-quotient class,
or the high two-level-score class. -/
theorem bad_filter_subset_turan_three_classes
    (S : Finset ℕ) (n x y : ℕ) :
    badFilter n (Finset.Ico x (x + y)) ⊆
      lowDivisorCovered S n x y ∪ lowQuotientCovered S n x y ∪
        highSquareScoreSet S (Finset.Ico x (x + y)) := by
  classical
  intro m hm
  unfold badFilter at hm
  have hm' := Finset.mem_filter.mp hm
  obtain ⟨d, hnd, hd2, hdm⟩ := hm'.2
  by_cases hdlow : (primeScore S d : ℝ) ≤
      (3 / 4 : ℝ) * primeReciprocalMean S
  · apply Finset.mem_union_left
    apply Finset.mem_union_left
    apply Finset.mem_filter.mpr
    refine ⟨hm'.1, d, ?_, hdm⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hnd, hd2⟩, hdlow⟩
  · by_cases hqlow : (primeScore S (m / d) : ℝ) ≤
        (3 / 4 : ℝ) * primeReciprocalMean S
    · apply Finset.mem_union_left
      apply Finset.mem_union_right
      have hmem : m ∈ Finset.Ico x (x + y) ∧
          ∃ d ∈ Finset.Ioo n (2 * n), d ∣ m ∧
            ¬(primeScore S d : ℝ) ≤ (3 / 4 : ℝ) * primeReciprocalMean S ∧
            (primeScore S (m / d) : ℝ) ≤
              (3 / 4 : ℝ) * primeReciprocalMean S :=
        ⟨hm'.1, d, Finset.mem_Ioo.mpr ⟨hnd, hd2⟩, hdm, hdlow, hqlow⟩
      simpa only [lowQuotientCovered, Finset.mem_filter] using hmem
    · apply Finset.mem_union_right
      apply Finset.mem_filter.mpr
      refine ⟨hm'.1, ?_⟩
      have hprod := primeScore_product_le_squareScore S d (m / d)
      have heq : d * (m / d) = m := Nat.mul_div_cancel' hdm
      rw [heq] at hprod
      have hprodR : (primeScore S d : ℝ) + primeScore S (m / d) ≤
          primeSquareScore S m := by exact_mod_cast hprod
      have hdhigh : (3 / 4 : ℝ) * primeReciprocalMean S < primeScore S d :=
        lt_of_not_ge hdlow
      have hqhigh : (3 / 4 : ℝ) * primeReciprocalMean S < primeScore S (m / d) :=
        lt_of_not_ge hqlow
      nlinarith [hprodR]

/-- There are few low-score medium divisors, with the same one-period boundary loss. -/
theorem lowMediumDivisors_weighted_bound
    (S : Finset ℕ) (hprime : ∀ p ∈ S, Nat.Prime p)
    (hmu : 0 < primeReciprocalMean S) (n : ℕ) :
    (lowMediumDivisors S n).card * primeReciprocalMean S ≤
      16 * (n + primeSquarePeriod S) := by
  classical
  have hsub : lowMediumDivisors S n ⊆
      lowScoreSet S (Finset.Ico n (n + n)) := by
    intro d hd
    have hd' : d ∈ Finset.Ioo n (2 * n) ∧
        (primeScore S d : ℝ) ≤ (3 / 4 : ℝ) * primeReciprocalMean S := by
      simpa only [lowMediumDivisors, Finset.mem_filter] using hd
    have hdi := Finset.mem_Ioo.mp hd'.1
    have hi : d ∈ Finset.Ico n (n + n) := by
      exact Finset.mem_Ico.mpr ⟨Nat.le_of_lt hdi.1, by omega⟩
    simpa only [lowScoreSet, Finset.mem_filter] using And.intro hi hd'.2
  have hcard : (lowMediumDivisors S n).card ≤
      (lowScoreSet S (Finset.Ico n (n + n))).card :=
    Finset.card_le_card hsub
  have hinterval := low_primeScore_interval_bound S hprime hmu n n
  have hcardR : ((lowMediumDivisors S n).card : ℝ) ≤
      (lowScoreSet S (Finset.Ico n (n + n))).card := by exact_mod_cast hcard
  have hmul := mul_le_mul_of_nonneg_right hcardR hmu.le
  simpa only [lowScoreSet] using le_trans hmul hinterval

/-- Crude union bound for points covered by a low-score medium divisor. -/
theorem lowDivisorCovered_card_le (S : Finset ℕ) (n x y : ℕ) (hn : 0 < n) :
    (lowDivisorCovered S n x y).card ≤
      (lowMediumDivisors S n).card * (y / n + 1) := by
  classical
  let U : ℕ → Finset ℕ := fun d =>
    (Finset.Ico x (x + y)).filter (fun m => d ∣ m)
  have hsub : lowDivisorCovered S n x y ⊆
      (lowMediumDivisors S n).biUnion U := by
    intro m hm
    have hm' : m ∈ Finset.Ico x (x + y) ∧
        ∃ d ∈ lowMediumDivisors S n, d ∣ m := by
      simpa only [lowDivisorCovered, Finset.mem_filter] using hm
    obtain ⟨d, hd, hdm⟩ := hm'.2
    exact Finset.mem_biUnion.mpr
      ⟨d, hd, Finset.mem_filter.mpr ⟨hm'.1, hdm⟩⟩
  calc
    (lowDivisorCovered S n x y).card
        ≤ ((lowMediumDivisors S n).biUnion U).card := Finset.card_le_card hsub
    _ ≤ ∑ d ∈ lowMediumDivisors S n, (U d).card := Finset.card_biUnion_le
    _ ≤ ∑ _d ∈ lowMediumDivisors S n, (y / n + 1) := by
      apply Finset.sum_le_sum
      intro d hd
      have hdf : d ∈ (Finset.Ioo n (2 * n)).filter (fun d =>
          (primeScore S d : ℝ) ≤
            (3 / 4 : ℝ) * primeReciprocalMean S) := by
        simpa only [lowMediumDivisors] using hd
      have hd' : d ∈ Finset.Ioo n (2 * n) := (Finset.mem_filter.mp hdf).1
      have hdi := Finset.mem_Ioo.mp hd'
      have hmulti := (multipleCount_floor_bounds d x y (lt_trans hn hdi.1)).2
      have hdiv : y / d ≤ y / n :=
        Nat.div_le_div_left (Nat.le_of_lt hdi.1) hn
      exact le_trans (by simpa only [U, multipleCount] using hmulti)
        (Nat.add_le_add_right hdiv 1)
    _ = (lowMediumDivisors S n).card * (y / n + 1) := by simp

/-- Under the eventual linear-scale hypotheses, the low-divisor class costs at
most `64/μ` of the interval. -/
theorem lowDivisorCovered_weighted_linear_bound
    (S : Finset ℕ) (hprime : ∀ p ∈ S, Nat.Prime p)
    (hmu : 0 < primeReciprocalMean S) (n x y : ℕ)
    (hn : 0 < n) (hnQ : primeSquarePeriod S ≤ n)
    (hy : n * (primeSquarePeriod S + 2) ≤ y) :
    ((lowDivisorCovered S n x y).card : ℝ) * primeReciprocalMean S ≤
      64 * y := by
  have hcard := lowDivisorCovered_card_le S n x y hn
  have hdcount := lowMediumDivisors_weighted_bound S hprime hmu n
  have hcardR : ((lowDivisorCovered S n x y).card : ℝ) ≤
      (((lowMediumDivisors S n).card * (y / n + 1) : ℕ) : ℝ) := by
    exact_mod_cast hcard
  have hmul := mul_le_mul_of_nonneg_right hcardR hmu.le
  have hfloor : n * (y / n) ≤ y := Nat.mul_div_le y n
  have hfloorR : (n : ℝ) * (y / n : ℕ) ≤ y := by exact_mod_cast hfloor
  have hyn : n ≤ y := by
    calc
      n = n * 1 := by omega
      _ ≤ n * (primeSquarePeriod S + 2) :=
        Nat.mul_le_mul_left n (by omega)
      _ ≤ y := hy
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hnQR : (primeSquarePeriod S : ℝ) ≤ n := by exact_mod_cast hnQ
  have hynR : (n : ℝ) ≤ y := by exact_mod_cast hyn
  calc
    ((lowDivisorCovered S n x y).card : ℝ) * primeReciprocalMean S
        ≤ ((lowMediumDivisors S n).card : ℝ) *
          ((y / n : ℕ) + 1) * primeReciprocalMean S := by
            simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_mul] using hmul
    _ = (((lowMediumDivisors S n).card : ℝ) * primeReciprocalMean S) *
          ((y / n : ℕ) + 1) := by ring
    _ ≤ (16 * (n + primeSquarePeriod S)) * ((y / n : ℕ) + 1) := by
      gcongr
    _ ≤ 64 * y := by
      nlinarith

/-- Consecutive candidate quotients for a divisor `d`. -/
def quotientRange (x y d : ℕ) : Finset ℕ :=
  Finset.Icc (x / d) ((x + y) / d)

lemma mem_quotientRange_of_dvd_mem_Ico {x y d m : ℕ}
    (hm : m ∈ Finset.Ico x (x + y)) (_hd : d ∣ m) :
    m / d ∈ quotientRange x y d := by
  rw [quotientRange, Finset.mem_Icc]
  have hlow : x / d ≤ m / d := Nat.div_le_div_right (Finset.mem_Ico.mp hm).1
  have hupp0 : m ≤ x + y := Nat.le_of_lt (Finset.mem_Ico.mp hm).2
  have hupp : m / d ≤ (x + y) / d := Nat.div_le_div_right hupp0
  exact ⟨hlow, hupp⟩

lemma quotientRange_eq_Ico (x y d : ℕ) :
    quotientRange x y d =
      Finset.Ico (x / d) (x / d + ((x + y) / d + 1 - x / d)) := by
  ext q
  simp only [quotientRange, Finset.mem_Icc, Finset.mem_Ico]
  have hxy : x / d ≤ (x + y) / d := Nat.div_le_div_right (Nat.le_add_right x y)
  omega

lemma quotientRange_length_le (x y d : ℕ) (hd : 0 < d) :
    (x + y) / d + 1 - x / d ≤ y / d + 2 := by
  have hupper : (x + y) / d ≤ x / d + y / d + 1 := by
    rw [Nat.add_div hd]
    split <;> omega
  have hlower : x / d ≤ (x + y) / d :=
    Nat.div_le_div_right (Nat.le_add_right x y)
  omega

/-- The low-quotient class costs at most `16(y+n(Q+2))/μ`. -/
theorem lowQuotientCovered_weighted_bound
    (S : Finset ℕ) (hprime : ∀ p ∈ S, Nat.Prime p)
    (hmu : 0 < primeReciprocalMean S) (n x y : ℕ) (hn : 0 < n) :
    ((lowQuotientCovered S n x y).card : ℝ) * primeReciprocalMean S ≤
      16 * (y + n * (primeSquarePeriod S + 2)) := by
  classical
  let D := Finset.Ioo n (2 * n)
  let C : ℕ → Finset ℕ := fun d => lowScoreSet S (quotientRange x y d)
  let PairSet : Finset (ℕ × ℕ) := D.biUnion fun d => (C d).image fun q => (d, q)
  have hcover : lowQuotientCovered S n x y ⊆
      PairSet.image (fun z => z.1 * z.2) := by
    intro m hm
    have hm' : m ∈ Finset.Ico x (x + y) ∧
        ∃ d ∈ Finset.Ioo n (2 * n), d ∣ m ∧
          ¬(primeScore S d : ℝ) ≤ (3 / 4 : ℝ) * primeReciprocalMean S ∧
          (primeScore S (m / d) : ℝ) ≤
            (3 / 4 : ℝ) * primeReciprocalMean S := by
      simpa only [lowQuotientCovered, Finset.mem_filter] using hm
    obtain ⟨d, hdD, hdm, hdgood, hqlow⟩ := hm'.2
    apply Finset.mem_image.mpr
    refine ⟨(d, m / d), ?_, ?_⟩
    · apply Finset.mem_biUnion.mpr
      refine ⟨d, by simpa only [D] using hdD, ?_⟩
      apply Finset.mem_image.mpr
      refine ⟨m / d, ?_, rfl⟩
      have hqr := mem_quotientRange_of_dvd_mem_Ico hm'.1 hdm
      simpa only [C, lowScoreSet, Finset.mem_filter] using And.intro hqr hqlow
    · simp only
      exact Nat.mul_div_cancel' hdm
  have hcard : (lowQuotientCovered S n x y).card ≤
      ∑ d ∈ D, (C d).card := by
    calc
      (lowQuotientCovered S n x y).card
          ≤ (PairSet.image (fun z => z.1 * z.2)).card := Finset.card_le_card hcover
      _ ≤ PairSet.card := Finset.card_image_le
      _ ≤ ∑ d ∈ D, ((C d).image fun q => (d, q)).card := by
        exact Finset.card_biUnion_le
      _ = ∑ d ∈ D, (C d).card := by
        apply Finset.sum_congr rfl
        intro d _hd
        rw [Finset.card_image_iff.mpr]
        intro a _ha b _hb hab
        exact congrArg Prod.snd hab
  have hcand (d : ℕ) (hdD : d ∈ D) :
      ((C d).card : ℝ) * primeReciprocalMean S ≤
        16 * ((y / d + 2 + primeSquarePeriod S : ℕ) : ℝ) := by
    have hdI : d ∈ Finset.Ioo n (2 * n) := by simpa only [D] using hdD
    have hdpos : 0 < d := lt_trans hn (Finset.mem_Ioo.mp hdI).1
    let l := (x + y) / d + 1 - x / d
    have hi := low_primeScore_interval_bound S hprime hmu (x / d) l
    have heq := quotientRange_eq_Ico x y d
    have hlen := quotientRange_length_le x y d hdpos
    dsimp only [C]
    rw [heq]
    dsimp only [l] at hi
    exact le_trans hi (by
      have hlenR : ((l : ℕ) : ℝ) ≤ (y / d + 2 : ℕ) := by exact_mod_cast hlen
      push_cast at hlenR ⊢
      gcongr)
  have hsumWeighted :
      ((∑ d ∈ D, (C d).card : ℕ) : ℝ) * primeReciprocalMean S ≤
        ∑ d ∈ D, (16 : ℝ) * ((y / d + 2 + primeSquarePeriod S : ℕ) : ℝ) := by
    rw [Nat.cast_sum, Finset.sum_mul]
    exact Finset.sum_le_sum hcand
  have hsumDiv : ∑ d ∈ D, y / d ≤ y := by
    have hterm (d : ℕ) (hdD : d ∈ D) : y / d ≤ y / n := by
      have hdI : d ∈ Finset.Ioo n (2 * n) := by simpa only [D] using hdD
      exact Nat.div_le_div_left (Nat.le_of_lt (Finset.mem_Ioo.mp hdI).1) hn
    calc
      ∑ d ∈ D, y / d ≤ ∑ _d ∈ D, y / n := Finset.sum_le_sum hterm
      _ = D.card * (y / n) := by simp
      _ ≤ n * (y / n) := by
        gcongr
        dsimp only [D]
        rw [Nat.card_Ioo]
        omega
      _ ≤ y := Nat.mul_div_le y n
  have hDcard : D.card ≤ n := by
    dsimp only [D]
    rw [Nat.card_Ioo]
    omega
  have hsumBound :
      ∑ d ∈ D, (y / d + 2 + primeSquarePeriod S) ≤
        y + n * (primeSquarePeriod S + 2) := by
    calc
      ∑ d ∈ D, (y / d + 2 + primeSquarePeriod S) =
          (∑ d ∈ D, y / d) + D.card * (primeSquarePeriod S + 2) := by
        simp_rw [show ∀ d : ℕ, y / d + 2 + primeSquarePeriod S =
          y / d + (primeSquarePeriod S + 2) by intro; omega]
        rw [Finset.sum_add_distrib]
        simp
      _ ≤ y + n * (primeSquarePeriod S + 2) := by gcongr
  have hcardR : ((lowQuotientCovered S n x y).card : ℝ) ≤
      ((∑ d ∈ D, (C d).card : ℕ) : ℝ) := by exact_mod_cast hcard
  have hmul := mul_le_mul_of_nonneg_right hcardR hmu.le
  calc
    ((lowQuotientCovered S n x y).card : ℝ) * primeReciprocalMean S
        ≤ ((∑ d ∈ D, (C d).card : ℕ) : ℝ) * primeReciprocalMean S := hmul
    _ ≤ ∑ d ∈ D, (16 : ℝ) *
        ((y / d + 2 + primeSquarePeriod S : ℕ) : ℝ) := hsumWeighted
    _ = 16 * ((∑ d ∈ D,
        (y / d + 2 + primeSquarePeriod S) : ℕ) : ℝ) := by
      push_cast
      rw [Finset.mul_sum]
    _ ≤ 16 * (y + n * (primeSquarePeriod S + 2)) := by
      have hsumBoundR :
          ((∑ d ∈ D, (y / d + 2 + primeSquarePeriod S) : ℕ) : ℝ) ≤
            (y + n * (primeSquarePeriod S + 2) : ℕ) := by exact_mod_cast hsumBound
      have hsumBoundR' :
          ((∑ d ∈ D, (y / d + 2 + primeSquarePeriod S) : ℕ) : ℝ) ≤
            (y : ℝ) + n * (primeSquarePeriod S + 2) := by
        simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hsumBoundR
      exact mul_le_mul_of_nonneg_left hsumBoundR' (by norm_num)

/-- At scale `y ≥ n(Q+2)`, the low-quotient class costs at most `32y/μ`. -/
theorem lowQuotientCovered_weighted_linear_bound
    (S : Finset ℕ) (hprime : ∀ p ∈ S, Nat.Prime p)
    (hmu : 0 < primeReciprocalMean S) (n x y : ℕ) (hn : 0 < n)
    (hy : n * (primeSquarePeriod S + 2) ≤ y) :
    ((lowQuotientCovered S n x y).card : ℝ) * primeReciprocalMean S ≤
      32 * y := by
  have h := lowQuotientCovered_weighted_bound S hprime hmu n x y hn
  have hyR : ((n * (primeSquarePeriod S + 2) : ℕ) : ℝ) ≤ y := by
    exact_mod_cast hy
  push_cast at hyR
  exact le_trans h (by nlinarith)

/-- At the same scale, the high-square-score class costs at most `56y/μ`. -/
theorem highSquareScoreSet_weighted_linear_bound
    (S : Finset ℕ) (hprime : ∀ p ∈ S, Nat.Prime p)
    (hfive : ∀ p ∈ S, 5 ≤ p)
    (hmu : 0 < primeReciprocalMean S) (n x y : ℕ) (hn : 0 < n)
    (hy : n * (primeSquarePeriod S + 2) ≤ y) :
    ((highSquareScoreSet S (Finset.Ico x (x + y))).card : ℝ) *
        primeReciprocalMean S ≤ 56 * y := by
  have h := high_primeSquareScore_interval_bound S hprime hfive hmu x y
  have hQy : primeSquarePeriod S ≤ y := by
    calc
      primeSquarePeriod S ≤ primeSquarePeriod S + 2 := by omega
      _ = 1 * (primeSquarePeriod S + 2) := by omega
      _ ≤ n * (primeSquarePeriod S + 2) :=
        Nat.mul_le_mul_right (primeSquarePeriod S + 2) hn
      _ ≤ y := hy
  have hQyR : (primeSquarePeriod S : ℝ) ≤ y := by exact_mod_cast hQy
  simpa only [highSquareScoreSet] using le_trans h (by nlinarith)

/-- The finite-prime Turán decomposition gives a translate-uniform weighted
bound for all integers with a medium divisor. -/
theorem badFilter_Ico_weighted_linear_bound
    (S : Finset ℕ) (hprime : ∀ p ∈ S, Nat.Prime p)
    (hfive : ∀ p ∈ S, 5 ≤ p)
    (hmu : 0 < primeReciprocalMean S) (n x y : ℕ) (hn : 0 < n)
    (hnQ : primeSquarePeriod S ≤ n)
    (hy : n * (primeSquarePeriod S + 2) ≤ y) :
    ((badFilter n (Finset.Ico x (x + y))).card : ℝ) *
        primeReciprocalMean S ≤ 152 * y := by
  have hsub := bad_filter_subset_turan_three_classes S n x y
  have hcard : (badFilter n (Finset.Ico x (x + y))).card ≤
      (lowDivisorCovered S n x y).card +
      (lowQuotientCovered S n x y).card +
      (highSquareScoreSet S (Finset.Ico x (x + y))).card := by
    calc
      (badFilter n (Finset.Ico x (x + y))).card
          ≤ ((lowDivisorCovered S n x y ∪ lowQuotientCovered S n x y) ∪
              highSquareScoreSet S (Finset.Ico x (x + y))).card :=
        Finset.card_le_card hsub
      _ ≤ (lowDivisorCovered S n x y ∪ lowQuotientCovered S n x y).card +
            (highSquareScoreSet S (Finset.Ico x (x + y))).card :=
        Finset.card_union_le _ _
      _ ≤ ((lowDivisorCovered S n x y).card +
            (lowQuotientCovered S n x y).card) +
            (highSquareScoreSet S (Finset.Ico x (x + y))).card := by
        gcongr
        exact Finset.card_union_le _ _
  have hcardR : ((badFilter n (Finset.Ico x (x + y))).card : ℝ) ≤
      (lowDivisorCovered S n x y).card +
      (lowQuotientCovered S n x y).card +
      (highSquareScoreSet S (Finset.Ico x (x + y))).card := by
    exact_mod_cast hcard
  have hmul := mul_le_mul_of_nonneg_right hcardR hmu.le
  have hlow := lowDivisorCovered_weighted_linear_bound
    S hprime hmu n x y hn hnQ hy
  have hquot := lowQuotientCovered_weighted_linear_bound
    S hprime hmu n x y hn hy
  have hhigh := highSquareScoreSet_weighted_linear_bound
    S hprime hfive hmu n x y hn hy
  nlinarith

/-- The weighted estimate implies the requested open-interval inequality whenever
the selected-prime reciprocal mass pays the constant `152/ε`. -/
theorem uniformlySparse_of_turan_budget
    (S : Finset ℕ) (hprime : ∀ p ∈ S, Nat.Prime p)
    (hfive : ∀ p ∈ S, 5 ≤ p)
    (hmu : 0 < primeReciprocalMean S)
    (ε : ℝ) (hbudget : 152 ≤ ε * primeReciprocalMean S)
    (n y : ℕ) (hn : 0 < n) (hnQ : primeSquarePeriod S ≤ n)
    (hy : n * (primeSquarePeriod S + 2) ≤ y) :
    UniformlySparse ε n y := by
  intro x
  have hsub : badIntegers n x y ⊆
      badFilter n (Finset.Ico x (x + y)) := by
    intro m hm
    have hm' : m ∈ Finset.Ioo x (x + y) ∧ HasMediumDivisor n m := by
      simpa only [badIntegers, Finset.mem_filter] using hm
    have hi : m ∈ Finset.Ico x (x + y) := by
      exact Finset.mem_Ico.mpr ⟨Nat.le_of_lt (Finset.mem_Ioo.mp hm'.1).1,
        (Finset.mem_Ioo.mp hm'.1).2⟩
    have hmem : m ∈ Finset.Ico x (x + y) ∧ HasMediumDivisor n m := ⟨hi, hm'.2⟩
    simpa only [badFilter, Finset.mem_filter] using hmem
  have hcard : (localCount n x y : ℝ) ≤
      (badFilter n (Finset.Ico x (x + y))).card := by
    unfold localCount
    exact_mod_cast Finset.card_le_card hsub
  have hcardmu := mul_le_mul_of_nonneg_right hcard hmu.le
  have hweighted := badFilter_Ico_weighted_linear_bound
    S hprime hfive hmu n x y hn hnQ hy
  have hlocal : (localCount n x y : ℝ) * primeReciprocalMean S ≤ 152 * y :=
    le_trans hcardmu hweighted
  have hy0 : (0 : ℝ) ≤ y := by positivity
  have hpay : (152 : ℝ) * y ≤
      (ε * primeReciprocalMean S) * y :=
    mul_le_mul_of_nonneg_right hbudget hy0
  have hscaled : (localCount n x y : ℝ) * primeReciprocalMean S ≤
      (ε * y) * primeReciprocalMean S := by
    calc
      (localCount n x y : ℝ) * primeReciprocalMean S ≤ 152 * y := hlocal
      _ ≤ (ε * primeReciprocalMean S) * y := hpay
      _ = (ε * y) * primeReciprocalMean S := by ring
  exact le_of_mul_le_mul_right hscaled hmu

/-- The explicit linear coefficient attached to a fixed finite prime set. -/
def turanLinearScale (S : Finset ℕ) (n : ℕ) : ℕ :=
  n * (primeSquarePeriod S + 2)

/-- For one target `ε`, any selected-prime set with enough reciprocal mass
yields the claimed linear scale beyond its fixed square period. -/
theorem eventually_uniformlySparse_turanLinearScale_of_budget
    (S : Finset ℕ) (hprime : ∀ p ∈ S, Nat.Prime p)
    (hfive : ∀ p ∈ S, 5 ≤ p)
    (hmu : 0 < primeReciprocalMean S)
    (ε : ℝ) (hbudget : 152 ≤ ε * primeReciprocalMean S) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ y : ℕ, turanLinearScale S n ≤ y → UniformlySparse ε n y := by
  refine ⟨max 1 (primeSquarePeriod S), ?_⟩
  intro n hn y hy
  have hnpos : 0 < n := lt_of_lt_of_le (by omega) (le_trans (le_max_left _ _) hn)
  have hnQ : primeSquarePeriod S ≤ n := le_trans (le_max_right _ _) hn
  exact uniformlySparse_of_turan_budget S hprime hfive hmu ε
    hbudget n y hnpos hnQ hy

end OpenProofs.Lib.P450Imported
end

/- Source unit: PrimeSelection.lean; Will Blair, MIT License, commit 4f915a323443bfb1709a6805a013812016dca88a. -/
section
namespace OpenProofs.Lib.P450Imported

/-- Non-summability of prime reciprocals means that finite prime sums are
unbounded. -/
theorem exists_prime_finset_reciprocal_sum_gt (C : ℝ) :
    ∃ T : Finset Nat.Primes, C < ∑ p ∈ T, (1 : ℝ) / (p : ℝ) := by
  by_contra h
  have hbound : ∀ T : Finset Nat.Primes,
      (∑ p ∈ T, (1 : ℝ) / (p : ℝ)) ≤ C := by
    intro T
    exact le_of_not_gt (fun hTC => h ⟨T, hTC⟩)
  apply Nat.Primes.not_summable_one_div
  apply summable_of_sum_le
  · intro p
    positivity
  · exact hbound

/-- Deleting the finitely many primes below five still leaves finite prime
sets of arbitrarily large reciprocal mass. -/
theorem exists_large_primeReciprocalMean (C : ℝ) :
    ∃ S : Finset ℕ,
      (∀ p ∈ S, Nat.Prime p) ∧
      (∀ p ∈ S, 5 ≤ p) ∧
      C < primeReciprocalMean S := by
  classical
  obtain ⟨T, hT⟩ := exists_prime_finset_reciprocal_sum_gt (C + 5)
  let H : Finset Nat.Primes := T.filter fun p => 5 ≤ (p : ℕ)
  let L : Finset Nat.Primes := T.filter fun p => ¬ 5 ≤ (p : ℕ)
  let S : Finset ℕ := H.image (fun p : Nat.Primes => (p : ℕ))
  have hSprime : ∀ p ∈ S, Nat.Prime p := by
    intro p hp
    have hp' : p ∈ H.image (fun q : Nat.Primes => (q : ℕ)) := by
      simpa only [S] using hp
    obtain ⟨q, hqH, hqp⟩ := Finset.mem_image.mp hp'
    subst p
    exact q.property
  have hSfive : ∀ p ∈ S, 5 ≤ p := by
    intro p hp
    have hp' : p ∈ H.image (fun q : Nat.Primes => (q : ℕ)) := by
      simpa only [S] using hp
    obtain ⟨q, hqH, hqp⟩ := Finset.mem_image.mp hp'
    subst p
    have hqfilter : q ∈ T.filter (fun q : Nat.Primes => 5 ≤ (q : ℕ)) := by
      simpa only [H] using hqH
    exact (Finset.mem_filter.mp hqfilter).2
  have hmean : primeReciprocalMean S =
      ∑ p ∈ H, (1 : ℝ) / (p : ℝ) := by
    unfold primeReciprocalMean
    change (∑ p ∈ H.image (fun q : Nat.Primes => (q : ℕ)),
      (1 : ℝ) / (p : ℝ)) = _
    exact Finset.sum_image Set.injOn_subtype_val
  have hcardL : L.card ≤ 5 := by
    have hinj : Set.InjOn (fun p : Nat.Primes => (p : ℕ)) L :=
      Set.injOn_subtype_val
    have himage : (L.image fun p : Nat.Primes => (p : ℕ)) ⊆ Finset.range 5 := by
      intro p hp
      obtain ⟨q, hqL, hqp⟩ := Finset.mem_image.mp hp
      subst p
      have hqfilter : q ∈ T.filter (fun q : Nat.Primes => ¬5 ≤ (q : ℕ)) := by
        simpa only [L] using hqL
      have hnot : ¬5 ≤ (q : ℕ) := (Finset.mem_filter.mp hqfilter).2
      exact Finset.mem_range.mpr (by omega)
    calc
      L.card = (L.image fun p : Nat.Primes => (p : ℕ)).card := by
        symm
        exact Finset.card_image_iff.mpr hinj
      _ ≤ (Finset.range 5).card := Finset.card_le_card himage
      _ = 5 := Finset.card_range 5
  have hlow : (∑ p ∈ L, (1 : ℝ) / (p : ℝ)) ≤ 5 := by
    calc
      (∑ p ∈ L, (1 : ℝ) / (p : ℝ)) ≤ L.card • (1 : ℝ) := by
        apply Finset.sum_le_card_nsmul
        intro p hp
        have hpR : (0 : ℝ) < (p : ℝ) := by
          exact_mod_cast p.property.pos
        apply (div_le_one hpR).2
        exact_mod_cast (show 1 ≤ (p : ℕ) from le_trans (by omega) p.property.two_le)
      _ = (L.card : ℝ) := by simp
      _ ≤ 5 := Nat.cast_le.mpr hcardL
  have hpartition :
      (∑ p ∈ H, (1 : ℝ) / (p : ℝ)) +
        (∑ p ∈ L, (1 : ℝ) / (p : ℝ)) =
          ∑ p ∈ T, (1 : ℝ) / (p : ℝ) := by
    simpa only [H, L] using Finset.sum_filter_add_sum_filter_not T
      (fun p : Nat.Primes => 5 ≤ (p : ℕ))
      (fun p : Nat.Primes => (1 : ℝ) / (p : ℝ))
  refine ⟨S, hSprime, hSfive, ?_⟩
  rw [hmean]
  linarith

end OpenProofs.Lib.P450Imported
end

/- Source unit: DenseBlock.lean; Will Blair, MIT License, commit 4f915a323443bfb1709a6805a013812016dca88a. -/
section
namespace OpenProofs.Lib.P450Imported

/-- A translate immediately to the right of `(2n)! + n` is completely filled
with integers having a divisor in `(n,2n)`, up to length `n`. -/
theorem dense_factorial_translate (n y : ℕ) (hy : y ≤ n) :
    localCount n (Nat.factorial (2 * n) + n) y = y - 1 := by
  classical
  unfold localCount badIntegers
  rw [Finset.card_filter_eq_iff.mpr]
  · rw [Nat.card_Ioo]
    omega
  · intro m hm
    rw [Finset.mem_Ioo] at hm
    let k := m - (Nat.factorial (2 * n) + n)
    have hkpos : 0 < k := Nat.sub_pos_of_lt hm.1
    have hklt : k < y := by
      dsimp [k]
      omega
    have hmk : Nat.factorial (2 * n) + n + k = m := by
      dsimp [k]
      omega
    refine ⟨n + k, by omega, by omega, ?_⟩
    have hd : n + k ∣ Nat.factorial (2 * n) :=
      Nat.dvd_factorial (by omega) (by omega)
    have hs : n + k ∣ Nat.factorial (2 * n) + (n + k) :=
      dvd_add hd (dvd_refl (n + k))
    rw [← hmk]
    simpa [Nat.add_assoc] using hs

/-- Consequently, any uniform estimate at a length `y ≤ n` must at least
accommodate the density `(y-1)/y` of this explicit translate. -/
theorem uniform_sparse_forces_dense_block_bound (ε : ℝ) (n y : ℕ)
    (hy : y ≤ n) (h : UniformlySparse ε n y) :
    (y - 1 : ℕ) ≤ ε * (y : ℝ) := by
  have hx := h (Nat.factorial (2 * n) + n)
  rw [dense_factorial_translate n y hy] at hx
  exact_mod_cast hx

/-- Negative-space form: if `εy < y-1` and `y ≤ n`, the requested uniform
bound is impossible. -/
theorem not_uniformlySparse_of_lt_dense_block (ε : ℝ) (n y : ℕ)
    (hy : y ≤ n) (hε : ε * (y : ℝ) < (y - 1 : ℕ)) :
    ¬ UniformlySparse ε n y := by
  intro h
  have hb := uniform_sparse_forces_dense_block_bound ε n y hy h
  exact (not_lt_of_ge hb) hε

end OpenProofs.Lib.P450Imported
end

/- Source unit: TuranAnswer.lean; Will Blair, MIT License, commit 4f915a323443bfb1709a6805a013812016dca88a. -/
section
namespace OpenProofs.Lib.P450Imported

/-- For positive `ε`, choose a finite set of primes at least five whose
reciprocal mass exceeds `152/ε`.  The nonpositive branch is irrelevant to the
asymptotic specification. -/
noncomputable def turanPrimeSet (ε : ℝ) : Finset ℕ :=
  if _hε : 0 < ε then
    Classical.choose (exists_large_primeReciprocalMean (152 / ε))
  else ∅

theorem turanPrimeSet_spec (ε : ℝ) (hε : 0 < ε) :
    (∀ p ∈ turanPrimeSet ε, Nat.Prime p) ∧
    (∀ p ∈ turanPrimeSet ε, 5 ≤ p) ∧
    152 / ε < primeReciprocalMean (turanPrimeSet ε) := by
  rw [turanPrimeSet, dif_pos hε]
  exact Classical.choose_spec (exists_large_primeReciprocalMean (152 / ε))

/-- The explicit answer: a constant depending only on `ε`, namely the square
prime period of a finite selected set plus two, times `n`. -/
noncomputable def turanLinearAnswer (ε : ℝ) (n : ℕ) : ℕ :=
  n * (primeSquarePeriod (turanPrimeSet ε) + 2)

/-- Main upper bound: Erdős Problem 450 admits a translate-uniform linear scale
`y = C(ε)n`. -/
theorem turanLinearAnswer_isSufficientScale :
    IsSufficientScale turanLinearAnswer := by
  intro ε hε
  have hs := turanPrimeSet_spec ε hε
  have hCpos : 0 < (152 : ℝ) / ε := div_pos (by norm_num) hε
  have hmu : 0 < primeReciprocalMean (turanPrimeSet ε) :=
    lt_trans hCpos hs.2.2
  have hbudget : 152 ≤ ε * primeReciprocalMean (turanPrimeSet ε) := by
    have hstrict : (152 : ℝ) <
        ε * primeReciprocalMean (turanPrimeSet ε) := by
      have := (div_lt_iff₀ hε).mp hs.2.2
      nlinarith
    exact hstrict.le
  obtain ⟨N, hN⟩ := eventually_uniformlySparse_turanLinearScale_of_budget
    (turanPrimeSet ε) hs.1 hs.2.1 hmu ε hbudget
  refine ⟨N, ?_⟩
  intro n hn y hy
  apply hN n hn y
  simpa only [turanLinearScale, turanLinearAnswer] using hy

/-- The factorial dense block gives a matching linear lower obstruction: for
every target below one, length exactly `n` fails for all sufficiently large
`n`. -/
theorem eventually_not_uniformlySparse_at_n
    (ε : ℝ) (hε : ε < 1) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ¬ UniformlySparse ε n n := by
  have hδ : 0 < (1 - ε : ℝ) := sub_pos.mpr hε
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((1 : ℝ) / (1 - ε))
  refine ⟨max 2 N₀, ?_⟩
  intro n hn
  have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
  have hN₀n : N₀ ≤ n := le_trans (le_max_right _ _) hn
  have hlarge : (1 : ℝ) / (1 - ε) < n :=
    lt_of_lt_of_le hN₀ (by exact_mod_cast hN₀n)
  have hprod : (1 : ℝ) < (n : ℝ) * (1 - ε) :=
    (div_lt_iff₀ hδ).mp hlarge
  apply not_uniformlySparse_of_lt_dense_block ε n n le_rfl
  rw [Nat.cast_sub (by omega : 1 ≤ n)]
  norm_num
  ring_nf at hprod ⊢
  linarith

/-- Consequently every sufficient eventual threshold has to exceed `n`
eventually for each fixed `0 < ε < 1`; together with the Turán upper theorem,
the optimal order is linear in `n` (with constants depending on `ε`). -/
theorem sufficientScale_eventually_gt_n
    (Y : ℝ → ℕ → ℕ) (hY : IsSufficientScale Y)
    (ε : ℝ) (hεpos : 0 < ε) (hεone : ε < 1) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → n < Y ε n := by
  obtain ⟨N₁, hN₁⟩ := hY ε hεpos
  obtain ⟨N₂, hN₂⟩ := eventually_not_uniformlySparse_at_n ε hεone
  refine ⟨max N₁ N₂, ?_⟩
  intro n hn
  have hn₁ : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn₂ : N₂ ≤ n := le_trans (le_max_right _ _) hn
  by_contra hnot
  have hYn : Y ε n ≤ n := Nat.le_of_not_gt hnot
  exact hN₂ n hn₂ (hN₁ n hn₁ n hYn)

end OpenProofs.Lib.P450Imported
end
