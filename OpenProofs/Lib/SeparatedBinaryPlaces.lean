import FormalConjectures.ErdosProblems.«331»

/-! Ruzsa's separated binary-place construction, implemented by base-four recursion. -/
namespace OpenProofs.Lib.SeparatedBinaryPlaces
open Filter
open scoped Asymptotics

noncomputable def sb_spread (n : ℕ) : ℕ :=
  if hn : n = 0 then 0 else n % 2 + 4 * sb_spread (n / 2)
termination_by n
decreasing_by omega

lemma sb_spread_eq (n : ℕ) :
    sb_spread n = n % 2 + 4 * sb_spread (n / 2) := by
  rw [sb_spread]
  split_ifs with hn
  · subst n
    simp [sb_spread]
  · rfl

lemma sb_pair_unique (a b c d : ℕ)
    (h : sb_spread a + 2 * sb_spread b = sb_spread c + 2 * sb_spread d) :
    a = c ∧ b = d := by
  suffices ∀ n a b c d : ℕ, a + b + c + d = n →
      sb_spread a + 2 * sb_spread b = sb_spread c + 2 * sb_spread d →
      a = c ∧ b = d by
    exact this (a + b + c + d) a b c d rfl h
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a b c d hn he
    by_cases hz : n = 0
    · omega
    have hsmall : a / 2 + b / 2 + c / 2 + d / 2 < n := by omega
    rw [sb_spread_eq a, sb_spread_eq b, sb_spread_eq c, sb_spread_eq d] at he
    have ha : a % 2 = c % 2 := by omega
    have hb : b % 2 = d % 2 := by omega
    have hquot : sb_spread (a / 2) + 2 * sb_spread (b / 2) =
        sb_spread (c / 2) + 2 * sb_spread (d / 2) := by omega
    obtain ⟨hac, hbd⟩ := ih _ hsmall (a / 2) (b / 2) (c / 2) (d / 2) rfl hquot
    omega

lemma sb_spread_injective : Function.Injective sb_spread := by
  intro a b h
  exact (sb_pair_unique a 0 b 0 (by omega)).1

lemma sb_double_injective : Function.Injective (fun n => 2 * sb_spread n) := by
  intro a b h
  dsimp only at h
  apply sb_spread_injective
  omega

lemma sb_spread_lt (k n : ℕ) (hn : n < 2 ^ k) : sb_spread n < 4 ^ k := by
  induction k generalizing n with
  | zero =>
    have : n = 0 := by simpa using hn
    subst n
    simp [sb_spread]
  | succ k ih =>
    have hhalf : n / 2 < 2 ^ k := by
      rw [pow_succ] at hn
      omega
    have ht := ih (n / 2) hhalf
    rw [sb_spread_eq, pow_succ]
    omega

open scoped Classical in
lemma sb_count_lower (f : ℕ → ℕ) (hinj : Function.Injective f)
    (hbound : ∀ k a : ℕ, a < 2 ^ k → f a < 2 * 4 ^ k)
    (k n : ℕ) (hn : 2 * 4 ^ k ≤ n) :
    2 ^ k ≤ Nat.count (· ∈ Set.range f) n := by
  rw [Nat.count_eq_card_filter_range]
  calc
    2 ^ k = (Finset.range (2 ^ k)).card := by simp
    _ = ((Finset.range (2 ^ k)).image f).card :=
      (Finset.card_image_of_injective _ hinj).symm
    _ ≤ ((Finset.range n).filter (· ∈ Set.range f)).card := by
      apply Finset.card_le_card
      intro x hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      refine Finset.mem_filter.mpr ⟨?_, ⟨a, rfl⟩⟩
      exact Finset.mem_range.mpr ((hbound k a (Finset.mem_range.mp ha)).trans_le hn)

open scoped Classical in
lemma sb_growth (f : ℕ → ℕ) (hinj : Function.Injective f)
    (hbound : ∀ k a : ℕ, a < 2 ^ k → f a < 2 * 4 ^ k) :
    (fun n : ℕ => (n : ℝ) ^ (1 / 2 : ℝ)) =O[atTop]
      (fun n : ℕ => (Nat.count (· ∈ Set.range f) n : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨3, Filter.eventually_atTop.mpr ⟨2, ?_⟩⟩
  intro n hn
  let k := Nat.log 4 (n / 2)
  have hlow : 4 ^ k ≤ n / 2 := Nat.pow_log_le_self 4 (by omega)
  have hup : n / 2 < 4 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have hthresh : 2 * 4 ^ k ≤ n := by omega
  have hupper : n < 8 * 4 ^ k := by rw [pow_succ] at hup; omega
  have hc := sb_count_lower f hinj hbound k n hthresh
  have hcr : (2 : ℝ) ^ k ≤ (Nat.count (· ∈ Set.range f) n : ℝ) := by exact_mod_cast hc
  have hur : (n : ℝ) < 8 * (4 : ℝ) ^ k := by exact_mod_cast hupper
  have hp : ((2 : ℝ) ^ k) ^ 2 = (4 : ℝ) ^ k := by
    rw [pow_two, ← mul_pow]
    norm_num
  have hs : Real.sqrt (n : ℝ) ≤ 3 * (2 : ℝ) ^ k := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) k]
  rw [← Real.sqrt_eq_rpow, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]
  linarith

open scoped Classical in
lemma sb_counterexample :
    ¬ ∀ A B : Set ℕ,
    (fun (n : ℕ) ↦ (n : ℝ) ^ (1 / 2 : ℝ)) =O[atTop] (fun (n : ℕ) ↦ (Nat.count (· ∈ A) n : ℝ)) →
    (fun (n : ℕ) ↦ (n : ℝ) ^ (1 / 2 : ℝ)) =O[atTop] (fun (n : ℕ) ↦ (Nat.count (· ∈ B) n : ℝ)) →
    { s : ℕ × ℕ × ℕ × ℕ | let ⟨a₁, a₂, b₁, b₂⟩ := s
      a₁ ∈ A ∧ a₂ ∈ A ∧ b₁ ∈ B ∧ b₂ ∈ B ∧
      a₁ ≠ a₂ ∧ a₁ + b₂ = a₂ + b₁ }.Infinite := by
  intro hall
  have hA := sb_growth sb_spread sb_spread_injective (by
    intro k a ha
    have h := sb_spread_lt k a ha
    omega)
  have hB := sb_growth (fun n => 2 * sb_spread n) sb_double_injective (by
    intro k a ha
    have h := sb_spread_lt k a ha
    omega)
  have hi := hall (Set.range sb_spread) (Set.range (fun n => 2 * sb_spread n)) hA hB
  obtain ⟨⟨a₁, a₂, b₁, b₂⟩, ha₁, ha₂, hb₁, hb₂, hne, he⟩ := hi.nonempty
  obtain ⟨a, rfl⟩ := ha₁
  obtain ⟨c, rfl⟩ := ha₂
  obtain ⟨d, rfl⟩ := hb₁
  obtain ⟨b, rfl⟩ := hb₂
  exact hne (congrArg sb_spread (sb_pair_unique a b c d he).1)

end OpenProofs.Lib.SeparatedBinaryPlaces
