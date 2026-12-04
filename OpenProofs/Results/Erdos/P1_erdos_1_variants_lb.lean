import FormalConjectures.ErdosProblems.«1»

/-!
# `Erdos1.erdos_1.variants.lb`

Upstream: `Erdos1.erdos_1.variants.lb` (category research solved), `FormalConjectures/ErdosProblems/1.lean` line 90.
Proof idea: Erdős–Moser (1956) second-moment argument directly over `ℤ` on `A.powerset`.
By induction on `A`, `∑ S ∈ A.powerset, (2 * ∑ S - ∑ A)^2 = 2^n * ∑ a ∈ A, a^2 ≤ 2^n * n * N^2`.
For `n ≥ 2` and `m = 2^(n-2)`, distinct integer subset sums force at most `2m = 2^(n-1)` subsets
`S ⊆ A` to satisfy `|2 * ∑ S - ∑ A| < 2m` (their sums lie in an interval `[s₀, s₀ + 2m)`).
The remaining `≥ 2^(n-1)` subsets each contribute at least `(2^(n-1))^2` to the second moment,
yielding `2^(3n-3) ≤ 2^n * n * N^2`, i.e. `2^(2n) ≤ 8 * n * N^2 ≤ 16 * n * N^2`, hence
`(1 / 4) * 2^n / √n ≤ N` for all `n` (with `o = 0`).
-/

open Filter
open scoped Topology Real
open Erdos1

namespace OpenProofs.Erdos1

private lemma e1_variance (A : Finset ℕ) :
    ∑ S ∈ A.powerset, (2 * ((S.sum id : ℕ) : ℤ) - ((A.sum id : ℕ) : ℤ)) ^ 2 =
      2 ^ A.card * ∑ a ∈ A, (a : ℤ) ^ 2 := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert x A hx ih =>
    have hdisj : Disjoint A.powerset (A.powerset.image (insert x)) := by
      rw [Finset.disjoint_left]
      intro S hS1 hS2
      obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp hS2
      exact hx (Finset.mem_powerset.mp hS1 (Finset.mem_insert_self x T))
    have hsum_ins : (insert x A).sum id = x + A.sum id := Finset.sum_insert hx
    have hsq_ins : ∑ a ∈ insert x A, (a : ℤ) ^ 2 = (x : ℤ) ^ 2 + ∑ a ∈ A, (a : ℤ) ^ 2 :=
      Finset.sum_insert hx
    rw [Finset.powerset_insert, Finset.sum_union hdisj,
      Finset.sum_image (fun S₁ hS₁ S₂ hS₂ heq => by
        have hx₁ : x ∉ S₁ := fun h => hx (Finset.mem_powerset.mp (Finset.mem_coe.mp hS₁) h)
        have hx₂ : x ∉ S₂ := fun h => hx (Finset.mem_powerset.mp (Finset.mem_coe.mp hS₂) h)
        have := congrArg (fun S => S.erase x) heq
        simpa [Finset.erase_insert hx₁, Finset.erase_insert hx₂] using this),
      hsq_ins, Finset.card_insert_of_notMem hx, pow_succ']
    have hleft :
        ∑ S ∈ A.powerset, (2 * ((S.sum id : ℕ) : ℤ) - (((insert x A).sum id : ℕ) : ℤ)) ^ 2 =
          ∑ S ∈ A.powerset, (2 * ((S.sum id : ℕ) : ℤ) - ((A.sum id : ℕ) : ℤ) - (x : ℤ)) ^ 2 := by
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [hsum_ins]; push_cast; ring
    have hright :
        ∑ S ∈ A.powerset,
            (2 * (((insert x S).sum id : ℕ) : ℤ) - (((insert x A).sum id : ℕ) : ℤ)) ^ 2 =
          ∑ S ∈ A.powerset, (2 * ((S.sum id : ℕ) : ℤ) - ((A.sum id : ℕ) : ℤ) + (x : ℤ)) ^ 2 := by
      refine Finset.sum_congr rfl fun S hS => ?_
      have hxS : x ∉ S := fun h => hx (Finset.mem_powerset.mp hS h)
      have hs : (insert x S).sum id = x + S.sum id := Finset.sum_insert hxS
      rw [hsum_ins, hs, Nat.cast_add, Nat.cast_add]; ring
    rw [hleft, hright, ← Finset.sum_add_distrib]
    have hpair :
        ∑ S ∈ A.powerset,
            ((2 * ((S.sum id : ℕ) : ℤ) - ((A.sum id : ℕ) : ℤ) - (x : ℤ)) ^ 2 +
              (2 * ((S.sum id : ℕ) : ℤ) - ((A.sum id : ℕ) : ℤ) + (x : ℤ)) ^ 2) =
          ∑ S ∈ A.powerset,
            (2 * (2 * ((S.sum id : ℕ) : ℤ) - ((A.sum id : ℕ) : ℤ)) ^ 2 + 2 * (x : ℤ) ^ 2) :=
      Finset.sum_congr rfl fun _ _ => by ring
    rw [hpair, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_powerset, nsmul_eq_mul, ih]
    push_cast; ring

theorem erdos_1.variants.lb : ∃ (o : ℕ → ℝ) (_ : o =o[atTop] (1 : ℕ → ℝ)),
    ∀ (N : ℕ) (A : Finset ℕ) (h : IsSumDistinctSet A N),
      (1 / 4 - o A.card) * 2 ^ A.card / (A.card : ℝ).sqrt ≤ N := by
  classical
  have ho : (fun _ : ℕ => (0 : ℝ)) =o[atTop] (1 : ℕ → ℝ) := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    exact Eventually.of_forall fun _ => by simp; exact hc.le
  refine ⟨fun _ => 0, ho, fun N A ⟨hAsub, hAinj⟩ => ?_⟩
  by_cases hn0 : A.card = 0
  · simp [hn0]
  by_cases hn1 : A.card = 1
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hn1
    have hN1 : 1 ≤ N := by
      have := Finset.mem_Icc.mp (hAsub (ha ▸ Finset.mem_singleton_self a))
      omega
    rw [hn1]
    simp only [sub_zero, pow_one, Nat.cast_one, Real.sqrt_one, div_one]
    linarith [show (1 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN1]
  let n : ℕ := A.card
  have hn2 : 2 ≤ n := by dsimp only [n]; omega
  let m : ℕ := 2 ^ (n - 2)
  have hm2 : 2 * m = 2 ^ (n - 1) := by
    dsimp only [m]; rw [← pow_succ', show n - 2 + 1 = n - 1 by omega]
  let Y : Finset ℕ → ℤ := fun S => 2 * ((S.sum id : ℕ) : ℤ) - ((A.sum id : ℕ) : ℤ)
  let T : Finset (Finset ℕ) := A.powerset.filter fun S => |Y S| < ((2 * m : ℕ) : ℤ)
  let U : Finset (Finset ℕ) := A.powerset.filter fun S => ¬ (|Y S| < ((2 * m : ℕ) : ℤ))
  have hTcard : T.card ≤ 2 * m := by
    rcases T.eq_empty_or_nonempty with hTe | hTne
    · simp [hTe]
    · let img := T.image fun S => S.sum id
      have himg_ne : img.Nonempty := hTne.image _
      let s₀ := img.min' himg_ne
      obtain ⟨S₀, hS₀T, hS₀eq⟩ := Finset.mem_image.mp (Finset.min'_mem img himg_ne)
      have hsub_ico : img ⊆ Finset.Ico s₀ (s₀ + 2 * m) := by
        intro s hs
        obtain ⟨S, hST, rfl⟩ := Finset.mem_image.mp hs
        refine Finset.mem_Ico.mpr ⟨Finset.min'_le img _ hs, ?_⟩
        have h1 := abs_lt.mp (Finset.mem_filter.mp hS₀T).2
        have h2 := abs_lt.mp (Finset.mem_filter.mp hST).2
        dsimp only [Y] at h1 h2
        have hltZ : ((S.sum id : ℕ) : ℤ) < ((S₀.sum id : ℕ) : ℤ) + ((2 * m : ℕ) : ℤ) := by
          linarith [h1.1, h2.2]
        have hltN : S.sum id < S₀.sum id + 2 * m :=
          (Nat.cast_lt (α := ℤ)).mp (by rw [Nat.cast_add]; exact hltZ)
        rwa [hS₀eq] at hltN
      have hinj_T : Set.InjOn (fun S : Finset ℕ => S.sum id) (T : Set (Finset ℕ)) := by
        intro S₁ hS₁ S₂ hS₂ heq
        have hp₁ := (Finset.mem_filter.mp (Finset.mem_coe.mp hS₁)).1
        have hp₂ := (Finset.mem_filter.mp (Finset.mem_coe.mp hS₂)).1
        exact congrArg Subtype.val (@hAinj ⟨S₁, hp₁⟩ ⟨S₂, hp₂⟩ heq)
      calc T.card = img.card := (Finset.card_image_of_injOn hinj_T).symm
        _ ≤ (Finset.Ico s₀ (s₀ + 2 * m)).card := Finset.card_le_card hsub_ico
        _ = 2 * m := by rw [Nat.card_Ico]; omega
  have hTU : T.card + U.card = 2 ^ n := by
    have hdisj : Disjoint T U := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
    have hunion : T ∪ U = A.powerset := by
      ext S; simp only [T, U, Finset.mem_union, Finset.mem_filter]; tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_powerset]
  have hUcard : 2 ^ (n - 1) ≤ U.card := by
    have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    omega
  have hsum_lo : ((2 ^ (n - 1) : ℤ) * (2 ^ (n - 1) : ℤ) ^ 2) ≤ ∑ S ∈ A.powerset, Y S ^ 2 := by
    have h2mZ : ((2 * m : ℕ) : ℤ) = (2 : ℤ) ^ (n - 1) := by exact_mod_cast hm2
    calc (2 : ℤ) ^ (n - 1) * ((2 : ℤ) ^ (n - 1)) ^ 2
        ≤ (U.card : ℤ) * ((2 : ℤ) ^ (n - 1)) ^ 2 :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hUcard) (sq_nonneg _)
      _ = ∑ _S ∈ U, ((2 : ℤ) ^ (n - 1)) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ S ∈ U, Y S ^ 2 := Finset.sum_le_sum fun S hS => by
          have hge : (2 : ℤ) ^ (n - 1) ≤ |Y S| := by
            have := not_lt.mp (Finset.mem_filter.mp hS).2
            linarith
          rw [← sq_abs (Y S)]
          nlinarith [pow_nonneg (show (0 : ℤ) ≤ 2 by norm_num) (n - 1)]
      _ ≤ ∑ S ∈ A.powerset, Y S ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
  have hsum_hi : ∑ S ∈ A.powerset, Y S ^ 2 ≤ (2 : ℤ) ^ n * ((n : ℤ) * (N : ℤ) ^ 2) := by
    have hv : ∑ S ∈ A.powerset, Y S ^ 2 = (2 : ℤ) ^ n * ∑ a ∈ A, (a : ℤ) ^ 2 := e1_variance A
    rw [hv]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ∑ a ∈ A, (a : ℤ) ^ 2
        ≤ ∑ _a ∈ A, (N : ℤ) ^ 2 := Finset.sum_le_sum fun a ha => by
          have haN : (a : ℤ) ≤ (N : ℤ) := Nat.cast_le.mpr (Finset.mem_Icc.mp (hAsub ha)).2
          nlinarith [show (0 : ℤ) ≤ (a : ℤ) from Nat.cast_nonneg a]
      _ = (n : ℤ) * (N : ℤ) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
  have hZ : ((2 : ℤ) ^ n) ^ 2 ≤ 8 * (n : ℤ) * (N : ℤ) ^ 2 := by
    have hcomb := hsum_lo.trans hsum_hi
    have h2n : (2 : ℤ) ^ n = 2 * (2 : ℤ) ^ (n - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    have hmul : (2 : ℤ) ^ n * ((2 : ℤ) ^ n) ^ 2 ≤
        (2 : ℤ) ^ n * (8 * (n : ℤ) * (N : ℤ) ^ 2) := by
      have hlhs : (2 : ℤ) ^ n * ((2 : ℤ) ^ n) ^ 2 =
          8 * ((2 : ℤ) ^ (n - 1) * ((2 : ℤ) ^ (n - 1)) ^ 2) := by rw [h2n]; ring
      linarith
    exact le_of_mul_le_mul_left hmul (by positivity)
  have hR : ((2 : ℝ) ^ n) ^ 2 ≤ 16 * (n : ℝ) * (N : ℝ) ^ 2 := by
    have hZ' : ((2 : ℝ) ^ n) ^ 2 ≤ 8 * (n : ℝ) * (N : ℝ) ^ 2 := by exact_mod_cast hZ
    have hnn : 0 ≤ (n : ℝ) * (N : ℝ) ^ 2 := by positivity
    linarith
  have hsq_pos : 0 < (n : ℝ).sqrt := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < n by omega))
  rw [sub_zero, div_le_iff₀ hsq_pos]
  have hsq_eq : (n : ℝ).sqrt ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
  have hprod_nn : 0 ≤ (N : ℝ) * (n : ℝ).sqrt := by positivity
  have hlhs_nn : 0 ≤ (1 / 4 : ℝ) * (2 : ℝ) ^ n := by positivity
  nlinarith [show ((N : ℝ) * (n : ℝ).sqrt) ^ 2 = (n : ℝ) * (N : ℝ) ^ 2 by
    calc ((N : ℝ) * (n : ℝ).sqrt) ^ 2 = (n : ℝ).sqrt ^ 2 * (N : ℝ) ^ 2 := by ring
      _ = (n : ℝ) * (N : ℝ) ^ 2 := by rw [hsq_eq]]

end OpenProofs.Erdos1
