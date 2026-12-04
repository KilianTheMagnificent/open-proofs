import FormalConjectures.ErdosProblems.«156»

/-!
# `Erdos156.erdos_156.variants.greedy_lower_bound`

Upstream: `Erdos156.erdos_156.variants.greedy_lower_bound` (category research solved), `FormalConjectures/ErdosProblems/156.lean` line 65.
Proof idea: By induction on `k`, the greedy state `(A_k, s_k) = Finset.greedySidon.aux k` satisfies
`1 ∈ A_k`, `s_k = max A_k ≥ k + 1`, and for every `x ∈ {1, …, s_k} \ A_k`, adding `x` to
`{a ∈ A_k | a < x}` breaks the Sidon property (by `Nat.find_min` in `greedySidon.go`). At `k = N`,
for `A = Finset.greedySidonBelow N = A_N.filter (· ≤ N)`, every `x ∈ {1, …, N} \ A` satisfies
`¬ IsSidon (A ∪ {x})`. By `Set.IsSidon.insert`, either `x = (a + b) / 2` (at most `|A|^2` values)
or `x = b + c - a` (at most `|A|^3` values) for some `a, b, c ∈ A`. For `N ≥ 1`, `1 ∈ A` gives
`|A| ≥ 1`, so `N ≤ |A| + |A|^2 + |A|^3 ≤ 3 |A|^3 ≤ (3 |A|)^3`, hence `N ^ (1 / 3) ≤ 3 |A|`.
-/

open Finset Filter
open Erdos156

namespace OpenProofs.Erdos156

private lemma erdos156_go_min {A : Finset ℕ} (hA : IsSidon (A : Set ℕ)) (hne : A.Nonempty)
    {m x : ℕ} (hmx : m ≤ x) (hx_lt : x < (Finset.greedySidon.go A hA m).1) (hxA : x ∉ A) :
    ¬ IsSidon ((A : Set ℕ) ∪ {x}) := by
  intro hsid
  unfold Finset.greedySidon.go at hx_lt
  rw [dif_pos hne] at hx_lt
  dsimp only at hx_lt
  exact Nat.find_min _ hx_lt ⟨hmx, hxA, by rwa [Finset.coe_union, Finset.coe_singleton]⟩

private lemma erdos156_aux_inv (k : ℕ) :
    let res := Finset.greedySidon.aux k
    let A := res.1.1
    let s := res.2
    1 ∈ A ∧ s ∈ A ∧ (∀ a ∈ A, a ≤ s) ∧ k + 1 ≤ s ∧
      ∀ x : ℕ, 1 ≤ x → x ≤ s → x ∉ A →
        ¬ IsSidon (((A.filter (· < x) : Finset ℕ) : Set ℕ) ∪ {x}) := by
  induction k with
  | zero =>
    dsimp only [Finset.greedySidon.aux]
    refine ⟨Finset.mem_singleton_self 1, Finset.mem_singleton_self 1, ?_, le_rfl, ?_⟩
    · intro a ha
      rw [Finset.mem_singleton.mp ha]
    · intro x hx1 hxs hxnot
      have : x = 1 := by omega
      subst this
      exact False.elim (hxnot (Finset.mem_singleton_self 1))
  | succ k ih =>
    rcases hk : Finset.greedySidon.aux k with ⟨A, s⟩
    simp only [hk] at ih
    obtain ⟨h1, hsA, hmax, hsk, hmin⟩ := ih
    have hne : A.1.Nonempty := ⟨1, h1⟩
    have hmax_eq : A.1.max' hne = s :=
      le_antisymm (Finset.max'_le A.1 hne s hmax) (Finset.le_max' A.1 s hsA)
    let s' := Finset.greedySidon.go A.1 A.2 (A.1.max' hne + 1)
    have hstep : Finset.greedySidon.aux (k + 1) = (⟨A.1 ∪ {s'.1}, s'.2.2.2⟩, s'.1) := by
      dsimp only [Finset.greedySidon.aux]
      rw [hk]
      dsimp only [s']
      refine Prod.ext (Subtype.ext ?_) ?_
      · exact congrArg (fun m => A.1 ∪ {(Finset.greedySidon.go A.1 A.2 m).1}) (dif_pos hne)
      · exact congrArg (fun m => (Finset.greedySidon.go A.1 A.2 m).1) (dif_pos hne)
    rw [hstep]
    dsimp only
    have hs'_ge : s + 1 ≤ s'.1 := by
      have hge := s'.2.1
      omega
    refine ⟨Finset.mem_union_left _ h1,
      Finset.mem_union_right _ (Finset.mem_singleton_self _), ?_, by omega, ?_⟩
    · intro a ha
      rcases Finset.mem_union.mp ha with haA | has
      · have := hmax a haA
        omega
      · rw [Finset.mem_singleton.mp has]
    · intro x hx1 hxs' hxnot
      have hxA : x ∉ A.1 := fun h => hxnot (Finset.mem_union_left _ h)
      have hxne : x ≠ s'.1 := fun h =>
        hxnot (Finset.mem_union_right _ (Finset.mem_singleton.mpr h))
      have hx_lt : x < s'.1 := by omega
      rcases le_or_gt x s with hxs | hxs
      · intro hsid
        refine hmin x hx1 hxs hxA (Set.IsSidon.subset hsid ?_)
        intro y hy
        rcases hy with hy | hy
        · left
          obtain ⟨hyA, hylt⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hy)
          exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hyA, hylt⟩)
        · exact Or.inr hy
      · intro hsid
        have hmx : A.1.max' hne + 1 ≤ x := by omega
        refine erdos156_go_min A.2 hne hmx hx_lt hxA (Set.IsSidon.subset hsid ?_)
        intro y hy
        rcases hy with hy | hy
        · left
          have hyA : y ∈ A.1 := Finset.mem_coe.mp hy
          have hylt : y < x := lt_of_le_of_lt (hmax y hyA) hxs
          exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hyA, hylt⟩)
        · exact Or.inr hy

theorem erdos_156.variants.greedy_lower_bound :
    (fun N ↦ ((Finset.greedySidonBelow N).card : ℝ)) ≫ (fun N ↦ (N : ℝ) ^ (1 / 3 : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨3, Filter.eventually_atTop.mpr ⟨1, fun N hN => ?_⟩⟩
  set A : Finset ℕ := Finset.greedySidonBelow N
  have hA_sid : IsSidon (A : Set ℕ) := _root_.Erdos156.greedySidonSet_isSidon N
  obtain ⟨h1, _, _, hsN, hmin⟩ := erdos156_aux_inv N
  have h1A : 1 ∈ A := Finset.mem_filter.mpr ⟨h1, hN⟩
  have hA_pos : 1 ≤ A.card := Finset.card_pos.mpr ⟨1, h1A⟩
  let S₂ : Finset ℕ := (A ×ˢ A).image fun p => (p.1 + p.2) / 2
  let S₃ : Finset ℕ := ((A ×ˢ A) ×ˢ A).image fun p => p.1.1 + p.1.2 - p.2
  have hsub : Finset.Icc 1 N ⊆ A ∪ S₂ ∪ S₃ := by
    intro x hx
    obtain ⟨hx1, hxN⟩ := Finset.mem_Icc.mp hx
    by_cases hxA : x ∈ A
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hxA)
    · have hx_aux : x ∉ (Finset.greedySidon.aux N).1.1 := fun h =>
        hxA (Finset.mem_filter.mpr ⟨h, hxN⟩)
      have hnot_small := hmin x hx1 (by omega) hx_aux
      have hnot : ¬ IsSidon ((A : Set ℕ) ∪ {x}) := by
        intro hsid
        refine hnot_small (Set.IsSidon.subset hsid ?_)
        intro y hy
        rcases hy with hy | hy
        · left
          obtain ⟨hy_aux, hylt⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hy)
          exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hy_aux, by omega⟩)
        · exact Or.inr hy
      have hbad : ∃ a ∈ A, ∃ b ∈ A, x + x = a + b ∨ ∃ c ∈ A, x + a = b + c := by
        by_contra hall
        apply hnot
        refine (Set.IsSidon.insert hA_sid).mpr (Or.inr fun a ha b hb => ⟨?_, fun c hc => ?_⟩)
        · intro heq
          exact hall ⟨a, Finset.mem_coe.mp ha, b, Finset.mem_coe.mp hb, Or.inl heq⟩
        · intro heq
          exact hall ⟨a, Finset.mem_coe.mp ha, b, Finset.mem_coe.mp hb,
            Or.inr ⟨c, Finset.mem_coe.mp hc, heq⟩⟩
      obtain ⟨a, ha, b, hb, hcase⟩ := hbad
      rcases hcase with h2 | ⟨c, hc, h3⟩
      · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
        exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, by omega⟩
      · refine Finset.mem_union_right _ ?_
        exact Finset.mem_image.mpr
          ⟨((b, c), a), Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hb, hc⟩, ha⟩,
            by dsimp only; omega⟩
  have hcard_S₂ : S₂.card ≤ A.card * A.card := by
    calc S₂.card ≤ (A ×ˢ A).card := Finset.card_image_le
      _ = A.card * A.card := Finset.card_product A A
  have hcard_S₃ : S₃.card ≤ A.card * A.card * A.card := by
    calc S₃.card ≤ ((A ×ˢ A) ×ˢ A).card := Finset.card_image_le
      _ = (A ×ˢ A).card * A.card := Finset.card_product _ _
      _ = A.card * A.card * A.card := by rw [Finset.card_product]
  have hN_le : N ≤ A.card + A.card * A.card + A.card * A.card * A.card := by
    calc N = (Finset.Icc 1 N).card := by rw [Nat.card_Icc]; omega
      _ ≤ (A ∪ S₂ ∪ S₃).card := Finset.card_le_card hsub
      _ ≤ (A ∪ S₂).card + S₃.card := Finset.card_union_le _ _
      _ ≤ A.card + S₂.card + S₃.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ A.card + A.card * A.card + A.card * A.card * A.card := by omega
  have hcube_nat : N ≤ 3 * A.card ^ 3 := by
    have hle1 : A.card ≤ A.card * A.card := Nat.le_mul_self A.card
    have hle2 : A.card * A.card ≤ A.card * A.card * A.card :=
      Nat.le_mul_of_pos_right _ hA_pos
    have hpow : A.card ^ 3 = A.card * A.card * A.card := by ring
    omega
  have hcube_real : ((N : ℝ) ^ (1 / 3 : ℝ)) ^ 3 ≤ (3 * (A.card : ℝ)) ^ 3 := by
    have hlhs : ((N : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = (N : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N),
        show (1 / 3 : ℝ) * ((3 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
    have hcast : (N : ℝ) ≤ 3 * (A.card : ℝ) ^ 3 := by
      have h := (Nat.cast_le (α := ℝ)).mpr hcube_nat
      push_cast at h
      exact h
    have hnn : (0 : ℝ) ≤ (A.card : ℝ) ^ 3 := by positivity
    rw [hlhs]
    linarith [show (3 * (A.card : ℝ)) ^ 3 = 27 * (A.card : ℝ) ^ 3 by ring]
  have hle_real : (N : ℝ) ^ (1 / 3 : ℝ) ≤ 3 * (A.card : ℝ) := by
    by_contra hlt
    push Not at hlt
    have hgt : (3 * (A.card : ℝ)) ^ 3 < ((N : ℝ) ^ (1 / 3 : ℝ)) ^ 3 :=
      pow_lt_pow_left₀ hlt (by positivity) (by decide)
    linarith
  rw [Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ)),
    Real.norm_of_nonneg (Nat.cast_nonneg A.card)]
  exact hle_real

end OpenProofs.Erdos156
