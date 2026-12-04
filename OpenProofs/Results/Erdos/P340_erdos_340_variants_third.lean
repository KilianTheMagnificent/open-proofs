import FormalConjectures.ErdosProblems.«340»

/-!
# `Erdos340.erdos_340.variants.third`

Upstream: `Erdos340.erdos_340.variants.third` (category textbook), `FormalConjectures/ErdosProblems/340.lean` line 104.
Proof idea: By induction on `k`, the first `k + 1` greedy Sidon terms form a Sidon finset `A_k` of size `k + 1` with maximum `a_k = greedySidon k`, strictly increasing in `k`, such that every `m ∈ [1, a_k) \ A_k` fails to keep `A_k ∪ {m}` Sidon. By `Set.IsSidon.insert`, every such `m` has either `m = (a + b) / 2` or `m = b + c - a` for elements `a, b, c ∈ A_k`, whence `a_k - 1 ≤ (k + 1) + (k + 1)^2 + (k + 1)^3` and thus `a_k ≤ 4 * (k + 1)^3`. For `n ≥ 1`, letting `C = (Set.range greedySidon ∩ Set.Icc 1 n).ncard ≥ 1`, strict monotonicity forces `n < greedySidon C ≤ 4 * (C + 1)^3 ≤ 64 * C^3`, so `n^(1/3) ≤ 4 * C`, establishing `(n : ℝ)^(1/3) =O[atTop] C`.
-/

open Filter Finset
open scoped Real Pointwise
open Erdos340

namespace OpenProofs.Erdos340

private lemma erdos340_go_val_congr {A : Finset ℕ} {hA : IsSidon (A : Set ℕ)} {m₁ m₂ : ℕ}
    (h : m₁ = m₂) :
    (greedySidon.go A hA m₁).1 = (greedySidon.go A hA m₂).1 := by
  subst h; rfl

private lemma erdos340_dite_pos {α : Type*} {p : Prop} {inst : Decidable p}
    (hp : p) {t : p → α} {e : ¬ p → α} :
    @dite α p inst t e = t hp := by
  cases inst with
  | isFalse hnp => exact absurd hp hnp
  | isTrue hp' => rfl

private lemma erdos340_go_min {A : Finset ℕ} (hA : IsSidon (A : Set ℕ)) (hne : A.Nonempty)
    {s m : ℕ} (hms : s ≤ m) (hm_lt : m < (greedySidon.go A hA s).1) (hmA : m ∉ A) :
    ¬ IsSidon ((A : Set ℕ) ∪ {m}) := by
  unfold greedySidon.go at hm_lt
  rw [dif_pos hne] at hm_lt
  have hspec :=
    Nat.find_min (by simpa [and_assoc] using Finset.IsSidon.exists_insert_ge hne hA s) hm_lt
  intro hsid
  apply hspec
  refine ⟨hms, hmA, ?_⟩
  simpa only [Finset.coe_union, Finset.coe_singleton] using hsid

private lemma erdos340_aux_props : ∀ k : ℕ,
    (greedySidon.aux k).1.1.Nonempty ∧
    (greedySidon.aux k).1.1.card = k + 1 ∧
    greedySidon k ∈ (greedySidon.aux k).1.1 ∧
    (∀ x ∈ (greedySidon.aux k).1.1, 1 ≤ x ∧ x ≤ greedySidon k) ∧
    (∀ m, 1 ≤ m → m < greedySidon k → m ∉ (greedySidon.aux k).1.1 →
      ¬ IsSidon (((greedySidon.aux k).1.1 : Set ℕ) ∪ {m})) := by
  intro k
  induction k with
  | zero =>
    refine ⟨⟨1, by simp [greedySidon.aux]⟩, by simp [greedySidon.aux],
      by simp [greedySidon, greedySidon.aux], ?_, ?_⟩
    · intro x hx
      simp [greedySidon, greedySidon.aux] at hx ⊢
      omega
    · intro m hm1 hmlt
      simp [greedySidon, greedySidon.aux] at hmlt
      omega
  | succ k ih =>
    obtain ⟨hne, hcard, hmem, hbnd, hmin⟩ := ih
    set A : Finset ℕ := (greedySidon.aux k).1.1
    have hA : IsSidon (A : Set ℕ) := (greedySidon.aux k).1.2
    have hmax : A.max' hne = greedySidon k :=
      le_antisymm (Finset.max'_le A hne _ fun x hx => (hbnd x hx).2)
        (Finset.le_max' A _ hmem)
    set s' := greedySidon.go A hA (A.max' hne + 1)
    have hstep1 : (greedySidon.aux (k + 1)).1.1 = A ∪ {s'.1} := by
      simp only [greedySidon.aux, A, s']
      have hne' : (greedySidon.aux k).1.1.Nonempty := hne
      exact congrArg (fun x => (greedySidon.aux k).1.1 ∪ {x})
        (erdos340_go_val_congr (erdos340_dite_pos hne'))
    have hstep2 : greedySidon (k + 1) = s'.1 := by
      simp only [greedySidon, greedySidon.aux, A, s']
      have hne' : (greedySidon.aux k).1.1.Nonempty := hne
      exact erdos340_go_val_congr (erdos340_dite_pos hne')
    have hs'_ge : greedySidon k + 1 ≤ s'.1 := by
      have := s'.2.1
      omega
    have hs'_notMem : s'.1 ∉ A := s'.2.2.1
    rw [hstep1, hstep2]
    refine ⟨⟨s'.1, by simp⟩, ?_, by simp, ?_, ?_⟩
    · rw [Finset.union_singleton, Finset.card_insert_of_notMem hs'_notMem, hcard]
    · intro x hx
      rw [Finset.mem_union, Finset.mem_singleton] at hx
      rcases hx with hxA | rfl
      · have := hbnd x hxA
        omega
      · have := hbnd _ hmem
        omega
    · intro m hm1 hmlt hmnot
      have hm_not_A : m ∉ A := fun h => hmnot (Finset.mem_union_left _ h)
      have hsub : ((A : Set ℕ) ∪ {m}) ⊆ ((↑(A ∪ {s'.1}) : Set ℕ) ∪ {m}) := by
        intro x hx
        rcases hx with hxA | hxm
        · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_coe.mp hxA)))
        · exact Or.inr hxm
      intro hsid
      have hsidA : IsSidon ((A : Set ℕ) ∪ {m}) :=
        fun i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ =>
          hsid i₁ (hsub hi₁) j₁ (hsub hj₁) i₂ (hsub hi₂) j₂ (hsub hj₂)
      by_cases hmk : m < greedySidon k
      · exact hmin m hm1 hmk hm_not_A hsidA
      · have hne_k : m ≠ greedySidon k := fun heq => hm_not_A (heq ▸ hmem)
        have hge : A.max' hne + 1 ≤ m := by omega
        exact erdos340_go_min hA hne hge hmlt hm_not_A hsidA

private lemma erdos340_strictMono : StrictMono greedySidon := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  obtain ⟨hne, _, hmem, hbnd, _⟩ := erdos340_aux_props k
  set A : Finset ℕ := (greedySidon.aux k).1.1
  have hmax : A.max' hne = greedySidon k :=
    le_antisymm (Finset.max'_le A hne _ fun x hx => (hbnd x hx).2)
      (Finset.le_max' A _ hmem)
  have hstep2 : greedySidon (k + 1) = (greedySidon.go A (greedySidon.aux k).1.2 (A.max' hne + 1)).1 := by
    simp only [greedySidon, greedySidon.aux, A]
    have hne' : (greedySidon.aux k).1.1.Nonempty := hne
    exact erdos340_go_val_congr (erdos340_dite_pos hne')
  have hge := (greedySidon.go A (greedySidon.aux k).1.2 (A.max' hne + 1)).2.1
  omega

private lemma erdos340_greedySidon_le (k : ℕ) : greedySidon k ≤ 4 * (k + 1) ^ 3 := by
  obtain ⟨_, hcard, _, _, hmin⟩ := erdos340_aux_props k
  let A : Finset ℕ := (greedySidon.aux k).1.1
  have hA_sidon : IsSidon (A : Set ℕ) := (greedySidon.aux k).1.2
  let S2 : Finset ℕ := (A ×ˢ A).image fun p => (p.1 + p.2) / 2
  let S3 : Finset ℕ := ((A ×ˢ A) ×ˢ A).image fun p => p.1.1 + p.1.2 - p.2
  have hsub : Finset.Ico 1 (greedySidon k) ⊆ A ∪ S2 ∪ S3 := by
    intro m hm
    rw [Finset.mem_Ico] at hm
    by_cases hmA : m ∈ A
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hmA)
    · have hnot : ¬ IsSidon ((A : Set ℕ) ∪ {m}) := hmin m hm.1 hm.2 hmA
      have hex : ∃ a ∈ A, ∃ b ∈ A, m + m = a + b ∨ ∃ c ∈ A, m + a = b + c := by
        by_contra h
        apply hnot
        rw [Set.IsSidon.insert hA_sidon]
        right
        intro a ha b hb
        refine ⟨fun heq2 => h ⟨a, ha, b, hb, Or.inl heq2⟩,
          fun c hc hmc => h ⟨a, ha, b, hb, Or.inr ⟨c, hc, hmc⟩⟩⟩
      obtain ⟨a, ha, b, hb, hbad⟩ := hex
      rcases hbad with heq2 | ⟨c, hc, hmc⟩
      · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
        exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, by dsimp; omega⟩
      · refine Finset.mem_union_right _ ?_
        exact Finset.mem_image.mpr
          ⟨((b, c), a), Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hb, hc⟩, ha⟩,
           by dsimp; omega⟩
  have hle := Finset.card_le_card hsub
  rw [Nat.card_Ico] at hle
  have hS2 : S2.card ≤ (k + 1) ^ 2 := by
    calc S2.card ≤ (A ×ˢ A).card := Finset.card_image_le
      _ = A.card * A.card := Finset.card_product A A
      _ = (k + 1) ^ 2 := by rw [hcard]; ring
  have hS3 : S3.card ≤ (k + 1) ^ 3 := by
    calc S3.card ≤ ((A ×ˢ A) ×ˢ A).card := Finset.card_image_le
      _ = (A.card * A.card) * A.card := by rw [Finset.card_product, Finset.card_product]
      _ = (k + 1) ^ 3 := by rw [hcard]; ring
  have hunion : (A ∪ S2 ∪ S3).card ≤ A.card + S2.card + S3.card :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
  have h1 : k + 1 ≤ (k + 1) ^ 3 := by nlinarith
  have h2 : (k + 1) ^ 2 ≤ (k + 1) ^ 3 := by nlinarith
  rw [hcard] at hunion; omega

private lemma erdos340_le_ncard_cube {n : ℕ} (hn : 1 ≤ n) :
    n ≤ 64 * (Set.range greedySidon ∩ Set.Icc 1 n).ncard ^ 3 := by
  set S : Set ℕ := Set.range greedySidon ∩ Set.Icc 1 n
  set C : ℕ := S.ncard
  have hfin : S.Finite := (Set.finite_Icc 1 n).inter_of_right _
  have h1_mem : (1 : ℕ) ∈ S := ⟨⟨0, greedySidon_zero⟩, ⟨le_rfl, hn⟩⟩
  have hC_pos : 1 ≤ C := Set.ncard_pos hfin |>.mpr ⟨1, h1_mem⟩
  have hlt : n < greedySidon C := by
    by_contra hle
    push_neg at hle
    let T : Finset ℕ := (Finset.range (C + 1)).image greedySidon
    have hT_card : T.card = C + 1 := by
      rw [Finset.card_image_of_injective _ erdos340_strictMono.injective, Finset.card_range]
    have hT_sub : (T : Set ℕ) ⊆ S := by
      intro x hx
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨j, hj, rfl⟩
      rw [Finset.mem_range] at hj
      refine ⟨⟨j, rfl⟩, ?_, ?_⟩
      · have h0j : greedySidon 0 ≤ greedySidon j := erdos340_strictMono.monotone (Nat.zero_le j)
        rw [greedySidon_zero] at h0j
        exact h0j
      · exact (erdos340_strictMono.monotone (by omega : j ≤ C)).trans hle
    have hnc := Set.ncard_le_ncard hT_sub hfin
    rw [Set.ncard_coe_finset, hT_card] at hnc
    omega
  have hbound : greedySidon C ≤ 4 * (C + 1) ^ 3 := erdos340_greedySidon_le C
  have hC1 : C + 1 ≤ 2 * C := by omega
  have hcube : (C + 1) ^ 3 ≤ (2 * C) ^ 3 := Nat.pow_le_pow_left hC1 3
  have h64 : 4 * (2 * C) ^ 3 = 32 * C ^ 3 := by ring
  nlinarith

theorem erdos_340.variants.third (ε : ℝ) (hε : ε > 0) :
    (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / 3)) =O[atTop]
      fun n : ℕ ↦ ((Set.range greedySidon ∩ Set.Icc 1 n).ncard : ℝ) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨4, Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩⟩
  set C : ℕ := (Set.range greedySidon ∩ Set.Icc 1 n).ncard
  have hnat : n ≤ 64 * C ^ 3 := erdos340_le_ncard_cube hn
  have hreal : (n : ℝ) ≤ (4 * (C : ℝ)) ^ (3 : ℝ) := by
    have hcast : (n : ℝ) ≤ (64 : ℝ) * (C : ℝ) ^ 3 := by exact_mod_cast hnat
    have h3 : (4 * (C : ℝ)) ^ (3 : ℝ) = (64 : ℝ) * (C : ℝ) ^ 3 := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      ring
    rw [h3]; exact hcast
  have hpow : (n : ℝ) ^ ((1 : ℝ) / 3) ≤ 4 * (C : ℝ) := by
    calc (n : ℝ) ^ ((1 : ℝ) / 3)
        ≤ ((4 * (C : ℝ)) ^ (3 : ℝ)) ^ ((1 : ℝ) / 3) :=
          Real.rpow_le_rpow (Nat.cast_nonneg n) hreal (by norm_num)
      _ = (4 * (C : ℝ)) ^ ((3 : ℝ) * ((1 : ℝ) / 3)) :=
          (Real.rpow_mul (by positivity) 3 ((1 : ℝ) / 3)).symm
      _ = 4 * (C : ℝ) := by
          rw [show (3 : ℝ) * ((1 : ℝ) / 3) = 1 by norm_num, Real.rpow_one]
  have hnonneg1 : 0 ≤ (n : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hnonneg2 : 0 ≤ (C : ℝ) := Nat.cast_nonneg C
  rw [Real.norm_of_nonneg hnonneg1, Real.norm_of_nonneg hnonneg2]
  exact hpow

end OpenProofs.Erdos340
