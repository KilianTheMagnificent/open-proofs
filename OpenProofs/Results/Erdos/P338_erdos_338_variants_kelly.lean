import FormalConjectures.ErdosProblems.«338»

/-!
# `Erdos338.erdos_338.variants.kelly`

Upstream: `Erdos338.erdos_338.variants.kelly` (category research solved), `FormalConjectures/ErdosProblems/338.lean` line 157.
Proof idea: Remove `0` from `A` and reduce by dyadic scaling `A_k = {x | 2^k * x ∈ A}` to the case
where `A` has infinitely many odd elements (every number whose 2-adic valuation is `< k` is already
a sum of at most 2 distinct elements by parity, and the odd subsets cannot be finite at every dyadic
level because a finite odd part bounds the gaps of `A`). In the infinite-odd case, every large odd
number is a sum of at most 2 distinct elements, and we finish immediately if either some odd `u ∈ A`
has `2u` expressible as a sum of at most 3 distinct elements, or some `d ≠ d'` in `D` (even elements
of `A` that split as a sum of two distinct positive elements of `A`) have `(d + d')/2` expressible as
a sum of at most 2 distinct elements, or some `e ∈ A` with `e ≡ 2 (mod 4)` has `2e` expressible as a
sum of at most 3 distinct elements. Ruling out all three forces `2u - 2v ∈ A` for large odd `u > v`,
hence all odd elements of `A` share a single residue `r ∈ {1, 3} (mod 4)`, the set `E₂` of elements
`≡ 2 (mod 4)` is bounded above and consists entirely of elements `≡ 2r (mod 8)`, which in turn
forces odd elements in both residue classes `r, r + 4 (mod 8)` and produces arbitrarily large
elements of `E₂`, a contradiction.
-/

open Filter
open Erdos338

namespace OpenProofs.Erdos338

private def kelly_IsOrd2 (A : Set ℕ) (N₀ : ℕ) : Prop :=
  ∀ m ≥ N₀, m ∈ A ∨ ∃ a ∈ A, ∃ b ∈ A, a + b = m

private def kelly_CanRep (A : Set ℕ) (k m : ℕ) : Prop :=
  ∃ S : Finset ℕ, (∀ x ∈ S, x ∈ A) ∧ S.card ≤ k ∧ ∑ x ∈ S, x = m

private def kelly_InD (A : Set ℕ) (d : ℕ) : Prop :=
  d ∈ A ∧ Even d ∧ ∃ d₁ ∈ A, ∃ d₂ ∈ A, d₁ < d₂ ∧ d₁ + d₂ = d

private def kelly_div2k (A : Set ℕ) (k : ℕ) : Set ℕ :=
  {x : ℕ | 2 ^ k * x ∈ A}

private lemma kelly_canRep_mono {A : Set ℕ} {k₁ k₂ m : ℕ} (hk : k₁ ≤ k₂)
    (h : kelly_CanRep A k₁ m) : kelly_CanRep A k₂ m := by
  rcases h with ⟨S, hSA, hcard, hsum⟩
  exact ⟨S, hSA, hcard.trans hk, hsum⟩

private lemma kelly_canRep_subset {A B : Set ℕ} {k m : ℕ} (hAB : A ⊆ B)
    (h : kelly_CanRep A k m) : kelly_CanRep B k m := by
  rcases h with ⟨S, hSA, hcard, hsum⟩
  exact ⟨S, fun x hx => hAB (hSA x hx), hcard, hsum⟩

private lemma kelly_canRep_one {A : Set ℕ} {a : ℕ} (ha : a ∈ A) :
    kelly_CanRep A 1 a :=
  ⟨{a}, by simp [ha], by simp, by simp⟩

private lemma kelly_canRep_two {A : Set ℕ} {a b : ℕ} (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) :
    kelly_CanRep A 2 (a + b) :=
  ⟨{a, b}, by simp [ha, hb], by simp [Finset.card_pair hab], by simp [Finset.sum_pair hab]⟩

private lemma kelly_canRep_three {A : Set ℕ} {a b c : ℕ}
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    kelly_CanRep A 3 (a + b + c) := by
  refine ⟨{a, b, c}, ?_, ?_, ?_⟩
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  · have h1 : a ∉ ({b, c} : Finset ℕ) := by simp [hab, hac]
    rw [Finset.card_insert_of_notMem h1, Finset.card_pair hbc]
  · have h1 : a ∉ ({b, c} : Finset ℕ) := by simp [hab, hac]
    rw [Finset.sum_insert h1, Finset.sum_pair hbc]
    omega

private lemma kelly_canRep_four {A : Set ℕ} {a b c d : ℕ}
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (hab : a < b) (hbc : b < c) (hcd : c < d) :
    kelly_CanRep A 4 (a + b + c + d) := by
  refine ⟨{a, b, c, d}, ?_, ?_, ?_⟩
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  · have h1 : a ∉ ({b, c, d} : Finset ℕ) := by simp; omega
    have h2 : b ∉ ({c, d} : Finset ℕ) := by simp; omega
    have h3 : c ≠ d := by omega
    rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2, Finset.card_pair h3]
  · have h1 : a ∉ ({b, c, d} : Finset ℕ) := by simp; omega
    have h2 : b ∉ ({c, d} : Finset ℕ) := by simp; omega
    have h3 : c ≠ d := by omega
    rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_pair h3]
    omega

private lemma kelly_exists_gt {S : Set ℕ} (hS : S.Infinite) (B : ℕ) :
    ∃ x ∈ S, B < x := by
  by_contra h
  push Not at h
  exact hS ((Set.finite_le_nat B).subset h)

private lemma kelly_isOrd2_pos_of_hasOrder {A : Set ℕ} (hA : HasOrder A 2) :
    ∃ N₀, kelly_IsOrd2 {x ∈ A | 0 < x} N₀ := by
  rw [HasOrder, Filter.eventually_atTop] at hA
  rcases hA with ⟨N, hN⟩
  refine ⟨max N 1, fun m hm => ?_⟩
  have hmN : N ≤ m := le_trans (le_max_left N 1) hm
  have hm1 : 1 ≤ m := le_trans (le_max_right N 1) hm
  rcases hN m hmN with ⟨S, hSA, hcard, hsum⟩
  have hcard_cases : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
  rcases hcard_cases with h0 | h1 | h2
  · rw [Multiset.card_eq_zero] at h0
    subst h0
    simp at hsum
    omega
  · rw [Multiset.card_eq_one] at h1
    rcases h1 with ⟨a, rfl⟩
    simp only [Multiset.sum_singleton] at hsum
    subst hsum
    exact Or.inl ⟨hSA a (by simp), by omega⟩
  · rw [Multiset.card_eq_two] at h2
    rcases h2 with ⟨a, b, rfl⟩
    simp only [Multiset.sum_pair] at hsum
    have ha : a ∈ A := hSA a (by simp)
    have hb : b ∈ A := hSA b (by simp)
    by_cases ha0 : a = 0
    · subst ha0
      simp at hsum
      subst hsum
      exact Or.inl ⟨hb, by omega⟩
    · by_cases hb0 : b = 0
      · subst hb0
        simp at hsum
        subst hsum
        exact Or.inl ⟨ha, by omega⟩
      · exact Or.inr ⟨a, ⟨ha, by omega⟩, b, ⟨hb, by omega⟩, hsum⟩

private lemma kelly_odd_rep2 {A : Set ℕ} {N₀ : ℕ} (hA : kelly_IsOrd2 A N₀)
    {m : ℕ} (hm : N₀ ≤ m) (hodd : Odd m) : kelly_CanRep A 2 m := by
  rcases hA m hm with hmem | ⟨a, ha, b, hb, hab⟩
  · exact kelly_canRep_mono (by omega) (kelly_canRep_one hmem)
  · have hne : a ≠ b := by
      rintro rfl
      rcases hodd with ⟨k, hk⟩
      omega
    rw [← hab]
    exact kelly_canRep_two ha hb hne

private lemma kelly_sub_odd_or_double {A : Set ℕ} {N₀ : ℕ} (hA : kelly_IsOrd2 A N₀)
    {m v : ℕ} (hv : v ∈ A) (hm_even : Even m) (hv_odd : Odd v)
    (hge : N₀ + v ≤ m) (hgt : 2 * v < m) :
    kelly_CanRep A 3 m ∨ m - 2 * v ∈ A := by
  have hmv_ge : N₀ ≤ m - v := by omega
  have hmv_odd : Odd (m - v) := by
    rcases hm_even with ⟨k, hk⟩
    rcases hv_odd with ⟨j, hj⟩
    refine ⟨k - j - 1, ?_⟩
    omega
  rcases kelly_odd_rep2 hA hmv_ge hmv_odd with ⟨S, hSA, hcard, hsum⟩
  by_cases hvS : v ∈ S
  · right
    have hS'card : (S.erase v).card ≤ 1 := by
      have := Finset.card_erase_of_mem hvS
      omega
    have hS'sum : ∑ x ∈ S.erase v, x = m - 2 * v := by
      have hadd := Finset.add_sum_erase S (fun x => x) hvS
      omega
    have hS'ne : (S.erase v).card ≠ 0 := by
      intro h0
      rw [Finset.card_eq_zero] at h0
      rw [h0, Finset.sum_empty] at hS'sum
      omega
    have hS'one : (S.erase v).card = 1 := by omega
    rw [Finset.card_eq_one] at hS'one
    rcases hS'one with ⟨y, hy⟩
    have hyS' : y ∈ S.erase v := by rw [hy]; simp
    have hyA : y ∈ A := hSA y (Finset.mem_of_mem_erase hyS')
    rw [hy, Finset.sum_singleton] at hS'sum
    rwa [← hS'sum]
  · left
    refine ⟨insert v S, ?_, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxS
      · exact hv
      · exact hSA x hxS
    · rw [Finset.card_insert_of_notMem hvS]
      omega
    · rw [Finset.sum_insert hvS, hsum]
      omega

private lemma kelly_good_odd_wins {A : Set ℕ} {N₀ : ℕ} (hA : kelly_IsOrd2 A N₀)
    {u : ℕ} (hu : u ∈ A) (hu_odd : Odd u) (hrep : kelly_CanRep A 3 (2 * u)) :
    HasRestrictedOrder A 4 := by
  rcases hrep with ⟨T, hTA, hTcard, hTsum⟩
  rw [HasRestrictedOrder, Filter.eventually_atTop]
  refine ⟨max (N₀ + u) (4 * u + 1), fun m hm => ?_⟩
  have hm1 : N₀ + u ≤ m := le_trans (le_max_left _ _) hm
  have hm2 : 4 * u + 1 ≤ m := le_trans (le_max_right _ _) hm
  rcases Nat.even_or_odd m with hm_even | hm_odd
  · rcases kelly_sub_odd_or_double hA hu hm_even hu_odd hm1 (by omega) with h3 | hmem
    · exact kelly_canRep_mono (by omega) h3
    · have hnotmem : m - 2 * u ∉ T := by
        intro hmemT
        have hle : m - 2 * u ≤ ∑ x ∈ T, x :=
          Finset.single_le_sum (fun x _ => Nat.zero_le x) hmemT
        omega
      refine ⟨insert (m - 2 * u) T, ?_, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxT
        · exact hmem
        · exact hTA x hxT
      · rw [Finset.card_insert_of_notMem hnotmem]
        omega
      · rw [Finset.sum_insert hnotmem, hTsum]
        omega
  · exact kelly_canRep_mono (by omega) (kelly_odd_rep2 hA (by omega) hm_odd)

private lemma kelly_D_step {A : Set ℕ} {N₀ : ℕ} (hA : kelly_IsOrd2 A N₀)
    (hpos : ∀ x ∈ A, 0 < x) {d : ℕ} (hd : kelly_InD A d)
    {m : ℕ} (hm_ge : N₀ + d ≤ m) (hm_gt : 3 * d < m) :
    kelly_CanRep A 4 m ∨ (m - d) / 2 ∈ A := by
  rcases hd with ⟨hdA, _, d₁, hd₁A, d₂, hd₂A, hd₁₂, hdsum⟩
  have hd₁pos : 0 < d₁ := hpos d₁ hd₁A
  have hd₂pos : 0 < d₂ := hpos d₂ hd₂A
  rcases hA (m - d) (by omega) with hmem | ⟨x, hxA, y, hyA, hxy⟩
  · left
    have hne : d ≠ m - d := by omega
    have hsum : d + (m - d) = m := by omega
    rw [← hsum]
    exact kelly_canRep_mono (by omega) (kelly_canRep_two hdA hmem hne)
  · by_cases hxy_eq : x = y
    · right
      have : x = (m - d) / 2 := by omega
      rwa [← this]
    · left
      by_cases hxd : x = d
      · rw [hxd] at hxy
        have hsum : d₁ + d₂ + d + y = m := by omega
        rw [← hsum]
        exact kelly_canRep_four hd₁A hd₂A hdA hyA hd₁₂ (by omega) (by omega)
      · by_cases hyd : y = d
        · rw [hyd] at hxy
          have hsum : d₁ + d₂ + d + x = m := by omega
          rw [← hsum]
          exact kelly_canRep_four hd₁A hd₂A hdA hxA hd₁₂ (by omega) (by omega)
        · have hsum : d + x + y = m := by omega
          rw [← hsum]
          exact kelly_canRep_mono (by omega)
            (kelly_canRep_three hdA hxA hyA (Ne.symm hxd) (Ne.symm hyd) hxy_eq)

private lemma kelly_two_D_wins {A : Set ℕ} {N₀ : ℕ} (hA : kelly_IsOrd2 A N₀)
    (hpos : ∀ x ∈ A, 0 < x) {d d' : ℕ} (hd : kelly_InD A d) (hd' : kelly_InD A d')
    (hne : d ≠ d') (hrep : kelly_CanRep A 2 ((d + d') / 2)) :
    HasRestrictedOrder A 4 := by
  rcases hrep with ⟨T, hTA, hTcard, hTsum⟩
  have hd_even : Even d := hd.2.1
  have hd'_even : Even d' := hd'.2.1
  rw [HasRestrictedOrder, Filter.eventually_atTop]
  refine ⟨max (max (N₀ + d) (N₀ + d')) (max (max (3 * d + 1) (3 * d' + 1)) (2 * d + 2 * d' + 1)),
    fun m hm => ?_⟩
  have hm_d1 : N₀ + d ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm
  have hm_d2 : N₀ + d' ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm
  have hm_d3 : 3 * d + 1 ≤ m :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)) hm
  have hm_d4 : 3 * d' + 1 ≤ m :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)) hm
  have hm_d5 : 2 * d + 2 * d' + 1 ≤ m :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm
  rcases Nat.even_or_odd m with hm_even | hm_odd
  · rcases kelly_D_step hA hpos hd hm_d1 (by omega) with h4 | ha
    · exact h4
    · rcases kelly_D_step hA hpos hd' hm_d2 (by omega) with h4 | hb
      · exact h4
      · set a := (m - d) / 2
        set b := (m - d') / 2
        have h2a : 2 * a = m - d := by
          rcases hm_even with ⟨k, hk⟩
          rcases hd_even with ⟨j, hj⟩
          omega
        have h2b : 2 * b = m - d' := by
          rcases hm_even with ⟨k, hk⟩
          rcases hd'_even with ⟨j, hj⟩
          omega
        have h2s : 2 * ((d + d') / 2) = d + d' := by
          rcases hd_even with ⟨j, hj⟩
          rcases hd'_even with ⟨j', hj'⟩
          omega
        have hab : a ≠ b := by omega
        have haT : a ∉ T := by
          intro hmem
          have hle : a ≤ ∑ x ∈ T, x := Finset.single_le_sum (fun x _ => Nat.zero_le x) hmem
          omega
        have hbT : b ∉ T := by
          intro hmem
          have hle : b ≤ ∑ x ∈ T, x := Finset.single_le_sum (fun x _ => Nat.zero_le x) hmem
          omega
        have habT : a ∉ insert b T := by
          simp [hab, haT]
        refine ⟨insert a (insert b T), ?_, ?_, ?_⟩
        · intro x hx
          simp only [Finset.mem_insert] at hx
          rcases hx with rfl | rfl | hxT
          · exact ha
          · exact hb
          · exact hTA x hxT
        · rw [Finset.card_insert_of_notMem habT, Finset.card_insert_of_notMem hbT]
          omega
        · rw [Finset.sum_insert habT, Finset.sum_insert hbT, hTsum]
          omega
  · exact kelly_canRep_mono (by omega) (kelly_odd_rep2 hA (by omega) hm_odd)

private lemma kelly_good_e2_wins {A : Set ℕ} {N₀ : ℕ} (hA : kelly_IsOrd2 A N₀)
    (hpos : ∀ x ∈ A, 0 < x) {d e : ℕ} (hd : kelly_InD A d) (hd4 : d % 4 = 0)
    (hdN : 2 * N₀ ≤ d) (heA : e ∈ A) (he4 : e % 4 = 2) (hrep : kelly_CanRep A 3 (2 * e)) :
    HasRestrictedOrder A 4 := by
  have hs_odd : Odd ((d + e) / 2) := by
    refine ⟨(d + e) / 4, ?_⟩
    omega
  rcases kelly_odd_rep2 hA (by omega) hs_odd with ⟨T, hTA, hTcard, hTsum⟩
  rcases hrep with ⟨U, hUA, hUcard, hUsum⟩
  rw [HasRestrictedOrder, Filter.eventually_atTop]
  refine ⟨max (max (N₀ + d) (N₀ + e)) (max (max (3 * d + 1) (4 * e + 1)) (2 * d + 2 * e + 1)),
    fun m hm => ?_⟩
  have hm_d1 : N₀ + d ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm
  have hm_e1 : N₀ + e ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm
  have hm_d3 : 3 * d + 1 ≤ m :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)) hm
  have hm_e4 : 4 * e + 1 ≤ m :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)) hm
  have hm_de : 2 * d + 2 * e + 1 ≤ m :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm
  rcases Nat.even_or_odd m with hm_even | hm_odd
  · rcases kelly_D_step hA hpos hd hm_d1 (by omega) with h4 | ha
    · exact h4
    · rcases hA (m - e) (by omega) with hmem | ⟨x, hxA, y, hyA, hxy⟩
      · have hne : e ≠ m - e := by omega
        have hsum : e + (m - e) = m := by omega
        rw [← hsum]
        exact kelly_canRep_mono (by omega) (kelly_canRep_two heA hmem hne)
      · by_cases hxy_eq : x = y
        · set a := (m - d) / 2
          set b := (m - e) / 2
          have hb : b ∈ A := by
            have : x = b := by omega
            rwa [← this]
          have h2a : 2 * a = m - d := by
            rcases hm_even with ⟨k, hk⟩
            omega
          have h2b : 2 * b = m - e := by
            rcases hm_even with ⟨k, hk⟩
            omega
          have h2s : 2 * ((d + e) / 2) = d + e := by omega
          have hab : a ≠ b := by omega
          have haT : a ∉ T := by
            intro hmem
            have hle : a ≤ ∑ z ∈ T, z := Finset.single_le_sum (fun z _ => Nat.zero_le z) hmem
            omega
          have hbT : b ∉ T := by
            intro hmem
            have hle : b ≤ ∑ z ∈ T, z := Finset.single_le_sum (fun z _ => Nat.zero_le z) hmem
            omega
          have habT : a ∉ insert b T := by simp [hab, haT]
          refine ⟨insert a (insert b T), ?_, ?_, ?_⟩
          · intro z hz
            simp only [Finset.mem_insert] at hz
            rcases hz with rfl | rfl | hzT
            · exact ha
            · exact hb
            · exact hTA z hzT
          · rw [Finset.card_insert_of_notMem habT, Finset.card_insert_of_notMem hbT]
            omega
          · rw [Finset.sum_insert habT, Finset.sum_insert hbT, hTsum]
            omega
        · by_cases hxe : x = e
          · rw [hxe] at hxy
            have hy_eq : y = m - 2 * e := by omega
            have hyU : y ∉ U := by
              intro hmem
              have hle : y ≤ ∑ z ∈ U, z := Finset.single_le_sum (fun z _ => Nat.zero_le z) hmem
              omega
            refine ⟨insert y U, ?_, ?_, ?_⟩
            · intro z hz
              rcases Finset.mem_insert.mp hz with rfl | hzU
              · exact hyA
              · exact hUA z hzU
            · rw [Finset.card_insert_of_notMem hyU]
              omega
            · rw [Finset.sum_insert hyU, hUsum]
              omega
          · by_cases hye : y = e
            · rw [hye] at hxy
              have hx_eq : x = m - 2 * e := by omega
              have hxU : x ∉ U := by
                intro hmem
                have hle : x ≤ ∑ z ∈ U, z := Finset.single_le_sum (fun z _ => Nat.zero_le z) hmem
                omega
              refine ⟨insert x U, ?_, ?_, ?_⟩
              · intro z hz
                rcases Finset.mem_insert.mp hz with rfl | hzU
                · exact hxA
                · exact hUA z hzU
              · rw [Finset.card_insert_of_notMem hxU]
                omega
              · rw [Finset.sum_insert hxU, hUsum]
                omega
            · have hsum : e + x + y = m := by omega
              rw [← hsum]
              exact kelly_canRep_mono (by omega)
                (kelly_canRep_three heA hxA hyA (Ne.symm hxe) (Ne.symm hye) hxy_eq)
  · exact kelly_canRep_mono (by omega) (kelly_odd_rep2 hA (by omega) hm_odd)

private lemma kelly_infinite_odd_case {A : Set ℕ} {N₀ : ℕ} (hA : kelly_IsOrd2 A N₀)
    (hpos : ∀ x ∈ A, 0 < x) (hInf : {a ∈ A | Odd a}.Infinite) :
    HasRestrictedOrder A 4 := by
  by_cases hGoodOdd : ∃ u ∈ A, Odd u ∧ kelly_CanRep A 3 (2 * u)
  · rcases hGoodOdd with ⟨u, huA, huOdd, hrep⟩
    exact kelly_good_odd_wins hA huA huOdd hrep
  push Not at hGoodOdd
  have hDiff : ∀ {v u : ℕ}, v ∈ A → Odd v → u ∈ A → Odd u → v < u → N₀ + v ≤ 2 * u →
      2 * u - 2 * v ∈ A := by
    intro v u hvA hvOdd huA huOdd hlt hge
    have h2u_even : Even (2 * u) := ⟨u, by omega⟩
    rcases kelly_sub_odd_or_double hA hvA h2u_even hvOdd hge (by omega) with h3 | hmem
    · exact absurd h3 (hGoodOdd u huA huOdd)
    · exact hmem
  have hInD : ∀ {v₁ v₂ v₃ : ℕ}, v₁ ∈ A → Odd v₁ → v₂ ∈ A → Odd v₂ → v₃ ∈ A → Odd v₃ →
      v₁ < v₂ → N₀ + v₁ ≤ 2 * v₂ → N₀ + v₂ ≤ 2 * v₃ → 2 * v₂ < v₃ + v₁ →
      kelly_InD A (2 * v₃ - 2 * v₁) ∧ (2 * v₃ - 2 * v₁) % 4 = 0 := by
    intro v₁ v₂ v₃ hv₁ hv₁O hv₂ hv₂O hv₃ hv₃O h12 hge2 hge3 hgap
    have hd₁ : 2 * v₂ - 2 * v₁ ∈ A := hDiff hv₁ hv₁O hv₂ hv₂O h12 hge2
    have hd₂ : 2 * v₃ - 2 * v₂ ∈ A := hDiff hv₂ hv₂O hv₃ hv₃O (by omega) hge3
    have hd : 2 * v₃ - 2 * v₁ ∈ A := hDiff hv₁ hv₁O hv₃ hv₃O (by omega) (by omega)
    have hmod4 : (2 * v₃ - 2 * v₁) % 4 = 0 := by
      rcases hv₁O with ⟨a₁, ha₁⟩
      rcases hv₃O with ⟨a₃, ha₃⟩
      omega
    refine ⟨⟨hd, ⟨v₃ - v₁, by omega⟩, 2 * v₂ - 2 * v₁, hd₁, 2 * v₃ - 2 * v₂, hd₂,
      by omega, by omega⟩, hmod4⟩
  have hLargeD0 : ∀ B : ℕ, ∃ d ≥ B, kelly_InD A d ∧ d % 4 = 0 := by
    intro B
    rcases kelly_exists_gt hInf 0 with ⟨v₁, ⟨hv₁A, hv₁O⟩, _⟩
    rcases kelly_exists_gt hInf (max v₁ (N₀ + v₁)) with ⟨v₂, ⟨hv₂A, hv₂O⟩, hv₂gt⟩
    rcases kelly_exists_gt hInf (max (2 * v₂) (max (N₀ + v₂) (v₁ + B))) with
      ⟨v₃, ⟨hv₃A, hv₃O⟩, hv₃gt⟩
    have hD := hInD hv₁A hv₁O hv₂A hv₂O hv₃A hv₃O (by omega) (by omega) (by omega) (by omega)
    exact ⟨2 * v₃ - 2 * v₁, by omega, hD.1, hD.2⟩
  by_cases hPairD : ∃ d d', kelly_InD A d ∧ kelly_InD A d' ∧ d ≠ d' ∧
      kelly_CanRep A 2 ((d + d') / 2)
  · rcases hPairD with ⟨d, d', hd, hd', hne, hrep⟩
    exact kelly_two_D_wins hA hpos hd hd' hne hrep
  push Not at hPairD
  have hNoD2 : ∀ d', kelly_InD A d' → d' % 4 ≠ 2 := by
    intro d' hd' hmod
    rcases hLargeD0 (2 * N₀) with ⟨d, hdB, hd, hd4⟩
    have hne : d ≠ d' := by omega
    have hs_odd : Odd ((d + d') / 2) := ⟨(d + d') / 4, by omega⟩
    exact hPairD d d' hd hd' hne (kelly_odd_rep2 hA (by omega) hs_odd)
  have hPairAvg : ∀ {d d' : ℕ}, kelly_InD A d → kelly_InD A d' → d ≠ d' →
      N₀ ≤ (d + d') / 2 → (d + d') % 4 = 0 ∧ (d + d') / 4 ∈ A := by
    intro d d' hd hd' hne hsge
    have h2s : 2 * ((d + d') / 2) = d + d' := by
      rcases hd.2.1 with ⟨j, hj⟩
      rcases hd'.2.1 with ⟨j', hj'⟩
      omega
    rcases hA ((d + d') / 2) hsge with hmem | ⟨a, haA, b, hbA, hab⟩
    · exact absurd (kelly_canRep_mono (by omega) (kelly_canRep_one hmem)) (hPairD d d' hd hd' hne)
    · by_cases hab_eq : a = b
      · subst hab_eq
        have ha_eq : a = (d + d') / 4 := by omega
        exact ⟨by omega, ha_eq ▸ haA⟩
      · exact absurd (by rw [← hab]; exact kelly_canRep_two haA hbA hab_eq)
          (hPairD d d' hd hd' hne)
  have hShift : ∀ {v₁ v₁' : ℕ}, v₁ ∈ A → Odd v₁ → v₁' ∈ A → Odd v₁' → v₁ < v₁' →
      ∃ V₀, ∀ v ∈ A, Odd v → V₀ ≤ v → v - (v₁ + v₁') / 2 ∈ A := by
    intro v₁ v₁' hv₁ hv₁O hv₁' hv₁'O hlt
    rcases kelly_exists_gt hInf (max v₁' (N₀ + v₁')) with ⟨v₂, ⟨hv₂A, hv₂O⟩, hv₂gt⟩
    refine ⟨max (2 * v₂ + 1) (max (N₀ + v₂) (N₀ + v₁ + v₁')), fun v hvA hvO hvge => ?_⟩
    have hD1 := (hInD hv₁ hv₁O hv₂A hv₂O hvA hvO (by omega) (by omega) (by omega) (by omega)).1
    have hD2 := (hInD hv₁' hv₁'O hv₂A hv₂O hvA hvO (by omega) (by omega) (by omega) (by omega)).1
    have havg := hPairAvg hD1 hD2 (by omega) (by omega)
    have heq : (2 * v - 2 * v₁ + (2 * v - 2 * v₁')) / 4 = v - (v₁ + v₁') / 2 := by
      rcases hv₁O with ⟨a₁, ha₁⟩
      rcases hv₁'O with ⟨a₂, ha₂⟩
      omega
    exact heq ▸ havg.2
  have hSameMod4 : ∀ {v₁ v₁' : ℕ}, v₁ ∈ A → Odd v₁ → v₁' ∈ A → Odd v₁' → v₁ % 4 = v₁' % 4 := by
    intro v₁ v₁' hv₁ hv₁O hv₁' hv₁'O
    by_contra hneq
    have haux : ∀ {a b : ℕ}, a ∈ A → Odd a → b ∈ A → Odd b → a < b → a % 4 ≠ b % 4 → False := by
      intro a b ha haO hb hbO hab hne4
      set k := (a + b) / 2
      have hk_even : Even k := by
        rcases haO with ⟨x, hx⟩
        rcases hbO with ⟨y, hy⟩
        refine ⟨(a + b) / 4, ?_⟩
        omega
      have hk_pos : 0 < k := by
        have := hpos a ha
        have := hpos b hb
        omega
      rcases hShift ha haO hb hbO hab with ⟨V₀, hV₀⟩
      rcases kelly_exists_gt hInf (V₀ + 2 * k) with ⟨v, ⟨hvA, hvO⟩, hvgt⟩
      have huA : v - k ∈ A := hV₀ v hvA hvO (by omega)
      have huO : Odd (v - k) := by
        rcases hvO with ⟨x, hx⟩
        rcases hk_even with ⟨y, hy⟩
        refine ⟨x - y, ?_⟩
        omega
      have hwA : v - k - k ∈ A := hV₀ (v - k) huA huO (by omega)
      have hsum : (v - k - k) + v = 2 * (v - k) := by omega
      have hrep2 : kelly_CanRep A 2 (2 * (v - k)) := by
        rw [← hsum]
        exact kelly_canRep_two hwA hvA (by omega)
      exact hGoodOdd (v - k) huA huO (kelly_canRep_mono (by omega) hrep2)
    rcases lt_trichotomy v₁ v₁' with hlt | rfl | hgt
    · exact haux hv₁ hv₁O hv₁' hv₁'O hlt hneq
    · exact hneq rfl
    · exact haux hv₁' hv₁'O hv₁ hv₁O hgt (Ne.symm hneq)
  by_cases hGoodE2 : ∃ e ∈ A, e % 4 = 2 ∧ kelly_CanRep A 3 (2 * e)
  · rcases hGoodE2 with ⟨e, heA, he4, hrep⟩
    rcases hLargeD0 (2 * N₀) with ⟨d, hdB, hd, hd4⟩
    exact kelly_good_e2_wins hA hpos hd hd4 hdB heA he4 hrep
  push Not at hGoodE2
  rcases kelly_exists_gt hInf 0 with ⟨v₀, ⟨hv₀A, hv₀O⟩, _⟩
  set r := v₀ % 4
  have hr_cases : r = 1 ∨ r = 3 := by
    rcases hv₀O with ⟨k, hk⟩
    omega
  have hAllOddMod4 : ∀ v ∈ A, Odd v → v % 4 = r :=
    fun v hvA hvO => hSameMod4 hvA hvO hv₀A hv₀O
  have hModR' : ∀ m ≥ N₀, m % 4 = (r + 2) % 4 →
      ∃ v ∈ A, Odd v ∧ ∃ e ∈ A, e % 4 = 2 ∧ v + e = m := by
    intro m hm hmod
    have hmOdd : Odd m := ⟨m / 2, by omega⟩
    rcases hA m hm with hmem | ⟨a, haA, b, hbA, hab⟩
    · have := hAllOddMod4 m hmem hmOdd
      omega
    · rcases Nat.even_or_odd a with haE | haO
      · have hbO : Odd b := by
          rcases haE with ⟨x, hx⟩
          rcases hmOdd with ⟨y, hy⟩
          refine ⟨y - x, ?_⟩
          omega
        have hb4 := hAllOddMod4 b hbA hbO
        exact ⟨b, hbA, hbO, a, haA, by rcases haE with ⟨x, hx⟩; omega, by omega⟩
      · have ha4 := hAllOddMod4 a haA haO
        have hbE : Even b := by
          rcases haO with ⟨x, hx⟩
          rcases hmOdd with ⟨y, hy⟩
          refine ⟨y - x, ?_⟩
          omega
        exact ⟨a, haA, haO, b, hbA, by rcases hbE with ⟨x, hx⟩; omega, hab⟩
  -- Bound E₂ above
  rcases kelly_exists_gt hInf 0 with ⟨w₁, ⟨hw₁A, hw₁O⟩, _⟩
  rcases kelly_exists_gt hInf (max w₁ (N₀ + w₁)) with ⟨w₂, ⟨hw₂A, hw₂O⟩, hw₂gt⟩
  have hd₁A : 2 * w₂ - 2 * w₁ ∈ A := hDiff hw₁A hw₁O hw₂A hw₂O (by omega) (by omega)
  set B₂ := max w₂ (N₀ + w₂)
  have hE2Bound : ∀ e ∈ A, e % 4 = 2 → e ≤ B₂ := by
    intro e heA he4
    by_contra hgt
    push Not at hgt
    have he2_even : Even (2 * e) := ⟨e, by omega⟩
    have he'A : 2 * e - 2 * w₂ ∈ A := by
      rcases kelly_sub_odd_or_double hA hw₂A he2_even hw₂O (by omega) (by omega) with h3 | hmem
      · exact absurd h3 (hGoodE2 e heA he4)
      · exact hmem
    have he''A : 2 * e - 2 * w₁ ∈ A := by
      rcases kelly_sub_odd_or_double hA hw₁A he2_even hw₁O (by omega) (by omega) with h3 | hmem
      · exact absurd h3 (hGoodE2 e heA he4)
      · exact hmem
    have hne_parts : 2 * e - 2 * w₂ ≠ 2 * w₂ - 2 * w₁ := by
      rcases hw₁O with ⟨a₁, ha₁⟩
      rcases hw₂O with ⟨a₂, ha₂⟩
      omega
    have he''D : kelly_InD A (2 * e - 2 * w₁) := by
      refine ⟨he''A, ⟨e - w₁, by omega⟩, ?_⟩
      rcases lt_or_gt_of_ne hne_parts with hlt | hgt'
      · exact ⟨2 * e - 2 * w₂, he'A, 2 * w₂ - 2 * w₁, hd₁A, hlt, by omega⟩
      · exact ⟨2 * w₂ - 2 * w₁, hd₁A, 2 * e - 2 * w₂, he'A, hgt', by omega⟩
    have he''4 : (2 * e - 2 * w₁) % 4 = 2 := by
      rcases hw₁O with ⟨a₁, ha₁⟩
      omega
    exact hNoD2 (2 * e - 2 * w₁) he''D he''4
  -- Every e ∈ E₂ satisfies e % 8 = (2 * r) % 8
  have hE2Mod8 : ∀ e ∈ A, e % 4 = 2 → e % 8 = (2 * r) % 8 := by
    intro e heA he4
    rcases kelly_exists_gt hInf (max (N₀ + e) (B₂ + e)) with ⟨u, ⟨huA, huO⟩, hugt⟩
    have hu4 : u % 4 = r := hAllOddMod4 u huA huO
    rcases hA (2 * u - e) (by omega) with hmem | ⟨x, hxA, y, hyA, hxy⟩
    · have hsum : e + (2 * u - e) = 2 * u := by omega
      have hrep2 : kelly_CanRep A 2 (2 * u) := by
        rw [← hsum]
        exact kelly_canRep_two heA hmem (by omega)
      exact absurd (kelly_canRep_mono (by omega) hrep2) (hGoodOdd u huA huO)
    · by_cases hxy_eq : x = y
      · subst hxy_eq
        have hxgt : B₂ < x := by omega
        have hx4_ne : x % 4 ≠ 2 := fun h2 => absurd (hE2Bound x hxA h2) (by omega)
        omega
      · by_cases hxe : x = e
        · subst hxe
          have hy4 : y % 4 = 2 := by
            rcases huO with ⟨k, hk⟩
            omega
          exact absurd (hE2Bound y hyA hy4) (by omega)
        · by_cases hye : y = e
          · subst hye
            have hx4 : x % 4 = 2 := by
              rcases huO with ⟨k, hk⟩
              omega
            exact absurd (hE2Bound x hxA hx4) (by omega)
          · have hsum : e + x + y = 2 * u := by omega
            have hrep3 : kelly_CanRep A 3 (2 * u) := by
              rw [← hsum]
              exact kelly_canRep_three heA hxA hyA (Ne.symm hxe) (Ne.symm hye) hxy_eq
            exact absurd hrep3 (hGoodOdd u huA huO)
  -- Produce two odd elements in distinct mod 8 classes
  have hTwoMod8 : ∃ a ∈ A, Odd a ∧ ∃ b ∈ A, Odd b ∧ a < b ∧ ((a + b) / 2) % 4 = (r + 2) % 4 := by
    have hm1 := hModR' (8 * N₀ + (r + 2) % 4) (by omega) (by omega)
    have hm2 := hModR' (8 * N₀ + (r + 2) % 4 + 4) (by omega) (by omega)
    rcases hm1 with ⟨a, haA, haO, e₁, he₁A, he₁4, hae₁⟩
    rcases hm2 with ⟨b, hbA, hbO, e₂, he₂A, he₂4, hbe₂⟩
    have he₁8 := hE2Mod8 e₁ he₁A he₁4
    have he₂8 := hE2Mod8 e₂ he₂A he₂4
    have hab_ne : a ≠ b := by omega
    have hmid : ((a + b) / 2) % 4 = (r + 2) % 4 := by omega
    rcases lt_or_gt_of_ne hab_ne with hlt | hgt
    · exact ⟨a, haA, haO, b, hbA, hbO, hlt, hmid⟩
    · exact ⟨b, hbA, hbO, a, haA, haO, hgt, by rwa [Nat.add_comm]⟩
  rcases hTwoMod8 with ⟨a, haA, haO, b, hbA, hbO, hab, hmid⟩
  rcases hShift haA haO hbA hbO hab with ⟨V₀, hV₀⟩
  rcases kelly_exists_gt hInf (max V₀ (B₂ + (a + b) / 2)) with ⟨v, ⟨hvA, hvO⟩, hvgt⟩
  have hv4 := hAllOddMod4 v hvA hvO
  have hxA : v - (a + b) / 2 ∈ A := hV₀ v hvA hvO (by omega)
  have hx4 : (v - (a + b) / 2) % 4 = 2 := by omega
  have hxgt : B₂ < v - (a + b) / 2 := by omega
  exact absurd (hE2Bound _ hxA hx4) (by omega)

private lemma kelly_finite_odd_step {B : Set ℕ} {N M : ℕ} (hB : kelly_IsOrd2 B N)
    (hfin : ∀ x ∈ B, Odd x → x ≤ M) :
    kelly_IsOrd2 {x : ℕ | 2 * x ∈ B} (max N (M + 1)) := by
  intro q hq
  have h2qN : N ≤ 2 * q := by omega
  rcases hB (2 * q) h2qN with hmem | ⟨a, haB, b, hbB, hab⟩
  · exact Or.inl hmem
  · rcases Nat.even_or_odd a with ⟨a', ha'⟩ | haO
    · have hbE : Even b := ⟨q - a', by omega⟩
      rcases hbE with ⟨b', hb'⟩
      refine Or.inr ⟨a', ?_, b', ?_, by omega⟩
      · show 2 * a' ∈ B; rwa [show 2 * a' = a by omega]
      · show 2 * b' ∈ B; rwa [show 2 * b' = b by omega]
    · have hbO : Odd b := by
        rcases haO with ⟨k, hk⟩
        refine ⟨q - k - 1, ?_⟩
        omega
      have haM := hfin a haB haO
      have hbM := hfin b hbB hbO
      omega

private lemma kelly_div2k_step (A : Set ℕ) (k : ℕ) :
    {x : ℕ | 2 * x ∈ kelly_div2k A k} = kelly_div2k A (k + 1) := by
  ext x
  change 2 ^ k * (2 * x) ∈ A ↔ 2 ^ (k + 1) * x ∈ A
  rw [show 2 ^ k * (2 * x) = 2 ^ (k + 1) * x by ring]

private lemma kelly_nondiv_finite {A : Set ℕ} (k : ℕ)
    (hfin : ∀ j < k, {x ∈ kelly_div2k A j | Odd x}.Finite) :
    {a ∈ A | ¬ (2 ^ k ∣ a)}.Finite := by
  induction k with
  | zero =>
    have : {a ∈ A | ¬ (2 ^ 0 ∣ a)} = ∅ := by
      ext a
      simp
    rw [this]
    exact Set.finite_empty
  | succ k ih =>
    have hprev : {a ∈ A | ¬ (2 ^ k ∣ a)}.Finite := ih (fun j hj => hfin j (by omega))
    have hcur : {x ∈ kelly_div2k A k | Odd x}.Finite := hfin k (by omega)
    have hsub : {a ∈ A | ¬ (2 ^ (k + 1) ∣ a)} ⊆
        {a ∈ A | ¬ (2 ^ k ∣ a)} ∪ (fun q => 2 ^ k * q) '' {x ∈ kelly_div2k A k | Odd x} := by
      intro a ⟨haA, hndiv⟩
      by_cases hdiv : 2 ^ k ∣ a
      · right
        rcases hdiv with ⟨q, rfl⟩
        refine ⟨q, ⟨haA, ?_⟩, rfl⟩
        rcases Nat.even_or_odd q with ⟨t, ht⟩ | hodd
        · exfalso
          apply hndiv
          refine ⟨t, ?_⟩
          rw [ht]
          ring
        · exact hodd
      · exact Or.inl ⟨haA, hdiv⟩
    exact (hprev.union (hcur.image _)).subset hsub

private lemma kelly_exists_infinite_dyadic {A : Set ℕ} {N₀ : ℕ} (hA : kelly_IsOrd2 A N₀) :
    ∃ k : ℕ, {x ∈ kelly_div2k A k | Odd x}.Infinite := by
  by_contra h
  push Not at h
  have hfin0 : {x ∈ A | Odd x}.Finite := by
    have h0 := h 0
    simpa [kelly_div2k] using h0
  rcases hfin0.bddAbove with ⟨M₀, hM₀⟩
  set k := M₀ + 2
  have hpow : M₀ + 2 < 2 ^ k := Nat.lt_two_pow_self
  have hF : {a ∈ A | ¬ (2 ^ k ∣ a)}.Finite := kelly_nondiv_finite k (fun j _ => h j)
  rcases hF.bddAbove with ⟨B, hB⟩
  set q := max B (max N₀ M₀) + 1
  set m := 2 ^ k * q + (2 ^ k - 1)
  have hm_odd : Odd m := by
    have h2 : 2 ∣ 2 ^ k := dvd_pow_self 2 (by omega)
    rcases h2 with ⟨t, ht⟩
    refine ⟨2 ^ k * q / 2 + (t - 1), ?_⟩
    have : 2 ^ k * q = 2 * (t * q) := by rw [ht]; ring
    omega
  have hm_ge : N₀ ≤ m := by
    have : q ≤ 2 ^ k * q := Nat.le_mul_of_pos_left q (by positivity)
    omega
  have hm_gt : M₀ < m := by
    have : q ≤ 2 ^ k * q := Nat.le_mul_of_pos_left q (by positivity)
    omega
  rcases hA m hm_ge with hmem | ⟨a, haA, b, hbA, hab⟩
  · have : m ≤ M₀ := hM₀ ⟨hmem, hm_odd⟩
    omega
  · have hstep : ∀ {o e : ℕ}, o ∈ A → Odd o → e ∈ A → o + e = m → False := by
      intro o e hoA hoO heA hoe
      have hoM : o ≤ M₀ := hM₀ ⟨hoA, hoO⟩
      have he_lo : 2 ^ k * q < e := by omega
      have he_hi : e < 2 ^ k * (q + 1) := by
        have : 2 ^ k * (q + 1) = 2 ^ k * q + 2 ^ k := by ring
        omega
      have hndiv : ¬ (2 ^ k ∣ e) := by
        rintro ⟨t, rfl⟩
        have hlt1 : q < t := (Nat.mul_lt_mul_left (by positivity)).mp he_lo
        have hlt2 : t < q + 1 := (Nat.mul_lt_mul_left (by positivity)).mp he_hi
        omega
      have heB : e ≤ B := hB ⟨heA, hndiv⟩
      have hqle : q ≤ 2 ^ k * q := Nat.le_mul_of_pos_left q (by positivity)
      omega
    rcases Nat.even_or_odd a with haE | haO
    · have hbO : Odd b := by
        rcases haE with ⟨x, hx⟩
        rcases hm_odd with ⟨y, hy⟩
        refine ⟨y - x, ?_⟩
        omega
      exact hstep hbA hbO haA (by omega)
    · exact hstep haA haO hbA hab

private lemma kelly_factor_nondiv {k m : ℕ} (hm : 0 < m) (hndiv : ¬ (2 ^ k ∣ m)) :
    ∃ j < k, ∃ q, Odd q ∧ m = 2 ^ j * q := by
  induction k generalizing m with
  | zero =>
    exfalso
    exact hndiv (by simp)
  | succ k ih =>
    rcases Nat.even_or_odd m with ⟨t, ht⟩ | hodd
    · have ht_pos : 0 < t := by omega
      have ht_ndiv : ¬ (2 ^ k ∣ t) := by
        rintro ⟨u, rfl⟩
        apply hndiv
        refine ⟨u, ?_⟩
        rw [ht]
        ring
      rcases ih ht_pos ht_ndiv with ⟨j, hjk, q, hqO, hqeq⟩
      refine ⟨j + 1, by omega, q, hqO, ?_⟩
      rw [ht, hqeq]
      ring
    · exact ⟨0, by omega, m, hodd, by simp⟩

private lemma kelly_canRep_scale {A : Set ℕ} {j t q : ℕ}
    (h : kelly_CanRep (kelly_div2k A j) t q) :
    kelly_CanRep A t (2 ^ j * q) := by
  rcases h with ⟨S, hSA, hcard, hsum⟩
  have hinj : Function.Injective (fun x : ℕ => 2 ^ j * x) :=
    mul_right_injective₀ (by positivity)
  refine ⟨S.image (fun x => 2 ^ j * x), ?_, ?_, ?_⟩
  · intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hxS, rfl⟩
    exact hSA x hxS
  · exact Finset.card_image_le.trans hcard
  · rw [Finset.sum_image (fun x _ y _ hxy => hinj hxy), ← Finset.mul_sum, hsum]

theorem erdos_338.variants.kelly (A : Set ℕ) (hA : HasOrder A 2) : HasRestrictedOrder A 4 := by
  classical
  set B := {x ∈ A | 0 < x}
  have hBA : B ⊆ A := fun x hx => hx.1
  have hBpos : ∀ x ∈ B, 0 < x := fun x hx => hx.2
  rcases kelly_isOrd2_pos_of_hasOrder hA with ⟨N₀, hB⟩
  have hexk := kelly_exists_infinite_dyadic hB
  set k := Nat.find hexk
  have hk_inf : {x ∈ kelly_div2k B k | Odd x}.Infinite := Nat.find_spec hexk
  have hk_min : ∀ j < k, {x ∈ kelly_div2k B j | Odd x}.Finite := by
    intro j hj
    exact not_not.mp (Nat.find_min hexk hj)
  have hOrdAll : ∀ j ≤ k, ∃ N, kelly_IsOrd2 (kelly_div2k B j) N := by
    intro j hj
    induction j with
    | zero =>
      refine ⟨N₀, ?_⟩
      simpa [kelly_div2k] using hB
    | succ j ih =>
      rcases ih (by omega) with ⟨Nj, hNj⟩
      rcases (hk_min j (by omega)).bddAbove with ⟨Mj, hMj⟩
      have hstep := kelly_finite_odd_step hNj (fun x hx hxO => hMj ⟨hx, hxO⟩)
      rw [kelly_div2k_step] at hstep
      exact ⟨max Nj (Mj + 1), hstep⟩
  rcases hOrdAll k (le_refl k) with ⟨Nk, hNk⟩
  have hBdiv_pos : ∀ x ∈ kelly_div2k B k, 0 < x := by
    intro x hx
    have hpos_mul : 0 < 2 ^ k * x := hBpos (2 ^ k * x) hx
    exact Nat.pos_of_mul_pos_left hpos_mul
  have hResK : HasRestrictedOrder (kelly_div2k B k) 4 :=
    kelly_infinite_odd_case hNk hBdiv_pos hk_inf
  rw [HasRestrictedOrder, Filter.eventually_atTop] at hResK
  rcases hResK with ⟨N_top, hN_top⟩
  let N_fn : ℕ → ℕ := fun j =>
    if h : j < k then Classical.choose (hOrdAll j (by omega)) else 0
  have hN_fn : ∀ j (hj : j < k), kelly_IsOrd2 (kelly_div2k B j) (N_fn j) := by
    intro j hj
    simp only [N_fn, dif_pos hj]
    exact Classical.choose_spec (hOrdAll j (by omega))
  set M_low := (Finset.range k).sup (fun j => 2 ^ j * N_fn j)
  rw [HasRestrictedOrder, Filter.eventually_atTop]
  refine ⟨max (max (2 ^ k * N_top) 1) M_low, fun m hm => ?_⟩
  have hm_top : 2 ^ k * N_top ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm
  have hm_pos : 0 < m := by
    have : 1 ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm
    omega
  have hm_low : M_low ≤ m := le_trans (le_max_right _ _) hm
  apply kelly_canRep_subset hBA
  by_cases hdiv : 2 ^ k ∣ m
  · rcases hdiv with ⟨q, rfl⟩
    have hq : N_top ≤ q := Nat.le_of_mul_le_mul_left hm_top (by positivity)
    exact kelly_canRep_scale (hN_top q hq)
  · rcases kelly_factor_nondiv hm_pos hdiv with ⟨j, hjk, q, hqO, rfl⟩
    have hle_sup : 2 ^ j * N_fn j ≤ M_low :=
      Finset.le_sup (f := fun j => 2 ^ j * N_fn j) (Finset.mem_range.mpr hjk)
    have hq : N_fn j ≤ q := Nat.le_of_mul_le_mul_left (hle_sup.trans hm_low) (by positivity)
    exact kelly_canRep_mono (by omega)
      (kelly_canRep_scale (kelly_odd_rep2 (hN_fn j hjk) hq hqO))

end OpenProofs.Erdos338
