import FormalConjectures.ErdosProblems.«124»

/-!
# `Erdos124.erdos124.melfi_construction`

Upstream: `Erdos124.erdos124.melfi_construction` (category research solved), `FormalConjectures/ErdosProblems/124.lean` line 107.
Proof idea: Take the set of squares `X = { (M + i)^2 | i ∈ ℕ }` with `M ≥ ⌈2 / ε⌉ + 2`, so
`∑_{i=0}^∞ ((M + i)^2 - 1)⁻¹ ≤ (M - 1)⁻¹ ≤ ε / 2` by telescoping, and for every `k ≥ 1` and
`m ≥ 4 * k` we have `(m + 1)^(2k) ≤ 2 * m^(2k)`. For each `k ≥ 1`, construct a finite set `Z_k`
of non-squares with `∑_{w ∈ Z_k} (w - 1)⁻¹ ≤ ε / 2^(k + 1)` whose distinct `k`-th powers cover
a consecutive interval `[L_k, L_k + (M + 4k)^(2k)]`: using the multilinear `k`-th forward
difference `∑_{S ⊆ {0,..,k-1}} (-1)^(k - |S|) (x + ∑_{i ∈ S} 2^i)^k = D := k! * ∏ 2^i` on `R`
huge disjoint non-square blocks `[(U+t)^2+1, (U+t)^2+1+2^k)` gives an arithmetic progression of
step `D` and length `R`, while `D - 1` huge non-squares `y_r = (D * (V + r))^2 + 1 ≡ 1 (mod D)`
fill all residue classes mod `D`. Enumerating `W = X ∪ ⋃_{k ≥ 1} Z_k` via `Nat.nth` yields a
strictly increasing sequence `d` with `∑' i, (d i - 1)⁻¹ ≤ ε`, and Brown interval propagation
along `X_k = { (M + 4k + j)^2 | j ∈ ℕ }` (disjoint from `Z_k`) represents every `n ≥ L_k` using
only single powers `(d i)^k ∈ sumsOfDistinctPowers (d i) k`.
-/

open Filter
open scoped Pointwise Nat
open Erdos124

namespace OpenProofs.Erdos124

private lemma erdos124_sq_inj {a b : ℕ} (h : a ^ 2 = b ^ 2) : a = b := by
  nlinarith

private lemma erdos124_sum_union_le {α : Type*} [DecidableEq α] {s t : Finset α} {f : α → ℝ}
    (hf : ∀ x ∈ s ∩ t, 0 ≤ f x) :
    ∑ x ∈ s ∪ t, f x ≤ ∑ x ∈ s, f x + ∑ x ∈ t, f x := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have hnn : 0 ≤ ∑ x ∈ s ∩ t, f x := Finset.sum_nonneg hf
  linarith

private lemma erdos124_sum_biUnion_le {α β : Type*} [DecidableEq β]
    {s : Finset α} {g : α → Finset β} {f : β → ℝ}
    (hf : ∀ a ∈ s, ∀ b ∈ g a, 0 ≤ f b) :
    ∑ b ∈ s.biUnion g, f b ≤ ∑ a ∈ s, ∑ b ∈ g a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s' ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have h1 := erdos124_sum_union_le (s := g a) (t := s'.biUnion g) (f := f) fun b hb =>
      hf a (Finset.mem_insert_self a s') b (Finset.mem_inter.mp hb).1
    have h2 := ih fun x hx b hb => hf x (Finset.mem_insert_of_mem hx) b hb
    linarith

private lemma erdos124_multidiff (h : ℕ → ℤ) :
    ∀ (k d : ℕ), d ≤ k → ∀ x : ℤ,
      ∑ S ∈ (Finset.range k).powerset,
        (-1 : ℤ) ^ (k - S.card) * (x + ∑ i ∈ S, h i) ^ d =
      if d = k then (k ! : ℤ) * ∏ i ∈ Finset.range k, h i else 0 := by
  intro k
  induction k with
  | zero =>
    intro d hd x
    have : d = 0 := by omega
    subst this
    simp
  | succ k ih =>
    intro d hd x
    have hsplit : (Finset.range (k + 1)).powerset =
        (Finset.range k).powerset ∪ (Finset.range k).powerset.image (insert k) := by
      ext S
      simp only [Finset.mem_powerset, Finset.mem_union, Finset.mem_image]
      constructor
      · intro hS
        by_cases hk : k ∈ S
        · right
          refine ⟨S.erase k, fun i hi => ?_, Finset.insert_erase hk⟩
          have hi1 := Finset.mem_range.mp (hS (Finset.mem_erase.mp hi).2)
          have hi2 := (Finset.mem_erase.mp hi).1
          exact Finset.mem_range.mpr (by omega)
        · left
          intro i hi
          have hi1 := Finset.mem_range.mp (hS hi)
          have hi2 : i ≠ k := fun he => hk (he ▸ hi)
          exact Finset.mem_range.mpr (by omega)
      · rintro (hS | ⟨T, hT, rfl⟩)
        · exact hS.trans (Finset.range_mono (Nat.le_succ k))
        · intro i hi
          rcases Finset.mem_insert.mp hi with rfl | hiT
          · exact Finset.mem_range.mpr (Nat.lt_succ_self i)
          · exact Finset.range_mono (Nat.le_succ k) (hT hiT)
    have hdisj : Disjoint (Finset.range k).powerset
        ((Finset.range k).powerset.image (insert k)) := by
      rw [Finset.disjoint_left]
      intro S hS1 hS2
      obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp hS2
      have hk := Finset.mem_powerset.mp hS1 (Finset.mem_insert_self k T)
      simp at hk
    have hinj : Set.InjOn (insert k) ((Finset.range k).powerset : Set (Finset ℕ)) := by
      intro S₁ hS₁ S₂ hS₂ heq
      have h1 : k ∉ S₁ := fun hk => by have := Finset.mem_powerset.mp hS₁ hk; simp at this
      have h2 : k ∉ S₂ := fun hk => by have := Finset.mem_powerset.mp hS₂ hk; simp at this
      have := congrArg (fun s => Finset.erase s k) heq
      rwa [Finset.erase_insert h1, Finset.erase_insert h2] at this
    rw [hsplit, Finset.sum_union hdisj, Finset.sum_image hinj, ← Finset.sum_add_distrib]
    have hpair : ∀ S ∈ (Finset.range k).powerset,
        (-1 : ℤ) ^ (k + 1 - S.card) * (x + ∑ i ∈ S, h i) ^ d +
          (-1 : ℤ) ^ (k + 1 - (insert k S).card) * (x + ∑ i ∈ insert k S, h i) ^ d =
        (-1 : ℤ) ^ (k - S.card) *
          (((x + ∑ i ∈ S, h i) + h k) ^ d - (x + ∑ i ∈ S, h i) ^ d) := by
      intro S hS
      have hSsub : S ⊆ Finset.range k := Finset.mem_powerset.mp hS
      have hcard : S.card ≤ k := by
        calc S.card ≤ (Finset.range k).card := Finset.card_le_card hSsub
          _ = k := Finset.card_range k
      have hkS : k ∉ S := fun hk => by have := hSsub hk; simp at this
      rw [Finset.card_insert_of_notMem hkS, Finset.sum_insert hkS]
      have hsub1 : k + 1 - S.card = (k - S.card) + 1 := by omega
      have hsub2 : k + 1 - (S.card + 1) = k - S.card := by omega
      rw [hsub1, hsub2, pow_succ,
          show x + (h k + ∑ i ∈ S, h i) = (x + ∑ i ∈ S, h i) + h k by ring]
      ring
    rw [Finset.sum_congr rfl hpair]
    have hbinom : ∀ Y : ℤ,
        (Y + h k) ^ d - Y ^ d =
          ∑ r ∈ Finset.range d, (d.choose r : ℤ) * (h k) ^ (d - r) * Y ^ r := by
      intro Y
      rw [add_pow, Finset.sum_range_succ]
      simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one,
        add_sub_cancel_right]
      exact Finset.sum_congr rfl fun _ _ => by ring
    simp_rw [hbinom, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ r ∈ Finset.range d,
        ∑ S ∈ (Finset.range k).powerset,
          (-1 : ℤ) ^ (k - S.card) *
            ((d.choose r : ℤ) * (h k) ^ (d - r) * (x + ∑ i ∈ S, h i) ^ r) =
        (d.choose r : ℤ) * (h k) ^ (d - r) *
          (if r = k then (k ! : ℤ) * ∏ i ∈ Finset.range k, h i else 0) := by
      intro r hr
      have hrk : r ≤ k := by rw [Finset.mem_range] at hr; omega
      calc ∑ S ∈ (Finset.range k).powerset,
            (-1 : ℤ) ^ (k - S.card) *
              ((d.choose r : ℤ) * (h k) ^ (d - r) * (x + ∑ i ∈ S, h i) ^ r)
          = ∑ S ∈ (Finset.range k).powerset,
              ((d.choose r : ℤ) * (h k) ^ (d - r)) *
                ((-1 : ℤ) ^ (k - S.card) * (x + ∑ i ∈ S, h i) ^ r) :=
            Finset.sum_congr rfl fun _ _ => by ring
        _ = (d.choose r : ℤ) * (h k) ^ (d - r) *
              ∑ S ∈ (Finset.range k).powerset,
                (-1 : ℤ) ^ (k - S.card) * (x + ∑ i ∈ S, h i) ^ r :=
            (Finset.mul_sum _ _ _).symm
        _ = _ := by rw [ih r hrk x]
    rw [Finset.sum_congr rfl hinner]
    split_ifs with hdk
    · subst hdk
      rw [Finset.sum_eq_single k]
      · simp only [↓reduceIte, show k + 1 - k = 1 by omega, pow_one]
        have hch : (k + 1).choose k = k + 1 := by
          rw [← Nat.choose_symm (by omega : k ≤ k + 1),
              show k + 1 - k = 1 by omega, Nat.choose_one_right]
        rw [hch, Finset.prod_range_succ, Nat.factorial_succ]
        push_cast
        ring
      · intro r _ hrk
        simp [hrk]
      · intro hk_not
        exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) hk_not
    · refine Finset.sum_eq_zero fun r hr => ?_
      have hrne : r ≠ k := by rw [Finset.mem_range] at hr; omega
      simp [hrne]

private lemma erdos124_sum_two_pow_range (k : ℕ) :
    ∑ i ∈ Finset.range k, 2 ^ i + 1 = 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ']
    omega

private lemma erdos124_sum_two_pow_lt {k : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.range k) :
    ∑ i ∈ S, 2 ^ i < 2 ^ k := by
  have hle : ∑ i ∈ S, 2 ^ i ≤ ∑ i ∈ Finset.range k, 2 ^ i := Finset.sum_le_sum_of_subset hS
  have := erdos124_sum_two_pow_range k
  omega

private lemma erdos124_sum_two_pow_inj :
    ∀ (k : ℕ) {S₁ S₂ : Finset ℕ}, S₁ ⊆ Finset.range k → S₂ ⊆ Finset.range k →
      ∑ i ∈ S₁, 2 ^ i = ∑ i ∈ S₂, 2 ^ i → S₁ = S₂ := by
  intro k
  induction k with
  | zero =>
    intro S₁ S₂ h1 h2 _
    rw [Finset.range_zero, Finset.subset_empty] at h1 h2
    exact h1.trans h2.symm
  | succ k ih =>
    intro S₁ S₂ h1 h2 heq
    have hsub_erase : ∀ {S : Finset ℕ}, S ⊆ Finset.range (k + 1) → S.erase k ⊆ Finset.range k := by
      intro S hS i hi
      have hi1 := Finset.mem_range.mp (hS (Finset.mem_erase.mp hi).2)
      have hi2 := (Finset.mem_erase.mp hi).1
      exact Finset.mem_range.mpr (by omega)
    have hsub_notMem : ∀ {S : Finset ℕ}, S ⊆ Finset.range (k + 1) → k ∉ S →
        S ⊆ Finset.range k := by
      intro S hS hkS i hi
      have hi1 := Finset.mem_range.mp (hS hi)
      have hi2 : i ≠ k := fun h => hkS (h ▸ hi)
      exact Finset.mem_range.mpr (by omega)
    by_cases hk1 : k ∈ S₁ <;> by_cases hk2 : k ∈ S₂
    · rw [← Finset.add_sum_erase S₁ (fun i => 2 ^ i) hk1,
          ← Finset.add_sum_erase S₂ (fun i => 2 ^ i) hk2] at heq
      have hsub_eq := ih (hsub_erase h1) (hsub_erase h2) (by omega)
      rw [← Finset.insert_erase hk1, ← Finset.insert_erase hk2, hsub_eq]
    · have hge : 2 ^ k ≤ ∑ i ∈ S₁, 2 ^ i :=
        Finset.single_le_sum (f := fun i => 2 ^ i) (fun _ _ => Nat.zero_le _) hk1
      have hlt := erdos124_sum_two_pow_lt (hsub_notMem h2 hk2)
      omega
    · have hge : 2 ^ k ≤ ∑ i ∈ S₂, 2 ^ i :=
        Finset.single_le_sum (f := fun i => 2 ^ i) (fun _ _ => Nat.zero_le _) hk2
      have hlt := erdos124_sum_two_pow_lt (hsub_notMem h1 hk1)
      omega
    · exact ih (hsub_notMem h1 hk1) (hsub_notMem h2 hk2) heq

private lemma erdos124_diff_pair (k x : ℕ) :
    ∃ P Q : Finset ℕ, P ⊆ Finset.Ico x (x + 2 ^ k) ∧ Q ⊆ Finset.Ico x (x + 2 ^ k) ∧
      ∑ w ∈ P, w ^ k = ∑ w ∈ Q, w ^ k + k ! * ∏ i ∈ Finset.range k, 2 ^ i := by
  let E := (Finset.range k).powerset.filter fun S => Even (k - S.card)
  let O := (Finset.range k).powerset.filter fun S => ¬ Even (k - S.card)
  let emb : Finset ℕ → ℕ := fun S => x + ∑ i ∈ S, 2 ^ i
  have hinj : Set.InjOn emb ((Finset.range k).powerset : Set (Finset ℕ)) := by
    intro S₁ h1 S₂ h2 heq
    dsimp only [emb] at heq
    exact erdos124_sum_two_pow_inj k (Finset.mem_powerset.mp h1) (Finset.mem_powerset.mp h2)
      (by omega)
  refine ⟨E.image emb, O.image emb, ?_, ?_, ?_⟩
  · intro w hw
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hw
    have hlt := erdos124_sum_two_pow_lt (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1)
    exact Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _, by dsimp only [emb]; omega⟩
  · intro w hw
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hw
    have hlt := erdos124_sum_two_pow_lt (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1)
    exact Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _, by dsimp only [emb]; omega⟩
  · rw [Finset.sum_image (hinj.mono (Finset.filter_subset _ _)),
        Finset.sum_image (hinj.mono (Finset.filter_subset _ _))]
    have hmd := erdos124_multidiff (fun i => (2 : ℤ) ^ i) k k le_rfl (x : ℤ)
    simp only [↓reduceIte] at hmd
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range k).powerset
          (fun S => Even (k - S.card))] at hmd
    have hE : ∑ S ∈ E, (-1 : ℤ) ^ (k - S.card) * ((x : ℤ) + ∑ i ∈ S, (2 : ℤ) ^ i) ^ k =
        ((∑ S ∈ E, (emb S) ^ k : ℕ) : ℤ) := by
      push_cast
      refine Finset.sum_congr rfl fun S hS => ?_
      rw [(Finset.mem_filter.mp hS).2.neg_one_pow, one_mul]
      dsimp only [emb]
      push_cast
      rfl
    have hO : ∑ S ∈ O, (-1 : ℤ) ^ (k - S.card) * ((x : ℤ) + ∑ i ∈ S, (2 : ℤ) ^ i) ^ k =
        -((∑ S ∈ O, (emb S) ^ k : ℕ) : ℤ) := by
      push_cast
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun S hS => ?_
      have hodd : Odd (k - S.card) := Nat.not_even_iff_odd.mp (Finset.mem_filter.mp hS).2
      rw [hodd.neg_one_pow]
      dsimp only [emb]
      push_cast
      ring
    change (∑ S ∈ E, _) + (∑ S ∈ O, _) = _ at hmd
    rw [hE, hO] at hmd
    have hcast : ((k ! : ℤ) * ∏ i ∈ Finset.range k, (2 : ℤ) ^ i) =
        ((k ! * ∏ i ∈ Finset.range k, 2 ^ i : ℕ) : ℤ) := by
      push_cast
      rfl
    rw [hcast] at hmd
    have hnat : ((∑ S ∈ E, emb S ^ k : ℕ) : ℤ) =
        ((∑ S ∈ O, emb S ^ k + k ! * ∏ i ∈ Finset.range k, 2 ^ i : ℕ) : ℤ) := by
      rw [Nat.cast_add]
      linarith only [hmd]
    exact Nat.cast_injective hnat

private lemma erdos124_not_sq_between {u w : ℕ} (h1 : u ^ 2 < w) (h2 : w < (u + 1) ^ 2) :
    ∀ t : ℕ, w ≠ t ^ 2 := by
  intro t ht
  rcases le_or_gt t u with hle | hgt
  · nlinarith only [hle, h1, ht]
  · have : u + 1 ≤ t := hgt
    nlinarith only [this, h2, ht]

private lemma erdos124_gadget {k gap : ℕ} {δ : ℝ} (hk : 1 ≤ k) (hδ : 0 < δ) :
    ∃ (Z : Finset ℕ) (L : ℕ),
      (∀ w ∈ Z, 2 ≤ w) ∧
      (∀ w ∈ Z, ∀ t : ℕ, w ≠ t ^ 2) ∧
      (∑ w ∈ Z, ((w : ℝ) - 1)⁻¹ ≤ δ) ∧
      (∀ n, L ≤ n → n ≤ L + gap → ∃ A ⊆ Z, ∑ w ∈ A, w ^ k = n) := by
  let D : ℕ := k ! * ∏ i ∈ Finset.range k, 2 ^ i
  have hD_pos : 0 < D :=
    mul_pos (Nat.factorial_pos k) (Finset.prod_pos fun _ _ => Nat.pow_pos (by norm_num))
  let V : ℕ := Nat.ceil (2 * (D : ℝ) / δ) + 1
  have hV_pos : 1 ≤ V := Nat.succ_le_succ (Nat.zero_le _)
  let y : ℕ → ℕ := fun r => (D * (V + r)) ^ 2 + 1
  have hy_inj : Function.Injective y := by
    intro r₁ r₂ heq
    dsimp only [y] at heq
    have hsq : (D * (V + r₁)) ^ 2 = (D * (V + r₂)) ^ 2 := by omega
    have hmul : D * (V + r₁) = D * (V + r₂) := erdos124_sq_inj hsq
    have := Nat.eq_of_mul_eq_mul_left hD_pos hmul
    omega
  let Yset : Finset ℕ := (Finset.range (D - 1)).image y
  let Ymax : ℕ := ∑ r ∈ Finset.range (D - 1), (y r) ^ k
  let R : ℕ := Ymax + gap
  let U : ℕ := max (D * (V + D)) (max (2 ^ k) (Nat.ceil (2 * ((R * 2 ^ k : ℕ) : ℝ) / δ) + 1))
  have hU_ge_y : D * (V + D) ≤ U := le_max_left _ _
  have hU_ge_pow : 2 ^ k ≤ U := (le_max_left _ _).trans (le_max_right _ _)
  have hU_ge_ceil : Nat.ceil (2 * ((R * 2 ^ k : ℕ) : ℝ) / δ) + 1 ≤ U :=
    (le_max_right _ _).trans (le_max_right _ _)
  have h2k_ge2 : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have hU_pos : 1 ≤ U := by omega
  let x : ℕ → ℕ := fun t => (U + t) ^ 2 + 1
  let block : ℕ → Finset ℕ := fun t => Finset.Ico (x t) (x t + 2 ^ k)
  let Xset : Finset ℕ := (Finset.range R).biUnion block
  let Z : Finset ℕ := Yset ∪ Xset
  have hblock_lt : ∀ t : ℕ, x t + 2 ^ k < (U + t + 1) ^ 2 := by
    intro t
    dsimp only [x]
    nlinarith only [hU_ge_pow, h2k_ge2, Nat.zero_le t]
  have hblock_disj : Pairwise fun t₁ t₂ => Disjoint (block t₁) (block t₂) := by
    intro t₁ t₂ hne
    rw [Finset.disjoint_left]
    intro w h1 h2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hlt1 := (Finset.mem_Ico.mp h1).2
      have hge2 := (Finset.mem_Ico.mp h2).1
      have hbl := hblock_lt t₁
      have hstep : (U + t₁ + 1) ^ 2 ≤ (U + t₂) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      dsimp only [x] at hge2
      omega
    · have hlt2 := (Finset.mem_Ico.mp h2).2
      have hge1 := (Finset.mem_Ico.mp h1).1
      have hbl := hblock_lt t₂
      have hstep : (U + t₂ + 1) ^ 2 ≤ (U + t₁) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      dsimp only [x] at hge1
      omega
  have hy_lt_x : ∀ r ∈ Finset.range (D - 1), ∀ t : ℕ, y r < x t := by
    intro r hr t
    have hr' := Finset.mem_range.mp hr
    have h1 : D * (V + r) < D * (V + D) := Nat.mul_lt_mul_of_pos_left (by omega) hD_pos
    dsimp only [y, x]
    nlinarith only [h1, hU_ge_y, Nat.zero_le (D * (V + r)), Nat.zero_le t]
  have hYX_disj : Disjoint Yset Xset := by
    rw [Finset.disjoint_left]
    intro w hY hX
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hY
    obtain ⟨t, _, ht⟩ := Finset.mem_biUnion.mp hX
    have := hy_lt_x r hr t
    have := (Finset.mem_Ico.mp ht).1
    omega
  have hge2 : ∀ w ∈ Z, 2 ≤ w := by
    intro w hw
    rcases Finset.mem_union.mp hw with hY | hX
    · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hY
      have h1 : 1 ≤ D * (V + r) := Nat.mul_pos hD_pos (by omega)
      dsimp only [y]
      nlinarith only [h1]
    · obtain ⟨t, _, ht⟩ := Finset.mem_biUnion.mp hX
      have := (Finset.mem_Ico.mp ht).1
      dsimp only [x] at this
      nlinarith only [this, hU_pos, Nat.zero_le t]
  have hnonsq : ∀ w ∈ Z, ∀ s : ℕ, w ≠ s ^ 2 := by
    intro w hw
    rcases Finset.mem_union.mp hw with hY | hX
    · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hY
      have h1 : 1 ≤ D * (V + r) := Nat.mul_pos hD_pos (by omega)
      exact erdos124_not_sq_between (u := D * (V + r)) (by dsimp only [y]; omega)
        (by dsimp only [y]; nlinarith only [h1])
    · obtain ⟨t, _, ht⟩ := Finset.mem_biUnion.mp hX
      have hmem := Finset.mem_Ico.mp ht
      have hbl := hblock_lt t
      exact erdos124_not_sq_between (u := U + t)
        (by dsimp only [x] at hmem; omega) (by omega)
  have hsum_le : ∑ w ∈ Z, ((w : ℝ) - 1)⁻¹ ≤ δ := by
    have hYsum : ∑ w ∈ Yset, ((w : ℝ) - 1)⁻¹ ≤ δ / 2 := by
      dsimp only [Yset]
      rw [Finset.sum_image (fun _ _ _ _ h => hy_inj h)]
      have hV_real : (0 : ℝ) < (V : ℝ) := Nat.cast_pos.mpr (by omega)
      have hterm : ∀ r ∈ Finset.range (D - 1), ((y r : ℝ) - 1)⁻¹ ≤ (V : ℝ)⁻¹ := by
        intro r _
        have hnat : V ≤ (D * (V + r)) ^ 2 := by
          have h1 : V ≤ D * (V + r) := by nlinarith only [hD_pos, hV_pos, Nat.zero_le r]
          nlinarith only [h1, hV_pos]
        have hreal : (V : ℝ) ≤ (y r : ℝ) - 1 := by
          have : (V : ℝ) ≤ ((D * (V + r)) ^ 2 : ℕ) := by exact_mod_cast hnat
          dsimp only [y]
          push_cast at this ⊢
          linarith
        exact inv_anti₀ hV_real hreal
      have hceil : 2 * (D : ℝ) / δ ≤ (V : ℝ) := by
        have h1 := Nat.le_ceil (2 * (D : ℝ) / δ)
        have h2 : (Nat.ceil (2 * (D : ℝ) / δ) : ℝ) ≤ (V : ℝ) :=
          Nat.cast_le.mpr (Nat.le_succ (Nat.ceil (2 * (D : ℝ) / δ)))
        linarith
      calc ∑ r ∈ Finset.range (D - 1), ((y r : ℝ) - 1)⁻¹
          ≤ ∑ _r ∈ Finset.range (D - 1), (V : ℝ)⁻¹ := Finset.sum_le_sum hterm
        _ = ((D - 1 : ℕ) : ℝ) * (V : ℝ)⁻¹ := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ (D : ℝ) * (V : ℝ)⁻¹ := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact_mod_cast Nat.sub_le D 1
        _ ≤ δ / 2 := by
            rw [← div_eq_mul_inv, div_le_iff₀ hV_real]
            rw [div_le_iff₀ hδ] at hceil
            linarith
    have hXsum : ∑ w ∈ Xset, ((w : ℝ) - 1)⁻¹ ≤ δ / 2 := by
      have hU_real : (0 : ℝ) < (U : ℝ) := Nat.cast_pos.mpr (by omega)
      have hnn : ∀ t ∈ Finset.range R, ∀ w ∈ block t, 0 ≤ ((w : ℝ) - 1)⁻¹ := by
        intro t ht w hw
        have h2 := hge2 w (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨t, ht, hw⟩))
        have : (2 : ℝ) ≤ (w : ℝ) := by exact_mod_cast h2
        exact inv_nonneg.mpr (by linarith)
      have hblk : ∀ t ∈ Finset.range R,
          ∑ w ∈ block t, ((w : ℝ) - 1)⁻¹ ≤ ((2 ^ k : ℕ) : ℝ) * (U : ℝ)⁻¹ := by
        intro t _
        calc ∑ w ∈ block t, ((w : ℝ) - 1)⁻¹
            ≤ ∑ _w ∈ block t, (U : ℝ)⁻¹ := by
              refine Finset.sum_le_sum fun w hw => inv_anti₀ hU_real ?_
              have hwx := (Finset.mem_Ico.mp hw).1
              have hnat : U + 1 ≤ w := by
                dsimp only [x] at hwx
                nlinarith only [hwx, hU_pos, Nat.zero_le t]
              have hreal : (U : ℝ) + 1 ≤ (w : ℝ) := by exact_mod_cast hnat
              linarith
          _ = ((block t).card : ℝ) * (U : ℝ)⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
          _ = ((2 ^ k : ℕ) : ℝ) * (U : ℝ)⁻¹ := by
              dsimp only [block]
              rw [Nat.card_Ico, Nat.add_sub_cancel_left]
      have hceil : 2 * ((R * 2 ^ k : ℕ) : ℝ) / δ ≤ (U : ℝ) := by
        have h1 := Nat.le_ceil (2 * ((R * 2 ^ k : ℕ) : ℝ) / δ)
        have h2 : (Nat.ceil (2 * ((R * 2 ^ k : ℕ) : ℝ) / δ) : ℝ) ≤ (U : ℝ) := by
          exact_mod_cast le_trans (Nat.le_succ _) hU_ge_ceil
        linarith
      calc ∑ w ∈ Xset, ((w : ℝ) - 1)⁻¹
          ≤ ∑ t ∈ Finset.range R, ∑ w ∈ block t, ((w : ℝ) - 1)⁻¹ := erdos124_sum_biUnion_le hnn
        _ ≤ ∑ _t ∈ Finset.range R, ((2 ^ k : ℕ) : ℝ) * (U : ℝ)⁻¹ := Finset.sum_le_sum hblk
        _ = ((R * 2 ^ k : ℕ) : ℝ) * (U : ℝ)⁻¹ := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_mul, mul_assoc]
        _ ≤ δ / 2 := by
            rw [← div_eq_mul_inv, div_le_iff₀ hU_real]
            rw [div_le_iff₀ hδ] at hceil
            linarith
    rw [Finset.sum_union hYX_disj]
    linarith
  let P : ℕ → Finset ℕ := fun t => Classical.choose (erdos124_diff_pair k (x t))
  let Q : ℕ → Finset ℕ := fun t => Classical.choose (Classical.choose_spec (erdos124_diff_pair k (x t)))
  have hPQ : ∀ t : ℕ, P t ⊆ block t ∧ Q t ⊆ block t ∧
      ∑ w ∈ P t, w ^ k = ∑ w ∈ Q t, w ^ k + D :=
    fun t => Classical.choose_spec (Classical.choose_spec (erdos124_diff_pair k (x t)))
  let L₀ : ℕ := ∑ t ∈ Finset.range R, ∑ w ∈ Q t, w ^ k
  refine ⟨Z, L₀ + Ymax, hge2, hnonsq, hsum_le, fun n hn_lo hn_hi => ?_⟩
  let r : ℕ := (n - L₀) % D
  have hr_lt : r < D := Nat.mod_lt _ hD_pos
  have hr_le : r ≤ D - 1 := by omega
  let sr : ℕ := ∑ u ∈ Finset.range r, (y u) ^ k
  have hsr_le : sr ≤ Ymax := Finset.sum_le_sum_of_subset (Finset.range_mono hr_le)
  have hsr_mod : sr ≡ r [MOD D] := by
    have hgen : ∀ m : ℕ, ∑ u ∈ Finset.range m, (y u) ^ k ≡ m [MOD D] := by
      intro m
      induction m with
      | zero => simp [Nat.ModEq]
      | succ m ih =>
        rw [Finset.sum_range_succ]
        have hy1 : y m ≡ 1 [MOD D] := by
          dsimp only [y, Nat.ModEq]
          rw [show (D * (V + m)) ^ 2 + 1 = 1 + D * (D * (V + m) ^ 2) by ring,
              Nat.add_mul_mod_self_left]
        have hyk : (y m) ^ k ≡ 1 [MOD D] := by
          simpa only [one_pow] using hy1.pow k
        exact ih.add hyk
    exact hgen r
  have hmod_eq : sr % D = (n - L₀) % D := by
    have h1 : sr % D = r % D := hsr_mod
    rw [h1, Nat.mod_eq_of_lt hr_lt]
  let j : ℕ := (n - L₀) / D - sr / D
  have hsr_le_sub : sr ≤ n - L₀ := by omega
  have hdiv_le : sr / D ≤ (n - L₀) / D := Nat.div_le_div_right hsr_le_sub
  have hjD : j * D = n - L₀ - sr := by
    have h1 := Nat.div_add_mod (n - L₀) D
    have h2 := Nat.div_add_mod sr D
    have h3 : (n - L₀) / D = sr / D + j := by omega
    have h4 : n - L₀ - sr + sr = n - L₀ := Nat.sub_add_cancel hsr_le_sub
    nlinarith only [h1, h2, h3, h4, hmod_eq]
  have hj_le_R : j ≤ R := by
    have hRD : R ≤ R * D := Nat.le_mul_of_pos_right R hD_pos
    have hmul : j * D ≤ R * D := by omega
    exact Nat.le_of_mul_le_mul_right hmul hD_pos
  let AY : Finset ℕ := (Finset.range r).image y
  let AP : Finset ℕ := (Finset.range j).biUnion P
  let AQ : Finset ℕ := (Finset.Ico j R).biUnion Q
  have hAY_sub : AY ⊆ Yset := Finset.image_subset_image (Finset.range_mono hr_le)
  have hAP_sub : AP ⊆ Xset := by
    intro w hw
    obtain ⟨t, ht, hwt⟩ := Finset.mem_biUnion.mp hw
    exact Finset.mem_biUnion.mpr
      ⟨t, Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp ht) hj_le_R), (hPQ t).1 hwt⟩
  have hAQ_sub : AQ ⊆ Xset := by
    intro w hw
    obtain ⟨t, ht, hwt⟩ := Finset.mem_biUnion.mp hw
    exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_range.mpr (Finset.mem_Ico.mp ht).2, (hPQ t).2.1 hwt⟩
  have hPQ_disj : Disjoint AP AQ := by
    rw [Finset.disjoint_left]
    intro w h1 h2
    obtain ⟨t₁, ht₁, hw1⟩ := Finset.mem_biUnion.mp h1
    obtain ⟨t₂, ht₂, hw2⟩ := Finset.mem_biUnion.mp h2
    have hne : t₁ ≠ t₂ := by
      have := Finset.mem_range.mp ht₁
      have := (Finset.mem_Ico.mp ht₂).1
      omega
    exact Finset.disjoint_left.mp (hblock_disj hne) ((hPQ t₁).1 hw1) ((hPQ t₂).2.1 hw2)
  have hAY_PQ_disj : Disjoint AY (AP ∪ AQ) :=
    hYX_disj.mono hAY_sub (Finset.union_subset hAP_sub hAQ_sub)
  refine ⟨AY ∪ (AP ∪ AQ),
    Finset.union_subset (hAY_sub.trans Finset.subset_union_left)
      ((Finset.union_subset hAP_sub hAQ_sub).trans Finset.subset_union_right), ?_⟩
  rw [Finset.sum_union hAY_PQ_disj, Finset.sum_union hPQ_disj]
  have hsum_AY : ∑ w ∈ AY, w ^ k = sr := by
    dsimp only [AY, sr]
    exact Finset.sum_image fun _ _ _ _ h => hy_inj h
  have hsum_AP : ∑ w ∈ AP, w ^ k = (∑ t ∈ Finset.range j, ∑ w ∈ Q t, w ^ k) + j * D := by
    dsimp only [AP]
    rw [Finset.sum_biUnion]
    · calc ∑ t ∈ Finset.range j, ∑ w ∈ P t, w ^ k
          = ∑ t ∈ Finset.range j, ((∑ w ∈ Q t, w ^ k) + D) :=
              Finset.sum_congr rfl fun t _ => (hPQ t).2.2
        _ = (∑ t ∈ Finset.range j, ∑ w ∈ Q t, w ^ k) + j * D := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
    · intro t₁ _ t₂ _ hne
      exact (hblock_disj hne).mono (hPQ t₁).1 (hPQ t₂).1
  have hsum_AQ : ∑ w ∈ AQ, w ^ k = ∑ t ∈ Finset.Ico j R, ∑ w ∈ Q t, w ^ k := by
    dsimp only [AQ]
    rw [Finset.sum_biUnion]
    intro t₁ _ t₂ _ hne
    exact (hblock_disj hne).mono (hPQ t₁).2.1 (hPQ t₂).2.1
  have hsplit_Q : (∑ t ∈ Finset.range j, ∑ w ∈ Q t, w ^ k) +
      (∑ t ∈ Finset.Ico j R, ∑ w ∈ Q t, w ^ k) = L₀ := by
    dsimp only [L₀]
    rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range]
    exact Finset.sum_Ico_consecutive (f := fun t => ∑ w ∈ Q t, w ^ k) (Nat.zero_le j) hj_le_R
  rw [hsum_AY, hsum_AP, hsum_AQ]
  omega

private lemma erdos124_sum_inv_sq_sub_one_le {M : ℕ} (hM : 2 ≤ M) (K : ℕ) :
    ∑ i ∈ Finset.range K, (((M + i : ℕ) : ℝ) ^ 2 - 1)⁻¹ ≤ ((M : ℝ) - 1)⁻¹ := by
  have htele : ∀ n : ℕ,
      ∑ i ∈ Finset.range n, ((((M + i : ℕ) : ℝ) - 1) * ((M + i : ℕ) : ℝ))⁻¹ =
        ((M : ℝ) - 1)⁻¹ - (((M + n : ℕ) : ℝ) - 1)⁻¹ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      have hMn : (2 : ℝ) ≤ ((M + n : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ M + n by omega)
      have h1 : (((M + n : ℕ) : ℝ) - 1) ≠ 0 := by linarith
      have h2 : ((M + n : ℕ) : ℝ) ≠ 0 := by linarith
      have h3 : (((M + (n + 1) : ℕ) : ℝ) - 1) = ((M + n : ℕ) : ℝ) := by push_cast; ring
      rw [h3]
      field_simp
      ring
  have hterm : ∀ i ∈ Finset.range K,
      (((M + i : ℕ) : ℝ) ^ 2 - 1)⁻¹ ≤ ((((M + i : ℕ) : ℝ) - 1) * ((M + i : ℕ) : ℝ))⁻¹ := by
    intro i _
    have hMi : (2 : ℝ) ≤ ((M + i : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ M + i by omega)
    exact inv_anti₀ (mul_pos (by linarith) (by linarith)) (by nlinarith only [hMi])
  have hMK : (2 : ℝ) ≤ ((M + K : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ M + K by omega)
  have hnn : 0 ≤ (((M + K : ℕ) : ℝ) - 1)⁻¹ := inv_nonneg.mpr (by linarith)
  calc ∑ i ∈ Finset.range K, (((M + i : ℕ) : ℝ) ^ 2 - 1)⁻¹
      ≤ ∑ i ∈ Finset.range K, ((((M + i : ℕ) : ℝ) - 1) * ((M + i : ℕ) : ℝ))⁻¹ :=
        Finset.sum_le_sum hterm
    _ = ((M : ℝ) - 1)⁻¹ - (((M + K : ℕ) : ℝ) - 1)⁻¹ := htele K
    _ ≤ ((M : ℝ) - 1)⁻¹ := by linarith

private lemma erdos124_sum_half_pow_le (K : ℕ) :
    ∑ m ∈ Finset.range K, (1 : ℝ) / 2 ^ (m + 2) ≤ 1 / 2 := by
  have heq : ∀ n : ℕ,
      ∑ m ∈ Finset.range n, (1 : ℝ) / 2 ^ (m + 2) = 1 / 2 - 1 / 2 ^ (n + 1) := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, show n + 1 + 1 = n + 2 from rfl, pow_succ (2 : ℝ) (n + 1)]
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (n + 1) := by positivity
      field_simp
      ring
  rw [heq K]
  have : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ (K + 1) := by positivity
  linarith

private lemma erdos124_pow_succ_le_two_mul {m k : ℕ} (hk : 1 ≤ k) (hm : 4 * k ≤ m) :
    (m + 1) ^ (2 * k) ≤ 2 * m ^ (2 * k) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hstep : ((m : ℝ) + 1) / (m : ℝ) ≤ Real.exp (1 / (m : ℝ)) := by
    rw [add_div, div_self hm_pos.ne', add_comm]
    exact Real.add_one_le_exp (1 / (m : ℝ))
  have hpow : (((m : ℝ) + 1) / (m : ℝ)) ^ (2 * k) ≤ Real.exp (1 / 2) := calc
    (((m : ℝ) + 1) / (m : ℝ)) ^ (2 * k)
        ≤ (Real.exp (1 / (m : ℝ))) ^ (2 * k) := pow_le_pow_left₀ (by positivity) hstep (2 * k)
    _ = Real.exp (((2 * k : ℕ) : ℝ) * (1 / (m : ℝ))) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp (1 / 2) := by
        apply Real.exp_le_exp.mpr
        rw [mul_one_div, div_le_iff₀ hm_pos]
        have : (4 : ℝ) * (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        push_cast
        linarith
  have hexp_le : Real.exp (1 / 2) ≤ 2 := by
    have hsq : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
      rw [← Real.exp_add]
      norm_num
    have he := Real.exp_one_lt_d9
    nlinarith only [hsq, he, Real.exp_pos (1 / 2)]
  have hreal : ((m : ℝ) + 1) ^ (2 * k) ≤ 2 * (m : ℝ) ^ (2 * k) := by
    rw [div_pow, div_le_iff₀ (pow_pos hm_pos (2 * k))] at hpow
    nlinarith only [hpow, hexp_le, pow_pos hm_pos (2 * k)]
  exact_mod_cast hreal

private lemma erdos124_interval_prop {Z : Finset ℕ} {f : ℕ → ℕ} {L k : ℕ}
    (hdisj : ∀ j : ℕ, f j ∉ Z)
    (hf_inj : Function.Injective f)
    (hstep : ∀ j : ℕ, (f (j + 1)) ^ k ≤ 2 * (f j) ^ k)
    (hbase : ∀ n, L ≤ n → n ≤ L + (f 0) ^ k → ∃ A ⊆ Z, ∑ w ∈ A, w ^ k = n) :
    ∀ m n : ℕ, L ≤ n → n ≤ L + (f 0) ^ k + ∑ j ∈ Finset.range m, (f j) ^ k →
      ∃ A ⊆ Z ∪ (Finset.range m).image f, ∑ w ∈ A, w ^ k = n := by
  have hbound : ∀ m : ℕ, (f m) ^ k ≤ (f 0) ^ k + ∑ j ∈ Finset.range m, (f j) ^ k := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have := hstep m
      omega
  intro m
  induction m with
  | zero =>
    intro n hlo hhi
    simp only [Finset.range_zero, Finset.sum_empty, add_zero, Finset.image_empty,
      Finset.union_empty] at hhi ⊢
    exact hbase n hlo hhi
  | succ m ih =>
    intro n hlo hhi
    rw [Finset.sum_range_succ] at hhi
    by_cases hle : n ≤ L + (f 0) ^ k + ∑ j ∈ Finset.range m, (f j) ^ k
    · obtain ⟨A, hAsub, hAsum⟩ := ih n hlo hle
      exact ⟨A, hAsub.trans (Finset.union_subset_union_right
        (Finset.image_subset_image (Finset.range_mono (Nat.le_succ m)))), hAsum⟩
    · have hbm := hbound m
      have hlo' : L ≤ n - (f m) ^ k := by omega
      have hhi' : n - (f m) ^ k ≤ L + (f 0) ^ k + ∑ j ∈ Finset.range m, (f j) ^ k := by omega
      obtain ⟨A, hAsub, hAsum⟩ := ih (n - (f m) ^ k) hlo' hhi'
      have hnotA : f m ∉ A := fun hmem => by
        rcases Finset.mem_union.mp (hAsub hmem) with hZ | hI
        · exact hdisj m hZ
        · obtain ⟨j, hj, hjeq⟩ := Finset.mem_image.mp hI
          have := hf_inj hjeq
          have := Finset.mem_range.mp hj
          omega
      refine ⟨insert (f m) A, ?_, ?_⟩
      · intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hwA
        · exact Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr (Nat.lt_succ_self m), rfl⟩)
        · exact Finset.union_subset_union_right
            (Finset.image_subset_image (Finset.range_mono (Nat.le_succ m))) (hAsub hwA)
      · rw [Finset.sum_insert hnotA, hAsum]
        omega

theorem erdos124.melfi_construction {ε : ℝ} (hε : 0 < ε) :
    ∃ d : ℕ → ℕ, StrictMono d ∧ 2 ≤ d 0 ∧
      Summable (fun i ↦ (d i - 1 : ℝ)⁻¹) ∧ ∑' i, (d i - 1 : ℝ)⁻¹ ≤ ε ∧ ∀ k ≠ 0, ∀ᶠ n in atTop,
      ∃ (I : Finset ℕ) (a : ℕ → ℕ), (∀ i ∈ I, a i ∈ sumsOfDistinctPowers (d i) k) ∧
        ∑ i ∈ I, a i = n := by
  let M : ℕ := Nat.ceil (2 / ε) + 2
  have hM2 : 2 ≤ M := by omega
  have hM_inv : ((M : ℝ) - 1)⁻¹ ≤ ε / 2 := by
    have h1 : 2 / ε ≤ (Nat.ceil (2 / ε) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (2 / ε) : ℝ) + 1 ≤ (M : ℝ) - 1 := by
      dsimp only [M]
      push_cast
      linarith
    have hpos : (0 : ℝ) < (M : ℝ) - 1 := by linarith [div_pos (by norm_num : (0 : ℝ) < 2) hε]
    rw [inv_eq_one_div, div_le_iff₀ hpos]
    have := (div_le_iff₀ hε).mp (h1.trans (by linarith : (Nat.ceil (2 / ε) : ℝ) ≤ (M : ℝ) - 1))
    linarith
  have hg_ex : ∀ m : ℕ, ∃ (Z : Finset ℕ) (L : ℕ),
      (∀ w ∈ Z, 2 ≤ w) ∧
      (∀ w ∈ Z, ∀ t : ℕ, w ≠ t ^ 2) ∧
      (∑ w ∈ Z, ((w : ℝ) - 1)⁻¹ ≤ ε / 2 ^ (m + 2)) ∧
      (∀ n, L ≤ n → n ≤ L + (M + 4 * (m + 1)) ^ (2 * (m + 1)) →
        ∃ A ⊆ Z, ∑ w ∈ A, w ^ (m + 1) = n) :=
    fun m => erdos124_gadget (k := m + 1) (gap := (M + 4 * (m + 1)) ^ (2 * (m + 1)))
      (δ := ε / 2 ^ (m + 2)) (Nat.succ_pos m) (div_pos hε (by positivity))
  let Zseq : ℕ → Finset ℕ := fun m => Classical.choose (hg_ex m)
  let Lseq : ℕ → ℕ := fun m => Classical.choose (Classical.choose_spec (hg_ex m))
  have hZ_spec : ∀ m : ℕ,
      (∀ w ∈ Zseq m, 2 ≤ w) ∧
      (∀ w ∈ Zseq m, ∀ t : ℕ, w ≠ t ^ 2) ∧
      (∑ w ∈ Zseq m, ((w : ℝ) - 1)⁻¹ ≤ ε / 2 ^ (m + 2)) ∧
      (∀ n, Lseq m ≤ n → n ≤ Lseq m + (M + 4 * (m + 1)) ^ (2 * (m + 1)) →
        ∃ A ⊆ Zseq m, ∑ w ∈ A, w ^ (m + 1) = n) :=
    fun m => Classical.choose_spec (Classical.choose_spec (hg_ex m))
  let sq : ℕ → ℕ := fun i => (M + i) ^ 2
  have hsq_inj : Function.Injective sq := by
    intro i₁ i₂ heq
    dsimp only [sq] at heq
    have := erdos124_sq_inj heq
    omega
  let W : Set ℕ := { w | (∃ i : ℕ, w = sq i) ∨ (∃ m : ℕ, w ∈ Zseq m) }
  have hW_ge2 : ∀ w ∈ W, 2 ≤ w := by
    rintro w (⟨i, rfl⟩ | ⟨m, hm⟩)
    · dsimp only [sq]; nlinarith only [hM2, Nat.zero_le i]
    · exact (hZ_spec m).1 w hm
  have hW_inf : W.Infinite :=
    Set.infinite_of_injective_forall_mem hsq_inj fun i => Or.inl ⟨i, rfl⟩
  let d : ℕ → ℕ := Nat.nth (· ∈ W)
  have hd_mono : StrictMono d := Nat.nth_strictMono hW_inf
  have hd_inj : Function.Injective d := hd_mono.injective
  have hd_mem : ∀ i : ℕ, d i ∈ W := Nat.nth_mem_of_infinite hW_inf
  have hd0 : 2 ≤ d 0 := hW_ge2 _ (hd_mem 0)
  have hnn : (0 : ℕ → ℝ) ≤ fun i => ((d i : ℝ) - 1)⁻¹ := fun i => by
    have : (2 : ℝ) ≤ (d i : ℝ) := by exact_mod_cast hW_ge2 _ (hd_mem i)
    exact inv_nonneg.mpr (by linarith)
  have hsum_bound : ∀ u : Finset ℕ, ∑ i ∈ u, ((d i : ℝ) - 1)⁻¹ ≤ ε := by
    intro u
    let F : Finset ℕ := u.image d
    have hF_eq : ∑ i ∈ u, ((d i : ℝ) - 1)⁻¹ = ∑ w ∈ F, ((w : ℝ) - 1)⁻¹ := by
      dsimp only [F]
      exact (Finset.sum_image (f := fun w : ℕ => ((w : ℝ) - 1)⁻¹) fun _ _ _ _ h => hd_inj h).symm
    rw [hF_eq]
    have hF_sub_W : ∀ w ∈ F, w ∈ W := by
      intro w hw
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw
      exact hd_mem i
    have hex_K : ∃ K : ℕ, F ⊆ (Finset.range K).image sq ∪ (Finset.range K).biUnion Zseq := by
      classical
      let idx : ℕ → ℕ := fun w =>
        if h1 : ∃ i, w = sq i then Classical.choose h1
        else if h2 : ∃ m, w ∈ Zseq m then Classical.choose h2
        else 0
      refine ⟨F.sup idx + 1, fun w hw => ?_⟩
      have hle : idx w ≤ F.sup idx := Finset.le_sup hw
      rcases hF_sub_W w hw with h1 | h2
      · have hidx : idx w = Classical.choose h1 := dif_pos h1
        exact Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨Classical.choose h1,
            Finset.mem_range.mpr (by omega), (Classical.choose_spec h1).symm⟩)
      · by_cases h1 : ∃ i, w = sq i
        · have hidx : idx w = Classical.choose h1 := dif_pos h1
          exact Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨Classical.choose h1,
              Finset.mem_range.mpr (by omega), (Classical.choose_spec h1).symm⟩)
        · have hidx : idx w = Classical.choose h2 := by
            dsimp only [idx]; rw [dif_neg h1, dif_pos h2]
          exact Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨Classical.choose h2,
              Finset.mem_range.mpr (by omega), Classical.choose_spec h2⟩)
    obtain ⟨K, hFK⟩ := hex_K
    have hRHS_nn : ∀ w ∈ (Finset.range K).image sq ∪ (Finset.range K).biUnion Zseq,
        0 ≤ ((w : ℝ) - 1)⁻¹ := by
      intro w hw
      have hwW : w ∈ W := by
        rcases Finset.mem_union.mp hw with h1 | h2
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1; exact Or.inl ⟨i, rfl⟩
        · obtain ⟨m, _, hm⟩ := Finset.mem_biUnion.mp h2; exact Or.inr ⟨m, hm⟩
      have : (2 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hW_ge2 w hwW
      exact inv_nonneg.mpr (by linarith)
    have hsq_sum : ∑ w ∈ (Finset.range K).image sq, ((w : ℝ) - 1)⁻¹ ≤ ε / 2 := by
      rw [Finset.sum_image (fun _ _ _ _ h => hsq_inj h)]
      have hcast : ∀ i ∈ Finset.range K,
          ((sq i : ℝ) - 1)⁻¹ = (((M + i : ℕ) : ℝ) ^ 2 - 1)⁻¹ := by
        intro i _; dsimp only [sq]; push_cast; rfl
      rw [Finset.sum_congr rfl hcast]
      exact (erdos124_sum_inv_sq_sub_one_le hM2 K).trans hM_inv
    have hZ_sum : ∑ w ∈ (Finset.range K).biUnion Zseq, ((w : ℝ) - 1)⁻¹ ≤ ε / 2 := by
      have hnnZ : ∀ m ∈ Finset.range K, ∀ w ∈ Zseq m, 0 ≤ ((w : ℝ) - 1)⁻¹ := by
        intro m _ w hw
        have : (2 : ℝ) ≤ (w : ℝ) := by exact_mod_cast (hZ_spec m).1 w hw
        exact inv_nonneg.mpr (by linarith)
      calc ∑ w ∈ (Finset.range K).biUnion Zseq, ((w : ℝ) - 1)⁻¹
          ≤ ∑ m ∈ Finset.range K, ∑ w ∈ Zseq m, ((w : ℝ) - 1)⁻¹ := erdos124_sum_biUnion_le hnnZ
        _ ≤ ∑ m ∈ Finset.range K, ε / 2 ^ (m + 2) :=
            Finset.sum_le_sum fun m _ => (hZ_spec m).2.2.1
        _ = ε * ∑ m ∈ Finset.range K, (1 : ℝ) / 2 ^ (m + 2) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ ε * (1 / 2) := mul_le_mul_of_nonneg_left (erdos124_sum_half_pow_le K) hε.le
        _ = ε / 2 := by ring
    calc ∑ w ∈ F, ((w : ℝ) - 1)⁻¹
        ≤ ∑ w ∈ (Finset.range K).image sq ∪ (Finset.range K).biUnion Zseq, ((w : ℝ) - 1)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hFK fun w hw _ => hRHS_nn w hw
      _ ≤ (∑ w ∈ (Finset.range K).image sq, ((w : ℝ) - 1)⁻¹) +
            (∑ w ∈ (Finset.range K).biUnion Zseq, ((w : ℝ) - 1)⁻¹) :=
          erdos124_sum_union_le fun w hw =>
            hRHS_nn w (Finset.mem_union_left _ (Finset.mem_inter.mp hw).1)
      _ ≤ ε / 2 + ε / 2 := add_le_add hsq_sum hZ_sum
      _ = ε := by ring
  refine ⟨d, hd_mono, hd0, summable_of_sum_le hnn hsum_bound,
    Real.tsum_le_of_sum_le hnn hsum_bound, fun k hk => ?_⟩
  rcases k with _ | m
  · exact absurd rfl hk
  rw [Filter.eventually_atTop]
  refine ⟨Lseq m, fun n hn => ?_⟩
  let f : ℕ → ℕ := fun j => (M + 4 * (m + 1) + j) ^ 2
  have hf_pow : ∀ j : ℕ, (f j) ^ (m + 1) = (M + 4 * (m + 1) + j) ^ (2 * (m + 1)) := fun j => by
    dsimp only [f]
    rw [← pow_mul]
  have hf_disj : ∀ j : ℕ, f j ∉ Zseq m := fun j hj => (hZ_spec m).2.1 (f j) hj _ rfl
  have hf_inj : Function.Injective f := by
    intro j₁ j₂ heq
    dsimp only [f] at heq
    have := erdos124_sq_inj heq
    omega
  have hf_step : ∀ j : ℕ, (f (j + 1)) ^ (m + 1) ≤ 2 * (f j) ^ (m + 1) := fun j => by
    rw [hf_pow (j + 1), hf_pow j,
        show M + 4 * (m + 1) + (j + 1) = (M + 4 * (m + 1) + j) + 1 by omega]
    exact erdos124_pow_succ_le_two_mul (Nat.succ_pos m) (by omega)
  have hbase : ∀ x, Lseq m ≤ x → x ≤ Lseq m + (f 0) ^ (m + 1) →
      ∃ A ⊆ Zseq m, ∑ w ∈ A, w ^ (m + 1) = x := by
    intro x hlo hhi
    rw [hf_pow 0, add_zero] at hhi
    exact (hZ_spec m).2.2.2 x hlo hhi
  have hsum_ge_len : n - Lseq m ≤ ∑ j ∈ Finset.range (n - Lseq m), (f j) ^ (m + 1) := by
    calc n - Lseq m = ∑ _j ∈ Finset.range (n - Lseq m), 1 := by simp
      _ ≤ ∑ j ∈ Finset.range (n - Lseq m), (f j) ^ (m + 1) :=
          Finset.sum_le_sum fun j _ => Nat.pow_pos (by dsimp only [f]; positivity)
  obtain ⟨A, hAsub, hAsum⟩ :=
    erdos124_interval_prop hf_disj hf_inj hf_step hbase (n - Lseq m) n hn (by omega)
  have hA_W : ∀ w ∈ A, w ∈ W := by
    intro w hw
    rcases Finset.mem_union.mp (hAsub hw) with hZ | hI
    · exact Or.inr ⟨m, hZ⟩
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hI
      exact Or.inl ⟨4 * (m + 1) + j, by dsimp only [f, sq]; ring_nf⟩
  have hrange : ∀ w ∈ W, ∃ i : ℕ, d i = w := fun w hw => by
    have hr : Set.range d = W := Nat.range_nth_of_infinite hW_inf
    rw [← hr] at hw
    exact hw
  classical
  let invd : ℕ → ℕ := fun w => if hw : w ∈ W then Classical.choose (hrange w hw) else 0
  have hd_invd : ∀ w ∈ W, d (invd w) = w := fun w hw => by
    dsimp only [invd]
    rw [dif_pos hw]
    exact Classical.choose_spec (hrange w hw)
  have hinvd_inj : Set.InjOn invd (A : Set ℕ) := by
    intro w₁ h1 w₂ h2 heq
    rw [← hd_invd w₁ (hA_W w₁ h1), ← hd_invd w₂ (hA_W w₂ h2), heq]
  refine ⟨A.image invd, fun i => (d i) ^ (m + 1), ?_, ?_⟩
  · intro i _
    exact ⟨{m + 1}, fun j hj => by simp at hj; omega, by simp⟩
  · rw [Finset.sum_image hinvd_inj]
    calc ∑ w ∈ A, (d (invd w)) ^ (m + 1)
        = ∑ w ∈ A, w ^ (m + 1) := Finset.sum_congr rfl fun w hw => by rw [hd_invd w (hA_W w hw)]
      _ = n := hAsum

end OpenProofs.Erdos124
