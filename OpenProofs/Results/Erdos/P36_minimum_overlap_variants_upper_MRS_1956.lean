import FormalConjectures.ErdosProblems.«36»

/-!
# `Erdos36.minimum_overlap.variants.upper.MRS_1956`

Upstream: `Erdos36.minimum_overlap.variants.upper.MRS_1956` (category research solved), `FormalConjectures/ErdosProblems/36.lean` line 332.
Proof idea: Start from the explicit balanced partition `(mrsA0, mrsB0)` of `{0, ..., 29}` of size
15 each, whose overlap is at most 6 at every integer shift (verified by kernel `decide`). For any
`n ≥ 15`, write `n = 15 * q + r` with `q = n / 15 ≥ 1` and `r = n % 15 < 15`, blow up each element
`i` of `mrsA0` and `mrsB0` into the block `{i * q + 1, ..., (i + 1) * q}`, and distribute the
remaining `2 * r` integers `{30 * q + 1, ..., 2 * n}` evenly between the two parts. Euclidean
division of any shift `k` by `q` splits the main-part overlap into two shifts of `(mrsA0, mrsB0)`
with complementary weights summing to `q`, giving `Overlap A B k ≤ 6 * q + 2 * r ≤ 6 * q + 30`.
Thus `M n ≤ 6 * (n / 15) + 30`, so `MinOverlapQuotient n ≤ 2 / 5 + 30 / n` for all `n ≥ 15`,
yielding `atTop.limsup MinOverlapQuotient ≤ 2 / 5`.
-/

open scoped Topology
open Filter
open Erdos36

namespace OpenProofs.Erdos36

private def mrsA0 : Finset ℤ :=
  {4, 7, 8, 9, 10, 12, 14, 15, 16, 17, 18, 19, 21, 22, 25}

private def mrsB0 : Finset ℤ :=
  {0, 1, 2, 3, 5, 6, 11, 13, 20, 23, 24, 26, 27, 28, 29}

private lemma mrsA0_disjoint_mrsB0 : Disjoint mrsA0 mrsB0 := by decide

private lemma mrsA0_union_mrsB0 : mrsA0 ∪ mrsB0 = Finset.Ico (0 : ℤ) 30 := by decide

private lemma mrsA0_card : mrsA0.card = 15 := by decide

private lemma mrsB0_card : mrsB0.card = 15 := by decide

private lemma mrsA0_subset_Ico : mrsA0 ⊆ Finset.Ico (0 : ℤ) 30 := by decide

private lemma mrsB0_subset_Ico : mrsB0 ⊆ Finset.Ico (0 : ℤ) 30 := by decide

private lemma mrs_base_filter_le :
    ∀ d ∈ Finset.Icc (-29 : ℤ) 29, (mrsA0.filter (fun a => a - d ∈ mrsB0)).card ≤ 6 := by
  decide

private lemma mrs_overlap_eq_card_filter (A B : Finset ℤ) (d : ℤ) :
    Overlap A B d = (A.filter (fun a => a - d ∈ B)).card := by
  change ((A.product B).filter (fun (a, b) => a - b = d)).card =
    (A.filter (fun a => a - d ∈ B)).card
  refine Finset.card_bij (fun (p : ℤ × ℤ) _ => p.1) ?_ ?_ ?_
  · intro p hp
    rcases p with ⟨a, b⟩
    obtain ⟨hab, heq⟩ := Finset.mem_filter.mp hp
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
    simp only at heq
    refine Finset.mem_filter.mpr ⟨ha, ?_⟩
    have hsub : a - d = b := by omega
    rw [hsub]
    exact hb
  · intro p hp q hq hfst
    rcases p with ⟨pa, pb⟩
    rcases q with ⟨qa, qb⟩
    obtain ⟨-, hpk⟩ := Finset.mem_filter.mp hp
    obtain ⟨-, hqk⟩ := Finset.mem_filter.mp hq
    simp only at hpk hqk hfst
    exact Prod.ext hfst (by omega)
  · intro a ha
    obtain ⟨haA, haB⟩ := Finset.mem_filter.mp ha
    refine ⟨(a, a - d), ?_, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨haA, haB⟩, ?_⟩
    simp

private lemma mrs_base_overlap_le (d : ℤ) : Overlap mrsA0 mrsB0 d ≤ 6 := by
  rw [mrs_overlap_eq_card_filter]
  by_cases hd : d ∈ Finset.Icc (-29 : ℤ) 29
  · exact mrs_base_filter_le d hd
  · have hempty : mrsA0.filter (fun a => a - d ∈ mrsB0) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro a ha hsub
      have ha' := Finset.mem_Ico.mp (mrsA0_subset_Ico ha)
      have hb' := Finset.mem_Ico.mp (mrsB0_subset_Ico hsub)
      exact hd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    rw [hempty, Finset.card_empty]
    omega

private def mrsBlowup (S : Finset ℤ) (q : ℕ) : Finset ℤ :=
  (S ×ˢ Finset.Ico (0 : ℤ) (q : ℤ)).image (fun p => p.1 * (q : ℤ) + p.2 + 1)

private lemma mrs_encode_inj {q : ℕ} {i₁ i₂ u₁ u₂ : ℤ}
    (hu₁ : 0 ≤ u₁ ∧ u₁ < (q : ℤ)) (hu₂ : 0 ≤ u₂ ∧ u₂ < (q : ℤ))
    (heq : i₁ * (q : ℤ) + u₁ + 1 = i₂ * (q : ℤ) + u₂ + 1) :
    i₁ = i₂ ∧ u₁ = u₂ := by
  have hi : i₁ = i₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : i₁ + 1 ≤ i₂ := by omega
      nlinarith
    · have : i₂ + 1 ≤ i₁ := by omega
      nlinarith
  exact ⟨hi, by subst hi; linarith⟩

private lemma mrs_card_blowup (S : Finset ℤ) (q : ℕ) :
    (mrsBlowup S q).card = S.card * q := by
  rw [mrsBlowup, Finset.card_image_of_injOn]
  · rw [Finset.card_product, Int.card_Ico]
    simp
  · intro p₁ hp₁ p₂ hp₂ heq
    rcases p₁ with ⟨i₁, u₁⟩
    rcases p₂ with ⟨i₂, u₂⟩
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_Ico] at hp₁ hp₂
    have h := mrs_encode_inj hp₁.2 hp₂.2 heq
    exact Prod.ext h.1 h.2

private lemma mrs_disjoint_blowup {S T : Finset ℤ} {q : ℕ}
    (hdisj : Disjoint S T) : Disjoint (mrsBlowup S q) (mrsBlowup T q) := by
  rw [Finset.disjoint_left]
  intro x hxS hxT
  rw [mrsBlowup, Finset.mem_image] at hxS hxT
  rcases hxS with ⟨⟨i₁, u₁⟩, h₁, rfl⟩
  rcases hxT with ⟨⟨i₂, u₂⟩, h₂, heq⟩
  rw [Finset.mem_product, Finset.mem_Ico] at h₁ h₂
  have h := mrs_encode_inj h₂.2 h₁.2 heq
  exact Finset.disjoint_left.mp hdisj h₁.1 (h.1 ▸ h₂.1)

private lemma mrs_blowup_union (S T : Finset ℤ) (q : ℕ) :
    mrsBlowup (S ∪ T) q = mrsBlowup S q ∪ mrsBlowup T q := by
  ext x
  simp only [mrsBlowup, Finset.mem_image, Finset.mem_product, Finset.mem_union, Prod.exists]
  constructor
  · rintro ⟨i, u, ⟨hi | hi, hu⟩, rfl⟩
    · exact Or.inl ⟨i, u, ⟨hi, hu⟩, rfl⟩
    · exact Or.inr ⟨i, u, ⟨hi, hu⟩, rfl⟩
  · rintro (⟨i, u, ⟨hi, hu⟩, rfl⟩ | ⟨i, u, ⟨hi, hu⟩, rfl⟩)
    · exact ⟨i, u, ⟨Or.inl hi, hu⟩, rfl⟩
    · exact ⟨i, u, ⟨Or.inr hi, hu⟩, rfl⟩

private lemma mrs_blowup_Ico {q : ℕ} (hq : 0 < q) (m : ℕ) :
    mrsBlowup (Finset.Ico (0 : ℤ) (m : ℤ)) q = Finset.Icc (1 : ℤ) ((m : ℤ) * (q : ℤ)) := by
  have hq_pos : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
  ext x
  simp only [mrsBlowup, Finset.mem_image, Finset.mem_product, Finset.mem_Ico, Finset.mem_Icc,
    Prod.exists]
  constructor
  · rintro ⟨i, u, ⟨⟨hi0, him⟩, ⟨hu0, huq⟩⟩, rfl⟩
    have hi1 : i + 1 ≤ (m : ℤ) := by omega
    have hu1 : u + 1 ≤ (q : ℤ) := by omega
    exact ⟨by nlinarith, by nlinarith⟩
  · rintro ⟨hx1, hxm⟩
    refine ⟨(x - 1) / (q : ℤ), (x - 1) % (q : ℤ), ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩
    · exact Int.ediv_nonneg (by omega) (by omega)
    · have hdiv := Int.mul_ediv_add_emod (x - 1) (q : ℤ)
      have hmod := Int.emod_nonneg (x - 1) (by omega : (q : ℤ) ≠ 0)
      nlinarith
    · exact Int.emod_nonneg (x - 1) (by omega)
    · exact Int.emod_lt_of_pos (x - 1) hq_pos
    · have hdiv := Int.mul_ediv_add_emod (x - 1) (q : ℤ)
      linarith

private lemma mrs_overlap_union_le (A₁ A₂ B₁ B₂ : Finset ℤ) (k : ℤ) :
    Overlap (A₁ ∪ A₂) (B₁ ∪ B₂) k ≤ Overlap A₁ B₁ k + A₂.card + B₂.card := by
  rw [mrs_overlap_eq_card_filter, mrs_overlap_eq_card_filter]
  have hsub :
      (A₁ ∪ A₂).filter (fun a => a - k ∈ B₁ ∪ B₂) ⊆
        (A₁.filter (fun a => a - k ∈ B₁)) ∪ A₂ ∪ B₂.image (fun b => b + k) := by
    intro a ha
    obtain ⟨haA, haB⟩ := Finset.mem_filter.mp ha
    rw [Finset.mem_union] at haA haB
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_image]
    rcases haA with ha₁ | ha₂
    · rcases haB with hb₁ | hb₂
      · exact Or.inl (Or.inl ⟨ha₁, hb₁⟩)
      · exact Or.inr ⟨a - k, hb₂, by omega⟩
    · exact Or.inl (Or.inr ha₂)
  calc
    ((A₁ ∪ A₂).filter (fun a => a - k ∈ B₁ ∪ B₂)).card
        ≤ ((A₁.filter (fun a => a - k ∈ B₁)) ∪ A₂ ∪ B₂.image (fun b => b + k)).card :=
          Finset.card_le_card hsub
    _ ≤ ((A₁.filter (fun a => a - k ∈ B₁)) ∪ A₂).card + (B₂.image (fun b => b + k)).card :=
          Finset.card_union_le _ _
    _ ≤ (A₁.filter (fun a => a - k ∈ B₁)).card + A₂.card + B₂.card := by
          have h1 := Finset.card_union_le (A₁.filter (fun a => a - k ∈ B₁)) A₂
          have h2 := Finset.card_image_le (s := B₂) (f := fun b => b + k)
          omega

private lemma mrs_overlap_blowup_le (A₀ B₀ : Finset ℤ) {q C : ℕ} (hq : 0 < q)
    (hC : ∀ d : ℤ, Overlap A₀ B₀ d ≤ C) (k : ℤ) :
    Overlap (mrsBlowup A₀ q) (mrsBlowup B₀ q) k ≤ C * q := by
  have hq_pos : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
  set d : ℤ := k / (q : ℤ)
  set s : ℤ := k % (q : ℤ)
  have hs0 : 0 ≤ s := Int.emod_nonneg k (by omega)
  have hsq : s < (q : ℤ) := Int.emod_lt_of_pos k hq_pos
  have hk : (q : ℤ) * d + s = k := Int.mul_ediv_add_emod k (q : ℤ)
  let E₁ : Finset (ℤ × ℤ) := (A₀.product B₀).filter (fun (i, j) => i - j = d)
  let E₂ : Finset (ℤ × ℤ) := (A₀.product B₀).filter (fun (i, j) => i - j = d + 1)
  let f₁ : (ℤ × ℤ) × ℤ → ℤ × ℤ :=
    fun x => (x.1.1 * (q : ℤ) + (x.2 + s) + 1, x.1.2 * (q : ℤ) + x.2 + 1)
  let f₂ : (ℤ × ℤ) × ℤ → ℤ × ℤ :=
    fun x => (x.1.1 * (q : ℤ) + x.2 + 1, x.1.2 * (q : ℤ) + (x.2 + (q : ℤ) - s) + 1)
  have hsub :
      ((mrsBlowup A₀ q).product (mrsBlowup B₀ q)).filter (fun (a, b) => a - b = k) ⊆
        (E₁ ×ˢ Finset.Ico (0 : ℤ) ((q : ℤ) - s)).image f₁ ∪
          (E₂ ×ˢ Finset.Ico (0 : ℤ) s).image f₂ := by
    intro p hp
    rcases p with ⟨a, b⟩
    obtain ⟨hab, hdiff⟩ := Finset.mem_filter.mp hp
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
    simp only at hdiff
    rw [mrsBlowup, Finset.mem_image] at ha hb
    rcases ha with ⟨⟨i, u⟩, hiu, rfl⟩
    rcases hb with ⟨⟨j, v⟩, hjv, rfl⟩
    rw [Finset.mem_product, Finset.mem_Ico] at hiu hjv
    rw [Finset.mem_union]
    by_cases hvu : v ≤ u
    · left
      have hij : i - j = d := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : i - j + 1 ≤ d := by omega
          nlinarith
        · have : d + 1 ≤ i - j := by omega
          nlinarith
      have huv : u = v + s := by nlinarith
      refine Finset.mem_image.mpr ⟨((i, j), v), ?_, ?_⟩
      · refine Finset.mem_product.mpr ⟨?_, Finset.mem_Ico.mpr ⟨hjv.2.1, by omega⟩⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hiu.1, hjv.1⟩, hij⟩
      · simp only [f₁, huv]
    · right
      have hij : i - j = d + 1 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : i - j ≤ d := by omega
          nlinarith
        · have : d + 2 ≤ i - j := by omega
          nlinarith
      have huv : v = u + (q : ℤ) - s := by nlinarith
      refine Finset.mem_image.mpr ⟨((i, j), u), ?_, ?_⟩
      · refine Finset.mem_product.mpr ⟨?_, Finset.mem_Ico.mpr ⟨hiu.2.1, by omega⟩⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hiu.1, hjv.1⟩, hij⟩
      · simp only [f₂, huv]
  change (((mrsBlowup A₀ q).product (mrsBlowup B₀ q)).filter (fun (a, b) => a - b = k)).card ≤
    C * q
  have hE₁ : E₁.card ≤ C := hC d
  have hE₂ : E₂.card ≤ C := hC (d + 1)
  calc
    (((mrsBlowup A₀ q).product (mrsBlowup B₀ q)).filter (fun (a, b) => a - b = k)).card
        ≤ ((E₁ ×ˢ Finset.Ico (0 : ℤ) ((q : ℤ) - s)).image f₁ ∪
            (E₂ ×ˢ Finset.Ico (0 : ℤ) s).image f₂).card := Finset.card_le_card hsub
    _ ≤ ((E₁ ×ˢ Finset.Ico (0 : ℤ) ((q : ℤ) - s)).image f₁).card +
          ((E₂ ×ˢ Finset.Ico (0 : ℤ) s).image f₂).card := Finset.card_union_le _ _
    _ ≤ (E₁ ×ˢ Finset.Ico (0 : ℤ) ((q : ℤ) - s)).card +
          (E₂ ×ˢ Finset.Ico (0 : ℤ) s).card :=
          Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ = E₁.card * ((q : ℤ) - s - 0).toNat + E₂.card * (s - 0).toNat := by
          rw [Finset.card_product, Finset.card_product, Int.card_Ico, Int.card_Ico]
    _ ≤ C * ((q : ℤ) - s - 0).toNat + C * (s - 0).toNat :=
          Nat.add_le_add (Nat.mul_le_mul_right _ hE₁) (Nat.mul_le_mul_right _ hE₂)
    _ = C * (((q : ℤ) - s - 0).toNat + (s - 0).toNat) := by rw [← Nat.mul_add]
    _ = C * q := by
          congr 1
          omega

private lemma mrs_M_le {n : ℕ} (hn : 15 ≤ n) : M n ≤ 6 * (n / 15) + 30 := by
  set q : ℕ := n / 15
  set r : ℕ := n % 15
  have hq : 0 < q := by omega
  have hr : r < 15 := by omega
  have hqr : 15 * q + r = n := by omega
  let A_main : Finset ℤ := mrsBlowup mrsA0 q
  let B_main : Finset ℤ := mrsBlowup mrsB0 q
  let A_rem : Finset ℤ := Finset.Icc (30 * (q : ℤ) + 1) (30 * (q : ℤ) + (r : ℤ))
  let B_rem : Finset ℤ := Finset.Icc (30 * (q : ℤ) + (r : ℤ) + 1) (2 * (n : ℤ))
  let A : Finset ℤ := A_main ∪ A_rem
  let B : Finset ℤ := B_main ∪ B_rem
  have hmain_union : A_main ∪ B_main = Finset.Icc (1 : ℤ) (30 * (q : ℤ)) := by
    dsimp only [A_main, B_main]
    rw [← mrs_blowup_union, mrsA0_union_mrsB0]
    simpa [Nat.cast_ofNat] using mrs_blowup_Ico hq 30
  have hA_main_sub : ∀ x ∈ A_main, 1 ≤ x ∧ x ≤ 30 * (q : ℤ) := by
    intro x hx
    have hx' : x ∈ Finset.Icc (1 : ℤ) (30 * (q : ℤ)) := by
      rw [← hmain_union]
      exact Finset.mem_union_left B_main hx
    exact Finset.mem_Icc.mp hx'
  have hB_main_sub : ∀ x ∈ B_main, 1 ≤ x ∧ x ≤ 30 * (q : ℤ) := by
    intro x hx
    have hx' : x ∈ Finset.Icc (1 : ℤ) (30 * (q : ℤ)) := by
      rw [← hmain_union]
      exact Finset.mem_union_right A_main hx
    exact Finset.mem_Icc.mp hx'
  have hdisj_AB_main : Disjoint A_main B_main := mrs_disjoint_blowup mrsA0_disjoint_mrsB0
  have hdisj_Am_Ar : Disjoint A_main A_rem := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have h1 := hA_main_sub x hx1
    have h2 := Finset.mem_Icc.mp hx2
    omega
  have hdisj_Am_Br : Disjoint A_main B_rem := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have h1 := hA_main_sub x hx1
    have h2 := Finset.mem_Icc.mp hx2
    omega
  have hdisj_Bm_Ar : Disjoint B_main A_rem := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have h1 := hB_main_sub x hx1
    have h2 := Finset.mem_Icc.mp hx2
    omega
  have hdisj_Bm_Br : Disjoint B_main B_rem := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have h1 := hB_main_sub x hx1
    have h2 := Finset.mem_Icc.mp hx2
    omega
  have hdisj_Ar_Br : Disjoint A_rem B_rem := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have h1 := Finset.mem_Icc.mp hx1
    have h2 := Finset.mem_Icc.mp hx2
    omega
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
    exact ⟨⟨hdisj_AB_main, hdisj_Am_Br⟩, ⟨hdisj_Bm_Ar.symm, hdisj_Ar_Br⟩⟩
  have hunion : A ∪ B = Finset.Icc (1 : ℤ) (2 * (n : ℤ)) := by
    have hrew : A ∪ B = (A_main ∪ B_main) ∪ (A_rem ∪ B_rem) := by
      dsimp only [A, B]
      ext x
      simp only [Finset.mem_union]
      tauto
    rw [hrew, hmain_union]
    ext x
    simp only [Finset.mem_union, Finset.mem_Icc, A_rem, B_rem]
    omega
  have hAr_card : A_rem.card = r := by
    dsimp only [A_rem]
    rw [Int.card_Icc]
    omega
  have hBr_card : B_rem.card = r := by
    dsimp only [B_rem]
    rw [Int.card_Icc]
    omega
  have hcard : A.card = B.card := by
    have hAcard : A.card = 15 * q + r := by
      dsimp only [A]
      rw [Finset.card_union_of_disjoint hdisj_Am_Ar, mrs_card_blowup mrsA0 q, mrsA0_card, hAr_card]
    have hBcard : B.card = 15 * q + r := by
      dsimp only [B]
      rw [Finset.card_union_of_disjoint hdisj_Bm_Br, mrs_card_blowup mrsB0 q, mrsB0_card, hBr_card]
    omega
  have hmax : MaxOverlap A B ≤ 6 * q + 30 := by
    change iSup (Overlap A B) ≤ 6 * q + 30
    refine ciSup_le fun k => ?_
    have h1 : Overlap A B k ≤ Overlap A_main B_main k + A_rem.card + B_rem.card :=
      mrs_overlap_union_le A_main A_rem B_main B_rem k
    have h2 : Overlap A_main B_main k ≤ 6 * q :=
      mrs_overlap_blowup_le mrsA0 mrsB0 hq mrs_base_overlap_le k
    omega
  have hM_le : M n ≤ MaxOverlap A B := by
    change sInf {MaxOverlap X Y | (X : Finset ℤ) (Y : Finset ℤ)
      (_disjoint : Disjoint X Y)
      (_union : X ∪ Y = Finset.Icc (1 : ℤ) (2 * (n : ℤ)))
      (_same_card : X.card = Y.card)} ≤ MaxOverlap A B
    exact Nat.sInf_le ⟨A, B, hdisj, hunion, hcard, rfl⟩
  exact le_trans hM_le hmax

private lemma mrs_quotient_nonneg (n : ℕ) : (0 : ℝ) ≤ MinOverlapQuotient n := by
  change (0 : ℝ) ≤ (M n : ℝ) / (n : ℝ)
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

private lemma mrs_quotient_le {n : ℕ} (hn : 15 ≤ n) :
    MinOverlapQuotient n ≤ (2 : ℝ) / 5 + (30 : ℝ) / (n : ℝ) := by
  change (M n : ℝ) / (n : ℝ) ≤ (2 : ℝ) / 5 + (30 : ℝ) / (n : ℝ)
  have hM : M n ≤ 6 * (n / 15) + 30 := mrs_M_le hn
  have hdiv : 15 * (n / 15) ≤ n := Nat.mul_div_le n 15
  have hM_real : (M n : ℝ) ≤ (2 : ℝ) / 5 * (n : ℝ) + 30 := by
    have h1 : (M n : ℝ) ≤ 6 * ((n / 15 : ℕ) : ℝ) + 30 := by exact_mod_cast hM
    have h2 : 15 * ((n / 15 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hdiv
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  rw [div_le_iff₀ hn_pos]
  have hmul : ((2 : ℝ) / 5 + (30 : ℝ) / (n : ℝ)) * (n : ℝ) = (2 : ℝ) / 5 * (n : ℝ) + 30 := by
    field_simp
  linarith

theorem minimum_overlap.variants.upper.MRS_1956 :
    atTop.limsup MinOverlapQuotient ≤ (2 : ℝ) / 5 := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  refine Filter.limsup_le_of_le ?_ ?_
  · refine Filter.IsBoundedUnder.isCoboundedUnder_le ?_
    exact ⟨0, Filter.eventually_map.mpr (Filter.Eventually.of_forall mrs_quotient_nonneg)⟩
  · obtain ⟨N, hN⟩ := exists_nat_gt ((30 : ℝ) / ε)
    refine Filter.eventually_atTop.mpr ⟨max 15 N, fun n hn => ?_⟩
    have hn15 : 15 ≤ n := le_trans (le_max_left 15 N) hn
    have hnN : N ≤ n := le_trans (le_max_right 15 N) hn
    have hq := mrs_quotient_le hn15
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hN_le : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnN
    have h30_lt : (30 : ℝ) / ε < (n : ℝ) := lt_of_lt_of_le hN hN_le
    have h30_div : (30 : ℝ) / (n : ℝ) < ε := by
      rw [div_lt_iff₀ hn_pos]
      have h' : (30 : ℝ) < (n : ℝ) * ε := by
        rwa [div_lt_iff₀ hε] at h30_lt
      linarith
    linarith

end OpenProofs.Erdos36
