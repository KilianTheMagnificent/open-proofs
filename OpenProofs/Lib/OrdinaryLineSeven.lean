import OpenProofs.Lib.OrdinaryLineCounting

/-! An integer-coordinate seven-point configuration with three ordinary lines. -/
namespace OpenProofs.Lib.OrdinaryLineCounting
open Finset EuclideanGeometry
open scoped Classical

def ol_det (p q r : ℝ²) : ℝ :=
  (q 0 - p 0) * (r 1 - p 1) - (q 1 - p 1) * (r 0 - p 0)

lemma ol_det_iff {p q r : ℝ²} (hpq : p ≠ q) :
    r ∈ line[ℝ, p, q] ↔ ol_det p q r = 0 := by
  constructor
  · intro hr
    obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hr
    have h0 : t * (q 0 - p 0) + p 0 = r 0 := by
      simpa [AffineMap.lineMap_apply] using congrArg (fun x : ℝ² => x 0) ht
    have h1 : t * (q 1 - p 1) + p 1 = r 1 := by
      simpa [AffineMap.lineMap_apply] using congrArg (fun x : ℝ² => x 1) ht
    unfold ol_det
    rw [← h0, ← h1]
    ring
  · intro hd
    unfold ol_det at hd
    apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
    by_cases h0 : q 0 - p 0 = 0
    · have h1 : q 1 - p 1 ≠ 0 := by
        intro h1
        apply hpq
        ext i
        fin_cases i <;> simp at * <;> linarith
      refine ⟨(r 1 - p 1) / (q 1 - p 1), ?_⟩
      ext i
      fin_cases i <;> simp [AffineMap.lineMap_apply] <;> field_simp <;> nlinarith
    · refine ⟨(r 0 - p 0) / (q 0 - p 0), ?_⟩
      ext i
      fin_cases i <;> simp [AffineMap.lineMap_apply] <;> field_simp <;> nlinarith

def ol_realPoint (p : ℤ × ℤ) : ℝ² := !₂[(p.1 : ℝ), (p.2 : ℝ)]
def ol_zdet (p q r : ℤ × ℤ) : ℤ :=
  (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)

lemma ol_realPoint_injective : Function.Injective ol_realPoint := by
  intro p q he
  apply Prod.ext
  · have h := congrArg (fun x : ℝ² => x 0) he
    simpa [ol_realPoint] using h
  · have h := congrArg (fun x : ℝ² => x 1) he
    simpa [ol_realPoint] using h

lemma ol_int_line {p q r : ℤ × ℤ} (hpq : p ≠ q) :
    ol_realPoint r ∈ line[ℝ, ol_realPoint p, ol_realPoint q] ↔ ol_zdet p q r = 0 := by
  rw [ol_det_iff (ol_realPoint_injective.ne hpq)]
  change (q.1 - p.1 : ℝ) * (r.2 - p.2 : ℝ) - (q.2 - p.2 : ℝ) * (r.1 - p.1 : ℝ) = 0 ↔ _
  unfold ol_zdet
  constructor <;> intro h <;> exact_mod_cast h

def ol_zseven : Fin 7 → ℤ × ℤ := ![(0,0), (6,0), (0,6), (3,0), (0,3), (3,3), (2,2)]
def ol_pseven (i : Fin 7) : ℝ² := ol_realPoint (ol_zseven i)
noncomputable def ol_seven : Finset ℝ² := univ.image ol_pseven

lemma ol_zseven_injective : Function.Injective ol_zseven := by decide
lemma ol_pseven_injective : Function.Injective ol_pseven :=
  ol_realPoint_injective.comp ol_zseven_injective
lemma ol_seven_card : ol_seven.card = 7 := by
  rw [ol_seven, card_image_of_injective _ ol_pseven_injective]
  decide
lemma ol_seven_mem (i : Fin 7) : ol_pseven i ∈ ol_seven := mem_image.mpr ⟨i, mem_univ _, rfl⟩

lemma ol_seven_hits {i j : Fin 7} (hij : i ≠ j) :
    ol_hits ol_seven line[ℝ, ol_pseven i, ol_pseven j] =
      (univ.filter (fun k => ol_zdet (ol_zseven i) (ol_zseven j) (ol_zseven k) = 0)).image ol_pseven := by
  ext p
  simp only [ol_hits, mem_filter, ol_seven, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨⟨k, rfl⟩, hk⟩
    exact ⟨k, (ol_int_line (ol_zseven_injective.ne hij)).mp hk, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨⟨k, rfl⟩, (ol_int_line (ol_zseven_injective.ne hij)).mpr hk⟩

lemma ol_seven_pair_certificate : ∀ i j : Fin 7, i ≠ j →
    (univ.filter (fun k => ol_zdet (ol_zseven i) (ol_zseven j) (ol_zseven k) = 0)).card = 2 →
    (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3) ∨ (i = 3 ∧ j = 5) ∨
      (i = 5 ∧ j = 3) ∨ (i = 4 ∧ j = 5) ∨ (i = 5 ∧ j = 4) := by decide

lemma ol_seven_noncollinear : ¬ Collinear ℝ (ol_seven : Set ℝ²) := by
  intro h
  have hp := h.mem_affineSpan_of_mem_of_ne (ol_seven_mem 0) (ol_seven_mem 1) (ol_seven_mem 2)
    (ol_pseven_injective.ne (by decide : (0 : Fin 7) ≠ 1))
  have hd := (ol_int_line (ol_zseven_injective.ne (by decide : (0 : Fin 7) ≠ 1))).mp hp
  change (36 : ℤ) = 0 at hd
  norm_num at hd

lemma ol_seven_ordinary_le : (ordinaryLines ol_seven).card ≤ 3 := by
  have hs : ordinaryLines ol_seven ⊆
      {line[ℝ, ol_pseven 3, ol_pseven 4], line[ℝ, ol_pseven 3, ol_pseven 5],
        line[ℝ, ol_pseven 4, ol_pseven 5]} := by
    intro L hL
    obtain ⟨⟨a, ha, b, hb, hab, he⟩, hc⟩ := mem_ordinaryLines.mp hL
    obtain ⟨i, _, rfl⟩ := mem_image.mp ha
    obtain ⟨j, _, rfl⟩ := mem_image.mp hb
    have hij : i ≠ j := by intro he; subst j; exact hab rfl
    subst L
    change (ol_hits ol_seven line[ℝ, ol_pseven i, ol_pseven j]).card = 2 at hc
    rw [ol_seven_hits hij, card_image_of_injective _ ol_pseven_injective] at hc
    rcases ol_seven_pair_certificate i j hij hc with h | h | h | h | h | h <;>
      rcases h with ⟨rfl, rfl⟩ <;> simp [AffineSubspace.affineSpan_pair_comm]
  exact (card_le_card hs).trans card_le_three

lemma ol_f_seven : Erdos210.f 7 = 3 := by
  apply le_antisymm
  · exact (Erdos210.f_le ol_seven_card ol_seven_noncollinear).trans ol_seven_ordinary_le
  · obtain ⟨s, hs, hnc, he⟩ := Erdos210.f_attained (by decide : 3 ≤ 7)
    rw [← he]
    exact ol_seven_lower hs hnc

end OpenProofs.Lib.OrdinaryLineCounting
