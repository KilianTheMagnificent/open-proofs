import FormalConjectures.Wikipedia.DedekindNumber
import Mathlib.Combinatorics.Colex

/-!
# Dedekind numbers and the Kisielewicz formula

Upstream: `DedekindNumber.M_eq_kisielewiczFormula`.

Proof idea: binary masks encode subsets and then families of subsets bijectively.
Each inner product detects containment, so each full summand is one exactly for
an antichain and zero otherwise. Summing counts all antichains, which the existing
monotone-function equivalence identifies with the Dedekind number. The inclusive
last index contributes one because its mask bit is outside the bounded width.
-/

open Finset
open DedekindNumber
open scoped Classical

namespace OpenProofs.DedekindNumber

theorem op_kis_bit_factor (a b : Bool) :
    1 - a.toNat + a.toNat * b.toNat = if a ≤ b then 1 else 0 := by
  cases a <;> cases b <;> decide

theorem op_kis_inner_product (i j : ℕ) :
    (∏ m ∈ range (i.log2 + 1),
      (1 - (i.testBit m).toNat + (i.testBit m).toNat * (j.testBit m).toNat)) =
    if ∀ m ∈ range (i.log2 + 1), i.testBit m ≤ j.testBit m then 1 else 0 := by
  simp_rw [op_kis_bit_factor]
  by_cases h : ∀ m ∈ range (i.log2 + 1), i.testBit m ≤ j.testBit m
  · rw [if_pos h]
    apply Finset.prod_eq_one
    intro m hm
    exact if_pos (h m hm)
  · rw [if_neg h]
    push Not at h
    obtain ⟨m, hm, hbad⟩ := h
    exact Finset.prod_eq_zero hm (if_neg (not_le_of_gt hbad))

theorem op_kis_last_index (n k : ℕ) (hk : k < 2 ^ (2 ^ n)) :
    (∏ i ∈ range (2 ^ n),
      (1 - (k.testBit i).toNat * (k.testBit (2 ^ n)).toNat *
        ∏ m ∈ range (i.log2 + 1),
          (1 - (i.testBit m).toNat + (i.testBit m).toNat *
            ((2 ^ n).testBit m).toNat))) = 1 := by
  have hb : k.testBit (2 ^ n) = false := Nat.testBit_lt_two_pow hk
  simp [hb]

theorem op_kis_mem_bit_encoding (n i : ℕ) :
    i ∈ Finset.equivBitIndices n ↔ n.testBit i = true := by
  simp [Finset.equivBitIndices, Nat.mem_bitIndices]

theorem op_kis_bit_above_log (i m : ℕ) (hm : i.log2 + 1 ≤ m) :
    i.testBit m = false := by
  apply Nat.testBit_lt_two_pow
  exact lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_of_le (by decide) hm)

theorem op_kis_inner_condition (i j : ℕ) :
    (∀ m ∈ range (i.log2 + 1), i.testBit m ≤ j.testBit m) ↔
    Finset.equivBitIndices i ⊆ Finset.equivBitIndices j := by
  constructor
  · intro h m hm
    rw [op_kis_mem_bit_encoding] at hm ⊢
    by_cases hsmall : m < i.log2 + 1
    · exact (Bool.le_iff_imp.mp (h m (mem_range.mpr hsmall))) hm
    · have hf := op_kis_bit_above_log i m (by omega)
      simp_all
  · intro h m _
    apply Bool.le_iff_imp.mpr
    intro hi
    exact (op_kis_mem_bit_encoding j m).mp (h ((op_kis_mem_bit_encoding i m).mpr hi))

theorem op_kis_inner_indicator (i j : ℕ) :
    (∏ m ∈ range (i.log2 + 1),
      (1 - (i.testBit m).toNat + (i.testBit m).toNat * (j.testBit m).toNat)) =
    if Finset.equivBitIndices i ⊆ Finset.equivBitIndices j then 1 else 0 := by
  rw [op_kis_inner_product, op_kis_inner_condition]
  split_ifs <;> rfl

noncomputable def op_kis_decode (n k : ℕ) : Finset (Fin n) :=
  univ.filter (fun i => k.testBit i.val = true)

theorem op_kis_mem_decode (n k : ℕ) (i : Fin n) :
    i ∈ op_kis_decode n k ↔ k.testBit i.val = true := by
  simp [op_kis_decode]

theorem op_kis_bit_above_width {n k m : ℕ} (hk : k < 2 ^ n) (hm : n ≤ m) :
    k.testBit m = false := by
  exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hk (Nat.pow_le_pow_of_le (by decide) hm))

theorem op_kis_decode_injective (n : ℕ) :
    Function.Injective (fun k : Fin (2 ^ n) => op_kis_decode n k.val) := by
  intro a b hab
  change op_kis_decode n a.val = op_kis_decode n b.val at hab
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro m
  by_cases hm : m < n
  · have he : a.val.testBit m = true ↔ b.val.testBit m = true := by
      simpa only [op_kis_mem_decode] using
        (show (⟨m, hm⟩ : Fin n) ∈ op_kis_decode n a.val ↔
          (⟨m, hm⟩ : Fin n) ∈ op_kis_decode n b.val from by rw [hab])
    cases ha : a.val.testBit m <;> cases hb : b.val.testBit m <;> simp_all
  · rw [op_kis_bit_above_width a.isLt (by omega),
      op_kis_bit_above_width b.isLt (by omega)]

noncomputable def op_kis_decodeEquiv (n : ℕ) : Fin (2 ^ n) ≃ Finset (Fin n) :=
  Equiv.ofBijective (fun k => op_kis_decode n k.val)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨op_kis_decode_injective n, by simp⟩)

theorem op_kis_decode_subset {n : ℕ} (i j : Fin (2 ^ n)) :
    op_kis_decode n i.val ⊆ op_kis_decode n j.val ↔
    Finset.equivBitIndices i.val ⊆ Finset.equivBitIndices j.val := by
  constructor
  · intro h m hm
    rw [op_kis_mem_bit_encoding] at hm ⊢
    by_cases hmn : m < n
    · exact (op_kis_mem_decode n j.val ⟨m, hmn⟩).mp
        (h ((op_kis_mem_decode n i.val ⟨m, hmn⟩).mpr hm))
    · have hf := op_kis_bit_above_width i.isLt (Nat.le_of_not_gt hmn)
      simp_all
  · intro h m hm
    rw [op_kis_mem_decode] at hm ⊢
    exact (op_kis_mem_bit_encoding j.val m.val).mp
      (h ((op_kis_mem_bit_encoding i.val m.val).mpr hm))

theorem op_kis_code_mono {i j : ℕ}
    (h : Finset.equivBitIndices i ⊆ Finset.equivBitIndices j) : i ≤ j := by
  change i.bitIndices.toFinset ⊆ j.bitIndices.toFinset at h
  have hs : (∑ m ∈ i.bitIndices.toFinset, 2 ^ m) ≤
      ∑ m ∈ j.bitIndices.toFinset, 2 ^ m :=
    Finset.sum_le_sum_of_subset_of_nonneg h (by intros; exact Nat.zero_le _)
  simpa only [Finset.sum_toFinset_bitIndices_two_pow] using hs

noncomputable def op_kis_familyEquiv (n : ℕ) :
    Fin (2 ^ (2 ^ n)) ≃ Finset (Finset (Fin n)) :=
  (op_kis_decodeEquiv (2 ^ n)).trans (op_kis_decodeEquiv n).finsetCongr

theorem op_kis_mem_family (n : ℕ) (k : Fin (2 ^ (2 ^ n))) (s : Finset (Fin n)) :
    s ∈ op_kis_familyEquiv n k ↔
    ∃ i : Fin (2 ^ n), k.val.testBit i.val = true ∧ op_kis_decode n i.val = s := by
  change s ∈ (op_kis_decode (2 ^ n) k.val).map (op_kis_decodeEquiv n).toEmbedding ↔ _
  rw [Finset.mem_map]
  change (∃ i : Fin (2 ^ n), i ∈ op_kis_decode (2 ^ n) k.val ∧
    op_kis_decode n i.val = s) ↔ _
  simp only [op_kis_mem_decode]

theorem op_kis_family_antichain (n : ℕ) (k : Fin (2 ^ (2 ^ n))) :
    DedekindNumber.IsSperner (op_kis_familyEquiv n k) ↔
    ∀ i j : Fin (2 ^ n), k.val.testBit i.val = true → k.val.testBit j.val = true →
      i ≠ j → ¬Finset.equivBitIndices i.val ⊆ Finset.equivBitIndices j.val := by
  constructor
  · intro h i j hi hj hne hsub
    exact h ((op_kis_mem_family n k _).mpr ⟨i, hi, rfl⟩)
      ((op_kis_mem_family n k _).mpr ⟨j, hj, rfl⟩)
      (fun he => hne (op_kis_decode_injective n he))
      ((op_kis_decode_subset i j).mpr hsub)
  · intro h a ha b hb hne hsub
    obtain ⟨i, hi, rfl⟩ := (op_kis_mem_family n k a).mp ha
    obtain ⟨j, hj, rfl⟩ := (op_kis_mem_family n k b).mp hb
    exact h i j hi hj
      (fun he => hne (congrArg (fun z : Fin (2 ^ n) => op_kis_decode n z.val) he))
      ((op_kis_decode_subset i j).mp hsub)

def op_kis_good (n k : ℕ) : Prop :=
  ∀ i j : Fin (2 ^ n), k.testBit i.val = true → k.testBit j.val = true →
    i < j → ¬Finset.equivBitIndices i.val ⊆ Finset.equivBitIndices j.val

theorem op_kis_good_iff (n : ℕ) (k : Fin (2 ^ (2 ^ n))) :
    op_kis_good n k.val ↔ DedekindNumber.IsSperner (op_kis_familyEquiv n k) := by
  rw [op_kis_family_antichain]
  constructor
  · intro h i j hi hj hne hsub
    have hle := op_kis_code_mono hsub
    have hv : i.val ≠ j.val := fun he => hne (Fin.ext he)
    have hlt : i < j := by change i.val < j.val; omega
    exact h i j hi hj hlt hsub
  · intro h i j hi hj hlt
    exact h i j hi hj (ne_of_lt hlt)

theorem op_kis_pair_factor (k i j : ℕ) :
    (1 - (k.testBit i).toNat * (k.testBit j).toNat *
      ∏ m ∈ range (i.log2 + 1),
        (1 - (i.testBit m).toNat + (i.testBit m).toNat * (j.testBit m).toNat)) =
    if k.testBit i = true ∧ k.testBit j = true ∧
      Finset.equivBitIndices i ⊆ Finset.equivBitIndices j then 0 else 1 := by
  rw [op_kis_inner_indicator]
  cases k.testBit i <;> cases k.testBit j <;>
    by_cases h : Finset.equivBitIndices i ⊆ Finset.equivBitIndices j <;>
      simp only [Bool.toNat_false, Bool.toNat_true, zero_mul, mul_zero, one_mul,
        Nat.sub_zero, Bool.false_eq_true, and_false,
        false_and, true_and, if_false, h, if_true, Nat.sub_self]

theorem op_kis_summand (n k : ℕ) (hk : k < 2 ^ (2 ^ n)) :
    (∏ j ∈ Icc 1 (2 ^ n), ∏ i ∈ range j,
      (1 - (k.testBit i).toNat * (k.testBit j).toNat *
        ∏ m ∈ range (i.log2 + 1),
          (1 - (i.testBit m).toNat + (i.testBit m).toNat * (j.testBit m).toNat))) =
    if op_kis_good n k then 1 else 0 := by
  simp_rw [op_kis_pair_factor]
  by_cases h : op_kis_good n k
  · rw [if_pos h]
    apply Finset.prod_eq_one
    intro j hj
    apply Finset.prod_eq_one
    intro i hi
    apply if_neg
    rintro ⟨hki, hkj, hsub⟩
    have hjle : j ≤ 2 ^ n := (mem_Icc.mp hj).2
    have hij : i < j := mem_range.mp hi
    have hjlt : j < 2 ^ n := by
      by_contra hge
      have he : j = 2 ^ n := by omega
      have hf := Nat.testBit_lt_two_pow hk
      simp_all
    exact h ⟨i, lt_trans hij hjlt⟩ ⟨j, hjlt⟩ hki hkj hij hsub
  · rw [if_neg h]
    unfold op_kis_good at h
    push Not at h
    obtain ⟨i, j, hi, hj, hij, hsub⟩ := h
    apply Finset.prod_eq_zero (i := j.val)
    · apply mem_Icc.mpr
      constructor <;> have hv : i.val < j.val := hij <;> omega
    · apply Finset.prod_eq_zero (mem_range.mpr (show i.val < j.val from hij))
      exact if_pos ⟨hi, hj, hsub⟩

theorem op_kis_formula_count (n : ℕ) :
    DedekindNumber.kisielewiczFormula n =
      Fintype.card {k : Fin (2 ^ (2 ^ n)) // op_kis_good n k.val} := by
  classical
  unfold DedekindNumber.kisielewiczFormula
  calc
    _ = ∑ k ∈ range (2 ^ (2 ^ n)), if op_kis_good n k then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro k hk
      exact op_kis_summand n k (mem_range.mp hk)
    _ = ∑ k : Fin (2 ^ (2 ^ n)), if op_kis_good n k.val then 1 else 0 := by
      exact (Fin.sum_univ_eq_sum_range _ _).symm
    _ = Fintype.card {k : Fin (2 ^ (2 ^ n)) // op_kis_good n k.val} := by
      rw [Fintype.card_subtype]
      simp

theorem M_eq_kisielewiczFormula : M = kisielewiczFormula := by
  funext n
  rw [DedekindNumber.M_eq_M', op_kis_formula_count]
  exact (Fintype.card_congr
    ((op_kis_familyEquiv n).subtypeEquiv (op_kis_good_iff n))).symm

end OpenProofs.DedekindNumber
