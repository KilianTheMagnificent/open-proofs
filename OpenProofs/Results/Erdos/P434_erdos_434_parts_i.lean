import FormalConjectures.ErdosProblems.«434»
import OpenProofs.Lib.Kneser

/-!
# `Erdos434.erdos_434.parts.i`

Upstream: `Erdos434.erdos_434.parts.i` (category research solved), `FormalConjectures/ErdosProblems/434.lean` line 64.
Proof idea: For `S ⊆ [1, n]` with `#S = k ≥ 2` and `S.gcd id = 1`, let `m = S.max' ≤ n`. By Bézout's
identity every residue class mod `m` contains a representable integer; letting `w r` be the least
representable integer congruent to `r (mod m)` and `U t = {z : ZMod m | w z.val / m ≤ t}`, double
counting gives `Nat.NcardUnrepresentable S = ∑ t < m, (m - (U t).card)` while the extremal interval
`Set.Icc (n - k + 1) n` has exact unrepresentable count `∑ t < n, (n - min n (1 + (t + 1) * (k - 1)))`.
Using Kneser's addition theorem (`OpenProofs.Lib.kneser`) and non-wrapping subadditivity
(`a ∈ U t`, `b ∈ R₁`, `a.val + b.val < m` implies `a + b ∈ U t`), we prove
`(U t).card ≥ min m (1 + (t + 1) * (k - 1))` for every `t ≥ 0` (Dixmier's lemma / Kiss [Ki02]),
yielding the termwise upper bound.
-/

open Erdos434 Finset OpenProofs.Lib
open scoped Pointwise

namespace OpenProofs.Erdos434

/- ### Part 1: Representability basics & exact count for `Set.Icc (n - k + 1) n` -/

private lemma erdos434_rep_zero (A : Set ℕ) : Nat.IsRepresentableAs 0 A :=
  ⟨0, by simp, by simp⟩

private lemma erdos434_rep_mem {A : Set ℕ} {a : ℕ} (ha : a ∈ A) : Nat.IsRepresentableAs a A :=
  ⟨{a}, by simp [ha], by simp⟩

private lemma erdos434_rep_add {A : Set ℕ} {x y : ℕ}
    (hx : Nat.IsRepresentableAs x A) (hy : Nat.IsRepresentableAs y A) :
    Nat.IsRepresentableAs (x + y) A := by
  rcases hx with ⟨Sx, hSx, rfl⟩
  rcases hy with ⟨Sy, hSy, rfl⟩
  refine ⟨Sx + Sy, ?_, Multiset.sum_add Sx Sy⟩
  intro a ha
  rcases Multiset.mem_add.mp ha with h1 | h2
  · exact hSx a h1
  · exact hSy a h2

private lemma erdos434_rep_mul {A : Set ℕ} {a : ℕ} (ha : a ∈ A) (c : ℕ) :
    Nat.IsRepresentableAs (c * a) A := by
  induction c with
  | zero => simp only [zero_mul]; exact erdos434_rep_zero A
  | succ c ih =>
    rw [Nat.succ_mul]
    exact erdos434_rep_add ih (erdos434_rep_mem ha)

private lemma erdos434_rep_Icc_iff {a n x : ℕ} (ha : 1 ≤ a) (han : a ≤ n) :
    Nat.IsRepresentableAs x (Set.Icc a n) ↔ ∃ t : ℕ, t * a ≤ x ∧ x ≤ t * n := by
  constructor
  · rintro ⟨S, hS, rfl⟩
    refine ⟨S.card, ?_, ?_⟩
    · induction S using Multiset.induction with
      | empty => simp
      | cons y S ih =>
        have hy : a ≤ y := (hS y (Multiset.mem_cons_self y S)).1
        have hS' : ∀ z ∈ S, z ∈ Set.Icc a n := fun z hz => hS z (Multiset.mem_cons_of_mem hz)
        have := ih hS'
        simp only [Multiset.card_cons, Multiset.sum_cons, Nat.succ_mul]
        omega
    · induction S using Multiset.induction with
      | empty => simp
      | cons y S ih =>
        have hy : y ≤ n := (hS y (Multiset.mem_cons_self y S)).2
        have hS' : ∀ z ∈ S, z ∈ Set.Icc a n := fun z hz => hS z (Multiset.mem_cons_of_mem hz)
        have := ih hS'
        simp only [Multiset.card_cons, Multiset.sum_cons, Nat.succ_mul]
        omega
  · rintro ⟨t, hlo, hhi⟩
    revert x
    induction t with
    | zero =>
      intro x hlo hhi
      have hx : x = 0 := by omega
      subst hx
      exact erdos434_rep_zero _
    | succ t ih =>
      intro x hlo hhi
      rw [Nat.succ_mul] at hlo hhi
      by_cases hle : x - t * a ≤ n
      · have hy : a ≤ x - t * a := by omega
        have hrep1 : Nat.IsRepresentableAs (x - t * a) (Set.Icc a n) :=
          erdos434_rep_mem (A := Set.Icc a n) ⟨hy, hle⟩
        have hrep2 : Nat.IsRepresentableAs (t * a) (Set.Icc a n) :=
          erdos434_rep_mul (A := Set.Icc a n) ⟨le_rfl, han⟩ t
        have heq : (x - t * a) + t * a = x := by omega
        rw [← heq]
        exact erdos434_rep_add hrep1 hrep2
      · have hrep_rest := ih (x := x - n) (by omega) (by omega)
        have hrep_n : Nat.IsRepresentableAs n (Set.Icc a n) :=
          erdos434_rep_mem (A := Set.Icc a n) ⟨han, le_rfl⟩
        have heq : (x - n) + n = x := by omega
        rw [← heq]
        exact erdos434_rep_add hrep_rest hrep_n

private lemma erdos434_ncard_Icc {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k) (hkn : k ≤ n) :
    Nat.NcardUnrepresentable (Set.Icc (n - k + 1) n) =
      ∑ t ∈ Finset.range n, (n - min n (1 + (t + 1) * (k - 1))) := by
  classical
  set a : ℕ := n - k + 1
  have ha1 : 1 ≤ a := by omega
  have han : a ≤ n := by omega
  have hrep_mod : ∀ t r : ℕ, r < n →
      (Nat.IsRepresentableAs (t * n + r) (Set.Icc a n) ↔
        r = 0 ∨ n ≤ r + (t + 1) * (k - 1)) := by
    intro t r hr
    rw [erdos434_rep_Icc_iff ha1 han]
    constructor
    · rintro ⟨s, hlo, hhi⟩
      by_cases hr0 : r = 0
      · exact Or.inl hr0
      · right
        have hs : t + 1 ≤ s := by
          by_contra hlt
          have hst : s ≤ t := by omega
          have hmul : s * n ≤ t * n := Nat.mul_le_mul_right n hst
          omega
        have h1 : (t + 1) * a ≤ t * n + r := (Nat.mul_le_mul_right a hs).trans hlo
        have h2 : a + (k - 1) = n := by omega
        nlinarith
    · rintro (rfl | hge)
      · exact ⟨t, Nat.mul_le_mul_left t han, by omega⟩
      · refine ⟨t + 1, ?_, ?_⟩
        · have h2 : a + (k - 1) = n := by omega
          nlinarith
        · rw [Nat.succ_mul]; omega
  let B : Finset ℕ := (Finset.range (n * n)).filter
    (fun x => ¬ Nat.IsRepresentableAs x (Set.Icc a n))
  have hB_eq : {x : ℕ | ¬ Nat.IsRepresentableAs x (Set.Icc a n)} = (B : Set ℕ) := by
    ext x
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, B, Finset.mem_filter, Finset.mem_range]
    constructor
    · intro hnot
      refine ⟨?_, hnot⟩
      by_contra hge
      push Not at hge
      have hdiv : n ≤ x / n := by
        have hdm := Nat.div_add_mod x n
        have hrm := Nat.mod_lt x (by omega : 0 < n)
        nlinarith
      have hx_eq : (x / n) * n + x % n = x := by
        have := Nat.div_add_mod x n; nlinarith
      have hrep : Nat.IsRepresentableAs x (Set.Icc a n) := by
        rw [← hx_eq, hrep_mod (x / n) (x % n) (Nat.mod_lt x (by omega : 0 < n))]
        right
        have hk1 : 1 ≤ k - 1 := by omega
        have hmul : x / n + 1 ≤ (x / n + 1) * (k - 1) := by
          simpa only [mul_one] using Nat.mul_le_mul_left (x / n + 1) hk1
        omega
      exact hnot hrep
    · exact fun h => h.2
  unfold Nat.NcardUnrepresentable
  rw [hB_eq, Set.ncard_coe_finset]
  have hfib : B.card = ∑ t ∈ Finset.range n, (B.filter (fun x => x / n = t)).card :=
    Finset.card_eq_sum_card_fiberwise fun x hx => by
      have hlt : x < n * n := Finset.mem_range.mp (Finset.mem_filter.mp hx).1
      exact Finset.mem_range.mpr (Nat.div_lt_of_lt_mul hlt)
  rw [hfib]
  refine Finset.sum_congr rfl fun t ht => ?_
  have htlt : t < n := Finset.mem_range.mp ht
  have hbij : (B.filter (fun x => x / n = t)).card =
      ((Finset.range n).filter (fun r => r ≠ 0 ∧ r + (t + 1) * (k - 1) < n)).card := by
    refine Finset.card_bij (fun x _ => x % n) ?_ ?_ ?_
    · intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxB, hdiv⟩
      have hnot : ¬ Nat.IsRepresentableAs x (Set.Icc a n) := (Finset.mem_filter.mp hxB).2
      have hrm : x % n < n := Nat.mod_lt x (by omega : 0 < n)
      have hx_eq : t * n + x % n = x := by
        have hdm := Nat.div_add_mod x n; rw [mul_comm, hdiv] at hdm; exact hdm
      rw [← hx_eq, hrep_mod t (x % n) hrm] at hnot
      push Not at hnot
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hrm, hnot⟩
    · intro x₁ hx₁ x₂ hx₂ hmod
      have hd1 : x₁ / n = t := (Finset.mem_filter.mp hx₁).2
      have hd2 : x₂ / n = t := (Finset.mem_filter.mp hx₂).2
      have hdm1 := Nat.div_add_mod x₁ n
      have hdm2 := Nat.div_add_mod x₂ n
      rw [hd1, hmod] at hdm1; rw [hd2] at hdm2; omega
    · intro r hr
      rcases Finset.mem_filter.mp hr with ⟨hrlt, hr0, hsum⟩
      have hrlt' : r < n := Finset.mem_range.mp hrlt
      refine ⟨t * n + r, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩
          · have h1 : (t + 1) * n ≤ n * n := Nat.mul_le_mul_right n (by omega)
            rw [add_mul, one_mul] at h1; omega
          · rw [hrep_mod t r hrlt']; omega
        · rw [mul_comm t n, Nat.mul_add_div (by omega : 0 < n), Nat.div_eq_of_lt hrlt', add_zero]
      · rw [mul_comm t n, Nat.mul_add_mod, Nat.mod_eq_of_lt hrlt']
  rw [hbij]
  have heq_set : (Finset.range n).filter (fun r => r ≠ 0 ∧ r + (t + 1) * (k - 1) < n) =
      Finset.Ico 1 (n - (t + 1) * (k - 1)) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [heq_set, Nat.card_Ico]
  omega

/- ### Part 2: Bézout, ZMod subgroup structure, and Dixmier's level bound -/

private lemma erdos434_finset_gcd_linear_comb (S : Finset ℕ) :
    ∃ c : ℕ → ℤ, ∑ a ∈ S, c a * (a : ℤ) = ((S.gcd (id : ℕ → ℕ) : ℕ) : ℤ) := by
  induction S using Finset.induction with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | @insert b S hb ih =>
    obtain ⟨c, hc⟩ := ih
    let g : ℕ := S.gcd (id : ℕ → ℕ)
    let u : ℤ := Nat.gcdA b g
    let v : ℤ := Nat.gcdB b g
    have hbez : (Nat.gcd b g : ℤ) = (b : ℤ) * u + (g : ℤ) * v := Nat.gcd_eq_gcd_ab b g
    refine ⟨fun x => if x = b then u else v * c x, ?_⟩
    rw [Finset.sum_insert hb]
    dsimp only
    rw [if_pos rfl]
    have hsum : ∑ a ∈ S, (if a = b then u else v * c a) * (a : ℤ) =
        v * ∑ a ∈ S, c a * (a : ℤ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a ha => ?_
      have hne : a ≠ b := fun h => hb (h ▸ ha)
      rw [if_neg hne, mul_assoc]
    rw [hsum, hc, Finset.gcd_insert]
    change u * (b : ℤ) + v * (g : ℤ) = (Nat.gcd b g : ℤ)
    linarith

private lemma erdos434_exists_rep_mod {S : Finset ℕ} (hgcd : S.gcd id = 1)
    {m : ℕ} (hm : 0 < m) (r : ℕ) :
    ∃ x : ℕ, Nat.IsRepresentableAs x (S : Set ℕ) ∧ x % m = r % m := by
  obtain ⟨c, hc⟩ := erdos434_finset_gcd_linear_comb S
  rw [hgcd, Nat.cast_one] at hc
  let d : ℕ → ℕ := fun a => (((r : ℤ) * c a) % (m : ℤ)).toNat
  refine ⟨∑ a ∈ S, d a * a, ?_, ?_⟩
  · clear hc hgcd
    induction S using Finset.induction with
    | empty => simp only [Finset.sum_empty]; exact erdos434_rep_zero _
    | @insert b S hb ih =>
      rw [Finset.sum_insert hb]
      have h1 : Nat.IsRepresentableAs (d b * b) ((insert b S : Finset ℕ) : Set ℕ) :=
        erdos434_rep_mul (Finset.mem_coe.mpr (Finset.mem_insert_self b S)) (d b)
      have h2 : Nat.IsRepresentableAs (∑ a ∈ S, d a * a) ((insert b S : Finset ℕ) : Set ℕ) := by
        rcases ih with ⟨M, hM, hsum⟩
        exact ⟨M, fun x hx => Finset.mem_coe.mpr
          (Finset.mem_insert_of_mem (Finset.mem_coe.mp (hM x hx))), hsum⟩
      exact erdos434_rep_add h1 h2
  · have hmZ : (0 : ℤ) < (m : ℤ) := Nat.cast_pos.mpr hm
    have hmod_eq : ((∑ a ∈ S, d a * a : ℕ) : ℤ) % (m : ℤ) = (r : ℤ) % (m : ℤ) := by
      have hdvd : (m : ℤ) ∣ ((∑ a ∈ S, d a * a : ℕ) : ℤ) - (r : ℤ) := by
        have hr_eq : (r : ℤ) = ∑ a ∈ S, ((r : ℤ) * c a) * (a : ℤ) := by
          calc (r : ℤ) = (r : ℤ) * (1 : ℤ) := (mul_one _).symm
            _ = (r : ℤ) * ∑ a ∈ S, c a * (a : ℤ) := by rw [← hc]
            _ = ∑ a ∈ S, ((r : ℤ) * c a) * (a : ℤ) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun a _ => by ring
        rw [hr_eq, Nat.cast_sum, ← Finset.sum_sub_distrib]
        refine Finset.dvd_sum fun a _ => ?_
        have hda : (d a : ℤ) = ((r : ℤ) * c a) % (m : ℤ) :=
          Int.toNat_of_nonneg (Int.emod_nonneg _ hmZ.ne')
        rw [Nat.cast_mul, hda, ← sub_mul]
        have hdvd_a : (m : ℤ) ∣ ((r : ℤ) * c a) % (m : ℤ) - (r : ℤ) * c a := by
          rw [Int.dvd_iff_emod_eq_zero, ← Int.emod_eq_emod_iff_emod_sub_eq_zero]
          exact Int.emod_emod _ _
        exact dvd_mul_of_dvd_left hdvd_a (a : ℤ)
      exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hdvd)
    have hcast : ((∑ a ∈ S, d a * a) % m : ℤ) = ((r % m : ℕ) : ℤ) := by
      simpa only [Int.natCast_emod] using hmod_eq
    exact Int.ofNat.inj hcast

private lemma erdos434_card_nsmul_eq_zero {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (H : AddSubgroup G) {h : G} (hh : h ∈ H) : (subgroupFinset H).card • h = 0 := by
  have hsum : ∑ x ∈ subgroupFinset H, (h + x) = ∑ x ∈ subgroupFinset H, x := by
    refine Finset.sum_bij (fun x _ => h + x) ?_ ?_ ?_ ?_
    · intro x hx
      exact mem_subgroupFinset.mpr (H.add_mem hh (mem_subgroupFinset.mp hx))
    · intro _ _ _ _ heq
      exact add_left_cancel heq
    · intro y hy
      exact ⟨y - h, mem_subgroupFinset.mpr (H.sub_mem (mem_subgroupFinset.mp hy) hh), by abel⟩
    · intro _ _; rfl
  rw [Finset.sum_add_distrib, Finset.sum_const] at hsum
  exact add_right_cancel (hsum.trans (zero_add _).symm)

private lemma erdos434_zmod_subgroup_props {m : ℕ} [NeZero m] (hm : 2 ≤ m)
    (H : AddSubgroup (ZMod m)) :
    (subgroupFinset H).card ∣ m ∧
      (2 ≤ (subgroupFinset H).card →
        ((m / (subgroupFinset H).card : ℕ) : ZMod m) ∈ H) := by
  set qH : ℕ := (subgroupFinset H).card
  have hqH_eq : qH = Nat.card H := by
    have heq : subgroupFinset H ≃ H :=
      { toFun := fun x => ⟨x.1, mem_subgroupFinset.mp x.2⟩
        invFun := fun x => ⟨x.1, mem_subgroupFinset.mpr x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr heq.symm, Nat.card_eq_fintype_card, Fintype.card_coe]
  have hdvd : qH ∣ m := by
    have h1 := AddSubgroup.card_addSubgroup_dvd_card H
    rw [← hqH_eq, Nat.card_eq_fintype_card, ZMod.card] at h1
    exact h1
  refine ⟨hdvd, fun hq2 => ?_⟩
  set d : ℕ := m / qH
  have hmul : qH * d = m := Nat.mul_div_cancel' hdvd
  have hd_pos : 0 < d := by nlinarith
  let T : Finset (ZMod m) := (Finset.range qH).image (fun j => ((j * d : ℕ) : ZMod m))
  have hTcard : T.card = qH := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro j₁ hj₁ j₂ hj₂ heq
    dsimp only at heq
    have h1 : j₁ < qH := Finset.mem_range.mp hj₁
    have h2 : j₂ < qH := Finset.mem_range.mp hj₂
    have hv1 : ((j₁ * d : ℕ) : ZMod m).val = j₁ * d := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by nlinarith)]
    have hv2 : ((j₂ * d : ℕ) : ZMod m).val = j₂ * d := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by nlinarith)]
    have : j₁ * d = j₂ * d := by rw [← hv1, ← hv2, heq]
    exact Nat.eq_of_mul_eq_mul_right hd_pos this
  have hsubT : subgroupFinset H ⊆ T := by
    intro h hh
    have h0 : qH • h = 0 := erdos434_card_nsmul_eq_zero H (mem_subgroupFinset.mp hh)
    have hcast0 : ((qH * h.val : ℕ) : ZMod m) = 0 := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← nsmul_eq_mul, h0]
    have hmdvd : m ∣ qH * h.val := (ZMod.natCast_eq_zero_iff (qH * h.val) m).mp hcast0
    have hmdvd' : qH * d ∣ qH * h.val := dvd_trans (dvd_of_eq hmul) hmdvd
    have hddvd : d ∣ h.val := Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < qH) hmdvd'
    have hj_lt : h.val / d < qH := by
      have hlt : h.val < d * qH := by rw [mul_comm]; exact lt_of_lt_of_eq h.val_lt hmul.symm
      exact Nat.div_lt_of_lt_mul hlt
    refine Finset.mem_image.mpr ⟨h.val / d, Finset.mem_range.mpr hj_lt, ?_⟩
    rw [Nat.div_mul_cancel hddvd, ZMod.natCast_zmod_val]
  have heqT : subgroupFinset H = T := Finset.eq_of_subset_of_card_le hsubT (by rw [hTcard])
  have hmemT : ((1 * d : ℕ) : ZMod m) ∈ T :=
    Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))
  rw [one_mul, ← heqT, mem_subgroupFinset] at hmemT
  exact hmemT

private lemma erdos434_coset_small_rep {m : ℕ} [NeZero m]
    (H : AddSubgroup (ZMod m)) {d qH g : ℕ} (hd_pos : 0 < d) (hmul : qH * d = m)
    (hd_mem : ((d : ℕ) : ZMod m) ∈ H) (hgq : g + 1 ≤ qH)
    (X : Finset (ZMod m)) (hg : g = (addSubgroupFinset X H).card - X.card)
    {x : ZMod m} (hx : x ∈ addSubgroupFinset X H) :
    ∃ a ∈ X, a - x ∈ H ∧ a.val < (g + 1) * d := by
  let r : ℕ := x.val % d
  have hr_lt : r < d := Nat.mod_lt x.val hd_pos
  have hlt_of_lt : ∀ j : ℕ, j < g + 1 → r + j * d < m := by
    intro j hj
    have h1 : (j + 1) * d ≤ qH * d := Nat.mul_le_mul_right d (by omega)
    rw [add_mul, one_mul] at h1
    omega
  have hdiff_j : ∀ j : ℕ, ((r + j * d : ℕ) : ZMod m) - x ∈ H := by
    intro j
    have hx_eq : x = ((r + (x.val / d) * d : ℕ) : ZMod m) := by
      have h1 : r + (x.val / d) * d = x.val := by
        have hdm := Nat.div_add_mod x.val d; dsimp only [r]; linarith
      rw [h1, ZMod.natCast_zmod_val]
    have heq_z : ((r + j * d : ℕ) : ZMod m) - x =
        ((j : ℤ) - ((x.val / d : ℕ) : ℤ)) • ((d : ℕ) : ZMod m) := by
      conv_lhs => rw [hx_eq]
      rw [zsmul_eq_mul]
      simp only [Nat.cast_add, Nat.cast_mul, Int.cast_sub, Int.cast_natCast]
      ring
    rw [heq_z]
    exact H.zsmul_mem hd_mem _
  let E : Finset (ZMod m) :=
    (Finset.range (g + 1)).image (fun j => ((r + j * d : ℕ) : ZMod m))
  have hE_card : E.card = g + 1 := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro j₁ hj₁ j₂ hj₂ heq
    dsimp only at heq
    have hv1 : ((r + j₁ * d : ℕ) : ZMod m).val = r + j₁ * d := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (hlt_of_lt j₁ (Finset.mem_range.mp hj₁))]
    have hv2 : ((r + j₂ * d : ℕ) : ZMod m).val = r + j₂ * d := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (hlt_of_lt j₂ (Finset.mem_range.mp hj₂))]
    have : r + j₁ * d = r + j₂ * d := by rw [← hv1, ← hv2, heq]
    exact Nat.eq_of_mul_eq_mul_right hd_pos (by omega)
  have hE_sub : E ⊆ addSubgroupFinset X H := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨j, _, rfl⟩
    rcases mem_addSubgroupFinset.mp hx with ⟨a₀, ha₀, hxa₀⟩
    refine mem_addSubgroupFinset.mpr ⟨a₀, ha₀, ?_⟩
    have : ((r + j * d : ℕ) : ZMod m) - a₀ =
        (((r + j * d : ℕ) : ZMod m) - x) + (x - a₀) := by abel
    rw [this]
    exact H.add_mem (hdiff_j j) hxa₀
  have hnot_sdiff : ¬ (E ⊆ addSubgroupFinset X H \ X) := by
    intro hsub
    have hc := Finset.card_le_card hsub
    have hsdiff_c : (addSubgroupFinset X H \ X).card = g := by
      have := Finset.card_sdiff_add_card_eq_card (subset_addSubgroupFinset X H); omega
    omega
  rw [Finset.not_subset] at hnot_sdiff
  obtain ⟨e, heE, henot⟩ := hnot_sdiff
  have heX : e ∈ X := by
    by_contra hnotX
    exact henot (Finset.mem_sdiff.mpr ⟨hE_sub heE, hnotX⟩)
  rcases Finset.mem_image.mp heE with ⟨j, hj, rfl⟩
  have hjlt : j < g + 1 := Finset.mem_range.mp hj
  have hval : ((r + j * d : ℕ) : ZMod m).val = r + j * d := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (hlt_of_lt j hjlt)]
  have hlt_bd : r + j * d < (g + 1) * d := by
    have h1 : (j + 1) * d ≤ (g + 1) * d := Nat.mul_le_mul_right d (by omega)
    rw [add_mul, one_mul] at h1
    omega
  exact ⟨_, heX, hdiff_j j, by rw [hval]; exact hlt_bd⟩

private lemma erdos434_dixmier_step {m k : ℕ} [NeZero m] (hm : 2 ≤ m) (hk : 2 ≤ k)
    {S : Finset ℕ}
    (hex_rep : ∀ r : ℕ, ∃ x : ℕ, Nat.IsRepresentableAs x (S : Set ℕ) ∧ x % m = r % m)
    {U_t U_next R₁ : Finset (ZMod m)}
    (hR₁_card : R₁.card = k) (h0R : (0 : ZMod m) ∈ R₁) (h0U : (0 : ZMod m) ∈ U_t)
    (hS_to_R₁ : ∀ a ∈ S, (a : ZMod m) ∈ R₁)
    (hadd : U_t + R₁ ⊆ U_next)
    (hnowrap : ∀ {z y : ZMod m}, z ∈ U_t → y ∈ R₁ → z.val + y.val < m → z + y ∈ U_t)
    (hlt_m : U_next.card < m) :
    U_t.card + (k - 1) ≤ U_next.card := by
  have hkn := kneser U_t R₁ ⟨0, h0U⟩ ⟨0, h0R⟩
  set H : AddSubgroup (ZMod m) := kneserStab (U_t + R₁)
  set qH : ℕ := (subgroupFinset H).card
  have hA_le : U_t.card ≤ (addSubgroupFinset U_t H).card :=
    Finset.card_le_card (subset_addSubgroupFinset _ _)
  have hB_le : R₁.card ≤ (addSubgroupFinset R₁ H).card :=
    Finset.card_le_card (subset_addSubgroupFinset _ _)
  set α : ℕ := (addSubgroupFinset U_t H).card - U_t.card
  set δ : ℕ := (addSubgroupFinset R₁ H).card - R₁.card
  have hsum_le : (U_t + R₁).card ≤ U_next.card := Finset.card_le_card hadd
  by_cases hbig : qH - 1 ≤ α + δ
  · have hqpos := subgroupFinset_card_pos H
    omega
  · exfalso
    have hqH_ge2 : 2 ≤ qH := by omega
    obtain ⟨hdvd, hd_mem_H⟩ := erdos434_zmod_subgroup_props hm H
    have hd_mem : ((m / qH : ℕ) : ZMod m) ∈ H := hd_mem_H hqH_ge2
    set d : ℕ := m / qH
    have hmul : qH * d = m := Nat.mul_div_cancel' hdvd
    have hd_pos : 0 < d := by nlinarith
    have hclosed : ∀ x ∈ addSubgroupFinset U_t H, ∀ b₀ ∈ R₁,
        x + b₀ ∈ addSubgroupFinset U_t H := by
      intro x hx b₀ hb₀
      obtain ⟨a, haU, haxH, ha_lt⟩ :=
        erdos434_coset_small_rep H (g := α) hd_pos hmul hd_mem (by omega) U_t rfl hx
      obtain ⟨b, hbR, hbbH, hb_lt⟩ :=
        erdos434_coset_small_rep H (g := δ) hd_pos hmul hd_mem (by omega) R₁ rfl
          (subset_addSubgroupFinset R₁ H hb₀)
      have hsum_lt : a.val + b.val < m := by
        have h1 : (α + 1) * d + (δ + 1) * d = (α + δ + 2) * d := by ring
        have h2 : (α + δ + 2) * d ≤ qH * d := Nat.mul_le_mul_right d (by omega)
        omega
      have hab_mem : a + b ∈ U_t := hnowrap haU hbR hsum_lt
      refine mem_addSubgroupFinset.mpr ⟨a + b, hab_mem, ?_⟩
      have : (x + b₀) - (a + b) = -(a - x) + -(b - b₀) := by abel
      rw [this]
      exact H.add_mem (H.neg_mem haxH) (H.neg_mem hbbH)
    have hrep_in : ∀ x : ℕ, Nat.IsRepresentableAs x (S : Set ℕ) →
        (x : ZMod m) ∈ addSubgroupFinset U_t H := by
      rintro x ⟨M, hM, rfl⟩
      induction M using Multiset.induction with
      | empty =>
        simp only [Multiset.sum_zero, Nat.cast_zero]
        exact subset_addSubgroupFinset U_t H h0U
      | cons a M ih =>
        have haS : a ∈ S := Finset.mem_coe.mp (hM a (Multiset.mem_cons_self a M))
        have hM' : ∀ z ∈ M, z ∈ (S : Set ℕ) :=
          fun z hz => hM z (Multiset.mem_cons_of_mem hz)
        simp only [Multiset.sum_cons, Nat.cast_add]
        rw [add_comm]
        exact hclosed _ (ih hM') _ (hS_to_R₁ a haS)
    have huniv : Finset.univ ⊆ U_t + R₁ := by
      intro z _
      obtain ⟨x, hxrep, hxmod⟩ := hex_rep z.val
      have hxz : (x : ZMod m) = z := by
        have : (x : ZMod m).val = z.val := by
          rw [ZMod.val_natCast, hxmod, Nat.mod_eq_of_lt z.val_lt]
        exact ZMod.val_injective m this
      have hz_mem : z ∈ addSubgroupFinset U_t H := hxz ▸ hrep_in x hxrep
      rcases mem_addSubgroupFinset.mp hz_mem with ⟨a, haU, hza⟩
      have ha_in : a ∈ U_t + R₁ := by
        have : a = a + 0 := (add_zero a).symm
        rw [this]
        exact Finset.add_mem_add haU h0R
      have hmem := add_mem_vadd_finset (z - a) ha_in
      rw [mem_kneserStab.mp hza, sub_add_cancel] at hmem
      exact hmem
    have hcard_ge := Finset.card_le_card huniv
    rw [Finset.card_univ, ZMod.card] at hcard_ge
    omega

private lemma erdos434_ncard_le_Icc_of_max {n k m : ℕ} [NeZero m]
    (hn : 1 ≤ n) (hk : 2 ≤ k) (hkn : k ≤ n) (hm_le_n : m ≤ n) (hm_ge2 : 2 ≤ m)
    {S : Finset ℕ} (hSsub : S ⊆ Finset.Icc 1 n) (hScard : #S = k) (hSgcd : S.gcd id = 1)
    (hm_mem : m ∈ S) (hm_max : ∀ a ∈ S, a ≤ m) :
    Nat.NcardUnrepresentable (S : Set ℕ) ≤ Nat.NcardUnrepresentable (Set.Icc (n - k + 1) n) := by
  classical
  have hex_rep : ∀ r : ℕ, ∃ x : ℕ, Nat.IsRepresentableAs x (S : Set ℕ) ∧ x % m = r % m :=
    erdos434_exists_rep_mod hSgcd (by omega)
  let w : ℕ → ℕ := fun r => Nat.find (hex_rep r)
  let q : ℕ → ℕ := fun r => w r / m
  have hw_rep : ∀ r : ℕ, Nat.IsRepresentableAs (w r) (S : Set ℕ) :=
    fun r => (Nat.find_spec (hex_rep r)).1
  have hw_mod : ∀ r : ℕ, w r % m = r % m :=
    fun r => (Nat.find_spec (hex_rep r)).2
  have hw_le : ∀ {r x : ℕ}, Nat.IsRepresentableAs x (S : Set ℕ) → x % m = r % m → w r ≤ x :=
    fun hx hmod => Nat.find_min' (hex_rep _) ⟨hx, hmod⟩
  have hw_eq : ∀ {r : ℕ}, r < m → w r = q r * m + r := by
    intro r hr
    have h1 := Nat.div_add_mod (w r) m
    have h2 : w r % m = r := (hw_mod r).trans (Nat.mod_eq_of_lt hr)
    dsimp only [q]; nlinarith
  have hnot_rep_iff : ∀ x : ℕ,
      ¬ Nat.IsRepresentableAs x (S : Set ℕ) ↔ x / m < q (x % m) := by
    intro x
    have hrm : x % m < m := Nat.mod_lt x (by omega : 0 < m)
    have hwx : w (x % m) = q (x % m) * m + x % m := hw_eq hrm
    have hx_eq : x = (x / m) * m + x % m := by
      have := Nat.div_add_mod x m; nlinarith
    constructor
    · intro hnot
      by_contra hge
      push Not at hge
      have hmul_le : q (x % m) * m ≤ (x / m) * m := Nat.mul_le_mul_right m hge
      have hdiff : x - w (x % m) = (x / m - q (x % m)) * m := by
        rw [Nat.sub_mul]; omega
      have hrep_diff : Nat.IsRepresentableAs (x - w (x % m)) (S : Set ℕ) := by
        rw [hdiff]
        exact erdos434_rep_mul (Finset.mem_coe.mpr hm_mem) _
      have hrep_x : Nat.IsRepresentableAs x (S : Set ℕ) := by
        have heq : w (x % m) + (x - w (x % m)) = x := by omega
        rw [← heq]
        exact erdos434_rep_add (hw_rep (x % m)) hrep_diff
      exact hnot hrep_x
    · intro hlt hrep
      have hle := hw_le hrep (by rw [Nat.mod_mod])
      have hmul : (x / m + 1) * m ≤ q (x % m) * m := Nat.mul_le_mul_right m (by omega)
      rw [add_mul, one_mul] at hmul
      omega
  let U : ℕ → Finset (ZMod m) := fun t => Finset.univ.filter (fun z : ZMod m => q z.val ≤ t)
  let R₁ : Finset (ZMod m) := insert 0 ((S.erase m).image (Nat.cast : ℕ → ZMod m))
  have hR₁_card : R₁.card = k := by
    have h0_not : (0 : ZMod m) ∉ (S.erase m).image (Nat.cast : ℕ → ZMod m) := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨a, ha, ha0⟩
      rcases Finset.mem_erase.mp ha with ⟨hane, haS⟩
      have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (hSsub haS)).1
      have ham : a < m := lt_of_le_of_ne (hm_max a haS) hane
      have : a = 0 := by
        have h1 : (a : ZMod m).val = a := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt ham]
        rw [ha0, ZMod.val_zero] at h1
        exact h1.symm
      omega
    have hinj : Set.InjOn (Nat.cast : ℕ → ZMod m) (S.erase m : Set ℕ) := by
      intro a ha b hb heq
      rcases Finset.mem_erase.mp (Finset.mem_coe.mp ha) with ⟨hane, haS⟩
      rcases Finset.mem_erase.mp (Finset.mem_coe.mp hb) with ⟨hbne, hbS⟩
      have ham : a < m := lt_of_le_of_ne (hm_max a haS) hane
      have hbm : b < m := lt_of_le_of_ne (hm_max b hbS) hbne
      have h1 : (a : ZMod m).val = a := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt ham]
      have h2 : (b : ZMod m).val = b := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hbm]
      rw [← h1, ← h2, heq]
    rw [Finset.card_insert_of_notMem h0_not, Finset.card_image_of_injOn hinj,
      Finset.card_erase_of_mem hm_mem, hScard]
    omega
  have hS_to_R₁ : ∀ a ∈ S, (a : ZMod m) ∈ R₁ := by
    intro a haS
    by_cases ham : a = m
    · subst ham; rw [ZMod.natCast_self]; exact Finset.mem_insert_self 0 _
    · exact Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨ham, haS⟩))
  have hR₁_rep : ∀ y ∈ R₁, Nat.IsRepresentableAs y.val (S : Set ℕ) := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy'
    · rw [ZMod.val_zero]; exact erdos434_rep_zero _
    · rcases Finset.mem_image.mp hy' with ⟨a, ha, rfl⟩
      rcases Finset.mem_erase.mp ha with ⟨hane, haS⟩
      have ham : a < m := lt_of_le_of_ne (hm_max a haS) hane
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt ham]
      exact erdos434_rep_mem (Finset.mem_coe.mpr haS)
  have hR₁_sub_U0 : R₁ ⊆ U 0 := by
    intro y hy
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ y, ?_⟩
    have hle : w y.val ≤ y.val := hw_le (hR₁_rep y hy) rfl
    dsimp only [q]
    rw [Nat.div_eq_of_lt (lt_of_le_of_lt hle y.val_lt)]
  have h0_mem_U : ∀ t, (0 : ZMod m) ∈ U t := fun t => by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ 0, ?_⟩
    have hle : w 0 ≤ 0 := hw_le (erdos434_rep_zero _) rfl
    have : w 0 = 0 := by omega
    dsimp only [q]
    rw [ZMod.val_zero, this, Nat.zero_div]
    exact Nat.zero_le t
  have hU_add_R₁ : ∀ t, U t + R₁ ⊆ U (t + 1) := by
    intro t x hx
    rcases Finset.mem_add.mp hx with ⟨z, hz, y, hy, rfl⟩
    have hqz : q z.val ≤ t := (Finset.mem_filter.mp hz).2
    have hrep_sum : Nat.IsRepresentableAs (w z.val + y.val) (S : Set ℕ) :=
      erdos434_rep_add (hw_rep z.val) (hR₁_rep y hy)
    have hmod_sum : (w z.val + y.val) % m = (z + y).val % m := by
      rw [Nat.add_mod, hw_mod z.val, ← Nat.add_mod, ZMod.val_add, Nat.mod_mod]
    have hw_bound : w (z + y).val ≤ w z.val + y.val := hw_le hrep_sum hmod_sum
    have hwz_eq : w z.val = q z.val * m + z.val := hw_eq z.val_lt
    have h1 : q z.val * m ≤ t * m := Nat.mul_le_mul_right m hqz
    have h2 : (t + 2) * m = t * m + m + m := by ring
    have hzlt := z.val_lt
    have hylt := y.val_lt
    have hlt : w (z + y).val < m * (t + 2) := by rw [mul_comm]; omega
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    dsimp only [q]
    have : w (z + y).val / m < t + 2 := Nat.div_lt_of_lt_mul hlt
    omega
  have hU_nowrap : ∀ {t : ℕ} {z y : ZMod m},
      z ∈ U t → y ∈ R₁ → z.val + y.val < m → z + y ∈ U t := by
    intro t z y hz hy hlt_sum
    have hqz : q z.val ≤ t := (Finset.mem_filter.mp hz).2
    have hrep_sum : Nat.IsRepresentableAs (w z.val + y.val) (S : Set ℕ) :=
      erdos434_rep_add (hw_rep z.val) (hR₁_rep y hy)
    have hmod_sum : (w z.val + y.val) % m = (z + y).val % m := by
      rw [Nat.add_mod, hw_mod z.val, ← Nat.add_mod, ZMod.val_add, Nat.mod_mod]
    have hw_bound : w (z + y).val ≤ w z.val + y.val := hw_le hrep_sum hmod_sum
    have hwz_eq : w z.val = q z.val * m + z.val := hw_eq z.val_lt
    have h1 : q z.val * m ≤ t * m := Nat.mul_le_mul_right m hqz
    have h2 : (t + 1) * m = t * m + m := by ring
    have hlt : w (z + y).val < m * (t + 1) := by rw [mul_comm]; omega
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    dsimp only [q]
    have : w (z + y).val / m < t + 1 := Nat.div_lt_of_lt_mul hlt
    omega
  have hU_mono : ∀ t, U t ⊆ U (t + 1) := fun t z hz =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ z, by have := (Finset.mem_filter.mp hz).2; omega⟩
  have hU_card_le : ∀ t, (U t).card ≤ m := fun t => by
    calc (U t).card ≤ (Finset.univ : Finset (ZMod m)).card := Finset.card_le_univ _
      _ = m := by rw [Finset.card_univ, ZMod.card]
  have hU_bound : ∀ t : ℕ, min m (1 + (t + 1) * (k - 1)) ≤ (U t).card := by
    intro t
    induction t with
    | zero =>
      have h1 : k ≤ (U 0).card := hR₁_card ▸ Finset.card_le_card hR₁_sub_U0
      have : 1 + (0 + 1) * (k - 1) = k := by omega
      rw [this]
      exact (min_le_right m k).trans h1
    | succ t ih =>
      by_cases hfull : (U (t + 1)).card = m
      · rw [hfull]; exact min_le_left _ _
      · have hlt_m : (U (t + 1)).card < m := lt_of_le_of_ne (hU_card_le (t + 1)) hfull
        have hUt_lt : (U t).card < m :=
          lt_of_le_of_lt (Finset.card_le_card (hU_mono t)) hlt_m
        have hUt_ge : 1 + (t + 1) * (k - 1) ≤ (U t).card := by
          rcases le_or_gt m (1 + (t + 1) * (k - 1)) with hle | hgt
          · rw [min_eq_left hle] at ih; omega
          · rw [min_eq_right hgt.le] at ih; exact ih
        have hstep := erdos434_dixmier_step hm_ge2 hk hex_rep hR₁_card
          (Finset.mem_insert_self 0 _) (h0_mem_U t) hS_to_R₁ (hU_add_R₁ t) hU_nowrap hlt_m
        have : 1 + (t + 1 + 1) * (k - 1) = (1 + (t + 1) * (k - 1)) + (k - 1) := by ring
        exact (min_le_right _ _).trans (by omega)
  have hq_lt_m : ∀ z : ZMod m, q z.val < m := by
    intro z
    have hfull : (U (m - 1)).card = m := by
      have hge := hU_bound (m - 1)
      have hk1 : 1 ≤ k - 1 := by omega
      have hm1 : m - 1 + 1 = m := by omega
      have hmul : m ≤ m * (k - 1) := by
        simpa only [mul_one] using Nat.mul_le_mul_left m hk1
      have h1 : m ≤ 1 + (m - 1 + 1) * (k - 1) := by rw [hm1]; omega
      rw [min_eq_left h1] at hge
      exact le_antisymm (hU_card_le (m - 1)) hge
    have heq : U (m - 1) = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
        (by rw [hfull, Finset.card_univ, ZMod.card])
    have hz : z ∈ U (m - 1) := heq ▸ Finset.mem_univ z
    have := (Finset.mem_filter.mp hz).2
    omega
  let BS : Finset ℕ := (Finset.range (m * m)).filter
    (fun x => ¬ Nat.IsRepresentableAs x (S : Set ℕ))
  have hBS_eq : {x : ℕ | ¬ Nat.IsRepresentableAs x (S : Set ℕ)} = (BS : Set ℕ) := by
    ext x
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, BS, Finset.mem_filter, Finset.mem_range]
    constructor
    · intro hnot
      refine ⟨?_, hnot⟩
      have hdiv : x / m < q (x % m) := (hnot_rep_iff x).mp hnot
      have hqm : q (x % m) < m := by
        have hrm : x % m < m := Nat.mod_lt x (by omega : 0 < m)
        have hval : ((x % m : ℕ) : ZMod m).val = x % m := by
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt hrm]
        have h := hq_lt_m ((x % m : ℕ) : ZMod m)
        rwa [hval] at h
      have hmul : (x / m + 1) * m ≤ m * m := Nat.mul_le_mul_right m (by omega)
      rw [add_mul, one_mul] at hmul
      have hdm := Nat.div_add_mod x m
      have hrm := Nat.mod_lt x (by omega : 0 < m)
      rw [mul_comm] at hdm
      omega
    · exact fun h => h.2
  have hBS_card : Nat.NcardUnrepresentable (S : Set ℕ) =
      ∑ t ∈ Finset.range m, (m - (U t).card) := by
    unfold Nat.NcardUnrepresentable
    rw [hBS_eq, Set.ncard_coe_finset]
    have hfib : BS.card = ∑ t ∈ Finset.range m, (BS.filter (fun x => x / m = t)).card :=
      Finset.card_eq_sum_card_fiberwise fun x hx => by
        have hlt : x < m * m := Finset.mem_range.mp (Finset.mem_filter.mp hx).1
        exact Finset.mem_range.mpr (Nat.div_lt_of_lt_mul hlt)
    rw [hfib]
    refine Finset.sum_congr rfl fun t ht => ?_
    have htlt : t < m := Finset.mem_range.mp ht
    have hbij : (BS.filter (fun x => x / m = t)).card = (Finset.univ \ U t).card := by
      refine Finset.card_bij (fun x _ => (x : ZMod m)) ?_ ?_ ?_
      · intro x hx
        rcases Finset.mem_filter.mp hx with ⟨hxB, hdiv⟩
        have hnot : ¬ Nat.IsRepresentableAs x (S : Set ℕ) := (Finset.mem_filter.mp hxB).2
        have hlt : t < q (x % m) := hdiv ▸ (hnot_rep_iff x).mp hnot
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
        intro hmemU
        have hle := (Finset.mem_filter.mp hmemU).2
        rw [ZMod.val_natCast] at hle
        omega
      · intro x₁ hx₁ x₂ hx₂ heq
        have hd1 : x₁ / m = t := (Finset.mem_filter.mp hx₁).2
        have hd2 : x₂ / m = t := (Finset.mem_filter.mp hx₂).2
        have hmod : x₁ % m = x₂ % m := by
          have := congrArg ZMod.val heq
          simpa only [ZMod.val_natCast] using this
        have hdm1 := Nat.div_add_mod x₁ m
        have hdm2 := Nat.div_add_mod x₂ m
        rw [hd1, hmod] at hdm1; rw [hd2] at hdm2; omega
      · intro z hz
        have hnotU : z ∉ U t := (Finset.mem_sdiff.mp hz).2
        have hqz : t < q z.val := by
          by_contra hle
          push Not at hle
          exact hnotU (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hle⟩)
        refine ⟨t * m + z.val, ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨?_, ?_⟩
          · refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩
            · have h1 : (t + 1) * m ≤ m * m := Nat.mul_le_mul_right m (by omega)
              rw [add_mul, one_mul] at h1; have := z.val_lt; omega
            · rw [hnot_rep_iff, mul_comm t m, Nat.mul_add_div (by omega : 0 < m),
                Nat.div_eq_of_lt z.val_lt, add_zero, Nat.mul_add_mod,
                Nat.mod_eq_of_lt z.val_lt]
              exact hqz
          · rw [mul_comm t m, Nat.mul_add_div (by omega : 0 < m),
              Nat.div_eq_of_lt z.val_lt, add_zero]
        · rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add,
            ZMod.natCast_zmod_val]
    rw [hbij]
    have hcomp := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (U t))
    rw [Finset.card_univ, ZMod.card] at hcomp
    omega
  rw [hBS_card, erdos434_ncard_Icc hn hk hkn]
  calc ∑ t ∈ Finset.range m, (m - (U t).card)
      ≤ ∑ t ∈ Finset.range m, (m - min m (1 + (t + 1) * (k - 1))) :=
        Finset.sum_le_sum fun t _ => Nat.sub_le_sub_left (hU_bound t) m
    _ ≤ ∑ t ∈ Finset.range m, (n - min n (1 + (t + 1) * (k - 1))) :=
        Finset.sum_le_sum fun t _ => by omega
    _ ≤ ∑ t ∈ Finset.range n, (n - min n (1 + (t + 1) * (k - 1))) :=
        Finset.sum_le_sum_of_subset (Finset.range_mono hm_le_n)

private lemma erdos434_ncard_le_Icc {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k) (hkn : k ≤ n)
    {S : Finset ℕ} (hSsub : S ⊆ Finset.Icc 1 n) (hScard : #S = k) (hSgcd : S.gcd id = 1) :
    Nat.NcardUnrepresentable (S : Set ℕ) ≤ Nat.NcardUnrepresentable (Set.Icc (n - k + 1) n) := by
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hm_mem : S.max' hSne ∈ S := Finset.max'_mem S hSne
  have hm_le_n : S.max' hSne ≤ n := (Finset.mem_Icc.mp (hSsub hm_mem)).2
  have hm_ge2 : 2 ≤ S.max' hSne := by
    have hle : S ⊆ Finset.Icc 1 (S.max' hSne) := fun x hx =>
      Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hSsub hx)).1, Finset.le_max' S x hx⟩
    have hc := Finset.card_le_card hle
    rw [hScard, Nat.card_Icc] at hc
    omega
  have : NeZero (S.max' hSne) := ⟨by omega⟩
  exact erdos434_ncard_le_Icc_of_max hn hk hkn hm_le_n hm_ge2 hSsub hScard hSgcd hm_mem
    (fun a ha => Finset.le_max' S a ha)

/- ### Part 3: Main theorem -/

theorem erdos_434.parts.i (n k : ℕ) (hn : 1 ≤ n) (hk : 2 ≤ k) (h : k ≤ n) :
    IsGreatest
      { Nat.NcardUnrepresentable S | (S : Finset ℕ) (_ : S ⊆ Finset.Icc 1 n)
        (_ : #S = k) (_ : S.gcd id = 1) }
      (Nat.NcardUnrepresentable <| erdos_434.parts.i.answer n k) := by
  constructor
  · refine ⟨Finset.Icc (n - k + 1) n, ?_, ?_, ?_, ?_⟩
    · intro x hx
      simp only [Finset.mem_Icc] at hx ⊢
      omega
    · rw [Nat.card_Icc]
      omega
    · have h1 : n - 1 ∈ Finset.Icc (n - k + 1) n := Finset.mem_Icc.mpr (by omega)
      have h2 : n ∈ Finset.Icc (n - k + 1) n := Finset.mem_Icc.mpr (by omega)
      have hd1 : (Finset.Icc (n - k + 1) n).gcd id ∣ n - 1 := Finset.gcd_dvd h1
      have hd2 : (Finset.Icc (n - k + 1) n).gcd id ∣ n := Finset.gcd_dvd h2
      have hsub : (Finset.Icc (n - k + 1) n).gcd id ∣ n - (n - 1) := Nat.dvd_sub hd2 hd1
      have h1eq : n - (n - 1) = 1 := by omega
      rw [h1eq] at hsub
      exact Nat.eq_one_of_dvd_one hsub
    · rw [Finset.coe_Icc]
      rfl
  · rintro _ ⟨S, hSsub, hScard, hSgcd, rfl⟩
    exact erdos434_ncard_le_Icc hn hk h hSsub hScard hSgcd

end OpenProofs.Erdos434
