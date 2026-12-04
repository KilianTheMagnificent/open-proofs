import FormalConjectures.OEIS.«384222»
import Mathlib.Data.List.SplitBy

/-!
# `OeisA384222.conjecture_formula`

Upstream: `OeisA384222.conjecture_formula` (category research solved), `FormalConjectures/OEIS/384222.lean` line 97.
Proof idea: Unfolding `row` and `oddRow`, it suffices to show that every 2-dense sublist `B` of
`divisorList n` satisfies `B.length = (padicValNat 2 n + 1) * B.countP (fun d => d % 2 = 1)`.
Because `divisorList n` is strictly increasing and `denseSublists n` splits it only at jumps
`2 * x < y`, any two divisors `d` and `2 * d` of `n` lie in the same block `B`. By induction,
`2 ^ k * o ∈ B ↔ o ∈ B` whenever `2 ^ k * o ∣ n`. Since every divisor of `n` factors uniquely as
`2 ^ k * o` with `0 ≤ k ≤ padicValNat 2 n` and `o` odd, `B.toFinset` is in bijection with
`Finset.range (padicValNat 2 n + 1) ×ˢ (B.toFinset.filter (fun d => d % 2 = 1))`, yielding the
cardinality identity.
-/

open OeisA384222

namespace OpenProofs.OeisA384222

private lemma o384222f_mem_divisorList {n d : ℕ} (hn : 0 < n) :
    d ∈ divisorList n ↔ d ∣ n := by
  unfold divisorList
  simp only [List.mem_filter, List.mem_range'_1, decide_eq_true_eq]
  constructor
  · exact fun h => h.2
  · intro hd
    have hle := Nat.le_of_dvd hn hd
    have hpos := Nat.pos_of_dvd_of_pos hd hn
    exact ⟨⟨hpos, by omega⟩, hd⟩

private lemma o384222f_pairwise_lt_range' (s k : ℕ) :
    (List.range' s k).Pairwise (· < ·) := by
  induction k generalizing s with
  | zero => simp
  | succ k ih =>
    rw [List.range'_succ, List.pairwise_cons]
    refine ⟨fun y hy => ?_, ih (s + 1)⟩
    rw [List.mem_range'_1] at hy
    omega

private lemma o384222f_divisorList_pairwise (n : ℕ) :
    (divisorList n).Pairwise (· < ·) :=
  (o384222f_pairwise_lt_range' 1 n).filter _

private lemma o384222f_head_le_of_pairwise {l : List ℕ} (hl : l.Pairwise (· < ·))
    (hne : l ≠ []) {x : ℕ} (hx : x ∈ l) : l.head hne ≤ x := by
  cases l with
  | nil => exact absurd rfl hne
  | cons a t =>
    simp only [List.head_cons]
    rcases List.mem_cons.mp hx with rfl | hxt
    · exact le_rfl
    · exact le_of_lt ((List.pairwise_cons.mp hl).1 x hxt)

private lemma o384222f_le_getLast_of_pairwise {l : List ℕ} (hl : l.Pairwise (· < ·))
    (hne : l ≠ []) {x : ℕ} (hx : x ∈ l) : x ≤ l.getLast hne := by
  have heq : l = l.dropLast ++ [l.getLast hne] := (List.dropLast_append_getLast hne).symm
  rw [heq] at hl hx
  rcases List.mem_append.mp hx with hxl | hxr
  · exact le_of_lt ((List.pairwise_append.mp hl).2.2 x hxl _ (List.mem_singleton_self _))
  · rw [List.mem_singleton.mp hxr]

private lemma o384222f_isChain_of_append_right {α : Type*} {R : α → α → Prop}
    {l₁ l₂ : List α} (h : (l₁ ++ l₂).IsChain R) : l₂.IsChain R := by
  induction l₁ with
  | nil => simpa using h
  | cons a t ih => exact ih h.tail

private lemma o384222f_block_props {L B : List ℕ}
    (hL : L.Pairwise (· < ·))
    (hB : B ∈ L.splitBy fun d d' => decide (d' ≤ 2 * d)) :
    B.Nodup ∧ (∀ d ∈ L, 2 * d ∈ L → (d ∈ B ↔ 2 * d ∈ B)) := by
  let r : ℕ → ℕ → Bool := fun d d' => decide (d' ≤ 2 * d)
  obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hB
  have hflat : L = pre.flatten ++ B ++ post.flatten := by
    have h1 := (List.flatten_splitBy r L).symm
    rw [hsplit] at h1
    simpa [List.append_assoc] using h1
  have hL' : (pre.flatten ++ B ++ post.flatten).Pairwise (· < ·) := hflat ▸ hL
  have hpreB_pw : (pre.flatten ++ B).Pairwise (· < ·) := (List.pairwise_append.mp hL').1
  have hpost_pw : post.flatten.Pairwise (· < ·) := (List.pairwise_append.mp hL').2.1
  have hpre_pw : pre.flatten.Pairwise (· < ·) := (List.pairwise_append.mp hpreB_pw).1
  have hB_pw : B.Pairwise (· < ·) := (List.pairwise_append.mp hpreB_pw).2.1
  have hB_nodup : B.Nodup := hB_pw.imp fun h => Nat.ne_of_lt h
  have hchain : (pre ++ B :: post).IsChain
      (fun a b => ∃ ha hb, r (a.getLast ha) (b.head hb) = false) := by
    rw [← hsplit]
    exact List.isChain_getLast_head_splitBy r L
  have hleft : ∀ x ∈ pre.flatten, ∀ y ∈ B, 2 * x < y := by
    intro x hx y hy
    by_cases hpre_ne : pre = []
    · subst hpre_ne
      simp at hx
    · set A := pre.getLast hpre_ne
      have hpre_eq : pre = pre.dropLast ++ [A] := (List.dropLast_append_getLast hpre_ne).symm
      have hchain' : (pre.dropLast ++ (A :: B :: post)).IsChain
          (fun a b => ∃ ha hb, r (a.getLast ha) (b.head hb) = false) := by
        rw [hpre_eq, List.append_assoc, List.singleton_append] at hchain
        exact hchain
      obtain ⟨hA_ne, hB_ne, hgap⟩ :=
        (List.isChain_cons_cons.mp (o384222f_isChain_of_append_right hchain')).1
      have hgap_lt : 2 * A.getLast hA_ne < B.head hB_ne := by
        simp only [r, decide_eq_false_iff_not, not_le] at hgap
        exact hgap
      have hpreflat_eq : pre.flatten = (pre.dropLast.flatten ++ A.dropLast) ++ [A.getLast hA_ne] := by
        conv_lhs =>
          rw [hpre_eq, List.flatten_append, List.flatten_singleton, ← List.dropLast_append_getLast hA_ne]
        rw [List.append_assoc]
      have hx_le : x ≤ A.getLast hA_ne := by
        rw [hpreflat_eq] at hpre_pw hx
        rcases List.mem_append.mp hx with hxl | hxr
        · exact le_of_lt ((List.pairwise_append.mp hpre_pw).2.2 x hxl _ (List.mem_singleton_self _))
        · rw [List.mem_singleton.mp hxr]
      have hy_ge : B.head hB_ne ≤ y := o384222f_head_le_of_pairwise hB_pw hB_ne hy
      omega
  have hright : ∀ y ∈ B, ∀ z ∈ post.flatten, 2 * y < z := by
    intro y hy z hz
    cases post with
    | nil => simp at hz
    | cons C post' =>
      obtain ⟨hB_ne, hC_ne, hgap⟩ :=
        (List.isChain_cons_cons.mp (o384222f_isChain_of_append_right hchain)).1
      have hgap_lt : 2 * B.getLast hB_ne < C.head hC_ne := by
        simp only [r, decide_eq_false_iff_not, not_le] at hgap
        exact hgap
      have hy_le : y ≤ B.getLast hB_ne := o384222f_le_getLast_of_pairwise hB_pw hB_ne hy
      have hpostflat_eq : (C :: post').flatten = C.head hC_ne :: (C.tail ++ post'.flatten) := by
        rw [List.flatten_cons]
        conv_lhs => rw [← List.cons_head_tail hC_ne]
        rfl
      have hz_ge : C.head hC_ne ≤ z := by
        rw [hpostflat_eq] at hpost_pw hz
        rcases List.mem_cons.mp hz with rfl | hzt
        · exact le_rfl
        · exact le_of_lt ((List.pairwise_cons.mp hpost_pw).1 z hzt)
      omega
  refine ⟨hB_nodup, fun d hd h2d => ⟨fun hdB => ?_, fun h2dB => ?_⟩⟩
  · rw [hflat, List.mem_append, List.mem_append] at h2d
    rcases h2d with (h1 | h2) | h3
    · have := hleft _ h1 _ hdB; omega
    · exact h2
    · have := hright _ hdB _ h3; omega
  · rw [hflat, List.mem_append, List.mem_append] at hd
    rcases hd with (h1 | h2) | h3
    · have := hleft _ h1 _ h2dB; omega
    · exact h2
    · have := hright _ h2dB _ h3; omega

private lemma o384222f_pow_two_mul_mem_iff {n : ℕ} (hn : 0 < n) {B : List ℕ}
    (hB : B ∈ denseSublists n) (k o : ℕ) (hdvd : 2 ^ k * o ∣ n) :
    2 ^ k * o ∈ B ↔ o ∈ B := by
  have hstep := (o384222f_block_props (o384222f_divisorList_pairwise n) hB).2
  induction k with
  | zero => simp
  | succ k ih =>
    have hmul : 2 ^ (k + 1) * o = 2 * (2 ^ k * o) := by ring
    have hsub : 2 ^ k * o ∣ n := dvd_trans ⟨2, by ring⟩ hdvd
    have hmem1 : 2 ^ k * o ∈ divisorList n := (o384222f_mem_divisorList hn).mpr hsub
    have hmem2 : 2 * (2 ^ k * o) ∈ divisorList n :=
      (o384222f_mem_divisorList hn).mpr (hmul ▸ hdvd)
    rw [hmul]
    exact (hstep _ hmem1 hmem2).symm.trans (ih hsub)

private lemma o384222f_block_length {n : ℕ} (hn : 0 < n) {B : List ℕ}
    (hB : B ∈ denseSublists n) :
    B.length = (padicValNat 2 n + 1) * B.countP (fun d => d % 2 = 1) := by
  have hB_nodup : B.Nodup :=
    (o384222f_block_props (o384222f_divisorList_pairwise n) hB).1
  have hB_dvd : ∀ d ∈ B, d ∣ n := by
    intro d hd
    have hmem : d ∈ divisorList n := by
      rw [← List.flatten_splitBy (fun d d' => decide (d' ≤ 2 * d)) (divisorList n)]
      exact List.mem_flatten.mpr ⟨B, hB, hd⟩
    exact (o384222f_mem_divisorList hn).mp hmem
  set v := padicValNat 2 n
  have hv : n.factorization 2 = v := Nat.factorization_def n Nat.prime_two
  have h2v_dvd : 2 ^ v ∣ n := by
    rw [← hv]
    exact Nat.ordProj_dvd n 2
  set S : Finset ℕ := B.toFinset
  set O : Finset ℕ := S.filter (fun d => d % 2 = 1)
  have hS_card : S.card = B.length := List.toFinset_card_of_nodup hB_nodup
  have hO_card : O.card = B.countP (fun d => decide (d % 2 = 1)) := by
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hB_nodup.filter _),
      List.toFinset_filter]
    simp [O, S]
  let f : ℕ × ℕ → ℕ := fun p => 2 ^ p.1 * p.2
  have himg : (Finset.range (v + 1) ×ˢ O).image f = S := by
    ext d
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range, Finset.mem_filter,
      List.mem_toFinset, Prod.exists, S, O, f]
    constructor
    · rintro ⟨k, o, ⟨hk, hoB, hodd⟩, rfl⟩
      have h2k_dvd : 2 ^ k ∣ n := dvd_trans (Nat.pow_dvd_pow 2 (by omega)) h2v_dvd
      have ho_dvd : o ∣ n := hB_dvd o hoB
      have hcop : Nat.Coprime (2 ^ k) o :=
        (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).pow_left k
      have hko_dvd : 2 ^ k * o ∣ n := hcop.mul_dvd_of_dvd_of_dvd h2k_dvd ho_dvd
      exact (o384222f_pow_two_mul_mem_iff hn hB k o hko_dvd).mpr hoB
    · intro hdB
      have hd_dvd : d ∣ n := hB_dvd d hdB
      have hd_ne : d ≠ 0 := (Nat.pos_of_dvd_of_pos hd_dvd hn).ne'
      set k := d.factorization 2
      set o := ordCompl[2] d
      have hdecomp : 2 ^ k * o = d := Nat.ordProj_mul_ordCompl_eq_self d 2
      have hk_le : k ≤ v := by
        rw [← hv]
        exact (Nat.factorization_le_iff_dvd hd_ne hn.ne').mpr hd_dvd 2
      have hoB : o ∈ B :=
        (o384222f_pow_two_mul_mem_iff hn hB k o (hdecomp.symm ▸ hd_dvd)).mp (hdecomp.symm ▸ hdB)
      have hodd : o % 2 = 1 := by
        have hndvd : ¬ 2 ∣ o := Nat.not_dvd_ordCompl Nat.prime_two hd_ne
        omega
      exact ⟨k, o, ⟨by omega, hoB, hodd⟩, hdecomp⟩
  have hinj : Set.InjOn f ↑(Finset.range (v + 1) ×ˢ O) := by
    rintro ⟨k₁, o₁⟩ h₁ ⟨k₂, o₂⟩ h₂ heq
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_filter, O] at h₁ h₂
    have hnd₁ : ¬ 2 ∣ o₁ := by have := h₁.2.2; omega
    have hnd₂ : ¬ 2 ∣ o₂ := by have := h₂.2.2; omega
    have ho_eq : o₁ = o₂ := by
      have h := congrArg (fun x => ordCompl[2] x) heq
      simpa [f, Nat.ordCompl_pow_mul_of_not_dvd _ Nat.prime_two hnd₁,
        Nat.ordCompl_pow_mul_of_not_dvd _ Nat.prime_two hnd₂] using h
    subst ho_eq
    have ho_pos : 0 < o₁ := by have := h₁.2.2; omega
    have hpow : 2 ^ k₁ = 2 ^ k₂ := Nat.eq_of_mul_eq_mul_right ho_pos heq
    have hk_eq : k₁ = k₂ := Nat.pow_right_injective (by decide : 2 ≤ 2) hpow
    exact Prod.ext hk_eq rfl
  calc
    B.length = S.card := hS_card.symm
    _ = ((Finset.range (v + 1) ×ˢ O).image f).card := by rw [himg]
    _ = (Finset.range (v + 1) ×ˢ O).card := Finset.card_image_of_injOn hinj
    _ = (Finset.range (v + 1)).card * O.card := Finset.card_product _ _
    _ = (v + 1) * B.countP (fun d => d % 2 = 1) := by
      rw [Finset.card_range, hO_card]

theorem conjecture_formula (n : ℕ) (hn : 0 < n) :
    row n = (oddRow n).map ((padicValNat 2 n + 1) * ·) := by
  unfold row oddRow
  rw [List.map_map]
  refine List.map_congr_left fun B hB => ?_
  exact o384222f_block_length hn hB

end OpenProofs.OeisA384222
