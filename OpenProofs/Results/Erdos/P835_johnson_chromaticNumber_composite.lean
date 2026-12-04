import FormalConjectures.ErdosProblems.«835»
import OpenProofs.Results.Erdos.P835_property_iff_chromaticNumber

/-!
# `Erdos835.johnson_chromaticNumber_composite`

Upstream: `Erdos835.johnson_chromaticNumber_composite` (category research solved), `FormalConjectures/ErdosProblems/835.lean` line 142.
Proof idea: Since every `(k + 1)`-subset of `Fin (2 * k)` induces a `(k + 1)`-clique in
`J(2 * k, k)`, we have `k + 1 ≤ χ(J(2 * k, k))`, and by `property_iff_chromaticNumber` equality
is equivalent to `Property k`. Assuming `Property k`, each `(k + 1)`-subset contains a unique
`k`-subset of color `0`. For any `1 ≤ j ≤ k`, double-counting pairs `(s, A)` with `s ⊂ A ⊆ B`
inside a `(k + j)`-subset `B` yields `|C_B| * j = (k + j).choose (k + 1)`, and multiplying by
`k + 1` gives `(k + 1) ∣ (k + j).choose j`. Factoring the composite number `k + 1` via its
least prime factor `p` and exponent `a = padicValNat p (k + 1)`: if `p ^ a < k + 1`, Kummer's
theorem (`padicValNat_choose'`) at `j = p ^ a` shows `v_p(C(k + p^a, p^a)) = 0 < a`; if
`p ^ a = k + 1` (so `a ≥ 2`), Kummer's theorem at `j = p ^ (a - 1)` shows
`v_p(C(k + p^(a-1), p^(a-1))) ≤ 1 < a`. Either case contradicts `(k + 1) ∣ (k + j).choose j`.
-/

open Finset SimpleGraph
open scoped Nat
open Erdos835

namespace OpenProofs.Erdos835

variable {n k : ℕ}

private lemma p835_dvd_choose_of_property {k : ℕ} (hprop : Property k)
    {j : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k) :
    (k + 1) ∣ (k + j).choose j := by
  obtain ⟨c, hc⟩ := hprop
  let K := {s : Finset (Fin (2 * k)) // s.card = k}
  let x₀ : Fin (k + 1) := ⟨0, Nat.succ_pos k⟩
  have hcard_x0 : ∀ A : Finset (Fin (2 * k)), A.card = k + 1 →
      ((univ.filter fun s : K => s.val ⊂ A).filter fun s => c s = x₀).card = 1 := by
    intro A hA
    let SA := univ.filter fun s : K => s.val ⊂ A
    have hSA_card : SA.card = k + 1 := OpenProofs.Erdos835.p835_card_subsets A hA
    have hSA_img : SA.image c = univ := hc A hA
    have hinj : Set.InjOn c (SA : Set K) := by
      rw [← card_image_iff, hSA_img, card_univ, Fintype.card_fin, hSA_card]
    have hmem : x₀ ∈ SA.image c := by rw [hSA_img]; exact mem_univ x₀
    obtain ⟨s₀, hs₀, hcs₀⟩ := mem_image.mp hmem
    have heq : (SA.filter fun s => c s = x₀) = {s₀} := by
      ext s
      simp only [mem_filter, mem_singleton]
      constructor
      · rintro ⟨hs, hcs⟩
        exact hinj hs hs₀ (hcs.trans hcs₀.symm)
      · rintro rfl
        exact ⟨hs₀, hcs₀⟩
    rw [heq, card_singleton]
  obtain ⟨B, -, hB⟩ := exists_subset_card_eq (s := (univ : Finset (Fin (2 * k))))
    (n := k + j) (by rw [card_univ, Fintype.card_fin]; omega)
  let CB : Finset K := univ.filter fun s => s.val ⊆ B ∧ c s = x₀
  let As : Finset (Finset (Fin (2 * k))) := B.powersetCard (k + 1)
  have hsum_A : ∑ A ∈ As, ∑ s ∈ CB, (if s.val ⊂ A then 1 else 0) = (k + j).choose (k + 1) := by
    have hterm : ∀ A ∈ As, ∑ s ∈ CB, (if s.val ⊂ A then 1 else 0) = 1 := by
      intro A hA
      obtain ⟨hAB, hA_card⟩ := mem_powersetCard.mp hA
      rw [← Finset.card_filter]
      have hfilt : (CB.filter fun s => s.val ⊂ A) =
          (univ.filter fun s : K => s.val ⊂ A).filter fun s => c s = x₀ := by
        ext s
        simp only [CB, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨⟨-, hcs⟩, hsA⟩
          exact ⟨hsA, hcs⟩
        · rintro ⟨hsA, hcs⟩
          exact ⟨⟨hsA.subset.trans hAB, hcs⟩, hsA⟩
      rw [hfilt]
      exact hcard_x0 A hA_card
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_one,
      Finset.card_powersetCard, hB]
  have hsum_s : ∑ s ∈ CB, ∑ A ∈ As, (if s.val ⊂ A then 1 else 0) = CB.card * j := by
    have hterm : ∀ s ∈ CB, ∑ A ∈ As, (if s.val ⊂ A then 1 else 0) = j := by
      intro s hs
      have hsB : s.val ⊆ B := (mem_filter.mp hs).2.1
      rw [← Finset.card_filter]
      have hfilt : (As.filter fun A => s.val ⊂ A) =
          (B \ s.val).image fun a => insert a s.val := by
        ext A
        simp only [As, mem_filter, mem_powersetCard, mem_image, mem_sdiff]
        constructor
        · rintro ⟨⟨hAB, hA_card⟩, hsA⟩
          obtain ⟨a, haA, has⟩ := Finset.exists_of_ssubset hsA
          refine ⟨a, ⟨hAB haA, has⟩, ?_⟩
          refine Finset.eq_of_subset_of_card_le (Finset.insert_subset haA hsA.subset) ?_
          rw [Finset.card_insert_of_notMem has, s.2, hA_card]
        · rintro ⟨a, ⟨haB, has⟩, rfl⟩
          exact ⟨⟨Finset.insert_subset haB hsB, by rw [Finset.card_insert_of_notMem has, s.2]⟩,
            Finset.ssubset_insert has⟩
      have hinj : Set.InjOn (fun a => insert a s.val) ((B \ s.val : Finset _) : Set _) := by
        intro a ha b hb hab
        have ha' : a ∉ s.val := (mem_sdiff.mp ha).2
        have ham : a ∈ insert b s.val := by
          dsimp only at hab
          rw [← hab]
          exact mem_insert_self a s.val
        exact (mem_insert.mp ham).resolve_right ha'
      rw [hfilt, Finset.card_image_of_injOn hinj]
      have hunion := Finset.card_union_of_disjoint (Finset.sdiff_disjoint (s := s.val) (t := B))
      rw [Finset.sdiff_union_of_subset hsB, hB, s.2] at hunion
      omega
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
  have hcnt : CB.card * j = (k + j).choose (k + 1) := by
    rw [← hsum_s, Finset.sum_comm, hsum_A]
  have hbin : (k + j).choose (k + 1) * (k + 1) = (k + j).choose k * (k + j - k) :=
    Nat.choose_succ_right_eq (k + j) k
  have hsymm : (k + j).choose k = (k + j).choose j := by
    simpa [Nat.add_sub_cancel_right] using Nat.choose_symm (Nat.le_add_left j k)
  rw [← hcnt, hsymm, Nat.add_sub_cancel_left] at hbin
  have hmul : (k + 1) * CB.card * j = (k + j).choose j * j := by linarith
  exact ⟨CB.card, (Nat.eq_of_mul_eq_mul_right (by omega) hmul).symm⟩

private lemma p835_not_forall_dvd_choose_of_composite {k : ℕ} (hk : 2 < k)
    (hcomp : (k + 1).Composite) :
    ¬ (∀ j : ℕ, 1 ≤ j → j ≤ k → (k + 1) ∣ (k + j).choose j) := by
  intro hdvd
  let p := (k + 1).minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have : Fact p.Prime := ⟨hp⟩
  let a := padicValNat p (k + 1)
  have hp_dvd : p ∣ k + 1 := Nat.minFac_dvd (k + 1)
  have ha_pos : 1 ≤ a := one_le_padicValNat_of_dvd (by omega) hp_dvd
  have hpa_dvd : p ^ a ∣ k + 1 := pow_padicValNat_dvd
  have hpa1_ndvd : ¬ p ^ (a + 1) ∣ k + 1 := pow_succ_padicValNat_not_dvd (by omega)
  have hpa_le : p ^ a ≤ k + 1 := Nat.le_of_dvd (by omega) hpa_dvd
  rcases lt_or_eq_of_le hpa_le with hlt | heq
  · have hj1 : 1 ≤ p ^ a := Nat.one_le_pow _ _ hp.pos
    have hjk : p ^ a ≤ k := by omega
    have hdiv : p ^ a ∣ (k + p ^ a).choose (p ^ a) := dvd_trans hpa_dvd (hdvd (p ^ a) hj1 hjk)
    have hne : (k + p ^ a).choose (p ^ a) ≠ 0 := Nat.choose_ne_zero (Nat.le_add_left _ _)
    have hva : a ≤ padicValNat p ((k + p ^ a).choose (p ^ a)) :=
      (padicValNat_dvd_iff_le hne).mp hdiv
    rw [padicValNat_choose' (b := Nat.log p (k + p ^ a) + 1) (Nat.lt_succ_self _)] at hva
    have hempty : (Finset.Ico 1 (Nat.log p (k + p ^ a) + 1)).filter
        (fun i => p ^ i ≤ p ^ a % p ^ i + k % p ^ i) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro i hi
      simp only [not_le]
      by_cases hia : i ≤ a
      · have hmod0 : p ^ a % p ^ i = 0 := Nat.mod_eq_zero_of_dvd (pow_dvd_pow p hia)
        rw [hmod0, zero_add]
        exact Nat.mod_lt k (pow_pos hp.pos i)
      · have hai : a < i := by omega
        have hlt_pow : p ^ a < p ^ i := Nat.pow_lt_pow_right hp.one_lt hai
        rw [Nat.mod_eq_of_lt hlt_pow]
        let r := (k + 1) % p ^ i
        have hr_lt : r < p ^ i := Nat.mod_lt (k + 1) (pow_pos hp.pos i)
        have hr_ne : r ≠ 0 := by
          intro hr0
          have hpi_dvd : p ^ i ∣ k + 1 := Nat.dvd_of_mod_eq_zero hr0
          exact hpa1_ndvd (dvd_trans (pow_dvd_pow p hai) hpi_dvd)
        have hpa_dvd_r : p ^ a ∣ r := by
          have hda := Nat.div_add_mod (k + 1) (p ^ i)
          have h1 : p ^ a ∣ p ^ i * ((k + 1) / p ^ i) :=
            dvd_mul_of_dvd_left (pow_dvd_pow p hai.le) _
          exact (Nat.dvd_add_right h1).mp (hda.symm ▸ hpa_dvd)
        have hr_add_le : r + p ^ a ≤ p ^ i := by
          obtain ⟨q, hq⟩ := hpa_dvd_r
          obtain ⟨t, ht⟩ := pow_dvd_pow p hai.le
          have hqt : q < t := Nat.lt_of_mul_lt_mul_left (by rw [← hq, ← ht]; exact hr_lt)
          have hq1 : q + 1 ≤ t := hqt
          calc
            r + p ^ a = p ^ a * (q + 1) := by rw [hq]; ring
            _ ≤ p ^ a * t := Nat.mul_le_mul_left _ hq1
            _ = p ^ i := ht.symm
        have hk_mod : k % p ^ i = r - 1 := by
          have hda : p ^ i * ((k + 1) / p ^ i) + r = k + 1 := Nat.div_add_mod (k + 1) (p ^ i)
          have hr_pos : 1 ≤ r := Nat.pos_of_ne_zero hr_ne
          have hk_eq : k = p ^ i * ((k + 1) / p ^ i) + (r - 1) := by omega
          rw [hk_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        rw [hk_mod]
        omega
    rw [hempty, Finset.card_empty] at hva
    omega
  · have ha2 : 2 ≤ a := by
      by_contra hlt2
      have ha1 : a = 1 := by omega
      rw [ha1, pow_one] at heq
      exact hcomp.2 (heq ▸ hp)
    let j := p ^ (a - 1)
    have hj1 : 1 ≤ j := Nat.one_le_pow _ _ hp.pos
    have hpow_pred : j < p ^ a := Nat.pow_lt_pow_right hp.one_lt (by omega)
    have hjk : j ≤ k := by omega
    have hdiv : p ^ a ∣ (k + j).choose j := heq ▸ hdvd j hj1 hjk
    have hne : (k + j).choose j ≠ 0 := Nat.choose_ne_zero (Nat.le_add_left _ _)
    have hva : a ≤ padicValNat p ((k + j).choose j) := (padicValNat_dvd_iff_le hne).mp hdiv
    rw [padicValNat_choose' (b := Nat.log p (k + j) + 1) (Nat.lt_succ_self _)] at hva
    have hsub : (Finset.Ico 1 (Nat.log p (k + j) + 1)).filter
        (fun i => p ^ i ≤ j % p ^ i + k % p ^ i) ⊆ {a} := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_singleton] at hi ⊢
      by_contra hne_a
      rcases lt_or_gt_of_ne hne_a with hlt_a | hgt_a
      · have hmod0 : j % p ^ i = 0 := Nat.mod_eq_zero_of_dvd (pow_dvd_pow p (by omega))
        have hlt_k : k % p ^ i < p ^ i := Nat.mod_lt k (pow_pos hp.pos i)
        omega
      · have hpa1_le : p ^ (a + 1) ≤ p ^ i := Nat.pow_le_pow_right hp.pos hgt_a
        have hmul_le : 2 * p ^ a ≤ p ^ (a + 1) := by
          rw [pow_succ']
          exact Nat.mul_le_mul_right _ hp.two_le
        have hkj_lt : k + j < p ^ i := by omega
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hi
        omega
    have hcard_le : ((Finset.Ico 1 (Nat.log p (k + j) + 1)).filter
        (fun i => p ^ i ≤ j % p ^ i + k % p ^ i)).card ≤ 1 := by
      simpa using Finset.card_le_card hsub
    omega

theorem johnson_chromaticNumber_composite (k : ℕ) (hk : 2 < k) (h : (k + 1).Composite) :
    k + 1 < J(2 * k, k).chromaticNumber := by
  have hle : (k + 1 : ℕ∞) ≤ J(2 * k, k).chromaticNumber := by
    obtain ⟨A, -, hA⟩ := exists_subset_card_eq (s := (univ : Finset (Fin (2 * k))))
      (n := k + 1) (by rw [card_univ, Fintype.card_fin]; omega)
    have hcl := (OpenProofs.Erdos835.p835_isClique A hA).card_le_chromaticNumber
    rw [OpenProofs.Erdos835.p835_card_subsets A hA] at hcl
    exact_mod_cast hcl
  refine lt_of_le_of_ne hle fun heq => ?_
  have hprop : Property k :=
    (OpenProofs.Erdos835.property_iff_chromaticNumber k (by omega)).mp heq.symm
  exact p835_not_forall_dvd_choose_of_composite hk h fun j hj1 hjk =>
    p835_dvd_choose_of_property hprop hj1 hjk

end OpenProofs.Erdos835
