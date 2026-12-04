import FormalConjectures.GreensOpenProblems.«14»
import OpenProofs.Lib.VanDerWaerdenCert

/-!
# `Green14.green_14_lower_bound_li_shu`

Upstream: `Green14.green_14_lower_bound_li_shu` (category research solved, question),
`FormalConjectures/GreensOpenProblems/14.lean` line 120.
Proof idea: Asymmetric Lovász Local Lemma on the finite product space `Fin N → Bool` (with
explicit real product weights, avoiding `MeasureTheory`). Color each element red with probability
`p = 1 / (10 √N)` and blue with probability `1 - p`, taking `N = ⌊(r / log r)^2 / 10000⌋`.
Each 3-AP overlaps `≤ 9 N` 3-APs and `≤ 6 N` `r`-APs; each `r`-AP overlaps `≤ 3 r N` 3-APs and
`≤ 2 r N` `r`-APs. Setting `x_A = p / (12 N)` and `x_B = 1 / (12 r N)` satisfies both LLL
conditions for all `r ≥ 10^12`, yielding a valid coloring of `{1, ..., N}` and hence
`(r / log r)^2 ≤ 10000 * W 3 r`.
-/

set_option maxHeartbeats 2000000

open Filter Set
open Green14

namespace OpenProofs.Green14

/-! ### Finite product weights and Asymmetric Lovász Local Lemma -/

private def bitWt (p : ℝ) (b : Bool) : ℝ :=
  if b then 1 - p else p

private def cfgWt {N : ℕ} (p : ℝ) (c : Fin N → Bool) : ℝ :=
  ∏ i : Fin N, bitWt p (c i)

private def probW {N : ℕ} (p : ℝ) (E : Finset (Fin N → Bool)) : ℝ :=
  ∑ c ∈ E, cfgWt p c

private def g14ls_DependsOn {N : ℕ} (E : Finset (Fin N → Bool)) (S : Finset (Fin N)) : Prop :=
  ∀ c₁ c₂ : Fin N → Bool, (∀ i ∈ S, c₁ i = c₂ i) → (c₁ ∈ E ↔ c₂ ∈ E)

private def splitCfg {N : ℕ} (S : Finset (Fin N)) :
    (Fin N → Bool) ≃ ({i : Fin N // i ∈ S} → Bool) × ({i : Fin N // i ∉ S} → Bool) where
  toFun c := (fun i => c i.1, fun i => c i.1)
  invFun pq i := if h : i ∈ S then pq.1 ⟨i, h⟩ else pq.2 ⟨i, h⟩
  left_inv c := by funext i; dsimp; split_ifs <;> rfl
  right_inv pq := by
    rcases pq with ⟨f, g⟩
    apply Prod.ext <;> funext ⟨i, hi⟩ <;> simp [hi]

private lemma bitWt_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool) :
    0 ≤ bitWt p b := by
  cases b <;> dsimp [bitWt] <;> linarith

private lemma bitWt_sum (p : ℝ) : ∑ b : Bool, bitWt p b = 1 := by
  rw [Fintype.sum_bool]
  dsimp [bitWt]
  ring

private lemma cfgWt_nonneg {N : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (c : Fin N → Bool) :
    0 ≤ cfgWt p c :=
  Finset.prod_nonneg fun _ _ => bitWt_nonneg hp0 hp1 _

private lemma probW_nonneg {N : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (E : Finset (Fin N → Bool)) : 0 ≤ probW p E :=
  Finset.sum_nonneg fun c _ => cfgWt_nonneg hp0 hp1 c

private lemma probW_mono {N : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {E₁ E₂ : Finset (Fin N → Bool)} (h : E₁ ⊆ E₂) : probW p E₁ ≤ probW p E₂ :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun c _ _ => cfgWt_nonneg hp0 hp1 c

private lemma probW_univ {N : ℕ} (p : ℝ) : probW p (Finset.univ : Finset (Fin N → Bool)) = 1 := by
  unfold probW cfgWt
  rw [← Fintype.prod_sum (fun (_ : Fin N) (b : Bool) => bitWt p b)]
  simp only [bitWt_sum, Finset.prod_const_one]

private lemma cfgWt_splitCfg {N : ℕ} (p : ℝ) (S : Finset (Fin N))
    (f : {i : Fin N // i ∈ S} → Bool) (g : {i : Fin N // i ∉ S} → Bool) :
    cfgWt p ((splitCfg S).symm (f, g)) =
      (∏ i : {i : Fin N // i ∈ S}, bitWt p (f i)) *
      (∏ i : {i : Fin N // i ∉ S}, bitWt p (g i)) := by
  unfold cfgWt
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin N => i ∈ S)]
  congr 1
  · refine Finset.prod_bij (fun i hi => ⟨i, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro _ _ _ _ h; exact congrArg Subtype.val h
    · rintro ⟨i, hi⟩ _; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩, rfl⟩
    · intro i hi; simp [splitCfg, (Finset.mem_filter.mp hi).2]
  · refine Finset.prod_bij (fun i hi => ⟨i, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro _ _ _ _ h; exact congrArg Subtype.val h
    · rintro ⟨i, hi⟩ _; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩, rfl⟩
    · intro i hi; simp [splitCfg, (Finset.mem_filter.mp hi).2]

private lemma probW_inter_of_disjoint_depends {N : ℕ} (p : ℝ)
    {E₁ E₂ : Finset (Fin N → Bool)} {S₁ S₂ : Finset (Fin N)}
    (h1 : g14ls_DependsOn E₁ S₁) (h2 : g14ls_DependsOn E₂ S₂) (hdisj : Disjoint S₁ S₂) :
    probW p (E₁ ∩ E₂) = probW p E₁ * probW p E₂ := by
  let W₁ : ({i : Fin N // i ∈ S₁} → Bool) → ℝ := fun f => ∏ i, bitWt p (f i)
  let W₂ : ({i : Fin N // i ∉ S₁} → Bool) → ℝ := fun g => ∏ i, bitWt p (g i)
  have hW₁_sum : ∑ f, W₁ f = 1 := by
    dsimp only [W₁]
    rw [← Fintype.prod_sum (fun (_ : {i : Fin N // i ∈ S₁}) (b : Bool) => bitWt p b)]
    simp only [bitWt_sum, Finset.prod_const_one]
  have hW₂_sum : ∑ g, W₂ g = 1 := by
    dsimp only [W₂]
    rw [← Fintype.prod_sum (fun (_ : {i : Fin N // i ∉ S₁}) (b : Bool) => bitWt p b)]
    simp only [bitWt_sum, Finset.prod_const_one]
  let P₁ : ({i : Fin N // i ∈ S₁} → Bool) → Prop :=
    fun f => (splitCfg S₁).symm (f, fun _ => false) ∈ E₁
  let P₂ : ({i : Fin N // i ∉ S₁} → Bool) → Prop :=
    fun g => (splitCfg S₁).symm (fun _ => false, g) ∈ E₂
  have hP₁ : ∀ f g, (splitCfg S₁).symm (f, g) ∈ E₁ ↔ P₁ f := fun f g =>
    h1 _ _ fun i hi => by simp [splitCfg, hi]
  have hP₂ : ∀ f g, (splitCfg S₁).symm (f, g) ∈ E₂ ↔ P₂ g := fun f g =>
    h2 _ _ fun i hi => by
      have hni : i ∉ S₁ := Finset.disjoint_right.mp hdisj hi
      simp [splitCfg, hni]
  have hrew : ∀ E : Finset (Fin N → Bool),
      probW p E = ∑ fg : ({i : Fin N // i ∈ S₁} → Bool) × ({i : Fin N // i ∉ S₁} → Bool),
        if (splitCfg S₁).symm fg ∈ E then W₁ fg.1 * W₂ fg.2 else 0 := by
    intro E
    unfold probW
    have h1 : ∑ c ∈ E, cfgWt p c = ∑ c : Fin N → Bool, if c ∈ E then cfgWt p c else 0 := by
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    rw [h1]
    symm
    refine Fintype.sum_equiv (splitCfg S₁).symm _ _ fun ⟨f, g⟩ => ?_
    dsimp only [W₁, W₂]
    rw [cfgWt_splitCfg]
  have hE1 : probW p E₁ = ∑ f, if P₁ f then W₁ f else 0 := by
    rw [hrew E₁, Fintype.sum_prod_type]
    calc ∑ f, ∑ g, (if (splitCfg S₁).symm (f, g) ∈ E₁ then W₁ f * W₂ g else 0)
        = ∑ f, ∑ g, (if P₁ f then W₁ f else 0) * W₂ g := by
          refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun g _ => ?_
          by_cases hf : P₁ f
          · rw [if_pos ((hP₁ f g).mpr hf), if_pos hf]
          · rw [if_neg (fun h => hf ((hP₁ f g).mp h)), if_neg hf, zero_mul]
      _ = ∑ f, (if P₁ f then W₁ f else 0) * ∑ g, W₂ g := by
          refine Finset.sum_congr rfl fun f _ => (Finset.mul_sum ..).symm
      _ = ∑ f, if P₁ f then W₁ f else 0 := by simp [hW₂_sum]
  have hE2 : probW p E₂ = ∑ g, if P₂ g then W₂ g else 0 := by
    rw [hrew E₂, Fintype.sum_prod_type]
    calc ∑ f, ∑ g, (if (splitCfg S₁).symm (f, g) ∈ E₂ then W₁ f * W₂ g else 0)
        = ∑ f, ∑ g, W₁ f * (if P₂ g then W₂ g else 0) := by
          refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun g _ => ?_
          by_cases hg : P₂ g
          · rw [if_pos ((hP₂ f g).mpr hg), if_pos hg]
          · rw [if_neg (fun h => hg ((hP₂ f g).mp h)), if_neg hg, mul_zero]
      _ = (∑ f, W₁ f) * ∑ g, if P₂ g then W₂ g else 0 := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun f _ => (Finset.mul_sum ..).symm
      _ = ∑ g, if P₂ g then W₂ g else 0 := by simp [hW₁_sum]
  rw [hrew (E₁ ∩ E₂), Fintype.sum_prod_type, hE1, hE2, Finset.sum_mul]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  by_cases hf : P₁ f <;> by_cases hg : P₂ g
  · rw [if_pos (Finset.mem_inter.mpr ⟨(hP₁ f g).mpr hf, (hP₂ f g).mpr hg⟩), if_pos hf, if_pos hg]
  · rw [if_neg (fun h => hg ((hP₂ f g).mp (Finset.mem_inter.mp h).2)), if_pos hf, if_neg hg, mul_zero]
  · rw [if_neg (fun h => hf ((hP₁ f g).mp (Finset.mem_inter.mp h).1)), if_neg hf, zero_mul]
  · rw [if_neg (fun h => hf ((hP₁ f g).mp (Finset.mem_inter.mp h).1)), if_neg hf, zero_mul]

private def monoEvent {N : ℕ} (S : Finset (Fin N)) (b₀ : Bool) : Finset (Fin N → Bool) :=
  Finset.univ.filter fun c => ∀ i ∈ S, c i = b₀

private lemma dependsOn_monoEvent {N : ℕ} (S : Finset (Fin N)) (b₀ : Bool) :
    g14ls_DependsOn (monoEvent S b₀) S := by
  intro c₁ c₂ h
  simp only [monoEvent, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun hc i hi => (h i hi) ▸ hc i hi, fun hc i hi => (h i hi).symm ▸ hc i hi⟩

private lemma probW_monoEvent {N : ℕ} (p : ℝ) (S : Finset (Fin N)) (b₀ : Bool) :
    probW p (monoEvent S b₀) = (bitWt p b₀) ^ S.card := by
  let W₁ : ({i : Fin N // i ∈ S} → Bool) → ℝ := fun f => ∏ i, bitWt p (f i)
  let W₂ : ({i : Fin N // i ∉ S} → Bool) → ℝ := fun g => ∏ i, bitWt p (g i)
  have hW₂_sum : ∑ g, W₂ g = 1 := by
    dsimp only [W₂]
    rw [← Fintype.prod_sum (fun (_ : {i : Fin N // i ∉ S}) (b : Bool) => bitWt p b)]
    simp only [bitWt_sum, Finset.prod_const_one]
  have hrew : probW p (monoEvent S b₀) =
      ∑ fg : ({i : Fin N // i ∈ S} → Bool) × ({i : Fin N // i ∉ S} → Bool),
        if (splitCfg S).symm fg ∈ monoEvent S b₀ then W₁ fg.1 * W₂ fg.2 else 0 := by
    unfold probW
    have h1 : ∑ c ∈ monoEvent S b₀, cfgWt p c =
        ∑ c : Fin N → Bool, if c ∈ monoEvent S b₀ then cfgWt p c else 0 := by
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    rw [h1]
    symm
    refine Fintype.sum_equiv (splitCfg S).symm _ _ fun ⟨f, g⟩ => ?_
    dsimp only [W₁, W₂]
    rw [cfgWt_splitCfg]
  rw [hrew, Fintype.sum_prod_type]
  have hmem : ∀ f g, (splitCfg S).symm (f, g) ∈ monoEvent S b₀ ↔ f = fun _ => b₀ := by
    intro f g
    simp only [monoEvent, Finset.mem_filter, Finset.mem_univ, true_and, splitCfg]
    constructor
    · intro h; funext ⟨i, hi⟩; simpa [hi] using h i hi
    · rintro rfl i hi; simp [hi]
  calc ∑ f, ∑ g, (if (splitCfg S).symm (f, g) ∈ monoEvent S b₀ then W₁ f * W₂ g else 0)
      = ∑ f, (if f = fun _ => b₀ then W₁ f else 0) * ∑ g, W₂ g := by
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun g _ => ?_
        by_cases hf : f = fun _ => b₀
        · rw [if_pos ((hmem f g).mpr hf), if_pos hf]
        · rw [if_neg (fun h => hf ((hmem f g).mp h)), if_neg hf, zero_mul]
    _ = ∑ f, if f = fun _ => b₀ then W₁ f else 0 := by simp [hW₂_sum]
    _ = W₁ (fun _ => b₀) := by simp
    _ = (bitWt p b₀) ^ S.card := by
        simp [W₁, Finset.prod_const, Fintype.card_coe]

private theorem asymmetric_lll {N : ℕ} {ι : Type*} [DecidableEq ι]
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (events : Finset ι) (supp : ι → Finset (Fin N)) (bad : ι → Finset (Fin N → Bool))
    (x : ι → ℝ)
    (hdep : ∀ e ∈ events, g14ls_DependsOn (bad e) (supp e))
    (hx0 : ∀ e ∈ events, 0 ≤ x e) (hx1 : ∀ e ∈ events, x e < 1)
    (hlll : ∀ e ∈ events,
      probW p (bad e) ≤ x e *
        ∏ f ∈ events.filter (fun f => f ≠ e ∧ ¬ Disjoint (supp e) (supp f)), (1 - x f)) :
    ∃ c : Fin N → Bool, ∀ e ∈ events, c ∉ bad e := by
  let good : Finset ι → Finset (Fin N → Bool) :=
    fun S => Finset.univ.filter fun c => ∀ f ∈ S, c ∉ bad f
  have hgood_dep : ∀ S ⊆ events, g14ls_DependsOn (good S) (S.biUnion supp) := by
    intro S hS c₁ c₂ hagree
    simp only [good, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor <;> intro hc f hf
    · have := hdep f (hS hf) c₁ c₂ (fun i hi => hagree i (Finset.mem_biUnion.mpr ⟨f, hf, hi⟩))
      exact fun h => hc f hf (this.mpr h)
    · have := hdep f (hS hf) c₁ c₂ (fun i hi => hagree i (Finset.mem_biUnion.mpr ⟨f, hf, hi⟩))
      exact fun h => hc f hf (this.mp h)
  have hgood_insert : ∀ (T : Finset ι) (f : ι), good (insert f T) = good T \ bad f := by
    intro T f; ext c
    simp only [good, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, forall_eq_or_imp]
    tauto
  have hprob_step : ∀ (T : Finset ι) (f : ι),
      probW p (good (insert f T)) + probW p (bad f ∩ good T) = probW p (good T) := by
    intro T f
    rw [hgood_insert]
    unfold probW
    rw [← Finset.sum_union (by
      rw [Finset.disjoint_left]
      intro c hc1 hc2
      exact (Finset.mem_sdiff.mp hc1).2 (Finset.mem_inter.mp hc2).1)]
    congr 1; ext c
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have hmain : ∀ (n : ℕ) (S : Finset ι), S ⊆ events → S.card = n →
      0 < probW p (good S) ∧
      ∀ e ∈ events, e ∉ S → probW p (bad e ∩ good S) ≤ x e * probW p (good S) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro S hS hScard
      have hpos : 0 < probW p (good S) := by
        rcases S.eq_empty_or_nonempty with rfl | ⟨f, hf⟩
        · have hge : good ∅ = Finset.univ := by ext c; simp [good]
          rw [hge, probW_univ]; norm_num
        · let S' := S.erase f
          have hS'sub : S' ⊆ events := (Finset.erase_subset f S).trans hS
          have hS'card : S'.card < n := by
            rw [← hScard]; exact Finset.card_erase_lt_of_mem hf
          have hih := ih S'.card hS'card S' hS'sub rfl
          have hStep := hprob_step S' f
          rw [Finset.insert_erase hf] at hStep
          have hbf := hih.2 f (hS hf) (Finset.notMem_erase f S)
          have h1x : 0 < 1 - x f := sub_pos.mpr (hx1 f (hS hf))
          have : (1 - x f) * probW p (good S') ≤ probW p (good S) := by linarith
          exact lt_of_lt_of_le (mul_pos h1x hih.1) this
      refine ⟨hpos, fun e he heS => ?_⟩
      let Γ := events.filter (fun f => f ≠ e ∧ ¬ Disjoint (supp e) (supp f))
      let S₁ := S.filter (fun f => f ∈ Γ)
      let S₂ := S.filter (fun f => f ∉ Γ)
      have hS_eq : S₁ ∪ S₂ = S := by
        ext f; simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter]; tauto
      have hS₁S₂_disj : Disjoint S₁ S₂ := by
        rw [Finset.disjoint_left]
        intro f hf1 hf2
        exact (Finset.mem_filter.mp hf2).2 (Finset.mem_filter.mp hf1).2
      have hprod_le : ∀ U : Finset ι, U ⊆ S₁ →
          (∏ f ∈ U, (1 - x f)) * probW p (good S₂) ≤ probW p (good (U ∪ S₂)) := by
        intro U
        induction U using Finset.induction_on with
        | empty => intro _; simp
        | @insert f U' hfU' ihU =>
          intro hUsub
          have hfS₁ : f ∈ S₁ := hUsub (Finset.mem_insert_self f U')
          have hfS : f ∈ S := (Finset.mem_filter.mp hfS₁).1
          have hU'sub : U' ⊆ S₁ := (Finset.subset_insert f U').trans hUsub
          have hU'S₂_sub : U' ∪ S₂ ⊆ S := by
            rw [← hS_eq]
            exact Finset.union_subset_union_left hU'sub
          have hf_not : f ∉ U' ∪ S₂ := by
            rw [Finset.mem_union, not_or]
            exact ⟨hfU', Finset.disjoint_left.mp hS₁S₂_disj hfS₁⟩
          have hcard_lt : (U' ∪ S₂).card < n := by
            rw [← hScard]
            exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
              ⟨hU'S₂_sub, fun heq => hf_not (heq ▸ hfS)⟩)
          have hihU := ih (U' ∪ S₂).card hcard_lt (U' ∪ S₂) (hU'S₂_sub.trans hS) rfl
          have hstep := hprob_step (U' ∪ S₂) f
          have hbf := hihU.2 f (hS hfS) hf_not
          have h1x : 0 ≤ 1 - x f := sub_nonneg.mpr (hx1 f (hS hfS)).le
          have hprev := ihU hU'sub
          rw [Finset.insert_union, Finset.prod_insert hfU', mul_assoc]
          have h1 : (1 - x f) * ((∏ g ∈ U', (1 - x g)) * probW p (good S₂)) ≤
              (1 - x f) * probW p (good (U' ∪ S₂)) := mul_le_mul_of_nonneg_left hprev h1x
          linarith
      have hdisj_S₂ : Disjoint (supp e) (S₂.biUnion supp) := by
        rw [Finset.disjoint_biUnion_right]
        intro f hf
        obtain ⟨hfS, hfnotΓ⟩ := Finset.mem_filter.mp hf
        have hfe : f ≠ e := fun h => heS (h ▸ hfS)
        by_contra hnd
        exact hfnotΓ (Finset.mem_filter.mpr ⟨hS hfS, hfe, hnd⟩)
      have hindep : probW p (bad e ∩ good S₂) = probW p (bad e) * probW p (good S₂) :=
        probW_inter_of_disjoint_depends p (hdep e he)
          (hgood_dep S₂ ((Finset.filter_subset _ S).trans hS)) hdisj_S₂
      have hsub_good : bad e ∩ good S ⊆ bad e ∩ good S₂ := by
        intro c hc
        rw [Finset.mem_inter] at hc ⊢
        refine ⟨hc.1, ?_⟩
        simp only [good, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
        exact fun f hf => hc.2 f (Finset.filter_subset _ S hf)
      have hS₁_sub_Γ : S₁ ⊆ Γ := fun f hf => (Finset.mem_filter.mp hf).2
      have hprod_Γ_le : ∏ f ∈ Γ, (1 - x f) ≤ ∏ f ∈ S₁, (1 - x f) := by
        rw [← Finset.prod_sdiff hS₁_sub_Γ]
        have hrest_le : ∏ f ∈ Γ \ S₁, (1 - x f) ≤ 1 :=
          Finset.prod_le_one (fun f hf => sub_nonneg.mpr (hx1 f (Finset.mem_filter.mp (Finset.mem_sdiff.mp hf).1).1).le)
            (fun f hf => by linarith [hx0 f (Finset.mem_filter.mp (Finset.mem_sdiff.mp hf).1).1])
        have hS₁_nn : 0 ≤ ∏ f ∈ S₁, (1 - x f) :=
          Finset.prod_nonneg fun f hf => sub_nonneg.mpr (hx1 f (hS (Finset.mem_filter.mp hf).1)).le
        nlinarith
      have hgoodS₂_nn : 0 ≤ probW p (good S₂) := probW_nonneg hp0 hp1 _
      have hstep1 := probW_mono hp0 hp1 hsub_good
      have hstep2 := hlll e he
      have hstep3 := hprod_le S₁ (Finset.Subset.refl S₁)
      rw [hS_eq] at hstep3
      calc probW p (bad e ∩ good S)
          ≤ probW p (bad e ∩ good S₂) := hstep1
        _ = probW p (bad e) * probW p (good S₂) := hindep
        _ ≤ (x e * ∏ f ∈ Γ, (1 - x f)) * probW p (good S₂) :=
            mul_le_mul_of_nonneg_right hstep2 hgoodS₂_nn
        _ ≤ (x e * ∏ f ∈ S₁, (1 - x f)) * probW p (good S₂) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod_Γ_le (hx0 e he)) hgoodS₂_nn
        _ = x e * ((∏ f ∈ S₁, (1 - x f)) * probW p (good S₂)) := mul_assoc _ _ _
        _ ≤ x e * probW p (good S) := mul_le_mul_of_nonneg_left hstep3 (hx0 e he)
  have hpos := (hmain events.card events (Finset.Subset.refl events) rfl).1
  have hne : (good events).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, probW, Finset.sum_empty] at hpos
    exact lt_irrefl 0 hpos
  obtain ⟨c, hc⟩ := hne
  exact ⟨c, (Finset.mem_filter.mp hc).2⟩

/-! ### Application to `(3, r)` van der Waerden numbers -/

private def redAPs (N : ℕ) : Finset (Bool × ℕ × ℕ) :=
  (((Finset.range N) ×ˢ (Finset.Icc 1 N)).filter fun p => p.1 + 2 * p.2 < N).image
    fun p => (false, p.1, p.2)

private def blueAPs (N r : ℕ) : Finset (Bool × ℕ × ℕ) :=
  (((Finset.range N) ×ˢ (Finset.Icc 1 N)).filter fun p => p.1 + (r - 1) * p.2 < N).image
    fun p => (true, p.1, p.2)

private def apSupp (N r : ℕ) (e : Bool × ℕ × ℕ) : Finset (Fin N) :=
  Finset.univ.filter fun i : Fin N => ∃ j < (if e.1 then r else 3), e.2.1 + j * e.2.2 = i.val

private lemma card_apSupp {N k a d : ℕ} (hd : 1 ≤ d) (hlast : a + (k - 1) * d < N) (hk : 1 ≤ k) :
    (Finset.univ.filter (fun i : Fin N => ∃ j < k, a + j * d = i.val)).card = k := by
  let f : Fin k → Fin N := fun j => ⟨a + j.1 * d, by
    have : j.1 * d ≤ (k - 1) * d := Nat.mul_le_mul_right d (by omega)
    omega⟩
  have hinj : Function.Injective f := by
    intro j₁ j₂ hj
    have hval : a + j₁.1 * d = a + j₂.1 * d := congrArg Fin.val hj
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right (by omega : 0 < d) (by omega))
  have heq : Finset.univ.filter (fun i : Fin N => ∃ j < k, a + j * d = i.val) =
      Finset.univ.image f := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨j, hj, hij⟩; exact ⟨⟨j, hj⟩, Fin.ext hij⟩
    · rintro ⟨⟨j, hj⟩, rfl⟩; exact ⟨j, hj, rfl⟩
  rw [heq, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

private lemma card_red_containing (N r : ℕ) (i : Fin N) :
    ((redAPs N).filter (fun e => i ∈ apSupp N r e)).card ≤ 3 * N := by
  have hsub : (redAPs N).filter (fun e => i ∈ apSupp N r e) ⊆
      ((Finset.range 3) ×ˢ (Finset.Icc 1 N)).image (fun p => (false, i.val - p.1 * p.2, p.2)) := by
    intro e he
    rw [Finset.mem_filter] at he
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he.1
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hp
    have hi := (Finset.mem_filter.mp he.2).2
    dsimp only at hi
    obtain ⟨j, hj, hjeq⟩ := hi
    refine Finset.mem_image.mpr ⟨(j, p.2), Finset.mem_product.mpr ⟨Finset.mem_range.mpr hj,
      Finset.mem_Icc.mpr hp.1.2⟩, ?_⟩
    have hsub_eq : i.val - j * p.2 = p.1 := by omega
    simp [hsub_eq]
  calc ((redAPs N).filter (fun e => i ∈ apSupp N r e)).card
      ≤ (((Finset.range 3) ×ˢ (Finset.Icc 1 N)).image _).card := Finset.card_le_card hsub
    _ ≤ ((Finset.range 3) ×ˢ (Finset.Icc 1 N)).card := Finset.card_image_le
    _ = 3 * N := by simp [Finset.card_product]

private lemma card_blue_containing (N r : ℕ) (hr : 2 ≤ r) (i : Fin N) :
    ((blueAPs N r).filter (fun e => i ∈ apSupp N r e)).card ≤ 2 * N := by
  have hsub : (blueAPs N r).filter (fun e => i ∈ apSupp N r e) ⊆
      ((Finset.range r) ×ˢ (Finset.Icc 1 (N / (r - 1)))).image
        (fun p => (true, i.val - p.1 * p.2, p.2)) := by
    intro e he
    rw [Finset.mem_filter] at he
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he.1
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hp
    have hd_le : p.2 ≤ N / (r - 1) := by
      rw [Nat.le_div_iff_mul_le (by omega : 0 < r - 1)]
      have : p.2 * (r - 1) = (r - 1) * p.2 := Nat.mul_comm _ _
      omega
    have hi := (Finset.mem_filter.mp he.2).2
    dsimp only at hi
    obtain ⟨j, hj, hjeq⟩ := hi
    refine Finset.mem_image.mpr ⟨(j, p.2), Finset.mem_product.mpr ⟨Finset.mem_range.mpr hj,
      Finset.mem_Icc.mpr ⟨hp.1.2.1, hd_le⟩⟩, ?_⟩
    have hsub_eq : i.val - j * p.2 = p.1 := by omega
    simp [hsub_eq]
  have hmul : r * (N / (r - 1)) ≤ 2 * N := by
    have h1 : r ≤ 2 * (r - 1) := by omega
    have h2 : r * (N / (r - 1)) ≤ 2 * (r - 1) * (N / (r - 1)) := Nat.mul_le_mul_right _ h1
    have h3 : (r - 1) * (N / (r - 1)) ≤ N := Nat.mul_div_le N (r - 1)
    have h4 : 2 * (r - 1) * (N / (r - 1)) = 2 * ((r - 1) * (N / (r - 1))) := Nat.mul_assoc 2 (r - 1) _
    omega
  calc ((blueAPs N r).filter (fun e => i ∈ apSupp N r e)).card
      ≤ (((Finset.range r) ×ˢ (Finset.Icc 1 (N / (r - 1)))).image _).card := Finset.card_le_card hsub
    _ ≤ ((Finset.range r) ×ˢ (Finset.Icc 1 (N / (r - 1)))).card := Finset.card_image_le
    _ = r * (N / (r - 1)) := by simp [Finset.card_product]
    _ ≤ 2 * N := hmul

private lemma exp_neg_two_mul_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    Real.exp (-(2 * t)) ≤ 1 - t := by
  have h1t : 0 < 1 - t := by linarith
  have hprod : 1 ≤ (1 - t) * (1 + 2 * t) := by nlinarith
  have h1 : (1 - t)⁻¹ ≤ 1 + 2 * t := by
    calc (1 - t)⁻¹ = (1 - t)⁻¹ * 1 := (mul_one _).symm
      _ ≤ (1 - t)⁻¹ * ((1 - t) * (1 + 2 * t)) :=
          mul_le_mul_of_nonneg_left hprod (inv_nonneg.mpr h1t.le)
      _ = 1 + 2 * t := by rw [← mul_assoc, inv_mul_cancel₀ h1t.ne', one_mul]
  have hinv : (1 - t)⁻¹ ≤ Real.exp (2 * t) :=
    h1.trans (by linarith [Real.add_one_le_exp (2 * t)])
  rw [Real.exp_neg]
  exact inv_le_of_inv_le₀ h1t hinv

private lemma exp_two_lt_eight : Real.exp 2 < 8 := by
  have he : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he0 : 0 < Real.exp 1 := Real.exp_pos 1
  have h2 : Real.exp 2 = (Real.exp 1) ^ 2 := by
    have := Real.exp_nat_mul (1 : ℝ) 2
    simpa using this
  rw [h2]; nlinarith

private lemma exp_one_third_lt_two : Real.exp ((1 : ℝ) / 3) < 2 := by
  have he : Real.exp 1 < 8 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h3 : (Real.exp ((1 : ℝ) / 3)) ^ 3 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]; norm_num
  have hpos : 0 < Real.exp ((1 : ℝ) / 3) := Real.exp_pos _
  nlinarith [sq_nonneg (Real.exp ((1 : ℝ) / 3) - 2)]

private lemma W_three_gt_of_good_cfg {N r : ℕ} (hr : 2 ≤ r)
    (c : Fin N → Bool)
    (hgood : ∀ e ∈ redAPs N ∪ blueAPs N r, c ∉ monoEvent (apSupp N r e) e.1) :
    N < W 3 r := by
  have hgt : ∀ M ∈ mixedMonoAPGuaranteeSet 3 r, N + 1 ≤ M := by
    intro M hM
    by_contra hMN
    push_neg at hMN
    have hMle : M ≤ N := by omega
    let coloring : Icc 1 M → Fin 2 := fun x =>
      if c ⟨x.1 - 1, by have := x.2.1; have := x.2.2; omega⟩ then 1 else 0
    rcases hM coloring with ⟨s, ⟨a, d, hcard, heq⟩, hcol⟩ | ⟨s, ⟨a, d, hcard, heq⟩, hcol⟩
    · have hd : d ≠ 0 := by
        intro hd0
        have hsub : ({(s' : ℕ) | s' ∈ s} : Set ℕ) ⊆ {a} := by
          rw [heq]; rintro x ⟨n, -, rfl⟩; simp [hd0]
        have hle := ENat.card_le_card_of_injective (Set.inclusion_injective hsub)
        rw [hcard] at hle; simp at hle
      have hpt : ∀ j < 3, ∃ x ∈ s, x.1 = a + j * d := by
        intro j hj
        have hmem : a + j * d ∈ ({(s' : ℕ) | s' ∈ s} : Set ℕ) := by
          rw [heq]; exact ⟨j, by exact_mod_cast hj, by simp [smul_eq_mul]⟩
        obtain ⟨x, hx, hxe⟩ := hmem
        exact ⟨x, hx, hxe⟩
      obtain ⟨x0, -, hx0⟩ := hpt 0 (by omega)
      obtain ⟨x2, -, hx2⟩ := hpt 2 (by omega)
      have ha1 : 1 ≤ a := by have := x0.2.1; omega
      have hlast : (a - 1) + 2 * d < N := by have := x2.2.2; omega
      have he_mem : (false, a - 1, d) ∈ redAPs N ∪ blueAPs N r := by
        refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(a - 1, d), ?_, rfl⟩)
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
        exact ⟨⟨by omega, ⟨by omega, by omega⟩⟩, hlast⟩
      refine hgood _ he_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ c, fun i hi => ?_⟩)
      have hi' := (Finset.mem_filter.mp hi).2
      dsimp only at hi'
      obtain ⟨j, hj, hjeq⟩ := hi'
      obtain ⟨xj, hxj, hxjeq⟩ := hpt j hj
      have hc0 := hcol xj hxj
      dsimp only [coloring] at hc0
      have hidx : (⟨xj.1 - 1, by have := xj.2.1; have := xj.2.2; omega⟩ : Fin N) = i :=
        Fin.ext (by dsimp only; omega)
      rw [hidx] at hc0
      cases hci : c i
      · rfl
      · rw [hci] at hc0; simp at hc0
    · have hd : d ≠ 0 := by
        intro hd0
        have hsub : ({(s' : ℕ) | s' ∈ s} : Set ℕ) ⊆ {a} := by
          rw [heq]; rintro x ⟨n, -, rfl⟩; simp [hd0]
        have hle := ENat.card_le_card_of_injective (Set.inclusion_injective hsub)
        rw [hcard] at hle
        have h1 : ENat.card ({a} : Set ℕ) = 1 := by simp
        rw [h1] at hle
        have hr1 : r ≤ 1 := by exact_mod_cast hle
        omega
      have hpt : ∀ j < r, ∃ x ∈ s, x.1 = a + j * d := by
        intro j hj
        have hmem : a + j * d ∈ ({(s' : ℕ) | s' ∈ s} : Set ℕ) := by
          rw [heq]; exact ⟨j, by exact_mod_cast hj, by simp [smul_eq_mul]⟩
        obtain ⟨x, hx, hxe⟩ := hmem
        exact ⟨x, hx, hxe⟩
      obtain ⟨x0, -, hx0⟩ := hpt 0 (by omega)
      obtain ⟨xL, -, hxL⟩ := hpt (r - 1) (by omega)
      have ha1 : 1 ≤ a := by have := x0.2.1; omega
      have hlast : (a - 1) + (r - 1) * d < N := by have := xL.2.2; omega
      have hd_le_N : d ≤ N := by
        have h1d : 1 * d ≤ (r - 1) * d := Nat.mul_le_mul_right d (by omega)
        omega
      have he_mem : (true, a - 1, d) ∈ redAPs N ∪ blueAPs N r := by
        refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(a - 1, d), ?_, rfl⟩)
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
        exact ⟨⟨by omega, ⟨by omega, hd_le_N⟩⟩, hlast⟩
      refine hgood _ he_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ c, fun i hi => ?_⟩)
      have hi' := (Finset.mem_filter.mp hi).2
      dsimp only at hi'
      obtain ⟨j, hj, hjeq⟩ := hi'
      obtain ⟨xj, hxj, hxjeq⟩ := hpt j hj
      have hc1 := hcol xj hxj
      dsimp only [coloring] at hc1
      have hidx : (⟨xj.1 - 1, by have := xj.2.1; have := xj.2.2; omega⟩ : Fin N) = i :=
        Fin.ext (by dsimp only; omega)
      rw [hidx] at hc1
      cases hci : c i
      · rw [hci] at hc1; simp at hc1
      · rfl
  exact Nat.lt_of_succ_le (le_csInf (OpenProofs.Lib.mixedMonoAPGuaranteeSet_nonempty 3 r) hgt)

private lemma W_three_gt_lll {N r : ℕ} (hr : 10 ≤ r) (hN : 10 ≤ N)
    (hNle : (N : ℝ) ≤ ((r : ℝ) / Real.log r) ^ 2 / 10000) :
    N < W 3 r := by
  have hrR : (10 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hNR : (10 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlogr_ge1 : (1 : ℝ) ≤ Real.log (r : ℝ) := by
    have : Real.exp 1 ≤ (r : ℝ) := le_trans (le_trans Real.exp_one_lt_d9.le (by norm_num)) hrR
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) this
  have hsqrtN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (by linarith)
  have hsqrtN_ge1 : 1 ≤ Real.sqrt (N : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
  let p : ℝ := 1 / (10 * Real.sqrt (N : ℝ))
  let xA : ℝ := p / (12 * (N : ℝ))
  let xB : ℝ := 1 / (12 * (r : ℝ) * (N : ℝ))
  have hp0 : 0 < p := by positivity
  have hp_le : p ≤ 1 / 10 := by
    dsimp only [p]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hxA0 : 0 ≤ xA := by positivity
  have hxA_half : xA ≤ 1 / 2 := by
    dsimp only [xA]
    have : p ≤ 6 * (N : ℝ) := by linarith
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hxB0 : 0 ≤ xB := by positivity
  have hxB_half : xB ≤ 1 / 2 := by
    dsimp only [xB]
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  let events := redAPs N ∪ blueAPs N r
  let x : Bool × ℕ × ℕ → ℝ := fun e => if e.1 then xB else xA
  have hne_exists : ∃ c : Fin N → Bool, ∀ e ∈ events, c ∉ monoEvent (apSupp N r e) e.1 := by
    refine asymmetric_lll p hp0.le (by linarith) events (apSupp N r)
      (fun e => monoEvent (apSupp N r e) e.1) x
      (fun e _ => dependsOn_monoEvent _ _)
      (fun e _ => by dsimp [x]; split_ifs <;> linarith)
      (fun e _ => by dsimp [x]; split_ifs <;> linarith)
      (fun e he => ?_)
    let Γ := events.filter (fun f => f ≠ e ∧ ¬ Disjoint (apSupp N r e) (apSupp N r f))
    let ΓA := Γ.filter (fun f => f.1 = false)
    let ΓB := Γ.filter (fun f => f.1 = true)
    have hΓ_union : ΓA ∪ ΓB = Γ := by
      ext f; simp only [ΓA, ΓB, Finset.mem_union, Finset.mem_filter]
      cases f.1 <;> simp
    have hΓ_disj : Disjoint ΓA ΓB := by
      rw [Finset.disjoint_left]
      intro f hf1 hf2
      have h1 := (Finset.mem_filter.mp hf1).2
      have h2 := (Finset.mem_filter.mp hf2).2
      rw [h1] at h2; cases h2
    have hprod_split : ∏ f ∈ Γ, (1 - x f) = (1 - xA) ^ ΓA.card * (1 - xB) ^ ΓB.card := by
      rw [← hΓ_union, Finset.prod_union hΓ_disj]
      congr 1
      · calc ∏ f ∈ ΓA, (1 - x f) = ∏ _ ∈ ΓA, (1 - xA) :=
              Finset.prod_congr rfl fun f hf => by simp [x, (Finset.mem_filter.mp hf).2]
          _ = (1 - xA) ^ ΓA.card := by simp
      · calc ∏ f ∈ ΓB, (1 - x f) = ∏ _ ∈ ΓB, (1 - xB) :=
              Finset.prod_congr rfl fun f hf => by simp [x, (Finset.mem_filter.mp hf).2]
          _ = (1 - xB) ^ ΓB.card := by simp
    have hΓA_card : ΓA.card ≤ (apSupp N r e).card * (3 * N) := by
      have hsub : ΓA ⊆ (apSupp N r e).biUnion (fun i => (redAPs N).filter (fun f => i ∈ apSupp N r f)) := by
        intro f hf
        obtain ⟨hfΓ, hff⟩ := Finset.mem_filter.mp hf
        obtain ⟨hfEv, -, hnd⟩ := Finset.mem_filter.mp hfΓ
        rw [Finset.not_disjoint_iff] at hnd
        obtain ⟨i, hie, hif⟩ := hnd
        refine Finset.mem_biUnion.mpr ⟨i, hie, Finset.mem_filter.mpr ⟨?_, hif⟩⟩
        rcases Finset.mem_union.mp hfEv with hred | hblue
        · exact hred
        · obtain ⟨_, _, hfeq⟩ := Finset.mem_image.mp hblue
          rw [← hfeq] at hff; cases hff
      calc ΓA.card
          ≤ ((apSupp N r e).biUnion (fun i => (redAPs N).filter (fun f => i ∈ apSupp N r f))).card :=
            Finset.card_le_card hsub
        _ ≤ ∑ i ∈ apSupp N r e, ((redAPs N).filter (fun f => i ∈ apSupp N r f)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _ ∈ apSupp N r e, (3 * N) :=
            Finset.sum_le_sum fun i _ => card_red_containing N r i
        _ = (apSupp N r e).card * (3 * N) := by simp
    have hΓB_card : ΓB.card ≤ (apSupp N r e).card * (2 * N) := by
      have hsub : ΓB ⊆ (apSupp N r e).biUnion (fun i => (blueAPs N r).filter (fun f => i ∈ apSupp N r f)) := by
        intro f hf
        obtain ⟨hfΓ, hft⟩ := Finset.mem_filter.mp hf
        obtain ⟨hfEv, -, hnd⟩ := Finset.mem_filter.mp hfΓ
        rw [Finset.not_disjoint_iff] at hnd
        obtain ⟨i, hie, hif⟩ := hnd
        refine Finset.mem_biUnion.mpr ⟨i, hie, Finset.mem_filter.mpr ⟨?_, hif⟩⟩
        rcases Finset.mem_union.mp hfEv with hred | hblue
        · obtain ⟨_, _, hfeq⟩ := Finset.mem_image.mp hred
          rw [← hfeq] at hft; cases hft
        · exact hblue
      calc ΓB.card
          ≤ ((apSupp N r e).biUnion (fun i => (blueAPs N r).filter (fun f => i ∈ apSupp N r f))).card :=
            Finset.card_le_card hsub
        _ ≤ ∑ i ∈ apSupp N r e, ((blueAPs N r).filter (fun f => i ∈ apSupp N r f)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _ ∈ apSupp N r e, (2 * N) :=
            Finset.sum_le_sum fun i _ => card_blue_containing N r (by omega) i
        _ = (apSupp N r e).card * (2 * N) := by simp
    rw [probW_monoEvent, hprod_split]
    have h1xA_ge : Real.exp (-(2 * xA)) ≤ 1 - xA := exp_neg_two_mul_le hxA0 hxA_half
    have h1xB_ge : Real.exp (-(2 * xB)) ≤ 1 - xB := exp_neg_two_mul_le hxB0 hxB_half
    have h1xA_nn : 0 ≤ 1 - xA := by linarith
    have h1xB_nn : 0 ≤ 1 - xB := by linarith
    rcases Finset.mem_union.mp he with hred | hblue
    · obtain ⟨⟨a, d⟩, hp_mem, rfl⟩ := Finset.mem_image.mp hred
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hp_mem
      have hcard3 : (apSupp N r (false, a, d)).card = 3 := by
        simpa [apSupp] using card_apSupp (k := 3) hp_mem.1.2.1 (by simpa using hp_mem.2) (by omega)
      rw [hcard3] at hΓA_card hΓB_card
      have hA_pow : (1 - xA) ^ (9 * N) ≤ (1 - xA) ^ ΓA.card :=
        pow_le_pow_of_le_one h1xA_nn (by linarith) (by omega)
      have hB_pow : (1 - xB) ^ (6 * N) ≤ (1 - xB) ^ ΓB.card :=
        pow_le_pow_of_le_one h1xB_nn (by linarith) (by omega)
      have hA_exp : Real.exp (-((9 * N : ℕ) * (2 * xA))) ≤ (1 - xA) ^ (9 * N) := by
        rw [show -((9 * N : ℕ) * (2 * xA)) = (9 * N : ℕ) * (-(2 * xA)) by ring, Real.exp_nat_mul]
        exact pow_le_pow_left₀ (Real.exp_pos _).le h1xA_ge _
      have hB_exp : Real.exp (-((6 * N : ℕ) * (2 * xB))) ≤ (1 - xB) ^ (6 * N) := by
        rw [show -((6 * N : ℕ) * (2 * xB)) = (6 * N : ℕ) * (-(2 * xB)) by ring, Real.exp_nat_mul]
        exact pow_le_pow_left₀ (Real.exp_pos _).le h1xB_ge _
      have hexp_bound : (1 : ℝ) / 8 ≤ Real.exp (-((9 * N : ℕ) * (2 * xA))) *
          Real.exp (-((6 * N : ℕ) * (2 * xB))) := by
        rw [← Real.exp_add]
        have hsum_le : (9 * N : ℕ) * (2 * xA) + (6 * N : ℕ) * (2 * xB) ≤ 2 := by
          dsimp only [xA, xB]
          push_cast
          have hN0 : (N : ℝ) ≠ 0 := by linarith
          have hr0 : (r : ℝ) ≠ 0 := by linarith
          have h1 : 9 * (N : ℝ) * (2 * (p / (12 * (N : ℝ)))) = (3 / 2) * p := by
            field_simp [hN0]; ring
          have h2 : 6 * (N : ℝ) * (2 * (1 / (12 * (r : ℝ) * (N : ℝ)))) = 1 / (r : ℝ) := by
            field_simp [hN0, hr0]; norm_num
          have h1r : 1 / (r : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
          linarith
        calc (1 : ℝ) / 8 ≤ (Real.exp 2)⁻¹ := by
              rw [one_div]; exact inv_anti₀ (Real.exp_pos 2) exp_two_lt_eight.le
          _ = Real.exp (-2) := (Real.exp_neg 2).symm
          _ ≤ Real.exp (-((9 * N : ℕ) * (2 * xA)) + -((6 * N : ℕ) * (2 * xB))) :=
              Real.exp_le_exp.mpr (by linarith)
      have hp3_le : p ^ 3 ≤ xA * (1 / 8) := by
        dsimp only [xA, p]
        have hsqN : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt (by linarith)
        have h3 : (1 / (10 * Real.sqrt (N : ℝ))) ^ 3 =
            1 / (1000 * (N : ℝ) * Real.sqrt (N : ℝ)) := by
          rw [div_pow, one_pow, mul_pow, show Real.sqrt (N : ℝ) ^ 3 =
            Real.sqrt (N : ℝ) ^ 2 * Real.sqrt (N : ℝ) by ring, hsqN]
          ring
        have hrhs : 1 / (10 * Real.sqrt (N : ℝ)) / (12 * (N : ℝ)) * (1 / 8) =
            1 / (960 * (N : ℝ) * Real.sqrt (N : ℝ)) := by
          field_simp [hsqrtN_pos.ne', (show (N : ℝ) ≠ 0 by linarith)]; ring
        rw [h3, hrhs]
        exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
      change p ^ (apSupp N r (false, a, d)).card ≤ xA * ((1 - xA) ^ ΓA.card * (1 - xB) ^ ΓB.card)
      rw [hcard3]
      calc p ^ 3 ≤ xA * (1 / 8) := hp3_le
        _ ≤ xA * (Real.exp (-((9 * N : ℕ) * (2 * xA))) *
            Real.exp (-((6 * N : ℕ) * (2 * xB)))) := mul_le_mul_of_nonneg_left hexp_bound hxA0
        _ ≤ xA * ((1 - xA) ^ (9 * N) * (1 - xB) ^ (6 * N)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hA_exp hB_exp (Real.exp_pos _).le (pow_nonneg h1xA_nn _)) hxA0
        _ ≤ xA * ((1 - xA) ^ ΓA.card * (1 - xB) ^ ΓB.card) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hA_pow hB_pow (pow_nonneg h1xB_nn _) (pow_nonneg h1xA_nn _)) hxA0
    · obtain ⟨⟨a, d⟩, hp_mem, rfl⟩ := Finset.mem_image.mp hblue
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hp_mem
      have hcardr : (apSupp N r (true, a, d)).card = r := by
        simpa [apSupp] using card_apSupp (k := r) hp_mem.1.2.1 hp_mem.2 (by omega)
      rw [hcardr] at hΓA_card hΓB_card
      have hA_pow : (1 - xA) ^ (3 * r * N) ≤ (1 - xA) ^ ΓA.card :=
        pow_le_pow_of_le_one h1xA_nn (by linarith) (by
          have : r * (3 * N) = 3 * r * N := by ring
          omega)
      have hB_pow : (1 - xB) ^ (2 * r * N) ≤ (1 - xB) ^ ΓB.card :=
        pow_le_pow_of_le_one h1xB_nn (by linarith) (by
          have : r * (2 * N) = 2 * r * N := by ring
          omega)
      have hA_exp : Real.exp (-((3 * r * N : ℕ) * (2 * xA))) ≤ (1 - xA) ^ (3 * r * N) := by
        rw [show -((3 * r * N : ℕ) * (2 * xA)) = (3 * r * N : ℕ) * (-(2 * xA)) by ring, Real.exp_nat_mul]
        exact pow_le_pow_left₀ (Real.exp_pos _).le h1xA_ge _
      have hB_exp : Real.exp (-((2 * r * N : ℕ) * (2 * xB))) ≤ (1 - xB) ^ (2 * r * N) := by
        rw [show -((2 * r * N : ℕ) * (2 * xB)) = (2 * r * N : ℕ) * (-(2 * xB)) by ring, Real.exp_nat_mul]
        exact pow_le_pow_left₀ (Real.exp_pos _).le h1xB_ge _
      have hlhs_exp : (1 - p) ^ r ≤ Real.exp (-(r * p)) := by
        have h1 : 1 - p ≤ Real.exp (-p) := by linarith [Real.add_one_le_exp (-p)]
        rw [show -(r * p) = (r : ℕ) * (-p) by ring, Real.exp_nat_mul]
        exact pow_le_pow_left₀ (by linarith) h1 r
      have hsqrtN_le : Real.sqrt (N : ℝ) ≤ (r : ℝ) / (100 * Real.log (r : ℝ)) := by
        have hsq : ((r : ℝ) / (100 * Real.log (r : ℝ))) ^ 2 =
            ((r : ℝ) / Real.log (r : ℝ)) ^ 2 / 10000 := by ring
        rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (r : ℝ) / (100 * Real.log (r : ℝ)))]
        exact Real.sqrt_le_sqrt (hsq ▸ hNle)
      have hpr_ge : 5 * Real.log (r : ℝ) ≤ (1 / 2) * (r : ℝ) * p := by
        dsimp only [p]
        have h1 : 20 * Real.sqrt (N : ℝ) ≤ (r : ℝ) / (5 * Real.log (r : ℝ)) := by
          have : 20 * ((r : ℝ) / (100 * Real.log (r : ℝ))) = (r : ℝ) / (5 * Real.log (r : ℝ)) := by ring
          linarith
        have h2 : 5 * Real.log (r : ℝ) * (20 * Real.sqrt (N : ℝ)) ≤ (r : ℝ) := by
          have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 5 * Real.log (r : ℝ))
          have hcancel : 5 * Real.log (r : ℝ) * ((r : ℝ) / (5 * Real.log (r : ℝ))) = (r : ℝ) := by
            field_simp [(show Real.log (r : ℝ) ≠ 0 by linarith)]
          linarith
        have h3 : (1 / 2) * (r : ℝ) * (1 / (10 * Real.sqrt (N : ℝ))) =
            (r : ℝ) / (20 * Real.sqrt (N : ℝ)) := by ring
        rw [h3, le_div_iff₀ (by positivity)]
        linarith
      have hN_le_r2 : (N : ℝ) ≤ (r : ℝ) ^ 2 := by
        have h1 : ((r : ℝ) / Real.log (r : ℝ)) ^ 2 ≤ (r : ℝ) ^ 2 := by
          rw [div_pow]
          exact div_le_self (by positivity) (by nlinarith)
        linarith
      have h12_le : 12 * Real.exp ((1 : ℝ) / 3) * (r : ℝ) * (N : ℝ) ≤ Real.exp ((1 / 2) * (r : ℝ) * p) := by
        have hr5 : (r : ℝ) ^ 5 = Real.exp (5 * Real.log (r : ℝ)) := by
          rw [show (5 : ℝ) * Real.log (r : ℝ) = ((5 : ℕ) : ℝ) * Real.log (r : ℝ) by norm_num,
            Real.exp_nat_mul, Real.exp_log (by linarith)]
        calc 12 * Real.exp ((1 : ℝ) / 3) * (r : ℝ) * (N : ℝ)
            ≤ 12 * 2 * (r : ℝ) * (r : ℝ) ^ 2 := by
              have h1 : 12 * Real.exp ((1 : ℝ) / 3) ≤ 12 * 2 := by linarith [exp_one_third_lt_two]
              have h2 : 12 * Real.exp ((1 : ℝ) / 3) * (r : ℝ) ≤ 12 * 2 * (r : ℝ) :=
                mul_le_mul_of_nonneg_right h1 (by linarith)
              exact mul_le_mul h2 hN_le_r2 (by linarith) (by positivity)
          _ ≤ (r : ℝ) ^ 5 := by
              have hr2 : (24 : ℝ) ≤ (r : ℝ) ^ 2 := by nlinarith
              have hr3 : (0 : ℝ) ≤ (r : ℝ) ^ 3 := by positivity
              calc 12 * 2 * (r : ℝ) * (r : ℝ) ^ 2 = 24 * (r : ℝ) ^ 3 := by ring
                _ ≤ (r : ℝ) ^ 2 * (r : ℝ) ^ 3 := mul_le_mul_of_nonneg_right hr2 hr3
                _ = (r : ℝ) ^ 5 := by ring
          _ = Real.exp (5 * Real.log (r : ℝ)) := hr5
          _ ≤ Real.exp ((1 / 2) * (r : ℝ) * p) := Real.exp_le_exp.mpr hpr_ge
      have hkey : Real.exp (-(r * p)) ≤
          xB * (Real.exp (-((3 * r * N : ℕ) * (2 * xA))) *
                Real.exp (-((2 * r * N : ℕ) * (2 * xB)))) := by
        rw [← Real.exp_add]
        have hN0 : (N : ℝ) ≠ 0 := by linarith
        have hr0 : (r : ℝ) ≠ 0 := by linarith
        have h1 : (3 * r * N : ℕ) * (2 * xA) = (1 / 2) * (r : ℝ) * p := by
          dsimp only [xA]; push_cast; field_simp [hN0]; ring
        have h2 : (2 * r * N : ℕ) * (2 * xB) = (1 : ℝ) / 3 := by
          dsimp only [xB]; push_cast; field_simp [hN0, hr0]; ring
        rw [h1, h2]
        dsimp only [xB]
        rw [one_div, mul_comm (12 * (r : ℝ) * (N : ℝ))⁻¹, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
        have hmul := mul_le_mul_of_nonneg_left h12_le (Real.exp_pos (-(r * p))).le
        have hcancel : Real.exp (-(r * p)) * Real.exp ((1 / 2) * (r : ℝ) * p) =
            Real.exp (-((1 / 2) * (r : ℝ) * p)) := by
          rw [← Real.exp_add]; congr 1; ring
        have hmul2 := mul_le_mul_of_nonneg_right hmul (Real.exp_pos (-((1 : ℝ) / 3))).le
        have hl : Real.exp (-(r * p)) * (12 * Real.exp ((1 : ℝ) / 3) * (r : ℝ) * (N : ℝ)) *
            Real.exp (-((1 : ℝ) / 3)) = Real.exp (-(r * p)) * (12 * (r : ℝ) * (N : ℝ)) := by
          have he13 : Real.exp ((1 : ℝ) / 3) * Real.exp (-((1 : ℝ) / 3)) = 1 := by
            rw [← Real.exp_add]; norm_num
          calc Real.exp (-(r * p)) * (12 * Real.exp ((1 : ℝ) / 3) * (r : ℝ) * (N : ℝ)) *
                Real.exp (-((1 : ℝ) / 3))
              = Real.exp (-(r * p)) * (12 * (r : ℝ) * (N : ℝ)) *
                (Real.exp ((1 : ℝ) / 3) * Real.exp (-((1 : ℝ) / 3))) := by ring
            _ = Real.exp (-(r * p)) * (12 * (r : ℝ) * (N : ℝ)) := by rw [he13, mul_one]
        rw [hl, hcancel, ← Real.exp_add] at hmul2
        exact hmul2
      change (1 - p) ^ (apSupp N r (true, a, d)).card ≤ xB * ((1 - xA) ^ ΓA.card * (1 - xB) ^ ΓB.card)
      rw [hcardr]
      calc (1 - p) ^ r ≤ Real.exp (-(r * p)) := hlhs_exp
        _ ≤ xB * (Real.exp (-((3 * r * N : ℕ) * (2 * xA))) *
            Real.exp (-((2 * r * N : ℕ) * (2 * xB)))) := hkey
        _ ≤ xB * ((1 - xA) ^ (3 * r * N) * (1 - xB) ^ (2 * r * N)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hA_exp hB_exp (Real.exp_pos _).le (pow_nonneg h1xA_nn _)) hxB0
        _ ≤ xB * ((1 - xA) ^ ΓA.card * (1 - xB) ^ ΓB.card) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hA_pow hB_pow (pow_nonneg h1xB_nn _) (pow_nonneg h1xA_nn _)) hxB0
  obtain ⟨c, hc⟩ := hne_exists
  exact W_three_gt_of_good_cfg (by omega) c hc

theorem green_14_lower_bound_li_shu :
    (fun (r : ℕ) => ((r : ℝ) / Real.log r) ^ 2) =O[atTop] (fun r => (W 3 r : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨10000, Filter.eventually_atTop.mpr ⟨10 ^ 12, fun r hr => ?_⟩⟩
  have hrR : (10 ^ 12 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (r : ℝ) := Real.log_pos (by linarith)
  have hlog_le : Real.log (r : ℝ) ≤ 2 * Real.sqrt (r : ℝ) := by
    have h1 : Real.log (Real.sqrt (r : ℝ)) ≤ Real.sqrt (r : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hr_pos)
    rw [Real.log_sqrt hr_pos.le] at h1
    linarith
  have hsqrt_ge : (10 ^ 6 : ℝ) ≤ Real.sqrt (r : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10 ^ 6)]
    exact Real.sqrt_le_sqrt (by norm_num; linarith)
  have hratio : (500000 : ℝ) ≤ (r : ℝ) / Real.log (r : ℝ) := by
    rw [le_div_iff₀ hlog_pos]
    have hsq : Real.sqrt (r : ℝ) * Real.sqrt (r : ℝ) = (r : ℝ) := Real.mul_self_sqrt hr_pos.le
    nlinarith
  let N := Nat.floor (((r : ℝ) / Real.log (r : ℝ)) ^ 2 / 10000)
  have hval_ge : (10 : ℝ) ≤ ((r : ℝ) / Real.log (r : ℝ)) ^ 2 / 10000 := by nlinarith
  have hN10 : 10 ≤ N := Nat.le_floor hval_ge
  have hNle : (N : ℝ) ≤ ((r : ℝ) / Real.log (r : ℝ)) ^ 2 / 10000 :=
    Nat.floor_le (by positivity)
  have hNgt : ((r : ℝ) / Real.log (r : ℝ)) ^ 2 / 10000 < (N : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hWgt : N < W 3 r := W_three_gt_lll (by omega) hN10 hNle
  have hWge : (N : ℝ) + 1 ≤ (W 3 r : ℝ) := by exact_mod_cast (by omega : N + 1 ≤ W 3 r)
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  linarith

end OpenProofs.Green14
