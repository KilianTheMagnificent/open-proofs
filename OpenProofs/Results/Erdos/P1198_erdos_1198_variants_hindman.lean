import FormalConjectures.ErdosProblems.«1198»

/-!
# `Erdos1198.erdos_1198.variants.hindman`

Upstream: `Erdos1198.erdos_1198.variants.hindman` (category research solved), `FormalConjectures/ErdosProblems/1198.lean` line 64.
Proof idea: Galvin–Glazer idempotent ultrafilter proof of Hindman's theorem. Equip `Ultrafilter ℕ`
with the Stone–Čech compact Hausdorff topology and associative operation
`p + q := p.bind (fun x => q.map (x + ·))`, which is continuous in its left argument `p`. Inside
the nonempty closed subsemigroup `K₀ = { p | ∀ m, { n | m < n } ∈ p }` (containing `hyperfilter ℕ`),
Zorn's lemma (`zorn_superset_nonempty`) and compactness produce a minimal nonempty closed
subsemigroup `M`, and right-translation minimality yields an idempotent `p ∈ M` with `p + p = p`.
Given `c : ℕ → Fin 2`, pick `col` with `C₀ = { n | c n = col } ∈ p`, then iteratively choose via
`Nat.rec` strictly increasing positive `a n ∈ B n ∩ (B n)⋆` with `B (n + 1) = B n ∩ { y | a n + y ∈ B n }`.
Induction on `T.card` shows `∑ i ∈ T, a i ∈ B (T.min' hT) ⊆ C₀` for every nonempty `T : Finset ℕ`.
-/

open Finset
open Erdos1198

namespace OpenProofs.Erdos1198

private def erdos1198_shift (q : Ultrafilter ℕ) (A : Set ℕ) : Set ℕ :=
  { x : ℕ | { y : ℕ | x + y ∈ A } ∈ q }

private def erdos1198_uadd (p q : Ultrafilter ℕ) : Ultrafilter ℕ :=
  p.bind fun x => q.map (x + ·)

private lemma erdos1198_mem_uadd (p q : Ultrafilter ℕ) (A : Set ℕ) :
    A ∈ erdos1198_uadd p q ↔ erdos1198_shift q A ∈ p := by
  change A ∈ Filter.bind (p : Filter ℕ) (fun x => ((q.map (x + ·) : Ultrafilter ℕ) : Filter ℕ)) ↔ _
  rw [Filter.mem_bind']
  rfl

private lemma erdos1198_uadd_assoc (p q r : Ultrafilter ℕ) :
    erdos1198_uadd (erdos1198_uadd p q) r = erdos1198_uadd p (erdos1198_uadd q r) := by
  ext A
  simp only [erdos1198_mem_uadd, erdos1198_shift, Set.mem_setOf_eq, add_assoc]

private lemma erdos1198_continuous_uadd_left (q : Ultrafilter ℕ) :
    Continuous (fun p : Ultrafilter ℕ => erdos1198_uadd p q) := by
  rw [continuous_def]
  intro U hU
  obtain ⟨S, hS, rfl⟩ := ultrafilterBasis_is_basis.open_eq_sUnion hU
  rw [Set.preimage_sUnion]
  refine isOpen_biUnion fun V hV => ?_
  obtain ⟨A, rfl⟩ := hS hV
  have heq : (fun p : Ultrafilter ℕ => erdos1198_uadd p q) ⁻¹' { u | A ∈ u } =
      { p : Ultrafilter ℕ | erdos1198_shift q A ∈ p } := by
    ext p
    exact erdos1198_mem_uadd p q A
  rw [heq]
  exact ultrafilter_isOpen_basic (erdos1198_shift q A)

private lemma erdos1198_exists_idempotent :
    ∃ p : Ultrafilter ℕ, (∀ m : ℕ, { n : ℕ | m < n } ∈ p) ∧ erdos1198_uadd p p = p := by
  let K₀ : Set (Ultrafilter ℕ) := { p | ∀ m : ℕ, { n : ℕ | m < n } ∈ p }
  have hK₀_ne : K₀.Nonempty := by
    refine ⟨Filter.hyperfilter ℕ, fun m => Filter.mem_hyperfilter_of_finite_compl ?_⟩
    have hcompl : ({ n : ℕ | m < n } : Set ℕ)ᶜ = Set.Iic m := by
      ext n
      simp only [Set.mem_compl_iff, Set.mem_setOf_eq, Set.mem_Iic, not_lt]
    rw [hcompl]
    exact Set.finite_Iic m
  have hK₀_closed : IsClosed K₀ := by
    have heq : K₀ = ⋂ m : ℕ, { p : Ultrafilter ℕ | { n : ℕ | m < n } ∈ p } := by
      ext p
      simp [K₀]
    rw [heq]
    exact isClosed_iInter fun m => ultrafilter_isClosed_basic { n : ℕ | m < n }
  have hK₀_mul : ∀ p ∈ K₀, ∀ q ∈ K₀, erdos1198_uadd p q ∈ K₀ := by
    intro p _ q hq m
    rw [erdos1198_mem_uadd]
    have huniv : erdos1198_shift q { n : ℕ | m < n } = Set.univ := by
      ext x
      simp only [erdos1198_shift, Set.mem_setOf_eq, Set.mem_univ, iff_true]
      exact Ultrafilter.mem_coe.mp <|
        Filter.mem_of_superset (Ultrafilter.mem_coe.mpr (hq m)) fun y hy => by
          simp only [Set.mem_setOf_eq] at hy ⊢
          omega
    rw [huniv]
    exact Ultrafilter.mem_coe.mp Filter.univ_mem
  let fam : Set (Set (Ultrafilter ℕ)) :=
    { K | K ⊆ K₀ ∧ K.Nonempty ∧ IsClosed K ∧ ∀ p ∈ K, ∀ q ∈ K, erdos1198_uadd p q ∈ K }
  have hK₀_mem : K₀ ∈ fam := ⟨Set.Subset.rfl, hK₀_ne, hK₀_closed, hK₀_mul⟩
  have hchain_lb : ∀ c ⊆ fam, IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ lb ∈ fam, ∀ K ∈ c, lb ⊆ K := by
    intro c hc_sub hc_chain hc_ne
    refine ⟨⋂₀ c, ⟨?_, ?_, ?_, ?_⟩, fun K hK => Set.sInter_subset_of_mem hK⟩
    · obtain ⟨K₁, hK₁⟩ := hc_ne
      exact (Set.sInter_subset_of_mem hK₁).trans (hc_sub hK₁).1
    · by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have : Nonempty c := hc_ne.to_subtype
      have hcov : (Set.univ : Set (Ultrafilter ℕ)) ⊆ ⋃ K : c, (K.1)ᶜ := by
        intro u _
        by_contra hnot
        simp only [Set.mem_iUnion, Set.mem_compl_iff, not_exists, not_not] at hnot
        have hu : u ∈ ⋂₀ c := fun K hK => hnot ⟨K, hK⟩
        rw [hempty] at hu
        exact hu
      have hopen : ∀ K : c, IsOpen (K.1)ᶜ := fun K => (hc_sub K.2).2.2.1.isOpen_compl
      have hdir : Directed (· ⊆ ·) (fun K : c => (K.1)ᶜ) := by
        rintro ⟨K₁, h₁⟩ ⟨K₂, h₂⟩
        rcases eq_or_ne K₁ K₂ with rfl | hne
        · exact ⟨⟨K₁, h₁⟩, Set.Subset.rfl, Set.Subset.rfl⟩
        · rcases hc_chain h₁ h₂ hne with h12 | h21
          · exact ⟨⟨K₁, h₁⟩, Set.Subset.rfl, Set.compl_subset_compl.mpr h12⟩
          · exact ⟨⟨K₂, h₂⟩, Set.compl_subset_compl.mpr h21, Set.Subset.rfl⟩
      obtain ⟨⟨K, hK⟩, hsub⟩ := isCompact_univ.elim_directed_cover _ hopen hcov hdir
      obtain ⟨u, hu⟩ := (hc_sub hK).2.1
      exact hsub (Set.mem_univ u) hu
    · exact isClosed_sInter fun K hK => (hc_sub hK).2.2.1
    · intro p hp q hq K hK
      exact (hc_sub hK).2.2.2 p (hp K hK) q (hq K hK)
  obtain ⟨M, -, hM_min⟩ := zorn_superset_nonempty fam hchain_lb K₀ hK₀_mem
  obtain ⟨hM_sub, ⟨p, hpM⟩, hM_closed, hM_mul⟩ := hM_min.prop
  have hcont : Continuous (fun x : Ultrafilter ℕ => erdos1198_uadd x p) :=
    erdos1198_continuous_uadd_left p
  let M₁ : Set (Ultrafilter ℕ) := (fun x => erdos1198_uadd x p) '' M
  have hM₁_sub : M₁ ⊆ M := by
    rintro _ ⟨x, hx, rfl⟩
    exact hM_mul x hx p hpM
  have hM₁_mem : M₁ ∈ fam := by
    refine ⟨hM₁_sub.trans hM_sub, ⟨erdos1198_uadd p p, p, hpM, rfl⟩,
      (hM_closed.isCompact.image hcont).isClosed, ?_⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact ⟨erdos1198_uadd (erdos1198_uadd x p) y,
      hM_mul _ (hM_mul x hx p hpM) y hy,
      erdos1198_uadd_assoc (erdos1198_uadd x p) y p⟩
  have hM_sub_M₁ : M ⊆ M₁ := hM_min.le_of_le hM₁_mem hM₁_sub
  obtain ⟨x₀, hx₀M, hx₀p⟩ := hM_sub_M₁ hpM
  let M₂ : Set (Ultrafilter ℕ) := { x ∈ M | erdos1198_uadd x p = p }
  have hM₂_sub : M₂ ⊆ M := fun _ hx => hx.1
  have hM₂_mem : M₂ ∈ fam := by
    refine ⟨hM₂_sub.trans hM_sub, ⟨x₀, hx₀M, hx₀p⟩, ?_, ?_⟩
    · have heq : M₂ = M ∩ (fun x => erdos1198_uadd x p) ⁻¹' {p} := rfl
      rw [heq]
      exact hM_closed.inter (isClosed_singleton.preimage hcont)
    · rintro x ⟨hxM, hxp⟩ y ⟨hyM, hyp⟩
      refine ⟨hM_mul x hxM y hyM, ?_⟩
      rw [erdos1198_uadd_assoc, hyp, hxp]
  have hM_sub_M₂ : M ⊆ M₂ := hM_min.le_of_le hM₂_mem hM₂_sub
  exact ⟨p, hM_sub hpM, (hM_sub_M₂ hpM).2⟩

theorem erdos_1198.variants.hindman :
    ∀ c : ℕ → Fin 2, ∃ a : ℕ → ℕ, StrictMono a ∧ 0 < a 0 ∧ ∃ col : Fin 2,
      ∀ T : Finset ℕ, T.Nonempty → c (∑ i ∈ T, a i) = col := by
  intro c
  obtain ⟨p, hpK₀, hp_idem⟩ := erdos1198_exists_idempotent
  have hshift_iff : ∀ A : Set ℕ, A ∈ p ↔ erdos1198_shift p A ∈ p := fun A => by
    rw [← erdos1198_mem_uadd p p A, hp_idem]
  have hcol_ex : ∃ col : Fin 2, { n : ℕ | c n = col } ∈ p := by
    have huniv : ({ n : ℕ | c n = 0 } ∪ { n : ℕ | c n = 1 } : Set ℕ) = Set.univ := by
      ext n
      simp only [Set.mem_union, Set.mem_setOf_eq, Set.mem_univ, iff_true]
      have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
      exact hfin2 (c n)
    have hmem : ({ n : ℕ | c n = 0 } ∪ { n : ℕ | c n = 1 } : Set ℕ) ∈ p := by
      rw [huniv]
      exact Ultrafilter.mem_coe.mp Filter.univ_mem
    rcases Ultrafilter.union_mem_iff.mp hmem with h0 | h1
    · exact ⟨0, h0⟩
    · exact ⟨1, h1⟩
  obtain ⟨col, hC₀⟩ := hcol_ex
  let C₀ : Set ℕ := { n : ℕ | c n = col }
  have hpick : ∀ (m : ℕ) (B : Set ℕ), B ∈ p →
      ∃ x : ℕ, x ∈ B ∧ x ∈ erdos1198_shift p B ∧ m < x := by
    intro m B hB
    have hB' : erdos1198_shift p B ∈ p := (hshift_iff B).mp hB
    have hgt : { x : ℕ | m < x } ∈ p := hpK₀ m
    have hint : B ∩ erdos1198_shift p B ∩ { x : ℕ | m < x } ∈ p :=
      Ultrafilter.mem_coe.mp
        (Filter.inter_mem
          (Filter.inter_mem (Ultrafilter.mem_coe.mpr hB) (Ultrafilter.mem_coe.mpr hB'))
          (Ultrafilter.mem_coe.mpr hgt))
    obtain ⟨x, ⟨hxB, hxB'⟩, hxm⟩ := Ultrafilter.nonempty_of_mem hint
    exact ⟨x, hxB, hxB', hxm⟩
  let State := { st : ℕ × Set ℕ //
    st.2 ∈ p ∧ st.2 ⊆ C₀ ∧ st.1 ∈ st.2 ∧ st.1 ∈ erdos1198_shift p st.2 ∧ 0 < st.1 }
  let st₀ : State :=
    let h := hpick 0 C₀ hC₀
    ⟨(Classical.choose h, C₀), hC₀, Set.Subset.rfl,
      (Classical.choose_spec h).1, (Classical.choose_spec h).2.1, (Classical.choose_spec h).2.2⟩
  let next : State → State := fun st =>
    let B' : Set ℕ := st.1.2 ∩ { y : ℕ | st.1.1 + y ∈ st.1.2 }
    have hB' : B' ∈ p :=
      Ultrafilter.mem_coe.mp
        (Filter.inter_mem (Ultrafilter.mem_coe.mpr st.2.1) (Ultrafilter.mem_coe.mpr st.2.2.2.2.1))
    let h := hpick st.1.1 B' hB'
    ⟨(Classical.choose h, B'), hB', Set.inter_subset_left.trans st.2.2.1,
      (Classical.choose_spec h).1, (Classical.choose_spec h).2.1,
      lt_trans st.2.2.2.2.2 (Classical.choose_spec h).2.2⟩
  let seq : ℕ → State := fun n => Nat.rec st₀ (fun _ prev => next prev) n
  let a : ℕ → ℕ := fun n => (seq n).1.1
  let B : ℕ → Set ℕ := fun n => (seq n).1.2
  have ha_step : ∀ n : ℕ, a n < a (n + 1) := fun n => by
    change (seq n).1.1 < (next (seq n)).1.1
    dsimp only [next]
    exact (Classical.choose_spec (hpick (seq n).1.1
      ((seq n).1.2 ∩ { y : ℕ | (seq n).1.1 + y ∈ (seq n).1.2 })
      (Ultrafilter.mem_coe.mp
        (Filter.inter_mem (Ultrafilter.mem_coe.mpr (seq n).2.1)
          (Ultrafilter.mem_coe.mpr (seq n).2.2.2.2.1))))).2.2
  have ha_mono : StrictMono a := strictMono_nat_of_lt_succ ha_step
  have ha_pos0 : 0 < a 0 := (seq 0).2.2.2.2.2
  have hB_succ : ∀ n : ℕ, B (n + 1) = B n ∩ { y : ℕ | a n + y ∈ B n } := fun _ => rfl
  have hB_anti : ∀ {i j : ℕ}, i ≤ j → B j ⊆ B i := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => exact Set.Subset.rfl
    | succ k _ ih =>
      intro y hy
      exact ih (by rw [hB_succ k] at hy; exact hy.1)
  have ha_mem_B : ∀ n : ℕ, a n ∈ B n := fun n => (seq n).2.2.2.1
  have hB_sub_C₀ : ∀ n : ℕ, B n ⊆ C₀ := fun n => (seq n).2.2.1
  have hsum_mem : ∀ k : ℕ, ∀ T : Finset ℕ, ∀ hT : T.Nonempty, T.card = k →
      (∑ i ∈ T, a i) ∈ B (T.min' hT) := by
    intro k
    induction k with
    | zero =>
      intro T hT hk
      have := Finset.card_pos.mpr hT
      omega
    | succ k ih =>
      intro T hT hk
      let m := T.min' hT
      have hm : m ∈ T := Finset.min'_mem T hT
      let T' := T.erase m
      rcases T'.eq_empty_or_nonempty with hT'e | hT'ne
      · have hTeq : T = {m} := by
          have h : insert m T' = T := Finset.insert_erase hm
          rw [← h, hT'e]
          simp
        change (∑ i ∈ T, a i) ∈ B m
        rw [hTeq, Finset.sum_singleton]
        exact ha_mem_B m
      · have hcard' : T'.card = k := by
          have hce : T'.card = T.card - 1 := Finset.card_erase_of_mem hm
          omega
        have hih : (∑ i ∈ T', a i) ∈ B (T'.min' hT'ne) := ih T' hT'ne hcard'
        have hm'_mem : T'.min' hT'ne ∈ T' := Finset.min'_mem T' hT'ne
        have hm'_ne : T'.min' hT'ne ≠ m := (Finset.mem_erase.mp hm'_mem).1
        have hm'_in_T : T'.min' hT'ne ∈ T := (Finset.mem_erase.mp hm'_mem).2
        have hm_le : m ≤ T'.min' hT'ne := Finset.min'_le T _ hm'_in_T
        have hm1_le : m + 1 ≤ T'.min' hT'ne := by omega
        have hin_succ : (∑ i ∈ T', a i) ∈ B (m + 1) := hB_anti hm1_le hih
        have hadd : a m + ∑ i ∈ T', a i ∈ B m := by
          rw [hB_succ m] at hin_succ
          exact hin_succ.2
        change (∑ i ∈ T, a i) ∈ B m
        dsimp only [T'] at hadd
        rwa [Finset.add_sum_erase T a hm] at hadd
  refine ⟨a, ha_mono, ha_pos0, col, fun T hT => ?_⟩
  exact hB_sub_C₀ (T.min' hT) (hsum_mem T.card T hT rfl)

end OpenProofs.Erdos1198
