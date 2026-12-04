import FormalConjectures.ErdosProblems.«1047»
import OpenProofs.Results.Erdos.P1047_erdos_1047_variants_referee

/-!
# `Erdos1047.erdos_1047`

Upstream: `Erdos1047.erdos_1047` (category research solved), `FormalConjectures/ErdosProblems/1047.lean` line 67.
Proof idea: Take `f = X * (X^5 - 1)` (monic with `6` distinct roots `{0, ζ_0, ..., ζ_4}`), `m = 6`, and `c' = 5822 / 10000 < 5 · 6^(-6/5) = refC`. For each `i : Fin 6`, the closed piece `K_i = sublevelSet f c' ∩ refRegion i` is the decreasing intersection of the compact connected closures `D_n = closure (strictSublevelSet f (c' + (refC - c') / (n + 2)) ∩ refRegion i)`, hence is connected by Cantor's intersection property. Since `sublevelSet f c'` is covered by the six pairwise disjoint open sets `refRegion i`, its connected components are precisely `K_0, ..., K_5` (cardinality `6`). By `ref_witness_nonconvex`, `K_0` is not convex, refuting the universal claim.
-/

open Polynomial Finset
open Erdos1047

namespace OpenProofs.Erdos1047

private lemma isPreconnected_iInter_antitone_compact {D : ℕ → Set ℂ}
    (hanti : Antitone D) (hcomp : ∀ n, IsCompact (D n)) (hconn : ∀ n, IsPreconnected (D n)) :
    IsPreconnected (⋂ n, D n) := by
  rw [isPreconnected_iff_subset_of_fully_disjoint_closed (isClosed_iInter fun n => (hcomp n).isClosed)]
  intro A B hA hB hsub hdisj
  obtain ⟨U, V, hU, hV, hAU, hBV, hUV⟩ := normal_separation hA hB hdisj
  have hcover : (⋂ n, D n) ⊆ U ∪ V := hsub.trans (Set.union_subset_union hAU hBV)
  have hex : ∃ N : ℕ, D N ⊆ U ∪ V := by
    by_contra hnone
    push Not at hnone
    let F : ℕ → Set ℂ := fun n => D n \ (U ∪ V)
    have hF_nonempty : ∀ n, (F n).Nonempty := fun n => Set.not_subset.mp (hnone n)
    have hF_comp : ∀ n, IsCompact (F n) := fun n => (hcomp n).diff (hU.union hV)
    have hF_closed : ∀ n, IsClosed (F n) := fun n => (hF_comp n).isClosed
    have hF_anti : ∀ n, F (n + 1) ⊆ F n := fun n =>
      Set.sdiff_subset_sdiff_left (hanti (Nat.le_succ n))
    obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      F hF_anti hF_nonempty (hF_comp 0) hF_closed
    have hxD : x ∈ ⋂ n, D n := Set.mem_iInter.mpr fun n => (Set.mem_iInter.mp hx n).1
    exact (Set.mem_iInter.mp hx 0).2 (hcover hxD)
  obtain ⟨N, hN⟩ := hex
  rcases (hconn N).subset_or_subset hU hV hUV hN with hsubU | hsubV
  · left
    intro x hx
    have hxAB : x ∈ A ∪ B := hsub hx
    rcases hxAB with hxA | hxB
    · exact hxA
    · exfalso
      exact Set.disjoint_left.mp hUV (hsubU (Set.mem_iInter.mp hx N)) (hBV hxB)
  · right
    intro x hx
    have hxAB : x ∈ A ∪ B := hsub hx
    rcases hxAB with hxA | hxB
    · exfalso
      exact Set.disjoint_left.mp hUV (hAU hxA) (hsubV (Set.mem_iInter.mp hx N))
    · exact hxB

theorem erdos_1047 :
    ¬ ∀ (f : ℂ[X]) (m : ℕ) (c : ℝ), f.Monic → (f.rootSet ℂ).ncard = m → 0 < c →
      (componentsIn (sublevelSet f c)).ncard = m →
        ∀ t ∈ componentsIn (sublevelSet f c), Convex ℝ t := by
  intro hall
  let c' : ℝ := 5822 / 10000
  have hc'_pos : 0 < c' := by norm_num [c']
  have hc'_lt : c' < refC := by
    by_contra hle
    push Not at hle
    have h5 : refC ^ 5 ≤ c' ^ 5 := pow_le_pow_left₀ (le_of_lt refC_pos) hle 5
    rw [refC_pow_five] at h5
    norm_num [c'] at h5
  have hf_monic : refPoly.Monic := by
    unfold refPoly
    have h5 : ((X : ℂ[X]) ^ 5 - 1).Monic := by
      have : ((X : ℂ[X]) ^ 5 - 1) = X ^ 5 - C 1 := by simp
      rw [this]
      exact Polynomial.monic_X_pow_sub_C 1 (by decide)
    exact Polynomial.monic_X.mul h5
  have hf_roots_card : (refPoly.rootSet ℂ).ncard = 6 := by
    have hset : refPoly.rootSet ℂ = Set.range refRoot := by
      ext z
      simp only [Polynomial.mem_rootSet_of_ne hf_monic.ne_zero, Polynomial.aeval_def,
        Algebra.algebraMap_self, Polynomial.eval₂_id, Set.mem_range]
      exact (refPoly_eval_eq_zero_iff z).trans (exists_congr fun _ => eq_comm)
    rw [hset, Set.ncard_range_of_injective refRoot_injective, Nat.card_eq_fintype_card,
      Fintype.card_fin]
  let K : Set ℂ := {w : ℂ | ‖refPoly.eval w‖ ≤ c'}
  have hK_bdd : Bornology.IsBounded K := by
    refine Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨2, fun z hz => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt
    push Not at hgt
    have hz5 : (32 : ℝ) ≤ ‖z‖ ^ 5 := by
      have : (2 : ℝ) ^ 5 ≤ ‖z‖ ^ 5 := pow_le_pow_left₀ (by norm_num) (le_of_lt hgt) 5
      norm_num at this; exact this
    have htri : ‖z‖ ^ 5 - 1 ≤ ‖z ^ 5 - 1‖ := by
      have h1 := norm_add_le (z ^ 5 - 1) (1 : ℂ)
      rw [sub_add_cancel, norm_one, norm_pow] at h1
      linarith
    have hbig : (62 : ℝ) ≤ ‖refPoly.eval z‖ := by
      rw [refPoly_eval, norm_mul]
      nlinarith
    have hle : ‖refPoly.eval z‖ ≤ c' := hz
    norm_num [c'] at hle
    linarith
  have hKi_conn : ∀ i : Fin 6, IsConnected (K ∩ refRegion i) := by
    intro i
    let tseq : ℕ → ℝ := fun n => c' + (refC - c') / ((n : ℝ) + 2)
    have ht_gt : ∀ n, c' < tseq n := fun n => by
      dsimp [tseq]
      have hpos : 0 < (refC - c') / ((n : ℝ) + 2) := div_pos (by linarith) (by positivity)
      linarith
    have ht_lt : ∀ n, tseq n < refC := fun n => by
      dsimp [tseq]
      have h1 : (refC - c') / ((n : ℝ) + 2) < refC - c' := by
        rw [div_lt_iff₀ (by positivity)]
        have : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        nlinarith
      linarith
    let D : ℕ → Set ℂ := fun n => closure ({w : ℂ | ‖refPoly.eval w‖ < tseq n} ∩ refRegion i)
    have hD_anti : Antitone D := fun n₁ n₂ hle => by
      apply closure_mono
      refine Set.inter_subset_inter_left _ fun w hw => ?_
      have ht_le : tseq n₂ ≤ tseq n₁ := by
        dsimp [tseq]
        have hden : (n₁ : ℝ) + 2 ≤ (n₂ : ℝ) + 2 := by exact_mod_cast (by omega : n₁ + 2 ≤ n₂ + 2)
        have hdiv := div_le_div_of_nonneg_left (by linarith : 0 ≤ refC - c') (by positivity) hden
        linarith
      exact lt_of_lt_of_le hw ht_le
    have hD_comp : ∀ n, IsCompact (D n) := fun n => by
      refine (Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure, ?_⟩)
      refine Bornology.IsBounded.closure ?_
      refine Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨2, fun z hz => ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      by_contra hgt
      push Not at hgt
      have hz5 : (32 : ℝ) ≤ ‖z‖ ^ 5 := by
        have : (2 : ℝ) ^ 5 ≤ ‖z‖ ^ 5 := pow_le_pow_left₀ (by norm_num) (le_of_lt hgt) 5
        norm_num at this; exact this
      have htri : ‖z‖ ^ 5 - 1 ≤ ‖z ^ 5 - 1‖ := by
        have h1 := norm_add_le (z ^ 5 - 1) (1 : ℂ)
        rw [sub_add_cancel, norm_one, norm_pow] at h1
        linarith
      have hbig : (62 : ℝ) ≤ ‖refPoly.eval z‖ := by
        rw [refPoly_eval, norm_mul]
        nlinarith
      have hlt : ‖refPoly.eval z‖ < refC := lt_trans hz.1 (ht_lt n)
      have hrc1 : refC < 1 := by
        rw [refC_eq]
        have hrho1 : refRho < 1 := by
          by_contra hge; push Not at hge
          have h5 : (1 : ℝ) ≤ refRho ^ 5 := by
            calc (1 : ℝ) = 1 ^ 5 := by norm_num
              _ ≤ refRho ^ 5 := pow_le_pow_left₀ (by norm_num) hge 5
          rw [refRho_pow_five] at h5; norm_num at h5
        linarith
      linarith
    have hD_conn : ∀ n, IsPreconnected (D n) := fun n => by
      have hr_mem : refRoot i ∈ {w : ℂ | ‖refPoly.eval w‖ < tseq n} ∩ refRegion i := by
        refine ⟨?_, refRoot_mem_refRegion i⟩
        simp only [Set.mem_ofPred_eq, (refPoly_eval_eq_zero_iff _).mpr ⟨i, rfl⟩, norm_zero]
        linarith [ht_gt n]
      have hcc := refStrict_connectedComponentIn_eq (by linarith [ht_gt n]) (le_of_lt (ht_lt n)) i hr_mem
      have hpc : IsPreconnected ({w : ℂ | ‖refPoly.eval w‖ < tseq n} ∩ refRegion i) := by
        rw [← hcc]
        exact isPreconnected_connectedComponentIn
      exact hpc.closure
    have hinter_eq : (⋂ n, D n) = K ∩ refRegion i := by
      ext z
      simp only [Set.mem_iInter, Set.mem_inter_iff]
      constructor
      · intro hz
        have hle_all : ∀ n, ‖refPoly.eval z‖ ≤ tseq n := fun n => by
          have hcl : D n ⊆ {w : ℂ | ‖refPoly.eval w‖ ≤ tseq n} :=
            closure_minimal (fun w hw => le_of_lt (show ‖refPoly.eval w‖ < tseq n from hw.1))
              (isClosed_le (continuous_norm.comp refPoly.continuous) continuous_const)
          exact hcl (hz n)
        have hzK : ‖refPoly.eval z‖ ≤ c' := by
          by_contra hgt
          push Not at hgt
          obtain ⟨N, hN⟩ := exists_nat_gt ((refC - c') / (‖refPoly.eval z‖ - c'))
          have hleN := hle_all N
          dsimp [tseq] at hleN
          have h1 : (refC - c') / ((N : ℝ) + 2) < ‖refPoly.eval z‖ - c' := by
            rw [div_lt_iff₀ (by positivity)]
            have h2 := (div_lt_iff₀ (show 0 < ‖refPoly.eval z‖ - c' by linarith)).mp hN
            nlinarith
          linarith
        have hz_ltC : ‖refPoly.eval z‖ < refC := lt_of_le_of_lt hzK hc'_lt
        obtain ⟨j, hj⟩ := ref_mem_iUnion_refRegion_of_lt hz_ltC
        have hji : j = i := by
          by_contra hne
          have hmem0 : z ∈ D 0 := hz 0
          have hdisj := refRegion_pairwise_disjoint (Set.mem_univ j) (Set.mem_univ i) hne
          obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.mp hmem0 (refRegion j) (refRegion_isOpen j) hj
          exact Set.disjoint_left.mp hdisj hy1 hy2.2
        subst hji
        exact ⟨hzK, hj⟩
      · rintro ⟨hzK, hzi⟩ n
        exact subset_closure ⟨lt_of_le_of_lt hzK (ht_gt n), hzi⟩
    refine ⟨⟨refRoot i, ?_, refRoot_mem_refRegion i⟩, ?_⟩
    · simp only [K, Set.mem_ofPred_eq, (refPoly_eval_eq_zero_iff _).mpr ⟨i, rfl⟩, norm_zero]
      exact le_of_lt hc'_pos
    · rw [← hinter_eq]
      exact isPreconnected_iInter_antitone_compact hD_anti hD_comp hD_conn
  have hK_cc : ∀ i : Fin 6, ∀ z ∈ K ∩ refRegion i, connectedComponentIn K z = K ∩ refRegion i := by
    intro i z hz
    apply Set.Subset.antisymm
    · let U : Set ℂ := refRegion i
      let V : Set ℂ := ⋃ j ∈ (Finset.univ.erase i : Finset (Fin 6)), refRegion j
      have hU_open : IsOpen U := refRegion_isOpen i
      have hV_open : IsOpen V := isOpen_biUnion fun j _ => refRegion_isOpen j
      have hcover : connectedComponentIn K z ⊆ U ∪ V := by
        intro x hx
        have hxK : x ∈ K := connectedComponentIn_subset K z hx
        obtain ⟨j, hj⟩ := ref_mem_iUnion_refRegion_of_lt (lt_of_le_of_lt hxK hc'_lt)
        by_cases hji : j = i
        · subst hji; exact Or.inl hj
        · exact Or.inr (Set.mem_biUnion (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩) hj)
      have hdisj : Disjoint U V := by
        rw [Set.disjoint_iUnion₂_right]
        intro j hj
        exact refRegion_pairwise_disjoint (Set.mem_univ i) (Set.mem_univ j)
          (Finset.mem_erase.mp hj).1.symm
      rcases isPreconnected_connectedComponentIn.subset_or_subset hU_open hV_open hdisj hcover with
        hsubU | hsubV
      · exact Set.subset_inter (connectedComponentIn_subset K z) hsubU
      · exfalso
        exact Set.disjoint_left.mp hdisj hz.2 (hsubV (mem_connectedComponentIn hz.1))
    · exact (hKi_conn i).isPreconnected.subset_connectedComponentIn hz Set.inter_subset_left
  have hcomp_set :
      componentsIn (sublevelSet refPoly c') = Set.range (fun i : Fin 6 => K ∩ refRegion i) := by
    change {t : Set ℂ | ∃ z ∈ K, t = connectedComponentIn K z} =
      Set.range (fun i : Fin 6 => K ∩ refRegion i)
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_range]
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨i, hi⟩ := ref_mem_iUnion_refRegion_of_lt (lt_of_le_of_lt hz hc'_lt)
      exact ⟨i, (hK_cc i z ⟨hz, hi⟩).symm⟩
    · rintro ⟨i, rfl⟩
      have hrK : refRoot i ∈ K := by
        simp only [K, Set.mem_ofPred_eq, (refPoly_eval_eq_zero_iff _).mpr ⟨i, rfl⟩, norm_zero]
        exact le_of_lt hc'_pos
      exact ⟨refRoot i, hrK, (hK_cc i (refRoot i) ⟨hrK, refRoot_mem_refRegion i⟩).symm⟩
  have hcomp_card : (componentsIn (sublevelSet refPoly c')).ncard = 6 := by
    rw [hcomp_set]
    have hinj : Function.Injective (fun i : Fin 6 => K ∩ refRegion i) := by
      intro i₁ i₂ heq
      dsimp only at heq
      by_contra hne
      have hr1 : refRoot i₁ ∈ K ∩ refRegion i₁ := by
        refine ⟨?_, refRoot_mem_refRegion i₁⟩
        simp only [K, Set.mem_ofPred_eq, (refPoly_eval_eq_zero_iff _).mpr ⟨i₁, rfl⟩, norm_zero]
        exact le_of_lt hc'_pos
      have hr2 : refRoot i₁ ∈ K ∩ refRegion i₂ := heq ▸ hr1
      exact Set.disjoint_left.mp
        (refRegion_pairwise_disjoint (Set.mem_univ i₁) (Set.mem_univ i₂) hne) hr1.2 hr2.2
    rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hconv := hall refPoly 6 c' hf_monic hf_roots_card hc'_pos hcomp_card (K ∩ refRegion 0)
    (by rw [hcomp_set]; exact ⟨0, rfl⟩)
  exact ref_witness_nonconvex (t := c') (by norm_num [c']) (le_of_lt hc'_lt)
    Set.inter_subset_left
    (Set.inter_subset_inter_left _ fun w hw => le_of_lt (show ‖refPoly.eval w‖ < c' from hw)) hconv

end OpenProofs.Erdos1047
