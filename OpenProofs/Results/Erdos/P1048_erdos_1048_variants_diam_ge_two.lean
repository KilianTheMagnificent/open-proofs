import FormalConjectures.ErdosProblems.«1048»
import OpenProofs.Results.Erdos.P1046_erdos_1046_variants_diameter
import Mathlib.Analysis.Complex.AbsMax

/-!
# `Erdos1048.erdos_1048.variants.diam_ge_two`

Upstream: `Erdos1048.erdos_1048.variants.diam_ge_two` (category research solved), `FormalConjectures/ErdosProblems/1048.lean` line 100.
Proof idea: Since every root `w` of the monic polynomial `f` satisfies `‖w‖ ≤ r ≤ 1/2`, every point `z` in the closed ball `B = closedBall 0 (1/2)` satisfies `‖z - w‖ ≤ 1`, hence `‖f(z)‖ = ∏ ‖z - w‖ ≤ 1`. Thus `B ⊆ levelSet f`. For any `t ∈ (1, 2]`, the open strict sublevel set `S_t = {‖f(z)‖ < t}` is bounded (outside `closedBall 0 3`, `‖z - w‖ > 2` gives `‖f(z)‖ > 2 ≥ t`), so by the maximum modulus principle applied to `1 / f`, every connected component of `S_t` contains a root of `f`. Since all roots lie in the connected set `B ⊆ S_t` containing `0`, `S_t` is connected. Taking `t_n = 1 + 1 / (n + 1)` and applying Cantor's intersection property to the decreasing compact connected closures `closure S_{t_n}` shows that `levelSet f = ⋂ n, closure S_{t_n}` is connected. Therefore `connectedComponentIn (levelSet f) 0 = levelSet f`, and `OpenProofs.Erdos1046.erdos_1046.variants.diameter` yields `2 ≤ Metric.ediam (levelSet f)`.
-/

open Polynomial Erdos1043
open Erdos1048

namespace OpenProofs.Erdos1048

private lemma p1048_norm_multiset_prod_le_one {s : Multiset ℂ}
    (hs : ∀ w ∈ s, ‖w‖ ≤ 1) : ‖s.prod‖ ≤ 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.prod_cons, norm_mul]
    have ha : ‖a‖ ≤ 1 := hs a (Multiset.mem_cons_self a t)
    have ht : ‖t.prod‖ ≤ 1 := ih fun w hw => hs w (Multiset.mem_cons_of_mem hw)
    nlinarith [norm_nonneg a, norm_nonneg t.prod]

private lemma p1048_norm_multiset_prod_ge_two {s : Multiset ℂ} (hne : s ≠ 0)
    (hs : ∀ w ∈ s, (2 : ℝ) < ‖w‖) : (2 : ℝ) < ‖s.prod‖ := by
  induction s using Multiset.induction_on with
  | empty => exact absurd rfl hne
  | cons a t ih =>
    rw [Multiset.prod_cons, norm_mul]
    have ha : (2 : ℝ) < ‖a‖ := hs a (Multiset.mem_cons_self a t)
    by_cases ht0 : t = 0
    · subst ht0; simpa using ha
    · have ht : (2 : ℝ) < ‖t.prod‖ := ih ht0 fun w hw => hs w (Multiset.mem_cons_of_mem hw)
      nlinarith

private lemma p1048_isPreconnected_iInter_antitone_compact {D : ℕ → Set ℂ}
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
    rcases hsub hx with hxA | hxB
    · exact hxA
    · exfalso
      exact Set.disjoint_left.mp hUV (hsubU (Set.mem_iInter.mp hx N)) (hBV hxB)
  · right
    intro x hx
    rcases hsub hx with hxA | hxB
    · exfalso
      exact Set.disjoint_left.mp hUV (hAU hxA) (hsubV (Set.mem_iInter.mp hx N))
    · exact hxB

theorem erdos_1048.variants.diam_ge_two (r : ℝ) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1 / 2) (f : ℂ[X])
    (hmonic : f.Monic) (hdeg : f.degree ≥ 1) (hroots : ∀ z ∈ f.roots, ‖z‖ ≤ r) :
    2 ≤ Metric.ediam (connectedComponentIn (levelSet f) 0) := by
  change 2 ≤ Metric.ediam (connectedComponentIn {z : ℂ | ‖f.eval z‖ ≤ 1} 0)
  have hsplits : f.Splits := IsAlgClosed.splits f
  have hf_eval : ∀ z : ℂ, f.eval z = (f.roots.map (z - ·)).prod :=
    fun z => hsplits.eval_eq_prod_roots_of_monic hmonic z
  have hroots_ne : f.roots ≠ 0 := by
    intro h0
    have hcard : f.natDegree = f.roots.card := hsplits.natDegree_eq_card_roots
    rw [h0, Multiset.card_zero] at hcard
    have hdeg_eq : f.degree = (f.natDegree : WithBot ℕ) :=
      Polynomial.degree_eq_natDegree hmonic.ne_zero
    rw [hdeg_eq, hcard] at hdeg
    exact absurd hdeg (by decide)
  let K : Set ℂ := {z : ℂ | ‖f.eval z‖ ≤ 1}
  have hball_sub : Metric.closedBall (0 : ℂ) (1 / 2) ⊆ K := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    change ‖f.eval z‖ ≤ 1
    rw [hf_eval z]
    apply p1048_norm_multiset_prod_le_one
    intro u hu
    obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp hu
    have hwr : ‖w‖ ≤ 1 / 2 := le_trans (hroots w hw) hr₁
    calc ‖z - w‖ ≤ ‖z‖ + ‖w‖ := norm_sub_le z w
      _ ≤ 1 / 2 + 1 / 2 := by linarith
      _ = 1 := by norm_num
  have h0_ball : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) (1 / 2) :=
    Metric.mem_closedBall_self (by norm_num)
  have h0K : (0 : ℂ) ∈ K := hball_sub h0_ball
  have hbdd : ∀ t : ℝ, t ≤ 2 → Bornology.IsBounded {z : ℂ | ‖f.eval z‖ ≤ t} := by
    intro t ht
    refine Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨3, fun z hz => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt
    push Not at hgt
    have hbig : (2 : ℝ) < ‖f.eval z‖ := by
      rw [hf_eval z]
      apply p1048_norm_multiset_prod_ge_two (by simp [hroots_ne])
      intro u hu
      obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp hu
      have hwr : ‖w‖ ≤ 1 / 2 := le_trans (hroots w hw) hr₁
      have htri : ‖z‖ - ‖w‖ ≤ ‖z - w‖ := by
        have h1 := norm_add_le (z - w) w
        rw [sub_add_cancel] at h1
        linarith
      linarith
    have hle : ‖f.eval z‖ ≤ t := hz
    linarith
  have hstrict_conn : ∀ t : ℝ, 1 < t → t ≤ 2 → IsConnected {z : ℂ | ‖f.eval z‖ < t} := by
    intro t ht1 ht2
    let S : Set ℂ := {z : ℂ | ‖f.eval z‖ < t}
    have hS_open : IsOpen S :=
      isOpen_lt (continuous_norm.comp f.continuous) continuous_const
    have hS_bdd : Bornology.IsBounded S :=
      (hbdd t ht2).subset fun _ hz => le_of_lt (show ‖f.eval _‖ < t from hz)
    have hball_S : Metric.closedBall (0 : ℂ) (1 / 2) ⊆ S :=
      hball_sub.trans fun _ hz => lt_of_le_of_lt hz ht1
    have h0S : (0 : ℂ) ∈ S := hball_S h0_ball
    have hball_cc : Metric.closedBall (0 : ℂ) (1 / 2) ⊆ connectedComponentIn S 0 :=
      (convex_closedBall (0 : ℂ) (1 / 2)).isPreconnected.subset_connectedComponentIn h0_ball hball_S
    have hS_eq : connectedComponentIn S 0 = S := by
      apply Set.Subset.antisymm (connectedComponentIn_subset S 0)
      intro z₀ hz₀
      let U : Set ℂ := connectedComponentIn S z₀
      have hU_open : IsOpen U := hS_open.connectedComponentIn
      have hU_bdd : Bornology.IsBounded U := hS_bdd.subset (connectedComponentIn_subset S z₀)
      have hfrontier_ge : ∀ w ∈ frontier U, t ≤ ‖f.eval w‖ := by
        intro w hw
        by_contra hlt
        push Not at hlt
        have hwS : w ∈ S := hlt
        have hcomp_open : IsOpen (connectedComponentIn S w) := hS_open.connectedComponentIn
        have hw_mem : w ∈ connectedComponentIn S w := mem_connectedComponentIn hwS
        obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.mp hw.1 (connectedComponentIn S w) hcomp_open hw_mem
        have heq : U = connectedComponentIn S w :=
          (connectedComponentIn_eq hy2).trans (connectedComponentIn_eq hy1).symm
        have hwU : w ∈ U := heq.symm ▸ hw_mem
        exact hw.2 (hU_open.interior_eq.symm ▸ hwU)
      have hhas_root : ∃ w ∈ U, f.eval w = 0 := by
        by_contra hnoroot
        push Not at hnoroot
        have hne_cl : ∀ w ∈ closure U, f.eval w ≠ 0 := by
          intro w hw
          by_cases hwU : w ∈ U
          · exact hnoroot w hwU
          · have hw_fr : w ∈ frontier U := ⟨hw, fun h => hwU (interior_subset h)⟩
            have hge := hfrontier_ge w hw_fr
            intro h0
            rw [h0, norm_zero] at hge
            linarith
        let g : ℂ → ℂ := fun w => (f.eval w)⁻¹
        have hg_diff : DifferentiableOn ℂ g (closure U) := fun w hw =>
          (f.differentiableAt.inv (hne_cl w hw)).differentiableWithinAt
        have hg_dcl : DiffContOnCl ℂ g U :=
          ⟨hg_diff.mono subset_closure, hg_diff.continuousOn⟩
        have hg_fr : ∀ w ∈ frontier U, ‖g w‖ ≤ t⁻¹ := by
          intro w hw
          simp only [g, norm_inv]
          exact inv_anti₀ (by linarith) (hfrontier_ge w hw)
        have hz0_cl : z₀ ∈ closure U := subset_closure (mem_connectedComponentIn hz₀)
        have hle := Complex.norm_le_of_forall_mem_frontier_norm_le hU_bdd hg_dcl hg_fr hz0_cl
        simp only [g, norm_inv] at hle
        have hpos_val : 0 < ‖f.eval z₀‖ := norm_pos_iff.mpr (hne_cl z₀ hz0_cl)
        have hge : t ≤ ‖f.eval z₀‖ := (inv_le_inv₀ hpos_val (by linarith)).mp hle
        exact not_lt_of_ge hge hz₀
      obtain ⟨w, hwU, hw0⟩ := hhas_root
      have hw_roots : w ∈ f.roots := (Polynomial.mem_roots hmonic.ne_zero).mpr hw0
      have hw_ball : w ∈ Metric.closedBall (0 : ℂ) (1 / 2) := by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact le_trans (hroots w hw_roots) hr₁
      have hw_cc0 : w ∈ connectedComponentIn S 0 := hball_cc hw_ball
      have heq : connectedComponentIn S 0 = U :=
        (connectedComponentIn_eq hw_cc0).trans (connectedComponentIn_eq hwU).symm
      rw [heq]
      exact mem_connectedComponentIn hz₀
    refine ⟨⟨0, h0S⟩, ?_⟩
    change IsPreconnected S
    rw [← hS_eq]
    exact isPreconnected_connectedComponentIn
  let tseq : ℕ → ℝ := fun n => 1 + 1 / ((n : ℝ) + 1)
  have ht_gt : ∀ n, 1 < tseq n := fun n => by
    dsimp [tseq]; have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  have ht_le2 : ∀ n, tseq n ≤ 2 := fun n => by
    dsimp [tseq]
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    linarith
  let D : ℕ → Set ℂ := fun n => closure {z : ℂ | ‖f.eval z‖ < tseq n}
  have hD_anti : Antitone D := fun n₁ n₂ hle => by
    apply closure_mono
    intro w hw
    have ht_le : tseq n₂ ≤ tseq n₁ := by
      dsimp [tseq]
      have hden : (n₁ : ℝ) + 1 ≤ (n₂ : ℝ) + 1 := by exact_mod_cast (by omega : n₁ + 1 ≤ n₂ + 1)
      have hdiv := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (n₁ : ℝ) + 1) hden
      linarith
    exact lt_of_lt_of_le hw ht_le
  have hD_comp : ∀ n, IsCompact (D n) := fun n => by
    refine Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure, ?_⟩
    exact ((hbdd (tseq n) (ht_le2 n)).subset fun _ hz =>
      le_of_lt (show ‖f.eval _‖ < tseq n from hz)).closure
  have hD_conn : ∀ n, IsPreconnected (D n) :=
    fun n => (hstrict_conn (tseq n) (ht_gt n) (ht_le2 n)).isPreconnected.closure
  have hinter_eq : (⋂ n, D n) = K := by
    ext z
    simp only [Set.mem_iInter]
    constructor
    · intro hz
      have hle_all : ∀ n, ‖f.eval z‖ ≤ tseq n := fun n => by
        have hcl : D n ⊆ {w : ℂ | ‖f.eval w‖ ≤ tseq n} :=
          closure_minimal (fun _ hw => le_of_lt (show ‖f.eval _‖ < tseq n from hw))
            (isClosed_le (continuous_norm.comp f.continuous) continuous_const)
        exact hcl (hz n)
      change ‖f.eval z‖ ≤ 1
      by_contra hgt
      push Not at hgt
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / (‖f.eval z‖ - 1))
      have hleN := hle_all N
      dsimp [tseq] at hleN
      have h1 : 1 / ((N : ℝ) + 1) < ‖f.eval z‖ - 1 := by
        rw [div_lt_iff₀ (by positivity)]
        have h2 := (div_lt_iff₀ (show 0 < ‖f.eval z‖ - 1 by linarith)).mp hN
        nlinarith
      linarith
    · intro hz n
      exact subset_closure (lt_of_le_of_lt hz (ht_gt n))
  have hK_conn : IsConnected K := by
    refine ⟨⟨0, h0K⟩, ?_⟩
    rw [← hinter_eq]
    exact p1048_isPreconnected_iInter_antitone_compact hD_anti hD_comp hD_conn
  have hcc_eq : connectedComponentIn K 0 = K :=
    Set.Subset.antisymm (connectedComponentIn_subset K 0)
      (hK_conn.isPreconnected.subset_connectedComponentIn h0K Set.Subset.rfl)
  rw [hcc_eq]
  exact OpenProofs.Erdos1046.erdos_1046.variants.diameter f hmonic hK_conn

end OpenProofs.Erdos1048
