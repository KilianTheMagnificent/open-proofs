import OpenProofs.Lib.SmoothPrimeSeries
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

/-! Convergence of smooth reciprocals and nearby primes in a divergent prime sum. -/
namespace OpenProofs.Lib.SmoothLcm
open Filter Finset Erdos269
open scoped Topology Classical

noncomputable def sl_u (P : Set ℕ) (n : ℕ) : ℝ := if n ∈ P then 1/(n : ℝ) else 0
lemma sl_u_nonneg (P : Set ℕ) (n : ℕ) : 0 ≤ sl_u P n := by
  unfold sl_u
  split <;> positivity

noncomputable def sl_invHom : ℕ →* ℝ where
  toFun n := (n : ℝ)⁻¹
  map_one' := by simp
  map_mul' m n := by simp [mul_comm]

lemma sl_prime_factor_bound {p : ℕ} (hp : p.Prime) :
    (1-(p : ℝ)⁻¹)⁻¹ ≤ Real.exp (2/(p : ℝ)) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hp1 : (0 : ℝ) < (p : ℝ)-1 := by linarith
  have he : (1-(p : ℝ)⁻¹)⁻¹ = 1 + 1/((p : ℝ)-1) := by
    field_simp
    ring
  rw [he]
  have hb : 1/((p : ℝ)-1) ≤ 2/(p : ℝ) :=
    (div_le_div_iff₀ hp1 hp0).mpr (by nlinarith)
  linarith [Real.add_one_le_exp (2/(p : ℝ))]

lemma sl_euler_finite (S : Finset ℕ) :
    HasSum (fun m : Nat.factoredNumbers S => 1/((m : ℕ) : ℝ))
      (∏ p ∈ S with p.Prime, (1-(p : ℝ)⁻¹)⁻¹) := by
  have hn : ∀ {p : ℕ}, p.Prime → ‖sl_invHom p‖ < 1 := by
    intro p hp
    change ‖(p : ℝ)⁻¹‖ < 1
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),← one_div]
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    exact (div_lt_iff₀ hp0).mpr (by simpa only [one_mul] using (show (1 : ℝ) < p by exact_mod_cast hp.one_lt))
  simpa only [sl_invHom,MonoidHom.coe_mk,OneHom.coe_mk,one_div] using
    (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric hn S).2

lemma sl_prime_summable_implies_smooth {P : Set ℕ} (h : ∀ p ∈ P, p.Prime)
    (hu : Summable (sl_u P)) : Summable (sl_v P) := by
  apply summable_of_sum_range_le (sl_v_nonneg P) (c := Real.exp (2*∑' n, sl_u P n))
  intro N
  let S := (range N).filter (· ∈ P)
  let F := (range N).filter (HasPrimeFactorsIn P)
  have hS : ∀ p ∈ S, p.Prime := fun p hp => h p (mem_filter.mp hp).2
  have hF : ∀ n ∈ F, n ∈ Nat.factoredNumbers S := by
    intro n hn
    have hn' := mem_filter.mp hn
    apply Nat.mem_factoredNumbers'.mpr
    intro p hp hd
    exact mem_filter.mpr ⟨mem_range.mpr ((Nat.le_of_dvd hn'.2.1 hd).trans_lt (mem_range.mp hn'.1)),
      hn'.2.2 p hp hd⟩
  let e : F → Nat.factoredNumbers S := fun n => ⟨n.1,hF n.1 n.2⟩
  have hei : Function.Injective e := by
    intro m n he
    apply Subtype.ext
    exact congrArg (fun z : Nat.factoredNumbers S => z.val) he
  have hs := sl_euler_finite S
  have hsum : (∑ i ∈ range N, sl_v P i) ≤ (∏ p ∈ S, (1-(p : ℝ)⁻¹)⁻¹) := by
    have he : (∑ i ∈ range N, sl_v P i) = ∑' i : F, 1/((i : ℕ) : ℝ) := by
      rw [F.tsum_subtype (fun i : ℕ => 1/(i : ℝ))]
      simp only [F, sum_filter, sl_v]
    rw [he]
    have hle := Summable.tsum_le_tsum_of_inj e hei (fun _ _ => by positivity)
      (fun _ => le_rfl) (hasSum_fintype (fun i : F => 1/((i : ℕ) : ℝ))).summable hs.summable
    refine hle.trans_eq ?_
    rw [hs.tsum_eq, filter_eq_self.mpr hS]
  have hprod : (∏ p ∈ S, (1-(p : ℝ)⁻¹)⁻¹) ≤
      Real.exp (2*∑' n, sl_u P n) := by
    calc
      _ ≤ ∏ p ∈ S, Real.exp (2/(p : ℝ)) := by
        apply Finset.prod_le_prod
        · intro p hp
          have hp1 : (1 : ℝ) < p := by exact_mod_cast (hS p hp).one_lt
          have hp0 : (0 : ℝ) < p := by linarith
          apply inv_nonneg.mpr
          have : 1/(p : ℝ) < 1 := (div_lt_iff₀ hp0).mpr (by linarith)
          simpa only [one_div] using (sub_nonneg.mpr this.le)
        · intro p hp
          exact sl_prime_factor_bound (hS p hp)
      _ = Real.exp (∑ p ∈ S, 2/(p : ℝ)) := (Real.exp_sum _ _).symm
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        have he : (∑ p ∈ S, 2/(p : ℝ)) = 2*(∑ p ∈ range N, sl_u P p) := by
          simp only [S,sum_filter,sl_u,mul_sum]
          apply sum_congr rfl
          intro p _
          split <;> simp_all [div_eq_mul_inv]
        rw [he]
        exact mul_le_mul_of_nonneg_left (hu.sum_le_tsum (range N) (fun _ _ => sl_u_nonneg P _)) (by norm_num)
  exact hsum.trans hprod

lemma sl_close_primes {P : Set ℕ} (h : ∀ p ∈ P, p.Prime) (hP : P.Infinite)
    (hu : ¬ Summable (sl_u P)) {ε : ℝ} (hε : 0 < ε) (N : ℕ) :
    ∃ p ∈ P, ∃ r ∈ P, N ≤ p ∧ p < r ∧ (r : ℝ) ≤ (1+ε)*(p : ℝ) := by
  by_contra hnone
  have hgap : ∀ p ∈ P, ∀ r ∈ P, N ≤ p → p < r → (1+ε)*(p : ℝ) < r := by
    intro p hp r hr hN hpr
    exact lt_of_not_ge (fun hb => hnone ⟨p,hp,r,hr,hN,hpr,hb⟩)
  let b : ℕ → ℕ := Nat.nth (· ∈ P)
  have hb : StrictMono b := Nat.nth_strictMono hP
  have hmem (n : ℕ) : b n ∈ P := Nat.nth_mem_of_infinite hP n
  have hbpos (n : ℕ) : (0 : ℝ) < b n := by exact_mod_cast (h (b n) (hmem n)).pos
  have hr0 : (0 : ℝ) < 1+ε := by linarith
  have hr1 : 1/(1+ε) < (1 : ℝ) := (div_lt_iff₀ hr0).mpr (by linarith)
  have hs : Summable (fun n : ℕ => 1/(b n : ℝ)) := by
    apply summable_of_ratio_norm_eventually_le hr1
    filter_upwards [eventually_ge_atTop N] with n hn
    simp only [Real.norm_eq_abs,abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1/(b (n+1) : ℝ)),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1/(b n : ℝ))]
    have hg := hgap (b n) (hmem n) (b (n+1)) (hmem (n+1)) (hn.trans (hb.id_le n)) (hb (by omega))
    rw [one_div_mul_one_div]
    exact (div_le_div_iff₀ (hbpos (n+1)) (mul_pos hr0 (hbpos n))).mpr (by simpa using hg.le)
  apply hu
  apply (hb.injective.summable_iff ?_).mp
  · convert hs using 1
    apply funext
    intro n
    simp [sl_u,hmem n]
  · intro n hn
    have hnP : n ∉ P := by
      intro hnP
      apply hn
      exact (Nat.range_nth_of_infinite hP).symm ▸ hnP
    simp [sl_u,hnP]

end OpenProofs.Lib.SmoothLcm
