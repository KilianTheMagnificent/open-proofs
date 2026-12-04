import FormalConjectures.Books.UniformDistributionOfSequences.Equidistribution

/-!
# `Equidistribution.isAccumulationPoint_three_halves_pow_infinite`

Upstream: `Equidistribution.isAccumulationPoint_three_halves_pow_infinite` (category research solved), `FormalConjectures/Books/UniformDistributionOfSequences/Equidistribution.lean` line 104.
Proof idea: if the accumulation set were finite, choose a nearest accumulation point to every fractional part. The approximation errors tend to zero. The integer relation between consecutive fractional parts makes three times an error minus twice the next error take only finitely many values, so this difference is eventually zero. Bounded errors expanding by three halves must vanish, forcing an injective sequence eventually into a finite set.
-/

open scoped Topology
open Equidistribution
open Set Filter Metric

namespace OpenProofs.Equidistribution


theorem op_finite_range_tendsto_zero {v : ℕ → ℝ}
    (hv : (Set.range v).Finite) (ht : Tendsto v atTop (𝓝 0)) :
    ∀ᶠ n in atTop, v n = 0 := by
  have hn : (Set.range v \ {0})ᶜ ∈ 𝓝 (0 : ℝ) :=
    hv.sdiff.isClosed.isOpen_compl.mem_nhds (by simp)
  filter_upwards [ht hn] with n hn
  by_contra hne
  exact hn ⟨⟨n, rfl⟩, by simpa using hne⟩

theorem op_bounded_expanding_error (e : ℕ → ℝ)
    (hb : ∀ n, |e n| ≤ 1)
    (hr : ∀ n, e (n + 1) = (3 / 2 : ℝ) * e n) : e 0 = 0 := by
  have he : ∀ n, e 0 = (2 / 3 : ℝ) ^ n * e n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, hr, ih]; ring
  have hle : ∀ n, |e 0| ≤ (2 / 3 : ℝ) ^ n := by
    intro n
    calc
      |e 0| = (2 / 3 : ℝ) ^ n * |e n| := by
        rw [he n, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2 / 3 : ℝ) ^ n)]
      _ ≤ (2 / 3 : ℝ) ^ n * 1 := mul_le_mul_of_nonneg_left (hb n) (by positivity)
      _ = _ := mul_one _
  have hz : |e 0| ≤ 0 := ge_of_tendsto
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2 / 3)
      (by norm_num : (2 / 3 : ℝ) < 1)) (Eventually.of_forall hle)
  exact abs_eq_zero.mp (le_antisymm hz (abs_nonneg _))

theorem op_injective_cluster_acc {f : ℕ → ℝ} (hf : Function.Injective f)
    {x : ℝ} (hx : MapClusterPt x atTop f) :
    x ∈ closure (Set.range f \ {x}) := by
  apply mem_closure_iff_nhds.2
  intro U hU
  have hfreq := mapClusterPt_iff_frequently.1 hx U hU
  by_cases hr : x ∈ Set.range f
  · obtain ⟨n, rfl⟩ := hr
    obtain ⟨m, hm, hmU⟩ := frequently_atTop.1 hfreq (n + 1)
    refine ⟨f m, hmU, ⟨m, rfl⟩, ?_⟩
    simp only [mem_singleton_iff]
    intro he
    have := hf he
    omega
  · obtain ⟨n, hn⟩ := hfreq.exists
    refine ⟨f n, hn, ⟨n, rfl⟩, ?_⟩
    simp only [mem_singleton_iff]
    intro he
    exact hr ⟨n, he⟩

theorem op_infDist_tendsto_of_acc (f : ℕ → ℝ) (hf : Function.Injective f)
    (hb : ∀ n, f n ∈ Set.Icc (0 : ℝ) 1)
    (A : Set ℝ) (hA : ∀ x, x ∈ closure (Set.range f \ {x}) → x ∈ A) :
    Tendsto (fun n => infDist (f n) A) atTop (𝓝 0) := by
  have ht : Tendsto f atTop (𝓝ˢ A) :=
    isCompact_Icc.tendsto_nhdsSet_of_mapClusterPt (Eventually.of_forall hb)
      (fun x _ hx => hA x (op_injective_cluster_acc hf hx))
  have hc : Tendsto (fun x : ℝ => infDist x A) (𝓝ˢ A) (𝓝 0) := by
    intro U hU
    apply mem_nhdsSet_iff_forall.2
    intro x hx
    have hh := (continuous_infDist_pt A).tendsto x
    rw [infDist_zero_of_mem hx] at hh
    exact hh hU
  exact hc.comp ht

theorem op_fract_integer_relation (x y : ℝ) (h : 2 * y = 3 * x) :
    ((2 * ⌊y⌋ - 3 * ⌊x⌋ : ℤ) : ℝ) = 3 * Int.fract x - 2 * Int.fract y := by
  push_cast
  rw [Int.fract, Int.fract]
  linarith

theorem isAccumulationPoint_three_halves_pow_infinite :
    {x | IsAccumulationPoint x (fun n => Int.fract <| (3 / 2 : ℝ)^n)}.Infinite := by
  classical
  let f : ℕ → ℝ := fun n => Int.fract ((3 / 2 : ℝ) ^ n)
  let A : Set ℝ := {x | IsAccumulationPoint x f}
  change A.Infinite
  by_contra hnot
  have hAfin : A.Finite := Set.not_infinite.mp hnot
  have hAne : A.Nonempty := isAccumulationPoint_three_halves_pow_exists
  have hf : Function.Injective f := fract_three_halves_pow_injective
  have hb : ∀ n, f n ∈ Set.Icc (0 : ℝ) 1 :=
    fun n => ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  have hAsub : A ⊆ Set.Icc (0 : ℝ) 1 := by
    intro x hx
    change x ∈ closure (Set.range f \ {x}) at hx
    apply closure_minimal _ isClosed_Icc hx
    rintro y ⟨⟨n, rfl⟩, _⟩
    exact hb n
  choose a ha hd using fun n => hAfin.isCompact.exists_infDist_eq_dist hAne (f n)
  let e : ℕ → ℝ := fun n => f n - a n
  have heb : ∀ n, |e n| ≤ 1 := by
    intro n
    have hfbd := hb n
    have habd := hAsub (ha n)
    dsimp [e]
    exact abs_le.mpr ⟨by linarith [hfbd.1, habd.2], by linarith [hfbd.2, habd.1]⟩
  have heto : Tendsto e atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have ht := op_infDist_tendsto_of_acc f hf hb A (fun _ hx => hx)
    have heq : (fun n => ‖e n‖) = (fun n => infDist (f n) A) := by
      funext n
      rw [hd n]
      simp [e, Real.norm_eq_abs, Real.dist_eq]
    rwa [heq]
  let z : ℕ → ℤ := fun n => 2 * ⌊(3 / 2 : ℝ) ^ (n + 1)⌋ -
    3 * ⌊(3 / 2 : ℝ) ^ n⌋
  have hz : ∀ n, (z n : ℝ) = 3 * f n - 2 * f (n + 1) := by
    intro n
    have hp : 2 * (3 / 2 : ℝ) ^ (n + 1) = 3 * (3 / 2 : ℝ) ^ n := by
      rw [pow_succ]
      ring
    exact op_fract_integer_relation _ _ hp
  have hzbd : ∀ n, z n ∈ Set.Icc (-2 : ℤ) 3 := by
    intro n
    have hn := hb n
    have hn' := hb (n + 1)
    have hz' := hz n
    constructor
    · exact_mod_cast (show (-2 : ℝ) ≤ (z n : ℝ) by linarith [hn.1, hn'.2])
    · exact_mod_cast (show (z n : ℝ) ≤ 3 by linarith [hn.2, hn'.1])
  let S : Set (ℤ × ℝ × ℝ) := Set.Icc (-2 : ℤ) 3 ×ˢ A ×ˢ A
  have hS : S.Finite := (Set.finite_Icc (-2 : ℤ) 3).prod (hAfin.prod hAfin)
  have hRfin : (Set.range (fun n => 3 * e n - 2 * e (n + 1))).Finite := by
    apply (hS.image (fun t => (t.1 : ℝ) - 3 * t.2.1 + 2 * t.2.2)).subset
    rintro y ⟨n, rfl⟩
    refine ⟨(z n, a n, a (n + 1)), ⟨hzbd n, ha n, ha (n + 1)⟩, ?_⟩
    dsimp
    rw [hz n]
    dsimp [e]
    ring
  have hRto : Tendsto (fun n => 3 * e n - 2 * e (n + 1)) atTop (𝓝 0) := by
    simpa using (heto.const_mul 3).sub ((heto.comp (tendsto_add_atTop_nat 1)).const_mul 2)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (op_finite_range_tendsto_zero hRfin hRto)
  have hezero : ∀ n, N ≤ n → e n = 0 := by
    intro n hn
    have hh := op_bounded_expanding_error (fun k => e (n + k)) (fun k => heb (n + k))
      (fun k => by
        have hrel := hN (n + k) (by omega)
        have heq : n + (k + 1) = n + k + 1 := by omega
        rw [heq]
        linarith)
    simpa using hh
  have htail : (Set.range (fun k => f (N + k))).Infinite := by
    apply Set.infinite_range_of_injective
    intro i j hij
    have := hf hij
    omega
  apply htail.not_finite
  apply hAfin.subset
  rintro y ⟨k, rfl⟩
  have heq := hezero (N + k) (by omega)
  have hfa : f (N + k) = a (N + k) := sub_eq_zero.mp heq
  change f (N + k) ∈ A
  rw [hfa]
  exact ha (N + k)

end OpenProofs.Equidistribution
