import FormalConjectures.Books.UniformDistributionOfSequences.Equidistribution

/-!
# `Equidistribution.isEquidistributedModuloOne_transcendental_three_halves_pow`

Upstream: `Equidistribution.isEquidistributedModuloOne_transcendental_three_halves_pow` (category research solved), `FormalConjectures/Books/UniformDistributionOfSequences/Equidistribution.lean` line 95.

Proof idea: Let $\alpha = (3/2)^8 = 6561/256 > 25$. For each binary sequence $u : \mathbb{N} \to \mathrm{Bool}$,
we build nested closed intervals $I_j(u) = [m_j / \alpha^j, (m_j + 1/10) / \alpha^j]$ via `Nat.rec` with
$m_0 = 0$ and $m_{j+1} = \lceil \alpha m_j \rceil + (1 \text{ if } u(j) \text{ else } 0)$. Because
$\alpha / 10 > 21 / 10$, both choices yield disjoint subintervals of $I_j(u)$, so the supremum
$x(u) = \sup_j (m_j / \alpha^j)$ defines an injective map from $\mathbb{N} \to \mathrm{Bool}$ into
$\mathbb{R}$ satisfying $\mathrm{fract}(x(u) \cdot (3/2)^{8j}) \in [0, 1/10]$ for every $j$. Since
$\mathbb{N} \to \mathrm{Bool}$ is uncountable (by diagonalization) while the algebraic reals over
$\mathbb{Q}$ are countable, some $x(u)$ is transcendental. Along $N = 8k$ ($k \ge 1$), at least $k$
indices $8j < 8k$ have fractional part in $[0, 1/10]$, giving frequency at least $1/8 > 1/10$ and
contradicting equidistribution modulo $1$.
-/

open scoped Topology
open Equidistribution

namespace OpenProofs.Equidistribution

private noncomputable abbrev threeHalvesPow8 : ℝ := (3 / 2 : ℝ) ^ 8

private lemma threeHalvesPow8_pos : (0 : ℝ) < threeHalvesPow8 := by
  norm_num [threeHalvesPow8]

private noncomputable def nestedNum (u : ℕ → Bool) : ℕ → ℤ :=
  Nat.rec 0 fun j m => ⌈threeHalvesPow8 * (m : ℝ)⌉ + if u j then 1 else 0

private lemma nestedNum_succ (u : ℕ → Bool) (j : ℕ) :
    nestedNum u (j + 1) = ⌈threeHalvesPow8 * (nestedNum u j : ℝ)⌉ + if u j then 1 else 0 :=
  rfl

private noncomputable def nestedLeft (u : ℕ → Bool) (j : ℕ) : ℝ :=
  (nestedNum u j : ℝ) / threeHalvesPow8 ^ j

private noncomputable def nestedRight (u : ℕ → Bool) (j : ℕ) : ℝ :=
  ((nestedNum u j : ℝ) + 1 / 10) / threeHalvesPow8 ^ j

private lemma nestedLeft_le_succ (u : ℕ → Bool) (j : ℕ) :
    nestedLeft u j ≤ nestedLeft u (j + 1) := by
  unfold nestedLeft
  have hpos : (0 : ℝ) < threeHalvesPow8 ^ j := pow_pos threeHalvesPow8_pos j
  have hpos1 : (0 : ℝ) < threeHalvesPow8 ^ (j + 1) := pow_pos threeHalvesPow8_pos (j + 1)
  rw [div_le_div_iff₀ hpos hpos1, pow_succ]
  have hceil : threeHalvesPow8 * (nestedNum u j : ℝ) ≤
      (⌈threeHalvesPow8 * (nestedNum u j : ℝ)⌉ : ℝ) := Int.le_ceil _
  have hnum : threeHalvesPow8 * (nestedNum u j : ℝ) ≤ (nestedNum u (j + 1) : ℝ) := by
    rw [nestedNum_succ]
    push_cast
    split_ifs <;> linarith
  calc (nestedNum u j : ℝ) * (threeHalvesPow8 ^ j * threeHalvesPow8)
      = (threeHalvesPow8 * (nestedNum u j : ℝ)) * threeHalvesPow8 ^ j := by ring
    _ ≤ (nestedNum u (j + 1) : ℝ) * threeHalvesPow8 ^ j :=
        mul_le_mul_of_nonneg_right hnum hpos.le

private lemma nestedRight_succ_le (u : ℕ → Bool) (j : ℕ) :
    nestedRight u (j + 1) ≤ nestedRight u j := by
  unfold nestedRight
  have hpos : (0 : ℝ) < threeHalvesPow8 ^ j := pow_pos threeHalvesPow8_pos j
  have hpos1 : (0 : ℝ) < threeHalvesPow8 ^ (j + 1) := pow_pos threeHalvesPow8_pos (j + 1)
  rw [div_le_div_iff₀ hpos1 hpos, pow_succ]
  have hceil : (⌈threeHalvesPow8 * (nestedNum u j : ℝ)⌉ : ℝ) <
      threeHalvesPow8 * (nestedNum u j : ℝ) + 1 := Int.ceil_lt_add_one _
  have hbit : (if u j then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
  have hgt : (1 : ℝ) + 1 + 1 / 10 ≤ threeHalvesPow8 / 10 := by norm_num [threeHalvesPow8]
  have hnum : (nestedNum u (j + 1) : ℝ) + 1 / 10 ≤
      threeHalvesPow8 * (nestedNum u j : ℝ) + threeHalvesPow8 / 10 := by
    rw [nestedNum_succ]
    push_cast
    calc (⌈threeHalvesPow8 * (nestedNum u j : ℝ)⌉ : ℝ) + (if u j then (1 : ℝ) else 0) + 1 / 10
        ≤ (threeHalvesPow8 * (nestedNum u j : ℝ) + 1) + 1 + 1 / 10 :=
          add_le_add_left (add_le_add hceil.le hbit) _
      _ ≤ threeHalvesPow8 * (nestedNum u j : ℝ) + threeHalvesPow8 / 10 := by linarith
  calc ((nestedNum u (j + 1) : ℝ) + 1 / 10) * threeHalvesPow8 ^ j
      ≤ (threeHalvesPow8 * (nestedNum u j : ℝ) + threeHalvesPow8 / 10) * threeHalvesPow8 ^ j :=
        mul_le_mul_of_nonneg_right hnum hpos.le
    _ = ((nestedNum u j : ℝ) + 1 / 10) * (threeHalvesPow8 ^ j * threeHalvesPow8) := by ring

private lemma nestedLeft_le_right (u : ℕ → Bool) (j k : ℕ) :
    nestedLeft u j ≤ nestedRight u k := by
  have hmono : Monotone (nestedLeft u) := monotone_nat_of_le_succ (nestedLeft_le_succ u)
  have hanti : Antitone (nestedRight u) := antitone_nat_of_succ_le (nestedRight_succ_le u)
  have h1 : nestedLeft u j ≤ nestedLeft u (max j k) := hmono (le_max_left j k)
  have h2 : nestedLeft u (max j k) ≤ nestedRight u (max j k) := by
    unfold nestedLeft nestedRight
    have hpos : (0 : ℝ) < threeHalvesPow8 ^ max j k := pow_pos threeHalvesPow8_pos _
    exact div_le_div_of_nonneg_right (by linarith) hpos.le
  have h3 : nestedRight u (max j k) ≤ nestedRight u k := hanti (le_max_right j k)
  exact h1.trans (h2.trans h3)

private noncomputable def nestedPt (u : ℕ → Bool) : ℝ :=
  ⨆ j : ℕ, nestedLeft u j

private lemma nestedLeft_le_pt (u : ℕ → Bool) (j : ℕ) :
    nestedLeft u j ≤ nestedPt u := by
  refine le_ciSup ?_ j
  exact ⟨nestedRight u 0, by rintro _ ⟨k, rfl⟩; exact nestedLeft_le_right u k 0⟩

private lemma nestedPt_le_right (u : ℕ → Bool) (j : ℕ) :
    nestedPt u ≤ nestedRight u j :=
  ciSup_le fun k => nestedLeft_le_right u k j

private lemma nestedNum_eq_of_eq_lt {u v : ℕ → Bool} (n : ℕ) (h : ∀ k < n, u k = v k) :
    nestedNum u n = nestedNum v n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hn : nestedNum u n = nestedNum v n := ih fun k hk => h k (Nat.lt_succ_of_lt hk)
    have hu : u n = v n := h n (Nat.lt_succ_self n)
    rw [nestedNum_succ, nestedNum_succ, hn, hu]

private lemma nestedPt_injective : Function.Injective nestedPt := by
  classical
  intro u v huv
  by_contra hne
  have hex : ∃ n : ℕ, u n ≠ v n := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  let j : ℕ := Nat.find hex
  have hj_ne : u j ≠ v j := Nat.find_spec hex
  have hj_eq : nestedNum u j = nestedNum v j :=
    nestedNum_eq_of_eq_lt j fun k hk => not_not.mp (Nat.find_min hex hk)
  have hpos : (0 : ℝ) < threeHalvesPow8 ^ (j + 1) := pow_pos threeHalvesPow8_pos (j + 1)
  cases hu : u j <;> cases hv : v j
  · exact hj_ne (hu.trans hv.symm)
  · have hlt : nestedRight u (j + 1) < nestedLeft v (j + 1) := by
      unfold nestedRight nestedLeft
      rw [div_lt_div_iff_of_pos_right hpos, nestedNum_succ, nestedNum_succ, hj_eq, hu, hv]
      push_cast
      norm_num
    have hle1 : nestedPt u ≤ nestedRight u (j + 1) := nestedPt_le_right u (j + 1)
    have hle2 : nestedLeft v (j + 1) ≤ nestedPt v := nestedLeft_le_pt v (j + 1)
    linarith
  · have hlt : nestedRight v (j + 1) < nestedLeft u (j + 1) := by
      unfold nestedRight nestedLeft
      rw [div_lt_div_iff_of_pos_right hpos, nestedNum_succ, nestedNum_succ, hj_eq, hu, hv]
      push_cast
      norm_num
    have hle1 : nestedPt v ≤ nestedRight v (j + 1) := nestedPt_le_right v (j + 1)
    have hle2 : nestedLeft u (j + 1) ≤ nestedPt u := nestedLeft_le_pt u (j + 1)
    linarith
  · exact hj_ne (hu.trans hv.symm)

private lemma fract_nestedPt_mem (u : ℕ → Bool) (j : ℕ) :
    Int.fract (nestedPt u * (3 / 2 : ℝ) ^ (8 * j)) ∈ Set.Icc (0 : ℝ) (1 / 10) := by
  have hpos : (0 : ℝ) < threeHalvesPow8 ^ j := pow_pos threeHalvesPow8_pos j
  have hpow : (3 / 2 : ℝ) ^ (8 * j) = threeHalvesPow8 ^ j := by
    rw [pow_mul]
  rw [hpow]
  have hlo : (nestedNum u j : ℝ) ≤ nestedPt u * threeHalvesPow8 ^ j := by
    have h := nestedLeft_le_pt u j
    unfold nestedLeft at h
    exact (div_le_iff₀ hpos).mp h
  have hhi : nestedPt u * threeHalvesPow8 ^ j ≤ (nestedNum u j : ℝ) + 1 / 10 := by
    have h := nestedPt_le_right u j
    unfold nestedRight at h
    exact (le_div_iff₀ hpos).mp h
  have hfloor : ⌊nestedPt u * threeHalvesPow8 ^ j⌋ = nestedNum u j :=
    Int.floor_eq_iff.mpr ⟨hlo, hhi.trans_lt (by linarith)⟩
  refine ⟨Int.fract_nonneg _, ?_⟩
  rw [Int.fract, hfloor]
  linarith

private lemma not_countable_nat_bool : ¬ Countable (ℕ → Bool) := by
  intro hc
  obtain ⟨f, hf⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨k, hk⟩ := hf (fun n => !(f n n))
  have hkk : f k k = !(f k k) := congrFun hk k
  cases h : f k k <;> simp [h] at hkk

private lemma exists_transcendental_nestedPt :
    ∃ u : ℕ → Bool, Transcendental ℚ (nestedPt u) := by
  by_contra hall
  push Not at hall
  have halg : ∀ u : ℕ → Bool, IsAlgebraic ℚ (nestedPt u) := fun u =>
    not_not.mp (hall u)
  have hcount_alg : Countable { r : ℝ // IsAlgebraic ℚ r } :=
    Set.countable_coe_iff.mpr (Algebraic.countable ℚ ℝ)
  let g : (ℕ → Bool) → { r : ℝ // IsAlgebraic ℚ r } := fun u => ⟨nestedPt u, halg u⟩
  have hg_inj : Function.Injective g := fun u v h =>
    nestedPt_injective (congrArg Subtype.val h)
  exact not_countable_nat_bool hg_inj.countable

theorem isEquidistributedModuloOne_transcendental_three_halves_pow :
    ¬ ∀ x : ℝ, Transcendental ℚ x →
      IsEquidistributedModuloOne (fun n ↦ x * (3 / 2 : ℝ) ^ n) := by
  intro hforall
  obtain ⟨u, hu⟩ := exists_transcendental_nestedPt
  have heq : IsEquidistributedModuloOne (fun n ↦ nestedPt u * (3 / 2 : ℝ) ^ n) :=
    hforall (nestedPt u) hu
  have hlim : Filter.atTop.Tendsto
      (fun n : ℕ => (((Finset.range n).filter
        fun m => Int.fract (nestedPt u * (3 / 2 : ℝ) ^ m) ∈ Set.Icc (0 : ℝ) (1 / 10)).card : ℝ) /
        (n : ℝ))
      (𝓝 ((1 / 10 - 0 : ℝ) / (1 - 0))) :=
    heq 0 (1 / 10) (by norm_num) (Set.Icc_subset_Icc (by norm_num) (by norm_num))
  have hval : ((1 / 10 - 0 : ℝ) / (1 - 0)) = (1 / 10 : ℝ) := by norm_num
  rw [hval] at hlim
  have hmul : Filter.atTop.Tendsto (fun k : ℕ => 8 * k) Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun a ha => by omega⟩
  have hlim' : Filter.atTop.Tendsto
      (fun k : ℕ => (((Finset.range (8 * k)).filter
        fun m => Int.fract (nestedPt u * (3 / 2 : ℝ) ^ m) ∈ Set.Icc (0 : ℝ) (1 / 10)).card : ℝ) /
        ((8 * k : ℕ) : ℝ))
      (𝓝 (1 / 10 : ℝ)) :=
    hlim.comp hmul
  have hge : ∀ᶠ k : ℕ in Filter.atTop,
      (1 / 8 : ℝ) ≤ (((Finset.range (8 * k)).filter
        fun m => Int.fract (nestedPt u * (3 / 2 : ℝ) ^ m) ∈ Set.Icc (0 : ℝ) (1 / 10)).card : ℝ) /
        ((8 * k : ℕ) : ℝ) := by
    refine Filter.eventually_atTop.mpr ⟨1, fun k hk => ?_⟩
    have hsub : (Finset.range k).image (fun j => 8 * j) ⊆
        (Finset.range (8 * k)).filter
          (fun m => Int.fract (nestedPt u * (3 / 2 : ℝ) ^ m) ∈ Set.Icc (0 : ℝ) (1 / 10)) := by
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨j, hj, rfl⟩
      rw [Finset.mem_range] at hj
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), fract_nestedPt_mem u j⟩
    have hcard_img : ((Finset.range k).image (fun j => 8 * j)).card = k := by
      rw [Finset.card_image_of_injective _ (fun a b hab => by omega), Finset.card_range]
    have hcard : k ≤ ((Finset.range (8 * k)).filter
        (fun m => Int.fract (nestedPt u * (3 / 2 : ℝ) ^ m) ∈ Set.Icc (0 : ℝ) (1 / 10))).card :=
      calc k = ((Finset.range k).image (fun j => 8 * j)).card := hcard_img.symm
        _ ≤ ((Finset.range (8 * k)).filter
            (fun m => Int.fract (nestedPt u * (3 / 2 : ℝ) ^ m) ∈ Set.Icc (0 : ℝ) (1 / 10))).card :=
            Finset.card_le_card hsub
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hcard_real : (k : ℝ) ≤ (((Finset.range (8 * k)).filter
        (fun m => Int.fract (nestedPt u * (3 / 2 : ℝ) ^ m) ∈ Set.Icc (0 : ℝ) (1 / 10))).card : ℝ) := by
      exact_mod_cast hcard
    rw [Nat.cast_mul, Nat.cast_ofNat, le_div_iff₀ (by positivity)]
    linarith
  have hcontra : (1 / 8 : ℝ) ≤ (1 / 10 : ℝ) := ge_of_tendsto hlim' hge
  norm_num at hcontra

end OpenProofs.Equidistribution
