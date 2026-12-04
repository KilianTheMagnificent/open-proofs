import FormalConjectures.ErdosProblems.«1084»

/-!
# `Erdos1084.erdos_1084.variants.upper_d1`

Upstream: `Erdos1084.erdos_1084.variants.upper_d1` (category research solved), `FormalConjectures/ErdosProblems/1084.lean` line 53.
Proof idea: Identify `ℝ^ 1` with `ℝ` via coordinate `0`, where Euclidean distance equals `|x 0 - y 0|`.
For the upper bound `f 1 n ≤ n - 1`, any finite set `s ⊆ ℝ^ 1` has at most `s.card - 1` unit-distance pairs
because sending each unit-distance unordered pair `{x, y}` to `min (x 0) (y 0)` maps injectively into
`t.erase (t.max' _)`, where `t` is the image of `s` under coordinate `0` (as `max (x 0) (y 0) = min (x 0) (y 0) + 1`
is uniquely determined by the minimum and stays at most `t.max' _`). For the lower bound `n - 1 ≤ f 1 n`,
the `n`-point integer grid `{0, 1, ..., n - 1}` in `ℝ^ 1` is `1`-separated and contains the `n - 1` distinct
unit-distance pairs `{k, k + 1}` for `0 ≤ k < n - 1`.
-/

open Finset Filter Metric Real
open scoped EuclideanGeometry
open Erdos1084

namespace OpenProofs.Erdos1084

variable {n : ℕ}

private lemma p1084_dist_eq_abs (x y : ℝ^ 1) : dist x y = |x 0 - y 0| := by
  rw [EuclideanSpace.dist_eq, Fintype.sum_unique, Real.sqrt_sq dist_nonneg, Real.dist_eq]
  rfl

private lemma p1084_coord_injective : Function.Injective (fun x : ℝ^ 1 => x 0) := by
  intro x y hxy
  refine PiLp.ext fun i => ?_
  rw [Fin.eq_zero i]
  exact hxy

private lemma p1084_unitDistNum_le (s : Finset (ℝ^ 1)) : unitDistNum s ≤ s.card - 1 := by
  change #{p ∈ s.sym2 | dist p.out.1 p.out.2 = 1} ≤ s.card - 1
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · set t : Finset ℝ := s.image (fun x : ℝ^ 1 => x 0)
    have ht : t.Nonempty := hs.image _
    set M : ℝ := t.max' ht
    have hcard : (t.erase M).card = s.card - 1 := by
      rw [Finset.card_erase_of_mem (Finset.max'_mem t ht),
        Finset.card_image_of_injective s p1084_coord_injective]
    rw [← hcard]
    refine Finset.card_le_card_of_injOn (fun p : Sym2 (ℝ^ 1) => min (p.out.1 0) (p.out.2 0)) ?_ ?_
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_filter] at hp
      obtain ⟨hps, hdist⟩ := hp
      rw [p1084_dist_eq_abs] at hdist
      have h1 : p.out.1 ∈ s := (Finset.mem_sym2_iff.mp hps) p.out.1 p.out_fst_mem
      have h2 : p.out.2 ∈ s := (Finset.mem_sym2_iff.mp hps) p.out.2 p.out_snd_mem
      have ha : p.out.1 0 ∈ t := Finset.mem_image_of_mem _ h1
      have hb : p.out.2 0 ∈ t := Finset.mem_image_of_mem _ h2
      have hmin_mem : min (p.out.1 0) (p.out.2 0) ∈ t := by
        rcases le_total (p.out.1 0) (p.out.2 0) with hle | hle
        · rwa [min_eq_left hle]
        · rwa [min_eq_right hle]
      have hmax_mem : max (p.out.1 0) (p.out.2 0) ∈ t := by
        rcases le_total (p.out.1 0) (p.out.2 0) with hle | hle
        · rwa [max_eq_right hle]
        · rwa [max_eq_left hle]
      have hmin_lt_max : min (p.out.1 0) (p.out.2 0) < max (p.out.1 0) (p.out.2 0) := by
        rcases le_total (p.out.1 0) (p.out.2 0) with hle | hle
        · rw [min_eq_left hle, max_eq_right hle]
          rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hdist
          linarith
        · rw [min_eq_right hle, max_eq_left hle]
          rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hdist
          linarith
      have hmax_le : max (p.out.1 0) (p.out.2 0) ≤ M := Finset.le_max' t _ hmax_mem
      exact Finset.mem_coe.mpr
        (Finset.mem_erase.mpr ⟨ne_of_lt (lt_of_lt_of_le hmin_lt_max hmax_le), hmin_mem⟩)
    · intro p₁ hp₁ p₂ hp₂ hmin
      dsimp only at hmin
      simp only [Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
      have hd1 : |p₁.out.1 0 - p₁.out.2 0| = 1 := by
        rw [← p1084_dist_eq_abs]; exact hp₁.2
      have hd2 : |p₂.out.1 0 - p₂.out.2 0| = 1 := by
        rw [← p1084_dist_eq_abs]; exact hp₂.2
      have hpair :
          (p₁.out.1 0 = p₂.out.1 0 ∧ p₁.out.2 0 = p₂.out.2 0) ∨
          (p₁.out.1 0 = p₂.out.2 0 ∧ p₁.out.2 0 = p₂.out.1 0) := by
        rcases le_total (p₁.out.1 0) (p₁.out.2 0) with h1 | h1 <;>
        rcases le_total (p₂.out.1 0) (p₂.out.2 0) with h2 | h2
        · rw [min_eq_left h1, min_eq_left h2] at hmin
          rw [abs_of_nonpos (sub_nonpos.mpr h1)] at hd1
          rw [abs_of_nonpos (sub_nonpos.mpr h2)] at hd2
          exact Or.inl ⟨hmin, by linarith⟩
        · rw [min_eq_left h1, min_eq_right h2] at hmin
          rw [abs_of_nonpos (sub_nonpos.mpr h1)] at hd1
          rw [abs_of_nonneg (sub_nonneg.mpr h2)] at hd2
          exact Or.inr ⟨hmin, by linarith⟩
        · rw [min_eq_right h1, min_eq_left h2] at hmin
          rw [abs_of_nonneg (sub_nonneg.mpr h1)] at hd1
          rw [abs_of_nonpos (sub_nonpos.mpr h2)] at hd2
          exact Or.inr ⟨by linarith, hmin⟩
        · rw [min_eq_right h1, min_eq_right h2] at hmin
          rw [abs_of_nonneg (sub_nonneg.mpr h1)] at hd1
          rw [abs_of_nonneg (sub_nonneg.mpr h2)] at hd2
          exact Or.inl ⟨by linarith, hmin⟩
      rw [← p₁.out_eq, ← p₂.out_eq]
      change s(p₁.out.1, p₁.out.2) = s(p₂.out.1, p₂.out.2)
      rcases hpair with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · rw [p1084_coord_injective ha, p1084_coord_injective hb]
      · rw [p1084_coord_injective ha, p1084_coord_injective hb, Sym2.eq_swap]

private lemma p1084_upper (n : ℕ) : f 1 n ≤ n - 1 := by
  change (⨆ (s : Finset (ℝ^ 1)) (_ : s.card = n) (_ : IsSeparated' 1 (s : Set (ℝ^ 1))),
    unitDistNum s) ≤ n - 1
  refine ciSup_le' fun s => ciSup_le' fun hcard => ciSup_le' fun _ => ?_
  rw [← hcard]
  exact p1084_unitDistNum_le s

private noncomputable def p1084_pt (k : ℕ) : ℝ^ 1 :=
  EuclideanSpace.single (0 : Fin 1) (k : ℝ)

private lemma p1084_pt_zero (k : ℕ) : p1084_pt k 0 = (k : ℝ) := by
  simp [p1084_pt]

private lemma p1084_pt_injective : Function.Injective p1084_pt := by
  intro a b hab
  have h0 : p1084_pt a 0 = p1084_pt b 0 := congrArg (fun x : ℝ^ 1 => x 0) hab
  rw [p1084_pt_zero, p1084_pt_zero] at h0
  exact Nat.cast_injective h0

private noncomputable def p1084_witness (n : ℕ) : Finset (ℝ^ 1) :=
  (Finset.range n).image p1084_pt

private lemma p1084_witness_card (n : ℕ) : (p1084_witness n).card = n := by
  rw [p1084_witness, Finset.card_image_of_injective _ p1084_pt_injective, Finset.card_range]

private lemma p1084_witness_sep (n : ℕ) :
    IsSeparated' 1 ((p1084_witness n : Finset (ℝ^ 1)) : Set (ℝ^ 1)) := by
  change ((p1084_witness n : Finset (ℝ^ 1)) : Set (ℝ^ 1)).Pairwise (1 ≤ edist · ·)
  intro x hx y hy hxy
  simp only [Finset.mem_coe, p1084_witness, Finset.mem_image] at hx hy
  obtain ⟨a, _, rfl⟩ := hx
  obtain ⟨b, _, rfl⟩ := hy
  have hab : a ≠ b := fun h => hxy (congrArg p1084_pt h)
  have hdist : (1 : ℝ) ≤ dist (p1084_pt a) (p1084_pt b) := by
    rw [p1084_dist_eq_abs, p1084_pt_zero, p1084_pt_zero]
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · have hle : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hlt
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have hle : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast hgt
      rw [abs_of_nonneg (by linarith)]
      linarith
  rw [edist_dist, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal hdist

private lemma p1084_witness_unitDistNum (n : ℕ) : n - 1 ≤ unitDistNum (p1084_witness n) := by
  change n - 1 ≤ #{p ∈ (p1084_witness n).sym2 | dist p.out.1 p.out.2 = 1}
  rw [← Finset.card_range (n - 1)]
  refine Finset.card_le_card_of_injOn (fun k : ℕ => s(p1084_pt k, p1084_pt (k + 1))) ?_ ?_
  · intro k hk
    rw [Finset.mem_coe, Finset.mem_range] at hk
    have hm1 : p1084_pt k ∈ p1084_witness n :=
      Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))
    have hm2 : p1084_pt (k + 1) ∈ p1084_witness n :=
      Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))
    have hsym : s(p1084_pt k, p1084_pt (k + 1)) ∈ (p1084_witness n).sym2 :=
      Finset.mk_mem_sym2_iff.mpr ⟨hm1, hm2⟩
    have hdist :
        dist (s(p1084_pt k, p1084_pt (k + 1))).out.1 (s(p1084_pt k, p1084_pt (k + 1))).out.2 = 1 := by
      have hout :
          s((s(p1084_pt k, p1084_pt (k + 1))).out.1, (s(p1084_pt k, p1084_pt (k + 1))).out.2) =
            s(p1084_pt k, p1084_pt (k + 1)) :=
        Quot.out_eq _
      rcases Sym2.eq_iff.mp hout with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2, p1084_dist_eq_abs, p1084_pt_zero, p1084_pt_zero]
        push_cast
        norm_num
      · rw [h1, h2, p1084_dist_eq_abs, p1084_pt_zero, p1084_pt_zero]
        push_cast
        norm_num
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hsym, hdist⟩)
  · intro a _ b _ hab
    rcases Sym2.eq_iff.mp hab with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact p1084_pt_injective h1
    · have ha := p1084_pt_injective h1
      have hb := p1084_pt_injective h2
      omega

theorem erdos_1084.variants.upper_d1 : f 1 n = n - 1 := by
  refine le_antisymm (p1084_upper n) ?_
  change n - 1 ≤ ⨆ (s : Finset (ℝ^ 1)) (_ : s.card = n) (_ : IsSeparated' 1 (s : Set (ℝ^ 1))),
    unitDistNum s
  have hbdd : BddAbove (Set.range fun s : Finset (ℝ^ 1) =>
      ⨆ (_ : s.card = n) (_ : IsSeparated' 1 (s : Set (ℝ^ 1))), unitDistNum s) := by
    refine ⟨n - 1, ?_⟩
    rintro _ ⟨s, rfl⟩
    refine ciSup_le' fun hcard => ciSup_le' fun _ => ?_
    rw [← hcard]
    exact p1084_unitDistNum_le s
  have hstep := le_ciSup hbdd (p1084_witness n)
  rw [ciSup_pos (p1084_witness_card n), ciSup_pos (p1084_witness_sep n)] at hstep
  exact (p1084_witness_unitDistNum n).trans hstep

end OpenProofs.Erdos1084
