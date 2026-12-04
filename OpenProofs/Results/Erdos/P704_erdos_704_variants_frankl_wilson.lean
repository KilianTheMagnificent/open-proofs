import FormalConjectures.ErdosProblems.«704»
import OpenProofs.Results.Erdos.P44_erdos_44_variants_empty_start

/-!
# `Erdos704.erdos_704.variants.frankl_wilson`

Upstream: `Erdos704.erdos_704.variants.frankl_wilson` (category research solved), `FormalConjectures/ErdosProblems/704.lean` line 101.
Proof idea: Frankl–Wilson (1981) modular intersection polynomial method over `ZMod p` on
`(2p - 1)`-subsets of `Fin (7p)`. Embed each `F ∈ powersetCard (2p - 1) univ` into `ℝ^n` (`n ≥ 7p`)
as `(√(2p))⁻¹` times its indicator vector; two subsets are at Euclidean distance `1` iff
`|F ∩ G| = p - 1`. In any monochromatic class `ℱ`, distinct `F, G ∈ ℱ` satisfy
`|F ∩ G| ≢ p - 1 (mod p)`. The functions `f_F(G) = ∏_{r < p - 1} (|F ∩ G| - r)` in
`Finset (Fin (7p)) → ZMod p` satisfy `f_F(F) ≠ 0` and `f_F(G) = 0` (`F ≠ G`), hence are linearly
independent, while lying in the span of `{χ_S : |S| ≤ p - 1}` (`χ_S(G) = 1_{S ⊆ G}`, using
`χ_S · χ_T = χ_{S ∪ T}`). Thus `|ℱ| ≤ ∑_{j < p} C(7p, j) ≤ p · C(7p, p)`. By an exact polynomial
ratio induction, `C(7p, 2p) / C(7p, p) ≥ (60 / 73) · (73 / 20)^p` for all `p ≥ 1`, so
`k ≥ (20 / (73 p)) · (73 / 20)^p`. Since `(73 / 20)^(1/7) > 1.2`, choosing a prime
`p ∈ [(999 / 1000)(n / 7), n / 7]` via `OpenProofs.Erdos44.exists_prime_in_ratio` yields
`k ≥ 1.2^n ≥ (1 - ε) · 1.2^n` for all sufficiently large `n`.
-/

open Filter
open scoped Topology
open Erdos704

namespace OpenProofs.Erdos704

private lemma e704_fw_indep_bound {m p : ℕ} (hp : p.Prime)
    (ℱ : Finset (Finset (Fin m)))
    (hcard : ∀ F ∈ ℱ, F.card = 2 * p - 1)
    (hinter : ∀ F ∈ ℱ, ∀ G ∈ ℱ, F ≠ G → (F ∩ G).card ≠ p - 1) :
    ℱ.card ≤ (Finset.univ.filter fun S : Finset (Fin m) => S.card ≤ p - 1).card := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : 2 ≤ p := hp.two_le
  let V := Finset (Fin m) → ZMod p
  let χ : Finset (Fin m) → V := fun S G => if S ⊆ G then 1 else 0
  have hχ_mul : ∀ (S T : Finset (Fin m)) (G : Finset (Fin m)),
      χ S G * χ T G = χ (S ∪ T) G := fun S T G => by
    dsimp only [χ]
    by_cases h1 : S ⊆ G <;> by_cases h2 : T ⊆ G <;> simp [Finset.union_subset_iff, h1, h2]
  let W : ℕ → Submodule (ZMod p) V := fun d =>
    Submodule.span (ZMod p) {φ : V | ∃ S : Finset (Fin m), S.card ≤ d ∧ φ = χ S}
  have hW_one : (fun _ : Finset (Fin m) => (1 : ZMod p)) ∈ W 0 := by
    refine Submodule.subset_span ⟨∅, by simp, ?_⟩
    funext G; simp [χ]
  have hW_step : ∀ (d : ℕ) (F : Finset (Fin m)) (r : ZMod p) (φ : V),
      φ ∈ W d → (fun G => φ G * (((F ∩ G).card : ZMod p) - r)) ∈ W (d + 1) := by
    intro d F r φ hφ
    let mulOp : V →ₗ[ZMod p] V :=
      { toFun := fun ψ G => ψ G * (((F ∩ G).card : ZMod p) - r)
        map_add' := fun ψ₁ ψ₂ => funext fun G => by
          change (ψ₁ G + ψ₂ G) * (((F ∩ G).card : ZMod p) - r) =
            ψ₁ G * (((F ∩ G).card : ZMod p) - r) + ψ₂ G * (((F ∩ G).card : ZMod p) - r)
          ring
        map_smul' := fun c ψ => funext fun G => by
          change (c * ψ G) * (((F ∩ G).card : ZMod p) - r) =
            c * (ψ G * (((F ∩ G).card : ZMod p) - r))
          ring }
    change mulOp φ ∈ W (d + 1)
    refine Submodule.span_induction ?_ (by rw [map_zero]; exact zero_mem _)
      (fun x y _ _ hx hy => by rw [map_add]; exact add_mem hx hy)
      (fun c x _ hx => by rw [map_smul]; exact Submodule.smul_mem _ c hx) hφ
    rintro _ ⟨S, hSd, rfl⟩
    have hsum_eq : mulOp (χ S) =
        (∑ i ∈ F, χ (insert i S)) - r • χ S := by
      funext G
      change χ S G * (((F ∩ G).card : ZMod p) - r) =
        ((∑ i ∈ F, χ (insert i S) : Finset (Fin m) → ZMod p) G) - r * χ S G
      rw [Finset.sum_apply]
      have hinter_eq : ((F ∩ G).card : ZMod p) = ∑ i ∈ F, χ {i} G := by
        rw [show F ∩ G = F.filter (· ∈ G) by ext i; simp, Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [χ, Finset.singleton_subset_iff]
      rw [hinter_eq, mul_sub, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [hχ_mul, show S ∪ {i} = insert i S by ext j; simp]
      · ring
    rw [hsum_eq]
    refine sub_mem ?_ ?_
    · refine Submodule.sum_mem _ fun i _ => Submodule.subset_span ?_
      exact ⟨insert i S, (Finset.card_insert_le i S).trans (by omega), rfl⟩
    · exact Submodule.smul_mem _ r (Submodule.subset_span ⟨S, by omega, rfl⟩)
  let polyF : Finset (Fin m) → V := fun F G =>
    ∏ r ∈ Finset.range (p - 1), (((F ∩ G).card : ZMod p) - (r : ZMod p))
  have hpoly_mem : ∀ F : Finset (Fin m), polyF F ∈ W (p - 1) := by
    intro F
    have hgen : ∀ d : ℕ,
        (fun G : Finset (Fin m) => ∏ r ∈ Finset.range d, (((F ∩ G).card : ZMod p) - (r : ZMod p))) ∈ W d := by
      intro d
      induction d with
      | zero => simpa using hW_one
      | succ d ih =>
        have heq : (fun G : Finset (Fin m) =>
              ∏ r ∈ Finset.range (d + 1), (((F ∩ G).card : ZMod p) - (r : ZMod p))) =
            (fun G => (∏ r ∈ Finset.range d, (((F ∩ G).card : ZMod p) - (r : ZMod p))) *
              (((F ∩ G).card : ZMod p) - (d : ZMod p))) := by
          funext G; exact Finset.prod_range_succ _ d
        rw [heq]
        exact hW_step d F (d : ZMod p) _ ih
    exact hgen (p - 1)
  have hdiag : ∀ F ∈ ℱ, polyF F F ≠ 0 := by
    intro F hF
    dsimp only [polyF]
    rw [Finset.inter_self, hcard F hF, Finset.prod_ne_zero_iff]
    intro r hr
    rw [Finset.mem_range] at hr
    intro h0
    have hsub_eq : (((2 * p - 1 : ℕ) : ZMod p) - (r : ZMod p)) = ((p - 1 - r : ℕ) : ZMod p) := by
      have : (2 * p - 1 : ℕ) = p + ((p - 1 - r) + r) := by omega
      rw [this, Nat.cast_add, Nat.cast_add, ZMod.natCast_self, zero_add]; ring
    rw [hsub_eq, ZMod.natCast_eq_zero_iff] at h0
    have hle := Nat.le_of_dvd (by omega) h0
    omega
  have hoff : ∀ F ∈ ℱ, ∀ G ∈ ℱ, F ≠ G → polyF F G = 0 := by
    intro F hF G hG hne
    have hlt : (F ∩ G).card < 2 * p - 1 := by
      have hle : (F ∩ G).card ≤ F.card := Finset.card_le_card Finset.inter_subset_left
      rw [hcard F hF] at hle
      by_contra hge
      have heq_card : (F ∩ G).card = F.card := by rw [hcard F hF]; omega
      have hFG : F ∩ G = F := Finset.eq_of_subset_of_card_le Finset.inter_subset_left heq_card.ge
      have hsub : F ⊆ G := hFG ▸ Finset.inter_subset_right
      exact hne (Finset.eq_of_subset_of_card_le hsub (by rw [hcard F hF, hcard G hG]))
    have hne_p1 : (F ∩ G).card ≠ p - 1 := hinter F hF G hG hne
    have hmod_lt : (F ∩ G).card % p < p - 1 := by
      by_cases hltp : (F ∩ G).card < p
      · rw [Nat.mod_eq_of_lt hltp]; omega
      · rw [show (F ∩ G).card = ((F ∩ G).card - p) + p by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
        omega
    dsimp only [polyF]
    refine Finset.prod_eq_zero (Finset.mem_range.mpr hmod_lt) ?_
    rw [ZMod.natCast_mod, sub_self]
  let fam : ℱ → W (p - 1) := fun F => ⟨polyF F.val, hpoly_mem F.val⟩
  have hli : LinearIndependent (ZMod p) fam := by
    rw [Fintype.linearIndependent_iff]
    intro c hc G
    have hval := congrArg (fun x : W (p - 1) => x.val G.val) hc
    rw [Submodule.coe_sum, Submodule.coe_zero] at hval
    change (∑ F : ℱ, (c F • fam F : W (p - 1)).val : Finset (Fin m) → ZMod p) G.val = 0 at hval
    rw [Finset.sum_apply] at hval
    change (∑ F : ℱ, c F * polyF F.val G.val) = 0 at hval
    rw [Finset.sum_eq_single G] at hval
    · exact (mul_eq_zero.mp hval).resolve_right (hdiag G.val G.property)
    · intro F _ hFG
      have hne : F.val ≠ G.val := fun h => hFG (Subtype.ext h)
      rw [hoff F.val F.property G.val G.property hne, mul_zero]
    · intro h; exact absurd (Finset.mem_univ G) h
  let Bset : Finset (Finset (Fin m)) := Finset.univ.filter fun S => S.card ≤ p - 1
  have hle_fin : ℱ.card ≤ Module.finrank (ZMod p) (W (p - 1)) := by
    simpa [Fintype.card_coe] using hli.fintype_card_le_finrank
  have hW_le : W (p - 1) ≤ LinearMap.range (Fintype.linearCombination (ZMod p) (fun S : Bset => χ S.val)) := by
    rw [Fintype.range_linearCombination]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨S, hS, rfl⟩
    exact Submodule.subset_span ⟨⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩⟩, rfl⟩
  have hfin_le : Module.finrank (ZMod p) (W (p - 1)) ≤ Bset.card :=
    (Submodule.finrank_mono hW_le).trans
      ((LinearMap.finrank_range_le _).trans
        (by rw [Module.finrank_pi_fintype]; simp [Module.finrank_self]))
  exact hle_fin.trans hfin_le

private lemma e704_choose_sum_le (p : ℕ) (hp : 1 ≤ p) :
    (Finset.univ.filter fun S : Finset (Fin (7 * p)) => S.card ≤ p - 1).card ≤
      p * (7 * p).choose p := by
  classical
  have hmono : ∀ j : ℕ, j < p → (7 * p).choose j ≤ (7 * p).choose (j + 1) := by
    intro j hj
    have h1 := Nat.choose_succ_right_eq (7 * p) j
    have h2 : j + 1 ≤ 7 * p - j := by omega
    have h3 : (7 * p).choose j * (j + 1) ≤ (7 * p).choose (j + 1) * (j + 1) := by
      calc (7 * p).choose j * (j + 1) ≤ (7 * p).choose j * (7 * p - j) :=
            Nat.mul_le_mul_left _ h2
        _ = (7 * p).choose (j + 1) * (j + 1) := by linarith [h1]
    exact Nat.le_of_mul_le_mul_right h3 (by omega)
  have hle_p : ∀ j : ℕ, j ≤ p → (7 * p).choose j ≤ (7 * p).choose p := by
    intro j hj
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hj
    induction d generalizing j with
    | zero => rw [show j = p by omega]
    | succ d ih =>
      exact (hmono j (by omega)).trans (ih (j + 1) (by omega) (by omega))
  have hbi : (Finset.univ.filter fun S : Finset (Fin (7 * p)) => S.card ≤ p - 1) =
      (Finset.range p).biUnion fun j => Finset.powersetCard j (Finset.univ : Finset (Fin (7 * p))) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_powersetCard, Finset.subset_univ]
    constructor
    · intro h; exact ⟨S.card, by omega, rfl⟩
    · rintro ⟨j, hj, rfl⟩; omega
  have hdisj : ((Finset.range p : Finset ℕ) : Set ℕ).PairwiseDisjoint
      fun j => Finset.powersetCard j (Finset.univ : Finset (Fin (7 * p))) := by
    intro i _ j _ hij
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro S hSi hSj
    rw [Finset.mem_powersetCard] at hSi hSj
    exact hij (hSi.2.symm.trans hSj.2)
  rw [hbi, Finset.card_biUnion hdisj]
  calc ∑ j ∈ Finset.range p, (Finset.powersetCard j (Finset.univ : Finset (Fin (7 * p)))).card
      = ∑ j ∈ Finset.range p, (7 * p).choose j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.card_powersetCard, Finset.card_fin]
    _ ≤ ∑ _j ∈ Finset.range p, (7 * p).choose p :=
        Finset.sum_le_sum fun j hj => hle_p j (by rw [Finset.mem_range] at hj; omega)
    _ = p * (7 * p).choose p := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

private lemma e704_ratio_step (p : ℕ) (hp : 1 ≤ p) :
    73 * ((7 * (p + 1)).choose (p + 1) * (7 * p).choose (2 * p)) ≤
      20 * ((7 * (p + 1)).choose (2 * (p + 1)) * (7 * p).choose p) := by
  have hpoly : 73 * 2 * (2 * p + 1) * (5 * p + 1) * (5 * p + 2) * (5 * p + 3) * (5 * p + 4) * (5 * p + 5) ≤
      20 * (6 * p + 1) * (6 * p + 2) * (6 * p + 3) * (6 * p + 4) * (6 * p + 5) * (6 * p + 6) := by
    obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hp
    have hid :
        20 * (6 * (q + 1) + 1) * (6 * (q + 1) + 2) * (6 * (q + 1) + 3) *
            (6 * (q + 1) + 4) * (6 * (q + 1) + 5) * (6 * (q + 1) + 6) =
          73 * 2 * (2 * (q + 1) + 1) * (5 * (q + 1) + 1) * (5 * (q + 1) + 2) *
            (5 * (q + 1) + 3) * (5 * (q + 1) + 4) * (5 * (q + 1) + 5) +
          (20620 * q ^ 6 + 195890 * q ^ 5 + 734900 * q ^ 4 + 1374550 * q ^ 3 +
            1311840 * q ^ 2 + 560520 * q + 60480) := by ring
    rw [hid]; exact Nat.le_add_right _ _
  have hc1 : (7 * p).choose (2 * p) * (2 * p).factorial * (5 * p).factorial = (7 * p).factorial := by
    simpa [show 7 * p - 2 * p = 5 * p by omega] using
      Nat.choose_mul_factorial_mul_factorial (show 2 * p ≤ 7 * p by omega)
  have hc2 : (7 * p).choose p * p.factorial * (6 * p).factorial = (7 * p).factorial := by
    simpa [show 7 * p - p = 6 * p by omega] using
      Nat.choose_mul_factorial_mul_factorial (show p ≤ 7 * p by omega)
  have hc3 : (7 * (p + 1)).choose (2 * (p + 1)) * (2 * (p + 1)).factorial * (5 * (p + 1)).factorial =
      (7 * (p + 1)).factorial := by
    simpa [show 7 * (p + 1) - 2 * (p + 1) = 5 * (p + 1) by omega] using
      Nat.choose_mul_factorial_mul_factorial (show 2 * (p + 1) ≤ 7 * (p + 1) by omega)
  have hc4 : (7 * (p + 1)).choose (p + 1) * (p + 1).factorial * (6 * (p + 1)).factorial =
      (7 * (p + 1)).factorial := by
    simpa [show 7 * (p + 1) - (p + 1) = 6 * (p + 1) by omega] using
      Nat.choose_mul_factorial_mul_factorial (show p + 1 ≤ 7 * (p + 1) by omega)
  have hf_p : (p + 1).factorial = (p + 1) * p.factorial := Nat.factorial_succ p
  have hf_2p : (2 * (p + 1)).factorial = (2 * p + 2) * (2 * p + 1) * (2 * p).factorial := by
    rw [show 2 * (p + 1) = (2 * p + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]; ring
  have hf_5p : (5 * (p + 1)).factorial =
      (5 * p + 5) * (5 * p + 4) * (5 * p + 3) * (5 * p + 2) * (5 * p + 1) * (5 * p).factorial := by
    rw [show 5 * (p + 1) = (5 * p + 4) + 1 by omega,
      Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ,
      Nat.factorial_succ, Nat.factorial_succ]; ring
  have hf_6p : (6 * (p + 1)).factorial =
      (6 * p + 6) * (6 * p + 5) * (6 * p + 4) * (6 * p + 3) * (6 * p + 2) * (6 * p + 1) * (6 * p).factorial := by
    rw [show 6 * (p + 1) = (6 * p + 5) + 1 by omega,
      Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ,
      Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]; ring
  let W := (p + 1).factorial * (6 * (p + 1)).factorial * (2 * (p + 1)).factorial * (5 * (p + 1)).factorial
  have hW_pos : 0 < W := by positivity
  refine Nat.le_of_mul_le_mul_right ?_ hW_pos
  have hLHS : 73 * ((7 * (p + 1)).choose (p + 1) * (7 * p).choose (2 * p)) * W =
      (7 * (p + 1)).factorial * (7 * p).factorial * (p + 1) *
        (73 * 2 * (2 * p + 1) * (5 * p + 1) * (5 * p + 2) * (5 * p + 3) * (5 * p + 4) * (5 * p + 5)) := by
    dsimp only [W]
    calc 73 * ((7 * (p + 1)).choose (p + 1) * (7 * p).choose (2 * p)) *
            ((p + 1).factorial * (6 * (p + 1)).factorial * (2 * (p + 1)).factorial * (5 * (p + 1)).factorial)
        = 73 * ((7 * (p + 1)).choose (p + 1) * (p + 1).factorial * (6 * (p + 1)).factorial) *
            ((7 * p).choose (2 * p) * (2 * (p + 1)).factorial * (5 * (p + 1)).factorial) := by ring
      _ = 73 * (7 * (p + 1)).factorial *
            (((7 * p).choose (2 * p) * (2 * p).factorial * (5 * p).factorial) *
              ((2 * p + 2) * (2 * p + 1) * ((5 * p + 5) * (5 * p + 4) * (5 * p + 3) * (5 * p + 2) * (5 * p + 1)))) := by
            rw [hc4, hf_2p, hf_5p]; ring
      _ = _ := by rw [hc1]; ring
  have hRHS : 20 * ((7 * (p + 1)).choose (2 * (p + 1)) * (7 * p).choose p) * W =
      (7 * (p + 1)).factorial * (7 * p).factorial * (p + 1) *
        (20 * (6 * p + 1) * (6 * p + 2) * (6 * p + 3) * (6 * p + 4) * (6 * p + 5) * (6 * p + 6)) := by
    dsimp only [W]
    calc 20 * ((7 * (p + 1)).choose (2 * (p + 1)) * (7 * p).choose p) *
            ((p + 1).factorial * (6 * (p + 1)).factorial * (2 * (p + 1)).factorial * (5 * (p + 1)).factorial)
        = 20 * ((7 * (p + 1)).choose (2 * (p + 1)) * (2 * (p + 1)).factorial * (5 * (p + 1)).factorial) *
            ((7 * p).choose p * (p + 1).factorial * (6 * (p + 1)).factorial) := by ring
      _ = 20 * (7 * (p + 1)).factorial *
            (((7 * p).choose p * p.factorial * (6 * p).factorial) *
              ((p + 1) * ((6 * p + 6) * (6 * p + 5) * (6 * p + 4) * (6 * p + 3) * (6 * p + 2) * (6 * p + 1)))) := by
            rw [hc3, hf_p, hf_6p]; ring
      _ = _ := by rw [hc2]; ring
  rw [hLHS, hRHS]
  exact Nat.mul_le_mul_left _ hpoly

private lemma e704_ratio_bound (p : ℕ) (hp : 1 ≤ p) :
    (60 / 73 : ℝ) * (73 / 20 : ℝ) ^ p * ((7 * p).choose p : ℝ) ≤
      ((7 * p).choose (2 * p) : ℝ) := by
  induction p with
  | zero => omega
  | succ p ih =>
    rcases eq_or_ne p 0 with rfl | hp0
    · norm_num [Nat.choose]
    · have hp1 : 1 ≤ p := Nat.pos_of_ne_zero hp0
      have hih := ih hp1
      have hstep : (73 : ℝ) * (((7 * (p + 1)).choose (p + 1) : ℝ) * ((7 * p).choose (2 * p) : ℝ)) ≤
          20 * (((7 * (p + 1)).choose (2 * (p + 1)) : ℝ) * ((7 * p).choose p : ℝ)) := by
        exact_mod_cast e704_ratio_step p hp1
      have hcp_pos : (0 : ℝ) < ((7 * p).choose p : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos (by omega))
      have hmul : (20 : ℝ) * ((60 / 73 : ℝ) * (73 / 20 : ℝ) ^ (p + 1) *
            ((7 * (p + 1)).choose (p + 1) : ℝ)) * ((7 * p).choose p : ℝ) ≤
          20 * ((7 * (p + 1)).choose (2 * (p + 1)) : ℝ) * ((7 * p).choose p : ℝ) := by
        have h1 : (73 : ℝ) * (((7 * (p + 1)).choose (p + 1) : ℝ) *
              ((60 / 73 : ℝ) * (73 / 20 : ℝ) ^ p * ((7 * p).choose p : ℝ))) ≤
            73 * (((7 * (p + 1)).choose (p + 1) : ℝ) * ((7 * p).choose (2 * p) : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact mul_le_mul_of_nonneg_left hih (Nat.cast_nonneg _)
        have heq : (20 : ℝ) * ((60 / 73 : ℝ) * (73 / 20 : ℝ) ^ (p + 1) *
              ((7 * (p + 1)).choose (p + 1) : ℝ)) * ((7 * p).choose p : ℝ) =
            73 * (((7 * (p + 1)).choose (p + 1) : ℝ) *
              ((60 / 73 : ℝ) * (73 / 20 : ℝ) ^ p * ((7 * p).choose p : ℝ))) := by
          rw [pow_succ]; ring
        linarith
      have h2 := le_of_mul_le_mul_right hmul hcp_pos
      linarith

theorem erdos_704.variants.frankl_wilson :
    ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      ∀ k : ℕ, (unitDistanceGraph n).Colorable k → (1 - ε) * 1.2 ^ n ≤ (k : ℝ) := by
  classical
  have hlog_gap : (1 / 100 : ℝ) ≤ (999 / 1000 : ℝ) * Real.log (73 / 20) - 7 * Real.log (6 / 5) := by
    have he1 : (55 / 56 : ℝ) ≤ Real.exp (-(1 / 56 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 56 : ℝ))]
    have he2 : Real.exp (1 / 56 : ℝ) ≤ 56 / 55 := by
      rw [Real.exp_neg] at he1
      have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 55 / 56) he1
      rw [inv_inv] at hinv; norm_num at hinv; exact hinv
    have hfrac : (56 / 55 : ℝ) < (73 / 20 : ℝ) / (6 / 5 : ℝ) ^ (7 : ℕ) := by norm_num
    have hldiff : (1 / 56 : ℝ) < Real.log (73 / 20) - 7 * Real.log (6 / 5) := by
      have hlt := Real.log_lt_log (Real.exp_pos _) (he2.trans_lt hfrac)
      rw [Real.log_exp, Real.log_div (by norm_num) (by positivity), Real.log_pow] at hlt
      push_cast at hlt; linarith
    have hl73 : Real.log (73 / 20 : ℝ) < 2 := by
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hlt : (73 / 20 : ℝ) < Real.exp 2 := by
        rw [show (2 : ℝ) = (2 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
        nlinarith
      have := Real.log_lt_log (by norm_num) hlt
      rwa [Real.log_exp] at this
    linarith
  obtain ⟨X, hX⟩ := eventually_atTop.mp
    (OpenProofs.Erdos44.exists_prime_in_ratio (δ := 1 / 1000) (by norm_num) (by norm_num))
  let N₀ : ℕ := max (7 * ⌈max X 2⌉₊) 10000000
  intro ε hε
  refine eventually_atTop.mpr ⟨N₀, fun n hn k ⟨col⟩ => ?_⟩
  have hn_geX : X ≤ (n : ℝ) / 7 := by
    have h1 : 7 * ⌈max X 2⌉₊ ≤ n := le_trans (le_max_left _ _) hn
    have h2 : (⌈max X 2⌉₊ : ℝ) ≤ (n : ℝ) / 7 := by
      have : 7 * (⌈max X 2⌉₊ : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1
      linarith
    exact (le_max_left X 2).trans ((Nat.le_ceil _).trans h2)
  obtain ⟨p, hp, hp_lo, hp_hi⟩ := hX ((n : ℝ) / 7) hn_geX
  have h7p_le : 7 * p ≤ n := by
    have : 7 * (p : ℝ) ≤ (n : ℝ) := by linarith
    exact_mod_cast this
  have hp1 : 1 ≤ p := hp.one_le
  let c_scale : ℝ := (Real.sqrt (2 * (p : ℝ)))⁻¹
  let emb : Finset (Fin (7 * p)) → EuclideanSpace ℝ (Fin n) := fun F =>
    WithLp.toLp 2 fun i : Fin n =>
      if h : i.val < 7 * p then if ⟨i.val, h⟩ ∈ F then c_scale else 0 else 0
  have hdist_one : ∀ F G : Finset (Fin (7 * p)),
      F.card = 2 * p - 1 → G.card = 2 * p - 1 → (F ∩ G).card = p - 1 →
      (unitDistanceGraph n).Adj (emb F) (emb G) := by
    intro F G hFc hGc hFG
    change dist (emb F) (emb G) = 1
    rw [EuclideanSpace.dist_eq, Real.sqrt_eq_one]
    have hsum_split : ∑ i : Fin n, dist (emb F i) (emb G i) ^ 2 =
        ∑ j : Fin (7 * p), if (j ∈ F) ≠ (j ∈ G) then c_scale ^ 2 else 0 := by
      let sub : Finset (Fin n) := Finset.univ.filter fun i => i.val < 7 * p
      have hout : ∑ i ∈ Finset.univ \ sub, dist (emb F i) (emb G i) ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hnot : ¬ i.val < 7 * p := by
          have := (Finset.mem_sdiff.mp hi).2
          simpa [sub] using this
        change dist (if h : i.val < 7 * p then _ else 0) (if h : i.val < 7 * p then _ else 0) ^ 2 = 0
        rw [dif_neg hnot, dif_neg hnot, dist_self]; ring
      rw [← Finset.sum_sdiff (Finset.subset_univ sub), hout, zero_add]
      refine Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun i₁ _ i₂ _ h => Fin.ext (congrArg (fun x : Fin (7 * p) => x.val) h))
        (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
        (fun i hi => ?_)
      have hilt : i.val < 7 * p := (Finset.mem_filter.mp hi).2
      change dist (if h : i.val < 7 * p then if ⟨i.val, h⟩ ∈ F then c_scale else 0 else 0)
        (if h : i.val < 7 * p then if ⟨i.val, h⟩ ∈ G then c_scale else 0 else 0) ^ 2 = _
      rw [dif_pos hilt, dif_pos hilt]
      by_cases h1 : (⟨i.val, hilt⟩ : Fin (7 * p)) ∈ F <;>
        by_cases h2 : (⟨i.val, hilt⟩ : Fin (7 * p)) ∈ G <;>
        simp [h1, h2, Real.dist_eq]
    rw [hsum_split, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hsd_eq : (Finset.univ.filter fun j : Fin (7 * p) => (j ∈ F) ≠ (j ∈ G)) =
        (F \ G) ∪ (G \ F) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_sdiff]
      by_cases h1 : j ∈ F <;> by_cases h2 : j ∈ G <;> simp [h1, h2]
    have hsd_card : (Finset.univ.filter fun j : Fin (7 * p) => (j ∈ F) ≠ (j ∈ G)).card = 2 * p := by
      have hdisj_sd : Disjoint (F \ G) (G \ F) :=
        Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
      rw [hsd_eq, Finset.card_union_of_disjoint hdisj_sd,
        show F \ G = F \ (F ∩ G) by ext x; simp,
        show G \ F = G \ (F ∩ G) by ext x; simp]
      have h1 : (F \ (F ∩ G)).card = F.card - (F ∩ G).card :=
        Finset.card_sdiff_of_subset Finset.inter_subset_left
      have h2 : (G \ (F ∩ G)).card = G.card - (F ∩ G).card :=
        Finset.card_sdiff_of_subset Finset.inter_subset_right
      omega
    rw [hsd_card]
    have h2p_pos : (0 : ℝ) < 2 * (p : ℝ) := by positivity
    dsimp only [c_scale]
    rw [inv_pow, Real.sq_sqrt h2p_pos.le, Nat.cast_mul, Nat.cast_ofNat]
    exact mul_inv_cancel₀ h2p_pos.ne'
  let U : Finset (Finset (Fin (7 * p))) := Finset.powersetCard (2 * p - 1) Finset.univ
  let cls : Fin k → Finset (Finset (Fin (7 * p))) := fun c => U.filter fun F => col (emb F) = c
  have hU_card : U.card = (7 * p).choose (2 * p - 1) := by
    rw [Finset.card_powersetCard, Finset.card_fin]
  have hU_le : U.card ≤ k * (p * (7 * p).choose p) := by
    have hpart : U.card = ∑ c : Fin k, (cls c).card := by
      have hbi : U = Finset.univ.biUnion cls := by
        ext F; simp [cls]
      have hd : ((Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint cls := by
        intro c₁ _ c₂ _ hne
        change Disjoint _ _; rw [Finset.disjoint_left]
        intro F h1 h2
        rw [Finset.mem_filter] at h1 h2
        exact hne (h1.2.symm.trans h2.2)
      rw [hbi, Finset.card_biUnion hd]
    rw [hpart]
    calc ∑ c : Fin k, (cls c).card
        ≤ ∑ _c : Fin k, p * (7 * p).choose p := by
          refine Finset.sum_le_sum fun c _ => ?_
          refine (e704_fw_indep_bound hp (cls c) ?_ ?_).trans (e704_choose_sum_le p hp1)
          · intro F hF; exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hF).1).2
          · intro F hF G hG _ hinter
            have hFc := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hF).1).2
            have hGc := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hG).1).2
            have heq_c : col (emb F) = col (emb G) :=
              (Finset.mem_filter.mp hF).2.trans (Finset.mem_filter.mp hG).2.symm
            exact col.valid (hdist_one F G hFc hGc hinter) heq_c
      _ = k * (p * (7 * p).choose p) := by
          rw [Finset.sum_const, Finset.card_fin, smul_eq_mul]
  have hc_step : (7 * p).choose (2 * p) ≤ 3 * (7 * p).choose (2 * p - 1) := by
    have h1 := Nat.choose_succ_right_eq (7 * p) (2 * p - 1)
    rw [show 2 * p - 1 + 1 = 2 * p by omega, show 7 * p - (2 * p - 1) = 5 * p + 1 by omega] at h1
    have h2 : (7 * p).choose (2 * p) * (2 * p) ≤ 3 * (7 * p).choose (2 * p - 1) * (2 * p) := by
      have : (7 * p).choose (2 * p - 1) * (5 * p + 1) ≤ (7 * p).choose (2 * p - 1) * (6 * p) :=
        Nat.mul_le_mul_left _ (by omega)
      linarith
    exact Nat.le_of_mul_le_mul_right h2 (by omega)
  have hk_ge_pow : (20 / 73 : ℝ) * (73 / 20 : ℝ) ^ p ≤ (k : ℝ) * (p : ℝ) := by
    have h1 : ((7 * p).choose (2 * p) : ℝ) ≤ 3 * ((k : ℝ) * ((p : ℝ) * ((7 * p).choose p : ℝ))) := by
      have hN' : (7 * p).choose (2 * p) ≤ 3 * (k * (p * (7 * p).choose p)) :=
        hc_step.trans (Nat.mul_le_mul_left 3 (hU_card ▸ hU_le))
      exact_mod_cast hN'
    have h2 := (e704_ratio_bound p hp1).trans h1
    have hcp_pos : (0 : ℝ) < ((7 * p).choose p : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have h3 : (60 / 73 : ℝ) * (73 / 20 : ℝ) ^ p ≤ 3 * ((k : ℝ) * (p : ℝ)) :=
      le_of_mul_le_mul_right (by linarith) hcp_pos
    linarith
  have h12_le_k : (1.2 : ℝ) ^ n ≤ (k : ℝ) := by
    have hn_big : (10000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_trans (le_max_right _ _) hn)
    have hp_le_n : (p : ℝ) ≤ (n : ℝ) := by linarith
    have hexp_diff : (n : ℝ) / 700 ≤
        (p : ℝ) * Real.log (73 / 20) - (n : ℝ) * Real.log (6 / 5) := by
      have hl73_pos : 0 < Real.log (73 / 20 : ℝ) := Real.log_pos (by norm_num)
      have h1 : (999 / 1000 : ℝ) * ((n : ℝ) / 7) * Real.log (73 / 20) ≤
          (p : ℝ) * Real.log (73 / 20) :=
        mul_le_mul_of_nonneg_right (by linarith) hl73_pos.le
      have h2 : (n : ℝ) / 7 * (1 / 100 : ℝ) ≤
          (n : ℝ) / 7 * ((999 / 1000 : ℝ) * Real.log (73 / 20) - 7 * Real.log (6 / 5)) :=
        mul_le_mul_of_nonneg_left hlog_gap (by linarith)
      linarith
    have h4n_le : 4 * (n : ℝ) ≤ Real.exp ((n : ℝ) / 700) := by
      let w : ℝ := (n : ℝ) / 1400
      have hw : 7000 ≤ w := by dsimp only [w]; linarith
      have h1 : w + 1 ≤ Real.exp w := Real.add_one_le_exp w
      have h2 : Real.exp ((n : ℝ) / 700) = Real.exp w ^ 2 := by
        rw [sq, ← Real.exp_add]; congr 1; dsimp only [w]; ring
      rw [h2]; nlinarith only [hw, h1, show (n : ℝ) = 1400 * w by dsimp only [w]; ring]
    have h73n_le : 73 * (n : ℝ) * (6 / 5 : ℝ) ^ n ≤ 20 * (73 / 20 : ℝ) ^ p := by
      have hpow1 : (6 / 5 : ℝ) ^ n = Real.exp ((n : ℝ) * Real.log (6 / 5)) := by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
      have hpow2 : (73 / 20 : ℝ) ^ p = Real.exp ((p : ℝ) * Real.log (73 / 20)) := by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
      rw [hpow1, hpow2]
      calc 73 * (n : ℝ) * Real.exp ((n : ℝ) * Real.log (6 / 5))
          ≤ 20 * (4 * (n : ℝ)) * Real.exp ((n : ℝ) * Real.log (6 / 5)) := by
            have := Real.exp_pos ((n : ℝ) * Real.log (6 / 5))
            nlinarith
        _ ≤ 20 * Real.exp ((n : ℝ) / 700) * Real.exp ((n : ℝ) * Real.log (6 / 5)) := by
            have := Real.exp_pos ((n : ℝ) * Real.log (6 / 5))
            nlinarith
        _ = 20 * Real.exp ((n : ℝ) / 700 + (n : ℝ) * Real.log (6 / 5)) := by
            rw [mul_assoc, ← Real.exp_add]
        _ ≤ 20 * Real.exp ((p : ℝ) * Real.log (73 / 20)) := by
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
    have h12 : (1.2 : ℝ) = 6 / 5 := by norm_num
    rw [h12]
    have hkn : (n : ℝ) * (6 / 5 : ℝ) ^ n ≤ (k : ℝ) * (n : ℝ) := by
      have hkp : (k : ℝ) * (p : ℝ) ≤ (k : ℝ) * (n : ℝ) :=
        mul_le_mul_of_nonneg_left hp_le_n (Nat.cast_nonneg k)
      linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    nlinarith only [hkn, hn_pos]
  have h12_pos : (0 : ℝ) < (1.2 : ℝ) ^ n := by positivity
  nlinarith only [h12_le_k, hε, h12_pos]

end OpenProofs.Erdos704
