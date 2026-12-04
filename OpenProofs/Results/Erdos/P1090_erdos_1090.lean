import FormalConjectures.ErdosProblems.«1090»
import Mathlib.Combinatorics.HalesJewett
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# `Erdos1090.erdos_1090`

Upstream: `Erdos1090.erdos_1090` (category research solved), `FormalConjectures/ErdosProblems/1090.lean` line 38.
Proof idea: Given `k ≥ 3`, apply the Hales-Jewett theorem (`Combinatorics.Line.exists_mono_in_high_dimension`)
to find a dimension `N` such that every 2-coloring of `(Fin N → Fin k)` contains a monochromatic
combinatorial line. Embed `(Fin N → Fin k)` into `ℝ^N` coordinatewise and project to `ℝ^2` via the
1-parameter linear family `π t v = (∑ i, v i * t ^ i, ∑ i, v i * t ^ (N * (i + 1)))`. Because the
exponents `i + N * (j + 1)` uniquely determine `(i, j)`, the coordinate-0 polynomial is nonzero on
every nonzero vector and the 2x2 determinant polynomial is nonzero on every non-parallel pair. Choosing
`t : ℝ` outside the finite set of roots of these polynomials for all relevant point pairs and triples
yields a projection `π t` that is injective on `[k]^N` and reflects collinearity. Pulling back any
2-coloring of the projected set `A` to `[k]^N` produces a monochromatic combinatorial line whose image
`S ⊆ A` is collinear, has cardinality `k`, is monochromatic, and contains every point of `A` lying in
`affineSpan ℝ S`.
-/

open Erdos1090

namespace OpenProofs.Erdos1090

private lemma erdos1090_hj_fin (k : ℕ) :
    ∃ N : ℕ, ∀ C : (Fin N → Fin k) → Fin 2,
      ∃ l : Combinatorics.Line (Fin k) (Fin N), l.IsMono C := by
  obtain ⟨ι, _hfin, hHJ⟩ := Combinatorics.Line.exists_mono_in_high_dimension (Fin k) (Fin 2)
  refine ⟨Fintype.card ι, fun C => ?_⟩
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  obtain ⟨l, c, hl⟩ := hHJ (fun v => C (v ∘ e.symm))
  let l' : Combinatorics.Line (Fin k) (Fin (Fintype.card ι)) :=
    ⟨fun i => l.idxFun (e.symm i), by
      obtain ⟨i, hi⟩ := l.proper
      exact ⟨e i, by simpa using hi⟩⟩
  refine ⟨l', c, fun x => ?_⟩
  have hx : l' x = l x ∘ e.symm := funext fun _ => rfl
  rw [hx]
  exact hl x

private def erdos1090_emb {N k : ℕ} (p : Fin N → Fin k) : Fin N → ℝ :=
  fun i => ((p i).val : ℝ)

private lemma erdos1090_emb_injective {N k : ℕ} :
    Function.Injective (@erdos1090_emb N k) := by
  intro p q h
  funext i
  have hi : ((p i).val : ℝ) = ((q i).val : ℝ) := congr_fun h i
  exact Fin.ext (Nat.cast_injective hi)

private def erdos1090_pi0 {N : ℕ} (t : ℝ) (v : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, v i * t ^ i.val

private def erdos1090_pi1 {N : ℕ} (t : ℝ) (v : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, v i * t ^ (N * (i.val + 1))

private def erdos1090_pi {N : ℕ} (t : ℝ) : (Fin N → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) where
  toFun v j := if j = 0 then erdos1090_pi0 t v else erdos1090_pi1 t v
  map_add' v w := by
    funext j
    dsimp
    split_ifs <;> simp [erdos1090_pi0, erdos1090_pi1, add_mul, Finset.sum_add_distrib]
  map_smul' r v := by
    funext j
    dsimp
    split_ifs <;> simp [erdos1090_pi0, erdos1090_pi1, Finset.mul_sum, mul_assoc]

private lemma erdos1090_pi_apply_zero {N : ℕ} (t : ℝ) (v : Fin N → ℝ) :
    erdos1090_pi t v 0 = erdos1090_pi0 t v := by
  simp [erdos1090_pi]

private lemma erdos1090_pi_apply_one {N : ℕ} (t : ℝ) (v : Fin N → ℝ) :
    erdos1090_pi t v 1 = erdos1090_pi1 t v := by
  simp [erdos1090_pi]

private noncomputable def erdos1090_poly0 {N : ℕ} (v : Fin N → ℝ) : Polynomial ℝ :=
  ∑ i : Fin N, Polynomial.C (v i) * Polynomial.X ^ i.val

private noncomputable def erdos1090_poly1 {N : ℕ} (v : Fin N → ℝ) : Polynomial ℝ :=
  ∑ i : Fin N, Polynomial.C (v i) * Polynomial.X ^ (N * (i.val + 1))

private noncomputable def erdos1090_detPoly {N : ℕ} (v w : Fin N → ℝ) : Polynomial ℝ :=
  erdos1090_poly0 v * erdos1090_poly1 w - erdos1090_poly0 w * erdos1090_poly1 v

private lemma erdos1090_eval_poly0 {N : ℕ} (v : Fin N → ℝ) (t : ℝ) :
    (erdos1090_poly0 v).eval t = erdos1090_pi0 t v := by
  simp [erdos1090_poly0, erdos1090_pi0, Polynomial.eval_finsetSum]

private lemma erdos1090_eval_poly1 {N : ℕ} (v : Fin N → ℝ) (t : ℝ) :
    (erdos1090_poly1 v).eval t = erdos1090_pi1 t v := by
  simp [erdos1090_poly1, erdos1090_pi1, Polynomial.eval_finsetSum]

private lemma erdos1090_eval_detPoly {N : ℕ} (v w : Fin N → ℝ) (t : ℝ) :
    (erdos1090_detPoly v w).eval t =
      erdos1090_pi0 t v * erdos1090_pi1 t w - erdos1090_pi0 t w * erdos1090_pi1 t v := by
  simp [erdos1090_detPoly, erdos1090_eval_poly0, erdos1090_eval_poly1]

private lemma erdos1090_exp_inj {N : ℕ} {i₁ i₂ j₁ j₂ : Fin N}
    (h : i₁.val + N * (j₁.val + 1) = i₂.val + N * (j₂.val + 1)) :
    i₁ = i₂ ∧ j₁ = j₂ := by
  have hN : 0 < N := lt_of_le_of_lt (Nat.zero_le _) i₁.isLt
  have hi_val : i₁.val = i₂.val := by
    have hmod := congr_arg (fun m => m % N) h
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i₁.isLt,
      Nat.mod_eq_of_lt i₂.isLt] at hmod
    exact hmod
  have hi : i₁ = i₂ := Fin.ext hi_val
  have hj_mul : N * (j₁.val + 1) = N * (j₂.val + 1) := by
    rw [hi_val] at h
    exact Nat.add_left_cancel h
  have hj_succ : j₁.val + 1 = j₂.val + 1 := Nat.eq_of_mul_eq_mul_left hN hj_mul
  have hj : j₁ = j₂ := Fin.ext (Nat.succ.inj hj_succ)
  exact ⟨hi, hj⟩

private lemma erdos1090_coeff_poly0 {N : ℕ} (v : Fin N → ℝ) (i₀ : Fin N) :
    (erdos1090_poly0 v).coeff i₀.val = v i₀ := by
  rw [erdos1090_poly0, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single i₀]
  · simp
  · intro i _ hi
    have hne : i₀.val ≠ i.val := fun h => hi (Fin.ext h.symm)
    simp [hne]
  · intro h
    exact absurd (Finset.mem_univ i₀) h

private lemma erdos1090_coeff_poly0_mul_poly1 {N : ℕ} (v w : Fin N → ℝ) (i₀ j₀ : Fin N) :
    (erdos1090_poly0 v * erdos1090_poly1 w).coeff (i₀.val + N * (j₀.val + 1)) = v i₀ * w j₀ := by
  have hprod :
      erdos1090_poly0 v * erdos1090_poly1 w =
        ∑ i : Fin N, ∑ j : Fin N,
          Polynomial.C (v i * w j) * Polynomial.X ^ (i.val + N * (j.val + 1)) := by
    rw [erdos1090_poly0, erdos1090_poly1, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, pow_add]
    ring
  rw [hprod, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single i₀]
  · rw [Finset.sum_eq_single j₀]
    · simp
    · intro j _ hj
      have hne : i₀.val + N * (j₀.val + 1) ≠ i₀.val + N * (j.val + 1) := by
        intro heq
        exact hj (erdos1090_exp_inj heq).2.symm
      exact if_neg hne
    · intro h
      exact absurd (Finset.mem_univ j₀) h
  · intro i _ hi
    refine Finset.sum_eq_zero fun j _ => ?_
    have hne : i₀.val + N * (j₀.val + 1) ≠ i.val + N * (j.val + 1) := by
      intro heq
      exact hi (erdos1090_exp_inj heq).1.symm
    exact if_neg hne
  · intro h
    exact absurd (Finset.mem_univ i₀) h

private lemma erdos1090_coeff_detPoly {N : ℕ} (v w : Fin N → ℝ) (i₀ j₀ : Fin N) :
    (erdos1090_detPoly v w).coeff (i₀.val + N * (j₀.val + 1)) =
      v i₀ * w j₀ - w i₀ * v j₀ := by
  rw [erdos1090_detPoly, Polynomial.coeff_sub,
    erdos1090_coeff_poly0_mul_poly1, erdos1090_coeff_poly0_mul_poly1]

private lemma erdos1090_poly0_ne_zero {N : ℕ} {v : Fin N → ℝ} (hv : v ≠ 0) :
    erdos1090_poly0 v ≠ 0 := by
  have hex : ∃ i : Fin N, v i ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext h)
  obtain ⟨i₀, hi₀⟩ := hex
  intro hzero
  have hc := congr_arg (fun f : Polynomial ℝ => f.coeff i₀.val) hzero
  rw [erdos1090_coeff_poly0, Polynomial.coeff_zero] at hc
  exact hi₀ hc

private lemma erdos1090_detPoly_ne_zero {N : ℕ} {v w : Fin N → ℝ}
    (hv : v ≠ 0) (hnp : ¬ ∃ s : ℝ, w = s • v) :
    erdos1090_detPoly v w ≠ 0 := by
  have hex_v : ∃ i : Fin N, v i ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext h)
  obtain ⟨i₀, hvi⟩ := hex_v
  set s : ℝ := w i₀ / v i₀
  have hws : w ≠ s • v := fun h => hnp ⟨s, h⟩
  have hex_w : ∃ j : Fin N, w j ≠ s * v j := by
    by_contra h
    push Not at h
    exact hws (funext fun j => by simpa [Pi.smul_apply, smul_eq_mul] using h j)
  obtain ⟨j₀, hwj⟩ := hex_w
  have hdet_ne : v i₀ * w j₀ - w i₀ * v j₀ ≠ 0 := by
    intro hzero
    have hmul : v i₀ * (w j₀ - s * v j₀) = 0 := by
      have hcalc : v i₀ * (w j₀ - s * v j₀) = v i₀ * w j₀ - w i₀ * v j₀ := by
        dsimp [s]
        field_simp [hvi]
      rw [hcalc, hzero]
    rcases mul_eq_zero.mp hmul with h1 | h2
    · exact hvi h1
    · exact hwj (sub_eq_zero.mp h2)
  intro hzero
  have hc := congr_arg (fun f : Polynomial ℝ => f.coeff (i₀.val + N * (j₀.val + 1))) hzero
  rw [erdos1090_coeff_detPoly, Polynomial.coeff_zero] at hc
  exact hdet_ne hc

private lemma erdos1090_exists_eval_ne_zero (P : Finset (Polynomial ℝ))
    (hP : ∀ f ∈ P, f ≠ 0) : ∃ t : ℝ, ∀ f ∈ P, f.eval t ≠ 0 := by
  classical
  let bad : Finset ℝ := P.biUnion (fun f => f.roots.toFinset)
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
  refine ⟨t, fun f hf hft => ht ?_⟩
  rw [Finset.mem_biUnion]
  refine ⟨f, hf, Multiset.mem_toFinset.mpr ?_⟩
  exact (Polynomial.mem_roots (hP f hf)).mpr hft

private lemma erdos1090_exists_generic_proj (N k : ℕ) :
    ∃ t : ℝ,
      Function.Injective (fun p : Fin N → Fin k => erdos1090_pi t (erdos1090_emb p)) ∧
      ∀ p q r : Fin N → Fin k, p ≠ q →
        erdos1090_pi t (erdos1090_emb r) ∈
          affineSpan ℝ ({erdos1090_pi t (erdos1090_emb p), erdos1090_pi t (erdos1090_emb q)} :
            Set (Fin 2 → ℝ)) →
        ∃ s : ℝ, erdos1090_emb r - erdos1090_emb p =
          s • (erdos1090_emb q - erdos1090_emb p) := by
  classical
  let X := Fin N → Fin k
  let P₁ : Finset (Polynomial ℝ) :=
    ((Finset.univ : Finset (X × X)).filter (fun pq => pq.1 ≠ pq.2)).image
      (fun pq => erdos1090_poly0 (erdos1090_emb pq.1 - erdos1090_emb pq.2))
  let P₂ : Finset (Polynomial ℝ) :=
    ((Finset.univ : Finset (X × X × X)).filter
      (fun pqr => pqr.1 ≠ pqr.2.1 ∧
        ¬ ∃ s : ℝ, erdos1090_emb pqr.2.2 - erdos1090_emb pqr.1 =
          s • (erdos1090_emb pqr.2.1 - erdos1090_emb pqr.1))).image
      (fun pqr => erdos1090_detPoly
        (erdos1090_emb pqr.2.1 - erdos1090_emb pqr.1)
        (erdos1090_emb pqr.2.2 - erdos1090_emb pqr.1))
  have hP : ∀ f ∈ P₁ ∪ P₂, f ≠ 0 := by
    intro f hf
    rcases Finset.mem_union.mp hf with hf1 | hf2
    · rcases Finset.mem_image.mp hf1 with ⟨⟨p, q⟩, hpq, rfl⟩
      have hne : p ≠ q := (Finset.mem_filter.mp hpq).2
      refine erdos1090_poly0_ne_zero (sub_ne_zero.mpr ?_)
      exact fun heq => hne (erdos1090_emb_injective heq)
    · rcases Finset.mem_image.mp hf2 with ⟨⟨p, q, r⟩, hpqr, rfl⟩
      rcases (Finset.mem_filter.mp hpqr).2 with ⟨hne, hnp⟩
      refine erdos1090_detPoly_ne_zero (sub_ne_zero.mpr ?_) hnp
      exact fun heq => hne (erdos1090_emb_injective heq.symm)
  obtain ⟨t, ht⟩ := erdos1090_exists_eval_ne_zero (P₁ ∪ P₂) hP
  refine ⟨t, ?_, ?_⟩
  · intro p q heq
    dsimp only at heq
    by_contra hne
    have hmem : erdos1090_poly0 (erdos1090_emb p - erdos1090_emb q) ∈ P₁ ∪ P₂ := by
      refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(p, q), ?_, rfl⟩)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
    have hnz := ht _ hmem
    rw [erdos1090_eval_poly0] at hnz
    have hz : erdos1090_pi0 t (erdos1090_emb p - erdos1090_emb q) = 0 := by
      rw [← erdos1090_pi_apply_zero, map_sub, heq, sub_self, Pi.zero_apply]
    exact hnz hz
  · intro p q r hne hr
    by_contra hnp
    have hmem : erdos1090_detPoly (erdos1090_emb q - erdos1090_emb p)
        (erdos1090_emb r - erdos1090_emb p) ∈ P₁ ∪ P₂ := by
      refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(p, q, r), ?_, rfl⟩)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, hnp⟩
    have hnz := ht _ hmem
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hr
    obtain ⟨s, hs⟩ := hr
    have hlin : erdos1090_pi t (erdos1090_emb r - erdos1090_emb p) =
        s • erdos1090_pi t (erdos1090_emb q - erdos1090_emb p) := by
      rw [map_sub, map_sub]
      rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add] at hs
      rw [← hs]
      abel
    have h0 : erdos1090_pi0 t (erdos1090_emb r - erdos1090_emb p) =
        s * erdos1090_pi0 t (erdos1090_emb q - erdos1090_emb p) := by
      have hc := congr_fun hlin 0
      rw [erdos1090_pi_apply_zero, Pi.smul_apply, smul_eq_mul, erdos1090_pi_apply_zero] at hc
      exact hc
    have h1 : erdos1090_pi1 t (erdos1090_emb r - erdos1090_emb p) =
        s * erdos1090_pi1 t (erdos1090_emb q - erdos1090_emb p) := by
      have hc := congr_fun hlin 1
      rw [erdos1090_pi_apply_one, Pi.smul_apply, smul_eq_mul, erdos1090_pi_apply_one] at hc
      exact hc
    rw [erdos1090_eval_detPoly, h0, h1] at hnz
    exact hnz (by ring)

theorem erdos_1090 : ∀ (k : ℕ), ∀ (hk : 3 ≤ k),
    ∃ (A : Finset (Fin 2 → ℝ)), ∀ (C : A → Fin 2),
      ∃ (S : Finset (Fin 2 → ℝ)), ∃ (hSA : S ⊆ A),
        Collinear ℝ (S : Set (Fin 2 → ℝ)) ∧ S.card ≥ k ∧
          (∀ y ∈ A, y ∈ affineSpan ℝ (S : Set (Fin 2 → ℝ)) → y ∈ S) ∧
          ∃ c, ∀ x (hx : x ∈ S), C ⟨x, hSA hx⟩ = c := by
  intro k hk
  classical
  obtain ⟨N, hHJ⟩ := erdos1090_hj_fin k
  obtain ⟨t, hpi_inj, hpi_refl⟩ := erdos1090_exists_generic_proj N k
  let φ : (Fin N → Fin k) → (Fin 2 → ℝ) := fun p => erdos1090_pi t (erdos1090_emb p)
  let A : Finset (Fin 2 → ℝ) := Finset.univ.image φ
  refine ⟨A, fun C => ?_⟩
  let C' : (Fin N → Fin k) → Fin 2 := fun p =>
    C ⟨φ p, Finset.mem_image_of_mem φ (Finset.mem_univ p)⟩
  obtain ⟨l, c, hl⟩ := hHJ C'
  let S : Finset (Fin 2 → ℝ) := Finset.univ.image (fun a : Fin k => φ (l a))
  have hSA : S ⊆ A := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨a, -, rfl⟩
    exact Finset.mem_image_of_mem φ (Finset.mem_univ (l a))
  obtain ⟨i₀, hi₀⟩ := l.proper
  have hl_inj : Function.Injective (fun a : Fin k => l a) := by
    intro a b hab
    have h := congr_fun hab i₀
    simpa [Combinatorics.Line.coe_apply, hi₀] using h
  let a₀ : Fin k := ⟨0, by omega⟩
  let a₁ : Fin k := ⟨1, by omega⟩
  let p₀ : Fin N → Fin k := l a₀
  let p₁ : Fin N → Fin k := l a₁
  have hp₀₁ : p₀ ≠ p₁ := by
    intro h
    have ha : a₀ = a₁ := hl_inj h
    have hval := congr_arg Fin.val ha
    dsimp [a₀, a₁] at hval
    omega
  let dir : Fin N → ℝ := fun i => if l.idxFun i = none then 1 else 0
  have hemb_line : ∀ a : Fin k,
      erdos1090_emb (l a) = (a.val : ℝ) • dir + erdos1090_emb p₀ := by
    intro a
    funext i
    simp only [erdos1090_emb, p₀, a₀, dir, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Combinatorics.Line.coe_apply]
    cases h : l.idxFun i with
    | none => simp
    | some b => simp
  have hdir_eq : erdos1090_emb p₁ - erdos1090_emb p₀ = dir := by
    have h1 := hemb_line a₁
    dsimp [p₁, a₁] at h1 ⊢
    rw [h1]
    simp
  have hphi_line : ∀ a : Fin k,
      φ (l a) = (a.val : ℝ) • (φ p₁ - φ p₀) + φ p₀ := by
    intro a
    dsimp [φ]
    rw [hemb_line a, map_add, map_smul, ← hdir_eq, map_sub]
  refine ⟨S, hSA, ?_, ?_, ?_, ?_⟩
  · rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨φ p₀, φ p₁ - φ p₀, fun x hx => ?_⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨a, -, rfl⟩
    refine ⟨(a.val : ℝ), ?_⟩
    rw [vadd_eq_add]
    exact hphi_line a
  · have hcard : S.card = k := by
      dsimp only [S]
      rw [Finset.card_image_of_injective _ (fun a b hab => hl_inj (hpi_inj hab)), Finset.card_fin]
    omega
  · have hspan_le : affineSpan ℝ (S : Set (Fin 2 → ℝ)) ≤
        affineSpan ℝ ({φ p₀, φ p₁} : Set (Fin 2 → ℝ)) := by
      rw [affineSpan_le]
      intro x hx
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨a, -, rfl⟩
      rw [hphi_line a]
      simpa [vsub_eq_sub, vadd_eq_add] using
        smul_vsub_vadd_mem_affineSpan_pair (k := ℝ) (a.val : ℝ) (φ p₀) (φ p₁)
    intro y hyA hyS
    rcases Finset.mem_image.mp hyA with ⟨r, -, rfl⟩
    have hy_pair : φ r ∈ affineSpan ℝ ({φ p₀, φ p₁} : Set (Fin 2 → ℝ)) := hspan_le hyS
    obtain ⟨s, hs⟩ := hpi_refl p₀ p₁ r hp₀₁ hy_pair
    rw [hdir_eq] at hs
    let a : Fin k := r i₀
    have hs_eq : s = (a.val : ℝ) := by
      have hi := congr_fun hs i₀
      simp only [erdos1090_emb, p₀, a₀, dir, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Combinatorics.Line.coe_apply, hi₀, Option.getD_none, ite_true, mul_one,
        Nat.cast_zero, sub_zero] at hi
      exact hi.symm
    have hr_eq : r = l a := by
      funext i
      have hi := congr_fun hs i
      rw [hs_eq] at hi
      simp only [erdos1090_emb, p₀, a₀, dir, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Combinatorics.Line.coe_apply] at hi ⊢
      cases h : l.idxFun i with
      | none =>
        simp only [h, Option.getD_none, ite_true, mul_one, Nat.cast_zero, sub_zero] at hi ⊢
        exact Fin.ext (Nat.cast_injective hi)
      | some b =>
        simp only [h, Option.getD_some, reduceCtorEq, ite_false, mul_zero, sub_eq_zero] at hi ⊢
        exact Fin.ext (Nat.cast_injective hi)
    rw [hr_eq]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ a)
  · refine ⟨c, fun x hx => ?_⟩
    rcases Finset.mem_image.mp hx with ⟨a, -, rfl⟩
    exact hl a

end OpenProofs.Erdos1090
