import FormalConjectures.ErdosProblems.«199»

/-!
# `Erdos199.erdos_199`

Upstream: `Erdos199.erdos_199` (category research solved), `FormalConjectures/ErdosProblems/199.lean` line 40.
Proof idea: Baumgartner's (1975) Hamel-basis construction in `ℝ` as a `ℚ`-vector space, done
purely with `ℚ`-coordinates and `Finset`s. Fix a `ℚ`-basis of `ℝ` with index set `ι ⊆ ℝ`
(linearly ordered by the restriction of the usual order on `ℝ`),
let `φ : ℝ ≃ₗ[ℚ] (ι →₀ ℚ)` be the coordinate map, and compress each `x : ℝ` to the finite tuple
`compress (φ x) : Σ m, Fin m → ℚ` of its nonzero coordinates in increasing index order. Enumerate
all non-degenerate finite arithmetic-progression templates `(m, a, d)` (with `d ≠ 0` and every
coordinate having `a r ≠ 0 ∨ d r ≠ 0`), and recursively pick a sufficiently large step `n_k : ℕ`
so that `v k = ⟨m, a + n_k • d⟩` has all nonzero entries, squared `ℓ₂`-norm at least `100` times
a running bound `M k` dominating all earlier vectors, and every moving coordinate (`d r ≠ 0`)
much larger than `(∑ |a r|) + M k`. Set `A = {x | ∃ k, compress (φ x) = v k}`. Every infinite
arithmetic progression in `ℝ` has nonzero common difference, matches some template `k`, and thus
hits `A` at step `n_k`, so `Aᶜ` contains no infinite arithmetic progression. Meanwhile, `A` is
3-AP-free: for `x + z = y + y` in `A` with indices `kx, ky, kz` and `K = max kx (max ky kz)`,
the `ℓ₂` parallelogram identity rules out every case except `kx = kz = K > ky`; in that final
case the large coordinates (`|·| > ∑ |a r|`) of `φ x` and `φ z` coincide as subsets of `ι`, so
their least elements agree, forcing the corresponding coordinate of `φ x + φ z` to equal
`2 * (v K).2 r₀` and contradict `|φ x i + φ z i| = 2 * |φ y i| ≤ 2 * M K`.
-/

open Erdos199

namespace OpenProofs.Erdos199

private def p199_qNorm {m : ℕ} (w : Fin m → ℚ) : ℚ :=
  ∑ r : Fin m, (w r) ^ 2

private lemma p199_qNorm_nonneg {m : ℕ} (w : Fin m → ℚ) : 0 ≤ p199_qNorm w :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private noncomputable def p199_Q {ι : Type*} (u : ι →₀ ℚ) : ℚ :=
  ∑ i ∈ u.support, (u i) ^ 2

private lemma p199_Q_eq_sum_of_subset {ι : Type*} {u : ι →₀ ℚ} {s : Finset ι}
    (hs : u.support ⊆ s) : p199_Q u = ∑ i ∈ s, (u i) ^ 2 := by
  unfold p199_Q
  refine Finset.sum_subset hs ?_
  intro i _ hi
  have h0 : u i = 0 := by simpa [Finsupp.mem_support_iff] using hi
  simp [h0]

private lemma p199_Q_nonneg {ι : Type*} (u : ι →₀ ℚ) : 0 ≤ p199_Q u :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma p199_Q_zero {ι : Type*} : p199_Q (0 : ι →₀ ℚ) = 0 := by
  simp [p199_Q]

private lemma p199_eq_zero_of_Q_eq_zero {ι : Type*} {u : ι →₀ ℚ} (hu : p199_Q u = 0) :
    u = 0 := by
  ext i
  by_cases hi : i ∈ u.support
  · have hsq : (u i) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hu i hi
    simpa using sq_eq_zero_iff.mp hsq
  · have h0 : u i = 0 := by simpa [Finsupp.mem_support_iff] using hi
    simpa using h0

private lemma p199_Q_parallelogram {ι : Type*} (u v : ι →₀ ℚ) :
    p199_Q (u + v) + p199_Q (u - v) = 2 * p199_Q u + 2 * p199_Q v := by
  classical
  let s : Finset ι := u.support ∪ v.support
  have h1 : p199_Q (u + v) = ∑ i ∈ s, ((u + v) i) ^ 2 :=
    p199_Q_eq_sum_of_subset Finsupp.support_add
  have h2 : p199_Q (u - v) = ∑ i ∈ s, ((u - v) i) ^ 2 :=
    p199_Q_eq_sum_of_subset Finsupp.support_sub
  have h3 : p199_Q u = ∑ i ∈ s, (u i) ^ 2 :=
    p199_Q_eq_sum_of_subset Finset.subset_union_left
  have h4 : p199_Q v = ∑ i ∈ s, (v i) ^ 2 :=
    p199_Q_eq_sum_of_subset Finset.subset_union_right
  rw [h1, h2, h3, h4, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Finsupp.add_apply, Finsupp.sub_apply]
  ring

private lemma p199_Q_add_self {ι : Type*} (u : ι →₀ ℚ) :
    p199_Q (u + u) = 4 * p199_Q u := by
  have h := p199_Q_parallelogram u u
  rw [sub_self, p199_Q_zero, add_zero] at h
  linarith

private lemma p199_Q_sub_le {ι : Type*} (u v : ι →₀ ℚ) :
    p199_Q (u - v) ≤ 2 * p199_Q u + 2 * p199_Q v := by
  have h := p199_Q_parallelogram u v
  have hnn := p199_Q_nonneg (u + v)
  linarith

private lemma p199_abs_le_one_add_Q {ι : Type*} (u : ι →₀ ℚ) (i : ι) :
    |u i| ≤ 1 + p199_Q u := by
  by_cases hi : i ∈ u.support
  · have hsq : (u i) ^ 2 ≤ p199_Q u :=
      Finset.single_le_sum (fun _ _ => sq_nonneg _) hi
    have habs : |u i| ≤ 1 + (u i) ^ 2 := by
      rw [abs_le]
      constructor
      · nlinarith [sq_nonneg (u i + 1 / 2)]
      · nlinarith [sq_nonneg (u i - 1 / 2)]
    linarith
  · have h0 : u i = 0 := by simpa [Finsupp.mem_support_iff] using hi
    have hnn := p199_Q_nonneg u
    rw [h0, abs_zero]
    linarith

private abbrev p199_Template :=
  {p : Σ m : ℕ, (Fin m → ℚ) × (Fin m → ℚ) //
    p.2.2 ≠ 0 ∧ ∀ r : Fin p.1, p.2.1 r ≠ 0 ∨ p.2.2 r ≠ 0}

private def p199_vecOf (t : p199_Template) (n : ℕ) : Σ m : ℕ, Fin m → ℚ :=
  ⟨t.1.1, fun r => t.1.2.1 r + (n : ℚ) * t.1.2.2 r⟩

private lemma p199_exists_step (t : p199_Template) (M : ℚ) :
    ∃ n : ℕ,
      (∀ r : Fin t.1.1, t.1.2.1 r + (n : ℚ) * t.1.2.2 r ≠ 0) ∧
      (100 * M ≤ p199_qNorm (p199_vecOf t n).2) ∧
      (∀ r : Fin t.1.1, t.1.2.2 r ≠ 0 →
        10 * ((∑ j : Fin t.1.1, |t.1.2.1 j|) + M) < |t.1.2.1 r + (n : ℚ) * t.1.2.2 r|) := by
  classical
  let m : ℕ := t.1.1
  let a : Fin m → ℚ := t.1.2.1
  let d : Fin m → ℚ := t.1.2.2
  have hd : d ≠ 0 := t.2.1
  have had : ∀ r : Fin m, a r ≠ 0 ∨ d r ≠ 0 := t.2.2
  let Amax : ℚ := ∑ j : Fin m, |a j|
  let B : ℚ := max 1 (max (10 * (Amax + M)) (100 * M))
  have hB1 : 1 ≤ B := le_max_left _ _
  have hB2 : 10 * (Amax + M) ≤ B := le_trans (le_max_left _ _) (le_max_right _ _)
  have hB3 : 100 * M ≤ B := le_trans (le_max_right _ _) (le_max_right _ _)
  let N : Fin m → ℕ := fun r =>
    if _ : d r ≠ 0 then Classical.choose (exists_nat_gt ((B + |a r|) / |d r|)) else 0
  let n : ℕ := Finset.univ.sup N
  have hbig : ∀ r : Fin m, d r ≠ 0 → B < |a r + (n : ℚ) * d r| := by
    intro r hdr
    have hNr : (B + |a r|) / |d r| < (N r : ℚ) := by
      simp only [N, dif_pos hdr]
      exact Classical.choose_spec (exists_nat_gt ((B + |a r|) / |d r|))
    have hle : (N r : ℚ) ≤ (n : ℚ) := Nat.cast_le.mpr (Finset.le_sup (Finset.mem_univ r))
    have hlt : (B + |a r|) / |d r| < (n : ℚ) := lt_of_lt_of_le hNr hle
    have hdpos : 0 < |d r| := abs_pos.mpr hdr
    have hmul : B + |a r| < (n : ℚ) * |d r| := (div_lt_iff₀ hdpos).mp hlt
    have hmul' : (n : ℚ) * |d r| = |(n : ℚ) * d r| := by
      have hn : |(n : ℚ)| = (n : ℚ) := abs_of_nonneg (Nat.cast_nonneg n)
      rw [abs_mul, hn]
    have htri : |(n : ℚ) * d r| - |a r| ≤ |a r + (n : ℚ) * d r| := by
      have hsub := abs_add_le (a r + (n : ℚ) * d r) (-a r)
      have hsimp : a r + (n : ℚ) * d r + -a r = (n : ℚ) * d r := by ring
      rw [hsimp, abs_neg] at hsub
      linarith
    linarith
  refine ⟨n, ?_, ?_, ?_⟩
  · intro r
    by_cases hdr : d r = 0
    · rcases had r with har | hdr'
      · simp [a, d, hdr, har]
      · exact (hdr' hdr).elim
    · have hgt : B < |a r + (n : ℚ) * d r| := hbig r hdr
      have hpos : 0 < |a r + (n : ℚ) * d r| := by linarith
      exact abs_pos.mp hpos
  · have hex : ∃ r : Fin m, d r ≠ 0 := by
      by_contra h
      push Not at h
      exact hd (funext h)
    rcases hex with ⟨r0, hr0⟩
    have hgt : B < |a r0 + (n : ℚ) * d r0| := hbig r0 hr0
    have hsq_ge : B ≤ (a r0 + (n : ℚ) * d r0) ^ 2 := by
      have h1 : B ^ 2 ≤ |a r0 + (n : ℚ) * d r0| ^ 2 := by nlinarith
      rw [sq_abs] at h1
      nlinarith
    have hle_sum : (a r0 + (n : ℚ) * d r0) ^ 2 ≤ p199_qNorm (p199_vecOf t n).2 :=
      Finset.single_le_sum (f := fun r : Fin m => (a r + (n : ℚ) * d r) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ r0)
    linarith
  · intro r hdr
    exact lt_of_le_of_lt hB2 (hbig r hdr)

private noncomputable def p199_chooseStep (t : p199_Template) (M : ℚ) : ℕ :=
  Classical.choose (p199_exists_step t M)

private lemma p199_chooseStep_ne_zero (t : p199_Template) (M : ℚ) (r : Fin t.1.1) :
    t.1.2.1 r + (p199_chooseStep t M : ℚ) * t.1.2.2 r ≠ 0 :=
  (Classical.choose_spec (p199_exists_step t M)).1 r

private lemma p199_chooseStep_qNorm (t : p199_Template) (M : ℚ) :
    100 * M ≤ p199_qNorm (p199_vecOf t (p199_chooseStep t M)).2 :=
  (Classical.choose_spec (p199_exists_step t M)).2.1

private lemma p199_chooseStep_large (t : p199_Template) (M : ℚ) (r : Fin t.1.1)
    (hdr : t.1.2.2 r ≠ 0) :
    10 * ((∑ j : Fin t.1.1, |t.1.2.1 j|) + M) <
      |t.1.2.1 r + (p199_chooseStep t M : ℚ) * t.1.2.2 r| :=
  (Classical.choose_spec (p199_exists_step t M)).2.2 r hdr

private noncomputable def p199_compress {ι : Type*} [LinearOrder ι] (u : ι →₀ ℚ) :
    Σ m : ℕ, Fin m → ℚ :=
  ⟨u.support.card, fun r => u (u.support.orderEmbOfFin rfl r)⟩

private lemma p199_Q_eq_qNorm_compress {ι : Type*} [LinearOrder ι] (u : ι →₀ ℚ) :
    p199_Q u = p199_qNorm (p199_compress u).2 := by
  unfold p199_Q p199_qNorm p199_compress
  dsimp only
  conv_lhs => rw [← Finset.map_orderEmbOfFin_univ u.support rfl]
  rw [Finset.sum_map]
  rfl

private lemma p199_unpack_compress {ι : Type*} [LinearOrder ι] (u : ι →₀ ℚ)
    {m : ℕ} {w : Fin m → ℚ} (h : p199_compress u = ⟨m, w⟩) :
    ∃ hcard : u.support.card = m, ∀ r : Fin m, u (u.support.orderEmbOfFin hcard r) = w r := by
  have hcard : u.support.card = m := congrArg Sigma.fst h
  subst hcard
  refine ⟨rfl, fun r => ?_⟩
  have hw : (fun r => u (u.support.orderEmbOfFin rfl r)) = w := by
    simpa [p199_compress] using h
  exact congrFun hw r

private lemma p199_pack_compress {ι : Type*} [LinearOrder ι] (u : ι →₀ ℚ)
    {F : Finset ι} {w : Fin F.card → ℚ} (hsupp : u.support = F)
    (hw : ∀ r : Fin F.card, u (F.orderEmbOfFin rfl r) = w r) :
    p199_compress u = ⟨F.card, w⟩ := by
  subst hsupp
  unfold p199_compress
  congr 1
  funext r
  exact hw r

theorem erdos_199 :
    ¬ ∀ A : Set ℝ, ThreeAPFree A →
      ∃ S : Set ℝ, S.IsAPOfLength ⊤ ∧ S ⊆ Aᶜ := by
  classical
  let B := Module.Basis.ofVectorSpace ℚ ℝ
  let ι := Module.Basis.ofVectorSpaceIndex ℚ ℝ
  let φ : ℝ ≃ₗ[ℚ] (ι →₀ ℚ) := B.repr
  have hTne : Nonempty p199_Template := by
    refine ⟨⟨⟨1, (0, fun _ => 1)⟩, ?_, ?_⟩⟩
    · intro h
      have h0 := congrFun h 0
      norm_num at h0
    · intro r
      exact Or.inr one_ne_zero
  obtain ⟨seq, hseq⟩ := exists_surjective_nat p199_Template
  let M : ℕ → ℚ :=
    Nat.rec (1 : ℚ) (fun k Mk =>
      Mk + (1 + p199_qNorm (p199_vecOf (seq k) (p199_chooseStep (seq k) Mk)).2))
  let step : ℕ → ℕ := fun k => p199_chooseStep (seq k) (M k)
  let v : ℕ → Σ m : ℕ, Fin m → ℚ := fun k => p199_vecOf (seq k) (step k)
  have hM_succ : ∀ k : ℕ, M (k + 1) = M k + (1 + p199_qNorm (v k).2) := fun _ => rfl
  have hM_one_le : ∀ k : ℕ, 1 ≤ M k := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      rw [hM_succ]
      have hnn := p199_qNorm_nonneg (v k).2
      linarith
  have hM_mono : Monotone M := monotone_nat_of_le_succ fun k => by
    rw [hM_succ]
    have hnn := p199_qNorm_nonneg (v k).2
    linarith
  have hM_bound : ∀ {j k : ℕ}, j < k → 1 + p199_qNorm (v j).2 ≤ M k := by
    intro j k hjk
    have h1 : 1 + p199_qNorm (v j).2 ≤ M (j + 1) := by
      rw [hM_succ]
      have hMj := hM_one_le j
      linarith
    exact le_trans h1 (hM_mono (Nat.succ_le_of_lt hjk))
  let A : Set ℝ := {x : ℝ | ∃ k : ℕ, p199_compress (φ x) = v k}
  intro hAll
  have h3ap : ThreeAPFree A := by
    intro x hx y hy z hz hxyz
    rcases hx with ⟨kx, hkx⟩
    rcases hy with ⟨ky, hky⟩
    rcases hz with ⟨kz, hkz⟩
    let K : ℕ := max kx (max ky kz)
    have hkxK : kx ≤ K := le_max_left _ _
    have hkyK : ky ≤ K := le_trans (le_max_left _ _) (le_max_right _ _)
    have hkzK : kz ≤ K := le_trans (le_max_right _ _) (le_max_right _ _)
    have hQx : p199_Q (φ x) = p199_qNorm (v kx).2 := by
      rw [p199_Q_eq_qNorm_compress, hkx]
    have hQy : p199_Q (φ y) = p199_qNorm (v ky).2 := by
      rw [p199_Q_eq_qNorm_compress, hky]
    have hQz : p199_Q (φ z) = p199_qNorm (v kz).2 := by
      rw [p199_Q_eq_qNorm_compress, hkz]
    have hφeq : φ x + φ z = φ y + φ y := by
      rw [← map_add, ← map_add, hxyz]
    have hpara : p199_Q (φ x) + p199_Q (φ z) = 2 * p199_Q (φ y) + 2 * p199_Q (φ x - φ y) := by
      have h1 := p199_Q_parallelogram (φ x) (φ z)
      have hsub : φ x - φ z = (φ x - φ y) + (φ x - φ y) := by
        have hz_eq : φ z = φ y + φ y - φ x := eq_sub_of_add_eq' hφeq
        rw [hz_eq]
        abel
      rw [hφeq, hsub, p199_Q_add_self, p199_Q_add_self] at h1
      linarith
    by_cases hall : kx = K ∧ ky = K ∧ kz = K
    · rcases hall with ⟨hkx', hky', hkz'⟩
      rw [hkx'] at hQx
      rw [hky'] at hQy
      rw [hkz'] at hQz
      have hQ0 : p199_Q (φ x - φ y) = 0 := by linarith
      have hdiff0 : φ x - φ y = 0 := p199_eq_zero_of_Q_eq_zero hQ0
      exact φ.injective (sub_eq_zero.mp hdiff0)
    · exfalso
      have hMK1 : 1 ≤ M K := hM_one_le K
      have hMK100 : 100 * M K ≤ p199_qNorm (v K).2 := p199_chooseStep_qNorm (seq K) (M K)
      have hleK : ∀ {j : ℕ}, j ≤ K → p199_qNorm (v j).2 ≤ p199_qNorm (v K).2 := by
        intro j hj
        rcases eq_or_lt_of_le hj with rfl | hlt
        · exact le_rfl
        · have hb := hM_bound hlt
          linarith
      have hltK : ∀ {j : ℕ}, j < K → p199_qNorm (v j).2 < M K := by
        intro j hlt
        have hb := hM_bound hlt
        linarith
      by_cases hky_eq : ky = K
      · have hxz_lt : kx < K ∨ kz < K := by
          by_contra h
          push Not at h
          exact hall ⟨le_antisymm hkxK h.1, hky_eq, le_antisymm hkzK h.2⟩
        have hQdiff : 0 ≤ p199_Q (φ x - φ y) := p199_Q_nonneg _
        rw [hky_eq] at hQy
        rcases hxz_lt with hkx_lt | hkz_lt
        · have h1 : p199_Q (φ x) < M K := by rw [hQx]; exact hltK hkx_lt
          have h2 : p199_Q (φ z) ≤ p199_qNorm (v K).2 := by rw [hQz]; exact hleK hkzK
          linarith
        · have h1 : p199_Q (φ z) < M K := by rw [hQz]; exact hltK hkz_lt
          have h2 : p199_Q (φ x) ≤ p199_qNorm (v K).2 := by rw [hQx]; exact hleK hkxK
          linarith
      · have hky_lt : ky < K := lt_of_le_of_ne hkyK hky_eq
        have hQylt : p199_Q (φ y) < M K := by rw [hQy]; exact hltK hky_lt
        by_cases hkx_eq : kx = K
        · by_cases hkz_eq : kz = K
          · -- Final case: kx = K, kz = K, ky < K
            let t : p199_Template := seq K
            let m : ℕ := t.1.1
            let a : Fin m → ℚ := t.1.2.1
            let d : Fin m → ℚ := t.1.2.2
            let w : Fin m → ℚ := (v K).2
            let Amax : ℚ := ∑ j : Fin m, |a j|
            have hAmax_nn : 0 ≤ Amax := Finset.sum_nonneg fun _ _ => abs_nonneg _
            have hcomp_x : p199_compress (φ x) = ⟨m, w⟩ := by
              rw [hkx, hkx_eq]
              rfl
            have hcomp_z : p199_compress (φ z) = ⟨m, w⟩ := by
              rw [hkz, hkz_eq]
              rfl
            obtain ⟨hx_card, hx_val⟩ := p199_unpack_compress (φ x) hcomp_x
            obtain ⟨hz_card, hz_val⟩ := p199_unpack_compress (φ z) hcomp_z
            let ex : Fin m ↪o ι := (φ x).support.orderEmbOfFin hx_card
            let ez : Fin m ↪o ι := (φ z).support.orderEmbOfFin hz_card
            have hsum_bd : ∀ i : ι, |φ x i + φ z i| ≤ 2 * M K := by
              intro i
              have hEq : φ x i + φ z i = 2 * φ y i := by
                have h := congrArg (fun f : ι →₀ ℚ => f i) hφeq
                simp only [Finsupp.add_apply] at h
                linarith
              rw [hEq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 2)]
              have hyi : |φ y i| ≤ 1 + p199_Q (φ y) := p199_abs_le_one_add_Q (φ y) i
              have hyb : 1 + p199_Q (φ y) ≤ M K := by
                rw [hQy]
                exact hM_bound hky_lt
              linarith
            have hw_large : ∀ r : Fin m, d r ≠ 0 → 10 * (Amax + M K) < |w r| := fun r hdr =>
              p199_chooseStep_large (seq K) (M K) r hdr
            let Ix : Finset ι := (φ x).support.filter (fun i => Amax < |φ x i|)
            let Iz : Finset ι := (φ z).support.filter (fun i => Amax < |φ z i|)
            have hIx_iff : ∀ i : ι, i ∈ Ix ↔ ∃ r : Fin m, d r ≠ 0 ∧ ex r = i := by
              intro i
              constructor
              · intro hi
                have hisupp : i ∈ (φ x).support := (Finset.mem_filter.mp hi).1
                have higt : Amax < |φ x i| := (Finset.mem_filter.mp hi).2
                have hmem : i ∈ Set.range ex := by
                  rw [Finset.range_orderEmbOfFin]
                  exact hisupp
                rcases hmem with ⟨r, hr⟩
                refine ⟨r, ?_, hr⟩
                intro hdr0
                have hval : φ x i = a r := by
                  rw [← hr, hx_val r]
                  change a r + (step K : ℚ) * d r = a r
                  rw [hdr0, mul_zero, add_zero]
                have hle : |a r| ≤ Amax :=
                  Finset.single_le_sum (f := fun j : Fin m => |a j|)
                    (fun _ _ => abs_nonneg _) (Finset.mem_univ r)
                rw [hval] at higt
                linarith
              · rintro ⟨r, hdr, rfl⟩
                refine Finset.mem_filter.mpr ⟨Finset.orderEmbOfFin_mem _ _ _, ?_⟩
                rw [hx_val r]
                have hbig := hw_large r hdr
                linarith
            have hIz_iff : ∀ i : ι, i ∈ Iz ↔ ∃ r : Fin m, d r ≠ 0 ∧ ez r = i := by
              intro i
              constructor
              · intro hi
                have hisupp : i ∈ (φ z).support := (Finset.mem_filter.mp hi).1
                have higt : Amax < |φ z i| := (Finset.mem_filter.mp hi).2
                have hmem : i ∈ Set.range ez := by
                  rw [Finset.range_orderEmbOfFin]
                  exact hisupp
                rcases hmem with ⟨r, hr⟩
                refine ⟨r, ?_, hr⟩
                intro hdr0
                have hval : φ z i = a r := by
                  rw [← hr, hz_val r]
                  change a r + (step K : ℚ) * d r = a r
                  rw [hdr0, mul_zero, add_zero]
                have hle : |a r| ≤ Amax :=
                  Finset.single_le_sum (f := fun j : Fin m => |a j|)
                    (fun _ _ => abs_nonneg _) (Finset.mem_univ r)
                rw [hval] at higt
                linarith
              · rintro ⟨r, hdr, rfl⟩
                refine Finset.mem_filter.mpr ⟨Finset.orderEmbOfFin_mem _ _ _, ?_⟩
                rw [hz_val r]
                have hbig := hw_large r hdr
                linarith
            have hIeq : Ix = Iz := by
              ext i
              constructor
              · intro hi
                rcases (hIx_iff i).mp hi with ⟨r, hdr, rfl⟩
                have hxi : 10 * (Amax + M K) < |φ x (ex r)| := by
                  rw [hx_val r]
                  exact hw_large r hdr
                have hbd := hsum_bd (ex r)
                have htri : |φ x (ex r)| ≤ |φ x (ex r) + φ z (ex r)| + |φ z (ex r)| := by
                  have h := abs_add_le (φ x (ex r) + φ z (ex r)) (-φ z (ex r))
                  have hs : φ x (ex r) + φ z (ex r) + -φ z (ex r) = φ x (ex r) := by ring
                  rw [hs, abs_neg] at h
                  exact h
                have hzi : Amax < |φ z (ex r)| := by linarith
                have hzpos : 0 < |φ z (ex r)| := by linarith
                exact Finset.mem_filter.mpr
                  ⟨Finsupp.mem_support_iff.mpr (abs_pos.mp hzpos), hzi⟩
              · intro hi
                rcases (hIz_iff i).mp hi with ⟨r, hdr, rfl⟩
                have hzi : 10 * (Amax + M K) < |φ z (ez r)| := by
                  rw [hz_val r]
                  exact hw_large r hdr
                have hbd := hsum_bd (ez r)
                have htri : |φ z (ez r)| ≤ |φ x (ez r) + φ z (ez r)| + |φ x (ez r)| := by
                  have h := abs_add_le (φ x (ez r) + φ z (ez r)) (-φ x (ez r))
                  have hs : φ x (ez r) + φ z (ez r) + -φ x (ez r) = φ z (ez r) := by ring
                  rw [hs, abs_neg] at h
                  exact h
                have hxi : Amax < |φ x (ez r)| := by linarith
                have hxpos : 0 < |φ x (ez r)| := by linarith
                exact Finset.mem_filter.mpr
                  ⟨Finsupp.mem_support_iff.mpr (abs_pos.mp hxpos), hxi⟩
            let G : Finset (Fin m) := Finset.univ.filter (fun r : Fin m => d r ≠ 0)
            have hG : G.Nonempty := by
              by_contra h
              rw [Finset.not_nonempty_iff_eq_empty] at h
              apply t.2.1
              funext r
              by_contra hdr
              have hrG : r ∈ G := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hdr⟩
              rw [h] at hrG
              exact Finset.notMem_empty r hrG
            let r0 : Fin m := G.min' hG
            have hr0_mem : r0 ∈ G := Finset.min'_mem G hG
            have hdr0 : d r0 ≠ 0 := (Finset.mem_filter.mp hr0_mem).2
            have hex_le : ∀ i ∈ Ix, ex r0 ≤ i := by
              intro i hi
              rcases (hIx_iff i).mp hi with ⟨r, hdr, rfl⟩
              exact ex.monotone (Finset.min'_le G r (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hdr⟩))
            have hez_le : ∀ i ∈ Iz, ez r0 ≤ i := by
              intro i hi
              rcases (hIz_iff i).mp hi with ⟨r, hdr, rfl⟩
              exact ez.monotone (Finset.min'_le G r (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hdr⟩))
            have hex_in : ex r0 ∈ Ix := (hIx_iff (ex r0)).mpr ⟨r0, hdr0, rfl⟩
            have hez_in : ez r0 ∈ Iz := (hIz_iff (ez r0)).mpr ⟨r0, hdr0, rfl⟩
            have hi0 : ex r0 = ez r0 :=
              le_antisymm (hex_le (ez r0) (hIeq ▸ hez_in)) (hez_le (ex r0) (hIeq ▸ hex_in))
            have hbd0 := hsum_bd (ex r0)
            have hval_x0 : φ x (ex r0) = w r0 := hx_val r0
            have hval_z0 : φ z (ex r0) = w r0 := by rw [hi0]; exact hz_val r0
            have hsum0 : |φ x (ex r0) + φ z (ex r0)| = 2 * |w r0| := by
              rw [hval_x0, hval_z0, ← two_mul, abs_mul,
                abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 2)]
            have hbig0 := hw_large r0 hdr0
            linarith
          · have hkz_lt : kz < K := lt_of_le_of_ne hkzK hkz_eq
            have hQzlt : p199_Q (φ z) < M K := by rw [hQz]; exact hltK hkz_lt
            have hx_eq : φ x = (φ y + φ y) - φ z := eq_sub_of_add_eq hφeq
            have hQx_le : p199_Q (φ x) ≤ 8 * p199_Q (φ y) + 2 * p199_Q (φ z) := by
              rw [hx_eq]
              have h1 := p199_Q_sub_le (φ y + φ y) (φ z)
              rw [p199_Q_add_self] at h1
              linarith
            rw [hQx, hkx_eq] at hQx_le
            linarith
        · have hkx_lt : kx < K := lt_of_le_of_ne hkxK hkx_eq
          have hkz_eq : kz = K := by
            have hmax : kx = K ∨ ky = K ∨ kz = K := by
              dsimp only [K]
              rcases max_choice kx (max ky kz) with h1 | h1
              · exact Or.inl h1.symm
              · rcases max_choice ky kz with h2 | h2
                · exact Or.inr (Or.inl (by rw [h1, h2]))
                · exact Or.inr (Or.inr (by rw [h1, h2]))
            rcases hmax with h | h | h
            · exact (hkx_eq h).elim
            · exact (hky_eq h).elim
            · exact h
          have hQxlt : p199_Q (φ x) < M K := by rw [hQx]; exact hltK hkx_lt
          have hz_eq : φ z = (φ y + φ y) - φ x := eq_sub_of_add_eq' hφeq
          have hQz_le : p199_Q (φ z) ≤ 8 * p199_Q (φ y) + 2 * p199_Q (φ x) := by
            rw [hz_eq]
            have h1 := p199_Q_sub_le (φ y + φ y) (φ x)
            rw [p199_Q_add_self] at h1
            linarith
          rw [hQz, hkz_eq] at hQz_le
          linarith
  obtain ⟨S, hSAP, hSA⟩ := hAll A h3ap
  rcases hSAP with ⟨a0, d0, hcard, hSeq⟩
  have hd0 : d0 ≠ 0 := by
    intro hd0_zero
    have hSsing : S = {a0} := by
      ext x
      rw [hSeq]
      constructor
      · rintro ⟨n, _, rfl⟩
        simp [hd0_zero]
      · intro hx
        rw [Set.mem_singleton_iff] at hx
        refine ⟨0, WithTop.coe_lt_top 0, ?_⟩
        simp [hx]
    rw [hSsing] at hcard
    have h1 : ENat.card ({a0} : Set ℝ) = 1 := by simp
    rw [h1] at hcard
    exact ENat.one_ne_top hcard
  let F : Finset ι := (φ a0).support ∪ (φ d0).support
  let emb : Fin F.card ↪o ι := F.orderEmbOfFin rfl
  let a' : Fin F.card → ℚ := fun r => φ a0 (emb r)
  let d' : Fin F.card → ℚ := fun r => φ d0 (emb r)
  have hd' : d' ≠ 0 := by
    have hφd0 : φ d0 ≠ 0 := fun h => hd0 (φ.injective (by rw [h, map_zero]))
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hφd0
    have hiF : i ∈ F := Finset.mem_union_right _ hi
    have hmem : i ∈ Set.range emb := by
      rw [Finset.range_orderEmbOfFin]
      exact hiF
    rcases hmem with ⟨r, hr⟩
    intro hzero
    have h0 : d' r = 0 := congrFun hzero r
    dsimp only [d'] at h0
    rw [hr] at h0
    exact (Finsupp.mem_support_iff.mp hi) h0
  have had' : ∀ r : Fin F.card, a' r ≠ 0 ∨ d' r ≠ 0 := by
    intro r
    have hrF : emb r ∈ F := Finset.orderEmbOfFin_mem F rfl r
    rcases Finset.mem_union.mp hrF with ha | hd
    · exact Or.inl (Finsupp.mem_support_iff.mp ha)
    · exact Or.inr (Finsupp.mem_support_iff.mp hd)
  let t0 : p199_Template := ⟨⟨F.card, (a', d')⟩, hd', had'⟩
  obtain ⟨k, hk⟩ := hseq t0
  let x : ℝ := a0 + (step k) • d0
  have hxS : x ∈ S := by
    rw [hSeq]
    exact ⟨step k, WithTop.coe_lt_top (step k), rfl⟩
  have hφx_apply : ∀ i : ι, φ x i = φ a0 i + (step k : ℚ) * φ d0 i := by
    intro i
    change φ (a0 + (step k) • d0) i = _
    rw [map_add, map_nsmul, Finsupp.add_apply, Finsupp.smul_apply, nsmul_eq_mul]
  have hstep_ne : ∀ r : Fin F.card, a' r + (step k : ℚ) * d' r ≠ 0 := by
    intro r
    have hspec := p199_chooseStep_ne_zero (seq k) (M k)
    change ∀ r : Fin (seq k).1.1, (seq k).1.2.1 r + (step k : ℚ) * (seq k).1.2.2 r ≠ 0 at hspec
    rw [hk] at hspec
    exact hspec r
  have hsupp : (φ x).support = F := by
    ext i
    constructor
    · intro hi
      by_contra hiF
      have ha0 : φ a0 i = 0 := by
        have hnot : i ∉ (φ a0).support := fun h => hiF (Finset.mem_union_left _ h)
        simpa [Finsupp.mem_support_iff] using hnot
      have hd0i : φ d0 i = 0 := by
        have hnot : i ∉ (φ d0).support := fun h => hiF (Finset.mem_union_right _ h)
        simpa [Finsupp.mem_support_iff] using hnot
      have hx0 : φ x i = 0 := by rw [hφx_apply i, ha0, hd0i]; ring
      exact (Finsupp.mem_support_iff.mp hi) hx0
    · intro hiF
      have hmem : i ∈ Set.range emb := by
        rw [Finset.range_orderEmbOfFin]
        exact hiF
      rcases hmem with ⟨r, rfl⟩
      rw [Finsupp.mem_support_iff, hφx_apply]
      exact hstep_ne r
  have hcomp : p199_compress (φ x) = v k := by
    have hpack : p199_compress (φ x) = ⟨F.card, fun r => a' r + (step k : ℚ) * d' r⟩ :=
      p199_pack_compress (φ x) hsupp (fun r => hφx_apply (emb r))
    rw [hpack]
    dsimp only [v]
    rw [hk]
    rfl
  exact hSA hxS ⟨k, hcomp⟩

end OpenProofs.Erdos199
