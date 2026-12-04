import OpenProofs.Lib.SquaresP1Setup

/-! Circle method minor-arc bounds, scale dichotomy, and existence of two distinct representations. -/

namespace OpenProofs.Lib.SquaresP1

open Finset Real

/-- Falling factorial lower bound: `(n - t)^t ≤ n.descFactorial t`. -/
lemma sub_pow_le_descFactorial (n t : ℕ) : (n - t) ^ t ≤ n.descFactorial t := by
  induction t generalizing n with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, pow_succ']
    have h1 : (n - (k + 1)) ^ k ≤ (n - k) ^ k := Nat.pow_le_pow_left (by omega) k
    have h2 : n - (k + 1) ≤ n - k := by omega
    exact Nat.mul_le_mul h2 (h1.trans (ih n))

/-- Binomial coefficient lower bound: for `2 * t ≤ n`, `(n / 2)^t / t! ≤ n.choose t`. -/
lemma choose_ge_pow_div_factorial {n t : ℕ} (hnt : 2 * t ≤ n) :
    ((n : ℝ) / 2) ^ t / ((t.factorial : ℕ) : ℝ) ≤ (n.choose t : ℝ) := by
  have hfac : (0 : ℝ) < (t.factorial : ℕ) := by exact_mod_cast Nat.factorial_pos t
  rw [div_le_iff₀ hfac]
  have hdesc : ((n - t : ℕ) : ℝ) ^ t ≤ ((t.factorial * n.choose t : ℕ) : ℝ) := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact_mod_cast sub_pow_le_descFactorial n t
  have hhalf : (n : ℝ) / 2 ≤ ((n - t : ℕ) : ℝ) := by
    have hsub : t ≤ n := by omega
    rw [Nat.cast_sub hsub]
    have : 2 * (t : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnt
    linarith
  have hpow : ((n : ℝ) / 2) ^ t ≤ ((n - t : ℕ) : ℝ) ^ t :=
    pow_le_pow_left₀ (by positivity) hhalf t
  push_cast at hdesc
  linarith

/-- Polynomial times decaying exponential is eventually `≤ 1 / 8`. -/
lemma exists_poly_mul_exp_le {A B : ℝ} (hA : 0 ≤ A) (hB : 0 < B) (d : ℕ) :
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → A * (X : ℝ) ^ d * Real.exp (-B * (X : ℝ)) ≤ 1 / 8 := by
  let C : ℝ := 8 * A * (((d + 1).factorial : ℕ) : ℝ) / B ^ (d + 1)
  refine ⟨Nat.ceil C + 1, fun X hX => ?_⟩
  have hXpos : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  have hXge : C ≤ (X : ℝ) := by
    have h1 : C ≤ (Nat.ceil C : ℝ) := Nat.le_ceil C
    have h2 : (Nat.ceil C : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : Nat.ceil C ≤ X)
    linarith
  have hexp_ge : (B * (X : ℝ)) ^ (d + 1) / (((d + 1).factorial : ℕ) : ℝ) ≤
      Real.exp (B * (X : ℝ)) :=
    Real.pow_div_factorial_le_exp (x := B * (X : ℝ)) (by positivity) (d + 1)
  have hfac_pos : (0 : ℝ) < ((d + 1).factorial : ℕ) := by
    exact_mod_cast Nat.factorial_pos (d + 1)
  have hneg : Real.exp (-B * (X : ℝ)) ≤
      (((d + 1).factorial : ℕ) : ℝ) / (B * (X : ℝ)) ^ (d + 1) := by
    rw [show -B * (X : ℝ) = -(B * (X : ℝ)) by ring, Real.exp_neg]
    rw [inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
    have hmul := mul_le_mul_of_nonneg_right hexp_ge hfac_pos.le
    rw [div_mul_cancel₀ _ hfac_pos.ne'] at hmul
    linarith
  calc
    A * (X : ℝ) ^ d * Real.exp (-B * (X : ℝ))
      ≤ A * (X : ℝ) ^ d * ((((d + 1).factorial : ℕ) : ℝ) / (B * (X : ℝ)) ^ (d + 1)) := by
        apply mul_le_mul_of_nonneg_left hneg (by positivity)
    _ = (C / 8) / (X : ℝ) := by
        dsimp [C]
        rw [mul_pow, pow_succ (X : ℝ) d]
        field_simp [hB.ne', hXpos.ne']
    _ ≤ (X : ℝ) / 8 / (X : ℝ) := by
        gcongr
    _ = 1 / 8 := by field_simp [hXpos.ne']

/-- Pairwise coprime elements of a `Finset ℕ` dividing `n` have their product dividing `n`. -/
lemma nat_prod_dvd_of_pairwise_coprime {s : Finset ℕ} {n : ℕ}
    (hcop : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Nat.Coprime a b)
    (hdvd : ∀ a ∈ s, a ∣ n) : (∏ a ∈ s, a) ∣ n := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat]
    have hcop_at : Nat.Coprime a (∏ b ∈ t, b) :=
      Nat.Coprime.prod_right fun b hb =>
        hcop a (mem_insert_self a t) b (mem_insert_of_mem hb) (fun heq => hat (heq ▸ hb))
    exact hcop_at.mul_dvd_of_dvd_of_dvd (hdvd a (mem_insert_self a t))
      (ih (fun x hx y hy => hcop x (mem_insert_of_mem hx) y (mem_insert_of_mem hy))
        (fun x hx => hdvd x (mem_insert_of_mem hx)))

/-- `|QBlock N i| ≥ M^(11/12) / 24` when `chebThreshold ≤ M`. -/
lemma card_QBlock_ge_rpow {N i : ℕ} (hM : chebThreshold ≤ blockScale N i) :
    ((blockScale N i : ℝ) ^ ((11 : ℝ) / 12)) / 24 ≤ ((QBlock N i).card : ℝ) := by
  let M : ℕ := blockScale N i
  have hM1 : 1 ≤ M := by unfold chebThreshold at hM; omega
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hlog : Real.log (4 * (M : ℝ)) ≤ 24 * (M : ℝ) ^ ((1 : ℝ) / 12) := by
    have h1 := Real.log_le_rpow_div (x := 4 * (M : ℝ)) (ε := 1 / 12) (by positivity) (by norm_num)
    have h4 : (4 : ℝ) ^ ((1 : ℝ) / 12) ≤ 2 := by
      have : (4 : ℝ) ≤ (2 : ℝ) ^ (12 : ℝ) := by norm_num
      calc
        (4 : ℝ) ^ ((1 : ℝ) / 12) ≤ ((2 : ℝ) ^ (12 : ℝ)) ^ ((1 : ℝ) / 12) :=
          Real.rpow_le_rpow (by norm_num) this (by norm_num)
        _ = 2 := by rw [← Real.rpow_mul (by norm_num)]; norm_num
    rw [Real.mul_rpow (by norm_num) hMpos.le] at h1
    have hdiv : (4 : ℝ) ^ ((1 : ℝ) / 12) * (M : ℝ) ^ ((1 : ℝ) / 12) / (1 / 12) =
        12 * ((4 : ℝ) ^ ((1 : ℝ) / 12) * (M : ℝ) ^ ((1 : ℝ) / 12)) := by ring
    rw [hdiv] at h1
    have hmp : 0 ≤ (M : ℝ) ^ ((1 : ℝ) / 12) := by positivity
    nlinarith
  have hlogpos : 0 < Real.log (4 * (M : ℝ)) := by
    apply Real.log_pos
    have : (1 : ℝ) ≤ M := by exact_mod_cast hM1
    linarith
  have hcheb : (M : ℝ) / Real.log (4 * (M : ℝ)) ≤ ((QBlock N i).card : ℝ) := by
    rw [card_QBlock]
    exact card_primesIoc_four_mul_ge hM
  have hrpow : (M : ℝ) ^ ((11 : ℝ) / 12) / 24 = (M : ℝ) / (24 * (M : ℝ) ^ ((1 : ℝ) / 12)) := by
    have hadd : (M : ℝ) ^ ((11 : ℝ) / 12) * (M : ℝ) ^ ((1 : ℝ) / 12) = (M : ℝ) := by
      rw [← Real.rpow_add hMpos]
      norm_num
    field_simp [show (M : ℝ) ^ ((1 : ℝ) / 12) ≠ 0 by positivity]
    linarith
  rw [hrpow]
  exact (div_le_div_of_nonneg_left hMpos.le hlogpos hlog).trans hcheb

lemma card_QBlock_ge_1000 {N i : ℕ} (hM : chebThreshold ≤ blockScale N i) :
    1000 ≤ (QBlock N i).card := by
  have h1 := card_QBlock_ge_rpow hM
  have hMge : (134 : ℝ) ^ (4 : ℝ) ≤ (blockScale N i : ℝ) := by
    have : 134 ^ 4 ≤ blockScale N i := hM
    exact_mod_cast this
  have h2 : (134 : ℝ) ^ (3 : ℝ) ≤ (blockScale N i : ℝ) ^ ((11 : ℝ) / 12) := by
    calc
      (134 : ℝ) ^ (3 : ℝ) ≤ (134 : ℝ) ^ ((11 : ℝ) / 3) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = ((134 : ℝ) ^ (4 : ℝ)) ^ ((11 : ℝ) / 12) := by
        rw [← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ (blockScale N i : ℝ) ^ ((11 : ℝ) / 12) :=
        Real.rpow_le_rpow (by positivity) hMge (by norm_num)
  have h3 : (1000 : ℝ) ≤ ((QBlock N i).card : ℝ) := by
    norm_num at h2
    linarith
  exact_mod_cast h3

/-- Explicit constant `c12` for the scale `i` dichotomy. -/
noncomputable def c12 : ℝ :=
  1 / (2 * (16 : ℝ) ^ 24 * (48 : ℝ) ^ 12 * ((Nat.factorial 12 : ℕ) : ℝ))

lemma c12_pos : 0 < c12 := by
  unfold c12
  have : (0 : ℝ) < ((Nat.factorial 12 : ℕ) : ℝ) := by exact_mod_cast Nat.factorial_pos 12
  positivity

/-- Lower bound on `(QBlock N i).card.choose 12`. -/
lemma choose12_QBlock_ge {N i : ℕ} (hM : chebThreshold ≤ blockScale N i) :
    ((blockScale N i : ℝ) ^ 11) / ((48 : ℝ) ^ 12 * ((Nat.factorial 12 : ℕ) : ℝ)) ≤
      (((QBlock N i).powersetCard 12).card : ℝ) := by
  let M : ℕ := blockScale N i
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (by unfold chebThreshold at hM; omega : 0 < M)
  have hQi1000 := card_QBlock_ge_1000 hM
  have hQi_rpow := card_QBlock_ge_rpow hM
  rw [Finset.card_powersetCard]
  have h2 := choose_ge_pow_div_factorial (n := (QBlock N i).card) (t := 12) (by omega)
  have h3 : ((M : ℝ) ^ ((11 : ℝ) / 12) / 48) ^ 12 ≤ (((QBlock N i).card : ℝ) / 2) ^ 12 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 12
  have hpow11 : ((M : ℝ) ^ ((11 : ℝ) / 12)) ^ (12 : ℕ) = (M : ℝ) ^ (11 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hMpos.le]
    norm_num
  have h4 : ((M : ℝ) ^ ((11 : ℝ) / 12) / 48) ^ 12 / ((Nat.factorial 12 : ℕ) : ℝ) =
      (M : ℝ) ^ 11 / ((48 : ℝ) ^ 12 * ((Nat.factorial 12 : ℕ) : ℝ)) := by
    rw [div_pow, hpow11, div_div]
  have hfacpos : (0 : ℝ) < (Nat.factorial 12 : ℕ) := by exact_mod_cast Nat.factorial_pos 12
  exact h4 ▸ (div_le_div_of_nonneg_right h3 hfacpos.le).trans h2

/-- Case 1 of the scale `i` dichotomy: at least half of 12-subsets of `QBlock N i` are bad. -/
lemma scale_dichotomy_case1 {N i : ℕ} (hi : i < N) (hM : chebThreshold ≤ blockScale N i)
    {h : ℤ} {BadT : Finset (Finset ℕ)}
    (hBad_sub : BadT ⊆ (QBlock N i).powersetCard 12)
    (hBad_prop : ∀ A ∈ BadT,
      ((yScale N i : ℝ)) ^ 10 <
        |(h : ℝ) - (round ((h : ℝ) / ((∏ q ∈ A, q : ℕ) : ℝ)) : ℝ) * ((∏ q ∈ A, q : ℕ) : ℝ)|)
    (hcase : ((QBlock N i).powersetCard 12).card ≤ 2 * BadT.card) :
    ∃ S : Finset ℕ, S ⊆ DSet N ∧
      c12 * (blockScale N i : ℝ) ^ 3 ≤ ∑ d ∈ S, (distInt ((h : ℝ) / (d : ℝ))) ^ 2 := by
  let M : ℕ := blockScale N i
  let y : ℕ := yScale N i
  let Qi : Finset ℕ := QBlock N i
  have hN1 : 1 ≤ N := by omega
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (by unfold chebThreshold at hM; omega : 0 < M)
  have hy_eq : (y : ℝ) = (M : ℝ) ^ 2 := by unfold y yScale M; push_cast; rfl
  have hQi_sub_Q : Qi ⊆ QSet N := (QBlock_subset_QPrefix N i).trans (QPrefix_subset_QSet hi)
  let T := Qi.powersetCard 12
  let S : Finset ℕ := BadT.image (fun A => ∏ q ∈ A, q)
  have hSsub : S ⊆ DSet N := by
    intro d hd
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hd
    obtain ⟨hAQi, hAcard⟩ := mem_powersetCard.mp (hBad_sub hA)
    exact mem_DSet_of_nonempty hN1 (hAQi.trans hQi_sub_Q) (Finset.card_pos.mp (by omega))
  have hinj : Set.InjOn (fun A : Finset ℕ => ∏ q ∈ A, q) BadT := by
    apply (prod_QSet_inj N).mono
    intro A hA
    rw [mem_coe] at hA ⊢
    exact mem_powerset.mpr ((mem_powersetCard.mp (hBad_sub hA)).1.trans hQi_sub_Q)
  refine ⟨S, hSsub, ?_⟩
  dsimp [S]
  rw [Finset.sum_image hinj]
  have hterm : ∀ A ∈ BadT, (1 / ((16 : ℝ) ^ 12 * (M : ℝ) ^ 4)) ^ 2 ≤
      (distInt ((h : ℝ) / ((∏ q ∈ A, q : ℕ) : ℝ))) ^ 2 := by
    intro A hA
    have hAT := hBad_sub hA
    have hAbad := hBad_prop A hA
    obtain ⟨hAQi, hAcard⟩ := mem_powersetCard.mp hAT
    let d : ℕ := ∏ q ∈ A, q
    have hdpos : 0 < d := Finset.prod_pos (fun q hq => QSet_pos (hQi_sub_Q (hAQi hq)))
    have hdposR : (0 : ℝ) < d := by exact_mod_cast hdpos
    have hdle : d ≤ (16 * y) ^ 12 := by
      have h1 : ∀ q ∈ A, q ≤ 16 * y := by
        intro q hq
        obtain ⟨p, _, _, hp4M, rfl⟩ := mem_QBlock_iff.mp (hAQi hq)
        have : p ^ 2 ≤ (4 * M) ^ 2 := Nat.pow_le_pow_left hp4M 2
        have : (4 * M) ^ 2 = 16 * y := by unfold y yScale M; ring
        omega
      calc
        d = ∏ q ∈ A, q := rfl
        _ ≤ ∏ _q ∈ A, (16 * y) := Finset.prod_le_prod' h1
        _ = (16 * y) ^ 12 := by rw [Finset.prod_const, hAcard]
    have hdleR : (d : ℝ) ≤ (16 : ℝ) ^ 12 * (M : ℝ) ^ 24 := by
      have h1 : (d : ℝ) ≤ ((16 * y : ℕ) : ℝ) ^ 12 := by exact_mod_cast hdle
      push_cast at h1
      rw [hy_eq] at h1
      calc
        (d : ℝ) ≤ (16 * (M : ℝ) ^ 2) ^ 12 := h1
        _ = (16 : ℝ) ^ 12 * (M : ℝ) ^ 24 := by ring
    have hdist_eq : distInt ((h : ℝ) / (d : ℝ)) =
        |(h : ℝ) - (round ((h : ℝ) / (d : ℝ)) : ℝ) * (d : ℝ)| / (d : ℝ) := by
      unfold distInt
      have hsub : (h : ℝ) / (d : ℝ) - (round ((h : ℝ) / (d : ℝ)) : ℝ) =
          ((h : ℝ) - (round ((h : ℝ) / (d : ℝ)) : ℝ) * (d : ℝ)) / (d : ℝ) := by
        field_simp [hdposR.ne']
      rw [hsub, abs_div, abs_of_pos hdposR]
    have hdist_ge : 1 / ((16 : ℝ) ^ 12 * (M : ℝ) ^ 4) ≤ distInt ((h : ℝ) / (d : ℝ)) := by
      rw [hdist_eq]
      have hy10 : (M : ℝ) ^ 20 = (y : ℝ) ^ 10 := by rw [hy_eq]; ring
      have hnum : (M : ℝ) ^ 20 ≤ |(h : ℝ) - (round ((h : ℝ) / (d : ℝ)) : ℝ) * (d : ℝ)| := by
        rw [hy10]; exact hAbad.le
      calc
        1 / ((16 : ℝ) ^ 12 * (M : ℝ) ^ 4)
          = (M : ℝ) ^ 20 / ((16 : ℝ) ^ 12 * (M : ℝ) ^ 24) := by field_simp [hMpos.ne']
        _ ≤ (M : ℝ) ^ 20 / (d : ℝ) := div_le_div_of_nonneg_left (by positivity) hdposR hdleR
        _ ≤ |(h : ℝ) - (round ((h : ℝ) / (d : ℝ)) : ℝ) * (d : ℝ)| / (d : ℝ) :=
            div_le_div_of_nonneg_right hnum hdposR.le
    exact pow_le_pow_left₀ (by positivity) hdist_ge 2
  have hsum_ge : (BadT.card : ℝ) * (1 / ((16 : ℝ) ^ 12 * (M : ℝ) ^ 4)) ^ 2 ≤
      ∑ A ∈ BadT, (distInt ((h : ℝ) / ((∏ q ∈ A, q : ℕ) : ℝ))) ^ 2 := by
    calc
      (BadT.card : ℝ) * (1 / ((16 : ℝ) ^ 12 * (M : ℝ) ^ 4)) ^ 2
        = ∑ _A ∈ BadT, (1 / ((16 : ℝ) ^ 12 * (M : ℝ) ^ 4)) ^ 2 := by simp
      _ ≤ _ := Finset.sum_le_sum hterm
  have hTcard := choose12_QBlock_ge hM
  have hBad_ge : (T.card : ℝ) / 2 ≤ (BadT.card : ℝ) := by
    have : (T.card : ℝ) ≤ 2 * (BadT.card : ℝ) := by exact_mod_cast hcase
    linarith
  have hstep : ((M : ℝ) ^ 11 / ((48 : ℝ) ^ 12 * ((Nat.factorial 12 : ℕ) : ℝ)) / 2) *
      (1 / ((16 : ℝ) ^ 12 * (M : ℝ) ^ 4)) ^ 2 = c12 * (M : ℝ) ^ 3 := by
    unfold c12
    have hfac0 : ((Nat.factorial 12 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos 12).ne'
    field_simp [hMpos.ne', hfac0]
  have hfinal : c12 * (M : ℝ) ^ 3 ≤ (BadT.card : ℝ) * (1 / ((16 : ℝ) ^ 12 * (M : ℝ) ^ 4)) ^ 2 := by
    rw [← hstep]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  exact hfinal.trans hsum_ge

/-- Double-counting pigeonhole: if more than half of 12-subsets of `Qi` are in `GoodT`,
    there is an 11-subset `B₀` extended to `GoodT` by `> (|Qi| - 11) / 2` elements. -/
lemma exists_heavy_eleven_subset {Qi : Finset ℕ} {GoodT : Finset (Finset ℕ)}
    (hGood_sub : GoodT ⊆ Qi.powersetCard 12)
    (hGood_big : (Qi.powersetCard 12).card < 2 * GoodT.card) :
    ∃ B₀ ∈ Qi.powersetCard 11,
      Qi.card - 11 < 2 * ((Qi \ B₀).filter (fun q => insert q B₀ ∈ GoodT)).card := by
  let G_of : Finset ℕ → Finset ℕ := fun B => (Qi \ B).filter (fun q => insert q B ∈ GoodT)
  have hdouble : ∑ B ∈ Qi.powersetCard 11, (G_of B).card = 12 * GoodT.card := by
    let Pairs1 := (Qi.powersetCard 11).biUnion (fun B => (G_of B).image (fun q => (B, q)))
    let Pairs2 := GoodT.biUnion (fun A => A.image (fun q => (A.erase q, q)))
    have hPeq : Pairs1 = Pairs2 := by
      ext ⟨B, q⟩
      simp only [Pairs1, Pairs2, mem_biUnion, mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨B', hB', q', hq', rfl, rfl⟩
        have hq'f := mem_filter.mp hq'
        have hq's := mem_sdiff.mp hq'f.1
        refine ⟨insert q' B', hq'f.2, q', mem_insert_self q' B', Finset.erase_insert hq's.2, rfl⟩
      · rintro ⟨A, hA, q', hq'A, rfl, rfl⟩
        obtain ⟨hAQi, hAcard⟩ := mem_powersetCard.mp (hGood_sub hA)
        refine ⟨A.erase q', mem_powersetCard.mpr ⟨(erase_subset q' A).trans hAQi, ?_⟩, q', ?_, rfl, rfl⟩
        · rw [Finset.card_erase_of_mem hq'A, hAcard]
        · refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨hAQi hq'A, notMem_erase q' A⟩, ?_⟩
          rwa [Finset.insert_erase hq'A]
    have hcard1 : Pairs1.card = ∑ B ∈ Qi.powersetCard 11, (G_of B).card := by
      dsimp [Pairs1]
      rw [Finset.card_biUnion]
      · apply Finset.sum_congr rfl
        intro B _
        rw [Finset.card_image_of_injective _ (fun x y h => (Prod.mk.inj h).2)]
      · intro B₁ _ B₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        obtain ⟨q₁, _, rfl⟩ := mem_image.mp hp1
        obtain ⟨q₂, _, heq⟩ := mem_image.mp hp2
        exact hne (Prod.mk.inj heq).1.symm
    have hcard2 : Pairs2.card = 12 * GoodT.card := by
      dsimp [Pairs2]
      rw [Finset.card_biUnion]
      · calc
          ∑ A ∈ GoodT, (A.image (fun q => (A.erase q, q))).card
            = ∑ A ∈ GoodT, A.card := by
              apply Finset.sum_congr rfl
              intro A _
              rw [Finset.card_image_of_injective _ (fun x y h => (Prod.mk.inj h).2)]
          _ = ∑ _A ∈ GoodT, 12 := by
              apply Finset.sum_congr rfl
              intro A hA
              exact (mem_powersetCard.mp (hGood_sub hA)).2
          _ = 12 * GoodT.card := by simp [mul_comm]
      · intro A₁ _ A₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        obtain ⟨q₁, hq₁, rfl⟩ := mem_image.mp hp1
        obtain ⟨q₂, hq₂, heq⟩ := mem_image.mp hp2
        have hqeq : q₂ = q₁ := (Prod.mk.inj heq).2
        have herase : A₂.erase q₂ = A₁.erase q₁ := (Prod.mk.inj heq).1
        apply hne
        rw [hqeq] at herase
        rw [← Finset.insert_erase hq₁, ← Finset.insert_erase hq₂, hqeq, herase]
    rw [← hcard1, hPeq, hcard2]
  have hchoose_id : (Qi.card - 11) * (Qi.powersetCard 11).card = 12 * (Qi.powersetCard 12).card := by
    rw [Finset.card_powersetCard, Finset.card_powersetCard]
    have h := Nat.choose_succ_right_eq Qi.card 11
    linarith
  by_contra hall
  push Not at hall
  have hsum_le : 2 * ∑ B ∈ Qi.powersetCard 11, (G_of B).card ≤
      (Qi.card - 11) * (Qi.powersetCard 11).card := by
    rw [Finset.mul_sum]
    calc
      ∑ B ∈ Qi.powersetCard 11, 2 * (G_of B).card
        ≤ ∑ _B ∈ Qi.powersetCard 11, (Qi.card - 11) := Finset.sum_le_sum hall
      _ = (Qi.card - 11) * (Qi.powersetCard 11).card := by simp [mul_comm]
  omega

/-- Case 2 of the scale `i` dichotomy: more than half of 12-subsets of `QBlock N i` are good. -/
lemma scale_dichotomy_case2 {N i : ℕ} (hi : i < N) (hM : chebThreshold ≤ blockScale N i)
    {h : ℤ} {GoodT : Finset (Finset ℕ)}
    (hfar : ∀ k : ℤ, ((yScale N i : ℝ)) ^ 10 < |(h : ℝ) - (k : ℝ) * (RPrefix N i : ℝ)|)
    (hGood_sub : GoodT ⊆ (QBlock N i).powersetCard 12)
    (hGood_prop : ∀ A ∈ GoodT,
      |(h : ℝ) - (round ((h : ℝ) / ((∏ q ∈ A, q : ℕ) : ℝ)) : ℝ) * ((∏ q ∈ A, q : ℕ) : ℝ)| ≤
        ((yScale N i : ℝ)) ^ 10)
    (hGood_big : ((QBlock N i).powersetCard 12).card < 2 * GoodT.card) :
    ∃ S : Finset ℕ, S ⊆ DSet N ∧
      c12 * (blockScale N i : ℝ) ^ 3 ≤ ∑ d ∈ S, (distInt ((h : ℝ) / (d : ℝ))) ^ 2 := by
  let M : ℕ := blockScale N i
  let y : ℕ := yScale N i
  let Qi : Finset ℕ := QBlock N i
  have hN1 : 1 ≤ N := by omega
  have hM1 : 1 ≤ M := by unfold chebThreshold at hM; omega
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hy_eq : (y : ℝ) = (M : ℝ) ^ 2 := by unfold y yScale M; push_cast; rfl
  have hy_ge4 : 4 ≤ y := by dsimp [y]; unfold yScale; unfold chebThreshold at hM; nlinarith
  have hQi_sub_Q : Qi ⊆ QSet N := (QBlock_subset_QPrefix N i).trans (QPrefix_subset_QSet hi)
  have hQi1000 : 1000 ≤ Qi.card := card_QBlock_ge_1000 hM
  have hQi_rpow : (M : ℝ) ^ ((11 : ℝ) / 12) / 24 ≤ (Qi.card : ℝ) := card_QBlock_ge_rpow hM
  obtain ⟨B₀, hB₀mem, hG₀big⟩ := exists_heavy_eleven_subset hGood_sub hGood_big
  obtain ⟨hB₀sub, hB₀card⟩ := mem_powersetCard.mp hB₀mem
  let G₀ : Finset ℕ := (Qi \ B₀).filter (fun q => insert q B₀ ∈ GoodT)
  change Qi.card - 11 < 2 * G₀.card at hG₀big
  have hG₀sub : G₀ ⊆ Qi := fun q hq => (mem_sdiff.mp (mem_filter.mp hq).1).1
  have hG₀card3 : Qi.card ≤ 3 * G₀.card := by omega
  have hG₀ge22 : 22 ≤ G₀.card := by omega
  obtain ⟨q₀, hq₀⟩ := Finset.card_pos.mp (by omega : 0 < G₀.card)
  let P : ℕ := ∏ q ∈ B₀, q
  have hP_gt : y ^ 11 < P := by
    have h1 : ∀ q ∈ B₀, y + 1 ≤ q := by
      intro q hq
      obtain ⟨p, _, hpM, _, rfl⟩ := mem_QBlock_iff.mp (hB₀sub hq)
      dsimp [y]; unfold yScale
      exact Nat.pow_lt_pow_left hpM (by norm_num)
    have h3 : (y + 1) ^ 11 ≤ P := by
      calc
        (y + 1) ^ 11 = ∏ _q ∈ B₀, (y + 1) := by rw [Finset.prod_const, hB₀card]
        _ ≤ ∏ q ∈ B₀, q := Finset.prod_le_prod' h1
    have h4 : y ^ 11 < (y + 1) ^ 11 := Nat.pow_lt_pow_left (by omega) (by norm_num)
    omega
  let M_of : ℕ → ℤ := fun q => round ((h : ℝ) / ((q * P : ℕ) : ℝ)) * ((q * P : ℕ) : ℤ)
  have hM_close : ∀ q ∈ G₀, |(h : ℝ) - (M_of q : ℝ)| ≤ (y : ℝ) ^ 10 := by
    intro q hq
    have hgood := hGood_prop (insert q B₀) (mem_filter.mp hq).2
    have hqnotB : q ∉ B₀ := (mem_sdiff.mp (mem_filter.mp hq).1).2
    have hprod : ∏ x ∈ insert q B₀, x = q * P := Finset.prod_insert hqnotB
    rw [hprod] at hgood
    dsimp only [M_of]
    rw [Int.cast_mul, Int.cast_natCast]
    exact hgood
  let M_int : ℤ := M_of q₀
  have hM_eq : ∀ q ∈ G₀, M_of q = M_int := by
    intro q hq
    have hclose1 := hM_close q hq
    have hclose0 := hM_close q₀ hq₀
    have hdiffR : |(M_of q : ℝ) - (M_int : ℝ)| ≤ 2 * (y : ℝ) ^ 10 := by
      have : (M_of q : ℝ) - (M_int : ℝ) = -((h : ℝ) - (M_of q : ℝ)) + ((h : ℝ) - (M_int : ℝ)) := by ring
      calc
        |(M_of q : ℝ) - (M_int : ℝ)|
          ≤ |-((h : ℝ) - (M_of q : ℝ))| + |(h : ℝ) - (M_int : ℝ)| := by rw [this]; exact abs_add_le _ _
        _ = |(h : ℝ) - (M_of q : ℝ)| + |(h : ℝ) - (M_int : ℝ)| := by rw [abs_neg]
        _ ≤ (y : ℝ) ^ 10 + (y : ℝ) ^ 10 := add_le_add hclose1 hclose0
        _ = 2 * (y : ℝ) ^ 10 := by ring
    have hPdvd : (P : ℤ) ∣ (M_of q - M_int) := by
      have h1 : (P : ℤ) ∣ M_of q :=
        dvd_mul_of_dvd_right (by exact_mod_cast dvd_mul_left P q) _
      have h2 : (P : ℤ) ∣ M_int :=
        dvd_mul_of_dvd_right (by exact_mod_cast dvd_mul_left P q₀) _
      exact dvd_sub h1 h2
    have hdiff_lt : |(M_of q - M_int : ℤ)| < (P : ℤ) := by
      have hltR : ((|(M_of q - M_int : ℤ)| : ℤ) : ℝ) < (P : ℝ) := by
        have h2y : 2 * (y : ℝ) ^ 10 < (y : ℝ) ^ 11 := by
          rw [pow_succ]
          have : (4 : ℝ) ≤ y := by exact_mod_cast hy_ge4
          have : (0 : ℝ) < (y : ℝ) ^ 10 := by positivity
          nlinarith
        have hP_gtR : (y : ℝ) ^ 11 < (P : ℝ) := by exact_mod_cast hP_gt
        have hcast : ((|(M_of q - M_int : ℤ)| : ℤ) : ℝ) = |(M_of q : ℝ) - (M_int : ℝ)| := by
          push_cast; rfl
        linarith
      exact_mod_cast hltR
    obtain ⟨c, hc⟩ := hPdvd
    have habs : |c| * (P : ℤ) < (P : ℤ) := by
      rw [hc, abs_mul, abs_of_nonneg (Int.natCast_nonneg P), mul_comm] at hdiff_lt
      exact hdiff_lt
    have hPpos : (0 : ℤ) < P := by exact_mod_cast (by omega : 0 < P)
    have hc0 : c = 0 := abs_eq_zero.mp (by nlinarith [abs_nonneg c])
    have : M_of q - M_int = 0 := by rw [hc, hc0, mul_zero]
    omega
  have hG₀_dvd : ∀ q ∈ G₀, (q : ℤ) ∣ M_int := by
    intro q hq
    rw [← hM_eq q hq]
    exact dvd_mul_of_dvd_right (by exact_mod_cast dvd_mul_right q P) _
  have hR_not_dvd : ¬ (RPrefix N i : ℤ) ∣ M_int := by
    intro ⟨k, hk⟩
    have h1 := hfar k
    have h2 := hM_close q₀ hq₀
    change |(h : ℝ) - (M_int : ℝ)| ≤ (y : ℝ) ^ 10 at h2
    have hMeq : (M_int : ℝ) = (k : ℝ) * (RPrefix N i : ℝ) := by
      have : M_int = k * (RPrefix N i : ℤ) := by rw [hk]; ring
      exact_mod_cast this
    rw [hMeq] at h2
    linarith
  have hex_qstar : ∃ q_star ∈ QPrefix N i, ¬ (q_star : ℤ) ∣ M_int := by
    by_contra hall
    push Not at hall
    apply hR_not_dvd
    rw [Int.natCast_dvd]
    apply nat_prod_dvd_of_pairwise_coprime
    · intro a ha b hb hne
      exact QSet_pairwise_coprime N a (QPrefix_subset_QSet hi ha) b (QPrefix_subset_QSet hi hb) hne
    · intro a ha
      exact Int.natCast_dvd.mp (hall a ha)
  obtain ⟨q_star, hqstar_mem, hqstar_ndvd⟩ := hex_qstar
  have hqstar_notG₀ : q_star ∉ G₀ := fun h => hqstar_ndvd (hG₀_dvd q_star h)
  have hqstar_pos : 0 < q_star := QSet_pos (QPrefix_subset_QSet hi hqstar_mem)
  have hqstar_le : q_star ≤ 16 * y := by
    obtain ⟨p, _, _, hp4M, rfl⟩ := mem_QPrefix_iff.mp hqstar_mem
    have : p ^ 2 ≤ (4 * M) ^ 2 := Nat.pow_le_pow_left hp4M 2
    have : (4 * M) ^ 2 = 16 * y := by unfold y yScale M; ring
    omega
  let S : Finset ℕ := (G₀.powersetCard 11).image (fun A => q_star * ∏ q ∈ A, q)
  have hSsub : S ⊆ DSet N := by
    intro d hd
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hd
    obtain ⟨hAG₀, _⟩ := mem_powersetCard.mp hA
    have hqnotA : q_star ∉ A := fun h => hqstar_notG₀ (hAG₀ h)
    have hprod : q_star * ∏ q ∈ A, q = ∏ q ∈ insert q_star A, q :=
      (Finset.prod_insert (f := fun q : ℕ => q) hqnotA).symm
    rw [hprod]
    exact mem_DSet_of_nonempty hN1
      (Finset.insert_subset (QPrefix_subset_QSet hi hqstar_mem) ((hAG₀.trans hG₀sub).trans hQi_sub_Q))
      (Finset.insert_nonempty _ _)
  have hinj : Set.InjOn (fun A : Finset ℕ => q_star * ∏ q ∈ A, q) (G₀.powersetCard 11) := by
    intro A hA B hB heq
    dsimp only at heq
    have hprod_eq : ∏ q ∈ A, q = ∏ q ∈ B, q := Nat.eq_of_mul_eq_mul_left hqstar_pos heq
    exact prod_QSet_inj N
      (mem_powerset.mpr (((mem_powersetCard.mp hA).1.trans hG₀sub).trans hQi_sub_Q))
      (mem_powerset.mpr (((mem_powersetCard.mp hB).1.trans hG₀sub).trans hQi_sub_Q)) hprod_eq
  refine ⟨S, hSsub, ?_⟩
  dsimp [S]
  rw [Finset.sum_image hinj]
  have hterm2 : ∀ A ∈ G₀.powersetCard 11, (1 / (32 * (M : ℝ) ^ 2)) ^ 2 ≤
      (distInt ((h : ℝ) / ((q_star * ∏ q ∈ A, q : ℕ) : ℝ))) ^ 2 := by
    intro A hA
    obtain ⟨hAG₀, hAcard⟩ := mem_powersetCard.mp hA
    let PA : ℕ := ∏ q ∈ A, q
    have hPA_pos : 0 < PA :=
      Finset.prod_pos (fun q hq => QSet_pos (hQi_sub_Q (hG₀sub (hAG₀ hq))))
    have hPA_ge : y ^ 11 ≤ PA := by
      have h1 : ∀ q ∈ A, y ≤ q := by
        intro q hq
        obtain ⟨p, _, hpM, _, rfl⟩ := mem_QBlock_iff.mp (hG₀sub (hAG₀ hq))
        dsimp [y]; unfold yScale
        exact Nat.pow_le_pow_left hpM.le 2
      calc
        y ^ 11 = ∏ _q ∈ A, y := by rw [Finset.prod_const, hAcard]
        _ ≤ ∏ q ∈ A, q := Finset.prod_le_prod' h1
    have hPA_dvd : (PA : ℤ) ∣ M_int := by
      rw [Int.natCast_dvd]
      apply nat_prod_dvd_of_pairwise_coprime
      · intro a ha b hb hne
        exact QSet_pairwise_coprime N a (hQi_sub_Q (hG₀sub (hAG₀ ha)))
          b (hQi_sub_Q (hG₀sub (hAG₀ hb))) hne
      · intro a ha
        exact Int.natCast_dvd.mp (hG₀_dvd a (hAG₀ ha))
    obtain ⟨c, hc⟩ := hPA_dvd
    have hqstar_ndvd_c : ¬ (q_star : ℤ) ∣ c := by
      intro hd
      apply hqstar_ndvd
      rw [hc]
      exact dvd_mul_of_dvd_right hd _
    have hdistM : 1 / (q_star : ℝ) ≤ distInt ((M_int : ℝ) / ((q_star * PA : ℕ) : ℝ)) := by
      have heq : (M_int : ℝ) / ((q_star * PA : ℕ) : ℝ) = (c : ℝ) / (q_star : ℝ) := by
        have hMcast : (M_int : ℝ) = (PA : ℝ) * (c : ℝ) := by exact_mod_cast hc
        have hPA0 : (PA : ℝ) ≠ 0 := by positivity
        have hq0 : (q_star : ℝ) ≠ 0 := by positivity
        rw [hMcast]; push_cast; field_simp [hPA0, hq0]
      rw [heq]
      exact distInt_div_ge_of_not_dvd hqstar_pos hqstar_ndvd_c
    have hpert : |(M_int : ℝ) / ((q_star * PA : ℕ) : ℝ) - (h : ℝ) / ((q_star * PA : ℕ) : ℝ)| ≤
        1 / (2 * (q_star : ℝ)) := by
      have hdposR : (0 : ℝ) < (q_star * PA : ℕ) := by positivity
      rw [← sub_div, abs_div, abs_of_pos hdposR, abs_sub_comm]
      have hclose := hM_close q₀ hq₀
      change |(h : ℝ) - (M_int : ℝ)| ≤ (y : ℝ) ^ 10 at hclose
      have hPA_geR : (y : ℝ) ^ 11 ≤ (PA : ℝ) := by exact_mod_cast hPA_ge
      have hy2 : (2 : ℝ) ≤ (y : ℝ) := by exact_mod_cast (by omega : 2 ≤ y)
      have hqposR : (0 : ℝ) < q_star := by exact_mod_cast hqstar_pos
      calc
        |(h : ℝ) - (M_int : ℝ)| / ((q_star * PA : ℕ) : ℝ)
          ≤ (y : ℝ) ^ 10 / ((q_star : ℝ) * (y : ℝ) ^ 11) := by
            push_cast
            exact div_le_div₀ (by positivity) hclose (by positivity)
              (mul_le_mul_of_nonneg_left hPA_geR hqposR.le)
        _ = 1 / ((q_star : ℝ) * (y : ℝ)) := by
            rw [pow_succ]; field_simp [hqposR.ne', show (y : ℝ) ≠ 0 by positivity]
        _ ≤ 1 / (2 * (q_star : ℝ)) := by
            apply one_div_le_one_div_of_le (by positivity); nlinarith
    have hdist_h : 1 / (32 * (M : ℝ) ^ 2) ≤ distInt ((h : ℝ) / ((q_star * PA : ℕ) : ℝ)) := by
      have htri := distInt_sub_le ((M_int : ℝ) / ((q_star * PA : ℕ) : ℝ))
        ((h : ℝ) / ((q_star * PA : ℕ) : ℝ))
      have hqleR : (q_star : ℝ) ≤ 16 * (M : ℝ) ^ 2 := by rw [← hy_eq]; exact_mod_cast hqstar_le
      have hhalf : 1 / (32 * (M : ℝ) ^ 2) ≤ 1 / (2 * (q_star : ℝ)) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      have hqposR : (0 : ℝ) < q_star := by exact_mod_cast hqstar_pos
      have h12 : 1 / (q_star : ℝ) - 1 / (2 * (q_star : ℝ)) = 1 / (2 * (q_star : ℝ)) := by
        field_simp [hqposR.ne']; ring
      linarith
    exact pow_le_pow_left₀ (by positivity) hdist_h 2
  have hsum2 : ((G₀.powersetCard 11).card : ℝ) * (1 / (32 * (M : ℝ) ^ 2)) ^ 2 ≤
      ∑ A ∈ G₀.powersetCard 11, (distInt ((h : ℝ) / ((q_star * ∏ q ∈ A, q : ℕ) : ℝ))) ^ 2 := by
    calc
      ((G₀.powersetCard 11).card : ℝ) * (1 / (32 * (M : ℝ) ^ 2)) ^ 2
        = ∑ _A ∈ G₀.powersetCard 11, (1 / (32 * (M : ℝ) ^ 2)) ^ 2 := by simp
      _ ≤ _ := Finset.sum_le_sum hterm2
  have hchoose11 : (M : ℝ) ^ 10 / ((144 : ℝ) ^ 11 * ((Nat.factorial 11 : ℕ) : ℝ)) ≤
      ((G₀.powersetCard 11).card : ℝ) := by
    rw [Finset.card_powersetCard]
    have h1 := choose_ge_pow_div_factorial (n := G₀.card) (t := 11) (by omega)
    have hG₀_rpow : (M : ℝ) ^ ((11 : ℝ) / 12) / 72 ≤ (G₀.card : ℝ) := by
      have h3 : (Qi.card : ℝ) ≤ 3 * (G₀.card : ℝ) := by exact_mod_cast hG₀card3
      linarith
    have hpow : ((M : ℝ) ^ ((11 : ℝ) / 12) / 144) ^ 11 ≤ ((G₀.card : ℝ) / 2) ^ 11 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 11
    have hM10 : (M : ℝ) ^ (10 : ℕ) ≤ ((M : ℝ) ^ ((11 : ℝ) / 12)) ^ (11 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hMpos.le]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hM1) (by norm_num)
    have hfac11pos : (0 : ℝ) < (Nat.factorial 11 : ℕ) := by exact_mod_cast Nat.factorial_pos 11
    have hstep1 : (M : ℝ) ^ 10 / ((144 : ℝ) ^ 11 * ((Nat.factorial 11 : ℕ) : ℝ)) ≤
        ((M : ℝ) ^ ((11 : ℝ) / 12) / 144) ^ 11 / ((Nat.factorial 11 : ℕ) : ℝ) := by
      rw [div_pow, div_div]
      exact div_le_div_of_nonneg_right hM10 (by positivity)
    exact hstep1.trans ((div_le_div_of_nonneg_right hpow hfac11pos.le).trans h1)
  have hconst : c12 ≤ 1 / ((144 : ℝ) ^ 11 * ((Nat.factorial 11 : ℕ) : ℝ) * 1024) := by
    unfold c12
    apply one_div_le_one_div_of_le
    · have : (0 : ℝ) < (Nat.factorial 11 : ℕ) := by exact_mod_cast Nat.factorial_pos 11
      positivity
    · norm_num [Nat.factorial]
  have hM36 : (M : ℝ) ^ 3 ≤ (M : ℝ) ^ 6 :=
    pow_le_pow_right₀ (by exact_mod_cast hM1) (by norm_num)
  have hsimp : (M : ℝ) ^ 10 / ((144 : ℝ) ^ 11 * ((Nat.factorial 11 : ℕ) : ℝ)) *
      (1 / (32 * (M : ℝ) ^ 2)) ^ 2 =
      (1 / ((144 : ℝ) ^ 11 * ((Nat.factorial 11 : ℕ) : ℝ) * 1024)) * (M : ℝ) ^ 6 := by
    have hfac0 : ((Nat.factorial 11 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos 11).ne'
    field_simp [hMpos.ne', hfac0]; ring
  have hfinal2 : c12 * (M : ℝ) ^ 3 ≤
      ((G₀.powersetCard 11).card : ℝ) * (1 / (32 * (M : ℝ) ^ 2)) ^ 2 := by
    calc
      c12 * (M : ℝ) ^ 3 ≤ (1 / ((144 : ℝ) ^ 11 * ((Nat.factorial 11 : ℕ) : ℝ) * 1024)) * (M : ℝ) ^ 6 :=
        mul_le_mul hconst hM36 (by positivity) (by positivity)
      _ = _ := hsimp.symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hchoose11 (by positivity)
  exact hfinal2.trans hsum2

/-- Scale `i` dichotomy: if `h` is not within `y_i^10` of any multiple of `R_i`, then
    there is `S ⊆ DSet N` with `∑_{d ∈ S} distInt(h/d)^2 ≥ c12 * M_i^3`. -/
lemma scale_dichotomy_sum_ge {N i : ℕ} (hi : i < N) (hM : chebThreshold ≤ blockScale N i)
    {h : ℤ} (hfar : ∀ k : ℤ, ((yScale N i : ℝ)) ^ 10 < |(h : ℝ) - (k : ℝ) * (RPrefix N i : ℝ)|) :
    ∃ S : Finset ℕ, S ⊆ DSet N ∧
      c12 * (blockScale N i : ℝ) ^ 3 ≤ ∑ d ∈ S, (distInt ((h : ℝ) / (d : ℝ))) ^ 2 := by
  let T := (QBlock N i).powersetCard 12
  let P : Finset ℕ → Prop := fun A =>
    ((yScale N i : ℝ)) ^ 10 <
      |(h : ℝ) - (round ((h : ℝ) / ((∏ q ∈ A, q : ℕ) : ℝ)) : ℝ) * ((∏ q ∈ A, q : ℕ) : ℝ)|
  let : DecidablePred P := Classical.decPred P
  let BadT := T.filter P
  let GoodT := T.filter (fun A => ¬ P A)
  by_cases hcase : T.card ≤ 2 * BadT.card
  · exact scale_dichotomy_case1 hi hM (filter_subset P T) (fun _ hA => (mem_filter.mp hA).2) hcase
  · push Not at hcase
    have hsplit : BadT.card + GoodT.card = T.card := Finset.card_filter_add_card_filter_not P
    have hGood_big : ((QBlock N i).powersetCard 12).card < 2 * GoodT.card := by
      change T.card < 2 * GoodT.card
      omega
    refine scale_dichotomy_case2 hi hM hfar (GoodT := GoodT) (filter_subset _ T) ?_ hGood_big
    intro A hA
    have hnotP : ¬ P A := (mem_filter.mp hA).2
    change ¬ (((yScale N i : ℝ)) ^ 10 < _) at hnotP
    linarith

/-- Overlap inequality: `(y_{i+1})^10 ≤ RPrefix N i / 2` for `M_i ≥ chebThreshold`. -/
lemma yScale_succ_pow_ten_le_half_RPrefix {N i : ℕ} (hM : chebThreshold ≤ blockScale N i) :
    ((yScale N (i + 1) : ℝ)) ^ 10 ≤ (RPrefix N i : ℝ) / 2 := by
  let M : ℕ := blockScale N i
  have hR : Real.exp (2 * (M : ℝ)) ≤ (RPrefix N i : ℝ) := exp_le_RPrefix hM
  have hy_eq : (yScale N (i + 1) : ℝ) = 16 * (M : ℝ) ^ 2 := by
    unfold yScale M blockScale
    rw [pow_succ]; push_cast; ring
  rw [hy_eq]
  have h25 := Real.pow_div_factorial_le_exp (x := 2 * (M : ℝ)) (by positivity) 25
  have hM5 : 2 * (16 : ℝ) ^ 10 * ((Nat.factorial 25 : ℕ) : ℝ) / (2 : ℝ) ^ 25 ≤ (M : ℝ) ^ 5 := by
    have hMge : (3 * 10 ^ 8 : ℝ) ≤ (M : ℝ) := by
      have : 3 * 10 ^ 8 ≤ M := by unfold chebThreshold at hM; omega
      exact_mod_cast this
    have hpow5 : (3 * 10 ^ 8 : ℝ) ^ 5 ≤ (M : ℝ) ^ 5 := pow_le_pow_left₀ (by positivity) hMge 5
    norm_num [Nat.factorial] at hpow5 ⊢
    linarith
  have hfac25 : (0 : ℝ) < ((Nat.factorial 25 : ℕ) : ℝ) := by exact_mod_cast Nat.factorial_pos 25
  have hstep : 2 * (16 * (M : ℝ) ^ 2) ^ 10 ≤ (2 * (M : ℝ)) ^ 25 / ((Nat.factorial 25 : ℕ) : ℝ) := by
    rw [le_div_iff₀ hfac25, mul_pow, mul_pow]
    rw [div_le_iff₀ (by positivity)] at hM5
    have h1 := mul_le_mul_of_nonneg_left hM5 (by positivity : (0 : ℝ) ≤ (M : ℝ) ^ 20)
    have heq1 : (M : ℝ) ^ 20 * (2 * (16 : ℝ) ^ 10 * ((Nat.factorial 25 : ℕ) : ℝ)) =
        2 * ((16 : ℝ) ^ 10 * ((M : ℝ) ^ 2) ^ 10) * ((Nat.factorial 25 : ℕ) : ℝ) := by ring
    have heq2 : (M : ℝ) ^ 20 * ((M : ℝ) ^ 5 * (2 : ℝ) ^ 25) = (2 : ℝ) ^ 25 * (M : ℝ) ^ 25 := by ring
    linarith
  linarith

/-- Last-scale near-multiple lemma: at `i = N - 1`, if `h` is within `y^10` of `k * RFull N`,
    and `y^10 < |h| ≤ mVal N / 2`, we still get `∑_{d ∈ S} distInt(h/d)^2 ≥ c12 * M_{N-1}^3`. -/
lemma last_scale_near_mult_sum_ge {N : ℕ} (hN : chebThreshold ≤ N)
    {h k : ℤ} (hbig : ((yScale N (N - 1) : ℝ)) ^ 10 < |(h : ℝ)|)
    (hle : |(h : ℝ)| ≤ (mVal N : ℝ) / 2)
    (hnear : |(h : ℝ) - (k : ℝ) * (RFull N : ℝ)| ≤ ((yScale N (N - 1) : ℝ)) ^ 10) :
    ∃ S : Finset ℕ, S ⊆ DSet N ∧
      c12 * (blockScale N (N - 1) : ℝ) ^ 3 ≤ ∑ d ∈ S, (distInt ((h : ℝ) / (d : ℝ))) ^ 2 := by
  let M : ℕ := blockScale N (N - 1)
  let y : ℕ := yScale N (N - 1)
  let Qi : Finset ℕ := QBlock N (N - 1)
  have hN4 : 4 ≤ N := by unfold chebThreshold at hN; omega
  have hMge : chebThreshold ≤ M := hN.trans (blockScale_ge N (N - 1))
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (by unfold chebThreshold at hMge; omega : 0 < M)
  have hy_eq : (y : ℝ) = (M : ℝ) ^ 2 := by unfold y yScale M; push_cast; rfl
  have hy2 : 2 ≤ y := by dsimp [y]; unfold yScale; dsimp [M] at hMge; unfold chebThreshold at hMge; nlinarith
  have hQi_sub_Q : Qi ⊆ QSet N :=
    (QBlock_subset_QPrefix N (N - 1)).trans (QPrefix_subset_QSet (by omega))
  have hy10_lt_R : (y : ℝ) ^ 10 < (RFull N : ℝ) / 2 := by
    rw [RFull_eq_RPrefix_last (by omega)]
    have hlt : (y : ℝ) < (yScale N ((N - 1) + 1) : ℝ) := by
      dsimp [y]; unfold yScale blockScale
      rw [pow_succ 4 (N - 1)]; push_cast
      have : (0 : ℝ) < (N : ℝ) * (4 : ℝ) ^ (N - 1) := by positivity
      nlinarith
    exact (pow_lt_pow_left₀ hlt (by positivity) (by norm_num)).trans_le
      (yScale_succ_pow_ten_le_half_RPrefix hMge)
  have hk_ne0 : k ≠ 0 := by
    intro hk0; subst hk0
    simp only [Int.cast_zero, zero_mul, sub_zero] at hnear
    linarith
  have hk_lt_mB : |(k : ℝ)| < (mB N : ℝ) := by
    have hRpos : (0 : ℝ) < RFull N := by exact_mod_cast RFull_pos N
    have h1 : |(k : ℝ)| * (RFull N : ℝ) ≤ |(h : ℝ)| + (y : ℝ) ^ 10 := by
      calc
        |(k : ℝ)| * (RFull N : ℝ) = |(k : ℝ) * (RFull N : ℝ)| := by rw [abs_mul, abs_of_pos hRpos]
        _ = |(h : ℝ) - ((h : ℝ) - (k : ℝ) * (RFull N : ℝ))| := by congr 1; ring
        _ ≤ |(h : ℝ)| + |(h : ℝ) - (k : ℝ) * (RFull N : ℝ)| := abs_sub _ _
        _ ≤ |(h : ℝ)| + (y : ℝ) ^ 10 := add_le_add le_rfl hnear
    have hm_eq : (mVal N : ℝ) = (mB N : ℝ) * (RFull N : ℝ) := by unfold mVal; push_cast; rfl
    have hmB4 : (4 : ℝ) ≤ (mB N : ℝ) := by
      have : 4 ≤ mB N := Nat.le_of_dvd (Nat.pos_of_ne_zero (mB_ne_zero N))
        (Finset.dvd_lcm (four_mem_BSet (by omega)))
      exact_mod_cast this
    have h2 : |(k : ℝ)| * (RFull N : ℝ) < (mB N : ℝ) * (RFull N : ℝ) := by
      rw [hm_eq] at hle; nlinarith
    exact lt_of_mul_lt_mul_right h2 hRpos.le
  have hmB_ndvd : ¬ (mB N : ℤ) ∣ k := by
    intro ⟨c, hc⟩
    have hc0 : c ≠ 0 := fun h0 => hk_ne0 (by rw [hc, h0, mul_zero])
    have hc1 : (1 : ℝ) ≤ |(c : ℝ)| := by exact_mod_cast Int.one_le_abs hc0
    have hkeq : |(k : ℝ)| = (mB N : ℝ) * |(c : ℝ)| := by
      have : (k : ℝ) = (mB N : ℝ) * (c : ℝ) := by exact_mod_cast hc
      rw [this, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    have hmBpos : (0 : ℝ) < mB N := by exact_mod_cast Nat.pos_of_ne_zero (mB_ne_zero N)
    nlinarith
  have hex_b : ∃ b ∈ BSet N, ¬ (b : ℤ) ∣ k := by
    by_contra hall
    push Not at hall
    apply hmB_ndvd
    rw [Int.natCast_dvd]
    unfold mB
    exact Finset.lcm_dvd (fun b hb => Int.natCast_dvd.mp (hall b hb))
  obtain ⟨b, hbB, hb_ndvd⟩ := hex_b
  have hb_pos : 0 < b := (mem_BSet_smooth hbB).1
  have hb_le : b ≤ 16 * y := by
    have h1 : b ≤ upperZ N := mem_BSet_le hbB
    have h2 : upperZ N = 16 * y := by
      unfold upperZ; dsimp [y]; unfold yScale
      rw [← four_mul_blockScale_last (by omega)]; ring
    omega
  let T := Qi.powersetCard 12
  let S : Finset ℕ := T.image (fun A => b * ∏ q ∈ A, q)
  have hSsub : S ⊆ DSet N := by
    intro d hd
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hd
    obtain ⟨hAQi, hAcard⟩ := mem_powersetCard.mp hA
    exact mem_DSet_of_mem_BSet_nonempty hbB (hAQi.trans hQi_sub_Q) (Finset.card_pos.mp (by omega))
  have hinj : Set.InjOn (fun A : Finset ℕ => b * ∏ q ∈ A, q) T := by
    intro A hA B hB heq
    dsimp only at heq
    have hpeq : ∏ q ∈ A, q = ∏ q ∈ B, q := Nat.eq_of_mul_eq_mul_left hb_pos heq
    exact prod_QSet_inj N
      (mem_powerset.mpr ((mem_powersetCard.mp hA).1.trans hQi_sub_Q))
      (mem_powerset.mpr ((mem_powersetCard.mp hB).1.trans hQi_sub_Q)) hpeq
  refine ⟨S, hSsub, ?_⟩
  dsimp [S]
  rw [Finset.sum_image hinj]
  have hterm : ∀ A ∈ T, (1 / (32 * (M : ℝ) ^ 2)) ^ 2 ≤
      (distInt ((h : ℝ) / ((b * ∏ q ∈ A, q : ℕ) : ℝ))) ^ 2 := by
    intro A hA
    obtain ⟨hAQi, hAcard⟩ := mem_powersetCard.mp hA
    let PA : ℕ := ∏ q ∈ A, q
    have hPA_pos : 0 < PA := Finset.prod_pos (fun q hq => QSet_pos (hQi_sub_Q (hAQi hq)))
    obtain ⟨R', hR'⟩ := Finset.prod_dvd_prod_of_subset A (QSet N) (fun q => q) (hAQi.trans hQi_sub_Q)
    have hcop_bR : Nat.Coprime b (RFull N) :=
      BSet_DivQ_coprime hbB (mem_image.mpr ⟨QSet N, mem_powerset.mpr subset_rfl, rfl⟩)
    have hcop_bR' : Nat.Coprime b R' :=
      hcop_bR.coprime_dvd_right ⟨PA, by change ∏ q ∈ QSet N, q = R' * PA; rw [hR']; ring⟩
    have hb_ndvd_kR' : ¬ (b : ℤ) ∣ (k * (R' : ℤ)) := by
      intro hdvd
      apply hb_ndvd
      rw [Int.natCast_dvd] at hdvd ⊢
      rw [Int.natAbs_mul, Int.natAbs_natCast] at hdvd
      exact hcop_bR'.dvd_of_dvd_mul_right hdvd
    have hdistM : 1 / (b : ℝ) ≤ distInt (((k : ℝ) * (RFull N : ℝ)) / ((b * PA : ℕ) : ℝ)) := by
      have heq : ((k : ℝ) * (RFull N : ℝ)) / ((b * PA : ℕ) : ℝ) =
          (((k * (R' : ℤ) : ℤ) : ℝ)) / (b : ℝ) := by
        have hRcast : (RFull N : ℝ) = (PA : ℝ) * (R' : ℝ) := by exact_mod_cast hR'
        have hPA0 : (PA : ℝ) ≠ 0 := by positivity
        have hb0 : (b : ℝ) ≠ 0 := by positivity
        rw [hRcast]; push_cast; field_simp [hPA0, hb0]
      rw [heq]
      exact distInt_div_ge_of_not_dvd hb_pos hb_ndvd_kR'
    have hPA_ge : y ^ 12 ≤ PA := by
      have h1 : ∀ q ∈ A, y ≤ q := by
        intro q hq
        obtain ⟨p, _, hpM, _, rfl⟩ := mem_QBlock_iff.mp (hAQi hq)
        dsimp [y]; unfold yScale
        exact Nat.pow_le_pow_left hpM.le 2
      calc
        y ^ 12 = ∏ _q ∈ A, y := by rw [Finset.prod_const, hAcard]
        _ ≤ ∏ q ∈ A, q := Finset.prod_le_prod' h1
    have hpert : |((k : ℝ) * (RFull N : ℝ)) / ((b * PA : ℕ) : ℝ) - (h : ℝ) / ((b * PA : ℕ) : ℝ)| ≤
        1 / (2 * (b : ℝ)) := by
      have hdposR : (0 : ℝ) < (b * PA : ℕ) := by positivity
      rw [← sub_div, abs_div, abs_of_pos hdposR, abs_sub_comm]
      have hPA_geR : (y : ℝ) ^ 12 ≤ (PA : ℝ) := by exact_mod_cast hPA_ge
      have hy2R : (2 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy2
      have hbposR : (0 : ℝ) < b := by exact_mod_cast hb_pos
      calc
        |(h : ℝ) - (k : ℝ) * (RFull N : ℝ)| / ((b * PA : ℕ) : ℝ)
          ≤ (y : ℝ) ^ 10 / ((b : ℝ) * (y : ℝ) ^ 12) := by
            push_cast
            exact div_le_div₀ (by positivity) hnear (by positivity)
              (mul_le_mul_of_nonneg_left hPA_geR hbposR.le)
        _ = 1 / ((b : ℝ) * (y : ℝ) ^ 2) := by
            rw [show (y : ℝ) ^ 12 = (y : ℝ) ^ 10 * (y : ℝ) ^ 2 by ring]
            field_simp [hbposR.ne', show (y : ℝ) ≠ 0 by positivity]
        _ ≤ 1 / (2 * (b : ℝ)) := by
            have hy2sq : (2 : ℝ) ≤ (y : ℝ) ^ 2 := by nlinarith
            apply one_div_le_one_div_of_le (by positivity); nlinarith
    have hdist_h : 1 / (32 * (M : ℝ) ^ 2) ≤ distInt ((h : ℝ) / ((b * PA : ℕ) : ℝ)) := by
      have htri := distInt_sub_le (((k : ℝ) * (RFull N : ℝ)) / ((b * PA : ℕ) : ℝ))
        ((h : ℝ) / ((b * PA : ℕ) : ℝ))
      have hbleR : (b : ℝ) ≤ 16 * (M : ℝ) ^ 2 := by rw [← hy_eq]; exact_mod_cast hb_le
      have hhalf : 1 / (32 * (M : ℝ) ^ 2) ≤ 1 / (2 * (b : ℝ)) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      have hbposR : (0 : ℝ) < b := by exact_mod_cast hb_pos
      have h12 : 1 / (b : ℝ) - 1 / (2 * (b : ℝ)) = 1 / (2 * (b : ℝ)) := by
        field_simp [hbposR.ne']; ring
      linarith
    exact pow_le_pow_left₀ (by positivity) hdist_h 2
  have hsum_ge : (T.card : ℝ) * (1 / (32 * (M : ℝ) ^ 2)) ^ 2 ≤
      ∑ A ∈ T, (distInt ((h : ℝ) / ((b * ∏ q ∈ A, q : ℕ) : ℝ))) ^ 2 := by
    calc
      (T.card : ℝ) * (1 / (32 * (M : ℝ) ^ 2)) ^ 2 = ∑ _A ∈ T, (1 / (32 * (M : ℝ) ^ 2)) ^ 2 := by simp
      _ ≤ _ := Finset.sum_le_sum hterm
  have hTcard := choose12_QBlock_ge hMge
  have hM1R : (1 : ℝ) ≤ M := by exact_mod_cast (by unfold chebThreshold at hMge; omega : 1 ≤ M)
  have hM37 : (M : ℝ) ^ 3 ≤ (M : ℝ) ^ 7 := pow_le_pow_right₀ hM1R (by norm_num)
  have hconst : c12 ≤ 1 / ((48 : ℝ) ^ 12 * ((Nat.factorial 12 : ℕ) : ℝ) * 1024) := by
    unfold c12
    apply one_div_le_one_div_of_le
    · have : (0 : ℝ) < (Nat.factorial 12 : ℕ) := by exact_mod_cast Nat.factorial_pos 12
      positivity
    · norm_num [Nat.factorial]
  have hsimp : (M : ℝ) ^ 11 / ((48 : ℝ) ^ 12 * ((Nat.factorial 12 : ℕ) : ℝ)) *
      (1 / (32 * (M : ℝ) ^ 2)) ^ 2 =
      (1 / ((48 : ℝ) ^ 12 * ((Nat.factorial 12 : ℕ) : ℝ) * 1024)) * (M : ℝ) ^ 7 := by
    have hfac0 : ((Nat.factorial 12 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos 12).ne'
    field_simp [hMpos.ne', hfac0]; ring
  have hfinal : c12 * (M : ℝ) ^ 3 ≤ (T.card : ℝ) * (1 / (32 * (M : ℝ) ^ 2)) ^ 2 := by
    calc
      c12 * (M : ℝ) ^ 3 ≤ (1 / ((48 : ℝ) ^ 12 * ((Nat.factorial 12 : ℕ) : ℝ) * 1024)) * (M : ℝ) ^ 7 :=
        mul_le_mul hconst hM37 (by positivity) (by positivity)
      _ = _ := hsimp.symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hTcard (by positivity)
  exact hfinal.trans hsum_ge

/-- Sum of `‖g h‖` over a filtered subset of `Ioc (-k) k` with `natAbs ≤ B` and uniform bound `U`. -/
lemma sum_norm_filter_le {k B : ℕ} {P : ℤ → Prop} [DecidablePred P] {g : ℤ → ℂ} {U : ℝ}
    (hU : 0 ≤ U) (hB : 1 ≤ B)
    (habs : ∀ h ∈ (Ioc (-(k : ℤ)) (k : ℤ)).filter P, h.natAbs ≤ B)
    (hbd : ∀ h ∈ (Ioc (-(k : ℤ)) (k : ℤ)).filter P, ‖g h‖ ≤ U) :
    ∑ h ∈ (Ioc (-(k : ℤ)) (k : ℤ)).filter P, ‖g h‖ ≤ 3 * (B : ℝ) * U := by
  have hsub : (Ioc (-(k : ℤ)) (k : ℤ)).filter P ⊆ Icc (-(B : ℤ)) (B : ℤ) := by
    intro h hh
    have h1 := habs h hh
    rw [mem_Icc]
    omega
  have hcard : ((Ioc (-(k : ℤ)) (k : ℤ)).filter P).card ≤ 2 * B + 1 := by
    have h1 := Finset.card_le_card hsub
    rw [Int.card_Icc] at h1
    omega
  have hcardR : (((Ioc (-(k : ℤ)) (k : ℤ)).filter P).card : ℝ) ≤ 3 * (B : ℝ) := by
    have : ((Ioc (-(k : ℤ)) (k : ℤ)).filter P).card ≤ 3 * B := by omega
    exact_mod_cast this
  calc
    ∑ h ∈ (Ioc (-(k : ℤ)) (k : ℤ)).filter P, ‖g h‖
      ≤ ∑ _h ∈ (Ioc (-(k : ℤ)) (k : ℤ)).filter P, U := Finset.sum_le_sum hbd
    _ = (((Ioc (-(k : ℤ)) (k : ℤ)).filter P).card : ℝ) * U := by simp
    _ ≤ 3 * (B : ℝ) * U := mul_le_mul_of_nonneg_right hcardR hU

/-- Elementary bound `n^2 ≤ 2^n` for `n ≥ 4`. -/
lemma sq_le_two_pow {n : ℕ} (hn : 4 ≤ n) : n ^ 2 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ 2 k]
    nlinarith

/-- Elementary bound `9 * n^9 ≤ 4^n` for `n ≥ 25`. -/
lemma nine_mul_pow_nine_le_four_pow {n : ℕ} (hn : 25 ≤ n) : 9 * n ^ 9 ≤ 4 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [pow_succ 4 m]
    have hstep : (m + 1) ^ 9 ≤ 4 * m ^ 9 := by
      have h1 : 25 * (m + 1) ≤ 26 * m := by omega
      have h2 : (25 * (m + 1)) ^ 9 ≤ (26 * m) ^ 9 := Nat.pow_le_pow_left h1 9
      rw [mul_pow, mul_pow] at h2
      have h3 : 26 ^ 9 ≤ 4 * 25 ^ 9 := by norm_num
      have h4 : 25 ^ 9 * (m + 1) ^ 9 ≤ 25 ^ 9 * (4 * m ^ 9) := by
        calc
          25 ^ 9 * (m + 1) ^ 9 ≤ 26 ^ 9 * m ^ 9 := h2
          _ ≤ (4 * 25 ^ 9) * m ^ 9 := Nat.mul_le_mul_right _ h3
          _ = 25 ^ 9 * (4 * m ^ 9) := by ring
      exact Nat.le_of_mul_le_mul_left h4 (by positivity)
    nlinarith

/-- Range 2: for `N = K^5` with `K ≥ 1000` and `h.natAbs ≤ K^8`, `(fProd (DSet N) α h).re ≥ 0`. -/
lemma range2_re_nonneg {K : ℕ} (hK : 1000 ≤ K) {α : ℝ} (hα : 1 < α)
    {h : ℤ} (hle8 : h.natAbs ≤ K ^ 8) :
    0 ≤ (fProd (DSet (K ^ 5)) α h).re := by
  let N : ℕ := K ^ 5
  have hN4 : 4 ≤ N := (by omega : 4 ≤ K).trans (Nat.le_self_pow (by norm_num) K)
  apply re_fProd_nonneg hα
  · intro d hd
    have hdge : K ^ 10 ≤ d := by
      have h1 : N ^ 2 ≤ d := sq_le_of_mem_DSet hd
      have h2 : N ^ 2 = K ^ 10 := by dsimp [N]; ring
      exact h2 ▸ h1
    have hdpos : (0 : ℝ) < d := by
      have : 0 < K ^ 10 := by positivity
      exact_mod_cast (by omega : 0 < d)
    rw [abs_div, abs_of_pos hdpos, div_le_iff₀ hdpos]
    have habs : |(h : ℝ)| ≤ (K : ℝ) ^ 8 := by
      have : |(h : ℝ)| = (h.natAbs : ℝ) := by simp
      rw [this]; exact_mod_cast hle8
    have hdgeR : (K : ℝ) ^ 10 ≤ (d : ℝ) := by exact_mod_cast hdge
    have hK2 : (6 : ℝ) ≤ (K : ℝ) ^ 2 := by
      have : (1000 : ℝ) ≤ K := by exact_mod_cast hK
      nlinarith
    have hK8 : (0 : ℝ) ≤ (K : ℝ) ^ 8 := by positivity
    have : 6 * (K : ℝ) ^ 8 ≤ (K : ℝ) ^ 10 := by
      calc
        6 * (K : ℝ) ^ 8 ≤ (K : ℝ) ^ 2 * (K : ℝ) ^ 8 := mul_le_mul_of_nonneg_right hK2 hK8
        _ = (K : ℝ) ^ 10 := by ring
    linarith
  · have hcube := sum_inv_cube_DSet_le hN4
    have habs : |(h : ℝ)| ≤ (K : ℝ) ^ 8 := by
      have : |(h : ℝ)| = (h.natAbs : ℝ) := by simp
      rw [this]; exact_mod_cast hle8
    have hcube_K : ∑ d ∈ DSet N, (1 : ℝ) / (d : ℝ) ^ 3 ≤ 5 / (K : ℝ) ^ 25 := by
      have hN5 : (N : ℝ) ^ 5 = (K : ℝ) ^ 25 := by dsimp [N]; push_cast; ring
      rwa [hN5] at hcube
    have hKpos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
    have hK1000R : (1000 : ℝ) ≤ K := by exact_mod_cast hK
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have h1 : 84 * |(h : ℝ)| ^ 3 * ∑ d ∈ DSet N, (1 : ℝ) / (d : ℝ) ^ 3 ≤
        84 * ((K : ℝ) ^ 8) ^ 3 * (5 / (K : ℝ) ^ 25) := by
      have hpow : |(h : ℝ)| ^ 3 ≤ ((K : ℝ) ^ 8) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) habs 3
      exact mul_le_mul (mul_le_mul_of_nonneg_left hpow (by norm_num)) hcube_K
        (Finset.sum_nonneg (fun _ _ => by positivity)) (by positivity)
    have h2 : 84 * ((K : ℝ) ^ 8) ^ 3 * (5 / (K : ℝ) ^ 25) = 420 / (K : ℝ) := by
      field_simp [hKpos.ne']; ring
    have h3 : 420 / (K : ℝ) ≤ 1 := by rw [div_le_one hKpos]; linarith
    linarith

/-- Range 3 pointwise sum lower bound for `K^8 < h.natAbs ≤ (K^5)^2 / 2`. -/
lemma range3_dist_sum_ge {K : ℕ} (hK : 1000 ≤ K) (hcheb : chebThreshold ≤ K ^ 5)
    {h : ℤ} (hgt8 : K ^ 8 < h.natAbs) (hleN2 : h.natAbs ≤ (K ^ 5) ^ 2 / 2) :
    (Nat.sqrt K : ℝ) / 5120 ≤
      ∑ q ∈ QBlock (K ^ 5) 0, (distInt ((h : ℝ) / (q : ℝ))) ^ 2 := by
  let N : ℕ := K ^ 5
  have hKpos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hNpos : (0 : ℝ) < N := by dsimp [N]; positivity
  have hterm : ∀ q ∈ QBlock N 0, (1 / (16 * (K : ℝ) ^ 2)) ^ 2 ≤
      (distInt ((h : ℝ) / (q : ℝ))) ^ 2 := by
    intro q hq
    obtain ⟨p, hp, hNp, hp4N, rfl⟩ := mem_QBlock_iff.mp hq
    have hpM : N < p := by simpa [blockScale] using hNp
    have hp4 : p ≤ 4 * N := by simpa [blockScale] using hp4N
    have hp2_gt : N ^ 2 < p ^ 2 := Nat.pow_lt_pow_left hpM (by norm_num)
    have hp2_le : p ^ 2 ≤ 16 * N ^ 2 := by nlinarith
    have hp2pos : (0 : ℝ) < (p ^ 2 : ℕ) := by exact_mod_cast pow_pos hp.pos 2
    have habs_le_half : |(h : ℝ) / ((p ^ 2 : ℕ) : ℝ)| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos hp2pos, div_le_iff₀ hp2pos]
      have h1 : (h.natAbs : ℝ) ≤ (N : ℝ) ^ 2 / 2 := by
        have : 2 * h.natAbs ≤ N ^ 2 := by change h.natAbs ≤ N ^ 2 / 2 at hleN2; omega
        have : 2 * (h.natAbs : ℝ) ≤ (N : ℝ) ^ 2 := by exact_mod_cast this
        linarith
      have h2 : |(h : ℝ)| = (h.natAbs : ℝ) := by simp
      have h3 : (N : ℝ) ^ 2 ≤ ((p ^ 2 : ℕ) : ℝ) := by exact_mod_cast hp2_gt.le
      linarith
    rw [distInt_eq_abs_of_abs_le_half habs_le_half]
    have hdist_ge : 1 / (16 * (K : ℝ) ^ 2) ≤ |(h : ℝ) / ((p ^ 2 : ℕ) : ℝ)| := by
      rw [abs_div, abs_of_pos hp2pos]
      have h1 : (K : ℝ) ^ 8 ≤ |(h : ℝ)| := by
        have : |(h : ℝ)| = (h.natAbs : ℝ) := by simp
        rw [this]; exact_mod_cast hgt8.le
      have h2 : ((p ^ 2 : ℕ) : ℝ) ≤ 16 * (K : ℝ) ^ 10 := by
        have : p ^ 2 ≤ 16 * K ^ 10 := by
          have : N ^ 2 = K ^ 10 := by dsimp [N]; ring
          omega
        exact_mod_cast this
      calc
        1 / (16 * (K : ℝ) ^ 2) = (K : ℝ) ^ 8 / (16 * (K : ℝ) ^ 10) := by
          field_simp [hKpos.ne']
        _ ≤ (K : ℝ) ^ 8 / ((p ^ 2 : ℕ) : ℝ) := div_le_div_of_nonneg_left (by positivity) hp2pos h2
        _ ≤ |(h : ℝ)| / ((p ^ 2 : ℕ) : ℝ) := div_le_div_of_nonneg_right h1 hp2pos.le
    exact pow_le_pow_left₀ (by positivity) hdist_ge 2
  have hQ0card : (K : ℝ) ^ 5 / (20 * √(K : ℝ)) ≤ ((QBlock N 0).card : ℝ) := by
    have hcheb' : (N : ℝ) / Real.log (4 * (N : ℝ)) ≤ ((QBlock N 0).card : ℝ) := by
      rw [card_QBlock]
      simpa [blockScale] using card_primesIoc_four_mul_ge (M := N) hcheb
    have hlogpos : 0 < Real.log (4 * (N : ℝ)) := by
      apply Real.log_pos
      have : (1 : ℝ) ≤ N := by exact_mod_cast (by unfold chebThreshold at hcheb; omega : 1 ≤ N)
      linarith
    have hlog_le : Real.log (4 * (N : ℝ)) ≤ 20 * √(K : ℝ) := by
      have h1 := Real.log_le_rpow_div (x := 4 * (N : ℝ)) (ε := 1 / 10) (by positivity) (by norm_num)
      have h4 : (4 : ℝ) ^ ((1 : ℝ) / 10) ≤ 2 := by
        have : (4 : ℝ) ≤ (2 : ℝ) ^ (10 : ℝ) := by norm_num
        calc
          (4 : ℝ) ^ ((1 : ℝ) / 10) ≤ ((2 : ℝ) ^ (10 : ℝ)) ^ ((1 : ℝ) / 10) :=
            Real.rpow_le_rpow (by norm_num) this (by norm_num)
          _ = 2 := by rw [← Real.rpow_mul (by norm_num)]; norm_num
      have hN_rpow : (N : ℝ) ^ ((1 : ℝ) / 10) = √(K : ℝ) := by
        rw [Real.sqrt_eq_rpow]
        have hNcast : (N : ℝ) = (K : ℝ) ^ ((5 : ℕ) : ℝ) := by
          rw [Real.rpow_natCast]; dsimp [N]; push_cast; rfl
        rw [hNcast, ← Real.rpow_mul hKpos.le]
        norm_num
      rw [Real.mul_rpow (by norm_num) hNpos.le, hN_rpow] at h1
      have hdiv : (4 : ℝ) ^ ((1 : ℝ) / 10) * √(K : ℝ) / (1 / 10) =
          10 * ((4 : ℝ) ^ ((1 : ℝ) / 10) * √(K : ℝ)) := by ring
      rw [hdiv] at h1
      have hsqnn : 0 ≤ √(K : ℝ) := Real.sqrt_nonneg _
      nlinarith
    have hNcast : (N : ℝ) = (K : ℝ) ^ 5 := by dsimp [N]; push_cast; rfl
    rw [← hNcast]
    exact (div_le_div_of_nonneg_left hNpos.le hlogpos hlog_le).trans hcheb'
  have h1 : ((QBlock N 0).card : ℝ) * (1 / (16 * (K : ℝ) ^ 2)) ^ 2 ≤
      ∑ q ∈ QBlock N 0, (distInt ((h : ℝ) / (q : ℝ))) ^ 2 := by
    calc
      ((QBlock N 0).card : ℝ) * (1 / (16 * (K : ℝ) ^ 2)) ^ 2
        = ∑ _q ∈ QBlock N 0, (1 / (16 * (K : ℝ) ^ 2)) ^ 2 := by simp
      _ ≤ _ := Finset.sum_le_sum hterm
  have hsqrt_pos : 0 < √(K : ℝ) := Real.sqrt_pos.mpr hKpos
  have h2 : √(K : ℝ) / 5120 = (K : ℝ) ^ 5 / (20 * √(K : ℝ)) * (1 / (16 * (K : ℝ) ^ 2)) ^ 2 := by
    field_simp [hKpos.ne', hsqrt_pos.ne']
    rw [Real.sq_sqrt hKpos.le]; ring
  have hX_le : (Nat.sqrt K : ℝ) ≤ √(K : ℝ) := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    exact_mod_cast Nat.sqrt_le' K
  have h3 : (Nat.sqrt K : ℝ) / 5120 ≤ √(K : ℝ) / 5120 := by linarith
  exact h3.trans (h2 ▸ (mul_le_mul_of_nonneg_right hQ0card (by positivity)).trans h1)

/-- Elementary bound `(s + 1)^2 ≤ 2 * s^2` for `s ≥ 10`. -/
private lemma succ_sq_le_two_sq {s : ℕ} (hs : 10 ≤ s) : (s + 1) ^ 2 ≤ 2 * s ^ 2 := by
  nlinarith

/-- Range 4 (Hypothesis H) pointwise sum lower bound for `N^2 / 2 < h.natAbs ≤ N^20`. -/
lemma range4_dist_sum_ge {K : ℕ} (hK : 1000 ≤ K) (hcheb : chebThreshold ≤ K ^ 5)
    {h : ℤ} (hgtN2 : (K ^ 5) ^ 2 / 2 < h.natAbs) (hleY0 : h.natAbs ≤ (yScale (K ^ 5) 0) ^ 10) :
    ∃ S : Finset ℕ, S ⊆ DSet (K ^ 5) ∧
      (K : ℝ) / 94208 ≤ ∑ d ∈ S, (distInt ((h : ℝ) / (d : ℝ))) ^ 2 := by
  let N : ℕ := K ^ 5
  have hN25 : 25 ≤ N := by unfold chebThreshold at hcheb; omega
  have h2h_gt : N ^ 2 < 2 * h.natAbs := by change N ^ 2 / 2 < h.natAbs at hgtN2; omega
  have hleN20 : h.natAbs ≤ N ^ 20 := by
    change h.natAbs ≤ (yScale N 0) ^ 10 at hleY0
    have : (yScale N 0) ^ 10 = N ^ 20 := by unfold yScale blockScale; ring
    omega
  let u : ℕ := Nat.sqrt (2 * h.natAbs) + 1
  have hNu : N < u := by
    have : N ≤ Nat.sqrt (2 * h.natAbs) := Nat.le_sqrt.mpr (by nlinarith)
    omega
  have hu_cheb : chebThreshold ≤ u := hcheb.trans hNu.le
  have hu2_gt : 2 * h.natAbs < u ^ 2 := by simpa [u, sq] using Nat.lt_succ_sqrt (2 * h.natAbs)
  have hsqrt_le : Nat.sqrt (2 * h.natAbs) ≤ 2 * N ^ 10 := by
    have h1 : 2 * h.natAbs ≤ (2 * N ^ 10) * (2 * N ^ 10) := by nlinarith
    exact (Nat.sqrt_le_sqrt h1).trans_eq (Nat.sqrt_eq (2 * N ^ 10))
  have h4u_le : 4 * u ≤ upperRoot N := by
    have h4u_bd : 4 * u ≤ 9 * N ^ 10 := by
      have : 1 ≤ N ^ 10 := Nat.one_le_pow 10 N (by omega)
      omega
    unfold upperRoot
    have hN9 := nine_mul_pow_nine_le_four_pow hN25
    nlinarith
  let S_h : Finset ℕ := (primesIoc u (4 * u)).image (fun p : ℕ => p ^ 2)
  have hSh_sub : S_h ⊆ DSet N := by
    intro d hd
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hd
    obtain ⟨hpIoc, hp_prime⟩ := mem_filter.mp hp
    obtain ⟨hup, hp4u⟩ := mem_Ioc.mp hpIoc
    have hpQ : p ^ 2 ∈ QSet N :=
      mem_QSet_iff.mpr ⟨p, hp_prime, hNu.trans hup, hp4u.trans h4u_le, rfl⟩
    simpa using mem_DSet_of_nonempty (by omega : 1 ≤ N) (singleton_subset_iff.mpr hpQ)
      (singleton_nonempty _)
  refine ⟨S_h, hSh_sub, ?_⟩
  have hterm4 : ∀ d ∈ S_h, (1 / 64 : ℝ) ^ 2 ≤ (distInt ((h : ℝ) / (d : ℝ))) ^ 2 := by
    intro d hd
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hd
    obtain ⟨hpIoc, hp_prime⟩ := mem_filter.mp hp
    obtain ⟨hup, hp4u⟩ := mem_Ioc.mp hpIoc
    have hp2_gt : 2 * h.natAbs < p ^ 2 :=
      hu2_gt.trans (Nat.pow_lt_pow_left hup (by norm_num))
    have hp2pos : (0 : ℝ) < (p ^ 2 : ℕ) := by exact_mod_cast pow_pos hp_prime.pos 2
    have habs_le_half : |(h : ℝ) / ((p ^ 2 : ℕ) : ℝ)| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos hp2pos, div_le_iff₀ hp2pos]
      have h1 : |(h : ℝ)| = (h.natAbs : ℝ) := by simp
      have h2 : 2 * (h.natAbs : ℝ) ≤ ((p ^ 2 : ℕ) : ℝ) := by exact_mod_cast hp2_gt.le
      linarith
    rw [distInt_eq_abs_of_abs_le_half habs_le_half]
    have hu_le_sq : u ^ 2 ≤ 4 * h.natAbs := by
      have h1 : Nat.sqrt (2 * h.natAbs) ^ 2 ≤ 2 * h.natAbs := Nat.sqrt_le' _
      have h100 : 100 ≤ 2 * h.natAbs := by
        have : 25 ^ 2 ≤ N ^ 2 := Nat.pow_le_pow_left hN25 2
        omega
      have h2 : 10 ≤ Nat.sqrt (2 * h.natAbs) := Nat.le_sqrt.mpr (by omega)
      have h3 := succ_sq_le_two_sq h2
      dsimp [u]
      omega
    have hp2_le : p ^ 2 ≤ 64 * h.natAbs := by
      have h1 : p ^ 2 ≤ (4 * u) ^ 2 := Nat.pow_le_pow_left hp4u 2
      have h2 : (4 * u) ^ 2 = 16 * u ^ 2 := by ring
      omega
    have hdist_ge : 1 / 64 ≤ |(h : ℝ) / ((p ^ 2 : ℕ) : ℝ)| := by
      rw [abs_div, abs_of_pos hp2pos, div_le_div_iff₀ (by norm_num) hp2pos]
      have h1 : |(h : ℝ)| = (h.natAbs : ℝ) := by simp
      have h2 : ((p ^ 2 : ℕ) : ℝ) ≤ 64 * (h.natAbs : ℝ) := by exact_mod_cast hp2_le
      linarith
    exact pow_le_pow_left₀ (by positivity) hdist_ge 2
  have hSh_card : √(N : ℝ) / 23 ≤ (S_h.card : ℝ) := by
    have hcard_eq : S_h.card = (primesIoc u (4 * u)).card :=
      Finset.card_image_of_injective _ (Nat.pow_left_injective (by norm_num))
    rw [hcard_eq]
    have hcheb_u := card_primesIoc_four_mul_ge hu_cheb
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hlogpos : 0 < Real.log (4 * (u : ℝ)) := by
      apply Real.log_pos
      have : (1 : ℝ) ≤ u := by exact_mod_cast (by omega : 1 ≤ u)
      linarith
    have hu_le_3N10 : (4 * u : ℝ) ≤ 12 * (N : ℝ) ^ 10 := by
      have h2 : 4 * u ≤ 12 * N ^ 10 := by
        have : 1 ≤ N ^ 10 := Nat.one_le_pow 10 N (by omega)
        omega
      exact_mod_cast h2
    have hlog_le : Real.log (4 * (u : ℝ)) ≤ 23 * √(N : ℝ) := by
      have h1 : Real.log (4 * (u : ℝ)) ≤ Real.log (12 * (N : ℝ) ^ 10) :=
        Real.log_le_log (by positivity) hu_le_3N10
      have h12 : Real.log (12 * (N : ℝ) ^ 10) = Real.log 12 + 10 * Real.log (N : ℝ) := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
        push_cast; ring
      have hlog12 : Real.log 12 ≤ 3 := by
        have hl := Real.log_le_log (by norm_num) (show (12 : ℝ) ≤ 4 ^ 2 by norm_num)
        rw [Real.log_pow] at hl
        have h4 := log_four_le_three_halves
        push_cast at hl; linarith
      have hlogN : Real.log (N : ℝ) ≤ 2 * √(N : ℝ) := by
        have hl := Real.log_le_rpow_div (x := (N : ℝ)) (ε := 1 / 2) (by positivity) (by norm_num)
        rw [← Real.sqrt_eq_rpow] at hl; linarith
      have hsqrtN1 : (1 : ℝ) ≤ √(N : ℝ) := by
        rw [Real.one_le_sqrt]; exact_mod_cast (by omega : 1 ≤ N)
      linarith
    have hNuR : (N : ℝ) ≤ (u : ℝ) := by exact_mod_cast hNu.le
    have hstep : √(N : ℝ) / 23 = (N : ℝ) / (23 * √(N : ℝ)) := by
      have hsq : 0 < √(N : ℝ) := Real.sqrt_pos.mpr hNpos
      field_simp [hsq.ne']; rw [Real.sq_sqrt hNpos.le]
    rw [hstep]
    calc
      (N : ℝ) / (23 * √(N : ℝ)) ≤ (N : ℝ) / Real.log (4 * (u : ℝ)) :=
        div_le_div_of_nonneg_left hNpos.le hlogpos hlog_le
      _ ≤ (u : ℝ) / Real.log (4 * (u : ℝ)) := div_le_div_of_nonneg_right hNuR hlogpos.le
      _ ≤ ((primesIoc u (4 * u)).card : ℝ) := hcheb_u
  have hK_le_sqrtN : (K : ℝ) ≤ √(N : ℝ) := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    have : K ^ 2 ≤ N := by dsimp [N]; exact Nat.pow_le_pow_right (by omega) (by norm_num)
    exact_mod_cast this
  have h1 : (S_h.card : ℝ) * (1 / 64 : ℝ) ^ 2 ≤
      ∑ d ∈ S_h, (distInt ((h : ℝ) / (d : ℝ))) ^ 2 := by
    calc
      (S_h.card : ℝ) * (1 / 64 : ℝ) ^ 2 = ∑ _d ∈ S_h, (1 / 64 : ℝ) ^ 2 := by simp
      _ ≤ _ := Finset.sum_le_sum hterm4
  have h2 : (K : ℝ) / 94208 ≤ (√(N : ℝ) / 23) * (1 / 64 : ℝ) ^ 2 := by norm_num; linarith
  exact h2.trans ((mul_le_mul_of_nonneg_right hSh_card (by positivity)).trans h1)

/-- Geometric series bound for Range 5. -/
lemma sum_exp_neg_shift_le (N : ℕ) (hN : 16 ≤ N) :
    ∑ i ∈ range (N - 1), Real.exp (-((N + i : ℕ) : ℝ)) ≤ 1 / 8 := by
  have hfactor : ∑ i ∈ range (N - 1), Real.exp (-((N + i : ℕ) : ℝ)) =
      Real.exp (-(N : ℝ)) * ∑ i ∈ range (N - 1), (Real.exp (-1)) ^ i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1; push_cast; ring
  rw [hfactor]
  have hgeom : ∑ i ∈ range (N - 1), (Real.exp (-1)) ^ i ≤ 2 := by
    have hlt1 : Real.exp (-1) < 1 := by rw [Real.exp_lt_one_iff]; norm_num
    rw [geom_sum_eq hlt1.ne]
    have hpos : 0 < 1 - Real.exp (-1) := by linarith
    have hnum : 1 - (Real.exp (-1)) ^ (N - 1) ≤ 1 := by
      have : 0 ≤ (Real.exp (-1)) ^ (N - 1) := by positivity
      linarith
    have hden : 1 / 2 ≤ 1 - Real.exp (-1) := by
      have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have heneg : Real.exp (-1) ≤ 1 / 2 := by
        rw [Real.exp_neg, inv_eq_one_div]
        exact one_div_le_one_div_of_le (by norm_num) he1
      linarith
    have hrew : ((Real.exp (-1)) ^ (N - 1) - 1) / (Real.exp (-1) - 1) =
        (1 - (Real.exp (-1)) ^ (N - 1)) / (1 - Real.exp (-1)) := by
      have : Real.exp (-1) - 1 ≠ 0 := by linarith
      have : 1 - Real.exp (-1) ≠ 0 := by linarith
      field_simp; ring
    rw [hrew, div_le_iff₀ hpos]
    linarith
  have h1 : Real.exp (-(N : ℝ)) * ∑ i ∈ range (N - 1), (Real.exp (-1)) ^ i ≤
      Real.exp (-(N : ℝ)) * 2 := mul_le_mul_of_nonneg_left hgeom (by positivity)
  have hN16 : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hexpN : (16 : ℝ) ≤ Real.exp (N : ℝ) := by linarith [Real.add_one_le_exp (N : ℝ)]
  have h2 : Real.exp (-(N : ℝ)) * 2 ≤ 1 / 8 := by
    rw [Real.exp_neg, inv_eq_one_div, one_div_mul_eq_div, div_le_iff₀ (Real.exp_pos _)]
    linarith
  linarith

/-- Lower bound `(α / max 1 (α - 1)) ^ |D| > 2 * mVal N` for sufficiently large `N`. -/
lemma main_term_beats_two_mVal {N : ℕ} {α δ₀ : ℝ}
    (hNcheb : chebThreshold ≤ N) (hδ₀ : 0 < δ₀)
    (hratio : 1 + δ₀ ≤ α / max 1 (α - 1))
    (hMfin : Nat.ceil ((21000 / Real.log (1 + δ₀)) ^ 2) + 1 ≤ N) :
    2 * (mVal N : ℝ) < (α / max 1 (α - 1)) ^ (DSet N).card := by
  let L₀ : ℝ := Real.log (1 + δ₀)
  have hL₀_pos : 0 < L₀ := Real.log_pos (by linarith)
  let M : ℕ := blockScale N (N - 1)
  have hN4 : 4 ≤ N := by unfold chebThreshold at hNcheb; omega
  have hMge_N : N ≤ M := blockScale_ge N (N - 1)
  have hMcheb : chebThreshold ≤ M := hNcheb.trans hMge_N
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hDcard : (M : ℝ) ^ ((3 : ℝ) / 2) / 1200 ≤ ((DSet N).card : ℝ) := by
    have h1 := card_DSet_ge (N := N) (by omega)
    have hQ1000 := card_QBlock_ge_1000 (N := N) (i := N - 1) hMcheb
    have hsq2 : (QBlock N (N - 1)).card ^ 2 ≤ 2 ^ (QBlock N (N - 1)).card :=
      sq_le_two_pow (by omega)
    have hD_ge_sq : (QBlock N (N - 1)).card ^ 2 - 1 ≤ (DSet N).card :=
      (Nat.sub_le_sub_right hsq2 1).trans h1
    have hQ_rpow := card_QBlock_ge_rpow (N := N) (i := N - 1) hMcheb
    have hQ_rpow34 : (M : ℝ) ^ ((3 : ℝ) / 4) / 24 ≤ ((QBlock N (N - 1)).card : ℝ) := by
      have hM1R : (1 : ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
      have hle := Real.rpow_le_rpow_of_exponent_le hM1R (show (3 : ℝ) / 4 ≤ 11 / 12 by norm_num)
      linarith
    have hsqR : ((QBlock N (N - 1)).card : ℝ) ^ 2 - 1 ≤ ((DSet N).card : ℝ) := by
      have h1' : 1 ≤ (QBlock N (N - 1)).card ^ 2 := by nlinarith
      have h2' : (((QBlock N (N - 1)).card ^ 2 - 1 : ℕ) : ℝ) ≤ ((DSet N).card : ℝ) := by
        exact_mod_cast hD_ge_sq
      rw [Nat.cast_sub h1'] at h2'
      push_cast at h2'
      exact h2'
    have hM32 : ((M : ℝ) ^ ((3 : ℝ) / 4)) ^ (2 : ℕ) = (M : ℝ) ^ ((3 : ℝ) / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hMpos.le]; norm_num
    have hQsq : (M : ℝ) ^ ((3 : ℝ) / 2) / 576 ≤ ((QBlock N (N - 1)).card : ℝ) ^ 2 := by
      have h := pow_le_pow_left₀ (by positivity) hQ_rpow34 2
      rw [div_pow, hM32] at h; norm_num at h; exact h
    have hM32_big : (2000 : ℝ) ≤ (M : ℝ) ^ ((3 : ℝ) / 2) := by
      have h1 : (M : ℝ) ≤ (M : ℝ) ^ ((3 : ℝ) / 2) := by
        conv_lhs => rw [← Real.rpow_one (M : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ M)) (by norm_num)
      have h2 : (100000 : ℝ) ≤ (M : ℝ) := by
        have : 100000 ≤ M := by unfold chebThreshold at hMcheb; omega
        exact_mod_cast this
      linarith
    linarith
  have hmpos : (0 : ℝ) < mVal N := by
    have : 0 < mVal N := Nat.mul_pos (Nat.pos_of_ne_zero (mB_ne_zero N)) (RFull_pos N)
    exact_mod_cast this
  have hlog_lt : Real.log (2 * (mVal N : ℝ)) < ((DSet N).card : ℝ) * L₀ := by
    have hm_exp : (mVal N : ℝ) ≤ Real.exp (16 * (M : ℝ)) := mVal_le_exp hN4
    have h2m_le : 2 * (mVal N : ℝ) ≤ Real.exp (17 * (M : ℝ)) := by
      have h2 : (2 : ℝ) ≤ Real.exp (M : ℝ) := by
        have : (1 : ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
        linarith [Real.add_one_le_exp (M : ℝ)]
      calc
        2 * (mVal N : ℝ) ≤ Real.exp (M : ℝ) * Real.exp (16 * (M : ℝ)) :=
          mul_le_mul h2 hm_exp (by positivity) (by positivity)
        _ = Real.exp (17 * (M : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
    have hlog_m : Real.log (2 * (mVal N : ℝ)) ≤ 17 * (M : ℝ) := by
      have h := Real.log_le_log (by positivity) h2m_le
      rwa [Real.log_exp] at h
    have hMhalf : 21000 / L₀ < (M : ℝ) ^ ((1 : ℝ) / 2) := by
      change Nat.ceil ((21000 / L₀) ^ 2) + 1 ≤ N at hMfin
      have h1 : (21000 / L₀) ^ 2 < (M : ℝ) := by
        have h2 : (21000 / L₀) ^ 2 ≤ (Nat.ceil ((21000 / L₀) ^ 2) : ℝ) := Nat.le_ceil _
        have h3 : (Nat.ceil ((21000 / L₀) ^ 2) : ℝ) < (M : ℝ) := by
          exact_mod_cast (by omega : Nat.ceil ((21000 / L₀) ^ 2) < M)
        linarith
      have h2 : 21000 / L₀ = ((21000 / L₀) ^ 2) ^ ((1 : ℝ) / 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      rw [h2]
      exact Real.rpow_lt_rpow (by positivity) h1 (by norm_num)
    have hM32_eq : (M : ℝ) ^ ((3 : ℝ) / 2) = (M : ℝ) * (M : ℝ) ^ ((1 : ℝ) / 2) := by
      have h1 : (M : ℝ) * (M : ℝ) ^ ((1 : ℝ) / 2) = (M : ℝ) ^ (1 : ℝ) * (M : ℝ) ^ ((1 : ℝ) / 2) := by
        rw [Real.rpow_one]
      rw [h1, ← Real.rpow_add hMpos]
      norm_num
    have hwin : 17 * (M : ℝ) < ((M : ℝ) ^ ((3 : ℝ) / 2) / 1200) * L₀ := by
      rw [hM32_eq]
      rw [div_lt_iff₀ hL₀_pos] at hMhalf
      have hmulM : 21000 * (M : ℝ) < ((M : ℝ) ^ ((1 : ℝ) / 2) * L₀) * (M : ℝ) :=
        mul_lt_mul_of_pos_right hMhalf hMpos
      linarith
    have hmul := mul_le_mul_of_nonneg_right hDcard hL₀_pos.le
    linarith
  calc
    2 * (mVal N : ℝ) = Real.exp (Real.log (2 * (mVal N : ℝ))) := (Real.exp_log (by positivity)).symm
    _ < Real.exp (((DSet N).card : ℝ) * L₀) := Real.exp_lt_exp.mpr hlog_lt
    _ = (1 + δ₀) ^ (DSet N).card := by
        dsimp [L₀]; rw [Real.exp_nat_mul, Real.exp_log (by linarith)]
    _ ≤ (α / max 1 (α - 1)) ^ (DSet N).card :=
        pow_le_pow_left₀ (by positivity) hratio _

/-- Helper: decay bound from a lower bound on a subset sum of `distInt(h/d)^2`. -/
lemma norm_fProd_le_exp_of_dist_sum {N : ℕ} {α c₀ E : ℝ} {h : ℤ} {T : Finset ℕ}
    (hα_gt1 : 1 < α) (hc_ge : c₀ ≤ 8 * (α - 1) / α ^ 2)
    (hTD : T ⊆ DSet N) (hE0 : 0 ≤ E)
    (hsumE : E ≤ ∑ d ∈ T, (distInt ((h : ℝ) / (d : ℝ))) ^ 2) :
    ‖fProd (DSet N) α h‖ ≤ Real.exp (-c₀ * E) := by
  refine (norm_fProd_le_exp_subset hTD hα_gt1 h).trans (Real.exp_le_exp.mpr ?_)
  have h1 := mul_le_mul hc_ge hsumE hE0 (by positivity)
  linarith

/-- Helper: for `M ≥ ceil(√(17 / (c₀ * c12))) + 1`, `17 * M ≤ c₀ * c12 * M^3`. -/
lemma scale_win_of_ge {c₀ : ℝ} (hc₀_pos : 0 < c₀) {M : ℕ}
    (hMs : Nat.ceil (√(17 / (c₀ * c12))) + 1 ≤ M) :
    17 * (M : ℝ) ≤ c₀ * c12 * (M : ℝ) ^ 3 := by
  have hMge : √(17 / (c₀ * c12)) ≤ (M : ℝ) := by
    have h1 := Nat.le_ceil (√(17 / (c₀ * c12)))
    have h2 : (Nat.ceil (√(17 / (c₀ * c12))) : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : Nat.ceil _ ≤ M)
    linarith
  have hsq : 17 / (c₀ * c12) ≤ (M : ℝ) ^ 2 := by
    have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hMge 2
    have := c12_pos
    rwa [Real.sq_sqrt (by positivity)] at h1
  have h17 : 17 ≤ c₀ * c12 * (M : ℝ) ^ 2 := by
    have := c12_pos; rw [div_le_iff₀ (by positivity)] at hsq; linarith
  calc
    17 * (M : ℝ) ≤ (c₀ * c12 * (M : ℝ) ^ 2) * (M : ℝ) := mul_le_mul_of_nonneg_right h17 (by positivity)
    _ = c₀ * c12 * (M : ℝ) ^ 3 := by ring

/-- Range 3 sum bound: `∑_{K^8 < |h| ≤ N^2 / 2} ‖fProd‖ ≤ 1 / 8`. -/
lemma range3_sum_le {K k X₃ : ℕ} {α c₀ : ℝ}
    (hK1000 : 1000 ≤ K) (hNcheb : chebThreshold ≤ K ^ 5)
    (hKX3 : (X₃ + 1) ^ 2 ≤ K) (hα_gt1 : 1 < α) (hc_ge : c₀ ≤ 8 * (α - 1) / α ^ 2)
    (hX₃ : ∀ X : ℕ, X₃ ≤ X → (3 * (4 : ℝ) ^ 10) * (X : ℝ) ^ 20 * Real.exp (-(c₀ / 5120) * (X : ℝ)) ≤ 1 / 8) :
    ∑ h ∈ (Ioc (-(k : ℤ)) (k : ℤ)).filter (fun h => K ^ 8 < h.natAbs ∧ h.natAbs ≤ (K ^ 5) ^ 2 / 2),
        ‖fProd (DSet (K ^ 5)) α h‖ ≤ 1 / 8 := by
  let N : ℕ := K ^ 5
  let X : ℕ := Nat.sqrt K
  have hKN : K ≤ N := Nat.le_self_pow (by norm_num) K
  have hXge : X₃ ≤ X := by
    have h1 : X₃ + 1 ≤ X := Nat.le_sqrt.mpr (by simpa [sq] using hKX3)
    omega
  have hK_le_X : (K : ℝ) ≤ 4 * (X : ℝ) ^ 2 := by
    have h1 : K < (X + 1) ^ 2 := Nat.lt_succ_sqrt' K
    have hX1 : 10 ≤ X := Nat.le_sqrt.mpr (by omega : 10 * 10 ≤ K)
    exact_mod_cast (by nlinarith : K ≤ 4 * X ^ 2)
  have hQ0sub : QBlock N 0 ⊆ DSet N := by
    intro q hq
    have hqQ := (QBlock_subset_QPrefix N 0).trans (QPrefix_subset_QSet (by omega)) hq
    simpa using mem_DSet_of_nonempty (by omega : 1 ≤ N) (singleton_subset_iff.mpr hqQ) (singleton_nonempty q)
  have hbd3 : ∀ h ∈ (Ioc (-(k : ℤ)) (k : ℤ)).filter (fun h => K ^ 8 < h.natAbs ∧ h.natAbs ≤ N ^ 2 / 2),
      ‖fProd (DSet N) α h‖ ≤ Real.exp (-(c₀ / 5120) * (X : ℝ)) := by
    intro h hh
    obtain ⟨_, hgt8, hleN2⟩ := mem_filter.mp hh
    have hsumQ := range3_dist_sum_ge hK1000 hNcheb hgt8 hleN2
    exact (norm_fProd_le_exp_of_dist_sum hα_gt1 hc_ge hQ0sub (by positivity) hsumQ).trans
      (Real.exp_le_exp.mpr (by linarith))
  have hB3 : 1 ≤ N ^ 2 / 2 := by
    have hN2 : 2 ≤ N := by omega
    have h4 : 2 ^ 2 ≤ N ^ 2 := Nat.pow_le_pow_left hN2 2
    omega
  have h3s := sum_norm_filter_le (k := k) (B := N ^ 2 / 2)
    (P := fun h => K ^ 8 < h.natAbs ∧ h.natAbs ≤ N ^ 2 / 2)
    (g := fProd (DSet N) α) (U := Real.exp (-(c₀ / 5120) * (X : ℝ)))
    (by positivity) hB3 (fun _ hh => (mem_filter.mp hh).2.2) hbd3
  have hN2le : ((N ^ 2 / 2 : ℕ) : ℝ) ≤ (4 : ℝ) ^ 10 * (X : ℝ) ^ 20 := by
    have h1 : (N ^ 2 / 2 : ℕ) ≤ K ^ 10 := by
      have : N ^ 2 = K ^ 10 := by dsimp [N]; ring
      omega
    have h2 : ((N ^ 2 / 2 : ℕ) : ℝ) ≤ (K : ℝ) ^ 10 := by exact_mod_cast h1
    calc
      ((N ^ 2 / 2 : ℕ) : ℝ) ≤ (K : ℝ) ^ 10 := h2
      _ ≤ (4 * (X : ℝ) ^ 2) ^ 10 := pow_le_pow_left₀ (by positivity) hK_le_X 10
      _ = (4 : ℝ) ^ 10 * (X : ℝ) ^ 20 := by ring
  calc
    ∑ h ∈ (Ioc (-(k : ℤ)) (k : ℤ)).filter (fun h => K ^ 8 < h.natAbs ∧ h.natAbs ≤ N ^ 2 / 2),
        ‖fProd (DSet N) α h‖
      ≤ 3 * ((N ^ 2 / 2 : ℕ) : ℝ) * Real.exp (-(c₀ / 5120) * (X : ℝ)) := h3s
    _ ≤ 3 * ((4 : ℝ) ^ 10 * (X : ℝ) ^ 20) * Real.exp (-(c₀ / 5120) * (X : ℝ)) := by gcongr
    _ = (3 * (4 : ℝ) ^ 10) * (X : ℝ) ^ 20 * Real.exp (-(c₀ / 5120) * (X : ℝ)) := by ring
    _ ≤ 1 / 8 := hX₃ X hXge

/-- Range 4 sum bound: `∑_{N^2 / 2 < |h| ≤ y_0^10} ‖fProd‖ ≤ 1 / 8`. -/
lemma range4_sum_le {K k K₄ : ℕ} {α c₀ : ℝ}
    (hK1000 : 1000 ≤ K) (hNcheb : chebThreshold ≤ K ^ 5)
    (hKK4 : K₄ ≤ K) (hα_gt1 : 1 < α) (hc_ge : c₀ ≤ 8 * (α - 1) / α ^ 2)
    (hK₄ : ∀ X : ℕ, K₄ ≤ X → 3 * (X : ℝ) ^ 100 * Real.exp (-(c₀ / 94208) * (X : ℝ)) ≤ 1 / 8) :
    ∑ h ∈ (Ioc (-(k : ℤ)) (k : ℤ)).filter (fun h => (K ^ 5) ^ 2 / 2 < h.natAbs ∧ h.natAbs ≤ (yScale (K ^ 5) 0) ^ 10),
        ‖fProd (DSet (K ^ 5)) α h‖ ≤ 1 / 8 := by
  let N : ℕ := K ^ 5
  have hbd4 : ∀ h ∈ (Ioc (-(k : ℤ)) (k : ℤ)).filter (fun h => N ^ 2 / 2 < h.natAbs ∧ h.natAbs ≤ (yScale N 0) ^ 10),
      ‖fProd (DSet N) α h‖ ≤ Real.exp (-(c₀ / 94208) * (K : ℝ)) := by
    intro h hh
    obtain ⟨_, hgtN2, hleY0⟩ := mem_filter.mp hh
    obtain ⟨S_h, hSh_sub, hSh_sum⟩ := range4_dist_sum_ge hK1000 hNcheb hgtN2 hleY0
    exact (norm_fProd_le_exp_of_dist_sum hα_gt1 hc_ge hSh_sub (by positivity) hSh_sum).trans
      (Real.exp_le_exp.mpr (by linarith))
  have hB4 : 1 ≤ (yScale N 0) ^ 10 := by
    have hpos : 0 < (yScale N 0) ^ 10 := by dsimp [N]; unfold yScale blockScale; positivity
    omega
  have h4s := sum_norm_filter_le (k := k) (B := (yScale N 0) ^ 10)
    (P := fun h => N ^ 2 / 2 < h.natAbs ∧ h.natAbs ≤ (yScale N 0) ^ 10)
    (g := fProd (DSet N) α) (U := Real.exp (-(c₀ / 94208) * (K : ℝ)))
    (by positivity) hB4 (fun _ hh => (mem_filter.mp hh).2.2) hbd4
  have hY0cast : (((yScale N 0) ^ 10 : ℕ) : ℝ) = (K : ℝ) ^ 100 := by
    dsimp [N]; unfold yScale blockScale; push_cast; ring
  rw [hY0cast] at h4s
  exact h4s.trans (hK₄ K hKK4)

/-- Range 5 sum bound: `∑_{i < N - 1} ∑_{y_i^10 < |h| ≤ R_i / 2} ‖fProd‖ ≤ 1 / 8`. -/
lemma range5_sum_le {N k : ℕ} {α c₀ : ℝ}
    (hNcheb : chebThreshold ≤ N) (hc₀_pos : 0 < c₀)
    (hMscale : Nat.ceil (√(17 / (c₀ * c12))) + 1 ≤ N)
    (hα_gt1 : 1 < α) (hc_ge : c₀ ≤ 8 * (α - 1) / α ^ 2) :
    ∑ i ∈ range (N - 1),
      ∑ h ∈ (Ioc (-(k : ℤ)) (k : ℤ)).filter (fun h => (yScale N i) ^ 10 < h.natAbs ∧ h.natAbs ≤ RPrefix N i / 2),
        ‖fProd (DSet N) α h‖ ≤ 1 / 8 := by
  have hN16 : 16 ≤ N := by unfold chebThreshold at hNcheb; omega
  have hsingle : ∀ i ∈ range (N - 1),
      ∑ h ∈ (Ioc (-(k : ℤ)) (k : ℤ)).filter (fun h => (yScale N i) ^ 10 < h.natAbs ∧ h.natAbs ≤ RPrefix N i / 2),
        ‖fProd (DSet N) α h‖ ≤ Real.exp (-((N + i : ℕ) : ℝ)) := by
    intro i hi
    have hiN : i < N := by rw [mem_range] at hi; omega
    let M : ℕ := blockScale N i
    have hMge_N : N ≤ M := blockScale_ge N i
    have hMcheb : chebThreshold ≤ M := hNcheb.trans hMge_N
    have hbd5 : ∀ h ∈ (Ioc (-(k : ℤ)) (k : ℤ)).filter (fun h => (yScale N i) ^ 10 < h.natAbs ∧ h.natAbs ≤ RPrefix N i / 2),
        ‖fProd (DSet N) α h‖ ≤ Real.exp (-c₀ * (c12 * (M : ℝ) ^ 3)) := by
      intro h hh
      obtain ⟨_, hgtY, hleR⟩ := mem_filter.mp hh
      have hfar : ∀ q : ℤ, ((yScale N i : ℝ)) ^ 10 < |(h : ℝ) - (q : ℝ) * (RPrefix N i : ℝ)| := by
        intro q
        by_cases hq0 : q = 0
        · subst hq0
          simp only [Int.cast_zero, zero_mul, sub_zero]
          have : |(h : ℝ)| = (h.natAbs : ℝ) := by simp
          rw [this]; exact_mod_cast hgtY
        · have hq1 : (1 : ℝ) ≤ |(q : ℝ)| := by exact_mod_cast Int.one_le_abs hq0
          have hRpos : (0 : ℝ) < RPrefix N i := by
            exact_mod_cast Finset.prod_pos (fun _ hq => QSet_pos (QPrefix_subset_QSet hiN hq))
          have h1 : (RPrefix N i : ℝ) ≤ |(q : ℝ) * (RPrefix N i : ℝ)| := by
            rw [abs_mul, abs_of_pos hRpos]; nlinarith
          have h2 : |(h : ℝ)| ≤ (RPrefix N i : ℝ) / 2 := by
            have hle2R : 2 * (h.natAbs : ℝ) ≤ (RPrefix N i : ℝ) := by
              exact_mod_cast (by omega : 2 * h.natAbs ≤ RPrefix N i)
            have : |(h : ℝ)| = (h.natAbs : ℝ) := by simp
            linarith
          have htri : |(q : ℝ) * (RPrefix N i : ℝ)| - |(h : ℝ)| ≤
              |(h : ℝ) - (q : ℝ) * (RPrefix N i : ℝ)| := by
            rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub _ _
          have hy_lt : ((yScale N i : ℝ)) ^ 10 < (RPrefix N i : ℝ) / 2 := by
            have hle_succ : (yScale N i : ℝ) < (yScale N (i + 1) : ℝ) := by
              unfold yScale blockScale; rw [pow_succ 4 i]; push_cast
              have : (0 : ℝ) < (N : ℝ) * (4 : ℝ) ^ i := by positivity
              nlinarith
            exact (pow_lt_pow_left₀ hle_succ (by positivity) (by norm_num)).trans_le
              (yScale_succ_pow_ten_le_half_RPrefix hMcheb)
          linarith
      obtain ⟨S_i, hSi_sub, hSi_sum⟩ := scale_dichotomy_sum_ge hiN hMcheb hfar
      exact norm_fProd_le_exp_of_dist_sum hα_gt1 hc_ge hSi_sub (by have := c12_pos; positivity) hSi_sum
    have hB5 : 1 ≤ RPrefix N i / 2 := by
      have h1 := exp_le_RPrefix hMcheb
      have h2 : (2 : ℝ) ≤ Real.exp (2 * (M : ℝ)) := by
        have : (1 : ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
        linarith [Real.add_one_le_exp (2 * (M : ℝ))]
      have h3 : 2 ≤ RPrefix N i := by exact_mod_cast (h2.trans h1)
      omega
    have h5s := sum_norm_filter_le (k := k) (B := RPrefix N i / 2)
      (P := fun h => (yScale N i) ^ 10 < h.natAbs ∧ h.natAbs ≤ RPrefix N i / 2)
      (g := fProd (DSet N) α) (U := Real.exp (-c₀ * (c12 * (M : ℝ) ^ 3)))
      (by positivity) hB5 (fun _ hh => (mem_filter.mp hh).2.2) hbd5
    have hR5le : 3 * ((RPrefix N i / 2 : ℕ) : ℝ) ≤ Real.exp (16 * (M : ℝ)) := by
      have h1 : ((RPrefix N i / 2 : ℕ) : ℝ) ≤ (RPrefix N i : ℝ) / 2 := by
        have : 2 * ((RPrefix N i / 2 : ℕ) : ℝ) ≤ (RPrefix N i : ℝ) := by
          exact_mod_cast Nat.mul_div_le (RPrefix N i) 2
        linarith
      have h3 : (3 / 2 : ℝ) ≤ Real.exp (4 * (M : ℝ)) := by
        have : (1 : ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
        linarith [Real.add_one_le_exp (4 * (M : ℝ))]
      calc
        3 * ((RPrefix N i / 2 : ℕ) : ℝ) ≤ (3 / 2 : ℝ) * (RPrefix N i : ℝ) := by linarith
        _ ≤ Real.exp (4 * (M : ℝ)) * Real.exp (12 * (M : ℝ)) :=
          mul_le_mul h3 (RPrefix_le_exp N i) (by positivity) (by positivity)
        _ = Real.exp (16 * (M : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
    have hwin := scale_win_of_ge hc₀_pos (hMscale.trans hMge_N)
    have hM_ge_Ni : ((N + i : ℕ) : ℝ) ≤ (M : ℝ) := by
      have hpow : 1 + i ≤ 4 ^ i := by
        rcases i with _ | j
        · norm_num
        · have : 1 ≤ 4 ^ j := Nat.one_le_pow j 4 (by omega)
          rw [pow_succ]; have := nat_le_four_pow j; omega
      have hN1 : 1 ≤ N := by omega
      have hNi : N + i ≤ M := by dsimp [M]; unfold blockScale; nlinarith
      exact_mod_cast hNi
    calc
      ∑ h ∈ (Ioc (-(k : ℤ)) (k : ℤ)).filter (fun h => (yScale N i) ^ 10 < h.natAbs ∧ h.natAbs ≤ RPrefix N i / 2),
          ‖fProd (DSet N) α h‖
        ≤ 3 * ((RPrefix N i / 2 : ℕ) : ℝ) * Real.exp (-c₀ * (c12 * (M : ℝ) ^ 3)) := h5s
      _ ≤ Real.exp (16 * (M : ℝ)) * Real.exp (-c₀ * (c12 * (M : ℝ) ^ 3)) :=
          mul_le_mul_of_nonneg_right hR5le (by positivity)
      _ = Real.exp (16 * (M : ℝ) - c₀ * c12 * (M : ℝ) ^ 3) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-(M : ℝ)) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ Real.exp (-((N + i : ℕ) : ℝ)) := Real.exp_le_exp.mpr (by linarith)
  exact (Finset.sum_le_sum hsingle).trans (sum_exp_neg_shift_le N hN16)

/-- Range 6 sum bound: `∑_{|h| > y_{N-1}^10} ‖fProd‖ ≤ 1 / 8`. -/
lemma range6_sum_le {N k : ℕ} {α c₀ : ℝ}
    (hNcheb : chebThreshold ≤ N) (hc₀_pos : 0 < c₀)
    (hMscale : Nat.ceil (√(17 / (c₀ * c12))) + 1 ≤ N)
    (hm_eq : mVal N = 2 * k) (hα_gt1 : 1 < α) (hc_ge : c₀ ≤ 8 * (α - 1) / α ^ 2) :
    ∑ h ∈ (Ioc (-(k : ℤ)) (k : ℤ)).filter (fun h => (yScale N (N - 1)) ^ 10 < h.natAbs),
        ‖fProd (DSet N) α h‖ ≤ 1 / 8 := by
  have hN4 : 4 ≤ N := by unfold chebThreshold at hNcheb; omega
  let H : Finset ℤ := Ioc (-(k : ℤ)) (k : ℤ)
  let R6 := H.filter (fun h => (yScale N (N - 1)) ^ 10 < h.natAbs)
  let M : ℕ := blockScale N (N - 1)
  have hMge_N : N ≤ M := blockScale_ge N (N - 1)
  have hMcheb : chebThreshold ≤ M := hNcheb.trans hMge_N
  have hbd6 : ∀ h ∈ R6, ‖fProd (DSet N) α h‖ ≤ Real.exp (-c₀ * (c12 * (M : ℝ) ^ 3)) := by
    intro h hh
    obtain ⟨hhH, hgtY⟩ := mem_filter.mp hh
    by_cases hfar : ∀ q : ℤ, ((yScale N (N - 1) : ℝ)) ^ 10 <
        |(h : ℝ) - (q : ℝ) * (RPrefix N (N - 1) : ℝ)|
    · obtain ⟨S_l, hSl_sub, hSl_sum⟩ := scale_dichotomy_sum_ge (by omega : N - 1 < N) hMcheb hfar
      exact norm_fProd_le_exp_of_dist_sum hα_gt1 hc_ge hSl_sub (by have := c12_pos; positivity) hSl_sum
    · push Not at hfar
      obtain ⟨q, hnear⟩ := hfar
      rw [← RFull_eq_RPrefix_last (by omega)] at hnear
      have hbig : ((yScale N (N - 1) : ℝ)) ^ 10 < |(h : ℝ)| := by
        have : |(h : ℝ)| = (h.natAbs : ℝ) := by simp
        rw [this]; exact_mod_cast hgtY
      have hle_m : |(h : ℝ)| ≤ (mVal N : ℝ) / 2 := by
        have hhI := mem_Ioc.mp hhH
        have habs : h.natAbs ≤ k := by omega
        have h1 : |(h : ℝ)| = (h.natAbs : ℝ) := by simp
        have h2 : (mVal N : ℝ) = 2 * (k : ℝ) := by exact_mod_cast hm_eq
        have h3 : (h.natAbs : ℝ) ≤ (k : ℝ) := by exact_mod_cast habs
        linarith
      obtain ⟨S_l, hSl_sub, hSl_sum⟩ := last_scale_near_mult_sum_ge hNcheb hbig hle_m hnear
      exact norm_fProd_le_exp_of_dist_sum hα_gt1 hc_ge hSl_sub (by have := c12_pos; positivity) hSl_sum
  have hR6_card : (R6.card : ℝ) ≤ (mVal N : ℝ) := by
    have h1 : R6.card ≤ H.card := Finset.card_le_card (filter_subset _ _)
    have h2 : H.card = mVal N := by dsimp [H]; rw [Int.card_Ioc]; omega
    exact_mod_cast (h2 ▸ h1)
  have hwin := scale_win_of_ge hc₀_pos (hMscale.trans hMge_N)
  calc
    ∑ h ∈ R6, ‖fProd (DSet N) α h‖
      ≤ ∑ _h ∈ R6, Real.exp (-c₀ * (c12 * (M : ℝ) ^ 3)) := Finset.sum_le_sum hbd6
    _ = (R6.card : ℝ) * Real.exp (-c₀ * (c12 * (M : ℝ) ^ 3)) := by simp
    _ ≤ Real.exp (16 * (M : ℝ)) * Real.exp (-c₀ * (c12 * (M : ℝ) ^ 3)) :=
        mul_le_mul_of_nonneg_right (hR6_card.trans (mVal_le_exp hN4)) (by positivity)
    _ = Real.exp (16 * (M : ℝ) - c₀ * c12 * (M : ℝ) ^ 3) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (-(M : ℝ)) := Real.exp_le_exp.mpr (by linarith)
    _ ≤ 1 / 8 := by
        have hM8 : (8 : ℝ) ≤ (M : ℝ) := by
          have : 8 ≤ M := by unfold chebThreshold at hMcheb; omega
          exact_mod_cast this
        have hexpM : (8 : ℝ) ≤ Real.exp (M : ℝ) := by linarith [Real.add_one_le_exp (M : ℝ)]
        rw [Real.exp_neg, inv_eq_one_div]
        exact one_div_le_one_div_of_le (by norm_num) hexpM

/-- Combine major and minor arcs to prove `1 / 2 ≤ ∑_{h ∈ Ioc (-k) k} (fProd (DSet (K^5)) α h).re`. -/
private lemma sum_re_ge_half {K k X₃ K₄ : ℕ} {α c₀ : ℝ}
    (hk_pos : 0 < k) (hm_eq : mVal (K ^ 5) = 2 * k)
    (hK1000 : 1000 ≤ K) (hNcheb : chebThreshold ≤ K ^ 5)
    (hKX3 : (X₃ + 1) ^ 2 ≤ K) (hKK4 : K₄ ≤ K)
    (hc₀_pos : 0 < c₀)
    (hMscale : Nat.ceil (√(17 / (c₀ * c12))) + 1 ≤ K ^ 5)
    (hα_gt1 : 1 < α) (hc_ge : c₀ ≤ 8 * (α - 1) / α ^ 2)
    (hX₃ : ∀ X : ℕ, X₃ ≤ X →
      (3 * (4 : ℝ) ^ 10) * (X : ℝ) ^ 20 * Real.exp (-(c₀ / 5120) * (X : ℝ)) ≤ 1 / 8)
    (hK₄ : ∀ X : ℕ, K₄ ≤ X →
      3 * (X : ℝ) ^ 100 * Real.exp (-(c₀ / 94208) * (X : ℝ)) ≤ 1 / 8) :
    1 / 2 ≤ ∑ h ∈ Ioc (-(k : ℤ)) (k : ℤ), (fProd (DSet (K ^ 5)) α h).re := by
  let N : ℕ := K ^ 5
  have hα_pos : 0 < α := by linarith
  let H : Finset ℤ := Ioc (-(k : ℤ)) (k : ℤ)
  let R3 := H.filter (fun h => K ^ 8 < h.natAbs ∧ h.natAbs ≤ N ^ 2 / 2)
  let R4 := H.filter (fun h => N ^ 2 / 2 < h.natAbs ∧ h.natAbs ≤ (yScale N 0) ^ 10)
  let R5 : ℕ → Finset ℤ := fun i =>
    H.filter (fun h => (yScale N i) ^ 10 < h.natAbs ∧ h.natAbs ≤ RPrefix N i / 2)
  let R6 := H.filter (fun h => (yScale N (N - 1)) ^ 10 < h.natAbs)
  have hR3_sum : ∑ h ∈ R3, ‖fProd (DSet N) α h‖ ≤ 1 / 8 :=
    range3_sum_le hK1000 hNcheb hKX3 hα_gt1 hc_ge hX₃
  have hR4_sum : ∑ h ∈ R4, ‖fProd (DSet N) α h‖ ≤ 1 / 8 :=
    range4_sum_le hK1000 hNcheb hKK4 hα_gt1 hc_ge hK₄
  have hR5_sum : ∑ i ∈ range (N - 1), ∑ h ∈ R5 i, ‖fProd (DSet N) α h‖ ≤ 1 / 8 :=
    range5_sum_le hNcheb hc₀_pos hMscale hα_gt1 hc_ge
  have hR6_sum : ∑ h ∈ R6, ‖fProd (DSet N) α h‖ ≤ 1 / 8 :=
    range6_sum_le hNcheb hc₀_pos hMscale hm_eq hα_gt1 hc_ge
  let BigH : Finset ℤ := H.filter (fun h => K ^ 8 < h.natAbs)
  have hBigH_cover : BigH ⊆ R3 ∪ R4 ∪ ((range (N - 1)).biUnion R5) ∪ R6 := by
    intro h hh
    obtain ⟨hhH, hgt8⟩ := mem_filter.mp hh
    by_cases h3 : h.natAbs ≤ N ^ 2 / 2
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hhH, hgt8, h3⟩)))
    · by_cases h4 : h.natAbs ≤ (yScale N 0) ^ 10
      · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hhH, by omega, h4⟩)))
      · by_cases h6 : (yScale N (N - 1)) ^ 10 < h.natAbs
        · exact mem_union_right _ (mem_filter.mpr ⟨hhH, h6⟩)
        · push Not at h3 h4 h6
          have hexj : ∃ j, j ≤ N - 1 ∧ h.natAbs ≤ (yScale N j) ^ 10 := ⟨N - 1, le_rfl, h6⟩
          let j₀ := Nat.find hexj
          have hj₀ : j₀ ≤ N - 1 ∧ h.natAbs ≤ (yScale N j₀) ^ 10 := Nat.find_spec hexj
          have hj₀_pos : 0 < j₀ := by
            by_contra h0
            have h0eq : j₀ = 0 := by omega
            rw [h0eq] at hj₀
            omega
          let i := j₀ - 1
          have hi : i < N - 1 := by omega
          have hgt_i : (yScale N i) ^ 10 < h.natAbs := by
            have hnot := Nat.find_min hexj (by omega : i < j₀)
            push Not at hnot; exact hnot (by omega)
          have hle_succ : h.natAbs ≤ (yScale N (i + 1)) ^ 10 := by
            simpa [i, Nat.sub_add_cancel hj₀_pos] using hj₀.2
          have hoverlap : (yScale N (i + 1)) ^ 10 ≤ RPrefix N i / 2 := by
            have h1 := yScale_succ_pow_ten_le_half_RPrefix (hNcheb.trans (blockScale_ge N i))
            have h2 : 2 * ((yScale N (i + 1) : ℝ)) ^ 10 ≤ (RPrefix N i : ℝ) := by linarith
            have h3 : 2 * (yScale N (i + 1)) ^ 10 ≤ RPrefix N i := by exact_mod_cast h2
            omega
          exact mem_union_left _ (mem_union_right _
            (mem_biUnion.mpr ⟨i, mem_range.mpr hi, mem_filter.mpr ⟨hhH, hgt_i, hle_succ.trans hoverlap⟩⟩))
  have hBigH_sum : ∑ h ∈ BigH, ‖fProd (DSet N) α h‖ ≤ 1 / 2 := by
    have hunion_le : ∀ (A B : Finset ℤ),
        ∑ h ∈ A ∪ B, ‖fProd (DSet N) α h‖ ≤
          ∑ h ∈ A, ‖fProd (DSet N) α h‖ + ∑ h ∈ B, ‖fProd (DSet N) α h‖ := by
      intro A B
      have hu := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := fun h => ‖fProd (DSet N) α h‖)
      have hi : 0 ≤ ∑ h ∈ A ∩ B, ‖fProd (DSet N) α h‖ := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
      linarith
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun h => ‖fProd (DSet N) α h‖)
      hBigH_cover (fun _ _ _ => norm_nonneg _)
    have hbiU : ∑ h ∈ (range (N - 1)).biUnion R5, ‖fProd (DSet N) α h‖ ≤
        ∑ i ∈ range (N - 1), ∑ h ∈ R5 i, ‖fProd (DSet N) α h‖ := by
      have hgen : ∀ s : Finset ℕ,
          ∑ h ∈ s.biUnion R5, ‖fProd (DSet N) α h‖ ≤
            ∑ i ∈ s, ∑ h ∈ R5 i, ‖fProd (DSet N) α h‖ := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a t hat ih =>
          rw [Finset.biUnion_insert, Finset.sum_insert hat]
          exact (hunion_le (R5 a) (t.biUnion R5)).trans (add_le_add le_rfl ih)
      exact hgen (range (N - 1))
    have h2 := hunion_le (R3 ∪ R4 ∪ (range (N - 1)).biUnion R5) R6
    have h3 := hunion_le (R3 ∪ R4) ((range (N - 1)).biUnion R5)
    have h4 := hunion_le R3 R4
    linarith
  have hsplit : ∑ h ∈ H, (fProd (DSet N) α h).re =
      ∑ h ∈ H.filter (fun h => h.natAbs ≤ K ^ 8), (fProd (DSet N) α h).re +
        ∑ h ∈ BigH, (fProd (DSet N) α h).re := by
    have h1 := (Finset.sum_filter_add_sum_filter_not H (fun h => h.natAbs ≤ K ^ 8)
      (fun h => (fProd (DSet N) α h).re)).symm
    rw [h1]; congr 2; ext h; simp only [BigH, mem_filter, not_le]
  have hsmall_ge1 : 1 ≤ ∑ h ∈ H.filter (fun h => h.natAbs ≤ K ^ 8), (fProd (DSet N) α h).re := by
    have h0in : (0 : ℤ) ∈ H.filter (fun h => h.natAbs ≤ K ^ 8) :=
      mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, by simp⟩
    have hsingle := Finset.single_le_sum (f := fun h => (fProd (DSet N) α h).re)
      (fun h hh => range2_re_nonneg hK1000 hα_gt1 (mem_filter.mp hh).2) h0in
    rwa [fProd_zero (DSet N) hα_pos.ne', Complex.one_re] at hsingle
  have hbig_ge : -(1 / 2 : ℝ) ≤ ∑ h ∈ BigH, (fProd (DSet N) α h).re := by
    have h1 : ∑ h ∈ BigH, -(‖fProd (DSet N) α h‖) ≤ ∑ h ∈ BigH, (fProd (DSet N) α h).re :=
      Finset.sum_le_sum (fun h _ => by linarith [(abs_le.mp (Complex.abs_re_le_norm (fProd (DSet N) α h))).1])
    rw [Finset.sum_neg_distrib] at h1; linarith
  linarith

private lemma recipSum_le_of_subset {A B : Finset ℕ} (h : A ⊆ B) :
    recipSum A ≤ recipSum B :=
  Finset.sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => by positivity)

private lemma DSet_subset_ZSet (N : ℕ) : DSet N ⊆ ZSet N := sdiff_subset

/-- Since `0 ≤ recipSum D' < 1` and `0 < b < 1`, congruence mod 1 forces `recipSum D' = b`. -/
private lemma recipSum_eq_of_congr_mod_one {N : ℕ} {b : ℝ} (hm_ne0 : mVal N ≠ 0)
    (hb_pos : 0 < b) (hb_lt1 : b < 1) {D' : Finset ℕ} (hsub : D' ⊆ DSet N)
    (hcongr : ∃ q : ℤ, (mVal N : ℝ) * (recipSum D' - b) = (mVal N : ℝ) * (q : ℝ)) :
    recipSum D' = b := by
  obtain ⟨q, hq⟩ := hcongr
  have hm0 : (mVal N : ℝ) ≠ 0 := by exact_mod_cast hm_ne0
  have hdiff : recipSum D' - b = (q : ℝ) := mul_left_cancel₀ hm0 hq
  have hD'_lt1 : recipSum D' < 1 := by
    have hle : recipSum D' ≤ recipSum (ZSet N) :=
      recipSum_le_of_subset (hsub.trans (DSet_subset_ZSet N))
    linarith [recipSum_ZSet_lt N]
  have hD'_nn : 0 ≤ recipSum D' := Finset.sum_nonneg (fun _ _ => by positivity)
  have hq_gtZ : (-1 : ℤ) < q := by exact_mod_cast (by linarith : (-1 : ℝ) < (q : ℝ))
  have hq_ltZ : q < 1 := by exact_mod_cast (by linarith : (q : ℝ) < 1)
  have hq0 : q = 0 := by omega
  rw [hq0, Int.cast_zero] at hdiff
  linarith

/-- Parameterized core of `exists_two_subsets_eq_sum`, keeping `K` abstract for fast elaboration. -/
private lemma exists_two_subsets_eq_sum_of_K {x₀ y₀ K X₃ K₄ : ℕ} {ε α_max c₀ δ₀ : ℝ}
    (hε_eq : ε = min (1 / 100) (1 / (10 * (x₀ : ℝ))))
    (hαmax_eq : α_max = max (y₀ : ℝ) 10)
    (hc₀_eq : c₀ = ε / α_max ^ 2)
    (hδ₀_eq : δ₀ = min (ε / 8) (1 / α_max))
    (hε_pos : 0 < ε) (hc₀_pos : 0 < c₀) (hδ₀_pos : 0 < δ₀)
    (hK1000 : 1000 ≤ K) (hKX3 : (X₃ + 1) ^ 2 ≤ K) (hKK4 : K₄ ≤ K)
    (hKcheb : chebThreshold ≤ K)
    (hKMscale : Nat.ceil (√(17 / (c₀ * c12))) + 1 ≤ K)
    (hKMfin : Nat.ceil ((21000 / Real.log (1 + δ₀)) ^ 2) + 1 ≤ K)
    (hX₃ : ∀ X : ℕ, X₃ ≤ X →
      (3 * (4 : ℝ) ^ 10) * (X : ℝ) ^ 20 * Real.exp (-(c₀ / 5120) * (X : ℝ)) ≤ 1 / 8)
    (hK₄ : ∀ X : ℕ, K₄ ≤ X →
      3 * (X : ℝ) ^ 100 * Real.exp (-(c₀ / 94208) * (X : ℝ)) ≤ 1 / 8)
    {Y_fin : Finset ℕ} (hYsub : Y_fin ⊆ ZSet (K ^ 5))
    (hx₀ : x₀ ∈ ZSet (K ^ 5) \ Y_fin) (hy₀ : y₀ ∈ Y_fin) :
    ∃ S D₁ D₂ : Finset ℕ, S ⊆ ESmall (K ^ 5) ∧ D₁ ⊆ DSet (K ^ 5) ∧ D₂ ⊆ DSet (K ^ 5) ∧ D₁ ≠ D₂ ∧
      recipSum D₁ = recipSum Y_fin - recipSum S ∧
      recipSum D₂ = recipSum Y_fin - recipSum S := by
  let N : ℕ := K ^ 5
  have hKN : K ≤ N := Nat.le_self_pow (by norm_num) K
  have hN300 : 300 ≤ N := by omega
  have hNcheb : chebThreshold ≤ N := hKcheb.trans hKN
  obtain ⟨S, hSsub, hb_pos, hα_low, hα_high, hint_b⟩ := greedy_pullback hN300 hYsub hx₀ hy₀
  generalize ha_eq : recipSum (DSet N) = a at hα_low hα_high
  generalize hb_eq : recipSum Y_fin - recipSum S = b at hb_pos hα_low hα_high hint_b
  generalize hα_eq : a / b = α at hα_low hα_high
  rw [← hε_eq] at hα_low
  rw [← hαmax_eq] at hα_high
  have hα_gt1 : 1 < α := by linarith
  have hα_pos : 0 < α := by linarith
  have ha_eq_mul : a = α * b := by
    have h := hα_eq.symm
    rw [eq_div_iff hb_pos.ne'] at h
    exact h.symm
  have ha_ne0 : a ≠ 0 := by
    have : 0 < α * b := mul_pos hα_pos hb_pos
    linarith
  have hc_ge : c₀ ≤ 8 * (α - 1) / α ^ 2 := by
    rw [hc₀_eq]
    calc
      ε / α_max ^ 2 ≤ 8 * (α - 1) / α_max ^ 2 :=
        div_le_div_of_nonneg_right (by linarith) (sq_nonneg α_max)
      _ ≤ 8 * (α - 1) / α ^ 2 :=
        div_le_div_of_nonneg_left (by linarith) (pow_pos hα_pos 2)
          (pow_le_pow_left₀ hα_pos.le hα_high 2)
  obtain ⟨k, hk_pos, hm_eq⟩ := mVal_even_pos (by omega : 2 ≤ N)
  have hdvd_D : ∀ d ∈ DSet N, d ∣ 2 * k := fun d hd => hm_eq ▸ dvd_mVal_of_mem_ZSet (mem_sdiff.mp hd).1
  have hr_eq : recipSum (DSet N) / α = b := by
    rw [ha_eq, ha_eq_mul, mul_div_cancel_left₀ b hα_pos.ne']
  have hF_id := weightedSolCount_eq_sum_re hk_pos hdvd_D hα_pos hr_eq (hm_eq ▸ hint_b)
  have hsum_re_ge : 1 / 2 ≤ ∑ h ∈ Ioc (-(k : ℤ)) (k : ℤ), (fProd (DSet N) α h).re :=
    sum_re_ge_half hk_pos hm_eq hK1000 hNcheb hKX3 hKK4 hc₀_pos (hKMscale.trans hKN)
      hα_gt1 hc_ge hX₃ hK₄
  have hratio_ge : 1 + δ₀ ≤ α / max 1 (α - 1) := by
    have hδ1 : δ₀ ≤ ε / 8 := hδ₀_eq ▸ min_le_left _ _
    have hδ2 : δ₀ ≤ 1 / α_max := hδ₀_eq ▸ min_le_right _ _
    by_cases hα2 : α ≤ 2
    · rw [max_eq_left (by linarith : α - 1 ≤ 1), div_one]
      linarith
    · push Not at hα2
      rw [max_eq_right (by linarith : 1 ≤ α - 1)]
      have h1 : α / (α - 1) = 1 + 1 / (α - 1) := by
        have hne : α - 1 ≠ 0 := by linarith
        field_simp [hne]; ring
      rw [h1]
      have h2 := one_div_le_one_div_of_le (by linarith : 0 < α - 1) (by linarith : α - 1 ≤ α_max)
      linarith
  have hpow_gt := main_term_beats_two_mVal hNcheb hδ₀_pos hratio_ge (hKMfin.trans hKN)
  have hsol_ge2 : 2 ≤ solCount (DSet N) (mVal N) b := by
    have hF_ge : α ^ (DSet N).card / (2 * (mVal N : ℝ)) ≤ weightedSolCount (DSet N) (mVal N) b α := by
      rw [hm_eq, hF_id]
      have hnn : 0 ≤ α ^ (DSet N).card / ((2 * k : ℕ) : ℝ) :=
        div_nonneg (pow_nonneg hα_pos.le _) (Nat.cast_nonneg _)
      have h1 := mul_le_mul_of_nonneg_left hsum_re_ge hnn
      linarith [show α ^ (DSet N).card / (2 * ((2 * k : ℕ) : ℝ)) =
        (α ^ (DSet N).card / ((2 * k : ℕ) : ℝ)) * (1 / 2) by ring]
    have hF_le := weightedSolCount_le (DSet N) (mVal N) (r := b) hα_gt1
    have hmax_pos : 0 < max 1 (α - 1) := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hpow_max_pos : 0 < (max 1 (α - 1)) ^ (DSet N).card := pow_pos hmax_pos _
    have hmpos : (0 : ℝ) < mVal N := by exact_mod_cast (by omega : 0 < mVal N)
    have hgt : (max 1 (α - 1)) ^ (DSet N).card < α ^ (DSet N).card / (2 * (mVal N : ℝ)) := by
      rw [lt_div_iff₀ (mul_pos (by norm_num) hmpos)]
      rw [div_pow, lt_div_iff₀ hpow_max_pos] at hpow_gt
      linarith
    have hprod_lt : (max 1 (α - 1)) ^ (DSet N).card * 1 <
        (max 1 (α - 1)) ^ (DSet N).card * (solCount (DSet N) (mVal N) b : ℝ) := by linarith
    have hsol_gt1 : (1 : ℝ) < (solCount (DSet N) (mVal N) b : ℝ) :=
      lt_of_mul_lt_mul_left hprod_lt hpow_max_pos.le
    have : 1 < solCount (DSet N) (mVal N) b := by exact_mod_cast hsol_gt1
    omega
  have hb_lt1 : b < 1 := by
    have hD_lt1 : recipSum (DSet N) < 1 := by
      have hle : recipSum (DSet N) ≤ recipSum (ZSet N) :=
        recipSum_le_of_subset (DSet_subset_ZSet N)
      linarith [recipSum_ZSet_lt N]
    have hba : b < a := by rw [ha_eq_mul]; exact lt_mul_of_one_lt_left hb_pos hα_gt1
    rw [ha_eq] at hD_lt1; linarith
  classical
  unfold solCount at hsol_ge2
  obtain ⟨D₁, hD₁, D₂, hD₂, hne⟩ := Finset.one_lt_card.mp (lt_of_lt_of_le (by norm_num) hsol_ge2)
  obtain ⟨hD₁p, hD₁q⟩ := mem_filter.mp hD₁
  obtain ⟨hD₂p, hD₂q⟩ := mem_filter.mp hD₂
  have hD₁sub : D₁ ⊆ DSet N := mem_powerset.mp hD₁p
  have hD₂sub : D₂ ⊆ DSet N := mem_powerset.mp hD₂p
  have hm_ne0 : mVal N ≠ 0 := by omega
  have hD₁eq : recipSum D₁ = b := recipSum_eq_of_congr_mod_one hm_ne0 hb_pos hb_lt1 hD₁sub hD₁q
  have hD₂eq : recipSum D₂ = b := recipSum_eq_of_congr_mod_one hm_ne0 hb_pos hb_lt1 hD₂sub hD₂q
  exact ⟨S, D₁, D₂, hSsub, hD₁sub, hD₂sub, hne, hb_eq ▸ hD₁eq, hb_eq ▸ hD₂eq⟩

/-- Main circle-method theorem for squares: for any `x₀, y₀ ≥ 4`, there exists `N ≥ max x₀ y₀`
    such that for any `Y_fin ⊆ ZSet N` with `x₀ ∈ ZSet N \ Y_fin` and `y₀ ∈ Y_fin`,
    there exist `S ⊆ ESmall N` and two distinct subsets `D₁, D₂ ⊆ DSet N` with
    `recipSum D₁ = recipSum Y_fin - recipSum S` and `recipSum D₂ = recipSum Y_fin - recipSum S`. -/
theorem exists_two_subsets_eq_sum {x₀ y₀ : ℕ} (hx₀4 : 4 ≤ x₀) (hy₀4 : 4 ≤ y₀) :
    ∃ N : ℕ, max x₀ y₀ ≤ N ∧ 300 ≤ N ∧
      ∀ Y_fin : Finset ℕ, Y_fin ⊆ ZSet N → x₀ ∈ ZSet N \ Y_fin → y₀ ∈ Y_fin →
        ∃ S D₁ D₂ : Finset ℕ, S ⊆ ESmall N ∧ D₁ ⊆ DSet N ∧ D₂ ⊆ DSet N ∧ D₁ ≠ D₂ ∧
          recipSum D₁ = recipSum Y_fin - recipSum S ∧
          recipSum D₂ = recipSum Y_fin - recipSum S := by
  let ε : ℝ := min (1 / 100) (1 / (10 * (x₀ : ℝ)))
  let α_max : ℝ := max (y₀ : ℝ) 10
  have hx₀pos : (0 : ℝ) < x₀ := by exact_mod_cast (by omega : 0 < x₀)
  have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
  have hαmax_pos : 0 < α_max := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  let c₀ : ℝ := ε / α_max ^ 2
  have hc₀_pos : 0 < c₀ := by positivity
  let δ₀ : ℝ := min (ε / 8) (1 / α_max)
  have hδ₀_pos : 0 < δ₀ := lt_min (by positivity) (by positivity)
  obtain ⟨X₃, hX₃⟩ := exists_poly_mul_exp_le (A := 3 * (4 : ℝ) ^ 10) (B := c₀ / 5120)
    (by positivity) (by positivity) 20
  obtain ⟨K₄, hK₄⟩ := exists_poly_mul_exp_le (A := 3) (B := c₀ / 94208)
    (by norm_num) (by positivity) 100
  let M_scale : ℕ := Nat.ceil (√(17 / (c₀ * c12))) + 1
  let M_fin : ℕ := Nat.ceil ((21000 / Real.log (1 + δ₀)) ^ 2) + 1
  let K : ℕ := max (max (max 1000 (max x₀ y₀)) (max ((X₃ + 1) ^ 2) K₄))
    (max (max chebThreshold M_scale) M_fin)
  have hK1000 : 1000 ≤ K := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hKxy : max x₀ y₀ ≤ K := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hKX3 : (X₃ + 1) ^ 2 ≤ K := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
  have hKK4 : K₄ ≤ K := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
  have hKcheb : chebThreshold ≤ K := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
  have hKMscale : M_scale ≤ K := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
  have hKMfin : M_fin ≤ K := le_trans (le_max_right _ _) (le_max_right _ _)
  have hKN : K ≤ K ^ 5 := Nat.le_self_pow (by norm_num) K
  refine ⟨K ^ 5, hKxy.trans hKN, by omega, fun Y_fin hYsub hx₀ hy₀ =>
    exists_two_subsets_eq_sum_of_K rfl rfl rfl rfl hε_pos hc₀_pos hδ₀_pos
      hK1000 hKX3 hKK4 hKcheb hKMscale hKMfin hX₃ hK₄ hYsub hx₀ hy₀⟩

end OpenProofs.Lib.SquaresP1
