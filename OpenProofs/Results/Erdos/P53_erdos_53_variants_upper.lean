import FormalConjectures.ErdosProblems.«53»

/-!
# `Erdos53.erdos_53.variants.upper`

Upstream: `Erdos53.erdos_53.variants.upper` (category research solved), `FormalConjectures/ErdosProblems/53.lean` line 79.
Proof idea: Erdős–Szemerédi (1983, Theorem 2) smooth-number box construction using only elementary
Chebyshev bounds (`Chebyshev.pi_ge` and `primorial_le_four_pow`). Given `N`, pick
`P = max N ⌈exp 200⌉₊`, `L = log P`, and `r = ⌊P / (4 L)⌋₊`. Since `π(P) ≥ P / (4 L)`, select a
subset `Q` of `r` primes `≤ P` and let `A = {∏_{p ∈ Q} p^{e p} | e : Q → Fin r} ⊂ ℤ`.
Unique prime factorization gives `|A| = r^r ≥ r^2 ≥ P ≥ N`, with `log |A| = r log r ≥ P / 16`
and `log log |A| ≤ 2 L`, so `(log |A|)^2 / log log |A| ≥ P^2 / (512 L)`. Every element of `A` is
at most `(primorial P)^r ≤ 4^{P r}`, so nonempty subset sums lie in `[1, r^r * 4^{P r}]` of size
`≤ exp ((3 / 4) P^2 / L)`. Every nonempty subset product is `∏_{p ∈ Q} p^{E p}` with
`E p ≤ |A| (r - 1) < r^{r + 1}`, giving at most `r^{r (r + 1)} ≤ exp ((1 / 8) P^2 / L)` products.
Summing yields `|(sumsAndProducts A)| ≤ exp (2 P^2 / L) ≤ exp (1024 (log |A|)^2 / log log |A|)`.
-/

open Erdos53

namespace OpenProofs.Erdos53

private lemma e53_box_exists {P r : ℕ} (hr : 2 ≤ r) (Q : Finset ℕ)
    (hQcard : Q.card = r) (hQprime : ∀ p ∈ Q, p.Prime) (hQprod : ∏ p ∈ Q, p ≤ 4 ^ P) :
    ∃ A : Finset ℤ, A.card = r ^ r ∧
      (sumsAndProducts A).card ≤ r ^ r * 4 ^ (P * r) + r ^ ((r + 1) * r) := by
  classical
  have hQp : ∀ p : Q, p.val.Prime := fun p => hQprime p.val p.property
  let prodOf : (Q → ℕ) → ℕ := fun e => ∏ p : Q, p.val ^ e p
  have hprod_inj : Function.Injective prodOf := by
    intro e₁ e₂ h
    funext p
    have heval : ∀ (e : Q → ℕ), (prodOf e).factorization p.val = e p := fun e => by
      dsimp only [prodOf]
      rw [Nat.factorization_prod (fun q _ => pow_ne_zero _ (hQp q).ne_zero),
        Finsupp.finsetSum_apply, Finset.sum_eq_single p]
      · rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
          (hQp p).factorization, Finsupp.single_eq_same, mul_one]
      · intro q _ hqp
        have hne_val : q.val ≠ p.val := fun hv => hqp (Subtype.ext hv)
        rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, (hQp q).factorization]
        simp [hne_val]
      · intro hp; exact absurd (Finset.mem_univ p) hp
    rw [← heval e₁, ← heval e₂, h]
  let fA : (Q → Fin r) → ℤ := fun e => (prodOf (fun p => (e p).val) : ℤ)
  have hfA_inj : Function.Injective fA := fun e₁ e₂ h => by
    have hfun := hprod_inj (Int.ofNat.inj h)
    funext p
    exact Fin.ext (congrFun hfun p)
  let A : Finset ℤ := Finset.univ.image fA
  have hAcard : A.card = r ^ r := by
    rw [Finset.card_image_of_injective _ hfA_inj, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_coe, hQcard]
  have hQ_prod_le : ∏ p : Q, p.val ≤ 4 ^ P := by
    have hcoe : ∏ p : Q, p.val = ∏ p ∈ Q, p := Finset.prod_coe_sort Q id
    rw [hcoe]; exact hQprod
  have ha_bounds : ∀ a ∈ A, (1 : ℤ) ≤ a ∧ a ≤ ((4 ^ (P * r) : ℕ) : ℤ) := by
    intro a ha
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp ha
    dsimp only [fA, prodOf]
    constructor
    · exact_mod_cast Finset.prod_pos fun p _ => pow_pos (hQp p).pos _
    · have hleN : ∏ p : Q, p.val ^ (e p).val ≤ 4 ^ (P * r) := by
        calc ∏ p : Q, p.val ^ (e p).val
            ≤ ∏ p : Q, p.val ^ r := Finset.prod_le_prod' fun p _ =>
              Nat.pow_le_pow_right (hQp p).pos (e p).isLt.le
          _ = (∏ p : Q, p.val) ^ r := Finset.prod_pow _ _ _
          _ ≤ (4 ^ P) ^ r := Nat.pow_le_pow_left hQ_prod_le r
          _ = 4 ^ (P * r) := (pow_mul 4 P r).symm
      exact_mod_cast hleN
  let sumSet := (A.powerset.erase ∅).image fun B => ∑ b ∈ B, b
  let prodSet := (A.powerset.erase ∅).image fun B => ∏ b ∈ B, b
  have hsum_card : sumSet.card ≤ r ^ r * 4 ^ (P * r) := by
    have hsub : sumSet ⊆ Finset.Icc (1 : ℤ) ((r ^ r * 4 ^ (P * r) : ℕ) : ℤ) := by
      intro s hs
      obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hs
      have hBne : B.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hB)
      have hBA : B ⊆ A := Finset.mem_powerset.mp (Finset.mem_of_mem_erase hB)
      refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
      · obtain ⟨b₀, hb₀⟩ := hBne
        calc (1 : ℤ) ≤ b₀ := (ha_bounds b₀ (hBA hb₀)).1
          _ ≤ ∑ b ∈ B, b := Finset.single_le_sum (f := fun b : ℤ => b)
              (fun b hb => by linarith [(ha_bounds b (hBA hb)).1]) hb₀
      · calc ∑ b ∈ B, b
            ≤ ∑ _b ∈ B, ((4 ^ (P * r) : ℕ) : ℤ) :=
              Finset.sum_le_sum fun b hb => (ha_bounds b (hBA hb)).2
          _ = (B.card : ℤ) * ((4 ^ (P * r) : ℕ) : ℤ) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (A.card : ℤ) * ((4 ^ (P * r) : ℕ) : ℤ) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hBA) (by positivity)
          _ = ((r ^ r * 4 ^ (P * r) : ℕ) : ℤ) := by rw [hAcard, Nat.cast_mul]
    exact (Finset.card_le_card hsub).trans (by rw [Int.card_Icc]; omega)
  let gP : (Q → Fin (r ^ (r + 1))) → ℤ := fun E => (prodOf (fun p => (E p).val) : ℤ)
  have hcast_prod : ∀ e : Q → ℕ, (prodOf e : ℤ) = ∏ p : Q, (p.val : ℤ) ^ e p := fun e => by
    dsimp only [prodOf]
    rw [Nat.cast_prod]
    exact Finset.prod_congr rfl fun p _ => Nat.cast_pow _ _
  have hprod_card : prodSet.card ≤ r ^ ((r + 1) * r) := by
    let inv : ℤ → (Q → Fin r) := fun b =>
      if h : ∃ e : Q → Fin r, fA e = b then h.choose else fun _ => ⟨0, by omega⟩
    have hinv_eq : ∀ b ∈ A, fA (inv b) = b := fun b hb => by
      obtain ⟨e, _, he⟩ := Finset.mem_image.mp hb
      have hex : ∃ e : Q → Fin r, fA e = b := ⟨e, he⟩
      dsimp only [inv]; rw [dif_pos hex]; exact hex.choose_spec
    have hsub : prodSet ⊆ Finset.univ.image gP := by
      intro z hz
      obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hz
      have hBA : B ⊆ A := Finset.mem_powerset.mp (Finset.mem_of_mem_erase hB)
      let Enat : Q → ℕ := fun p => ∑ b ∈ B, (inv b p).val
      have hElt : ∀ p : Q, Enat p < r ^ (r + 1) := fun p => by
        have hle : Enat p ≤ B.card * (r - 1) := by
          calc Enat p ≤ ∑ _b ∈ B, (r - 1) := Finset.sum_le_sum fun b _ => by
                have := (inv b p).isLt; omega
            _ = B.card * (r - 1) := by rw [Finset.sum_const, smul_eq_mul]
        have hB_le : B.card ≤ r ^ r := by rw [← hAcard]; exact Finset.card_le_card hBA
        have h1 : B.card * (r - 1) ≤ r ^ r * (r - 1) := Nat.mul_le_mul_right _ hB_le
        have h2 : r ^ (r + 1) = r ^ r * (r - 1) + r ^ r := by
          calc r ^ (r + 1) = r ^ r * r := pow_succ r r
            _ = r ^ r * ((r - 1) + 1) := by rw [Nat.sub_add_cancel (by omega)]
            _ = r ^ r * (r - 1) + r ^ r := by ring
        have hpos_rr : 0 < r ^ r := pow_pos (by omega) r
        omega
      refine Finset.mem_image.mpr ⟨fun p => ⟨Enat p, hElt p⟩, Finset.mem_univ _, ?_⟩
      symm
      calc ∏ b ∈ B, b
          = ∏ b ∈ B, ∏ p : Q, (p.val : ℤ) ^ (inv b p).val :=
              Finset.prod_congr rfl fun b hb =>
                (hinv_eq b (hBA hb)).symm.trans (hcast_prod (fun p => (inv b p).val))
        _ = ∏ p : Q, ∏ b ∈ B, (p.val : ℤ) ^ (inv b p).val := Finset.prod_comm
        _ = ∏ p : Q, (p.val : ℤ) ^ (Enat p) :=
              Finset.prod_congr rfl fun p _ => Finset.prod_pow_eq_pow_sum _ _ _
        _ = gP (fun p => ⟨Enat p, hElt p⟩) := (hcast_prod Enat).symm
    calc prodSet.card ≤ (Finset.univ.image gP).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Q → Fin (r ^ (r + 1)))).card := Finset.card_image_le
      _ = (r ^ (r + 1)) ^ r := by
          rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, hQcard]
      _ = r ^ ((r + 1) * r) := (pow_mul r (r + 1) r).symm
  refine ⟨A, hAcard, ?_⟩
  unfold sumsAndProducts
  exact (Finset.card_union_le sumSet prodSet).trans (Nat.add_le_add hsum_card hprod_card)

theorem erdos_53.variants.upper : ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, ∃ A : Finset ℤ, N ≤ A.card ∧
    ((sumsAndProducts A).card : ℝ) ≤
      Real.exp (c * Real.log A.card ^ 2 / Real.log (Real.log A.card)) := by
  classical
  refine ⟨1024, by norm_num, fun N => ?_⟩
  let P : ℕ := max N ⌈Real.exp 200⌉₊
  have hPN : N ≤ P := le_max_left _ _
  have hPe : Real.exp 200 ≤ (P : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right N _)
  have hP_pos : (0 : ℝ) < (P : ℝ) := lt_of_lt_of_le (Real.exp_pos 200) hPe
  let L : ℝ := Real.log (P : ℝ)
  have hL200 : 200 ≤ L := by
    have := Real.log_le_log (Real.exp_pos 200) hPe
    rwa [Real.log_exp] at this
  have hL_pos : 0 < L := by linarith
  have hexp_half : Real.exp (L / 2) = Real.sqrt (P : ℝ) := by
    have hsq : Real.exp (L / 2) ^ 2 = (P : ℝ) := by
      rw [sq, ← Real.exp_add, show L / 2 + L / 2 = L by ring, Real.exp_log hP_pos]
    rw [← Real.sqrt_sq (Real.exp_pos (L / 2)).le, hsq]
  have h8L_le_sqP : 8 * L ≤ Real.sqrt (P : ℝ) := by
    let u : ℝ := L / 4
    have hu : 50 ≤ u := by dsimp only [u]; linarith
    have h1 : u + 1 ≤ Real.exp u := Real.add_one_le_exp u
    have h2 : Real.exp (L / 2) = Real.exp u ^ 2 := by
      rw [sq, ← Real.exp_add]; congr 1; dsimp only [u]; ring
    rw [← hexp_half, h2]
    nlinarith only [hu, h1, show L = 4 * u by dsimp only [u]; ring]
  have hsqP_ge : 1600 ≤ Real.sqrt (P : ℝ) := by linarith
  have hsqP_sq : Real.sqrt (P : ℝ) ^ 2 = (P : ℝ) := Real.sq_sqrt hP_pos.le
  have hL_le_P : L ≤ (P : ℝ) := by nlinarith only [h8L_le_sqP, hsqP_ge, hsqP_sq, hL_pos]
  have hlog2_lo : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_hi : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hlog4_lt2 : Real.log 4 < 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    push_cast; linarith
  have hlogP1_le : Real.log ((P : ℝ) + 1) ≤ (P : ℝ) / 4 := by
    have hle : Real.log ((P : ℝ) + 1) ≤ Real.log (2 * (P : ℝ)) :=
      Real.log_le_log (by linarith) (by nlinarith only [hsqP_ge, hsqP_sq])
    rw [Real.log_mul (by norm_num) hP_pos.ne'] at hle
    nlinarith only [hle, hlog2_hi, h8L_le_sqP, hsqP_ge, hsqP_sq, hL_pos]
  have hpi_ge : (P : ℝ) / (4 * L) ≤ (Nat.primeCounting P : ℝ) := by
    have hcheb := Chebyshev.pi_ge P
    have hnum : (P : ℝ) / 4 ≤ (P : ℝ) * Real.log 2 - Real.log ((P : ℝ) + 1) := by
      nlinarith only [hlog2_lo, hlogP1_le, hP_pos]
    calc (P : ℝ) / (4 * L) = ((P : ℝ) / 4) / L := by ring
      _ ≤ ((P : ℝ) * Real.log 2 - Real.log ((P : ℝ) + 1)) / L :=
          div_le_div_of_nonneg_right hnum hL_pos.le
      _ ≤ (Nat.primeCounting P : ℝ) := by simpa [Nat.cast_add, Nat.cast_one, L] using hcheb
  let r : ℕ := ⌊(P : ℝ) / (4 * L)⌋₊
  have hr_le : (r : ℝ) ≤ (P : ℝ) / (4 * L) := Nat.floor_le (by positivity)
  have hr_le_pi : r ≤ Nat.primeCounting P := by exact_mod_cast (hr_le.trans hpi_ge)
  have hsqP_le_div : Real.sqrt (P : ℝ) ≤ (P : ℝ) / (8 * L) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [h8L_le_sqP, hsqP_sq, hsqP_ge]
  have hr_ge : (P : ℝ) / (8 * L) ≤ (r : ℝ) := by
    have hgt : (P : ℝ) / (4 * L) - 1 < (r : ℝ) := by
      linarith [Nat.lt_floor_add_one ((P : ℝ) / (4 * L))]
    have hrel : (P : ℝ) / (4 * L) = 2 * ((P : ℝ) / (8 * L)) := by ring
    linarith
  have hr_ge_sqP : Real.sqrt (P : ℝ) ≤ (r : ℝ) := hsqP_le_div.trans hr_ge
  have hr_ge2 : 2 ≤ r := by
    have : (2 : ℝ) ≤ (r : ℝ) := by linarith
    exact_mod_cast this
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  have hr_le_P : (r : ℝ) ≤ (P : ℝ) := by
    have : (P : ℝ) / (4 * L) ≤ (P : ℝ) := by
      rw [div_le_iff₀ (by positivity)]; nlinarith only [hL200, hP_pos]
    linarith
  have hlogr_lo : L / 2 ≤ Real.log (r : ℝ) := by
    have := Real.log_le_log (Real.exp_pos (L / 2)) (hexp_half.symm ▸ hr_ge_sqP)
    rwa [Real.log_exp] at this
  have hlogr_hi : Real.log (r : ℝ) ≤ L := Real.log_le_log hr_pos hr_le_P
  let allP : Finset ℕ := (Finset.range (P + 1)).filter Nat.Prime
  have hallP_card : allP.card = Nat.primeCounting P := by
    rw [Nat.primeCounting_eq_primeCounting'_succ, Nat.primeCounting',
      Nat.count_eq_card_filter_range]
  obtain ⟨Q, hQsub, hQcard⟩ :=
    Finset.exists_subset_card_eq (show r ≤ allP.card by rw [hallP_card]; exact hr_le_pi)
  have hQprime : ∀ p ∈ Q, p.Prime := fun p hp => (Finset.mem_filter.mp (hQsub hp)).2
  have hQprod : ∏ p ∈ Q, p ≤ 4 ^ P :=
    (Nat.le_of_dvd (primorial_pos P)
      (Finset.prod_dvd_prod_of_subset Q allP id hQsub)).trans (primorial_le_four_pow P)
  obtain ⟨A, hAcard, hsp_le⟩ := e53_box_exists hr_ge2 Q hQcard hQprime hQprod
  have hAN : N ≤ A.card := by
    have hP_le_r2 : P ≤ r ^ 2 := by
      have : (P : ℝ) ≤ (r : ℝ) ^ 2 := by nlinarith only [hr_ge_sqP, hsqP_sq, hsqP_ge]
      exact_mod_cast this
    have hr2_le : r ^ 2 ≤ r ^ r := Nat.pow_le_pow_right (by omega) hr_ge2
    rw [hAcard]; omega
  refine ⟨A, hAN, ?_⟩
  have hlogA : Real.log (A.card : ℝ) = (r : ℝ) * Real.log (r : ℝ) := by
    rw [hAcard, Nat.cast_pow, Real.log_pow]
  have hlogA_lo : (P : ℝ) / 16 ≤ Real.log (A.card : ℝ) := by
    rw [hlogA]
    have h1 : (P : ℝ) / (8 * L) * (L / 2) ≤ (r : ℝ) * Real.log (r : ℝ) :=
      mul_le_mul hr_ge hlogr_lo (by linarith) hr_pos.le
    have h2 : (P : ℝ) / (8 * L) * (L / 2) = (P : ℝ) / 16 := by field_simp [hL_pos.ne']; ring
    linarith
  have hlogA_hi : Real.log (A.card : ℝ) ≤ (P : ℝ) ^ 2 := by
    rw [hlogA]
    have h1 : (r : ℝ) * Real.log (r : ℝ) ≤ (P : ℝ) * L :=
      mul_le_mul hr_le_P hlogr_hi (by linarith) hP_pos.le
    nlinarith only [h1, hL_le_P, hP_pos]
  have hloglogA_pos : 0 < Real.log (Real.log (A.card : ℝ)) :=
    Real.log_pos (by nlinarith only [hlogA_lo, hsqP_ge, hsqP_sq])
  have hloglogA_le : Real.log (Real.log (A.card : ℝ)) ≤ 2 * L := by
    calc Real.log (Real.log (A.card : ℝ))
        ≤ Real.log ((P : ℝ) ^ (2 : ℕ)) :=
          Real.log_le_log (by nlinarith only [hlogA_lo, hP_pos]) hlogA_hi
      _ = 2 * L := by rw [Real.log_pow]; push_cast; ring
  have hgoal_exp : (P : ℝ) ^ 2 / (512 * L) ≤
      Real.log (A.card : ℝ) ^ 2 / Real.log (Real.log (A.card : ℝ)) := by
    calc (P : ℝ) ^ 2 / (512 * L)
        = ((P : ℝ) / 16) ^ 2 / (2 * L) := by ring
      _ ≤ Real.log (A.card : ℝ) ^ 2 / (2 * L) :=
          div_le_div_of_nonneg_right (by nlinarith only [hlogA_lo, hP_pos]) (by positivity)
      _ ≤ Real.log (A.card : ℝ) ^ 2 / Real.log (Real.log (A.card : ℝ)) :=
          div_le_div_of_nonneg_left (sq_nonneg _) hloglogA_pos hloglogA_le
  have hsum_leR : ((r ^ r * 4 ^ (P * r) : ℕ) : ℝ) ≤ Real.exp ((3 / 4 : ℝ) * (P : ℝ) ^ 2 / L) := by
    calc ((r ^ r * 4 ^ (P * r) : ℕ) : ℝ)
        = (r : ℝ) ^ r * (4 : ℝ) ^ (P * r) := by rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
      _ = Real.exp (Real.log (r : ℝ)) ^ r * Real.exp (Real.log 4) ^ (P * r) := by
          rw [Real.exp_log hr_pos, Real.exp_log (by norm_num)]
      _ = Real.exp ((r : ℝ) * Real.log (r : ℝ)) *
            Real.exp (((P * r : ℕ) : ℝ) * Real.log 4) := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      _ = Real.exp ((r : ℝ) * Real.log (r : ℝ) + ((P : ℝ) * (r : ℝ)) * Real.log 4) := by
          rw [← Real.exp_add, Nat.cast_mul]
      _ ≤ Real.exp ((3 / 4 : ℝ) * (P : ℝ) ^ 2 / L) := by
          refine Real.exp_le_exp.mpr ?_
          have h1 : (r : ℝ) * Real.log (r : ℝ) ≤ (P : ℝ) * (r : ℝ) := by
            nlinarith only [hlogr_hi, hL_le_P, hr_pos]
          have h2 : (P : ℝ) * (r : ℝ) * Real.log 4 ≤ 2 * ((P : ℝ) * (r : ℝ)) := by
            have := mul_le_mul_of_nonneg_left hlog4_lt2.le (mul_nonneg hP_pos.le hr_pos.le)
            linarith
          have h3 : (P : ℝ) * (r : ℝ) ≤ (P : ℝ) ^ 2 / (4 * L) := by
            calc (P : ℝ) * (r : ℝ) ≤ (P : ℝ) * ((P : ℝ) / (4 * L)) :=
                  mul_le_mul_of_nonneg_left hr_le hP_pos.le
              _ = (P : ℝ) ^ 2 / (4 * L) := by ring
          linarith [show 3 * ((P : ℝ) ^ 2 / (4 * L)) = (3 / 4 : ℝ) * (P : ℝ) ^ 2 / L by ring]
  have hprod_leR : ((r ^ ((r + 1) * r) : ℕ) : ℝ) ≤ Real.exp ((1 / 8 : ℝ) * (P : ℝ) ^ 2 / L) := by
    calc ((r ^ ((r + 1) * r) : ℕ) : ℝ)
        = (r : ℝ) ^ ((r + 1) * r) := Nat.cast_pow r _
      _ = Real.exp (Real.log (r : ℝ)) ^ ((r + 1) * r) := by rw [Real.exp_log hr_pos]
      _ = Real.exp ((((r + 1) * r : ℕ) : ℝ) * Real.log (r : ℝ)) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp ((1 / 8 : ℝ) * (P : ℝ) ^ 2 / L) := by
          refine Real.exp_le_exp.mpr ?_
          have hr1 : (1 : ℝ) ≤ (r : ℝ) := by linarith
          have h1 : (((r + 1) * r : ℕ) : ℝ) ≤ 2 * (r : ℝ) ^ 2 := by
            rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
            nlinarith only [hr_pos, hr1]
          have h2 : (r : ℝ) ^ 2 ≤ ((P : ℝ) / (4 * L)) ^ 2 := by
            nlinarith only [hr_le, hr_pos]
          have h3 : (((r + 1) * r : ℕ) : ℝ) * Real.log (r : ℝ) ≤ 2 * ((P : ℝ) / (4 * L)) ^ 2 * L :=
            calc (((r + 1) * r : ℕ) : ℝ) * Real.log (r : ℝ)
                ≤ (2 * (r : ℝ) ^ 2) * L :=
                  mul_le_mul h1 hlogr_hi (by linarith) (by positivity)
              _ ≤ 2 * ((P : ℝ) / (4 * L)) ^ 2 * L := by
                  have := mul_le_mul_of_nonneg_right h2 hL_pos.le
                  linarith
          have h4 : 2 * ((P : ℝ) / (4 * L)) ^ 2 * L = (1 / 8 : ℝ) * (P : ℝ) ^ 2 / L := by
            field_simp [hL_pos.ne']; ring
          linarith
  have hunion : ((sumsAndProducts A).card : ℝ) ≤
      ((r ^ r * 4 ^ (P * r) : ℕ) : ℝ) + ((r ^ ((r + 1) * r) : ℕ) : ℝ) := by
    rw [← Nat.cast_add]; exact Nat.cast_le.mpr hsp_le
  have hP2L_ge1 : 1 ≤ (P : ℝ) ^ 2 / L := by
    have hP1 : (1 : ℝ) ≤ (P : ℝ) := by nlinarith only [hsqP_ge, hsqP_sq]
    rw [le_div_iff₀ hL_pos]
    nlinarith only [hL_le_P, hP1]
  have h2_le_e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc ((sumsAndProducts A).card : ℝ)
      ≤ Real.exp ((3 / 4 : ℝ) * (P : ℝ) ^ 2 / L) + Real.exp ((1 / 8 : ℝ) * (P : ℝ) ^ 2 / L) := by
        linarith
    _ ≤ 2 * Real.exp ((3 / 4 : ℝ) * (P : ℝ) ^ 2 / L) := by
        have hmono : Real.exp ((1 / 8 : ℝ) * (P : ℝ) ^ 2 / L) ≤
            Real.exp ((3 / 4 : ℝ) * (P : ℝ) ^ 2 / L) :=
          Real.exp_le_exp.mpr (by
            have : 0 ≤ (P : ℝ) ^ 2 / L := by positivity
            linarith [show (1 / 8 : ℝ) * (P : ℝ) ^ 2 / L = (1 / 8 : ℝ) * ((P : ℝ) ^ 2 / L) by ring,
              show (3 / 4 : ℝ) * (P : ℝ) ^ 2 / L = (3 / 4 : ℝ) * ((P : ℝ) ^ 2 / L) by ring])
        linarith
    _ ≤ Real.exp 1 * Real.exp ((3 / 4 : ℝ) * (P : ℝ) ^ 2 / L) :=
        mul_le_mul_of_nonneg_right h2_le_e (Real.exp_pos _).le
    _ = Real.exp (1 + (3 / 4 : ℝ) * (P : ℝ) ^ 2 / L) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (1024 * Real.log (A.card : ℝ) ^ 2 / Real.log (Real.log (A.card : ℝ))) := by
        refine Real.exp_le_exp.mpr ?_
        have hstep1 : 1 + (3 / 4 : ℝ) * (P : ℝ) ^ 2 / L ≤ 2 * ((P : ℝ) ^ 2 / L) := by
          linarith [show (3 / 4 : ℝ) * (P : ℝ) ^ 2 / L = (3 / 4 : ℝ) * ((P : ℝ) ^ 2 / L) by ring]
        have hstep2 : 2 * ((P : ℝ) ^ 2 / L) = 1024 * ((P : ℝ) ^ 2 / (512 * L)) := by ring
        have hstep3 : 1024 * (Real.log (A.card : ℝ) ^ 2 / Real.log (Real.log (A.card : ℝ))) =
            1024 * Real.log (A.card : ℝ) ^ 2 / Real.log (Real.log (A.card : ℝ)) := by ring
        linarith

end OpenProofs.Erdos53
