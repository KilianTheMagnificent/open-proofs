import FormalConjectures.GreensOpenProblems.«44»

/-!
# `Green44.green_44.variants.less_than_sqrt`

Upstream: `Green44.green_44.variants.less_than_sqrt` (category research solved), `FormalConjectures/GreensOpenProblems/44.lean` line 55.
Proof idea: Pure finite-sum Fejér-kernel dual large sieve. Let `Q = p 999` (so `Q^2 < N`), let
`S = remaining ⊆ Icc 1 N`, and let `X = {0} ∪ {a / p_i : i ∈ Fin 1000, 1 ≤ a < p_i} ⊆ ℚ`.
For distinct primes `p_i`, `X` is `1 / Q^2`-separated modulo `1`. Writing `T(α) = ∑_{n ∈ S} e(n α)`,
discrete Parseval and Cauchy–Schwarz modulo each `p_i` (using `|A_i| = p_i / 2` and
`p_i - p_i / 2 ≤ 2 * (p_i / 2)`) give `∑_{1 ≤ a < p_i} ‖T(a / p_i)‖^2 ≥ (1 / 2) * |S|^2`, hence
`∑_{α ∈ X} ‖T(α)‖^2 ≥ 501 * |S|^2`. For the upper bound, define the Fejér weight
`w(d) = #{(m₁, m₂) ∈ [0, 2N)^2 : m₁ - m₂ = d} / N` (`w(d) ≥ 0`, `w(n) ≥ 1` on `Icc 1 N`), whose
Fourier transform is `K(t) = ‖∑_{m < 2N} e(m t)‖^2 / N`. Duality (`Cauchy–Schwarz` in `n`) and
Schur's test yield `(∑ ‖T(α)‖^2)^2 ≤ |S| * ∑_{α ∈ X} ‖T(α)‖^2 * (∑_{β ∈ X} K(α - β))`. Using
Jordan's inequality (`‖e(t) - 1‖ ≥ 4 |wrap t|`), `K(α - β) ≤ 1 / (4 N |wrap(α - β)|^2)` for `β ≠ α`;
splitting into `wrap > 0` and `wrap < 0`, bucketing by `⌊±wrap(α - β) * Q^2⌋₊ ∈ Icc 1 (Q^2)`, and
applying the telescoping bound `∑_{k=1}^{Q^2} 1 / k^2 ≤ 2` gives
`∑_{β ∈ X} K(α - β) ≤ 4 N + Q^4 / N ≤ 5 N`. Thus `501 * |S| ≤ 5 * N`, whence `10 * |S| ≤ N`.
-/

open scoped Nat
open Green44

namespace OpenProofs.Green44

noncomputable section

private lemma g44_cauchy_schwarz {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
  have hnn : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp : ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
      2 * (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 - 2 * (∑ i ∈ s, f i) ^ 2 := by
    have hsub : ∀ i : ι, ∑ j ∈ s, (f i - f j) ^ 2 =
        (s.card : ℝ) * f i ^ 2 - 2 * f i * ∑ j ∈ s, f j + ∑ j ∈ s, f j ^ 2 := fun i => by
      have hterm : ∀ j ∈ s, (f i - f j) ^ 2 = f i ^ 2 - 2 * f i * f j + f j ^ 2 :=
        fun j _ => by ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    simp_rw [hsub]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    ring
  linarith

private lemma g44_sum_inv_sq_le (M : ℕ) :
    ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 2 := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  · suffices h : ∀ m : ℕ, 1 ≤ m →
        ∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 2 - 1 / (m : ℝ) by
      have h1 := h M hM
      have hnn : 0 ≤ (1 : ℝ) / (M : ℝ) := by positivity
      linarith
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      rcases Nat.eq_zero_or_pos m with rfl | hm1
      · norm_num
      · rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
          Finset.sum_insert (by simp)]
        have him := ih hm1
        have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
        have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hstep : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2 ≤
            1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) := by
          rw [div_sub_div _ _ hm_pos.ne' hm1_pos.ne',
            div_le_div_iff₀ (pow_pos hm1_pos 2) (mul_pos hm_pos hm1_pos)]
          push_cast; nlinarith
        linarith

/- ### Additive character and Jordan's inequality -/

private def g44_e (t : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)

private lemma g44_e_zero : g44_e 0 = 1 := by simp [g44_e]

private lemma g44_e_add (a b : ℝ) : g44_e (a + b) = g44_e a * g44_e b := by
  dsimp only [g44_e]
  rw [← Complex.exp_add]
  congr 1; push_cast; ring

private lemma g44_e_conj (t : ℝ) : starRingEnd ℂ (g44_e t) = g44_e (-t) := by
  dsimp only [g44_e]
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast; ring

private lemma g44_e_sub (a b : ℝ) : g44_e (a - b) = g44_e a * starRingEnd ℂ (g44_e b) := by
  rw [g44_e_conj, ← g44_e_add, sub_eq_add_neg]

private lemma g44_e_int (k : ℤ) : g44_e (k : ℝ) = 1 :=
  Complex.exp_eq_one_iff.mpr ⟨k, by push_cast; ring⟩

private lemma g44_e_nat_mul (n : ℕ) (t : ℝ) : g44_e ((n : ℝ) * t) = (g44_e t) ^ n := by
  dsimp only [g44_e]
  rw [← Complex.exp_nat_mul]
  congr 1; push_cast; ring

private lemma g44_e_norm (t : ℝ) : ‖g44_e t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private lemma g44_e_eq_one_iff {t : ℝ} : g44_e t = 1 ↔ ∃ k : ℤ, t = (k : ℝ) := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h
    have h2piI : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    have htC : (t : ℂ) = (k : ℂ) := mul_left_cancel₀ h2piI (by
      have hk' : 2 * ↑Real.pi * Complex.I * (t : ℂ) = (k : ℂ) * (2 * ↑Real.pi * Complex.I) := by
        calc 2 * ↑Real.pi * Complex.I * (t : ℂ)
            = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
          _ = (k : ℂ) * (2 * ↑Real.pi * Complex.I) := hk
      linear_combination hk')
    exact ⟨k, Complex.ofReal_injective (by simpa only [Complex.ofReal_intCast] using htC)⟩
  · rintro ⟨k, rfl⟩; exact g44_e_int k

private def g44_wrap (t : ℝ) : ℝ :=
  if Int.fract t ≤ 1 / 2 then Int.fract t else Int.fract t - 1

private lemma g44_wrap_abs_le (t : ℝ) : |g44_wrap t| ≤ 1 / 2 := by
  dsimp only [g44_wrap]
  have h0 := Int.fract_nonneg t
  have h1 := Int.fract_lt_one t
  split_ifs with h <;> rw [abs_le] <;> constructor <;> linarith

private lemma g44_wrap_sub_int (t : ℝ) : ∃ k : ℤ, g44_wrap t = t - (k : ℝ) := by
  dsimp only [g44_wrap]
  split_ifs
  · exact ⟨⌊t⌋, rfl⟩
  · exact ⟨⌊t⌋ + 1, by rw [Int.fract]; push_cast; ring⟩

private lemma g44_norm_e_sub_one_ge (t : ℝ) : 4 * |g44_wrap t| ≤ ‖g44_e t - 1‖ := by
  obtain ⟨k, hk⟩ := g44_wrap_sub_int t
  let r : ℝ := g44_wrap t
  have he : g44_e t = g44_e r := by
    have ht : t = r + (k : ℝ) := by dsimp only [r]; linarith
    rw [ht, g44_e_add, g44_e_int, mul_one]
  rw [he]
  have hsq : ‖g44_e r - 1‖ ^ 2 = 4 * Real.sin (Real.pi * r) ^ 2 := by
    have hexp : g44_e r = ↑(Real.cos (2 * Real.pi * r)) + ↑(Real.sin (2 * Real.pi * r)) * Complex.I := by
      dsimp only [g44_e]
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hexp]
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.one_re, Complex.sub_im, Complex.add_im, Complex.mul_im,
      Complex.one_im]
    have hcs1 := Real.cos_sq_add_sin_sq (2 * Real.pi * r)
    have hcs2 := Real.cos_sq_add_sin_sq (Real.pi * r)
    have h2 : Real.cos (2 * Real.pi * r) = 2 * Real.cos (Real.pi * r) ^ 2 - 1 := by
      rw [show 2 * Real.pi * r = 2 * (Real.pi * r) by ring, Real.cos_two_mul]
    nlinarith
  have hjordan : 2 * |r| ≤ |Real.sin (Real.pi * r)| := by
    have hpi : 0 < Real.pi := Real.pi_pos
    have hle : |Real.pi * r| ≤ Real.pi / 2 := by
      rw [abs_mul, abs_of_pos hpi]; dsimp only [r]; nlinarith [g44_wrap_abs_le t]
    have hj := Real.mul_abs_le_abs_sin hle
    rw [abs_mul, abs_of_pos hpi,
      show 2 / Real.pi * (Real.pi * |r|) = 2 * |r| by
        rw [← mul_assoc, div_mul_cancel₀ _ hpi.ne']] at hj
    exact hj
  have hsq_le : (4 * |r|) ^ 2 ≤ ‖g44_e r - 1‖ ^ 2 := by
    rw [hsq]
    have h1 : (2 * |r|) ^ 2 ≤ |Real.sin (Real.pi * r)| ^ 2 := by
      nlinarith [abs_nonneg r]
    rw [sq_abs] at h1
    linarith [show (4 * |r|) ^ 2 = 4 * (2 * |r|) ^ 2 by ring]
  nlinarith [abs_nonneg r, norm_nonneg (g44_e r - 1)]

/- ### Fejér kernel and dual large sieve -/

private def g44_K (N : ℕ) (t : ℝ) : ℝ :=
  ‖∑ m ∈ Finset.range (2 * N), g44_e ((m : ℝ) * t)‖ ^ 2 / (N : ℝ)

private lemma g44_K_nonneg (N : ℕ) (t : ℝ) : 0 ≤ g44_K N t := by
  dsimp only [g44_K]; positivity

private lemma g44_K_zero {N : ℕ} (hN : 1 ≤ N) : g44_K N 0 = 4 * (N : ℝ) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp only [g44_K]
  simp only [mul_zero, g44_e_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
    Complex.norm_natCast]
  push_cast
  rw [show (2 * (N : ℝ)) ^ 2 = (N : ℝ) * (4 * (N : ℝ)) by ring,
    mul_div_cancel_left₀ _ hN0]

private lemma g44_K_neg (N : ℕ) (t : ℝ) : g44_K N (-t) = g44_K N t := by
  dsimp only [g44_K]
  congr 1; congr 1
  have h : ∑ m ∈ Finset.range (2 * N), g44_e ((m : ℝ) * (-t)) =
      starRingEnd ℂ (∑ m ∈ Finset.range (2 * N), g44_e ((m : ℝ) * t)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [g44_e_conj, mul_neg]
  rw [h, Complex.norm_conj]

private lemma g44_K_le {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht : 0 < |g44_wrap t|) :
    g44_K N t ≤ 1 / (4 * (N : ℝ) * |g44_wrap t| ^ 2) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hden : 4 * |g44_wrap t| ≤ ‖g44_e t - 1‖ := g44_norm_e_sub_one_ge t
  have h4t_pos : 0 < 4 * |g44_wrap t| := by linarith
  have hsum_eq : ∑ m ∈ Finset.range (2 * N), g44_e ((m : ℝ) * t) =
      ∑ m ∈ Finset.range (2 * N), (g44_e t) ^ m :=
    Finset.sum_congr rfl fun m _ => g44_e_nat_mul m t
  have hmul_le : ‖∑ m ∈ Finset.range (2 * N), g44_e ((m : ℝ) * t)‖ * (4 * |g44_wrap t|) ≤ 2 := by
    calc ‖∑ m ∈ Finset.range (2 * N), g44_e ((m : ℝ) * t)‖ * (4 * |g44_wrap t|)
        ≤ ‖∑ m ∈ Finset.range (2 * N), (g44_e t) ^ m‖ * ‖g44_e t - 1‖ := by
          rw [hsum_eq]; exact mul_le_mul_of_nonneg_left hden (norm_nonneg _)
      _ = ‖(g44_e t) ^ (2 * N) - 1‖ := by rw [← norm_mul, geom_sum_mul]
      _ ≤ ‖(g44_e t) ^ (2 * N)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, g44_e_norm, one_pow, norm_one]; norm_num
  have hsq_le : ‖∑ m ∈ Finset.range (2 * N), g44_e ((m : ℝ) * t)‖ ^ 2 *
      (16 * |g44_wrap t| ^ 2) ≤ 4 := by
    have hnn : 0 ≤ ‖∑ m ∈ Finset.range (2 * N), g44_e ((m : ℝ) * t)‖ * (4 * |g44_wrap t|) :=
      mul_nonneg (norm_nonneg _) h4t_pos.le
    have hsq := mul_le_mul hmul_le hmul_le hnn (by norm_num)
    linarith [show (‖∑ m ∈ Finset.range (2 * N), g44_e ((m : ℝ) * t)‖ * (4 * |g44_wrap t|)) *
        (‖∑ m ∈ Finset.range (2 * N), g44_e ((m : ℝ) * t)‖ * (4 * |g44_wrap t|)) =
        ‖∑ m ∈ Finset.range (2 * N), g44_e ((m : ℝ) * t)‖ ^ 2 * (16 * |g44_wrap t| ^ 2) by ring]
  dsimp only [g44_K]
  rw [div_le_div_iff₀ hN_pos (by positivity : 0 < 4 * (N : ℝ) * |g44_wrap t| ^ 2)]
  nlinarith

private def g44_w (N : ℕ) (d : ℤ) : ℝ :=
  (((Finset.range (2 * N) ×ˢ Finset.range (2 * N)).filter
    (fun q => (q.1 : ℤ) - (q.2 : ℤ) = d)).card : ℝ) / (N : ℝ)

private lemma g44_w_nonneg (N : ℕ) (d : ℤ) : 0 ≤ g44_w N d := by
  dsimp only [g44_w]; positivity

private lemma g44_w_ge_one {N n : ℕ} (hN : 1 ≤ N) (hn : n ∈ Finset.Icc 1 N) :
    1 ≤ g44_w N (n : ℤ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_le : n ≤ N := (Finset.mem_Icc.mp hn).2
  dsimp only [g44_w]
  rw [one_le_div hN_pos]
  have hcard : N ≤ ((Finset.range (2 * N) ×ˢ Finset.range (2 * N)).filter
      (fun q => (q.1 : ℤ) - (q.2 : ℤ) = (n : ℤ))).card := by
    calc N = (Finset.range N).card := (Finset.card_range N).symm
      _ ≤ _ := Finset.card_le_card_of_injOn (fun m => (m + n, m)) (fun m hm => by
          have hmN : m < N := Finset.mem_range.mp hm
          dsimp only
          refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_range.mpr (by dsimp only; omega),
             Finset.mem_range.mpr (by dsimp only; omega)⟩, ?_⟩
          dsimp only; push_cast; ring) (fun _ _ _ _ h => congrArg Prod.snd h)
  exact_mod_cast hcard

private lemma g44_K_eq_weight_sum (N : ℕ) (t : ℝ) :
    (g44_K N t : ℂ) =
      ∑ d ∈ Finset.Icc (-(2 * (N : ℤ))) (2 * (N : ℤ)),
        (g44_w N d : ℂ) * g44_e ((d : ℝ) * t) := by
  dsimp only [g44_K, g44_w]
  push_cast
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
  congr 1
  rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum,
    Finset.sum_mul_sum, ← Finset.sum_product']
  have hterm : ∀ q : ℕ × ℕ,
      g44_e ((q.1 : ℝ) * t) * starRingEnd ℂ (g44_e ((q.2 : ℝ) * t)) =
        g44_e ((((q.1 : ℤ) - (q.2 : ℤ) : ℤ) : ℝ) * t) := fun q => by
    rw [← g44_e_sub]; congr 1; push_cast; ring
  rw [Finset.sum_congr rfl fun q _ => hterm q]
  have hmaps : ∀ q ∈ Finset.range (2 * N) ×ˢ Finset.range (2 * N),
      (q.1 : ℤ) - (q.2 : ℤ) ∈ Finset.Icc (-(2 * (N : ℤ))) (2 * (N : ℤ)) := by
    intro q hq
    rcases Finset.mem_product.mp hq with ⟨h1, h2⟩
    have := Finset.mem_range.mp h1
    have := Finset.mem_range.mp h2
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun q : ℕ × ℕ => (q.1 : ℤ) - (q.2 : ℤ)) hmaps]
  refine Finset.sum_congr rfl fun d _ => ?_
  have hconst : ∀ q ∈ (Finset.range (2 * N) ×ˢ Finset.range (2 * N)).filter
      (fun q => (q.1 : ℤ) - (q.2 : ℤ) = d),
      g44_e ((((q.1 : ℤ) - (q.2 : ℤ) : ℤ) : ℝ) * t) = g44_e ((d : ℝ) * t) :=
    fun q hq => by rw [(Finset.mem_filter.mp hq).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]

private lemma g44_sum_K_half_le {X Y : Finset ℚ} {α : ℚ} (hα : α ∈ X) {N Q : ℕ} {s : ℝ}
    (hs : s = 1 ∨ s = -1) (hQ : 1 ≤ Q) (hN : 1 ≤ N)
    (hYsub : Y ⊆ X.erase α)
    (hsep : ∀ q₁ ∈ X, ∀ q₂ ∈ X, q₁ ≠ q₂ → ∀ k : ℤ,
      1 / (Q : ℝ) ^ 2 ≤ |(q₁ : ℝ) - (q₂ : ℝ) - (k : ℝ)|)
    (hsign : ∀ β ∈ Y, 0 < s * g44_wrap ((α : ℝ) - (β : ℝ))) :
    ∑ β ∈ Y, g44_K N ((α : ℝ) - (β : ℝ)) ≤ (Q : ℝ) ^ 4 / (2 * (N : ℝ)) := by
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hQ2_pos : (0 : ℝ) < (Q : ℝ) ^ 2 := pow_pos hQ_pos 2
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hwrap_eq : ∀ β ∈ Y, s * g44_wrap ((α : ℝ) - (β : ℝ)) = |g44_wrap ((α : ℝ) - (β : ℝ))| :=
    fun β hβ => by
      have hpos := hsign β hβ
      calc s * g44_wrap ((α : ℝ) - (β : ℝ))
          = |s * g44_wrap ((α : ℝ) - (β : ℝ))| := (abs_of_pos hpos).symm
        _ = |s| * |g44_wrap ((α : ℝ) - (β : ℝ))| := abs_mul _ _
        _ = |g44_wrap ((α : ℝ) - (β : ℝ))| := by rw [hs_abs, one_mul]
  let κ : ℚ → ℕ := fun β => ⌊s * g44_wrap ((α : ℝ) - (β : ℝ)) * (Q : ℝ) ^ 2⌋₊
  have hκ_inj : Set.InjOn κ (Y : Set ℚ) := by
    intro β₁ hβ₁ β₂ hβ₂ heq
    by_contra hne
    have hm1 := Finset.mem_erase.mp (hYsub hβ₁)
    have hm2 := Finset.mem_erase.mp (hYsub hβ₂)
    set k := κ β₁
    have h1l : (k : ℝ) ≤ s * g44_wrap ((α : ℝ) - (β₁ : ℝ)) * (Q : ℝ) ^ 2 :=
      Nat.floor_le (mul_nonneg (hsign β₁ hβ₁).le hQ2_pos.le)
    have h1r : s * g44_wrap ((α : ℝ) - (β₁ : ℝ)) * (Q : ℝ) ^ 2 < (k : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have h2l : (k : ℝ) ≤ s * g44_wrap ((α : ℝ) - (β₂ : ℝ)) * (Q : ℝ) ^ 2 := by
      rw [show k = κ β₂ from heq]
      exact Nat.floor_le (mul_nonneg (hsign β₂ hβ₂).le hQ2_pos.le)
    have h2r : s * g44_wrap ((α : ℝ) - (β₂ : ℝ)) * (Q : ℝ) ^ 2 < (k : ℝ) + 1 := by
      rw [show k = κ β₂ from heq]
      exact Nat.lt_floor_add_one _
    have hdiff_lt : |g44_wrap ((α : ℝ) - (β₁ : ℝ)) - g44_wrap ((α : ℝ) - (β₂ : ℝ))| * (Q : ℝ) ^ 2 < 1 := by
      have hsd : |s * (g44_wrap ((α : ℝ) - (β₁ : ℝ)) - g44_wrap ((α : ℝ) - (β₂ : ℝ)))| *
          (Q : ℝ) ^ 2 < 1 := by
        rw [← abs_of_pos hQ2_pos, ← abs_mul, abs_lt]
        constructor <;> nlinarith
      rwa [abs_mul, hs_abs, one_mul] at hsd
    obtain ⟨m₁, hm₁_eq⟩ := g44_wrap_sub_int ((α : ℝ) - (β₁ : ℝ))
    obtain ⟨m₂, hm₂_eq⟩ := g44_wrap_sub_int ((α : ℝ) - (β₂ : ℝ))
    have hgeq := hsep β₂ hm2.2 β₁ hm1.2 (Ne.symm hne) (m₁ - m₂)
    have hrew : g44_wrap ((α : ℝ) - (β₁ : ℝ)) - g44_wrap ((α : ℝ) - (β₂ : ℝ)) =
        (β₂ : ℝ) - (β₁ : ℝ) - ((m₁ - m₂ : ℤ) : ℝ) := by
      rw [hm₁_eq, hm₂_eq]; push_cast; ring
    rw [hrew] at hdiff_lt
    have h1le : 1 ≤ |(β₂ : ℝ) - (β₁ : ℝ) - ((m₁ - m₂ : ℤ) : ℝ)| * (Q : ℝ) ^ 2 :=
      (div_le_iff₀ hQ2_pos).mp hgeq
    linarith
  have hκ_mem : ∀ β ∈ Y, κ β ∈ Finset.Icc 1 (Q ^ 2) := by
    intro β hβ
    have hm := Finset.mem_erase.mp (hYsub hβ)
    obtain ⟨m, hm_eq⟩ := g44_wrap_sub_int ((α : ℝ) - (β : ℝ))
    have hge := hsep α hα β hm.2 (Ne.symm hm.1) m
    rw [← hm_eq, ← hwrap_eq β hβ] at hge
    have hlo : 1 ≤ s * g44_wrap ((α : ℝ) - (β : ℝ)) * (Q : ℝ) ^ 2 :=
      (div_le_iff₀ hQ2_pos).mp hge
    have hhi : s * g44_wrap ((α : ℝ) - (β : ℝ)) * (Q : ℝ) ^ 2 ≤ ((Q ^ 2 : ℕ) : ℝ) := by
      rw [hwrap_eq β hβ]; push_cast; nlinarith [g44_wrap_abs_le ((α : ℝ) - (β : ℝ))]
    exact Finset.mem_Icc.mpr ⟨Nat.le_floor (by rw [Nat.cast_one]; exact hlo), Nat.floor_le_of_le hhi⟩
  have hterm_le : ∀ β ∈ Y, g44_K N ((α : ℝ) - (β : ℝ)) ≤
      (Q : ℝ) ^ 4 / (4 * (N : ℝ)) * (1 / (κ β : ℝ) ^ 2) := by
    intro β hβ
    have hκ1 : 1 ≤ κ β := (Finset.mem_Icc.mp (hκ_mem β hβ)).1
    have hκ_pos : (0 : ℝ) < (κ β : ℝ) := Nat.cast_pos.mpr (by omega)
    have hfl : (κ β : ℝ) ≤ |g44_wrap ((α : ℝ) - (β : ℝ))| * (Q : ℝ) ^ 2 := by
      rw [← hwrap_eq β hβ]
      exact Nat.floor_le (mul_nonneg (hsign β hβ).le hQ2_pos.le)
    have hwrap_pos : 0 < |g44_wrap ((α : ℝ) - (β : ℝ))| := by
      rw [← hwrap_eq β hβ]; exact hsign β hβ
    refine (g44_K_le hN hwrap_pos).trans ?_
    rw [mul_one_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have hsq : (κ β : ℝ) ^ 2 ≤ (|g44_wrap ((α : ℝ) - (β : ℝ))| * (Q : ℝ) ^ 2) ^ 2 := by
      nlinarith
    nlinarith
  calc ∑ β ∈ Y, g44_K N ((α : ℝ) - (β : ℝ))
      ≤ ∑ β ∈ Y, ((Q : ℝ) ^ 4 / (4 * (N : ℝ)) * (1 / (κ β : ℝ) ^ 2)) :=
        Finset.sum_le_sum hterm_le
    _ = (Q : ℝ) ^ 4 / (4 * (N : ℝ)) * ∑ β ∈ Y, (1 / (κ β : ℝ) ^ 2) := by
        rw [← Finset.mul_sum]
    _ = (Q : ℝ) ^ 4 / (4 * (N : ℝ)) * ∑ k ∈ Y.image κ, (1 / (k : ℝ) ^ 2) := by
        rw [Finset.sum_image (fun x hx y hy h => hκ_inj hx hy h)]
    _ ≤ (Q : ℝ) ^ 4 / (4 * (N : ℝ)) * ∑ k ∈ Finset.Icc 1 (Q ^ 2), (1 / (k : ℝ) ^ 2) := by
        refine mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity) (by positivity)
        intro k hk
        rcases Finset.mem_image.mp hk with ⟨β, hβ, rfl⟩
        exact hκ_mem β hβ
    _ ≤ (Q : ℝ) ^ 4 / (4 * (N : ℝ)) * 2 :=
        mul_le_mul_of_nonneg_left (g44_sum_inv_sq_le (Q ^ 2)) (by positivity)
    _ = (Q : ℝ) ^ 4 / (2 * (N : ℝ)) := by ring

private lemma g44_sum_K_le {X : Finset ℚ} {α : ℚ} (hα : α ∈ X) {N Q : ℕ}
    (hQ : 1 ≤ Q) (hQN : Q ^ 2 < N)
    (hsep : ∀ q₁ ∈ X, ∀ q₂ ∈ X, q₁ ≠ q₂ → ∀ k : ℤ,
      1 / (Q : ℝ) ^ 2 ≤ |(q₁ : ℝ) - (q₂ : ℝ) - (k : ℝ)|) :
    ∑ β ∈ X, g44_K N ((α : ℝ) - (β : ℝ)) ≤ 5 * (N : ℝ) := by
  have hN1 : 1 ≤ N := by nlinarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [← Finset.add_sum_erase _ _ hα, sub_self, g44_K_zero hN1]
  rw [← Finset.sum_filter_add_sum_filter_not (X.erase α)
    (fun β => 0 < g44_wrap ((α : ℝ) - (β : ℝ)))]
  have hpos := g44_sum_K_half_le (X := X)
    (Y := (X.erase α).filter (fun β => 0 < g44_wrap ((α : ℝ) - (β : ℝ))))
    (α := α) hα (s := 1) (Or.inl rfl) hQ hN1
    (Finset.filter_subset _ _) hsep (fun β hβ => by
      rw [one_mul]; exact (Finset.mem_filter.mp hβ).2)
  have hneg := g44_sum_K_half_le (X := X)
    (Y := (X.erase α).filter (fun β => ¬ 0 < g44_wrap ((α : ℝ) - (β : ℝ))))
    (α := α) hα (s := -1) (Or.inr rfl) hQ hN1
    (Finset.filter_subset _ _) hsep (fun β hβ => by
      have hm := Finset.mem_erase.mp (Finset.mem_filter.mp hβ).1
      have hnp : ¬ 0 < g44_wrap ((α : ℝ) - (β : ℝ)) := (Finset.mem_filter.mp hβ).2
      obtain ⟨m, hm_eq⟩ := g44_wrap_sub_int ((α : ℝ) - (β : ℝ))
      have hge := hsep α hα β hm.2 (Ne.symm hm.1) m
      rw [← hm_eq] at hge
      have hne0 : g44_wrap ((α : ℝ) - (β : ℝ)) ≠ 0 := by
        intro h0; rw [h0, abs_zero] at hge
        have : (0 : ℝ) < 1 / (Q : ℝ) ^ 2 := by positivity
        linarith
      linarith [lt_of_le_of_ne (not_lt.mp hnp) hne0])
  have hQ4_le : (Q : ℝ) ^ 4 / (N : ℝ) ≤ (N : ℝ) := by
    rw [div_le_iff₀ hN_pos]
    have hQN_r : (Q : ℝ) ^ 2 ≤ (N : ℝ) := by exact_mod_cast hQN.le
    nlinarith
  linarith [show (Q : ℝ) ^ 4 / (2 * (N : ℝ)) + (Q : ℝ) ^ 4 / (2 * (N : ℝ)) =
      (Q : ℝ) ^ 4 / (N : ℝ) by ring]

private lemma g44_large_sieve {S : Finset ℕ} {X : Finset ℚ} {N Q : ℕ}
    (hQ : 1 ≤ Q) (hQN : Q ^ 2 < N) (hS : S ⊆ Finset.Icc 1 N)
    (hsep : ∀ q₁ ∈ X, ∀ q₂ ∈ X, q₁ ≠ q₂ → ∀ k : ℤ,
      1 / (Q : ℝ) ^ 2 ≤ |(q₁ : ℝ) - (q₂ : ℝ) - (k : ℝ)|) :
    ∑ α ∈ X, ‖∑ n ∈ S, g44_e ((n : ℝ) * (α : ℝ))‖ ^ 2 ≤ 5 * (N : ℝ) * (S.card : ℝ) := by
  have hN1 : 1 ≤ N := by nlinarith
  let T : ℚ → ℂ := fun α => ∑ n ∈ S, g44_e ((n : ℝ) * (α : ℝ))
  let E : ℝ := ∑ α ∈ X, ‖T α‖ ^ 2
  have hE_nn : 0 ≤ E := Finset.sum_nonneg fun _ _ => sq_nonneg _
  show E ≤ 5 * (N : ℝ) * (S.card : ℝ)
  rcases eq_or_lt_of_le hE_nn with hE0 | hE_pos
  · rw [← hE0]; positivity
  let U : ℤ → ℂ := fun d => ∑ α ∈ X, starRingEnd ℂ (T α) * g44_e ((d : ℝ) * (α : ℝ))
  have hE_eq : (E : ℂ) = ∑ n ∈ S, U (n : ℤ) := by
    dsimp only [E, U]
    push_cast
    have h1 : ∑ α ∈ X, (‖T α‖ : ℂ) ^ 2 = ∑ α ∈ X, starRingEnd ℂ (T α) * T α :=
      Finset.sum_congr rfl fun α _ => by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
    rw [h1]
    simp_rw [T, Finset.mul_sum]
    rw [Finset.sum_comm]
  have hE_le_sum : E ≤ ∑ n ∈ S, ‖U (n : ℤ)‖ := by
    calc E = ((E : ℂ)).re := (Complex.ofReal_re E).symm
      _ ≤ ‖(E : ℂ)‖ := Complex.re_le_norm _
      _ = ‖∑ n ∈ S, U (n : ℤ)‖ := by rw [hE_eq]
      _ ≤ ∑ n ∈ S, ‖U (n : ℤ)‖ := norm_sum_le _ _
  have hE_sq : E ^ 2 ≤ (S.card : ℝ) * ∑ n ∈ S, ‖U (n : ℤ)‖ ^ 2 :=
    (pow_le_pow_left₀ hE_nn hE_le_sum 2).trans (g44_cauchy_schwarz S fun n => ‖U (n : ℤ)‖)
  let D : Finset ℤ := Finset.Icc (-(2 * (N : ℤ))) (2 * (N : ℤ))
  have hU_le_D : ∑ n ∈ S, ‖U (n : ℤ)‖ ^ 2 ≤ ∑ d ∈ D, g44_w N d * ‖U d‖ ^ 2 := by
    have hstep1 : ∑ n ∈ S, ‖U (n : ℤ)‖ ^ 2 ≤ ∑ n ∈ S, g44_w N (n : ℤ) * ‖U (n : ℤ)‖ ^ 2 :=
      Finset.sum_le_sum fun n hn => by
        have hw1 := g44_w_ge_one hN1 (hS hn)
        nlinarith [sq_nonneg ‖U (n : ℤ)‖]
    have hstep2 : ∑ n ∈ S, g44_w N (n : ℤ) * ‖U (n : ℤ)‖ ^ 2 =
        ∑ d ∈ S.image (fun n : ℕ => (n : ℤ)), g44_w N d * ‖U d‖ ^ 2 := by
      rw [Finset.sum_image]
      intro _ _ _ _ h
      exact Int.natCast_inj.mp h
    have hsub : S.image (fun n : ℕ => (n : ℤ)) ⊆ D := by
      intro d hd
      rcases Finset.mem_image.mp hd with ⟨n, hn, rfl⟩
      have hIcc := Finset.mem_Icc.mp (hS hn)
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    exact hstep1.trans (hstep2.trans_le (Finset.sum_le_sum_of_subset_of_nonneg hsub
      fun d _ _ => mul_nonneg (g44_w_nonneg N d) (sq_nonneg _)))
  have hD_expand : ((∑ d ∈ D, g44_w N d * ‖U d‖ ^ 2 : ℝ) : ℂ) =
      ∑ α ∈ X, ∑ β ∈ X, starRingEnd ℂ (T α) * T β * (g44_K N ((α : ℝ) - (β : ℝ)) : ℂ) := by
    push_cast
    have hU2 : ∀ d : ℤ, (‖U d‖ : ℂ) ^ 2 =
        ∑ α ∈ X, ∑ β ∈ X, starRingEnd ℂ (T α) * T β *
          g44_e ((d : ℝ) * ((α : ℝ) - (β : ℝ))) := fun d => by
      rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
      dsimp only [U]
      rw [map_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
      rw [map_mul, Complex.conj_conj]
      have he : g44_e ((d : ℝ) * (α : ℝ)) * starRingEnd ℂ (g44_e ((d : ℝ) * (β : ℝ))) =
          g44_e ((d : ℝ) * ((α : ℝ) - (β : ℝ))) := by
        rw [← g44_e_sub]; congr 1; ring
      rw [← he]; ring
    have hD_step : ∑ d ∈ D, (g44_w N d : ℂ) * (‖U d‖ : ℂ) ^ 2 =
        ∑ d ∈ D, ∑ α ∈ X, ∑ β ∈ X,
          (g44_w N d : ℂ) * (starRingEnd ℂ (T α) * T β *
            g44_e ((d : ℝ) * ((α : ℝ) - (β : ℝ)))) :=
      Finset.sum_congr rfl fun d _ => by
        rw [hU2 d, Finset.mul_sum X _ _]
        refine Finset.sum_congr rfl fun α _ => Finset.mul_sum X _ _
    rw [hD_step, Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [g44_K_eq_weight_sum]
    dsimp only [D]
    rw [Finset.mul_sum (Finset.Icc (-(2 * (N : ℤ))) (2 * (N : ℤ))) _ _]
    refine Finset.sum_congr rfl fun d _ => by ring
  have hD_nn : 0 ≤ ∑ d ∈ D, g44_w N d * ‖U d‖ ^ 2 :=
    Finset.sum_nonneg fun d _ => mul_nonneg (g44_w_nonneg N d) (sq_nonneg _)
  have hD_le : ∑ d ∈ D, g44_w N d * ‖U d‖ ^ 2 ≤ 5 * (N : ℝ) * E := by
    calc ∑ d ∈ D, g44_w N d * ‖U d‖ ^ 2
        = ‖((∑ d ∈ D, g44_w N d * ‖U d‖ ^ 2 : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hD_nn]
      _ = ‖∑ α ∈ X, ∑ β ∈ X, starRingEnd ℂ (T α) * T β *
            (g44_K N ((α : ℝ) - (β : ℝ)) : ℂ)‖ := by rw [hD_expand]
      _ ≤ ∑ α ∈ X, ∑ β ∈ X, ‖starRingEnd ℂ (T α) * T β *
            (g44_K N ((α : ℝ) - (β : ℝ)) : ℂ)‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
      _ = ∑ α ∈ X, ∑ β ∈ X, ‖T α‖ * ‖T β‖ * g44_K N ((α : ℝ) - (β : ℝ)) := by
          refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
          rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (g44_K_nonneg _ _)]
      _ ≤ ∑ α ∈ X, ∑ β ∈ X,
            ((‖T α‖ ^ 2 + ‖T β‖ ^ 2) / 2) * g44_K N ((α : ℝ) - (β : ℝ)) := by
          refine Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun β _ => ?_
          exact mul_le_mul_of_nonneg_right
            (by nlinarith [sq_nonneg (‖T α‖ - ‖T β‖)]) (g44_K_nonneg _ _)
      _ = ∑ α ∈ X, ‖T α‖ ^ 2 * ∑ β ∈ X, g44_K N ((α : ℝ) - (β : ℝ)) := by
          have hsplit : ∀ α β : ℚ,
              ((‖T α‖ ^ 2 + ‖T β‖ ^ 2) / 2) * g44_K N ((α : ℝ) - (β : ℝ)) =
                (1 / 2) * (‖T α‖ ^ 2 * g44_K N ((α : ℝ) - (β : ℝ))) +
                (1 / 2) * (‖T β‖ ^ 2 * g44_K N ((α : ℝ) - (β : ℝ))) := fun _ _ => by ring
          simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
          have hsym : ∑ α ∈ X, ∑ β ∈ X, ‖T β‖ ^ 2 * g44_K N ((α : ℝ) - (β : ℝ)) =
              ∑ α ∈ X, ∑ β ∈ X, ‖T α‖ ^ 2 * g44_K N ((α : ℝ) - (β : ℝ)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun α _ => ?_
            rw [← g44_K_neg N ((β : ℝ) - (α : ℝ)), neg_sub]
          rw [hsym]
          simp_rw [← Finset.mul_sum]
          ring
      _ ≤ ∑ α ∈ X, ‖T α‖ ^ 2 * (5 * (N : ℝ)) :=
          Finset.sum_le_sum fun α hα =>
            mul_le_mul_of_nonneg_left (g44_sum_K_le hα hQ hQN hsep) (sq_nonneg _)
      _ = 5 * (N : ℝ) * E := by rw [← Finset.sum_mul, mul_comm]
  have hE2_le : E ^ 2 ≤ 5 * (N : ℝ) * (S.card : ℝ) * E := by
    calc E ^ 2 ≤ (S.card : ℝ) * ∑ n ∈ S, ‖U (n : ℤ)‖ ^ 2 := hE_sq
      _ ≤ (S.card : ℝ) * ∑ d ∈ D, g44_w N d * ‖U d‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hU_le_D (Nat.cast_nonneg _)
      _ ≤ (S.card : ℝ) * (5 * (N : ℝ) * E) :=
          mul_le_mul_of_nonneg_left hD_le (Nat.cast_nonneg _)
      _ = 5 * (N : ℝ) * (S.card : ℝ) * E := by ring
  nlinarith

/- ### Discrete Parseval mod a prime and Farey separation -/

private lemma g44_orthog_mod_p {p : ℕ} (hp : 0 < p) (d : ℤ) :
    ∑ a ∈ Finset.range p, g44_e ((d : ℝ) * (a : ℝ) / (p : ℝ)) =
      if (p : ℤ) ∣ d then (p : ℂ) else 0 := by
  have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  by_cases hd : (p : ℤ) ∣ d
  · rw [if_pos hd]
    rcases hd with ⟨k, rfl⟩
    have h1 : ∀ a ∈ Finset.range p, g44_e (((p * k : ℤ) : ℝ) * (a : ℝ) / (p : ℝ)) = 1 :=
      fun a _ => by
        rw [show ((p * k : ℤ) : ℝ) * (a : ℝ) / (p : ℝ) = ((k * (a : ℤ) : ℤ) : ℝ) by
          push_cast; rw [mul_assoc, mul_div_cancel_left₀ _ hpR]]
        exact g44_e_int _
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  · rw [if_neg hd]
    let ω : ℂ := g44_e ((d : ℝ) / (p : ℝ))
    have hω_ne : ω ≠ 1 := by
      intro h1
      obtain ⟨k, hk⟩ := g44_e_eq_one_iff.mp h1
      have hdR : (d : ℝ) = (k : ℝ) * (p : ℝ) := (div_eq_iff hpR).mp hk
      have hdZ : d = (p : ℤ) * k := by
        have : (d : ℝ) = (((p : ℤ) * k : ℤ) : ℝ) := by push_cast; linarith
        exact Int.cast_injective this
      exact hd ⟨k, hdZ⟩
    have hω_pow : ω ^ p = 1 := by
      dsimp only [ω]
      rw [← g44_e_nat_mul, mul_div_cancel₀ _ hpR]
      exact g44_e_int d
    have hsum_eq : ∑ a ∈ Finset.range p, g44_e ((d : ℝ) * (a : ℝ) / (p : ℝ)) =
        ∑ a ∈ Finset.range p, ω ^ a :=
      Finset.sum_congr rfl fun a _ => by
        dsimp only [ω]
        rw [← g44_e_nat_mul]; congr 1; ring
    rw [hsum_eq]
    have hgeom : (∑ a ∈ Finset.range p, ω ^ a) * (ω - 1) = 0 := by
      rw [geom_sum_mul, hω_pow, sub_self]
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hω_ne)

private lemma g44_sieve_lower_mod_prime {p : ℕ} (hp : p.Prime)
    (A : Finset (ZMod p)) (hA : A.card = p / 2)
    (S : Finset ℕ) (hS : ∀ n ∈ S, (n : ZMod p) ∉ A) :
    (1 / 2 : ℝ) * (S.card : ℝ) ^ 2 ≤
      ∑ a ∈ Finset.Ico 1 p, ‖∑ n ∈ S, g44_e ((n : ℝ) * (((a : ℚ) / (p : ℚ) : ℚ) : ℝ))‖ ^ 2 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp2 : 2 ≤ p := hp.two_le
  let Z : ZMod p → ℕ := fun r => (S.filter (fun n : ℕ => (n : ZMod p) = r)).card
  have hparsevalC : ((∑ a ∈ Finset.range p,
        ‖∑ n ∈ S, g44_e ((n : ℝ) * (a : ℝ) / (p : ℝ))‖ ^ 2 : ℝ) : ℂ) =
      (p : ℂ) * ∑ r : ZMod p, ((Z r : ℂ) ^ 2) := by
    push_cast
    have hnorm : ∀ a : ℕ, (‖∑ n ∈ S, g44_e ((n : ℝ) * (a : ℝ) / (p : ℝ))‖ : ℂ) ^ 2 =
        ∑ n ∈ S, ∑ m ∈ S, g44_e ((((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * (a : ℝ) / (p : ℝ)) := fun a => by
      rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum,
        Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
      rw [← g44_e_sub]; congr 1; push_cast; ring
    simp_rw [hnorm]
    rw [Finset.sum_comm]
    have hswap : ∑ n ∈ S, ∑ a ∈ Finset.range p, ∑ m ∈ S,
          g44_e ((((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * (a : ℝ) / (p : ℝ)) =
        (p : ℂ) * ∑ n ∈ S, (Z (n : ZMod p) : ℂ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => by
        rw [Finset.sum_comm]
        have hterm : ∀ m ∈ S, ∑ a ∈ Finset.range p,
              g44_e ((((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * (a : ℝ) / (p : ℝ)) =
            if (m : ZMod p) = (n : ZMod p) then (p : ℂ) else 0 := fun m _ => by
          rw [g44_orthog_mod_p hp.pos]
          have hiff : (p : ℤ) ∣ (n : ℤ) - (m : ℤ) ↔ (m : ZMod p) = (n : ZMod p) := by
            rw [← ZMod.intCast_eq_intCast_iff_dvd_sub, Int.cast_natCast, Int.cast_natCast]
          by_cases h : (m : ZMod p) = (n : ZMod p)
          · rw [if_pos (hiff.mpr h), if_pos h]
          · rw [if_neg (fun hd => h (hiff.mp hd)), if_neg h]
        rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
          mul_comm]
    rw [hswap]; congr 1
    rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (ZMod p)))
      (g := fun n : ℕ => (n : ZMod p)) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hc : ∀ n ∈ S.filter (fun n : ℕ => (n : ZMod p) = r), (Z (n : ZMod p) : ℂ) = (Z r : ℂ) :=
      fun n hn => by rw [(Finset.mem_filter.mp hn).2]
    rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]; dsimp only [Z]; rw [sq]
  have hparseval : ∑ a ∈ Finset.range p,
        ‖∑ n ∈ S, g44_e ((n : ℝ) * (a : ℝ) / (p : ℝ))‖ ^ 2 =
      (p : ℝ) * ∑ r : ZMod p, (Z r : ℝ) ^ 2 := by
    have hre := congrArg Complex.re hparsevalC
    rw [Complex.ofReal_re] at hre
    have hrhs : ((p : ℂ) * ∑ r : ZMod p, (Z r : ℂ) ^ 2).re =
        (p : ℝ) * ∑ r : ZMod p, (Z r : ℝ) ^ 2 := by
      have heq : (p : ℂ) * ∑ r : ZMod p, (Z r : ℂ) ^ 2 =
          (((p : ℝ) * ∑ r : ZMod p, (Z r : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [heq, Complex.ofReal_re]
    linarith
  let B : Finset (ZMod p) := Finset.univ \ A
  have hB_card : B.card = p - p / 2 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, ZMod.card, hA]
  have hsumZ : ∑ r ∈ B, (Z r : ℝ) = (S.card : ℝ) := by
    have hnat : ∑ r ∈ B, Z r = S.card := by
      dsimp only [Z]
      rw [← Finset.card_biUnion]
      · congr 1; ext n
        simp only [Finset.mem_biUnion, Finset.mem_filter, B, Finset.mem_sdiff, Finset.mem_univ,
          true_and]
        exact ⟨fun ⟨_, _, hn, _⟩ => hn, fun hn => ⟨(n : ZMod p), hS n hn, hn, rfl⟩⟩
      · intro r₁ _ r₂ _ hne
        change Disjoint _ _; rw [Finset.disjoint_left]
        intro n h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    exact_mod_cast hnat
  have hcs : (S.card : ℝ) ^ 2 ≤ ((p - p / 2 : ℕ) : ℝ) * ∑ r : ZMod p, (Z r : ℝ) ^ 2 := by
    calc (S.card : ℝ) ^ 2 = (∑ r ∈ B, (Z r : ℝ)) ^ 2 := by rw [hsumZ]
      _ ≤ (B.card : ℝ) * ∑ r ∈ B, (Z r : ℝ) ^ 2 := g44_cauchy_schwarz B fun r => (Z r : ℝ)
      _ ≤ ((p - p / 2 : ℕ) : ℝ) * ∑ r : ZMod p, (Z r : ℝ) ^ 2 := by
          rw [hB_card]
          exact mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B)
              fun _ _ _ => sq_nonneg _)
            (Nat.cast_nonneg _)
  have hsplit : ∑ a ∈ Finset.range p, ‖∑ n ∈ S, g44_e ((n : ℝ) * (a : ℝ) / (p : ℝ))‖ ^ 2 =
      (S.card : ℝ) ^ 2 +
        ∑ a ∈ Finset.Ico 1 p, ‖∑ n ∈ S, g44_e ((n : ℝ) * (((a : ℚ) / (p : ℚ) : ℚ) : ℝ))‖ ^ 2 := by
    rw [show Finset.range p = insert 0 (Finset.Ico 1 p) by
          ext a; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega,
      Finset.sum_insert (by simp)]
    congr 1
    · simp only [Nat.cast_zero, mul_zero, zero_div, g44_e_zero, Finset.sum_const, nsmul_eq_mul,
        mul_one, Complex.norm_natCast]
    · refine Finset.sum_congr rfl fun a _ => ?_
      congr 1; congr 1; refine Finset.sum_congr rfl fun n _ => ?_
      congr 1; rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, mul_div_assoc]
  have hbm_pos : (0 : ℝ) < ((p - p / 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hratio : 3 * ((p - p / 2 : ℕ) : ℝ) ≤ 2 * (p : ℝ) := by
    have : 3 * (p - p / 2) ≤ 2 * p := by omega
    exact_mod_cast this
  nlinarith [mul_le_mul_of_nonneg_left hcs (Nat.cast_nonneg (α := ℝ) p)]

private lemma g44_farey_sep {p₁ p₂ a₁ a₂ Q : ℕ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hQ₁ : p₁ ≤ Q) (hQ₂ : p₂ ≤ Q)
    (ha₁ : a₁ ∈ Finset.Ico 1 p₁) (ha₂ : a₂ ∈ Finset.Ico 1 p₂)
    (hne : (a₁ : ℚ) / (p₁ : ℚ) ≠ (a₂ : ℚ) / (p₂ : ℚ)) (k : ℤ) :
    1 / (Q : ℝ) ^ 2 ≤ |(((a₁ : ℚ) / (p₁ : ℚ) : ℚ) : ℝ) -
      (((a₂ : ℚ) / (p₂ : ℚ) : ℚ) : ℝ) - (k : ℝ)| := by
  have hp1_pos : (0 : ℝ) < (p₁ : ℝ) := Nat.cast_pos.mpr hp₁.pos
  have hp2_pos : (0 : ℝ) < (p₂ : ℝ) := Nat.cast_pos.mpr hp₂.pos
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hp₁.pos hQ₁)
  rcases Finset.mem_Ico.mp ha₁ with ⟨ha1l, ha1r⟩
  rcases Finset.mem_Ico.mp ha₂ with ⟨ha2l, ha2r⟩
  let num : ℤ := (a₁ : ℤ) * (p₂ : ℤ) - (a₂ : ℤ) * (p₁ : ℤ) - k * (p₁ : ℤ) * (p₂ : ℤ)
  have hnum_ne : num ≠ 0 := by
    intro h0
    by_cases hpeq : p₁ = p₂
    · subst hpeq
      have hdiv : (p₁ : ℤ) ∣ (a₁ : ℤ) - (a₂ : ℤ) := by
        refine ⟨k, ?_⟩
        have hmul : ((a₁ : ℤ) - (a₂ : ℤ) - k * (p₁ : ℤ)) * (p₁ : ℤ) = 0 := by
          dsimp only [num] at h0; linear_combination h0
        have := (mul_eq_zero.mp hmul).resolve_right (Int.natCast_ne_zero.mpr hp₁.ne_zero)
        linarith
      rcases hdiv with ⟨t, ht⟩
      have ht0 : t = 0 := by
        have h1 : -((p₁ : ℤ)) < (a₁ : ℤ) - (a₂ : ℤ) := by omega
        have h2 : (a₁ : ℤ) - (a₂ : ℤ) < (p₁ : ℤ) := by omega
        have hp1z : (0 : ℤ) < (p₁ : ℤ) := by omega
        rcases lt_trichotomy t 0 with htn | rfl | htp
        · nlinarith [show t ≤ -1 by omega]
        · rfl
        · nlinarith [show 1 ≤ t by omega]
      have haeq : a₁ = a₂ := by rw [ht0, mul_zero] at ht; omega
      exact hne (by rw [haeq])
    · have hdvdZ : (p₁ : ℤ) ∣ (a₁ : ℤ) * (p₂ : ℤ) :=
        ⟨(a₂ : ℤ) + k * (p₂ : ℤ), by dsimp only [num] at h0; linarith⟩
      have hdvdN : p₁ ∣ a₁ * p₂ := by exact_mod_cast hdvdZ
      rcases hp₁.dvd_mul.mp hdvdN with h1 | h2
      · exact absurd (Nat.le_of_dvd (by omega) h1) (by omega)
      · exact hpeq ((Nat.prime_dvd_prime_iff_eq hp₁ hp₂).mp h2)
  have hnum_abs : (1 : ℝ) ≤ |(num : ℝ)| := by
    have : (1 : ℤ) ≤ |num| := Int.one_le_abs hnum_ne
    exact_mod_cast this
  have hrew : (((a₁ : ℚ) / (p₁ : ℚ) : ℚ) : ℝ) - (((a₂ : ℚ) / (p₂ : ℚ) : ℚ) : ℝ) - (k : ℝ) =
      (num : ℝ) / ((p₁ : ℝ) * (p₂ : ℝ)) := by
    rw [Rat.cast_div, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast,
      Rat.cast_natCast, Rat.cast_natCast, eq_div_iff (mul_pos hp1_pos hp2_pos).ne']
    dsimp only [num]; push_cast
    rw [sub_mul, sub_mul, div_mul_eq_mul_div,
      show (a₁ : ℝ) * ((p₁ : ℝ) * (p₂ : ℝ)) = (p₁ : ℝ) * ((a₁ : ℝ) * (p₂ : ℝ)) by ring,
      mul_div_cancel_left₀ _ hp1_pos.ne',
      div_mul_eq_mul_div,
      show (a₂ : ℝ) * ((p₁ : ℝ) * (p₂ : ℝ)) = (p₂ : ℝ) * ((a₂ : ℝ) * (p₁ : ℝ)) by ring,
      mul_div_cancel_left₀ _ hp2_pos.ne']
    ring
  rw [hrew, abs_div, abs_of_pos (mul_pos hp1_pos hp2_pos),
    div_le_div_iff₀ (pow_pos hQ_pos 2) (mul_pos hp1_pos hp2_pos)]
  have hpp : (p₁ : ℝ) * (p₂ : ℝ) ≤ (Q : ℝ) ^ 2 := by
    have : p₁ * p₂ ≤ Q ^ 2 := by rw [sq]; exact Nat.mul_le_mul hQ₁ hQ₂
    exact_mod_cast this
  nlinarith

private lemma g44_farey_sep_zero {p a Q : ℕ} (hp : p.Prime) (hQ : p ≤ Q)
    (ha : a ∈ Finset.Ico 1 p) (k : ℤ) :
    1 / (Q : ℝ) ^ 2 ≤ |(((a : ℚ) / (p : ℚ) : ℚ) : ℝ) - (k : ℝ)| := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hp.pos hQ)
  rcases Finset.mem_Ico.mp ha with ⟨hal, har⟩
  let num : ℤ := (a : ℤ) - k * (p : ℤ)
  have hnum_ne : num ≠ 0 := fun h0 => by
    have hk : (a : ℤ) = k * (p : ℤ) := by dsimp only [num] at h0; linarith
    have ha1 : (1 : ℤ) ≤ (a : ℤ) := by omega
    have hap : (a : ℤ) < (p : ℤ) := by omega
    rcases le_or_gt k 0 with hk0 | hk1
    · nlinarith
    · nlinarith [show 1 ≤ k by omega]
  have hnum_abs : (1 : ℝ) ≤ |(num : ℝ)| := by
    have : (1 : ℤ) ≤ |num| := Int.one_le_abs hnum_ne
    exact_mod_cast this
  have hrew : (((a : ℚ) / (p : ℚ) : ℚ) : ℝ) - (k : ℝ) = (num : ℝ) / (p : ℝ) := by
    rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, eq_div_iff hp_pos.ne',
      sub_mul, div_mul_cancel₀ _ hp_pos.ne']
    dsimp only [num]; push_cast; ring
  rw [hrew, abs_div, abs_of_pos hp_pos, div_le_div_iff₀ (pow_pos hQ_pos 2) hp_pos]
  have hpQ2 : (p : ℝ) ≤ (Q : ℝ) ^ 2 := by
    have : p ≤ Q * Q := hQ.trans (Nat.le_mul_of_pos_right Q (lt_of_lt_of_le hp.pos hQ))
    rw [sq]; exact_mod_cast this
  nlinarith

private lemma g44_main {k : ℕ} (hk : 1000 ≤ k)
    (N Q : ℕ) (p : Fin k → ℕ) (A : (i : Fin k) → Finset (ZMod (p i)))
    (S : Finset ℕ) (hS_sub : S ⊆ Finset.Icc 1 N)
    (hS_av : ∀ x ∈ S, ∀ i, (x : ZMod (p i)) ∉ A i)
    (hp : ∀ i, (p i).Prime) (hmono : StrictMono p)
    (hQ_le : ∀ i, p i ≤ Q) (hQN : Q ^ 2 < N)
    (hA : ∀ i, (A i).card = (p i) / 2) :
    10 * S.card ≤ N := by
  have hQ1 : 1 ≤ Q := by
    have := (hp ⟨0, by omega⟩).two_le
    have := hQ_le ⟨0, by omega⟩
    omega
  let Fi : Fin k → Finset ℚ := fun i =>
    (Finset.Ico 1 (p i)).image fun a : ℕ => (a : ℚ) / (p i : ℚ)
  let X : Finset ℚ := insert 0 ((Finset.univ : Finset (Fin k)).biUnion Fi)
  have h0_notMem : (0 : ℚ) ∉ (Finset.univ : Finset (Fin k)).biUnion Fi := by
    intro hmem
    rcases Finset.mem_biUnion.mp hmem with ⟨i, _, hi⟩
    rcases Finset.mem_image.mp hi with ⟨a, ha, ha0⟩
    have hal : 1 ≤ a := (Finset.mem_Ico.mp ha).1
    have hpos : (0 : ℚ) < (a : ℚ) / (p i : ℚ) :=
      div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (hp i).pos)
    linarith
  have hsep : ∀ q₁ ∈ X, ∀ q₂ ∈ X, q₁ ≠ q₂ → ∀ k' : ℤ,
      1 / (Q : ℝ) ^ 2 ≤ |(q₁ : ℝ) - (q₂ : ℝ) - (k' : ℝ)| := by
    intro q₁ hq₁ q₂ hq₂ hne k'
    rcases Finset.mem_insert.mp hq₁ with rfl | hq1' <;>
      rcases Finset.mem_insert.mp hq₂ with rfl | hq2'
    · exact absurd rfl hne
    · rcases Finset.mem_biUnion.mp hq2' with ⟨j, _, hj⟩
      rcases Finset.mem_image.mp hj with ⟨b, hb, rfl⟩
      have h := g44_farey_sep_zero (hp j) (hQ_le j) hb (-k')
      have heq : |(0 : ℝ) - (((b : ℚ) / (p j : ℚ) : ℚ) : ℝ) - (k' : ℝ)| =
          |(((b : ℚ) / (p j : ℚ) : ℚ) : ℝ) - ((-k' : ℤ) : ℝ)| := by
        rw [show (0 : ℝ) - (((b : ℚ) / (p j : ℚ) : ℚ) : ℝ) - (k' : ℝ) =
            -((((b : ℚ) / (p j : ℚ) : ℚ) : ℝ) - ((-k' : ℤ) : ℝ)) by push_cast; ring,
          abs_neg]
      rw [Rat.cast_zero, heq]
      exact h
    · rcases Finset.mem_biUnion.mp hq1' with ⟨i, _, hi⟩
      rcases Finset.mem_image.mp hi with ⟨a, ha, rfl⟩
      rw [Rat.cast_zero, sub_zero]
      exact g44_farey_sep_zero (hp i) (hQ_le i) ha k'
    · rcases Finset.mem_biUnion.mp hq1' with ⟨i, _, hi⟩
      rcases Finset.mem_image.mp hi with ⟨a, ha, rfl⟩
      rcases Finset.mem_biUnion.mp hq2' with ⟨j, _, hj⟩
      rcases Finset.mem_image.mp hj with ⟨b, hb, rfl⟩
      exact g44_farey_sep (hp i) (hp j) (hQ_le i) (hQ_le j) ha hb hne k'
  have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin k)) : Set (Fin k)) Fi := by
    intro i _ j _ hij
    change Disjoint _ _; rw [Finset.disjoint_left]
    intro q hqi hqj
    rcases Finset.mem_image.mp hqi with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hqj with ⟨b, hb, heq⟩
    have hmulQ : (b : ℚ) * (p i : ℚ) = (a : ℚ) * (p j : ℚ) :=
      (div_eq_div_iff (Nat.cast_ne_zero.mpr (hp j).ne_zero)
        (Nat.cast_ne_zero.mpr (hp i).ne_zero)).mp heq
    have hmulN : b * p i = a * p j := by exact_mod_cast hmulQ
    have hdvd : p i ∣ a * p j := ⟨b, by linarith⟩
    rcases (hp i).dvd_mul.mp hdvd with h1 | h2
    · rcases Finset.mem_Ico.mp ha with ⟨hal, har⟩
      exact absurd (Nat.le_of_dvd (by omega) h1) (by omega)
    · exact hij (hmono.injective ((Nat.prime_dvd_prime_iff_eq (hp i) (hp j)).mp h2))
  let T : ℚ → ℂ := fun α => ∑ n ∈ S, g44_e ((n : ℝ) * (α : ℝ))
  have hlow : 501 * (S.card : ℝ) ^ 2 ≤ ∑ α ∈ X, ‖T α‖ ^ 2 := by
    rw [show X = insert 0 ((Finset.univ : Finset (Fin k)).biUnion Fi) from rfl,
      Finset.sum_insert h0_notMem, Finset.sum_biUnion hdisj]
    have h0term : ‖T 0‖ ^ 2 = (S.card : ℝ) ^ 2 := by
      dsimp only [T]
      simp only [Rat.cast_zero, mul_zero, g44_e_zero, Finset.sum_const, nsmul_eq_mul, mul_one,
        Complex.norm_natCast]
    have hiterms : ∀ i : Fin k,
        (1 / 2 : ℝ) * (S.card : ℝ) ^ 2 ≤ ∑ α ∈ Fi i, ‖T α‖ ^ 2 := fun i => by
      dsimp only [Fi]
      rw [Finset.sum_image]
      · exact g44_sieve_lower_mod_prime (hp i) (A i) (hA i) S fun n hn => hS_av n hn i
      · intro a₁ _ a₂ _ h
        have hp0 : (p i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hp i).ne_zero
        have hq : (a₁ : ℚ) = (a₂ : ℚ) :=
          calc (a₁ : ℚ) = (a₁ : ℚ) / (p i : ℚ) * (p i : ℚ) := (div_mul_cancel₀ _ hp0).symm
            _ = (a₂ : ℚ) / (p i : ℚ) * (p i : ℚ) := by dsimp only at h; rw [h]
            _ = (a₂ : ℚ) := div_mul_cancel₀ _ hp0
        exact Nat.cast_injective hq
    have hkR : (1000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hsum_i : 500 * (S.card : ℝ) ^ 2 ≤ ∑ i : Fin k, ∑ α ∈ Fi i, ‖T α‖ ^ 2 := by
      calc 500 * (S.card : ℝ) ^ 2
          ≤ (k : ℝ) * ((1 / 2 : ℝ) * (S.card : ℝ) ^ 2) := by nlinarith [sq_nonneg (S.card : ℝ)]
        _ = ∑ _i : Fin k, (1 / 2 : ℝ) * (S.card : ℝ) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ ∑ i : Fin k, ∑ α ∈ Fi i, ‖T α‖ ^ 2 :=
            Finset.sum_le_sum fun i _ => hiterms i
    linarith
  have hup : ∑ α ∈ X, ‖T α‖ ^ 2 ≤ 5 * (N : ℝ) * (S.card : ℝ) :=
    g44_large_sieve hQ1 hQN hS_sub hsep
  rcases Nat.eq_zero_or_pos S.card with hc0 | hc_pos
  · omega
  · have hcR : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hc_pos
    have h10R : (10 : ℝ) * (S.card : ℝ) ≤ (N : ℝ) := by nlinarith
    exact_mod_cast h10R

end

theorem green_44.variants.less_than_sqrt :
    ∀ (N : ℕ) (p : Fin 1000 → ℕ) (A : (i : Fin 1000) → Finset (ZMod (p i))),
      let remaining := (Finset.Icc 1 N).filter (fun x => ∀ i, (x : ZMod (p i)) ∉ A i)
      (∀ i, (p i).Prime) →
      StrictMono p →
      (p 999) ^ 2 < N →
      (∀ i, (A i).card = (p i) / 2) →
      10 * remaining.card ≤ N := by
  intro N p A remaining hp hmono hQN hA
  exact g44_main (le_refl 1000) N (p 999) p A remaining
    (Finset.filter_subset _ _)
    (fun x hx => (Finset.mem_filter.mp hx).2)
    hp hmono (fun i => hmono.monotone (by omega : i ≤ 999)) hQN hA

end OpenProofs.Green44
