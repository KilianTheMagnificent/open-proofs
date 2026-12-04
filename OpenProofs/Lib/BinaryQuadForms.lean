import OpenProofs.Lib.SiegelTheorem
import OpenProofs.Lib.TernaryQuadraticReduction
import Mathlib.Data.Nat.Totient

/-!
# Lower Bound on Genus-0 Reduced Binary Quadratic Forms via L(1, χ_m)

For a square-free integer `m > 3` with `m ≡ 3 (mod 8)`, we construct the finite set
`genusZeroFinset m` of reduced positive definite binary quadratic forms `a x² + b x y + c y²`
of discriminant `-m` (`4ac - b² = m`, `0 < a ≤ c`, `|b| ≤ a`) such that `2 f(x₀, y₀) ≡ -1 (mod m)`
is solvable, and prove the elementary hyperbola + bounding-box lower bound:
`|(genusZeroFinset m)| ≥ (1/4) * (φ(m)/m) * (√m / 2^ω(m)) * L(1, χ_m).re`.
-/

open Finset Filter
open scoped Real Topology

namespace OpenProofs.Lib

/-! ### Section 1: Finite sets of reduced and genus-0 binary quadratic forms -/

lemma reducedForm_bounds {m : ℕ} {f : ℕ × ℤ × ℕ} (hf : IsReducedForm m f) :
    1 ≤ f.1 ∧ f.1 ≤ m ∧ -(m : ℤ) ≤ f.2.1 ∧ f.2.1 ≤ (m : ℤ) ∧ 1 ≤ f.2.2 ∧ f.2.2 ≤ m := by
  rcases hf with ⟨ha, hac, hb, hdisc⟩
  have hb2 : f.2.1 ^ 2 ≤ (f.1 : ℤ) * (f.2.2 : ℤ) := by
    have h1 : f.2.1 ^ 2 ≤ (f.1 : ℤ) ^ 2 := by
      rw [← sq_abs f.2.1]
      exact pow_le_pow_left₀ (abs_nonneg _) hb 2
    have h2 : (f.1 : ℤ) ^ 2 ≤ (f.1 : ℤ) * (f.2.2 : ℤ) := by
      have : (f.1 : ℤ) ≤ (f.2.2 : ℤ) := Int.ofNat_le.mpr hac
      nlinarith
    exact h1.trans h2
  have h3ac : 3 * (f.1 : ℤ) * (f.2.2 : ℤ) ≤ (m : ℤ) := by linarith
  have ha_le : f.1 ≤ m := by
    have : (f.1 : ℤ) ≤ (m : ℤ) := by nlinarith
    exact Int.ofNat_le.mp this
  have hc_le : f.2.2 ≤ m := by
    have : (f.2.2 : ℤ) ≤ (m : ℤ) := by nlinarith
    exact Int.ofNat_le.mp this
  have hble := abs_le.mp hb
  refine ⟨ha, ha_le, by omega, by omega, by omega, hc_le⟩

/-- The finite set of all reduced binary quadratic forms of discriminant `-m`. -/
noncomputable def reducedFormsFinset (m : ℕ) : Finset (ℕ × ℤ × ℕ) := by
  classical
  exact ((Finset.Icc 1 m) ×ˢ ((Finset.Icc (-(m : ℤ)) (m : ℤ)) ×ˢ (Finset.Icc 1 m))).filter
    (IsReducedForm m)

/-- The finite set of reduced forms of discriminant `-m` lying in the genus `2 f ≡ -1 (mod m)`. -/
noncomputable def genusZeroFinset (m : ℕ) : Finset (ℕ × ℤ × ℕ) := by
  classical
  exact (reducedFormsFinset m).filter (InGenusZero m)

lemma mem_reducedFormsFinset {m : ℕ} {f : ℕ × ℤ × ℕ} :
    f ∈ reducedFormsFinset m ↔ IsReducedForm m f := by
  classical
  simp only [reducedFormsFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  refine ⟨And.right, fun hf => ⟨?_, hf⟩⟩
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := reducedForm_bounds hf
  exact ⟨⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩⟩

lemma mem_genusZeroFinset {m : ℕ} {f : ℕ × ℤ × ℕ} :
    f ∈ genusZeroFinset m ↔ InGenusZero m f := by
  classical
  simp only [genusZeroFinset, Finset.mem_filter, mem_reducedFormsFinset]
  exact ⟨And.right, fun hf => ⟨hf.1, hf⟩⟩

/-! ### Section 2: Reduction of positive definite binary forms via `SL₂(ℤ)` -/

private lemma reduce_binary_form_aux :
    ∀ (N : ℕ) (m a c : ℕ) (b : ℤ),
      0 < m → 0 < a → 4 * (a : ℤ) * (c : ℤ) - b ^ 2 = (m : ℤ) →
      2 * (a + c) + (if c < a then 1 else 0) ≤ N →
      ∃ f ∈ reducedFormsFinset m, ∃ g : Matrix (Fin 2) (Fin 2) ℤ, g.det = 1 ∧
        ∀ x y : ℤ,
          evalForm f x y =
            (a : ℤ) * (g 0 0 * x + g 0 1 * y) ^ 2 +
            b * (g 0 0 * x + g 0 1 * y) * (g 1 0 * x + g 1 1 * y) +
            (c : ℤ) * (g 1 0 * x + g 1 1 * y) ^ 2 := by
  intro N
  induction N with
  | zero =>
    intro m a c b _ ha _ hN; omega
  | succ N ih =>
    intro m a c b hm ha hdisc hN
    have hc : 0 < c := by
      have : 0 < 4 * (a : ℤ) * (c : ℤ) := by nlinarith [sq_nonneg b]
      nlinarith
    by_cases hca : c < a
    · have hdisc' : 4 * (c : ℤ) * (a : ℤ) - (-b) ^ 2 = (m : ℤ) := by linarith
      have hmeas : 2 * (c + a) + (if a < c then 1 else 0) ≤ N := by
        have hnot : ¬ (a < c) := not_lt.mpr hca.le
        simp only [if_pos hca] at hN; simp only [if_neg hnot]; omega
      obtain ⟨f, hf, g, hgdet, hgeq⟩ := ih m c a (-b) hm hc hdisc' hmeas
      let S : Matrix (Fin 2) (Fin 2) ℤ := !![0, -1; 1, 0]
      refine ⟨f, hf, S * g, ?_, ?_⟩
      · rw [Matrix.det_mul, hgdet]; simp [S, Matrix.det_fin_two]
      · intro x y
        rw [hgeq x y]
        simp only [S, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        ring
    · have hac : a ≤ c := not_lt.mp hca
      by_cases hb_hi : (a : ℤ) < b
      · let b' : ℤ := b - 2 * (a : ℤ)
        have hc'pos : 0 < (c : ℤ) - b + (a : ℤ) := by
          have : 4 * (a : ℤ) * ((c : ℤ) - b + (a : ℤ)) = (m : ℤ) + b' ^ 2 := by dsimp [b']; linarith
          nlinarith [sq_nonneg b']
        let c' : ℕ := ((c : ℤ) - b + (a : ℤ)).toNat
        have hc'_coe : (c' : ℤ) = (c : ℤ) - b + (a : ℤ) := Int.toNat_of_nonneg hc'pos.le
        have hdisc' : 4 * (a : ℤ) * (c' : ℤ) - b' ^ 2 = (m : ℤ) := by
          rw [hc'_coe]; dsimp [b']; linarith
        have hc'_lt : c' < c := by omega
        have hmeas : 2 * (a + c') + (if c' < a then 1 else 0) ≤ N := by
          simp only [if_neg hca] at hN; split_ifs <;> omega
        obtain ⟨f, hf, g, hgdet, hgeq⟩ := ih m a c' b' hm ha hdisc' hmeas
        let T : Matrix (Fin 2) (Fin 2) ℤ := !![1, -1; 0, 1]
        refine ⟨f, hf, T * g, ?_, ?_⟩
        · rw [Matrix.det_mul, hgdet]; simp [T, Matrix.det_fin_two]
        · intro x y
          rw [hgeq x y, hc'_coe]
          simp only [T, b', Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          ring
      · by_cases hb_lo : b < -(a : ℤ)
        · let b' : ℤ := b + 2 * (a : ℤ)
          have hc'pos : 0 < (c : ℤ) + b + (a : ℤ) := by
            have : 4 * (a : ℤ) * ((c : ℤ) + b + (a : ℤ)) = (m : ℤ) + b' ^ 2 := by dsimp [b']; linarith
            nlinarith [sq_nonneg b']
          let c' : ℕ := ((c : ℤ) + b + (a : ℤ)).toNat
          have hc'_coe : (c' : ℤ) = (c : ℤ) + b + (a : ℤ) := Int.toNat_of_nonneg hc'pos.le
          have hdisc' : 4 * (a : ℤ) * (c' : ℤ) - b' ^ 2 = (m : ℤ) := by
            rw [hc'_coe]; dsimp [b']; linarith
          have hc'_lt : c' < c := by omega
          have hmeas : 2 * (a + c') + (if c' < a then 1 else 0) ≤ N := by
            simp only [if_neg hca] at hN; split_ifs <;> omega
          obtain ⟨f, hf, g, hgdet, hgeq⟩ := ih m a c' b' hm ha hdisc' hmeas
          let T : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; 0, 1]
          refine ⟨f, hf, T * g, ?_, ?_⟩
          · rw [Matrix.det_mul, hgdet]; simp [T, Matrix.det_fin_two]
          · intro x y
            rw [hgeq x y, hc'_coe]
            simp only [T, b', Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
            ring
        · have hbabs : |b| ≤ (a : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
          have hf : (a, b, c) ∈ reducedFormsFinset m :=
            mem_reducedFormsFinset.mpr ⟨ha, hac, hbabs, hdisc⟩
          refine ⟨(a, b, c), hf, 1, Matrix.det_one, fun x y => ?_⟩
          simp [evalForm]

lemma reduce_binary_form {m a c : ℕ} {b : ℤ} (hm : 0 < m) (ha : 0 < a)
    (hdisc : 4 * (a : ℤ) * (c : ℤ) - b ^ 2 = (m : ℤ)) :
    ∃ f ∈ reducedFormsFinset m, ∃ g : Matrix (Fin 2) (Fin 2) ℤ, g.det = 1 ∧
      ∀ x y : ℤ,
        evalForm f x y =
          (a : ℤ) * (g 0 0 * x + g 0 1 * y) ^ 2 +
          b * (g 0 0 * x + g 0 1 * y) * (g 1 0 * x + g 1 1 * y) +
          (c : ℤ) * (g 1 0 * x + g 1 1 * y) ^ 2 :=
  reduce_binary_form_aux (2 * (a + c) + (if c < a then 1 else 0)) m a c b hm ha hdisc le_rfl

/-! ### Section 3: Representation count vs roots of `B² ≡ -m (mod 4k)` -/

/-- Number of solutions `B ∈ {0, ..., 2k - 1}` to `4k ∣ B² + m`. -/
def sqRoots4 (m k : ℕ) : ℕ :=
  ((Finset.range (2 * k)).filter fun B : ℕ => (4 * (k : ℤ)) ∣ (B : ℤ) ^ 2 + (m : ℤ)).card

/-- Number of integer solutions `(x, y)` in `[-2k, 2k]²` to `evalForm f x y = k`. -/
noncomputable def formRepCount (f : ℕ × ℤ × ℕ) (k : ℕ) : ℕ :=
  ((Finset.Icc (-(2 * (k : ℤ))) (2 * (k : ℤ)) ×ˢ Finset.Icc (-(2 * (k : ℤ))) (2 * (k : ℤ))).filter
    fun p : ℤ × ℤ => evalForm f p.1 p.2 = (k : ℤ)).card

lemma evalForm_eq_bounds {m k : ℕ} {f : ℕ × ℤ × ℕ} (hf : IsReducedForm m f) (hk : 1 ≤ k)
    {x y : ℤ} (heq : evalForm f x y = (k : ℤ)) :
    -(2 * (k : ℤ)) ≤ x ∧ x ≤ 2 * (k : ℤ) ∧ -(2 * (k : ℤ)) ≤ y ∧ y ≤ 2 * (k : ℤ) := by
  rcases hf with ⟨ha, hac, hb, hdisc⟩
  have hid : 4 * (f.1 : ℤ) * (k : ℤ) = (2 * (f.1 : ℤ) * x + f.2.1 * y) ^ 2 + (m : ℤ) * y ^ 2 := by
    unfold evalForm at heq
    linear_combination 4 * (f.1 : ℤ) * (-heq) + y ^ 2 * hdisc
  have h3a2 : 3 * (f.1 : ℤ) ^ 2 ≤ (m : ℤ) := by
    have hb2 : f.2.1 ^ 2 ≤ (f.1 : ℤ) ^ 2 := by
      rw [← sq_abs f.2.1]; exact pow_le_pow_left₀ (abs_nonneg _) hb 2
    have : (f.1 : ℤ) ≤ (f.2.2 : ℤ) := Int.ofNat_le.mpr hac
    nlinarith
  have hy2 : y ^ 2 ≤ 4 * (k : ℤ) ^ 2 := by
    have hmy : (m : ℤ) * y ^ 2 ≤ 4 * (f.1 : ℤ) * (k : ℤ) := by
      nlinarith [sq_nonneg (2 * (f.1 : ℤ) * x + f.2.1 * y)]
    have h1 : 3 * (f.1 : ℤ) ^ 2 * y ^ 2 ≤ 4 * (f.1 : ℤ) * (k : ℤ) := by nlinarith [sq_nonneg y]
    have ha1 : (1 : ℤ) ≤ (f.1 : ℤ) := Int.ofNat_le.mpr ha
    have hk1 : (1 : ℤ) ≤ (k : ℤ) := Int.ofNat_le.mpr hk
    have h2 : 3 * (f.1 : ℤ) * y ^ 2 ≤ 4 * (k : ℤ) := by nlinarith
    have h3 : y ^ 2 ≤ 4 * (k : ℤ) := by nlinarith [sq_nonneg y]
    have hk2 : (k : ℤ) ≤ (k : ℤ) ^ 2 := by nlinarith
    linarith
  have hy_abs : |y| ≤ 2 * (k : ℤ) := by
    have : |y| ^ 2 ≤ (2 * (k : ℤ)) ^ 2 := by rw [sq_abs]; linarith
    nlinarith [abs_nonneg y]
  have h2ax_by : |2 * (f.1 : ℤ) * x + f.2.1 * y| ≤ 2 * (f.1 : ℤ) * (k : ℤ) := by
    have h1 : (2 * (f.1 : ℤ) * x + f.2.1 * y) ^ 2 ≤ 4 * (f.1 : ℤ) * (k : ℤ) := by
      nlinarith [sq_nonneg y]
    have ha1 : (1 : ℤ) ≤ (f.1 : ℤ) := Int.ofNat_le.mpr ha
    have hk1 : (1 : ℤ) ≤ (k : ℤ) := Int.ofNat_le.mpr hk
    have hak1 : 1 ≤ (f.1 : ℤ) * (k : ℤ) := by nlinarith
    have hak2 : (f.1 : ℤ) * (k : ℤ) ≤ ((f.1 : ℤ) * (k : ℤ)) ^ 2 := by nlinarith
    have h2 : (2 * (f.1 : ℤ) * x + f.2.1 * y) ^ 2 ≤ (2 * (f.1 : ℤ) * (k : ℤ)) ^ 2 := by nlinarith
    have : |2 * (f.1 : ℤ) * x + f.2.1 * y| ^ 2 ≤ (2 * (f.1 : ℤ) * (k : ℤ)) ^ 2 := by rw [sq_abs]; exact h2
    nlinarith [abs_nonneg (2 * (f.1 : ℤ) * x + f.2.1 * y)]
  have hby : |f.2.1 * y| ≤ 2 * (f.1 : ℤ) * (k : ℤ) := by
    rw [abs_mul]
    calc
      |f.2.1| * |y| ≤ (f.1 : ℤ) * (2 * (k : ℤ)) :=
        mul_le_mul hb hy_abs (abs_nonneg y) (by positivity)
      _ = 2 * (f.1 : ℤ) * (k : ℤ) := by ring
  have h2ax : |2 * (f.1 : ℤ) * x| ≤ 4 * (f.1 : ℤ) * (k : ℤ) := by
    have h1 := abs_le.mp h2ax_by
    have h2 := abs_le.mp hby
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hx_abs : |x| ≤ 2 * (k : ℤ) := by
    have ha0 : (0 : ℤ) < 2 * (f.1 : ℤ) := by omega
    rw [abs_mul, abs_of_pos ha0] at h2ax
    nlinarith
  exact ⟨(abs_le.mp hx_abs).1, (abs_le.mp hx_abs).2, (abs_le.mp hy_abs).1, (abs_le.mp hy_abs).2⟩

private lemma sqRoots4_prim_mem {m q B : ℕ} (hq : 1 ≤ q) {f : ℕ × ℤ × ℕ}
    (hf : f ∈ reducedFormsFinset m) {g : Matrix (Fin 2) (Fin 2) ℤ} (hgdet : g.det = 1)
    (hgeq : ∀ x y : ℤ,
      evalForm f x y =
        (q : ℤ) * (g 0 0 * x + g 0 1 * y) ^ 2 +
        (B : ℤ) * (g 0 0 * x + g 0 1 * y) * (g 1 0 * x + g 1 1 * y) +
        (((B ^ 2 + m) / (4 * q) : ℕ) : ℤ) * (g 1 0 * x + g 1 1 * y) ^ 2) :
    (g.adjugate 0 0, g.adjugate 1 0) ∈
      (Finset.Icc (-(2 * (q : ℤ))) (2 * (q : ℤ)) ×ˢ Finset.Icc (-(2 * (q : ℤ))) (2 * (q : ℤ))).filter
        fun p : ℤ × ℤ => evalForm f p.1 p.2 = (q : ℤ) ∧ Int.gcd p.1 p.2 = 1 := by
  have hmul : g * g.adjugate = 1 := by rw [Matrix.mul_adjugate, hgdet, one_smul]
  have h00 : g 0 0 * g.adjugate 0 0 + g 0 1 * g.adjugate 1 0 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hmul 0) 0
  have h10 : g 1 0 * g.adjugate 0 0 + g 1 1 * g.adjugate 1 0 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hmul 1) 0
  have heval : evalForm f (g.adjugate 0 0) (g.adjugate 1 0) = (q : ℤ) := by
    rw [hgeq, h00, h10]; ring
  have hgcd : Int.gcd (g.adjugate 0 0) (g.adjugate 1 0) = 1 := by
    let d := Int.gcd (g.adjugate 0 0) (g.adjugate 1 0)
    have hd1 : (d : ℤ) ∣ g.adjugate 0 0 := Int.gcd_dvd_left _ _
    have hd2 : (d : ℤ) ∣ g.adjugate 1 0 := Int.gcd_dvd_right _ _
    have hd : (d : ℤ) ∣ 1 := by
      rw [← h00]; exact dvd_add (dvd_mul_of_dvd_right hd1 _) (dvd_mul_of_dvd_right hd2 _)
    exact Nat.dvd_one.mp (by simpa using Int.ofNat_dvd_left.mp hd)
  obtain ⟨hx1, hx2, hy1, hy2⟩ := evalForm_eq_bounds (mem_reducedFormsFinset.mp hf) hq heval
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
    ⟨Finset.mem_Icc.mpr ⟨hx1, hx2⟩, Finset.mem_Icc.mpr ⟨hy1, hy2⟩⟩, heval, hgcd⟩

private lemma sqRoots4_prim_inj {m q B₁ B₂ : ℕ} (hq : 1 ≤ q)
    (hB1_lt : B₁ < 2 * q) (hB2_lt : B₂ < 2 * q)
    {f₁ f₂ : ℕ × ℤ × ℕ} (hf_eq : f₁ = f₂)
    {g₁ g₂ : Matrix (Fin 2) (Fin 2) ℤ} (hg₁det : g₁.det = 1) (hg₂det : g₂.det = 1)
    (hgeq₁ : ∀ x y : ℤ,
      evalForm f₁ x y =
        (q : ℤ) * (g₁ 0 0 * x + g₁ 0 1 * y) ^ 2 +
        (B₁ : ℤ) * (g₁ 0 0 * x + g₁ 0 1 * y) * (g₁ 1 0 * x + g₁ 1 1 * y) +
        (((B₁ ^ 2 + m) / (4 * q) : ℕ) : ℤ) * (g₁ 1 0 * x + g₁ 1 1 * y) ^ 2)
    (hgeq₂ : ∀ x y : ℤ,
      evalForm f₂ x y =
        (q : ℤ) * (g₂ 0 0 * x + g₂ 0 1 * y) ^ 2 +
        (B₂ : ℤ) * (g₂ 0 0 * x + g₂ 0 1 * y) * (g₂ 1 0 * x + g₂ 1 1 * y) +
        (((B₂ ^ 2 + m) / (4 * q) : ℕ) : ℤ) * (g₂ 1 0 * x + g₂ 1 1 * y) ^ 2)
    (hx_eq : g₁.adjugate 0 0 = g₂.adjugate 0 0) (hy_eq : g₁.adjugate 1 0 = g₂.adjugate 1 0) :
    B₁ = B₂ := by
  let M := g₁ * g₂.adjugate
  have hMdet : M.det = 1 := by
    have hadj2 : g₂.adjugate.det = 1 := by
      have h := congrArg Matrix.det (Matrix.mul_adjugate g₂)
      rw [Matrix.det_mul, hg₂det, one_mul, one_smul, Matrix.det_one] at h; exact h
    rw [Matrix.det_mul, hg₁det, hadj2, mul_one]
  have hM00 : M 0 0 = 1 := by
    have h1 : g₁ * g₁.adjugate = 1 := by rw [Matrix.mul_adjugate, hg₁det, one_smul]
    simpa [M, Matrix.mul_apply, Fin.sum_univ_two, hx_eq, hy_eq] using congrFun (congrFun h1 0) 0
  have hM10 : M 1 0 = 0 := by
    have h1 : g₁ * g₁.adjugate = 1 := by rw [Matrix.mul_adjugate, hg₁det, one_smul]
    simpa [M, Matrix.mul_apply, Fin.sum_univ_two, hx_eq, hy_eq] using congrFun (congrFun h1 1) 0
  have hM11 : M 1 1 = 1 := by
    rw [Matrix.det_fin_two, hM00, hM10] at hMdet; linarith
  let t := M 0 1
  have h1_eval : ∀ u v : ℤ,
      (q : ℤ) * (u + t * v) ^ 2 + (B₁ : ℤ) * (u + t * v) * v +
        (((B₁ ^ 2 + m) / (4 * q) : ℕ) : ℤ) * v ^ 2 =
      (q : ℤ) * u ^ 2 + (B₂ : ℤ) * u * v + (((B₂ ^ 2 + m) / (4 * q) : ℕ) : ℤ) * v ^ 2 := by
    intro u v
    let x := g₂.adjugate 0 0 * u + g₂.adjugate 0 1 * v
    let y := g₂.adjugate 1 0 * u + g₂.adjugate 1 1 * v
    have h2mul : g₂ * g₂.adjugate = 1 := by rw [Matrix.mul_adjugate, hg₂det, one_smul]
    have hg2_00 : g₂ 0 0 * g₂.adjugate 0 0 + g₂ 0 1 * g₂.adjugate 1 0 = 1 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun h2mul 0) 0
    have hg2_01 : g₂ 0 0 * g₂.adjugate 0 1 + g₂ 0 1 * g₂.adjugate 1 1 = 0 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun h2mul 0) 1
    have hg2_10 : g₂ 1 0 * g₂.adjugate 0 0 + g₂ 1 1 * g₂.adjugate 1 0 = 0 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun h2mul 1) 0
    have hg2_11 : g₂ 1 0 * g₂.adjugate 0 1 + g₂ 1 1 * g₂.adjugate 1 1 = 1 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun h2mul 1) 1
    have hg1_0 : g₁ 0 0 * x + g₁ 0 1 * y = u + t * v := by
      have hm00 : g₁ 0 0 * g₂.adjugate 0 0 + g₁ 0 1 * g₂.adjugate 1 0 = 1 := by
        simpa [M, Matrix.mul_apply, Fin.sum_univ_two] using hM00
      have hm01 : g₁ 0 0 * g₂.adjugate 0 1 + g₁ 0 1 * g₂.adjugate 1 1 = t := by
        simp [M, t, Matrix.mul_apply, Fin.sum_univ_two]
      dsimp [x, y]; linear_combination u * hm00 + v * hm01
    have hg1_1 : g₁ 1 0 * x + g₁ 1 1 * y = v := by
      have hm10 : g₁ 1 0 * g₂.adjugate 0 0 + g₁ 1 1 * g₂.adjugate 1 0 = 0 := by
        simpa [M, Matrix.mul_apply, Fin.sum_univ_two] using hM10
      have hm11 : g₁ 1 0 * g₂.adjugate 0 1 + g₁ 1 1 * g₂.adjugate 1 1 = 1 := by
        simpa [M, Matrix.mul_apply, Fin.sum_univ_two] using hM11
      dsimp [x, y]; linear_combination u * hm10 + v * hm11
    have hg2_0 : g₂ 0 0 * x + g₂ 0 1 * y = u := by
      dsimp [x, y]; linear_combination u * hg2_00 + v * hg2_01
    have hg2_1 : g₂ 1 0 * x + g₂ 1 1 * y = v := by
      dsimp [x, y]; linear_combination u * hg2_10 + v * hg2_11
    have hEqf : evalForm f₁ x y = evalForm f₂ x y := by rw [hf_eq]
    rw [hgeq₁ x y, hgeq₂ x y, hg1_0, hg1_1, hg2_0, hg2_1] at hEqf
    exact hEqf
  have h11 := h1_eval 1 1
  have hm11 := h1_eval (-1) 1
  have hB_eq : (B₂ : ℤ) = (B₁ : ℤ) + 2 * (q : ℤ) * t := by linarith
  have hB1Z : (B₁ : ℤ) < 2 * (q : ℤ) := by exact_mod_cast hB1_lt
  have hB2Z : (B₂ : ℤ) < 2 * (q : ℤ) := by exact_mod_cast hB2_lt
  have hqZ : (1 : ℤ) ≤ (q : ℤ) := Int.ofNat_le.mpr hq
  have ht0 : t = 0 := by nlinarith
  have hBZ : (B₁ : ℤ) = (B₂ : ℤ) := by rw [hB_eq, ht0]; ring
  exact_mod_cast hBZ

/-- Total representations of `k ≥ 1` by reduced forms of discriminant `-m` is at least
`∑_{d^2 ∣ k} sqRoots4 m (k / d^2)`. -/
lemma sum_formRepCount_ge {m k : ℕ} (hm : 0 < m) (hk : 1 ≤ k) :
    ∑ d ∈ k.divisors.filter (fun d => d ^ 2 ∣ k), sqRoots4 m (k / d ^ 2) ≤
      ∑ f ∈ reducedFormsFinset m, formRepCount f k := by
  classical
  -- Step 1: Primitive representations of any `q ≥ 1` inject from `sqRoots4 m q`.
  have hprim : ∀ q : ℕ, 1 ≤ q →
      sqRoots4 m q ≤
        ∑ f ∈ reducedFormsFinset m,
          ((Finset.Icc (-(2 * (q : ℤ))) (2 * (q : ℤ)) ×ˢ Finset.Icc (-(2 * (q : ℤ))) (2 * (q : ℤ))).filter
            fun p : ℤ × ℤ => evalForm f p.1 p.2 = (q : ℤ) ∧ Int.gcd p.1 p.2 = 1).card := by
    intro q hq
    let S := (Finset.range (2 * q)).filter fun B : ℕ => (4 * (q : ℤ)) ∣ (B : ℤ) ^ 2 + (m : ℤ)
    let T := (reducedFormsFinset m).sigma fun f =>
      (Finset.Icc (-(2 * (q : ℤ))) (2 * (q : ℤ)) ×ˢ Finset.Icc (-(2 * (q : ℤ))) (2 * (q : ℤ))).filter
        fun p : ℤ × ℤ => evalForm f p.1 p.2 = (q : ℤ) ∧ Int.gcd p.1 p.2 = 1
    have hcardT : T.card = ∑ f ∈ reducedFormsFinset m,
        ((Finset.Icc (-(2 * (q : ℤ))) (2 * (q : ℤ)) ×ˢ Finset.Icc (-(2 * (q : ℤ))) (2 * (q : ℤ))).filter
          fun p : ℤ × ℤ => evalForm f p.1 p.2 = (q : ℤ) ∧ Int.gcd p.1 p.2 = 1).card :=
      Finset.card_sigma _ _
    rw [← hcardT]
    have hchoice : ∀ B : ℕ, B ∈ S →
        ∃ f ∈ reducedFormsFinset m, ∃ g : Matrix (Fin 2) (Fin 2) ℤ, g.det = 1 ∧
          ∀ x y : ℤ,
            evalForm f x y =
              (q : ℤ) * (g 0 0 * x + g 0 1 * y) ^ 2 +
              (B : ℤ) * (g 0 0 * x + g 0 1 * y) * (g 1 0 * x + g 1 1 * y) +
              (((B ^ 2 + m) / (4 * q) : ℕ) : ℤ) * (g 1 0 * x + g 1 1 * y) ^ 2 := by
      intro B hB
      have hdvd : (4 * (q : ℤ)) ∣ (B : ℤ) ^ 2 + (m : ℤ) := (Finset.mem_filter.mp hB).2
      have hdvdN : 4 * q ∣ B ^ 2 + m := by exact_mod_cast hdvd
      have hdisc : 4 * (q : ℤ) * (((B ^ 2 + m) / (4 * q) : ℕ) : ℤ) - (B : ℤ) ^ 2 = (m : ℤ) := by
        have hmul : 4 * q * ((B ^ 2 + m) / (4 * q)) = B ^ 2 + m := Nat.mul_div_cancel' hdvdN
        have hZ : 4 * (q : ℤ) * (((B ^ 2 + m) / (4 * q) : ℕ) : ℤ) = (B : ℤ) ^ 2 + (m : ℤ) := by
          exact_mod_cast hmul
        linarith
      exact reduce_binary_form hm hq hdisc
    let φ : ℕ → (ℕ × ℤ × ℕ) × (ℤ × ℤ) := fun B =>
      if hB : B ∈ S then
        let f := (hchoice B hB).choose
        let g := (hchoice B hB).choose_spec.2.choose
        (f, (g.adjugate 0 0, g.adjugate 1 0))
      else ((0, 0, 0), (0, 0))
    refine Finset.card_le_card_of_injOn (fun B => Sigma.mk (φ B).1 (φ B).2) ?_ ?_
    · intro B hB
      have hB' : B ∈ S := hB
      simp only [Finset.mem_coe, T, Finset.mem_sigma, φ, dif_pos hB']
      exact ⟨(hchoice B hB').choose_spec.1,
        sqRoots4_prim_mem hq (hchoice B hB').choose_spec.1
          (hchoice B hB').choose_spec.2.choose_spec.1
          (hchoice B hB').choose_spec.2.choose_spec.2⟩
    · intro B₁ hB₁ B₂ hB₂ heq
      have hB₁' : B₁ ∈ S := hB₁
      have hB₂' : B₂ ∈ S := hB₂
      have hf_eq : (φ B₁).1 = (φ B₂).1 := congrArg Sigma.fst heq
      have hp_eq : (φ B₁).2 = (φ B₂).2 := congrArg (fun z : (f : ℕ × ℤ × ℕ) × (ℤ × ℤ) => z.2) heq
      simp only [φ, dif_pos hB₁', dif_pos hB₂'] at hf_eq hp_eq
      exact sqRoots4_prim_inj hq
        (Finset.mem_range.mp (Finset.mem_filter.mp hB₁').1)
        (Finset.mem_range.mp (Finset.mem_filter.mp hB₂').1)
        hf_eq
        (hchoice B₁ hB₁').choose_spec.2.choose_spec.1
        (hchoice B₂ hB₂').choose_spec.2.choose_spec.1
        (hchoice B₁ hB₁').choose_spec.2.choose_spec.2
        (hchoice B₂ hB₂').choose_spec.2.choose_spec.2
        (congrArg Prod.fst hp_eq) (congrArg Prod.snd hp_eq)
  -- Step 2: Sum over `d` with `d^2 ∣ k` using scaling `(x, y) ↦ (d*x, d*y)`.
  calc
    ∑ d ∈ k.divisors.filter (fun d => d ^ 2 ∣ k), sqRoots4 m (k / d ^ 2)
        ≤ ∑ d ∈ k.divisors.filter (fun d => d ^ 2 ∣ k),
            ∑ f ∈ reducedFormsFinset m,
              ((Finset.Icc (-(2 * ((k / d ^ 2 : ℕ) : ℤ))) (2 * ((k / d ^ 2 : ℕ) : ℤ)) ×ˢ
                Finset.Icc (-(2 * ((k / d ^ 2 : ℕ) : ℤ))) (2 * ((k / d ^ 2 : ℕ) : ℤ))).filter
                fun p : ℤ × ℤ => evalForm f p.1 p.2 = ((k / d ^ 2 : ℕ) : ℤ) ∧ Int.gcd p.1 p.2 = 1).card := by
          refine Finset.sum_le_sum fun d hd => ?_
          have hd_dvd : d ^ 2 ∣ k := (Finset.mem_filter.mp hd).2
          have hd_pos : 0 < d ^ 2 := by
            have hd0 : d ≠ 0 := by
              intro h0; rw [h0, zero_pow two_ne_zero, zero_dvd_iff] at hd_dvd; omega
            exact pow_pos (Nat.pos_of_ne_zero hd0) 2
          have hq_pos : 1 ≤ k / d ^ 2 := Nat.div_pos (Nat.le_of_dvd (by omega) hd_dvd) hd_pos
          exact hprim (k / d ^ 2) hq_pos
    _ = ∑ f ∈ reducedFormsFinset m,
          ∑ d ∈ k.divisors.filter (fun d => d ^ 2 ∣ k),
            ((Finset.Icc (-(2 * ((k / d ^ 2 : ℕ) : ℤ))) (2 * ((k / d ^ 2 : ℕ) : ℤ)) ×ˢ
              Finset.Icc (-(2 * ((k / d ^ 2 : ℕ) : ℤ))) (2 * ((k / d ^ 2 : ℕ) : ℤ))).filter
              fun p : ℤ × ℤ => evalForm f p.1 p.2 = ((k / d ^ 2 : ℕ) : ℤ) ∧ Int.gcd p.1 p.2 = 1).card :=
          Finset.sum_comm
    _ ≤ ∑ f ∈ reducedFormsFinset m, formRepCount f k := by
          refine Finset.sum_le_sum fun f _ => ?_
          let D := k.divisors.filter (fun d => d ^ 2 ∣ k)
          let U := D.sigma fun d =>
            (Finset.Icc (-(2 * ((k / d ^ 2 : ℕ) : ℤ))) (2 * ((k / d ^ 2 : ℕ) : ℤ)) ×ˢ
              Finset.Icc (-(2 * ((k / d ^ 2 : ℕ) : ℤ))) (2 * ((k / d ^ 2 : ℕ) : ℤ))).filter
              fun p : ℤ × ℤ => evalForm f p.1 p.2 = ((k / d ^ 2 : ℕ) : ℤ) ∧ Int.gcd p.1 p.2 = 1
          rw [← Finset.card_sigma]
          refine Finset.card_le_card_of_injOn (fun z => ((z.1 : ℤ) * z.2.1, (z.1 : ℤ) * z.2.2)) ?_ ?_
          · intro z hz
            rw [Finset.mem_coe, Finset.mem_sigma] at hz
            rcases hz with ⟨hd, hp⟩
            have hd_dvd : z.1 ^ 2 ∣ k := (Finset.mem_filter.mp hd).2
            have hd_pos : 1 ≤ z.1 := by
              by_contra h0; push Not at h0
              have : z.1 = 0 := by omega
              rw [this, zero_pow two_ne_zero, zero_dvd_iff] at hd_dvd; omega
            have hp_prop := (Finset.mem_filter.mp hp).2
            have hp_box := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
            have heval_scaled : evalForm f ((z.1 : ℤ) * z.2.1) ((z.1 : ℤ) * z.2.2) = (k : ℤ) := by
              have hsc : evalForm f ((z.1 : ℤ) * z.2.1) ((z.1 : ℤ) * z.2.2) =
                  (z.1 : ℤ) ^ 2 * evalForm f z.2.1 z.2.2 := by unfold evalForm; ring
              rw [hsc, hp_prop.1]
              exact_mod_cast Nat.mul_div_cancel' hd_dvd
            have hd_le_mul : (z.1 : ℤ) * ((k / z.1 ^ 2 : ℕ) : ℤ) ≤ (k : ℤ) := by
              have h1 : z.1 * (k / z.1 ^ 2) ≤ z.1 ^ 2 * (k / z.1 ^ 2) :=
                Nat.mul_le_mul_right _ (by nlinarith)
              rw [Nat.mul_div_cancel' hd_dvd] at h1
              exact_mod_cast h1
            have hx1 := (Finset.mem_Icc.mp hp_box.1).1
            have hx2 := (Finset.mem_Icc.mp hp_box.1).2
            have hy1 := (Finset.mem_Icc.mp hp_box.2).1
            have hy2 := (Finset.mem_Icc.mp hp_box.2).2
            rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
            exact ⟨⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩, heval_scaled⟩
          · intro z₁ hz₁ z₂ hz₂ heq
            rw [Finset.mem_coe, Finset.mem_sigma] at hz₁ hz₂
            have hg1 : Int.gcd z₁.2.1 z₁.2.2 = 1 := (Finset.mem_filter.mp hz₁.2).2.2
            have hg2 : Int.gcd z₂.2.1 z₂.2.2 = 1 := (Finset.mem_filter.mp hz₂.2).2.2
            have hfst : (z₁.1 : ℤ) * z₁.2.1 = (z₂.1 : ℤ) * z₂.2.1 := congrArg Prod.fst heq
            have hsnd : (z₁.1 : ℤ) * z₁.2.2 = (z₂.1 : ℤ) * z₂.2.2 := congrArg Prod.snd heq
            have hd_eq : z₁.1 = z₂.1 := by
              have h1 : Int.gcd ((z₁.1 : ℤ) * z₁.2.1) ((z₁.1 : ℤ) * z₁.2.2) = z₁.1 := by
                rw [Int.gcd_mul_left, Int.natAbs_natCast, hg1, mul_one]
              have h2 : Int.gcd ((z₂.1 : ℤ) * z₂.2.1) ((z₂.1 : ℤ) * z₂.2.2) = z₂.1 := by
                rw [Int.gcd_mul_left, Int.natAbs_natCast, hg2, mul_one]
              rw [← h1, hfst, hsnd, h2]
            have hz1_pos : (z₁.1 : ℤ) ≠ 0 := by
              have hd_dvd : z₁.1 ^ 2 ∣ k := (Finset.mem_filter.mp hz₁.1).2
              intro h0
              have : z₁.1 = 0 := Int.ofNat_eq_zero.mp h0
              rw [this, zero_pow two_ne_zero, zero_dvd_iff] at hd_dvd; omega
            rcases z₁ with ⟨d₁, x₁, y₁⟩; rcases z₂ with ⟨d₂, x₂, y₂⟩
            dsimp only at hd_eq hfst hsnd hz1_pos
            subst hd_eq
            have hx : x₁ = x₂ := mul_left_cancel₀ hz1_pos hfst
            have hy : y₁ = y₂ := mul_left_cancel₀ hz1_pos hsnd
            subst hx; subst hy; rfl

/-! ### Section 4: Evaluating `∑_{d^2 ∣ k} sqRoots4 m (k / d^2) = ∑_{e ∣ k} J(e | m)` -/

private lemma sqRoots4_even_eq_zero {m k : ℕ} (hm8 : m % 8 = 3) (hk2 : 2 ∣ k) :
    sqRoots4 m k = 0 := by
  unfold sqRoots4
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro B _ hdvd
  have h8 : (8 : ℤ) ∣ (B : ℤ) ^ 2 + (m : ℤ) :=
    (show (8 : ℤ) ∣ 4 * (k : ℤ) by obtain ⟨j, rfl⟩ := hk2; exact ⟨j, by push_cast; ring⟩).trans hdvd
  have hmod : ((B % 8) ^ 2 + 3) % 8 = 0 := by
    have h1 : ((B : ℤ) ^ 2 + (m : ℤ)) % 8 = 0 := Int.emod_eq_zero_of_dvd h8
    have h2 : (B ^ 2 + m) % 8 = 0 := by exact_mod_cast h1
    have h3 : (B ^ 2) % 8 = ((B % 8) ^ 2) % 8 := by rw [sq, sq, Nat.mul_mod]
    omega
  have hlt : B % 8 < 8 := Nat.mod_lt B (by decide)
  interval_cases (B % 8) <;> omega

private lemma sqRoots4_odd_eq_zmod {m k : ℕ} [NeZero k] (hm8 : m % 8 = 3) (hk : Odd k) :
    sqRoots4 m k = (Finset.univ.filter fun u : ZMod k => u ^ 2 = -(m : ZMod k)).card := by
  unfold sqRoots4
  refine Finset.card_bij (fun B _ => (B : ZMod k)) ?_ ?_ ?_
  · intro B hB
    rw [Finset.mem_filter] at hB ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have hk_dvd : (k : ℤ) ∣ (B : ℤ) ^ 2 + (m : ℤ) :=
      (show (k : ℤ) ∣ 4 * (k : ℤ) from dvd_mul_left _ _).trans hB.2
    have hz : (((B : ℤ) ^ 2 + (m : ℤ) : ℤ) : ZMod k) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hk_dvd
    push_cast at hz
    exact eq_neg_of_add_eq_zero_left hz
  · intro B₁ hB₁ B₂ hB₂ heq
    rw [Finset.mem_filter, Finset.mem_range] at hB₁ hB₂
    have h4_1 : (4 : ℤ) ∣ (B₁ : ℤ) ^ 2 + (m : ℤ) := (dvd_mul_right _ _).trans hB₁.2
    have h4_2 : (4 : ℤ) ∣ (B₂ : ℤ) ^ 2 + (m : ℤ) := (dvd_mul_right _ _).trans hB₂.2
    have hodd1 : B₁ % 2 = 1 := by
      have : (B₁ ^ 2 + m) % 4 = 0 := by exact_mod_cast Int.emod_eq_zero_of_dvd h4_1
      by_contra h; have h2 : B₁ = 2 * (B₁ / 2) := by omega
      have : B₁ ^ 2 = 4 * (B₁ / 2) ^ 2 := by
        calc B₁ ^ 2 = (2 * (B₁ / 2)) ^ 2 := by rw [← h2]
          _ = 4 * (B₁ / 2) ^ 2 := by ring
      omega
    have hodd2 : B₂ % 2 = 1 := by
      have : (B₂ ^ 2 + m) % 4 = 0 := by exact_mod_cast Int.emod_eq_zero_of_dvd h4_2
      by_contra h; have h2 : B₂ = 2 * (B₂ / 2) := by omega
      have : B₂ ^ 2 = 4 * (B₂ / 2) ^ 2 := by
        calc B₂ ^ 2 = (2 * (B₂ / 2)) ^ 2 := by rw [← h2]
          _ = 4 * (B₂ / 2) ^ 2 := by ring
      omega
    have hmodk : B₁ % k = B₂ % k := (ZMod.natCast_eq_natCast_iff' B₁ B₂ k).mp heq
    have hmod2k : B₁ ≡ B₂ [MOD 2 * k] := by
      have hcop : Nat.Coprime 2 k := Nat.coprime_two_left.mpr hk
      exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨by rw [Nat.ModEq, hodd1, hodd2], hmodk⟩
    rw [Nat.ModEq, Nat.mod_eq_of_lt hB₁.1, Nat.mod_eq_of_lt hB₂.1] at hmod2k
    exact hmod2k
  · intro u hu
    rw [Finset.mem_filter] at hu
    have hcop : Nat.Coprime 2 k := Nat.coprime_two_left.mpr hk
    let crt := Nat.chineseRemainder hcop 1 u.val
    let B := crt.val % (2 * k)
    have hB_lt : B < 2 * k := Nat.mod_lt _ (by have := NeZero.pos k; omega)
    have hB_mod2 : B % 2 = 1 := by
      have h1 : B ≡ crt.val [MOD 2] := (Nat.mod_modEq crt.val (2 * k)).of_dvd (dvd_mul_right 2 k)
      have h2 : crt.val ≡ 1 [MOD 2] := crt.property.1
      simpa [Nat.ModEq] using h1.trans h2
    have hB_modk : B ≡ u.val [MOD k] :=
      ((Nat.mod_modEq crt.val (2 * k)).of_dvd (dvd_mul_left k 2)).trans crt.property.2
    have hB_zmod : (B : ZMod k) = u := by
      rw [← ZMod.natCast_zmod_val u]
      exact (ZMod.natCast_eq_natCast_iff B u.val k).mpr hB_modk
    have h4dvd : (4 : ℤ) ∣ (B : ℤ) ^ 2 + (m : ℤ) := by
      have h2B : B = 2 * (B / 2) + 1 := by omega
      have hsq : B ^ 2 = 4 * ((B / 2) ^ 2 + B / 2) + 1 := by
        calc B ^ 2 = (2 * (B / 2) + 1) ^ 2 := by rw [← h2B]
          _ = 4 * ((B / 2) ^ 2 + B / 2) + 1 := by ring
      have : (B ^ 2 + m) % 4 = 0 := by omega
      exact_mod_cast Nat.dvd_of_mod_eq_zero this
    have hkdvd : (k : ℤ) ∣ (B : ℤ) ^ 2 + (m : ℤ) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [hB_zmod, hu.2, neg_add_cancel]
    have hcop4 : IsCoprime (4 : ℤ) (k : ℤ) := by
      have h1 : Nat.Coprime 4 k := by
        have : (4 : ℕ) = 2 ^ 2 := by norm_num
        rw [this]; exact (Nat.coprime_two_left.mpr hk).pow_left 2
      exact Nat.isCoprime_iff_coprime.mpr h1
    refine ⟨B, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hB_lt, hcop4.mul_dvd h4dvd hkdvd⟩, hB_zmod⟩

private lemma card_zmod_sq_eq_neg_mul {m a b : ℕ} [NeZero a] [NeZero b] (hcop : Nat.Coprime a b) :
    (Finset.univ.filter fun u : ZMod (a * b) => u ^ 2 = -(m : ZMod (a * b))).card =
      (Finset.univ.filter fun u : ZMod a => u ^ 2 = -(m : ZMod a)).card *
      (Finset.univ.filter fun v : ZMod b => v ^ 2 = -(m : ZMod b)).card := by
  let e := ZMod.chineseRemainder hcop
  rw [← Finset.card_product]
  refine Finset.card_bij (fun u _ => e u) ?_ ?_ ?_
  · intro u hu
    rw [Finset.mem_filter] at hu
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
    have hmap : e u ^ 2 = (-(m : ZMod a), -(m : ZMod b)) := by
      rw [← map_pow, hu.2, map_neg, map_natCast]; rfl
    exact ⟨⟨Finset.mem_univ _, congrArg Prod.fst hmap⟩,
           ⟨Finset.mem_univ _, congrArg Prod.snd hmap⟩⟩
  · intro u₁ _ u₂ _ h; exact e.injective h
  · intro uv huv
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at huv
    refine ⟨e.symm uv, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply uv⟩
    apply e.injective
    rw [map_pow, e.apply_symm_apply, map_neg, map_natCast]
    exact Prod.ext huv.1.2 huv.2.2

/-- Hensel's lemma for `u² ≡ -m (mod p^e)` (`p` odd prime, `p ∤ m`, `e ≥ 1`):
the number of solutions is `1 + J(p | m)` when `m % 8 = 3`. -/
private lemma card_zmod_sq_eq_neg_prime_pow {m p e : ℕ} [NeZero (p ^ e)] (hm8 : m % 8 = 3)
    (hp : p.Prime) (hp2 : p ≠ 2) (hpm : ¬ p ∣ m) (he : 1 ≤ e) :
    ((Finset.univ.filter fun u : ZMod (p ^ e) => u ^ 2 = -(m : ZMod (p ^ e))).card : ℤ) =
      1 + jacobiSym (p : ℤ) m := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  -- First prove invariance under `e → e + 1` (Hensel lifting)
  have hlift : ∀ k : ℕ, 1 ≤ k → [NeZero (p ^ k)] → [NeZero (p ^ (k + 1))] →
      (Finset.univ.filter fun u : ZMod (p ^ (k + 1)) => u ^ 2 = -(m : ZMod (p ^ (k + 1)))).card =
      (Finset.univ.filter fun u : ZMod (p ^ k) => u ^ 2 = -(m : ZMod (p ^ k))).card := by
    intro k hk _ _
    let proj : ZMod (p ^ (k + 1)) →+* ZMod (p ^ k) := ZMod.castHom (pow_dvd_pow p (Nat.le_succ k)) (ZMod (p ^ k))
    -- Show each solution mod `p^k` has a UNIQUE lift to a solution mod `p^(k+1)`.
    refine Finset.card_bij (fun u _ => proj u) ?_ ?_ ?_
    · intro u hu
      rw [Finset.mem_filter] at hu ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have := congrArg proj hu.2
      simpa [map_pow, map_neg, map_natCast] using this
    · intro u₁ hu₁ u₂ hu₂ hproj
      rw [Finset.mem_filter] at hu₁ hu₂
      -- Write `u₂.val - u₁.val = t * p^k`
      have hdvd_pk : (p ^ k : ℤ) ∣ ((u₂.val : ℤ) - (u₁.val : ℤ)) := by
        rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
        have h1 : ((u₁.val : ZMod (p ^ k))) = proj u₁ := by
          rw [← map_natCast proj u₁.val, ZMod.natCast_zmod_val]
        have h2 : ((u₂.val : ZMod (p ^ k))) = proj u₂ := by
          rw [← map_natCast proj u₂.val, ZMod.natCast_zmod_val]
        push_cast; rw [h1, h2, hproj, sub_self]
      have hdvd_diff : (p ^ (k + 1) : ℤ) ∣ ((u₂.val : ℤ) - (u₁.val : ℤ)) * ((u₂.val : ℤ) + (u₁.val : ℤ)) := by
        have hsq1 : (p ^ (k + 1) : ℤ) ∣ (u₁.val : ℤ) ^ 2 + (m : ℤ) := by
          rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
          rw [ZMod.natCast_zmod_val, hu₁.2, neg_add_cancel]
        have hsq2 : (p ^ (k + 1) : ℤ) ∣ (u₂.val : ℤ) ^ 2 + (m : ℤ) := by
          rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
          rw [ZMod.natCast_zmod_val, hu₂.2, neg_add_cancel]
        have : ((u₂.val : ℤ) - (u₁.val : ℤ)) * ((u₂.val : ℤ) + (u₁.val : ℤ)) =
            ((u₂.val : ℤ) ^ 2 + (m : ℤ)) - ((u₁.val : ℤ) ^ 2 + (m : ℤ)) := by ring
        rw [this]; exact dvd_sub hsq2 hsq1
      -- Show `p ∤ (u₂.val + u₁.val)` since `u₂.val + u₁.val ≡ 2 u₁.val (mod p)` and `p ∤ 2 u₁.val`.
      have hp_ndvd_sum : ¬ ((p : ℤ) ∣ (u₂.val : ℤ) + (u₁.val : ℤ)) := by
        intro hp_sum
        have hp_pk : (p : ℤ) ∣ (p ^ k : ℤ) := by exact_mod_cast dvd_pow_self p (by omega : k ≠ 0)
        have hp_diff : (p : ℤ) ∣ (u₂.val : ℤ) - (u₁.val : ℤ) := hp_pk.trans hdvd_pk
        have hp_2u1 : (p : ℤ) ∣ 2 * (u₁.val : ℤ) := by
          have : 2 * (u₁.val : ℤ) = ((u₂.val : ℤ) + (u₁.val : ℤ)) - ((u₂.val : ℤ) - (u₁.val : ℤ)) := by ring
          rw [this]; exact dvd_sub hp_sum hp_diff
        have hp_u1 : (p : ℤ) ∣ (u₁.val : ℤ) := by
          have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
          rcases hpZ.dvd_or_dvd hp_2u1 with h2 | hu
          · have : p ∣ 2 := Int.ofNat_dvd.mp h2
            have : p ≤ 2 := Nat.le_of_dvd (by decide) this
            have := hp.two_le; omega
          · exact hu
        have hp_u1_m : (p : ℤ) ∣ (u₁.val : ℤ) ^ 2 + (m : ℤ) := by
          have hp_pk1 : (p : ℤ) ∣ (p ^ (k + 1) : ℤ) := by exact_mod_cast dvd_pow_self p (Nat.succ_ne_zero k)
          have hsq1 : (p ^ (k + 1) : ℤ) ∣ (u₁.val : ℤ) ^ 2 + (m : ℤ) := by
            rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
            rw [ZMod.natCast_zmod_val, hu₁.2, neg_add_cancel]
          exact hp_pk1.trans hsq1
        have hp_m : (p : ℤ) ∣ (m : ℤ) := by
          have h1 : (p : ℤ) ∣ (u₁.val : ℤ) ^ 2 := dvd_pow hp_u1 two_ne_zero
          have : (m : ℤ) = ((u₁.val : ℤ) ^ 2 + (m : ℤ)) - (u₁.val : ℤ) ^ 2 := by ring
          rw [this]; exact dvd_sub hp_u1_m h1
        exact hpm (Int.ofNat_dvd.mp hp_m)
      obtain ⟨t, ht⟩ := hdvd_pk
      have hp_t : (p : ℤ) ∣ t := by
        rw [ht] at hdvd_diff
        have h1 : (p ^ k : ℤ) * (p : ℤ) ∣ (p ^ k : ℤ) * (t * ((u₂.val : ℤ) + (u₁.val : ℤ))) := by
          simpa [pow_succ, mul_assoc] using hdvd_diff
        have hpk0 : (p ^ k : ℤ) ≠ 0 := pow_ne_zero k (Int.natCast_ne_zero.mpr hp.ne_zero)
        have h2 : (p : ℤ) ∣ t * ((u₂.val : ℤ) + (u₁.val : ℤ)) := (mul_dvd_mul_iff_left hpk0).mp h1
        exact (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd h2 |>.resolve_right hp_ndvd_sum
      have hdvd_pk1 : (p ^ (k + 1) : ℤ) ∣ ((u₂.val : ℤ) - (u₁.val : ℤ)) := by
        obtain ⟨s, rfl⟩ := hp_t
        rw [ht]; refine ⟨s, ?_⟩; rw [pow_succ]; ring
      have h0 : (((u₂.val : ℤ) - (u₁.val : ℤ) : ℤ) : ZMod (p ^ (k + 1))) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by simpa using hdvd_pk1)
      push_cast at h0
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at h0
      exact (sub_eq_zero.mp h0).symm
    · intro u hu
      rw [Finset.mem_filter] at hu
      have hsq : (p ^ k : ℤ) ∣ (u.val : ℤ) ^ 2 + (m : ℤ) := by
        rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
        rw [ZMod.natCast_zmod_val, hu.2, neg_add_cancel]
      obtain ⟨q, hq⟩ := hsq
      have h2u_ne : ((2 * u.val : ℤ) : ZMod p) ≠ 0 := by
        intro h0
        have hp_2u : (p : ℤ) ∣ 2 * (u.val : ℤ) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0
        have hp_u : (p : ℤ) ∣ (u.val : ℤ) := by
          rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hp_2u with h2 | hu'
          · have : p ≤ 2 := Nat.le_of_dvd (by decide) (Int.ofNat_dvd.mp h2)
            have := hp.two_le; omega
          · exact hu'
        have hp_m : (p : ℤ) ∣ (m : ℤ) := by
          have hp_pk : (p : ℤ) ∣ (p ^ k : ℤ) := by exact_mod_cast dvd_pow_self p (by omega : k ≠ 0)
          have hp_um : (p : ℤ) ∣ (u.val : ℤ) ^ 2 + (m : ℤ) := hp_pk.trans ⟨q, hq⟩
          have : (m : ℤ) = ((u.val : ℤ) ^ 2 + (m : ℤ)) - (u.val : ℤ) ^ 2 := by ring
          rw [this]; exact dvd_sub hp_um (dvd_pow hp_u two_ne_zero)
        exact hpm (Int.ofNat_dvd.mp hp_m)
      let tZ : ZMod p := -(q : ZMod p) * ((2 * u.val : ℤ) : ZMod p)⁻¹
      let t : ℤ := (tZ.val : ℤ)
      let v : ZMod (p ^ (k + 1)) := ((u.val : ℤ) + t * (p ^ k : ℤ) : ℤ)
      have hlin : (p : ℤ) ∣ q + 2 * (u.val : ℤ) * t := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        have ht_cast : (t : ZMod p) = tZ := by simp [t]
        push_cast
        rw [ht_cast]
        dsimp [tZ]
        have h2u_ne' : (2 : ZMod p) * (u.val : ZMod p) ≠ 0 := by simpa using h2u_ne
        have hmul : ((2 : ZMod p) * (u.val : ZMod p)) *
            (-(q : ZMod p) * ((2 : ZMod p) * (u.val : ZMod p))⁻¹) = -(q : ZMod p) := by
          rw [mul_comm (-(q : ZMod p)), ← mul_assoc, mul_inv_cancel₀ h2u_ne', one_mul]
        have hcast2 : ((2 * (u.val : ℤ) : ℤ) : ZMod p) = (2 : ZMod p) * (u.val : ZMod p) := by push_cast; rfl
        rw [hcast2]
        linear_combination hmul
      have hv_sq : v ^ 2 = -(m : ZMod (p ^ (k + 1))) := by
        rw [← add_eq_zero_iff_eq_neg]
        have hcast : v ^ 2 + (m : ZMod (p ^ (k + 1))) =
            ((((u.val : ℤ) + t * (p ^ k : ℤ)) ^ 2 + (m : ℤ) : ℤ) : ZMod (p ^ (k + 1))) := by
          simp [v]
        rw [hcast, ZMod.intCast_zmod_eq_zero_iff_dvd]
        have hexp : ((u.val : ℤ) + t * (p ^ k : ℤ)) ^ 2 + (m : ℤ) =
            (p ^ k : ℤ) * (q + 2 * (u.val : ℤ) * t) + (p ^ k : ℤ) ^ 2 * t ^ 2 := by
          linear_combination hq
        rw [hexp, Nat.cast_pow]
        have hd1 : (p ^ (k + 1) : ℤ) ∣ (p ^ k : ℤ) * (q + 2 * (u.val : ℤ) * t) := by
          rw [pow_succ]; exact mul_dvd_mul_left _ hlin
        have hd2 : (p ^ (k + 1) : ℤ) ∣ (p ^ k : ℤ) ^ 2 * t ^ 2 := by
          have h1 : (p ^ (k + 1) : ℤ) ∣ (p ^ k : ℤ) ^ 2 := by
            rw [← pow_mul]; exact pow_dvd_pow (p : ℤ) (by omega)
          exact dvd_mul_of_dvd_left h1 _
        exact dvd_add hd1 hd2
      have hv_proj : proj v = u := by
        have h1 : proj v = ((u.val : ℤ) : ZMod (p ^ k)) + (t : ZMod (p ^ k)) * (((p ^ k : ℕ) : ℤ) : ZMod (p ^ k)) := by
          simp [v]
        rw [h1]
        have h0 : (((p ^ k : ℕ) : ℤ) : ZMod (p ^ k)) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr dvd_rfl
        rw [h0, mul_zero, add_zero, Int.cast_natCast, ZMod.natCast_zmod_val]
      exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_sq⟩, hv_proj⟩
  -- Reduce `e` to `1` by induction using `hlift`
  have hred : ∀ n : ℕ, 1 ≤ n → [NeZero (p ^ n)] →
      (Finset.univ.filter fun u : ZMod (p ^ n) => u ^ 2 = -(m : ZMod (p ^ n))).card =
      (Finset.univ.filter fun u : ZMod p => u ^ 2 = -(m : ZMod p)).card := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      intro _
      let e1 := ZMod.ringEquivCongr (pow_one p)
      refine Finset.card_bij (fun u _ => e1 u) ?_ (fun _ _ _ _ h => e1.injective h) ?_
      · intro u hu
        rw [Finset.mem_filter] at hu ⊢
        exact ⟨Finset.mem_univ _, by rw [← map_pow, hu.2, map_neg, map_natCast]⟩
      · intro v hv
        rw [Finset.mem_filter] at hv
        refine ⟨e1.symm v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e1.apply_symm_apply v⟩
        apply e1.injective
        rw [map_pow, e1.apply_symm_apply, map_neg, map_natCast, hv.2]
    | succ k hk ih =>
      intro _
      have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
      rw [hlift k hk, ih]
  rw [hred e he]
  -- Base case `e = 1`: count roots in the field `ZMod p` and apply quadratic reciprocity!
  have hrec : legendreSym p (-(m : ℤ)) = jacobiSym (p : ℤ) m := by
    have hm_odd : Odd m := Nat.odd_iff.mpr (by omega)
    have hp_odd : Odd p := hp.odd_of_ne_two hp2
    have h1 : legendreSym p (-(m : ℤ)) = jacobiSym (-(m : ℤ)) p := by
      simp [jacobiSym, Nat.primeFactorsList_prime hp]
    rw [h1, jacobiSym.neg _ hp_odd]
    have hqr := jacobiSym.quadratic_reciprocity_if (a := m) (b := p)
      (by omega) (Nat.odd_iff.mp hp_odd)
    rw [← hqr]
    have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by have := Nat.odd_iff.mp hp_odd; omega
    have hm4 : m % 4 = 3 := by omega
    have hp2' : p % 2 = 1 := Nat.odd_iff.mp hp_odd
    rw [ZMod.χ₄_nat_eq_if_mod_four]
    rcases hp4 with hp4 | hp4 <;> simp [hp2', hp4, hm4]
  rw [← hrec]
  have hne0 : ((-(m : ℤ) : ℤ) : ZMod p) ≠ 0 := by
    intro h0
    have : (p : ℤ) ∣ -(m : ℤ) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0
    exact hpm (Int.ofNat_dvd.mp (dvd_neg.mp this))
  rcases legendreSym.eq_one_or_neg_one p hne0 with h1 | hm1
  · rw [h1]
    have hsq : IsSquare ((-(m : ℤ) : ℤ) : ZMod p) := (legendreSym.eq_one_iff p hne0).mp h1
    rcases hsq with ⟨u₀, hu₀⟩
    have hu₀_sq : u₀ ^ 2 = -(m : ZMod p) := by
      simpa [sq] using hu₀.symm
    have hu₀_ne : u₀ ≠ 0 := by
      intro h0; rw [h0, zero_pow two_ne_zero] at hu₀_sq
      apply hne0; push_cast; exact hu₀_sq.symm
    have hne_neg : u₀ ≠ -u₀ := by
      intro h
      have h2u : (2 : ZMod p) * u₀ = 0 := by linear_combination h
      have h2ne : (2 : ZMod p) ≠ 0 := by
        intro h2
        have : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
        have : p ≤ 2 := Nat.le_of_dvd (by decide) this
        have := hp.two_le; omega
      exact hu₀_ne ((mul_eq_zero.mp h2u).resolve_left h2ne)
    have hset : (Finset.univ.filter fun u : ZMod p => u ^ 2 = -(m : ZMod p)) = {u₀, -u₀} := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      rw [← hu₀_sq, sq_eq_sq_iff_eq_or_eq_neg]
    rw [hset, Finset.card_pair hne_neg]; norm_num
  · rw [hm1]
    have hnsq : ¬ IsSquare ((-(m : ℤ) : ℤ) : ZMod p) :=
      (legendreSym.eq_neg_one_iff p).mp hm1
    have hempty : (Finset.univ.filter fun u : ZMod p => u ^ 2 = -(m : ZMod p)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro u _ hu
      apply hnsq
      exact ⟨u, by simpa [sq] using hu.symm⟩
    rw [hempty]; simp

/-- Key divisor-sum identity: for `m % 8 = 3` and `Nat.Coprime k m`,
`∑_{d^2 ∣ k} sqRoots4 m (k / d^2) = ∑_{e ∣ k} J(e | m)`. -/
lemma sum_sqRoots4_eq_divisor_sum {m k : ℕ} (hm8 : m % 8 = 3) (hk : 1 ≤ k)
    (hcop : Nat.Coprime k m) :
    ((∑ d ∈ k.divisors.filter (fun d => d ^ 2 ∣ k), sqRoots4 m (k / d ^ 2) : ℕ) : ℤ) =
      ∑ e ∈ k.divisors, jacobiSym (e : ℤ) m := by
  -- Define both sides as arithmetic functions and verify multiplicativity + prime powers!
  let F : ℕ → ℕ := fun n => ∑ d ∈ n.divisors.filter (fun d => d ^ 2 ∣ n), sqRoots4 m (n / d ^ 2)
  let G : ℕ → ℤ := fun n => ∑ e ∈ n.divisors, jacobiSym (e : ℤ) m
  change (F k : ℤ) = G k
  -- First prove `sqRoots4 m` is multiplicative on coprime numbers.
  have hsq_mul : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → Nat.Coprime a b →
      sqRoots4 m (a * b) = sqRoots4 m a * sqRoots4 m b := by
    intro a b ha hb hab
    by_cases ha2 : 2 ∣ a
    · rw [sqRoots4_even_eq_zero hm8 (ha2.trans (dvd_mul_right a b)),
        sqRoots4_even_eq_zero hm8 ha2, zero_mul]
    · by_cases hb2 : 2 ∣ b
      · rw [sqRoots4_even_eq_zero hm8 (hb2.trans (dvd_mul_left b a)),
          sqRoots4_even_eq_zero hm8 hb2, mul_zero]
      · have ha_odd : Odd a := Nat.odd_iff.mpr (by omega)
        have hb_odd : Odd b := Nat.odd_iff.mpr (by omega)
        have : NeZero a := ⟨by omega⟩
        have : NeZero b := ⟨by omega⟩
        rw [sqRoots4_odd_eq_zmod hm8 (ha_odd.mul hb_odd), sqRoots4_odd_eq_zmod hm8 ha_odd,
          sqRoots4_odd_eq_zmod hm8 hb_odd, card_zmod_sq_eq_neg_mul hab]
  -- Hence `F` is multiplicative on coprime positive integers.
  have hF_mul : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → Nat.Coprime a b → F (a * b) = F a * F b := by
    intro a b ha hb hab
    dsimp only [F]
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    refine (Finset.sum_bij (fun p _ => p.1 * p.2) ?_ ?_ ?_ ?_).symm
    · intro p hp
      rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hp
      rw [Finset.mem_filter, Nat.mem_divisors]
      refine ⟨⟨mul_dvd_mul (Nat.dvd_of_mem_divisors hp.1.1) (Nat.dvd_of_mem_divisors hp.2.1),
        by positivity⟩, ?_⟩
      rw [mul_pow]; exact mul_dvd_mul hp.1.2 hp.2.2
    · intro p₁ hp₁ p₂ hp₂ heq
      rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hp₁ hp₂
      have h1a : p₁.1 ∣ a := Nat.dvd_of_mem_divisors hp₁.1.1
      have h1b : p₁.2 ∣ b := Nat.dvd_of_mem_divisors hp₁.2.1
      have h2a : p₂.1 ∣ a := Nat.dvd_of_mem_divisors hp₂.1.1
      have h2b : p₂.2 ∣ b := Nat.dvd_of_mem_divisors hp₂.2.1
      have hcop1 : Nat.Coprime p₁.1 p₂.2 := hab.coprime_dvd_left h1a |>.coprime_dvd_right h2b
      have hcop2 : Nat.Coprime p₂.1 p₁.2 := hab.coprime_dvd_left h2a |>.coprime_dvd_right h1b
      have hd1 : p₁.1 ∣ p₂.1 := hcop1.dvd_of_dvd_mul_right ⟨p₁.2, heq.symm⟩
      have hd2 : p₂.1 ∣ p₁.1 := hcop2.dvd_of_dvd_mul_right ⟨p₂.2, heq⟩
      have hfst : p₁.1 = p₂.1 := Nat.dvd_antisymm hd1 hd2
      have hp1_pos : 0 < p₁.1 := Nat.pos_of_mem_divisors hp₁.1.1
      have hsnd : p₁.2 = p₂.2 := Nat.eq_of_mul_eq_mul_left hp1_pos (by rw [heq, ← hfst])
      exact Prod.ext hfst hsnd
    · intro d hd
      rw [Finset.mem_filter, Nat.mem_divisors] at hd
      let d₁ := Nat.gcd d a
      let d₂ := Nat.gcd d b
      have hd_eq : d = d₁ * d₂ := by
        have h1 : d₁ * d₂ = Nat.gcd d (a * b) := (hab.gcd_mul d).symm
        rw [h1, Nat.gcd_eq_left hd.1.1]
      have hd1_sq : d₁ ^ 2 ∣ a := by
        have h1 : d₁ ^ 2 ∣ d ^ 2 := pow_dvd_pow_of_dvd (Nat.gcd_dvd_left d a) 2
        have h2 : d₁ ^ 2 ∣ a * b := h1.trans hd.2
        exact ((hab.coprime_dvd_left (Nat.gcd_dvd_right d a)).pow_left 2).dvd_of_dvd_mul_right h2
      have hd2_sq : d₂ ^ 2 ∣ b := by
        have h1 : d₂ ^ 2 ∣ d ^ 2 := pow_dvd_pow_of_dvd (Nat.gcd_dvd_left d b) 2
        have h2 : d₂ ^ 2 ∣ a * b := h1.trans hd.2
        exact ((hab.symm.coprime_dvd_left (Nat.gcd_dvd_right d b)).pow_left 2).dvd_of_dvd_mul_left h2
      refine ⟨(d₁, d₂), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
        ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d a, Nat.ne_of_gt ha⟩, hd1_sq⟩,
        Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d b, Nat.ne_of_gt hb⟩, hd2_sq⟩⟩,
        hd_eq.symm⟩
    · intro p hp
      rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hp
      have ha_dvd := hp.1.2
      have hb_dvd := hp.2.2
      have hdiv_eq : (a * b) / ((p.1 * p.2) ^ 2) = (a / p.1 ^ 2) * (b / p.2 ^ 2) := by
        have hp10 : 0 < p.1 ^ 2 := pow_pos (Nat.pos_of_mem_divisors hp.1.1) 2
        have hp20 : 0 < p.2 ^ 2 := pow_pos (Nat.pos_of_mem_divisors hp.2.1) 2
        rw [mul_pow]
        apply Nat.eq_of_mul_eq_mul_left (mul_pos hp10 hp20)
        rw [Nat.mul_div_cancel' (mul_dvd_mul ha_dvd hb_dvd)]
        calc
          a * b = (p.1 ^ 2 * (a / p.1 ^ 2)) * (p.2 ^ 2 * (b / p.2 ^ 2)) := by
            rw [Nat.mul_div_cancel' ha_dvd, Nat.mul_div_cancel' hb_dvd]
          _ = p.1 ^ 2 * p.2 ^ 2 * (a / p.1 ^ 2 * (b / p.2 ^ 2)) := by ring
      rw [hdiv_eq]
      have ha' : 1 ≤ a / p.1 ^ 2 := Nat.div_pos (Nat.le_of_dvd (by omega) ha_dvd)
        (pow_pos (Nat.pos_of_mem_divisors hp.1.1) 2)
      have hb' : 1 ≤ b / p.2 ^ 2 := Nat.div_pos (Nat.le_of_dvd (by omega) hb_dvd)
        (pow_pos (Nat.pos_of_mem_divisors hp.2.1) 2)
      have hcop' : Nat.Coprime (a / p.1 ^ 2) (b / p.2 ^ 2) :=
        hab.coprime_dvd_left (Nat.div_dvd_of_dvd ha_dvd) |>.coprime_dvd_right (Nat.div_dvd_of_dvd hb_dvd)
      exact (hsq_mul _ _ ha' hb' hcop').symm
  -- `G` is multiplicative on coprime positive integers.
  have hG_mul : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → Nat.Coprime a b → G (a * b) = G a * G b := by
    intro a b ha hb hab
    dsimp only [G]
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    refine (Finset.sum_bij (fun p _ => p.1 * p.2) ?_ ?_ ?_ ?_).symm
    · intro p hp
      rw [Finset.mem_product] at hp
      exact Nat.mem_divisors.mpr ⟨mul_dvd_mul (Nat.dvd_of_mem_divisors hp.1)
        (Nat.dvd_of_mem_divisors hp.2), by positivity⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      rw [Finset.mem_product] at hp₁ hp₂
      have h1a := Nat.dvd_of_mem_divisors hp₁.1; have h1b := Nat.dvd_of_mem_divisors hp₁.2
      have h2a := Nat.dvd_of_mem_divisors hp₂.1; have h2b := Nat.dvd_of_mem_divisors hp₂.2
      have hfst : p₁.1 = p₂.1 := Nat.dvd_antisymm
        ((hab.coprime_dvd_left h1a |>.coprime_dvd_right h2b).dvd_of_dvd_mul_right ⟨p₁.2, heq.symm⟩)
        ((hab.coprime_dvd_left h2a |>.coprime_dvd_right h1b).dvd_of_dvd_mul_right ⟨p₂.2, heq⟩)
      have hsnd : p₁.2 = p₂.2 := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_mem_divisors hp₁.1)
        (by rw [heq, ← hfst])
      exact Prod.ext hfst hsnd
    · intro d hd
      rw [Nat.mem_divisors] at hd
      refine ⟨(Nat.gcd d a, Nat.gcd d b), Finset.mem_product.mpr
        ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d a, Nat.ne_of_gt ha⟩,
         Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d b, Nat.ne_of_gt hb⟩⟩, ?_⟩
      rw [(hab.gcd_mul d).symm, Nat.gcd_eq_left hd.1]
    · intro p _; push_cast; rw [jacobiSym.mul_left]
  -- Check equality on prime powers `p ^ e` (`p ∤ m`)!
  have hpp : ∀ p e : ℕ, p.Prime → ¬ p ∣ m → (F (p ^ e) : ℤ) = G (p ^ e) := by
    intro p e hp hpm
    have hF_pe : F (p ^ e) = ∑ j ∈ range (e / 2 + 1), sqRoots4 m (p ^ (e - 2 * j)) := by
      dsimp only [F]
      refine (Finset.sum_bij (fun j _ => p ^ j) ?_ ?_ ?_ ?_).symm
      · intro j hj
        have hj' : j ≤ e / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [Finset.mem_filter, Nat.mem_divisors]
        exact ⟨⟨pow_dvd_pow p (by omega), pow_ne_zero e hp.ne_zero⟩,
          by rw [← pow_mul, mul_comm]; exact pow_dvd_pow p (by omega)⟩
      · intro j₁ _ j₂ _ h; exact Nat.pow_right_injective hp.two_le h
      · intro d hd
        rw [Finset.mem_filter, Nat.mem_divisors] at hd
        obtain ⟨j, hje, rfl⟩ := (Nat.dvd_prime_pow hp).mp hd.1.1
        have h2j : 2 * j ≤ e := by
          have : p ^ (2 * j) ∣ p ^ e := by rw [mul_comm, pow_mul]; exact hd.2
          exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp this
        exact ⟨j, Finset.mem_range.mpr (by omega), rfl⟩
      · intro j hj
        have hj' : j ≤ e / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have : (p ^ j) ^ 2 = p ^ (2 * j) := by rw [← pow_mul, mul_comm]
        rw [this, Nat.pow_div (by omega) hp.pos]
    have hG_pe : G (p ^ e) = ∑ i ∈ range (e + 1), (jacobiSym (p : ℤ) m) ^ i := by
      dsimp only [G]
      rw [Nat.sum_divisors_prime_pow hp]
      refine Finset.sum_congr rfl fun i _ => by push_cast; rw [jacobiSym.pow_left]
    rw [hF_pe, hG_pe, Nat.cast_sum]
    have hsq1 : sqRoots4 m 1 = 1 := by
      have : NeZero (1 : ℕ) := ⟨one_ne_zero⟩
      rw [sqRoots4_odd_eq_zmod hm8 odd_one]
      have : (Finset.univ.filter fun u : ZMod 1 => u ^ 2 = -(m : ZMod 1)) = Finset.univ := by
        ext u; simp [Subsingleton.elim (u ^ 2) (-(m : ZMod 1))]
      rw [this]; simp
    by_cases hp2 : p = 2
    · subst hp2
      have hJ2 : jacobiSym ((2 : ℕ) : ℤ) m = -1 := by
        have hm2 : m % 2 = 1 := by omega
        rw [Nat.cast_ofNat, jacobiSym.at_two (Nat.odd_iff.mpr hm2), ZMod.χ₈_nat_eq_if_mod_eight]
        simp [hm8, hm2]
      rw [hJ2]
      have hG_val : ∑ i ∈ range (e + 1), (-1 : ℤ) ^ i = if Even e then 1 else 0 := by
        rw [neg_one_geom_sum]
        simp only [Nat.even_add_one]
        by_cases hev : Even e <;> simp [hev]
      rw [hG_val]
      by_cases hev : Even e
      · rw [if_pos hev]
        obtain ⟨r, rfl⟩ := hev
        have hdiv2 : (r + r) / 2 = r := by omega
        rw [hdiv2, Finset.sum_eq_single r]
        · have : r + r - 2 * r = 0 := by omega
          rw [this, pow_zero, hsq1]; norm_num
        · intro j hj hne
          have hjr : j < r := by have := Finset.mem_range.mp hj; omega
          have h2dvd : 2 ∣ 2 ^ (r + r - 2 * j) := dvd_pow_self 2 (by omega)
          rw [sqRoots4_even_eq_zero hm8 h2dvd]; norm_num
        · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self r)) h
      · rw [if_neg hev]
        refine Finset.sum_eq_zero fun j hj => ?_
        have hj' : j ≤ e / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hne0 : e - 2 * j ≠ 0 := by
          intro h0; apply hev; exact ⟨j, by omega⟩
        rw [sqRoots4_even_eq_zero hm8 (dvd_pow_self 2 hne0)]; norm_num
    · have hp_odd : Odd p := hp.odd_of_ne_two hp2
      have hterm : ∀ j ∈ range (e / 2 + 1),
          (sqRoots4 m (p ^ (e - 2 * j)) : ℤ) =
            if e - 2 * j = 0 then 1 else 1 + jacobiSym (p : ℤ) m := by
        intro j _
        split_ifs with h0
        · rw [h0, pow_zero, hsq1]; norm_num
        · have : NeZero (p ^ (e - 2 * j)) := ⟨pow_ne_zero _ hp.ne_zero⟩
          rw [sqRoots4_odd_eq_zmod hm8 (hp_odd.pow),
            card_zmod_sq_eq_neg_prime_pow hm8 hp hp2 hpm (by omega)]
      rw [Finset.sum_congr rfl hterm]
      have hJ_sq : jacobiSym (p : ℤ) m = 1 ∨ jacobiSym (p : ℤ) m = -1 := by
        have hcop_pm : Int.gcd (p : ℤ) m = 1 := by
          simpa [Int.gcd_natCast_natCast] using (hp.coprime_iff_not_dvd.mpr hpm)
        exact jacobiSym.eq_one_or_neg_one hcop_pm
      rcases hJ_sq with hJ | hJ
      · rw [hJ]
        simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
        by_cases hev : Even e
        · obtain ⟨r, rfl⟩ := hev
          have hdiv2 : (r + r) / 2 = r := by omega
          rw [hdiv2, Finset.sum_range_succ]
          have hsub0 : r + r - 2 * r = 0 := by omega
          rw [if_pos hsub0]
          have hsum_r : ∑ j ∈ range r, (if r + r - 2 * j = 0 then (1 : ℤ) else 1 + 1) =
              ∑ _j ∈ range r, (2 : ℤ) := by
            refine Finset.sum_congr rfl fun j hj => ?_
            have : j < r := Finset.mem_range.mp hj
            rw [if_neg (by omega)]; norm_num
          rw [hsum_r, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast; ring
        · have hodd : e = 2 * (e / 2) + 1 := by
            have : e % 2 = 1 := by
              by_contra h; apply hev; exact ⟨e / 2, by omega⟩
            omega
          have hsum_all : ∑ j ∈ range (e / 2 + 1), (if e - 2 * j = 0 then (1 : ℤ) else 1 + 1) =
              ∑ _j ∈ range (e / 2 + 1), (2 : ℤ) := by
            refine Finset.sum_congr rfl fun j hj => ?_
            have : j ≤ e / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            rw [if_neg (by omega)]; norm_num
          rw [hsum_all, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          omega
      · rw [hJ, neg_one_geom_sum]
        simp only [Nat.even_add_one]
        have hzero : (1 : ℤ) + (-1 : ℤ) = 0 := by norm_num
        simp only [hzero]
        by_cases hev : Even e
        · rw [if_neg (not_not.mpr hev)]
          obtain ⟨r, rfl⟩ := hev
          have hdiv2 : (r + r) / 2 = r := by omega
          rw [hdiv2, Finset.sum_eq_single r]
          · rw [if_pos (by omega)]
          · intro j hj hne
            have : j < r := by have := Finset.mem_range.mp hj; omega
            rw [if_neg (by omega)]
          · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self r)) h
        · rw [if_pos hev]
          refine Finset.sum_eq_zero fun j hj => ?_
          have : j ≤ e / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hne0 : e - 2 * j ≠ 0 := fun h0 => hev ⟨j, by omega⟩
          rw [if_neg hne0]
  -- Finish by strong induction on `k` peeling off prime powers!
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk1 : k = 1
    · subst hk1
      have hF1 : F 1 = 1 := by
        dsimp only [F]
        have h1 : (1 : ℕ).divisors.filter (fun d => d ^ 2 ∣ 1) = {1} := by decide
        rw [h1, Finset.sum_singleton, one_pow, Nat.div_one]
        have : NeZero (1 : ℕ) := ⟨one_ne_zero⟩
        rw [sqRoots4_odd_eq_zmod hm8 odd_one]
        have : (Finset.univ.filter fun u : ZMod 1 => u ^ 2 = -(m : ZMod 1)) = Finset.univ := by
          ext u; simp [Subsingleton.elim (u ^ 2) (-(m : ZMod 1))]
        rw [this]; simp
      have hG1 : G 1 = 1 := by simp [G]
      rw [hF1, hG1]; norm_num
    · obtain ⟨p, hp, hpk⟩ := Nat.exists_prime_and_dvd hk1
      let e := k.factorization p
      have he_pos : 1 ≤ e := hp.dvd_iff_one_le_factorization (by omega) |>.mp hpk
      let a := p ^ e
      let b := k / a
      have ha_dvd : a ∣ k := Nat.ordProj_dvd k p
      have hkab : k = a * b := (Nat.mul_div_cancel' ha_dvd).symm
      have ha_pos : 1 ≤ a := pow_pos hp.pos e
      have hb_pos : 1 ≤ b := Nat.div_pos (Nat.le_of_dvd (by omega) ha_dvd) ha_pos
      have hcop_ab : Nat.Coprime a b := by
        refine Nat.Coprime.pow_left e (hp.coprime_iff_not_dvd.mpr ?_)
        intro hpb
        have hpow : p ^ (e + 1) ∣ k := by
          rw [hkab, pow_succ]; exact mul_dvd_mul_left a hpb
        have hle : e + 1 ≤ k.factorization p := (hp.pow_dvd_iff_le_factorization (by omega)).mp hpow
        omega
      have hpm : ¬ p ∣ m := fun h => by
        have hd1 : p ∣ 1 := by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd hpk h
        exact hp.not_isUnit (isUnit_of_dvd_one hd1)
      rw [hkab, hF_mul a b ha_pos hb_pos hcop_ab, hG_mul a b ha_pos hb_pos hcop_ab, Nat.cast_mul,
        hpp p e hp hpm]
      by_cases hb1 : b = 1
      · rw [hb1]
        have hF1 : F 1 = 1 := by
          dsimp only [F]
          have h1 : (1 : ℕ).divisors.filter (fun d => d ^ 2 ∣ 1) = {1} := by decide
          rw [h1, Finset.sum_singleton, one_pow, Nat.div_one]
          have : NeZero (1 : ℕ) := ⟨one_ne_zero⟩
          rw [sqRoots4_odd_eq_zmod hm8 odd_one]
          have : (Finset.univ.filter fun u : ZMod 1 => u ^ 2 = -(m : ZMod 1)) = Finset.univ := by
            ext u; simp [Subsingleton.elim (u ^ 2) (-(m : ZMod 1))]
          rw [this]; simp
        have hG1 : G 1 = 1 := by simp [G]
        rw [hF1, hG1, Nat.cast_one, mul_one]
      · have hb_lt : b < k := by
          have ha_gt1 : 1 < a := one_lt_pow₀ hp.one_lt (by omega)
          rw [hkab]; nlinarith
        have hcop_bm : Nat.Coprime b m := hcop.coprime_dvd_left (by rw [hkab]; exact dvd_mul_left b a)
        rw [ih b hb_lt hb_pos hcop_bm]

/-! ### Section 5: Filtering to genus 0, hyperbola limit, and bounding-box upper bound -/

/-- If `f ∈ reducedFormsFinset m` represents `k` with `gcd(k, m) = 1` and `J(-2k | p) = 1` for
all `p ∣ m` (`m` odd square-free), then `f ∈ genusZeroFinset m`. -/
private lemma inGenusZero_of_rep_sq {m k : ℕ} [NeZero m] (hm : Odd m) (hsf : Squarefree m)
    (hcop : Nat.Coprime k m) (hleg : ∀ p ∈ m.primeFactors, jacobiSym (-2 * (k : ℤ)) p = 1)
    {f : ℕ × ℤ × ℕ} (hf : IsReducedForm m f) {x y : ℤ} (heq : evalForm f x y = (k : ℤ)) :
    InGenusZero m f := by
  -- Show `-2 * k` is a square in `ZMod m` by CRT across prime factors of `m`.
  have hex_sq : ∀ n : ℕ, [NeZero n] → Odd n → Squarefree n → n ∣ m →
      ∃ u : ZMod n, u ^ 2 = -((2 * k : ℕ) : ZMod n) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro _ hn_odd hn_sf hnm
      by_cases hn1 : n = 1
      · subst hn1; exact ⟨0, Subsingleton.elim _ _⟩
      · obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd hn1
        let q := n / p
        have hnq : n = p * q := (Nat.mul_div_cancel' hpn).symm
        have hq_pos : 0 < q := Nat.pos_of_ne_zero fun h0 => by
          rw [h0, mul_zero] at hnq; exact NeZero.ne n hnq
        have : NeZero p := ⟨hp.ne_zero⟩
        have : NeZero q := ⟨hq_pos.ne'⟩
        have hcop_pq : Nat.Coprime p q := by
          rw [Nat.Prime.coprime_iff_not_dvd hp]
          intro h; exact hp.not_isUnit (hn_sf p (by rw [hnq]; exact mul_dvd_mul_left p h))
        have hq_odd : Odd q := by
          by_contra h
          have h2q : 2 ∣ q := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp h)
          have h2n : 2 ∣ n := h2q.trans (by rw [hnq]; exact dvd_mul_left q p)
          exact (Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr h2n)) hn_odd
        have hq_sf : Squarefree q := hn_sf.squarefree_of_dvd (by rw [hnq]; exact dvd_mul_left q p)
        have hq_lt : q < n := by have := hp.two_le; rw [hnq]; nlinarith
        obtain ⟨v, hv⟩ := ih q hq_lt hq_odd hq_sf ((by rw [hnq]; exact dvd_mul_left q p : q ∣ n).trans hnm)
        -- Square root mod `p`
        have hpm : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpn.trans hnm, NeZero.ne m⟩
        have hleg_p : jacobiSym (-2 * (k : ℤ)) p = 1 := hleg p hpm
        have : Fact p.Prime := ⟨hp⟩
        have hleg_p' : legendreSym p (-2 * (k : ℤ)) = 1 := by
          simpa [jacobiSym, Nat.primeFactorsList_prime hp] using hleg_p
        have hne0_p : ((-2 * (k : ℤ) : ℤ) : ZMod p) ≠ 0 := by
          intro h0
          have hd : (p : ℤ) ∣ -2 * (k : ℤ) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0
          have hd' : (p : ℤ) ∣ 2 * (k : ℤ) := by
            have : 2 * (k : ℤ) = -(-2 * (k : ℤ)) := by ring
            rw [this]; exact dvd_neg.mpr hd
          rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hd' with h2 | hk'
          · have : p ≤ 2 := Nat.le_of_dvd (by decide) (Int.ofNat_dvd.mp h2)
            have hp_odd : Odd p := by
              rw [Nat.odd_iff]; by_contra h
              have : 2 ∣ m := (show 2 ∣ p by omega).trans (hpn.trans hnm)
              have := Nat.odd_iff.mp hm; omega
            have := hp.two_le; have := Nat.odd_iff.mp hp_odd; omega
          · have hd1 : p ∣ 1 := by
              rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd (Int.ofNat_dvd.mp hk') (hpn.trans hnm)
            exact hp.not_isUnit (isUnit_of_dvd_one hd1)
        obtain ⟨w, hw⟩ := (legendreSym.eq_one_iff p hne0_p).mp hleg_p'
        have hw' : w ^ 2 = -((2 * k : ℕ) : ZMod p) := by
          have : w * w = ((-2 * (k : ℤ) : ℤ) : ZMod p) := hw.symm
          rw [← sq] at this; push_cast at this ⊢; linear_combination this
        let e := (ZMod.ringEquivCongr hnq).trans (ZMod.chineseRemainder hcop_pq)
        refine ⟨e.symm (w, v), ?_⟩
        apply e.injective
        rw [map_pow, e.apply_symm_apply, map_neg, map_natCast]
        exact Prod.ext hw' hv
  obtain ⟨u, hu⟩ := hex_sq m hm hsf dvd_rfl
  have h2k_cop : Nat.Coprime (2 * k) m := (Nat.coprime_two_left.mpr hm).mul_left hcop
  have hu_unit : IsUnit u := by
    have hu2_unit : IsUnit (u ^ 2) := by
      rw [hu]; exact ((ZMod.isUnit_iff_coprime (2 * k) m).mpr h2k_cop).neg
    obtain ⟨v, hv⟩ := hu2_unit
    have h1 : u * (u * ↑v⁻¹) = 1 := by rw [← mul_assoc, ← sq, ← hv]; exact Units.mul_inv v
    exact ⟨⟨u, u * ↑v⁻¹, h1, by rw [mul_comm]; exact h1⟩, rfl⟩
  obtain ⟨uUnit, rfl⟩ := hu_unit
  let v : ℤ := ((uUnit⁻¹ : (ZMod m)ˣ) : ZMod m).val
  refine ⟨hf, v * x, v * y, ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hsc : evalForm f (v * x) (v * y) = v ^ 2 * evalForm f x y := by unfold evalForm; ring
  rw [hsc, heq]
  have hv_cast : (v : ZMod m) = ((uUnit⁻¹ : (ZMod m)ˣ) : ZMod m) := by simp [v]
  have hmul : (2 : ZMod m) * (v : ZMod m) ^ 2 * (k : ZMod m) + 1 = 0 := by
    have h2k : (2 : ZMod m) * (k : ZMod m) = -(uUnit : ZMod m) ^ 2 := by
      have := congrArg Neg.neg hu; push_cast at this; simpa [neg_neg] using this.symm
    calc
      (2 : ZMod m) * (v : ZMod m) ^ 2 * (k : ZMod m) + 1
          = (v : ZMod m) ^ 2 * ((2 : ZMod m) * (k : ZMod m)) + 1 := by ring
      _ = ((uUnit⁻¹ : (ZMod m)ˣ) : ZMod m) ^ 2 * (-(uUnit : ZMod m) ^ 2) + 1 := by
            rw [hv_cast, h2k]
      _ = -(((uUnit⁻¹ : (ZMod m)ˣ) : ZMod m) * (uUnit : ZMod m)) ^ 2 + 1 := by ring
      _ = -(1 : ZMod m) ^ 2 + 1 := by
            have : ((uUnit⁻¹ : (ZMod m)ˣ) : ZMod m) * (uUnit : ZMod m) = 1 := by
              rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
            rw [this]
      _ = 0 := by ring
  simpa [mul_assoc, mul_left_comm, mul_comm] using hmul

/-- Expansion of the genus-0 indicator into Jacobi characters over divisors of `m`. -/
private lemma prod_one_add_jacobi {m : ℕ} [NeZero m] (hsf : Squarefree m) (a : ℤ) :
    ∏ p ∈ m.primeFactors, (1 + jacobiSym a p) =
      ∑ d ∈ m.divisors, jacobiSym a d := by
  rw [Finset.prod_one_add]
  refine Finset.sum_bij (fun s _ => ∏ p ∈ s, p) ?_ ?_ ?_ ?_
  · intro s hs
    have hsub : s ⊆ m.primeFactors := Finset.mem_powerset.mp hs
    rw [Nat.mem_divisors]
    refine ⟨?_, NeZero.ne m⟩
    have hprod_m : ∏ p ∈ m.primeFactors, p = m := Nat.prod_primeFactors_of_squarefree hsf
    rw [← hprod_m]
    exact Finset.prod_dvd_prod_of_subset _ _ _ hsub
  · intro s₁ hs₁ s₂ hs₂ heq
    have hsub1 : s₁ ⊆ m.primeFactors := Finset.mem_powerset.mp hs₁
    have hsub2 : s₂ ⊆ m.primeFactors := Finset.mem_powerset.mp hs₂
    ext p
    have hmem : ∀ s ⊆ m.primeFactors, p ∈ s ↔ p.Prime ∧ p ∣ ∏ q ∈ s, q := by
      intro s hs
      constructor
      · intro hps
        exact ⟨Nat.prime_of_mem_primeFactors (hs hps), Finset.dvd_prod_of_mem _ hps⟩
      · rintro ⟨hp, hpdvd⟩
        obtain ⟨q, hqs, hpq⟩ := hp.prime.dvd_finsetProd_iff _ |>.mp hpdvd
        have hq := Nat.prime_of_mem_primeFactors (hs hqs)
        have : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).mp hpq
        rwa [this]
    rw [hmem s₁ hsub1, hmem s₂ hsub2, heq]
  · intro d hd
    have hdm : d ∣ m := Nat.dvd_of_mem_divisors hd
    have hd_sf : Squarefree d := hsf.squarefree_of_dvd hdm
    refine ⟨d.primeFactors, Finset.mem_powerset.mpr (Nat.primeFactors_mono hdm (NeZero.ne m)),
      Nat.prod_primeFactors_of_squarefree hd_sf⟩
  · intro s hs
    have hsub : s ⊆ m.primeFactors := Finset.mem_powerset.mp hs
    induction s using Finset.induction_on with
    | empty => simp [jacobiSym]
    | insert p s hps ih =>
      have hp_ne : p ≠ 0 := (Nat.prime_of_mem_primeFactors (hsub (Finset.mem_insert_self p s))).ne_zero
      have hs_ne : (∏ q ∈ s, q) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q hq =>
        (Nat.prime_of_mem_primeFactors (hsub (Finset.mem_insert_of_mem hq))).ne_zero
      have : NeZero p := ⟨hp_ne⟩
      have : NeZero (∏ q ∈ s, q) := ⟨hs_ne⟩
      have hsub' : s ⊆ m.primeFactors := fun q hq => hsub (Finset.mem_insert_of_mem hq)
      rw [Finset.prod_insert hps, Finset.prod_insert hps, jacobiSym.mul_right,
        ih (Finset.mem_powerset.mpr hsub') hsub']

/-- Dirichlet's hyperbola bound for the convolution of two nontrivial Dirichlet characters mod `m`. -/
private lemma abs_sum_conv_nonprincipal_le {m : ℕ} [NeZero m]
    {χ₁ χ₂ : DirichletCharacter ℂ m} (h1 : χ₁ ≠ 1) (h2 : χ₂ ≠ 1) (X : ℕ) :
    ‖∑ k ∈ Finset.Icc 1 X, ∑ e ∈ k.divisors, χ₁ (k / e) * χ₂ e‖ ≤
      3 * (m : ℝ) * (Real.sqrt X + 1) := by
  let L : ℕ := Nat.sqrt X
  have hL_le : (L : ℝ) ≤ Real.sqrt X := by
    rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    exact_mod_cast (by simpa only [sq] using Nat.sqrt_le X : L ^ 2 ≤ X)
  -- Rewrite double sum over `{(a, b) | 1 ≤ a, 1 ≤ b, a * b ≤ X}` and split into:
  -- (A) `a ≤ L`, (B) `b ≤ L`, minus (C) `a ≤ L ∧ b ≤ L`.
  have hrew : ∑ k ∈ Finset.Icc 1 X, ∑ e ∈ k.divisors, χ₁ (k / e) * χ₂ e =
      (∑ a ∈ Finset.Icc 1 L, χ₁ a * charPartialSum χ₂ (X / a)) +
      (∑ b ∈ Finset.Icc 1 L, χ₂ b * charPartialSum χ₁ (X / b)) -
      charPartialSum χ₁ L * charPartialSum χ₂ L := by
    -- Bijection between `{(k, e) | 1 ≤ k ≤ X, e ∣ k}` and `{(a, b) | 1 ≤ a, 1 ≤ b, a * b ≤ X}`
    let P := (Finset.Icc 1 X ×ˢ Finset.Icc 1 X).filter fun p : ℕ × ℕ => p.1 * p.2 ≤ X
    have hLHS : ∑ k ∈ Finset.Icc 1 X, ∑ e ∈ k.divisors, χ₁ (k / e) * χ₂ e =
        ∑ p ∈ P, χ₁ p.1 * χ₂ p.2 := by
      rw [← Finset.sum_sigma (s := Finset.Icc 1 X) (t := fun k => k.divisors)
        (f := fun z : Σ _ : ℕ, ℕ => χ₁ (z.1 / z.2) * χ₂ z.2)]
      refine Finset.sum_bij (fun z _ => (z.1 / z.2, z.2)) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro z hz
        rw [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hz
        have hpos2 : 1 ≤ z.2 := Nat.pos_of_dvd_of_pos hz.2.1 (by omega)
        have hpos1 : 1 ≤ z.1 / z.2 := Nat.div_pos (Nat.le_of_dvd (by omega) hz.2.1) (by omega)
        have hmul : z.1 / z.2 * z.2 = z.1 := Nat.div_mul_cancel hz.2.1
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
        exact ⟨⟨⟨hpos1, (Nat.div_le_self _ _).trans hz.1.2⟩,
          ⟨hpos2, (Nat.le_of_dvd (by omega) hz.2.1).trans hz.1.2⟩⟩, by rw [hmul]; exact hz.1.2⟩
      · intro z₁ hz₁ z₂ hz₂ heq
        rw [Finset.mem_sigma, Nat.mem_divisors] at hz₁ hz₂
        have he2 : z₁.2 = z₂.2 := congrArg Prod.snd heq
        have he1 : z₁.1 / z₁.2 = z₂.1 / z₂.2 := congrArg Prod.fst heq
        have hk : z₁.1 = z₂.1 := by
          rw [← Nat.div_mul_cancel hz₁.2.1, ← Nat.div_mul_cancel hz₂.2.1, he1, he2]
        exact Sigma.ext hk (heq_of_eq he2)
      · intro p hp
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp
        refine ⟨⟨p.1 * p.2, p.2⟩, Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨by nlinarith, hp.2⟩,
          Nat.mem_divisors.mpr ⟨dvd_mul_left _ _, by nlinarith⟩⟩, ?_⟩
        exact Prod.ext (Nat.mul_div_cancel _ (by omega)) rfl
    rw [hLHS]
    -- Split `P = P_a ∪ P_b` with `P_a = {a ≤ L}`, `P_b = {b ≤ L}`, `P_a ∩ P_b = Icc 1 L ×ˢ Icc 1 L`.
    let Pa := P.filter fun p => p.1 ≤ L
    let Pb := P.filter fun p => p.2 ≤ L
    have hunion : P = Pa ∪ Pb := by
      ext p
      simp only [Pa, Pb, Finset.mem_union, Finset.mem_filter]
      refine ⟨fun hp => ?_, fun h => h.elim And.left And.left⟩
      by_cases ha : p.1 ≤ L
      · exact Or.inl ⟨hp, ha⟩
      · refine Or.inr ⟨hp, ?_⟩
        have hmul : p.1 * p.2 ≤ X := (Finset.mem_filter.mp hp).2
        by_contra hb
        have h1 : L + 1 ≤ p.1 := by omega
        have h2 : L + 1 ≤ p.2 := by omega
        have hlt : X < (L + 1) * (L + 1) := Nat.lt_succ_sqrt X
        nlinarith
    have hinter : Pa ∩ Pb = Finset.Icc 1 L ×ˢ Finset.Icc 1 L := by
      ext p
      simp only [Pa, Pb, P, Finset.mem_inter, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      constructor
      · intro h
        exact ⟨⟨h.1.1.1.1.1, h.1.2⟩, ⟨h.1.1.1.2.1, h.2.2⟩⟩
      · intro h
        have hLX : L ≤ X := Nat.sqrt_le_self X
        have hsq : p.1 * p.2 ≤ X := (Nat.mul_le_mul h.1.2 h.2.2).trans (Nat.sqrt_le X)
        exact ⟨⟨⟨⟨⟨h.1.1, h.1.2.trans hLX⟩, ⟨h.2.1, h.2.2.trans hLX⟩⟩, hsq⟩, h.1.2⟩,
               ⟨⟨⟨⟨h.1.1, h.1.2.trans hLX⟩, ⟨h.2.1, h.2.2.trans hLX⟩⟩, hsq⟩, h.2.2⟩⟩
    have hsum_Pa : ∑ p ∈ Pa, χ₁ p.1 * χ₂ p.2 = ∑ a ∈ Finset.Icc 1 L, χ₁ a * charPartialSum χ₂ (X / a) := by
      have hPa_eq : Pa = (Finset.Icc 1 L).biUnion fun a => (Finset.Icc 1 (X / a)).map
          ⟨fun b => (a, b), fun _ _ h => (Prod.mk.inj h).2⟩ := by
        ext ⟨a, b⟩
        simp only [Pa, P, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_biUnion,
          Finset.mem_map]
        constructor
        · rintro ⟨⟨⟨⟨ha1, _⟩, ⟨hb1, _⟩⟩, hmul⟩, haL⟩
          exact ⟨a, ⟨ha1, haL⟩, b, ⟨hb1, (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)⟩, rfl⟩
        · rintro ⟨a', ⟨ha1, haL⟩, b', ⟨hb1, hbdiv⟩, heq⟩
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          have hmul : a' * b' ≤ X := by
            have := (Nat.le_div_iff_mul_le (by omega : 0 < a')).mp hbdiv; linarith
          exact ⟨⟨⟨⟨ha1, haL.trans (Nat.sqrt_le_self X)⟩, ⟨hb1, by nlinarith⟩⟩, hmul⟩, haL⟩
      rw [hPa_eq, Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_map, charPartialSum, Finset.mul_sum]; rfl
      · intro a₁ _ a₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro p hp1 hp2
        simp only [Finset.mem_map] at hp1 hp2
        rcases hp1 with ⟨_, _, rfl⟩; rcases hp2 with ⟨_, _, h⟩
        exact hne (congrArg Prod.fst h).symm
    have hsum_Pb : ∑ p ∈ Pb, χ₁ p.1 * χ₂ p.2 = ∑ b ∈ Finset.Icc 1 L, χ₂ b * charPartialSum χ₁ (X / b) := by
      have hPb_eq : Pb = (Finset.Icc 1 L).biUnion fun b => (Finset.Icc 1 (X / b)).map
          ⟨fun a => (a, b), fun _ _ h => (Prod.mk.inj h).1⟩ := by
        ext ⟨a, b⟩
        simp only [Pb, P, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_biUnion,
          Finset.mem_map]
        constructor
        · rintro ⟨⟨⟨⟨ha1, _⟩, ⟨hb1, _⟩⟩, hmul⟩, hbL⟩
          exact ⟨b, ⟨hb1, hbL⟩, a, ⟨ha1, (Nat.le_div_iff_mul_le (by omega)).mpr hmul⟩, rfl⟩
        · rintro ⟨b', ⟨hb1, hbL⟩, a', ⟨ha1, hadiv⟩, heq⟩
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          have hmul : a' * b' ≤ X := (Nat.le_div_iff_mul_le (by omega : 0 < b')).mp hadiv
          exact ⟨⟨⟨⟨ha1, by nlinarith⟩, ⟨hb1, hbL.trans (Nat.sqrt_le_self X)⟩⟩, hmul⟩, hbL⟩
      rw [hPb_eq, Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_map, charPartialSum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => by change χ₁ a * χ₂ b = χ₂ b * χ₁ a; ring
      · intro b₁ _ b₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro p hp1 hp2
        simp only [Finset.mem_map] at hp1 hp2
        rcases hp1 with ⟨_, _, rfl⟩; rcases hp2 with ⟨_, _, h⟩
        exact hne (congrArg Prod.snd h).symm
    have hsum_inter : ∑ p ∈ Pa ∩ Pb, χ₁ p.1 * χ₂ p.2 = charPartialSum χ₁ L * charPartialSum χ₂ L := by
      rw [hinter, Finset.sum_product, charPartialSum, charPartialSum, Finset.sum_mul_sum]
    have hinc := Finset.sum_union_inter (s₁ := Pa) (s₂ := Pb) (f := fun p : ℕ × ℕ => χ₁ p.1 * χ₂ p.2)
    rw [← hunion, hsum_Pa, hsum_Pb, hsum_inter] at hinc
    linear_combination hinc
  rw [hrew]
  have h1b : ‖∑ a ∈ Finset.Icc 1 L, χ₁ a * charPartialSum χ₂ (X / a)‖ ≤ (L : ℝ) * (m : ℝ) := by
    calc
      ‖∑ a ∈ Finset.Icc 1 L, χ₁ a * charPartialSum χ₂ (X / a)‖
          ≤ ∑ a ∈ Finset.Icc 1 L, ‖χ₁ a * charPartialSum χ₂ (X / a)‖ := norm_sum_le _ _
      _ ≤ ∑ _a ∈ Finset.Icc 1 L, (m : ℝ) := by
            refine Finset.sum_le_sum fun a _ => ?_
            rw [norm_mul]
            calc
              ‖χ₁ a‖ * ‖charPartialSum χ₂ (X / a)‖ ≤ 1 * (m : ℝ) :=
                mul_le_mul (DirichletCharacter.norm_le_one χ₁ _)
                  (norm_charPartialSum_le_mod h2 _) (norm_nonneg _) zero_le_one
              _ = m := one_mul _
      _ = (L : ℝ) * (m : ℝ) := by simp
  have h2b : ‖∑ b ∈ Finset.Icc 1 L, χ₂ b * charPartialSum χ₁ (X / b)‖ ≤ (L : ℝ) * (m : ℝ) := by
    calc
      ‖∑ b ∈ Finset.Icc 1 L, χ₂ b * charPartialSum χ₁ (X / b)‖
          ≤ ∑ b ∈ Finset.Icc 1 L, ‖χ₂ b * charPartialSum χ₁ (X / b)‖ := norm_sum_le _ _
      _ ≤ ∑ _b ∈ Finset.Icc 1 L, (m : ℝ) := by
            refine Finset.sum_le_sum fun b _ => ?_
            rw [norm_mul]
            calc
              ‖χ₂ b‖ * ‖charPartialSum χ₁ (X / b)‖ ≤ 1 * (m : ℝ) :=
                mul_le_mul (DirichletCharacter.norm_le_one χ₂ _)
                  (norm_charPartialSum_le_mod h1 _) (norm_nonneg _) zero_le_one
              _ = m := one_mul _
      _ = (L : ℝ) * (m : ℝ) := by simp
  have h3b : ‖charPartialSum χ₁ L * charPartialSum χ₂ L‖ ≤ (L : ℝ) * (m : ℝ) := by
    rw [norm_mul]
    exact mul_le_mul (norm_charPartialSum_le_nat χ₁ L) (norm_charPartialSum_le_mod h2 L)
      (norm_nonneg _) (Nat.cast_nonneg _)
  have htri : ‖(∑ a ∈ Finset.Icc 1 L, χ₁ a * charPartialSum χ₂ (X / a)) +
      (∑ b ∈ Finset.Icc 1 L, χ₂ b * charPartialSum χ₁ (X / b)) -
      charPartialSum χ₁ L * charPartialSum χ₂ L‖ ≤
      ‖∑ a ∈ Finset.Icc 1 L, χ₁ a * charPartialSum χ₂ (X / a)‖ +
      ‖∑ b ∈ Finset.Icc 1 L, χ₂ b * charPartialSum χ₁ (X / b)‖ +
      ‖charPartialSum χ₁ L * charPartialSum χ₂ L‖ := by
    have h1' := norm_sub_le
      ((∑ a ∈ Finset.Icc 1 L, χ₁ a * charPartialSum χ₂ (X / a)) +
       (∑ b ∈ Finset.Icc 1 L, χ₂ b * charPartialSum χ₁ (X / b)))
      (charPartialSum χ₁ L * charPartialSum χ₂ L)
    have h2' := norm_add_le
      (∑ a ∈ Finset.Icc 1 L, χ₁ a * charPartialSum χ₂ (X / a))
      (∑ b ∈ Finset.Icc 1 L, χ₂ b * charPartialSum χ₁ (X / b))
    linarith
  have hLm : (L : ℝ) * (m : ℝ) ≤ (m : ℝ) * (Real.sqrt X + 1) := by nlinarith
  linarith

/-- Hyperbola asymptotic for the principal term `d = 1`:
`(1/X) * ∑_{1 ≤ k ≤ X, gcd(k, m)=1} ∑_{e ∣ k} J(e | m) → (φ(m)/m) * L(1, χ_m).re`. -/
private lemma tendsto_principal_hyperbola {m : ℕ} [NeZero m] (hm : Odd m) (hsf : Squarefree m)
    (h1 : 1 < m) :
    Tendsto (fun X : ℕ =>
      ((∑ k ∈ (Finset.Icc 1 X).filter (fun k => Nat.Coprime k m),
          ∑ e ∈ k.divisors, jacobiSym (e : ℤ) m : ℤ) : ℝ) / (X : ℝ))
      atTop (𝓝 (((m.totient : ℝ) / (m : ℝ)) *
        (DirichletCharacter.LFunction (jacobiChar m hm) 1).re)) := by
  let χ := jacobiChar m hm
  have hχ : χ ≠ 1 := jacobiChar_ne_one hm hsf h1
  -- Count of `a ∈ [1, N]` coprime to `m` is `φ(m)/m * N + O(m)`.
  have hcop_count : ∀ N : ℕ,
      |(((Finset.Icc 1 N).filter (fun a => Nat.Coprime a m)).card : ℝ) -
        ((m.totient : ℝ) / (m : ℝ)) * (N : ℝ)| ≤ (m : ℝ) := by
    intro N
    have hm_pos : 0 < m := NeZero.pos m
    have hperiod : ∀ a : ℕ,
        ((Finset.Ico a (a + m)).filter (fun k => Nat.Coprime k m)).card = m.totient := by
      intro a
      rw [← ZMod.card_units_eq_totient m]
      refine Finset.card_bij (fun k hk =>
        ((ZMod.isUnit_iff_coprime k m).mpr (Finset.mem_filter.mp hk).2).unit) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro k₁ hk₁ k₂ hk₂ heq
        have hZ : (k₁ : ZMod m) = (k₂ : ZMod m) := congrArg Units.val heq
        have hk1 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hk₁).1)
        have hk2 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hk₂).1)
        have hsub : ((k₁ - a : ℕ) : ZMod m) = ((k₂ - a : ℕ) : ZMod m) := by
          apply add_right_cancel (b := (a : ZMod m))
          rw [← Nat.cast_add, ← Nat.cast_add, Nat.sub_add_cancel hk1.1, Nat.sub_add_cancel hk2.1]
          exact hZ
        have hmod := (ZMod.natCast_eq_natCast_iff' _ _ m).mp hsub
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
        omega
      · intro u _
        let r := ((u : ZMod m) - (a : ZMod m)).val
        have hr : r < m := ZMod.val_lt _
        have hcast : ((a + r : ℕ) : ZMod m) = (u : ZMod m) := by simp [r]
        have hcop : Nat.Coprime (a + r) m := (ZMod.isUnit_iff_coprime _ _).mp (hcast ▸ u.isUnit)
        refine ⟨a + r, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hcop⟩, ?_⟩
        ext; exact hcast
    have hq : ∀ q r : ℕ, r < m →
        ((Finset.Icc 1 (q * m + r)).filter (fun k => Nat.Coprime k m)).card =
          q * m.totient + ((Finset.Icc 1 r).filter (fun k => Nat.Coprime k m)).card := by
      intro q
      induction q with
      | zero => intro r _; simp
      | succ q ih =>
        intro r hr
        have hsplit : Finset.Icc 1 ((q + 1) * m + r) =
            Finset.Icc 1 (q * m + r) ∪ Finset.Ico (q * m + r + 1) (q * m + r + 1 + m) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico]
          have : (q + 1) * m + r = q * m + r + m := by ring
          omega
        have hdisj : Disjoint (Finset.Icc 1 (q * m + r))
            (Finset.Ico (q * m + r + 1) (q * m + r + 1 + m)) := by
          rw [Finset.disjoint_left]; intro k hk1 hk2
          simp only [Finset.mem_Icc, Finset.mem_Ico] at hk1 hk2; omega
        rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint
          (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
          hperiod, ih r hr]
        ring
    have hdiv : N = (N / m) * m + (N % m) := by have := Nat.div_add_mod N m; linarith
    have hcard := hq (N / m) (N % m) (Nat.mod_lt N hm_pos)
    rw [← hdiv] at hcard
    rw [hcard]
    have hN_cast : (N : ℝ) = ((N / m : ℕ) : ℝ) * (m : ℝ) + ((N % m : ℕ) : ℝ) := by
      exact_mod_cast hdiv
    have htot_le : (m.totient : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.totient_le m
    have hrem_le : (((Finset.Icc 1 (N % m)).filter (fun k => Nat.Coprime k m)).card : ℝ) ≤ (m : ℝ) := by
      have h1 : ((Finset.Icc 1 (N % m)).filter (fun k => Nat.Coprime k m)).card ≤ N % m :=
        (Finset.card_filter_le _ _).trans (by simp)
      exact_mod_cast h1.trans (Nat.mod_lt N hm_pos).le
    have hmod_le : ((N % m : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Nat.mod_lt N hm_pos).le
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
    have hdiff : (((N / m * m.totient + ((Finset.Icc 1 (N % m)).filter (fun k => Nat.Coprime k m)).card : ℕ) : ℝ)) -
        ((m.totient : ℝ) / (m : ℝ)) * (N : ℝ) =
        (((Finset.Icc 1 (N % m)).filter (fun k => Nat.Coprime k m)).card : ℝ) -
        ((m.totient : ℝ) / (m : ℝ)) * ((N % m : ℕ) : ℝ) := by
      rw [hN_cast]; push_cast; field_simp [hm_ne]; ring
    rw [hdiff, abs_le]
    have hfrac_le : ((m.totient : ℝ) / (m : ℝ)) * ((N % m : ℕ) : ℝ) ≤ (m : ℝ) := by
      calc
        ((m.totient : ℝ) / (m : ℝ)) * ((N % m : ℕ) : ℝ) ≤ 1 * (m : ℝ) :=
          mul_le_mul ((div_le_one (Nat.cast_pos.mpr hm_pos)).mpr htot_le) hmod_le
            (Nat.cast_nonneg _) zero_le_one
        _ = m := one_mul _
    have hnn1 : (0 : ℝ) ≤ (((Finset.Icc 1 (N % m)).filter (fun k => Nat.Coprime k m)).card : ℝ) :=
      Nat.cast_nonneg _
    have hnn2 : (0 : ℝ) ≤ ((m.totient : ℝ) / (m : ℝ)) * ((N % m : ℕ) : ℝ) := by positivity
    constructor <;> linarith
  -- Now split `∑_{a * b ≤ X, gcd(a, m) = 1} J(b | m)` at `b ≤ √X` vs `b > √X`!
  let mainTerm : ℕ → ℝ := fun X =>
    ((m.totient : ℝ) / (m : ℝ)) * ∑ b ∈ Finset.Icc 1 (Nat.sqrt X), (jacobiSym (b : ℤ) m : ℝ) / (b : ℝ)
  have hmain_tend : Tendsto mainTerm atTop
      (𝓝 (((m.totient : ℝ) / (m : ℝ)) * (DirichletCharacter.LFunction χ 1).re)) := by
    have hL := LFunction_jacobiChar_one_eq_tsum_limit m hm hsf h1
    have hsq_tend : Tendsto Nat.sqrt atTop atTop :=
      Filter.tendsto_atTop.mpr fun B => Filter.eventually_atTop.mpr ⟨B * B, fun n hn =>
        Nat.le_sqrt.mpr hn⟩
    exact (hL.comp hsq_tend).const_mul ((m.totient : ℝ) / (m : ℝ))
  -- Show the difference between our sequence and `mainTerm X` tends to `0` (is `O(m / √X)`).
  suffices herr : Tendsto (fun X : ℕ =>
      ((∑ k ∈ (Finset.Icc 1 X).filter (fun k => Nat.Coprime k m),
          ∑ e ∈ k.divisors, jacobiSym (e : ℤ) m : ℤ) : ℝ) / (X : ℝ) - mainTerm X) atTop (𝓝 0) by
    have hadd := hmain_tend.add herr
    rw [add_zero] at hadd
    exact hadd.congr fun X => by ring
  refine squeeze_zero_norm' (a := fun X : ℕ => (3 * (m : ℝ) + 2) * (Real.sqrt X + 1) / (X : ℝ)) ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with X hX
    have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX
    let L := Nat.sqrt X
    -- Rewrite the sum over `k` as `∑_{b ≤ L} J(b|m) * copCount(X/b) + ∑_{a ≤ L, gcd(a,m)=1} ∑_{L < b ≤ X/a} J(b|m)`
    let P := (Finset.Icc 1 X ×ˢ Finset.Icc 1 X).filter fun p : ℕ × ℕ =>
      p.1 * p.2 ≤ X ∧ Nat.Coprime p.1 m
    have hsum_P : ((∑ k ∈ (Finset.Icc 1 X).filter (fun k => Nat.Coprime k m),
        ∑ e ∈ k.divisors, jacobiSym (e : ℤ) m : ℤ) : ℝ) =
        ∑ p ∈ P, (jacobiSym (p.2 : ℤ) m : ℝ) := by
      have hZ : ∑ k ∈ (Finset.Icc 1 X).filter (fun k => Nat.Coprime k m),
          ∑ e ∈ k.divisors, jacobiSym (e : ℤ) m =
          ∑ p ∈ P, jacobiSym (p.2 : ℤ) m := by
        -- Note `jacobiSym e m = 0` whenever `¬ Coprime e m`, so `Coprime (a * b) m ↔ Coprime a m ∧ Coprime b m`!
        let P' := P.filter fun p => Nat.Coprime p.2 m
        have hP_eq : ∑ p ∈ P, jacobiSym (p.2 : ℤ) m = ∑ p ∈ P', jacobiSym (p.2 : ℤ) m := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnp => ?_
          have hnc : ¬ Nat.Coprime p.2 m := fun hc => hnp (Finset.mem_filter.mpr ⟨hp, hc⟩)
          exact jacobiSym_eq_zero_of_not_coprime hm hnc
        rw [hP_eq, ← Finset.sum_sigma (s := (Finset.Icc 1 X).filter fun k => Nat.Coprime k m)
          (t := fun k => k.divisors) (f := fun z : Σ _ : ℕ, ℕ => jacobiSym (z.2 : ℤ) m)]
        refine Finset.sum_bij (fun z _ => (z.1 / z.2, z.2)) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro z hz
          rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors] at hz
          have hpos2 : 1 ≤ z.2 := Nat.pos_of_dvd_of_pos hz.2.1 (by omega)
          have hpos1 : 1 ≤ z.1 / z.2 := Nat.div_pos (Nat.le_of_dvd (by omega) hz.2.1) (by omega)
          have hmul : z.1 / z.2 * z.2 = z.1 := Nat.div_mul_cancel hz.2.1
          have hc1 : Nat.Coprime (z.1 / z.2) m := hz.1.2.coprime_dvd_left (Nat.div_dvd_of_dvd hz.2.1)
          have hc2 : Nat.Coprime z.2 m := hz.1.2.coprime_dvd_left hz.2.1
          rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
          exact ⟨⟨⟨⟨hpos1, (Nat.div_le_self _ _).trans hz.1.1.2⟩,
            ⟨hpos2, (Nat.le_of_dvd (by omega) hz.2.1).trans hz.1.1.2⟩⟩,
            by rw [hmul]; exact hz.1.1.2, hc1⟩, hc2⟩
        · intro z₁ hz₁ z₂ hz₂ heq
          rw [Finset.mem_sigma, Nat.mem_divisors] at hz₁ hz₂
          have he2 : z₁.2 = z₂.2 := congrArg Prod.snd heq
          have he1 : z₁.1 / z₁.2 = z₂.1 / z₂.2 := congrArg Prod.fst heq
          have hk : z₁.1 = z₂.1 := by
            rw [← Nat.div_mul_cancel hz₁.2.1, ← Nat.div_mul_cancel hz₂.2.1, he1, he2]
          exact Sigma.ext hk (heq_of_eq he2)
        · intro p hp
          rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp
          refine ⟨⟨p.1 * p.2, p.2⟩, Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨by nlinarith, hp.1.2.1⟩, hp.1.2.2.mul_left hp.2⟩,
            Nat.mem_divisors.mpr ⟨dvd_mul_left _ _, by nlinarith⟩⟩, ?_⟩
          exact Prod.ext (Nat.mul_div_cancel _ (by omega)) rfl
      rw [hZ, Int.cast_sum]
    -- Partition `P = P_low ∪ P_hi` where `P_low = {b ≤ L}`, `P_hi = {L < b}` (disjoint!).
    let Plow := P.filter fun p => p.2 ≤ L
    let Phi := P.filter fun p => L < p.2
    have hP_split : ∑ p ∈ P, (jacobiSym (p.2 : ℤ) m : ℝ) =
        (∑ p ∈ Plow, (jacobiSym (p.2 : ℤ) m : ℝ)) + ∑ p ∈ Phi, (jacobiSym (p.2 : ℤ) m : ℝ) := by
      have hu : P = Plow ∪ Phi := by
        ext p; simp only [Plow, Phi, Finset.mem_union, Finset.mem_filter]
        exact ⟨fun hp => by by_cases h : p.2 ≤ L; exact Or.inl ⟨hp, h⟩; exact Or.inr ⟨hp, by omega⟩,
          fun h => h.elim And.left And.left⟩
      have hd : Disjoint Plow Phi := by
        rw [Finset.disjoint_left]; intro p h1 h2
        simp only [Plow, Phi, Finset.mem_filter] at h1 h2; omega
      rw [hu, Finset.sum_union hd]
    have hPlow_eq : ∑ p ∈ Plow, (jacobiSym (p.2 : ℤ) m : ℝ) =
        ∑ b ∈ Finset.Icc 1 L, (jacobiSym (b : ℤ) m : ℝ) *
          (((Finset.Icc 1 (X / b)).filter (fun a => Nat.Coprime a m)).card : ℝ) := by
      have hset : Plow = (Finset.Icc 1 L).biUnion fun b =>
          ((Finset.Icc 1 (X / b)).filter (fun a => Nat.Coprime a m)).map
            ⟨fun a => (a, b), fun _ _ h => (Prod.mk.inj h).1⟩ := by
        ext ⟨a, b⟩
        simp only [Plow, P, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
          Finset.mem_biUnion, Finset.mem_map]
        constructor
        · rintro ⟨⟨⟨⟨ha1, _⟩, ⟨hb1, _⟩⟩, hmul, hca⟩, hbL⟩
          exact ⟨b, ⟨hb1, hbL⟩, a, ⟨⟨ha1, (Nat.le_div_iff_mul_le (by omega)).mpr hmul⟩, hca⟩, rfl⟩
        · rintro ⟨b', ⟨hb1, hbL⟩, a', ⟨⟨ha1, hadiv⟩, hca⟩, heq⟩
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          have hmul : a' * b' ≤ X := (Nat.le_div_iff_mul_le (by omega : 0 < b')).mp hadiv
          exact ⟨⟨⟨⟨ha1, by nlinarith⟩, ⟨hb1, hbL.trans (Nat.sqrt_le_self X)⟩⟩, hmul, hca⟩, hbL⟩
      rw [hset, Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_map]
        change ∑ _a ∈ (Finset.Icc 1 (X / b)).filter (fun a => Nat.Coprime a m), (jacobiSym (b : ℤ) m : ℝ) = _
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      · intro b₁ _ b₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]; intro p h1 h2
        simp only [Finset.mem_map] at h1 h2
        rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, h⟩
        exact hne (congrArg Prod.snd h).symm
    have hPhi_eq : ∑ p ∈ Phi, (jacobiSym (p.2 : ℤ) m : ℝ) =
        ∑ a ∈ (Finset.Icc 1 L).filter (fun a => Nat.Coprime a m),
          ∑ b ∈ Finset.Icc (L + 1) (X / a), (jacobiSym (b : ℤ) m : ℝ) := by
      have hset : Phi = ((Finset.Icc 1 L).filter (fun a => Nat.Coprime a m)).biUnion fun a =>
          (Finset.Icc (L + 1) (X / a)).map ⟨fun b => (a, b), fun _ _ h => (Prod.mk.inj h).2⟩ := by
        ext ⟨a, b⟩
        simp only [Phi, P, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
          Finset.mem_biUnion, Finset.mem_map]
        constructor
        · rintro ⟨⟨⟨⟨ha1, _⟩, ⟨_, _⟩⟩, hmul, hca⟩, hbL⟩
          have haL : a ≤ L := by
            by_contra h
            have hlt : X < (L + 1) * (L + 1) := Nat.lt_succ_sqrt X
            nlinarith
          exact ⟨a, ⟨⟨ha1, haL⟩, hca⟩, b, ⟨by omega, (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)⟩, rfl⟩
        · rintro ⟨a', ⟨⟨ha1, haL⟩, hca⟩, b', ⟨hb1, hbdiv⟩, heq⟩
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          have hmul : a' * b' ≤ X := by
            have := (Nat.le_div_iff_mul_le (by omega : 0 < a')).mp hbdiv; linarith
          exact ⟨⟨⟨⟨ha1, haL.trans (Nat.sqrt_le_self X)⟩, ⟨by omega, by nlinarith⟩⟩, hmul, hca⟩, by omega⟩
      rw [hset, Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun a _ => by rw [Finset.sum_map]; rfl
      · intro a₁ _ a₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]; intro p h1 h2
        simp only [Finset.mem_map] at h1 h2
        rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, h⟩
        exact hne (congrArg Prod.fst h).symm
    -- Bound error in `Plow` vs `X * mainTerm X`:
    have hlow_err : |∑ b ∈ Finset.Icc 1 L, (jacobiSym (b : ℤ) m : ℝ) *
          (((Finset.Icc 1 (X / b)).filter (fun a => Nat.Coprime a m)).card : ℝ) -
        (X : ℝ) * mainTerm X| ≤ ((m : ℝ) + 1) * (L : ℝ) := by
      have hrew_m : (X : ℝ) * mainTerm X =
          ∑ b ∈ Finset.Icc 1 L, (jacobiSym (b : ℤ) m : ℝ) *
            (((m.totient : ℝ) / (m : ℝ)) * ((X : ℝ) / (b : ℝ))) := by
        dsimp [mainTerm]; rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => by ring
      rw [hrew_m, ← Finset.sum_sub_distrib]
      calc
        |∑ b ∈ Finset.Icc 1 L, ((jacobiSym (b : ℤ) m : ℝ) *
              (((Finset.Icc 1 (X / b)).filter (fun a => Nat.Coprime a m)).card : ℝ) -
            (jacobiSym (b : ℤ) m : ℝ) * (((m.totient : ℝ) / (m : ℝ)) * ((X : ℝ) / (b : ℝ))))|
            ≤ ∑ b ∈ Finset.Icc 1 L, |(jacobiSym (b : ℤ) m : ℝ) *
                ((((Finset.Icc 1 (X / b)).filter (fun a => Nat.Coprime a m)).card : ℝ) -
                  ((m.totient : ℝ) / (m : ℝ)) * ((X : ℝ) / (b : ℝ)))| := by
              simp_rw [← mul_sub]
              exact Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _b ∈ Finset.Icc 1 L, ((m : ℝ) + 1) := by
              refine Finset.sum_le_sum fun b hb => ?_
              have hb1 : 1 ≤ b := (Finset.mem_Icc.mp hb).1
              have hj_le : |(jacobiSym (b : ℤ) m : ℝ)| ≤ 1 := by
                have h1 : ‖jacobiChar m hm (b : ZMod m)‖ ≤ 1 := DirichletCharacter.norm_le_one _ _
                rw [jacobiChar_apply_nat] at h1
                simpa [Complex.norm_intCast] using h1
              have hdiv_err : |((X / b : ℕ) : ℝ) - (X : ℝ) / (b : ℝ)| ≤ 1 := by
                have h1 : (X / b : ℕ) * b ≤ X := Nat.div_mul_le_self X b
                have h2 : X < (X / b + 1) * b := by
                  have := Nat.div_add_mod X b
                  have := Nat.mod_lt X (by omega : 0 < b)
                  nlinarith
                have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
                have h1R : ((X / b : ℕ) : ℝ) ≤ (X : ℝ) / (b : ℝ) :=
                  (le_div_iff₀ hbR).mpr (by exact_mod_cast h1)
                have h2R : (X : ℝ) / (b : ℝ) < ((X / b : ℕ) : ℝ) + 1 :=
                  (div_lt_iff₀ hbR).mpr (by exact_mod_cast h2)
                rw [abs_le]; constructor <;> linarith
              have htot1 : (m.totient : ℝ) / (m : ℝ) ≤ 1 :=
                (div_le_one (Nat.cast_pos.mpr (NeZero.pos m))).mpr (by exact_mod_cast Nat.totient_le m)
              have htot0 : 0 ≤ (m.totient : ℝ) / (m : ℝ) := by positivity
              have hcomb : |(((Finset.Icc 1 (X / b)).filter (fun a => Nat.Coprime a m)).card : ℝ) -
                  ((m.totient : ℝ) / (m : ℝ)) * ((X : ℝ) / (b : ℝ))| ≤ (m : ℝ) + 1 := by
                have htri := abs_add_le
                  ((((Finset.Icc 1 (X / b)).filter (fun a => Nat.Coprime a m)).card : ℝ) -
                    ((m.totient : ℝ) / (m : ℝ)) * ((X / b : ℕ) : ℝ))
                  (((m.totient : ℝ) / (m : ℝ)) * (((X / b : ℕ) : ℝ) - (X : ℝ) / (b : ℝ)))
                have heq' : ((((Finset.Icc 1 (X / b)).filter (fun a => Nat.Coprime a m)).card : ℝ) -
                    ((m.totient : ℝ) / (m : ℝ)) * ((X / b : ℕ) : ℝ)) +
                    (((m.totient : ℝ) / (m : ℝ)) * (((X / b : ℕ) : ℝ) - (X : ℝ) / (b : ℝ))) =
                    (((Finset.Icc 1 (X / b)).filter (fun a => Nat.Coprime a m)).card : ℝ) -
                    ((m.totient : ℝ) / (m : ℝ)) * ((X : ℝ) / (b : ℝ)) := by ring
                rw [heq'] at htri
                have hsec : |((m.totient : ℝ) / (m : ℝ)) * (((X / b : ℕ) : ℝ) - (X : ℝ) / (b : ℝ))| ≤ 1 := by
                  rw [abs_mul, abs_of_nonneg htot0]
                  calc _ ≤ 1 * 1 := mul_le_mul htot1 hdiv_err (abs_nonneg _) zero_le_one
                    _ = 1 := one_mul 1
                linarith [hcop_count (X / b)]
              rw [abs_mul]
              calc _ ≤ 1 * ((m : ℝ) + 1) := mul_le_mul hj_le hcomb (abs_nonneg _) zero_le_one
                _ = (m : ℝ) + 1 := one_mul _
        _ = ((m : ℝ) + 1) * (L : ℝ) := by simp; ring
    -- Bound `Phi`: each inner sum is `charPartialSum χ (X/a) - charPartialSum χ L`, norm ≤ `2 * m`!
    have hhi_err : |∑ a ∈ (Finset.Icc 1 L).filter (fun a => Nat.Coprime a m),
        ∑ b ∈ Finset.Icc (L + 1) (X / a), (jacobiSym (b : ℤ) m : ℝ)| ≤ 2 * (m : ℝ) * (L : ℝ) := by
      calc
        |∑ a ∈ (Finset.Icc 1 L).filter (fun a => Nat.Coprime a m),
            ∑ b ∈ Finset.Icc (L + 1) (X / a), (jacobiSym (b : ℤ) m : ℝ)|
            ≤ ∑ a ∈ (Finset.Icc 1 L).filter (fun a => Nat.Coprime a m),
                |∑ b ∈ Finset.Icc (L + 1) (X / a), (jacobiSym (b : ℤ) m : ℝ)| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _a ∈ (Finset.Icc 1 L).filter (fun a => Nat.Coprime a m), (2 * (m : ℝ)) := by
              refine Finset.sum_le_sum fun a _ => ?_
              by_cases hle : X / a ≤ L
              · have : Finset.Icc (L + 1) (X / a) = ∅ := by
                  rw [Finset.Icc_eq_empty]; omega
                rw [this, Finset.sum_empty, abs_zero]; positivity
              · have hsplit : Finset.Icc 1 (X / a) = Finset.Icc 1 L ∪ Finset.Icc (L + 1) (X / a) := by
                  ext b; simp only [Finset.mem_Icc, Finset.mem_union]; omega
                have hdisj : Disjoint (Finset.Icc 1 L) (Finset.Icc (L + 1) (X / a)) := by
                  rw [Finset.disjoint_left]; intro b h1 h2
                  simp only [Finset.mem_Icc] at h1 h2; omega
                have hC : ((∑ b ∈ Finset.Icc (L + 1) (X / a), (jacobiSym (b : ℤ) m : ℝ) : ℝ) : ℂ) =
                    charPartialSum χ (X / a) - charPartialSum χ L := by
                  unfold charPartialSum
                  rw [hsplit, Finset.sum_union hdisj, add_sub_cancel_left]
                  push_cast
                  refine Finset.sum_congr rfl fun b _ => ?_
                  rw [jacobiChar_apply_nat]
                have hn : |∑ b ∈ Finset.Icc (L + 1) (X / a), (jacobiSym (b : ℤ) m : ℝ)| =
                    ‖charPartialSum χ (X / a) - charPartialSum χ L‖ := by
                  rw [← hC, Complex.norm_real, Real.norm_eq_abs]
                rw [hn]
                calc
                  ‖charPartialSum χ (X / a) - charPartialSum χ L‖
                      ≤ ‖charPartialSum χ (X / a)‖ + ‖charPartialSum χ L‖ := norm_sub_le _ _
                  _ ≤ (m : ℝ) + (m : ℝ) := add_le_add (norm_charPartialSum_le_mod hχ _)
                        (norm_charPartialSum_le_mod hχ _)
                  _ = 2 * (m : ℝ) := by ring
        _ ≤ (L : ℝ) * (2 * (m : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
              have hcard : (((Finset.Icc 1 L).filter (fun a => Nat.Coprime a m)).card : ℝ) ≤ (L : ℝ) := by
                have h1 : ((Finset.Icc 1 L).filter (fun a => Nat.Coprime a m)).card ≤ L :=
                  (Finset.card_filter_le (Finset.Icc 1 L) _).trans (by simp)
                exact_mod_cast h1
              exact mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = 2 * (m : ℝ) * (L : ℝ) := by ring
    have hL_le : (L : ℝ) ≤ Real.sqrt X := by
      rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
      exact_mod_cast (by simpa only [sq] using Nat.sqrt_le X : L ^ 2 ≤ X)
    rw [Real.norm_eq_abs, hsum_P, hP_split, hPlow_eq, hPhi_eq]
    have hrew_div : ((∑ b ∈ Finset.Icc 1 L, (jacobiSym (b : ℤ) m : ℝ) *
          (((Finset.Icc 1 (X / b)).filter (fun a => Nat.Coprime a m)).card : ℝ)) +
        ∑ a ∈ (Finset.Icc 1 L).filter (fun a => Nat.Coprime a m),
          ∑ b ∈ Finset.Icc (L + 1) (X / a), (jacobiSym (b : ℤ) m : ℝ)) / (X : ℝ) - mainTerm X =
        ((∑ b ∈ Finset.Icc 1 L, (jacobiSym (b : ℤ) m : ℝ) *
            (((Finset.Icc 1 (X / b)).filter (fun a => Nat.Coprime a m)).card : ℝ) -
          (X : ℝ) * mainTerm X) +
        ∑ a ∈ (Finset.Icc 1 L).filter (fun a => Nat.Coprime a m),
          ∑ b ∈ Finset.Icc (L + 1) (X / a), (jacobiSym (b : ℤ) m : ℝ)) / (X : ℝ) := by
      field_simp [hX_pos.ne']; ring
    rw [hrew_div, abs_div, abs_of_pos hX_pos]
    refine div_le_div_of_nonneg_right ?_ hX_pos.le
    calc
      |_ + _| ≤ ((m : ℝ) + 1) * (L : ℝ) + 2 * (m : ℝ) * (L : ℝ) :=
            (abs_add_le _ _).trans (add_le_add hlow_err hhi_err)
      _ = (3 * (m : ℝ) + 1) * (L : ℝ) := by ring
      _ ≤ (3 * (m : ℝ) + 2) * (Real.sqrt X + 1) := by nlinarith
  · -- `(3*m + 2) * (√X + 1) / X → 0`
    have h1 : Tendsto (fun X : ℕ => (Real.sqrt X + 1) / (X : ℝ)) atTop (𝓝 0) := by
      have hsq : Tendsto (fun X : ℕ => (Real.sqrt X)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
      have hinv : Tendsto (fun X : ℕ => ((X : ℝ))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      have hsum := hsq.add hinv
      rw [add_zero] at hsum
      refine hsum.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with X hX
      have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX
      have hsq_pos : 0 < Real.sqrt X := Real.sqrt_pos.mpr hX_pos
      have hmul : Real.sqrt X * Real.sqrt X = (X : ℝ) := Real.mul_self_sqrt hX_pos.le
      field_simp [hX_pos.ne', hsq_pos.ne']
      linarith
    simpa [mul_div_assoc] using h1.const_mul (3 * (m : ℝ) + 2)

/-- Bounding-box upper bound on integer points in `{f(x, y) ≤ X}` for a reduced form `f` of
discriminant `-m`. -/
private lemma sum_formRepCount_le_box {m : ℕ} (hm : 0 < m) {f : ℕ × ℤ × ℕ}
    (hf : IsReducedForm m f) (X : ℕ) (hX : 1 ≤ X) :
    ((∑ k ∈ Finset.Icc 1 X, formRepCount f k : ℕ) : ℝ) ≤
      (4 * Real.sqrt ((f.1 : ℝ) * (X : ℝ) / (m : ℝ)) + 1) *
      (2 * Real.sqrt ((X : ℝ) / (f.1 : ℝ)) + 1) := by
  rcases hf with ⟨ha, hac, hb, hdisc⟩
  -- Disjoint union over `k ∈ [1, X]` sits inside `{(x, y) | 1 ≤ evalForm f x y ≤ X}`.
  let B := Finset.Icc (-(2 * (X : ℤ))) (2 * (X : ℤ)) ×ˢ Finset.Icc (-(2 * (X : ℤ))) (2 * (X : ℤ))
  let S := B.filter fun p : ℤ × ℤ => 1 ≤ evalForm f p.1 p.2 ∧ evalForm f p.1 p.2 ≤ (X : ℤ)
  have hsum_le_S : ∑ k ∈ Finset.Icc 1 X, formRepCount f k ≤ S.card := by
    have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 X : Set ℕ) (fun k =>
        (Finset.Icc (-(2 * (k : ℤ))) (2 * (k : ℤ)) ×ˢ Finset.Icc (-(2 * (k : ℤ))) (2 * (k : ℤ))).filter
          fun p : ℤ × ℤ => evalForm f p.1 p.2 = (k : ℤ)) := by
      intro k₁ _ k₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro p hp1 hp2
      have e1 := (Finset.mem_filter.mp hp1).2
      have e2 := (Finset.mem_filter.mp hp2).2
      exact hne (by exact_mod_cast e1.symm.trans e2)
    unfold formRepCount
    rw [← Finset.card_biUnion hdisj]
    refine Finset.card_le_card fun p hp => ?_
    obtain ⟨k, hk, hpk⟩ := Finset.mem_biUnion.mp hp
    have hk1 := (Finset.mem_Icc.mp hk).1
    have hkX := (Finset.mem_Icc.mp hk).2
    have hbox := Finset.mem_product.mp (Finset.mem_filter.mp hpk).1
    have heq := (Finset.mem_filter.mp hpk).2
    have hx := Finset.mem_Icc.mp hbox.1
    have hy := Finset.mem_Icc.mp hbox.2
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
    exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by omega, by omega⟩
  -- Bound `S.card` by fibers over `y`!
  let Ly : ℕ := Nat.floor (2 * Real.sqrt ((f.1 : ℝ) * (X : ℝ) / (m : ℝ)))
  let Yset := Finset.Icc (-(Ly : ℤ)) (Ly : ℤ)
  have hY_card : (Yset.card : ℝ) ≤ 4 * Real.sqrt ((f.1 : ℝ) * (X : ℝ) / (m : ℝ)) + 1 := by
    have hc : Yset.card = 2 * Ly + 1 := by
      simp only [Yset, Int.card_Icc]; omega
    rw [hc]; push_cast
    have hfl : (Ly : ℝ) ≤ 2 * Real.sqrt ((f.1 : ℝ) * (X : ℝ) / (m : ℝ)) :=
      Nat.floor_le (by positivity)
    linarith
  have hS_le : (S.card : ℝ) ≤ (Yset.card : ℝ) * (2 * Real.sqrt ((X : ℝ) / (f.1 : ℝ)) + 1) := by
    have hsub : S.card ≤ ∑ y ∈ Yset, (S.filter fun p => p.2 = y).card := by
      rw [← Finset.card_biUnion]
      · refine Finset.card_le_card fun p hp => ?_
        have hle := (Finset.mem_filter.mp hp).2.2
        have hid : 4 * (f.1 : ℤ) * evalForm f p.1 p.2 =
            (2 * (f.1 : ℤ) * p.1 + f.2.1 * p.2) ^ 2 + (m : ℤ) * p.2 ^ 2 := by
          unfold evalForm; linear_combination p.2 ^ 2 * hdisc
        have hmy : (m : ℝ) * (p.2 : ℝ) ^ 2 ≤ 4 * (f.1 : ℝ) * (X : ℝ) := by
          have : (m : ℤ) * p.2 ^ 2 ≤ 4 * (f.1 : ℤ) * (X : ℤ) := by
            nlinarith [sq_nonneg (2 * (f.1 : ℤ) * p.1 + f.2.1 * p.2)]
          exact_mod_cast this
        have hy_abs : |(p.2 : ℝ)| ≤ 2 * Real.sqrt ((f.1 : ℝ) * (X : ℝ) / (m : ℝ)) := by
          have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
          have hdiv : (p.2 : ℝ) ^ 2 ≤ 4 * (f.1 : ℝ) * (X : ℝ) / (m : ℝ) :=
            (le_div_iff₀ hmR).mpr (by linarith)
          have hsq : |(p.2 : ℝ)| ^ 2 ≤ (2 * Real.sqrt ((f.1 : ℝ) * (X : ℝ) / (m : ℝ))) ^ 2 := by
            rw [sq_abs, mul_pow, Real.sq_sqrt (by positivity)]
            have : (2 : ℝ) ^ 2 * ((f.1 : ℝ) * (X : ℝ) / (m : ℝ)) = 4 * (f.1 : ℝ) * (X : ℝ) / (m : ℝ) := by ring
            linarith
          nlinarith [abs_nonneg (p.2 : ℝ), Real.sqrt_nonneg ((f.1 : ℝ) * (X : ℝ) / (m : ℝ))]
        have hy_nat : p.2.natAbs ≤ Ly := by
          refine Nat.le_floor ?_
          have hnat : (p.2.natAbs : ℝ) = |(p.2 : ℝ)| := by
            rcases Int.natAbs_eq p.2 with h | h
            · conv_rhs => rw [h]
              rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
            · conv_rhs => rw [h]
              rw [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
          rw [hnat]; exact hy_abs
        have hy_mem : p.2 ∈ Yset := by
          rw [Finset.mem_Icc]; omega
        exact Finset.mem_biUnion.mpr ⟨p.2, hy_mem, Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
      · intro y₁ _ y₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]; intro p h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hfib : ∀ y ∈ Yset, ((S.filter fun p => p.2 = y).card : ℝ) ≤
        2 * Real.sqrt ((X : ℝ) / (f.1 : ℝ)) + 1 := by
      intro y _
      let Fx := (S.filter fun p => p.2 = y).image Prod.fst
      have hcard_eq : (S.filter fun p => p.2 = y).card = Fx.card := by
        symm
        refine Finset.card_image_of_injOn fun p₁ hp₁ p₂ hp₂ heq => ?_
        exact Prod.ext heq ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm)
      rw [hcard_eq]
      by_cases hempty : Fx = ∅
      · rw [hempty]; simp; positivity
      · obtain ⟨x₀, hx₀⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
        have hmin_exists : Fx.Nonempty := ⟨x₀, hx₀⟩
        let xMin := Fx.min' hmin_exists
        let xMax := Fx.max' hmin_exists
        have hsub_Icc : Fx ⊆ Finset.Icc xMin xMax := fun x hx =>
          Finset.mem_Icc.mpr ⟨Finset.min'_le _ _ hx, Finset.le_max' _ _ hx⟩
        have hbound_x : ∀ x ∈ Fx, |(2 * (f.1 : ℝ) * (x : ℝ) + (f.2.1 : ℝ) * (y : ℝ))| ≤
            2 * Real.sqrt ((f.1 : ℝ) * (X : ℝ)) := by
          intro x hx
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
          have hpS := (Finset.mem_filter.mp hp).1
          have hpy := (Finset.mem_filter.mp hp).2
          subst hpy
          have hle := (Finset.mem_filter.mp hpS).2.2
          have hid : 4 * (f.1 : ℤ) * evalForm f p.1 p.2 =
              (2 * (f.1 : ℤ) * p.1 + f.2.1 * p.2) ^ 2 + (m : ℤ) * p.2 ^ 2 := by
            unfold evalForm; linear_combination p.2 ^ 2 * hdisc
          have hsqZ : (2 * (f.1 : ℤ) * p.1 + f.2.1 * p.2) ^ 2 ≤ 4 * (f.1 : ℤ) * (X : ℤ) := by
            nlinarith [sq_nonneg p.2]
          have hsqR0 : (2 * (f.1 : ℝ) * (p.1 : ℝ) + (f.2.1 : ℝ) * (p.2 : ℝ)) ^ 2 ≤
              4 * (f.1 : ℝ) * (X : ℝ) := by exact_mod_cast hsqZ
          have hsqR : |(2 * (f.1 : ℝ) * (p.1 : ℝ) + (f.2.1 : ℝ) * (p.2 : ℝ))| ^ 2 ≤
              (2 * Real.sqrt ((f.1 : ℝ) * (X : ℝ))) ^ 2 := by
            rw [sq_abs, mul_pow, Real.sq_sqrt (by positivity)]; linarith
          nlinarith [abs_nonneg (2 * (f.1 : ℝ) * (p.1 : ℝ) + (f.2.1 : ℝ) * (p.2 : ℝ)),
            Real.sqrt_nonneg ((f.1 : ℝ) * (X : ℝ))]
        have hmin_b := hbound_x xMin (Finset.min'_mem _ _)
        have hmax_b := hbound_x xMax (Finset.max'_mem _ _)
        have hdiff_2a : 2 * (f.1 : ℝ) * ((xMax : ℝ) - (xMin : ℝ)) ≤
            4 * Real.sqrt ((f.1 : ℝ) * (X : ℝ)) := by
          have := (abs_le.mp hmax_b).2
          have := (abs_le.mp hmin_b).1
          linarith
        have hdiff : (xMax : ℝ) - (xMin : ℝ) ≤ 2 * Real.sqrt ((X : ℝ) / (f.1 : ℝ)) := by
          have haR : (0 : ℝ) < (f.1 : ℝ) := Nat.cast_pos.mpr ha
          have hsq_eq : Real.sqrt ((f.1 : ℝ) * (X : ℝ)) / (f.1 : ℝ) = Real.sqrt ((X : ℝ) / (f.1 : ℝ)) := by
            rw [Real.sqrt_mul haR.le, Real.sqrt_div (Nat.cast_nonneg X)]
            have hsqa : Real.sqrt (f.1 : ℝ) * Real.sqrt (f.1 : ℝ) = (f.1 : ℝ) :=
              Real.mul_self_sqrt haR.le
            have hsqa_ne : Real.sqrt (f.1 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr haR).ne'
            field_simp [haR.ne', hsqa_ne]
            linarith
          rw [← hsq_eq]
          have : 2 * (f.1 : ℝ) * ((xMax : ℝ) - (xMin : ℝ)) ≤ 2 * (f.1 : ℝ) * (2 * (Real.sqrt ((f.1 : ℝ) * (X : ℝ)) / (f.1 : ℝ))) := by
            field_simp [haR.ne']; linarith
          nlinarith
        have hcard_le : (Fx.card : ℝ) ≤ ((xMax - xMin + 1 : ℤ) : ℝ) := by
          have h1 : Fx.card ≤ (Finset.Icc xMin xMax).card := Finset.card_le_card hsub_Icc
          have h2 : ((Finset.Icc xMin xMax).card : ℤ) = xMax - xMin + 1 := by
            have hle' : xMin ≤ xMax := Finset.min'_le _ _ (Finset.max'_mem _ _)
            rw [Int.card_Icc]; omega
          have h3 : (Fx.card : ℤ) ≤ xMax - xMin + 1 := by omega
          exact_mod_cast h3
        push_cast at hcard_le
        linarith
    calc
      (S.card : ℝ) ≤ ∑ y ∈ Yset, ((S.filter fun p => p.2 = y).card : ℝ) := by
            exact_mod_cast hsub
      _ ≤ ∑ _y ∈ Yset, (2 * Real.sqrt ((X : ℝ) / (f.1 : ℝ)) + 1) := Finset.sum_le_sum hfib
      _ = (Yset.card : ℝ) * (2 * Real.sqrt ((X : ℝ) / (f.1 : ℝ)) + 1) := by simp; ring
  calc
    ((∑ k ∈ Finset.Icc 1 X, formRepCount f k : ℕ) : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hsum_le_S
    _ ≤ (Yset.card : ℝ) * (2 * Real.sqrt ((X : ℝ) / (f.1 : ℝ)) + 1) := hS_le
    _ ≤ (4 * Real.sqrt ((f.1 : ℝ) * (X : ℝ) / (m : ℝ)) + 1) *
          (2 * Real.sqrt ((X : ℝ) / (f.1 : ℝ)) + 1) :=
          mul_le_mul_of_nonneg_right hY_card (by positivity)

/-- **Main Lower Bound on Genus-0 Reduced Forms:**
For any square-free `m > 3` with `m ≡ 3 (mod 8)`,
`|(genusZeroFinset m)| ≥ (1/4) * (φ(m)/m) * (√m / 2^ω(m)) * L(1, χ_m).re`. -/
theorem card_genusZeroFinset_ge {m : ℕ} [NeZero m] (hm3 : 3 < m) (hm8 : m % 8 = 3)
    (hsf : Squarefree m) :
    (1 / 4 : ℝ) * ((m.totient : ℝ) / (m : ℝ)) *
      (Real.sqrt m / (2 : ℝ) ^ m.primeFactors.card) *
      (DirichletCharacter.LFunction (jacobiChar m (Nat.odd_iff.mpr (by omega))) 1).re ≤
      ((genusZeroFinset m).card : ℝ) := by
  classical
  have hm_odd : Odd m := Nat.odd_iff.mpr (by omega)
  have hm_pos : 0 < m := by omega
  have hm1 : 1 < m := by omega
  -- Step 1: Pointwise inequality for every `X ≥ 1`:
  -- `(1 / 2^ω(m)) * ∑_{d ∣ m} J(-2|d) * ∑_{k ≤ X, gcd(k,m)=1} J(k|d) * r(k) ≤ ∑_{f ∈ genusZeroFinset m} ∑_{k ≤ X} formRepCount f k`
  let r : ℕ → ℤ := fun k => ∑ e ∈ k.divisors, jacobiSym (e : ℤ) m
  let indG0 : ℕ → ℤ := fun k => ∏ p ∈ m.primeFactors, (1 + jacobiSym (-2 * (k : ℤ)) p)
  have hpoint : ∀ X : ℕ, 1 ≤ X →
      ((∑ k ∈ (Finset.Icc 1 X).filter (fun k => Nat.Coprime k m), indG0 k * r k : ℤ) : ℝ) /
        ((2 : ℝ) ^ m.primeFactors.card) ≤
      ∑ f ∈ genusZeroFinset m, ((∑ k ∈ Finset.Icc 1 X, formRepCount f k : ℕ) : ℝ) := by
    intro X hX
    have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ m.primeFactors.card := by positivity
    rw [div_le_iff₀ h2pow_pos]
    have hRHS_eq : (∑ f ∈ genusZeroFinset m, ((∑ k ∈ Finset.Icc 1 X, formRepCount f k : ℕ) : ℝ)) *
        (2 : ℝ) ^ m.primeFactors.card =
        ((∑ k ∈ Finset.Icc 1 X, (2 ^ m.primeFactors.card : ℤ) *
            ∑ f ∈ genusZeroFinset m, (formRepCount f k : ℤ) : ℤ) : ℝ) := by
      push_cast
      rw [Finset.sum_comm (s := genusZeroFinset m), Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hRHS_eq]
    suffices hZ : ∑ k ∈ (Finset.Icc 1 X).filter (fun k => Nat.Coprime k m), indG0 k * r k ≤
        ∑ k ∈ Finset.Icc 1 X, (2 ^ m.primeFactors.card : ℤ) *
          ∑ f ∈ genusZeroFinset m, (formRepCount f k : ℤ) by
      exact_mod_cast hZ
    calc
      ∑ k ∈ (Finset.Icc 1 X).filter (fun k => Nat.Coprime k m), indG0 k * r k
          ≤ ∑ k ∈ (Finset.Icc 1 X).filter (fun k => Nat.Coprime k m),
              (2 ^ m.primeFactors.card : ℤ) * ∑ f ∈ genusZeroFinset m, (formRepCount f k : ℤ) := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hk1 : 1 ≤ k := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
            have hcop : Nat.Coprime k m := (Finset.mem_filter.mp hk).2
            by_cases hall : ∀ p ∈ m.primeFactors, jacobiSym (-2 * (k : ℤ)) p = 1
            · -- Then `indG0 k = 2^ω(m)`, AND every reduced form representing `k` lies in `genusZeroFinset m`!
              have hind : indG0 k = (2 ^ m.primeFactors.card : ℤ) := by
                dsimp only [indG0]
                have h2 : ∀ p ∈ m.primeFactors, 1 + jacobiSym (-2 * (k : ℤ)) p = 2 := fun p hp => by
                  rw [hall p hp]; norm_num
                rw [Finset.prod_congr rfl h2, Finset.prod_const]
              rw [hind]
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              have hred_ge : r k ≤ ∑ f ∈ reducedFormsFinset m, (formRepCount f k : ℤ) := by
                have h1 := sum_formRepCount_ge (m := m) (k := k) hm_pos hk1
                have h2 := sum_sqRoots4_eq_divisor_sum hm8 hk1 hcop
                dsimp only [r]; rw [← h2]; exact_mod_cast h1
              have hsub_eq : ∑ f ∈ reducedFormsFinset m, (formRepCount f k : ℤ) =
                  ∑ f ∈ genusZeroFinset m, (formRepCount f k : ℤ) := by
                symm
                refine Finset.sum_subset (fun f hf => mem_reducedFormsFinset.mpr (mem_genusZeroFinset.mp hf).1)
                  fun f hf hng => ?_
                -- If `formRepCount f k ≠ 0`, `f` represents `k`, so `f ∈ genusZeroFinset m`, contradiction!
                suffices h0 : formRepCount f k = 0 by simp [h0]
                by_contra hne0
                have hne : ((Finset.Icc (-(2 * (k : ℤ))) (2 * (k : ℤ)) ×ˢ
                    Finset.Icc (-(2 * (k : ℤ))) (2 * (k : ℤ))).filter
                    fun p : ℤ × ℤ => evalForm f p.1 p.2 = (k : ℤ)).Nonempty :=
                  Finset.card_pos.mp (Nat.pos_of_ne_zero hne0)
                obtain ⟨⟨x, y⟩, hxy⟩ := hne
                have heval : evalForm f x y = (k : ℤ) := (Finset.mem_filter.mp hxy).2
                exact hng (mem_genusZeroFinset.mpr (inGenusZero_of_rep_sq hm_odd hsf hcop hall
                  (mem_reducedFormsFinset.mp hf) heval))
              rw [← hsub_eq]; exact hred_ge
            · -- Some prime `p ∣ m` has `J(-2k | p) = -1`, so `indG0 k = 0`!
              push Not at hall
              obtain ⟨p, hp, hne1⟩ := hall
              have hp_prime := Nat.prime_of_mem_primeFactors hp
              have hp_dvd := Nat.dvd_of_mem_primeFactors hp
              have hcop_2kp : Int.gcd (-2 * (k : ℤ)) p = 1 := by
                have hp_odd : Odd p := by
                  rw [Nat.odd_iff]; by_contra h
                  have : 2 ∣ m := (show 2 ∣ p by omega).trans hp_dvd
                  omega
                have h1 : Nat.Coprime (2 * k) p :=
                  (Nat.coprime_two_left.mpr hp_odd).mul_left (hcop.coprime_dvd_right hp_dvd)
                have h3 : (-2 * (k : ℤ)) = -((2 * k : ℕ) : ℤ) := by push_cast; ring
                rw [h3]
                simp only [Int.gcd, Int.natAbs_neg, Int.natAbs_natCast]
                exact h1
              have hneg1 : jacobiSym (-2 * (k : ℤ)) p = -1 :=
                (jacobiSym.eq_one_or_neg_one hcop_2kp).resolve_left hne1
              have hind0 : indG0 k = 0 := by
                dsimp only [indG0]
                exact Finset.prod_eq_zero hp (by rw [hneg1]; norm_num)
              rw [hind0, zero_mul]
              exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _)
      _ ≤ ∑ k ∈ Finset.Icc 1 X, (2 ^ m.primeFactors.card : ℤ) *
            ∑ f ∈ genusZeroFinset m, (formRepCount f k : ℤ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
            mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _)
  -- Step 2: Expand `indG0 k` using `prod_one_add_jacobi` and take `X → ∞` on both sides!
  have hLHS_tend : Tendsto (fun X : ℕ =>
      ((∑ k ∈ (Finset.Icc 1 X).filter (fun k => Nat.Coprime k m), indG0 k * r k : ℤ) : ℝ) /
        ((2 : ℝ) ^ m.primeFactors.card * (X : ℝ)))
      atTop (𝓝 ((2 / (2 : ℝ) ^ m.primeFactors.card) *
        (((m.totient : ℝ) / (m : ℝ)) *
          (DirichletCharacter.LFunction (jacobiChar m hm_odd) 1).re))) := by
    -- Rewrite numerator as `∑_{d ∣ m} J(-2 | d) * (∑_{k ≤ X, gcd(k,m)=1} J(k | d) * r(k))`.
    have hexp : ∀ X : ℕ,
        ((∑ k ∈ (Finset.Icc 1 X).filter (fun k => Nat.Coprime k m), indG0 k * r k : ℤ) : ℝ) /
          ((2 : ℝ) ^ m.primeFactors.card * (X : ℝ)) =
        (1 / (2 : ℝ) ^ m.primeFactors.card) *
          ∑ d ∈ m.divisors, (jacobiSym (-2 : ℤ) d : ℝ) *
            (((∑ k ∈ (Finset.Icc 1 X).filter (fun k => Nat.Coprime k m),
                jacobiSym (k : ℤ) d * r k : ℤ) : ℝ) / (X : ℝ)) := by
      intro X
      have hZ : ∑ k ∈ (Finset.Icc 1 X).filter (fun k => Nat.Coprime k m), indG0 k * r k =
          ∑ d ∈ m.divisors, jacobiSym (-2 : ℤ) d *
            ∑ k ∈ (Finset.Icc 1 X).filter (fun k => Nat.Coprime k m), jacobiSym (k : ℤ) d * r k := by
        have h1 : ∀ k ∈ (Finset.Icc 1 X).filter (fun k => Nat.Coprime k m),
            indG0 k * r k = ∑ d ∈ m.divisors, jacobiSym (-2 : ℤ) d * (jacobiSym (k : ℤ) d * r k) := by
          intro k _
          rw [show indG0 k = ∑ d ∈ m.divisors, jacobiSym (-2 * (k : ℤ)) d from
            prod_one_add_jacobi hsf (-2 * (k : ℤ)), Finset.sum_mul]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [jacobiSym.mul_left, mul_assoc]
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ => by rw [Finset.mul_sum]
      rw [hZ, Int.cast_sum, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun d _ => by push_cast; ring
    simp_rw [hexp]
    -- Show limit of each `d ∈ m.divisors` term:
    -- `d = 1` and `d = m` both tend to `(φ(m)/m) * L(1, χ_m).re`; all other `d` tend to `0`!
    have hterm_tend : ∀ d ∈ m.divisors,
        Tendsto (fun X : ℕ => (jacobiSym (-2 : ℤ) d : ℝ) *
          (((∑ k ∈ (Finset.Icc 1 X).filter (fun k => Nat.Coprime k m),
              jacobiSym (k : ℤ) d * r k : ℤ) : ℝ) / (X : ℝ)))
          atTop (𝓝 (if d = 1 ∨ d = m then
            ((m.totient : ℝ) / (m : ℝ)) *
              (DirichletCharacter.LFunction (jacobiChar m hm_odd) 1).re else 0)) := by
      intro d hd
      have hdm : d ∣ m := Nat.dvd_of_mem_divisors hd
      by_cases hd1 : d = 1
      · subst hd1
        simp only [true_or, ↓reduceIte, jacobiSym.one_right, Int.cast_one, one_mul]
        exact tendsto_principal_hyperbola hm_odd hsf hm1
      · by_cases hdm_eq : d = m
        · subst d
          simp only [or_true, ↓reduceIte]
          have hJneg2 : jacobiSym (-2 : ℤ) m = 1 := by
            have hm2 : m % 2 = 1 := by omega
            have hm4 : m % 4 = 3 := by omega
            rw [jacobiSym.neg 2 hm_odd, jacobiSym.at_two hm_odd,
              ZMod.χ₄_nat_eq_if_mod_four, ZMod.χ₈_nat_eq_if_mod_eight]
            simp [hm2, hm4, hm8]
          simp only [hJneg2, Int.cast_one, one_mul]
          -- Show `J(k | m) * r k = r k` for `Nat.Coprime k m` via involution `e ↦ k / e` on `k.divisors`!
          have hinv : ∀ k : ℕ, Nat.Coprime k m → jacobiSym (k : ℤ) m * r k = r k := by
            intro k hcop
            dsimp only [r]
            rw [Finset.mul_sum]
            refine Finset.sum_bij (fun e _ => k / e) ?_ ?_ ?_ ?_
            · intro e he
              rw [Nat.mem_divisors] at he ⊢
              exact ⟨Nat.div_dvd_of_dvd he.1, he.2⟩
            · intro e₁ he₁ e₂ he₂ heq
              have h1 := (Nat.mem_divisors.mp he₁).1
              have h2 := (Nat.mem_divisors.mp he₂).1
              have hk0 : k ≠ 0 := (Nat.mem_divisors.mp he₁).2
              have hq1 : 0 < k / e₁ := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) h1)
                (Nat.pos_of_mem_divisors he₁)
              have hmul : (k / e₁) * e₁ = (k / e₁) * e₂ := by
                rw [Nat.div_mul_cancel h1, heq, Nat.div_mul_cancel h2]
              exact Nat.eq_of_mul_eq_mul_left hq1 hmul
            · intro e he
              rw [Nat.mem_divisors] at he
              refine ⟨k / e, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd he.1, he.2⟩,
                Nat.div_div_self he.1 he.2⟩
            · intro e he
              have hed : e ∣ k := (Nat.mem_divisors.mp he).1
              have hcop_em : Int.gcd (e : ℤ) m = 1 := by
                simpa [Int.gcd_natCast_natCast] using hcop.coprime_dvd_left hed
              have hke : (k : ℤ) = ((k / e : ℕ) : ℤ) * (e : ℤ) := by
                exact_mod_cast (Nat.div_mul_cancel hed).symm
              rw [hke, jacobiSym.mul_left, mul_assoc, ← sq, jacobiSym.sq_one hcop_em, mul_one]
          refine (tendsto_principal_hyperbola hm_odd hsf hm1).congr fun X => ?_
          congr 2
          exact_mod_cast (Finset.sum_congr rfl fun k hk => hinv k (Finset.mem_filter.mp hk).2).symm
        · -- `1 < d < m`: apply `abs_sum_conv_nonprincipal_le`!
          rw [if_neg (by tauto)]
          have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
          have hd_gt1 : 1 < d := by omega
          have hd_odd : Odd d := by
            rw [Nat.odd_iff]; by_contra h
            have : 2 ∣ m := (show 2 ∣ d by omega).trans hdm; omega
          have hd_sf : Squarefree d := hsf.squarefree_of_dvd hdm
          have : NeZero d := ⟨hd_pos.ne'⟩
          let q := m / d
          have hmq : m = d * q := (Nat.mul_div_cancel' hdm).symm
          have hq_pos : 0 < q := Nat.pos_of_ne_zero fun h0 => by
            rw [h0, mul_zero] at hmq; exact NeZero.ne m hmq
          have hq_gt1 : 1 < q := by
            by_contra h
            have hq1 : q = 1 := by omega
            rw [hq1, mul_one] at hmq
            exact hdm_eq hmq.symm
          have hq_odd : Odd q := by
            by_contra h
            have h2q : 2 ∣ q := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp h)
            have h2m : 2 ∣ m := h2q.trans (by rw [hmq]; exact dvd_mul_left q d)
            exact (Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr h2m)) hm_odd
          have hq_sf : Squarefree q := hsf.squarefree_of_dvd (by rw [hmq]; exact dvd_mul_left q d)
          have : NeZero q := ⟨hq_pos.ne'⟩
          -- Define two nontrivial Dirichlet characters mod `m`:
          -- `ψ₁ = changeLevel hdm (jacobiChar d)`, `ψ₂ = changeLevel (q ∣ m) (jacobiChar q)`!
          let ψ₁ : DirichletCharacter ℂ m := DirichletCharacter.changeLevel hdm (jacobiChar d hd_odd)
          let ψ₂ : DirichletCharacter ℂ m := DirichletCharacter.changeLevel
            (by rw [hmq]; exact dvd_mul_left q d) (jacobiChar q hq_odd)
          have hψ₁_ne : ψ₁ ≠ 1 := by
            intro h
            exact jacobiChar_ne_one hd_odd hd_sf hd_gt1 ((DirichletCharacter.changeLevel_eq_one_iff hdm).mp h)
          have hψ₂_ne : ψ₂ ≠ 1 := by
            intro h
            exact jacobiChar_ne_one hq_odd hq_sf hq_gt1
              ((DirichletCharacter.changeLevel_eq_one_iff (by rw [hmq]; exact dvd_mul_left q d)).mp h)
          have hψ₁_val : ∀ a : ℕ, ψ₁ a = if Nat.Coprime a m then (jacobiSym (a : ℤ) d : ℂ) else 0 := by
            intro a
            split_ifs with ha
            · have hisc := Nat.isCoprime_iff_coprime.mpr ha
              simpa [ψ₁, jacobiChar_apply_nat] using
                DirichletCharacter.changeLevel_eq_cast_of_dvd' (jacobiChar d hd_odd) hdm hisc
            · exact MulChar.map_nonunit ψ₁ ((ZMod.isUnit_iff_coprime a m).not.mpr ha)
          have hψ₂_val : ∀ b : ℕ, ψ₂ b = if Nat.Coprime b m then (jacobiSym (b : ℤ) q : ℂ) else 0 := by
            intro b
            split_ifs with hb
            · have hisc := Nat.isCoprime_iff_coprime.mpr hb
              simpa [ψ₂, jacobiChar_apply_nat] using
                DirichletCharacter.changeLevel_eq_cast_of_dvd' (jacobiChar q hq_odd)
                  (by rw [hmq]; exact dvd_mul_left q d) hisc
            · exact MulChar.map_nonunit ψ₂ ((ZMod.isUnit_iff_coprime b m).not.mpr hb)
          have hsum_eq : ∀ X : ℕ,
              (((∑ k ∈ (Finset.Icc 1 X).filter (fun k => Nat.Coprime k m),
                  jacobiSym (k : ℤ) d * r k : ℤ) : ℝ) : ℂ) =
              ∑ k ∈ Finset.Icc 1 X, ∑ e ∈ k.divisors, ψ₁ (k / e) * ψ₂ e := by
            intro X
            rw [Complex.ofReal_intCast, Int.cast_sum]
            have hfilt : ∑ k ∈ Finset.Icc 1 X, ∑ e ∈ k.divisors, ψ₁ (k / e) * ψ₂ e =
                ∑ k ∈ (Finset.Icc 1 X).filter (fun k => Nat.Coprime k m),
                  ∑ e ∈ k.divisors, ψ₁ (k / e) * ψ₂ e := by
              symm
              refine Finset.sum_subset (Finset.filter_subset _ _) fun k hk hnk => ?_
              have hnc : ¬ Nat.Coprime k m := fun hc => hnk (Finset.mem_filter.mpr ⟨hk, hc⟩)
              refine Finset.sum_eq_zero fun e he => ?_
              have hed : e ∣ k := (Nat.mem_divisors.mp he).1
              have hnot : ¬ Nat.Coprime (k / e) m ∨ ¬ Nat.Coprime e m := by
                by_contra h; push Not at h
                exact hnc (by rw [← Nat.div_mul_cancel hed]; exact h.1.mul_left h.2)
              rcases hnot with h1' | h2'
              · rw [hψ₁_val, if_neg h1', zero_mul]
              · rw [hψ₂_val, if_neg h2', mul_zero]
            rw [hfilt]
            refine Finset.sum_congr rfl fun k hk => ?_
            have hcop := (Finset.mem_filter.mp hk).2
            dsimp only [r]
            rw [Finset.mul_sum, Int.cast_sum]
            refine Finset.sum_congr rfl fun e he => ?_
            have hed : e ∣ k := (Nat.mem_divisors.mp he).1
            have hc1 : Nat.Coprime (k / e) m := hcop.coprime_dvd_left (Nat.div_dvd_of_dvd hed)
            have hc2 : Nat.Coprime e m := hcop.coprime_dvd_left hed
            rw [hψ₁_val, if_pos hc1, hψ₂_val, if_pos hc2, ← Int.cast_mul]
            congr 1
            have hke : (k : ℤ) = ((k / e : ℕ) : ℤ) * (e : ℤ) := by
              exact_mod_cast (Nat.div_mul_cancel hed).symm
            have hcop_ed : Int.gcd (e : ℤ) d = 1 := by
              simpa [Int.gcd_natCast_natCast] using hc2.coprime_dvd_right hdm
            calc
              jacobiSym (k : ℤ) d * jacobiSym (e : ℤ) m
                  = (jacobiSym ((k / e : ℕ) : ℤ) d * jacobiSym (e : ℤ) d) *
                      (jacobiSym (e : ℤ) d * jacobiSym (e : ℤ) q) := by
                    rw [hke, jacobiSym.mul_left, hmq, jacobiSym.mul_right]
              _ = jacobiSym ((k / e : ℕ) : ℤ) d * (jacobiSym (e : ℤ) d ^ 2) * jacobiSym (e : ℤ) q := by ring
              _ = jacobiSym ((k / e : ℕ) : ℤ) d * jacobiSym (e : ℤ) q := by
                    rw [jacobiSym.sq_one hcop_ed, mul_one]
          -- Apply `abs_sum_conv_nonprincipal_le` and squeeze to `0`!
          suffices h0 : Tendsto (fun X : ℕ =>
              (((∑ k ∈ (Finset.Icc 1 X).filter (fun k => Nat.Coprime k m),
                  jacobiSym (k : ℤ) d * r k : ℤ) : ℝ) / (X : ℝ))) atTop (𝓝 0) by
            simpa using h0.const_mul (jacobiSym (-2 : ℤ) d : ℝ)
          refine squeeze_zero_norm' (a := fun X : ℕ => 3 * (m : ℝ) * (Real.sqrt X + 1) / (X : ℝ)) ?_ ?_
          · filter_upwards [Filter.eventually_ge_atTop 1] with X hX
            have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX
            rw [Real.norm_eq_abs, abs_div, abs_of_pos hX_pos]
            refine div_le_div_of_nonneg_right ?_ hX_pos.le
            have hnorm : |((∑ k ∈ (Finset.Icc 1 X).filter (fun k => Nat.Coprime k m),
                jacobiSym (k : ℤ) d * r k : ℤ) : ℝ)| =
                ‖∑ k ∈ Finset.Icc 1 X, ∑ e ∈ k.divisors, ψ₁ (k / e) * ψ₂ e‖ := by
              rw [← hsum_eq X, Complex.norm_real, Real.norm_eq_abs]
            rw [hnorm]
            exact abs_sum_conv_nonprincipal_le hψ₁_ne hψ₂_ne X
          · have h1' : Tendsto (fun X : ℕ => (Real.sqrt X + 1) / (X : ℝ)) atTop (𝓝 0) := by
              have hsq := tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
              have hinv : Tendsto (fun X : ℕ => ((X : ℝ))⁻¹) atTop (𝓝 0) :=
                tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
              have hsum := hsq.add hinv
              rw [add_zero] at hsum
              refine hsum.congr' ?_
              filter_upwards [Filter.eventually_ge_atTop 1] with X hX
              have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX
              have hsq_pos : 0 < Real.sqrt X := Real.sqrt_pos.mpr hX_pos
              have hmul : Real.sqrt X * Real.sqrt X = (X : ℝ) := Real.mul_self_sqrt hX_pos.le
              dsimp only [Function.comp_apply]
              field_simp [hX_pos.ne', hsq_pos.ne']; linarith
            simpa [mul_div_assoc] using h1'.const_mul (3 * (m : ℝ))
    have hsum_tend := tendsto_finsetSum m.divisors hterm_tend
    have hlim_val : ∑ d ∈ m.divisors, (if d = 1 ∨ d = m then
          ((m.totient : ℝ) / (m : ℝ)) *
            (DirichletCharacter.LFunction (jacobiChar m hm_odd) 1).re else 0) =
        2 * (((m.totient : ℝ) / (m : ℝ)) *
          (DirichletCharacter.LFunction (jacobiChar m hm_odd) 1).re) := by
      have h1mem : 1 ∈ m.divisors := Nat.one_mem_divisors.mpr (NeZero.ne m)
      have hmmem : m ∈ m.divisors := Nat.mem_divisors_self m (NeZero.ne m)
      have h1nem : (1 : ℕ) ≠ m := by omega
      have hsub : {1, m} ⊆ m.divisors := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_pair h1nem]; simp; ring
      · intro d _ hnd
        simp only [Finset.mem_insert, Finset.mem_singleton] at hnd
        rw [if_neg hnd]
    rw [hlim_val] at hsum_tend
    have := hsum_tend.const_mul (1 / (2 : ℝ) ^ m.primeFactors.card)
    simpa [mul_assoc, div_eq_mul_inv, mul_left_comm, mul_comm] using this
  -- Step 3: Upper bound limit of RHS / X is `|(genusZeroFinset m)| * (8 / √m)`!
  have hRHS_tend : Tendsto (fun X : ℕ =>
      (∑ f ∈ genusZeroFinset m,
        (4 * Real.sqrt ((f.1 : ℝ) * (X : ℝ) / (m : ℝ)) + 1) *
        (2 * Real.sqrt ((X : ℝ) / (f.1 : ℝ)) + 1)) / (X : ℝ))
      atTop (𝓝 (((genusZeroFinset m).card : ℝ) * (8 / Real.sqrt m))) := by
    have hterm : ∀ f ∈ genusZeroFinset m,
        Tendsto (fun X : ℕ =>
          ((4 * Real.sqrt ((f.1 : ℝ) * (X : ℝ) / (m : ℝ)) + 1) *
           (2 * Real.sqrt ((X : ℝ) / (f.1 : ℝ)) + 1)) / (X : ℝ))
          atTop (𝓝 (8 / Real.sqrt m)) := by
      intro f hf
      have hf' := (mem_genusZeroFinset.mp hf).1
      have ha_pos : (0 : ℝ) < (f.1 : ℝ) := Nat.cast_pos.mpr hf'.1
      have hm_posR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
      have hsq_tend : Tendsto (fun X : ℕ => (Real.sqrt X)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
      have h1 : Tendsto (fun X : ℕ => 4 * Real.sqrt ((f.1 : ℝ) / (m : ℝ)) + (Real.sqrt X)⁻¹)
          atTop (𝓝 (4 * Real.sqrt ((f.1 : ℝ) / (m : ℝ)) + 0)) := tendsto_const_nhds.add hsq_tend
      have h2 : Tendsto (fun X : ℕ => 2 * Real.sqrt ((1 : ℝ) / (f.1 : ℝ)) + (Real.sqrt X)⁻¹)
          atTop (𝓝 (2 * Real.sqrt ((1 : ℝ) / (f.1 : ℝ)) + 0)) := tendsto_const_nhds.add hsq_tend
      have hprod := h1.mul h2
      have hlim_eq : (4 * Real.sqrt ((f.1 : ℝ) / (m : ℝ)) + 0) *
          (2 * Real.sqrt ((1 : ℝ) / (f.1 : ℝ)) + 0) = 8 / Real.sqrt m := by
        rw [add_zero, add_zero]
        calc
          4 * Real.sqrt ((f.1 : ℝ) / (m : ℝ)) * (2 * Real.sqrt (1 / (f.1 : ℝ)))
              = 8 * (Real.sqrt ((f.1 : ℝ) / (m : ℝ)) * Real.sqrt (1 / (f.1 : ℝ))) := by ring
          _ = 8 * Real.sqrt (((f.1 : ℝ) / (m : ℝ)) * (1 / (f.1 : ℝ))) := by
                rw [← Real.sqrt_mul (by positivity)]
          _ = 8 * Real.sqrt (1 / (m : ℝ)) := by congr 2; field_simp [ha_pos.ne']
          _ = 8 / Real.sqrt m := by rw [Real.sqrt_div zero_le_one, Real.sqrt_one]; ring
      rw [hlim_eq] at hprod
      refine hprod.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with X hX
      have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX
      have hsqX : Real.sqrt X * Real.sqrt X = (X : ℝ) := Real.mul_self_sqrt hX_pos.le
      have hsqX_ne : Real.sqrt X ≠ 0 := (Real.sqrt_pos.mpr hX_pos).ne'
      have hs1 : Real.sqrt ((f.1 : ℝ) * (X : ℝ) / (m : ℝ)) =
          Real.sqrt ((f.1 : ℝ) / (m : ℝ)) * Real.sqrt X := by
        rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
      have hs2 : Real.sqrt ((X : ℝ) / (f.1 : ℝ)) = Real.sqrt (1 / (f.1 : ℝ)) * Real.sqrt X := by
        rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
      have hcalc : (4 * Real.sqrt ((f.1 : ℝ) / (m : ℝ)) + (Real.sqrt X)⁻¹) *
          (2 * Real.sqrt (1 / (f.1 : ℝ)) + (Real.sqrt X)⁻¹) =
          ((4 * (Real.sqrt ((f.1 : ℝ) / (m : ℝ)) * Real.sqrt X) + 1) *
           (2 * (Real.sqrt (1 / (f.1 : ℝ)) * Real.sqrt X) + 1)) / (Real.sqrt X * Real.sqrt X) := by
        field_simp [hsqX_ne]
      rw [hcalc, hsqX, ← hs1, ← hs2]
    have hsum := tendsto_finsetSum (genusZeroFinset m) hterm
    simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.sum_div] at hsum
    exact hsum
  -- Step 4: Compare limits via `le_of_tendsto_of_tendsto'`!
  have hcomp : (2 / (2 : ℝ) ^ m.primeFactors.card) *
      (((m.totient : ℝ) / (m : ℝ)) *
        (DirichletCharacter.LFunction (jacobiChar m hm_odd) 1).re) ≤
      ((genusZeroFinset m).card : ℝ) * (8 / Real.sqrt m) := by
    refine le_of_tendsto_of_tendsto hLHS_tend hRHS_tend ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with X hX
    have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX
    have h1 := hpoint X hX
    have h2 : ∑ f ∈ genusZeroFinset m, ((∑ k ∈ Finset.Icc 1 X, formRepCount f k : ℕ) : ℝ) ≤
        ∑ f ∈ genusZeroFinset m,
          (4 * Real.sqrt ((f.1 : ℝ) * (X : ℝ) / (m : ℝ)) + 1) *
          (2 * Real.sqrt ((X : ℝ) / (f.1 : ℝ)) + 1) :=
      Finset.sum_le_sum fun f hf => sum_formRepCount_le_box hm_pos (mem_genusZeroFinset.mp hf).1 X hX
    have h3 : ((∑ k ∈ (Finset.Icc 1 X).filter (fun k => Nat.Coprime k m), indG0 k * r k : ℤ) : ℝ) /
        ((2 : ℝ) ^ m.primeFactors.card * (X : ℝ)) =
        (((∑ k ∈ (Finset.Icc 1 X).filter (fun k => Nat.Coprime k m), indG0 k * r k : ℤ) : ℝ) /
          (2 : ℝ) ^ m.primeFactors.card) / (X : ℝ) := by ring
    rw [h3]
    exact div_le_div_of_nonneg_right (h1.trans h2) hX_pos.le
  -- Rearrange `hcomp` to isolate `(genusZeroFinset m).card`.
  have hsqm : 0 < Real.sqrt m := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm_pos)
  have hmul := mul_le_mul_of_nonneg_right hcomp (div_nonneg hsqm.le (by norm_num : (0 : ℝ) ≤ 8))
  have hR : ((genusZeroFinset m).card : ℝ) * (8 / Real.sqrt m) * (Real.sqrt m / 8) =
      ((genusZeroFinset m).card : ℝ) := by
    field_simp [hsqm.ne']
  rw [hR] at hmul
  have hL : (1 / 4 : ℝ) * ((m.totient : ℝ) / (m : ℝ)) *
      (Real.sqrt m / (2 : ℝ) ^ m.primeFactors.card) *
      (DirichletCharacter.LFunction (jacobiChar m hm_odd) 1).re =
      (2 / (2 : ℝ) ^ m.primeFactors.card) *
      (((m.totient : ℝ) / (m : ℝ)) *
        (DirichletCharacter.LFunction (jacobiChar m hm_odd) 1).re) * (Real.sqrt m / 8) := by
    ring
  rw [hL]
  exact hmul

end OpenProofs.Lib
