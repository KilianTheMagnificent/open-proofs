import FormalConjectures.ErdosProblems.«507»
import OpenProofs.Results.Erdos.P507_erdos_507_variants_upper_trivial

/-!
# `Erdos507.erdos_507.variants.lower_erdos`

Upstream: `Erdos507.erdos_507.variants.lower_erdos` (category research solved), `FormalConjectures/ErdosProblems/507.lean` line 110.
Proof idea: For `n ≥ 3`, Bertrand's postulate gives a prime `p` with `n < p ≤ 2 * n`. Place `n`
points `q k = (k / (2p), (k² mod p) / (2p))` for `k = 0, ..., n - 1` inside the unit closed ball
(`‖q k‖² ≤ 1/4 + 1/4 ≤ 1`). For any three distinct indices `i, j, l`, the scaled area determinant
`D = (j - i)((l² mod p) - (i² mod p)) - (l - i)((j² mod p) - (i² mod p))` is congruent modulo `p`
to the Vandermonde product `(j - i)(l - i)(l - j)`, which is not divisible by `p` since
`0 ≤ i, j, l < p`. Hence `|D| ≥ 1`, so every triangle has area at least
`1 / (8 p²) ≥ 1 / (32 n²)`; in particular `S` is not collinear, giving `α n ≥ 1 / (32 n²)`.
-/

open Asymptotics Filter Topology
open scoped EuclideanGeometry
open Erdos507

namespace OpenProofs.Erdos507

private lemma erdos507_fin3_01 : (0 : Fin 3) ≠ 1 := by decide
private lemma erdos507_fin3_12 : (1 : Fin 3) ≠ 2 := by decide
private lemma erdos507_fin3_02 : (0 : Fin 3) ≠ 2 := by decide

private lemma erdos507_le_minTriangleArea {S : Finset ℝ²} {c : ℝ}
    (hne : ∃ r : Fin 3 → ℝ², Function.Injective r ∧ ∀ t, r t ∈ S)
    (hbound : ∀ a b c' : ℝ², a ∈ S → b ∈ S → c' ∈ S →
      a ≠ b → b ≠ c' → a ≠ c' →
      c ≤ |((b 0 - a 0) * (c' 1 - a 1) - (c' 0 - a 0) * (b 1 - a 1)) / 2|) :
    c ≤ minTriangleArea S :=
  le_csInf
    (let ⟨r, hr_inj, hr_mem⟩ := hne; ⟨_, r, hr_inj, hr_mem, rfl⟩)
    (fun _ ⟨f, hf_inj, hf_mem, hfx⟩ =>
      Eq.mpr
        (congrArg (fun x : ℝ => c ≤ x)
          (hfx.symm.trans
            (congrArg (abs : ℝ → ℝ)
              (OpenProofs.Erdos507.erdos507_triangle_area_formula (f 0) (f 1) (f 2)))))
        (hbound (f 0) (f 1) (f 2) (hf_mem 0) (hf_mem 1) (hf_mem 2)
          (fun h => erdos507_fin3_01 (hf_inj h))
          (fun h => erdos507_fin3_12 (hf_inj h))
          (fun h => erdos507_fin3_02 (hf_inj h))))

private lemma erdos507_alpha_lower {n : ℕ} (hn : 3 ≤ n) :
    1 / (32 * (n : ℝ) ^ 2) ≤ α n := by
  obtain ⟨p, hp, hnp, hp2n⟩ := Nat.exists_prime_lt_and_le_two_mul n (by omega)
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  let q : Fin n → ℝ² := fun k =>
    WithLp.toLp 2 ![((k.1 : ℝ) / (2 * (p : ℝ))), (((k.1 ^ 2 % p : ℕ) : ℝ) / (2 * (p : ℝ)))]
  have hq0 : ∀ k : Fin n, q k 0 = (k.1 : ℝ) / (2 * (p : ℝ)) := fun _ => rfl
  have hq1 : ∀ k : Fin n, q k 1 = ((k.1 ^ 2 % p : ℕ) : ℝ) / (2 * (p : ℝ)) := fun _ => rfl
  have hq_ball : ∀ k : Fin n, q k ∈ Metric.closedBall (0 : ℝ²) 1 := by
    intro k
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖q k‖ ^ 2 ≤ 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, hq0, hq1]
      have h0 : 0 ≤ (k.1 : ℝ) / (2 * (p : ℝ)) := by positivity
      have h0' : (k.1 : ℝ) / (2 * (p : ℝ)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have hk_le : (k.1 : ℝ) ≤ (p : ℝ) := (Nat.cast_le (α := ℝ)).mpr (by omega)
        linarith
      have h1 : 0 ≤ ((k.1 ^ 2 % p : ℕ) : ℝ) / (2 * (p : ℝ)) := by positivity
      have h1' : ((k.1 ^ 2 % p : ℕ) : ℝ) / (2 * (p : ℝ)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have hm_le : ((k.1 ^ 2 % p : ℕ) : ℝ) ≤ (p : ℝ) :=
          (Nat.cast_le (α := ℝ)).mpr (le_of_lt (Nat.mod_lt (k.1 ^ 2) hp.pos))
        linarith
      nlinarith
    nlinarith [norm_nonneg (q k)]
  have hq_inj : Function.Injective q := by
    intro i j hij
    have h0 := congrArg (fun v : ℝ² => v 0) hij
    rw [hq0, hq0] at h0
    have hmul : (i.1 : ℝ) = (j.1 : ℝ) := by
      have := congrArg (fun t : ℝ => t * (2 * (p : ℝ))) h0
      dsimp only at this
      rwa [div_mul_cancel₀ _ (by positivity), div_mul_cancel₀ _ (by positivity)] at this
    exact Fin.ext (Nat.cast_injective hmul)
  have hqmod : ∀ a : ℕ, ((a ^ 2 % p : ℕ) : ℤ) =
      (a : ℤ) ^ 2 - (p : ℤ) * ((a ^ 2 / p : ℕ) : ℤ) := by
    intro a
    have h := Nat.div_add_mod (a ^ 2) p
    have hz : ((p * (a ^ 2 / p) + a ^ 2 % p : ℕ) : ℤ) = ((a ^ 2 : ℕ) : ℤ) :=
      congrArg (fun t : ℕ => (t : ℤ)) h
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow] at hz
    linarith
  have htriple : ∀ i j l : Fin n, i ≠ j → j ≠ l → i ≠ l →
      1 / (32 * (n : ℝ) ^ 2) ≤
        |((q j 0 - q i 0) * (q l 1 - q i 1) - (q l 0 - q i 0) * (q j 1 - q i 1)) / 2| := by
    intro i j l hij hjl hil
    let D : ℤ :=
      ((j.1 : ℤ) - (i.1 : ℤ)) * (((l.1 ^ 2 % p : ℕ) : ℤ) - ((i.1 ^ 2 % p : ℕ) : ℤ)) -
      ((l.1 : ℤ) - (i.1 : ℤ)) * (((j.1 ^ 2 % p : ℕ) : ℤ) - ((i.1 ^ 2 % p : ℕ) : ℤ))
    have harea :
        ((q j 0 - q i 0) * (q l 1 - q i 1) - (q l 0 - q i 0) * (q j 1 - q i 1)) / 2 =
        (D : ℝ) / (8 * (p : ℝ) ^ 2) := by
      rw [hq0, hq0, hq0, hq1, hq1, hq1]
      dsimp only [D]
      simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast]
      field_simp
      ring
    have hD_ne : D ≠ 0 := by
      intro hD0
      let P : ℤ := ((j.1 : ℤ) - (i.1 : ℤ)) * ((l.1 : ℤ) - (i.1 : ℤ)) *
        ((l.1 : ℤ) - (j.1 : ℤ))
      have hpdvd : (p : ℤ) ∣ P := by
        refine ⟨((j.1 : ℤ) - (i.1 : ℤ)) *
            (((l.1 ^ 2 / p : ℕ) : ℤ) - ((i.1 ^ 2 / p : ℕ) : ℤ)) -
          ((l.1 : ℤ) - (i.1 : ℤ)) *
            (((j.1 ^ 2 / p : ℕ) : ℤ) - ((i.1 ^ 2 / p : ℕ) : ℤ)), ?_⟩
        have hdiff : P - D = (p : ℤ) *
            (((j.1 : ℤ) - (i.1 : ℤ)) *
              (((l.1 ^ 2 / p : ℕ) : ℤ) - ((i.1 ^ 2 / p : ℕ) : ℤ)) -
            ((l.1 : ℤ) - (i.1 : ℤ)) *
              (((j.1 ^ 2 / p : ℕ) : ℤ) - ((i.1 ^ 2 / p : ℕ) : ℤ))) := by
          dsimp only [P, D]
          rw [hqmod l.1, hqmod i.1, hqmod j.1]
          ring
        linarith
      have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      have hndvd : ∀ a b : Fin n, a ≠ b → ¬ (p : ℤ) ∣ ((a.1 : ℤ) - (b.1 : ℤ)) := by
        intro a b hab ⟨c, hc⟩
        have hap : (a.1 : ℤ) < (p : ℤ) := (Nat.cast_lt (α := ℤ)).mpr (by omega)
        have hbp : (b.1 : ℤ) < (p : ℤ) := (Nat.cast_lt (α := ℤ)).mpr (by omega)
        rcases lt_or_ge c 0 with hc0 | hc0
        · have hc_le : c ≤ -1 := by omega
          nlinarith [Nat.cast_nonneg (α := ℤ) a.1, Nat.cast_nonneg (α := ℤ) b.1]
        · rcases eq_or_lt_of_le hc0 with rfl | hc1
          · exact hab (Fin.ext (by omega))
          · have hc_ge : 1 ≤ c := by omega
            nlinarith [Nat.cast_nonneg (α := ℤ) a.1, Nat.cast_nonneg (α := ℤ) b.1]
      rcases hp_int.dvd_or_dvd hpdvd with h12 | h3
      · rcases hp_int.dvd_or_dvd h12 with h1 | h2
        · exact hndvd j i hij.symm h1
        · exact hndvd l i hil.symm h2
      · exact hndvd l j hjl.symm h3
    have hD_abs : (1 : ℝ) ≤ |(D : ℝ)| := by
      have h1 : (1 : ℤ) ≤ |D| := Int.one_le_abs hD_ne
      rw [← Int.cast_one (R := ℝ), ← Int.cast_abs]
      exact Int.cast_le.mpr h1
    rw [harea, abs_div, abs_of_pos (show (0 : ℝ) < 8 * (p : ℝ) ^ 2 by positivity)]
    have hp_le : (p : ℝ) ≤ 2 * (n : ℝ) := by
      have h := (Nat.cast_le (α := ℝ)).mpr hp2n
      push_cast at h
      exact h
    have hden : 8 * (p : ℝ) ^ 2 ≤ 32 * (n : ℝ) ^ 2 := by nlinarith
    calc 1 / (32 * (n : ℝ) ^ 2)
        ≤ 1 / (8 * (p : ℝ) ^ 2) :=
          one_div_le_one_div_of_le (by positivity) hden
      _ ≤ |(D : ℝ)| / (8 * (p : ℝ) ^ 2) :=
          div_le_div_of_nonneg_right hD_abs (by positivity)
  let S : Finset ℝ² := Finset.univ.image q
  have hS_card : S.card = n := by
    rw [Finset.card_image_of_injective _ hq_inj, Finset.card_fin]
  have hS_ball : (S : Set ℝ²) ⊆ Metric.closedBall (0 : ℝ²) 1 := by
    intro v hv
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hv) with ⟨k, _, rfl⟩
    exact hq_ball k
  have hS_ncol : ¬ Collinear ℝ (S : Set ℝ²) := by
    intro hcol
    obtain ⟨p₀, v, hv⟩ := (collinear_iff_exists_forall_eq_smul_vadd (S : Set ℝ²)).mp hcol
    let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    let i2 : Fin n := ⟨2, by omega⟩
    obtain ⟨r0, hr0⟩ := hv (q i0)
      (Finset.mem_coe.mpr (Finset.mem_image_of_mem q (Finset.mem_univ i0)))
    obtain ⟨r1, hr1⟩ := hv (q i1)
      (Finset.mem_coe.mpr (Finset.mem_image_of_mem q (Finset.mem_univ i1)))
    obtain ⟨r2, hr2⟩ := hv (q i2)
      (Finset.mem_coe.mpr (Finset.mem_image_of_mem q (Finset.mem_univ i2)))
    have hzero :
        ((q i1 0 - q i0 0) * (q i2 1 - q i0 1) - (q i2 0 - q i0 0) * (q i1 1 - q i0 1)) / 2 = 0 := by
      rw [hr0, hr1, hr2]
      simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have hlb := htriple i0 i1 i2
      (fun h => by have := congrArg (fun x : Fin n => x.1) h; dsimp only [i0, i1] at this; omega)
      (fun h => by have := congrArg (fun x : Fin n => x.1) h; dsimp only [i1, i2] at this; omega)
      (fun h => by have := congrArg (fun x : Fin n => x.1) h; dsimp only [i0, i2] at this; omega)
    rw [hzero, abs_zero] at hlb
    have hpos : (0 : ℝ) < 1 / (32 * (n : ℝ) ^ 2) := by positivity
    linarith
  have hmin_ge : 1 / (32 * (n : ℝ) ^ 2) ≤ minTriangleArea S :=
    erdos507_le_minTriangleArea
      ⟨fun t : Fin 3 => q ⟨t.1, by omega⟩,
        fun s t hst => Fin.ext (by
          have hval := congrArg (fun x : Fin n => x.1) (hq_inj hst)
          dsimp only at hval
          exact hval),
        fun _ => Finset.mem_image_of_mem q (Finset.mem_univ _)⟩
      (fun a b c' ha hb hc hab hbc hac => by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
        obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hc
        exact htriple i j l (fun h => hab (congrArg q h))
          (fun h => hbc (congrArg q h)) (fun h => hac (congrArg q h)))
  have hbdd : BddAbove (minTriangleArea '' { T : Finset ℝ² |
      T.card = n ∧ ↑T ⊆ Metric.closedBall (0 : ℝ²) 1 ∧ ¬ Collinear ℝ (T : Set ℝ²) }) :=
    ⟨4 / ((n - 2 : ℕ) : ℝ), by
      rintro _ ⟨T, ⟨hTcard, hTball, _⟩, rfl⟩
      exact OpenProofs.Erdos507.erdos507_minTriangleArea_le hn hTcard hTball⟩
  exact hmin_ge.trans (le_csSup hbdd ⟨S, ⟨hS_card, hS_ball, hS_ncol⟩, rfl⟩)

theorem erdos_507.variants.lower_erdos : α ≫ (fun n ↦ 1 / (n : ℝ) ^ 2) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨32, Filter.eventually_atTop.mpr ⟨3, fun n hn => ?_⟩⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  have hlow : 1 / (32 * (n : ℝ) ^ 2) ≤ α n := erdos507_alpha_lower hn
  have hpos : (0 : ℝ) ≤ 1 / (32 * (n : ℝ) ^ 2) := by positivity
  rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ) ^ 2),
    abs_of_nonneg (hpos.trans hlow)]
  have heq : 1 / (n : ℝ) ^ 2 = 32 * (1 / (32 * (n : ℝ) ^ 2)) := by
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    field_simp
  linarith

end OpenProofs.Erdos507
