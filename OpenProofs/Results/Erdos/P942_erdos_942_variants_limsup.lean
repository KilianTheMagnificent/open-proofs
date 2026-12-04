import FormalConjectures.ErdosProblems.«942»

/-!
# `Erdos942.erdos_942.variants.limsup`

Upstream: `Erdos942.erdos_942.variants.limsup` (category textbook), `FormalConjectures/ErdosProblems/942.lean` line 51.
Proof idea: Show `∀ M N₀ : ℕ, ∃ n ≥ N₀, M ≤ erdos_942.h n` by simultaneous Dirichlet pigeonhole.
Pick `K = 2 * M` distinct primes `p_0, …, p_{K-1}`, let `Q = (sup p)^2 + 1` (so `1 / Q < β_j := 1 / √(p_j^3)`
for every `j`), and map `t ∈ {0, …, Q^K}` to `j ↦ ⌊Int.fract ((N₀ + 1) * t * β_j) * Q⌋₊ ∈ Fin Q`.
By pigeonhole, two distinct `u₁ < u₂` land in the same box; setting `d = (N₀ + 1) * (u₂ - u₁) ≥ N₀ + 1`
and `a_j = (⌊x₂⌋ - ⌊x₁⌋).toNat ≥ 1` gives `|d * β_j - a_j| < β_j`, hence
`(d - 1)^2 < a_j^2 * p_j^3 < (d + 1)^2`. Each `a_j^2 * p_j^3` is powerful, and they are pairwise
distinct because `factorization p_i (a_j^2 * p_j^3)` is odd iff `i = j`. Thus
`h(d - 1) + h(d) ≥ 2 * M`, so either `d - 1 ≥ N₀` or `d ≥ N₀` has `h(n) ≥ M`, forcing `limsup = ⊤`.
-/

open Nat Filter Topology Finset
open Erdos942

namespace OpenProofs.Erdos942

private lemma erdos942_powerful_sq_mul_cube (a b : ℕ) : Nat.Powerful (a ^ 2 * b ^ 3) := by
  intro q hq
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hqdvd : q ∣ a ^ 2 * b ^ 3 := Nat.dvd_of_mem_primeFactors hq
  rcases hqp.dvd_mul.mp hqdvd with hqa | hqb
  · have hq1 : q ∣ a := hqp.dvd_of_dvd_pow hqa
    exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hq1 2) (b ^ 3)
  · have hq1 : q ∣ b := hqp.dvd_of_dvd_pow hqb
    have hq2 : q ^ 2 ∣ b ^ 3 :=
      (pow_dvd_pow_of_dvd hq1 2).trans (pow_dvd_pow b (by omega : 2 ≤ 3))
    exact dvd_mul_of_dvd_right hq2 (a ^ 2)

private lemma erdos942_sq_mul_prime_cube_ne {p q a b : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (ha : 0 < a) (hb : 0 < b) :
    a ^ 2 * p ^ 3 ≠ b ^ 2 * q ^ 3 := by
  intro heq
  have h1 : (a ^ 2 * p ^ 3).factorization p = 2 * a.factorization p + 3 := by
    rw [Nat.factorization_mul (pow_ne_zero 2 ha.ne') (pow_ne_zero 3 hp.ne_zero)]
    simp [Nat.factorization_pow, hp.factorization]
  have h2 : (b ^ 2 * q ^ 3).factorization p = 2 * b.factorization p := by
    rw [Nat.factorization_mul (pow_ne_zero 2 hb.ne') (pow_ne_zero 3 hq.ne_zero)]
    simp [Nat.factorization_pow, hq.factorization, hpq.symm]
  have hfeq : (a ^ 2 * p ^ 3).factorization p = (b ^ 2 * q ^ 3).factorization p :=
    congrArg (fun x : ℕ => x.factorization p) heq
  omega

private lemma erdos942_exists_distinct_primes :
    ∀ K : ℕ, ∃ p : Fin K → ℕ, (∀ i, (p i).Prime) ∧ Function.Injective p := by
  intro K
  induction K with
  | zero => exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ K ih =>
    obtain ⟨p, hp, hinj⟩ := ih
    let B : ℕ := (Finset.univ.image p).sup id + 1
    obtain ⟨q, hBq, hqp⟩ := Nat.exists_infinite_primes B
    have hlt_q : ∀ i : Fin K, p i < q := by
      intro i
      have hle : p i ≤ (Finset.univ.image p).sup id :=
        Finset.le_sup (f := id) (Finset.mem_image_of_mem p (Finset.mem_univ i))
      omega
    let p' : Fin (K + 1) → ℕ := fun i => if h : i.val < K then p ⟨i.val, h⟩ else q
    refine ⟨p', ?_, ?_⟩
    · intro i
      dsimp only [p']
      split_ifs with h
      · exact hp ⟨i.val, h⟩
      · exact hqp
    · intro i j hij
      dsimp only [p'] at hij
      by_cases hi : i.val < K <;> by_cases hj : j.val < K
      · rw [dif_pos hi, dif_pos hj] at hij
        exact Fin.ext (congrArg (fun x : Fin K => x.val) (hinj hij))
      · rw [dif_pos hi, dif_neg hj] at hij
        exact absurd hij (hlt_q ⟨i.val, hi⟩).ne
      · rw [dif_neg hi, dif_pos hj] at hij
        exact absurd hij.symm (hlt_q ⟨j.val, hj⟩).ne
      · exact Fin.ext (by have := i.isLt; have := j.isLt; omega)

private lemma erdos942_exists_large_h (M N₀ : ℕ) :
    ∃ n ≥ N₀, M ≤ erdos_942.h n := by
  let K : ℕ := 2 * M
  obtain ⟨p, hp, hinj⟩ := erdos942_exists_distinct_primes K
  let Pmax : ℕ := Finset.univ.sup p
  let Q : ℕ := Pmax ^ 2 + 1
  have hQpos : 0 < Q := Nat.succ_pos _
  have hQR : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQpos
  let s : Fin K → ℝ := fun j => Real.sqrt ((p j : ℝ) ^ 3)
  have hs_pos : ∀ j, 0 < s j := fun j =>
    Real.sqrt_pos.mpr (pow_pos (Nat.cast_pos.mpr (hp j).pos) 3)
  have hs_sq : ∀ j, s j ^ 2 = (p j : ℝ) ^ 3 := fun j =>
    Real.sq_sqrt (pow_nonneg (Nat.cast_nonneg _) 3)
  let β : Fin K → ℝ := fun j => 1 / s j
  have hβ_pos : ∀ j, 0 < β j := fun j => div_pos one_pos (hs_pos j)
  have hinvQ_lt_β : ∀ j, 1 / (Q : ℝ) < β j := by
    intro j
    have hple : p j ≤ Pmax := Finset.le_sup (Finset.mem_univ j)
    have hp2 : 2 ≤ p j := (hp j).two_le
    have hnat : (p j) ^ 3 < Q ^ 2 := by
      have h1 : (p j) ^ 3 ≤ (p j) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
      have h2 : (p j) ^ 4 ≤ Pmax ^ 4 := Nat.pow_le_pow_left hple 4
      have h3 : Pmax ^ 4 < (Pmax ^ 2 + 1) ^ 2 := by nlinarith
      exact lt_of_le_of_lt (h1.trans h2) h3
    have hreal : (p j : ℝ) ^ 3 < (Q : ℝ) ^ 2 := by exact_mod_cast hnat
    have hs_lt : s j < (Q : ℝ) := by
      by_contra hge
      push Not at hge
      nlinarith [hs_sq j]
    dsimp only [β]
    rw [div_lt_div_iff₀ hQR (hs_pos j)]
    linarith
  let step : ℕ := N₀ + 1
  let box : Fin (Q ^ K + 1) → (Fin K → Fin Q) := fun t j =>
    ⟨⌊Int.fract (((step * t.val : ℕ) : ℝ) * β j) * (Q : ℝ)⌋₊, by
      refine (Nat.floor_lt (mul_nonneg (Int.fract_nonneg _) hQR.le)).mpr ?_
      have hlt1 : Int.fract (((step * t.val : ℕ) : ℝ) * β j) < 1 := Int.fract_lt_one _
      nlinarith⟩
  have hcard_lt : Fintype.card (Fin K → Fin Q) < Fintype.card (Fin (Q ^ K + 1)) := by
    simp only [Fintype.card_fun, Fintype.card_fin]
    omega
  obtain ⟨t₁, t₂, htne, hbox⟩ := Fintype.exists_ne_map_eq_of_card_lt box hcard_lt
  obtain ⟨u₁, u₂, hu_lt, hubox⟩ :
      ∃ u₁ u₂ : Fin (Q ^ K + 1), u₁.val < u₂.val ∧ box u₁ = box u₂ := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne htne) with h | h
    · exact ⟨t₁, t₂, h, hbox⟩
    · exact ⟨t₂, t₁, h, hbox.symm⟩
  let d : ℕ := step * (u₂.val - u₁.val)
  have hd_ge : N₀ + 1 ≤ d := Nat.le_mul_of_pos_right step (by omega)
  have hex_a : ∀ j : Fin K, ∃ a : ℕ, 0 < a ∧
      (d - 1) ^ 2 < a ^ 2 * (p j) ^ 3 ∧ a ^ 2 * (p j) ^ 3 < (d + 1) ^ 2 := by
    intro j
    let x₁ : ℝ := ((step * u₁.val : ℕ) : ℝ) * β j
    let x₂ : ℝ := ((step * u₂.val : ℕ) : ℝ) * β j
    have hxdiff : x₂ - x₁ = (d : ℝ) * β j := by
      have hnat : step * u₁.val + d = step * u₂.val := by
        dsimp only [d]; rw [← mul_add, Nat.add_sub_cancel' hu_lt.le]
      have hcast : ((step * u₁.val : ℕ) : ℝ) + (d : ℝ) = ((step * u₂.val : ℕ) : ℝ) := by
        exact_mod_cast hnat
      dsimp only [x₁, x₂]
      rw [← hcast]; ring
    have hb_eq : ⌊Int.fract x₁ * (Q : ℝ)⌋₊ = ⌊Int.fract x₂ * (Q : ℝ)⌋₊ :=
      congrArg (fun f : Fin K → Fin Q => (f j).val) hubox
    let b : ℕ := ⌊Int.fract x₁ * (Q : ℝ)⌋₊
    have h1l : (b : ℝ) ≤ Int.fract x₁ * (Q : ℝ) :=
      Nat.floor_le (mul_nonneg (Int.fract_nonneg _) hQR.le)
    have h1r : Int.fract x₁ * (Q : ℝ) < (b : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2l : (b : ℝ) ≤ Int.fract x₂ * (Q : ℝ) := by
      dsimp only [b]; rw [hb_eq]; exact Nat.floor_le (mul_nonneg (Int.fract_nonneg _) hQR.le)
    have h2r : Int.fract x₂ * (Q : ℝ) < (b : ℝ) + 1 := by
      dsimp only [b]; rw [hb_eq]; exact Nat.lt_floor_add_one _
    have h1lt : (1 : ℝ) < β j * (Q : ℝ) := (div_lt_iff₀ hQR).mp (hinvQ_lt_β j)
    have hfr_lo : -β j < Int.fract x₂ - Int.fract x₁ := by nlinarith
    have hfr_hi : Int.fract x₂ - Int.fract x₁ < β j := by nlinarith
    let mZ : ℤ := ⌊x₂⌋ - ⌊x₁⌋
    have hfr_eq : Int.fract x₂ - Int.fract x₁ = (d : ℝ) * β j - (mZ : ℝ) := by
      simp only [Int.fract, mZ, Int.cast_sub]
      linarith
    have hmZ_lo : ((d - 1 : ℕ) : ℝ) * β j < (mZ : ℝ) := by
      have hd1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
      rw [hd1]; linarith
    have hmZ_hi : (mZ : ℝ) < ((d + 1 : ℕ) : ℝ) * β j := by
      push_cast; linarith
    have hmZ_pos : (0 : ℤ) < mZ :=
      Int.cast_pos.mp (lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg _) (hβ_pos j).le) hmZ_lo)
    let a : ℕ := mZ.toNat
    have ha_pos : 0 < a := by omega
    have ha_cast : (a : ℝ) = (mZ : ℝ) := by
      have : (a : ℤ) = mZ := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    have hβs : β j * s j = 1 := one_div_mul_cancel (hs_pos j).ne'
    have hmul_lo : ((d - 1 : ℕ) : ℝ) < (a : ℝ) * s j := by
      have := mul_lt_mul_of_pos_right hmZ_lo (hs_pos j)
      rw [mul_assoc, hβs, mul_one, ← ha_cast] at this
      exact this
    have hmul_hi : (a : ℝ) * s j < ((d + 1 : ℕ) : ℝ) := by
      have := mul_lt_mul_of_pos_right hmZ_hi (hs_pos j)
      rw [mul_assoc, hβs, mul_one, ← ha_cast] at this
      exact this
    have hsq_loR : ((d - 1 : ℕ) : ℝ) ^ 2 < (a : ℝ) ^ 2 * (p j : ℝ) ^ 3 := by
      have hnn : 0 ≤ ((d - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      have := hs_sq j
      nlinarith
    have hsq_hiR : (a : ℝ) ^ 2 * (p j : ℝ) ^ 3 < ((d + 1 : ℕ) : ℝ) ^ 2 := by
      have hnn : 0 ≤ (a : ℝ) * s j := mul_nonneg (Nat.cast_nonneg _) (hs_pos j).le
      have := hs_sq j
      nlinarith
    exact ⟨a, ha_pos, by exact_mod_cast hsq_loR, by exact_mod_cast hsq_hiR⟩
  let a : Fin K → ℕ := fun j => Classical.choose (hex_a j)
  have ha_spec : ∀ j : Fin K, 0 < a j ∧
      (d - 1) ^ 2 < (a j) ^ 2 * (p j) ^ 3 ∧ (a j) ^ 2 * (p j) ^ 3 < (d + 1) ^ 2 :=
    fun j => Classical.choose_spec (hex_a j)
  let W : Finset ℕ := Finset.univ.image (fun j : Fin K => (a j) ^ 2 * (p j) ^ 3)
  have hW_card : W.card = 2 * M := by
    rw [Finset.card_image_of_injOn, Finset.card_univ, Fintype.card_fin]
    intro i _ j _ heq
    by_contra hij
    exact erdos942_sq_mul_prime_cube_ne (hp i) (hp j) (hinj.ne hij)
      (ha_spec i).1 (ha_spec j).1 heq
  let L : Finset ℕ := (Finset.Ico ((d - 1) ^ 2) ((d - 1 + 1) ^ 2)).filter Powerful
  let R : Finset ℕ := (Finset.Ico (d ^ 2) ((d + 1) ^ 2)).filter Powerful
  have hsub : W ⊆ L ∪ R := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
    have hpow : Powerful ((a j) ^ 2 * (p j) ^ 3) := erdos942_powerful_sq_mul_cube (a j) (p j)
    have hlo : (d - 1) ^ 2 < (a j) ^ 2 * (p j) ^ 3 := (ha_spec j).2.1
    have hhi : (a j) ^ 2 * (p j) ^ 3 < (d + 1) ^ 2 := (ha_spec j).2.2
    have hd_eq : (d - 1 + 1) ^ 2 = d ^ 2 := by rw [Nat.sub_add_cancel (by omega : 1 ≤ d)]
    by_cases hlt : (a j) ^ 2 * (p j) ^ 3 < d ^ 2
    · exact Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by rw [hd_eq]; exact hlt⟩, hpow⟩)
    · exact Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hhi⟩, hpow⟩)
  have hsum : 2 * M ≤ erdos_942.h (d - 1) + erdos_942.h d := by
    calc 2 * M = W.card := hW_card.symm
      _ ≤ (L ∪ R).card := Finset.card_le_card hsub
      _ ≤ L.card + R.card := Finset.card_union_le L R
  by_cases hL : M ≤ erdos_942.h (d - 1)
  · exact ⟨d - 1, by omega, hL⟩
  · exact ⟨d, by omega, by omega⟩

theorem erdos_942.variants.limsup :
    atTop.limsup (((fun (n : ℕ) ↦ (n : ℕ∞)) ∘ erdos_942.h)) = ⊤ := by
  rw [Filter.limsup_eq, eq_top_iff]
  refine le_sInf fun a ha => ?_
  cases a using WithTop.recTopCoe with
  | top => exact le_rfl
  | coe M =>
    exfalso
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ha
    obtain ⟨n, hn, hM⟩ := erdos942_exists_large_h (M + 1) N₀
    have hle : ((erdos_942.h n : ℕ) : ℕ∞) ≤ (M : ℕ∞) := hN₀ n hn
    have hle' : erdos_942.h n ≤ M := Nat.cast_le.mp hle
    omega

end OpenProofs.Erdos942
