import FormalConjectures.OEIS.«64169»

/-!
# `OeisA64169.conjecture`

Upstream: `OeisA64169.conjecture` (category research solved), `FormalConjectures/OEIS/64169.lean` line 68.
Proof idea: Take the Wolstenholme prime `p = 16843` and composite counterexample `n = p ^ 2`.
Since `2 < p ^ 2` and `¬ (p ^ 2).Prime`, it suffices to show `(p ^ 2 : ℤ) ∣ a (p ^ 2 - 2)`.
Writing `H (p ^ 2 - 2) - 1 = H (p ^ 2 - 1) - p ^ 2 / (p ^ 2 - 1)`, the second term already has
numerator divisible by `p ^ 2` and denominator coprime to `p`. Splitting `H (p ^ 2 - 1)` into
non-multiples and multiples of `p`: pairing `k` with `p ^ 2 - k` shows twice the non-multiple sum
has numerator divisible by `p ^ 2` and denominator coprime to `p` (and `2` is coprime to `p`), while
the multiple sum equals `∑ j ∈ Icc 1 8421, 1 / (j * (p - j))` after pairing `j` with `p - j`.
Tracking the rational partial sums modulo `p ^ 2 = 283686649` via a binary-tree `Nat.rec`
accumulation of depth at most 13 confirms the numerator vanishes modulo `p ^ 2` in the kernel,
yielding `(p ^ 2 : ℤ) ∣ (H (p ^ 2 - 2)).num - (H (p ^ 2 - 2)).den`.
-/

open OeisA64169

namespace OpenProofs.OeisA64169

private lemma o64169_coprime_ne_zero {p B : ℕ} (hp : p ≠ 1) (h : Nat.Coprime p B) : B ≠ 0 := by
  intro hB
  subst hB
  simp [Nat.Coprime] at h
  exact hp h

private def o64169_good (p : ℕ) (q : ℚ) : Prop :=
  ∃ (A : ℤ) (B : ℕ), Nat.Coprime p B ∧ q = (A : ℚ) / (B : ℚ) ∧ ((p ^ 2 : ℕ) : ℤ) ∣ A

private lemma o64169_good_zero (p : ℕ) : o64169_good p 0 :=
  ⟨0, 1, Nat.coprime_one_right p, by norm_num, dvd_zero _⟩

private lemma o64169_good_neg {p : ℕ} {q : ℚ} (hq : o64169_good p q) : o64169_good p (-q) := by
  rcases hq with ⟨A, B, hB, rfl, hA⟩
  exact ⟨-A, B, hB, by push_cast; ring, dvd_neg.mpr hA⟩

private lemma o64169_good_add {p : ℕ} (hp : p ≠ 1) {q₁ q₂ : ℚ}
    (h₁ : o64169_good p q₁) (h₂ : o64169_good p q₂) : o64169_good p (q₁ + q₂) := by
  rcases h₁ with ⟨A₁, B₁, hB₁, rfl, hA₁⟩
  rcases h₂ with ⟨A₂, B₂, hB₂, rfl, hA₂⟩
  have hB₁q : (B₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (o64169_coprime_ne_zero hp hB₁)
  have hB₂q : (B₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (o64169_coprime_ne_zero hp hB₂)
  refine ⟨A₁ * (B₂ : ℤ) + A₂ * (B₁ : ℤ), B₁ * B₂, hB₁.mul_right hB₂, ?_, ?_⟩
  · rw [div_add_div _ _ hB₁q hB₂q]
    push_cast
    ring
  · exact dvd_add (dvd_mul_of_dvd_left hA₁ _) (dvd_mul_of_dvd_left hA₂ _)

private lemma o64169_good_sub {p : ℕ} (hp : p ≠ 1) {q₁ q₂ : ℚ}
    (h₁ : o64169_good p q₁) (h₂ : o64169_good p q₂) : o64169_good p (q₁ - q₂) := by
  rw [sub_eq_add_neg]
  exact o64169_good_add hp h₁ (o64169_good_neg h₂)

private lemma o64169_good_sum {ι : Type*} [DecidableEq ι] {p : ℕ} (hp : p ≠ 1)
    (s : Finset ι) (f : ι → ℚ) (hf : ∀ i ∈ s, o64169_good p (f i)) :
    o64169_good p (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty =>
    simpa using o64169_good_zero p
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx]
    exact o64169_good_add hp (hf x (Finset.mem_insert_self x s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma o64169_good_of_two_mul {p : ℕ} (hp : p ≠ 1) (hp2 : Nat.Coprime p 2) {q : ℚ}
    (h : o64169_good p (2 * q)) : o64169_good p q := by
  rcases h with ⟨A, B, hB, hq, hA⟩
  have hBq : (B : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (o64169_coprime_ne_zero hp hB)
  refine ⟨A, 2 * B, hp2.mul_right hB, ?_, hA⟩
  push_cast
  have : 2 * q = (A : ℚ) / (B : ℚ) := hq
  field_simp at this ⊢
  linarith

private lemma o64169_dvd_num_sub_den {p : ℕ} (hp : p ≠ 1) {q : ℚ}
    (h : o64169_good p (q - 1)) : ((p ^ 2 : ℕ) : ℤ) ∣ q.num - (q.den : ℤ) := by
  rcases h with ⟨A, B, hB, hq, hA⟩
  have hBne : B ≠ 0 := o64169_coprime_ne_zero hp hB
  have hBq : (B : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hBne
  have hqden : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hfrac : ((q.num - (q.den : ℤ) : ℤ) : ℚ) / (q.den : ℚ) = (A : ℚ) / (B : ℚ) := by
    rw [← hq]
    push_cast
    rw [sub_div, Rat.num_div_den, div_self hqden]
  have hcross_q : (((q.num - (q.den : ℤ)) * (B : ℤ) : ℤ) : ℚ) = ((A * (q.den : ℤ) : ℤ) : ℚ) := by
    push_cast
    have := (div_eq_div_iff hqden hBq).mp hfrac
    push_cast at this
    exact this
  have hcross : (q.num - (q.den : ℤ)) * (B : ℤ) = A * (q.den : ℤ) := Int.cast_injective hcross_q
  have hdvd_mul : ((p ^ 2 : ℕ) : ℤ) ∣ (q.num - (q.den : ℤ)) * (B : ℤ) := by
    rw [hcross]
    exact dvd_mul_of_dvd_left hA _
  rw [Int.natCast_dvd] at hdvd_mul ⊢
  rw [Int.natAbs_mul, Int.natAbs_natCast] at hdvd_mul
  exact (hB.pow_left 2).dvd_of_dvd_mul_right hdvd_mul

private lemma o64169_mod_sub_dvd (M x : ℕ) : ((M : ℕ) : ℤ) ∣ (x : ℤ) - ((x % M : ℕ) : ℤ) := by
  refine ⟨(x / M : ℕ), ?_⟩
  have hdiv : (M : ℤ) * ((x / M : ℕ) : ℤ) + ((x % M : ℕ) : ℤ) = (x : ℤ) := by
    exact_mod_cast Nat.div_add_mod x M
  linarith

private lemma o64169_dvd_sub_trans {m a b c : ℤ} (h1 : m ∣ a - b) (h2 : m ∣ b - c) :
    m ∣ a - c := by
  have h := dvd_add h1 h2
  have heq : (a - b) + (b - c) = a - c := by ring
  rwa [heq] at h

private def o64169_modGood (p : ℕ) (st : ℕ × ℕ) (q : ℚ) : Prop :=
  ∃ (N : ℤ) (D : ℕ), Nat.Coprime p D ∧ q = (N : ℚ) / (D : ℚ) ∧
    ((p ^ 2 : ℕ) : ℤ) ∣ (N - (st.1 : ℤ)) ∧ ((p ^ 2 : ℕ) : ℤ) ∣ ((D : ℤ) - (st.2 : ℤ))

private def o64169_combine (M : ℕ) (st₁ st₂ : ℕ × ℕ) : ℕ × ℕ :=
  ((st₁.1 * st₂.2 + st₂.1 * st₁.2) % M, (st₁.2 * st₂.2) % M)

private def o64169_tree (p M : ℕ) : ℕ → ℕ → ℕ × ℕ :=
  Nat.rec
    (fun a => (1, (a * (p - a)) % M))
    (fun d rec a => o64169_combine M (rec a) (rec (a + 2 ^ d)))

private lemma o64169_modGood_combine {p M : ℕ} (hp : p ≠ 1) (hM : M = p ^ 2)
    {st₁ st₂ : ℕ × ℕ} {q₁ q₂ : ℚ}
    (h₁ : o64169_modGood p st₁ q₁) (h₂ : o64169_modGood p st₂ q₂) :
    o64169_modGood p (o64169_combine M st₁ st₂) (q₁ + q₂) := by
  subst hM
  rcases h₁ with ⟨N₁, D₁, hD₁, hq₁, hN₁, hDm₁⟩
  rcases h₂ with ⟨N₂, D₂, hD₂, hq₂, hN₂, hDm₂⟩
  have hD₁q : (D₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (o64169_coprime_ne_zero hp hD₁)
  have hD₂q : (D₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (o64169_coprime_ne_zero hp hD₂)
  refine ⟨N₁ * (D₂ : ℤ) + N₂ * (D₁ : ℤ), D₁ * D₂, hD₁.mul_right hD₂, ?_, ?_, ?_⟩
  · rw [hq₁, hq₂, div_add_div _ _ hD₁q hD₂q]
    push_cast
    ring
  · change ((p ^ 2 : ℕ) : ℤ) ∣
      (N₁ * (D₂ : ℤ) + N₂ * (D₁ : ℤ)) - (((st₁.1 * st₂.2 + st₂.1 * st₁.2) % (p ^ 2) : ℕ) : ℤ)
    refine o64169_dvd_sub_trans ?_ (o64169_mod_sub_dvd (p ^ 2) (st₁.1 * st₂.2 + st₂.1 * st₁.2))
    have heq : (N₁ * (D₂ : ℤ) + N₂ * (D₁ : ℤ)) - ((st₁.1 * st₂.2 + st₂.1 * st₁.2 : ℕ) : ℤ) =
        (N₁ - (st₁.1 : ℤ)) * (D₂ : ℤ) + (st₁.1 : ℤ) * ((D₂ : ℤ) - (st₂.2 : ℤ)) +
        ((N₂ - (st₂.1 : ℤ)) * (D₁ : ℤ) + (st₂.1 : ℤ) * ((D₁ : ℤ) - (st₁.2 : ℤ))) := by
      push_cast; ring
    rw [heq]
    exact dvd_add
      (dvd_add (dvd_mul_of_dvd_left hN₁ _) (dvd_mul_of_dvd_right hDm₂ _))
      (dvd_add (dvd_mul_of_dvd_left hN₂ _) (dvd_mul_of_dvd_right hDm₁ _))
  · change ((p ^ 2 : ℕ) : ℤ) ∣ ((D₁ * D₂ : ℕ) : ℤ) - (((st₁.2 * st₂.2) % (p ^ 2) : ℕ) : ℤ)
    refine o64169_dvd_sub_trans ?_ (o64169_mod_sub_dvd (p ^ 2) (st₁.2 * st₂.2))
    have heq : ((D₁ * D₂ : ℕ) : ℤ) - ((st₁.2 * st₂.2 : ℕ) : ℤ) =
        ((D₁ : ℤ) - (st₁.2 : ℤ)) * (D₂ : ℤ) + (st₁.2 : ℤ) * ((D₂ : ℤ) - (st₂.2 : ℤ)) := by
      push_cast; ring
    rw [heq]
    exact dvd_add (dvd_mul_of_dvd_left hDm₁ _) (dvd_mul_of_dvd_right hDm₂ _)

private lemma o64169_coprime_j_mul_sub {p j : ℕ} (hp : p.Prime) (hj1 : 1 ≤ j) (hjp : j < p) :
    Nat.Coprime p (j * (p - j)) := by
  have h1 : Nat.Coprime p j := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hj1 hjp)
  have h2 : Nat.Coprime p (p - j) :=
    hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  exact h1.mul_right h2

private lemma o64169_modGood_tree {p M : ℕ} (hp : p.Prime) (hM : M = p ^ 2) (d : ℕ) :
    ∀ a : ℕ, 1 ≤ a → a + 2 ^ d ≤ p →
      o64169_modGood p (o64169_tree p M d a)
        (∑ k ∈ Finset.range (2 ^ d), 1 / (((a + k) * (p - (a + k)) : ℕ) : ℚ)) := by
  subst hM
  induction d with
  | zero =>
    intro a ha hle
    simp only [pow_zero, Finset.range_one, Finset.sum_singleton, add_zero]
    refine ⟨1, a * (p - a), o64169_coprime_j_mul_sub hp ha (by omega), ?_, ?_, ?_⟩
    · norm_num
    · change ((p ^ 2 : ℕ) : ℤ) ∣ (1 : ℤ) - ((1 : ℕ) : ℤ)
      simp
    · change ((p ^ 2 : ℕ) : ℤ) ∣ ((a * (p - a) : ℕ) : ℤ) - (((a * (p - a)) % (p ^ 2) : ℕ) : ℤ)
      exact o64169_mod_sub_dvd (p ^ 2) (a * (p - a))
  | succ d ih =>
    intro a ha hle
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
    have h2d : 0 < 2 ^ d := Nat.two_pow_pos d
    rw [hpow, Finset.sum_range_add]
    have hshift :
        (∑ x ∈ Finset.range (2 ^ d),
          1 / (((a + (2 ^ d + x)) * (p - (a + (2 ^ d + x))) : ℕ) : ℚ)) =
        (∑ x ∈ Finset.range (2 ^ d),
          1 / ((((a + 2 ^ d) + x) * (p - ((a + 2 ^ d) + x)) : ℕ) : ℚ)) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Nat.add_assoc]
    rw [hshift]
    exact o64169_modGood_combine hp.ne_one rfl
      (ih a ha (by omega))
      (ih (a + 2 ^ d) (by omega) (by omega))

private lemma o64169_good_of_modGood_zero {p : ℕ} {st : ℕ × ℕ} {q : ℚ}
    (h : o64169_modGood p st q) (h0 : st.1 = 0) : o64169_good p q := by
  rcases h with ⟨N, D, hD, hq, hN, _⟩
  rw [h0, Nat.cast_zero, sub_zero] at hN
  exact ⟨N, D, hD, hq, hN⟩

private def o64169_total : ℕ × ℕ :=
  let M := 283686649
  let p := 16843
  let s1 := o64169_combine M (o64169_tree p M 13 1) (o64169_tree p M 7 8193)
  let s2 := o64169_combine M s1 (o64169_tree p M 6 8321)
  let s3 := o64169_combine M s2 (o64169_tree p M 5 8385)
  let s4 := o64169_combine M s3 (o64169_tree p M 2 8417)
  o64169_combine M s4 (o64169_tree p M 0 8421)

private theorem o64169_eval : o64169_total.1 = 0 := by
  decide

private lemma o64169_not_dvd_sq_sub {p k : ℕ} (hk : k ≤ p ^ 2) (hndvd : ¬ p ∣ k) :
    ¬ p ∣ p ^ 2 - k := by
  intro hdiv
  have hadd : (p ^ 2 - k) + k = p ^ 2 := Nat.sub_add_cancel hk
  have hpp : p ∣ (p ^ 2 - k) + k := by
    rw [hadd]
    exact dvd_pow_self p (by norm_num)
  exact hndvd ((Nat.dvd_add_right hdiv).mp hpp)

private lemma o64169_good_nonmult {p : ℕ} (hp : p.Prime) (hp2 : Nat.Coprime p 2) :
    o64169_good p (∑ k ∈ (Finset.Icc 1 (p ^ 2 - 1)).filter (fun k => ¬ p ∣ k), 1 / (k : ℚ)) := by
  set S := (Finset.Icc 1 (p ^ 2 - 1)).filter (fun k => ¬ p ∣ k)
  have hp2_ge : 2 ≤ p ^ 2 := by
    have := hp.two_le
    nlinarith
  apply o64169_good_of_two_mul hp.ne_one hp2
  have hrev : (∑ k ∈ S, (1 / (k : ℚ))) = ∑ k ∈ S, 1 / ((p ^ 2 - k : ℕ) : ℚ) := by
    refine Finset.sum_bij (fun k _ => p ^ 2 - k) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [S, Finset.mem_filter, Finset.mem_Icc] at hk ⊢
      exact ⟨⟨by omega, by omega⟩, o64169_not_dvd_sq_sub (by omega) hk.2⟩
    · intro k₁ hk₁ k₂ hk₂ heq
      simp only [S, Finset.mem_filter, Finset.mem_Icc] at hk₁ hk₂
      omega
    · intro k hk
      simp only [S, Finset.mem_filter, Finset.mem_Icc] at hk
      refine ⟨p ^ 2 - k, ?_, by omega⟩
      simp only [S, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, by omega⟩, o64169_not_dvd_sq_sub (by omega) hk.2⟩
    · intro k hk
      simp only [S, Finset.mem_filter, Finset.mem_Icc] at hk
      have hkk : p ^ 2 - (p ^ 2 - k) = k := by omega
      rw [hkk]
  have htwo : 2 * (∑ k ∈ S, (1 / (k : ℚ))) =
      ∑ k ∈ S, (1 / (k : ℚ) + 1 / ((p ^ 2 - k : ℕ) : ℚ)) := by
    rw [two_mul, Finset.sum_add_distrib]
    congr 1
  rw [htwo]
  refine o64169_good_sum hp.ne_one S _ fun k hk => ?_
  simp only [S, Finset.mem_filter, Finset.mem_Icc] at hk
  have hk_cop : Nat.Coprime p k := hp.coprime_iff_not_dvd.mpr hk.2
  have hsub_cop : Nat.Coprime p (p ^ 2 - k) :=
    hp.coprime_iff_not_dvd.mpr (o64169_not_dvd_sq_sub (by omega) hk.2)
  refine ⟨(p ^ 2 : ℕ), k * (p ^ 2 - k), hk_cop.mul_right hsub_cop, ?_, dvd_refl _⟩
  have hkq : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsubq : ((p ^ 2 - k : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcast : ((p ^ 2 - k : ℕ) : ℚ) = (p : ℚ) ^ 2 - (k : ℚ) := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    rfl
  rw [div_add_div _ _ hkq hsubq]
  push_cast
  rw [hcast] at hsubq ⊢
  field_simp
  ring

private lemma o64169_mult_eq {p m : ℕ} (hpm : p = 2 * m + 1) :
    (∑ k ∈ (Finset.Icc 1 (p ^ 2 - 1)).filter (fun k => p ∣ k), 1 / (k : ℚ)) =
      ∑ k ∈ Finset.range m, 1 / (((1 + k) * (p - (1 + k)) : ℕ) : ℚ) := by
  have hp_pos : 0 < p := by omega
  have hstep1 :
      (∑ k ∈ (Finset.Icc 1 (p ^ 2 - 1)).filter (fun k => p ∣ k), 1 / (k : ℚ)) =
      ∑ j ∈ Finset.Icc 1 (2 * m), 1 / ((p * j : ℕ) : ℚ) := by
    symm
    refine Finset.sum_bij (fun j _ => p * j) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_Icc, Finset.mem_filter] at hj ⊢
      refine ⟨⟨by nlinarith, ?_⟩, dvd_mul_right p j⟩
      have h1 : p * j ≤ p * (p - 1) := Nat.mul_le_mul_left p (by omega)
      have h2 : p * (p - 1) + p = p ^ 2 := by
        have hsub : p - 1 + 1 = p := by omega
        calc p * (p - 1) + p = p * ((p - 1) + 1) := by ring
          _ = p * p := by rw [hsub]
          _ = p ^ 2 := by ring
      omega
    · intro j₁ _ j₂ _ heq
      exact Nat.eq_of_mul_eq_mul_left hp_pos heq
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_Icc] at hk
      rcases hk.2 with ⟨j, rfl⟩
      refine ⟨j, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
      · by_contra h0
        have hj0 : j = 0 := by omega
        subst hj0
        omega
      · have hp2_pos : 1 ≤ p ^ 2 := by nlinarith
        have hlt : p * j < p * p := by
          have : p ^ 2 = p * p := by ring
          omega
        have : j < p := Nat.lt_of_mul_lt_mul_left hlt
        omega
    · intro j _
      rfl
  rw [hstep1]
  have hsplit : Finset.Icc 1 (2 * m) = Finset.Icc 1 m ∪ Finset.Icc (m + 1) (2 * m) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_Icc]
    omega
  have hdisj : Disjoint (Finset.Icc 1 m) (Finset.Icc (m + 1) (2 * m)) := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [Finset.mem_Icc] at hx₁ hx₂
    omega
  rw [hsplit, Finset.sum_union hdisj]
  have hpair : (∑ j ∈ Finset.Icc (m + 1) (2 * m), 1 / ((p * j : ℕ) : ℚ)) =
      ∑ j ∈ Finset.Icc 1 m, 1 / ((p * (p - j) : ℕ) : ℚ) := by
    symm
    refine Finset.sum_bij (fun j _ => p - j) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_Icc] at hj ⊢
      omega
    · intro j₁ hj₁ j₂ hj₂ heq
      simp only [Finset.mem_Icc] at hj₁ hj₂
      omega
    · intro j hj
      simp only [Finset.mem_Icc] at hj
      exact ⟨p - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j _
      rfl
  rw [hpair, ← Finset.sum_add_distrib]
  have hcomb : (∑ j ∈ Finset.Icc 1 m, (1 / ((p * j : ℕ) : ℚ) + 1 / ((p * (p - j) : ℕ) : ℚ))) =
      ∑ j ∈ Finset.Icc 1 m, 1 / ((j * (p - j) : ℕ) : ℚ) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [Finset.mem_Icc] at hj
    have hpq : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hjq : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsubq : ((p - j : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hcast : ((p - j : ℕ) : ℚ) = (p : ℚ) - (j : ℚ) := Nat.cast_sub (by omega)
    push_cast
    rw [hcast] at hsubq ⊢
    field_simp
    ring
  rw [hcomb]
  refine Finset.sum_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢
    omega
  · intro j₁ hj₁ j₂ hj₂ heq
    simp only [Finset.mem_Icc] at hj₁ hj₂
    omega
  · intro k hk
    simp only [Finset.mem_range] at hk
    exact ⟨1 + k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro j hj
    simp only [Finset.mem_Icc] at hj
    have h1 : 1 + (j - 1) = j := by omega
    rw [h1]

private lemma o64169_sum_range_split (p a n k a' : ℕ) (h : a + n = a') :
    (∑ x ∈ Finset.range (n + k),
      1 / (((a + x) * (p - (a + x)) : ℕ) : ℚ)) =
    (∑ x ∈ Finset.range n,
      1 / (((a + x) * (p - (a + x)) : ℕ) : ℚ)) +
    (∑ x ∈ Finset.range k,
      1 / (((a' + x) * (p - (a' + x)) : ℕ) : ℚ)) := by
  rw [Finset.sum_range_add]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← h, Nat.add_assoc]

theorem conjecture : ¬ ∀ (n : ℕ), 2 < n → ((n : ℤ) ∣ a (n - 2) ↔ n.Prime) := by
  intro hall
  have h16843_prime : Nat.Prime 16843 := by norm_num
  have h16843_cop2 : Nat.Coprime 16843 2 := by decide
  have hM : (283686649 : ℕ) = 16843 ^ 2 := by norm_num
  have hnotprime : ¬ (16843 ^ 2).Prime := by
    intro hpr
    have h := (Nat.prime_def_lt.mp hpr).2 16843 (by norm_num) ⟨16843, by norm_num⟩
    omega
  have hspec := hall (16843 ^ 2) (by norm_num)
  apply hnotprime
  apply hspec.mp
  have ha_def : a (16843 ^ 2 - 2) = (H (16843 ^ 2 - 2)).num - (H (16843 ^ 2 - 2)).den := rfl
  rw [ha_def]
  apply o64169_dvd_num_sub_den h16843_prime.ne_one
  have hH_rel : H (16843 ^ 2 - 2) - 1 =
      H (16843 ^ 2 - 1) - ((16843 ^ 2 : ℕ) : ℚ) / ((16843 ^ 2 - 1 : ℕ) : ℚ) := by
    have hH1 : H (16843 ^ 2 - 1) = ∑ k ∈ Finset.Icc (1 : ℕ) (16843 ^ 2 - 1), 1 / (k : ℚ) := rfl
    have hH2 : H (16843 ^ 2 - 2) = ∑ k ∈ Finset.Icc (1 : ℕ) (16843 ^ 2 - 2), 1 / (k : ℚ) := rfl
    have hstep : H (16843 ^ 2 - 1) = H (16843 ^ 2 - 2) + 1 / ((16843 ^ 2 - 1 : ℕ) : ℚ) := by
      rw [hH1, hH2]
      have hsucc : 16843 ^ 2 - 1 = (16843 ^ 2 - 2) + 1 := by norm_num
      rw [hsucc, Finset.sum_Icc_succ_top (by norm_num)]
    rw [hstep]
    norm_num
    ring
  rw [hH_rel]
  refine o64169_good_sub h16843_prime.ne_one ?_ ?_
  · have hH1 : H (16843 ^ 2 - 1) = ∑ k ∈ Finset.Icc (1 : ℕ) (16843 ^ 2 - 1), 1 / (k : ℚ) := rfl
    rw [hH1, ← Finset.sum_filter_add_sum_filter_not (Finset.Icc (1 : ℕ) (16843 ^ 2 - 1))
      (fun k => 16843 ∣ k)]
    refine o64169_good_add h16843_prime.ne_one ?_ (o64169_good_nonmult h16843_prime h16843_cop2)
    rw [o64169_mult_eq (m := 8421) (by norm_num)]
    rw [show (8421 : ℕ) = 8420 + 2 ^ 0 by rfl, o64169_sum_range_split 16843 1 8420 (2 ^ 0) 8421 rfl]
    rw [show (8420 : ℕ) = 8416 + 2 ^ 2 by rfl, o64169_sum_range_split 16843 1 8416 (2 ^ 2) 8417 rfl]
    rw [show (8416 : ℕ) = 8384 + 2 ^ 5 by rfl, o64169_sum_range_split 16843 1 8384 (2 ^ 5) 8385 rfl]
    rw [show (8384 : ℕ) = 8320 + 2 ^ 6 by rfl, o64169_sum_range_split 16843 1 8320 (2 ^ 6) 8321 rfl]
    rw [show (8320 : ℕ) = 2 ^ 13 + 2 ^ 7 by rfl, o64169_sum_range_split 16843 1 (2 ^ 13) (2 ^ 7) 8193 rfl]
    have t13 := o64169_modGood_tree h16843_prime hM 13 1 (by decide) (by decide)
    have t7 := o64169_modGood_tree h16843_prime hM 7 8193 (by decide) (by decide)
    have t6 := o64169_modGood_tree h16843_prime hM 6 8321 (by decide) (by decide)
    have t5 := o64169_modGood_tree h16843_prime hM 5 8385 (by decide) (by decide)
    have t2 := o64169_modGood_tree h16843_prime hM 2 8417 (by decide) (by decide)
    have t0 := o64169_modGood_tree h16843_prime hM 0 8421 (by decide) (by decide)
    have s1 := o64169_modGood_combine h16843_prime.ne_one hM t13 t7
    have s2 := o64169_modGood_combine h16843_prime.ne_one hM s1 t6
    have s3 := o64169_modGood_combine h16843_prime.ne_one hM s2 t5
    have s4 := o64169_modGood_combine h16843_prime.ne_one hM s3 t2
    have s5 := o64169_modGood_combine h16843_prime.ne_one hM s4 t0
    exact o64169_good_of_modGood_zero s5 o64169_eval
  · exact ⟨(16843 ^ 2 : ℕ), 16843 ^ 2 - 1, by decide, by push_cast; rfl, dvd_refl _⟩

end OpenProofs.OeisA64169
