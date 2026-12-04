import FormalConjectures.OEIS.«243106»

/-!
# `OeisA243106.digits_sum_restricted`

Upstream: `OeisA243106.digits_sum_restricted` (category research solved), `FormalConjectures/OEIS/243106.lean` line 77.
Proof idea: If `n = 0`, the sum is `0` and has no base-`b` digits. For `n ≥ 1`, multiplying the sum
by `σ n ∈ {-1, 1}` leaves `x.natAbs` unchanged and normalizes the leading coefficient to `1`. We
prove by induction on `m` that any integer `y = ∑_{k=0}^m c k * b^k` with `c 0 ∈ {-2, -1, 0, 1}`,
`c k ∈ {-1, 1}` for `1 ≤ k < m`, and leading term `c m = 1` (or `c 0 ∈ {0, 1}` when `m = 0`) is
nonnegative and has all base-`b` digits in `{0, 1, b - 2, b - 1}`: writing `y = c 0 + b * z`, when
`c 0 ∈ {0, 1}` the least digit is `c 0` and the quotient is `z`, while when `c 0 ∈ {-2, -1}` we
borrow `1` from `z` so the least digit is `b + c 0 ∈ {b - 2, b - 1}` and the quotient `z - 1`
preserves the exact invariant (its constant term lies in `{-2, 0}`).
-/

open Finset
open OeisA243106

namespace OpenProofs.OeisA243106

private lemma o243106_geom_bound {b : ℕ} (hb : 5 ≤ b) (m : ℕ) :
    4 * (∑ k ∈ Finset.range m, (b : ℤ) ^ k) ≤ (b : ℤ) ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have hbp : (1 : ℤ) ≤ (b : ℤ) ^ m := one_le_pow₀ (by omega)
    have hb5 : (5 : ℤ) ≤ (b : ℤ) := by exact_mod_cast hb
    nlinarith

private lemma o243106_sum_pos {b : ℕ} (hb : 5 ≤ b) (m : ℕ) (hm : 1 ≤ m) (c : ℕ → ℤ)
    (hc0 : -2 ≤ c 0) (hcmid : ∀ k, 1 ≤ k → k < m → -1 ≤ c k) (hctop : c m = 1) :
    1 ≤ ∑ k ∈ Finset.range (m + 1), c k * (b : ℤ) ^ k := by
  rw [Finset.sum_range_succ, hctop, one_mul]
  have hlow : -(∑ k ∈ Finset.range m, (b : ℤ) ^ k) - 1 ≤
      ∑ k ∈ Finset.range m, c k * (b : ℤ) ^ k := by
    have hsplit : ∑ k ∈ Finset.range m, (c k + 1) * (b : ℤ) ^ k ≥ -1 := by
      rcases m with _ | m'
      · omega
      · rw [Finset.sum_range_succ', pow_zero, mul_one]
        have hrest : 0 ≤ ∑ k ∈ Finset.range m', (c (k + 1) + 1) * (b : ℤ) ^ (k + 1) := by
          refine Finset.sum_nonneg fun k hk => ?_
          have hk' : k < m' := Finset.mem_range.mp hk
          have hc1 : -1 ≤ c (k + 1) := hcmid (k + 1) (by omega) (by omega)
          have hbp : (0 : ℤ) ≤ (b : ℤ) ^ (k + 1) := pow_nonneg (by omega) _
          nlinarith
        linarith
    have hlin : ∑ k ∈ Finset.range m, (c k + 1) * (b : ℤ) ^ k =
        (∑ k ∈ Finset.range m, c k * (b : ℤ) ^ k) + ∑ k ∈ Finset.range m, (b : ℤ) ^ k := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    linarith
  have hgeom := o243106_geom_bound hb m
  have hbm : (5 : ℤ) ≤ (b : ℤ) ^ m := by
    have h1 : (5 : ℤ) ^ 1 ≤ (5 : ℤ) ^ m := pow_le_pow_right₀ (by norm_num) hm
    have h2 : (5 : ℤ) ^ m ≤ (b : ℤ) ^ m := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hb) m
    linarith
  linarith

private lemma o243106_digits_aux {b : ℕ} (hb : 5 ≤ b) (m : ℕ) :
    ∀ (c : ℕ → ℤ),
      (c 0 = -2 ∨ c 0 = -1 ∨ c 0 = 0 ∨ c 0 = 1) →
      (∀ k, 1 ≤ k → k < m → c k = 1 ∨ c k = -1) →
      (m = 0 → c 0 = 0 ∨ c 0 = 1) →
      (0 < m → c m = 1) →
      let y : ℤ := ∑ k ∈ Finset.range (m + 1), c k * (b : ℤ) ^ k
      0 ≤ y ∧ ∀ d ∈ b.digits y.toNat, d = 0 ∨ d = 1 ∨ d = b - 2 ∨ d = b - 1 := by
  induction m with
  | zero =>
    intro c _ _ htop0 _
    dsimp only
    rw [Finset.sum_range_one, pow_zero, mul_one]
    rcases htop0 rfl with h0 | h1
    · rw [h0]
      exact ⟨le_rfl, fun d hd => by simp at hd⟩
    · rw [h1]
      refine ⟨by norm_num, fun d hd => ?_⟩
      have hdig : b.digits 1 = [1] := Nat.digits_of_lt b 1 (by omega) (by omega)
      rw [show (1 : ℤ).toNat = 1 by rfl, hdig] at hd
      simp only [List.mem_singleton] at hd
      exact Or.inr (Or.inl hd)
  | succ m' ih =>
    intro c hc0 hcmid _ htop
    dsimp only
    have hy_split : ∑ k ∈ Finset.range (m' + 2), c k * (b : ℤ) ^ k =
        c 0 + (b : ℤ) * (∑ k ∈ Finset.range (m' + 1), c (k + 1) * (b : ℤ) ^ k) := by
      rw [Finset.sum_range_succ', pow_zero, mul_one, add_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [pow_succ']
      ring
    set z : ℤ := ∑ k ∈ Finset.range (m' + 1), c (k + 1) * (b : ℤ) ^ k
    have hc1 : c 1 = 1 ∨ c 1 = -1 := by
      by_cases hm0 : m' = 0
      · subst hm0; exact Or.inl (htop (by omega))
      · exact hcmid 1 (by omega) (by omega)
    have hcm1 : ∀ k, 1 ≤ k → k < m' → c (k + 1) = 1 ∨ c (k + 1) = -1 := fun k hk1 hkm =>
      hcmid (k + 1) (by omega) (by omega)
    have htop1 : c (m' + 1) = 1 := htop (by omega)
    have hy_pos : 1 ≤ ∑ k ∈ Finset.range (m' + 2), c k * (b : ℤ) ^ k :=
      o243106_sum_pos hb (m' + 1) (by omega) c (by rcases hc0 with h | h | h | h <;> omega)
        (fun k hk1 hkm => by rcases hcmid k hk1 hkm with h | h <;> omega) htop1
    refine ⟨by linarith [hy_pos], ?_⟩
    rw [hy_split] at hy_pos ⊢
    rcases hc0 with h0 | h0 | h0 | h0
    · -- c 0 = -2: borrow 1 from z
      let c' : ℕ → ℤ := fun k => if k = 0 then c 1 - 1 else c (k + 1)
      have hc'0 : c' 0 = -2 ∨ c' 0 = -1 ∨ c' 0 = 0 ∨ c' 0 = 1 := by
        dsimp only [c']; simp only [↓reduceIte]
        rcases hc1 with h | h <;> omega
      have hc'mid : ∀ k, 1 ≤ k → k < m' → c' k = 1 ∨ c' k = -1 := by
        intro k hk1 hkm
        dsimp only [c']; rw [if_neg (by omega)]
        exact hcm1 k hk1 hkm
      have hc'top0 : m' = 0 → c' 0 = 0 ∨ c' 0 = 1 := by
        intro hm0; subst hm0
        dsimp only [c']; simp only [↓reduceIte, htop1]; left; ring
      have hc'top : 0 < m' → c' m' = 1 := by
        intro hm; dsimp only [c']; rw [if_neg (by omega)]; exact htop1
      have hzsub : ∑ k ∈ Finset.range (m' + 1), c' k * (b : ℤ) ^ k = z - 1 := by
        dsimp only [z]
        rw [Finset.sum_range_succ', Finset.sum_range_succ']
        have hmid_eq : ∑ k ∈ Finset.range m', c' (k + 1) * (b : ℤ) ^ (k + 1) =
            ∑ k ∈ Finset.range m', c (k + 2) * (b : ℤ) ^ (k + 1) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          dsimp only [c']; rw [if_neg (by omega)]
        rw [hmid_eq]
        dsimp only [c']; simp only [↓reduceIte, pow_zero, mul_one]; ring
      obtain ⟨hz1_nn, hz1_dig⟩ := ih c' hc'0 hc'mid hc'top0 hc'top
      rw [hzsub] at hz1_nn hz1_dig
      have hy_nat : (c 0 + (b : ℤ) * z).toNat = (b - 2) + b * (z - 1).toNat := by
        zify [show 2 ≤ b by omega]
        rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg hz1_nn, h0]
        ring
      have hy_nat_pos : 0 < (c 0 + (b : ℤ) * z).toNat := by omega
      rw [Nat.digits_def' (by omega : 1 < b) hy_nat_pos]
      have hmod : (c 0 + (b : ℤ) * z).toNat % b = b - 2 := by
        rw [hy_nat, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      have hdiv : (c 0 + (b : ℤ) * z).toNat / b = (z - 1).toNat := by
        rw [hy_nat, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
      rw [hmod, hdiv]
      intro d hd
      rcases List.mem_cons.mp hd with rfl | hd'
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact hz1_dig d hd'
    · -- c 0 = -1: borrow 1 from z
      let c' : ℕ → ℤ := fun k => if k = 0 then c 1 - 1 else c (k + 1)
      have hc'0 : c' 0 = -2 ∨ c' 0 = -1 ∨ c' 0 = 0 ∨ c' 0 = 1 := by
        dsimp only [c']; simp only [↓reduceIte]
        rcases hc1 with h | h <;> omega
      have hc'mid : ∀ k, 1 ≤ k → k < m' → c' k = 1 ∨ c' k = -1 := by
        intro k hk1 hkm
        dsimp only [c']; rw [if_neg (by omega)]
        exact hcm1 k hk1 hkm
      have hc'top0 : m' = 0 → c' 0 = 0 ∨ c' 0 = 1 := by
        intro hm0; subst hm0
        dsimp only [c']; simp only [↓reduceIte, htop1]; left; ring
      have hc'top : 0 < m' → c' m' = 1 := by
        intro hm; dsimp only [c']; rw [if_neg (by omega)]; exact htop1
      have hzsub : ∑ k ∈ Finset.range (m' + 1), c' k * (b : ℤ) ^ k = z - 1 := by
        dsimp only [z]
        rw [Finset.sum_range_succ', Finset.sum_range_succ']
        have hmid_eq : ∑ k ∈ Finset.range m', c' (k + 1) * (b : ℤ) ^ (k + 1) =
            ∑ k ∈ Finset.range m', c (k + 2) * (b : ℤ) ^ (k + 1) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          dsimp only [c']; rw [if_neg (by omega)]
        rw [hmid_eq]
        dsimp only [c']; simp only [↓reduceIte, pow_zero, mul_one]; ring
      obtain ⟨hz1_nn, hz1_dig⟩ := ih c' hc'0 hc'mid hc'top0 hc'top
      rw [hzsub] at hz1_nn hz1_dig
      have hy_nat : (c 0 + (b : ℤ) * z).toNat = (b - 1) + b * (z - 1).toNat := by
        zify [show 1 ≤ b by omega]
        rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg hz1_nn, h0]
        ring
      have hy_nat_pos : 0 < (c 0 + (b : ℤ) * z).toNat := by omega
      rw [Nat.digits_def' (by omega : 1 < b) hy_nat_pos]
      have hmod : (c 0 + (b : ℤ) * z).toNat % b = b - 1 := by
        rw [hy_nat, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      have hdiv : (c 0 + (b : ℤ) * z).toNat / b = (z - 1).toNat := by
        rw [hy_nat, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
      rw [hmod, hdiv]
      intro d hd
      rcases List.mem_cons.mp hd with rfl | hd'
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact hz1_dig d hd'
    · -- c 0 = 0
      obtain ⟨hz_nn, hz_dig⟩ := ih (fun k => c (k + 1))
        (by rcases hc1 with h | h <;> simp [h]) hcm1
        (fun hm0 => by subst hm0; exact Or.inr htop1) (fun _ => htop1)
      have hy_nat : (c 0 + (b : ℤ) * z).toNat = 0 + b * z.toNat := by
        zify
        rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg hz_nn, h0]
      have hy_nat_pos : 0 < (c 0 + (b : ℤ) * z).toNat := by omega
      rw [Nat.digits_def' (by omega : 1 < b) hy_nat_pos]
      have hmod : (c 0 + (b : ℤ) * z).toNat % b = 0 := by
        rw [hy_nat, zero_add, Nat.mul_mod_right]
      have hdiv : (c 0 + (b : ℤ) * z).toNat / b = z.toNat := by
        rw [hy_nat, zero_add, Nat.mul_div_cancel_left _ (by omega)]
      rw [hmod, hdiv]
      intro d hd
      rcases List.mem_cons.mp hd with rfl | hd'
      · exact Or.inl rfl
      · exact hz_dig d hd'
    · -- c 0 = 1
      obtain ⟨hz_nn, hz_dig⟩ := ih (fun k => c (k + 1))
        (by rcases hc1 with h | h <;> simp [h]) hcm1
        (fun hm0 => by subst hm0; exact Or.inr htop1) (fun _ => htop1)
      have hy_nat : (c 0 + (b : ℤ) * z).toNat = 1 + b * z.toNat := by
        zify
        rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg hz_nn, h0]
      have hy_nat_pos : 0 < (c 0 + (b : ℤ) * z).toNat := by omega
      rw [Nat.digits_def' (by omega : 1 < b) hy_nat_pos]
      have hmod : (c 0 + (b : ℤ) * z).toNat % b = 1 := by
        rw [hy_nat, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      have hdiv : (c 0 + (b : ℤ) * z).toNat / b = z.toNat := by
        rw [hy_nat, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
      rw [hmod, hdiv]
      intro d hd
      rcases List.mem_cons.mp hd with rfl | hd'
      · exact Or.inr (Or.inl rfl)
      · exact hz_dig d hd'

theorem digits_sum_restricted (b n : ℕ) (hb : b ≥ 5) :
    ∀ (σ : ℕ → Int) (hσ : ∀ k ∈ Icc 1 n, σ k = 1 ∨ σ k = -1),
      let x : Int := (Icc 1 n).sum fun k ↦ σ k * (b : Int) ^ k;
      ∀ d ∈ (b.digits x.natAbs), d = 0 ∨ d = 1 ∨ d = b - 2 ∨ d = b - 1 := by
  intro σ hσ x
  rcases n with _ | n'
  · have hx0 : x = 0 := by dsimp only [x]; simp
    rw [hx0]
    intro d hd
    simp at hd
  · set n := n' + 1
    set s : ℤ := σ n
    have hs : s = 1 ∨ s = -1 := hσ n (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
    let c : ℕ → ℤ := fun k => if k = 0 then 0 else s * σ k
    have hc0 : c 0 = -2 ∨ c 0 = -1 ∨ c 0 = 0 ∨ c 0 = 1 := by
      dsimp only [c]; simp
    have hcmid : ∀ k, 1 ≤ k → k < n → c k = 1 ∨ c k = -1 := by
      intro k hk1 hkn
      dsimp only [c]; rw [if_neg (by omega)]
      have hk := hσ k (Finset.mem_Icc.mpr ⟨hk1, le_of_lt hkn⟩)
      rcases hs with h1 | h1 <;> rcases hk with h2 | h2 <;> simp [h1, h2]
    have hctop : 0 < n → c n = 1 := by
      intro _
      dsimp only [c]; rw [if_neg (by omega)]
      rcases hs with h1 | h1 <;> simp [s, h1]
    have hsum_eq : ∑ k ∈ Finset.range (n + 1), c k * (b : ℤ) ^ k = s * x := by
      dsimp only [x]
      rw [Finset.sum_range_succ', Finset.mul_sum]
      have h0 : c 0 * (b : ℤ) ^ 0 = 0 := by dsimp only [c]; simp
      rw [h0, add_zero]
      have hIcc : Finset.Icc 1 n = (Finset.range n).image (· + 1) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
        constructor
        · intro ⟨h1, h2⟩; exact ⟨k - 1, by omega, by omega⟩
        · rintro ⟨m, hm, rfl⟩; omega
      rw [hIcc, Finset.sum_image (fun a _ b _ hab => by omega)]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [c]; rw [if_neg (by omega)]; ring
    obtain ⟨hy_nn, hy_dig⟩ := o243106_digits_aux hb n c hc0 hcmid (fun h0 => by omega) hctop
    rw [hsum_eq] at hy_nn hy_dig
    have hnatAbs : x.natAbs = (s * x).toNat := by
      rcases hs with h1 | h1
      · rw [h1, one_mul] at hy_nn ⊢; omega
      · rw [h1] at hy_nn ⊢; omega
    rw [hnatAbs]
    exact hy_dig

end OpenProofs.OeisA243106
