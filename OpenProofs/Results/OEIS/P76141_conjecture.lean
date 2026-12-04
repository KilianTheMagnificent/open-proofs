import FormalConjectures.OEIS.«76141»

/-!
# `OeisA76141.conjecture`

Upstream: `OeisA76141.conjecture` (category research solved), `FormalConjectures/OEIS/76141.lean` line 80.
Proof idea: For `n = 0`, `a 0 = 1` directly. For `n ≥ 1` of binary length `L`, each occurrence of
`binaryPattern n` as a prefix of a tail of `binaryPattern (n ^ 2)` yields a shift `k` with
`(n ^ 2 / 2 ^ k) % 2 ^ L = n`, and distinct tail indices give distinct shifts `k₁ < k₂`.
We prove no such pair `k₁ < k₂` can exist by strong induction on `n`: for `n = 1` any `k₂ ≥ 1`
gives quotient `0`; for even `n = 2 * m`, `k₁ = 0` is impossible by coprimality of `2 ^ (L - 1)`
with `2 * m - 1`, and dividing by `2` reduces `(n, L, k₁, k₂)` to `(m, L - 1, k₁ - 1, k₂ - 1)`.
For odd `n ≥ 3`, `1 ≤ k₁ < k₂ < L`; writing `d = k₂ - k₁`, `b = L - d`, `n = w * 2 ^ d + r`,
and `n = u * 2 ^ b + w`, the integer `B = (q₂ * 2 ^ b + w) * 2 ^ k₁ - w ^ 2` satisfies
`B * 2 ^ (2 * d) = (2 * w - 2 ^ k₁) * r * 2 ^ d + r ^ 2 - r * 2 ^ k₁ - s₁`, which forces
`0 < B + s₁ < 2 ^ (b + 1)`, whereas expanding `n ^ 2 = (u * 2 ^ b + w) ^ 2` shows
`2 ^ (b + 1) ∣ B + s₁`, a contradiction.
-/

open OeisA76141

namespace OpenProofs.OeisA76141

private lemma exists_getElem_of_one_le_countP {α : Type*} (p : α → Bool) :
    ∀ (l : List α), 1 ≤ l.countP p →
      ∃ i, ∃ (hi : i < l.length), p l[i] = true
  | [], h => by simp at h
  | x :: xs, h => by
    cases hx : p x with
    | true =>
      exact ⟨0, by simp, by simpa using hx⟩
    | false =>
      rw [List.countP_cons, hx] at h
      have hxs : 1 ≤ xs.countP p := by simpa using h
      rcases exists_getElem_of_one_le_countP p xs hxs with ⟨i, hi, hpi⟩
      exact ⟨i + 1, by simp [hi], by simpa using hpi⟩

private lemma exists_lt_of_two_le_countP {α : Type*} (p : α → Bool) :
    ∀ (l : List α), 2 ≤ l.countP p →
      ∃ i j, i < j ∧ ∃ (hi : i < l.length) (hj : j < l.length),
        p l[i] = true ∧ p l[j] = true
  | [], h => by simp at h
  | x :: xs, h => by
    cases hx : p x with
    | true =>
      rw [List.countP_cons, hx] at h
      have hxs : 1 ≤ xs.countP p := by
        simp only [↓reduceIte] at h
        omega
      rcases exists_getElem_of_one_le_countP p xs hxs with ⟨j, hj, hpj⟩
      exact ⟨0, j + 1, Nat.zero_lt_succ j, by simp, by simp [hj],
        by simpa using hx, by simpa using hpj⟩
    | false =>
      rw [List.countP_cons, hx] at h
      have hxs : 2 ≤ xs.countP p := by simpa using h
      rcases exists_lt_of_two_le_countP p xs hxs with ⟨i, j, hij, hi, hj, hpi, hpj⟩
      exact ⟨i + 1, j + 1, Nat.succ_lt_succ hij, by simp [hi], by simp [hj],
        by simpa using hpi, by simpa using hpj⟩

private lemma exists_append_of_isPrefixOf {α : Type*} [BEq α] [LawfulBEq α] :
    ∀ (l₁ l₂ : List α), l₁.isPrefixOf l₂ = true → ∃ t, l₁ ++ t = l₂
  | [], l₂, _ => ⟨l₂, rfl⟩
  | _ :: _, [], h => by simp [List.isPrefixOf] at h
  | a :: l₁, b :: l₂, h => by
    simp only [List.isPrefixOf, Bool.and_eq_true, beq_iff_eq] at h
    rcases exists_append_of_isPrefixOf l₁ l₂ h.2 with ⟨t, ht⟩
    exact ⟨t, by simp [h.1, ht]⟩

private lemma drop_digits (b : ℕ) (hb : 1 < b) :
    ∀ (k m : ℕ), (Nat.digits b m).drop k = Nat.digits b (m / b ^ k)
  | 0, m => by simp
  | k + 1, m => by
    by_cases hm : m = 0
    · subst hm
      simp
    · rw [Nat.digits_def' hb (Nat.pos_of_ne_zero hm), List.drop_succ_cons,
        drop_digits b hb k (m / b), Nat.div_div_eq_div_mul, ← pow_succ']

private lemma ofDigits_take_digits (b : ℕ) (hb : 1 < b) :
    ∀ (L m : ℕ), Nat.ofDigits b ((Nat.digits b m).take L) = m % b ^ L
  | 0, m => by simp [Nat.mod_one]
  | L + 1, m => by
    by_cases hm : m = 0
    · subst hm
      simp
    · rw [Nat.digits_def' hb (Nat.pos_of_ne_zero hm), List.take_succ_cons,
        Nat.ofDigits_cons, ofDigits_take_digits b hb L (m / b)]
      rw [pow_succ']
      have h1 : m = b * (m / b) + m % b := (Nat.div_add_mod m b).symm
      have h2 : m / b = b ^ L * (m / b / b ^ L) + m / b % b ^ L :=
        (Nat.div_add_mod (m / b) (b ^ L)).symm
      have hlt : m % b + b * (m / b % b ^ L) < b * b ^ L := by
        have hm1 : m % b < b := Nat.mod_lt m (by omega)
        have hm2 : m / b % b ^ L < b ^ L := Nat.mod_lt _ (pow_pos (by omega) L)
        nlinarith
      calc
        m % b + b * (m / b % b ^ L)
            = (m % b + b * (m / b % b ^ L)) % (b * b ^ L) := (Nat.mod_eq_of_lt hlt).symm
        _ = (b * b ^ L * (m / b / b ^ L) + (m % b + b * (m / b % b ^ L))) % (b * b ^ L) := by
            rw [Nat.mul_add_mod]
        _ = m % (b * b ^ L) := by
            congr 1
            nlinarith

private lemma take_drop_of_isPrefixOf_drop_reverse {D d : List ℕ} {i : ℕ}
    (hd : 0 < d.length)
    (hpre : d.reverse.isPrefixOf (D.reverse.drop i) = true) :
    i + d.length ≤ D.length ∧ (D.drop (D.length - d.length - i)).take d.length = d := by
  rcases exists_append_of_isPrefixOf d.reverse (D.reverse.drop i) hpre with ⟨t, ht⟩
  have hlen_eq : d.length + t.length = D.length - i := by
    have := congrArg List.length ht
    simpa using this
  have hi_le : i + d.length ≤ D.length := by omega
  refine ⟨hi_le, ?_⟩
  set k := D.length - d.length - i
  apply List.ext_getElem
  · simp only [List.length_take, List.length_drop]
    omega
  · intro idx hidx₁ hidx₂
    have hidx : idx < d.length := hidx₂
    have h1 : ((D.drop k).take d.length)[idx] = D[k + idx]'(by omega) := by
      simp [List.getElem_take, List.getElem_drop]
    have hj : d.length - 1 - idx < (d.reverse ++ t).length := by
      simp only [List.length_append, List.length_reverse]
      omega
    have hget := congrArg (fun l => l[d.length - 1 - idx]?) ht
    have hleft : (d.reverse ++ t)[d.length - 1 - idx]? = some d[idx] := by
      rw [List.getElem?_eq_getElem hj]
      rw [List.getElem_append_left (by simp; omega)]
      rw [List.getElem_reverse]
      congr 2
      omega
    have hright : (D.reverse.drop i)[d.length - 1 - idx]? = some (D[k + idx]'(by omega)) := by
      have hj2 : d.length - 1 - idx < (D.reverse.drop i).length := by
        rw [← ht]; exact hj
      rw [List.getElem?_eq_getElem hj2, List.getElem_drop, List.getElem_reverse]
      congr 2
      omega
    rw [hleft, hright] at hget
    have hval : d[idx] = D[k + idx]'(by omega) := Option.some.inj hget
    rw [h1, ← hval]

private lemma odd_core_contradiction {n L k₁ k₂ d b q₁ q₂ s₁ w r u : ℕ}
    (hk1_pos : 1 ≤ k₁) (hd : 1 ≤ d) (hb_gt : k₁ < b)
    (hk2_eq : k₂ = k₁ + d) (hL_eq : L = b + d)
    (hs₁_lt : s₁ < 2 ^ k₁) (hr_pos : 1 ≤ r) (hr_lt : r < 2 ^ d)
    (hw_lo : 2 ^ (b - 1) ≤ w) (hw_hi : w < 2 ^ b)
    (hn_wr : n = w * 2 ^ d + r) (hn_uw : n = u * 2 ^ b + w)
    (hsq1 : n ^ 2 = q₁ * 2 ^ (k₁ + L) + n * 2 ^ k₁ + s₁)
    (hsq3 : n ^ 2 = q₂ * 2 ^ (k₂ + L) + n * 2 ^ k₂ + r * 2 ^ k₁ + s₁) : False := by
  let B : ℤ := ((q₂ : ℤ) * (2 : ℤ) ^ b + (w : ℤ)) * (2 : ℤ) ^ k₁ - (w : ℤ) ^ 2
  have hB_def : B = ((q₂ : ℤ) * (2 : ℤ) ^ b + (w : ℤ)) * (2 : ℤ) ^ k₁ - (w : ℤ) ^ 2 := rfl
  have hB_eq :
      B * (2 : ℤ) ^ (2 * d) =
        (2 * (w : ℤ) - (2 : ℤ) ^ k₁) * (r : ℤ) * (2 : ℤ) ^ d + (r : ℤ) ^ 2 -
          (r : ℤ) * (2 : ℤ) ^ k₁ - (s₁ : ℤ) := by
    have hsq3Z : (n : ℤ) ^ 2 =
        (q₂ : ℤ) * (2 : ℤ) ^ (k₂ + L) + (n : ℤ) * (2 : ℤ) ^ k₂ +
          (r : ℤ) * (2 : ℤ) ^ k₁ + (s₁ : ℤ) := by exact_mod_cast hsq3
    have hn_wrZ : (n : ℤ) = (w : ℤ) * (2 : ℤ) ^ d + (r : ℤ) := by exact_mod_cast hn_wr
    have hp1 : (2 : ℤ) ^ (k₂ + L) = (2 : ℤ) ^ b * (2 : ℤ) ^ k₁ * (2 : ℤ) ^ (2 * d) := by
      have : k₂ + L = b + k₁ + 2 * d := by omega
      rw [this, pow_add, pow_add]
    have hp2 : (2 : ℤ) ^ k₂ = (2 : ℤ) ^ k₁ * (2 : ℤ) ^ d := by
      rw [hk2_eq, pow_add]
    have hp3 : (2 : ℤ) ^ (2 * d) = (2 : ℤ) ^ d * (2 : ℤ) ^ d := by
      rw [two_mul, pow_add]
    rw [hp1, hp2, hn_wrZ] at hsq3Z
    rw [hp3] at hsq3Z ⊢
    rw [hB_def]
    linear_combination -hsq3Z
  have h2k_le_w : (2 : ℤ) ^ k₁ ≤ (w : ℤ) := by
    have h1' : 2 ^ k₁ ≤ 2 ^ (b - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have h2' : 2 ^ k₁ ≤ w := le_trans h1' hw_lo
    exact_mod_cast h2'
  have h2d_ge2 : (2 : ℤ) ≤ (2 : ℤ) ^ d := by
    have : 2 ^ 1 ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hd
    simpa using (show (2 ^ 1 : ℤ) ≤ (2 : ℤ) ^ d by exact_mod_cast this)
  have h2k_pos : (0 : ℤ) < (2 : ℤ) ^ k₁ := pow_pos (by norm_num) k₁
  have h2d_pos : (0 : ℤ) < (2 : ℤ) ^ d := pow_pos (by norm_num) d
  have h22d_pos : (0 : ℤ) < (2 : ℤ) ^ (2 * d) := pow_pos (by norm_num) (2 * d)
  have hr_posZ : (1 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr_pos
  have hr_ltZ : (r : ℤ) < (2 : ℤ) ^ d := by exact_mod_cast hr_lt
  have hs1_ltZ : (s₁ : ℤ) < (2 : ℤ) ^ k₁ := by exact_mod_cast hs₁_lt
  have hs1_nonneg : (0 : ℤ) ≤ (s₁ : ℤ) := Nat.cast_nonneg s₁
  have hw_ltZ : (w : ℤ) < (2 : ℤ) ^ b := by exact_mod_cast hw_hi
  have hB_pos : (0 : ℤ) < B := by
    have hmul_pos : (0 : ℤ) < B * (2 : ℤ) ^ (2 * d) := by
      rw [hB_eq]
      have hcoef : (2 : ℤ) ^ k₁ ≤ 2 * (w : ℤ) - (2 : ℤ) ^ k₁ := by linarith only [h2k_le_w]
      have hprod1 : (2 : ℤ) ^ k₁ * (r : ℤ) ≤ (2 * (w : ℤ) - (2 : ℤ) ^ k₁) * (r : ℤ) :=
        mul_le_mul_of_nonneg_right hcoef (by linarith only [hr_posZ])
      have hprod2 : (2 : ℤ) ^ k₁ * (r : ℤ) * 2 ≤
          (2 * (w : ℤ) - (2 : ℤ) ^ k₁) * (r : ℤ) * (2 : ℤ) ^ d := by
        have h1 : (2 : ℤ) ^ k₁ * (r : ℤ) * 2 ≤ (2 * (w : ℤ) - (2 : ℤ) ^ k₁) * (r : ℤ) * 2 :=
          mul_le_mul_of_nonneg_right hprod1 (by norm_num)
        have hnonneg : (0 : ℤ) ≤ (2 * (w : ℤ) - (2 : ℤ) ^ k₁) * (r : ℤ) := by
          have : (0 : ℤ) ≤ (2 : ℤ) ^ k₁ * (r : ℤ) :=
            mul_nonneg (le_of_lt h2k_pos) (by linarith only [hr_posZ])
          linarith only [hprod1, this]
        have h2 : (2 * (w : ℤ) - (2 : ℤ) ^ k₁) * (r : ℤ) * 2 ≤
            (2 * (w : ℤ) - (2 : ℤ) ^ k₁) * (r : ℤ) * (2 : ℤ) ^ d :=
          mul_le_mul_of_nonneg_left h2d_ge2 hnonneg
        linarith only [h1, h2]
      have hr2_pos : (0 : ℤ) < (r : ℤ) ^ 2 := by
        rw [sq]
        exact mul_pos (by linarith only [hr_posZ]) (by linarith only [hr_posZ])
      have h2kr : (2 : ℤ) ^ k₁ ≤ (r : ℤ) * (2 : ℤ) ^ k₁ :=
        le_mul_of_one_le_left (le_of_lt h2k_pos) hr_posZ
      linarith only [hprod2, hr2_pos, h2kr, hs1_ltZ]
    exact pos_of_mul_pos_left hmul_pos (le_of_lt h22d_pos)
  have hB_add_pos : (0 : ℤ) < B + (s₁ : ℤ) := by linarith only [hB_pos, hs1_nonneg]
  have hB_add_lt : B + (s₁ : ℤ) < (2 : ℤ) ^ (b + 1) := by
    have hmul_lt : B * (2 : ℤ) ^ (2 * d) <
        (2 * (w : ℤ) - (2 : ℤ) ^ k₁ + 1) * (2 : ℤ) ^ (2 * d) := by
      rw [hB_eq]
      have hp3 : (2 : ℤ) ^ (2 * d) = (2 : ℤ) ^ d * (2 : ℤ) ^ d := by rw [two_mul, pow_add]
      have hcoef_pos : (0 : ℤ) < 2 * (w : ℤ) - (2 : ℤ) ^ k₁ := by linarith only [h2k_le_w, h2k_pos]
      have hterm1 : (2 * (w : ℤ) - (2 : ℤ) ^ k₁) * (r : ℤ) * (2 : ℤ) ^ d <
          (2 * (w : ℤ) - (2 : ℤ) ^ k₁) * (2 : ℤ) ^ (2 * d) := by
        rw [hp3, mul_assoc]
        have hlt_rd : (r : ℤ) * (2 : ℤ) ^ d < (2 : ℤ) ^ d * (2 : ℤ) ^ d :=
          mul_lt_mul_of_pos_right hr_ltZ h2d_pos
        exact mul_lt_mul_of_pos_left hlt_rd hcoef_pos
      have hterm2 : (r : ℤ) ^ 2 < (2 : ℤ) ^ (2 * d) := by
        rw [hp3, sq]
        exact mul_lt_mul'' hr_ltZ hr_ltZ (by linarith only [hr_posZ]) (by linarith only [hr_posZ])
      have hterm3 : (0 : ℤ) ≤ (r : ℤ) * (2 : ℤ) ^ k₁ + (s₁ : ℤ) := by
        have : (0 : ℤ) ≤ (r : ℤ) * (2 : ℤ) ^ k₁ :=
          mul_nonneg (by linarith only [hr_posZ]) (le_of_lt h2k_pos)
        linarith only [this, hs1_nonneg]
      linarith only [hterm1, hterm2, hterm3]
    have hB_lt : B < 2 * (w : ℤ) - (2 : ℤ) ^ k₁ + 1 :=
      lt_of_mul_lt_mul_right hmul_lt (le_of_lt h22d_pos)
    have hB_le : B ≤ 2 * (w : ℤ) - (2 : ℤ) ^ k₁ := Int.le_of_lt_add_one hB_lt
    have hs1_le : (s₁ : ℤ) ≤ (2 : ℤ) ^ k₁ - 1 := Int.le_sub_one_of_lt hs1_ltZ
    have hpow_b1 : (2 : ℤ) ^ (b + 1) = 2 * (2 : ℤ) ^ b := by rw [pow_succ]; ring
    linarith only [hB_le, hs1_le, hw_ltZ, hpow_b1]
  let M : ℤ :=
    (q₂ : ℤ) * (2 : ℤ) ^ (k₁ - 1) + (u : ℤ) ^ 2 * (2 : ℤ) ^ (b - 1) + (u : ℤ) * (w : ℤ) -
      (q₁ : ℤ) * (2 : ℤ) ^ (k₁ + d - 1) - (u : ℤ) * (2 : ℤ) ^ (k₁ - 1)
  have hdiv_eq : B + (s₁ : ℤ) = (2 : ℤ) ^ (b + 1) * M := by
    have hsq1Z : (n : ℤ) ^ 2 =
        (q₁ : ℤ) * (2 : ℤ) ^ (k₁ + L) + (n : ℤ) * (2 : ℤ) ^ k₁ + (s₁ : ℤ) := by
      exact_mod_cast hsq1
    have hn_uwZ : (n : ℤ) = (u : ℤ) * (2 : ℤ) ^ b + (w : ℤ) := by exact_mod_cast hn_uw
    rw [hn_uwZ] at hsq1Z
    have hp_bk1 : (2 : ℤ) ^ b * (2 : ℤ) ^ k₁ = (2 : ℤ) ^ (b + 1) * (2 : ℤ) ^ (k₁ - 1) := by
      rw [← pow_add, ← pow_add]
      congr 1
      omega
    have hp_2b : (2 : ℤ) ^ b * (2 : ℤ) ^ b = (2 : ℤ) ^ (b + 1) * (2 : ℤ) ^ (b - 1) := by
      rw [← pow_add, ← pow_add]
      congr 1
      omega
    have hp_b1 : (2 : ℤ) ^ (b + 1) = 2 * (2 : ℤ) ^ b := by rw [pow_succ]; ring
    have hp_k1L : (2 : ℤ) ^ (k₁ + L) = (2 : ℤ) ^ (b + 1) * (2 : ℤ) ^ (k₁ + d - 1) := by
      rw [← pow_add]
      congr 1
      omega
    rw [hp_k1L] at hsq1Z
    dsimp only [B, M]
    linear_combination -hsq1Z + (q₂ : ℤ) * hp_bk1 + (u : ℤ) ^ 2 * hp_2b - (u : ℤ) * hp_bk1 -
      (u : ℤ) * (w : ℤ) * hp_b1
  have h2b1_pos : (0 : ℤ) < (2 : ℤ) ^ (b + 1) := pow_pos (by norm_num) (b + 1)
  rw [hdiv_eq] at hB_add_pos hB_add_lt
  have hM_pos : (0 : ℤ) < M := pos_of_mul_pos_right hB_add_pos (le_of_lt h2b1_pos)
  have hM_lt : M < 1 := by
    have : (2 : ℤ) ^ (b + 1) * M < (2 : ℤ) ^ (b + 1) * 1 := by simpa using hB_add_lt
    exact lt_of_mul_lt_mul_left this (le_of_lt h2b1_pos)
  have hM_ge1 : (1 : ℤ) ≤ M := by
    simpa using Int.add_one_le_of_lt hM_pos
  linarith only [hM_ge1, hM_lt]

private lemma no_two_shifts_odd {n L k₁ k₂ : ℕ}
    (hn3 : 3 ≤ n) (hodd : n % 2 = 1)
    (hL1 : 2 ^ (L - 1) ≤ n) (hL2 : n < 2 ^ L)
    (hk12 : k₁ < k₂)
    (h1 : (n ^ 2 / 2 ^ k₁) % 2 ^ L = n)
    (h2 : (n ^ 2 / 2 ^ k₂) % 2 ^ L = n) : False := by
  have hLge2 : 2 ≤ L := by
    by_contra hlt
    have hLle1 : L ≤ 1 := by omega
    have : 2 ^ L ≤ 2 := by
      calc 2 ^ L ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide) hLle1
        _ = 2 := by norm_num
    omega
  have hk2_lt_L : k₂ < L := by
    have hle : n ≤ n ^ 2 / 2 ^ k₂ := by
      calc n = n ^ 2 / 2 ^ k₂ % 2 ^ L := h2.symm
        _ ≤ n ^ 2 / 2 ^ k₂ := Nat.mod_le _ _
    have hmul : n * 2 ^ k₂ ≤ n ^ 2 :=
      (Nat.le_div_iff_mul_le (pow_pos (by decide : 0 < 2) k₂)).mp hle
    have h2k : 2 ^ k₂ ≤ n := by nlinarith
    have hpow_lt : 2 ^ k₂ < 2 ^ L := lt_of_le_of_lt h2k hL2
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow_lt
  have hk1_pos : 1 ≤ k₁ := by
    by_contra hlt
    have hk1_zero : k₁ = 0 := by omega
    rw [hk1_zero, pow_zero, Nat.div_one] at h1
    have hdiv_eq : n ^ 2 = n ^ 2 / 2 ^ L * 2 ^ L + n := by
      have := (Nat.div_add_mod (n ^ 2) (2 ^ L)).symm
      rw [h1, mul_comm] at this
      exact this
    have hdvd_prod : 2 ^ L ∣ n * (n - 1) := by
      refine ⟨n ^ 2 / 2 ^ L, ?_⟩
      have hn1 : 1 ≤ n := by omega
      zify [hn1] at hdiv_eq ⊢
      nlinarith
    have hcop : Nat.Coprime (2 ^ L) n :=
      (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hodd)).pow_left L
    have hdvd_sub : 2 ^ L ∣ n - 1 := hcop.dvd_of_dvd_mul_left hdvd_prod
    have hle : 2 ^ L ≤ n - 1 := Nat.le_of_dvd (by omega) hdvd_sub
    omega
  set d := k₂ - k₁
  set b := L - d
  have hd : 1 ≤ d := by omega
  have hk2_eq : k₂ = k₁ + d := by omega
  have hb_gt : k₁ < b := by omega
  have hL_eq : L = b + d := by omega
  set q₁ := n ^ 2 / 2 ^ (k₁ + L)
  set s₁ := n ^ 2 % 2 ^ k₁
  set q₂ := n ^ 2 / 2 ^ (k₂ + L)
  set w := n / 2 ^ d
  set r := n % 2 ^ d
  set u := q₁ % 2 ^ d
  have hs₁_lt : s₁ < 2 ^ k₁ := Nat.mod_lt _ (pow_pos (by decide : 0 < 2) k₁)
  have hr_lt : r < 2 ^ d := Nat.mod_lt _ (pow_pos (by decide : 0 < 2) d)
  have hu_lt : u < 2 ^ d := Nat.mod_lt _ (pow_pos (by decide : 0 < 2) d)
  have hn_wr : n = w * 2 ^ d + r := by
    rw [mul_comm]
    exact (Nat.div_add_mod n (2 ^ d)).symm
  have hw_lo : 2 ^ (b - 1) ≤ w := by
    rw [Nat.le_div_iff_mul_le (pow_pos (by decide : 0 < 2) d)]
    have hexp : b - 1 + d = L - 1 := by omega
    rw [← pow_add, hexp]
    exact hL1
  have hw_hi : w < 2 ^ b := by
    rw [Nat.div_lt_iff_lt_mul (pow_pos (by decide : 0 < 2) d), ← pow_add, ← hL_eq]
    exact hL2
  have hr_pos : 1 ≤ r := by
    have h2dvd : 2 ∣ 2 ^ d := by
      have : d = (d - 1) + 1 := by omega
      rw [this, pow_succ]
      exact dvd_mul_left 2 _
    have hrmod : r % 2 = 1 := by
      rw [Nat.mod_mod_of_dvd n h2dvd]
      exact hodd
    omega
  have hdiv1 : n ^ 2 / 2 ^ k₁ = q₁ * 2 ^ L + n := by
    have hq1_def : q₁ = (n ^ 2 / 2 ^ k₁) / 2 ^ L := by
      show n ^ 2 / 2 ^ (k₁ + L) = (n ^ 2 / 2 ^ k₁) / 2 ^ L
      rw [Nat.div_div_eq_div_mul, ← pow_add]
    have hda := (Nat.div_add_mod (n ^ 2 / 2 ^ k₁) (2 ^ L)).symm
    rw [h1, ← hq1_def, mul_comm] at hda
    exact hda
  have hdiv2 : n ^ 2 / 2 ^ k₂ = q₂ * 2 ^ L + n := by
    have hq2_def : q₂ = (n ^ 2 / 2 ^ k₂) / 2 ^ L := by
      show n ^ 2 / 2 ^ (k₂ + L) = (n ^ 2 / 2 ^ k₂) / 2 ^ L
      rw [Nat.div_div_eq_div_mul, ← pow_add]
    have hda := (Nat.div_add_mod (n ^ 2 / 2 ^ k₂) (2 ^ L)).symm
    rw [h2, ← hq2_def, mul_comm] at hda
    exact hda
  have hsq1 : n ^ 2 = q₁ * 2 ^ (k₁ + L) + n * 2 ^ k₁ + s₁ := by
    have hda := (Nat.div_add_mod (n ^ 2) (2 ^ k₁)).symm
    rw [hdiv1] at hda
    calc
      n ^ 2 = 2 ^ k₁ * (q₁ * 2 ^ L + n) + s₁ := hda
      _ = q₁ * (2 ^ k₁ * 2 ^ L) + n * 2 ^ k₁ + s₁ := by ring
      _ = q₁ * 2 ^ (k₁ + L) + n * 2 ^ k₁ + s₁ := by rw [pow_add]
  have hq2n_eq : q₂ * 2 ^ L + n = q₁ * 2 ^ b + w := by
    have hstep1 : q₂ * 2 ^ L + n = (q₁ * 2 ^ L + n) / 2 ^ d := by
      rw [← hdiv2, ← hdiv1, Nat.div_div_eq_div_mul, ← pow_add, ← hk2_eq]
    rw [hstep1]
    have hnum : q₁ * 2 ^ L + n = 2 ^ d * (q₁ * 2 ^ b + w) + r := by
      rw [hL_eq, pow_add, hn_wr]
      ring
    rw [hnum, Nat.mul_add_div (pow_pos (by decide : 0 < 2) d), Nat.div_eq_of_lt hr_lt, add_zero]
  have hq1_div : q₁ = q₁ / 2 ^ d * 2 ^ d + u := by
    rw [mul_comm]
    exact (Nat.div_add_mod q₁ (2 ^ d)).symm
  have hcomp : 2 ^ L * q₂ + n = 2 ^ L * (q₁ / 2 ^ d) + (u * 2 ^ b + w) := by
    calc
      2 ^ L * q₂ + n = q₂ * 2 ^ L + n := by ring
      _ = q₁ * 2 ^ b + w := hq2n_eq
      _ = (q₁ / 2 ^ d * 2 ^ d + u) * 2 ^ b + w := by rw [← hq1_div]
      _ = 2 ^ b * 2 ^ d * (q₁ / 2 ^ d) + (u * 2 ^ b + w) := by ring
      _ = 2 ^ L * (q₁ / 2 ^ d) + (u * 2 ^ b + w) := by rw [← pow_add, ← hL_eq]
  have huw_lt : u * 2 ^ b + w < 2 ^ L := by
    rw [hL_eq, pow_add]
    have hu1 : u + 1 ≤ 2 ^ d := hu_lt
    nlinarith
  have hn_uw : n = u * 2 ^ b + w := by
    have hmod := congrArg (· % 2 ^ L) hcomp
    simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt hL2, Nat.mod_eq_of_lt huw_lt] at hmod
    exact hmod
  have hq1_eq : q₁ = q₂ * 2 ^ d + u := by
    have hdiv := congrArg (· / 2 ^ L) hcomp
    have hposL : 0 < 2 ^ L := pow_pos (by decide : 0 < 2) L
    simp only [Nat.mul_add_div hposL, Nat.div_eq_of_lt hL2, Nat.div_eq_of_lt huw_lt,
      add_zero] at hdiv
    rw [← hdiv] at hq1_div
    exact hq1_div
  have hsq3 : n ^ 2 = q₂ * 2 ^ (k₂ + L) + n * 2 ^ k₂ + r * 2 ^ k₁ + s₁ := by
    have hun : u * 2 ^ L + n = n * 2 ^ d + r := by
      calc
        u * 2 ^ L + n = u * (2 ^ b * 2 ^ d) + (w * 2 ^ d + r) := by
          rw [hL_eq, pow_add, ← hn_wr]
        _ = (u * 2 ^ b + w) * 2 ^ d + r := by ring
        _ = n * 2 ^ d + r := by rw [← hn_uw]
    calc
      n ^ 2 = q₁ * 2 ^ (k₁ + L) + n * 2 ^ k₁ + s₁ := hsq1
      _ = (q₂ * 2 ^ d + u) * (2 ^ k₁ * 2 ^ L) + n * 2 ^ k₁ + s₁ := by rw [hq1_eq, pow_add]
      _ = q₂ * (2 ^ k₁ * 2 ^ d * 2 ^ L) + (u * 2 ^ L + n) * 2 ^ k₁ + s₁ := by ring
      _ = q₂ * (2 ^ (k₁ + d) * 2 ^ L) + (n * 2 ^ d + r) * 2 ^ k₁ + s₁ := by rw [pow_add, hun]
      _ = q₂ * 2 ^ (k₂ + L) + n * (2 ^ k₁ * 2 ^ d) + r * 2 ^ k₁ + s₁ := by
          rw [← hk2_eq, pow_add]; ring
      _ = q₂ * 2 ^ (k₂ + L) + n * 2 ^ k₂ + r * 2 ^ k₁ + s₁ := by rw [← pow_add, ← hk2_eq]
  exact odd_core_contradiction hk1_pos hd hb_gt hk2_eq hL_eq hs₁_lt hr_pos hr_lt hw_lo hw_hi
    hn_wr hn_uw hsq1 hsq3

private lemma no_two_shifts :
    ∀ (n : ℕ), 1 ≤ n → ∀ (L k₁ k₂ : ℕ),
      2 ^ (L - 1) ≤ n → n < 2 ^ L → k₁ < k₂ →
      (n ^ 2 / 2 ^ k₁) % 2 ^ L = n → (n ^ 2 / 2 ^ k₂) % 2 ^ L = n → False := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn1 L k₁ k₂ hL1 hL2 hk12 h1 h2
    by_cases hn_eq1 : n = 1
    · subst hn_eq1
      have hk2_pos : 1 ≤ k₂ := by omega
      have h2k2 : 2 ≤ 2 ^ k₂ := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ k₂ := Nat.pow_le_pow_right (by decide) hk2_pos
      have hzero : 1 ^ 2 / 2 ^ k₂ = 0 := Nat.div_eq_of_lt (by omega)
      rw [hzero, Nat.zero_mod] at h2
      omega
    · by_cases heven : n % 2 = 0
      · set m := n / 2
        have hn_eq : n = 2 * m := by omega
        have hm_pos : 1 ≤ m := by omega
        have hm_lt : m < n := by omega
        have hLge2 : 2 ≤ L := by
          by_contra hlt
          have hLle1 : L ≤ 1 := by omega
          have : 2 ^ L ≤ 2 := by
            calc 2 ^ L ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide) hLle1
              _ = 2 := by norm_num
          have : 2 ≤ n := by omega
          omega
        set Lm := L - 1
        have hL_eq : L = Lm + 1 := by omega
        have h2L_eq : 2 ^ L = 2 * 2 ^ Lm := by rw [hL_eq, pow_succ']
        have hm_L1 : 2 ^ (Lm - 1) ≤ m := by
          by_cases hLm1 : Lm = 1
          · rw [hLm1]; simpa using hm_pos
          · have h2Lm : 2 ^ (L - 1) = 2 * 2 ^ (Lm - 1) := by
              have : L - 1 = (Lm - 1) + 1 := by omega
              rw [this, pow_succ']
            rw [h2Lm, hn_eq] at hL1
            omega
        have hm_L2 : m < 2 ^ Lm := by
          rw [h2L_eq, hn_eq] at hL2
          omega
        have hk1_pos : 1 ≤ k₁ := by
          by_contra hlt
          have hk1_zero : k₁ = 0 := by omega
          rw [hk1_zero, pow_zero, Nat.div_one, hn_eq, h2L_eq] at h1
          have hdiv_eq : (2 * m) ^ 2 = (2 * m) ^ 2 / (2 * 2 ^ Lm) * (2 * 2 ^ Lm) + 2 * m := by
            have := (Nat.div_add_mod ((2 * m) ^ 2) (2 * 2 ^ Lm)).symm
            rw [h1, mul_comm (2 * 2 ^ Lm)] at this
            exact this
          have hdvd_prod : 2 ^ Lm ∣ m * (2 * m - 1) := by
            refine ⟨(2 * m) ^ 2 / (2 * 2 ^ Lm), ?_⟩
            have h2m1 : 1 ≤ 2 * m := by omega
            zify [h2m1] at hdiv_eq ⊢
            nlinarith
          have hodd_2m1 : (2 * m - 1) % 2 = 1 := by omega
          have hcop : Nat.Coprime (2 ^ Lm) (2 * m - 1) :=
            (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hodd_2m1)).pow_left Lm
          have hdvd_m : 2 ^ Lm ∣ m := hcop.dvd_of_dvd_mul_right hdvd_prod
          have hle : 2 ^ Lm ≤ m := Nat.le_of_dvd hm_pos hdvd_m
          omega
        have reduce_shift : ∀ {k : ℕ}, 1 ≤ k →
            (n ^ 2 / 2 ^ k) % 2 ^ L = n → (m ^ 2 / 2 ^ (k - 1)) % 2 ^ Lm = m := by
          intro k hk hshift
          set x := n ^ 2 / 2 ^ k
          have hx_mod : x % (2 * 2 ^ Lm) = 2 * m := by
            simpa [x, hn_eq, h2L_eq] using hshift
          have hx_half : x / 2 = m ^ 2 / 2 ^ (k - 1) := by
            show (n ^ 2 / 2 ^ k) / 2 = m ^ 2 / 2 ^ (k - 1)
            rw [Nat.div_div_eq_div_mul, hn_eq]
            have hnum : (2 * m) ^ 2 = 4 * m ^ 2 := by ring
            have hden : 2 ^ k * 2 = 4 * 2 ^ (k - 1) := by
              have : k = (k - 1) + 1 := by omega
              conv_lhs => rw [this, pow_succ]
              ring
            rw [hnum, hden, Nat.mul_div_mul_left _ _ (by decide : 0 < 4)]
          have hmod_half : (x / 2) % 2 ^ Lm = (x % (2 * 2 ^ Lm)) / 2 := by
            have hx_eq : x = x / (2 * 2 ^ Lm) * (2 * 2 ^ Lm) + x % (2 * 2 ^ Lm) := by
              rw [mul_comm]; exact (Nat.div_add_mod x (2 * 2 ^ Lm)).symm
            have hx_div2 : x / 2 = x / (2 * 2 ^ Lm) * 2 ^ Lm + x % (2 * 2 ^ Lm) / 2 := by
              have h1' : x = 2 * (x / (2 * 2 ^ Lm) * 2 ^ Lm) + x % (2 * 2 ^ Lm) := by
                linarith
              conv_lhs => rw [h1']
              rw [Nat.mul_add_div (by decide : 0 < 2)]
            have hlt : x % (2 * 2 ^ Lm) / 2 < 2 ^ Lm := by
              have : x % (2 * 2 ^ Lm) < 2 * 2 ^ Lm :=
                Nat.mod_lt x (by positivity)
              omega
            rw [hx_div2, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hlt]
          rw [← hx_half, hmod_half, hx_mod]
          omega
        exact ih m hm_lt hm_pos Lm (k₁ - 1) (k₂ - 1) hm_L1 hm_L2 (by omega)
          (reduce_shift hk1_pos h1) (reduce_shift (by omega) h2)
      · exact no_two_shifts_odd (by omega) (by omega) hL1 hL2 hk12 h1 h2

theorem conjecture (n : ℕ) : a n ≤ 1 := by
  by_cases hn : n = 0
  · subst hn
    have h0 : a 0 = 1 := a_0
    omega
  · have ha_def :
        a n = (binaryPattern (n ^ 2)).tails.countP ((binaryPattern n).isPrefixOf ·) := rfl
    have hpat : binaryPattern n = (Nat.digits 2 n).reverse := by
      have : binaryPattern n = if n = 0 then [0] else (Nat.digits 2 n).reverse := rfl
      rw [this, if_neg hn]
    have hn2 : n ^ 2 ≠ 0 := pow_ne_zero 2 hn
    have htgt : binaryPattern (n ^ 2) = (Nat.digits 2 (n ^ 2)).reverse := by
      have : binaryPattern (n ^ 2) = if n ^ 2 = 0 then [0] else (Nat.digits 2 (n ^ 2)).reverse := rfl
      rw [this, if_neg hn2]
    rw [ha_def, hpat, htgt]
    by_contra hgt
    have hge2 :
        2 ≤ ((Nat.digits 2 (n ^ 2)).reverse.tails).countP
          ((Nat.digits 2 n).reverse.isPrefixOf ·) := by omega
    rcases exists_lt_of_two_le_countP _ _ hge2 with ⟨i₁, i₂, hi12, hi₁, hi₂, hp₁, hp₂⟩
    rw [List.getElem_tails] at hp₁ hp₂
    set d := Nat.digits 2 n
    set D := Nat.digits 2 (n ^ 2)
    set L := d.length
    have hd_pos : 0 < L := by
      have hlt : n < 2 ^ L := Nat.lt_base_pow_length_digits (by decide : 1 < 2)
      by_contra h0
      have : L = 0 := by omega
      rw [this, pow_zero] at hlt
      omega
    rcases take_drop_of_isPrefixOf_drop_reverse hd_pos hp₁ with ⟨hi₁_le, htd₁⟩
    rcases take_drop_of_isPrefixOf_drop_reverse hd_pos hp₂ with ⟨hi₂_le, htd₂⟩
    set k₁ := D.length - L - i₂
    set k₂ := D.length - L - i₁
    have hk12 : k₁ < k₂ := by omega
    have hshift : ∀ {k : ℕ}, (D.drop k).take L = d → (n ^ 2 / 2 ^ k) % 2 ^ L = n := by
      intro k htd
      have hof := congrArg (Nat.ofDigits 2) htd
      rw [drop_digits 2 (by decide : 1 < 2) k (n ^ 2),
          ofDigits_take_digits 2 (by decide : 1 < 2) L (n ^ 2 / 2 ^ k),
          Nat.ofDigits_digits] at hof
      exact hof
    have hL1 : 2 ^ (L - 1) ≤ n := by
      have := Nat.base_pow_length_digits_le 2 n (by decide : 1 < 2) hn
      have hpow : 2 ^ L = 2 * 2 ^ (L - 1) := by
        have : L = (L - 1) + 1 := by omega
        conv_lhs => rw [this, pow_succ']
      rw [hpow] at this
      omega
    have hL2 : n < 2 ^ L := Nat.lt_base_pow_length_digits (by decide : 1 < 2)
    exact no_two_shifts n (Nat.pos_of_ne_zero hn) L k₁ k₂ hL1 hL2 hk12
      (hshift htd₂) (hshift htd₁)

end OpenProofs.OeisA76141
