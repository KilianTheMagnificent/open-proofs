import FormalConjectures.OEIS.«70823»

/-!
# `OeisA70823.conjecture`

Upstream: `OeisA70823.conjecture` (category research solved), `FormalConjectures/OEIS/70823.lean` line 87.
Proof idea: Disprove the universal statement at `n = 20` by showing `169 ∣ a 20`. Because `a 20` has
3869 decimal digits, computing it directly hits large-exponent limits; instead, after exact
evaluation up to `a 8` (13 digits) and `a 9` (19 digits), we propagate a 12-digit leading-interval
certificate `L * 10 ^ (d - 12) ≤ a n < U * 10 ^ (d - 12)` together with the residue `a n % 169`
(reducing powers of 10 modulo `169` via `10 ^ 78 ≡ 1 [MOD 169]`). This certifies the exact digit
count `numDigitsBase10 (a n) = d`, the sign of `cat1 - cat2` at each step `n = 10..20`, and finally
`a 20 % 169 = 0`. If `a 20 = 2 ^ j * 3 ^ k * s`, then `Nat.Coprime 169 (2 ^ j * 3 ^ k)` forces
`13 * 13 ∣ s`, contradicting `Squarefree s`.
-/

open OeisA70823

namespace OpenProofs.OeisA70823

private def o70823_step (p : ℕ × ℕ) : ℕ × ℕ :=
  let cat1 := concatenate p.2 p.1
  let cat2 := concatenate p.1 p.2
  (p.2, ((cat1 : ℤ) - (cat2 : ℤ)).natAbs)

private def o70823_pair : ℕ → ℕ × ℕ :=
  Nat.rec (0, 1) (fun _ p => o70823_step p)

private lemma o70823_pair_eq (m : ℕ) : o70823_pair m = (a (m + 1), a (m + 2)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change o70823_step (o70823_pair m) = (a (m + 2), a (m + 3))
    rw [ih]
    rfl

private lemma o70823_pair7 : o70823_pair 7 = (2434786275501, 8244905115337247871) := by decide

private def O70823Approx (x d L U r : ℕ) : Prop :=
  12 ≤ d ∧
  10 ^ 11 ≤ L ∧ U ≤ 10 ^ 12 ∧
  L * 10 ^ (d - 12) ≤ x ∧ x < U * 10 ^ (d - 12) ∧
  x % 169 = r

private lemma o70823_bounds_ten_pow {x d L U r : ℕ} (h : O70823Approx x d L U r) :
    10 ^ (d - 1) ≤ x ∧ x < 10 ^ d := by
  rcases h with ⟨hd, hL, hU, hlo, hhi, _⟩
  constructor
  · calc 10 ^ (d - 1) = 10 ^ 11 * 10 ^ (d - 12) := by
          rw [← pow_add, show 11 + (d - 12) = d - 1 by omega]
      _ ≤ L * 10 ^ (d - 12) := Nat.mul_le_mul_right _ hL
      _ ≤ x := hlo
  · calc x < U * 10 ^ (d - 12) := hhi
      _ ≤ 10 ^ 12 * 10 ^ (d - 12) := Nat.mul_le_mul_right _ hU
      _ = 10 ^ d := by rw [← pow_add, show 12 + (d - 12) = d by omega]

private lemma o70823_numDigits {x d L U r : ℕ} (h : O70823Approx x d L U r) :
    numDigitsBase10 x = d := by
  obtain ⟨hge, hlt⟩ := o70823_bounds_ten_pow h
  have hd : 12 ≤ d := h.1
  have hx0 : x ≠ 0 := by
    have hpos : 0 < 10 ^ (d - 1) := pow_pos (by norm_num) _
    omega
  have hlog : Nat.log 10 x = d - 1 := by
    apply le_antisymm
    · have : Nat.log 10 x < d := Nat.log_lt_of_lt_pow hx0 hlt
      omega
    · exact Nat.le_log_of_pow_le (by norm_num) hge
  change (if x = 0 then 1 else Nat.log 10 x + 1) = d
  rw [if_neg hx0, hlog]
  omega

private lemma o70823_pow10_mod169 (k : ℕ) : 10 ^ k % 169 = 10 ^ (k % 78) % 169 := by
  have h78 : 10 ^ 78 % 169 = 1 := by decide
  have hmul : ∀ q : ℕ, 10 ^ (78 * q) % 169 = 1 := by
    intro q
    rw [pow_mul, Nat.pow_mod, h78, one_pow]
    rfl
  conv_lhs => rw [← Nat.div_add_mod k 78]
  rw [pow_add, Nat.mul_mod, hmul (k / 78), one_mul, Nat.mod_mod]

private lemma o70823_sub_mod169 {u v : ℕ} (hvu : v ≤ u) :
    (u - v) % 169 = (u % 169 + 169 - v % 169) % 169 := by
  have hu := Nat.div_add_mod u 169
  have hv := Nat.div_add_mod v 169
  have hult : u % 169 < 169 := Nat.mod_lt u (by norm_num)
  have hvlt : v % 169 < 169 := Nat.mod_lt v (by norm_num)
  by_cases hle : v % 169 ≤ u % 169
  · have hq : v / 169 ≤ u / 169 := by omega
    have hdiff : u - v = 169 * (u / 169 - v / 169) + (u % 169 - v % 169) := by omega
    have hrhs : u % 169 + 169 - v % 169 = 169 * 1 + (u % 169 - v % 169) := by omega
    rw [hdiff, hrhs, Nat.mul_add_mod, Nat.mul_add_mod]
  · have hq : v / 169 + 1 ≤ u / 169 := by omega
    have hdiff : u - v = 169 * (u / 169 - v / 169 - 1) + (u % 169 + 169 - v % 169) := by omega
    rw [hdiff, Nat.mul_add_mod]

private lemma o70823_cat_info {x dx Lx Ux rx y dy Ly Uy ry : ℕ}
    (hx : O70823Approx x dx Lx Ux rx) (hy : O70823Approx y dy Ly Uy ry) :
    Lx * 10 ^ (dx + dy - 12) ≤ concatenate x y ∧
    concatenate x y < (Ux + 1) * 10 ^ (dx + dy - 12) ∧
    concatenate x y % 169 = (rx * (10 ^ (dy % 78) % 169) + ry) % 169 := by
  have hdy : numDigitsBase10 y = dy := o70823_numDigits hy
  have hcat : concatenate x y = x * 10 ^ dy + y := by
    change x * 10 ^ (numDigitsBase10 y) + y = x * 10 ^ dy + y
    rw [hdy]
  rw [hcat]
  have hdx12 : 12 ≤ dx := hx.1
  have hpow_eq : 10 ^ (dx - 12) * 10 ^ dy = 10 ^ (dx + dy - 12) := by
    rw [← pow_add, show dx - 12 + dy = dx + dy - 12 by omega]
  have hy_lt : y < 10 ^ (dx + dy - 12) := by
    have hy1 := (o70823_bounds_ten_pow hy).2
    have hle : 10 ^ dy ≤ 10 ^ (dx + dy - 12) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  refine ⟨?_, ?_, ?_⟩
  · calc Lx * 10 ^ (dx + dy - 12) = Lx * 10 ^ (dx - 12) * 10 ^ dy := by
          rw [mul_assoc, hpow_eq]
      _ ≤ x * 10 ^ dy := Nat.mul_le_mul_right _ hx.2.2.2.1
      _ ≤ x * 10 ^ dy + y := Nat.le_add_right _ _
  · have h1 : x * 10 ^ dy < Ux * 10 ^ (dx + dy - 12) := by
      have hpos : 0 < 10 ^ dy := pow_pos (by norm_num) _
      calc x * 10 ^ dy < (Ux * 10 ^ (dx - 12)) * 10 ^ dy :=
            Nat.mul_lt_mul_of_pos_right hx.2.2.2.2.1 hpos
        _ = Ux * 10 ^ (dx + dy - 12) := by rw [mul_assoc, hpow_eq]
    calc x * 10 ^ dy + y < Ux * 10 ^ (dx + dy - 12) + 10 ^ (dx + dy - 12) :=
          Nat.add_lt_add h1 hy_lt
      _ = (Ux + 1) * 10 ^ (dx + dy - 12) := by ring
  · rw [Nat.add_mod, Nat.mul_mod, hx.2.2.2.2.2, hy.2.2.2.2.2, o70823_pow10_mod169, Nat.mod_add_mod]

private lemma o70823_step_pos {n dx Lx Ux rx dy Ly Uy ry drop dz Lz Uz rz : ℕ}
    (hy : O70823Approx (a (n + 1)) dy Ly Uy ry)
    (hx : O70823Approx (a (n + 2)) dx Lx Ux rx)
    (hdrop : drop ≤ 1) (hsgn : Uy + 1 ≤ Lx)
    (hdz : dz = dx + dy - drop)
    (hLz : Lz = (Lx - (Uy + 1)) * 10 ^ drop)
    (hUz : Uz = (Ux + 1 - Ly) * 10 ^ drop)
    (hL_lo : 10 ^ 11 ≤ Lz) (hU_hi : Uz ≤ 10 ^ 12)
    (hrz : rz = (((rx * (10 ^ (dy % 78) % 169) + ry) % 169) + 169 -
      ((ry * (10 ^ (dx % 78) % 169) + rx) % 169)) % 169) :
    O70823Approx (a (n + 3)) dz Lz Uz rz := by
  have ha3 : a (n + 3) =
      ((concatenate (a (n + 2)) (a (n + 1)) : ℤ) -
        (concatenate (a (n + 1)) (a (n + 2)) : ℤ)).natAbs := rfl
  obtain ⟨hc1_lo, hc1_hi, hc1_mod⟩ := o70823_cat_info hx hy
  obtain ⟨hc2_lo, hc2_hi, hc2_mod⟩ := o70823_cat_info hy hx
  have hcomm : dy + dx - 12 = dx + dy - 12 := by omega
  rw [hcomm] at hc2_lo hc2_hi
  have hlt : concatenate (a (n + 1)) (a (n + 2)) < concatenate (a (n + 2)) (a (n + 1)) := by
    calc concatenate (a (n + 1)) (a (n + 2))
        < (Uy + 1) * 10 ^ (dx + dy - 12) := hc2_hi
      _ ≤ Lx * 10 ^ (dx + dy - 12) := Nat.mul_le_mul_right _ hsgn
      _ ≤ concatenate (a (n + 2)) (a (n + 1)) := hc1_lo
  have ha3_nat : a (n + 3) =
      concatenate (a (n + 2)) (a (n + 1)) - concatenate (a (n + 1)) (a (n + 2)) := by
    rw [ha3]
    omega
  have hdx : 12 ≤ dx := hx.1
  have hdy : 12 ≤ dy := hy.1
  have hpow_scale : 10 ^ drop * 10 ^ (dz - 12) = 10 ^ (dx + dy - 12) := by
    rw [← pow_add, show drop + (dz - 12) = dx + dy - 12 by omega]
  have hLy_le : Ly ≤ Ux + 1 := by
    have : Ly * 10 ^ (dx + dy - 12) < (Ux + 1) * 10 ^ (dx + dy - 12) := by omega
    have hpos : 0 < 10 ^ (dx + dy - 12) := pow_pos (by norm_num) _
    exact le_of_lt (Nat.lt_of_mul_lt_mul_right this)
  refine ⟨by omega, hL_lo, hU_hi, ?_, ?_, ?_⟩
  · rw [ha3_nat, hLz, mul_assoc, hpow_scale, Nat.sub_mul]
    omega
  · rw [ha3_nat, hUz, mul_assoc, hpow_scale, Nat.sub_mul]
    omega
  · rw [ha3_nat, o70823_sub_mod169 (le_of_lt hlt), hc1_mod, hc2_mod, hrz]

private lemma o70823_step_neg {n dx Lx Ux rx dy Ly Uy ry drop dz Lz Uz rz : ℕ}
    (hy : O70823Approx (a (n + 1)) dy Ly Uy ry)
    (hx : O70823Approx (a (n + 2)) dx Lx Ux rx)
    (hdrop : drop ≤ 1) (hsgn : Ux + 1 ≤ Ly)
    (hdz : dz = dx + dy - drop)
    (hLz : Lz = (Ly - (Ux + 1)) * 10 ^ drop)
    (hUz : Uz = (Uy + 1 - Lx) * 10 ^ drop)
    (hL_lo : 10 ^ 11 ≤ Lz) (hU_hi : Uz ≤ 10 ^ 12)
    (hrz : rz = (((ry * (10 ^ (dx % 78) % 169) + rx) % 169) + 169 -
      ((rx * (10 ^ (dy % 78) % 169) + ry) % 169)) % 169) :
    O70823Approx (a (n + 3)) dz Lz Uz rz := by
  have ha3 : a (n + 3) =
      ((concatenate (a (n + 2)) (a (n + 1)) : ℤ) -
        (concatenate (a (n + 1)) (a (n + 2)) : ℤ)).natAbs := rfl
  obtain ⟨hc1_lo, hc1_hi, hc1_mod⟩ := o70823_cat_info hx hy
  obtain ⟨hc2_lo, hc2_hi, hc2_mod⟩ := o70823_cat_info hy hx
  have hcomm : dy + dx - 12 = dx + dy - 12 := by omega
  rw [hcomm] at hc2_lo hc2_hi
  have hlt : concatenate (a (n + 2)) (a (n + 1)) < concatenate (a (n + 1)) (a (n + 2)) := by
    calc concatenate (a (n + 2)) (a (n + 1))
        < (Ux + 1) * 10 ^ (dx + dy - 12) := hc1_hi
      _ ≤ Ly * 10 ^ (dx + dy - 12) := Nat.mul_le_mul_right _ hsgn
      _ ≤ concatenate (a (n + 1)) (a (n + 2)) := hc2_lo
  have ha3_nat : a (n + 3) =
      concatenate (a (n + 1)) (a (n + 2)) - concatenate (a (n + 2)) (a (n + 1)) := by
    rw [ha3]
    omega
  have hdx : 12 ≤ dx := hx.1
  have hdy : 12 ≤ dy := hy.1
  have hpow_scale : 10 ^ drop * 10 ^ (dz - 12) = 10 ^ (dx + dy - 12) := by
    rw [← pow_add, show drop + (dz - 12) = dx + dy - 12 by omega]
  refine ⟨by omega, hL_lo, hU_hi, ?_, ?_, ?_⟩
  · rw [ha3_nat, hLz, mul_assoc, hpow_scale, Nat.sub_mul]
    omega
  · rw [ha3_nat, hUz, mul_assoc, hpow_scale, Nat.sub_mul]
    omega
  · rw [ha3_nat, o70823_sub_mod169 (le_of_lt hlt), hc1_mod, hc2_mod, hrz]

private lemma o70823_a20_mod169 : a 20 % 169 = 0 := by
  have hp7 := o70823_pair_eq 7
  rw [o70823_pair7] at hp7
  have ha8 : a 8 = 2434786275501 := (congrArg Prod.fst hp7).symm
  have ha9 : a 9 = 8244905115337247871 := (congrArg Prod.snd hp7).symm
  have h8 : O70823Approx (a 8) 13 243478627550 243478627551 112 := by
    rw [ha8]; exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
  have h9 : O70823Approx (a 9) 19 824490511533 824490511534 98 := by
    rw [ha9]; exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
  have h10 : O70823Approx (a 10) 32 581011883981 581011883985 147 :=
    o70823_step_pos (n := 7) (drop := 0) h8 h9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
  have h11 : O70823Approx (a 11) 51 243478627547 243478627554 98 :=
    o70823_step_neg (n := 8) (drop := 0) h9 h10 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
  have h12 : O70823Approx (a 12) 83 337533256426 337533256439 27 :=
    o70823_step_neg (n := 9) (drop := 0) h10 h11 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
  have h13 : O70823Approx (a 13) 133 940546288710 940546288930 133 :=
    o70823_step_pos (n := 10) (drop := 1) h11 h12 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
  have h14 : O70823Approx (a 14) 216 603013032270 603013032505 26 :=
    o70823_step_pos (n := 11) (drop := 0) h12 h13 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
  have h15 : O70823Approx (a 15) 349 337533256204 337533256661 39 :=
    o70823_step_neg (n := 12) (drop := 0) h13 h14 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
  have h16 : O70823Approx (a 16) 565 265479775608 265479776302 65 :=
    o70823_step_neg (n := 13) (drop := 0) h14 h15 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
  have h17 : O70823Approx (a 17) 913 720534799010 720534810540 104 :=
    o70823_step_neg (n := 14) (drop := 1) h15 h16 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
  have h18 : O70823Approx (a 18) 1478 455055022707 455055034933 13 :=
    o70823_step_pos (n := 15) (drop := 0) h16 h17 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
  have h19 : O70823Approx (a 19) 2391 265479764076 265479787834 39 :=
    o70823_step_neg (n := 16) (drop := 0) h17 h18 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
  have h20 : O70823Approx (a 20) 3869 189575234872 189575270858 0 :=
    o70823_step_neg (n := 17) (drop := 0) h18 h19 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
  exact h20.2.2.2.2.2

theorem conjecture :
    ¬ ∀ n : ℕ, 2 < n →
      a n ≡ 0 [MOD 3] ∧
        ∃ j k s : ℕ, a n = 2 ^ j * 3 ^ k * s ∧ Squarefree s := by
  intro h
  obtain ⟨_, j, k, s, heq, hsq⟩ := h 20 (by norm_num)
  have h169 : 169 ∣ a 20 := Nat.dvd_of_mod_eq_zero o70823_a20_mod169
  rw [heq] at h169
  have hcop : Nat.Coprime 169 (2 ^ j * 3 ^ k) :=
    Nat.Coprime.mul_right
      (Nat.Coprime.pow_right j (by decide))
      (Nat.Coprime.pow_right k (by decide))
  have h169_s : 169 ∣ s := hcop.dvd_of_dvd_mul_left h169
  have h13 : 13 * 13 ∣ s := by simpa [show 13 * 13 = 169 by norm_num] using h169_s
  have hu : IsUnit (13 : ℕ) := hsq 13 h13
  exact (by decide : ¬ IsUnit (13 : ℕ)) hu

end OpenProofs.OeisA70823
