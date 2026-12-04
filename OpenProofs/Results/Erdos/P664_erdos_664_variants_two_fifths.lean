import FormalConjectures.ErdosProblems.«664»
import Mathlib.FieldTheory.Finite.Basic

/-!
# `Erdos664.erdos_664.variants.two_fifths`

Upstream: `Erdos664.erdos_664.variants.two_fifths` (category research solved), `FormalConjectures/ErdosProblems/664.lean` line 62.
Proof idea: Following Alon's probabilistic construction over a finite affine plane `V = ZMod q × ZMod q`
(`n = m = q^2`, so `√n = q`) for a sufficiently large prime `q` depending on `K`, consider the `q^2`
non-vertical lines `L_{a,b} = {(x, a*x + b) | x ∈ ZMod q}` (each of size `q`, pairwise intersecting in
`≤ 1` point, with every vertex on exactly `q` lines). In the finite sample space `Ω` of all `2^(q^3)`
independent random bit-choices selecting `A_ℓ ⊆ L_ℓ`, exact finite counting (`Finset.card`) bounds
three bad events:
1. Some `|A_ℓ| ≤ 2q/5` (bounded via `(2^s * 3^(q-s)) * ∑_{j ≤ s} C(q, j) ≤ 5^q`, giving `< |Ω| / 3`).
2. Some vertex `v` lies in `≤ 2q/5` sets `A_ℓ` (identical distribution, `< |Ω| / 3`).
3. Some nonempty `B ⊆ V` with `|B| ≤ 3(K+1)q` hits every `A_ℓ` (at least `q^2/2` lines satisfy
   `|B ∩ L_ℓ| ≤ 6(K+1)`, so the fraction of `ω` where `B` hits all of them is at most
   `((D-1)/D)^(q^2/2)` with `D = 2^(6(K+1))`, beating the `≤ q^(6(K+1)q)` choices of `B` via
   Bernoulli's inequality `2 * (D-1)^D ≤ D^D`, giving `< |Ω| / 3`).
Thus an `ω ∈ Ω` avoids all three bad events. Any blocking set `B` for `A_ℓ(ω)` must then have
`|B| > 3(K+1)q`, so double counting yields `5 * ∑_ℓ |B ∩ A_ℓ| = ∑_{v ∈ B} 5 * deg_A(v) > 6(K+1)q^2`,
forcing some `|B ∩ A_ℓ| > K`.
-/

open Filter Real Finset
open Erdos664

namespace OpenProofs.Erdos664

/- ### Section 1: Pure `ℕ` arithmetic bounds -/

private lemma erdos664_two_mul_sq_lt_two_pow : ∀ m : ℕ, 7 ≤ m → 2 * m ^ 2 < 2 ^ m := by
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h7 : 7 ≤ m
    · have hih := ih h7
      have hstep : 2 * (m + 1) ^ 2 < 2 * (2 * m ^ 2) := by nlinarith
      calc
        2 * (m + 1) ^ 2 < 2 * (2 * m ^ 2) := hstep
        _ < 2 * 2 ^ m := Nat.mul_lt_mul_of_pos_left hih (by omega)
        _ = 2 ^ (m + 1) := by rw [pow_succ']
    · have hm6 : m = 6 := by omega
      subst hm6
      norm_num

private lemma erdos664_bernoulli_aux {D : ℕ} (hD : 2 ≤ D) :
    ∀ m : ℕ, (D - 1) ^ (m + 1) + (m + 1) * (D - 1) ^ m ≤ D ^ (m + 1) := by
  intro m
  induction m with
  | zero => simp; omega
  | succ m ih =>
    have hDeq : D = (D - 1) + 1 := by omega
    calc
      (D - 1) ^ (m + 2) + (m + 2) * (D - 1) ^ (m + 1)
          ≤ (D - 1) ^ (m + 2) + (m + 2) * (D - 1) ^ (m + 1) + (m + 1) * (D - 1) ^ m :=
            Nat.le_add_right _ _
      _ = ((D - 1) + 1) * ((D - 1) ^ (m + 1) + (m + 1) * (D - 1) ^ m) := by
            rw [pow_succ' (D - 1) (m + 1)]; ring
      _ = D * ((D - 1) ^ (m + 1) + (m + 1) * (D - 1) ^ m) := by rw [← hDeq]
      _ ≤ D * D ^ (m + 1) := Nat.mul_le_mul_left D ih
      _ = D ^ (m + 2) := by rw [pow_succ' D (m + 1)]

private lemma erdos664_two_mul_pred_pow_le {D : ℕ} (hD : 2 ≤ D) :
    2 * (D - 1) ^ D ≤ D ^ D := by
  have h := erdos664_bernoulli_aux hD (D - 1)
  have hsub : D - 1 + 1 = D := by omega
  rw [hsub] at h
  have hle : (D - 1) ^ D ≤ D * (D - 1) ^ (D - 1) := by
    calc
      (D - 1) ^ D = (D - 1) * (D - 1) ^ (D - 1) := by rw [← pow_succ', hsub]
      _ ≤ D * (D - 1) ^ (D - 1) := Nat.mul_le_mul_right _ (by omega)
  omega

private lemma erdos664_two_pow_mul_pred_pow_le {D h : ℕ} (hD : 2 ≤ D) :
    2 ^ (h / D) * (D - 1) ^ h ≤ D ^ h := by
  set t := h / D
  have hDt : D * t ≤ h := Nat.mul_div_le h D
  have h1 : 2 ^ t * (D - 1) ^ (D * t) ≤ D ^ (D * t) := by
    calc
      2 ^ t * (D - 1) ^ (D * t) = (2 * (D - 1) ^ D) ^ t := by rw [mul_pow, pow_mul]
      _ ≤ (D ^ D) ^ t := Nat.pow_le_pow_left (erdos664_two_mul_pred_pow_le hD) t
      _ = D ^ (D * t) := by rw [← pow_mul]
  have h2 : (D - 1) ^ (h - D * t) ≤ D ^ (h - D * t) := Nat.pow_le_pow_left (by omega) _
  calc
    2 ^ t * (D - 1) ^ h
        = 2 ^ t * ((D - 1) ^ (D * t) * (D - 1) ^ (h - D * t)) := by
          rw [← pow_add, Nat.add_sub_cancel' hDt]
    _ = (2 ^ t * (D - 1) ^ (D * t)) * (D - 1) ^ (h - D * t) := by ring
    _ ≤ D ^ (D * t) * D ^ (h - D * t) := Nat.mul_le_mul h1 h2
    _ = D ^ h := by rw [← pow_add, Nat.add_sub_cancel' hDt]

private lemma erdos664_binom_tail_bound (q : ℕ) :
    3456 ^ q * (∑ j ∈ Finset.range (2 * q / 5 + 1), Nat.choose q j) ^ 5 ≤
      3125 ^ q * (2 ^ q) ^ 5 := by
  set s := 2 * q / 5
  have h5s : 5 * s ≤ 2 * q := Nat.mul_div_le (2 * q) 5
  have hsq : s ≤ q := by omega
  have hsum : 2 ^ s * 3 ^ (q - s) * ∑ j ∈ Finset.range (s + 1), Nat.choose q j ≤ 5 ^ q := by
    rw [Finset.mul_sum]
    have hle1 : ∑ j ∈ Finset.range (s + 1), 2 ^ s * 3 ^ (q - s) * Nat.choose q j ≤
        ∑ j ∈ Finset.range (s + 1), Nat.choose q j * 2 ^ j * 3 ^ (q - j) := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hjs : j ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hpow : 2 ^ s * 3 ^ (q - s) ≤ 2 ^ j * 3 ^ (q - j) := by
        calc
          2 ^ s * 3 ^ (q - s) = 2 ^ j * 2 ^ (s - j) * 3 ^ (q - s) := by
            rw [← pow_add, Nat.add_sub_cancel' hjs]
          _ ≤ 2 ^ j * 3 ^ (s - j) * 3 ^ (q - s) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
          _ = 2 ^ j * (3 ^ (s - j) * 3 ^ (q - s)) := by ring
          _ = 2 ^ j * 3 ^ (q - j) := by
            rw [← pow_add, show s - j + (q - s) = q - j by omega]
      calc
        2 ^ s * 3 ^ (q - s) * Nat.choose q j = Nat.choose q j * (2 ^ s * 3 ^ (q - s)) := by ring
        _ ≤ Nat.choose q j * (2 ^ j * 3 ^ (q - j)) := Nat.mul_le_mul_left _ hpow
        _ = Nat.choose q j * 2 ^ j * 3 ^ (q - j) := by ring
    have hle2 : ∑ j ∈ Finset.range (s + 1), Nat.choose q j * 2 ^ j * 3 ^ (q - j) ≤
        ∑ j ∈ Finset.range (q + 1), Nat.choose q j * 2 ^ j * 3 ^ (q - j) := by
      refine Finset.sum_le_sum_of_subset fun j hj => ?_
      rw [Finset.mem_range] at hj ⊢
      omega
    have hbinom : ∑ j ∈ Finset.range (q + 1), Nat.choose q j * 2 ^ j * 3 ^ (q - j) = 5 ^ q := by
      have h := add_pow (2 : ℕ) 3 q
      rw [show (2 : ℕ) + 3 = 5 by norm_num] at h
      rw [h]
      refine Finset.sum_congr rfl fun j _ => by simp only [Nat.cast_id]; ring
    exact le_trans hle1 (le_trans hle2 hbinom.le)
  have hpow5 : (2 ^ s * 3 ^ (q - s)) ^ 5 *
      (∑ j ∈ Finset.range (s + 1), Nat.choose q j) ^ 5 ≤ 3125 ^ q := by
    calc
      (2 ^ s * 3 ^ (q - s)) ^ 5 * (∑ j ∈ Finset.range (s + 1), Nat.choose q j) ^ 5
          = (2 ^ s * 3 ^ (q - s) * ∑ j ∈ Finset.range (s + 1), Nat.choose q j) ^ 5 := by
            rw [← mul_pow]
      _ ≤ (5 ^ q) ^ 5 := Nat.pow_le_pow_left hsum 5
      _ = 3125 ^ q := by rw [← pow_mul, mul_comm q 5, pow_mul]; norm_num
  have h108 : 108 ^ q ≤ (2 ^ s * 3 ^ (q - s)) ^ 5 := by
    have h23 : 2 ^ (2 * q - 5 * s) ≤ 3 ^ (2 * q - 5 * s) := Nat.pow_le_pow_left (by omega) _
    calc
      108 ^ q = 2 ^ (2 * q) * 3 ^ (3 * q) := by
        rw [pow_mul, pow_mul, ← mul_pow]; norm_num
      _ = 2 ^ (5 * s) * 2 ^ (2 * q - 5 * s) * 3 ^ (3 * q) := by
        rw [← pow_add, Nat.add_sub_cancel' h5s]
      _ ≤ 2 ^ (5 * s) * 3 ^ (2 * q - 5 * s) * 3 ^ (3 * q) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h23)
      _ = 2 ^ (5 * s) * 3 ^ (5 * (q - s)) := by
        rw [mul_assoc, ← pow_add, show 2 * q - 5 * s + 3 * q = 5 * (q - s) by omega]
      _ = (2 ^ s * 3 ^ (q - s)) ^ 5 := by
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm s 5, mul_comm (q - s) 5]
  have h32 : 3456 ^ q = 32 ^ q * 108 ^ q := by rw [← mul_pow]; norm_num
  have h32' : (2 ^ q) ^ 5 = 32 ^ q := by rw [← pow_mul, mul_comm q 5, pow_mul]; norm_num
  rw [h32, h32']
  calc
    32 ^ q * 108 ^ q * (∑ j ∈ Finset.range (s + 1), Nat.choose q j) ^ 5
        = 32 ^ q * (108 ^ q * (∑ j ∈ Finset.range (s + 1), Nat.choose q j) ^ 5) := by ring
    _ ≤ 32 ^ q * ((2 ^ s * 3 ^ (q - s)) ^ 5 *
          (∑ j ∈ Finset.range (s + 1), Nat.choose q j) ^ 5) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h108)
    _ ≤ 32 ^ q * 3125 ^ q := Nat.mul_le_mul_left _ hpow5
    _ = 3125 ^ q * 32 ^ q := by ring

private lemma erdos664_poly10_lt_pow2 : ∀ u : ℕ, 125 ≤ u → 243 * 9 ^ 10 * u ^ 10 < 2 ^ u := by
  intro u hu
  induction u with
  | zero => omega
  | succ u ih =>
    by_cases h125 : 125 ≤ u
    · have hih := ih h125
      have hstep : (u + 1) ^ 10 < 2 * u ^ 10 := by
        have h1 : 125 * (u + 1) ≤ 126 * u := by omega
        have h2 : 125 ^ 10 * (u + 1) ^ 10 ≤ 126 ^ 10 * u ^ 10 := by
          rw [← mul_pow, ← mul_pow]
          exact Nat.pow_le_pow_left h1 10
        have h3 : 126 ^ 10 < 2 * 125 ^ 10 := by norm_num
        have h4 : 125 ^ 10 * (u + 1) ^ 10 < 125 ^ 10 * (2 * u ^ 10) := by
          have hu_pos : 0 < u ^ 10 := by positivity
          calc
            125 ^ 10 * (u + 1) ^ 10 ≤ 126 ^ 10 * u ^ 10 := h2
            _ < 2 * 125 ^ 10 * u ^ 10 := Nat.mul_lt_mul_of_pos_right h3 hu_pos
            _ = 125 ^ 10 * (2 * u ^ 10) := by ring
        exact Nat.lt_of_mul_lt_mul_left h4
      calc
        243 * 9 ^ 10 * (u + 1) ^ 10 < 243 * 9 ^ 10 * (2 * u ^ 10) :=
          Nat.mul_lt_mul_of_pos_left hstep (by norm_num)
        _ = 2 * (243 * 9 ^ 10 * u ^ 10) := by ring
        _ < 2 * 2 ^ u := Nat.mul_lt_mul_of_pos_left hih (by omega)
        _ = 2 ^ (u + 1) := by rw [pow_succ']
    · have hu124 : u = 124 := by omega
      subst hu124
      norm_num

private lemma erdos664_bad1_ineq {q : ℕ} (hq : 1000 ≤ q) :
    3 * q ^ 2 * (∑ j ∈ Finset.range (2 * q / 5 + 1), Nat.choose q j) < 2 ^ q := by
  set S := ∑ j ∈ Finset.range (2 * q / 5 + 1), Nat.choose q j
  have htail := erdos664_binom_tail_bound q
  set u := q / 8
  have hu125 : 125 ≤ u := by omega
  have hq_le : q ≤ 9 * u := by omega
  have hpoly : 243 * q ^ 10 < 2 ^ u := by
    calc
      243 * q ^ 10 ≤ 243 * (9 * u) ^ 10 := Nat.mul_le_mul_left 243 (Nat.pow_le_pow_left hq_le 10)
      _ = 243 * 9 ^ 10 * u ^ 10 := by rw [mul_pow]; ring
      _ < 2 ^ u := erdos664_poly10_lt_pow2 u hu125
  have h2_10_11 : 2 ^ u * 10 ^ q ≤ 11 ^ q := by
    have h8u : 8 * u ≤ q := Nat.mul_div_le q 8
    have hbase : 2 * 10 ^ 8 ≤ 11 ^ 8 := by norm_num
    have h1 : 2 ^ u * 10 ^ (8 * u) ≤ 11 ^ (8 * u) := by
      calc
        2 ^ u * 10 ^ (8 * u) = (2 * 10 ^ 8) ^ u := by rw [mul_pow, pow_mul]
        _ ≤ (11 ^ 8) ^ u := Nat.pow_le_pow_left hbase u
        _ = 11 ^ (8 * u) := by rw [← pow_mul]
    have h2 : 10 ^ (q - 8 * u) ≤ 11 ^ (q - 8 * u) := Nat.pow_le_pow_left (by omega) _
    calc
      2 ^ u * 10 ^ q = 2 ^ u * 10 ^ (8 * u) * 10 ^ (q - 8 * u) := by
        rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' h8u]
      _ ≤ 11 ^ (8 * u) * 11 ^ (q - 8 * u) := Nat.mul_le_mul h1 h2
      _ = 11 ^ q := by rw [← pow_add, Nat.add_sub_cancel' h8u]
  have h11_3125 : 11 ^ q * 3125 ^ q ≤ 10 ^ q * 3456 ^ q := by
    rw [← mul_pow, ← mul_pow]
    exact Nat.pow_le_pow_left (by norm_num) q
  have h5 : (3 * q ^ 2 * S) ^ 5 < (2 ^ q) ^ 5 := by
    have hmul : (3456 ^ q * 10 ^ q) * (3 * q ^ 2 * S) ^ 5 <
        (3456 ^ q * 10 ^ q) * (2 ^ q) ^ 5 := by
      calc
        (3456 ^ q * 10 ^ q) * (3 * q ^ 2 * S) ^ 5
            = (243 * q ^ 10) * 10 ^ q * (3456 ^ q * S ^ 5) := by
              rw [mul_pow, mul_pow, ← pow_mul]; norm_num; ring
        _ ≤ (243 * q ^ 10) * 10 ^ q * (3125 ^ q * (2 ^ q) ^ 5) :=
            Nat.mul_le_mul_left _ htail
        _ = (243 * q ^ 10) * (10 ^ q * 3125 ^ q * (2 ^ q) ^ 5) := by ring
        _ < 2 ^ u * (10 ^ q * 3125 ^ q * (2 ^ q) ^ 5) :=
            Nat.mul_lt_mul_of_pos_right hpoly (by positivity)
        _ = (2 ^ u * 10 ^ q) * 3125 ^ q * (2 ^ q) ^ 5 := by ring
        _ ≤ 11 ^ q * 3125 ^ q * (2 ^ q) ^ 5 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h2_10_11)
        _ ≤ 10 ^ q * 3456 ^ q * (2 ^ q) ^ 5 := Nat.mul_le_mul_right _ h11_3125
        _ = (3456 ^ q * 10 ^ q) * (2 ^ q) ^ 5 := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  by_contra hge
  push Not at hge
  exact not_lt_of_ge (Nat.pow_le_pow_left hge 5) h5

private lemma erdos664_bad3_ineq {K' q : ℕ} (hK' : 1 ≤ K')
    (hq : (24 * K' * 2 ^ (6 * K')) ^ 2 ≤ q) :
    3 * q ^ (6 * K' * q) * (2 ^ (6 * K') - 1) ^ (q ^ 2 / 2) <
      (2 ^ (6 * K')) ^ (q ^ 2 / 2) := by
  set D := 2 ^ (6 * K')
  set C := 24 * K' * D
  set h := q ^ 2 / 2
  have hD64 : 64 ≤ D := by
    have h6 : 6 ≤ 6 * K' := by omega
    calc
      64 = 2 ^ 6 := by norm_num
      _ ≤ 2 ^ (6 * K') := Nat.pow_le_pow_right (by omega) h6
  have hC1536 : 1536 ≤ C := by
    have : 24 * 1 * 64 ≤ 24 * K' * D :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 24 hK') hD64
    omega
  set m := q / C
  have hCm : C ≤ m := by
    have : C * C ≤ q := by simpa only [sq] using hq
    exact (Nat.le_div_iff_mul_le (by omega)).mpr this
  have hm7 : 7 ≤ m := by omega
  have hq_lt_pow : q < 2 ^ m := by
    have hdiv : q < C * (m + 1) := by
      have h1 : C * m + q % C = q := Nat.div_add_mod q C
      have h2 := Nat.mod_lt q (show 0 < C by omega)
      rw [mul_add, mul_one]
      omega
    have hle1 : C * (m + 1) ≤ m * (m + 1) := Nat.mul_le_mul_right _ hCm
    have hle2 : m * (m + 1) ≤ 2 * m ^ 2 := by nlinarith
    exact lt_of_lt_of_le (lt_of_lt_of_le hdiv (le_trans hle1 hle2))
      (erdos664_two_mul_sq_lt_two_pow m hm7).le
  have hpow_q : q ^ (6 * K' * q) ≤ 2 ^ (6 * K' * q * m) := by
    calc
      q ^ (6 * K' * q) ≤ (2 ^ m) ^ (6 * K' * q) := Nat.pow_le_pow_left hq_lt_pow.le _
      _ = 2 ^ (6 * K' * q * m) := by rw [← pow_mul, mul_comm m (6 * K' * q)]
  have hexp : 6 * K' * q * m + 2 < h / D := by
    have hCm_le : C * m ≤ q := Nat.mul_div_le q C
    have hmul : 24 * K' * D * (q * m) ≤ q ^ 2 := by
      have : C * m * q ≤ q * q := Nat.mul_le_mul_right q hCm_le
      simpa only [C, sq, mul_assoc, mul_left_comm, mul_comm] using this
    have h2 : 2 * (6 * K' * q * m) * D ≤ h := by
      have h4 : 2 * (2 * (6 * K' * q * m) * D) ≤ q ^ 2 := by linarith
      dsimp only [h]
      omega
    have hdiv_le : 2 * (6 * K' * q * m) ≤ h / D :=
      (Nat.le_div_iff_mul_le (by omega)).mpr h2
    have hq1 : 1 ≤ q := by nlinarith [hC1536, hq]
    have hqm_ge : 3 ≤ 6 * K' * q * m := by
      have : 6 * 1 * 1 * 7 ≤ 6 * K' * q * m :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 6 hK') hq1) hm7
      omega
    omega
  have h3_lt : 3 * q ^ (6 * K' * q) < 2 ^ (h / D) := by
    calc
      3 * q ^ (6 * K' * q) < 4 * 2 ^ (6 * K' * q * m) := by
        have hpos : 0 < 2 ^ (6 * K' * q * m) := by positivity
        nlinarith
      _ = 2 ^ (6 * K' * q * m + 2) := by rw [pow_add]; norm_num; ring
      _ < 2 ^ (h / D) := Nat.pow_lt_pow_right (by omega) hexp
  have hDm1_pos : 0 < (D - 1) ^ h := by
    have : 0 < D - 1 := by omega
    positivity
  calc
    3 * q ^ (6 * K' * q) * (D - 1) ^ h
        < 2 ^ (h / D) * (D - 1) ^ h := Nat.mul_lt_mul_of_pos_right h3_lt hDm1_pos
    _ ≤ D ^ h := erdos664_two_pow_mul_pred_pow_le (by omega)

/- ### Section 2: Finite counting on Boolean cubes -/

private lemma erdos664_card_bool_fun_le {β : Type*} [Fintype β] [DecidableEq β] (s : ℕ) :
    (Finset.univ.filter (fun g : β → Bool =>
      (Finset.univ.filter (fun x : β => g x = true)).card ≤ s)).card =
      ∑ j ∈ Finset.range (s + 1), Nat.choose (Fintype.card β) j := by
  classical
  let e : (β → Bool) ≃ Finset β :=
    { toFun := fun g => Finset.univ.filter (fun x => g x = true)
      invFun := fun T x => decide (x ∈ T)
      left_inv := fun g => by
        funext x
        simp
      right_inv := fun T => by
        ext x
        simp }
  have hbij : (Finset.univ.filter (fun g : β → Bool => (e g).card ≤ s)).card =
      (Finset.univ.filter (fun T : Finset β => T.card ≤ s)).card := by
    refine Finset.card_bij (fun g _ => e g) ?_ ?_ ?_
    · intro g hg
      rw [Finset.mem_filter] at hg ⊢
      exact ⟨Finset.mem_univ _, hg.2⟩
    · intro g₁ _ g₂ _ h
      exact e.injective h
    · intro T hT
      rw [Finset.mem_filter] at hT
      refine ⟨e.symm T, ?_, e.apply_symm_apply T⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by rw [e.apply_symm_apply]; exact hT.2⟩
  change (Finset.univ.filter (fun g : β → Bool => (e g).card ≤ s)).card = _
  rw [hbij]
  have hunion : Finset.univ.filter (fun T : Finset β => T.card ≤ s) =
      (Finset.range (s + 1)).biUnion (fun j => Finset.powersetCard j (Finset.univ : Finset β)) := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_powersetCard, Finset.subset_univ, true_and]
    constructor
    · intro hle
      exact ⟨T.card, by omega, rfl⟩
    · rintro ⟨j, hj, hcard⟩
      omega
  rw [hunion, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.card_powersetCard, Finset.card_univ]
  · intro i _ j _ hij
    refine Finset.disjoint_left.mpr fun T hTi hTj => ?_
    rw [Finset.mem_powersetCard] at hTi hTj
    exact hij (hTi.2.symm.trans hTj.2)

private lemma erdos664_card_filter_proj_le {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) (s : ℕ) :
    (Finset.univ.filter (fun f : α → Bool => (S.filter (fun x => f x = true)).card ≤ s)).card =
      2 ^ (Fintype.card α - S.card) * ∑ j ∈ Finset.range (s + 1), Nat.choose S.card j := by
  classical
  let e : (α → Bool) ≃ (({x : α // x ∈ S} → Bool) × ({x : α // x ∉ S} → Bool)) :=
    { toFun := fun f => (fun x => f x.1, fun x => f x.1)
      invFun := fun p x => if h : x ∈ S then p.1 ⟨x, h⟩ else p.2 ⟨x, h⟩
      left_inv := fun f => by
        funext x
        by_cases h : x ∈ S <;> simp [h]
      right_inv := fun ⟨g, h⟩ => by
        ext ⟨x, hx⟩ <;> simp [hx] }
  have hcard_eq : ∀ f : α → Bool,
      (S.filter (fun x => f x = true)).card =
      (Finset.univ.filter (fun x : {x : α // x ∈ S} => (e f).1 x = true)).card := by
    intro f
    refine Finset.card_bij (fun x hx => ⟨x, (Finset.mem_filter.mp hx).1⟩) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter] at hx ⊢
      exact ⟨Finset.mem_univ _, hx.2⟩
    · intro x₁ _ x₂ _ h
      exact congrArg Subtype.val h
    · intro ⟨x, hxS⟩ hx
      rw [Finset.mem_filter] at hx
      exact ⟨x, Finset.mem_filter.mpr ⟨hxS, hx.2⟩, rfl⟩
  let G : Finset ({x : α // x ∈ S} → Bool) :=
    Finset.univ.filter (fun g => (Finset.univ.filter (fun x => g x = true)).card ≤ s)
  have hbij : (Finset.univ.filter (fun f : α → Bool =>
      (S.filter (fun x => f x = true)).card ≤ s)).card =
      (G ×ˢ (Finset.univ : Finset ({x : α // x ∉ S} → Bool))).card := by
    refine Finset.card_bij (fun f _ => e f) ?_ ?_ ?_
    · intro f hf
      rw [Finset.mem_filter] at hf
      rw [Finset.mem_product, Finset.mem_filter]
      refine ⟨⟨Finset.mem_univ _, ?_⟩, Finset.mem_univ _⟩
      rw [← hcard_eq f]
      exact hf.2
    · intro f₁ _ f₂ _ h
      exact e.injective h
    · intro p hp
      rw [Finset.mem_product, Finset.mem_filter] at hp
      refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [hcard_eq, e.apply_symm_apply]
      exact hp.1.2
  rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_subtype_compl, Fintype.card_coe, erdos664_card_bool_fun_le s, Fintype.card_coe,
    mul_comm]

private lemma erdos664_card_nonempty_finset_le {V : Type*} [Fintype V] [DecidableEq V] (r : ℕ) :
    (Finset.univ.filter (fun B : Finset V => B.Nonempty ∧ B.card ≤ r)).card ≤
      (Fintype.card V) ^ r := by
  classical
  have hsub : Finset.univ.filter (fun B : Finset V => B.Nonempty ∧ B.card ≤ r) ⊆
      (Finset.univ : Finset (Fin r → V)).image (fun f => Finset.univ.image f) := by
    intro B hB
    rw [Finset.mem_filter] at hB
    obtain ⟨⟨x₀, hx₀⟩, hBr⟩ := hB.2
    rw [Finset.mem_image]
    let eB : Fin B.card ≃ {x : V // x ∈ B} := B.equivFin.symm
    let f : Fin r → V := fun i =>
      if h : i.val < B.card then (eB ⟨i.val, h⟩).1 else x₀
    refine ⟨f, Finset.mem_univ _, ?_⟩
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      dsimp only [f]
      split_ifs with h
      · exact (eB ⟨i.val, h⟩).2
      · exact hx₀
    · intro hx
      let j := eB.symm ⟨x, hx⟩
      refine ⟨⟨j.val, lt_of_lt_of_le j.isLt hBr⟩, ?_⟩
      dsimp only [f]
      rw [dif_pos j.isLt]
      have : (⟨j.val, j.isLt⟩ : Fin B.card) = j := Fin.eta j _
      rw [this]
      exact congrArg Subtype.val (eB.apply_symm_apply ⟨x, hx⟩)
  calc
    (Finset.univ.filter (fun B : Finset V => B.Nonempty ∧ B.card ≤ r)).card
        ≤ ((Finset.univ : Finset (Fin r → V)).image (fun f => Finset.univ.image f)).card :=
          Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin r → V)).card := Finset.card_image_le
    _ = (Fintype.card V) ^ r := by
          rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]

/- ### Section 3: Affine plane over `ZMod q` and Alon's construction -/

private def erdos664_line (q : ℕ) [NeZero q] (ℓ : ZMod q × ZMod q) : Finset (ZMod q × ZMod q) :=
  Finset.univ.image fun x : ZMod q => (x, ℓ.1 * x + ℓ.2)

private def erdos664_Aset (q : ℕ) [NeZero q] (ω : (ZMod q × ZMod q) → ZMod q → Bool)
    (ℓ : ZMod q × ZMod q) : Finset (ZMod q × ZMod q) :=
  (Finset.univ.filter fun x : ZMod q => ω ℓ x = true).image fun x : ZMod q => (x, ℓ.1 * x + ℓ.2)

private lemma erdos664_Aset_subset_line (q : ℕ) [NeZero q] (ω : (ZMod q × ZMod q) → ZMod q → Bool)
    (ℓ : ZMod q × ZMod q) : erdos664_Aset q ω ℓ ⊆ erdos664_line q ℓ :=
  Finset.image_subset_image (Finset.filter_subset _ _)

private lemma erdos664_line_inter_card_le_one {q : ℕ} [Fact q.Prime]
    {ℓ₁ ℓ₂ : ZMod q × ZMod q} (hne : ℓ₁ ≠ ℓ₂) :
    (erdos664_line q ℓ₁ ∩ erdos664_line q ℓ₂).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun p₁ hp₁ p₂ hp₂ => ?_
  rw [Finset.mem_inter] at hp₁ hp₂
  simp only [erdos664_line, Finset.mem_image, Finset.mem_univ, true_and] at hp₁ hp₂
  obtain ⟨⟨x₁, hx₁⟩, ⟨y₁, hy₁⟩⟩ := hp₁
  obtain ⟨⟨x₂, hx₂⟩, ⟨y₂, hy₂⟩⟩ := hp₂
  have h1 : x₁ = y₁ ∧ ℓ₁.1 * x₁ + ℓ₁.2 = ℓ₂.1 * y₁ + ℓ₂.2 := Prod.mk.inj (hx₁.trans hy₁.symm)
  have h2 : x₂ = y₂ ∧ ℓ₁.1 * x₂ + ℓ₁.2 = ℓ₂.1 * y₂ + ℓ₂.2 := Prod.mk.inj (hx₂.trans hy₂.symm)
  by_cases ha : ℓ₁.1 = ℓ₂.1
  · have hb : ℓ₁.2 = ℓ₂.2 := by
      have := h1.2
      rw [ha, h1.1] at this
      exact add_left_cancel this
    exact absurd (Prod.ext ha hb) hne
  · have hdiff : (ℓ₁.1 - ℓ₂.1) * (x₁ - x₂) = 0 := by
      have e1 : ℓ₁.1 * x₁ + ℓ₁.2 = ℓ₂.1 * x₁ + ℓ₂.2 := h1.1 ▸ h1.2
      have e2 : ℓ₁.1 * x₂ + ℓ₁.2 = ℓ₂.1 * x₂ + ℓ₂.2 := h2.1 ▸ h2.2
      linear_combination e1 - e2
    have hsub : ℓ₁.1 - ℓ₂.1 ≠ 0 := sub_ne_zero.mpr ha
    have hx : x₁ = x₂ := sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hsub)
    rw [← hx₁, ← hx₂, hx]

private lemma erdos664_mem_line_iff {q : ℕ} [NeZero q] (v ℓ : ZMod q × ZMod q) :
    v ∈ erdos664_line q ℓ ↔ v.2 = ℓ.1 * v.1 + ℓ.2 := by
  simp only [erdos664_line, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x, hx⟩
    have := Prod.mk.inj hx
    rw [← this.1, ← this.2]
  · intro hv
    exact ⟨v.1, Prod.ext rfl hv.symm⟩

private lemma erdos664_mem_Aset_iff {q : ℕ} [NeZero q] (ω : (ZMod q × ZMod q) → ZMod q → Bool)
    (v ℓ : ZMod q × ZMod q) :
    v ∈ erdos664_Aset q ω ℓ ↔ v.2 = ℓ.1 * v.1 + ℓ.2 ∧ ω ℓ v.1 = true := by
  simp only [erdos664_Aset, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x, hω, hx⟩
    have := Prod.mk.inj hx
    rw [← this.1, ← this.2]
    exact ⟨rfl, hω⟩
  · rintro ⟨hv, hω⟩
    exact ⟨v.1, hω, Prod.ext rfl hv.symm⟩

private lemma erdos664_card_lines_through {q : ℕ} [Fact q.Prime] (v : ZMod q × ZMod q) :
    (Finset.univ.filter fun ℓ : ZMod q × ZMod q => v ∈ erdos664_line q ℓ).card = q := by
  have heq : Finset.univ.filter (fun ℓ : ZMod q × ZMod q => v ∈ erdos664_line q ℓ) =
      Finset.univ.image (fun a : ZMod q => (a, v.2 - a * v.1)) := by
    ext ℓ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      erdos664_mem_line_iff]
    constructor
    · intro h
      refine ⟨ℓ.1, Prod.ext rfl ?_⟩
      linear_combination h
    · rintro ⟨a, rfl⟩
      dsimp only
      ring
  rw [heq, Finset.card_image_of_injective _ fun a₁ a₂ h => (Prod.mk.inj h).1, Finset.card_univ,
    ZMod.card]

private lemma erdos664_exists_good_omega (K' q : ℕ) [Fact q.Prime] (hK' : 1 ≤ K')
    (hq : (24 * K' * 2 ^ (6 * K')) ^ 2 ≤ q) :
    ∃ ω : (ZMod q × ZMod q) → ZMod q → Bool,
      (∀ ℓ, 2 * q / 5 < (erdos664_Aset q ω ℓ).card) ∧
      (∀ v, 2 * q / 5 < (Finset.univ.filter fun ℓ => v ∈ erdos664_Aset q ω ℓ).card) ∧
      (∀ B : Finset (ZMod q × ZMod q), B.Nonempty → B.card ≤ 3 * K' * q →
        ∃ ℓ, ¬ (B ∩ erdos664_Aset q ω ℓ).Nonempty) := by
  classical
  let Ω := (ZMod q × ZMod q) → ZMod q → Bool
  let α := (ZMod q × ZMod q) × ZMod q
  let eΩ : Ω ≃ (α → Bool) :=
    { toFun := fun ω p => ω p.1 p.2
      invFun := fun f ℓ x => f (ℓ, x)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hcard_α : Fintype.card α = q ^ 3 := by
    dsimp only [α]
    rw [Fintype.card_prod, Fintype.card_prod, ZMod.card]
    ring
  have hcard_Ω : Fintype.card Ω = 2 ^ (q ^ 3) := by
    rw [Fintype.card_congr eΩ, Fintype.card_fun, Fintype.card_bool, hcard_α]
  have hq1000 : 1000 ≤ q := by
    have hD64 : 64 ≤ 2 ^ (6 * K') := by
      calc 64 = 2 ^ 6 := by norm_num
      _ ≤ 2 ^ (6 * K') := Nat.pow_le_pow_right (by omega) (by omega)
    have hC : 1536 ≤ 24 * K' * 2 ^ (6 * K') := by nlinarith
    nlinarith
  have h6K'_le_q : 6 * K' ≤ q := by
    have hD64 : 64 ≤ 2 ^ (6 * K') := by
      calc 64 = 2 ^ 6 := by norm_num
      _ ≤ 2 ^ (6 * K') := Nat.pow_le_pow_right (by omega) (by omega)
    have h1 : 6 * K' ≤ 24 * K' * 2 ^ (6 * K') := by nlinarith
    have h2 : 24 * K' * 2 ^ (6 * K') ≤ (24 * K' * 2 ^ (6 * K')) ^ 2 := by nlinarith
    omega
  set S_tail := ∑ j ∈ Finset.range (2 * q / 5 + 1), Nat.choose q j
  -- Bad 1: some line has ≤ 2q/5 elements
  let Bad1 : Finset Ω :=
    Finset.univ.filter fun ω => ∃ ℓ, (erdos664_Aset q ω ℓ).card ≤ 2 * q / 5
  have hBad1_single : ∀ ℓ : ZMod q × ZMod q,
      (Finset.univ.filter fun ω : Ω => (erdos664_Aset q ω ℓ).card ≤ 2 * q / 5).card =
        2 ^ (q ^ 3 - q) * S_tail := by
    intro ℓ
    let S : Finset α := Finset.univ.image fun x : ZMod q => (ℓ, x)
    have hScard : S.card = q := by
      rw [Finset.card_image_of_injective _ fun x₁ x₂ h => (Prod.mk.inj h).2, Finset.card_univ,
        ZMod.card]
    have hcard_eq : ∀ ω : Ω,
        (erdos664_Aset q ω ℓ).card = (S.filter fun p => eΩ ω p = true).card := by
      intro ω
      rw [erdos664_Aset, Finset.card_image_of_injective _ fun x₁ x₂ h => (Prod.mk.inj h).1]
      refine Finset.card_bij (fun x _ => (ℓ, x)) ?_ ?_ ?_
      · intro x hx
        rw [Finset.mem_filter] at hx ⊢
        exact ⟨Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩, hx.2⟩
      · intro x₁ _ x₂ _ h
        exact (Prod.mk.inj h).2
      · intro p hp
        rw [Finset.mem_filter] at hp
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hp.1
        exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2⟩, rfl⟩
    have hbij : (Finset.univ.filter fun ω : Ω => (erdos664_Aset q ω ℓ).card ≤ 2 * q / 5).card =
        (Finset.univ.filter fun f : α → Bool =>
          (S.filter fun p => f p = true).card ≤ 2 * q / 5).card := by
      refine Finset.card_bij (fun ω _ => eΩ ω) ?_ ?_ ?_
      · intro ω hω
        rw [Finset.mem_filter] at hω ⊢
        exact ⟨Finset.mem_univ _, by rw [← hcard_eq ω]; exact hω.2⟩
      · intro ω₁ _ ω₂ _ h
        exact eΩ.injective h
      · intro f hf
        rw [Finset.mem_filter] at hf
        refine ⟨eΩ.symm f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, eΩ.apply_symm_apply f⟩
        rw [hcard_eq, eΩ.apply_symm_apply]
        exact hf.2
    rw [hbij, erdos664_card_filter_proj_le S (2 * q / 5), hcard_α, hScard]
  have hBad1_le : 3 * Bad1.card < Fintype.card Ω := by
    have hsub : Bad1 ⊆ (Finset.univ : Finset (ZMod q × ZMod q)).biUnion fun ℓ =>
        Finset.univ.filter fun ω : Ω => (erdos664_Aset q ω ℓ).card ≤ 2 * q / 5 := by
      intro ω hω
      rw [Finset.mem_filter] at hω
      obtain ⟨ℓ, hℓ⟩ := hω.2
      exact Finset.mem_biUnion.mpr ⟨ℓ, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hℓ⟩⟩
    have hle1 : Bad1.card ≤ q ^ 2 * (2 ^ (q ^ 3 - q) * S_tail) := by
      calc
        Bad1.card ≤ ((Finset.univ : Finset (ZMod q × ZMod q)).biUnion fun ℓ =>
            Finset.univ.filter fun ω : Ω => (erdos664_Aset q ω ℓ).card ≤ 2 * q / 5).card :=
              Finset.card_le_card hsub
        _ ≤ ∑ ℓ : ZMod q × ZMod q,
            (Finset.univ.filter fun ω : Ω => (erdos664_Aset q ω ℓ).card ≤ 2 * q / 5).card :=
              Finset.card_biUnion_le
        _ = ∑ _ℓ : ZMod q × ZMod q, (2 ^ (q ^ 3 - q) * S_tail) :=
              Finset.sum_congr rfl fun ℓ _ => hBad1_single ℓ
        _ = q ^ 2 * (2 ^ (q ^ 3 - q) * S_tail) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, smul_eq_mul, sq]
    have hq_le_q3 : q ≤ q ^ 3 := by nlinarith
    rw [hcard_Ω]
    calc
      3 * Bad1.card ≤ 3 * (q ^ 2 * (2 ^ (q ^ 3 - q) * S_tail)) := Nat.mul_le_mul_left 3 hle1
      _ = 2 ^ (q ^ 3 - q) * (3 * q ^ 2 * S_tail) := by ring
      _ < 2 ^ (q ^ 3 - q) * 2 ^ q :=
            Nat.mul_lt_mul_of_pos_left (erdos664_bad1_ineq hq1000) (by positivity)
      _ = 2 ^ (q ^ 3) := by rw [← pow_add, Nat.sub_add_cancel hq_le_q3]
  -- Bad 2: some vertex has degree ≤ 2q/5
  let Bad2 : Finset Ω :=
    Finset.univ.filter fun ω =>
      ∃ v, (Finset.univ.filter fun ℓ => v ∈ erdos664_Aset q ω ℓ).card ≤ 2 * q / 5
  have hBad2_single : ∀ v : ZMod q × ZMod q,
      (Finset.univ.filter fun ω : Ω =>
        (Finset.univ.filter fun ℓ => v ∈ erdos664_Aset q ω ℓ).card ≤ 2 * q / 5).card =
        2 ^ (q ^ 3 - q) * S_tail := by
    intro v
    let S : Finset α := Finset.univ.image fun a : ZMod q => ((a, v.2 - a * v.1), v.1)
    have hScard : S.card = q := by
      rw [Finset.card_image_of_injective _ fun a₁ a₂ h => (Prod.mk.inj (Prod.mk.inj h).1).1,
        Finset.card_univ, ZMod.card]
    have hcard_eq : ∀ ω : Ω,
        (Finset.univ.filter fun ℓ => v ∈ erdos664_Aset q ω ℓ).card =
        (S.filter fun p => eΩ ω p = true).card := by
      intro ω
      refine Finset.card_bij (fun ℓ _ => (ℓ, v.1)) ?_ ?_ ?_
      · intro ℓ hℓ
        rw [Finset.mem_filter] at hℓ ⊢
        rw [erdos664_mem_Aset_iff] at hℓ
        refine ⟨Finset.mem_image.mpr ⟨ℓ.1, Finset.mem_univ _, ?_⟩, hℓ.2.2⟩
        refine Prod.ext (Prod.ext rfl ?_) rfl
        linear_combination hℓ.2.1
      · intro ℓ₁ _ ℓ₂ _ h
        exact (Prod.mk.inj h).1
      · intro p hp
        rw [Finset.mem_filter] at hp
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hp.1
        refine ⟨(a, v.2 - a * v.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        rw [erdos664_mem_Aset_iff]
        exact ⟨by dsimp only; ring, hp.2⟩
    have hbij : (Finset.univ.filter fun ω : Ω =>
        (Finset.univ.filter fun ℓ => v ∈ erdos664_Aset q ω ℓ).card ≤ 2 * q / 5).card =
        (Finset.univ.filter fun f : α → Bool =>
          (S.filter fun p => f p = true).card ≤ 2 * q / 5).card := by
      refine Finset.card_bij (fun ω _ => eΩ ω) ?_ ?_ ?_
      · intro ω hω
        rw [Finset.mem_filter] at hω ⊢
        exact ⟨Finset.mem_univ _, by rw [← hcard_eq ω]; exact hω.2⟩
      · intro ω₁ _ ω₂ _ h
        exact eΩ.injective h
      · intro f hf
        rw [Finset.mem_filter] at hf
        refine ⟨eΩ.symm f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, eΩ.apply_symm_apply f⟩
        rw [hcard_eq, eΩ.apply_symm_apply]
        exact hf.2
    rw [hbij, erdos664_card_filter_proj_le S (2 * q / 5), hcard_α, hScard]
  have hBad2_le : 3 * Bad2.card < Fintype.card Ω := by
    have hsub : Bad2 ⊆ (Finset.univ : Finset (ZMod q × ZMod q)).biUnion fun v =>
        Finset.univ.filter fun ω : Ω =>
          (Finset.univ.filter fun ℓ => v ∈ erdos664_Aset q ω ℓ).card ≤ 2 * q / 5 := by
      intro ω hω
      rw [Finset.mem_filter] at hω
      obtain ⟨v, hv⟩ := hω.2
      exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
    have hle1 : Bad2.card ≤ q ^ 2 * (2 ^ (q ^ 3 - q) * S_tail) := by
      calc
        Bad2.card ≤ ((Finset.univ : Finset (ZMod q × ZMod q)).biUnion fun v =>
            Finset.univ.filter fun ω : Ω =>
              (Finset.univ.filter fun ℓ => v ∈ erdos664_Aset q ω ℓ).card ≤ 2 * q / 5).card :=
              Finset.card_le_card hsub
        _ ≤ ∑ v : ZMod q × ZMod q,
            (Finset.univ.filter fun ω : Ω =>
              (Finset.univ.filter fun ℓ => v ∈ erdos664_Aset q ω ℓ).card ≤ 2 * q / 5).card :=
              Finset.card_biUnion_le
        _ = ∑ _v : ZMod q × ZMod q, (2 ^ (q ^ 3 - q) * S_tail) :=
              Finset.sum_congr rfl fun v _ => hBad2_single v
        _ = q ^ 2 * (2 ^ (q ^ 3 - q) * S_tail) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, smul_eq_mul, sq]
    have hq_le_q3 : q ≤ q ^ 3 := by nlinarith
    rw [hcard_Ω]
    calc
      3 * Bad2.card ≤ 3 * (q ^ 2 * (2 ^ (q ^ 3 - q) * S_tail)) := Nat.mul_le_mul_left 3 hle1
      _ = 2 ^ (q ^ 3 - q) * (3 * q ^ 2 * S_tail) := by ring
      _ < 2 ^ (q ^ 3 - q) * 2 ^ q :=
            Nat.mul_lt_mul_of_pos_left (erdos664_bad1_ineq hq1000) (by positivity)
      _ = 2 ^ (q ^ 3) := by rw [← pow_add, Nat.sub_add_cancel hq_le_q3]
  -- Bad 3: some nonempty B with |B| ≤ 3 * K' * q hits every A_ℓ
  set D := 2 ^ (6 * K')
  set h := q ^ 2 / 2
  let SmallB : Finset (Finset (ZMod q × ZMod q)) :=
    Finset.univ.filter fun B => B.Nonempty ∧ B.card ≤ 3 * K' * q
  let Bad3 : Finset Ω :=
    Finset.univ.filter fun ω =>
      ∃ B ∈ SmallB, ∀ ℓ, (B ∩ erdos664_Aset q ω ℓ).Nonempty
  have hBad3_single : ∀ B ∈ SmallB,
      D ^ h * (Finset.univ.filter fun ω : Ω => ∀ ℓ, (B ∩ erdos664_Aset q ω ℓ).Nonempty).card ≤
        (D - 1) ^ h * 2 ^ (q ^ 3) := by
    intro B hB
    have hBcard : B.card ≤ 3 * K' * q := (Finset.mem_filter.mp hB).2.2
    let G : Finset (ZMod q × ZMod q) :=
      Finset.univ.filter fun ℓ => (B ∩ erdos664_line q ℓ).card ≤ 6 * K'
    have hsum_inc : ∑ ℓ : ZMod q × ZMod q, (B ∩ erdos664_line q ℓ).card = B.card * q := by
      have hterm : ∀ ℓ : ZMod q × ZMod q,
          (B ∩ erdos664_line q ℓ).card = ∑ v ∈ B, if v ∈ erdos664_line q ℓ then 1 else 0 := by
        intro ℓ
        rw [← Finset.card_filter]
        rfl
      simp_rw [hterm]
      rw [Finset.sum_comm]
      calc
        ∑ v ∈ B, ∑ ℓ : ZMod q × ZMod q, (if v ∈ erdos664_line q ℓ then 1 else 0)
            = ∑ v ∈ B, (Finset.univ.filter fun ℓ => v ∈ erdos664_line q ℓ).card := by
              refine Finset.sum_congr rfl fun v _ => ?_
              rw [Finset.sum_boole, Nat.cast_id]
        _ = ∑ _v ∈ B, q := Finset.sum_congr rfl fun v _ => erdos664_card_lines_through v
        _ = B.card * q := by rw [Finset.sum_const, smul_eq_mul]
    have hG_ge : h ≤ G.card := by
      let Gc := Finset.univ.filter fun ℓ : ZMod q × ZMod q => ¬ (B ∩ erdos664_line q ℓ).card ≤ 6 * K'
      have hsplit : G.card + Gc.card = q ^ 2 := by
        rw [← Finset.card_union_of_disjoint
          (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
        have huniv : G ∪ Gc = Finset.univ := by
          ext ℓ
          simp only [G, Gc, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          exact iff_true_intro (em _)
        rw [huniv, Finset.card_univ, Fintype.card_prod, ZMod.card, sq]
      have hGc_sum : Gc.card * (6 * K') ≤ ∑ ℓ ∈ Gc, (B ∩ erdos664_line q ℓ).card := by
        calc
          Gc.card * (6 * K') = ∑ _ℓ ∈ Gc, (6 * K') := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ ℓ ∈ Gc, (B ∩ erdos664_line q ℓ).card := by
            refine Finset.sum_le_sum fun ℓ hℓ => ?_
            have := (Finset.mem_filter.mp hℓ).2
            omega
      have hsub_sum : ∑ ℓ ∈ Gc, (B ∩ erdos664_line q ℓ).card ≤
          ∑ ℓ : ZMod q × ZMod q, (B ∩ erdos664_line q ℓ).card :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ Gc)
      have hbound : Gc.card * (6 * K') ≤ 3 * K' * q ^ 2 := by
        calc
          Gc.card * (6 * K') ≤ B.card * q := le_trans hGc_sum (hsum_inc ▸ hsub_sum)
          _ ≤ (3 * K' * q) * q := Nat.mul_le_mul_right q hBcard
          _ = 3 * K' * q ^ 2 := by ring
      have h2Gc : 2 * Gc.card ≤ q ^ 2 := by
        have : (3 * K') * (2 * Gc.card) ≤ (3 * K') * q ^ 2 := by linarith
        exact Nat.le_of_mul_le_mul_left this (by omega)
      omega
    let P : (ZMod q × ZMod q) → (ZMod q → Bool) → Prop :=
      fun ℓ f => ℓ ∈ G → ∃ x : ZMod q, (x, ℓ.1 * x + ℓ.2) ∈ B ∧ f x = true
    have hsub_P : (Finset.univ.filter fun ω : Ω => ∀ ℓ, (B ∩ erdos664_Aset q ω ℓ).Nonempty) ⊆
        Finset.univ.filter fun ω : Ω => ∀ ℓ, P ℓ (ω ℓ) := by
      intro ω hω
      rw [Finset.mem_filter] at hω ⊢
      refine ⟨Finset.mem_univ _, fun ℓ _ => ?_⟩
      obtain ⟨v, hv⟩ := hω.2 ℓ
      rw [Finset.mem_inter, erdos664_mem_Aset_iff] at hv
      refine ⟨v.1, ?_, hv.2.2⟩
      have hv_eq : (v.1, ℓ.1 * v.1 + ℓ.2) = v := Prod.ext rfl hv.2.1.symm
      rw [hv_eq]
      exact hv.1
    have hcard_P : (Finset.univ.filter fun ω : Ω => ∀ ℓ, P ℓ (ω ℓ)).card =
        ∏ ℓ : ZMod q × ZMod q, (Finset.univ.filter fun f : ZMod q → Bool => P ℓ f).card := by
      have heq : (Finset.univ.filter fun ω : (ZMod q × ZMod q) → ZMod q → Bool => ∀ ℓ, P ℓ (ω ℓ)) =
          Fintype.piFinset (fun ℓ : ZMod q × ZMod q =>
            Finset.univ.filter fun f : ZMod q → Bool => P ℓ f) := by
        ext ω
        rw [Finset.mem_filter, Fintype.mem_piFinset]
        simp only [Finset.mem_univ, true_and, Finset.mem_filter]
      exact (congrArg Finset.card heq).trans (Fintype.card_piFinset _)
    have hfac_G : ∀ ℓ ∈ G,
        (Finset.univ.filter fun f : ZMod q → Bool => P ℓ f).card ≤ 2 ^ (q - 6 * K') * (D - 1) := by
      intro ℓ hℓG
      let X : Finset (ZMod q) := Finset.univ.filter fun x => (x, ℓ.1 * x + ℓ.2) ∈ B
      have hXcard : X.card ≤ 6 * K' := by
        have hXeq : X.card = (B ∩ erdos664_line q ℓ).card := by
          refine Finset.card_bij (fun x _ => (x, ℓ.1 * x + ℓ.2)) ?_ ?_ ?_
          · intro x hx
            rw [Finset.mem_filter] at hx
            exact Finset.mem_inter.mpr ⟨hx.2, (erdos664_mem_line_iff _ _).mpr rfl⟩
          · intro x₁ _ x₂ _ h
            exact (Prod.mk.inj h).1
          · intro v hv
            rw [Finset.mem_inter, erdos664_mem_line_iff] at hv
            refine ⟨v.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Prod.ext rfl hv.2.symm⟩
            have : (v.1, ℓ.1 * v.1 + ℓ.2) = v := Prod.ext rfl hv.2.symm
            rw [this]
            exact hv.1
        rw [hXeq]
        exact (Finset.mem_filter.mp hℓG).2
      have hcompl : (Finset.univ.filter fun f : ZMod q → Bool => ¬ P ℓ f).card =
          2 ^ (q - X.card) := by
        have heq : (Finset.univ.filter fun f : ZMod q → Bool => ¬ P ℓ f) =
            Finset.univ.filter fun f : ZMod q → Bool => (X.filter fun x => f x = true).card ≤ 0 := by
          ext f
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.le_zero,
            Finset.card_eq_zero, Finset.filter_eq_empty_iff, P, X]
          constructor
          · intro hnp x hx hfx
            exact hnp fun _ => ⟨x, hx, hfx⟩
          · intro hall hp
            obtain ⟨x, hxB, hfx⟩ := hp hℓG
            exact hall hxB hfx
        rw [heq, erdos664_card_filter_proj_le X 0, ZMod.card]
        simp
      have htot : (Finset.univ.filter fun f : ZMod q → Bool => P ℓ f).card +
          (Finset.univ.filter fun f : ZMod q → Bool => ¬ P ℓ f).card = 2 ^ q := by
        rw [← Finset.card_union_of_disjoint
          (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
        have huniv : (Finset.univ.filter fun f : ZMod q → Bool => P ℓ f) ∪
            (Finset.univ.filter fun f : ZMod q → Bool => ¬ P ℓ f) = Finset.univ := by
          ext f; simp [em]
        rw [huniv, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, ZMod.card]
      have hpow_ge : 2 ^ (q - 6 * K') ≤ 2 ^ (q - X.card) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have hsub_eq : 2 ^ (q - 6 * K') * (D - 1) + 2 ^ (q - 6 * K') = 2 ^ q := by
        have hD1 : 1 ≤ D := Nat.one_le_pow _ _ (by omega)
        calc
          2 ^ (q - 6 * K') * (D - 1) + 2 ^ (q - 6 * K')
              = 2 ^ (q - 6 * K') * ((D - 1) + 1) := by ring
          _ = 2 ^ (q - 6 * K') * 2 ^ (6 * K') := by rw [Nat.sub_add_cancel hD1]
          _ = 2 ^ q := by rw [← pow_add, Nat.sub_add_cancel h6K'_le_q]
      omega
    have hfac_all : ∀ ℓ : ZMod q × ZMod q,
        (Finset.univ.filter fun f : ZMod q → Bool => P ℓ f).card ≤ 2 ^ q := by
      intro ℓ
      calc
        (Finset.univ.filter fun f : ZMod q → Bool => P ℓ f).card
            ≤ (Finset.univ : Finset (ZMod q → Bool)).card := Finset.card_le_card (Finset.filter_subset _ _)
        _ = 2 ^ q := by rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, ZMod.card]
    have hprod_le : D ^ G.card *
        (Finset.univ.filter fun ω : Ω => ∀ ℓ, P ℓ (ω ℓ)).card ≤
        (D - 1) ^ G.card * 2 ^ (q ^ 3) := by
      rw [hcard_P]
      have hsplit_prod : (∏ ℓ : ZMod q × ZMod q,
          (Finset.univ.filter fun f : ZMod q → Bool => P ℓ f).card) =
          (∏ ℓ ∈ G, (Finset.univ.filter fun f : ZMod q → Bool => P ℓ f).card) *
          (∏ ℓ ∈ Finset.univ \ G, (Finset.univ.filter fun f : ZMod q → Bool => P ℓ f).card) := by
        rw [mul_comm, Finset.prod_sdiff (Finset.subset_univ G)]
      rw [hsplit_prod]
      have hG_prod : ∏ ℓ ∈ G, (Finset.univ.filter fun f : ZMod q → Bool => P ℓ f).card ≤
          (2 ^ (q - 6 * K') * (D - 1)) ^ G.card := by
        calc
          ∏ ℓ ∈ G, (Finset.univ.filter fun f : ZMod q → Bool => P ℓ f).card
              ≤ ∏ _ℓ ∈ G, (2 ^ (q - 6 * K') * (D - 1)) := Finset.prod_le_prod' hfac_G
          _ = (2 ^ (q - 6 * K') * (D - 1)) ^ G.card := Finset.prod_const _
      have hGc_prod : ∏ ℓ ∈ Finset.univ \ G,
          (Finset.univ.filter fun f : ZMod q → Bool => P ℓ f).card ≤
          (2 ^ q) ^ (q ^ 2 - G.card) := by
        have hcard_sdiff : (Finset.univ \ G).card = q ^ 2 - G.card := by
          have hs : (Finset.univ \ G).card + G.card = q ^ 2 := by
            rw [← Finset.card_union_of_disjoint Finset.sdiff_disjoint,
              Finset.sdiff_union_of_subset (Finset.subset_univ G),
              Finset.card_univ, Fintype.card_prod, ZMod.card, sq]
          omega
        calc
          ∏ ℓ ∈ Finset.univ \ G, (Finset.univ.filter fun f : ZMod q → Bool => P ℓ f).card
              ≤ ∏ _ℓ ∈ Finset.univ \ G, 2 ^ q := Finset.prod_le_prod' fun ℓ _ => hfac_all ℓ
          _ = (2 ^ q) ^ (Finset.univ \ G).card := Finset.prod_const _
          _ = (2 ^ q) ^ (q ^ 2 - G.card) := by rw [hcard_sdiff]
      have hG_le_q2 : G.card ≤ q ^ 2 := by
        have := Finset.card_le_univ G
        rwa [Fintype.card_prod, ZMod.card, ← sq] at this
      calc
        D ^ G.card * ((∏ ℓ ∈ G, _) * (∏ ℓ ∈ Finset.univ \ G, _))
            ≤ D ^ G.card * ((2 ^ (q - 6 * K') * (D - 1)) ^ G.card * (2 ^ q) ^ (q ^ 2 - G.card)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul hG_prod hGc_prod)
        _ = (D - 1) ^ G.card * ((2 ^ (q - 6 * K') * D) ^ G.card * (2 ^ q) ^ (q ^ 2 - G.card)) := by
              rw [mul_pow, mul_pow]; ring
        _ = (D - 1) ^ G.card * ((2 ^ q) ^ G.card * (2 ^ q) ^ (q ^ 2 - G.card)) := by
              rw [← pow_add, Nat.sub_add_cancel h6K'_le_q]
        _ = (D - 1) ^ G.card * (2 ^ q) ^ (q ^ 2) := by
              rw [← pow_add, Nat.add_sub_cancel' hG_le_q2]
        _ = (D - 1) ^ G.card * 2 ^ (q ^ 3) := by
              rw [← pow_mul, show q * q ^ 2 = q ^ 3 by ring]
    have hmul_drop : D ^ (G.card - h) *
        (D ^ h * (Finset.univ.filter fun ω : Ω => ∀ ℓ, (B ∩ erdos664_Aset q ω ℓ).Nonempty).card) ≤
        D ^ (G.card - h) * ((D - 1) ^ h * 2 ^ (q ^ 3)) := by
      calc
        D ^ (G.card - h) * (D ^ h * (Finset.univ.filter fun ω : Ω =>
            ∀ ℓ, (B ∩ erdos664_Aset q ω ℓ).Nonempty).card)
            = D ^ G.card * (Finset.univ.filter fun ω : Ω =>
                ∀ ℓ, (B ∩ erdos664_Aset q ω ℓ).Nonempty).card := by
              rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hG_ge]
        _ ≤ D ^ G.card * (Finset.univ.filter fun ω : Ω => ∀ ℓ, P ℓ (ω ℓ)).card :=
              Nat.mul_le_mul_left _ (Finset.card_le_card hsub_P)
        _ ≤ (D - 1) ^ G.card * 2 ^ (q ^ 3) := hprod_le
        _ = (D - 1) ^ (G.card - h) * ((D - 1) ^ h * 2 ^ (q ^ 3)) := by
              rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hG_ge]
        _ ≤ D ^ (G.card - h) * ((D - 1) ^ h * 2 ^ (q ^ 3)) :=
              Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.sub_le D 1) _)
    exact Nat.le_of_mul_le_mul_left hmul_drop (by positivity)
  have hBad3_le : 3 * Bad3.card < Fintype.card Ω := by
    have hsub : Bad3 ⊆ SmallB.biUnion fun B =>
        Finset.univ.filter fun ω : Ω => ∀ ℓ, (B ∩ erdos664_Aset q ω ℓ).Nonempty := by
      intro ω hω
      rw [Finset.mem_filter] at hω
      obtain ⟨B, hB, hhit⟩ := hω.2
      exact Finset.mem_biUnion.mpr ⟨B, hB, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhit⟩⟩
    have hSmallB_card : SmallB.card ≤ q ^ (6 * K' * q) := by
      have h := erdos664_card_nonempty_finset_le (V := ZMod q × ZMod q) (3 * K' * q)
      rw [Fintype.card_prod, ZMod.card, ← sq, ← pow_mul,
        show 2 * (3 * K' * q) = 6 * K' * q by ring] at h
      exact h
    have hmul : D ^ h * (3 * Bad3.card) < D ^ h * Fintype.card Ω := by
      rw [hcard_Ω]
      calc
        D ^ h * (3 * Bad3.card)
            = 3 * (D ^ h * Bad3.card) := by ring
        _ ≤ 3 * (D ^ h * ∑ B ∈ SmallB, (Finset.univ.filter fun ω : Ω =>
              ∀ ℓ, (B ∩ erdos664_Aset q ω ℓ).Nonempty).card) :=
              Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left _
                (le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le))
        _ = 3 * ∑ B ∈ SmallB, D ^ h * (Finset.univ.filter fun ω : Ω =>
              ∀ ℓ, (B ∩ erdos664_Aset q ω ℓ).Nonempty).card := by rw [Finset.mul_sum]
        _ ≤ 3 * ∑ _B ∈ SmallB, ((D - 1) ^ h * 2 ^ (q ^ 3)) :=
              Nat.mul_le_mul_left 3 (Finset.sum_le_sum hBad3_single)
        _ = 3 * SmallB.card * (D - 1) ^ h * 2 ^ (q ^ 3) := by
              rw [Finset.sum_const, smul_eq_mul]; ring
        _ ≤ 3 * q ^ (6 * K' * q) * (D - 1) ^ h * 2 ^ (q ^ 3) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
                (Nat.mul_le_mul_left 3 hSmallB_card))
        _ < D ^ h * 2 ^ (q ^ 3) :=
              Nat.mul_lt_mul_of_pos_right (erdos664_bad3_ineq hK' hq) (by positivity)
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hunion_lt : (Bad1 ∪ Bad2 ∪ Bad3).card < (Finset.univ : Finset Ω).card := by
    rw [Finset.card_univ]
    have h1 : (Bad1 ∪ Bad2 ∪ Bad3).card ≤ Bad1.card + Bad2.card + Bad3.card :=
      le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    omega
  have hne : (Finset.univ \ (Bad1 ∪ Bad2 ∪ Bad3)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : (Finset.univ : Finset Ω) ⊆ Bad1 ∪ Bad2 ∪ Bad3 := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have := Finset.card_le_card hsub
    omega
  obtain ⟨ω, hω⟩ := hne
  rw [Finset.mem_sdiff, Finset.mem_union, Finset.mem_union] at hω
  have hnot1 : ω ∉ Bad1 := fun h => hω.2 (Or.inl (Or.inl h))
  have hnot2 : ω ∉ Bad2 := fun h => hω.2 (Or.inl (Or.inr h))
  have hnot3 : ω ∉ Bad3 := fun h => hω.2 (Or.inr h)
  refine ⟨ω, ?_, ?_, ?_⟩
  · intro ℓ
    by_contra hle
    exact hnot1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨ℓ, by omega⟩⟩)
  · intro v
    by_contra hle
    exact hnot2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨v, by omega⟩⟩)
  · intro B hBne hBcard
    by_contra hall
    push Not at hall
    exact hnot3 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ⟨B, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hBne, hBcard⟩⟩, hall⟩⟩)

/- ### Section 4: Main theorem -/

theorem erdos_664.variants.two_fifths :
    ¬ ∃ K : ℕ, ∀ (n m : ℕ) (A : Fin m → Finset (Fin n)),
      (∀ i, 2 / 5 * √n < (A i).card) → (∀ i j, i ≠ j → (A i ∩ A j).card ≤ 1) →
        ∃ B : Finset (Fin n), (∀ i, (B ∩ A i).Nonempty) ∧
          ∀ i, (B ∩ A i).card ≤ K := by
  classical
  rintro ⟨K, hK⟩
  set K' := K + 1
  have hK' : 1 ≤ K' := by omega
  obtain ⟨q, hq_ge, hq_prime⟩ := Nat.exists_infinite_primes ((24 * K' * 2 ^ (6 * K')) ^ 2)
  have : Fact q.Prime := ⟨hq_prime⟩
  obtain ⟨ω, hA_size, hdeg, hsmallB⟩ := erdos664_exists_good_omega K' q hK' hq_ge
  let e : Fin (q ^ 2) ≃ (ZMod q × ZMod q) :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_prod, ZMod.card, sq])).symm
  let A : Fin (q ^ 2) → Finset (Fin (q ^ 2)) :=
    fun i => (erdos664_Aset q ω (e i)).map e.symm.toEmbedding
  have hA_card : ∀ i : Fin (q ^ 2), (2 / 5 : ℝ) * √((q ^ 2 : ℕ) : ℝ) < ((A i).card : ℝ) := by
    intro i
    have hsqrt : √((q ^ 2 : ℕ) : ℝ) = (q : ℝ) := by
      rw [Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg q)]
    rw [hsqrt]
    have hgt : 2 * q / 5 < (A i).card := by
      dsimp only [A]
      rw [Finset.card_map]
      exact hA_size (e i)
    have hnat : 2 * q < 5 * (A i).card := by omega
    have hreal : (2 : ℝ) * (q : ℝ) < 5 * ((A i).card : ℝ) := by exact_mod_cast hnat
    linarith
  have hA_inter : ∀ i j : Fin (q ^ 2), i ≠ j → (A i ∩ A j).card ≤ 1 := by
    intro i j hij
    have hsub : (A i ∩ A j).card ≤ (erdos664_line q (e i) ∩ erdos664_line q (e j)).card := by
      have hmap : (A i ∩ A j).card = (erdos664_Aset q ω (e i) ∩ erdos664_Aset q ω (e j)).card := by
        dsimp only [A]
        rw [← Finset.map_inter, Finset.card_map]
      rw [hmap]
      exact Finset.card_le_card (Finset.inter_subset_inter
        (erdos664_Aset_subset_line q ω (e i)) (erdos664_Aset_subset_line q ω (e j)))
    exact le_trans hsub (erdos664_line_inter_card_le_one (fun h => hij (e.injective h)))
  obtain ⟨B_fin, hB_hit, hB_le⟩ := hK (q ^ 2) (q ^ 2) A hA_card hA_inter
  let B : Finset (ZMod q × ZMod q) := B_fin.map e.toEmbedding
  have hB_hit' : ∀ ℓ, (B ∩ erdos664_Aset q ω ℓ).Nonempty := by
    intro ℓ
    obtain ⟨x, hx⟩ := hB_hit (e.symm ℓ)
    rw [Finset.mem_inter] at hx
    refine ⟨e x, Finset.mem_inter.mpr ⟨Finset.mem_map.mpr ⟨x, hx.1, rfl⟩, ?_⟩⟩
    dsimp only [A] at hx
    rw [e.apply_symm_apply, Finset.mem_map] at hx
    obtain ⟨v, hv, hvx⟩ := hx.2
    have : v = e x := by
      have := congrArg e hvx
      simpa using this
    exact this ▸ hv
  have hB_le' : ∀ ℓ, (B ∩ erdos664_Aset q ω ℓ).card ≤ K := by
    intro ℓ
    have hcard : (B ∩ erdos664_Aset q ω ℓ).card = (B_fin ∩ A (e.symm ℓ)).card := by
      refine Finset.card_bij (fun v _ => e.symm v) ?_ ?_ ?_
      · intro v hv
        rw [Finset.mem_inter] at hv ⊢
        obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hv.1
        refine ⟨by simpa using hx, ?_⟩
        dsimp only [A]
        rw [e.apply_symm_apply]
        exact Finset.mem_map.mpr ⟨e x, hv.2, rfl⟩
      · intro v₁ _ v₂ _ h
        exact e.symm.injective h
      · intro x hx
        rw [Finset.mem_inter] at hx
        refine ⟨e x, Finset.mem_inter.mpr ⟨Finset.mem_map.mpr ⟨x, hx.1, rfl⟩, ?_⟩,
          e.symm_apply_apply x⟩
        dsimp only [A] at hx
        rw [e.apply_symm_apply, Finset.mem_map] at hx
        obtain ⟨v, hv, hvx⟩ := hx.2
        have : v = e x := by
          have := congrArg e hvx
          simpa using this
        exact this ▸ hv
    rw [hcard]
    exact hB_le (e.symm ℓ)
  have hB_nonempty : B.Nonempty := by
    obtain ⟨v, hv⟩ := hB_hit' (0, 0)
    exact ⟨v, (Finset.mem_inter.mp hv).1⟩
  have hB_big : 3 * K' * q < B.card := by
    by_contra hle
    obtain ⟨ℓ, hmiss⟩ := hsmallB B hB_nonempty (by omega)
    exact hmiss (hB_hit' ℓ)
  have hsum_eq : ∑ ℓ : ZMod q × ZMod q, (B ∩ erdos664_Aset q ω ℓ).card =
      ∑ v ∈ B, (Finset.univ.filter fun ℓ => v ∈ erdos664_Aset q ω ℓ).card := by
    have hterm : ∀ ℓ : ZMod q × ZMod q,
        (B ∩ erdos664_Aset q ω ℓ).card = ∑ v ∈ B, if v ∈ erdos664_Aset q ω ℓ then 1 else 0 := by
      intro ℓ
      rw [← Finset.card_filter]
      rfl
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_boole, Nat.cast_id]
  have hsum_hi : 5 * ∑ ℓ : ZMod q × ZMod q, (B ∩ erdos664_Aset q ω ℓ).card ≤ 5 * K' * q ^ 2 := by
    have h1 : ∑ ℓ : ZMod q × ZMod q, (B ∩ erdos664_Aset q ω ℓ).card ≤ q ^ 2 * K := by
      calc
        ∑ ℓ : ZMod q × ZMod q, (B ∩ erdos664_Aset q ω ℓ).card
            ≤ ∑ _ℓ : ZMod q × ZMod q, K := Finset.sum_le_sum fun ℓ _ => hB_le' ℓ
        _ = q ^ 2 * K := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, smul_eq_mul, sq]
    have hKK' : K ≤ K' := by omega
    nlinarith
  have hsum_lo : 6 * K' * q ^ 2 ≤ 5 * ∑ ℓ : ZMod q × ZMod q, (B ∩ erdos664_Aset q ω ℓ).card := by
    rw [hsum_eq, Finset.mul_sum]
    calc
      6 * K' * q ^ 2 = (3 * K' * q) * (2 * q) := by ring
      _ ≤ B.card * (2 * q) := Nat.mul_le_mul_right _ hB_big.le
      _ = ∑ _v ∈ B, (2 * q) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ v ∈ B, 5 * (Finset.univ.filter fun ℓ => v ∈ erdos664_Aset q ω ℓ).card := by
          refine Finset.sum_le_sum fun v _ => ?_
          have := hdeg v
          omega
  have hq_pos : 0 < q := hq_prime.pos
  nlinarith

end OpenProofs.Erdos664
