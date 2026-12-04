import FormalConjectures.ErdosProblems.«10»

/-!
# `Erdos10.erdos_10.variants.grechuk`

Upstream: `Erdos10.erdos_10.variants.grechuk` (category research solved), `FormalConjectures/ErdosProblems/10.lean` line 123.
Proof idea: Following Crocker (1971) and Grechuk's parity reduction, define the strictly increasing
sequence `N m = K₀ * W (16 + 12 * m)` where `W n = 114689 * (2 ^ 4096 - 1) * ∏_{k=13}^{n-1} F_k`
with `F_k = 2 ^ (2 ^ k) + 1` and `114689 ∣ F_12`. Because `(2 ^ 4096 + 1) * W n = 114689 * (2 ^ (2 ^ n) - 1)`
and `K₀ * 114689 ≤ 2 ^ 4096 + 1`, we have `N m < 2 ^ (2 ^ n)`. With `K₀` chosen by CRT, we have
`N m ≡ 131071 (mod 131072)` (so `N m + 1` is even and `N m ≡ 31 (mod 32)`) and `N m ≡ 2 ^ r (mod q)`
across a 22-prime covering system of period `720` using only non-Fermat primes `q < 65535`.
If `N m + 1 = p + S` with `S` a sum of at most three powers of `2`: `p = 2` fails modulo `32` because
no sum of at most three powers of `2` is `30 (mod 32)`. For odd prime `p`, parity forces at least one
summand `2 ^ 0 = 1`, leaving `N m = p + S'` with at most two powers of `2`. Zero summands fail since
`3 ∣ N m` and `N m > 3`; one summand (or two equal summands) fails by the 22-prime covering system
combined with `N m ≡ 131071 (mod 131072)` and `q < 65535`; two distinct summands `2 ^ x + 2 ^ y`
with `0 < y - x < 2 ^ n` are divisible by `F_k` where `k = v₂(y - x) < n`, forcing `p = F_k` (for `k ≠ 12`)
or `p = 114689` (for `k = 12`), both impossible modulo `32`.
-/

open Filter
open Erdos10

namespace OpenProofs.Erdos10

private def e10Gr_fermat (k : ℕ) : ℕ := 2 ^ (2 ^ k) + 1

private def e10Gr_q12 : ℕ := 114689

private def e10Gr_K0 : ℕ :=
  137199534818235581915925359027030097785279692751083814913

private def e10Gr_W (n : ℕ) : ℕ :=
  e10Gr_q12 * (2 ^ 4096 - 1) * ∏ k ∈ Finset.Ico 13 n, e10Gr_fermat k

private def e10Gr_N (m : ℕ) : ℕ :=
  e10Gr_K0 * e10Gr_W (16 + 12 * m)

private def e10Gr_seq (m : ℕ) : ℕ :=
  e10Gr_N m + 1

private def e10Gr_cover : List (ℕ × ℕ × ℕ) :=
  [ (0, 3, 7),
    (3, 5, 31),
    (8, 9, 73),
    (0, 10, 11),
    (1, 12, 13),
    (4, 15, 151),
    (11, 18, 19),
    (6, 20, 41),
    (19, 24, 241),
    (22, 30, 331),
    (23, 36, 37),
    (5, 36, 109),
    (2, 45, 631),
    (29, 45, 23311),
    (31, 48, 97),
    (7, 48, 673),
    (2, 60, 61),
    (16, 60, 1321),
    (68, 72, 433),
    (32, 72, 38737),
    (56, 180, 181),
    (14, 180, 54001) ]

private lemma e10Gr_sub_one_mul_add_one {x : ℕ} (hx : 1 ≤ x) :
    (x - 1) * (x + 1) = x * x - 1 := by
  obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le' hx
  have h : (y + 1) * (y + 1) = y * (y + 2) + 1 := by ring
  rw [h]
  simp

private lemma e10Gr_W_identity {n : ℕ} (hn : 13 ≤ n) :
    (2 ^ 4096 + 1) * e10Gr_W n = e10Gr_q12 * (2 ^ (2 ^ n) - 1) := by
  induction n, hn using Nat.le_induction with
  | base =>
    unfold e10Gr_W
    simp only [Finset.Ico_self, Finset.prod_empty, mul_one]
    have hpow : (2 : ℕ) ^ (2 ^ 13) = 2 ^ 4096 * 2 ^ 4096 := by
      rw [← pow_add]
      congr 1
    rw [hpow, ← e10Gr_sub_one_mul_add_one (Nat.one_le_pow 4096 2 (by norm_num))]
    rw [mul_left_comm, mul_comm (2 ^ 4096 + 1)]
  | succ k hk ih =>
    have hW : e10Gr_W (k + 1) = e10Gr_W k * e10Gr_fermat k := by
      unfold e10Gr_W
      rw [Finset.prod_Ico_succ_top hk, ← mul_assoc]
    rw [hW, ← mul_assoc, ih, mul_assoc]
    unfold e10Gr_fermat
    have hpow : 2 ^ (2 ^ (k + 1)) = 2 ^ (2 ^ k) * 2 ^ (2 ^ k) := by
      rw [← pow_add, pow_succ, mul_two]
    rw [hpow, ← e10Gr_sub_one_mul_add_one (Nat.one_le_pow (2 ^ k) 2 (by norm_num))]

private lemma e10Gr_N_identity (m : ℕ) :
    (2 ^ 4096 + 1) * e10Gr_N m = e10Gr_K0 * e10Gr_q12 * (2 ^ (2 ^ (16 + 12 * m)) - 1) := by
  unfold e10Gr_N
  rw [mul_left_comm, e10Gr_W_identity (by omega), ← mul_assoc]

private lemma e10Gr_N_add_identity (m : ℕ) :
    (2 ^ 4096 + 1) * e10Gr_N m + e10Gr_K0 * e10Gr_q12 =
      e10Gr_K0 * e10Gr_q12 * 2 ^ (2 ^ (16 + 12 * m)) := by
  have h1 : 1 ≤ 2 ^ (2 ^ (16 + 12 * m)) := Nat.one_le_pow _ 2 (by norm_num)
  rw [e10Gr_N_identity m, ← mul_add_one, Nat.sub_add_cancel h1]

private lemma e10Gr_K0_q12_le : e10Gr_K0 * e10Gr_q12 ≤ 2 ^ 4096 + 1 := by
  have h1 : e10Gr_K0 * e10Gr_q12 ≤ 2 ^ 250 := by
    unfold e10Gr_K0 e10Gr_q12
    norm_num
  have h2 : (2 : ℕ) ^ 250 ≤ 2 ^ 4096 :=
    Nat.pow_le_pow_right (Nat.succ_pos 1) (by omega)
  exact le_trans h1 (le_trans h2 (Nat.le_add_right _ 1))

private lemma e10Gr_N_lt (m : ℕ) : e10Gr_N m < 2 ^ (2 ^ (16 + 12 * m)) := by
  have h1 : (2 ^ 4096 + 1) * e10Gr_N m ≤ (2 ^ 4096 + 1) * (2 ^ (2 ^ (16 + 12 * m)) - 1) := by
    rw [e10Gr_N_identity m]
    exact Nat.mul_le_mul_right _ e10Gr_K0_q12_le
  have hle : e10Gr_N m ≤ 2 ^ (2 ^ (16 + 12 * m)) - 1 :=
    Nat.le_of_mul_le_mul_left h1 (Nat.add_pos_right _ Nat.one_pos)
  have hpos : 1 ≤ 2 ^ (2 ^ (16 + 12 * m)) := Nat.one_le_pow _ 2 (by decide)
  exact Nat.lt_of_le_of_lt hle (Nat.sub_lt hpos Nat.one_pos)

private lemma e10Gr_fermat_dvd_two_pow_sub_one {k j : ℕ} (hkj : k < j) :
    e10Gr_fermat k ∣ 2 ^ (2 ^ j) - 1 := by
  induction j, hkj using Nat.le_induction with
  | base =>
    have hpow : 2 ^ (2 ^ (k + 1)) = 2 ^ (2 ^ k) * 2 ^ (2 ^ k) := by
      rw [← pow_add, pow_succ, mul_two]
    rw [hpow, ← e10Gr_sub_one_mul_add_one (Nat.one_le_pow (2 ^ k) 2 (by norm_num))]
    exact dvd_mul_left (e10Gr_fermat k) _
  | succ r hr ih =>
    have hpow : 2 ^ (2 ^ (r + 1)) = 2 ^ (2 ^ r) * 2 ^ (2 ^ r) := by
      rw [← pow_add, pow_succ, mul_two]
    rw [hpow, ← e10Gr_sub_one_mul_add_one (Nat.one_le_pow (2 ^ r) 2 (by norm_num))]
    exact dvd_mul_of_dvd_left ih _

private lemma e10Gr_fermat_dvd_N {m k : ℕ} (hk : k < 16 + 12 * m) (hne : k ≠ 12) :
    e10Gr_fermat k ∣ e10Gr_N m := by
  unfold e10Gr_N e10Gr_W
  by_cases hlt : k < 12
  · have h1 : e10Gr_fermat k ∣ 2 ^ 4096 - 1 := by
      have h0 := e10Gr_fermat_dvd_two_pow_sub_one hlt
      rwa [show (2 : ℕ) ^ 12 = 4096 by norm_num] at h0
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h1 _) _) _
  · have hge : 13 ≤ k := by omega
    have hmem : k ∈ Finset.Ico 13 (16 + 12 * m) := Finset.mem_Ico.mpr ⟨hge, hk⟩
    have h1 : e10Gr_fermat k ∣ ∏ j ∈ Finset.Ico 13 (16 + 12 * m), e10Gr_fermat j :=
      Finset.dvd_prod_of_mem _ hmem
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h1 _) _

private lemma e10Gr_q12_dvd_N (m : ℕ) : e10Gr_q12 ∣ e10Gr_N m := by
  unfold e10Gr_N e10Gr_W
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _

private lemma e10Gr_q12_prime : e10Gr_q12.Prime := by
  unfold e10Gr_q12
  norm_num

private lemma e10Gr_q12_dvd_fermat12 : e10Gr_q12 ∣ e10Gr_fermat 12 := by
  have h16 : 2 ^ 16 % 114689 = 65536 := by norm_num
  have h32 : 2 ^ 32 % 114689 = 93624 := by
    rw [show (2 : ℕ) ^ 32 = (2 ^ 16) ^ 2 by rw [← pow_mul], Nat.pow_mod, h16]
  have h64 : 2 ^ 64 % 114689 = 2484 := by
    rw [show (2 : ℕ) ^ 64 = (2 ^ 32) ^ 2 by rw [← pow_mul], Nat.pow_mod, h32]
  have h128 : 2 ^ 128 % 114689 = 91739 := by
    rw [show (2 : ℕ) ^ 128 = (2 ^ 64) ^ 2 by rw [← pow_mul], Nat.pow_mod, h64]
  have h256 : 2 ^ 256 % 114689 = 50612 := by
    rw [show (2 : ℕ) ^ 256 = (2 ^ 128) ^ 2 by rw [← pow_mul], Nat.pow_mod, h128]
  have h512 : 2 ^ 512 % 114689 = 110418 := by
    rw [show (2 : ℕ) ^ 512 = (2 ^ 256) ^ 2 by rw [← pow_mul], Nat.pow_mod, h256]
  have h1024 : 2 ^ 1024 % 114689 = 5890 := by
    rw [show (2 : ℕ) ^ 1024 = (2 ^ 512) ^ 2 by rw [← pow_mul], Nat.pow_mod, h512]
  have h2048 : 2 ^ 2048 % 114689 = 56022 := by
    rw [show (2 : ℕ) ^ 2048 = (2 ^ 1024) ^ 2 by rw [← pow_mul], Nat.pow_mod, h1024]
  have h4096 : 2 ^ 4096 % 114689 = 114688 := by
    rw [show (2 : ℕ) ^ 4096 = (2 ^ 2048) ^ 2 by rw [← pow_mul], Nat.pow_mod, h2048]
  apply Nat.dvd_of_mod_eq_zero
  unfold e10Gr_fermat e10Gr_q12
  rw [show (2 : ℕ) ^ 12 = 4096 by norm_num, Nat.add_mod, h4096]

private lemma e10Gr_pow_mod_131072_zero {e : ℕ} (he : 17 ≤ e) :
    2 ^ e % 131072 = 0 := by
  have h : 2 ^ e = 131072 * 2 ^ (e - 17) := by
    calc
      2 ^ e = 2 ^ (17 + (e - 17)) := by rw [Nat.add_sub_of_le he]
      _ = 2 ^ 17 * 2 ^ (e - 17) := pow_add 2 17 (e - 17)
      _ = 131072 * 2 ^ (e - 17) := by norm_num
  rw [h, Nat.mul_mod_right]

private lemma e10Gr_N_mod_131072 (m : ℕ) : e10Gr_N m % 131072 = 131071 := by
  have hid := congr_arg (· % 131072) (e10Gr_N_add_identity m)
  have h4096 : 2 ^ 4096 % 131072 = 0 := e10Gr_pow_mod_131072_zero (by norm_num)
  have hF : (2 ^ 4096 + 1) % 131072 = 1 := by rw [Nat.add_mod, h4096]
  have hge : 17 ≤ 2 ^ (16 + 12 * m) := by
    have h1 : 2 ^ 16 ≤ 2 ^ (16 + 12 * m) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have h2n : 2 ^ (2 ^ (16 + 12 * m)) % 131072 = 0 := e10Gr_pow_mod_131072_zero hge
  have hK : (e10Gr_K0 * e10Gr_q12) % 131072 = 1 := by
    unfold e10Gr_K0 e10Gr_q12
    norm_num
  have hlhs : ((2 ^ 4096 + 1) * e10Gr_N m + e10Gr_K0 * e10Gr_q12) % 131072 =
      (e10Gr_N m % 131072 + 1) % 131072 := by
    rw [Nat.add_mod, Nat.mul_mod, hF, one_mul, Nat.mod_mod, hK]
  have hrhs : (e10Gr_K0 * e10Gr_q12 * 2 ^ (2 ^ (16 + 12 * m))) % 131072 = 0 := by
    rw [Nat.mul_mod, h2n, mul_zero, Nat.zero_mod]
  rw [hlhs, hrhs] at hid
  omega

private lemma e10Gr_N_mod_32 (m : ℕ) : e10Gr_N m % 32 = 31 := by
  have h := e10Gr_N_mod_131072 m
  omega

private lemma e10Gr_two_pow_exp_mod_720 (m : ℕ) : 2 ^ (16 + 12 * m) % 720 = 16 := by
  induction m with
  | zero => norm_num
  | succ k ih =>
    have h : 2 ^ (16 + 12 * (k + 1)) = 2 ^ (16 + 12 * k) * 2 ^ 12 := by
      rw [← pow_add, mul_add, mul_one, add_assoc]
    rw [h, Nat.mul_mod, ih]
    norm_num

private lemma e10Gr_pow_mod_period {q d : ℕ} (hq : 1 < q) (hpow : 2 ^ d % q = 1) (k : ℕ) :
    2 ^ k % q = 2 ^ (k % d) % q := by
  conv_lhs => rw [← Nat.div_add_mod k d]
  rw [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod, hpow, one_pow, Nat.mod_eq_of_lt hq, one_mul,
    Nat.mod_mod]

private lemma e10Gr_cover_complete_bool :
    (List.range 720).all (fun x => e10Gr_cover.any fun t => x % t.2.1 == t.1) = true := by
  decide +kernel

private lemma e10Gr_cover_arith_bool :
    e10Gr_cover.all (fun t =>
      (t.2.2 < 65535) &&
      (720 % t.2.1 == 0) &&
      (2 ^ t.2.1 % t.2.2 == 1) &&
      ((2 ^ (4096 % t.2.1) + 1) % t.2.2 != 0) &&
      (((2 ^ (4096 % t.2.1) + 1) * 2 ^ t.1 + e10Gr_K0 * e10Gr_q12) % t.2.2 ==
        (e10Gr_K0 * e10Gr_q12 * 2 ^ 16) % t.2.2)) = true := by
  decide +kernel

private lemma e10Gr_cover_primes : ∀ t ∈ e10Gr_cover, t.2.2.Prime := by
  intro t ht
  simp only [e10Gr_cover, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private lemma e10Gr_cover_exists (c : ℕ) :
    ∃ r d q, (r, d, q) ∈ e10Gr_cover ∧
      c % d = r ∧
      q.Prime ∧
      q < 65535 ∧
      d ∣ 720 ∧
      2 ^ d % q = 1 ∧
      (2 ^ (4096 % d) + 1) % q ≠ 0 ∧
      ((2 ^ (4096 % d) + 1) * 2 ^ r + e10Gr_K0 * e10Gr_q12) % q =
        (e10Gr_K0 * e10Gr_q12 * 2 ^ 16) % q := by
  have hmem720 : c % 720 ∈ List.range 720 := List.mem_range.mpr (Nat.mod_lt c (by norm_num))
  have hany : (e10Gr_cover.any fun t => (c % 720) % t.2.1 == t.1) = true :=
    List.all_eq_true.mp e10Gr_cover_complete_bool (c % 720) hmem720
  obtain ⟨⟨r, d, q⟩, ht_mem, ht_eq⟩ := List.any_eq_true.mp hany
  have harith := List.all_eq_true.mp e10Gr_cover_arith_bool (r, d, q) ht_mem
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, ne_eq] at harith ht_eq
  rcases harith with ⟨⟨⟨⟨hq_lt, hd720⟩, hpow⟩, hF12⟩, hK⟩
  have hd_dvd : d ∣ 720 := Nat.dvd_of_mod_eq_zero hd720
  have hc_mod : c % d = r := by
    rw [← Nat.mod_mod_of_dvd c hd_dvd]
    exact ht_eq
  exact ⟨r, d, q, ht_mem, hc_mod, e10Gr_cover_primes _ ht_mem, hq_lt, hd_dvd, hpow, hF12, hK⟩

private lemma e10Gr_N_mod_q {m r d q : ℕ}
    (hq : q.Prime) (hd : d ∣ 720) (hpow : 2 ^ d % q = 1)
    (hF12 : (2 ^ (4096 % d) + 1) % q ≠ 0)
    (hK : ((2 ^ (4096 % d) + 1) * 2 ^ r + e10Gr_K0 * e10Gr_q12) % q =
      (e10Gr_K0 * e10Gr_q12 * 2 ^ 16) % q) :
    e10Gr_N m % q = 2 ^ r % q := by
  have hq1 : 1 < q := hq.one_lt
  have h2_4096 : 2 ^ 4096 % q = 2 ^ (4096 % d) % q := e10Gr_pow_mod_period hq1 hpow 4096
  have hF : (2 ^ 4096 + 1) % q = (2 ^ (4096 % d) + 1) % q := by
    rw [Nat.add_mod, h2_4096, ← Nat.add_mod]
  have h2_2n : 2 ^ (2 ^ (16 + 12 * m)) % q = 2 ^ 16 % q := by
    rw [e10Gr_pow_mod_period hq1 hpow (2 ^ (16 + 12 * m))]
    rw [← Nat.mod_mod_of_dvd (2 ^ (16 + 12 * m)) hd, e10Gr_two_pow_exp_mod_720 m]
    rw [← e10Gr_pow_mod_period hq1 hpow 16]
  have hid := congr_arg (· % q) (e10Gr_N_add_identity m)
  have hlhs : ((2 ^ 4096 + 1) * e10Gr_N m + e10Gr_K0 * e10Gr_q12) % q =
      ((2 ^ (4096 % d) + 1) * e10Gr_N m + e10Gr_K0 * e10Gr_q12) % q := by
    rw [Nat.add_mod, Nat.mul_mod, hF, ← Nat.mul_mod, ← Nat.add_mod]
  have hrhs : (e10Gr_K0 * e10Gr_q12 * 2 ^ (2 ^ (16 + 12 * m))) % q =
      (e10Gr_K0 * e10Gr_q12 * 2 ^ 16) % q := by
    rw [Nat.mul_mod, h2_2n, ← Nat.mul_mod]
  rw [hlhs, hrhs, ← hK] at hid
  have hmod1 : (2 ^ (4096 % d) + 1) * e10Gr_N m ≡ (2 ^ (4096 % d) + 1) * 2 ^ r [MOD q] :=
    Nat.ModEq.add_right_cancel' (e10Gr_K0 * e10Gr_q12) hid
  have hcop : Nat.Coprime (2 ^ (4096 % d) + 1) q := by
    rw [Nat.coprime_comm, hq.coprime_iff_not_dvd]
    intro hdvd
    exact hF12 (Nat.mod_eq_zero_of_dvd hdvd)
  exact Nat.ModEq.cancel_left_of_coprime hcop.symm hmod1

private lemma e10Gr_not_small_add_pow {N q c : ℕ}
    (hN : N % 131072 = 131071) (hq : q < 65535) (heq : N = q + 2 ^ c) : False := by
  by_cases hc : 17 ≤ c
  · have h0 : 2 ^ c % 131072 = 0 := e10Gr_pow_mod_131072_zero hc
    have h1 : N % 131072 = q % 131072 := by
      rw [heq, Nat.add_mod, h0, add_zero, Nat.mod_mod]
    omega
  · have hc16 : c ≤ 16 := by omega
    have hpow : 2 ^ c ≤ 2 ^ 16 := Nat.pow_le_pow_right (by norm_num) hc16
    have hlt : q + 2 ^ c < 131071 := by omega
    have h1 : N % 131072 = q + 2 ^ c := by
      rw [heq, Nat.mod_eq_of_lt (by omega)]
    omega

private lemma e10Gr_not_prime_add_pow (m : ℕ) {p c : ℕ} (hp : p.Prime)
    (heq : e10Gr_N m = p + 2 ^ c) : False := by
  obtain ⟨r, d, q, -, hc_mod, hq, hq_lt, hd_dvd, hpow, hF12, hK⟩ := e10Gr_cover_exists c
  have hN_q : e10Gr_N m % q = 2 ^ r % q := e10Gr_N_mod_q hq hd_dvd hpow hF12 hK
  have hc_q : 2 ^ c % q = 2 ^ r % q := by
    rw [e10Gr_pow_mod_period hq.one_lt hpow c, hc_mod]
  have hp_mod : p % q = 0 := by
    have hmeq : p + 2 ^ c ≡ 0 + 2 ^ c [MOD q] := by
      change (p + 2 ^ c) % q = (0 + 2 ^ c) % q
      rw [← heq, zero_add, hN_q, hc_q]
    exact Nat.ModEq.add_right_cancel' (2 ^ c) hmeq
  have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp (Nat.dvd_of_mod_eq_zero hp_mod)
  subst hqp
  exact e10Gr_not_small_add_pow (e10Gr_N_mod_131072 m) hq_lt heq

private lemma e10Gr_pow_mod_32 (k : ℕ) :
    2 ^ k % 32 = 0 ∨ 2 ^ k % 32 = 1 ∨ 2 ^ k % 32 = 2 ∨ 2 ^ k % 32 = 4 ∨
      2 ^ k % 32 = 8 ∨ 2 ^ k % 32 = 16 := by
  by_cases hk : 5 ≤ k
  · left
    have hpow : 2 ^ k = 32 * 2 ^ (k - 5) := by
      calc
        2 ^ k = 2 ^ (5 + (k - 5)) := by rw [Nat.add_sub_of_le hk]
        _ = 2 ^ 5 * 2 ^ (k - 5) := pow_add 2 5 (k - 5)
        _ = 32 * 2 ^ (k - 5) := by norm_num
    rw [hpow, Nat.mul_mod_right]
  · interval_cases k <;> decide

private lemma e10Gr_not_sum3_mod_32 {u v w : ℕ}
    (hu : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 4 ∨ u = 8 ∨ u = 16)
    (hv : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 4 ∨ v = 8 ∨ v = 16)
    (hw : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 4 ∨ w = 8 ∨ w = 16) :
    (u + v + w) % 32 ≠ 30 := by
  omega

private lemma e10Gr_pow_even_of_pos {k : ℕ} (hk : 0 < k) : 2 ^ k % 2 = 0 := by
  have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
    calc
      2 ^ k = 2 ^ (1 + (k - 1)) := by rw [Nat.add_sub_of_le hk]
      _ = 2 ^ 1 * 2 ^ (k - 1) := pow_add 2 1 (k - 1)
      _ = 2 * 2 ^ (k - 1) := by simp
  rw [hpow, Nat.mul_mod_right]

private lemma e10Gr_fermat_dvd_two_pows {x y k j : ℕ}
    (hxy : x < y) (hdiff : y - x = 2 ^ k * (2 * j + 1)) :
    e10Gr_fermat k ∣ 2 ^ x + 2 ^ y := by
  have h1 : 2 ^ x + 2 ^ y = 2 ^ x * (2 ^ (y - x) + 1) := by
    rw [mul_add, mul_one, ← pow_add, Nat.add_sub_of_le (le_of_lt hxy), add_comm]
  rw [h1, hdiff, pow_mul]
  have hdvd : 2 ^ (2 ^ k) + 1 ∣ (2 ^ (2 ^ k)) ^ (2 * j + 1) + 1 ^ (2 * j + 1) :=
    Odd.nat_add_dvd_pow_add_pow (2 ^ (2 ^ k)) 1 ⟨j, rfl⟩
  rw [one_pow] at hdvd
  exact dvd_mul_of_dvd_right hdvd _

private lemma e10Gr_not_prime_add_two_pows_le (m : ℕ) {p x y : ℕ}
    (hp : p.Prime) (hxy : x ≤ y) (heq : e10Gr_N m = p + 2 ^ x + 2 ^ y) : False := by
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · have heq' : e10Gr_N m = p + 2 ^ (x + 1) := by
      rw [pow_succ, mul_two]
      omega
    exact e10Gr_not_prime_add_pow m hp heq'
  · have hy_lt : y < 2 ^ (16 + 12 * m) := by
      have h2y_le : 2 ^ y ≤ e10Gr_N m := by
        rw [heq]
        exact Nat.le_add_left _ _
      have h2y : 2 ^ y < 2 ^ (2 ^ (16 + 12 * m)) := lt_of_le_of_lt h2y_le (e10Gr_N_lt m)
      exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h2y
    obtain ⟨k, u, hu_odd, hdiff⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : y - x ≠ 0)
    obtain ⟨j, rfl⟩ := hu_odd
    have hk_lt : k < 16 + 12 * m := by
      have h2k : 2 ^ k < 2 ^ (16 + 12 * m) := by
        have hle : 2 ^ k ≤ 2 ^ k * (2 * j + 1) := Nat.le_mul_of_pos_right _ (by omega)
        omega
      exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h2k
    have hdvd_sum : e10Gr_fermat k ∣ 2 ^ x + 2 ^ y := e10Gr_fermat_dvd_two_pows hlt hdiff
    have hN32 := e10Gr_N_mod_32 m
    by_cases hk12 : k = 12
    · subst hk12
      have hq_sum : e10Gr_q12 ∣ 2 ^ x + 2 ^ y := dvd_trans e10Gr_q12_dvd_fermat12 hdvd_sum
      have hq_N : e10Gr_q12 ∣ e10Gr_N m := e10Gr_q12_dvd_N m
      have hq_p : e10Gr_q12 ∣ p := by
        rw [heq, add_assoc] at hq_N
        exact (Nat.dvd_add_left hq_sum).mp hq_N
      have hqp : e10Gr_q12 = p := (Nat.prime_dvd_prime_iff_eq e10Gr_q12_prime hp).mp hq_p
      subst hqp
      have hq32 : e10Gr_q12 % 32 = 1 := by unfold e10Gr_q12; norm_num
      have hbad : (2 ^ x % 32 + 2 ^ y % 32 + 0) % 32 = 30 := by omega
      exact e10Gr_not_sum3_mod_32 (e10Gr_pow_mod_32 x) (e10Gr_pow_mod_32 y) (Or.inl rfl) hbad
    · have hF_N : e10Gr_fermat k ∣ e10Gr_N m := e10Gr_fermat_dvd_N hk_lt hk12
      have hF_p : e10Gr_fermat k ∣ p := by
        rw [heq, add_assoc] at hF_N
        exact (Nat.dvd_add_left hdvd_sum).mp hF_N
      have hF_gt1 : 1 < e10Gr_fermat k := by
        unfold e10Gr_fermat
        have := Nat.one_le_pow (2 ^ k) 2 (by norm_num)
        omega
      have hFp : e10Gr_fermat k = p := by
        rcases hp.eq_one_or_self_of_dvd _ hF_p with h1 | hself
        · omega
        · exact hself
      rw [← hFp] at heq
      unfold e10Gr_fermat at heq
      have hbad : (2 ^ (2 ^ k) % 32 + 2 ^ x % 32 + 2 ^ y % 32) % 32 = 30 := by omega
      exact e10Gr_not_sum3_mod_32
        (e10Gr_pow_mod_32 (2 ^ k)) (e10Gr_pow_mod_32 x) (e10Gr_pow_mod_32 y) hbad

private lemma e10Gr_not_prime_add_two_pows (m : ℕ) {p x y : ℕ}
    (hp : p.Prime) (heq : e10Gr_N m = p + 2 ^ x + 2 ^ y) : False := by
  rcases le_total x y with hxy | hyx
  · exact e10Gr_not_prime_add_two_pows_le m hp hxy heq
  · exact e10Gr_not_prime_add_two_pows_le m hp hyx (by omega)

private lemma e10Gr_not_mem (m : ℕ) : e10Gr_seq m ∉ sumPrimeAndTwoPows 3 := by
  rintro ⟨p, pows, hp, hcard, heq⟩
  have hseq : e10Gr_seq m = e10Gr_N m + 1 := rfl
  rw [hseq] at heq
  have hN32 := e10Gr_N_mod_32 m
  obtain ⟨l, rfl⟩ := Quotient.exists_rep pows
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, l'⟩⟩⟩⟩
  · simp only [Multiset.quot_mk_to_coe, Multiset.map_coe, List.map_nil, Multiset.sum_coe,
      List.sum_nil, add_zero] at heq
    rcases hp.eq_two_or_odd with rfl | hodd <;> omega
  · simp only [Multiset.quot_mk_to_coe, Multiset.map_coe, List.map_cons, List.map_nil,
      Multiset.sum_coe, List.sum_cons, List.sum_nil, add_zero] at heq
    rcases hp.eq_two_or_odd with rfl | hodd
    · have hbad : (2 ^ a % 32 + 0 + 0) % 32 = 30 := by omega
      exact e10Gr_not_sum3_mod_32 (e10Gr_pow_mod_32 a) (Or.inl rfl) (Or.inl rfl) hbad
    · rcases Nat.eq_zero_or_pos a with rfl | hapos
      · have hpt : e10Gr_N m = p := by simp at heq; omega
        have h3 : 3 ∣ p := by
          rw [← hpt]
          simpa [e10Gr_fermat] using e10Gr_fermat_dvd_N (m := m) (k := 0) (by omega) (by norm_num)
        have h3p : 3 = p := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp h3
        omega
      · have haeven := e10Gr_pow_even_of_pos hapos
        omega
  · simp only [Multiset.quot_mk_to_coe, Multiset.map_coe, List.map_cons, List.map_nil,
      Multiset.sum_coe, List.sum_cons, List.sum_nil, add_zero] at heq
    rcases hp.eq_two_or_odd with rfl | hodd
    · have hbad : (2 ^ a % 32 + 2 ^ b % 32 + 0) % 32 = 30 := by omega
      exact e10Gr_not_sum3_mod_32 (e10Gr_pow_mod_32 a) (e10Gr_pow_mod_32 b) (Or.inl rfl) hbad
    · rcases Nat.eq_zero_or_pos a with rfl | hapos
      · have heq' : e10Gr_N m = p + 2 ^ b := by simp at heq; omega
        exact e10Gr_not_prime_add_pow m hp heq'
      · rcases Nat.eq_zero_or_pos b with rfl | hbpos
        · have heq' : e10Gr_N m = p + 2 ^ a := by simp at heq; omega
          exact e10Gr_not_prime_add_pow m hp heq'
        · have haeven := e10Gr_pow_even_of_pos hapos
          have hbeven := e10Gr_pow_even_of_pos hbpos
          omega
  · simp only [Multiset.quot_mk_to_coe, Multiset.map_coe, List.map_cons, List.map_nil,
      Multiset.sum_coe, List.sum_cons, List.sum_nil, add_zero] at heq
    rcases hp.eq_two_or_odd with rfl | hodd
    · have hbad : (2 ^ a % 32 + 2 ^ b % 32 + 2 ^ c % 32) % 32 = 30 := by omega
      exact e10Gr_not_sum3_mod_32
        (e10Gr_pow_mod_32 a) (e10Gr_pow_mod_32 b) (e10Gr_pow_mod_32 c) hbad
    · rcases Nat.eq_zero_or_pos a with rfl | hapos
      · have heq' : e10Gr_N m = p + 2 ^ b + 2 ^ c := by simp at heq; omega
        exact e10Gr_not_prime_add_two_pows m hp heq'
      · rcases Nat.eq_zero_or_pos b with rfl | hbpos
        · have heq' : e10Gr_N m = p + 2 ^ a + 2 ^ c := by simp at heq; omega
          exact e10Gr_not_prime_add_two_pows m hp heq'
        · rcases Nat.eq_zero_or_pos c with rfl | hcpos
          · have heq' : e10Gr_N m = p + 2 ^ a + 2 ^ b := by simp at heq; omega
            exact e10Gr_not_prime_add_two_pows m hp heq'
          · have haeven := e10Gr_pow_even_of_pos hapos
            have hbeven := e10Gr_pow_even_of_pos hbpos
            have hceven := e10Gr_pow_even_of_pos hcpos
            omega
  · simp at hcard
    omega

private lemma e10Gr_W_pos (n : ℕ) : 0 < e10Gr_W n := by
  unfold e10Gr_W
  refine Nat.mul_pos (Nat.mul_pos (by unfold e10Gr_q12; norm_num) ?_) ?_
  · exact Nat.sub_pos_of_lt (Nat.one_lt_pow (Nat.succ_ne_zero 4095) (Nat.lt_succ_self 1))
  · exact Finset.prod_pos fun k _ => Nat.succ_pos _

private lemma e10Gr_W_strictMono {n₁ n₂ : ℕ} (h13 : 13 ≤ n₁) (hlt : n₁ < n₂) :
    e10Gr_W n₁ < e10Gr_W n₂ := by
  induction n₂, hlt using Nat.le_induction with
  | base =>
    have hW : e10Gr_W (n₁ + 1) = e10Gr_W n₁ * e10Gr_fermat n₁ := by
      unfold e10Gr_W
      rw [Finset.prod_Ico_succ_top h13, ← mul_assoc]
    rw [hW]
    have hF : 1 < e10Gr_fermat n₁ := by
      unfold e10Gr_fermat
      have := Nat.one_le_pow (2 ^ n₁) 2 (by norm_num)
      omega
    exact lt_mul_of_one_lt_right (e10Gr_W_pos n₁) hF
  | succ k hk ih =>
    have hW : e10Gr_W (k + 1) = e10Gr_W k * e10Gr_fermat k := by
      unfold e10Gr_W
      rw [Finset.prod_Ico_succ_top (by omega), ← mul_assoc]
    rw [hW]
    have hF : 1 < e10Gr_fermat k := by
      unfold e10Gr_fermat
      have := Nat.one_le_pow (2 ^ k) 2 (by norm_num)
      omega
    exact lt_trans ih (lt_mul_of_one_lt_right (e10Gr_W_pos k) hF)

private lemma e10Gr_seq_strictMono : StrictMono e10Gr_seq := by
  intro m₁ m₂ hlt
  unfold e10Gr_seq e10Gr_N
  have hK : 0 < e10Gr_K0 := by unfold e10Gr_K0; norm_num
  have hW := e10Gr_W_strictMono (n₁ := 16 + 12 * m₁) (n₂ := 16 + 12 * m₂) (by omega) (by omega)
  exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left hW hK) 1

theorem erdos_10.variants.grechuk :
    Set.Infinite <| {n : ℕ | Even n} \ sumPrimeAndTwoPows 3 := by
  refine (Set.infinite_range_of_injective e10Gr_seq_strictMono.injective).mono ?_
  rintro n ⟨m, rfl⟩
  refine ⟨?_, e10Gr_not_mem m⟩
  change Even (e10Gr_seq m)
  rw [Nat.even_iff]
  have hN32 := e10Gr_N_mod_32 m
  change (e10Gr_N m + 1) % 2 = 0
  omega

end OpenProofs.Erdos10
