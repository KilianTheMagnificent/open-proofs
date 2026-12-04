import FormalConjectures.ErdosProblems.«674»

/-!
# `Erdos674.erdos_674.variants.infinite`

Upstream: `Erdos674.erdos_674.variants.infinite` (category research solved), `FormalConjectures/ErdosProblems/674.lean` line 51.
Proof idea: Ko's (1940) parametric family: for each `k ≥ 2`, set `m = 2^k - 1`, `u = 2^(k+1) * (2^k - k - 1)`,
`v = 2 * m`, and `(x, y, z) = (2^(u+2k) m^v, 2^u m^(v+2), 2^(u+k+1) m^(v+1))`. Then `x/g = (m+1)^2`,
`y/g = m^2`, `z/g = 2m(m+1)` satisfy `A + B = C + 1`, giving `(u+2k)x + uy = (u+k+1)z` and
`vx + (v+2)y = (v+1)z`, hence `x^x y^y = z^z`. Since `k ↦ x k` is strictly increasing, this yields
infinitely many solutions.
-/

open Erdos674

namespace OpenProofs.Erdos674

private lemma p674_le_two_pow : ∀ k : ℕ, 2 ≤ k → k + 2 ≤ 2 ^ k := by
  intro k hk
  induction k with
  | zero => omega
  | succ n ih =>
    by_cases hn : 2 ≤ n
    · have h1 := ih hn
      rw [pow_succ]
      omega
    · have hn1 : n = 1 := by omega
      subst hn1
      norm_num

private def p674_m (k : ℕ) : ℕ := 2 ^ k - 1
private def p674_u (k : ℕ) : ℕ := 2 ^ (k + 1) * (2 ^ k - k - 1)
private def p674_v (k : ℕ) : ℕ := 2 * p674_m k
private def p674_x (k : ℕ) : ℕ := 2 ^ (p674_u k + 2 * k) * (p674_m k) ^ (p674_v k)
private def p674_y (k : ℕ) : ℕ := 2 ^ (p674_u k) * (p674_m k) ^ (p674_v k + 2)
private def p674_z (k : ℕ) : ℕ := 2 ^ (p674_u k + k + 1) * (p674_m k) ^ (p674_v k + 1)

private lemma p674_pow_eq_aux (m u v k X Y Z : ℕ)
    (hX : X = 2 ^ (u + 2 * k) * m ^ v)
    (hY : Y = 2 ^ u * m ^ (v + 2))
    (hZ : Z = 2 ^ (u + k + 1) * m ^ (v + 1))
    (hexp2 : (u + 2 * k) * X + u * Y = (u + k + 1) * Z)
    (hexpm : v * X + (v + 2) * Y = (v + 1) * Z) :
    X ^ X * Y ^ Y = Z ^ Z := by
  have hlhs : X ^ X * Y ^ Y =
      2 ^ ((u + 2 * k) * X + u * Y) * m ^ (v * X + (v + 2) * Y) := by
    calc
      X ^ X * Y ^ Y
          = (2 ^ (u + 2 * k) * m ^ v) ^ X * (2 ^ u * m ^ (v + 2)) ^ Y := by
              rw [congrArg (· ^ X) hX, congrArg (· ^ Y) hY]
      _ = (2 ^ ((u + 2 * k) * X) * m ^ (v * X)) * (2 ^ (u * Y) * m ^ ((v + 2) * Y)) := by
              rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
      _ = (2 ^ ((u + 2 * k) * X) * 2 ^ (u * Y)) * (m ^ (v * X) * m ^ ((v + 2) * Y)) := by ring
      _ = 2 ^ ((u + 2 * k) * X + u * Y) * m ^ (v * X + (v + 2) * Y) := by
              rw [← pow_add, ← pow_add]
  have hrhs : Z ^ Z = 2 ^ ((u + k + 1) * Z) * m ^ ((v + 1) * Z) := by
    calc
      Z ^ Z = (2 ^ (u + k + 1) * m ^ (v + 1)) ^ Z := congrArg (· ^ Z) hZ
      _ = 2 ^ ((u + k + 1) * Z) * m ^ ((v + 1) * Z) := by
            rw [mul_pow, ← pow_mul, ← pow_mul]
  rw [hlhs, hrhs, hexp2, hexpm]

private lemma p674_exp2_alg (m d k : ℕ) (hdk : d + k = m) :
    (2 * (m + 1) * d + 2 * k) * (m + 1) ^ 2 + (2 * (m + 1) * d) * m ^ 2 =
      (2 * (m + 1) * d + k + 1) * (2 * (m + 1) * m) := by
  have h1 : 2 * (m + 1) * d + 2 * k * (m + 1) ^ 2 = (k + 1) * (2 * (m + 1) * m) := by
    calc
      2 * (m + 1) * d + 2 * k * (m + 1) ^ 2
          = 2 * (m + 1) * ((d + k) + k * m) := by ring
      _ = 2 * (m + 1) * (m + k * m) := by rw [hdk]
      _ = (k + 1) * (2 * (m + 1) * m) := by ring
  have h2 : (m + 1) ^ 2 + m ^ 2 = 2 * (m + 1) * m + 1 := by ring
  calc
    (2 * (m + 1) * d + 2 * k) * (m + 1) ^ 2 + (2 * (m + 1) * d) * m ^ 2
        = (2 * (m + 1) * d) * ((m + 1) ^ 2 + m ^ 2) + 2 * k * (m + 1) ^ 2 := by ring
    _ = (2 * (m + 1) * d) * (2 * (m + 1) * m + 1) + 2 * k * (m + 1) ^ 2 := by rw [h2]
    _ = (2 * (m + 1) * d) * (2 * (m + 1) * m) +
          (2 * (m + 1) * d + 2 * k * (m + 1) ^ 2) := by ring
    _ = (2 * (m + 1) * d) * (2 * (m + 1) * m) + (k + 1) * (2 * (m + 1) * m) := by rw [h1]
    _ = (2 * (m + 1) * d + k + 1) * (2 * (m + 1) * m) := by ring

private lemma p674_expm_alg (m : ℕ) :
    (2 * m) * (m + 1) ^ 2 + (2 * m + 2) * m ^ 2 = (2 * m + 1) * (2 * (m + 1) * m) := by
  ring

private lemma p674_mem (k : ℕ) (hk : 2 ≤ k) :
    (p674_x k, p674_y k, p674_z k) ∈ solutionSet := by
  have hk2 : k + 2 ≤ 2 ^ k := p674_le_two_pow k hk
  set m : ℕ := p674_m k with hm_def
  set d : ℕ := 2 ^ k - k - 1 with hd_def
  set u : ℕ := p674_u k with hu_def
  set v : ℕ := p674_v k with hv_def
  have hm1 : 2 ^ k = m + 1 := by
    rw [hm_def]; unfold p674_m; omega
  have hdk : d + k = m := by
    rw [hd_def, hm_def]; unfold p674_m; omega
  have hm_ge : 3 ≤ m := by omega
  have hu_eq : u = 2 * (m + 1) * d := by
    rw [hu_def, hd_def]; unfold p674_u
    have hpow : 2 ^ (k + 1) = 2 * (m + 1) := by rw [pow_succ, hm1]; ring
    rw [hpow]
  have hv_eq : v = 2 * m := by rw [hv_def]; rfl
  set A : ℕ := (m + 1) ^ 2
  set B : ℕ := m ^ 2
  set C : ℕ := 2 * (m + 1) * m
  set g : ℕ := 2 ^ u * m ^ v
  have hx_eq : p674_x k = A * g := by
    unfold p674_x
    rw [← hu_def, ← hm_def, ← hv_def]
    have hA : A = 2 ^ (2 * k) := by
      dsimp only [A]
      rw [← hm1, ← pow_mul, mul_comm k 2]
    rw [hA, pow_add]
    dsimp only [g]
    ring
  have hy_eq : p674_y k = B * g := by
    unfold p674_y
    rw [← hu_def, ← hm_def, ← hv_def, pow_add]
    dsimp only [B, g]
    ring
  have hz_eq : p674_z k = C * g := by
    unfold p674_z
    rw [← hu_def, ← hm_def, ← hv_def]
    have h2 : 2 ^ (k + 1) = 2 * (m + 1) := by rw [pow_succ, hm1]; ring
    have hpow : 2 ^ (u + k + 1) = 2 ^ u * 2 ^ (k + 1) := by rw [← pow_add, add_assoc]
    rw [hpow, h2, pow_succ]
    dsimp only [C, g]
    ring
  have hexp2_base : (u + 2 * k) * A + u * B = (u + k + 1) * C := by
    rw [hu_eq]
    exact p674_exp2_alg m d k hdk
  have hexpm_base : v * A + (v + 2) * B = (v + 1) * C := by
    rw [hv_eq]
    exact p674_expm_alg m
  have hg_pos : 0 < g := Nat.mul_pos (pow_pos (by norm_num) u) (pow_pos (by omega) v)
  have hA1 : 1 < A := by dsimp only [A]; nlinarith
  have hB1 : 1 < B := by dsimp only [B]; nlinarith
  have hC1 : 1 < C := by dsimp only [C]; nlinarith
  have hx1 : 1 < p674_x k := by
    rw [hx_eq]; exact lt_of_lt_of_le hA1 (Nat.le_mul_of_pos_right A hg_pos)
  have hy1 : 1 < p674_y k := by
    rw [hy_eq]; exact lt_of_lt_of_le hB1 (Nat.le_mul_of_pos_right B hg_pos)
  have hz1 : 1 < p674_z k := by
    rw [hz_eq]; exact lt_of_lt_of_le hC1 (Nat.le_mul_of_pos_right C hg_pos)
  refine ⟨hx1, hy1, hz1, ?_⟩
  refine p674_pow_eq_aux m u v k (p674_x k) (p674_y k) (p674_z k) rfl rfl rfl ?_ ?_
  · rw [hx_eq, hy_eq, hz_eq]
    calc
      (u + 2 * k) * (A * g) + u * (B * g) = ((u + 2 * k) * A + u * B) * g := by ring
      _ = ((u + k + 1) * C) * g := by rw [hexp2_base]
      _ = (u + k + 1) * (C * g) := by ring
  · rw [hx_eq, hy_eq, hz_eq]
    calc
      v * (A * g) + (v + 2) * (B * g) = (v * A + (v + 2) * B) * g := by ring
      _ = ((v + 1) * C) * g := by rw [hexpm_base]
      _ = (v + 1) * (C * g) := by ring

private lemma p674_x_lt_succ (k : ℕ) (hk : 2 ≤ k) : p674_x k < p674_x (k + 1) := by
  have hk2 : k + 2 ≤ 2 ^ k := p674_le_two_pow k hk
  have h2pow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
  have hm_lt : p674_m k < p674_m (k + 1) := by
    change 2 ^ k - 1 < 2 ^ (k + 1) - 1
    omega
  have hm_pos : 1 ≤ p674_m k := by
    change 1 ≤ 2 ^ k - 1
    omega
  have hu_le : p674_u k ≤ p674_u (k + 1) := by
    change 2 ^ (k + 1) * (2 ^ k - k - 1) ≤ 2 ^ (k + 1 + 1) * (2 ^ (k + 1) - (k + 1) - 1)
    refine Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by omega)) ?_
    omega
  have hv_le : p674_v k ≤ p674_v (k + 1) := by
    change 2 * p674_m k ≤ 2 * p674_m (k + 1)
    omega
  have hpow2 : 2 ^ (p674_u k + 2 * k) < 2 ^ (p674_u (k + 1) + 2 * (k + 1)) :=
    Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hpowm : (p674_m k) ^ (p674_v k) ≤ (p674_m (k + 1)) ^ (p674_v (k + 1)) :=
    le_trans (Nat.pow_le_pow_left hm_lt.le _) (Nat.pow_le_pow_right (by omega) hv_le)
  have hpowm_pos : 0 < (p674_m k) ^ (p674_v k) := pow_pos (by omega) _
  change 2 ^ (p674_u k + 2 * k) * (p674_m k) ^ (p674_v k) <
      2 ^ (p674_u (k + 1) + 2 * (k + 1)) * (p674_m (k + 1)) ^ (p674_v (k + 1))
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hpow2 hpowm_pos)
    (Nat.mul_le_mul_left _ hpowm)

private lemma p674_x_strictMono : StrictMono (fun n : ℕ => p674_x (n + 2)) :=
  strictMono_nat_of_lt_succ fun n => by
    have heq : n + 1 + 2 = (n + 2) + 1 := by omega
    rw [heq]
    exact p674_x_lt_succ (n + 2) (by omega)

theorem erdos_674.variants.infinite : solutionSet.Infinite := by
  refine Set.infinite_of_injective_forall_mem
    (f := fun n : ℕ => (p674_x (n + 2), p674_y (n + 2), p674_z (n + 2))) ?_ ?_
  · intro a b hab
    have hx : p674_x (a + 2) = p674_x (b + 2) := congrArg Prod.fst hab
    exact p674_x_strictMono.injective hx
  · intro n
    exact p674_mem (n + 2) (by omega)

end OpenProofs.Erdos674
